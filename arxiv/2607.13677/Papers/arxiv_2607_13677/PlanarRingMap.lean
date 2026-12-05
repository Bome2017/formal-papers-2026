module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.PlanarRing

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Genus-0 Planar Map Certificate for `ring5Graph L`

Proves that `(ring5RotPerm hL)` satisfies Euler's dart formula (`8L + 22L + (14L + 2) = 44L + 2`)
by classifying all darts of `ring5Graph hL` into `14 * L + 2` explicit facial cycles, yielding
`ring5PlanarMap : PlanarMap (ring5Graph hL)`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-- Labels for the `14 * L + 2` faces of `ring5Rot hL`. -/
private inductive Ring5FaceTag (L : ℕ) where
  | outer
  | inner
  | t0a (i : Fin L) | t0b (i : Fin L) | t0c (i : Fin L)
  | t1a (j : Fin (2 * L)) | t1b (j : Fin (2 * L))
  | t2a (j : Fin (2 * L)) | t2b (j : Fin (2 * L))
  | t3a (i : Fin L) | t3b (i : Fin L) | t3c (i : Fin L)
  deriving DecidableEq

private def ring5FaceTagEquiv (L : ℕ) :
    Ring5FaceTag L ≃
      (Bool ⊕ (Fin 6 × Fin L) ⊕ (Fin 4 × Fin (2 * L))) where
  toFun
    | .outer => .inl false
    | .inner => .inl true
    | .t0a i => .inr (.inl (0, i))
    | .t0b i => .inr (.inl (1, i))
    | .t0c i => .inr (.inl (2, i))
    | .t3a i => .inr (.inl (3, i))
    | .t3b i => .inr (.inl (4, i))
    | .t3c i => .inr (.inl (5, i))
    | .t1a j => .inr (.inr (0, j))
    | .t1b j => .inr (.inr (1, j))
    | .t2a j => .inr (.inr (2, j))
    | .t2b j => .inr (.inr (3, j))
  invFun
    | .inl false => .outer
    | .inl true => .inner
    | .inr (.inl (0, i)) => .t0a i
    | .inr (.inl (1, i)) => .t0b i
    | .inr (.inl (2, i)) => .t0c i
    | .inr (.inl (3, i)) => .t3a i
    | .inr (.inl (4, i)) => .t3b i
    | .inr (.inl (5, i)) => .t3c i
    | .inr (.inr (0, j)) => .t1a j
    | .inr (.inr (1, j)) => .t1b j
    | .inr (.inr (2, j)) => .t2a j
    | .inr (.inr (3, j)) => .t2b j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | ⟨a, i⟩ | ⟨a, j⟩
    · cases b <;> rfl
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl

private lemma natCard_ring5FaceTag (L : ℕ) :
    Nat.card (Ring5FaceTag L) = 14 * L + 2 := by
  rw [Nat.card_congr (ring5FaceTagEquiv L), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Canonical representative dart for each of the `14 * L + 2` faces of `ring5Rot hL`. -/
private def ring5FaceRep {L : ℕ} (hL : 3 ≤ L) : Ring5FaceTag L → (ring5Graph hL).Dart
  | .outer => ring5OuterDart hL
  | .inner => ⟨(.l4 (finNext (by omega) ⟨0, by omega⟩), .l4 ⟨0, by omega⟩),
      Or.inr (finPrev_finNext _ _).symm⟩
  | .t0a i => ⟨(.l0 (finNext (by omega) i), .l0 i), Or.inr (finPrev_finNext _ _).symm⟩
  | .t0b i => ⟨(.l0 i, .l1 (even2 i)), Or.inr (Or.inl rfl)⟩
  | .t0c i => ⟨(.l0 i, .l1 (predOdd2 (by omega) i)), Or.inl rfl⟩
  | .t1a j => ⟨(.l1 (finNext (by omega) j), .l1 j), Or.inr (finPrev_finNext _ _).symm⟩
  | .t1b j => ⟨(.l1 j, .l2 j), Or.inl rfl⟩
  | .t2a j => ⟨(.l2 (finNext (by omega) j), .l2 j), Or.inr (finPrev_finNext _ _).symm⟩
  | .t2b j => ⟨(.l3 j, .l3 (finNext (by omega) j)), Or.inl rfl⟩
  | .t3a i => ⟨(.l3 (odd2 i), .l3 (even2 i)), Or.inr (finPrev_odd2 (by omega) i).symm⟩
  | .t3b i => ⟨(.l3 (even2 i), .l3 (predOdd2 (by omega) i)), Or.inr rfl⟩
  | .t3c i => ⟨(.l4 i, .l4 (finNext (by omega) i)), Or.inl rfl⟩

/-- Map each dart of `ring5Graph hL` to its face tag. -/
private def ring5FaceTagOf {L : ℕ} (hL : 3 ≤ L) (d : (ring5Graph hL).Dart) : Ring5FaceTag L :=
  match d.fst, d.snd with
  | .l0 i, .l0 i' => if i' = finNext (by omega) i then .outer else .t0a i'
  | .l0 i, .l1 j =>
      if j = odd2 i then .t0a i else if j = even2 i then .t0b i else .t0c i
  | .l1 j, .l0 i =>
      if j = odd2 i then .t0b i else if j = even2 i then .t0c i
      else .t0a (finPrev (by omega) i)
  | .l1 j, .l1 j' =>
      if j' = finNext (by omega) j then
        if j.1 % 2 = 0 then .t0b ⟨j.1 / 2, by omega⟩
        else .t0c (finNext (by omega) ⟨j.1 / 2, by omega⟩)
      else .t1a j'
  | .l1 j, .l2 k => if k = j then .t1b j else .t1a j
  | .l2 k, .l1 j => if k = j then .t1a (finPrev (by omega) k) else .t1b j
  | .l2 k, .l2 k' => if k' = finNext (by omega) k then .t1b k else .t2a k'
  | .l2 k, .l3 j => if k = j then .t2a j else .t2b j
  | .l3 j, .l2 k => if k = j then .t2b (finPrev (by omega) k) else .t2a j
  | .l3 j, .l3 j' =>
      if j' = finNext (by omega) j then .t2b j
      else if j'.1 % 2 = 0 then .t3a ⟨j'.1 / 2, by omega⟩
      else .t3b (finNext (by omega) ⟨j'.1 / 2, by omega⟩)
  | .l3 j, .l4 i =>
      if j = even2 i then .t3a i else if j = predOdd2 (by omega) i then .t3b i
      else .t3c i
  | .l4 i, .l3 j =>
      if j = odd2 i then .t3a i else if j = even2 i then .t3b i
      else .t3c (finPrev (by omega) i)
  | .l4 i, .l4 i' => if i' = finNext (by omega) i then .t3c i else .inner
  | _, _ => .outer

private lemma ring5Rot_inner_pow {L : ℕ} (hL : 3 ≤ L) (k : ℕ) :
    ((ring5FacePerm hL) ^ k) (ring5FaceRep hL .inner) =
      ⟨(.l4 (finNext (by omega) ((finPrev (by omega))^[k] ⟨0, by omega⟩)),
        .l4 ((finPrev (by omega))^[k] ⟨0, by omega⟩)),
        Or.inr (finPrev_finNext _ _).symm⟩ := by
  induction k with
  | zero => simp [ring5FaceRep]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
    refine Dart.ext _ _ (Prod.ext ?_ ?_)
    · change Ring5V.l4 ((finPrev (by omega))^[k] ⟨0, by omega⟩) =
        Ring5V.l4 (finNext (by omega)
          (finPrev (by omega) ((finPrev (by omega))^[k] ⟨0, by omega⟩)))
      rw [finNext_finPrev]
    · change listCycleNext (ring5Nbs hL (.l4 ((finPrev (by omega))^[k] ⟨0, by omega⟩)))
        (.l4 (finNext (by omega) ((finPrev (by omega))^[k] ⟨0, by omega⟩))) = _
      simp only [ring5Nbs_l4, listCycleNext_five]
      simp

private lemma ring5FaceTagOf_rep {L : ℕ} (hL : 3 ≤ L) (t : Ring5FaceTag L) :
    ring5FaceTagOf hL (ring5FaceRep hL t) = t := by
  have h1 : ∀ i : Fin L, i ≠ finNext (by omega) (finNext (by omega) i) := fun i h ↦ by
    have hv := congrArg Fin.val h; simp only [finNext_val] at hv
    by_cases h1 : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : i.1 + 1 + 1 < L
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · rw [show i.1 + 1 + 1 = L by omega, Nat.mod_self] at hv; omega
    · rw [show i.1 + 1 = L by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have h2 : ∀ j : Fin (2 * L), j ≠ finNext (by omega) (finNext (by omega) j) := fun j h ↦ by
    have hv := congrArg Fin.val h; simp only [finNext_val] at hv
    by_cases h1 : j.1 + 1 < 2 * L
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : j.1 + 1 + 1 < 2 * L
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · rw [show j.1 + 1 + 1 = 2 * L by omega, Nat.mod_self] at hv; omega
    · rw [show j.1 + 1 = 2 * L by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega)] at hv
      omega
  cases t with
  | outer => simp [ring5FaceTagOf, ring5FaceRep]
  | inner => simp [ring5FaceTagOf, ring5FaceRep, h1]
  | t0a i => simp [ring5FaceTagOf, ring5FaceRep, h1]
  | t0b i => simp [ring5FaceTagOf, ring5FaceRep, even2_ne_odd2]
  | t0c i =>
    simp only [ring5FaceTagOf, ring5FaceRep]
    rw [predOdd2_eq_odd2_finPrev]
    have hne1 : odd2 (finPrev (by omega) i) ≠ odd2 i := fun h ↦
      finNext_ne_self (by omega : 2 ≤ L) (finPrev (by omega) i)
        ((finNext_finPrev _ _).trans (odd2_injective h).symm)
    have hne2 : odd2 (finPrev (by omega) i) ≠ even2 i := (even2_ne_odd2 _ _).symm
    simp [hne1, hne2]
  | t1a j => simp [ring5FaceTagOf, ring5FaceRep, h2]
  | t1b j => simp [ring5FaceTagOf, ring5FaceRep]
  | t2a j => simp [ring5FaceTagOf, ring5FaceRep, h2]
  | t2b j => simp [ring5FaceTagOf, ring5FaceRep]
  | t3a i =>
    simp only [ring5FaceTagOf, ring5FaceRep]
    have hne : even2 i ≠ finNext (by omega) (odd2 i) := by
      rw [finNext_odd2 (by omega)]
      exact fun h ↦ finNext_ne_self (by omega : 2 ≤ L) i (even2_injective h).symm
    have hev : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
    have hdiv : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [even2_val]; omega
    simp [hne, hev, hdiv]
  | t3b i =>
    simp only [ring5FaceTagOf, ring5FaceRep]
    have hne : predOdd2 (by omega) i ≠ finNext (by omega) (even2 i) := by
      rw [predOdd2_eq_odd2_finPrev, finNext_even2 (by omega)]
      exact fun h ↦ finNext_ne_self (by omega : 2 ≤ L) (finPrev (by omega) i)
        ((finNext_finPrev _ _).trans (odd2_injective h).symm)
    have hodd : (predOdd2 (by omega) i).1 % 2 ≠ 0 := by
      rw [predOdd2_eq_odd2_finPrev]; simp only [odd2_val]; omega
    have hdiv : finNext (by omega) ⟨(predOdd2 (by omega) i).1 / 2, by omega⟩ = i := by
      have hval : (⟨(predOdd2 (by omega) i).1 / 2, by omega⟩ : Fin L) =
          finPrev (by omega) i := by
        apply Fin.ext
        change (predOdd2 (by omega) i).1 / 2 = (finPrev (by omega) i).1
        rw [predOdd2_eq_odd2_finPrev]; simp only [odd2_val]; omega
      rw [hval, finNext_finPrev]
    simp [hne, hodd, hdiv]
  | t3c i => simp [ring5FaceTagOf, ring5FaceRep]

private lemma ring5_facePerm_step_snd {L : ℕ} (hL : 3 ≤ L) (d : (ring5Graph hL).Dart) :
    ((ring5FacePerm hL) d).snd = listCycleNext (ring5Nbs hL d.snd) d.fst :=
  rfl

private lemma ring5_dart_mem_orbit_rep {L : ℕ} (hL : 3 ≤ L) (d : (ring5Graph hL).Dart) :
    (ring5FacePerm hL).SameCycle (ring5FaceRep hL (ring5FaceTagOf hL d)) d ∧
      ring5FaceTagOf hL ((ring5FacePerm hL) d) = ring5FaceTagOf hL d := by
  -- Helper: check a 3-cycle `d0 -> d1 -> d2 -> d0` all tagged `t`
  have htri : ∀ {t : Ring5FaceTag L} {d0 d1 d2 : (ring5Graph hL).Dart},
      d0 = ring5FaceRep hL t →
      (ring5FacePerm hL) d0 = d1 →
      (ring5FacePerm hL) d1 = d2 →
      (ring5FacePerm hL) d2 = d0 →
      ring5FaceTagOf hL d0 = t →
      ring5FaceTagOf hL d1 = t →
      ring5FaceTagOf hL d2 = t →
      (d = d0 ∨ d = d1 ∨ d = d2) →
      (ring5FacePerm hL).SameCycle (ring5FaceRep hL (ring5FaceTagOf hL d)) d ∧
        ring5FaceTagOf hL ((ring5FacePerm hL) d) = ring5FaceTagOf hL d := by
    intro t d0 d1 d2 hr0 h01 h12 h20 ht0 ht1 ht2 hmem
    rcases hmem with rfl | rfl | rfl
    · rw [ht0, ← hr0]; exact ⟨.rfl, by rw [h01, ht1]⟩
    · rw [ht1, ← hr0]; exact ⟨⟨1, by simpa using h01⟩, by rw [h12, ht2]⟩
    · rw [ht2, ← hr0]
      exact ⟨⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h01, h12]⟩, by rw [h20, ht0]⟩
  have hstep_l0 : ∀ (i : Fin L) (x y : Ring5V L),
      listCycleNext (ring5Nbs hL (.l0 i)) x = y →
      ∀ (h1 : (ring5Graph hL).Adj x (.l0 i)) (h2 : (ring5Graph hL).Adj (.l0 i) y),
      (ring5FacePerm hL) ⟨(x, .l0 i), h1⟩ = ⟨(.l0 i, y), h2⟩ := fun _ _ _ h _ _ ↦
    Dart.ext _ _ (Prod.ext rfl h)
  -- Check each of the 14L + 2 face classes by case-splitting on `d`
  rcases d with ⟨⟨u, v⟩, hadj⟩
  -- For `outer` and `inner`, prove directly; for all 10 triangle families, apply `htri`
  have ht0a : ∀ i : Fin L,
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t0a i)
      let d1 : (ring5Graph hL).Dart := ⟨(.l0 i, .l1 (odd2 i)), Or.inr (Or.inr rfl)⟩
      let d2 : (ring5Graph hL).Dart :=
        ⟨(.l1 (odd2 i), .l0 (finNext (by omega) i)),
          Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t0a i ∧ ring5FaceTagOf hL d1 = .t0a i ∧
        ring5FaceTagOf hL d2 = .t0a i := by
    intro i
    have hodd : (odd2 i).1 % 2 ≠ 0 := by simp only [odd2_val]; omega
    have hdiv : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [odd2_val]; omega
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t0a i)) =
        ⟨(.l0 i, .l1 (odd2 i)), Or.inr (Or.inr rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l0 i)) (.l0 (finNext (by omega) i)) = _
      simp only [ring5Nbs_l0, listCycleNext_five]
      simp [(finNext_ne_finPrev hL i).symm]
    have h2 : (ring5FacePerm hL) ⟨(.l0 i, .l1 (odd2 i)), Or.inr (Or.inr rfl)⟩ =
        ⟨(.l1 (odd2 i), .l0 (finNext (by omega) i)),
          Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 (odd2 i))) (.l0 i) = _
      simp only [ring5Nbs_l1, hodd, ↓reduceDIte, hdiv, listCycleNext_six, ↓reduceIte]
    have h3 : (ring5FacePerm hL)
        ⟨(.l1 (odd2 i), .l0 (finNext (by omega) i)),
          Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩ =
        ring5FaceRep hL (.t0a i) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l0 (finNext (by omega) i))) (.l1 (odd2 i)) = _
      simp only [ring5Nbs_l0, listCycleNext_five]
      have hpo : predOdd2 (by omega) (finNext (by omega) i) = odd2 i := by
        rw [predOdd2_eq_odd2_finPrev, finPrev_finNext]
      have hne1 : odd2 (finNext (by omega) i) ≠ odd2 i := fun h ↦
        finNext_ne_self (by omega : 2 ≤ L) i (odd2_injective h)
      have hne2 : even2 (finNext (by omega) i) ≠ odd2 i := even2_ne_odd2 _ _
      simp [ring5FaceRep, hpo, hne1, hne2, finPrev_finNext]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t0a i), ?_, ?_⟩
    · simp [ring5FaceTagOf]
    · simp only [ring5FaceTagOf]
      have hne1 : odd2 i ≠ odd2 (finNext (by omega) i) := fun h ↦
        finNext_ne_self (by omega : 2 ≤ L) i (odd2_injective h).symm
      have hne2 : odd2 i ≠ even2 (finNext (by omega) i) := (even2_ne_odd2 _ _).symm
      simp [hne1, hne2, finPrev_finNext]
  have ht0b : ∀ i : Fin L,
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t0b i)
      let d1 : (ring5Graph hL).Dart :=
        ⟨(.l1 (even2 i), .l1 (odd2 i)), Or.inl (finNext_even2 (by omega) i).symm⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l1 (odd2 i), .l0 i), Or.inr (Or.inr rfl)⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t0b i ∧ ring5FaceTagOf hL d1 = .t0b i ∧
        ring5FaceTagOf hL d2 = .t0b i := by
    intro i
    have hev : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
    have hodd : (odd2 i).1 % 2 ≠ 0 := by simp only [odd2_val]; omega
    have hdiv_e : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [even2_val]; omega
    have hdiv_o : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [odd2_val]; omega
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t0b i)) =
        ⟨(.l1 (even2 i), .l1 (odd2 i)), Or.inl (finNext_even2 (by omega) i).symm⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 (even2 i))) (.l0 i) = _
      simp [ring5Nbs_l1, hev, hdiv_e, listCycleNext_five, finNext_even2 (by omega : 0 < L)]
    have h2 : (ring5FacePerm hL)
        ⟨(.l1 (even2 i), .l1 (odd2 i)), Or.inl (finNext_even2 (by omega) i).symm⟩ =
        ⟨(.l1 (odd2 i), .l0 i), Or.inr (Or.inr rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 (odd2 i))) (.l1 (even2 i)) = _
      have hne : finNext (by omega) (odd2 i) ≠ even2 i := by
        rw [finNext_odd2 (by omega)]
        exact fun h ↦ finNext_ne_self (by omega : 2 ≤ L) i (even2_injective h)
      simp [ring5Nbs_l1, hodd, hdiv_o, listCycleNext_six, hne, finPrev_odd2 (by omega : 0 < L)]
    have h3 : (ring5FacePerm hL) ⟨(.l1 (odd2 i), .l0 i), Or.inr (Or.inr rfl)⟩ =
        ring5FaceRep hL (.t0b i) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l0 i)) (.l1 (odd2 i)) = _
      simp [ring5Nbs_l0, ring5FaceRep, listCycleNext_five]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t0b i), ?_, ?_⟩
    · simp [ring5FaceTagOf, hev, hdiv_e, finNext_even2 (by omega : 0 < L)]
    · simp [ring5FaceTagOf]
  have ht0c : ∀ i : Fin L,
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t0c i)
      let d1 : (ring5Graph hL).Dart :=
        ⟨(.l1 (predOdd2 (by omega) i), .l1 (even2 i)),
          Or.inl (finNext_predOdd2 (by omega) i).symm⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l1 (even2 i), .l0 i), Or.inr (Or.inl rfl)⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t0c i ∧ ring5FaceTagOf hL d1 = .t0c i ∧
        ring5FaceTagOf hL d2 = .t0c i := by
    intro i
    have hev : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
    have hdiv_e : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [even2_val]; omega
    have hpo : predOdd2 (by omega) i = odd2 (finPrev (by omega) i) :=
      predOdd2_eq_odd2_finPrev (by omega) i
    have hodd : (predOdd2 (by omega) i).1 % 2 ≠ 0 := by rw [hpo]; simp only [odd2_val]; omega
    have hdiv_p : (⟨(predOdd2 (by omega) i).1 / 2, by omega⟩ : Fin L) = finPrev (by omega) i := by
      apply Fin.ext
      change (predOdd2 (by omega) i).1 / 2 = (finPrev (by omega) i).1
      rw [hpo]; simp only [odd2_val]; omega
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t0c i)) =
        ⟨(.l1 (predOdd2 (by omega) i), .l1 (even2 i)),
          Or.inl (finNext_predOdd2 (by omega) i).symm⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 (predOdd2 (by omega) i))) (.l0 i) = _
      have hne : finPrev (by omega) i ≠ i := fun h ↦
        finNext_ne_self (by omega : 2 ≤ L) i ((finNext_eq_iff_eq_finPrev _).mpr h.symm)
      simp [ring5Nbs_l1, hodd, hdiv_p, finNext_finPrev, finNext_predOdd2,
        listCycleNext_six, hne]
    have h2 : (ring5FacePerm hL)
        ⟨(.l1 (predOdd2 (by omega) i), .l1 (even2 i)),
          Or.inl (finNext_predOdd2 (by omega) i).symm⟩ =
        ⟨(.l1 (even2 i), .l0 i), Or.inr (Or.inl rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 (even2 i))) (.l1 (predOdd2 (by omega) i)) = _
      have hne : finNext (by omega) (even2 i) ≠ finPrev (by omega) (even2 i) :=
        finNext_ne_finPrev (by omega : 3 ≤ 2 * L) (even2 i)
      simp [ring5Nbs_l1, hev, hdiv_e, listCycleNext_five, predOdd2_eq_finPrev_even2, hne]
    have h3 : (ring5FacePerm hL) ⟨(.l1 (even2 i), .l0 i), Or.inr (Or.inl rfl)⟩ =
        ring5FaceRep hL (.t0c i) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l0 i)) (.l1 (even2 i)) = _
      simp [ring5Nbs_l0, ring5FaceRep, listCycleNext_five, (even2_ne_odd2 i i).symm]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t0c i), ?_, ?_⟩
    · simp [ring5FaceTagOf, finNext_predOdd2, hodd, hdiv_p, finNext_finPrev]
    · simp [ring5FaceTagOf, even2_ne_odd2]
  have ht1a : ∀ j : Fin (2 * L),
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t1a j)
      let d1 : (ring5Graph hL).Dart := ⟨(.l1 j, .l2 (finNext (by omega) j)), Or.inr rfl⟩
      let d2 : (ring5Graph hL).Dart :=
        ⟨(.l2 (finNext (by omega) j), .l1 (finNext (by omega) j)), Or.inl rfl⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t1a j ∧ ring5FaceTagOf hL d1 = .t1a j ∧
        ring5FaceTagOf hL d2 = .t1a j := by
    intro j
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t1a j)) =
        ⟨(.l1 j, .l2 (finNext (by omega) j)), Or.inr rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 j)) (.l1 (finNext (by omega) j)) = _
      simp only [ring5Nbs_l1]
      split_ifs
      · simp [listCycleNext_five]
      · simp [listCycleNext_six]
    have h2 : (ring5FacePerm hL) ⟨(.l1 j, .l2 (finNext (by omega) j)), Or.inr rfl⟩ =
        ⟨(.l2 (finNext (by omega) j), .l1 (finNext (by omega) j)), Or.inl rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l2 (finNext (by omega) j))) (.l1 j) = _
      simp only [ring5Nbs_l2, listCycleNext_six]
      rw [finPrev_finNext]; simp
    have h3 : (ring5FacePerm hL)
        ⟨(.l2 (finNext (by omega) j), .l1 (finNext (by omega) j)), Or.inl rfl⟩ =
        ring5FaceRep hL (.t1a j) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 (finNext (by omega) j)))
        (.l2 (finNext (by omega) j)) = _
      simp only [ring5Nbs_l1, ring5FaceRep]
      split_ifs
      · simp [listCycleNext_five, finPrev_finNext, finNext_ne_self (by omega : 2 ≤ 2 * L)]
      · simp [listCycleNext_six, finPrev_finNext, finNext_ne_self (by omega : 2 ≤ 2 * L)]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t1a j), ?_, ?_⟩
    · simp [ring5FaceTagOf, finNext_ne_self (by omega : 2 ≤ 2 * L)]
    · simp [ring5FaceTagOf, finPrev_finNext]
  have ht1b : ∀ j : Fin (2 * L),
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t1b j)
      let d1 : (ring5Graph hL).Dart := ⟨(.l2 j, .l2 (finNext (by omega) j)), Or.inl rfl⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l2 (finNext (by omega) j), .l1 j), Or.inr rfl⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t1b j ∧ ring5FaceTagOf hL d1 = .t1b j ∧
        ring5FaceTagOf hL d2 = .t1b j := by
    intro j
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t1b j)) =
        ⟨(.l2 j, .l2 (finNext (by omega) j)), Or.inl rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l2 j)) (.l1 j) = _
      simp only [ring5Nbs_l2, listCycleNext_six]
      have hne : finPrev (by omega) j ≠ j := fun h ↦
        finNext_ne_self (by omega : 2 ≤ 2 * L) j ((finNext_eq_iff_eq_finPrev _).mpr h.symm)
      simp [hne]
    have h2 : (ring5FacePerm hL) ⟨(.l2 j, .l2 (finNext (by omega) j)), Or.inl rfl⟩ =
        ⟨(.l2 (finNext (by omega) j), .l1 j), Or.inr rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l2 (finNext (by omega) j))) (.l2 j) = _
      simp only [ring5Nbs_l2, listCycleNext_six]
      have hne : finNext (by omega) (finNext (by omega) j) ≠ j := fun h ↦
        finNext_ne_finPrev (by omega) (finNext (by omega) j) (by rw [finPrev_finNext]; exact h)
      simp [hne, finPrev_finNext]
    have h3 : (ring5FacePerm hL) ⟨(.l2 (finNext (by omega) j), .l1 j), Or.inr rfl⟩ =
        ring5FaceRep hL (.t1b j) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l1 j)) (.l2 (finNext (by omega) j)) = _
      simp only [ring5Nbs_l1, ring5FaceRep]
      split_ifs
      · simp [listCycleNext_five]
      · simp [listCycleNext_six]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t1b j), ?_, ?_⟩
    · simp [ring5FaceTagOf]
    · simp [ring5FaceTagOf, finNext_ne_self (by omega : 2 ≤ 2 * L)]
  have ht2a : ∀ j : Fin (2 * L),
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t2a j)
      let d1 : (ring5Graph hL).Dart := ⟨(.l2 j, .l3 j), Or.inl rfl⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l3 j, .l2 (finNext (by omega) j)), Or.inr rfl⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t2a j ∧ ring5FaceTagOf hL d1 = .t2a j ∧
        ring5FaceTagOf hL d2 = .t2a j := by
    intro j
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t2a j)) =
        ⟨(.l2 j, .l3 j), Or.inl rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l2 j)) (.l2 (finNext (by omega) j)) = _
      simp only [ring5Nbs_l2, listCycleNext_six]; simp
    have h2 : (ring5FacePerm hL) ⟨(.l2 j, .l3 j), Or.inl rfl⟩ =
        ⟨(.l3 j, .l2 (finNext (by omega) j)), Or.inr rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 j)) (.l2 j) = _
      simp only [ring5Nbs_l3]
      split_ifs
      · simp [listCycleNext_five]
      · simp [listCycleNext_six]
    have h3 : (ring5FacePerm hL) ⟨(.l3 j, .l2 (finNext (by omega) j)), Or.inr rfl⟩ =
        ring5FaceRep hL (.t2a j) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l2 (finNext (by omega) j))) (.l3 j) = _
      simp only [ring5Nbs_l2, ring5FaceRep, listCycleNext_six]
      simp [finPrev_finNext, finNext_ne_self (by omega : 2 ≤ 2 * L)]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t2a j), ?_, ?_⟩
    · simp [ring5FaceTagOf]
    · simp [ring5FaceTagOf, finNext_ne_self (by omega : 2 ≤ 2 * L)]
  have ht2b : ∀ j : Fin (2 * L),
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t2b j)
      let d1 : (ring5Graph hL).Dart :=
        ⟨(.l3 (finNext (by omega) j), .l2 (finNext (by omega) j)), Or.inl rfl⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l2 (finNext (by omega) j), .l3 j), Or.inr rfl⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t2b j ∧ ring5FaceTagOf hL d1 = .t2b j ∧
        ring5FaceTagOf hL d2 = .t2b j := by
    intro j
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t2b j)) =
        ⟨(.l3 (finNext (by omega) j), .l2 (finNext (by omega) j)), Or.inl rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 (finNext (by omega) j))) (.l3 j) = _
      simp only [ring5Nbs_l3]
      have hne : finNext (by omega) (finNext (by omega) j) ≠ j := fun h ↦
        finNext_ne_finPrev (by omega) (finNext (by omega) j) (by rw [finPrev_finNext]; exact h)
      split_ifs
      · simp [listCycleNext_five, hne, finPrev_finNext]
      · simp [listCycleNext_six, hne, finPrev_finNext]
    have h2 : (ring5FacePerm hL)
        ⟨(.l3 (finNext (by omega) j), .l2 (finNext (by omega) j)), Or.inl rfl⟩ =
        ⟨(.l2 (finNext (by omega) j), .l3 j), Or.inr rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l2 (finNext (by omega) j)))
        (.l3 (finNext (by omega) j)) = _
      simp only [ring5Nbs_l2, listCycleNext_six]
      simp [finPrev_finNext]
    have h3 : (ring5FacePerm hL) ⟨(.l2 (finNext (by omega) j), .l3 j), Or.inr rfl⟩ =
        ring5FaceRep hL (.t2b j) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 j)) (.l2 (finNext (by omega) j)) = _
      simp only [ring5Nbs_l3, ring5FaceRep]
      have hne : j ≠ finNext (by omega) j := (finNext_ne_self (by omega : 2 ≤ 2 * L) j).symm
      split_ifs
      · simp [listCycleNext_five, hne]
      · simp [listCycleNext_six, hne]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t2b j), ?_, ?_⟩
    · simp [ring5FaceTagOf, finPrev_finNext]
    · simp [ring5FaceTagOf, finNext_ne_self (by omega : 2 ≤ 2 * L)]
  have ht3a : ∀ i : Fin L,
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t3a i)
      let d1 : (ring5Graph hL).Dart := ⟨(.l3 (even2 i), .l4 i), Or.inr (Or.inl rfl)⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l4 i, .l3 (odd2 i)), Or.inr (Or.inr rfl)⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t3a i ∧ ring5FaceTagOf hL d1 = .t3a i ∧
        ring5FaceTagOf hL d2 = .t3a i := by
    intro i
    have hev : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
    have hodd : (odd2 i).1 % 2 ≠ 0 := by simp only [odd2_val]; omega
    have hdiv_e : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [even2_val]; omega
    have hdiv_o : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [odd2_val]; omega
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t3a i)) =
        ⟨(.l3 (even2 i), .l4 i), Or.inr (Or.inl rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 (even2 i))) (.l3 (odd2 i)) = _
      simp [ring5Nbs_l3, hev, hdiv_e, listCycleNext_five, finNext_even2 (by omega : 0 < L)]
    have h2 : (ring5FacePerm hL) ⟨(.l3 (even2 i), .l4 i), Or.inr (Or.inl rfl)⟩ =
        ⟨(.l4 i, .l3 (odd2 i)), Or.inr (Or.inr rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l4 i)) (.l3 (even2 i)) = _
      simp only [ring5Nbs_l4, listCycleNext_five]
      rw [predOdd2_eq_odd2_finPrev]; simp [(even2_ne_odd2 _ _).symm]
    have h3 : (ring5FacePerm hL) ⟨(.l4 i, .l3 (odd2 i)), Or.inr (Or.inr rfl)⟩ =
        ring5FaceRep hL (.t3a i) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 (odd2 i))) (.l4 i) = _
      have hne : finNext (by omega) i ≠ i := finNext_ne_self (by omega : 2 ≤ L) i
      simp [ring5Nbs_l3, ring5FaceRep, hodd, hdiv_o, listCycleNext_six, hne,
        finPrev_odd2 (by omega : 0 < L)]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t3a i), ?_, ?_⟩
    · simp [ring5FaceTagOf]
    · simp [ring5FaceTagOf]
  have ht3b : ∀ i : Fin L,
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t3b i)
      let d1 : (ring5Graph hL).Dart := ⟨(.l3 (predOdd2 (by omega) i), .l4 i), Or.inl rfl⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l4 i, .l3 (even2 i)), Or.inr (Or.inl rfl)⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t3b i ∧ ring5FaceTagOf hL d1 = .t3b i ∧
        ring5FaceTagOf hL d2 = .t3b i := by
    intro i
    have hev : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
    have hdiv_e : (⟨(even2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [even2_val]; omega
    have hpo := predOdd2_eq_odd2_finPrev (by omega) i
    have hodd : (predOdd2 (by omega) i).1 % 2 ≠ 0 := by rw [hpo]; simp only [odd2_val]; omega
    have hdiv_p : (⟨(predOdd2 (by omega) i).1 / 2, by omega⟩ : Fin L) = finPrev (by omega) i := by
      apply Fin.ext
      change (predOdd2 (by omega) i).1 / 2 = (finPrev (by omega) i).1
      rw [hpo]; simp only [odd2_val]; omega
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t3b i)) =
        ⟨(.l3 (predOdd2 (by omega) i), .l4 i), Or.inl rfl⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 (predOdd2 (by omega) i))) (.l3 (even2 i)) = _
      simp [ring5Nbs_l3, hodd, hdiv_p, finNext_predOdd2, finNext_finPrev, listCycleNext_six]
    have h2 : (ring5FacePerm hL) ⟨(.l3 (predOdd2 (by omega) i), .l4 i), Or.inl rfl⟩ =
        ⟨(.l4 i, .l3 (even2 i)), Or.inr (Or.inl rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l4 i)) (.l3 (predOdd2 (by omega) i)) = _
      simp only [ring5Nbs_l4, listCycleNext_five]; simp
    have h3 : (ring5FacePerm hL) ⟨(.l4 i, .l3 (even2 i)), Or.inr (Or.inl rfl)⟩ =
        ring5FaceRep hL (.t3b i) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 (even2 i))) (.l4 i) = _
      simp [ring5Nbs_l3, ring5FaceRep, hev, hdiv_e, listCycleNext_five, predOdd2_eq_finPrev_even2]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t3b i), ?_, ?_⟩
    · simp [ring5FaceTagOf, predOdd2_eq_odd2_finPrev, (even2_ne_odd2 _ _).symm]
    · simp [ring5FaceTagOf, even2_ne_odd2]
  have ht3c : ∀ i : Fin L,
      let d0 : (ring5Graph hL).Dart := ring5FaceRep hL (.t3c i)
      let d1 : (ring5Graph hL).Dart :=
        ⟨(.l4 (finNext (by omega) i), .l3 (odd2 i)),
          Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩
      let d2 : (ring5Graph hL).Dart := ⟨(.l3 (odd2 i), .l4 i), Or.inr (Or.inr rfl)⟩
      (ring5FacePerm hL) d0 = d1 ∧ (ring5FacePerm hL) d1 = d2 ∧
        (ring5FacePerm hL) d2 = d0 ∧
        ring5FaceTagOf hL d0 = .t3c i ∧ ring5FaceTagOf hL d1 = .t3c i ∧
        ring5FaceTagOf hL d2 = .t3c i := by
    intro i
    have hodd : (odd2 i).1 % 2 ≠ 0 := by simp only [odd2_val]; omega
    have hdiv_o : (⟨(odd2 i).1 / 2, by omega⟩ : Fin L) = i := by
      apply Fin.ext; simp only [odd2_val]; omega
    have h1 : (ring5FacePerm hL) (ring5FaceRep hL (.t3c i)) =
        ⟨(.l4 (finNext (by omega) i), .l3 (odd2 i)),
          Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l4 (finNext (by omega) i))) (.l4 i) = _
      simp only [ring5Nbs_l4, listCycleNext_five]
      have hne : finNext (by omega) (finNext (by omega) i) ≠ i := fun h ↦
        finNext_ne_finPrev hL (finNext (by omega) i) (by rw [finPrev_finNext]; exact h)
      simp [hne, finPrev_finNext, predOdd2_eq_odd2_finPrev]
    have h2 : (ring5FacePerm hL)
        ⟨(.l4 (finNext (by omega) i), .l3 (odd2 i)),
          Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩ =
        ⟨(.l3 (odd2 i), .l4 i), Or.inr (Or.inr rfl)⟩ := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l3 (odd2 i))) (.l4 (finNext (by omega) i)) = _
      simp [ring5Nbs_l3, hodd, hdiv_o, listCycleNext_six]
    have h3 : (ring5FacePerm hL) ⟨(.l3 (odd2 i), .l4 i), Or.inr (Or.inr rfl)⟩ =
        ring5FaceRep hL (.t3c i) := by
      refine Dart.ext _ _ (Prod.ext rfl ?_)
      change listCycleNext (ring5Nbs hL (.l4 i)) (.l3 (odd2 i)) = _
      simp only [ring5Nbs_l4, ring5FaceRep, listCycleNext_five]
      have hne1 : predOdd2 (by omega) i ≠ odd2 i := by
        rw [predOdd2_eq_odd2_finPrev]
        exact fun h ↦ finNext_ne_self (by omega : 2 ≤ L) (finPrev (by omega) i)
          ((finNext_finPrev _ _).trans (odd2_injective h).symm)
      simp [hne1, even2_ne_odd2]
    refine ⟨h1, h2, h3, ring5FaceTagOf_rep hL (.t3c i), ?_, ?_⟩
    · simp only [ring5FaceTagOf]
      have hne1 : odd2 i ≠ odd2 (finNext (by omega) i) := fun h ↦
        finNext_ne_self (by omega : 2 ≤ L) i (odd2_injective h).symm
      have hne2 : odd2 i ≠ even2 (finNext (by omega) i) := (even2_ne_odd2 _ _).symm
      simp [hne1, hne2, finPrev_finNext]
    · simp only [ring5FaceTagOf]
      have hne1 : odd2 i ≠ even2 i := (even2_ne_odd2 _ _).symm
      have hne2 : odd2 i ≠ predOdd2 (by omega) i := by
        rw [predOdd2_eq_odd2_finPrev]
        exact fun h ↦ finNext_ne_self (by omega : 2 ≤ L) (finPrev (by omega) i)
          ((finNext_finPrev _ _).trans (odd2_injective h))
      simp [hne1, hne2]
  -- Dispatch every dart `(u, v)` to its face
  cases u with
  | l0 i =>
    cases v with
    | l0 i' =>
      rw [ring5Graph_adj_l0_l0] at hadj
      rcases hadj with rfl | rfl
      · have htag : ring5FaceTagOf hL ⟨(.l0 i, .l0 (finNext (by omega) i)), Or.inl rfl⟩ =
            .outer := by simp [ring5FaceTagOf]
        rw [htag, ring5FacePerm_outer]
        refine ⟨⟨(i.1 : ℤ), ?_⟩, by simp [ring5FaceTagOf]⟩
        dsimp only [ring5FaceRep]
        rw [zpow_natCast, ring5FacePerm_pow_outer]
        apply Dart.ext; simp [Nat.mod_eq_of_lt i.2]
      · have h0 := ht0a (finPrev (by omega) i)
        have heq : (⟨(.l0 i, .l0 (finPrev (by omega) i)), Or.inr rfl⟩ : (ring5Graph hL).Dart) =
            ring5FaceRep hL (.t0a (finPrev (by omega) i)) := by
          apply Dart.ext; simp [ring5FaceRep, finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl heq)
    | l1 j =>
      rw [ring5Graph_adj_l0_l1] at hadj
      rcases hadj with rfl | rfl | rfl
      · have h0 := ht0c i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl rfl)
      · have h0 := ht0b i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl rfl)
      · have h0 := ht0a i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl rfl))
    | l2 _ => exact False.elim hadj
    | l3 _ => exact False.elim hadj
    | l4 _ => exact False.elim hadj
  | l1 j =>
    cases v with
    | l0 i =>
      rw [ring5Graph_adj_l1_l0] at hadj
      rcases hadj with rfl | rfl | rfl
      · have h0 := ht0a (finPrev (by omega) i)
        have heq : (⟨(.l1 (predOdd2 (by omega) i), .l0 i), Or.inl rfl⟩ : (ring5Graph hL).Dart) =
            ⟨(.l1 (odd2 (finPrev (by omega) i)), .l0 (finNext (by omega) (finPrev (by omega) i))),
              Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩ := by
          apply Dart.ext; simp [predOdd2_eq_odd2_finPrev, finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr heq))
      · have h0 := ht0c i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
      · have h0 := ht0b i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
    | l1 j' =>
      rw [ring5Graph_adj_l1_l1] at hadj
      rcases hadj with rfl | rfl
      · rcases fin_two_mul_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have h0 := ht0b i
          have heq : (⟨(.l1 (even2 i), .l1 (finNext (by omega) (even2 i))), Or.inl rfl⟩ :
              (ring5Graph hL).Dart) =
              ⟨(.l1 (even2 i), .l1 (odd2 i)), Or.inl (finNext_even2 (by omega) i).symm⟩ := by
            apply Dart.ext; simp [finNext_even2 (by omega : 0 < L)]
          exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
            (Or.inr (Or.inl heq))
        · have h0 := ht0c (finNext (by omega) i)
          have heq : (⟨(.l1 (odd2 i), .l1 (finNext (by omega) (odd2 i))), Or.inl rfl⟩ :
              (ring5Graph hL).Dart) =
              ⟨(.l1 (predOdd2 (by omega) (finNext (by omega) i)),
                .l1 (even2 (finNext (by omega) i))),
                Or.inl (finNext_predOdd2 (by omega) (finNext (by omega) i)).symm⟩ := by
            apply Dart.ext
            simp [predOdd2_eq_odd2_finPrev, finPrev_finNext, finNext_odd2 (by omega : 0 < L)]
          exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
            (Or.inr (Or.inl heq))
      · have h0 := ht1a (finPrev (by omega) j)
        have heq : (⟨(.l1 j, .l1 (finPrev (by omega) j)), Or.inr rfl⟩ : (ring5Graph hL).Dart) =
            ring5FaceRep hL (.t1a (finPrev (by omega) j)) := by
          apply Dart.ext; simp [ring5FaceRep, finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl heq)
    | l2 k =>
      rw [ring5Graph_adj_l1_l2] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht1b k
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl rfl)
      · have h0 := ht1a j
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl rfl))
    | l3 _ => exact False.elim hadj
    | l4 _ => exact False.elim hadj
  | l2 k =>
    cases v with
    | l0 _ => exact False.elim hadj
    | l1 j =>
      rw [ring5Graph_adj_l2_l1] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht1a (finPrev (by omega) k)
        have heq : (⟨(.l2 k, .l1 k), Or.inl rfl⟩ : (ring5Graph hL).Dart) =
            ⟨(.l2 (finNext (by omega) (finPrev (by omega) k)),
              .l1 (finNext (by omega) (finPrev (by omega) k))), Or.inl rfl⟩ := by
          apply Dart.ext; simp [finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr heq))
      · have h0 := ht1b j
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
    | l2 k' =>
      rw [ring5Graph_adj_l2_l2] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht1b k
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl rfl))
      · have h0 := ht2a (finPrev (by omega) k)
        have heq : (⟨(.l2 k, .l2 (finPrev (by omega) k)), Or.inr rfl⟩ : (ring5Graph hL).Dart) =
            ring5FaceRep hL (.t2a (finPrev (by omega) k)) := by
          apply Dart.ext; simp [ring5FaceRep, finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl heq)
    | l3 j =>
      rw [ring5Graph_adj_l2_l3] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht2a k
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl rfl))
      · have h0 := ht2b j
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
    | l4 _ => exact False.elim hadj
  | l3 j =>
    cases v with
    | l0 _ => exact False.elim hadj
    | l1 _ => exact False.elim hadj
    | l2 k =>
      rw [ring5Graph_adj_l3_l2] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht2b (finPrev (by omega) k)
        have heq : (⟨(.l3 k, .l2 k), Or.inl rfl⟩ : (ring5Graph hL).Dart) =
            ⟨(.l3 (finNext (by omega) (finPrev (by omega) k)),
              .l2 (finNext (by omega) (finPrev (by omega) k))), Or.inl rfl⟩ := by
          apply Dart.ext; simp [finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl heq))
      · have h0 := ht2a j
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
    | l3 j' =>
      rw [ring5Graph_adj_l3_l3] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht2b j
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl rfl)
      · rcases fin_two_mul_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have h0 := ht3b i
          exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl rfl)
        · have h0 := ht3a i
          have heq : (⟨(.l3 (odd2 i), .l3 (finPrev (by omega) (odd2 i))), Or.inr rfl⟩ :
              (ring5Graph hL).Dart) = ring5FaceRep hL (.t3a i) := by
            apply Dart.ext; simp [ring5FaceRep, finPrev_odd2 (by omega : 0 < L)]
          exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl heq)
    | l4 i =>
      rw [ring5Graph_adj_l3_l4] at hadj
      rcases hadj with rfl | rfl | rfl
      · have h0 := ht3b i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl rfl))
      · have h0 := ht3a i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl rfl))
      · have h0 := ht3c i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
  | l4 i =>
    cases v with
    | l0 _ => exact False.elim hadj
    | l1 _ => exact False.elim hadj
    | l2 _ => exact False.elim hadj
    | l3 j =>
      rw [ring5Graph_adj_l4_l3] at hadj
      rcases hadj with rfl | rfl | rfl
      · have h0 := ht3c (finPrev (by omega) i)
        have heq : (⟨(.l4 i, .l3 (predOdd2 (by omega) i)), Or.inl rfl⟩ : (ring5Graph hL).Dart) =
            ⟨(.l4 (finNext (by omega) (finPrev (by omega) i)), .l3 (odd2 (finPrev (by omega) i))),
              Or.inl (by rw [predOdd2_eq_odd2_finPrev, finPrev_finNext])⟩ := by
          apply Dart.ext; simp [predOdd2_eq_odd2_finPrev, finNext_finPrev]
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inl heq))
      · have h0 := ht3b i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
      · have h0 := ht3a i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
          (Or.inr (Or.inr rfl))
    | l4 i' =>
      rw [ring5Graph_adj_l4_l4] at hadj
      rcases hadj with rfl | rfl
      · have h0 := ht3c i
        exact htri rfl h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 (Or.inl rfl)
      · have hne : finPrev (by omega) i ≠ finNext (by omega) i := fun h ↦
          finNext_ne_finPrev hL i h.symm
        have htag : ring5FaceTagOf hL ⟨(.l4 i, .l4 (finPrev (by omega) i)), Or.inr rfl⟩ =
            .inner := by simp [ring5FaceTagOf, hne]
        rw [htag]
        have hstep : (ring5FacePerm hL) ⟨(.l4 i, .l4 (finPrev (by omega) i)), Or.inr rfl⟩ =
            ⟨(.l4 (finPrev (by omega) i), .l4 (finPrev (by omega) (finPrev (by omega) i))),
              Or.inr rfl⟩ := by
          refine Dart.ext _ _ (Prod.ext rfl ?_)
          change listCycleNext (ring5Nbs hL (.l4 (finPrev (by omega) i))) (.l4 i) = _
          simp only [ring5Nbs_l4, listCycleNext_five]
          rw [finNext_finPrev]; simp
        have hiter : ∀ (a : Fin L), ∃ k : ℕ, (finPrev (by omega))^[k] ⟨0, by omega⟩ = a := by
          intro a
          refine ⟨(L - a.1) % L, ?_⟩
          have hval : ∀ m : ℕ, ((finPrev (by omega))^[m] (⟨0, by omega⟩ : Fin L)).1 =
              (L - m % L) % L := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [Function.iterate_succ_apply']
              simp only [finPrev_val]; rw [ih]
              by_cases hm0 : m % L = 0
              · have hm1 : (m + 1) % L = 1 := by
                  rw [Nat.add_mod, hm0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < L),
                    Nat.mod_eq_of_lt (by omega : 1 < L)]
                rw [hm0, Nat.sub_zero, Nat.mod_self, zero_add, hm1,
                  Nat.mod_eq_of_lt (by omega : L - 1 < L)]
              · have hm_lt : m % L < L := Nat.mod_lt _ (by omega)
                have hsub : (L - m % L) % L = L - m % L := Nat.mod_eq_of_lt (by omega)
                rw [hsub]
                by_cases hlast : m % L + 1 < L
                · have hm1 : (m + 1) % L = m % L + 1 := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlast]
                  rw [hm1, show L - m % L + L - 1 = (L - (m % L + 1)) + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L - (m % L + 1) < L)]
                · have hm1 : (m + 1) % L = 0 := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L),
                      show m % L + 1 = L by omega, Nat.mod_self]
                  rw [hm1, Nat.sub_zero, Nat.mod_self,
                    show L - m % L + L - 1 = L by omega, Nat.mod_self]
          apply Fin.ext; rw [hval]
          by_cases ha0 : a.1 = 0
          · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
          · have h1 : (L - a.1) % L = L - a.1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, h1, show L - (L - a.1) = a.1 by omega, Nat.mod_eq_of_lt a.2]
        obtain ⟨k, hk⟩ := hiter (finPrev (by omega) i)
        refine ⟨⟨(k : ℤ), ?_⟩, ?_⟩
        · rw [zpow_natCast, ring5Rot_inner_pow, hk]
          apply Dart.ext; simp [finNext_finPrev]
        · rw [hstep]
          have hne' : finPrev (by omega) (finPrev (by omega) i) ≠
              finNext (by omega) (finPrev (by omega) i) := fun h ↦
            finNext_ne_finPrev hL (finPrev (by omega) i) h.symm
          simp [ring5FaceTagOf, hne']

/-- `ring5Graph hL` is connected for all `L ≥ 3`. -/
theorem ring5Graph_connected {L : ℕ} (hL : 3 ≤ L) : (ring5Graph hL).Connected := by
  have hcyc : ∀ (n : ℕ) (hn : 0 < n) (f : Fin n → Ring5V L),
      (∀ i : Fin n, (ring5Graph hL).Adj (f i) (f (finNext hn i))) →
      ∀ i : Fin n, (ring5Graph hL).Reachable (f ⟨0, hn⟩) (f i) := by
    intro n hn f hadj i
    have hstep : ∀ k : ℕ, (hk : k < n) → (ring5Graph hL).Reachable (f ⟨0, hn⟩) (f ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; exact .rfl
      | succ k ih =>
        intro hk
        have hnext : finNext hn ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hk)
        exact (ih (by omega)).trans (hnext ▸ (hadj ⟨k, by omega⟩).reachable)
    exact hstep i.1 i.2
  have h0 : ∀ i : Fin L, (ring5Graph hL).Reachable (.l0 ⟨0, by omega⟩) (.l0 i) :=
    hcyc L (by omega) Ring5V.l0 fun _ ↦ Or.inl rfl
  have h1 : ∀ j : Fin (2 * L), (ring5Graph hL).Reachable (.l1 ⟨0, by omega⟩) (.l1 j) :=
    hcyc (2 * L) (by omega) Ring5V.l1 fun _ ↦ Or.inl rfl
  have h2 : ∀ j : Fin (2 * L), (ring5Graph hL).Reachable (.l2 ⟨0, by omega⟩) (.l2 j) :=
    hcyc (2 * L) (by omega) Ring5V.l2 fun _ ↦ Or.inl rfl
  have h3 : ∀ j : Fin (2 * L), (ring5Graph hL).Reachable (.l3 ⟨0, by omega⟩) (.l3 j) :=
    hcyc (2 * L) (by omega) Ring5V.l3 fun _ ↦ Or.inl rfl
  have h4 : ∀ i : Fin L, (ring5Graph hL).Reachable (.l4 ⟨0, by omega⟩) (.l4 i) :=
    hcyc L (by omega) Ring5V.l4 fun _ ↦ Or.inl rfl
  have h01 : (ring5Graph hL).Reachable (.l0 ⟨0, by omega⟩) (.l1 ⟨0, by omega⟩) :=
    Adj.reachable (Or.inr (Or.inl rfl))
  have h12 : (ring5Graph hL).Reachable (.l1 ⟨0, by omega⟩) (.l2 ⟨0, by omega⟩) :=
    Adj.reachable (Or.inl rfl)
  have h23 : (ring5Graph hL).Reachable (.l2 ⟨0, by omega⟩) (.l3 ⟨0, by omega⟩) :=
    Adj.reachable (Or.inl rfl)
  have h34 : (ring5Graph hL).Reachable (.l3 ⟨0, by omega⟩) (.l4 ⟨0, by omega⟩) :=
    Adj.reachable (Or.inr (Or.inl rfl))
  have hall : ∀ v : Ring5V L, (ring5Graph hL).Reachable (.l0 ⟨0, by omega⟩) v := by
    rintro (i | j | j | j | i)
    · exact h0 i
    · exact h01.trans (h1 j)
    · exact (h01.trans h12).trans (h2 j)
    · exact ((h01.trans h12).trans h23).trans (h3 j)
    · exact (((h01.trans h12).trans h23).trans h34).trans (h4 i)
  exact @Connected.mk _ _ (fun u v ↦ (hall u).symm.trans (hall v)) ⟨.l0 ⟨0, by omega⟩⟩

private lemma card_dart_ring5Graph {L : ℕ} (hL : 3 ≤ L) :
    Nat.card (ring5Graph hL).Dart = 44 * L := by
  have hdeg : ∀ v : Ring5V L, (ring5Graph hL).degree v = (ring5Nbs hL v).length := by
    intro v
    have hfin : (ring5Graph hL).neighborFinset v = (ring5Nbs hL v).toFinset := by
      ext w; simp [ring5Nbs_mem_iff]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin,
      List.toFinset_card_of_nodup (ring5Nbs_nodup hL v)]
  have hsum : ∑ v : Ring5V L, (ring5Graph hL).degree v = 44 * L := by
    simp_rw [hdeg]
    rw [Fintype.sum_equiv (ring5VEquiv L) _
      (fun x ↦ (ring5Nbs hL ((ring5VEquiv L).symm x)).length) (fun x ↦ by simp)]
    simp only [Fintype.sum_sum_type, ring5VEquiv_symm_inl, ring5VEquiv_symm_inr_inl,
      ring5VEquiv_symm_inr_inr_inl, ring5VEquiv_symm_inr_inr_inr_inl,
      ring5VEquiv_symm_inr_inr_inr_inr]
    have h0 : ∑ i : Fin L, (ring5Nbs hL (.l0 i)).length = 5 * L := by
      simp [ring5Nbs_l0]; omega
    have h4 : ∑ i : Fin L, (ring5Nbs hL (.l4 i)).length = 5 * L := by
      simp [ring5Nbs_l4]; omega
    have h2 : ∑ j : Fin (2 * L), (ring5Nbs hL (.l2 j)).length = 12 * L := by
      simp [ring5Nbs_l2]; omega
    have h13 : ∀ f : Fin (2 * L) → ℕ,
        (∀ j, f j = if j.1 % 2 = 0 then 5 else 6) → ∑ j : Fin (2 * L), f j = 11 * L := by
      intro f hf
      let e : Fin L ⊕ Fin L ≃ Fin (2 * L) :=
        { toFun := Sum.elim even2 odd2
          invFun := fun j ↦ if j.1 % 2 = 0 then .inl ⟨j.1 / 2, by omega⟩
            else .inr ⟨j.1 / 2, by omega⟩
          left_inv := fun x ↦ by
            cases x with
            | inl i =>
              have h : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
              simp only [Sum.elim_inl, h, ↓reduceIte]
              congr 1; apply Fin.ext; simp only [even2_val]; omega
            | inr i =>
              have h : (odd2 i).1 % 2 ≠ 0 := by simp only [odd2_val]; omega
              simp only [Sum.elim_inr, h, ↓reduceIte]
              congr 1; apply Fin.ext; simp only [odd2_val]; omega
          right_inv := fun j ↦ by
            dsimp; split_ifs with h
            · apply Fin.ext; simp only [Sum.elim_inl, even2_val]; omega
            · apply Fin.ext; simp only [Sum.elim_inr, odd2_val]; omega }
      rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
      have ha : ∑ i : Fin L, f (even2 i) = 5 * L := by
        have hfe : ∀ i : Fin L, f (even2 i) = 5 := fun i ↦ by
          rw [hf]; have h0 : (even2 i).1 % 2 = 0 := by simp only [even2_val]; omega
          simp [h0]
        simp [hfe]; omega
      have hb : ∑ i : Fin L, f (odd2 i) = 6 * L := by
        have hfo : ∀ i : Fin L, f (odd2 i) = 6 := fun i ↦ by
          rw [hf]; have h1 : (odd2 i).1 % 2 ≠ 0 := by simp only [odd2_val]; omega
          simp [h1]
        simp [hfo]; omega
      change (∑ i : Fin L, f (even2 i)) + (∑ i : Fin L, f (odd2 i)) = 11 * L
      rw [ha, hb]; omega
    have h1 : ∑ j : Fin (2 * L), (ring5Nbs hL (.l1 j)).length = 11 * L :=
      h13 _ fun j ↦ by simp only [ring5Nbs_l1]; split_ifs <;> rfl
    have h3 : ∑ j : Fin (2 * L), (ring5Nbs hL (.l3 j)).length = 11 * L :=
      h13 _ fun j ↦ by simp only [ring5Nbs_l3]; split_ifs <;> rfl
    rw [h0, h1, h2, h3, h4]; omega
  let eDart : (ring5Graph hL).Dart ≃ (v : Ring5V L) × (ring5Graph hL).neighborSet v :=
    { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      invFun := fun ⟨v, ⟨w, h⟩⟩ ↦ ⟨(v, w), h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eDart, Fintype.card_sigma]
  have hcard_nb : ∀ v : Ring5V L,
      Fintype.card ((ring5Graph hL).neighborSet v) = (ring5Graph hL).degree v := fun v ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
  simp_rw [hcard_nb]
  exact hsum

/-- **Genus-0 Planar Map on `ring5Graph L`**: `ring5RotPerm hL` satisfies Euler's dart formula
`8L + 22L + (14L + 2) = 44L + 2`, yielding a `SimpleGraph.PlanarMap (ring5Graph hL)`. -/
@[expose]
def ring5PlanarMap {L : ℕ} (hL : 3 ≤ L) : PlanarMap (ring5Graph hL) where
  rot := ring5RotPerm hL
  rot_fst := ring5RotPerm_fst hL
  sameCycle_of_fst_eq := fun _ _ h ↦ ring5RotPerm_sameCycle hL h
  euler_eq_two := by
    have hV : Fintype.card (Ring5V L) = 8 * L := card_ring5V L
    have hD : Nat.card (ring5Graph hL).Dart = 44 * L := card_dart_ring5Graph hL
    have hOrbRot : TauCeti.orbitCount (ring5RotPerm hL) = 8 * L := by
      rw [← hV, TauCeti.orbitCount_def]
      have hfst_zpow : ∀ (k : ℤ) (d : (ring5Graph hL).Dart),
          (((ring5RotPerm hL) ^ k) d).fst = d.fst := by
        intro k
        refine Int.induction_on k (fun d ↦ by simp) ?_ ?_
        · intro n ih d
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
        · intro n ih d
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
          simpa using (ring5RotPerm_fst hL ((ring5RotPerm hL)⁻¹ d)).symm
      let φ : Quotient (Equiv.Perm.SameCycle.setoid (ring5RotPerm hL)) → Ring5V L :=
        Quotient.lift (fun d ↦ d.fst) fun _ _ ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
      have hinj : Function.Injective φ := by
        intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        exact Quotient.sound (ring5RotPerm_sameCycle hL hq)
      have hsurj : Function.Surjective φ := by
        intro v
        have hadj : ∃ w, (ring5Graph hL).Adj v w := by
          cases v with
          | l0 i => exact ⟨.l0 (finNext (by omega) i), Or.inl rfl⟩
          | l1 j => exact ⟨.l1 (finNext (by omega) j), Or.inl rfl⟩
          | l2 j => exact ⟨.l2 (finNext (by omega) j), Or.inl rfl⟩
          | l3 j => exact ⟨.l3 (finNext (by omega) j), Or.inl rfl⟩
          | l4 i => exact ⟨.l4 (finNext (by omega) i), Or.inl rfl⟩
        rcases hadj with ⟨w, hvw⟩
        exact ⟨⟦⟨(v, w), hvw⟩⟧, rfl⟩
      rw [Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]
    have hOrbSymm : TauCeti.orbitCount (ring5Graph hL).dartSymmPerm = 22 * L := by
      have h2 := (ring5Graph hL).isPerfectMatching_dartSymmPerm.two_mul_orbitCount
      omega
    have hOrbFace : TauCeti.orbitCount (ring5FacePerm hL) = 14 * L + 2 := by
      rw [TauCeti.orbitCount_def, ← natCard_ring5FaceTag L]
      refine Nat.card_congr ?_
      have hconst : ∀ d₁ d₂ : (ring5Graph hL).Dart,
          (ring5FacePerm hL).SameCycle d₁ d₂ →
            ring5FaceTagOf hL d₁ = ring5FaceTagOf hL d₂ := by
        intro d₁ d₂ hsc
        obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
        clear hsc
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, (ring5_dart_mem_orbit_rep hL _).2, ih]
      refine
        { toFun := Quotient.lift (ring5FaceTagOf hL) hconst
          invFun := fun t ↦ ⟦ring5FaceRep hL t⟧
          left_inv := fun q ↦ Quotient.inductionOn q fun d ↦
            Quotient.sound (ring5_dart_mem_orbit_rep hL d).1
          right_inv := fun t ↦ ring5FaceTagOf_rep hL t }
    have hOrbSwap :
        TauCeti.orbitCount ((ring5Graph hL).dartSymmPerm * ring5RotPerm hL) =
          TauCeti.orbitCount (ring5FacePerm hL) := by
      have hconj :
          ((ring5RotPerm hL).permCongr ((ring5Graph hL).dartSymmPerm * ring5RotPerm hL)) =
            ring5FacePerm hL := by
        apply Equiv.ext; intro d
        simp [ring5FacePerm_eq]
      rw [← hconj, Equiv.orbitCount_permCongr]
    rw [hOrbRot, hOrbSymm, hOrbSwap, hOrbFace, hD]
    omega

/-- The face permutation of `ring5PlanarMap hL` is `ring5FacePerm hL`. -/
theorem ring5PlanarMap_facePerm {L : ℕ} (hL : 3 ≤ L) :
    (ring5PlanarMap hL).facePerm = ring5FacePerm hL :=
  rfl

end Papers.arxiv_2607_13677
