module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2608_24081.DeterminantStrongPlanar

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Strong Two-Term Determinant-Power Inequality and Counterexamples

This module formalizes Section 3.1 and Theorem `thm:determinant-ineq-2` of
*Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`),
re-exporting `rpow_eq_const_mul_integral_one_sub_cos`, `determinantRatio_strong_finTwo`, and
`strongDeterminantQuestion_finTwo` from `Papers.arxiv_2608_24081.DeterminantStrongPlanar`:

1. **Three-dimensional counterexamples (`counterexample_finThree_gt_one`,
   `counterexample_finThree_le_one`)**: explicit 8-vector families in $\mathbb{R}^3$ violating the
   strong two-term determinant-power inequality for $1 < p < 2$ and $0 < p \le 1$, respectively.
2. **Higher-dimensional lift (`exists_determinantRatio_strong_counterexample`)**: lifting to every
   dimension $n \ge 3$ via `insert_one_basisLast_num_den` and `insert_two_basisLast_num_den`.
3. **Complete characterization (`strongDeterminantQuestion_iff_dim_eq_two`)**: for $0 < p < 2$ and
   $n \ge 2$, `StrongDeterminantQuestion p n ↔ n = 2`.

## Main declarations

- `Papers.arxiv_2608_24081.exists_determinantRatio_strong_counterexample`
- `Papers.arxiv_2608_24081.not_strongDeterminantQuestion_of_three_le`
- `Papers.arxiv_2608_24081.strongDeterminantQuestion_iff_dim_eq_two`

## Source correspondence

- Lemma `lem:laplace` and affirmative planar part of `thm:determinant-ineq-2`: re-exported from
  `Papers.arxiv_2608_24081.DeterminantStrongPlanar`.
- Negative higher-dimensional part of `thm:determinant-ineq-2` (L266–269, L1212–1273):
  `exists_determinantRatio_strong_counterexample`, `not_strongDeterminantQuestion_of_three_le`,
  `strongDeterminantQuestion_iff_dim_eq_two`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Module Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_24081

section ComputableCounterexampleData

private def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private def allPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y ↦ (x, y)) ++ allPairs xs

private def allTriples {α : Type*} : List α → List (α × α × α)
  | [] => []
  | x :: xs => (allPairs xs).map (fun yz ↦ (x, yz.1, yz.2)) ++ allTriples xs

private def triples8 : List (Fin 8 × Fin 8 × Fin 8) := allTriples fin8List

private def pairs8 : List (Fin 8 × Fin 8) := allPairs fin8List

private def inSlice8 (a b : ℕ) (i : Fin 8) : Bool :=
  decide (a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b)

private def colGtOne (i : Fin 8) : ℤ × ℤ × ℤ :=
  match i.1 with
  | 0 => (1, 0, 1) | 1 => (0, 1, 1) | 2 => (1, 0, -1) | 3 => (0, 1, -1)
  | 4 => (-1, -1, -1) | 5 => (-1, -1, 1) | 6 => (-1, 0, -1) | _ => (-1, 0, 1)

private def colLeOne (i : Fin 8) : ℤ × ℤ × ℤ :=
  match i.1 with
  | 0 => (1, 0, 3) | 1 => (2, 0, -1) | 2 => (2, -2, 0) | 3 => (1, -1, 3)
  | 4 => (2, 0, -1) | 5 => (1, 0, 3) | 6 => (0, 1, 3) | _ => (0, 2, -1)

private def det3Col (C : Fin 8 → ℤ × ℤ × ℤ) (i j k : Fin 8) : ℤ :=
  let (x₁, y₁, z₁) := C i
  let (x₂, y₂, z₂) := C j
  let (x₃, y₃, z₃) := C k
  x₁ * (y₂ * z₃ - y₃ * z₂) - x₂ * (y₁ * z₃ - y₃ * z₁) + x₃ * (y₁ * z₂ - y₂ * z₁)

private def det2Col (C : Fin 8 → ℤ × ℤ × ℤ) (i j : Fin 8) : ℤ :=
  let (x₁, y₁, _) := C i
  let (x₂, y₂, _) := C j
  x₁ * y₂ - x₂ * y₁

end ComputableCounterexampleData

noncomputable section

section HigherDimCounterexamples

private def vecOfCol (C : Fin 8 → ℤ × ℤ × ℤ) (j : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(C j).1, (C j).2.1, (C j).2.2]

private def listEvalPow (L : List (ℕ × ℕ)) (p : ℝ) : ℝ :=
  (L.map fun cb ↦ (cb.1 : ℝ) * (cb.2 : ℝ) ^ p).sum

private lemma sum_eq_listEvalPow (S : List ℕ) (f : ℕ → ℕ) (L : List (ℕ × ℕ))
    (hL : S.filterMap (fun d ↦ if f d = 0 then none else some (f d, d)) = L) (p : ℝ) :
    (S.map fun d ↦ (f d : ℝ) * (d : ℝ) ^ p).sum = listEvalPow L p := by
  rw [← hL, listEvalPow]
  induction S generalizing L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
    split_ifs with hfd <;> simp [hfd, ih _ rfl]

private lemma sum_list_nodup_indicator {α : Type*} [DecidableEq α] (S : List α) (hnd : S.Nodup)
    (a : α) (ha : a ∈ S) (g : α → ℝ) :
    (S.map fun d ↦ if a = d then g d else 0).sum = g a := by
  induction S with
  | nil => simp at ha
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | had
    · have hzero : (ds.map fun x ↦ if a = x then g x else 0).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          split_ifs with h
          · exact absurd (h ▸ hx) hnd.1
          · rfl
      simp [hzero]
    · split_ifs with h
      · exact absurd (h ▸ had) hnd.1
      · rw [zero_add]; exact ih hnd.2 had

private lemma sum_list_fiber {α : Type*} (L : List α) (P : α → Bool) (f : α → ℕ) (S : List ℕ)
    (hnd : S.Nodup) (hS : ∀ x ∈ L, f x ∈ S) (p : ℝ) :
    ((L.filter P).map fun x ↦ (f x : ℝ) ^ p).sum =
      (S.map fun d ↦
        (((L.filter fun x ↦ P x && decide (f x = d)).length : ℝ) * (d : ℝ) ^ p)).sum := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero,
      zero_mul]
    exact (List.sum_eq_zero fun y hy ↦ by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl).symm
  | cons x xs ih =>
    have ih' := ih fun z hz ↦ hS z (List.mem_cons_of_mem x hz)
    cases hPx : P x
    · simp [hPx, ih']
    · have hstep : (S.map fun d ↦
          ((((x :: xs).filter fun z ↦ P z && decide (f z = d)).length : ℝ) * (d : ℝ) ^ p)).sum =
          (S.map fun d ↦ if f x = d then (d : ℝ) ^ p else 0).sum +
          (S.map fun d ↦
            (((xs.filter fun z ↦ P z && decide (f z = d)).length : ℝ) * (d : ℝ) ^ p)).sum := by
        rw [← List.sum_map_add]; refine congrArg List.sum (List.map_congr_left fun d _ ↦ ?_)
        by_cases hfd : f x = d
        · simp [hPx, hfd, add_mul]; ring
        · simp [hPx, hfd]
      rw [hstep,
        sum_list_nodup_indicator S hnd (f x) (hS x List.mem_cons_self) (fun d ↦ (d : ℝ) ^ p)]
      simp only [List.filter_cons, hPx, ↓reduceIte, List.map_cons, List.sum_cons, ih']

private lemma sum_powersetCard_fin8_list {α : Type*} (L : List α) (hndL : L.Nodup)
    (toSet : α → Finset (Fin 8)) (inSlice : ℕ → ℕ → α → Bool) (k : ℕ) (φ : Finset (Fin 8) → ℝ)
    (val : α → ℕ)
    (hmap_mem : ∀ a b t, t ∈ L → inSlice a b t = true →
      toSet t ∈ (indexSlice 8 a b).powersetCard k)
    (hinj : ∀ t₁ ∈ L, ∀ t₂ ∈ L, toSet t₁ = toSet t₂ → t₁ = t₂)
    (hsurj : ∀ a b, ∀ M ∈ (indexSlice 8 a b).powersetCard k,
      ∃ t ∈ L, inSlice a b t = true ∧ toSet t = M)
    (hval : ∀ t ∈ L, φ (toSet t) = (val t : ℝ))
    (S : List ℕ) (hndS : S.Nodup) (hS : ∀ t ∈ L, val t ∈ S) (p : ℝ) (a b : ℕ) :
    (∑ M ∈ (indexSlice 8 a b).powersetCard k, (φ M) ^ p) =
      (S.map fun d ↦ (((L.filter fun t ↦ inSlice a b t && decide (val t = d)).length : ℝ) *
        (d : ℝ) ^ p)).sum := by
  classical
  rw [show (∑ M ∈ (indexSlice 8 a b).powersetCard k, (φ M) ^ p) =
      ((L.filter (inSlice a b)).map fun t ↦ (val t : ℝ) ^ p).sum from by
    rw [← List.sum_toFinset _ (hndL.filter (inSlice a b))]
    refine (Finset.sum_nbij toSet
      (fun t ht ↦ by
        simp only [List.mem_toFinset, List.mem_filter] at ht
        exact Finset.mem_coe.mpr (hmap_mem a b t ht.1 ht.2))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ht₁ ht₂
        exact hinj t₁ ht₁.1 t₂ ht₂.1 heq)
      (fun M hM ↦ by
        obtain ⟨t, htL, htP, hteq⟩ := hsurj a b M (Finset.mem_coe.mp hM)
        exact ⟨t, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨htL, htP⟩)),
          hteq⟩)
      (fun t ht ↦ by
        simp only [List.mem_toFinset, List.mem_filter] at ht
        rw [hval t ht.1])).symm,
    sum_list_fiber L (inSlice a b) val S hndS hS p]

private lemma sum_powersetCard_dite_rpow {α : Type*} (I : Finset α) (k : ℕ)
    (f : ∀ M : Finset α, M.card = k → ℝ) (p : ℝ) :
    (∑ M ∈ I.powersetCard k, if hM : M.card = k then (f M hM) ^ p else 0) =
      ∑ M ∈ I.powersetCard k, (if hM : M.card = k then f M hM else 0) ^ p :=
  Finset.sum_congr rfl fun M hM ↦ by
    have hcard := (Finset.mem_powersetCard.mp hM).2
    rw [dite_eq_left_of_eq_true (eq_true hcard), dite_eq_left_of_eq_true (eq_true hcard)]

private lemma triples8_sorted : ∀ t ∈ triples8, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  have h : (triples8.all fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp h t ht)

private lemma pairs8_sorted : ∀ t ∈ pairs8, t.1 < t.2 := by
  have h : (pairs8.all fun t ↦ decide (t.1 < t.2)) = true := by decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp h t ht)

private lemma mem_triples8_of_lt : ∀ a b c : Fin 8, a < b → b < c → (a, b, c) ∈ triples8 := by
  have h : (fin8List.all fun a ↦ fin8List.all fun b ↦ fin8List.all fun c ↦
      !(decide (a < b) && decide (b < c)) || triples8.contains (a, b, c)) = true := by decide
  intro a b c hab hbc
  have h1 := List.all_eq_true.mp h a (by fin_cases a <;> decide)
  have h2 := List.all_eq_true.mp h1 b (by fin_cases b <;> decide)
  have h3 := List.all_eq_true.mp h2 c (by fin_cases c <;> decide)
  simp only [hab, hbc, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

private lemma mem_pairs8_of_lt : ∀ a b : Fin 8, a < b → (a, b) ∈ pairs8 := by
  have h : (fin8List.all fun a ↦ fin8List.all fun b ↦
      !decide (a < b) || pairs8.contains (a, b)) = true := by decide
  intro a b hab
  have h1 := List.all_eq_true.mp h a (by fin_cases a <;> decide)
  have h2 := List.all_eq_true.mp h1 b (by fin_cases b <;> decide)
  simp only [hab, decide_true, Bool.not_true, Bool.false_or] at h2
  exact List.contains_iff_mem.mp h2

private lemma determinantNum_vecOfCol_eq_sum (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ)
    (hnd : S.Nodup) (hS : ∀ t ∈ triples8, Int.natAbs (det3Col C t.1 t.2.1 t.2.2) ∈ S)
    (p : ℝ) (a b : ℕ) :
    determinantNum (vecOfCol C) p (indexSlice 8 a b) =
      (S.map fun d ↦ (((triples8.filter fun t ↦
        (inSlice8 a b t.1 && inSlice8 a b t.2.1 && inSlice8 a b t.2.2) &&
          decide (Int.natAbs (det3Col C t.1 t.2.1 t.2.2) = d)).length : ℝ) *
        (d : ℝ) ^ p)).sum := by
  rw [determinantNum_def, sum_powersetCard_dite_rpow]
  refine sum_powersetCard_fin8_list triples8 (by decide)
    (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 8)))
    (fun a b t ↦ inSlice8 a b t.1 && inSlice8 a b t.2.1 && inSlice8 a b t.2.2)
    3 _ (fun t ↦ Int.natAbs (det3Col C t.1 t.2.1 t.2.2)) ?_ ?_ ?_ ?_ S hnd hS p a b
  · intro a b t ht hP
    simp only [inSlice8, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.1)
      (Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.2)
        (Finset.singleton_subset_iff.mpr (mem_indexSlice_iff.mpr hP.2))),
      tripleFin_card (triples8_sorted t ht)⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ha, hb, hc⟩ := tripleFin_inj (triples8_sorted t₁ ht₁) (triples8_sorted t₂ ht₂) heq
    rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩; simp_all
  · intro a b M hM
    rw [Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
    have hlt : emb 0 < emb 1 ∧ emb 1 < emb 2 :=
      ⟨emb.strictMono (by decide), emb.strictMono (by decide)⟩
    refine ⟨(emb 0, emb 1, emb 2), mem_triples8_of_lt _ _ _ hlt.1 hlt.2, ?_,
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
        (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 1)
          (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 2))))
        (by rw [hM.2, tripleFin_card hlt])⟩
    simp only [inSlice8, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 0)),
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 1))⟩,
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 2))⟩
  · intro t ht
    have hlt := triples8_sorted t ht; have hcard := tripleFin_card hlt
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    have hord :
        ({t.1, t.2.1, t.2.2} : Finset (Fin 8)).orderEmbOfFin hcard = ![t.1, t.2.1, t.2.2] :=
      (Finset.orderEmbOfFin_unique (s := ({t.1, t.2.1, t.2.2} : Finset (Fin 8))) (h := hcard)
        (f := ![t.1, t.2.1, t.2.2]) (fun r ↦ by fin_cases r <;> simp)
        (fun r₁ r₂ hr ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [hlt.1.trans hlt.2])).symm
    have hw : (fun r : Fin 3 ↦
        vecOfCol C (({t.1, t.2.1, t.2.2} : Finset (Fin 8)).orderEmbOfFin hcard r)) =
        ![vecOfCol C t.1, vecOfCol C t.2.1, vecOfCol C t.2.2] := by
      ext r; rw [hord]; fin_cases r <;> rfl
    rw [hw, fullAbsDet_def, show (Matrix.of fun i j : Fin 3 ↦
        (![vecOfCol C t.1, vecOfCol C t.2.1, vecOfCol C t.2.2] j) i).det =
        (det3Col C t.1 t.2.1 t.2.2 : ℝ) by
      rw [Matrix.det_fin_three]
      dsimp only [Matrix.of_apply, vecOfCol, det3Col, WithLp.ofLp_toLp]; push_cast; ring,
      ← Int.cast_abs, Int.abs_eq_natAbs]; rfl

private lemma determinantDen_vecOfCol_eq_sum (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ)
    (hnd : S.Nodup) (hS : ∀ t ∈ pairs8, Int.natAbs (det2Col C t.1 t.2) ∈ S)
    (p : ℝ) (a b : ℕ) :
    determinantDen (vecOfCol C) (EuclideanSpace.single 2 1) p (indexSlice 8 a b) =
      (S.map fun d ↦ (((pairs8.filter fun t ↦
        (inSlice8 a b t.1 && inSlice8 a b t.2) &&
          decide (Int.natAbs (det2Col C t.1 t.2) = d)).length : ℝ) * (d : ℝ) ^ p)).sum := by
  rw [determinantDen_def]; simp only [show 3 - 1 = 2 from rfl, sum_powersetCard_dite_rpow]
  refine sum_powersetCard_fin8_list pairs8 (by decide)
    (fun t ↦ ({t.1, t.2} : Finset (Fin 8))) (fun a b t ↦ inSlice8 a b t.1 && inSlice8 a b t.2)
    2 _ (fun t ↦ Int.natAbs (det2Col C t.1 t.2)) ?_ ?_ ?_ ?_ S hnd hS p a b
  · intro a b t ht hP
    simp only [inSlice8, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_indexSlice_iff.mpr hP.1)
      (Finset.singleton_subset_iff.mpr (mem_indexSlice_iff.mpr hP.2)),
      Finset.card_pair (pairs8_sorted t ht).ne⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ha, hb⟩ := pairFin_inj (pairs8_sorted t₁ ht₁) (pairs8_sorted t₂ ht₂) heq
    exact Prod.ext ha hb
  · intro a b M hM
    rw [Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
    have hlt : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
    refine ⟨(emb 0, emb 1), mem_pairs8_of_lt _ _ hlt, ?_,
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
        (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 1)))
        (by rw [hM.2, Finset.card_pair hlt.ne])⟩
    simp only [inSlice8, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 0)),
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 1))⟩
  · intro t ht
    have h12 := pairs8_sorted t ht
    have hcard : ({t.1, t.2} : Finset (Fin 8)).card = 2 := Finset.card_pair h12.ne
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    have hw :
        (fun k : Fin 2 ↦ vecOfCol C (({t.1, t.2} : Finset (Fin 8)).orderEmbOfFin hcard k)) =
        ![vecOfCol C t.1, vecOfCol C t.2] := by
      ext k; rw [orderEmbOfFin_pair h12 hcard]; fin_cases k <;> rfl
    rw [hw, projAbsDet_eq_fullAbsDet_snoc (by omega)
      (by simp : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1), fullAbsDet_def]
    simp only [Fin.cast_refl, id_eq]
    have hdet : (Matrix.of fun i j : Fin 3 ↦
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) ![vecOfCol C t.1, vecOfCol C t.2]
          (EuclideanSpace.single (2 : Fin 3) 1) j) i).det = (det2Col C t.1 t.2 : ℝ) := by
      rw [Matrix.det_fin_three]
      dsimp only [Matrix.of_apply, Fin.snoc, Fin.cast_refl, id_eq, vecOfCol, det2Col,
        WithLp.ofLp_toLp, EuclideanSpace.single, Pi.single_apply]
      norm_num
    rw [hdet, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl

private def histTriples (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  S.filterMap fun d ↦
    let c := (triples8.filter fun t ↦
      (inSlice8 a b t.1 && inSlice8 a b t.2.1 && inSlice8 a b t.2.2) &&
        decide (Int.natAbs (det3Col C t.1 t.2.1 t.2.2) = d)).length
    if c = 0 then none else some (c, d)

private def histPairs (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  S.filterMap fun d ↦
    let c := (pairs8.filter fun t ↦
      (inSlice8 a b t.1 && inSlice8 a b t.2) &&
        decide (Int.natAbs (det2Col C t.1 t.2) = d)).length
    if c = 0 then none else some (c, d)

private lemma num_vecOfCol_eq (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ) (hnd : S.Nodup)
    (hS : ∀ t ∈ triples8, Int.natAbs (det3Col C t.1 t.2.1 t.2.2) ∈ S) (p : ℝ) (a b : ℕ)
    (L : List (ℕ × ℕ)) (hL : histTriples C S a b = L) :
    determinantNum (vecOfCol C) p (indexSlice 8 a b) = listEvalPow L p := by
  rw [determinantNum_vecOfCol_eq_sum C S hnd hS, sum_eq_listEvalPow _ _ _ hL]

private lemma den_vecOfCol_eq (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ) (hnd : S.Nodup)
    (hS : ∀ t ∈ pairs8, Int.natAbs (det2Col C t.1 t.2) ∈ S) (p : ℝ) (a b : ℕ)
    (L : List (ℕ × ℕ)) (hL : histPairs C S a b = L) :
    determinantDen (vecOfCol C) (EuclideanSpace.single 2 1) p (indexSlice 8 a b) =
      listEvalPow L p := by
  rw [determinantDen_vecOfCol_eq_sum C S hnd hS, sum_eq_listEvalPow _ _ _ hL]

private lemma triples_col_mem (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ)
    (hall : (triples8.all fun t ↦
      S.contains (Int.natAbs (det3Col C t.1 t.2.1 t.2.2))) = true) :
    ∀ t ∈ triples8, Int.natAbs (det3Col C t.1 t.2.1 t.2.2) ∈ S :=
  fun t ht ↦ List.contains_iff_mem.mp (List.all_eq_true.mp hall t ht)

private lemma pairs_col_mem (C : Fin 8 → ℤ × ℤ × ℤ) (S : List ℕ)
    (hall : (pairs8.all fun t ↦ S.contains (Int.natAbs (det2Col C t.1 t.2))) = true) :
    ∀ t ∈ pairs8, Int.natAbs (det2Col C t.1 t.2) ∈ S :=
  fun t ht ↦ List.contains_iff_mem.mp (List.all_eq_true.mp hall t ht)

private lemma counterexample_finThree_gt_one {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
    let U := vecOfCol colGtOne; let v := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    0 < determinantDen U v p (indexSlice 8 1 4) ∧ 0 < determinantDen U v p (indexSlice 8 5 8) ∧
    determinantRatio U v p 1 8 < determinantRatio U v p 1 4 + determinantRatio U v p 5 8 := by
  intro U v; have hp₀ : (0 : ℝ) < p := by linarith
  have hS3 := triples_col_mem colGtOne [0, 1, 2, 3] (by decide)
  have hS2 := pairs_col_mem colGtOne [0, 1] (by decide)
  have hnum14 : determinantNum U p (indexSlice 8 1 4) = 4 * (2 : ℝ) ^ p := by
    rw [num_vecOfCol_eq colGtOne _ (by decide) hS3 p 1 4 [(4, 2)] (by decide)]; simp [listEvalPow]
  have hnum58 : determinantNum U p (indexSlice 8 5 8) = 4 * (2 : ℝ) ^ p := by
    rw [num_vecOfCol_eq colGtOne _ (by decide) hS3 p 5 8 [(4, 2)] (by decide)]; simp [listEvalPow]
  have hnum18 : determinantNum U p (indexSlice 8 1 8) =
      12 + 28 * (2 : ℝ) ^ p + 4 * (3 : ℝ) ^ p := by
    rw [num_vecOfCol_eq colGtOne _ (by decide) hS3 p 1 8
      [(12, 0), (12, 1), (28, 2), (4, 3)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden14 : determinantDen U v p (indexSlice 8 1 4) = 4 := by
    rw [den_vecOfCol_eq colGtOne _ (by decide) hS2 p 1 4 [(2, 0), (4, 1)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']
  have hden58 : determinantDen U v p (indexSlice 8 5 8) = 4 := by
    rw [den_vecOfCol_eq colGtOne _ (by decide) hS2 p 5 8 [(2, 0), (4, 1)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']
  have hden18 : determinantDen U v p (indexSlice 8 1 8) = 20 := by
    rw [den_vecOfCol_eq colGtOne _ (by decide) hS2 p 1 8 [(8, 0), (20, 1)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']
  refine ⟨by linarith, by linarith, ?_⟩
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    determinantRatio_def, determinantRatioOn_def, hnum14, hnum58, hnum18, hden14, hden58, hden18]
  have hconc := (Real.strictConcaveOn_rpow (p := p - 1) (by linarith) (by linarith)).2
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (3 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2 by norm_num] at hconc
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add_one (by norm_num)]
    ring_nf
  have h3p : (3 : ℝ) ^ p = 3 * (3 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add_one (by norm_num)]
    ring_nf
  linarith

private lemma counterexample_finThree_le_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    let U := vecOfCol colLeOne; let v := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    0 < determinantDen U v p (indexSlice 8 1 4) ∧ 0 < determinantDen U v p (indexSlice 8 5 8) ∧
    determinantRatio U v p 1 8 < determinantRatio U v p 1 4 + determinantRatio U v p 5 8 := by
  intro U v
  have hS3 := triples_col_mem colLeOne [0, 1, 3, 6, 7, 12, 13, 14] (by decide)
  have hS2 := pairs_col_mem colLeOne [0, 1, 2, 4] (by decide)
  let D₀ : ℝ := 1 + 2 * (2 : ℝ) ^ p + (4 : ℝ) ^ p
  have hD₀ : 0 < D₀ := by positivity
  have hnum14 : determinantNum U p (indexSlice 8 1 4) =
      (6 : ℝ) ^ p + (7 : ℝ) ^ p + (12 : ℝ) ^ p + (14 : ℝ) ^ p := by
    rw [num_vecOfCol_eq colLeOne _ (by decide) hS3 p 1 4
      [(1, 6), (1, 7), (1, 12), (1, 14)] (by decide)]
    simp [listEvalPow]; ring
  have hnum58 : determinantNum U p (indexSlice 8 5 8) = 2 * (7 : ℝ) ^ p + 2 * (14 : ℝ) ^ p := by
    rw [num_vecOfCol_eq colLeOne _ (by decide) hS3 p 5 8 [(2, 7), (2, 14)] (by decide)]
    simp [listEvalPow]
  have hnum18 : determinantNum U p (indexSlice 8 1 8) =
      2 + 2 * (3 : ℝ) ^ p + 3 * (6 : ℝ) ^ p + 11 * (7 : ℝ) ^ p +
      5 * (12 : ℝ) ^ p + 2 * (13 : ℝ) ^ p + 15 * (14 : ℝ) ^ p := by
    rw [num_vecOfCol_eq colLeOne _ (by decide) hS3 p 1 8
      [(16, 0), (2, 1), (2, 3), (3, 6), (11, 7), (5, 12), (2, 13), (15, 14)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden14 : determinantDen U v p (indexSlice 8 1 4) = D₀ := by
    rw [den_vecOfCol_eq colLeOne _ (by decide) hS2 p 1 4
      [(2, 0), (1, 1), (2, 2), (1, 4)] (by decide)]
    simp [D₀, listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden58 : determinantDen U v p (indexSlice 8 5 8) = D₀ := by
    rw [den_vecOfCol_eq colLeOne _ (by decide) hS2 p 5 8
      [(2, 0), (1, 1), (2, 2), (1, 4)] (by decide)]
    simp [D₀, listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden18 : determinantDen U v p (indexSlice 8 1 8) = 5 * D₀ := by
    rw [den_vecOfCol_eq colLeOne _ (by decide) hS2 p 1 8
      [(8, 0), (5, 1), (10, 2), (5, 4)] (by decide)]
    simp [D₀, listEvalPow, Real.zero_rpow hp₀.ne']; ring
  refine ⟨by linarith, by linarith, ?_⟩
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    determinantRatio_def, determinantRatioOn_def, hnum14, hnum58, hnum18, hden14, hden58, hden18]
  have h36 : (3 : ℝ) ^ p < (6 : ℝ) ^ p := Real.rpow_lt_rpow (by norm_num) (by norm_num) hp₀
  have hconc := (Real.concaveOn_rpow hp₀.le hp₁).2
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (13 : ℝ) ∈ Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 13 = 7 by norm_num] at hconc
  have hpos : 0 < (2 * ((6 : ℝ) ^ p + 2 * (7 : ℝ) ^ p - 1 - (3 : ℝ) ^ p - (13 : ℝ) ^ p)) /
      (5 * D₀) := div_pos (by linarith) (by positivity)
  have hdiff : ((6 : ℝ) ^ p + (7 : ℝ) ^ p + (12 : ℝ) ^ p + (14 : ℝ) ^ p) / D₀ +
      (2 * (7 : ℝ) ^ p + 2 * (14 : ℝ) ^ p) / D₀ -
      (2 + 2 * (3 : ℝ) ^ p + 3 * (6 : ℝ) ^ p + 11 * (7 : ℝ) ^ p +
        5 * (12 : ℝ) ^ p + 2 * (13 : ℝ) ^ p + 15 * (14 : ℝ) ^ p) / (5 * D₀) =
      (2 * ((6 : ℝ) ^ p + 2 * (7 : ℝ) ^ p - 1 - (3 : ℝ) ^ p - (13 : ℝ) ^ p)) / (5 * D₀) := by
    field_simp [hD₀.ne']; ring
  linarith

private lemma counterexample_step {p : ℝ} (hp₀ : 0 < p) {d : ℕ} (hd : 3 ≤ d)
    {N N' : ℕ} (hNN' : N' < N) (U : Fin N → EuclideanSpace ℝ (Fin d))
    (hden1 : 0 < determinantDen U (EuclideanSpace.single ⟨2, by omega⟩ 1) p (indexSlice N 1 N'))
    (hden2 : 0 < determinantDen U (EuclideanSpace.single ⟨2, by omega⟩ 1) p
      (indexSlice N (N' + 1) N))
    (hratio : determinantRatio U (EuclideanSpace.single ⟨2, by omega⟩ 1) p 1 N <
      determinantRatio U (EuclideanSpace.single ⟨2, by omega⟩ 1) p 1 N' +
      determinantRatio U (EuclideanSpace.single ⟨2, by omega⟩ 1) p (N' + 1) N) :
    ∃ U' : Fin (N + 2) → EuclideanSpace ℝ (Fin (d + 1)),
      0 < determinantDen U' (EuclideanSpace.single ⟨2, by omega⟩ 1) p
        (indexSlice (N + 2) 1 (N' + 1)) ∧
      0 < determinantDen U' (EuclideanSpace.single ⟨2, by omega⟩ 1) p
        (indexSlice (N + 2) (N' + 2) (N + 2)) ∧
      determinantRatio U' (EuclideanSpace.single ⟨2, by omega⟩ 1) p 1 (N + 2) <
        determinantRatio U' (EuclideanSpace.single ⟨2, by omega⟩ 1) p 1 (N' + 1) +
        determinantRatio U' (EuclideanSpace.single ⟨2, by omega⟩ 1) p (N' + 2) (N + 2) := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2, by omega⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv_lift : embedLast v = EuclideanSpace.single ⟨2, by omega⟩ 1 := by
    rw [embedLast_single]; congr 1
  let U' : Fin (N + 2) → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦
    if h1 : k.1 < N' then embedLast (U ⟨k.1, by omega⟩)
    else if k.1 = N' then basisLast d
    else if h2 : k.1 < N + 1 then embedLast (U ⟨k.1 - 1, by omega⟩) else basisLast d
  refine ⟨U', ?_⟩
  let i₁ : Fin (N + 2) := ⟨N', by omega⟩; let i₂ : Fin (N + 2) := ⟨N + 1, by omega⟩
  have hu₁ : U' i₁ = basisLast d := by dsimp only [U', i₁]; split_ifs <;> first | omega | rfl
  have hu₂ : U' i₂ = basisLast d := by dsimp only [U', i₂]; split_ifs <;> first | omega | rfl
  let embL : Fin N' ↪ Fin N :=
    { toFun := fun j ↦ ⟨j.1, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h) }
  let embL' : Fin N' ↪ Fin (N + 2) :=
    { toFun := fun j ↦ ⟨j.1, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h) }
  let embR : Fin (N - N') ↪ Fin N :=
    { toFun := fun j ↦ ⟨N' + j.1, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega) }
  let embR' : Fin (N - N') ↪ Fin (N + 2) :=
    { toFun := fun j ↦ ⟨N' + 1 + j.1, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega) }
  let embA' : Fin N ↪ Fin (N + 2) :=
    { toFun := fun j ↦ if j.1 < N' then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      inj' := fun a b h ↦ by
        have hv := congrArg Fin.val h
        by_cases ha : a.1 < N' <;> by_cases hb : b.1 < N' <;>
          simp only [ha, hb, ↓reduceIte] at hv <;> exact Fin.ext (by omega) }
  have hembL : ∀ j : Fin N', (embL j).1 = j.1 := fun _ ↦ rfl
  have hembL' : ∀ j : Fin N', (embL' j).1 = j.1 := fun _ ↦ rfl
  have hembR : ∀ j : Fin (N - N'), (embR j).1 = N' + j.1 := fun _ ↦ rfl
  have hembR' : ∀ j : Fin (N - N'), (embR' j).1 = N' + 1 + j.1 := fun _ ↦ rfl
  have hembA' : ∀ j : Fin N, (embA' j).1 = if j.1 < N' then j.1 else j.1 + 1 := fun j ↦ by
    change (if j.1 < N' then (⟨j.1, by omega⟩ : Fin (N + 2)) else ⟨j.1 + 1, by omega⟩).1 =
      if j.1 < N' then j.1 else j.1 + 1
    split_ifs <;> rfl
  have hmap_left : (Finset.univ : Finset (Fin N')).map embL = indexSlice N 1 N' := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff, Fin.ext_iff,
      hembL]
    exact ⟨fun ⟨j, hj⟩ ↦ by have := j.isLt; omega, fun ⟨_, hx⟩ ↦ ⟨⟨x.1, by omega⟩, rfl⟩⟩
  have hmap_right : (Finset.univ : Finset (Fin (N - N'))).map embR = indexSlice N (N' + 1) N := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff, Fin.ext_iff,
      hembR]
    exact ⟨fun ⟨j, hj⟩ ↦ by have := j.isLt; omega,
      fun ⟨hx, _⟩ ↦ ⟨⟨x.1 - N', by have := x.isLt; omega⟩, by dsimp; omega⟩⟩
  obtain ⟨hnum_left, hden_left⟩ := insert_one_basisLast_num_den (by omega)
    (fun j ↦ U (embL j)) hv hp₀ U' embL'
    (fun j ↦ by
      have hj := j.isLt; dsimp only [U']
      split_ifs with h1
      · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext (by dsimp; rw [hembL', hembL]))
      all_goals (exfalso; rw [hembL'] at h1; exact h1 hj))
    (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, i₁, hembL']
      intro j; omega) hu₁
  have hmapL := map_embedding_num_den embL U v p Finset.univ
  have hI_left : insert i₁ (Finset.univ.map embL') = indexSlice (N + 2) 1 (N' + 1) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
      mem_indexSlice_iff, Fin.ext_iff, i₁, hembL']
    refine ⟨(by rintro (hk | ⟨j, hj⟩); { omega }; { have := j.isLt; omega }), fun ⟨_, hk⟩ ↦
      if h : k.1 = N' then Or.inl h else Or.inr ⟨⟨k.1, by omega⟩, rfl⟩⟩
  rw [hI_left, ← hmapL.1, hmap_left] at hnum_left
  rw [hI_left, ← hmapL.2, hmap_left, hv_lift] at hden_left
  obtain ⟨hnum_right, hden_right⟩ := insert_one_basisLast_num_den (by omega)
    (fun j ↦ U (embR j)) hv hp₀ U' embR'
    (fun j ↦ by
      have hj := j.isLt; dsimp only [U']
      split_ifs with h1 h2 h3
      · exfalso; rw [hembR'] at h1; omega
      · exfalso; rw [hembR'] at h2; omega
      · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext (by dsimp; rw [hembR', hembR]; omega))
      · exfalso; rw [hembR'] at h3; omega)
    (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, i₂, hembR']
      intro j; omega) hu₂
  have hmapR := map_embedding_num_den embR U v p Finset.univ
  have hI_right : insert i₂ (Finset.univ.map embR') = indexSlice (N + 2) (N' + 2) (N + 2) := by
    ext k; have hklt := k.isLt
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff,
      Fin.ext_iff, i₂, hembR']
    refine ⟨(by rintro (hk | ⟨j, hj⟩); { omega }; { have := j.isLt; omega }), fun ⟨hk1, _⟩ ↦
      if h : k.1 = N + 1 then Or.inl h else Or.inr ⟨⟨k.1 - (N' + 1), by omega⟩, by dsimp; omega⟩⟩
  rw [hI_right, ← hmapR.1, hmap_right] at hnum_right
  rw [hI_right, ← hmapR.2, hmap_right, hv_lift] at hden_right
  obtain ⟨hnum_all, hden_all⟩ := insert_two_basisLast_num_den (by omega) U hv hp₀ U' embA'
    (fun j ↦ by
      have hj := j.isLt; dsimp only [U']
      by_cases hjlt : j.1 < N'
      · have hval : (embA' j).1 = j.1 := by simp [hembA', hjlt]
        split_ifs with h1
        · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext hval)
        all_goals (exfalso; rw [hval] at h1; exact h1 hjlt)
      · have hval : (embA' j).1 = j.1 + 1 := by simp [hembA', hjlt]
        split_ifs with h1 h2 h3
        · exfalso; rw [hval] at h1; omega
        · exfalso; rw [hval] at h2; omega
        · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext (by dsimp; rw [hval]; omega))
        · exfalso; rw [hval] at h3; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega)
    (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, i₁, hembA']
      intro j; split_ifs <;> omega)
    (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, i₂, hembA']
      intro j; split_ifs <;> omega) hu₁ hu₂
  have hI_all : insert i₁ (insert i₂ (Finset.univ.map embA')) = indexSlice (N + 2) 1 (N + 2) := by
    ext k; have hklt := k.isLt
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff,
      Fin.ext_iff, i₁, i₂, hembA']
    refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
    by_cases h1 : k.1 < N'
    · exact Or.inr (Or.inr ⟨⟨k.1, by omega⟩, by simp [h1]⟩)
    · by_cases h2 : k.1 = N'
      · exact Or.inl h2
      · by_cases h3 : k.1 = N + 1
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr ⟨⟨k.1 - 1, by omega⟩, by
            have hlt : ¬k.1 - 1 < N' := by omega
            simp only [hlt, ↓reduceIte]; omega⟩)
  rw [hI_all, indexSlice_one_self] at hnum_all
  rw [hI_all, indexSlice_one_self, hv_lift] at hden_all
  refine ⟨by rw [hden_left]; exact hden1, by rw [hden_right]; exact hden2, ?_⟩
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    determinantRatio_def, determinantRatioOn_def, indexSlice_one_self, hnum_left, hden_left,
    hnum_right, hden_right, hnum_all, hden_all, mul_div_mul_left _ _ two_ne_zero]
  simpa only [determinantRatio_def, determinantRatioOn_def, indexSlice_one_self, v] using hratio

/-- Negative higher-dimensional part of `thm:determinant-ineq-2`: for every $0 < p < 2$ and every
dimension $n \ge 3$, there exist $N' < N$, a finite sequence $\mathcal{U}$ of $N$ vectors in
$\mathbb{R}^n$, and a unit vector $v \in \mathbb{S}^{n-1}$ with strictly positive denominators on
$[1, N']$, $[N' + 1, N]$, and $[1, N]$ such that
$R_{\mathcal{U},v}^{(p)}[1,N] < R_{\mathcal{U},v}^{(p)}[1,N'] + R_{\mathcal{U},v}^{(p)}[N'+1,N]$. -/
theorem exists_determinantRatio_strong_counterexample {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ (N N' : ℕ) (U : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
      N' < N ∧ ‖v‖ = 1 ∧
      0 < determinantDen U v p (indexSlice N 1 N') ∧
      0 < determinantDen U v p (indexSlice N (N' + 1) N) ∧
      0 < determinantDen U v p (indexSlice N 1 N) ∧
      determinantRatio U v p 1 N <
        determinantRatio U v p 1 N' + determinantRatio U v p (N' + 1) N := by
  suffices h : ∀ m : ℕ, ∃ (N N' : ℕ) (U : Fin N → EuclideanSpace ℝ (Fin (m + 3))),
      N' < N ∧
      0 < determinantDen U (EuclideanSpace.single ⟨2, by omega⟩ 1) p (indexSlice N 1 N') ∧
      0 < determinantDen U (EuclideanSpace.single ⟨2, by omega⟩ 1) p (indexSlice N (N' + 1) N) ∧
      determinantRatio U (EuclideanSpace.single ⟨2, by omega⟩ 1) p 1 N <
        determinantRatio U (EuclideanSpace.single ⟨2, by omega⟩ 1) p 1 N' +
        determinantRatio U (EuclideanSpace.single ⟨2, by omega⟩ 1) p (N' + 1) N by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨N, N', U, hNN', hd1, hd2, hr⟩ := h m
    let v : EuclideanSpace ℝ (Fin (m + 3)) := EuclideanSpace.single ⟨2, by omega⟩ 1
    have hdall : 0 < determinantDen U v p (indexSlice N 1 N) := by
      refine hd1.trans_le ?_; rw [determinantDen_def, determinantDen_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono fun i hi ↦ by simp only [mem_indexSlice_iff] at hi ⊢; omega)
        fun _ _ _ ↦ ?_
      split_ifs
      · exact Real.rpow_nonneg (projAbsDet_nonneg _ _) p
      · exact le_rfl
    exact ⟨N, N', U, v, hNN', by simp [v], hd1, hd2, hdall, hr⟩
  intro m; induction m with
  | zero =>
    rcases le_or_gt p 1 with hp₁ | hp₁
    · obtain ⟨hd1, hd2, hr⟩ := counterexample_finThree_le_one hp₀ hp₁
      exact ⟨8, 4, vecOfCol colLeOne, by omega, hd1, hd2, hr⟩
    · obtain ⟨hd1, hd2, hr⟩ := counterexample_finThree_gt_one hp₁ hp₂
      exact ⟨8, 4, vecOfCol colGtOne, by omega, hd1, hd2, hr⟩
  | succ m ih =>
    obtain ⟨N, N', U, hNN', hd1, hd2, hr⟩ := ih
    obtain ⟨U', hd1', hd2', hr'⟩ := counterexample_step hp₀ (by omega) hNN' U hd1 hd2 hr
    exact ⟨N + 2, N' + 1, U', by omega, hd1', hd2', hr'⟩

/-- Question C (`ques:p-determinant`) fails in every dimension `n ≥ 3` for every `0 < p < 2`. -/
theorem not_strongDeterminantQuestion_of_three_le {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {n : ℕ} (hn : 3 ≤ n) : ¬ StrongDeterminantQuestion p n := by
  intro h
  rw [strongDeterminantQuestion_iff] at h
  obtain ⟨N, N', U, v, hNN', hv, _, _, _, hlt⟩ :=
    exists_determinantRatio_strong_counterexample hp₀ hp₂ hn
  exact absurd (h hNN' U v hv) hlt.not_ge

/-- Full dimension characterization for Question C (`thm:determinant-ineq-2`): for `0 < p < 2`
and `n ≥ 2`, `StrongDeterminantQuestion p n ↔ n = 2`. -/
theorem strongDeterminantQuestion_iff_dim_eq_two {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {n : ℕ} (hn : 2 ≤ n) : StrongDeterminantQuestion p n ↔ n = 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ strongDeterminantQuestion_finTwo hp₀ hp₂⟩
  by_contra hne
  exact not_strongDeterminantQuestion_of_three_le hp₀ hp₂ (by omega) h

end HigherDimCounterexamples

end

end Papers.arxiv_2608_24081
