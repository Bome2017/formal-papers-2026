module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui, Cheikh
   Saliou Ndiaye, Artem Zvavitch, "Volume and Projection Inequalities II: Determinants and
   $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24081.DeterminantLift

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Counterexamples to the Weak Determinant-Power Inequality

This module formalizes the negative half of Theorem `thm:determinant-ineq-weak` from Section 3.3
of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):

1. **Three-dimensional counterexample for $1 < p < 2$ (`counterexample_weak_finThree_gt_one`)**:
   explicit 6-vector family in $\mathbb{R}^3$ depending on a small parameter $\varepsilon > 0$
   with $v = e_3$, $N' = 5$, and $N = 6$ satisfying
   $R_{\mathcal{U},e_3}^{(p)}[1, 6] < R_{\mathcal{U},e_3}^{(p)}[1, 5]$.
2. **Four-dimensional counterexample for $0 < p < 1$ (`counterexample_weak_finFour_lt_one`)**:
   explicit 7-vector family in $\mathbb{R}^4$ with $v = e_2$, $N' = 6$, and $N = 7$ satisfying
   $R_{\mathcal{U},e_2}^{(p)}[1, 7] < R_{\mathcal{U},e_2}^{(p)}[1, 6]$.
3. **Higher-dimensional lifting and refutation
   (`exists_determinantRatio_weak_counterexample_gt_one`,
   `exists_determinantRatio_weak_counterexample_lt_one`,
   `not_weakDeterminantQuestion_gt_one`, `not_weakDeterminantQuestion_four_le`)**: lifting both
   counterexamples to all dimensions $n \ge 3$ (for $1 < p < 2$) and $n \ge 4$ (for $0 < p < 1$)
   via `insert_one_basisLast_num_den` and `map_embedding_num_den`.

## Main declarations

- `Papers.arxiv_2608_24081.exists_determinantRatio_weak_counterexample_gt_one`
- `Papers.arxiv_2608_24081.exists_determinantRatio_weak_counterexample_lt_one`
- `Papers.arxiv_2608_24081.not_weakDeterminantQuestion_gt_one`
- `Papers.arxiv_2608_24081.not_weakDeterminantQuestion_four_le`

## Source correspondence

- Section 3.3, Theorem `thm:determinant-ineq-weak`, negative cases (L282–286, L1373–1450):
  `counterexample_weak_finThree_gt_one`, `counterexample_weak_finFour_lt_one`,
  `exists_determinantRatio_weak_counterexample_gt_one`,
  `exists_determinantRatio_weak_counterexample_lt_one`, `not_weakDeterminantQuestion_gt_one`,
  `not_weakDeterminantQuestion_four_le`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_24081

section ComputableCounterexampleData

private def allPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y ↦ (x, y)) ++ allPairs xs

private def allTriples {α : Type*} : List α → List (α × α × α)
  | [] => []
  | x :: xs => (allPairs xs).map (fun yz ↦ (x, yz.1, yz.2)) ++ allTriples xs

private def allQuads {α : Type*} : List α → List (α × α × α × α)
  | [] => []
  | x :: xs =>
    (allTriples xs).map (fun yzw ↦ (x, yzw.1, yzw.2.1, yzw.2.2)) ++ allQuads xs

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def triples6 : List (Fin 6 × Fin 6 × Fin 6) := allTriples fin6List

private def pairs6 : List (Fin 6 × Fin 6) := allPairs fin6List

private def inSlice6 (a b : ℕ) (i : Fin 6) : Bool :=
  decide (a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b)

private def fin7List : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

private def quads7 : List (Fin 7 × Fin 7 × Fin 7 × Fin 7) := allQuads fin7List

private def triples7 : List (Fin 7 × Fin 7 × Fin 7) := allTriples fin7List

private def inSlice7 (a b : ℕ) (i : Fin 7) : Bool :=
  decide (a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b)

private def col6 (i : Fin 6) : ℤ × ℤ × ℤ :=
  match i.1 with
  | 0 => (1, -1, 0) | 1 => (1, 1, 0) | 2 => (1, -1, 1)
  | 3 => (1, 1, 1) | 4 => (1, 0, 2) | _ => (0, 1, 0)

private def det3Int (a b c : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1)
    - b.1 * (a.2.1 * c.2.2 - a.2.2 * c.2.1)
    + c.1 * (a.2.1 * b.2.2 - a.2.2 * b.2.1)

private def det2Int (a b : ℤ × ℤ × ℤ) : ℤ :=
  a.1 * b.2.1 - b.1 * a.2.1

private def det3Col6 (i j k : Fin 6) : ℤ :=
  det3Int (col6 i) (col6 j) (col6 k)

private def det2Col6 (i j : Fin 6) : ℤ :=
  det2Int (col6 i) (col6 j)

private def has4Triple (t : Fin 6 × Fin 6 × Fin 6) : Bool :=
  t.1 == 4 || t.2.1 == 4 || t.2.2 == 4

private def has4Pair (t : Fin 6 × Fin 6) : Bool :=
  t.1 == 4 || t.2 == 4

private def histTriples6 (with4 : Bool) (S : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  S.filterMap fun d ↦
    let c := (triples6.filter fun t ↦
      (inSlice6 a b t.1 && inSlice6 a b t.2.1 && inSlice6 a b t.2.2) &&
        (has4Triple t == with4) && decide (Int.natAbs (det3Col6 t.1 t.2.1 t.2.2) = d)).length
    if c = 0 then none else some (c, d)

private def histPairs6 (with4 : Bool) (S : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  S.filterMap fun d ↦
    let c := (pairs6.filter fun t ↦
      (inSlice6 a b t.1 && inSlice6 a b t.2) &&
        (has4Pair t == with4) && decide (Int.natAbs (det2Col6 t.1 t.2) = d)).length
    if c = 0 then none else some (c, d)

private def col7 (i : Fin 7) : ℤ × ℤ × ℤ × ℤ :=
  match i.1 with
  | 0 => (1, 0, 0, 2) | 1 => (0, 1, 1, 2) | 2 => (1, 1, 1, 2)
  | 3 => (1, 0, -1, 0) | 4 => (0, 0, -3, 0) | 5 => (0, 0, 0, -1) | _ => (1, 0, 0, 0)

private def tail4 (u : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.2.1, u.2.2.1, u.2.2.2)

private def drop1_4 (u : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.1, u.2.2.1, u.2.2.2)

private def det4Int (a b c d : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  a.1 * det3Int (tail4 b) (tail4 c) (tail4 d)
    - b.1 * det3Int (tail4 a) (tail4 c) (tail4 d)
    + c.1 * det3Int (tail4 a) (tail4 b) (tail4 d)
    - d.1 * det3Int (tail4 a) (tail4 b) (tail4 c)

private def det4Col7 (i j k l : Fin 7) : ℤ :=
  det4Int (col7 i) (col7 j) (col7 k) (col7 l)

private def det3ProjCol7 (i j k : Fin 7) : ℤ :=
  det3Int (drop1_4 (col7 i)) (drop1_4 (col7 j)) (drop1_4 (col7 k))

private def histQuads7 (S : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  S.filterMap fun d ↦
    let c := (quads7.filter fun t ↦
      (inSlice7 a b t.1 && inSlice7 a b t.2.1 && inSlice7 a b t.2.2.1 &&
        inSlice7 a b t.2.2.2) &&
        decide (Int.natAbs (det4Col7 t.1 t.2.1 t.2.2.1 t.2.2.2) = d)).length
    if c = 0 then none else some (c, d)

private def histTriples7 (S : List ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  S.filterMap fun d ↦
    let c := (triples7.filter fun t ↦
      (inSlice7 a b t.1 && inSlice7 a b t.2.1 && inSlice7 a b t.2.2) &&
        decide (Int.natAbs (det3ProjCol7 t.1 t.2.1 t.2.2) = d)).length
    if c = 0 then none else some (c, d)

end ComputableCounterexampleData

noncomputable section

section WeakCounterexamples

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

private lemma sum_filter_split_mul {α : Type*} (L : List α) (P Q : α → Bool)
    (ε : ℝ) (g : α → ℝ) :
    ((L.filter P).map (fun t ↦ if Q t then ε * g t else g t)).sum =
      ((L.filter (fun t ↦ P t && (Q t == false))).map g).sum +
      ε * ((L.filter (fun t ↦ P t && (Q t == true))).map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hP : P x <;> cases hQ : Q x <;> simp [hP, hQ, ih] <;> ring

private lemma sum_powersetCard_list {α : Type*} {N : ℕ} (L : List α) (hndL : L.Nodup)
    (toSet : α → Finset (Fin N)) (inSlice : ℕ → ℕ → α → Bool) (k : ℕ) (φ : Finset (Fin N) → ℝ)
    (g : α → ℝ)
    (hmap_mem : ∀ a b t, t ∈ L → inSlice a b t = true →
      toSet t ∈ (indexSlice N a b).powersetCard k)
    (hinj : ∀ t₁ ∈ L, ∀ t₂ ∈ L, toSet t₁ = toSet t₂ → t₁ = t₂)
    (hsurj : ∀ a b, ∀ M ∈ (indexSlice N a b).powersetCard k,
      ∃ t ∈ L, inSlice a b t = true ∧ toSet t = M)
    (hval : ∀ t ∈ L, φ (toSet t) = g t) (a b : ℕ) :
    (∑ M ∈ (indexSlice N a b).powersetCard k, φ M) = ((L.filter (inSlice a b)).map g).sum := by
  classical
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
      exact ⟨t, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨htL, htP⟩)), hteq⟩)
    (fun t ht ↦ by
      simp only [List.mem_toFinset, List.mem_filter] at ht
      exact (hval t ht.1).symm)).symm

private lemma sum_powersetCard_dite_rpow {α : Type*} (I : Finset α) (k : ℕ)
    (f : ∀ M : Finset α, M.card = k → ℝ) (p : ℝ) :
    (∑ M ∈ I.powersetCard k, if hM : M.card = k then (f M hM) ^ p else 0) =
      ∑ M ∈ I.powersetCard k, (if hM : M.card = k then f M hM else 0) ^ p :=
  Finset.sum_congr rfl fun M hM ↦ by
    have hcard := (Finset.mem_powersetCard.mp hM).2
    rw [dite_eq_left_of_eq_true (eq_true hcard), dite_eq_left_of_eq_true (eq_true hcard)]

private lemma orderEmbOfFin_triple {n : ℕ} {a b c : Fin n} (h : a < b ∧ b < c)
    (hcard : ({a, b, c} : Finset (Fin n)).card = 3) :
    ({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard = ![a, b, c] :=
  (Finset.orderEmbOfFin_unique (s := ({a, b, c} : Finset (Fin n))) (h := hcard) (f := ![a, b, c])
    (fun k ↦ by fin_cases k <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [h.1.trans h.2])).symm

private lemma quadFin_inj {n : ℕ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin n}
    (h₁ : a₁ < b₁ ∧ b₁ < c₁ ∧ c₁ < d₁) (h₂ : a₂ < b₂ ∧ b₂ < c₂ ∧ c₂ < d₂)
    (heq : ({a₁, b₁, c₁, d₁} : Finset (Fin n)) = {a₂, b₂, c₂, d₂}) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hm1 : a₁ ∈ ({a₂, b₂, c₂, d₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
  have hm2 : b₁ ∈ ({a₂, b₂, c₂, d₂} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm3 : c₁ ∈ ({a₂, b₂, c₂, d₂} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hm4 : d₁ ∈ ({a₂, b₂, c₂, d₂} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
  have ha : a₁.1 = a₂.1 ∨ a₁.1 = b₂.1 ∨ a₁.1 = c₂.1 ∨ a₁.1 = d₂.1 := by
    rcases hm1 with rfl | rfl | rfl | rfl <;> simp
  have hb : b₁.1 = a₂.1 ∨ b₁.1 = b₂.1 ∨ b₁.1 = c₂.1 ∨ b₁.1 = d₂.1 := by
    rcases hm2 with rfl | rfl | rfl | rfl <;> simp
  have hc : c₁.1 = a₂.1 ∨ c₁.1 = b₂.1 ∨ c₁.1 = c₂.1 ∨ c₁.1 = d₂.1 := by
    rcases hm3 with rfl | rfl | rfl | rfl <;> simp
  have hd : d₁.1 = a₂.1 ∨ d₁.1 = b₂.1 ∨ d₁.1 = c₂.1 ∨ d₁.1 = d₂.1 := by
    rcases hm4 with rfl | rfl | rfl | rfl <;> simp
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma quadFin_card {n : ℕ} {a b c d : Fin n} (h : a < b ∧ b < c ∧ c < d) :
    ({a, b, c, d} : Finset (Fin n)).card = 4 := by
  rw [Finset.card_insert_of_notMem, tripleFin_card h.2]
  simp [h.1.ne, (h.1.trans h.2.1).ne, (h.1.trans (h.2.1.trans h.2.2)).ne]

private lemma orderEmbOfFin_quad {n : ℕ} {a b c d : Fin n} (h : a < b ∧ b < c ∧ c < d)
    (hcard : ({a, b, c, d} : Finset (Fin n)).card = 4) :
    ({a, b, c, d} : Finset (Fin n)).orderEmbOfFin hcard = ![a, b, c, d] :=
  (Finset.orderEmbOfFin_unique (s := ({a, b, c, d} : Finset (Fin n))) (h := hcard)
    (f := ![a, b, c, d]) (fun k ↦ by fin_cases k <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [h.1.trans h.2.1, h.2.1.trans h.2.2, h.1.trans (h.2.1.trans h.2.2)])).symm

private lemma triples6_sorted : ∀ t ∈ triples6, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  have h : (triples6.all fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp h t ht)

private lemma pairs6_sorted : ∀ t ∈ pairs6, t.1 < t.2 := by
  have h : (pairs6.all fun t ↦ decide (t.1 < t.2)) = true := by decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp h t ht)

private lemma mem_triples6_of_lt : ∀ a b c : Fin 6, a < b → b < c → (a, b, c) ∈ triples6 := by
  have h : (fin6List.all fun a ↦ fin6List.all fun b ↦ fin6List.all fun c ↦
      !(decide (a < b) && decide (b < c)) || triples6.contains (a, b, c)) = true := by decide
  intro a b c hab hbc
  have h1 := List.all_eq_true.mp h a (by fin_cases a <;> decide)
  have h2 := List.all_eq_true.mp h1 b (by fin_cases b <;> decide)
  have h3 := List.all_eq_true.mp h2 c (by fin_cases c <;> decide)
  simp only [hab, hbc, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

private lemma mem_pairs6_of_lt : ∀ a b : Fin 6, a < b → (a, b) ∈ pairs6 := by
  have h : (fin6List.all fun a ↦ fin6List.all fun b ↦
      !decide (a < b) || pairs6.contains (a, b)) = true := by decide
  intro a b hab
  have h1 := List.all_eq_true.mp h a (by fin_cases a <;> decide)
  have h2 := List.all_eq_true.mp h1 b (by fin_cases b <;> decide)
  simp only [hab, decide_true, Bool.not_true, Bool.false_or] at h2
  exact List.contains_iff_mem.mp h2

private lemma quads7_sorted :
    ∀ t ∈ quads7, t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  have h : (quads7.all fun t ↦
      decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)) = true := by decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp h t ht)

private lemma triples7_sorted : ∀ t ∈ triples7, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  have h : (triples7.all fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp h t ht)

private lemma mem_quads7_of_lt :
    ∀ a b c d : Fin 7, a < b → b < c → c < d → (a, b, c, d) ∈ quads7 := by
  have h : (fin7List.all fun a ↦ fin7List.all fun b ↦ fin7List.all fun c ↦ fin7List.all fun d ↦
      !(decide (a < b) && decide (b < c) && decide (c < d)) ||
        quads7.contains (a, b, c, d)) = true := by decide
  intro a b c d hab hbc hcd
  have h1 := List.all_eq_true.mp h a (by fin_cases a <;> decide)
  have h2 := List.all_eq_true.mp h1 b (by fin_cases b <;> decide)
  have h3 := List.all_eq_true.mp h2 c (by fin_cases c <;> decide)
  have h4 := List.all_eq_true.mp h3 d (by fin_cases d <;> decide)
  simp only [hab, hbc, hcd, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h4
  exact List.contains_iff_mem.mp h4

private lemma mem_triples7_of_lt : ∀ a b c : Fin 7, a < b → b < c → (a, b, c) ∈ triples7 := by
  have h : (fin7List.all fun a ↦ fin7List.all fun b ↦ fin7List.all fun c ↦
      !(decide (a < b) && decide (b < c)) || triples7.contains (a, b, c)) = true := by decide
  intro a b c hab hbc
  have h1 := List.all_eq_true.mp h a (by fin_cases a <;> decide)
  have h2 := List.all_eq_true.mp h1 b (by fin_cases b <;> decide)
  have h3 := List.all_eq_true.mp h2 c (by fin_cases c <;> decide)
  simp only [hab, hbc, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h3
  exact List.contains_iff_mem.mp h3

private def scale6 (t : ℝ) (j : Fin 6) : ℝ :=
  if j = 4 then t else 1

private def vec6 (t : ℝ) (j : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![scale6 t j * (col6 j).1, scale6 t j * (col6 j).2.1, scale6 t j * (col6 j).2.2]

private lemma num_vec6_eq {p ε t : ℝ} (ht₀ : 0 < t) (htp : t ^ p = ε)
    (S : List ℕ) (hnd : S.Nodup)
    (hS : ∀ q ∈ triples6, Int.natAbs (det3Col6 q.1 q.2.1 q.2.2) ∈ S)
    (a b : ℕ) (L₀ L₁ : List (ℕ × ℕ))
    (hL₀ : histTriples6 false S a b = L₀) (hL₁ : histTriples6 true S a b = L₁) :
    determinantNum (vec6 t) p (indexSlice 6 a b) =
      listEvalPow L₀ p + ε * listEvalPow L₁ p := by
  rw [determinantNum_def, sum_powersetCard_dite_rpow]
  let inS := fun a b (q : Fin 6 × Fin 6 × Fin 6) ↦ inSlice6 a b q.1 && inSlice6 a b q.2.1 &&
    inSlice6 a b q.2.2
  rw [sum_powersetCard_list triples6 (by decide) (fun q ↦ ({q.1, q.2.1, q.2.2} : Finset (Fin 6)))
    inS 3 _ (fun q ↦ if has4Triple q then ε * (Int.natAbs (det3Col6 q.1 q.2.1 q.2.2) : ℝ) ^ p
      else (Int.natAbs (det3Col6 q.1 q.2.1 q.2.2) : ℝ) ^ p) ?_ ?_ ?_ ?_ a b]
  · rw [sum_filter_split_mul triples6 (inS a b) has4Triple ε
      (fun q ↦ (Int.natAbs (det3Col6 q.1 q.2.1 q.2.2) : ℝ) ^ p)]
    rw [sum_list_fiber triples6 (fun q ↦ inS a b q && (has4Triple q == false))
        (fun q ↦ Int.natAbs (det3Col6 q.1 q.2.1 q.2.2)) S hnd hS p,
      sum_list_fiber triples6 (fun q ↦ inS a b q && (has4Triple q == true))
        (fun q ↦ Int.natAbs (det3Col6 q.1 q.2.1 q.2.2)) S hnd hS p,
      sum_eq_listEvalPow S _ L₀ hL₀ p, sum_eq_listEvalPow S _ L₁ hL₁ p]
  · intro a' b' q hq hP
    simp only [inS, inSlice6, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.1)
      (Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.2)
        (Finset.singleton_subset_iff.mpr (mem_indexSlice_iff.mpr hP.2))),
      tripleFin_card (triples6_sorted q hq)⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨ha, hb, hc⟩ := tripleFin_inj (triples6_sorted q₁ hq₁) (triples6_sorted q₂ hq₂) heq
    rcases q₁ with ⟨a₁, b₁, c₁⟩; rcases q₂ with ⟨a₂, b₂, c₂⟩; simp_all
  · intro a' b' M hM
    rw [Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
    have hlt : emb 0 < emb 1 ∧ emb 1 < emb 2 :=
      ⟨emb.strictMono (by decide), emb.strictMono (by decide)⟩
    refine ⟨(emb 0, emb 1, emb 2), mem_triples6_of_lt _ _ _ hlt.1 hlt.2, ?_,
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
        (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 1)
          (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 2))))
        (by rw [hM.2, tripleFin_card hlt])⟩
    simp only [inS, inSlice6, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 0)),
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 1))⟩,
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 2))⟩
  · intro q hq
    have hlt := triples6_sorted q hq; have hcard := tripleFin_card hlt
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    have hw : (fun r : Fin 3 ↦
        vec6 t (({q.1, q.2.1, q.2.2} : Finset (Fin 6)).orderEmbOfFin hcard r)) =
        ![vec6 t q.1, vec6 t q.2.1, vec6 t q.2.2] := by
      ext r; rw [orderEmbOfFin_triple hlt hcard]; fin_cases r <;> rfl
    rw [hw, fullAbsDet_def]
    have hdet : (Matrix.of fun i j : Fin 3 ↦
        (![vec6 t q.1, vec6 t q.2.1, vec6 t q.2.2] j) i).det =
        scale6 t q.1 * scale6 t q.2.1 * scale6 t q.2.2 * (det3Col6 q.1 q.2.1 q.2.2 : ℝ) := by
      rw [Matrix.det_fin_three]
      dsimp only [Matrix.of_apply, vec6, det3Col6, det3Int, WithLp.ofLp_toLp]
      push_cast; ring
    have hs : scale6 t q.1 * scale6 t q.2.1 * scale6 t q.2.2 =
        if has4Triple q then t else 1 := by
      simp only [scale6, has4Triple]
      by_cases h1 : q.1 = 4 <;> by_cases h2 : q.2.1 = 4 <;> by_cases h3 : q.2.2 = 4
      · exact absurd (h1.trans h2.symm) hlt.1.ne
      · exact absurd (h1.trans h2.symm) hlt.1.ne
      · exact absurd (h1.trans h3.symm) (hlt.1.trans hlt.2).ne
      · simp [h1, h2, h3]
      · exact absurd (h2.trans h3.symm) hlt.2.ne
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    have hpos_s : 0 < if has4Triple q then t else 1 := by split_ifs <;> linarith
    rw [hdet, hs, abs_mul, abs_of_pos hpos_s, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast, Real.mul_rpow hpos_s.le (Nat.cast_nonneg _)]
    split_ifs <;> simp [htp]

private lemma den_vec6_eq {p ε t : ℝ} (ht₀ : 0 < t) (htp : t ^ p = ε)
    (S : List ℕ) (hnd : S.Nodup)
    (hS : ∀ q ∈ pairs6, Int.natAbs (det2Col6 q.1 q.2) ∈ S)
    (a b : ℕ) (L₀ L₁ : List (ℕ × ℕ))
    (hL₀ : histPairs6 false S a b = L₀) (hL₁ : histPairs6 true S a b = L₁) :
    determinantDen (vec6 t) (EuclideanSpace.single 2 1) p (indexSlice 6 a b) =
      listEvalPow L₀ p + ε * listEvalPow L₁ p := by
  rw [determinantDen_def]; simp only [show 3 - 1 = 2 from rfl, sum_powersetCard_dite_rpow]
  let inS := fun a b (q : Fin 6 × Fin 6) ↦ inSlice6 a b q.1 && inSlice6 a b q.2
  rw [sum_powersetCard_list pairs6 (by decide) (fun q ↦ ({q.1, q.2} : Finset (Fin 6)))
    inS 2 _ (fun q ↦ if has4Pair q then ε * (Int.natAbs (det2Col6 q.1 q.2) : ℝ) ^ p
      else (Int.natAbs (det2Col6 q.1 q.2) : ℝ) ^ p) ?_ ?_ ?_ ?_ a b]
  · rw [sum_filter_split_mul pairs6 (inS a b) has4Pair ε
      (fun q ↦ (Int.natAbs (det2Col6 q.1 q.2) : ℝ) ^ p)]
    rw [sum_list_fiber pairs6 (fun q ↦ inS a b q && (has4Pair q == false))
        (fun q ↦ Int.natAbs (det2Col6 q.1 q.2)) S hnd hS p,
      sum_list_fiber pairs6 (fun q ↦ inS a b q && (has4Pair q == true))
        (fun q ↦ Int.natAbs (det2Col6 q.1 q.2)) S hnd hS p,
      sum_eq_listEvalPow S _ L₀ hL₀ p, sum_eq_listEvalPow S _ L₁ hL₁ p]
  · intro a' b' q hq hP
    simp only [inS, inSlice6, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_indexSlice_iff.mpr hP.1)
      (Finset.singleton_subset_iff.mpr (mem_indexSlice_iff.mpr hP.2)),
      Finset.card_pair (pairs6_sorted q hq).ne⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨ha, hb⟩ := pairFin_inj (pairs6_sorted q₁ hq₁) (pairs6_sorted q₂ hq₂) heq
    exact Prod.ext ha hb
  · intro a' b' M hM
    rw [Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
    have hlt : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
    refine ⟨(emb 0, emb 1), mem_pairs6_of_lt _ _ hlt, ?_,
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
        (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 1)))
        (by rw [hM.2, Finset.card_pair hlt.ne])⟩
    simp only [inS, inSlice6, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 0)),
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 1))⟩
  · intro q hq
    have h12 := pairs6_sorted q hq
    have hcard : ({q.1, q.2} : Finset (Fin 6)).card = 2 := Finset.card_pair h12.ne
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    have hw : (fun k : Fin 2 ↦ vec6 t (({q.1, q.2} : Finset (Fin 6)).orderEmbOfFin hcard k)) =
        ![vec6 t q.1, vec6 t q.2] := by
      ext k; rw [orderEmbOfFin_pair h12 hcard]; fin_cases k <;> rfl
    rw [hw, projAbsDet_eq_fullAbsDet_snoc (by omega)
      (by simp : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1), fullAbsDet_def]
    simp only [Fin.cast_refl, id_eq]
    have hdet : (Matrix.of fun i j : Fin 3 ↦
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) ![vec6 t q.1, vec6 t q.2]
          (EuclideanSpace.single (2 : Fin 3) 1) j) i).det =
        scale6 t q.1 * scale6 t q.2 * (det2Col6 q.1 q.2 : ℝ) := by
      rw [Matrix.det_fin_three]
      dsimp only [Matrix.of_apply, Fin.snoc, Fin.cast_refl, id_eq, vec6, det2Col6, det2Int,
        WithLp.ofLp_toLp, EuclideanSpace.single, Pi.single_apply]
      norm_num; ring
    have hs : scale6 t q.1 * scale6 t q.2 = if has4Pair q then t else 1 := by
      simp only [scale6, has4Pair]
      by_cases h1 : q.1 = 4 <;> by_cases h2 : q.2 = 4
      · exact absurd (h1.trans h2.symm) h12.ne
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hpos_s : 0 < if has4Pair q then t else 1 := by split_ifs <;> linarith
    rw [hdet, hs, abs_mul, abs_of_pos hpos_s, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast, Real.mul_rpow hpos_s.le (Nat.cast_nonneg _)]
    split_ifs <;> simp [htp]

private lemma counterexample_weak_finThree_gt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ U : Fin 6 → EuclideanSpace ℝ (Fin 3),
      let v := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      0 < determinantDen U v p (indexSlice 6 1 5) ∧
      0 < determinantDen U v p (indexSlice 6 1 6) ∧
      determinantRatio U v p 1 6 < determinantRatio U v p 1 5 := by
  have hp₀ : (0 : ℝ) < p := by linarith
  have hconc := (Real.strictConcaveOn_rpow (p := p - 1) (by linarith) (by linarith)).2
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (4 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    (show (0 : ℝ) < 1 / 3 by norm_num) (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  rw [show (1 / 3 : ℝ) * 1 + (2 / 3 : ℝ) * 4 = 3 by norm_num] at hconc
  have h3p : (3 : ℝ) ^ p = 3 * (3 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add_one (by norm_num)]
    ring_nf
  have h4p : (4 : ℝ) ^ p = 4 * (4 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add_one (by norm_num)]
    ring_nf
  let A : ℝ := 2 * (3 : ℝ) ^ p - (4 : ℝ) ^ p - 2
  let B : ℝ := (4 : ℝ) ^ p + 2 * (3 : ℝ) ^ p - 7 * (2 : ℝ) ^ p - 6
  have hA : 0 < A := by dsimp [A]; linarith
  let ε : ℝ := 2 * A / (|B| + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let t : ℝ := ε ^ (1 / p)
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hε _
  have htp : t ^ p = ε := by
    dsimp [t]; rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp₀.ne', Real.rpow_one]
  refine ⟨vec6 t, ?_⟩; dsimp only
  have hS3 : ∀ q ∈ triples6, Int.natAbs (det3Col6 q.1 q.2.1 q.2.2) ∈ [0, 1, 2, 3, 4] :=
    fun q hq ↦ List.contains_iff_mem.mp (List.all_eq_true.mp (by decide :
      (triples6.all fun q ↦ [0, 1, 2, 3, 4].contains (Int.natAbs (det3Col6 q.1 q.2.1 q.2.2))) =
        true) q hq)
  have hS2 : ∀ q ∈ pairs6, Int.natAbs (det2Col6 q.1 q.2) ∈ [0, 1, 2] :=
    fun q hq ↦ List.contains_iff_mem.mp (List.all_eq_true.mp (by decide :
      (pairs6.all fun q ↦ [0, 1, 2].contains (Int.natAbs (det2Col6 q.1 q.2))) = true) q hq)
  have hnum15 : determinantNum (vec6 t) p (indexSlice 6 1 5) =
      4 * (2 : ℝ) ^ p + ((4 : ℝ) ^ p + 2 * (3 : ℝ) ^ p + (2 : ℝ) ^ p + 2) * ε := by
    rw [num_vec6_eq ht₀ htp _ (by decide) hS3 1 5 [(4, 2)] [(2, 1), (1, 2), (2, 3), (1, 4)]
      (by decide) (by decide)]
    simp [listEvalPow]; ring
  have hden15 : determinantDen (vec6 t) (EuclideanSpace.single 2 1) p (indexSlice 6 1 5) =
      4 * (2 : ℝ) ^ p + 4 * ε := by
    rw [den_vec6_eq ht₀ htp _ (by decide) hS2 1 5 [(2, 0), (4, 2)] [(4, 1)]
      (by decide) (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hnum16 : determinantNum (vec6 t) p (indexSlice 6 1 6) =
      4 * (2 : ℝ) ^ p + 4 + ((4 : ℝ) ^ p + 2 * (3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p + 4) * ε := by
    rw [num_vec6_eq ht₀ htp _ (by decide) hS3 1 6 [(2, 0), (4, 1), (4, 2)]
      [(4, 1), (3, 2), (2, 3), (1, 4)] (by decide) (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden16 : determinantDen (vec6 t) (EuclideanSpace.single 2 1) p (indexSlice 6 1 6) =
      4 * (2 : ℝ) ^ p + 4 + 5 * ε := by
    rw [den_vec6_eq ht₀ htp _ (by decide) hS2 1 6 [(2, 0), (4, 1), (4, 2)] [(5, 1)]
      (by decide) (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden15_pos :
      0 < determinantDen (vec6 t) (EuclideanSpace.single 2 1) p (indexSlice 6 1 5) := by
    rw [hden15]; positivity
  have hden16_pos :
      0 < determinantDen (vec6 t) (EuclideanSpace.single 2 1) p (indexSlice 6 1 6) := by
    rw [hden16]; positivity
  refine ⟨hden15_pos, hden16_pos, ?_⟩
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    div_lt_div_iff₀ hden16_pos hden15_pos, hnum16, hden15, hnum15, hden16]
  have hlin : 0 < 4 * A + B * ε := by
    have hB_bound : |B| * ε ≤ 2 * A := by
      dsimp [ε]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < |B| + 1)]
      nlinarith [abs_nonneg B]
    have hneg : -(|B| * ε) ≤ B * ε := by nlinarith [neg_abs_le B]
    linarith
  have h4_eq : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hid :
      (4 * (2 : ℝ) ^ p + ((4 : ℝ) ^ p + 2 * (3 : ℝ) ^ p + (2 : ℝ) ^ p + 2) * ε) *
          (4 * (2 : ℝ) ^ p + 4 + 5 * ε) -
        (4 * (2 : ℝ) ^ p + 4 + ((4 : ℝ) ^ p + 2 * (3 : ℝ) ^ p + 3 * (2 : ℝ) ^ p + 4) * ε) *
          (4 * (2 : ℝ) ^ p + 4 * ε) =
      ε * (4 * A + B * ε) := by
    dsimp [A, B]; rw [h4_eq]; ring
  nlinarith [mul_pos hε hlin]

private def vec7 (j : Fin 7) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![((col7 j).1 : ℝ), (col7 j).2.1, (col7 j).2.2.1, (col7 j).2.2.2]

private lemma det_fin_four_cols (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of fun i j : Fin 4 ↦ ![v₀, v₁, v₂, v₃] j i).det =
      v₀ 0 * (v₁ 1 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₂ 1 * (v₁ 2 * v₃ 3 - v₁ 3 * v₃ 2) +
        v₃ 1 * (v₁ 2 * v₂ 3 - v₁ 3 * v₂ 2)) -
      v₁ 0 * (v₀ 1 * (v₂ 2 * v₃ 3 - v₂ 3 * v₃ 2) - v₂ 1 * (v₀ 2 * v₃ 3 - v₀ 3 * v₃ 2) +
        v₃ 1 * (v₀ 2 * v₂ 3 - v₀ 3 * v₂ 2)) +
      v₂ 0 * (v₀ 1 * (v₁ 2 * v₃ 3 - v₁ 3 * v₃ 2) - v₁ 1 * (v₀ 2 * v₃ 3 - v₀ 3 * v₃ 2) +
        v₃ 1 * (v₀ 2 * v₁ 3 - v₀ 3 * v₁ 2)) -
      v₃ 0 * (v₀ 1 * (v₁ 2 * v₂ 3 - v₁ 3 * v₂ 2) - v₁ 1 * (v₀ 2 * v₂ 3 - v₀ 3 * v₂ 2) +
        v₂ 1 * (v₀ 2 * v₁ 3 - v₀ 3 * v₁ 2)) := by
  have hs0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> decide
  have hs1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> decide
  have hs2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> decide
  have hs3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> decide
  have hsucc : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by ext i; fin_cases i <;> decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three]
  simp [hsucc, hs0, hs1, hs2, hs3]
  ring

private lemma num_vec7_eq {p : ℝ} (S : List ℕ) (hnd : S.Nodup)
    (hS : ∀ q ∈ quads7, Int.natAbs (det4Col7 q.1 q.2.1 q.2.2.1 q.2.2.2) ∈ S)
    (a b : ℕ) (L : List (ℕ × ℕ)) (hL : histQuads7 S a b = L) :
    determinantNum vec7 p (indexSlice 7 a b) = listEvalPow L p := by
  rw [determinantNum_def, sum_powersetCard_dite_rpow]
  let inS := fun a b (q : Fin 7 × Fin 7 × Fin 7 × Fin 7) ↦
    inSlice7 a b q.1 && inSlice7 a b q.2.1 && inSlice7 a b q.2.2.1 && inSlice7 a b q.2.2.2
  rw [sum_powersetCard_list quads7 (by decide)
      (fun q ↦ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin 7))) inS 4 _
      (fun q ↦ (Int.natAbs (det4Col7 q.1 q.2.1 q.2.2.1 q.2.2.2) : ℝ) ^ p) ?_ ?_ ?_ ?_ a b,
    sum_list_fiber quads7 (inS a b)
      (fun q ↦ Int.natAbs (det4Col7 q.1 q.2.1 q.2.2.1 q.2.2.2)) S hnd hS p,
    sum_eq_listEvalPow S _ L hL p]
  · intro a' b' q hq hP
    simp only [inS, inSlice7, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.1.1)
      (Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.1.2)
        (Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.2)
          (Finset.singleton_subset_iff.mpr (mem_indexSlice_iff.mpr hP.2)))),
      quadFin_card (quads7_sorted q hq)⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨ha, hb, hc, hd⟩ := quadFin_inj (quads7_sorted q₁ hq₁) (quads7_sorted q₂ hq₂) heq
    rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩; simp_all
  · intro a' b' M hM
    rw [Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
    have hlt : emb 0 < emb 1 ∧ emb 1 < emb 2 ∧ emb 2 < emb 3 :=
      ⟨emb.strictMono (by decide), emb.strictMono (by decide), emb.strictMono (by decide)⟩
    refine ⟨(emb 0, emb 1, emb 2, emb 3), mem_quads7_of_lt _ _ _ _ hlt.1 hlt.2.1 hlt.2.2, ?_,
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
        (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 1)
          (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 2)
            (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 3)))))
        (by rw [hM.2, quadFin_card hlt])⟩
    simp only [inS, inSlice7, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 0)),
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 1))⟩,
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 2))⟩,
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 3))⟩
  · intro q hq
    have hlt := quads7_sorted q hq; have hcard := quadFin_card hlt
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    have hw : (fun r : Fin 4 ↦
        vec7 (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin 7)).orderEmbOfFin hcard r)) =
        ![vec7 q.1, vec7 q.2.1, vec7 q.2.2.1, vec7 q.2.2.2] := by
      ext r; rw [orderEmbOfFin_quad hlt hcard]; fin_cases r <;> rfl
    rw [hw, fullAbsDet_def]
    have hdet : (Matrix.of fun i j : Fin 4 ↦
        (![vec7 q.1, vec7 q.2.1, vec7 q.2.2.1, vec7 q.2.2.2] j) i).det =
        (det4Col7 q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) := by
      rw [det_fin_four_cols]
      dsimp only [det4Col7, det4Int, det3Int, tail4, vec7, WithLp.ofLp_toLp]
      simp
    rw [hdet, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma den_vec7_eq {p : ℝ} (S : List ℕ) (hnd : S.Nodup)
    (hS : ∀ q ∈ triples7, Int.natAbs (det3ProjCol7 q.1 q.2.1 q.2.2) ∈ S)
    (a b : ℕ) (L : List (ℕ × ℕ)) (hL : histTriples7 S a b = L) :
    determinantDen vec7 (EuclideanSpace.single 1 1) p (indexSlice 7 a b) = listEvalPow L p := by
  rw [determinantDen_def]; simp only [show 4 - 1 = 3 from rfl, sum_powersetCard_dite_rpow]
  let inS := fun a b (q : Fin 7 × Fin 7 × Fin 7) ↦
    inSlice7 a b q.1 && inSlice7 a b q.2.1 && inSlice7 a b q.2.2
  rw [sum_powersetCard_list triples7 (by decide)
      (fun q ↦ ({q.1, q.2.1, q.2.2} : Finset (Fin 7))) inS 3 _
      (fun q ↦ (Int.natAbs (det3ProjCol7 q.1 q.2.1 q.2.2) : ℝ) ^ p) ?_ ?_ ?_ ?_ a b,
    sum_list_fiber triples7 (inS a b)
      (fun q ↦ Int.natAbs (det3ProjCol7 q.1 q.2.1 q.2.2)) S hnd hS p,
    sum_eq_listEvalPow S _ L hL p]
  · intro a' b' q hq hP
    simp only [inS, inSlice7, Bool.and_eq_true, decide_eq_true_eq] at hP
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.1)
      (Finset.insert_subset (mem_indexSlice_iff.mpr hP.1.2)
        (Finset.singleton_subset_iff.mpr (mem_indexSlice_iff.mpr hP.2))),
      tripleFin_card (triples7_sorted q hq)⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨ha, hb, hc⟩ := tripleFin_inj (triples7_sorted q₁ hq₁) (triples7_sorted q₂ hq₂) heq
    rcases q₁ with ⟨a₁, b₁, c₁⟩; rcases q₂ with ⟨a₂, b₂, c₂⟩; simp_all
  · intro a' b' M hM
    rw [Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
    have hlt : emb 0 < emb 1 ∧ emb 1 < emb 2 :=
      ⟨emb.strictMono (by decide), emb.strictMono (by decide)⟩
    refine ⟨(emb 0, emb 1, emb 2), mem_triples7_of_lt _ _ _ hlt.1 hlt.2, ?_,
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
        (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 1)
          (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 2))))
        (by rw [hM.2, tripleFin_card hlt])⟩
    simp only [inS, inSlice7, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 0)),
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 1))⟩,
      mem_indexSlice_iff.mp (hM.1 (M.orderEmbOfFin_mem hM.2 2))⟩
  · intro q hq
    have hlt := triples7_sorted q hq; have hcard := tripleFin_card hlt
    rw [dite_eq_left_of_eq_true (eq_true hcard)]
    have hw : (fun k : Fin 3 ↦
        vec7 (({q.1, q.2.1, q.2.2} : Finset (Fin 7)).orderEmbOfFin hcard k)) =
        ![vec7 q.1, vec7 q.2.1, vec7 q.2.2] := by
      ext k; rw [orderEmbOfFin_triple hlt hcard]; fin_cases k <;> rfl
    rw [hw, projAbsDet_eq_fullAbsDet_snoc (by omega)
      (by simp : ‖EuclideanSpace.single (1 : Fin 4) (1 : ℝ)‖ = 1), fullAbsDet_def]
    simp only [Fin.cast_refl, id_eq]
    have hsnoc :
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 4)) ![vec7 q.1, vec7 q.2.1, vec7 q.2.2]
          (EuclideanSpace.single (1 : Fin 4) 1) =
        ![vec7 q.1, vec7 q.2.1, vec7 q.2.2, EuclideanSpace.single (1 : Fin 4) 1] := by
      ext j; fin_cases j <;> rfl
    have hdet : (Matrix.of fun i j : Fin 4 ↦
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 4)) ![vec7 q.1, vec7 q.2.1, vec7 q.2.2]
          (EuclideanSpace.single (1 : Fin 4) 1) j) i).det =
        (det3ProjCol7 q.1 q.2.1 q.2.2 : ℝ) := by
      rw [hsnoc, det_fin_four_cols]
      dsimp only [det3ProjCol7, det3Int, drop1_4, vec7, WithLp.ofLp_toLp]
      simp [EuclideanSpace.single]
    rw [hdet, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma counterexample_weak_finFour_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let v := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
    0 < determinantDen vec7 v p (indexSlice 7 1 6) ∧
    0 < determinantDen vec7 v p (indexSlice 7 1 7) ∧
    determinantRatio vec7 v p 1 7 < determinantRatio vec7 v p 1 6 := by
  intro v
  have hS4 : ∀ q ∈ quads7, Int.natAbs (det4Col7 q.1 q.2.1 q.2.2.1 q.2.2.2) ∈ [0, 1, 2, 3, 6] :=
    fun q hq ↦ List.contains_iff_mem.mp (List.all_eq_true.mp (by decide :
      (quads7.all fun q ↦ [0, 1, 2, 3, 6].contains
        (Int.natAbs (det4Col7 q.1 q.2.1 q.2.2.1 q.2.2.2))) = true) q hq)
  have hS3 : ∀ q ∈ triples7, Int.natAbs (det3ProjCol7 q.1 q.2.1 q.2.2) ∈ [0, 1, 2, 3, 6] :=
    fun q hq ↦ List.contains_iff_mem.mp (List.all_eq_true.mp (by decide :
      (triples7.all fun q ↦ [0, 1, 2, 3, 6].contains
        (Int.natAbs (det3ProjCol7 q.1 q.2.1 q.2.2))) = true) q hq)
  have hnum16 : determinantNum vec7 p (indexSlice 7 1 6) =
      3 + (2 : ℝ) ^ p + 5 * (3 : ℝ) ^ p + 3 * (6 : ℝ) ^ p := by
    rw [num_vec7_eq _ (by decide) hS4 1 6 [(3, 0), (3, 1), (1, 2), (5, 3), (3, 6)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden16 : determinantDen vec7 v p (indexSlice 7 1 6) =
      5 + 4 * (2 : ℝ) ^ p + 3 * (3 : ℝ) ^ p + 5 * (6 : ℝ) ^ p := by
    rw [den_vec7_eq _ (by decide) hS3 1 6 [(3, 0), (5, 1), (4, 2), (3, 3), (5, 6)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hnum17 : determinantNum vec7 p (indexSlice 7 1 7) =
      5 + 3 * (2 : ℝ) ^ p + 7 * (3 : ℝ) ^ p + 5 * (6 : ℝ) ^ p := by
    rw [num_vec7_eq _ (by decide) hS4 1 7 [(15, 0), (5, 1), (3, 2), (7, 3), (5, 6)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden17 : determinantDen vec7 v p (indexSlice 7 1 7) =
      8 + 9 * (2 : ℝ) ^ p + 4 * (3 : ℝ) ^ p + 8 * (6 : ℝ) ^ p := by
    rw [den_vec7_eq _ (by decide) hS3 1 7 [(6, 0), (8, 1), (9, 2), (4, 3), (8, 6)] (by decide)]
    simp [listEvalPow, Real.zero_rpow hp₀.ne']; ring
  have hden16_pos : 0 < determinantDen vec7 v p (indexSlice 7 1 6) := by
    rw [hden16]; positivity
  have hden17_pos : 0 < determinantDen vec7 v p (indexSlice 7 1 7) := by
    rw [hden17]; positivity
  refine ⟨hden16_pos, hden17_pos, ?_⟩
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    div_lt_div_iff₀ hden17_pos hden16_pos, hnum16, hden16, hnum17, hden17]
  let a : ℝ := (2 : ℝ) ^ p
  let b : ℝ := (3 : ℝ) ^ p
  have ha1 : 1 < a := by simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hp₀
  have ha2 : a < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp₁
  have hb1 : 1 < b := by simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hp₀
  have hab : a < b := Real.rpow_lt_rpow (by norm_num) (by norm_num) hp₀
  have hb_frac : b < (3 / 2 : ℝ) * a := by
    have hdiv : (3 / 2 : ℝ) ^ p < (3 / 2 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3 / 2) hp₁
    rw [Real.div_rpow (by norm_num) (by norm_num)] at hdiv
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < a)).mp hdiv
  have h6 : (6 : ℝ) ^ p = a * b := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hterm1 : 0 < -1 + 2 * b := by linarith
  have hterm2 : 0 < -3 * a ^ 2 + 10 * a * b - b ^ 2 := by
    have ha_sq : a ^ 2 < a * b := by nlinarith
    have hb_sq : b ^ 2 < (3 / 2 : ℝ) * a * b := by nlinarith
    have hab_pos : 0 < a * b := by positivity
    linarith
  have hterm3 : 0 < a * b ^ 2 * (2 - a) := by positivity
  rw [h6]
  have hid :
      (3 + a + 5 * b + 3 * (a * b)) * (8 + 9 * a + 4 * b + 8 * (a * b)) -
        (5 + 3 * a + 7 * b + 5 * (a * b)) * (5 + 4 * a + 3 * b + 5 * (a * b)) =
      (-1 + 2 * b) + (-3 * a ^ 2 + 10 * a * b - b ^ 2) + a * b ^ 2 * (2 - a) := by ring
  linarith

private lemma weak_counterexample_step {p : ℝ} (hp₀ : 0 < p) {d M : ℕ} (hd : 1 ≤ d)
    (U : Fin (M + 1) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hden_pref : 0 < determinantDen U v p (indexSlice (M + 1) 1 M))
    (hden_all : 0 < determinantDen U v p (indexSlice (M + 1) 1 (M + 1)))
    (hratio : determinantRatio U v p 1 (M + 1) < determinantRatio U v p 1 M) :
    ∃ (U' : Fin (M + 2) → EuclideanSpace ℝ (Fin (d + 1))) (v' : EuclideanSpace ℝ (Fin (d + 1))),
      ‖v'‖ = 1 ∧
      0 < determinantDen U' v' p (indexSlice (M + 2) 1 (M + 1)) ∧
      0 < determinantDen U' v' p (indexSlice (M + 2) 1 (M + 2)) ∧
      determinantRatio U' v' p 1 (M + 2) < determinantRatio U' v' p 1 (M + 1) := by
  let v' : EuclideanSpace ℝ (Fin (d + 1)) := embedLast v
  have hv' : ‖v'‖ = 1 := embedLast_norm hv
  let U' : Fin (M + 2) → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦
    if h1 : k.1 < M then embedLast (U ⟨k.1, by omega⟩)
    else if k.1 = M then basisLast d
    else embedLast (U ⟨M, by omega⟩)
  refine ⟨U', v', hv', ?_⟩
  let i₀ : Fin (M + 2) := ⟨M, by omega⟩
  have hu₀ : U' i₀ = basisLast d := by dsimp only [U', i₀]; split_ifs <;> first | omega | rfl
  let embL : Fin M ↪ Fin (M + 1) :=
    { toFun := fun j ↦ ⟨j.1, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h) }
  let embL' : Fin M ↪ Fin (M + 2) :=
    { toFun := fun j ↦ ⟨j.1, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h) }
  let embA' : Fin (M + 1) ↪ Fin (M + 2) :=
    { toFun := fun j ↦ if j.1 < M then ⟨j.1, by omega⟩ else ⟨M + 1, by omega⟩
      inj' := fun a b h ↦ by
        have hv1 := congrArg Fin.val h
        by_cases ha : a.1 < M <;> by_cases hb : b.1 < M <;>
          simp only [ha, hb, ↓reduceIte] at hv1 <;> exact Fin.ext (by omega) }
  have hembL : ∀ j : Fin M, (embL j).1 = j.1 := fun _ ↦ rfl
  have hembL' : ∀ j : Fin M, (embL' j).1 = j.1 := fun _ ↦ rfl
  have hembA' : ∀ j : Fin (M + 1), (embA' j).1 = if j.1 < M then j.1 else M + 1 := fun j ↦ by
    change (if j.1 < M then (⟨j.1, by omega⟩ : Fin (M + 2)) else ⟨M + 1, by omega⟩).1 =
      if j.1 < M then j.1 else M + 1
    split_ifs <;> rfl
  have hmap_pref : (Finset.univ : Finset (Fin M)).map embL = indexSlice (M + 1) 1 M := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff, Fin.ext_iff,
      hembL]
    exact ⟨fun ⟨j, hj⟩ ↦ by have := j.isLt; omega, fun ⟨_, hx⟩ ↦ ⟨⟨x.1, by omega⟩, rfl⟩⟩
  obtain ⟨hnum_pref, hden_pref'⟩ := insert_one_basisLast_num_den hd
    (fun j ↦ U (embL j)) hv hp₀ U' embL'
    (fun j ↦ by
      have hj := j.isLt; dsimp only [U']
      split_ifs with h1
      · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext (by dsimp; rw [hembL', hembL]))
      all_goals (exfalso; rw [hembL'] at h1; exact h1 hj))
    (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, i₀, hembL']
      intro j; omega) hu₀
  have hmapL := map_embedding_num_den embL U v p Finset.univ
  have hI_pref : insert i₀ (Finset.univ.map embL') = indexSlice (M + 2) 1 (M + 1) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
      mem_indexSlice_iff, Fin.ext_iff, i₀, hembL']
    refine ⟨(by rintro (hk | ⟨j, hj⟩); { omega }; { have := j.isLt; omega }), fun ⟨_, hk⟩ ↦
      if h : k.1 = M then Or.inl h else Or.inr ⟨⟨k.1, by omega⟩, rfl⟩⟩
  rw [hI_pref, ← hmapL.1, hmap_pref] at hnum_pref
  rw [hI_pref, ← hmapL.2, hmap_pref] at hden_pref'
  obtain ⟨hnum_all, hden_all'⟩ := insert_one_basisLast_num_den hd U hv hp₀ U' embA'
    (fun j ↦ by
      have hj := j.isLt; dsimp only [U']
      by_cases hjlt : j.1 < M
      · have hval : (embA' j).1 = j.1 := by simp [hembA', hjlt]
        split_ifs with h1
        · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext hval)
        all_goals (exfalso; rw [hval] at h1; exact h1 hjlt)
      · have hval : (embA' j).1 = M + 1 := by simp [hembA', hjlt]
        split_ifs with h1 h2
        · exfalso; rw [hval] at h1; omega
        · exfalso; rw [hval] at h2; omega
        · exact congrArg (fun idx ↦ embedLast (U idx)) (Fin.ext (by dsimp; omega)))
    (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, Fin.ext_iff, i₀, hembA']
      intro j; split_ifs <;> omega) hu₀
  have hI_all : insert i₀ (Finset.univ.map embA') = indexSlice (M + 2) 1 (M + 2) := by
    ext k; have hklt := k.isLt
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, mem_indexSlice_iff,
      Fin.ext_iff, i₀, hembA']
    refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
    by_cases h1 : k.1 < M
    · exact Or.inr ⟨⟨k.1, by omega⟩, by simp [h1]⟩
    · by_cases h2 : k.1 = M
      · exact Or.inl h2
      · exact Or.inr ⟨⟨M, by omega⟩, by simp; omega⟩
  rw [hI_all, ← indexSlice_one_self (M + 1)] at hnum_all hden_all'
  refine ⟨by rw [hden_pref']; exact hden_pref, by rw [hden_all']; exact hden_all, ?_⟩
  rw [determinantRatio_def, determinantRatioOn_def, determinantRatio_def, determinantRatioOn_def,
    hnum_pref, hden_pref', hnum_all, hden_all']
  simpa only [determinantRatio_def, determinantRatioOn_def] using hratio

/-- Negative part of `thm:determinant-ineq-weak` for `1 < p < 2` and `n ≥ 3`: there exist
`N' ≤ N`, a family `U` of `N` vectors in `ℝ^n`, and a unit vector `v` with positive
denominators on `[1, N']` and `[1, N]` such that
$R_{\mathcal{U},v}^{(p)}[1,N] < R_{\mathcal{U},v}^{(p)}[1,N']$. -/
theorem exists_determinantRatio_weak_counterexample_gt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ (N' N : ℕ) (U : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
      N' ≤ N ∧ ‖v‖ = 1 ∧
      0 < determinantDen U v p (indexSlice N 1 N') ∧
      0 < determinantDen U v p (indexSlice N 1 N) ∧
      determinantRatio U v p 1 N < determinantRatio U v p 1 N' := by
  suffices h : ∀ m : ℕ,
      ∃ (M : ℕ) (U : Fin (M + 1) → EuclideanSpace ℝ (Fin (m + 3)))
        (v : EuclideanSpace ℝ (Fin (m + 3))),
        ‖v‖ = 1 ∧
        0 < determinantDen U v p (indexSlice (M + 1) 1 M) ∧
        0 < determinantDen U v p (indexSlice (M + 1) 1 (M + 1)) ∧
        determinantRatio U v p 1 (M + 1) < determinantRatio U v p 1 M by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨M, U, v, hv, hd1, hd2, hlt⟩ := h m
    exact ⟨M, M + 1, U, v, Nat.le_succ M, hv, hd1, hd2, hlt⟩
  intro m; induction m with
  | zero =>
    obtain ⟨U, hd1, hd2, hlt⟩ := counterexample_weak_finThree_gt_one hp1 hp2
    exact ⟨5, U, EuclideanSpace.single 2 1, by simp, hd1, hd2, hlt⟩
  | succ m ih =>
    obtain ⟨M, U, v, hv, hd1, hd2, hlt⟩ := ih
    obtain ⟨U', v', hv', hd1', hd2', hlt'⟩ :=
      weak_counterexample_step (by linarith) (by omega) U v hv hd1 hd2 hlt
    exact ⟨M + 1, U', v', hv', hd1', hd2', hlt'⟩

/-- Negative part of `thm:determinant-ineq-weak` for `0 < p < 1` and `n ≥ 4`: there exist
`N' ≤ N`, a family `U` of `N` vectors in `ℝ^n`, and a unit vector `v` with positive
denominators on `[1, N']` and `[1, N]` such that
$R_{\mathcal{U},v}^{(p)}[1,N] < R_{\mathcal{U},v}^{(p)}[1,N']$. -/
theorem exists_determinantRatio_weak_counterexample_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {n : ℕ} (hn : 4 ≤ n) :
    ∃ (N' N : ℕ) (U : Fin N → EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
      N' ≤ N ∧ ‖v‖ = 1 ∧
      0 < determinantDen U v p (indexSlice N 1 N') ∧
      0 < determinantDen U v p (indexSlice N 1 N) ∧
      determinantRatio U v p 1 N < determinantRatio U v p 1 N' := by
  suffices h : ∀ m : ℕ,
      ∃ (M : ℕ) (U : Fin (M + 1) → EuclideanSpace ℝ (Fin (m + 4)))
        (v : EuclideanSpace ℝ (Fin (m + 4))),
        ‖v‖ = 1 ∧
        0 < determinantDen U v p (indexSlice (M + 1) 1 M) ∧
        0 < determinantDen U v p (indexSlice (M + 1) 1 (M + 1)) ∧
        determinantRatio U v p 1 (M + 1) < determinantRatio U v p 1 M by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    obtain ⟨M, U, v, hv, hd1, hd2, hlt⟩ := h m
    exact ⟨M, M + 1, U, v, Nat.le_succ M, hv, hd1, hd2, hlt⟩
  intro m; induction m with
  | zero =>
    obtain ⟨hd1, hd2, hlt⟩ := counterexample_weak_finFour_lt_one hp₀ hp₁
    exact ⟨6, vec7, EuclideanSpace.single 1 1, by simp, hd1, hd2, hlt⟩
  | succ m ih =>
    obtain ⟨M, U, v, hv, hd1, hd2, hlt⟩ := ih
    obtain ⟨U', v', hv', hd1', hd2', hlt'⟩ :=
      weak_counterexample_step hp₀ (by omega) U v hv hd1 hd2 hlt
    exact ⟨M + 1, U', v', hv', hd1', hd2', hlt'⟩

/-- Question D (`ques:p-determinant-weak`) fails for every `1 < p < 2` in every dimension
`n ≥ 3`. -/
theorem not_weakDeterminantQuestion_gt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {n : ℕ} (hn : 3 ≤ n) : ¬ WeakDeterminantQuestion p n := by
  intro h
  rw [weakDeterminantQuestion_iff] at h
  obtain ⟨N', N, U, v, hle, hv, _, _, hlt⟩ :=
    exists_determinantRatio_weak_counterexample_gt_one hp1 hp2 hn
  exact absurd (h hle U v hv) hlt.not_ge

/-- Question D (`ques:p-determinant-weak`) fails for every `0 < p < 1` in every dimension
`n ≥ 4`. -/
theorem not_weakDeterminantQuestion_four_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {n : ℕ} (hn : 4 ≤ n) : ¬ WeakDeterminantQuestion p n := by
  intro h
  rw [weakDeterminantQuestion_iff] at h
  obtain ⟨N', N, U, v, hle, hv, _, _, hlt⟩ :=
    exists_determinantRatio_weak_counterexample_lt_one hp₀ hp₁ hn
  exact absurd (h hle U v hv) hlt.not_ge

end WeakCounterexamples

end

end Papers.arxiv_2608_24081
