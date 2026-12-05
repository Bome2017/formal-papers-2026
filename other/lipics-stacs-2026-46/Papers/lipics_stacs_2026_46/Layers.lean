module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Goncharov, Alexander S. Kulikov,
   and Georgie Levtsov, "Smaller Circuits for Bit Addition", LIPIcs STACS 2026
   (lipics-stacs-2026-46), DOI: https://doi.org/10.4230/LIPIcs.STACS.2026.46.
   Original paper copyright (c) Mikhail Goncharov, Alexander S. Kulikov, and Georgie Levtsov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2026_46.Blocks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layer-Reduction Invariants and Dadda's `5n - 3m` Bound

Formalizes list-based significance layer accounting (`listMin`, `activeSet`, `evalLayerList`),
invariance of active output positions under column compression (`activeSet_reduce_min`),
extraction of `bitAdd s` from reduced layers (`bitAdd_subset_done`), and Dadda's baseline upper
bound `fullCircuitSize (bitAdd s) ≤ 5 * n - 3 * outCount s`.
-/

public section

namespace Papers.lipics_stacs_2026_46

open Cslib Cslib.Circuits

/-- Minimum element of a non-empty list of natural numbers. -/
@[expose] def listMin : (L : List ℕ) → L ≠ [] → ℕ
  | [a], _ => a
  | a :: b :: t, _ => min a (listMin (b :: t) (by simp))

theorem listMin_mem : ∀ (L : List ℕ) (h : L ≠ []), listMin L h ∈ L
  | [a], _ => by simp [listMin]
  | a :: b :: t, _ => by
    simp only [listMin]
    rcases le_total a (listMin (b :: t) (by simp)) with hle | hle
    · rw [min_eq_left hle]; exact List.mem_cons_self
    · rw [min_eq_right hle]; exact List.mem_cons_of_mem _ (listMin_mem (b :: t) _)

theorem listMin_le : ∀ (L : List ℕ) (h : L ≠ []) {x : ℕ}, x ∈ L → listMin L h ≤ x
  | [a], _, x, hx => by simp_all [listMin]
  | a :: b :: t, _, x, hx => by
    simp only [listMin]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (listMin_le (b :: t) _ hx')

/-- Active significance positions of a list of bit-layer numbers. -/
def activeSet (L : List ℕ) : Finset ℕ :=
  activePositions (fun i : Fin L.length => L[i])

private theorem sum_fin_filter_list (L : List ℕ) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L.length => L[i] ≤ t), 2 ^ L[i] =
      ((L.filter (fun a => decide (a ≤ t))).map (2 ^ ·)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [Finset.sum_filter]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have hhead : (if (a :: rest)[(0 : Fin (rest.length + 1))] ≤ t then
        2 ^ (a :: rest)[(0 : Fin (rest.length + 1))] else 0) =
        if a ≤ t then 2 ^ a else 0 := rfl
    have hrest : (∑ i : Fin rest.length,
        if (a :: rest)[i.succ] ≤ t then 2 ^ (a :: rest)[i.succ] else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin rest.length => rest[i] ≤ t), 2 ^ rest[i] := by
      rw [Finset.sum_filter]; rfl
    rw [hhead, hrest, ih, List.filter_cons]
    by_cases ha : a ≤ t
    · simp [ha]
    · simp [ha]

theorem mem_activeSet_iff (L : List ℕ) (t : ℕ) :
    t ∈ activeSet L ↔ 2 ^ t ≤ ((L.filter (fun a => decide (a ≤ t))).map (2 ^ ·)).sum := by
  unfold activeSet
  rw [mem_activePositions_iff_sum_ge, sum_fin_filter_list]

theorem activeSet_eq_activePositions {n : ℕ} (s : Fin n → ℕ) :
    activeSet (List.ofFn s) = activePositions s := by
  ext t
  rw [mem_activeSet_iff, mem_activePositions_iff_sum_ge, ← sum_fin_filter_list (List.ofFn s) t]
  let he : Fin (List.ofFn s).length ≃ Fin n := (Fin.castOrderIso List.length_ofFn).toEquiv
  rw [Finset.sum_filter, Finset.sum_filter]
  have hsum : (∑ i : Fin (List.ofFn s).length,
        if (List.ofFn s)[i] ≤ t then 2 ^ (List.ofFn s)[i] else 0) =
      ∑ j : Fin n, if s j ≤ t then 2 ^ s j else 0 :=
    Fintype.sum_equiv he _ _ (fun i => by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl)
  rw [hsum]

theorem activeSet_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    activeSet L₁ = activeSet L₂ := by
  ext t
  simp only [mem_activeSet_iff]
  rw [((h.filter _).map _).sum_eq]

theorem activeSet_card_le (L : List ℕ) : (activeSet L).card ≤ L.length := by
  simpa [activeSet, outCount_eq] using outCount_le (fun i : Fin L.length => L[i])

theorem activeSet_empty : activeSet [] = ∅ := by
  ext t
  rw [mem_activeSet_iff]
  simp

theorem perm_filter_eq_append_ne {α : Type*} (f : α → ℕ) (k : ℕ) :
    ∀ L : List α,
      L.Perm (L.filter (fun p => decide (f p = k)) ++ L.filter (fun p => decide (f p ≠ k)))
  | [] => .nil
  | a :: t => by
    by_cases ha : f a = k
    · have h1 : decide (f a = k) = true := decide_eq_true ha
      have h2 : decide (f a ≠ k) = false := decide_eq_false (not_not.mpr ha)
      simp only [List.filter_cons, h1, h2]
      exact (perm_filter_eq_append_ne f k t).cons a
    · have h1 : decide (f a = k) = false := decide_eq_false ha
      have h2 : decide (f a ≠ k) = true := decide_eq_true ha
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
      exact ((perm_filter_eq_append_ne f k t).cons a).trans List.perm_middle.symm

private theorem dvd_sum_filter_pow (rest : List ℕ) {k : ℕ} (hgt : ∀ a ∈ rest, k + 1 ≤ a)
    (t : ℕ) : 2 ^ (k + 1) ∣ ((rest.filter (fun a => decide (a ≤ t))).map (2 ^ ·)).sum := by
  induction rest with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih (fun b hb => hgt b (List.mem_cons_of_mem _ hb))
    rw [List.filter_cons]
    by_cases ha : a ≤ t
    · simp only [decide_eq_true ha]
      exact Nat.dvd_add (Nat.pow_dvd_pow 2 (hgt a (List.mem_cons_self ..))) ih'
    · simp only [decide_eq_false ha]
      exact ih'

theorem activeSet_reduce_min (k l : ℕ) (hl : 1 ≤ l) (rest : List ℕ) (hgt : ∀ a ∈ rest, k < a) :
    k ∈ activeSet (List.replicate l k ++ rest) ∧
    activeSet (List.replicate (l / 2) (k + 1) ++ rest) =
      (activeSet (List.replicate l k ++ rest)).erase k := by
  have hk_mem : k ∈ activeSet (List.replicate l k ++ rest) := by
    rw [mem_activeSet_iff]
    have hf1 : (List.replicate l k).filter (fun a => decide (a ≤ k)) = List.replicate l k := by
      rw [List.filter_eq_self]; intro a ha
      rw [List.mem_replicate] at ha; simp [ha.2]
    have hf2 : rest.filter (fun a => decide (a ≤ k)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; have := hgt a ha; simp; omega
    rw [List.filter_append, hf1, hf2, List.append_nil, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    exact Nat.le_mul_of_pos_left (2 ^ k) hl
  refine ⟨hk_mem, ?_⟩
  ext t
  rw [Finset.mem_erase, mem_activeSet_iff, mem_activeSet_iff]
  rcases lt_trichotomy t k with hlt | rfl | hgt_t
  · have hm1 : (((List.replicate (l / 2) (k + 1) ++ rest).filter
        (fun a => decide (a ≤ t))).map (2 ^ ·)).sum = 0 := by
      have hf : (List.replicate (l / 2) (k + 1) ++ rest).filter
          (fun a => decide (a ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rw [List.mem_replicate] at ha1; simp; omega
        · have := hgt a ha2; simp; omega
      simp [hf]
    have hm2 : (((List.replicate l k ++ rest).filter
        (fun a => decide (a ≤ t))).map (2 ^ ·)).sum = 0 := by
      have hf : (List.replicate l k ++ rest).filter (fun a => decide (a ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rw [List.mem_replicate] at ha1; simp; omega
        · have := hgt a ha2; simp; omega
      simp [hf]
    rw [hm1, hm2]
    exact ⟨fun h => absurd h (not_le_of_gt (Nat.two_pow_pos t)),
      fun h => absurd h.2 (not_le_of_gt (Nat.two_pow_pos t))⟩
  · have hm1 : (((List.replicate (l / 2) (t + 1) ++ rest).filter
        (fun a => decide (a ≤ t))).map (2 ^ ·)).sum = 0 := by
      have hf : (List.replicate (l / 2) (t + 1) ++ rest).filter
          (fun a => decide (a ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · rw [List.mem_replicate] at ha1; simp; omega
        · have := hgt a ha2; simp; omega
      simp [hf]
    rw [hm1]
    exact ⟨fun h => absurd h (not_le_of_gt (Nat.two_pow_pos t)), fun h => absurd rfl h.1⟩
  · have hne : t ≠ k := by omega
    have hge : k + 1 ≤ t := by omega
    have hf_new : (List.replicate (l / 2) (k + 1)).filter (fun a => decide (a ≤ t)) =
        List.replicate (l / 2) (k + 1) := by
      rw [List.filter_eq_self]; intro a ha
      rw [List.mem_replicate] at ha; simp [ha.2, hge]
    have hf_old : (List.replicate l k).filter (fun a => decide (a ≤ t)) =
        List.replicate l k := by
      rw [List.filter_eq_self]; intro a ha
      rw [List.mem_replicate] at ha; simp; omega
    rw [List.filter_append, hf_new, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul]
    rw [List.filter_append, hf_old, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul]
    obtain ⟨q, hq⟩ := dvd_sum_filter_pow rest (fun a ha => hgt a ha) t
    obtain ⟨p, hp⟩ := Nat.pow_dvd_pow 2 hge
    rw [hq, hp]
    have heq_main :
        (2 ^ (k + 1) * p ≤ l / 2 * 2 ^ (k + 1) + 2 ^ (k + 1) * q ↔
          2 ^ (k + 1) * p ≤ l * 2 ^ k + 2 ^ (k + 1) * q) := by
      rcases Nat.mod_two_eq_zero_or_one l with hmod | hmod
      · have hdvd : 2 * (l / 2) = l := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have heqv : l * 2 ^ k = l / 2 * 2 ^ (k + 1) := by
          calc l * 2 ^ k = (2 * (l / 2)) * 2 ^ k := by rw [hdvd]
            _ = l / 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
        rw [heqv]
      · have hdm : 2 * (l / 2) + 1 = l := by omega
        have heqv : l * 2 ^ k = l / 2 * 2 ^ (k + 1) + 2 ^ k := by
          calc l * 2 ^ k = (2 * (l / 2) + 1) * 2 ^ k := by rw [hdm]
            _ = l / 2 * 2 ^ (k + 1) + 2 ^ k := by rw [pow_succ]; ring
        rw [heqv]
        have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        have hfac1 : l / 2 * 2 ^ (k + 1) + 2 ^ (k + 1) * q = 2 ^ (k + 1) * (l / 2 + q) := by
          ring
        have hfac2 :
            l / 2 * 2 ^ (k + 1) + 2 ^ k + 2 ^ (k + 1) * q = 2 ^ (k + 1) * (l / 2 + q) + 2 ^ k := by
          ring
        rw [hfac1, hfac2]
        clear hfac1 hfac2
        constructor
        · intro h; omega
        · intro h
          by_contra hlt
          have hlt' : 2 ^ (k + 1) * (l / 2 + q) < 2 ^ (k + 1) * p := Nat.lt_of_not_ge hlt
          have hlt'' : l / 2 + q < p := lt_of_mul_lt_mul_left hlt' (Nat.zero_le _)
          have hp_ge : 2 ^ (k + 1) * (l / 2 + q + 1) ≤ 2 ^ (k + 1) * p :=
            Nat.mul_le_mul_left _ (by omega)
          have hstep : 2 ^ (k + 1) * (l / 2 + q) + 2 ^ (k + 1) ≤
              2 ^ (k + 1) * (l / 2 + q) + 2 ^ k := by
            calc 2 ^ (k + 1) * (l / 2 + q) + 2 ^ (k + 1)
                = 2 ^ (k + 1) * (l / 2 + q + 1) := by ring
              _ ≤ 2 ^ (k + 1) * p := hp_ge
              _ ≤ 2 ^ (k + 1) * (l / 2 + q) + 2 ^ k := by linarith
          linarith
    exact heq_main.trans ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

/-- Integer weighted sum of a list of `(layer, bitFn)` pairs at assignment `x`. -/
@[expose] def evalLayerList {n : ℕ} (L : List (ℕ × ((Fin n → Bool) → Bool)))
    (x : Fin n → Bool) : ℕ :=
  (L.map fun p => (p.2 x).toNat * 2 ^ p.1).sum

theorem evalLayerList_nil {n : ℕ} (x : Fin n → Bool) :
    evalLayerList ([] : List (ℕ × ((Fin n → Bool) → Bool))) x = 0 := rfl

theorem evalLayerList_cons {n : ℕ} (p : ℕ × ((Fin n → Bool) → Bool))
    (L : List (ℕ × ((Fin n → Bool) → Bool))) (x : Fin n → Bool) :
    evalLayerList (p :: L) x = (p.2 x).toNat * 2 ^ p.1 + evalLayerList L x := rfl

theorem evalLayerList_singleton {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    evalLayerList [(k, f)] x = (f x).toNat * 2 ^ k := by
  simp [evalLayerList]

theorem evalLayerList_eq {n : ℕ} (L : List (ℕ × ((Fin n → Bool) → Bool))) (x : Fin n → Bool) :
    evalLayerList L x = (L.map fun p => (p.2 x).toNat * 2 ^ p.1).sum := rfl

theorem evalLayerList_perm {n : ℕ} {L₁ L₂ : List (ℕ × ((Fin n → Bool) → Bool))}
    (h : L₁.Perm L₂) (x : Fin n → Bool) : evalLayerList L₁ x = evalLayerList L₂ x :=
  (h.map _).sum_eq

theorem evalLayerList_append {n : ℕ} (L₁ L₂ : List (ℕ × ((Fin n → Bool) → Bool)))
    (x : Fin n → Bool) :
    evalLayerList (L₁ ++ L₂) x = evalLayerList L₁ x + evalLayerList L₂ x := by
  simp [evalLayerList]

theorem evalLayerList_uniform {n : ℕ} (L : List ((Fin n → Bool) → Bool)) (k : ℕ)
    (x : Fin n → Bool) :
    evalLayerList (L.map (k, ·)) x = (L.map fun f => (f x).toNat).sum * 2 ^ k := by
  unfold evalLayerList
  induction L with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem evalLayerList_const_key {n : ℕ} (L : List (ℕ × ((Fin n → Bool) → Bool))) (k : ℕ)
    (hk : ∀ p ∈ L, p.1 = k) (x : Fin n → Bool) :
    evalLayerList L x = ((L.map Prod.snd).map fun f => (f x).toNat).sum * 2 ^ k := by
  unfold evalLayerList
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hp0 := hk p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, hp0, ih']
    ring

private theorem testBit_eq_div_testBit_zero' (w k : ℕ) :
    w.testBit k = (w / 2 ^ k).testBit 0 := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Nat.testBit_succ, ih (w / 2), Nat.div_div_eq_div_mul, pow_succ']

private theorem testBit_add_two_pow_mul' {a k q : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ (k + 1) * q).testBit k = false := by
  rw [testBit_eq_div_testBit_zero']
  have hdiv : (a + 2 ^ (k + 1) * q) / 2 ^ k = 2 * q := by
    rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ k) (2 * q),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hdiv, Nat.testBit_zero]
  simp

private theorem testBit_sum_inj {m : ℕ} (t : Fin m → ℕ) (ht : Function.Injective t)
    (y : Fin m → Bool) (k : ℕ) :
    (∑ j : Fin m, (y j).toNat * 2 ^ t j).testBit k =
      if h : ∃ j : Fin m, t j = k then y h.choose else false := by
  let S := Finset.univ.filter (fun j : Fin m => t j < k)
  let T := Finset.univ.filter (fun j : Fin m => k < t j)
  have hlow : ∑ j ∈ S, (y j).toNat * 2 ^ t j < 2 ^ k := by
    have hsub : ∑ j ∈ S, (y j).toNat * 2 ^ t j ≤ ∑ j ∈ S, 2 ^ t j :=
      Finset.sum_le_sum fun j _ => by cases y j <;> simp
    refine lt_of_le_of_lt hsub ?_
    have himg : ∑ j ∈ S, 2 ^ t j = ∑ a ∈ S.image t, 2 ^ a := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact ht hab
    rw [himg]
    have hsub_rng : S.image t ⊆ Finset.range k := by
      intro a ha
      rw [Finset.mem_image] at ha
      rcases ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub_rng) ?_
    clear hsub himg hsub_rng S T
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ, Nat.mul_two]; omega
  have hhigh_dvd : 2 ^ (k + 1) ∣ ∑ j ∈ T, (y j).toNat * 2 ^ t j := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ t j)) _
  obtain ⟨q, hq⟩ := hhigh_dvd
  split_ifs with hex
  · have hj₀_spec : t hex.choose = k := hex.choose_spec
    have hsplit : ∑ j : Fin m, (y j).toNat * 2 ^ t j =
        (y hex.choose).toNat * 2 ^ k +
        (∑ j ∈ S, (y j).toNat * 2 ^ t j) +
        (∑ j ∈ T, (y j).toNat * 2 ^ t j) := by
      have hdisj1 : Disjoint S T := Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega
      have hdisj2 : Disjoint {hex.choose} (S ∪ T) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_filter,
          Finset.mem_filter]
        omega
      have huniv : Finset.univ = insert hex.choose (S ∪ T) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_iff, S, T]
        rcases lt_trichotomy (t j) k with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨trivial, hlt⟩)
        · exact Or.inl (ht (heq.trans hj₀_spec.symm))
        · exact Or.inr (Or.inr ⟨trivial, hgt⟩)
      rw [huniv, Finset.sum_insert (by simpa using hdisj2), Finset.sum_union hdisj1, hj₀_spec]
      ring
    rw [hsplit, add_assoc, hq, testBit_eq_div_testBit_zero']
    have hdiv : ((y hex.choose).toNat * 2 ^ k +
        ((∑ j ∈ S, (y j).toNat * 2 ^ t j) + 2 ^ (k + 1) * q)) / 2 ^ k =
        (y hex.choose).toNat + 2 * q := by
      have hkpos := Nat.two_pow_pos k
      have hrw : (y hex.choose).toNat * 2 ^ k +
          ((∑ j ∈ S, (y j).toNat * 2 ^ t j) + 2 ^ (k + 1) * q) =
          (∑ j ∈ S, (y j).toNat * 2 ^ t j) + (2 * q + (y hex.choose).toNat) * 2 ^ k := by
        rw [pow_succ]; ring
      rw [hrw, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hlow, Nat.zero_add]
      ring
    rw [hdiv, Nat.testBit_zero]
    cases y hex.choose <;> simp
  · have huniv : Finset.univ = S ∪ T := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_iff, S, T]
      rcases lt_or_gt_of_ne (fun h => hex ⟨j, h⟩) with hlt | hgt
      · exact Or.inl ⟨trivial, hlt⟩
      · exact Or.inr ⟨trivial, hgt⟩
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega
    rw [huniv, Finset.sum_union hdisj, hq]
    exact testBit_add_two_pow_mul' hlow

theorem testBit_evalLayerList_of_mem {n : ℕ} (done : List (ℕ × ((Fin n → Bool) → Bool)))
    (hd : (done.map Prod.fst).Nodup) {k : ℕ} {g : (Fin n → Bool) → Bool}
    (hmem : (k, g) ∈ done) (x : Fin n → Bool) :
    (evalLayerList done x).testBit k = g x := by
  have hsum : evalLayerList done x =
      ∑ i : Fin done.length, (done[i].2 x).toNat * 2 ^ done[i].1 := by
    unfold evalLayerList
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)
  have hinj : Function.Injective (fun i : Fin done.length => done[i].1) := by
    intro i j hij
    have hnd := List.nodup_iff_injective_getElem.mp hd
    have heq : (Fin.cast (by simp) i : Fin (done.map Prod.fst).length) = Fin.cast (by simp) j :=
      hnd (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  rw [hsum, testBit_sum_inj _ hinj]
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  split_ifs with hex
  · have heq : hex.choose = ⟨idx, hidx⟩ := hinj (by simpa [hget] using hex.choose_spec)
    rw [heq]
    simp [hget]
  · exact absurd ⟨⟨idx, hidx⟩, by simp [hget]⟩ hex

theorem bitAdd_subset_done {n : ℕ} (s : Fin n → ℕ)
    (done : List (ℕ × ((Fin n → Bool) → Bool)))
    (hd : (done.map Prod.fst).Nodup)
    (hact : (done.map Prod.fst).toFinset = activePositions s)
    (hsum : ∀ x, evalLayerList done x = weightedSum s x) :
    Set.range (fun j : Fin (outCount s) => fun x => bitAdd s x j) ⊆
      {g | ∃ p ∈ done, p.2 = g} := by
  rintro _ ⟨j, rfl⟩
  have hj_mem : outSig s j ∈ (done.map Prod.fst).toFinset := by
    rw [hact]
    exact outSig_mem_activePositions s j
  rw [List.mem_toFinset, List.mem_map] at hj_mem
  rcases hj_mem with ⟨⟨k, g⟩, hmem, hk⟩
  dsimp only at hk
  subst hk
  refine ⟨(outSig s j, g), hmem, funext fun x => ?_⟩
  symm
  dsimp only
  rw [bitAdd_apply]
  rw [← hsum x, testBit_evalLayerList_of_mem done hd hmem x]

private theorem daddaReduceCol {n : ℕ} (bits : List ((Fin n → Bool) → Bool))
    (hlen : 1 ≤ bits.length) (avail : Set ((Fin n → Bool) → Bool))
    (hav : ∀ f ∈ bits, f ∈ avail) :
    ∃ (sumBit : (Fin n → Bool) → Bool) (carries : List ((Fin n → Bool) → Bool)) (cost : ℕ),
      carries.length = bits.length / 2 ∧
      (bits.length % 2 = 0 → cost = 5 * (bits.length / 2) - 3) ∧
      (bits.length % 2 = 1 → cost = 5 * (bits.length / 2)) ∧
      (∀ x, (bits.map fun f => (f x).toNat).sum =
        (sumBit x).toNat + 2 * (carries.map fun c => (c x).toNat).sum) ∧
      Synthesis fullBoolInterpretation avail (insert sumBit {c | c ∈ carries}) cost := by
  induction hb : bits.length using Nat.strong_induction_on generalizing bits avail with
  | ind m ih =>
    rcases bits with _ | ⟨a, rest⟩
    · simp at hlen
    · rcases rest with _ | ⟨b, rest2⟩
      · have hm : m = 1 := by simpa using hb.symm
        subst hm
        refine ⟨a, [], 0, by simp, by intro h; omega,
          by intro _; simp, fun x => by simp, ?_⟩
        exact Synthesis.of_subset (by simp [hav a (by simp)])
      · rcases rest2 with _ | ⟨c, rest3⟩
        · have hm : m = 2 := by simpa using hb.symm
          subst hm
          refine ⟨fun x => haSum (a x) (b x), [fun x => haCarry (a x) (b x)], 2,
            by simp, by intro _; simp, by intro h; omega,
            fun x => by simp [ha_arith], ?_⟩
          simpa using synthesis_halfAdder (hav a (by simp)) (hav b (by simp))
        · let fsum : (Fin n → Bool) → Bool := fun x => faSum (a x) (b x) (c x)
          let fcarry : (Fin n → Bool) → Bool := fun x => faCarry (a x) (b x) (c x)
          have hfa := synthesis_fullAdder (hav a (by simp)) (hav b (by simp)) (hav c (by simp))
          have hlen' : (fsum :: rest3).length < m := by simp [← hb]
          have h1' : 1 ≤ (fsum :: rest3).length := by simp
          let avail' := avail ∪ {fsum, fcarry}
          have hav' : ∀ f ∈ fsum :: rest3, f ∈ avail' := by
            intro f hf
            rcases List.mem_cons.mp hf with rfl | hf'
            · simp [avail', fsum]
            · exact Or.inl (hav f (by simp [hf']))
          obtain ⟨sumBit, carries', cost', hclen, hev, hodd, harith, hsyn⟩ :=
            ih (fsum :: rest3).length hlen' (fsum :: rest3) h1' avail' hav' rfl
          refine ⟨sumBit, fcarry :: carries', 5 + cost', ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hclen ⊢
            have hm_eq : (a :: b :: c :: rest3).length = rest3.length + 3 := by simp
            omega
          · intro hmod
            have hm_eq : (a :: b :: c :: rest3).length = rest3.length + 3 := by simp
            have hmod' : (fsum :: rest3).length % 2 = 0 := by simp; omega
            have hpos' : 2 ≤ (fsum :: rest3).length := by simp at hmod ⊢; omega
            have hc' := hev hmod'
            simp only [List.length_cons] at hc' ⊢
            omega
          · intro hmod
            have hm_eq : (a :: b :: c :: rest3).length = rest3.length + 3 := by simp
            have hmod' : (fsum :: rest3).length % 2 = 1 := by simp; omega
            have hc' := hodd hmod'
            simp only [List.length_cons] at hc' ⊢
            omega
          · intro x
            have hfa_x := fa_arith (a x) (b x) (c x)
            have hr_x := harith x
            simp only [List.map_cons, List.sum_cons] at hr_x ⊢
            dsimp only [fsum, fcarry] at hr_x ⊢
            linarith
          · have hcomp := hfa.comp hsyn
            refine hcomp.mono Set.Subset.rfl ?_ (by omega)
            intro f hf
            rcases hf with rfl | hc
            · exact Or.inr (Or.inl rfl)
            · rcases List.mem_cons.mp hc with rfl | hc'
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Or.inr hc')

private theorem synthesis_dadda_aux {n : ℕ} (s : Fin n → ℕ) :
    ∀ (N : ℕ) (done rem : List (ℕ × ((Fin n → Bool) → Bool))),
      rem.length ≤ N →
      (done.map Prod.fst).Nodup →
      (∀ a ∈ done, ∀ b ∈ rem, a.1 < b.1) →
      (done.map Prod.fst).toFinset ∪ activeSet (rem.map Prod.fst) = activePositions s →
      (∀ x, evalLayerList done x + evalLayerList rem x = weightedSum s x) →
      Synthesis fullBoolInterpretation
        (inputs n ∪ {g | ∃ p ∈ done, p.2 = g} ∪ {g | ∃ p ∈ rem, p.2 = g})
        (Set.range fun j : Fin (outCount s) => fun x => bitAdd s x j)
        (5 * rem.length - 3 * (activeSet (rem.map Prod.fst)).card) := by
  intro N
  induction N with
  | zero =>
    intro done rem hlen hd hord hact hsum
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem
    have hact0 : (done.map Prod.fst).toFinset = activePositions s := by
      simpa [activeSet_empty] using hact
    have hsum0 : ∀ x, evalLayerList done x = weightedSum s x := fun x => by
      simpa [evalLayerList] using hsum x
    rw [List.map_nil, activeSet_empty, List.length_nil]
    simp only [Finset.card_empty, mul_zero, tsub_zero]
    refine Synthesis.of_subset ?_
    exact (bitAdd_subset_done s done hd hact0 hsum0).trans (by
      intro g hg
      exact Set.mem_union_left _ (Set.mem_union_right _ hg))
  | succ N ih =>
    intro done rem hlen hd hord hact hsum
    by_cases hrem_nil : rem = []
    · subst hrem_nil
      have hact0 : (done.map Prod.fst).toFinset = activePositions s := by
        simpa [activeSet_empty] using hact
      have hsum0 : ∀ x, evalLayerList done x = weightedSum s x := fun x => by
        simpa [evalLayerList] using hsum x
      rw [List.map_nil, activeSet_empty, List.length_nil]
      simp only [Finset.card_empty, mul_zero, tsub_zero]
      refine Synthesis.of_subset ?_
      exact (bitAdd_subset_done s done hd hact0 hsum0).trans (by
        intro g hg
        exact Set.mem_union_left _ (Set.mem_union_right _ hg))
    · have hne_keys : rem.map Prod.fst ≠ [] := by simp [hrem_nil]
      let k := listMin (rem.map Prod.fst) hne_keys
      let atK := rem.filter (fun p => decide (p.1 = k))
      let gtK := rem.filter (fun p => decide (p.1 ≠ k))
      have hk_in : k ∈ rem.map Prod.fst := listMin_mem _ hne_keys
      have hatK_ne : atK ≠ [] := by
        intro hnil
        rw [List.filter_eq_nil_iff] at hnil
        rw [List.mem_map] at hk_in
        rcases hk_in with ⟨p, hp, hpk⟩
        exact absurd (by simp [hpk]) (hnil p hp)
      have hatK_len : 1 ≤ atK.length := List.length_pos_of_ne_nil hatK_ne
      have hatK_eq : ∀ p ∈ atK, p.1 = k := fun p hp => by
        simpa [atK] using (List.mem_filter.mp hp).2
      have hgtK_gt : ∀ p ∈ gtK, k < p.1 := fun p hp => by
        have hmem := (List.mem_filter.mp hp).1
        have hne : p.1 ≠ k := by simpa [gtK] using (List.mem_filter.mp hp).2
        have hle := listMin_le (rem.map Prod.fst) hne_keys (List.mem_map_of_mem hmem)
        omega
      have hperm_rem : rem.Perm (atK ++ gtK) := perm_filter_eq_append_ne Prod.fst k rem
      let avail := inputs n ∪ {g | ∃ p ∈ done, p.2 = g} ∪ {g | ∃ p ∈ rem, p.2 = g}
      have hav_bits : ∀ f ∈ atK.map Prod.snd, f ∈ avail := by
        intro f hf
        rw [List.mem_map] at hf
        rcases hf with ⟨p, hp, rfl⟩
        exact Or.inr ⟨p, (List.mem_filter.mp hp).1, rfl⟩
      obtain ⟨sumBit, carries, colCost, hclen, hev, hodd, harith, hcol_syn⟩ :=
        daddaReduceCol (atK.map Prod.snd) (by simp [hatK_len]) avail hav_bits
      let done' := (k, sumBit) :: done
      let carriesPairs : List (ℕ × ((Fin n → Bool) → Bool)) := carries.map (k + 1, ·)
      let rem' := carriesPairs ++ gtK
      have hd' : (done'.map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hd⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨a, ha, hak⟩
        rw [List.mem_map] at hk_in
        rcases hk_in with ⟨b, hb, hbk⟩
        have hlt := hord a ha b hb
        omega
      have hord' : ∀ a ∈ done', ∀ b ∈ rem', a.1 < b.1 := by
        intro a ha b hb
        have hb_gt : k < b.1 := by
          rcases List.mem_append.mp hb with hb1 | hb2
          · rw [List.mem_map] at hb1
            rcases hb1 with ⟨c, _, rfl⟩
            omega
          · exact hgtK_gt b hb2
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hb_gt
        · rw [List.mem_map] at hk_in
          rcases hk_in with ⟨r0, hr0, hr0k⟩
          have ha_lt := hord a ha' r0 hr0
          omega
      have hperm_keys :
          (rem.map Prod.fst).Perm (List.replicate atK.length k ++ gtK.map Prod.fst) := by
        have hp1 := hperm_rem.map Prod.fst
        rw [List.map_append] at hp1
        refine hp1.trans ?_
        have heq_rep : atK.map Prod.fst = List.replicate atK.length k :=
          List.eq_replicate_iff.mpr ⟨by simp, fun a ha => by
            rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; exact hatK_eq p hp⟩
        rw [heq_rep]
      have hperm_keys' :
          (rem'.map Prod.fst).Perm
            (List.replicate (atK.length / 2) (k + 1) ++ gtK.map Prod.fst) := by
        simp only [rem', carriesPairs, List.map_append, List.map_map]
        have heq_rep : (carries.map (Prod.fst ∘ (k + 1, ·))) =
            List.replicate (atK.length / 2) (k + 1) :=
          List.eq_replicate_iff.mpr ⟨by simpa using hclen, fun a ha => by
            rw [List.mem_map] at ha; rcases ha with ⟨_, _, rfl⟩; rfl⟩
        rw [heq_rep]
      have hred := activeSet_reduce_min k atK.length hatK_len (gtK.map Prod.fst)
        (fun a ha => by rw [List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩; exact hgtK_gt p hp)
      have hact_rem :
          activeSet (rem.map Prod.fst) =
            activeSet (List.replicate atK.length k ++ gtK.map Prod.fst) :=
        activeSet_perm hperm_keys
      have hact_rem' : activeSet (rem'.map Prod.fst) = (activeSet (rem.map Prod.fst)).erase k := by
        rw [activeSet_perm hperm_keys', hred.2, ← hact_rem]
      have hact' :
          (done'.map Prod.fst).toFinset ∪ activeSet (rem'.map Prod.fst) = activePositions s := by
        have hk_rem : k ∈ activeSet (rem.map Prod.fst) := by rw [hact_rem]; exact hred.1
        rw [List.map_cons, List.toFinset_cons, hact_rem', ← hact]
        ext a
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases ha : a = k <;> simp [ha, hk_rem]
      have hsum' : ∀ x, evalLayerList done' x + evalLayerList rem' x = weightedSum s x := by
        intro x
        rw [← hsum x, evalLayerList_perm hperm_rem x, evalLayerList_append]
        have hev_atK := evalLayerList_const_key atK k hatK_eq x
        have hev_carries := evalLayerList_uniform carries (k + 1) x
        have harith_x := harith x
        have hdone' :
            evalLayerList done' x = (sumBit x).toNat * 2 ^ k + evalLayerList done x := by
          simp [evalLayerList, done']
        rw [hdone', evalLayerList_append, hev_atK, hev_carries, harith_x, pow_succ]
        ring
      have hlen_rem : rem.length = atK.length + gtK.length := by
        simpa using hperm_rem.length_eq
      have hlen_rem' : rem'.length = atK.length / 2 + gtK.length := by
        simp [rem', carriesPairs, hclen]
      have hrem'_lt : rem'.length ≤ N := by omega
      have hsyn_ih := ih done' rem' hrem'_lt hd' hord' hact' hsum'
      have hcomp := hcol_syn.comp (hsyn_ih.mono ?_ Set.Subset.rfl le_rfl)
      · refine hcomp.mono Set.Subset.rfl Set.subset_union_right ?_
        have hm_rem : (activeSet (rem.map Prod.fst)).card =
            (activeSet (rem'.map Prod.fst)).card + 1 := by
          rw [hact_rem', Finset.card_erase_of_mem (by rw [hact_rem]; exact hred.1)]
          have hpos : 0 < (activeSet (rem.map Prod.fst)).card :=
            Finset.card_pos.mpr ⟨k, by rw [hact_rem]; exact hred.1⟩
          omega
        have hcard_le' : (activeSet (rem'.map Prod.fst)).card ≤ rem'.length := by
          simpa using activeSet_card_le (rem'.map Prod.fst)
        rcases Nat.mod_two_eq_zero_or_one atK.length with hmod | hmod
        · have hc := hev (by simpa using hmod)
          simp only [List.length_map] at hc
          omega
        · have hc := hodd (by simpa using hmod)
          simp only [List.length_map] at hc
          omega
      · intro g hg
        rcases hg with (hg_in | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
        · exact Or.inl (Or.inl (Or.inl hg_in))
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr (Set.mem_insert _ _)
          · exact Or.inl (Or.inl (Or.inr ⟨p, hp', rfl⟩))
        · rcases List.mem_append.mp hp with hp1 | hp2
          · rw [List.mem_map] at hp1
            rcases hp1 with ⟨c, hc, rfl⟩
            exact Or.inr (Set.mem_insert_of_mem _ hc)
          · exact Or.inl (Or.inr ⟨p, (List.mem_filter.mp hp2).1, rfl⟩)

/-- Dadda's baseline upper bound (Section 1): `size(BA_n^s) ≤ 5n - 3m`. -/
theorem dadda_upper_bound {n : ℕ} (s : Fin n → ℕ) :
    fullCircuitSize (bitAdd s) ≤ 5 * n - 3 * outCount s := by
  let rem₀ : List (ℕ × ((Fin n → Bool) → Bool)) := List.ofFn fun i : Fin n => (s i, fun x => x i)
  have hsyn := synthesis_dadda_aux s n [] rem₀ (by simp [rem₀]) (by simp)
    (fun _ ha => by simp at ha)
    (by
      have hr : rem₀.map Prod.fst = List.ofFn s := by
        simp [rem₀, List.map_ofFn, Function.comp_def]
      simpa [hr] using activeSet_eq_activePositions s)
    (fun x => by
      simp [evalLayerList, rem₀, weightedSum_eq, List.sum_ofFn])
  have hsyn' : Synthesis fullBoolInterpretation (inputs n)
      (Set.range fun j : Fin (outCount s) => fun x => bitAdd s x j)
      (5 * n - 3 * outCount s) := by
    have hr : rem₀.map Prod.fst = List.ofFn s := by
      simp [rem₀, List.map_ofFn, Function.comp_def]
    have hcard : (activeSet (rem₀.map Prod.fst)).card = outCount s := by
      rw [hr, activeSet_eq_activePositions]; rfl
    have hlen : rem₀.length = n := by simp [rem₀]
    rw [hcard, hlen] at hsyn
    refine hsyn.mono ?_ Set.Subset.rfl le_rfl
    intro g hg
    rcases hg with (hg_in | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact hg_in
    · simp at hp
    · simp only [rem₀, List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  obtain ⟨c, hc, hsize⟩ := hsyn'.exists_circuit_outputs
  exact (complexity_le_of_computes c hc).trans hsize

end Papers.lipics_stacs_2026_46
