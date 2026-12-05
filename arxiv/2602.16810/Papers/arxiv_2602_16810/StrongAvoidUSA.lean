module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2602_16810.Factorization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit `uSA` Refutations of `StrongAvoid` and `LeastNumber`

This module constructs explicit unary Sherali-Adams (`uSA`) refutations of `StrongAvoid` and
`LeastNumber` (`Main.tex:348, 360, 1042-1051`):
* `strongAvoid_usaRefutation`, `strongAvoid_hasUSA`: degree `⌈log₂(m + 2)⌉` and polynomial size
  for `StrongAvoid_m`.
* `leastNumber_usaRefutation`, `leastNumber_hasDegreeUSA`: degree `1` (with exponential size `2^n`)
  for `LeastNumber_n`.
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL DecisionTree MvPolynomial

/-! ### Arithmetic and List-Sum Helpers -/

private theorem two_pow_clog_le (k : ℕ) (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hpos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.clog 2 k ≠ 0)
    have hlt : 2 ^ c < k := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    rw [hc, pow_succ']
    omega

private theorem eval_juntaToMvPoly_flatMap {α V : Type*} (L : List α) (f : α → ConicalJunta V)
    (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (juntaToMvPoly (L.flatMap f)) =
      (L.map fun a => MvPolynomial.eval (bitPoint x) (juntaToMvPoly (f a))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, juntaToMvPoly_append, map_add, List.map_cons, List.sum_cons, ih]

private theorem list_sum_map_toList {α : Type*} [Fintype α] (g : α → ℝ) :
    ((Finset.univ : Finset α).toList.map g).sum = ∑ a : α, g a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private noncomputable def outEquivFormula (I : Sigma2SearchInstance) :
    I.Out ≃ Fin I.toFormula.length := by
  let L := (Finset.univ : Finset I.Out).toList
  have hlen : L.length = I.toFormula.length := (List.length_map _).symm
  have hnd : L.Nodup := Finset.nodup_toList _
  have hmem : ∀ o : I.Out, o ∈ L := fun o => Finset.mem_toList.mpr (Finset.mem_univ o)
  refine
    { toFun := fun o => ⟨L.idxOf o, hlen ▸ List.idxOf_lt_length_of_mem (hmem o)⟩
      invFun := fun k => L[k.1]'(hlen.symm ▸ k.2)
      left_inv := fun o => by simp [List.getElem_idxOf]
      right_inv := fun k => by
        ext
        exact hnd.idxOf_getElem k.1 (hlen.symm ▸ k.2) }

private theorem get_outEquivFormula (I : Sigma2SearchInstance) (o : I.Out) :
    I.toFormula.get (outEquivFormula I o) = I.axiomDNF o := by
  rw [List.get_eq_getElem, Sigma2SearchInstance.getElem_toFormula]
  congr 1
  exact List.getElem_idxOf _

private theorem get_outEquivFormula_symm (I : Sigma2SearchInstance) (k : Fin I.toFormula.length) :
    I.toFormula.get k = I.axiomDNF ((outEquivFormula I).symm k) := by
  have h := get_outEquivFormula I ((outEquivFormula I).symm k)
  simpa using h

private theorem length_flatMap_le {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a ∈ L, (f a).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    omega

private theorem foldl_max_length_le {V : Type*} (F : List (DNF V)) (B : ℕ)
    (hB : ∀ D ∈ F, D.length ≤ B) :
    F.foldl (fun m D => max m D.length) 0 ≤ B := by
  have haux : ∀ (L : List (DNF V)) (init : ℕ), init ≤ B → (∀ D ∈ L, D.length ≤ B) →
      L.foldl (fun m D => max m D.length) init ≤ B := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons D L ih =>
      intro init hi hL
      exact ih (max init D.length) (max_le hi (hL D List.mem_cons_self))
        fun D' hD' => hL D' (List.mem_cons_of_mem _ hD')
  exact haux F 0 (Nat.zero_le B) hB

/-! ### Explicit `uSA` Refutation of `StrongAvoid` -/

/-- Polynomial evaluation of each axiom DNF of `StrongAvoidInstance m`:
`D_y(x) = (∑_{u : Fin (m + 1)} 1_{C_x(u) = y}) - 1`. -/
private theorem eval_strongAvoid_axiomDNF (m : ℕ) (y : Fin (m + 2))
    (x : (StrongAvoidInstance m).Var → Bool) :
    MvPolynomial.eval (bitPoint x) (dnfToMvPoly ((StrongAvoidInstance m).axiomDNF y)) =
      (∑ u : Fin (m + 1), bitVal ℝ (decide ((strongAvoidDecode m u).eval x = y))) - 1 := by
  let x' : Fin (m + 1) × Fin (Nat.clog 2 (m + 2)) → Bool := x
  rw [dnfToMvPoly_eq, map_sub, map_one]
  congr 1
  change MvPolynomial.eval (bitPoint x')
    (juntaToMvPoly ((Finset.univ : Finset (Fin (m + 1))).toList.flatMap fun u =>
      ((((strongAvoidDecode m u).map fun v => decide (v ≠ y)).map not).toDNF))) = _
  rw [eval_juntaToMvPoly_flatMap]
  have hmap : ((Finset.univ : Finset (Fin (m + 1))).toList.map fun u =>
      MvPolynomial.eval (bitPoint x')
        (juntaToMvPoly (((((strongAvoidDecode m u).map fun v =>
          decide (v ≠ y)).map not).toDNF)))) =
      (Finset.univ : Finset (Fin (m + 1))).toList.map fun u =>
        bitVal ℝ (decide ((strongAvoidDecode m u).eval x' = y)) := by
    refine List.map_congr_left fun u _ => ?_
    rw [eval_juntaToMvPoly_toDNF, DecisionTree.eval_map, DecisionTree.eval_map]
    by_cases h : (strongAvoidDecode m u).eval x' = y <;> simp [h]
  rw [hmap, list_sum_map_toList]

/-- Explicit `uSA` refutation of `(StrongAvoidInstance m).toFormula` using unit multipliers
`𝒥_y = 1` (`[[]]`) and `𝒥 = 0` (`[]`). -/
noncomputable def strongAvoid_usaRefutation (m : ℕ) :
    USARefutation (StrongAvoidInstance m).toFormula where
  juntas _ := [[]]
  extra := []
  eq_neg_one x := by
    let I := StrongAvoidInstance m
    simp only [map_sum, map_mul, juntaToMvPoly_nil, juntaToMvPoly_cons,
      eval_termToMvPoly, Term.eval_nil, bitVal, ↓reduceIte, add_zero, mul_one, map_neg, map_one]
    have hsum : (∑ i : Fin I.toFormula.length,
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.toFormula.get i))) =
        ∑ y : Fin (m + 2), MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.axiomDNF y)) :=
      (Fintype.sum_equiv (outEquivFormula I) _ _ fun y => by
        rw [get_outEquivFormula I y]).symm
    change (∑ i : Fin I.toFormula.length,
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.toFormula.get i))) = -1
    rw [hsum]
    have hterm : ∀ y : Fin (m + 2),
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.axiomDNF y)) =
          (∑ u : Fin (m + 1), bitVal ℝ (decide ((strongAvoidDecode m u).eval x = y))) - 1 :=
      fun y => eval_strongAvoid_axiomDNF m y x
    rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib, Finset.sum_comm]
    have hinner : ∀ u : Fin (m + 1),
        (∑ y : Fin (m + 2), bitVal ℝ (decide ((strongAvoidDecode m u).eval x = y))) = 1 := by
      intro u
      have heq : ∀ y : Fin (m + 2),
          bitVal ℝ (decide ((strongAvoidDecode m u).eval x = y)) =
            if y = (strongAvoidDecode m u).eval x then 1 else 0 := fun y => by
        by_cases h : y = (strongAvoidDecode m u).eval x <;> simp [h, eq_comm, bitVal]
      rw [Finset.sum_congr rfl fun y _ => heq y, Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun u _ => hinner u]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring

/-- Degree bound: `(strongAvoid_usaRefutation m).deg ≤ ⌈log₂(m + 2)⌉`. -/
theorem deg_strongAvoid_usaRefutation_le (m : ℕ) :
    (strongAvoid_usaRefutation m).deg ≤ Nat.clog 2 (m + 2) := by
  rw [USARefutation.deg_le_iff]
  refine ⟨fun i s hs => ?_, fun r hr => by cases hr⟩
  have hs_nil : s = [] := by
    change s ∈ ([[]] : ConicalJunta (StrongAvoidInstance m).Var) at hs
    simpa using hs
  subst hs_nil
  rw [List.length_nil, add_zero, get_outEquivFormula_symm, termsDeg_le_iff]
  intro t ht
  rw [Sigma2SearchInstance.mem_axiomDNF_iff] at ht
  obtain ⟨u, hu⟩ := ht
  have h1 := length_le_depth_of_mem_toDNF hu
  change t.length ≤ (((strongAvoidDecode m u).map fun v => decide (v ≠ _)).map not).depth at h1
  rw [depth_map, depth_map] at h1
  exact h1.trans (depth_strongAvoidDecode_le m u)

/-- `StrongAvoid_m` admits a `uSA` refutation of degree `⌈log₂(m + 2)⌉`. -/
theorem strongAvoid_hasUSA (m : ℕ) :
    HasDegreeUSA (StrongAvoidInstance m).toFormula (Nat.clog 2 (m + 2)) :=
  ⟨strongAvoid_usaRefutation m, deg_strongAvoid_usaRefutation_le m⟩

/-- Length bound on each axiom DNF of `StrongAvoidInstance m`. -/
private theorem length_strongAvoid_axiomDNF_le (m : ℕ) (y : Fin (m + 2)) :
    ((StrongAvoidInstance m).axiomDNF y).length ≤ 2 * (m + 1) * (m + 2) := by
  have h1 : ((StrongAvoidInstance m).axiomDNF y).length ≤
      (Finset.univ : Finset (Fin (m + 1))).toList.length * 2 ^ Nat.clog 2 (m + 2) := by
    refine length_flatMap_le _ _ _ fun u _ => (length_toDNF_le _).trans ?_
    change 2 ^ (((strongAvoidDecode m u).map fun v => decide (v ≠ y)).map not).depth ≤ _
    rw [depth_map, depth_map]
    exact Nat.pow_le_pow_right (by omega) (depth_strongAvoidDecode_le m u)
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at h1
  have h2 := two_pow_clog_le (m + 2) (by omega)
  calc ((StrongAvoidInstance m).axiomDNF y).length
      ≤ (m + 1) * 2 ^ Nat.clog 2 (m + 2) := h1
    _ ≤ (m + 1) * (2 * (m + 2)) := Nat.mul_le_mul_left _ h2
    _ = 2 * (m + 1) * (m + 2) := by ring

/-- Size bound for `strongAvoid_usaRefutation m`. -/
theorem size_strongAvoid_usaRefutation_le (m : ℕ) :
    (strongAvoid_usaRefutation m).size ≤ (m + 2) * (2 * (m + 1) * (m + 2) + 1) + 1 := by
  let I := StrongAvoidInstance m
  change (∑ i : Fin I.toFormula.length, ((I.toFormula.get i).length + 1) * 1) + 0 + 1 ≤ _
  have hterm : ∀ i : Fin I.toFormula.length,
      ((I.toFormula.get i).length + 1) * 1 ≤ 2 * (m + 1) * (m + 2) + 1 := fun i => by
    rw [mul_one, get_outEquivFormula_symm]
    exact Nat.add_le_add_right (length_strongAvoid_axiomDNF_le m _) 1
  have hsum : (∑ i : Fin I.toFormula.length, ((I.toFormula.get i).length + 1) * 1) ≤
      (m + 2) * (2 * (m + 1) * (m + 2) + 1) := by
    calc (∑ i : Fin I.toFormula.length, ((I.toFormula.get i).length + 1) * 1)
        ≤ ∑ _i : Fin I.toFormula.length, (2 * (m + 1) * (m + 2) + 1) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = I.toFormula.length * (2 * (m + 1) * (m + 2) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (m + 2) * (2 * (m + 1) * (m + 2) + 1) := by
          have hlen : I.toFormula.length = m + 2 := by
            rw [Sigma2SearchInstance.length_toFormula]
            exact Fintype.card_fin (m + 2)
          rw [hlen]
  omega

/-- Maximum axiom-DNF length in `(StrongAvoidInstance m).toFormula`. -/
theorem maxD_strongAvoid_le (m : ℕ) :
    (StrongAvoidInstance m).toFormula.foldl (fun acc D => max acc D.length) 0 ≤
      2 * (m + 1) * (m + 2) := by
  refine foldl_max_length_le _ _ fun D hD => ?_
  rw [Sigma2SearchInstance.mem_toFormula_iff] at hD
  obtain ⟨y, rfl⟩ := hD
  exact length_strongAvoid_axiomDNF_le m y

/-! ### Degree-1 `uSA` Refutation of `LeastNumber` and Theorem 1.2 (`thm:LOPvsLN`) -/

private theorem one_add_sum_two_pow (k : ℕ) :
    1 + ∑ r ∈ Finset.range k, (2 : ℝ) ^ r = (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private theorem eval_leastNumber_axiomDNF_none (n : ℕ) (x : (LeastNumberInstance n).Var → Bool) :
    MvPolynomial.eval (bitPoint x) (dnfToMvPoly ((LeastNumberInstance n).axiomDNF none)) =
      (∑ j : Fin (n + 1), bitPoint (R := ℝ) x j) - 1 := by
  let x' : Fin (n + 1) → Bool := x
  rw [dnfToMvPoly_eq, map_sub, map_one]
  congr 1
  change MvPolynomial.eval (bitPoint x')
    (juntaToMvPoly ((Finset.univ : Finset (Fin (n + 2))).toList.flatMap fun w =>
      ((leastNumberVerifier n none w).map not).toDNF)) = _
  rw [eval_juntaToMvPoly_flatMap]
  have hmap : ((Finset.univ : Finset (Fin (n + 2))).toList.map fun w =>
      MvPolynomial.eval (bitPoint x')
        (juntaToMvPoly (((leastNumberVerifier n none w).map not).toDNF))) =
      (Finset.univ : Finset (Fin (n + 2))).toList.map fun w =>
        if h : w.1 < n + 1 then bitPoint (R := ℝ) x' ⟨w.1, h⟩ else 0 := by
    refine List.map_congr_left fun w _ => ?_
    rw [eval_juntaToMvPoly_toDNF, DecisionTree.eval_map, eval_leastNumberVerifier_none]
    split_ifs with h
    · cases hx : x' ⟨w.1, h⟩ <;> simp [bitPoint, bitVal, hx]
    · simp [bitVal]
  rw [hmap, list_sum_map_toList, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
    add_zero]
  rfl

private theorem eval_leastNumber_axiomDNF_some (n : ℕ) (i : Fin (n + 1))
    (x : (LeastNumberInstance n).Var → Bool) :
    MvPolynomial.eval (bitPoint x) (dnfToMvPoly ((LeastNumberInstance n).axiomDNF (some i))) =
      -bitPoint (R := ℝ) x i +
        ∑ j : Fin (n + 1), if j.1 < i.1 then bitPoint (R := ℝ) x j else 0 := by
  let x' : Fin (n + 1) → Bool := x
  rw [dnfToMvPoly_eq, map_sub, map_one]
  change MvPolynomial.eval (bitPoint x')
    (juntaToMvPoly ((Finset.univ : Finset (Fin (n + 2))).toList.flatMap fun w =>
      ((leastNumberVerifier n (some i) w).map not).toDNF)) - 1 = _
  rw [eval_juntaToMvPoly_flatMap]
  have hmap : ((Finset.univ : Finset (Fin (n + 2))).toList.map fun w =>
      MvPolynomial.eval (bitPoint x')
        (juntaToMvPoly (((leastNumberVerifier n (some i) w).map not).toDNF))) =
      (Finset.univ : Finset (Fin (n + 2))).toList.map fun w =>
        if w.1 = n + 1 then 1 - bitPoint (R := ℝ) x' i
        else if h : w.1 < i.1 then bitPoint (R := ℝ) x' ⟨w.1, by omega⟩
        else 0 := by
    refine List.map_congr_left fun w _ => ?_
    rw [eval_juntaToMvPoly_toDNF, DecisionTree.eval_map, eval_leastNumberVerifier_some]
    split_ifs with h1 h2
    · cases hx : x' i <;> simp [bitPoint, bitVal, hx]
    · cases hx : x' ⟨w.1, by omega⟩ <;> simp [bitPoint, bitVal, hx]
    · simp [bitVal]
  rw [hmap, list_sum_map_toList, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, ↓reduceIte]
  have hinit : (∑ j : Fin (n + 1),
      if j.castSucc.1 = n + 1 then 1 - bitPoint (R := ℝ) x' i
      else if h : j.castSucc.1 < i.1 then bitPoint (R := ℝ) x' ⟨j.castSucc.1, by omega⟩
      else 0) =
      ∑ j : Fin (n + 1), if j.1 < i.1 then bitPoint (R := ℝ) x' j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : j.1 ≠ n + 1 := by omega
    simp only [Fin.val_castSucc, hne, ↓reduceIte]
    split_ifs <;> rfl
  rw [hinit]
  ring

/-- Explicit degree-`1` `uSA` refutation of `(LeastNumberInstance n).toFormula`
(`Main.tex:1042-1051`). -/
noncomputable def leastNumber_usaRefutation (n : ℕ) :
    USARefutation (LeastNumberInstance n).toFormula where
  juntas k :=
    match (outEquivFormula (LeastNumberInstance n)).symm k with
    | none => [[]]
    | some i => List.replicate (2 ^ (n - i.1)) []
  extra := []
  eq_neg_one x := by
    let I := LeastNumberInstance n
    have hrep : ∀ c : ℕ,
        MvPolynomial.eval (bitPoint x) (juntaToMvPoly (List.replicate c ([] : Term I.Var))) =
          (c : ℝ) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        simp only [List.replicate_succ, juntaToMvPoly_cons, map_add, eval_termToMvPoly,
          Term.eval_nil, bitVal, ↓reduceIte, ih, Nat.cast_add, Nat.cast_one]
        ring
    simp only [map_sum, map_mul, juntaToMvPoly_nil, add_zero, map_neg, map_one]
    have hreidx : (∑ k : Fin I.toFormula.length,
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.toFormula.get k)) *
          MvPolynomial.eval (bitPoint x)
            (juntaToMvPoly (match (outEquivFormula I).symm k with
              | none => [[]]
              | some i => List.replicate (2 ^ (n - i.1)) []))) =
        ∑ o : Option (Fin (n + 1)),
          MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.axiomDNF o)) *
            MvPolynomial.eval (bitPoint x)
              (juntaToMvPoly (match o with
                | none => [[]]
                | some i => List.replicate (2 ^ (n - i.1)) [])) :=
      (Fintype.sum_equiv (outEquivFormula I) _ _ fun o => by
        rw [get_outEquivFormula I o, Equiv.symm_apply_apply]; rfl).symm
    change (∑ k : Fin I.toFormula.length,
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.toFormula.get k)) *
          MvPolynomial.eval (bitPoint x)
            (juntaToMvPoly (match (outEquivFormula I).symm k with
              | none => [[]]
              | some i => List.replicate (2 ^ (n - i.1)) []))) = -1
    rw [hreidx, Fintype.sum_option]
    have hnone : MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.axiomDNF none)) *
        MvPolynomial.eval (bitPoint x) (juntaToMvPoly ([[]] : ConicalJunta I.Var)) =
        (∑ j : Fin (n + 1), bitPoint (R := ℝ) x j) - 1 := by
      rw [eval_leastNumber_axiomDNF_none, juntaToMvPoly_cons, juntaToMvPoly_nil, add_zero,
        eval_termToMvPoly]
      simp [bitVal]
    have hsome : ∀ i : Fin (n + 1),
        MvPolynomial.eval (bitPoint x) (dnfToMvPoly (I.axiomDNF (some i))) *
          MvPolynomial.eval (bitPoint x)
            (juntaToMvPoly (List.replicate (2 ^ (n - i.1)) ([] : Term I.Var))) =
          ((2 : ℝ) ^ (n - i.1)) * (-bitPoint (R := ℝ) x i) +
            ∑ j : Fin (n + 1),
              if j.1 < i.1 then ((2 : ℝ) ^ (n - i.1)) * bitPoint (R := ℝ) x j else 0 := by
      intro i
      rw [eval_leastNumber_axiomDNF_some, hrep]
      push_cast
      rw [add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    rw [hnone, Finset.sum_congr rfl fun i _ => hsome i, Finset.sum_add_distrib, Finset.sum_comm]
    have hcoeff : ∀ j : Fin (n + 1),
        bitPoint (R := ℝ) x j + ((2 : ℝ) ^ (n - j.1) * (-bitPoint (R := ℝ) x j)) +
          (∑ i : Fin (n + 1),
            if j.1 < i.1 then (2 : ℝ) ^ (n - i.1) * bitPoint (R := ℝ) x j else 0) = 0 := by
      intro j
      have hgeom : (∑ i : Fin (n + 1), if j.1 < i.1 then (2 : ℝ) ^ (n - i.1) else 0) =
          ∑ r ∈ Finset.range (n - j.1), (2 : ℝ) ^ r := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => n - i.1)
          (fun i hi => Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hi).2; omega))
          (fun i₁ hi₁ i₂ hi₂ heq => Fin.ext (by
            have h1 := i₁.2; have h2 := i₂.2; omega))
          (fun r hr => ⟨⟨n - r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; have := Finset.mem_range.mp hr; omega⟩,
            by dsimp only; have := Finset.mem_range.mp hr; omega⟩)
          (fun _ _ => rfl)
      have hsum_j : (∑ i : Fin (n + 1),
            if j.1 < i.1 then (2 : ℝ) ^ (n - i.1) * bitPoint (R := ℝ) x j else 0) =
          (∑ i : Fin (n + 1), if j.1 < i.1 then (2 : ℝ) ^ (n - i.1) else 0) *
            bitPoint (R := ℝ) x j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hsum_j, hgeom]
      have hg := one_add_sum_two_pow (n - j.1)
      have hfac : bitPoint (R := ℝ) x j + (2 : ℝ) ^ (n - j.1) * -bitPoint (R := ℝ) x j +
          (∑ r ∈ Finset.range (n - j.1), (2 : ℝ) ^ r) * bitPoint (R := ℝ) x j =
          (1 + (∑ r ∈ Finset.range (n - j.1), (2 : ℝ) ^ r) - (2 : ℝ) ^ (n - j.1)) *
            bitPoint (R := ℝ) x j := by ring
      rw [hfac, hg, sub_self, zero_mul]
    have htotal_zero : (∑ j : Fin (n + 1), bitPoint (R := ℝ) x j) +
        (∑ i : Fin (n + 1), (2 : ℝ) ^ (n - i.1) * -bitPoint (R := ℝ) x i) +
        (∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
          if j.1 < i.1 then (2 : ℝ) ^ (n - i.1) * bitPoint (R := ℝ) x j else 0) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => hcoeff j
    linarith

/-- Degree bound: `(leastNumber_usaRefutation n).deg ≤ 1`. -/
theorem deg_leastNumber_usaRefutation_le (n : ℕ) :
    (leastNumber_usaRefutation n).deg ≤ 1 := by
  rw [USARefutation.deg_le_iff]
  refine ⟨fun k s hs => ?_, fun r hr => by cases hr⟩
  have hs_nil : s = [] := by
    change s ∈ match (outEquivFormula (LeastNumberInstance n)).symm k with
      | none => [[]]
      | some i => List.replicate (2 ^ (n - i.1)) [] at hs
    cases ho : (outEquivFormula (LeastNumberInstance n)).symm k with
    | none =>
      simp only [ho] at hs
      simpa using hs
    | some i =>
      simp only [ho] at hs
      exact List.eq_of_mem_replicate hs
  subst hs_nil
  rw [List.length_nil, add_zero, get_outEquivFormula_symm, termsDeg_le_iff]
  intro t ht
  rw [Sigma2SearchInstance.mem_axiomDNF_iff] at ht
  obtain ⟨w, hw⟩ := ht
  have h1 := length_le_depth_of_mem_toDNF hw
  rw [depth_map] at h1
  exact h1.trans (depth_leastNumberVerifier_le n _ w)

/-- `LeastNumber_n` admits a degree-`1` `uSA` refutation (`Main.tex:1042-1051`). -/
theorem leastNumber_hasDegreeUSA (n : ℕ) :
    HasDegreeUSA (LeastNumberInstance n).toFormula 1 :=
  ⟨leastNumber_usaRefutation n, deg_leastNumber_usaRefutation_le n⟩

end Papers.arxiv_2602_16810
