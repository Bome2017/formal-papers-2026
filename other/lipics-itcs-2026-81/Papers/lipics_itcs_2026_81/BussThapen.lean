module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Buss–Thapen Depth-vs-Width Tradeoff Formulas (`Theorem 14` and `Corollary 15`)

This module formalizes Section 2.6 of `lipics-itcs-2026-81`:
* Explicit construction of the Buss–Thapen contradiction `bussThapenFormula k c d hd` on
  `b * c * d + b * k` variables (`b = 2^k`) with `c + (d^c - 1) * b^2 * c + b ≤ d^c * b^2 * c`
  clauses of initial width at most `c + k + 1`.
* **Theorem 14** (`bussThapen_refutable`, `bussThapen_depth_ge_of_width_lt`): there exists a
  Resolution refutation of size at most `3 * d^c * b^2 * c` and width at most `2 * c + k - 1`,
  while every Resolution refutation of width strictly less than `b / 2` has depth at least `d^c`.
* `theorem14_literal_ineq_counterexample`: concrete witness `(b = 16, c = 2, d = 2)` showing the
  paper's literal `O(b c^2 d^c)` and width `c + log b + 1` bounds have swapped/understated terms.
* **Corollary 15** (`corollary15_family`): explicit `n`-variable CNF family `Ψ_n` refutable in size
  `2^{O(log^2 n)}` and width `O(log^2 n)`, while width `< Ω(n / log^2 n)` forces depth
  `2^{Ω(log^2 n)}`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

/-! ### Variables, Digits, and Pointers -/

/-- Variables of the Buss–Thapen formula `BT(2^k, c, d)`: base-`d` counter digits `x_{r, s, a}`
and binary pointer bits `p_{r, t}` for `r ∈ [2^k]`, `s ∈ [c]`, `a ∈ [d]`, `t ∈ [k]`. -/
inductive BTVar (k c d : ℕ) where
  | x (r : Fin (2 ^ k)) (s : Fin c) (a : Fin d)
  | p (r : Fin (2 ^ k)) (t : Fin k)
  deriving DecidableEq

instance (k c d : ℕ) : Fintype (BTVar k c d) :=
  Fintype.ofEquiv ((Fin (2 ^ k) × Fin c × Fin d) ⊕ (Fin (2 ^ k) × Fin k))
    { toFun := fun
        | .inl ⟨r, s, a⟩ => .x r s a
        | .inr ⟨r, t⟩ => .p r t
      invFun := fun
        | .x r s a => .inl ⟨r, s, a⟩
        | .p r t => .inr ⟨r, t⟩
      left_inv := by rintro (⟨r, s, a⟩ | ⟨r, t⟩) <;> rfl
      right_inv := by rintro (⟨r, s, a⟩ | ⟨r, t⟩) <;> rfl }

theorem card_BTVar (k c d : ℕ) :
    Fintype.card (BTVar k c d) = 2 ^ k * c * d + 2 ^ k * k := by
  have he : BTVar k c d ≃ ((Fin (2 ^ k) × Fin c × Fin d) ⊕ (Fin (2 ^ k) × Fin k)) :=
    { toFun := fun
        | .x r s a => .inl ⟨r, s, a⟩
        | .p r t => .inr ⟨r, t⟩
      invFun := fun
        | .inl ⟨r, s, a⟩ => .x r s a
        | .inr ⟨r, t⟩ => .p r t
      left_inv := by rintro (⟨r, s, a⟩ | ⟨r, t⟩) <;> rfl
      right_inv := by rintro (⟨r, s, a⟩ | ⟨r, t⟩) <;> rfl }
  rw [Fintype.card_congr he]
  simp [mul_assoc]

/-- Base-`d` digit `s` of `α`. -/
@[expose] def btDigit (d : ℕ) (hd : 0 < d) (α s : ℕ) : Fin d :=
  ⟨(α / d ^ s) % d, Nat.mod_lt _ hd⟩

theorem btDigit_val (d : ℕ) (hd : 0 < d) (α s : ℕ) :
    (btDigit d hd α s).1 = (α / d ^ s) % d := rfl

@[simp] theorem btDigit_zero (d : ℕ) (hd : 0 < d) (s : ℕ) :
    btDigit d hd 0 s = ⟨0, hd⟩ := by
  simp [btDigit]

/-- Binary bit `t` of `r`. -/
@[expose] def btBit (r t : ℕ) : Bool :=
  decide ((r / 2 ^ t) % 2 = 1)

theorem btBit_eq_of_lt {r₁ r₂ : ℕ} {k : ℕ} (h₁ : r₁ < 2 ^ k) (h₂ : r₂ < 2 ^ k)
    (heq : ∀ t : Fin k, btBit r₁ t.1 = btBit r₂ t.1) : r₁ = r₂ := by
  induction k generalizing r₁ r₂ with
  | zero => simp at h₁ h₂; omega
  | succ k ih =>
    have h0 : btBit r₁ 0 = btBit r₂ 0 := heq ⟨0, Nat.succ_pos k⟩
    simp only [btBit, pow_zero, Nat.div_one, decide_eq_decide] at h0
    have hmod : r₁ % 2 = r₂ % 2 := by
      have hm₁ : r₁ % 2 < 2 := Nat.mod_lt _ (by decide)
      have hm₂ : r₂ % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    have hd₁ : r₁ / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hd₂ : r₂ / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hdiv : r₁ / 2 = r₂ / 2 := ih hd₁ hd₂ fun t => by
      have ht := heq t.succ
      simpa [btBit, pow_succ', Nat.div_div_eq_div_mul] using ht
    omega

/-! ### Clauses and Formula Definition -/

/-- Disjunction `¬(counter(r) = α) = ⋁_{s < c} ¬x_{r, s, digit(α, s)}`. -/
@[expose] def negCounter (k c d : ℕ) (hd : 0 < d) (α : ℕ) (r : Fin (2 ^ k)) :
    Clause (BTVar k c d) :=
  List.ofFn fun s : Fin c => (.x r s (btDigit d hd α s.1), false)

theorem mem_negCounter_iff {k c d : ℕ} {hd : 0 < d} {α : ℕ} {r : Fin (2 ^ k)}
    {l : Literal (BTVar k c d)} :
    l ∈ negCounter k c d hd α r ↔ ∃ s : Fin c, (.x r s (btDigit d hd α s.1), false) = l := by
  simp [negCounter]

/-- Disjunction `¬(p_r = r') = ⋁_{t < k} (p_{r, t} != bit(r', t))`. -/
@[expose] def negPtr (k c d : ℕ) (r r' : Fin (2 ^ k)) : Clause (BTVar k c d) :=
  List.ofFn fun t : Fin k => (.p r t, !btBit r'.1 t.1)

/-- Start unit clause `x_{0, s, 0}`. -/
@[expose] def startClause (k c d : ℕ) (hd : 0 < d) (s : Fin c) : Clause (BTVar k c d) :=
  [(.x ⟨0, Nat.two_pow_pos k⟩ s ⟨0, hd⟩, true)]

theorem mem_startClause_iff {k c d : ℕ} {hd : 0 < d} {s : Fin c}
    {l : Literal (BTVar k c d)} :
    l ∈ startClause k c d hd s ↔ l = (.x ⟨0, Nat.two_pow_pos k⟩ s ⟨0, hd⟩, true) := by
  simp [startClause]

/-- Transition clause `¬(counter(r) = α) ∨ ¬(p_r = r') ∨ x_{r', s, (α+1)_s}`. -/
@[expose] def transClause (k c d : ℕ) (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) (s : Fin c) : Clause (BTVar k c d) :=
  negCounter k c d hd α.1 r ++ negPtr k c d r r' ++
    [(.x r' s (btDigit d hd (α.1 + 1) s.1), true)]

theorem transClause_negCounter_mem {k c d : ℕ} (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) (s s' : Fin c) :
    (.x r s' (btDigit d hd α.1 s'.1), false) ∈ transClause k c d hd α r r' s := by
  simp [transClause, negCounter]

theorem transClause_negPtr_mem {k c d : ℕ} (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) (s : Fin c) (t : Fin k) :
    (.p r t, !btBit r'.1 t.1) ∈ transClause k c d hd α r r' s := by
  simp [transClause, negPtr]

theorem transClause_target_mem {k c d : ℕ} (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) (s : Fin c) :
    (.x r' s (btDigit d hd (α.1 + 1) s.1), true) ∈ transClause k c d hd α r r' s := by
  simp [transClause]

/-- End clause `¬(counter(r) = d^c - 1)`. -/
@[expose] def endClause (k c d : ℕ) (hd : 0 < d) (r : Fin (2 ^ k)) : Clause (BTVar k c d) :=
  negCounter k c d hd (d ^ c - 1) r

theorem endClause_eq_negCounter (k c d : ℕ) (hd : 0 < d) (r : Fin (2 ^ k)) :
    endClause k c d hd r = negCounter k c d hd (d ^ c - 1) r := rfl

/-- The Buss–Thapen CNF formula `BT(2^k, c, d)`. -/
@[expose] def bussThapenFormula (k c d : ℕ) (hd : 0 < d) : CNF (BTVar k c d) :=
  List.ofFn (startClause k c d hd) ++
    (List.finRange (d ^ c - 1)).flatMap (fun α =>
      (List.finRange (2 ^ k)).flatMap (fun r =>
        (List.finRange (2 ^ k)).flatMap (fun r' =>
          List.ofFn (transClause k c d hd α r r')))) ++
    List.ofFn (endClause k c d hd)

theorem negCounter_length (k c d : ℕ) (hd : 0 < d) (α : ℕ) (r : Fin (2 ^ k)) :
    (negCounter k c d hd α r).length = c := by
  simp [negCounter]

theorem negPtr_length (k c d : ℕ) (r r' : Fin (2 ^ k)) :
    (negPtr k c d r r').length = k := by
  simp [negPtr]

theorem startClause_mem_bussThapen {k c d : ℕ} (hd : 0 < d) (s : Fin c) :
    startClause k c d hd s ∈ bussThapenFormula k c d hd := by
  simp [bussThapenFormula]

theorem transClause_mem_bussThapen {k c d : ℕ} (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) (s : Fin c) :
    transClause k c d hd α r r' s ∈ bussThapenFormula k c d hd := by
  simp only [bussThapenFormula, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨α, r, r', s, rfl⟩)

theorem endClause_mem_bussThapen {k c d : ℕ} (hd : 0 < d) (r : Fin (2 ^ k)) :
    endClause k c d hd r ∈ bussThapenFormula k c d hd := by
  simp [bussThapenFormula]

theorem mem_bussThapenFormula_iff {k c d : ℕ} {hd : 0 < d} {cl : Clause (BTVar k c d)} :
    cl ∈ bussThapenFormula k c d hd ↔
      (∃ s : Fin c, startClause k c d hd s = cl) ∨
      (∃ α : Fin (d ^ c - 1), ∃ r r' : Fin (2 ^ k), ∃ s : Fin c,
        transClause k c d hd α r r' s = cl) ∨
      (∃ r : Fin (2 ^ k), endClause k c d hd r = cl) := by
  simp only [bussThapenFormula, List.mem_append, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact or_assoc

theorem bussThapenFormula_length_eq (k c d : ℕ) (hd : 0 < d) :
    (bussThapenFormula k c d hd).length =
      c + (d ^ c - 1) * (2 ^ k) ^ 2 * c + 2 ^ k := by
  simp only [bussThapenFormula, List.length_append, List.length_ofFn]
  have hfl :
      ((List.finRange (d ^ c - 1)).flatMap (fun α =>
        (List.finRange (2 ^ k)).flatMap (fun r =>
          (List.finRange (2 ^ k)).flatMap (fun r' =>
            List.ofFn (transClause k c d hd α r r'))))).length =
        (d ^ c - 1) * (2 ^ k) ^ 2 * c := by
    have hr' : ∀ α r, ((List.finRange (2 ^ k)).flatMap (fun r' =>
        List.ofFn (transClause k c d hd α r r'))).length = 2 ^ k * c := by
      intro α r
      rw [List.length_flatMap]
      simp [List.length_ofFn]
    have hr : ∀ α, ((List.finRange (2 ^ k)).flatMap (fun r =>
        (List.finRange (2 ^ k)).flatMap (fun r' =>
          List.ofFn (transClause k c d hd α r r')))).length = (2 ^ k) ^ 2 * c := by
      intro α
      rw [List.length_flatMap]
      simp only [hr', List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      ring
    rw [List.length_flatMap]
    simp only [hr, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  rw [hfl]

theorem bussThapenFormula_length_le {k c d : ℕ} (hk : 1 ≤ k) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    (bussThapenFormula k c d (by omega)).length ≤ d ^ c * (2 ^ k) ^ 2 * c := by
  rw [bussThapenFormula_length_eq]
  have hdc_pos : 1 ≤ d ^ c := Nat.one_le_pow c d (by omega)
  have hb2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcb : c + 2 ^ k ≤ (2 ^ k) ^ 2 * c := by
    have h1 : c ≤ 2 ^ k * c := Nat.le_mul_of_pos_left c (by omega)
    have h2 : 2 ^ k ≤ 2 ^ k * c := Nat.le_mul_of_pos_right (2 ^ k) (by omega)
    have h3 : 2 * (2 ^ k * c) ≤ 2 ^ k * (2 ^ k * c) := Nat.mul_le_mul_right _ hb2
    calc c + 2 ^ k ≤ 2 * (2 ^ k * c) := by omega
      _ ≤ 2 ^ k * (2 ^ k * c) := h3
      _ = (2 ^ k) ^ 2 * c := by ring
  calc c + (d ^ c - 1) * (2 ^ k) ^ 2 * c + 2 ^ k
      = (d ^ c - 1) * ((2 ^ k) ^ 2 * c) + (c + 2 ^ k) := by ring
    _ ≤ (d ^ c - 1) * ((2 ^ k) ^ 2 * c) + (2 ^ k) ^ 2 * c := Nat.add_le_add_left hcb _
    _ = ((d ^ c - 1) + 1) * ((2 ^ k) ^ 2 * c) := by ring
    _ = d ^ c * (2 ^ k) ^ 2 * c := by rw [Nat.sub_add_cancel hdc_pos]; ring

theorem Clause.width_le_length {V : Type*} [DecidableEq V] (c : Clause V) :
    c.width ≤ c.length :=
  List.toFinset_card_le c

theorem bussThapenFormula_width_le {k c d : ℕ} (hd : 0 < d)
    {cl : Clause (BTVar k c d)} (hcl : cl ∈ bussThapenFormula k c d hd) :
    cl.width ≤ c + k + 1 := by
  refine (Clause.width_le_length cl).trans ?_
  simp only [bussThapenFormula, List.mem_append, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and] at hcl
  rcases hcl with (⟨s, rfl⟩ | ⟨α, r, r', s, rfl⟩) | ⟨r, rfl⟩
  · simp [startClause]
  · simp [transClause, negCounter_length, negPtr_length]; omega
  · simp [endClause, negCounter_length]; omega

theorem bussThapenFormula_width_pos {k c d : ℕ} (hc : 1 ≤ c) (hd : 0 < d)
    {cl : Clause (BTVar k c d)} (hcl : cl ∈ bussThapenFormula k c d hd) :
    1 ≤ cl.width := by
  have hne : cl ≠ [] := by
    simp only [bussThapenFormula, List.mem_append, List.mem_ofFn, List.mem_flatMap,
      List.mem_finRange, true_and] at hcl
    rcases hcl with (⟨s, rfl⟩ | ⟨α, r, r', s, rfl⟩) | ⟨r, rfl⟩
    · simp [startClause]
    · simp [transClause]
    · intro h
      have hl : (endClause k c d hd r).length = 0 := by rw [h]; rfl
      simp [endClause, negCounter_length] at hl
      omega
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil cl hne
  rw [Clause.width]
  exact Finset.card_pos.2 ⟨l, List.mem_toFinset.2 hl⟩

/-- Concrete counterexample showing the literal `Theorem 14` bound `O(b c^2 d^c)` in the paper
swaps `b^2 c` and `b c^2` (`b = 16, c = 2, d = 2`), and refutation width `2c + log b - 1`
strictly exceeds initial width `c + log b + 1` for `c ≥ 3`. -/
theorem theorem14_literal_ineq_counterexample :
    let k := 4
    let b := 2 ^ k
    let c := 2
    let d := 2
    (bussThapenFormula k c d (by decide)).length = 1554 ∧
      d ^ c * b * c ^ 2 < (bussThapenFormula k c d (by decide)).length ∧
      (let c' := 3; c' + k + 1 < 2 * c' + k - 1) := by
  refine ⟨?_, ?_, by decide⟩
  · rw [bussThapenFormula_length_eq]; decide
  · rw [bussThapenFormula_length_eq]; decide

/-! ### Explicit Resolution Refutation (`Theorem 14` Upper Bound) -/

section UpperBound

private def CounterPrefix {k c d : ℕ} (hd : 0 < d) (α : ℕ) (r : Fin (2 ^ k))
    (m : ℕ) (cl : Clause (BTVar k c d)) : Prop :=
  ∀ l ∈ cl, ∃ s : Fin c, m ≤ s.1 ∧ l = (.x r s (btDigit d hd α s.1), false)

private def TransPrefix {k c d : ℕ} (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) (m : ℕ) (cl : Clause (BTVar k c d)) : Prop :=
  ∀ l ∈ cl,
    l ∈ negCounter k c d hd α.1 r ∨ l ∈ negPtr k c d r r' ∨
      ∃ s : Fin c, m ≤ s.1 ∧ l = (.x r' s (btDigit d hd (α.1 + 1) s.1), false)

private theorem width_le_of_transPrefix {k c d : ℕ} (hc : 1 ≤ c) (hd : 0 < d)
    (α : Fin (d ^ c - 1)) (r r' : Fin (2 ^ k)) {m : ℕ} {cl : Clause (BTVar k c d)}
    (hm : 1 ≤ m ∨ (∀ l ∈ cl, ∃ s : Fin c, l = (.x r' s (btDigit d hd (α.1 + 1) s.1), false)))
    (hcl : TransPrefix hd α r r' m cl) :
    cl.width ≤ 2 * c + k - 1 := by
  classical
  let A : Finset (Literal (BTVar k c d)) :=
    Finset.univ.image fun s : Fin c => (.x r s (btDigit d hd α.1 s.1), false)
  let B : Finset (Literal (BTVar k c d)) :=
    Finset.univ.image fun t : Fin k => (.p r t, !btBit r'.1 t.1)
  let C : Finset (Literal (BTVar k c d)) :=
    (Finset.univ.filter fun s : Fin c => m ≤ s.1).image
      fun s : Fin c => (.x r' s (btDigit d hd (α.1 + 1) s.1), false)
  rcases hm with hm1 | honly
  · have hsub : cl.toFinset ⊆ A ∪ B ∪ C := by
      intro l hl
      rcases hcl l (List.mem_toFinset.1 hl) with hA | hB | ⟨s, hms, rfl⟩
      · simp only [negCounter, List.mem_ofFn] at hA
        rcases hA with ⟨s, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩))
      · simp only [negPtr, List.mem_ofFn] at hB
        rcases hB with ⟨t, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hms⟩, rfl⟩)
    have hA : A.card ≤ c := Finset.card_image_le.trans_eq (Finset.card_fin c)
    have hB : B.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_fin k)
    have hC : C.card ≤ c - 1 := by
      refine Finset.card_image_le.trans ?_
      have hss : Finset.univ.filter (fun s : Fin c => m ≤ s.1) ⊆
          Finset.univ.erase ⟨0, hc⟩ := by
        intro s hs
        rw [Finset.mem_erase]
        exact ⟨fun h0 => by
          have hs2 := (Finset.mem_filter.1 hs).2
          subst h0; simp at hs2; omega, Finset.mem_univ _⟩
      exact (Finset.card_le_card hss).trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
    have hcard : cl.width ≤ A.card + B.card + C.card := by
      rw [Clause.width]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  · have hsub : cl.toFinset ⊆
        Finset.univ.image fun s : Fin c => (.x r' s (btDigit d hd (α.1 + 1) s.1), false) := by
      intro l hl
      obtain ⟨s, rfl⟩ := honly l (List.mem_toFinset.1 hl)
      exact Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩
    have hcard : cl.width ≤ c := by
      rw [Clause.width]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin c))
    omega

private theorem transChain {k c d : ℕ} (hc : 2 ≤ c) (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r r' : Fin (2 ^ k)) {ls : List (Clause (BTVar k c d))}
    (hls : (bussThapenFormula k c d hd).IsProof ls)
    {c₀ : Clause (BTVar k c d)} (hc₀ : c₀ ∈ ls)
    (hc₀_pref : CounterPrefix hd (α.1 + 1) r' 0 c₀) :
    ∀ m ≤ c, ∃ (ls' : List (Clause (BTVar k c d))) (cl : Clause (BTVar k c d)),
      (bussThapenFormula k c d hd).IsProof ls' ∧ cl ∈ ls' ∧
      TransPrefix hd α r r' m cl ∧
      (∀ d ∈ ls, d ∈ ls') ∧
      (∀ d ∈ ls', d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
      ls'.length ≤ ls.length + 2 * m := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨ls, c₀, hls, hc₀, fun l hl => Or.inr (Or.inr (hc₀_pref l hl)),
      fun _ hd => hd, fun d hd => Or.inl hd, by simp⟩
  | succ m ih =>
    obtain ⟨ls', cl, hls', hcl, hpref, hsub, hw, hlen⟩ := ih (Nat.le_of_lt hm)
    let v : BTVar k c d := .x r' ⟨m, hm⟩ (btDigit d hd (α.1 + 1) m)
    by_cases hmem : (v, false) ∈ cl
    · let tax := transClause k c d hd α r r' ⟨m, hm⟩
      let res := tax.resolvent cl v
      refine ⟨res :: tax :: ls', res, ?_, List.mem_cons_self, ?_,
        fun d hd => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub d hd)), ?_, ?_⟩
      · exact (hls'.mem (transClause_mem_bussThapen hd α r r' ⟨m, hm⟩)).resolvent v
          List.mem_cons_self (List.mem_cons_of_mem _ hcl) (by simp [tax, transClause, v]) hmem
      · intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
        · simp only [tax, transClause, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hl1
          rcases hl1 with (h1 | h1) | rfl
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact absurd rfl hne
        · rcases hpref l hl2 with h1 | h2 | ⟨s, hms, rfl⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · rcases Nat.eq_or_lt_of_le hms with hmeq | hmlt
            · have hsfin : s = ⟨m, hm⟩ := Fin.ext hmeq.symm
              subst hsfin
              exact absurd rfl hne
            · exact Or.inr (Or.inr ⟨s, hmlt, rfl⟩)
      · intro d hd'
        rcases List.mem_cons.1 hd' with rfl | hd'
        · right
          refine width_le_of_transPrefix (by omega) hd α r r' (Or.inl (Nat.succ_pos m)) ?_
          intro l hl
          rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
          · simp only [tax, transClause, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false] at hl1
            rcases hl1 with (h1 | h1) | rfl
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
            · exact absurd rfl hne
          · rcases hpref l hl2 with h1 | h2 | ⟨s, hms, rfl⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · rcases Nat.eq_or_lt_of_le hms with hmeq | hmlt
              · have hsfin : s = ⟨m, hm⟩ := Fin.ext hmeq.symm
                subst hsfin
                exact absurd rfl hne
              · exact Or.inr (Or.inr ⟨s, hmlt, rfl⟩)
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · right
            exact (bussThapenFormula_width_le hd (transClause_mem_bussThapen hd α r r' ⟨m,
              hm⟩)).trans (by omega)
          · exact hw d hd'
      · simp; omega
    · refine ⟨ls', cl, hls', hcl, ?_, hsub, hw, by omega⟩
      intro l hl
      rcases hpref l hl with h1 | h2 | ⟨s, hms, rfl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases Nat.eq_or_lt_of_le hms with hmeq | hmlt
        · have hsfin : s = ⟨m, hm⟩ := Fin.ext hmeq.symm
          subst hsfin
          exact absurd hl hmem
        · exact Or.inr (Or.inr ⟨s, hmlt, rfl⟩)

private def PtrTreeInv {k c d : ℕ} (hd : 0 < d) (α : ℕ) (r : Fin (2 ^ k))
    (rem : ℕ) (u : ℕ) (cl : Clause (BTVar k c d)) : Prop :=
  ∀ l ∈ cl, l ∈ negCounter k c d hd α r ∨
    ∃ t : Fin k, t.1 < rem ∧ l = (.p r t, !btBit u t.1)

private theorem width_le_of_ptrTreeInv {k c d : ℕ} (_hc : 1 ≤ c) (hd : 0 < d) (α : ℕ)
    (r : Fin (2 ^ k)) {rem u : ℕ} {cl : Clause (BTVar k c d)} (hcl : PtrTreeInv hd α r rem u cl) :
    cl.width ≤ 2 * c + k - 1 := by
  classical
  let A : Finset (Literal (BTVar k c d)) :=
    Finset.univ.image fun s : Fin c => (.x r s (btDigit d hd α s.1), false)
  let B : Finset (Literal (BTVar k c d)) :=
    Finset.univ.image fun t : Fin k => (.p r t, !btBit u t.1)
  have hsub : cl.toFinset ⊆ A ∪ B := by
    intro l hl
    rcases hcl l (List.mem_toFinset.1 hl) with hA | ⟨t, _, rfl⟩
    · simp only [negCounter, List.mem_ofFn] at hA
      rcases hA with ⟨s, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)
  have hA : A.card ≤ c := Finset.card_image_le.trans_eq (Finset.card_fin c)
  have hB : B.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_fin k)
  have hcard : cl.width ≤ A.card + B.card := by
    rw [Clause.width]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private theorem btBit_add_pow_two_of_lt {u t rem : ℕ} (ht : t < rem) :
    btBit (u + 2 ^ rem) t = btBit u t := by
  simp only [btBit]
  have hdiv : 2 ^ t ∣ 2 ^ rem := Nat.pow_dvd_pow 2 (Nat.le_of_lt ht)
  obtain ⟨q, hq⟩ := hdiv
  have hrem_eq : rem = t + (rem - t) := (Nat.add_sub_cancel' (Nat.le_of_lt ht)).symm
  have h2q : 2 ∣ q := by
    have hp : 2 ^ rem = 2 ^ t * 2 ^ (rem - t) := by rw [← pow_add, ← hrem_eq]
    rw [hp] at hq
    have hq_eq : q = 2 ^ (rem - t) := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) t) hq.symm
    rw [hq_eq]
    exact dvd_pow_self 2 (Nat.sub_ne_zero_of_lt ht)
  obtain ⟨m, rfl⟩ := h2q
  rw [hq, Nat.add_mul_div_left _ _ (pow_pos (by decide) t), Nat.add_mul_mod_self_left]

private theorem btBit_of_lt {u rem : ℕ} (hu : u < 2 ^ rem) : btBit u rem = false := by
  simp [btBit, Nat.div_eq_of_lt hu]

private theorem btBit_add_pow_two_self {u rem : ℕ} (hu : u < 2 ^ rem) :
    btBit (u + 2 ^ rem) rem = true := by
  simp only [btBit, decide_eq_true_eq]
  rw [Nat.add_div_right _ (pow_pos (by decide) rem), Nat.div_eq_of_lt hu]

private theorem ptrTreeCombine {k c d : ℕ} (hc : 1 ≤ c) (hd : 0 < d) (α : ℕ) (r : Fin (2 ^ k)) :
    ∀ rem ≤ k, ∀ ls : List (Clause (BTVar k c d)), (bussThapenFormula k c d hd).IsProof ls →
      (∀ u : Fin (2 ^ rem), ∃ cl ∈ ls, PtrTreeInv hd α r rem u.1 cl) →
      ∃ (ls' : List (Clause (BTVar k c d))) (cl₀ : Clause (BTVar k c d)),
        (bussThapenFormula k c d hd).IsProof ls' ∧ cl₀ ∈ ls' ∧
        PtrTreeInv hd α r 0 0 cl₀ ∧
        (∀ d ∈ ls, d ∈ ls') ∧
        (∀ d ∈ ls', d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
        ls'.length ≤ ls.length + 2 ^ rem := by
  intro rem hrem
  induction rem with
  | zero =>
    intro ls hls hcov
    obtain ⟨cl₀, hcl₀, hinv⟩ := hcov ⟨0, by decide⟩
    exact ⟨ls, cl₀, hls, hcl₀, hinv, fun _ hd => hd, fun _ hd => Or.inl hd, Nat.le_add_right _ _⟩
  | succ rem ih =>
    intro ls hls hcov
    have mergeOne : ∀ (m : ℕ), m ≤ 2 ^ rem →
        ∃ (ls₁ : List (Clause (BTVar k c d))) (g : Fin m → Clause (BTVar k c d)),
          (bussThapenFormula k c d hd).IsProof ls₁ ∧
          (∀ u : Fin m, g u ∈ ls₁ ∧ PtrTreeInv hd α r rem u.1 (g u)) ∧
          (∀ d ∈ ls, d ∈ ls₁) ∧
          (∀ d ∈ ls₁, d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
          ls₁.length ≤ ls.length + m := by
      intro m hm
      induction m with
      | zero =>
        exact ⟨ls, Fin.elim0, hls, fun u => u.elim0, fun _ hd => hd,
          fun _ hd => Or.inl hd, le_rfl⟩
      | succ m ihm =>
        obtain ⟨ls₁, g, hls₁, hg, hsub₁, hw₁, hlen₁⟩ := ihm (Nat.le_of_lt hm)
        have hm0 : m < 2 ^ (rem + 1) := lt_of_lt_of_le hm (by rw [pow_succ]; omega)
        have hm1 : m + 2 ^ rem < 2 ^ (rem + 1) := by rw [pow_succ, mul_two]; omega
        obtain ⟨c₀, hc₀_mem, hc₀_inv⟩ := hcov ⟨m, hm0⟩
        obtain ⟨c₁, hc₁_mem, hc₁_inv⟩ := hcov ⟨m + 2 ^ rem, hm1⟩
        have hc₀_ls₁ : c₀ ∈ ls₁ := hsub₁ c₀ hc₀_mem
        have hc₁_ls₁ : c₁ ∈ ls₁ := hsub₁ c₁ hc₁_mem
        let v : BTVar k c d := .p r ⟨rem, by omega⟩
        by_cases h0 : (v, true) ∈ c₀
        · by_cases h1 : (v, false) ∈ c₁
          · let res := c₀.resolvent c₁ v
            have hres_inv : PtrTreeInv hd α r rem m res := by
              intro l hl
              rcases Clause.mem_resolvent.1 hl with ⟨hl0, hne⟩ | ⟨hl1, hne⟩
              · rcases hc₀_inv l hl0 with hneg | ⟨t, htrem, rfl⟩
                · exact Or.inl hneg
                · rcases Nat.lt_succ_iff_lt_or_eq.1 htrem with ht | hteq
                  · exact Or.inr ⟨t, ht, rfl⟩
                  · have hteq' : t = ⟨rem, by omega⟩ := Fin.ext hteq
                    rw [hteq'] at hne
                    exact absurd (by simp [v, btBit_of_lt hm]) hne
              · rcases hc₁_inv l hl1 with hneg | ⟨t, htrem, rfl⟩
                · exact Or.inl hneg
                · rcases Nat.lt_succ_iff_lt_or_eq.1 htrem with ht | hteq
                  · refine Or.inr ⟨t, ht, ?_⟩
                    rw [btBit_add_pow_two_of_lt ht]
                  · have hteq' : t = ⟨rem, by omega⟩ := Fin.ext hteq
                    rw [hteq'] at hne
                    exact absurd (by simp [v, btBit_add_pow_two_self hm]) hne
            refine ⟨res :: ls₁, Fin.snoc g res, hls₁.resolvent v hc₀_ls₁ hc₁_ls₁ h0 h1, ?_,
              fun d hd => List.mem_cons_of_mem _ (hsub₁ d hd), ?_, ?_⟩
            · intro u
              by_cases hu : u.1 = m
              · have hu_eq : u = Fin.last m := Fin.ext hu
                subst hu_eq
                simp only [Fin.snoc_last]
                exact ⟨List.mem_cons_self, hres_inv⟩
              · have hlt : u.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.2) hu
                let j : Fin m := ⟨u.1, hlt⟩
                have hu_eq : u = j.castSucc := Fin.ext rfl
                rw [hu_eq, Fin.snoc_castSucc]
                exact ⟨List.mem_cons_of_mem _ (hg j).1, (hg j).2⟩
            · intro d hd'
              rcases List.mem_cons.1 hd' with rfl | hd'
              · exact Or.inr (width_le_of_ptrTreeInv hc hd α r hres_inv)
              · exact hw₁ d hd'
            · simp; omega
          · have hc₁_inv' : PtrTreeInv hd α r rem m c₁ := by
              intro l hl
              rcases hc₁_inv l hl with hneg | ⟨t, htrem, rfl⟩
              · exact Or.inl hneg
              · rcases Nat.lt_succ_iff_lt_or_eq.1 htrem with ht | hteq
                · refine Or.inr ⟨t, ht, ?_⟩
                  rw [btBit_add_pow_two_of_lt ht]
                · have hteq' : t = ⟨rem, by omega⟩ := Fin.ext hteq
                  rw [hteq'] at hl
                  have hmem' : (v, false) ∈ c₁ := by
                    simpa [v, btBit_add_pow_two_self hm] using hl
                  exact absurd hmem' h1
            refine ⟨ls₁, Fin.snoc g c₁, hls₁, ?_, hsub₁, hw₁, by omega⟩
            intro u
            by_cases hu : u.1 = m
            · have hu_eq : u = Fin.last m := Fin.ext hu
              subst hu_eq
              simp only [Fin.snoc_last]
              exact ⟨hc₁_ls₁, hc₁_inv'⟩
            · have hlt : u.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.2) hu
              let j : Fin m := ⟨u.1, hlt⟩
              have hu_eq : u = j.castSucc := Fin.ext rfl
              rw [hu_eq, Fin.snoc_castSucc]
              exact hg j
        · have hc₀_inv' : PtrTreeInv hd α r rem m c₀ := by
            intro l hl
            rcases hc₀_inv l hl with hneg | ⟨t, htrem, rfl⟩
            · exact Or.inl hneg
            · rcases Nat.lt_succ_iff_lt_or_eq.1 htrem with ht | hteq
              · exact Or.inr ⟨t, ht, rfl⟩
              · have hteq' : t = ⟨rem, by omega⟩ := Fin.ext hteq
                rw [hteq'] at hl
                have hmem' : (v, true) ∈ c₀ := by
                  simpa [v, btBit_of_lt hm] using hl
                exact absurd hmem' h0
          refine ⟨ls₁, Fin.snoc g c₀, hls₁, ?_, hsub₁, hw₁, by omega⟩
          intro u
          by_cases hu : u.1 = m
          · have hu_eq : u = Fin.last m := Fin.ext hu
            subst hu_eq
            simp only [Fin.snoc_last]
            exact ⟨hc₀_ls₁, hc₀_inv'⟩
          · have hlt : u.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.2) hu
            let j : Fin m := ⟨u.1, hlt⟩
            have hu_eq : u = j.castSucc := Fin.ext rfl
            rw [hu_eq, Fin.snoc_castSucc]
            exact hg j
    obtain ⟨ls₁, g, hls₁, hg, hsub₁, hw₁, hlen₁⟩ := mergeOne (2 ^ rem) le_rfl
    obtain ⟨ls', cl₀, hls', hcl₀, hinv, hsub', hw', hlen'⟩ :=
      ih (Nat.le_of_lt hrem) ls₁ hls₁ fun u => ⟨g u, hg u⟩
    refine ⟨ls', cl₀, hls', hcl₀, hinv, fun d hd => hsub' d (hsub₁ d hd), ?_, ?_⟩
    · intro d hd'
      rcases hw' d hd' with hd₁ | hwd
      · exact hw₁ d hd₁
      · exact Or.inr hwd
    · calc ls'.length ≤ ls₁.length + 2 ^ rem := hlen'
        _ ≤ ls.length + 2 ^ rem + 2 ^ rem := Nat.add_le_add_right hlen₁ _
        _ = ls.length + 2 ^ (rem + 1) := by rw [pow_succ, mul_two]; omega

private theorem transForChildren {k c d : ℕ} (hc : 2 ≤ c) (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r : Fin (2 ^ k)) {ls : List (Clause (BTVar k c d))}
    (hls : (bussThapenFormula k c d hd).IsProof ls)
    (hnext : ∀ r' : Fin (2 ^ k), ∃ cl ∈ ls, CounterPrefix hd (α.1 + 1) r' 0 cl) :
    ∀ m ≤ 2 ^ k, ∃ (ls' : List (Clause (BTVar k c d))) (g : Fin m → Clause (BTVar k c d)),
      (bussThapenFormula k c d hd).IsProof ls' ∧
      (∀ u : Fin m, g u ∈ ls' ∧ PtrTreeInv hd α.1 r k u.1 (g u)) ∧
      (∀ d ∈ ls, d ∈ ls') ∧
      (∀ d ∈ ls', d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
      ls'.length ≤ ls.length + m * (2 * c) := by
  intro m hm
  induction m with
  | zero => exact ⟨ls, Fin.elim0, hls, fun u => u.elim0, fun _ hd => hd, fun _ hd => Or.inl hd,
      by simp⟩
  | succ m ihm =>
    obtain ⟨ls₁, g, hls₁, hg, hsub₁, hw₁, hlen₁⟩ := ihm (Nat.le_of_lt hm)
    let r' : Fin (2 ^ k) := ⟨m, hm⟩
    obtain ⟨c₀, hc₀_mem, hc₀_pref⟩ := hnext r'
    obtain ⟨ls₂, cl, hls₂, hcl, hpref, hsub₂, hw₂, hlen₂⟩ :=
      transChain hc hd α r r' hls₁ (hsub₁ c₀ hc₀_mem) hc₀_pref c le_rfl
    have hinv : PtrTreeInv hd α.1 r k m cl := by
      intro l hl
      rcases hpref l hl with hneg | hptr | ⟨s, hcs, _⟩
      · exact Or.inl hneg
      · simp only [negPtr, List.mem_ofFn] at hptr
        rcases hptr with ⟨t, rfl⟩
        exact Or.inr ⟨t, t.2, rfl⟩
      · exact absurd hcs (not_le_of_gt s.2)
    refine ⟨ls₂, Fin.snoc g cl, hls₂, ?_, fun d hd => hsub₂ d (hsub₁ d hd), ?_, ?_⟩
    · intro u
      by_cases hu : u.1 = m
      · have hu_eq : u = Fin.last m := Fin.ext hu
        subst hu_eq
        simp only [Fin.snoc_last]
        exact ⟨hcl, hinv⟩
      · have hlt : u.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.2) hu
        let j : Fin m := ⟨u.1, hlt⟩
        have hu_eq : u = j.castSucc := Fin.ext rfl
        rw [hu_eq, Fin.snoc_castSucc]
        exact ⟨hsub₂ _ (hg j).1, (hg j).2⟩
    · intro d hd'
      rcases hw₂ d hd' with hd₁ | hwd
      · exact hw₁ d hd₁
      · exact Or.inr hwd
    · calc ls₂.length ≤ ls₁.length + 2 * c := hlen₂
        _ ≤ ls.length + m * (2 * c) + 2 * c := Nat.add_le_add_right hlen₁ _
        _ = ls.length + (m + 1) * (2 * c) := by ring

private theorem deriveOneNode {k c d : ℕ} (hc : 2 ≤ c) (hd : 0 < d) (α : Fin (d ^ c - 1))
    (r : Fin (2 ^ k)) {ls : List (Clause (BTVar k c d))}
    (hls : (bussThapenFormula k c d hd).IsProof ls)
    (hnext : ∀ r' : Fin (2 ^ k), ∃ cl ∈ ls, CounterPrefix hd (α.1 + 1) r' 0 cl) :
    ∃ (ls' : List (Clause (BTVar k c d))) (cl₀ : Clause (BTVar k c d)),
      (bussThapenFormula k c d hd).IsProof ls' ∧ cl₀ ∈ ls' ∧
      CounterPrefix hd α.1 r 0 cl₀ ∧
      (∀ d ∈ ls, d ∈ ls') ∧
      (∀ d ∈ ls', d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
      ls'.length ≤ ls.length + 2 ^ k * (2 * c + 1) := by
  obtain ⟨ls₁, g, hls₁, hg, hsub₁, hw₁, hlen₁⟩ :=
    transForChildren hc hd α r hls hnext (2 ^ k) le_rfl
  obtain ⟨ls', cl₀, hls', hcl₀, hinv₀, hsub', hw', hlen'⟩ :=
    ptrTreeCombine (by omega) hd α.1 r k le_rfl ls₁ hls₁ fun u => ⟨g u, hg u⟩
  have hpref₀ : CounterPrefix hd α.1 r 0 cl₀ := by
    intro l hl
    rcases hinv₀ l hl with hneg | ⟨t, ht, _⟩
    · simp only [negCounter, List.mem_ofFn] at hneg
      rcases hneg with ⟨s, rfl⟩
      exact ⟨s, Nat.zero_le _, rfl⟩
    · omega
  refine ⟨ls', cl₀, hls', hcl₀, hpref₀, fun d hd => hsub' d (hsub₁ d hd), ?_, ?_⟩
  · intro d hd'
    rcases hw' d hd' with hd₁ | hwd
    · exact hw₁ d hd₁
    · exact Or.inr hwd
  · calc ls'.length ≤ ls₁.length + 2 ^ k := hlen'
      _ ≤ ls.length + 2 ^ k * (2 * c) + 2 ^ k := Nat.add_le_add_right hlen₁ _
      _ = ls.length + 2 ^ k * (2 * c + 1) := by ring

private theorem deriveAllNodesAtLevel {k c d : ℕ} (hc : 2 ≤ c) (hd : 0 < d)
    (α : Fin (d ^ c - 1)) {ls : List (Clause (BTVar k c d))}
    (hls : (bussThapenFormula k c d hd).IsProof ls)
    (hnext : ∀ r' : Fin (2 ^ k), ∃ cl ∈ ls, CounterPrefix hd (α.1 + 1) r' 0 cl) :
    ∀ m (hm : m ≤ 2 ^ k),
      ∃ (ls' : List (Clause (BTVar k c d))) (g : Fin m → Clause (BTVar k c d)),
      (bussThapenFormula k c d hd).IsProof ls' ∧
      (∀ r : Fin m, g r ∈ ls' ∧
        CounterPrefix hd α.1 ⟨r.1, lt_of_lt_of_le r.2 hm⟩ 0 (g r)) ∧
      (∀ d ∈ ls, d ∈ ls') ∧
      (∀ d ∈ ls', d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
      ls'.length ≤ ls.length + m * (2 ^ k * (2 * c + 1)) := by
  intro m hm
  induction m with
  | zero => exact ⟨ls, Fin.elim0, hls, fun u => u.elim0, fun _ hd => hd, fun _ hd => Or.inl hd,
      by simp⟩
  | succ m ihm =>
    obtain ⟨ls₁, g, hls₁, hg, hsub₁, hw₁, hlen₁⟩ := ihm (Nat.le_of_lt hm)
    let r : Fin (2 ^ k) := ⟨m, hm⟩
    obtain ⟨ls₂, cl₀, hls₂, hcl₀, hpref₀, hsub₂, hw₂, hlen₂⟩ :=
      deriveOneNode hc hd α r hls₁ fun r' => by
        obtain ⟨c₀, hc₀, hp⟩ := hnext r'
        exact ⟨c₀, hsub₁ c₀ hc₀, hp⟩
    refine ⟨ls₂, Fin.snoc g cl₀, hls₂, ?_, fun d hd => hsub₂ d (hsub₁ d hd), ?_, ?_⟩
    · intro u
      by_cases hu : u.1 = m
      · have hu_eq : u = Fin.last m := Fin.ext hu
        subst hu_eq
        simp only [Fin.snoc_last]
        exact ⟨hcl₀, hpref₀⟩
      · have hlt : u.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.2) hu
        let j : Fin m := ⟨u.1, hlt⟩
        have hu_eq : u = j.castSucc := Fin.ext rfl
        rw [hu_eq, Fin.snoc_castSucc]
        exact ⟨hsub₂ _ (hg j).1, (hg j).2⟩
    · intro d hd'
      rcases hw₂ d hd' with hd₁ | hwd
      · exact hw₁ d hd₁
      · exact Or.inr hwd
    · calc ls₂.length ≤ ls₁.length + 2 ^ k * (2 * c + 1) := hlen₂
        _ ≤ ls.length + m * (2 ^ k * (2 * c + 1)) + 2 ^ k * (2 * c + 1) :=
            Nat.add_le_add_right hlen₁ _
        _ = ls.length + (m + 1) * (2 ^ k * (2 * c + 1)) := by ring

private theorem deriveInitEndClauses {k c d : ℕ} (_hc : 1 ≤ c) (hd : 0 < d) :
    ∀ m (hm : m ≤ 2 ^ k), ∃ ls : List (Clause (BTVar k c d)),
      (bussThapenFormula k c d hd).IsProof ls ∧
      (∀ r : Fin m, endClause k c d hd ⟨r.1, lt_of_lt_of_le r.2 hm⟩ ∈ ls) ∧
      (∀ cl ∈ ls, cl.width ≤ 2 * c + k - 1) ∧
      ls.length ≤ m := by
  intro m hm
  induction m with
  | zero => exact ⟨[], CNF.IsProof.nil, fun u => u.elim0, fun _ h => by simp at h, le_rfl⟩
  | succ m ihm =>
    obtain ⟨ls, hls, hcov, hw, hlen⟩ := ihm (Nat.le_of_lt hm)
    let r : Fin (2 ^ k) := ⟨m, hm⟩
    refine ⟨endClause k c d hd r :: ls, hls.mem (endClause_mem_bussThapen hd r), ?_, ?_, ?_⟩
    · intro u
      by_cases hu : u.1 = m
      · have hr_eq : (⟨u.1, lt_of_lt_of_le u.2 hm⟩ : Fin (2 ^ k)) = r := Fin.ext hu
        rw [hr_eq]
        exact List.mem_cons_self
      · have hlt : u.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.2) hu
        exact List.mem_cons_of_mem _ (hcov ⟨u.1, hlt⟩)
    · intro cl hcl
      rcases List.mem_cons.1 hcl with rfl | hcl
      · have hw_end : (endClause k c d hd r).width ≤ c := by
          refine (Clause.width_le_length _).trans ?_
          simp [endClause, negCounter]
        exact hw_end.trans (by omega)
      · exact hw cl hcl
    · simp; omega

private theorem finishWithStartClauses {k c d : ℕ} (_hc : 1 ≤ c) (hd : 0 < d)
    {ls : List (Clause (BTVar k c d))} (hls : (bussThapenFormula k c d hd).IsProof ls)
    {c₀ : Clause (BTVar k c d)} (hc₀ : c₀ ∈ ls)
    (hc₀_pref : CounterPrefix hd 0 ⟨0, pow_pos (by decide) k⟩ 0 c₀) :
    ∀ m ≤ c, ∃ (ls' : List (Clause (BTVar k c d))) (cl : Clause (BTVar k c d)),
      (bussThapenFormula k c d hd).IsProof ls' ∧ cl ∈ ls' ∧
      CounterPrefix hd 0 ⟨0, pow_pos (by decide) k⟩ m cl ∧
      (∀ d ∈ ls', d ∈ ls ∨ d.width ≤ 2 * c + k - 1) ∧
      ls'.length ≤ ls.length + 2 * m := by
  intro m hm
  induction m with
  | zero => exact ⟨ls, c₀, hls, hc₀, hc₀_pref, fun _ hd => Or.inl hd, by simp⟩
  | succ m ih =>
    obtain ⟨ls₁, cl, hls₁, hcl, hpref, hw, hlen⟩ := ih (Nat.le_of_lt hm)
    let v : BTVar k c d := .x ⟨0, pow_pos (by decide) k⟩ ⟨m, hm⟩ ⟨0, hd⟩
    by_cases hmem : (v, false) ∈ cl
    · let sax := startClause k c d hd ⟨m, hm⟩
      let res := sax.resolvent cl v
      refine ⟨res :: sax :: ls₁, res, ?_, List.mem_cons_self, ?_, ?_, ?_⟩
      · exact (hls₁.mem (startClause_mem_bussThapen hd ⟨m, hm⟩)).resolvent v
          List.mem_cons_self (List.mem_cons_of_mem _ hcl) (by simp [sax, startClause, v]) hmem
      · intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
        · simp only [sax, startClause, List.mem_cons, List.not_mem_nil, or_false] at hl1
          subst hl1
          exact absurd rfl hne
        · obtain ⟨s, hms, rfl⟩ := hpref l hl2
          rcases Nat.eq_or_lt_of_le hms with hmeq | hmlt
          · have hsfin : s = ⟨m, hm⟩ := Fin.ext hmeq.symm
            subst hsfin
            simp only [btDigit_zero] at hne
            exact absurd rfl hne
          · exact ⟨s, hmlt, rfl⟩
      · intro d hd'
        rcases List.mem_cons.1 hd' with rfl | hd'
        · right
          have hsub : res.toFinset ⊆
              Finset.univ.image fun s : Fin c =>
                (.x ⟨0, pow_pos (by decide) k⟩ s ⟨0, hd⟩, false) := by
            intro l hl
            rcases Clause.mem_resolvent.1 (List.mem_toFinset.1 hl) with ⟨hl1, hne⟩ | ⟨hl2, _⟩
            · simp only [sax, startClause, List.mem_cons, List.not_mem_nil, or_false] at hl1
              subst hl1
              exact absurd rfl hne
            · obtain ⟨s, _, rfl⟩ := hpref l hl2
              exact Finset.mem_image.2 ⟨s, Finset.mem_univ _, by simp [btDigit_zero]⟩
          have hw_le : res.width ≤ c := by
            rw [Clause.width]
            exact (Finset.card_le_card hsub).trans
              (Finset.card_image_le.trans_eq (Finset.card_fin c))
          exact hw_le.trans (by omega)
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · right
            have hw_sax : sax.width ≤ 1 := by
              refine (Clause.width_le_length _).trans ?_
              simp [sax, startClause]
            exact hw_sax.trans (by omega)
          · exact hw d hd'
      · simp; omega
    · refine ⟨ls₁, cl, hls₁, hcl, ?_, hw, by omega⟩
      intro l hl
      obtain ⟨s, hms, rfl⟩ := hpref l hl
      rcases Nat.eq_or_lt_of_le hms with hmeq | hmlt
      · have hsfin : s = ⟨m, hm⟩ := Fin.ext hmeq.symm
        subst hsfin
        simp only [btDigit_zero] at hl
        exact absurd hl hmem
      · exact ⟨s, hmlt, rfl⟩

/-- **Theorem 14 (upper bound)**: For `b = 2 ^ k` (`k ≥ 1`), `c ≥ 2`, `d ≥ 2`,
`bussThapenFormula k c d` admits a Resolution refutation of size at most `3 * d^c * b^2 * c`
and width at most `2 * c + k - 1`. -/
theorem bussThapen_refutable {k c d : ℕ} (_hk : 1 ≤ k) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ∃ p : ResProof (bussThapenFormula k c d (by omega)),
      p.IsRefutation ∧ p.size ≤ 3 * d ^ c * (2 ^ k) ^ 2 * c ∧ p.width ≤ 2 * c + k - 1 := by
  have hd_pos : 0 < d := by omega
  have hc_pos : 1 ≤ c := by omega
  have hdc_pos : 1 ≤ d ^ c := Nat.one_le_pow c d hd_pos
  obtain ⟨ls₀, hls₀, hcov₀, hw₀, hlen₀⟩ := deriveInitEndClauses hc_pos hd_pos (2 ^ k) le_rfl
  have hdown : ∀ m ≤ d ^ c - 1, ∃ ls : List (Clause (BTVar k c d)),
      (bussThapenFormula k c d hd_pos).IsProof ls ∧
      (∀ r : Fin (2 ^ k), ∃ cl ∈ ls, CounterPrefix hd_pos (d ^ c - 1 - m) r 0 cl) ∧
      (∀ cl ∈ ls, cl.width ≤ 2 * c + k - 1) ∧
      ls.length ≤ 2 ^ k + m * (2 ^ k) ^ 2 * (2 * c + 1) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨ls₀, hls₀, fun r => ⟨endClause k c d hd_pos r, hcov₀ r, ?_⟩, hw₀,
        by simpa using hlen₀⟩
      intro l hl
      simp only [endClause, negCounter, List.mem_ofFn] at hl
      rcases hl with ⟨s, rfl⟩
      exact ⟨s, Nat.zero_le _, by simp⟩
    | succ m ihm =>
      obtain ⟨ls₁, hls₁, hcov₁, hw₁, hlen₁⟩ := ihm (Nat.le_of_lt hm)
      let α : Fin (d ^ c - 1) := ⟨d ^ c - 1 - (m + 1), by omega⟩
      have hα_succ : α.1 + 1 = d ^ c - 1 - m := by dsimp [α]; omega
      obtain ⟨ls₂, g, hls₂, hg, _, hw₂, hlen₂⟩ :=
        deriveAllNodesAtLevel hc hd_pos α hls₁ (fun r' => by
          obtain ⟨cl, hcl, hp⟩ := hcov₁ r'
          rw [← hα_succ] at hp
          exact ⟨cl, hcl, hp⟩) (2 ^ k) le_rfl
      refine ⟨ls₂, hls₂, fun r => ⟨g r, (hg r).1, (hg r).2⟩, ?_, ?_⟩
      · intro cl hcl
        rcases hw₂ cl hcl with h1 | h2
        · exact hw₁ cl h1
        · exact h2
      · calc ls₂.length ≤ ls₁.length + 2 ^ k * (2 ^ k * (2 * c + 1)) := hlen₂
          _ ≤ 2 ^ k + m * (2 ^ k) ^ 2 * (2 * c + 1) + 2 ^ k * (2 ^ k * (2 * c + 1)) :=
              Nat.add_le_add_right hlen₁ _
          _ = 2 ^ k + (m + 1) * (2 ^ k) ^ 2 * (2 * c + 1) := by ring
  obtain ⟨ls_top, hls_top, hcov_top, hw_top, hlen_top⟩ := hdown (d ^ c - 1) le_rfl
  rw [Nat.sub_self] at hcov_top
  obtain ⟨c_top, hc_top, hpref_top⟩ := hcov_top ⟨0, pow_pos (by decide) k⟩
  obtain ⟨ls_fin, c_nil, hls_fin, hc_nil, hpref_nil, hw_fin, hlen_fin⟩ :=
    finishWithStartClauses hc_pos hd_pos hls_top hc_top hpref_top c le_rfl
  have hnil_eq : c_nil = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    obtain ⟨s, hcs, _⟩ := hpref_nil l hl
    exact absurd hcs (not_le_of_gt s.2)
  subst hnil_eq
  obtain ⟨p, hp_ref, hp_size, hp_w⟩ := ResProof.ofIsProof hls_fin hc_nil
  have hfold_le : ∀ (xs : List (Clause (BTVar k c d))) (init w : ℕ),
      init ≤ w → (∀ x ∈ xs, x.width ≤ w) →
      xs.foldl (fun a c => max a c.width) init ≤ w := by
    intro xs
    induction xs with
    | nil => intro init w hi _; exact hi
    | cons x xs ih =>
      intro init w hi hx
      simp only [List.foldl_cons]
      exact ih _ w (max_le hi (hx x List.mem_cons_self)) fun y hy =>
        hx y (List.mem_cons_of_mem _ hy)
  have hfold_w : ls_fin.foldl (fun a c => max a c.width) 0 ≤ 2 * c + k - 1 := by
    refine hfold_le ls_fin 0 (2 * c + k - 1) (Nat.zero_le _) fun cl hcl => ?_
    rcases hw_fin cl hcl with h1 | h2
    · exact hw_top cl h1
    · exact h2
  have hb1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 2 * c := by
    calc 2 ^ k = 2 ^ k * 1 * 1 := by ring
      _ ≤ 2 ^ k * 2 ^ k * c := by gcongr
      _ = (2 ^ k) ^ 2 * c := by ring
  have hmul_c : 2 * c + 1 ≤ 3 * c := by omega
  have hrem_le : 2 ^ k + 2 * c ≤ 3 * (2 ^ k) ^ 2 * c := by
    have h2 : 2 * c ≤ 2 * (2 ^ k) ^ 2 * c := by
      calc 2 * c = 2 * 1 * c := by ring
        _ ≤ 2 * (2 ^ k) ^ 2 * c := by gcongr; rw [sq]; exact Nat.mul_pos hb1 hb1
    calc 2 ^ k + 2 * c ≤ (2 ^ k) ^ 2 * c + 2 * (2 ^ k) ^ 2 * c := Nat.add_le_add h1 h2
      _ = 3 * (2 ^ k) ^ 2 * c := by ring
  have hlen_bound : ls_fin.length ≤ 3 * d ^ c * (2 ^ k) ^ 2 * c := by
    calc ls_fin.length ≤ ls_top.length + 2 * c := hlen_fin
      _ ≤ 2 ^ k + (d ^ c - 1) * (2 ^ k) ^ 2 * (2 * c + 1) + 2 * c := Nat.add_le_add_right hlen_top _
      _ = (d ^ c - 1) * (2 ^ k) ^ 2 * (2 * c + 1) + (2 ^ k + 2 * c) := by ring
      _ ≤ (d ^ c - 1) * (2 ^ k) ^ 2 * (3 * c) + 3 * (2 ^ k) ^ 2 * c := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ hmul_c) hrem_le
      _ = ((d ^ c - 1) + 1) * (3 * (2 ^ k) ^ 2 * c) := by ring
      _ = d ^ c * (3 * (2 ^ k) ^ 2 * c) := by rw [Nat.sub_add_cancel hdc_pos]
      _ = 3 * d ^ c * (2 ^ k) ^ 2 * c := by ring
  refine ⟨p, hp_ref, hp_size.trans hlen_bound, ?_⟩
  rw [ResProof.width_le_iff]
  intro i
  exact (hp_w i).trans hfold_w

end UpperBound


end Papers.lipics_itcs_2026_81
