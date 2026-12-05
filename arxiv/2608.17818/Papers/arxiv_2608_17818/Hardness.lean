module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anton Herrmann, "Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of
Variables", arXiv:2608.17818 (v1), https://arxiv.org/abs/2608.17818. Original paper copyright
(c) 2026 Anton Herrmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_17818.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all PaperLib.Computability.Complexity.IndependentSet
import all PaperLib.Computability.Complexity.KarpReduction.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Polynomial-Time Computability of the IQP Reduction and Theorem 1 ($\mathrm{W}[1]$-Hardness)

Formalizes the polynomial-time and parameterized complexity proofs of "Deriving the Main Theorem"
and Theorem 1 of Anton Herrmann, *Integer Quadratic Programming is W[1]-Hard Parameterized by the
Number of Variables* (`arXiv:2608.17818v1`, `main.tex` lines
148--151, 304--325):

1. **Polynomial-time computability** (`computableInPolyTime_indepSetToIQPDecision`):
   the reduction `indepSetToIQPDecision` from `IndependentSetInstance` to `IQPDecisionInstance`
   is computable in polynomial time (`ComputableInPolyTime encodeIndependentSet encodeIQPDecision`).
2. **Many-one (Karp) and parameterized reductions**
   (`polyTimeManyOneReducible_independentSet_iqpDecision`,
   `parameterizedReduction_independentSet_iqpDecision`):
   `indepSetToIQPDecision` yields a polynomial-time many-one reduction and a parameterized
   reduction from `independentSetLanguage` (parameterized by $k$) to `iqpDecisionLanguage`
   (parameterized by the number of variables $n_{\mathrm{vars}} = 2k$).
3. **Main Theorem (Theorem 1, `\label{thm}`)** (`iqpDecisionLanguage_isW1Hard`,
   `iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet`):
   Integer Quadratic Programming is $\mathrm{W}[1]$-hard parameterized by the number of variables,
   and cannot be solved in FPT time $f(n) \cdot |\mathcal{I}|^{O(1)}$ unless Independent Set is
   fixed-parameter tractable ($\mathrm{FPT} = \mathrm{W}[1]$).
4. **Concrete non-vacuity witnesses** (`indepSetToIQPDecision_yesWitness_mem`,
   `indepSetToIQPDecision_noWitness_not_mem`): explicit yes- and no-instances verifying that
   the reduction produces genuine separable-concave IQP decision instances with $2k = 4$ variables.

## Source correspondence

- `main.tex`, Theorem 1 `\label{thm}` (lines 148--151, 304--325),
  Abstract (lines 48--57), and Section 1 (lines 109--117).
-/

@[expose] public section

namespace Papers.arxiv_2608_17818

open Computability Matrix

/-! ### Section 1: Token and Encoding Lemmas for `indepSetToIQPDecision` -/

private lemma flatMap_replicate_true :
    ∀ m : ℕ, (List.range m).flatMap (fun _ ↦ [true]) = List.replicate m true
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_replicate_true m,
      List.flatMap_singleton, List.replicate_succ', List.append_cancel_left_eq]

private lemma encodeIntToken_eq_of_sign_natAbs (z : ℤ) (s : Bool) (m : ℕ)
    (hs : decide (0 ≤ z) = s) (hm : z.natAbs = m) :
    encodeIntToken z = (s :: (List.range m).flatMap (fun _ ↦ [true])) ++ [false] := by
  rw [encodeIntToken_def, hs, hm, flatMap_replicate_true]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (u.1 * G.1 + v.1) false =
      (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

private lemma ptoken [Finite αΓ] {s : α → Bool} {m : α → ℕ}
    (hs : ComputableInPolyTime ea encodeBool s)
    (hm : ComputableInPolyTime ea unaryUnit m) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (s x :: (List.range (m x)).flatMap (fun _ ↦ [true])) ++ [false]) :=
  papp (pcons hs (hm.build_flatMap_bool (pconst (eb := (id : List Bool → List Bool)) [true])))
    (pconst (eb := (id : List Bool → List Bool)) [false])
end PolyCombinators

private noncomputable def rawASign (I : IndependentSetInstance) (r col : ℕ) : Bool :=
  let n := I.1.1
  let k := I.2
  if r < k then
    !decide (col = r)
  else if r < 2 * k then
    true
  else if r < 2 * k + k * n then
    !decide (col = k + (r - 2 * k) / n)
  else if r < 2 * k + k * n + k * k * n then
    let m₃ := r - (2 * k + k * n)
    let i := (m₃ / n) / k
    let j := (m₃ / n) % k
    !(decide (i ≠ j) && (decide (col = k + i) || decide (col = k + j)))
  else
    let m₄ := r - (2 * k + k * n + k * k * n)
    let i := ((m₄ / n) / n) / k
    let j := ((m₄ / n) / n) % k
    let u := (m₄ / n) % n
    let v := m₄ % n
    let adj := (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false
    !((decide (i ≠ j) && adj) && (decide (col = k + i) || decide (col = k + j)))

private noncomputable def rawAAbs (I : IndependentSetInstance) (r col : ℕ) : ℕ :=
  let n := I.1.1
  let k := I.2
  if r < k then
    if col = r then 1 else 0
  else if r < 2 * k then
    if col = r - k then 1 else 0
  else if r < 2 * k + k * n then
    let m₂ := r - 2 * k
    let i := m₂ / n
    let u := m₂ % n
    if col = i then 2 * (u + 1) + 1 else if col = k + i then 1 else 0
  else if r < 2 * k + k * n + k * k * n then
    let m₃ := r - (2 * k + k * n)
    let i := (m₃ / n) / k
    let j := (m₃ / n) % k
    let w := m₃ % n
    if i ≠ j then
      if decide (col = i) || decide (col = j) then 2 * (w + 1)
      else if decide (col = k + i) || decide (col = k + j) then 1
      else 0
    else 0
  else
    let m₄ := r - (2 * k + k * n + k * k * n)
    let i := ((m₄ / n) / n) / k
    let j := ((m₄ / n) / n) % k
    let u := (m₄ / n) % n
    let v := m₄ % n
    let adj := (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false
    if decide (i ≠ j) && adj then
      if col = i then 2 * (u + 1)
      else if col = j then 2 * (v + 1)
      else if decide (col = k + i) || decide (col = k + j) then 1
      else 0
    else 0

private noncomputable def rawBAbs (I : IndependentSetInstance) (r : ℕ) : ℕ :=
  let n := I.1.1
  let k := I.2
  if r < k then
    1
  else if r < 2 * k then
    n
  else if r < 2 * k + k * n then
    let u := (r - 2 * k) % n
    (u + 1) * (u + 2)
  else if r < 2 * k + k * n + k * k * n then
    let m₃ := r - (2 * k + k * n)
    let i := (m₃ / n) / k
    let j := (m₃ / n) % k
    let w := m₃ % n
    if i ≠ j then 2 * (w + 1) * (w + 1) - 1 else 0
  else
    let m₄ := r - (2 * k + k * n + k * k * n)
    let i := ((m₄ / n) / n) / k
    let j := ((m₄ / n) / n) % k
    let u := (m₄ / n) % n
    let v := m₄ % n
    let adj := (SimpleGraph.encodeFinGraph I.1).getD (u * n + v) false
    if decide (i ≠ j) && adj then (v + 1) * (v + 1) + (u + 1) * (u + 1) - 1 else 0

private lemma two_col_sign {k n : ℕ} (i : Fin k) (u : Fin n) (col : Fin (2 * k)) :
    decide (0 ≤ singleCol (xVarIdx i) (2 * vertexInt u + 1) col + singleCol (yVarIdx i) (-1) col) =
      !decide (col.1 = k + i.1) := by
  rw [singleCol_two_disjoint i (2 * vertexInt u + 1) (-1) col]
  by_cases hcx : col = xVarIdx i
  · subst hcx
    have h1 : ¬ ((xVarIdx i).1 = k + i.1) := by rw [xVarIdx_val]; omega
    have h2 : 0 ≤ 2 * vertexInt u + 1 := by have := one_le_vertexInt u; omega
    simp only [↓reduceIte, decide_eq_true h2, decide_eq_false h1]
    rfl
  · by_cases hcy : col = yVarIdx i
    · subst hcy
      have h1 : (yVarIdx i).1 = k + i.1 := rfl
      simp only [hcx, ↓reduceIte, decide_eq_true h1]
      rfl
    · have h1 : col.1 ≠ k + i.1 := fun h ↦ hcy (Fin.ext h)
      simp only [hcx, hcy, ↓reduceIte, decide_eq_false h1]
      rfl

private lemma two_col_natAbs {k n : ℕ} (i : Fin k) (u : Fin n) (col : Fin (2 * k)) :
    (singleCol (xVarIdx i) (2 * vertexInt u + 1) col + singleCol (yVarIdx i) (-1) col).natAbs =
      if col.1 = i.1 then 2 * (u.1 + 1) + 1 else if col.1 = k + i.1 then 1 else 0 := by
  rw [singleCol_two_disjoint i (2 * vertexInt u + 1) (-1) col]
  by_cases hcx : col = xVarIdx i
  · subst hcx
    have h1 : (xVarIdx i).1 = i.1 := rfl
    simp only [↓reduceIte, h1]
    rw [vertexInt_def]
    omega
  · have h1 : col.1 ≠ i.1 := fun h ↦ hcx (Fin.ext h)
    by_cases hcy : col = yVarIdx i
    · subst hcy
      have h2 : (yVarIdx i).1 = k + i.1 := rfl
      simp only [hcx, h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      rfl
    · have h2 : col.1 ≠ k + i.1 := fun h ↦ hcy (Fin.ext h)
      simp only [hcx, hcy, h1, h2, ↓reduceIte]
      rfl

private lemma four_col_sign {k n : ℕ} {i j : Fin k} (hij : i ≠ j) (u v : Fin n)
    (col : Fin (2 * k)) :
    decide (0 ≤ singleCol (xVarIdx i) (2 * vertexInt u) col + singleCol (yVarIdx i) (-1) col +
      singleCol (xVarIdx j) (2 * vertexInt v) col + singleCol (yVarIdx j) (-1) col) =
      !(decide (col.1 = k + i.1) || decide (col.1 = k + j.1)) := by
  rw [singleCol_four_disjoint hij (2 * vertexInt u) (2 * vertexInt v) col]
  by_cases h1 : col = xVarIdx i
  · subst h1
    have hpos : 0 ≤ 2 * vertexInt u := by have := one_le_vertexInt u; omega
    have hni : ¬ ((xVarIdx i).1 = k + i.1) := by rw [xVarIdx_val]; omega
    have hnj : ¬ ((xVarIdx i).1 = k + j.1) := by rw [xVarIdx_val]; omega
    simp only [↓reduceIte, decide_eq_true hpos, decide_eq_false hni, decide_eq_false hnj]
    rfl
  · by_cases h2 : col = xVarIdx j
    · subst h2
      have hpos : 0 ≤ 2 * vertexInt v := by have := one_le_vertexInt v; omega
      have hni : ¬ ((xVarIdx j).1 = k + i.1) := by rw [xVarIdx_val]; omega
      have hnj : ¬ ((xVarIdx j).1 = k + j.1) := by rw [xVarIdx_val]; omega
      simp only [h1, ↓reduceIte, decide_eq_true hpos, decide_eq_false hni, decide_eq_false hnj]
      rfl
    · by_cases h3 : col = yVarIdx i ∨ col = yVarIdx j
      · simp only [h1, h2, h3, ↓reduceIte]
        rcases h3 with h | h
        · have hval : col.1 = k + i.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.true_or]
          rfl
        · have hval : col.1 = k + j.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.or_true]
          rfl
      · have h3' := not_or.mp h3
        have hni : col.1 ≠ k + i.1 := fun h ↦ h3'.1 (Fin.ext h)
        have hnj : col.1 ≠ k + j.1 := fun h ↦ h3'.2 (Fin.ext h)
        simp only [h1, h2, h3, ↓reduceIte, decide_eq_false hni, decide_eq_false hnj]
        rfl

private lemma four_col_natAbs {k n : ℕ} {i j : Fin k} (hij : i ≠ j) (u v : Fin n)
    (col : Fin (2 * k)) :
    (singleCol (xVarIdx i) (2 * vertexInt u) col + singleCol (yVarIdx i) (-1) col +
      singleCol (xVarIdx j) (2 * vertexInt v) col + singleCol (yVarIdx j) (-1) col).natAbs =
      if col.1 = i.1 then 2 * (u.1 + 1)
      else if col.1 = j.1 then 2 * (v.1 + 1)
      else if decide (col.1 = k + i.1) || decide (col.1 = k + j.1) then 1
      else 0 := by
  rw [singleCol_four_disjoint hij (2 * vertexInt u) (2 * vertexInt v) col]
  by_cases h1 : col = xVarIdx i
  · subst h1
    have h1_val : (xVarIdx i).1 = i.1 := rfl
    simp only [↓reduceIte, h1_val]
    rw [vertexInt_def]
    omega
  · have h1_val : col.1 ≠ i.1 := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : col = xVarIdx j
    · subst h2
      have h2_val : (xVarIdx j).1 = j.1 := rfl
      simp only [h1, h1_val, ↓reduceIte]
      simp only [h2_val, ↓reduceIte]
      rw [vertexInt_def]
      omega
    · have h2_val : col.1 ≠ j.1 := fun h ↦ h2 (Fin.ext h)
      by_cases h3 : col = yVarIdx i ∨ col = yVarIdx j
      · simp only [h1, h2, h3, h1_val, h2_val, ↓reduceIte]
        rcases h3 with h | h
        · have hval : col.1 = k + i.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.true_or, ↓reduceIte]
          rfl
        · have hval : col.1 = k + j.1 := congrArg Fin.val h
          simp only [decide_eq_true hval, Bool.or_true, ↓reduceIte]
          rfl
      · have h3' := not_or.mp h3
        have hni : col.1 ≠ k + i.1 := fun h ↦ h3'.1 (Fin.ext h)
        have hnj : col.1 ≠ k + j.1 := fun h ↦ h3'.2 (Fin.ext h)
        simp only [h1, h2, h3, h1_val, h2_val, ↓reduceIte, decide_eq_false hni,
          decide_eq_false hnj, Bool.or_self, Bool.false_eq_true]
        rfl

private lemma encodeIntToken_A_eq (I : IndependentSetInstance)
    (r : Fin (indepSetIQPNumConstraints I.1.1 I.2)) (col : Fin (2 * I.2)) :
    encodeIntToken ((indepSetToIQPDecision I).A r col) =
      (rawASign I r.1 col.1 ::
        (List.range (rawAAbs I r.1 col.1)).flatMap (fun _ ↦ [true])) ++ [false] := by
  apply encodeIntToken_eq_of_sign_natAbs
  · change decide (0 ≤ indepSetIQPMatrixA I.1.2 I.2 r col) = rawASign I r.1 col.1
    rw [indepSetIQPMatrixA_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp only [rawASign, h1, ↓reduceIte]
      rw [singleCol_def]
      by_cases hc : col.1 = r.1
      · have hfin : col = xVarIdx ⟨r.1, h1⟩ := Fin.ext hc
        simp [hfin]
      · have hfin : col ≠ xVarIdx ⟨r.1, h1⟩ := fun h ↦ hc (congrArg Fin.val h)
        simp [hfin, hc]
    · simp only [rawASign, h1, h2, ↓reduceIte]
      rw [singleCol_def]
      split_ifs <;> rfl
    · simp only [rawASign, h1, h2, h3, ↓reduceIte]
      let m₂ := r.1 - 2 * I.2
      have hm₂ : m₂ < I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let i : Fin I.2 := ⟨m₂ / I.1.1, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
      let u : Fin I.1.1 := ⟨m₂ % I.1.1, Nat.mod_lt _ hn⟩
      exact two_col_sign i u col
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin I.2 :=
        ⟨(m₃ / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin I.2 := ⟨(m₃ / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let w : Fin I.1.1 := ⟨m₃ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 := fun h ↦ h4_ne (Fin.ext h)
      rw [four_col_sign h4_ne w w col, decide_eq_true hij_val, Bool.true_and]
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      have hij_eq : ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) / I.2 =
          ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) % I.2 :=
        congrArg Fin.val (not_ne_iff.mp h4_ne)
      simp [hij_eq]
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : ((m₄ / I.1.1) / I.1.1) / I.2 ≠ ((m₄ / I.1.1) / I.1.1) % I.2 :=
        fun h ↦ h5_adj.1 (Fin.ext h)
      have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true h5_adj.2
      rw [four_col_sign h5_adj.1 u v col, decide_eq_true hij_val]
      change _ = !((true && (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) && _)
      rw [hadj_bit]
      rfl
    · simp only [rawASign, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hfalse : (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = false := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hij : i ≠ j
        · right; exact fun hadj ↦ h5_adj ⟨hij, hadj⟩
        · left; exact fun hne ↦ hij (fun h ↦ hne (congrArg Fin.val h))
      change true = !((decide (i.1 ≠ j.1) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) && _)
      rw [hfalse]
      rfl
  · change (indepSetIQPMatrixA I.1.2 I.2 r col).natAbs = rawAAbs I r.1 col.1
    rw [indepSetIQPMatrixA_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp only [rawAAbs, h1, ↓reduceIte]
      rw [singleCol_def]
      by_cases hc : col.1 = r.1
      · have hfin : col = xVarIdx ⟨r.1, h1⟩ := Fin.ext hc
        simp [hfin]
      · have hfin : col ≠ xVarIdx ⟨r.1, h1⟩ := fun h ↦ hc (congrArg Fin.val h)
        simp [hfin, hc]
    · simp only [rawAAbs, h1, h2, ↓reduceIte]
      rw [singleCol_def]
      by_cases hc : col.1 = r.1 - I.2
      · have hfin : col = xVarIdx ⟨r.1 - I.2, by omega⟩ := Fin.ext hc
        simp [hfin]
      · have hfin : col ≠ xVarIdx ⟨r.1 - I.2, by omega⟩ := fun h ↦ hc (congrArg Fin.val h)
        simp [hfin, hc]
    · simp only [rawAAbs, h1, h2, h3, ↓reduceIte]
      let m₂ := r.1 - 2 * I.2
      have hm₂ : m₂ < I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let i : Fin I.2 := ⟨m₂ / I.1.1, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₂)⟩
      let u : Fin I.1.1 := ⟨m₂ % I.1.1, Nat.mod_lt _ hn⟩
      exact two_col_natAbs i u col
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin I.2 :=
        ⟨(m₃ / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin I.2 := ⟨(m₃ / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let w : Fin I.1.1 := ⟨m₃ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 := fun h ↦ h4_ne (Fin.ext h)
      rw [four_col_natAbs h4_ne w w col]
      change (if col.1 = i.1 then 2 * (w.1 + 1) else if col.1 = j.1 then 2 * (w.1 + 1) else _) =
        if (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 then
          if (decide (col.1 = i.1) || decide (col.1 = j.1)) = true then 2 * (w.1 + 1) else _
        else 0
      simp only [hij_val, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hc1 : col.1 = i.1
      · simp only [hc1, decide_true, Bool.true_or, ↓reduceIte]
      · by_cases hc2 : col.1 = j.1
        · simp only [hc1, ↓reduceIte]
          simp only [hc2, decide_true, Bool.or_true, ↓reduceIte]
        · simp only [hc1, hc2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      have hij_eq : ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) / I.2 =
          ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) % I.2 :=
        congrArg Fin.val (not_ne_iff.mp h4_ne)
      simp [hij_eq]
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : ((m₄ / I.1.1) / I.1.1) / I.2 ≠ ((m₄ / I.1.1) / I.1.1) % I.2 :=
        fun h ↦ h5_adj.1 (Fin.ext h)
      have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true h5_adj.2
      rw [four_col_natAbs h5_adj.1 u v col]
      change _ = if (decide ((((m₄ / I.1.1) / I.1.1) / I.2) ≠ (((m₄ / I.1.1) / I.1.1) % I.2)) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then _ else 0
      rw [decide_eq_true hij_val, hadj_bit]
      rfl
    · simp only [rawAAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hfalse : (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = false := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hij : i ≠ j
        · right; exact fun hadj ↦ h5_adj ⟨hij, hadj⟩
        · left; exact fun hne ↦ hij (fun h ↦ hne (congrArg Fin.val h))
      change 0 = if (decide (i.1 ≠ j.1) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then _ else 0
      rw [hfalse]
      rfl

private lemma encodeIntToken_b_eq (I : IndependentSetInstance)
    (r : Fin (indepSetIQPNumConstraints I.1.1 I.2)) :
    encodeIntToken ((indepSetToIQPDecision I).b r) =
      ((!decide (r.1 < I.2)) ::
        (List.range (rawBAbs I r.1)).flatMap (fun _ ↦ [true])) ++ [false] := by
  apply encodeIntToken_eq_of_sign_natAbs
  · change decide (0 ≤ indepSetIQPVecB I.1.2 I.2 r) = !decide (r.1 < I.2)
    rw [indepSetIQPVecB_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp [h1]
    · simp [h1]
    · let m₂ := r.1 - 2 * I.2
      have hm₂ : m₂ < I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₂
      let u : Fin I.1.1 := ⟨m₂ % I.1.1, Nat.mod_lt _ hn⟩
      have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
      have hpos : 0 ≤ vertexInt u * (vertexInt u + 1) := by nlinarith
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
    · let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      let w : Fin I.1.1 := ⟨m₃ % I.1.1, Nat.mod_lt _ hn⟩
      have hw1 : 1 ≤ vertexInt w := one_le_vertexInt w
      have hpos : 0 ≤ 2 * (vertexInt w) ^ 2 - 1 := by nlinarith
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
    · simp [h1]
    · let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hu1 : 1 ≤ vertexInt u := one_le_vertexInt u
      have hv1 : 1 ≤ vertexInt v := one_le_vertexInt v
      have hpos : 0 ≤ (vertexInt v) ^ 2 + (vertexInt u) ^ 2 - 1 := by nlinarith
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq]
      exact hpos
    · simp [h1]
  · change (indepSetIQPVecB I.1.2 I.2 r).natAbs = rawBAbs I r.1
    rw [indepSetIQPVecB_def]
    dsimp only
    split_ifs with h1 h2 h3 h4 h4_ne h5_adj
    · simp [rawBAbs, h1]
    · simp only [rawBAbs, h1, h2, ↓reduceIte]
      exact Int.natAbs_natCast I.1.1
    · simp only [rawBAbs, h1, h2, h3, ↓reduceIte]
      let u_nat := (r.1 - 2 * I.2) % I.1.1
      change (((u_nat : ℤ) + 1) * ((u_nat : ℤ) + 1 + 1)).natAbs = (u_nat + 1) * (u_nat + 2)
      have hcast : ((u_nat : ℤ) + 1) * ((u_nat : ℤ) + 1 + 1) =
          (((u_nat + 1) * (u_nat + 2) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcast, Int.natAbs_natCast]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₃ := r.1 - (2 * I.2 + I.2 * I.1.1)
      have hm₃ : m₃ < I.2 * I.2 * I.1.1 := by omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃
      have hm₃_div : m₃ / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₃_div
      let i : Fin I.2 :=
        ⟨(m₃ / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₃_div)⟩
      let j : Fin I.2 := ⟨(m₃ / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      have hij_val : (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 := fun h ↦ h4_ne (Fin.ext h)
      change (2 * (((m₃ % I.1.1 : ℕ) : ℤ) + 1) ^ 2 - 1).natAbs =
        if (m₃ / I.1.1) / I.2 ≠ (m₃ / I.1.1) % I.2 then
          2 * (m₃ % I.1.1 + 1) * (m₃ % I.1.1 + 1) - 1
        else 0
      simp only [hij_val, ne_eq, not_false_eq_true, ↓reduceIte]
      have hsq : 2 * (((m₃ % I.1.1 : ℕ) : ℤ) + 1) ^ 2 - 1 =
          ((2 * (m₃ % I.1.1 + 1) * (m₃ % I.1.1 + 1) - 1 : ℕ) : ℤ) := by
        have h1_le : 1 ≤ m₃ % I.1.1 + 1 := Nat.le_add_left 1 _
        have hge : 1 ≤ 2 * (m₃ % I.1.1 + 1) * (m₃ % I.1.1 + 1) := by nlinarith
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hsq, Int.natAbs_natCast]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      have hij_eq : ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) / I.2 =
          ((r.1 - (2 * I.2 + I.2 * I.1.1)) / I.1.1) % I.2 :=
        congrArg Fin.val (not_ne_iff.mp h4_ne)
      simp [hij_eq]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hij_val : i.1 ≠ j.1 := fun h ↦ h5_adj.1 (Fin.ext h)
      have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true h5_adj.2
      change (((v.1 : ℤ) + 1) ^ 2 + ((u.1 : ℤ) + 1) ^ 2 - 1).natAbs =
        if (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then
          (v.1 + 1) * (v.1 + 1) + (u.1 + 1) * (u.1 + 1) - 1
        else 0
      rw [hadj_bit]
      simp only [hij_val, ne_eq, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
      have hsq : ((v.1 : ℤ) + 1) ^ 2 + ((u.1 : ℤ) + 1) ^ 2 - 1 =
          (((v.1 + 1) * (v.1 + 1) + (u.1 + 1) * (u.1 + 1) - 1 : ℕ) : ℤ) := by
        have h1_le : 1 ≤ v.1 + 1 := Nat.le_add_left 1 _
        have hge : 1 ≤ (v.1 + 1) * (v.1 + 1) + (u.1 + 1) * (u.1 + 1) := by nlinarith
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hsq, Int.natAbs_natCast]
    · simp only [rawBAbs, h1, h2, h3, h4, ↓reduceIte]
      let m₄ := r.1 - (2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1)
      have hm₄ : m₄ < I.2 * I.2 * I.1.1 * I.1.1 := by
        have hr : r.1 < 2 * I.2 + I.2 * I.1.1 + I.2 * I.2 * I.1.1 + I.2 * I.2 * I.1.1 * I.1.1 :=
          r.2
        omega
      have hn : 0 < I.1.1 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄
      have hm₄_1 : m₄ / I.1.1 < I.2 * I.2 * I.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄)
      have hm₄_2 : (m₄ / I.1.1) / I.1.1 < I.2 * I.2 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_1)
      have hk : 0 < I.2 := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hm₄_2
      let i : Fin I.2 :=
        ⟨((m₄ / I.1.1) / I.1.1) / I.2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm₄_2)⟩
      let j : Fin I.2 := ⟨((m₄ / I.1.1) / I.1.1) % I.2, Nat.mod_lt _ hk⟩
      let u : Fin I.1.1 := ⟨(m₄ / I.1.1) % I.1.1, Nat.mod_lt _ hn⟩
      let v : Fin I.1.1 := ⟨m₄ % I.1.1, Nat.mod_lt _ hn⟩
      have hfalse : (decide (i.1 ≠ j.1) &&
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = false := by
        rw [encodeFinGraph_getD_entry I.1 u v]
        let _ := Classical.decRel I.1.2.Adj
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hij : i ≠ j
        · right; exact fun hadj ↦ h5_adj ⟨hij, hadj⟩
        · left; exact fun hne ↦ hij (fun h ↦ hne (congrArg Fin.val h))
      change 0 = if (decide (i.1 ≠ j.1) &&
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false) = true then _ else 0
      rw [hfalse]
      rfl

/-! ### Section 2: Polynomial-Time Reduction and Theorem 1 ($\mathrm{W}[1]$-Hardness) -/

/-- The reduction `indepSetToIQPDecision` is computable in polynomial time from
`encodeIndependentSet` to `encodeIQPDecision` (`main.tex` lines 145, 307--308). -/
theorem computableInPolyTime_indepSetToIQPDecision :
    ComputableInPolyTime encodeIndependentSet encodeIQPDecision indepSetToIQPDecision := by
  let eid := (id : List Bool → List Bool)
  let enc0 := encodeIndependentSet
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun I : IndependentSetInstance ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hk0 : ComputableInPolyTime enc0 unaryUnit (fun I : IndependentSetInstance ↦ I.2) :=
    computableInPolyTime_target_independentSet
  have hbits0 : ComputableInPolyTime enc0 eid
      (fun I : IndependentSetInstance ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp
      ((computableInPolyTime_id eid).reencode fun _ ↦ rfl)
  have hnumVars0 : ComputableInPolyTime enc0 unaryUnit
      (fun I : IndependentSetInstance ↦ 2 * I.2) :=
    pmul (pconst 2) hk0
  have hnumCons0 : ComputableInPolyTime enc0 unaryUnit
      (fun I : IndependentSetInstance ↦ indepSetIQPNumConstraints I.1.1 I.2) :=
    padd (padd (padd (pmul (pconst 2) hk0) (pmul hk0 hn0)) (pmul (pmul hk0 hk0) hn0))
      (pmul (pmul (pmul hk0 hk0) hn0) hn0)
  have htokVars := ptoken (pconst (ea := enc0) true) hnumVars0
  have htokCons := ptoken (pconst (ea := enc0) true) hnumCons0
  have htokD := ptoken (pconst (ea := enc0) true) (pconst 0)
  -- Q matrix tokens on enc2 = (I, i), j
  have hk2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hk0
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hQcond := (peq hi2 hj2).and (plt hi2 hk2)
  have hQtok := ptoken hQcond.not
    (ComputableInPolyTime.ite hQcond (pconst (eb := unaryUnit) 1) (pconst 0))
  have hQrow := (pfst.comp hnumVars0).build_flatMap_bool hQtok
  have hQall := hnumVars0.build_flatMap_bool hQrow
  -- c vector tokens on enc1 = (I, i)
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.1.2) :=
    pfst.comp hk0
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.2) :=
    psnd
  have hctok := ptoken (pconst (ea := enc1) true)
    (ComputableInPolyTime.ite (plt hi1 hk1) (pconst (eb := unaryUnit) 0) (pconst 1))
  have hcall := hnumVars0.build_flatMap_bool hctok
  -- A matrix tokens on enc2 = (I, r), col
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn0
  have hbits2 : ComputableInPolyTime enc2 eid
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp hbits0
  let hr2 := hi2
  let hcol2 := hj2
  let h2k2 := pmul (pconst 2) hk2
  let hkn2 := pmul hk2 hn2
  let hk2n2 := pmul (pmul hk2 hk2) hn2
  let hbd2_2 := padd h2k2 hkn2
  let hbd3_2 := padd hbd2_2 hk2n2
  let hm2 := psub hr2 h2k2
  let hi_b3 := pdiv hm2 hn2
  let hu_b3 := pmod hm2 hn2
  let hm3 := psub hr2 hbd2_2
  let hi_b4 := pdiv (pdiv hm3 hn2) hk2
  let hj_b4 := pmod (pdiv hm3 hn2) hk2
  let hw_b4 := pmod hm3 hn2
  let hm4 := psub hr2 hbd3_2
  let hi_b5 := pdiv (pdiv (pdiv hm4 hn2) hn2) hk2
  let hj_b5 := pmod (pdiv (pdiv hm4 hn2) hn2) hk2
  let hu_b5 := pmod (pdiv hm4 hn2) hn2
  let hv_b5 := pmod hm4 hn2
  let hadj_b5 := pgetD hbits2 (padd (pmul hu_b5 hn2) hv_b5)
  have hAsign : ComputableInPolyTime enc2 encodeBool
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ rawASign q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (plt hr2 hk2) (peq hcol2 hr2).not
      (ComputableInPolyTime.ite (plt hr2 h2k2) (pconst true)
        (ComputableInPolyTime.ite (plt hr2 hbd2_2) (peq hcol2 (padd hk2 hi_b3)).not
          (ComputableInPolyTime.ite (plt hr2 hbd3_2)
            (((peq hi_b4 hj_b4).not).and
              ((peq hcol2 (padd hk2 hi_b4)).or (peq hcol2 (padd hk2 hj_b4)))).not
            ((((peq hi_b5 hj_b5).not).and hadj_b5).and
              ((peq hcol2 (padd hk2 hi_b5)).or (peq hcol2 (padd hk2 hj_b5)))).not)))).of_eq
      fun q ↦ by
        dsimp only [rawASign]
        by_cases h1 : q.1.2 < q.1.1.2
        · simp [h1]
        · by_cases h2 : q.1.2 < 2 * q.1.1.2
          · simp [h1, h2]
          · by_cases h3 : q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1
            · simp [h1, h2, h3]
            · by_cases h4 :
                q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1 + q.1.1.2 * q.1.1.2 * q.1.1.1.1 <;>
                simp [h1, h2, h3, h4]
  have hAabs : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ rawAAbs q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (plt hr2 hk2)
      (ComputableInPolyTime.ite (peq hcol2 hr2) (pconst (eb := unaryUnit) 1) (pconst 0))
      (ComputableInPolyTime.ite (plt hr2 h2k2)
        (ComputableInPolyTime.ite (peq hcol2 (psub hr2 hk2)) (pconst 1) (pconst 0))
        (ComputableInPolyTime.ite (plt hr2 hbd2_2)
          (ComputableInPolyTime.ite (peq hcol2 hi_b3)
            (padd (pmul (pconst 2) (padd hu_b3 (pconst 1))) (pconst 1))
            (ComputableInPolyTime.ite (peq hcol2 (padd hk2 hi_b3)) (pconst 1) (pconst 0)))
          (ComputableInPolyTime.ite (plt hr2 hbd3_2)
            (ComputableInPolyTime.ite (peq hi_b4 hj_b4).not
              (ComputableInPolyTime.ite ((peq hcol2 hi_b4).or (peq hcol2 hj_b4))
                (pmul (pconst 2) (padd hw_b4 (pconst 1)))
                (ComputableInPolyTime.ite
                  ((peq hcol2 (padd hk2 hi_b4)).or (peq hcol2 (padd hk2 hj_b4)))
                  (pconst 1) (pconst 0)))
              (pconst 0))
            (ComputableInPolyTime.ite (((peq hi_b5 hj_b5).not).and hadj_b5)
              (ComputableInPolyTime.ite (peq hcol2 hi_b5)
                (pmul (pconst 2) (padd hu_b5 (pconst 1)))
                (ComputableInPolyTime.ite (peq hcol2 hj_b5)
                  (pmul (pconst 2) (padd hv_b5 (pconst 1)))
                  (ComputableInPolyTime.ite
                    ((peq hcol2 (padd hk2 hi_b5)).or (peq hcol2 (padd hk2 hj_b5)))
                    (pconst 1) (pconst 0))))
              (pconst 0)))))).of_eq fun q ↦ by
      dsimp only [rawAAbs]
      by_cases h1 : q.1.2 < q.1.1.2
      · simp [h1]
      · by_cases h2 : q.1.2 < 2 * q.1.1.2
        · simp [h1, h2]
        · by_cases h3 : q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1
          · simp [h1, h2, h3]
          · by_cases h4 :
              q.1.2 < 2 * q.1.1.2 + q.1.1.2 * q.1.1.1.1 + q.1.1.2 * q.1.1.2 * q.1.1.1.1 <;>
              simp [h1, h2, h3, h4]
  have hAtok := ptoken hAsign hAabs
  have hArow := (pfst.comp hnumVars0).build_flatMap_bool hAtok
  have hAall := hnumCons0.build_flatMap_bool hArow
  -- b vector tokens on enc1 = (I, r)
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.1.1.1) :=
    pfst.comp hn0
  have hbits1 : ComputableInPolyTime enc1 eid
      (fun p : IndependentSetInstance × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    pfst.comp hbits0
  let hr1 := hi1
  let h2k1 := pmul (pconst 2) hk1
  let hkn1 := pmul hk1 hn1
  let hk2n1 := pmul (pmul hk1 hk1) hn1
  let hbd2_1 := padd h2k1 hkn1
  let hbd3_1 := padd hbd2_1 hk2n1
  let hu_b3_1 := pmod (psub hr1 h2k1) hn1
  let hm3_1 := psub hr1 hbd2_1
  let hi_b4_1 := pdiv (pdiv hm3_1 hn1) hk1
  let hj_b4_1 := pmod (pdiv hm3_1 hn1) hk1
  let hw_b4_1 := pmod hm3_1 hn1
  let hm4_1 := psub hr1 hbd3_1
  let hi_b5_1 := pdiv (pdiv (pdiv hm4_1 hn1) hn1) hk1
  let hj_b5_1 := pmod (pdiv (pdiv hm4_1 hn1) hn1) hk1
  let hu_b5_1 := pmod (pdiv hm4_1 hn1) hn1
  let hv_b5_1 := pmod hm4_1 hn1
  let hadj_b5_1 := pgetD hbits1 (padd (pmul hu_b5_1 hn1) hv_b5_1)
  have hBsign : ComputableInPolyTime enc1 encodeBool
      (fun p : IndependentSetInstance × ℕ ↦ !decide (p.2 < p.1.2)) :=
    (plt hr1 hk1).not
  have hBabs : ComputableInPolyTime enc1 unaryUnit
      (fun p : IndependentSetInstance × ℕ ↦ rawBAbs p.1 p.2) :=
    (ComputableInPolyTime.ite (plt hr1 hk1) (pconst (eb := unaryUnit) 1)
      (ComputableInPolyTime.ite (plt hr1 h2k1) hn1
        (ComputableInPolyTime.ite (plt hr1 hbd2_1)
          (pmul (padd hu_b3_1 (pconst 1)) (padd hu_b3_1 (pconst 2)))
          (ComputableInPolyTime.ite (plt hr1 hbd3_1)
            (ComputableInPolyTime.ite (peq hi_b4_1 hj_b4_1).not
              (psub (pmul (pmul (pconst 2) (padd hw_b4_1 (pconst 1))) (padd hw_b4_1 (pconst 1)))
                (pconst 1))
              (pconst 0))
            (ComputableInPolyTime.ite (((peq hi_b5_1 hj_b5_1).not).and hadj_b5_1)
              (psub
                (padd (pmul (padd hv_b5_1 (pconst 1)) (padd hv_b5_1 (pconst 1)))
                  (pmul (padd hu_b5_1 (pconst 1)) (padd hu_b5_1 (pconst 1))))
                (pconst 1))
              (pconst 0)))))).of_eq fun p ↦ by
      dsimp only [rawBAbs]
      by_cases h1 : p.2 < p.1.2
      · simp [h1]
      · by_cases h2 : p.2 < 2 * p.1.2
        · simp [h1, h2]
        · by_cases h3 : p.2 < 2 * p.1.2 + p.1.2 * p.1.1.1
          · simp [h1, h2, h3]
          · by_cases h4 : p.2 < 2 * p.1.2 + p.1.2 * p.1.1.1 + p.1.2 * p.1.2 * p.1.1.1 <;>
              simp [h1, h2, h3, h4]
  have hBtok := ptoken hBsign hBabs
  have hBall := hnumCons0.build_flatMap_bool hBtok
  have hall := papp (papp (papp (papp (papp (papp htokVars htokCons) htokD) hQall) hcall) hAall)
    hBall
  refine hall.of_encode_eq fun I ↦ ?_
  rw [encodeIQPDecision_def]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          congr 1
          · exact encodeIntToken_eq_of_sign_natAbs ((2 * I.2 : ℕ) : ℤ) true (2 * I.2)
              (decide_eq_true (Nat.cast_nonneg (2 * I.2))) (Int.natAbs_natCast _)
          · exact encodeIntToken_eq_of_sign_natAbs
              ((indepSetIQPNumConstraints I.1.1 I.2 : ℕ) : ℤ) true
              (indepSetIQPNumConstraints I.1.1 I.2)
              (decide_eq_true (Nat.cast_nonneg (indepSetIQPNumConstraints I.1.1 I.2)))
              (Int.natAbs_natCast _)
        · refine flatMap_finRange_eq_range (2 * I.2) _ _ fun i ↦ ?_
          refine flatMap_finRange_eq_range (2 * I.2) _ _ fun j ↦ ?_
          apply encodeIntToken_eq_of_sign_natAbs
          · change decide (0 ≤ (indepSetToIQP I.1.2 I.2).Q i j) = _
            rw [indepSetToIQP_Q]
            dsimp [Matrix.diagonal]
            by_cases hij : i = j
            · subst hij
              by_cases hlt : i.1 < I.2 <;> simp [hlt]
            · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
              simp [hij, hne]
          · change ((indepSetToIQP I.1.2 I.2).Q i j).natAbs = _
            rw [indepSetToIQP_Q]
            dsimp [Matrix.diagonal]
            by_cases hij : i = j
            · subst hij
              by_cases hlt : i.1 < I.2 <;> simp [hlt]
            · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
              simp [hij, hne]
      · refine flatMap_finRange_eq_range (2 * I.2) _ _ fun i ↦ ?_
        apply encodeIntToken_eq_of_sign_natAbs
        · change decide (0 ≤ (indepSetToIQP I.1.2 I.2).c i) = true
          rw [indepSetToIQP_c]
          dsimp only
          split_ifs <;> rfl
        · change ((indepSetToIQP I.1.2 I.2).c i).natAbs = _
          rw [indepSetToIQP_c]
          dsimp only
          by_cases hlt : i.1 < I.2 <;> simp [hlt]
    · refine flatMap_finRange_eq_range (indepSetIQPNumConstraints I.1.1 I.2) _ _ fun r ↦ ?_
      refine flatMap_finRange_eq_range (2 * I.2) _ _ fun col ↦ ?_
      exact encodeIntToken_A_eq I r col
  · refine flatMap_finRange_eq_range (indepSetIQPNumConstraints I.1.1 I.2) _ _ fun r ↦ ?_
    exact encodeIntToken_b_eq I r

/-- Polynomial-time many-one (Karp) reduction from `independentSetLanguage` to
`iqpDecisionLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_iqpDecision :
    PolyTimeManyOneReducible encodeIndependentSet encodeIQPDecision
      independentSetLanguage iqpDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨indepSetToIQPDecision, computableInPolyTime_indepSetToIQPDecision,
      indepSetToIQPDecision_mem_iff⟩

/-- Parameterized reduction from `independentSetLanguage` (parameterized by target independent set
size $k$) to `iqpDecisionLanguage` (parameterized by the number of variables $n_{\mathrm{vars}}$,
with $n_{\mathrm{vars}} = 2k$) (`main.tex` Section 2, lines 138--151, 304--325). -/
theorem parameterizedReduction_independentSet_iqpDecision :
    ParameterizedReduction
      encodeIndependentSet independentSetParam
      encodeIQPDecision IQPDecisionInstance.numVarsParam
      independentSetLanguage iqpDecisionLanguage :=
  ParameterizedReduction.of_polyTime
    indepSetToIQPDecision
    indepSetToIQPDecision_mem_iff
    (g := fun k ↦ 2 * k)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
    (fun _ ↦ le_rfl)
    computableInPolyTime_indepSetToIQPDecision

/-- **Theorem 1** (`\label{thm}`, `main.tex` lines 148--151, 304--325):
Integer Quadratic Programming (`iqpDecisionLanguage`) is $\mathrm{W}[1]$-hard parameterized by the
number of variables (`IQPDecisionInstance.numVarsParam`). -/
theorem iqpDecisionLanguage_isW1Hard :
    IsW1Hard encodeIQPDecision IQPDecisionInstance.numVarsParam iqpDecisionLanguage :=
  independentSetLanguage_isW1Hard.of_parameterizedReduction
    parameterizedReduction_independentSet_iqpDecision

/-- Under the standard parameterized complexity assumption $\mathrm{FPT} \ne \mathrm{W}[1]$
(formalized as `¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage`),
Integer Quadratic Programming cannot be solved in FPT time $f(n) \cdot |\mathcal{I}|^{O(1)}$
parameterized by the number of variables $n$ (`main.tex` Abstract line 54 and Section 1
lines 110--111). -/
theorem iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet
    (hHyp : ¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage) :
    ¬ IsFPT encodeIQPDecision IQPDecisionInstance.numVarsParam iqpDecisionLanguage :=
  iqpDecisionLanguage_isW1Hard.not_isFPT hHyp

/-! ### Section 3: Concrete Non-Vacuity Witnesses -/

/-- Concrete yes-instance witness for `indepSetToIQPDecision`: the 3-vertex graph with single edge
`{0, 1}` and target $k = 2$ (`yesWitnessIndependentSet`) maps to a yes-instance of Integer
Quadratic Programming with $2k = 4$ variables and separable concave objective. -/
theorem indepSetToIQPDecision_yesWitness_mem :
    indepSetToIQPDecision yesWitnessIndependentSet ∈ iqpDecisionLanguage ∧
      (indepSetToIQPDecision yesWitnessIndependentSet).numVars = 4 ∧
      (indepSetToIQPDecision yesWitnessIndependentSet).toIQPInstance.IsSeparableConcave :=
  ⟨(indepSetToIQPDecision_mem_iff yesWitnessIndependentSet).mp yesWitnessIndependentSet_mem,
   rfl,
   indepSetToIQP_isSeparableConcave _ _⟩

/-- Concrete no-instance witness for `indepSetToIQPDecision`: the complete graph $K_2$ with target
$k = 2$ (`noWitnessIndependentSet`) maps to a no-instance of Integer Quadratic Programming with
$2k = 4$ variables. -/
theorem indepSetToIQPDecision_noWitness_not_mem :
    indepSetToIQPDecision noWitnessIndependentSet ∉ iqpDecisionLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem
      ((indepSetToIQPDecision_mem_iff noWitnessIndependentSet).mpr h)

end Papers.arxiv_2608_17818
