module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11641.MaximalDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Certified Numerical Enclosures for the Maximal Radial Domain and Height

This module proves the certified numerical enclosures from Theorem 2.2 (`\label{t2}`) of
Rafael López, *"The Newton's problem assuming non-constant density of the fluid"*
(`arXiv:2605.11641`), under standard Lean axioms:
* `1.230 < maximalRadius < 1.231`
* `0.228 < maximalTerminalHeight < 0.229`

Following the inverse radial profile approach `R(v) = (u')⁻¹(v)`, we construct explicit
degree-8 rational polynomials `g_sub(t)` and `g_sup(t)` (`t = 3 v² ∈ [0, 1]`, denominator
`4096`) whose scaled differential residual polynomials have strictly negative (resp. strictly
positive) Bernstein expansions on `[0, 1]`, verified by exact integer arithmetic (`decide`).
An `sInf`-based crossing barrier forces `u'(r) g_sub(3 u'(r)²) < r < u'(r) g_sup(3 u'(r)²)` on
`(0, maximalRadius)`, yielding the radius enclosure as `r → maximalRadius⁻`. Integrating
`u(r) = r u'(r) - ∫₀^r s u''(s) ds` against `g_sub` and `g_sup` then pins down
`maximalTerminalHeight`.

## Main declarations

* `Papers.«arxiv-2605.11641».maximalRadius_gt`,
  `Papers.«arxiv-2605.11641».maximalRadius_lt`,
  `Papers.«arxiv-2605.11641».maximalRadius_mem_Ioo`:
  certified enclosure `1.230 < maximalRadius < 1.231`.
* `Papers.«arxiv-2605.11641».maximalTerminalHeight_gt`,
  `Papers.«arxiv-2605.11641».maximalTerminalHeight_lt`,
  `Papers.«arxiv-2605.11641».maximalTerminalHeight_mem_Ioo`:
  certified enclosure `0.228 < maximalTerminalHeight < 0.229`.

## Source correspondence

* `\label{t2}` (numerical bounds): `maximalRadius_gt`, `maximalRadius_lt`,
  `maximalTerminalHeight_gt`, `maximalTerminalHeight_lt`.
-/

public section

open scoped ContDiff Topology
open Filter Set

namespace Papers.arxiv_2605_11641

/-! ### Exact Integer Polynomial Arithmetic and Positive Bernstein Expansions -/

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

private def polyNeg (a : List ℤ) : List ℤ :=
  a.map (-·)

private def polySub (a b : List ℤ) : List ℤ :=
  polyAdd a (polyNeg b)

private def polyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map (c * ·)

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, b => polyAdd (polyScale x b) (0 :: polyMul xs b)

private def polyDerivAux (n : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (n : ℤ) * c :: polyDerivAux (n + 1) cs

private def polyDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

private def bernElevate (b : List ℤ) : List ℤ :=
  polyAdd (0 :: b) (b ++ [0])

private def pascalRow : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => bernElevate (pascalRow n)

private def bernsteinScaled : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: c' :: cs =>
    polyAdd (polyScale c (pascalRow (c' :: cs).length)) (0 :: bernsteinScaled (c' :: cs))

private def resIntPoly (p : List ℤ) : List ℤ :=
  polySub
    (polyMul (polyMul [3, 1] (polySub (polyMul [1, 1] p) [2 * 4096]))
      (polyAdd p (polyScale 2 (0 :: polyDeriv p))))
    (polyMul (polyScale (6 * 4096) [1, -1]) p)

private def subCoeffs : List ℤ :=
  [16381, -13653, 11066, -9500, 8156, -6314, 3800, -1475, 266]

private def supCoeffs : List ℤ :=
  [16385, -13653, 11066, -9500, 8156, -6314, 3800, -1475, 266]

private lemma length_polyAdd_eq {a b : List ℤ} (h : a.length = b.length) :
    (polyAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [polyAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp_all [polyAdd]

private lemma getD_polyAdd {a b : List ℤ} (h : a.length = b.length) (k : ℕ) :
    (polyAdd a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  induction a generalizing b k with
  | nil => cases b <;> simp_all [polyAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => simp [polyAdd]
      | succ k =>
        simp only [polyAdd, List.getD_cons_succ]
        exact ih (Nat.succ.inj h) k

private lemma length_bernElevate {b : List ℤ} :
    (bernElevate b).length = b.length + 1 := by
  rw [bernElevate, length_polyAdd_eq (by simp)]
  simp

private lemma length_pascalRow (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => simp [pascalRow]
  | succ n ih => simp [pascalRow, length_bernElevate, ih]

private lemma length_bernsteinScaled (a : List ℤ) :
    (bernsteinScaled a).length = a.length := by
  match a with
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs =>
    have ih := length_bernsteinScaled (c' :: cs)
    rw [bernsteinScaled, length_polyAdd_eq]
    · simp [polyScale, length_pascalRow]
    · simp [polyScale, length_pascalRow, ih]

private lemma getD_polyScale (c : ℤ) (a : List ℤ) (k : ℕ) :
    (polyScale c a).getD k 0 = c * a.getD k 0 := by
  induction a generalizing k with
  | nil => simp [polyScale]
  | cons x xs ih =>
    cases k with
    | zero => simp [polyScale]
    | succ k =>
      simp only [polyScale, List.map_cons, List.getD_cons_succ]
      exact ih k

private lemma subCoeffs_bernstein_pos :
    (bernsteinScaled subCoeffs).all (fun c ↦ decide (0 < c)) = true := by
  decide

private lemma supCoeffs_bernstein_pos :
    (bernsteinScaled supCoeffs).all (fun c ↦ decide (0 < c)) = true := by
  decide

private lemma res_subCoeffs_bernstein_neg :
    (bernsteinScaled (resIntPoly subCoeffs)).all (fun c ↦ decide (c < 0)) = true := by
  decide

private lemma res_supCoeffs_bernstein_pos :
    (bernsteinScaled (resIntPoly supCoeffs)).all (fun c ↦ decide (0 < c)) = true := by
  decide

noncomputable section

private def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly cs x

private noncomputable def evalAntideriv (a : List ℤ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range a.length, ((a.getD k 0 : ℝ) / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1)

private noncomputable def bernEval (b : List ℤ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range b.length,
    (b.getD j 0 : ℝ) * t ^ j * (1 - t) ^ (b.length - 1 - j)

private lemma continuous_evalPoly (a : List ℤ) : Continuous (evalPoly a) := by
  induction a with
  | nil => simpa [evalPoly] using continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

private lemma continuous_evalAntideriv (a : List ℤ) : Continuous (evalAntideriv a) := by
  unfold evalAntideriv
  fun_prop

private lemma evalPoly_polyAdd (a b : List ℤ) (x : ℝ) :
    evalPoly (polyAdd a b) x = evalPoly a x + evalPoly b x := by
  induction a generalizing b with
  | nil => simp [polyAdd, evalPoly]
  | cons u us ih =>
    cases b with
    | nil => simp [polyAdd, evalPoly]
    | cons v vs =>
      simp only [polyAdd, evalPoly, Int.cast_add, ih vs]
      ring

private lemma evalPoly_polyNeg (a : List ℤ) (x : ℝ) :
    evalPoly (polyNeg a) x = -evalPoly a x := by
  induction a with
  | nil => simp [polyNeg, evalPoly]
  | cons u us ih =>
    rw [polyNeg, List.map_cons, evalPoly, Int.cast_neg, ← polyNeg, ih, evalPoly]
    ring

private lemma evalPoly_polySub (a b : List ℤ) (x : ℝ) :
    evalPoly (polySub a b) x = evalPoly a x - evalPoly b x := by
  rw [polySub, evalPoly_polyAdd, evalPoly_polyNeg, sub_eq_add_neg]

private lemma evalPoly_polyScale (c : ℤ) (a : List ℤ) (x : ℝ) :
    evalPoly (polyScale c a) x = (c : ℝ) * evalPoly a x := by
  induction a with
  | nil => simp [polyScale, evalPoly]
  | cons u us ih =>
    rw [polyScale, List.map_cons, evalPoly, Int.cast_mul, ← polyScale, ih, evalPoly]
    ring

private lemma evalPoly_polyMul (a b : List ℤ) (x : ℝ) :
    evalPoly (polyMul a b) x = evalPoly a x * evalPoly b x := by
  induction a with
  | nil => simp [polyMul, evalPoly]
  | cons u us ih =>
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly, Int.cast_zero, zero_add,
      ih]
    ring

private lemma polyDerivAux_succ (n : ℕ) (cs : List ℤ) :
    polyDerivAux (n + 1) cs = polyAdd cs (polyDerivAux n cs) := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyDerivAux, polyAdd, ih (n + 1)]
    congr 1
    push_cast
    ring

private lemma evalPoly_polyDerivAux_one (cs : List ℤ) (x : ℝ) :
    evalPoly (polyDerivAux 1 cs) x = evalPoly cs x + x * evalPoly (polyDeriv cs) x := by
  cases cs with
  | nil => simp [polyDerivAux, polyDeriv, evalPoly]
  | cons c cs' =>
    simp only [polyDerivAux, polyDeriv, evalPoly, Nat.cast_one, one_mul]
    rw [polyDerivAux_succ 1 cs', evalPoly_polyAdd]
    ring

private lemma hasDerivAt_evalPoly (a : List ℤ) (x : ℝ) :
    HasDerivAt (evalPoly a) (evalPoly (polyDeriv a) x) x := by
  induction a with
  | nil => simpa [evalPoly, polyDeriv] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have hc : HasDerivAt (fun y ↦ (c : ℝ) + y * evalPoly cs y)
        (0 + (1 * evalPoly cs x + x * evalPoly (polyDeriv cs) x)) x :=
      (hasDerivAt_const x (c : ℝ)).add ((hasDerivAt_id x).mul ih)
    simpa [evalPoly, polyDeriv, evalPoly_polyDerivAux_one] using hc

private lemma evalPoly_eq_sum (a : List ℤ) (x : ℝ) :
    evalPoly a x = ∑ k ∈ Finset.range a.length, (a.getD k 0 : ℝ) * x ^ k := by
  induction a with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    rw [evalPoly, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ',
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private lemma hasDerivAt_evalAntideriv (a : List ℤ) (x : ℝ) :
    HasDerivAt (evalAntideriv a) (evalPoly a x) x := by
  rw [evalPoly_eq_sum]
  unfold evalAntideriv
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine (((hasDerivAt_pow (k + 1) x).const_mul
    ((a.getD k 0 : ℝ) / ((k + 1 : ℕ) : ℝ))).congr_deriv ?_)
  simp only [Nat.add_sub_cancel]
  field_simp [hk]

private lemma evalPoly_resIntPoly (p : List ℤ) (t : ℝ) :
    evalPoly (resIntPoly p) t =
      (3 + t) * ((1 + t) * evalPoly p t - 2 * 4096) *
          (evalPoly p t + 2 * t * evalPoly (polyDeriv p) t) -
        6 * 4096 * (1 - t) * evalPoly p t := by
  rw [resIntPoly, evalPoly_polySub, evalPoly_polyMul, evalPoly_polyMul, evalPoly_polySub,
    evalPoly_polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_polyMul, evalPoly_polyScale]
  simp only [evalPoly, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_neg,
    mul_zero, add_zero, mul_one]
  ring

private lemma bernEval_polyAdd {b₁ b₂ : List ℤ} (h : b₁.length = b₂.length) (t : ℝ) :
    bernEval (polyAdd b₁ b₂) t = bernEval b₁ t + bernEval b₂ t := by
  rw [bernEval, length_polyAdd_eq h, bernEval, bernEval, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_polyAdd h, Int.cast_add]
  ring

private lemma bernEval_polyScale (c : ℤ) (b : List ℤ) (t : ℝ) :
    bernEval (polyScale c b) t = (c : ℝ) * bernEval b t := by
  rw [bernEval, bernEval, polyScale, List.length_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← polyScale, getD_polyScale, Int.cast_mul]
  ring

private lemma bernEval_cons_zero (b : List ℤ) (hb : b ≠ []) (t : ℝ) :
    bernEval (0 :: b) t = t * bernEval b t := by
  have hlen : 0 < b.length := List.length_pos_of_ne_nil hb
  rw [bernEval, List.length_cons, Finset.sum_range_succ', bernEval, Finset.mul_sum]
  simp only [List.getD_cons_zero, Int.cast_zero, zero_mul, add_zero, List.getD_cons_succ,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < b.length := Finset.mem_range.1 hk
  rw [show b.length - (k + 1) = b.length - 1 - k by omega, pow_succ']
  ring

private lemma bernEval_bernElevate {b : List ℤ} (hb : b ≠ []) (t : ℝ) :
    bernEval (bernElevate b) t = bernEval b t := by
  have hlen : 0 < b.length := List.length_pos_of_ne_nil hb
  rw [bernElevate, bernEval_polyAdd (by simp), bernEval_cons_zero b hb]
  nth_rw 2 [bernEval]
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, Finset.sum_range_succ]
  have hlast : ((b ++ [0]).getD b.length 0 : ℝ) = 0 := by
    simp [List.getD_eq_getElem?_getD]
  rw [hlast, zero_mul, zero_mul, add_zero]
  have htail : ∑ j ∈ Finset.range b.length,
      ((b ++ [0]).getD j 0 : ℝ) * t ^ j * (1 - t) ^ (b.length - j) =
      (1 - t) * bernEval b t := by
    rw [bernEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < b.length := Finset.mem_range.1 hj
    have hget : (b ++ [0]).getD j 0 = b.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt]
    rw [hget, show b.length - j = (b.length - 1 - j) + 1 by omega, pow_succ']
    ring
  rw [htail]
  ring

private lemma bernEval_pascalRow (n : ℕ) (t : ℝ) :
    bernEval (pascalRow n) t = 1 := by
  induction n with
  | zero => simp [pascalRow, bernEval]
  | succ n ih =>
    have hne : pascalRow n ≠ [] := List.ne_nil_of_length_eq_add_one (length_pascalRow n)
    rw [pascalRow, bernEval_bernElevate hne, ih]

private lemma evalPoly_eq_bernEval (a : List ℤ) (t : ℝ) :
    evalPoly a t = bernEval (bernsteinScaled a) t := by
  match a with
  | [] => simp [evalPoly, bernsteinScaled, bernEval]
  | [c] => simp [evalPoly, bernsteinScaled, bernEval]
  | c :: c' :: cs =>
    have ih := evalPoly_eq_bernEval (c' :: cs) t
    have hne : bernsteinScaled (c' :: cs) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_bernsteinScaled]; simp)
    rw [evalPoly, ih, bernsteinScaled, bernEval_polyAdd]
    · rw [bernEval_polyScale, bernEval_pascalRow, mul_one, bernEval_cons_zero _ hne]
    · simp [polyScale, length_pascalRow, length_bernsteinScaled]

private lemma evalPoly_pos_of_bernstein {a : List ℤ} (ha : a ≠ [])
    (hpos : (bernsteinScaled a).all (fun c ↦ decide (0 < c)) = true)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < evalPoly a t := by
  rw [evalPoly_eq_bernEval, bernEval]
  set b := bernsteinScaled a
  have hlen : 0 < b.length := by rw [length_bernsteinScaled]; exact List.length_pos_of_ne_nil ha
  have hcoef : ∀ j ∈ Finset.range b.length, (0 : ℝ) < (b.getD j 0 : ℝ) := fun j hj ↦ by
    have hj' : j < b.length := Finset.mem_range.1 hj
    have hmem : b[j] ∈ b := List.getElem_mem hj'
    have hdec := List.all_eq_true.1 hpos b[j] hmem
    rw [decide_eq_true_eq] at hdec
    have hget : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj']
    rw [hget]
    exact Int.cast_pos.2 hdec
  have hterm_nonneg : ∀ j ∈ Finset.range b.length,
      0 ≤ (b.getD j 0 : ℝ) * t ^ j * (1 - t) ^ (b.length - 1 - j) := fun j hj ↦
    mul_nonneg (mul_nonneg (hcoef j hj).le (pow_nonneg ht.1 j))
      (pow_nonneg (sub_nonneg.2 ht.2) _)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h0_mem : 0 ∈ Finset.range b.length := Finset.mem_range.2 hlen
    have h0_pos : 0 < (b.getD 0 0 : ℝ) * (0 : ℝ) ^ 0 * (1 - 0) ^ (b.length - 1 - 0) := by
      simpa using hcoef 0 h0_mem
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hterm_nonneg h0_mem)
  · have hd_mem : b.length - 1 ∈ Finset.range b.length :=
      Finset.mem_range.2 (Nat.sub_lt hlen Nat.one_pos)
    have hd_pos : 0 < (b.getD (b.length - 1) 0 : ℝ) * t ^ (b.length - 1) *
        (1 - t) ^ (b.length - 1 - (b.length - 1)) := by
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (hcoef _ hd_mem) (pow_pos ht_pos _)
    exact lt_of_lt_of_le hd_pos (Finset.single_le_sum hterm_nonneg hd_mem)

private lemma evalPoly_neg_of_bernstein {a : List ℤ} (ha : a ≠ [])
    (hneg : (bernsteinScaled a).all (fun c ↦ decide (c < 0)) = true)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : evalPoly a t < 0 := by
  rw [evalPoly_eq_bernEval, bernEval]
  set b := bernsteinScaled a
  have hlen : 0 < b.length := by rw [length_bernsteinScaled]; exact List.length_pos_of_ne_nil ha
  have hcoef : ∀ j ∈ Finset.range b.length, (b.getD j 0 : ℝ) < 0 := fun j hj ↦ by
    have hj' : j < b.length := Finset.mem_range.1 hj
    have hmem : b[j] ∈ b := List.getElem_mem hj'
    have hdec := List.all_eq_true.1 hneg b[j] hmem
    rw [decide_eq_true_eq] at hdec
    have hget : b.getD j 0 = b[j] := by simp [List.getD_eq_getElem?_getD, hj']
    rw [hget]
    exact Int.cast_lt_zero.2 hdec
  have hterm_nonneg : ∀ j ∈ Finset.range b.length,
      0 ≤ -((b.getD j 0 : ℝ) * t ^ j * (1 - t) ^ (b.length - 1 - j)) := fun j hj ↦
    neg_nonneg.2 <| mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hcoef j hj).le (pow_nonneg ht.1 j))
      (pow_nonneg (sub_nonneg.2 ht.2) _)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h0_mem : 0 ∈ Finset.range b.length := Finset.mem_range.2 hlen
    have h0_neg : (b.getD 0 0 : ℝ) * (0 : ℝ) ^ 0 * (1 - 0) ^ (b.length - 1 - 0) < 0 := by
      simpa using hcoef 0 h0_mem
    have hle := Finset.single_le_sum hterm_nonneg h0_mem
    rw [Finset.sum_neg_distrib] at hle
    linarith
  · have hd_mem : b.length - 1 ∈ Finset.range b.length :=
      Finset.mem_range.2 (Nat.sub_lt hlen Nat.one_pos)
    have hd_neg : (b.getD (b.length - 1) 0 : ℝ) * t ^ (b.length - 1) *
        (1 - t) ^ (b.length - 1 - (b.length - 1)) < 0 := by
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_neg_of_neg_of_pos (hcoef _ hd_mem) (pow_pos ht_pos _)
    have hle := Finset.single_le_sum hterm_nonneg hd_mem
    rw [Finset.sum_neg_distrib] at hle
    linarith

/-! ### Barrier Crossing Principle and Polynomial Comparison on `[0, maximalRadius)` -/

private lemma lt_zero_on_Ioo_of_crossing_deriv_neg {b : ℝ} (hb : 0 < b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ico 0 b)) (h0 : h 0 = 0)
    {d0 : ℝ} (hd0 : HasDerivWithinAt h d0 (Ico 0 b) 0) (hd0_neg : d0 < 0)
    (hcross : ∀ r ∈ Ioo 0 b, h r = 0 → ∃ d < 0, HasDerivAt h d r) :
    ∀ r ∈ Ioo 0 b, h r < 0 := by
  intro r₁ hr₁
  by_contra! hr₁_nonneg
  have hmem_Ico : Ico 0 b ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hb) Ioo_subset_Ico_self
  have hslope0 : Tendsto (fun r ↦ h r / r) (𝓝[>] 0) (𝓝 d0) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hd0.mono_of_mem_nhdsWithin hmem_Ico)
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [slope, h0, div_eq_inv_mul]
  obtain ⟨δ', hδ', hδ'_neg⟩ := Metric.tendsto_nhdsWithin_nhds.1 hslope0 (-d0) (neg_pos.2 hd0_neg)
  set δ := min δ' r₁
  have hδ_pos : 0 < δ := lt_min hδ' hr₁.1
  have hneg_init : ∀ r ∈ Ioo 0 δ, h r < 0 := fun r hr ↦ by
    have hr_dist : dist r 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le (min_le_left _ _)
    have hdiv := hδ'_neg hr.1 hr_dist
    rw [Real.dist_eq, abs_lt] at hdiv
    have hdiv_neg : h r / r < 0 := by linarith [hdiv.2]
    exact (div_neg_iff.1 hdiv_neg).elim (fun h_gt ↦ by linarith [hr.1, h_gt.2]) (fun h_lt ↦ h_lt.1)
  set S : Set ℝ := {r ∈ Icc (δ / 2) r₁ | 0 ≤ h r}
  have hr₁_S : r₁ ∈ S := ⟨⟨by linarith [hδ_pos, min_le_right δ' r₁], le_rfl⟩, hr₁_nonneg⟩
  have hS_ne : S.Nonempty := ⟨r₁, hr₁_S⟩
  have hS_bdd : BddBelow S := ⟨δ / 2, fun _ hr ↦ hr.1.1⟩
  set r₀ := sInf S
  have hr₀_ge_three_qtr : 3 * δ / 4 ≤ r₀ := le_csInf hS_ne fun r hr ↦ by
    by_contra! hlt
    have hr_Ioo : r ∈ Ioo 0 δ := ⟨by linarith [hδ_pos, hr.1.1], by linarith [hδ_pos]⟩
    linarith [hneg_init r hr_Ioo, hr.2]
  have hr₀_le : r₀ ≤ r₁ := csInf_le hS_bdd hr₁_S
  have hr₀_pos : 0 < r₀ := by linarith [hδ_pos]
  have hr₀_Ioo : r₀ ∈ Ioo 0 b := ⟨hr₀_pos, hr₀_le.trans_lt hr₁.2⟩
  have hr₀_cont : ContinuousAt h r₀ := hcont.continuousAt (Ico_mem_nhds hr₀_pos hr₀_Ioo.2)
  have hr₀_nonneg : 0 ≤ h r₀ := by
    by_contra! hr₀_neg
    obtain ⟨ε, hε, hε_neg⟩ := Metric.continuousAt_iff.1 hr₀_cont (-h r₀) (neg_pos.2 hr₀_neg)
    have hlt_eps : r₀ + ε / 2 ≤ r₀ := le_csInf hS_ne fun s hs ↦ by
      have hrs : r₀ ≤ s := csInf_le hS_bdd hs
      by_contra! hs_lt
      have hs_dist : dist s r₀ < ε := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrs)]
        linarith
      have hs_h := hε_neg hs_dist
      rw [Real.dist_eq, abs_lt] at hs_h
      linarith [hs.2, hs_h.2]
    linarith
  have hr₀_nonpos : h r₀ ≤ 0 := by
    have hlt_left : ∀ᶠ r in 𝓝[<] r₀, h r < 0 := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hδ_pos] : δ / 2 < r₀)] with r hr
      by_contra! hr_nonneg
      have hr_S : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hr₀_le⟩, hr_nonneg⟩
      linarith [csInf_le hS_bdd hr_S, hr.2]
    exact le_of_tendsto (hr₀_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hlt_left.mono fun _ h ↦ h.le)
  have hr₀_zero : h r₀ = 0 := le_antisymm hr₀_nonpos hr₀_nonneg
  obtain ⟨d, hd_neg, hd⟩ := hcross r₀ hr₀_Ioo hr₀_zero
  have hslope_r₀ : Tendsto (fun r ↦ h r / (r - r₀)) (𝓝[<] r₀) (𝓝 d) := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono r₀ fun _ hx ↦ (mem_Iio.1 hx).ne)
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp [slope, hr₀_zero, div_eq_inv_mul]
  have hlt_slope : ∀ᶠ r in 𝓝[<] r₀, h r / (r - r₀) < 0 :=
    hslope_r₀.eventually (Iio_mem_nhds hd_neg)
  obtain ⟨r, hr_div_neg, hr_Ioo⟩ :=
    (hlt_slope.and (Ioo_mem_nhdsLT (by linarith [hδ_pos] : δ / 2 < r₀))).exists
  have hr_sub_neg : r - r₀ < 0 := sub_neg.2 hr_Ioo.2
  have hr_pos_val : 0 < h r :=
    (div_neg_iff.1 hr_div_neg).elim (fun h_gt ↦ h_gt.1) (fun h_lt ↦ by linarith)
  have hr_S : r ∈ S := ⟨⟨hr_Ioo.1.le, hr_Ioo.2.le.trans hr₀_le⟩, hr_pos_val.le⟩
  linarith [csInf_le hS_bdd hr_S, hr_Ioo.2]

private noncomputable def wFun (r : ℝ) : ℝ :=
  derivWithin maximalRadialSol (Ico 0 maximalRadius) r

private noncomputable def qFun (r : ℝ) : ℝ :=
  iteratedDerivWithin 2 maximalRadialSol (Ico 0 maximalRadius) r

private noncomputable def gPoly (p : List ℤ) (t : ℝ) : ℝ :=
  evalPoly p t / 4096

private noncomputable def hBarrier (p : List ℤ) (r : ℝ) : ℝ :=
  wFun r * gPoly p (3 * wFun r ^ 2) - r

private lemma contDiffOn_wFun : ContDiffOn ℝ 1 wFun (Ico 0 maximalRadius) :=
  isRadialODESolOn_maximalRadialSol.1.derivWithin (uniqueDiffOn_Ico 0 maximalRadius) (by norm_num)

private lemma hasDerivWithinAt_wFun {r : ℝ} (hr : r ∈ Ico 0 maximalRadius) :
    HasDerivWithinAt wFun (qFun r) (Ico 0 maximalRadius) r := by
  have hq : qFun r = derivWithin wFun (Ico 0 maximalRadius) r := by
    rw [qFun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rfl
  rw [hq]
  exact (contDiffOn_wFun.differentiableOn one_ne_zero r hr).hasDerivWithinAt

private lemma qFun_zero : qFun 0 = 1 / 4 :=
  iteratedDerivWithin_two_zero_of_isRadialODESolOn (uniqueDiffOn_Ico 0 maximalRadius)
    (half_pos maximalRadius_pos)
    (fun _ hx ↦ ⟨hx.1, by linarith [hx.2, maximalRadius_pos]⟩)
    isRadialODESolOn_maximalRadialSol derivWithin_maximalRadialSol_zero

private lemma t_mem_Ioo {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    3 * wFun r ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have hw_pos : 0 < wFun r :=
    derivWithin_pos_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol hr
  have hw_lt : wFun r < criticalSlope :=
    derivWithin_lt_criticalSlope_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol
      derivWithin_maximalRadialSol_zero (Ioo_subset_Ico_self hr)
  refine ⟨by positivity, ?_⟩
  have hsq : wFun r ^ 2 < criticalSlope ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hw_pos, abs_of_pos criticalSlope_pos]
    exact hw_lt
  rw [criticalSlope_sq] at hsq
  linarith

private lemma hasDerivWithinAt_hBarrier (p : List ℤ) {r : ℝ} (hr : r ∈ Ico 0 maximalRadius) :
    HasDerivWithinAt (hBarrier p)
      (qFun r * ((evalPoly p (3 * wFun r ^ 2) +
        2 * (3 * wFun r ^ 2) * evalPoly (polyDeriv p) (3 * wFun r ^ 2)) / 4096) - 1)
      (Ico 0 maximalRadius) r := by
  have hw := hasDerivWithinAt_wFun hr
  have ht : HasDerivWithinAt (fun s ↦ 3 * wFun s ^ 2) (6 * wFun r * qFun r)
      (Ico 0 maximalRadius) r := by
    simpa using ((hw.pow 2).const_mul 3).congr_deriv (by ring)
  have hg : HasDerivWithinAt (fun s ↦ gPoly p (3 * wFun s ^ 2))
      ((evalPoly (polyDeriv p) (3 * wFun r ^ 2) / 4096) * (6 * wFun r * qFun r))
      (Ico 0 maximalRadius) r := by
    change HasDerivWithinAt ((fun t ↦ evalPoly p t / 4096) ∘ (fun s ↦ 3 * wFun s ^ 2)) _
      (Ico 0 maximalRadius) r
    exact ((hasDerivAt_evalPoly p (3 * wFun r ^ 2)).div_const 4096).comp_hasDerivWithinAt r ht
  have hmul := (hw.mul hg).sub (hasDerivWithinAt_id r (Ico 0 maximalRadius))
  refine hmul.congr_deriv ?_
  simp only [gPoly]
  ring

private lemma qFun_eq_of_hBarrier_eq_zero (p : List ℤ) {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius)
    (hzero : hBarrier p r = 0) (hp_pos : 0 < evalPoly p (3 * wFun r ^ 2)) :
    qFun r = (3 + 3 * wFun r ^ 2) * ((1 + 3 * wFun r ^ 2) * (evalPoly p (3 * wFun r ^ 2) / 4096)
      - 2) / (6 * (1 - 3 * wFun r ^ 2) * (evalPoly p (3 * wFun r ^ 2) / 4096)) := by
  have hw_pos : 0 < wFun r :=
    derivWithin_pos_of_isRadialODESolOn isRadialODESolOn_maximalRadialSol hr
  have ht_Ioo := t_mem_Ioo hr
  have hr_eq : r = wFun r * (evalPoly p (3 * wFun r ^ 2) / 4096) := by
    have := hzero; simp only [hBarrier, gPoly] at this; linarith
  have hres := isRadialODESolOn_maximalRadialSol.2 r (Ioo_subset_Ico_self hr)
  rw [radialODEResidual_def] at hres
  change r * (1 + 4 * wFun r ^ 2 + 3 * wFun r ^ 4) - 2 * wFun r * (1 + wFun r ^ 2) +
    2 * r * qFun r * (3 * wFun r ^ 2 - 1) = 0 at hres
  have hid : qFun r * (6 * (1 - 3 * wFun r ^ 2) * (evalPoly p (3 * wFun r ^ 2) / 4096)) =
      (3 + 3 * wFun r ^ 2) * ((1 + 3 * wFun r ^ 2) * (evalPoly p (3 * wFun r ^ 2) / 4096) - 2) :=
    mul_left_cancel₀ hw_pos.ne' <| by
      linear_combination -3 * hres +
        (3 * (1 + 4 * wFun r ^ 2 + 3 * wFun r ^ 4) + 6 * qFun r * (3 * wFun r ^ 2 - 1)) * hr_eq
  have hden : 6 * (1 - 3 * wFun r ^ 2) * (evalPoly p (3 * wFun r ^ 2) / 4096) ≠ 0 := by
    have h1t : 0 < 1 - 3 * wFun r ^ 2 := sub_pos.2 ht_Ioo.2
    positivity
  exact eq_div_of_mul_eq hden hid

private lemma hBarrier_deriv_at_crossing (p : List ℤ) {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius)
    (hzero : hBarrier p r = 0) (hp_pos : 0 < evalPoly p (3 * wFun r ^ 2)) :
    HasDerivAt (hBarrier p)
      (evalPoly (resIntPoly p) (3 * wFun r ^ 2) /
        (4096 * 6 * (1 - 3 * wFun r ^ 2) * evalPoly p (3 * wFun r ^ 2))) r := by
  have ht_Ioo := t_mem_Ioo hr
  have hwithin := (hasDerivWithinAt_hBarrier p (Ioo_subset_Ico_self hr)).hasDerivAt
    (Ico_mem_nhds hr.1 hr.2)
  refine hwithin.congr_deriv ?_
  have hq := qFun_eq_of_hBarrier_eq_zero p hr hzero hp_pos
  have h1t : 1 - 3 * wFun r ^ 2 ≠ 0 := (sub_pos.2 ht_Ioo.2).ne'
  have hp_ne : evalPoly p (3 * wFun r ^ 2) ≠ 0 := hp_pos.ne'
  rw [hq, evalPoly_resIntPoly]
  field_simp [h1t, hp_ne]

private lemma hBarrier_sub_neg {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    hBarrier subCoeffs r < 0 := by
  have hcont : ContinuousOn (hBarrier subCoeffs) (Ico 0 maximalRadius) :=
    (contDiffOn_wFun.continuousOn.mul
      (((continuous_evalPoly subCoeffs).comp_continuousOn
        (continuousOn_const.mul (contDiffOn_wFun.continuousOn.pow 2))).div_const 4096)).sub
      continuousOn_id
  have h0 : hBarrier subCoeffs 0 = 0 := by
    simp [hBarrier, derivWithin_maximalRadialSol_zero, wFun]
  have hd0 : HasDerivWithinAt (hBarrier subCoeffs) (-3 / 16384) (Ico 0 maximalRadius) 0 := by
    have hd := hasDerivWithinAt_hBarrier subCoeffs ⟨le_rfl, maximalRadius_pos⟩
    refine hd.congr_deriv ?_
    have hw0 : wFun 0 = 0 := derivWithin_maximalRadialSol_zero
    rw [hw0, qFun_zero]
    norm_num [evalPoly, subCoeffs]
  refine lt_zero_on_Ioo_of_crossing_deriv_neg maximalRadius_pos hcont h0 hd0 (by norm_num)
    (fun s hs hzero ↦ ?_) r hr
  have ht_Icc : 3 * wFun s ^ 2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (t_mem_Ioo hs)
  have hp_pos : 0 < evalPoly subCoeffs (3 * wFun s ^ 2) :=
    evalPoly_pos_of_bernstein (by decide) subCoeffs_bernstein_pos ht_Icc
  have hres_neg : evalPoly (resIntPoly subCoeffs) (3 * wFun s ^ 2) < 0 :=
    evalPoly_neg_of_bernstein (by decide) res_subCoeffs_bernstein_neg ht_Icc
  have hden_pos : 0 < 4096 * 6 * (1 - 3 * wFun s ^ 2) * evalPoly subCoeffs (3 * wFun s ^ 2) :=
    mul_pos (mul_pos (by positivity) (sub_pos.2 (t_mem_Ioo hs).2)) hp_pos
  exact ⟨_, div_neg_of_neg_of_pos hres_neg hden_pos,
    hBarrier_deriv_at_crossing subCoeffs hs hzero hp_pos⟩

private lemma hBarrier_sup_pos {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    0 < hBarrier supCoeffs r := by
  have hcont : ContinuousOn (fun s ↦ -hBarrier supCoeffs s) (Ico 0 maximalRadius) :=
    ((contDiffOn_wFun.continuousOn.mul
      (((continuous_evalPoly supCoeffs).comp_continuousOn
        (continuousOn_const.mul (contDiffOn_wFun.continuousOn.pow 2))).div_const 4096)).sub
      continuousOn_id).neg
  have h0 : -hBarrier supCoeffs 0 = 0 := by
    simp [hBarrier, derivWithin_maximalRadialSol_zero, wFun]
  have hd0 : HasDerivWithinAt (fun s ↦ -hBarrier supCoeffs s) (-1 / 16384)
      (Ico 0 maximalRadius) 0 := by
    have hd := (hasDerivWithinAt_hBarrier supCoeffs ⟨le_rfl, maximalRadius_pos⟩).neg
    refine hd.congr_deriv ?_
    have hw0 : wFun 0 = 0 := derivWithin_maximalRadialSol_zero
    rw [hw0, qFun_zero]
    norm_num [evalPoly, supCoeffs]
  have hneg : -hBarrier supCoeffs r < 0 :=
    lt_zero_on_Ioo_of_crossing_deriv_neg maximalRadius_pos hcont h0 hd0 (by norm_num)
      (fun s hs hzero ↦ ?_) r hr
  · linarith
  · have ht_Icc : 3 * wFun s ^ 2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (t_mem_Ioo hs)
    have hp_pos : 0 < evalPoly supCoeffs (3 * wFun s ^ 2) :=
      evalPoly_pos_of_bernstein (by decide) supCoeffs_bernstein_pos ht_Icc
    have hres_pos : 0 < evalPoly (resIntPoly supCoeffs) (3 * wFun s ^ 2) :=
      evalPoly_pos_of_bernstein (by decide) res_supCoeffs_bernstein_pos ht_Icc
    have hden_pos : 0 < 4096 * 6 * (1 - 3 * wFun s ^ 2) * evalPoly supCoeffs (3 * wFun s ^ 2) :=
      mul_pos (mul_pos (by positivity) (sub_pos.2 (t_mem_Ioo hs).2)) hp_pos
    have hderiv := (hBarrier_deriv_at_crossing supCoeffs hs (neg_eq_zero.1 hzero) hp_pos).neg
    exact ⟨_, neg_lt_zero.2 (div_pos hres_pos hden_pos), hderiv⟩

/-! ### Certified Radius Enclosures (`1.230 < maximalRadius < 1.231`) -/

private lemma criticalSlope_mul_sub_le_maximalRadius :
    criticalSlope * gPoly subCoeffs 1 ≤ maximalRadius := by
  have hlim_lhs : Tendsto (fun r ↦ wFun r * gPoly subCoeffs (3 * wFun r ^ 2))
      (𝓝[<] maximalRadius) (𝓝 (criticalSlope * gPoly subCoeffs 1)) := by
    have ht : Tendsto (fun r ↦ 3 * wFun r ^ 2) (𝓝[<] maximalRadius) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_deriv_maximalRadialSol_maximalRadius.pow 2)
      rwa [criticalSlope_sq, mul_one_div_cancel (by norm_num)] at h
    exact tendsto_deriv_maximalRadialSol_maximalRadius.mul
      (((continuous_evalPoly subCoeffs).div_const 4096).continuousAt.tendsto.comp ht)
  have hlim_rhs : Tendsto (fun r : ℝ ↦ r) (𝓝[<] maximalRadius) (𝓝 maximalRadius) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
  have hlt := hBarrier_sub_neg hr
  simp only [hBarrier] at hlt
  linarith

private lemma maximalRadius_le_criticalSlope_mul_sup :
    maximalRadius ≤ criticalSlope * gPoly supCoeffs 1 := by
  have hlim_lhs : Tendsto (fun r : ℝ ↦ r) (𝓝[<] maximalRadius) (𝓝 maximalRadius) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun r ↦ wFun r * gPoly supCoeffs (3 * wFun r ^ 2))
      (𝓝[<] maximalRadius) (𝓝 (criticalSlope * gPoly supCoeffs 1)) := by
    have ht : Tendsto (fun r ↦ 3 * wFun r ^ 2) (𝓝[<] maximalRadius) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_deriv_maximalRadialSol_maximalRadius.pow 2)
      rwa [criticalSlope_sq, mul_one_div_cancel (by norm_num)] at h
    exact tendsto_deriv_maximalRadialSol_maximalRadius.mul
      (((continuous_evalPoly supCoeffs).div_const 4096).continuousAt.tendsto.comp ht)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
  have hgt := hBarrier_sup_pos hr
  simp only [hBarrier] at hgt
  linarith

private lemma sqrt_three_gt : (1.73205 : ℝ) < Real.sqrt 3 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private lemma sqrt_three_lt : Real.sqrt 3 < (1.732051 : ℝ) :=
  (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- Certified lower bound `1.230 < maximalRadius` (`\label{t2}`). -/
theorem maximalRadius_gt : (1.230 : ℝ) < maximalRadius := by
  have h1 : evalPoly subCoeffs 1 = 8727 := by norm_num [evalPoly, subCoeffs]
  have hle := criticalSlope_mul_sub_le_maximalRadius
  rw [gPoly, h1, criticalSlope_def] at hle
  have hgt_num : (1.230 : ℝ) < (8727 / 4096 : ℝ) / Real.sqrt 3 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)]
    nlinarith [sqrt_three_lt]
  calc (1.230 : ℝ) < (8727 / 4096 : ℝ) / Real.sqrt 3 := hgt_num
    _ = (1 / Real.sqrt 3) * ((8727 : ℝ) / 4096) := by ring
    _ ≤ maximalRadius := hle

/-- Certified upper bound `maximalRadius < 1.231` (`\label{t2}`). -/
theorem maximalRadius_lt : maximalRadius < (1.231 : ℝ) := by
  have h1 : evalPoly supCoeffs 1 = 8731 := by norm_num [evalPoly, supCoeffs]
  have hle := maximalRadius_le_criticalSlope_mul_sup
  rw [gPoly, h1, criticalSlope_def] at hle
  have hlt_num : (8731 / 4096 : ℝ) / Real.sqrt 3 < (1.231 : ℝ) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)]
    nlinarith [sqrt_three_gt]
  calc maximalRadius ≤ (1 / Real.sqrt 3) * ((8731 : ℝ) / 4096) := hle
    _ = (8731 / 4096 : ℝ) / Real.sqrt 3 := by ring
    _ < (1.231 : ℝ) := hlt_num

/-- Certified open-interval enclosure `maximalRadius ∈ (1.230, 1.231)` (`\label{t2}`). -/
theorem maximalRadius_mem_Ioo : maximalRadius ∈ Ioo (1.230 : ℝ) 1.231 :=
  ⟨maximalRadius_gt, maximalRadius_lt⟩

/-! ### Certified Terminal Height Enclosures (`0.228 < maximalTerminalHeight < 0.229`) -/

private noncomputable def phiBarrier (p : List ℤ) (r : ℝ) : ℝ :=
  (1 / 6 : ℝ) * evalAntideriv p (3 * wFun r ^ 2) / 4096

private noncomputable def psiProfile (r : ℝ) : ℝ :=
  r * wFun r - maximalRadialSol r

private lemma continuousOn_phiBarrier (p : List ℤ) :
    ContinuousOn (phiBarrier p) (Ico 0 maximalRadius) :=
  (continuousOn_const.mul ((continuous_evalAntideriv p).comp_continuousOn
    (continuousOn_const.mul (contDiffOn_wFun.continuousOn.pow 2)))).div_const 4096

private lemma continuousOn_psiProfile :
    ContinuousOn psiProfile (Ico 0 maximalRadius) :=
  (continuousOn_id.mul contDiffOn_wFun.continuousOn).sub
    isRadialODESolOn_maximalRadialSol.1.continuousOn

private lemma hasDerivWithinAt_phiBarrier (p : List ℤ) {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    HasDerivWithinAt (phiBarrier p) (wFun r * gPoly p (3 * wFun r ^ 2) * qFun r)
      (Ioo 0 maximalRadius) r := by
  have hw := (hasDerivWithinAt_wFun (Ioo_subset_Ico_self hr)).mono Ioo_subset_Ico_self
  have ht : HasDerivWithinAt (fun s ↦ 3 * wFun s ^ 2) (6 * wFun r * qFun r)
      (Ioo 0 maximalRadius) r := by
    simpa using ((hw.pow 2).const_mul 3).congr_deriv (by ring)
  have hanti := (hasDerivAt_evalAntideriv p (3 * wFun r ^ 2)).comp_hasDerivWithinAt r ht
  refine ((hanti.const_mul (1 / 6 : ℝ)).div_const 4096).congr_deriv ?_
  simp only [gPoly]
  ring

private lemma hasDerivWithinAt_psiProfile {r : ℝ} (hr : r ∈ Ioo 0 maximalRadius) :
    HasDerivWithinAt psiProfile (r * qFun r) (Ioo 0 maximalRadius) r := by
  have hw := (hasDerivWithinAt_wFun (Ioo_subset_Ico_self hr)).mono Ioo_subset_Ico_self
  have hu : HasDerivWithinAt maximalRadialSol (wFun r) (Ioo 0 maximalRadius) r :=
    ((isRadialODESolOn_maximalRadialSol.1.differentiableOn (by norm_num) r
      (Ioo_subset_Ico_self hr)).hasDerivWithinAt).mono Ioo_subset_Ico_self
  have hmul := (hasDerivWithinAt_id r (Ioo 0 maximalRadius)).mul hw
  refine (hmul.sub hu).congr_deriv ?_
  simp only [id_eq]
  ring

private lemma phiBarrier_bounds_psiProfile {r : ℝ} (hr : r ∈ Ico 0 maximalRadius) :
    phiBarrier subCoeffs r ≤ psiProfile r ∧ psiProfile r ≤ phiBarrier supCoeffs r := by
  have hq_nonneg : ∀ s ∈ Ioo 0 maximalRadius, 0 ≤ qFun s := fun s hs ↦ by
    have hq_ge := iteratedDerivWithin_two_ge_of_isRadialODESolOn maximalRadius_pos
      isRadialODESolOn_maximalRadialSol derivWithin_maximalRadialSol_zero (Ioo_subset_Ico_self hs)
    change (7 / 32 : ℝ) ≤ qFun s at hq_ge
    linarith
  have hmono_sub : MonotoneOn (fun s ↦ psiProfile s - phiBarrier subCoeffs s)
      (Ico 0 maximalRadius) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 maximalRadius)
      (continuousOn_psiProfile.sub (continuousOn_phiBarrier subCoeffs))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ico] at hs
      exact (((hasDerivWithinAt_psiProfile hs).fun_sub
        (hasDerivWithinAt_phiBarrier subCoeffs hs)).hasDerivAt
          (Ioo_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hs
      have hd := ((hasDerivWithinAt_psiProfile hs).fun_sub
        (hasDerivWithinAt_phiBarrier subCoeffs hs)).hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
      rw [hd.deriv]
      have hbar := hBarrier_sub_neg hs
      simp only [hBarrier] at hbar
      rw [← sub_mul]
      exact mul_nonneg (by linarith) (hq_nonneg s hs)
  have hmono_sup : MonotoneOn (fun s ↦ phiBarrier supCoeffs s - psiProfile s)
      (Ico 0 maximalRadius) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 maximalRadius)
      ((continuousOn_phiBarrier supCoeffs).sub continuousOn_psiProfile)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ico] at hs
      exact (((hasDerivWithinAt_phiBarrier supCoeffs hs).fun_sub
        (hasDerivWithinAt_psiProfile hs)).hasDerivAt
          (Ioo_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hs
      have hd := ((hasDerivWithinAt_phiBarrier supCoeffs hs).fun_sub
        (hasDerivWithinAt_psiProfile hs)).hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
      rw [hd.deriv]
      have hbar := hBarrier_sup_pos hs
      simp only [hBarrier] at hbar
      rw [← sub_mul]
      exact mul_nonneg (by linarith) (hq_nonneg s hs)
  have h0_mem : (0 : ℝ) ∈ Ico 0 maximalRadius := ⟨le_rfl, maximalRadius_pos⟩
  have h0_psi : psiProfile 0 = 0 := by
    simp [psiProfile, maximalRadialSol_zero, wFun, derivWithin_maximalRadialSol_zero]
  have h0_sub : phiBarrier subCoeffs 0 = 0 := by
    simp [phiBarrier, wFun, derivWithin_maximalRadialSol_zero, evalAntideriv]
  have h0_sup : phiBarrier supCoeffs 0 = 0 := by
    simp [phiBarrier, wFun, derivWithin_maximalRadialSol_zero, evalAntideriv]
  have hsub := hmono_sub h0_mem hr hr.1
  have hsup := hmono_sup h0_mem hr hr.1
  simp only [h0_psi, h0_sub, h0_sup, sub_zero] at hsub hsup
  exact ⟨by linarith, by linarith⟩

private lemma evalAntideriv_subCoeffs_one :
    evalAntideriv subCoeffs 1 = 29824379 / 2520 := by
  simp only [evalAntideriv, subCoeffs, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
    List.getD_cons_succ]
  norm_num

private lemma evalAntideriv_supCoeffs_one :
    evalAntideriv supCoeffs 1 = 29834459 / 2520 := by
  simp only [evalAntideriv, supCoeffs, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD_cons_zero,
    List.getD_cons_succ]
  norm_num

/-- Certified lower bound `0.228 < maximalTerminalHeight` (`\label{t2}`). -/
theorem maximalTerminalHeight_gt : (0.228 : ℝ) < maximalTerminalHeight := by
  have hlim_psi : Tendsto psiProfile (𝓝[<] maximalRadius)
      (𝓝 (maximalRadius * criticalSlope - maximalTerminalHeight)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      tendsto_deriv_maximalRadialSol_maximalRadius).sub tendsto_maximalRadialSol_maximalRadius
  have hlim_phi : Tendsto (phiBarrier supCoeffs) (𝓝[<] maximalRadius)
      (𝓝 ((1 / 6 : ℝ) * evalAntideriv supCoeffs 1 / 4096)) := by
    have ht : Tendsto (fun r ↦ 3 * wFun r ^ 2) (𝓝[<] maximalRadius) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_deriv_maximalRadialSol_maximalRadius.pow 2)
      rwa [criticalSlope_sq, mul_one_div_cancel (by norm_num)] at h
    exact ((tendsto_const_nhds (x := (1 / 6 : ℝ))).mul
      ((continuous_evalAntideriv supCoeffs).continuousAt.tendsto.comp ht)).div_const 4096
  have hle_lim : maximalRadius * criticalSlope - maximalTerminalHeight ≤
      (1 / 6 : ℝ) * evalAntideriv supCoeffs 1 / 4096 := by
    refine le_of_tendsto_of_tendsto hlim_psi hlim_phi ?_
    filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
    exact (phiBarrier_bounds_psiProfile (Ioo_subset_Ico_self hr)).2
  have hrad := mul_le_mul_of_nonneg_right criticalSlope_mul_sub_le_maximalRadius
    criticalSlope_pos.le
  have hg1 : evalPoly subCoeffs 1 = 8727 := by norm_num [evalPoly, subCoeffs]
  rw [gPoly, hg1] at hrad
  have hrad_val : criticalSlope * ((8727 : ℝ) / 4096) * criticalSlope = 8727 / 12288 := by
    calc criticalSlope * ((8727 : ℝ) / 4096) * criticalSlope
        = criticalSlope ^ 2 * ((8727 : ℝ) / 4096) := by ring
      _ = (1 / 3 : ℝ) * ((8727 : ℝ) / 4096) := by rw [criticalSlope_sq]
      _ = 8727 / 12288 := by norm_num
  rw [evalAntideriv_supCoeffs_one] at hle_lim
  linarith

/-- Certified upper bound `maximalTerminalHeight < 0.229` (`\label{t2}`). -/
theorem maximalTerminalHeight_lt : maximalTerminalHeight < (0.229 : ℝ) := by
  have hlim_phi : Tendsto (phiBarrier subCoeffs) (𝓝[<] maximalRadius)
      (𝓝 ((1 / 6 : ℝ) * evalAntideriv subCoeffs 1 / 4096)) := by
    have ht : Tendsto (fun r ↦ 3 * wFun r ^ 2) (𝓝[<] maximalRadius) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_deriv_maximalRadialSol_maximalRadius.pow 2)
      rwa [criticalSlope_sq, mul_one_div_cancel (by norm_num)] at h
    exact ((tendsto_const_nhds (x := (1 / 6 : ℝ))).mul
      ((continuous_evalAntideriv subCoeffs).continuousAt.tendsto.comp ht)).div_const 4096
  have hlim_psi : Tendsto psiProfile (𝓝[<] maximalRadius)
      (𝓝 (maximalRadius * criticalSlope - maximalTerminalHeight)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      tendsto_deriv_maximalRadialSol_maximalRadius).sub tendsto_maximalRadialSol_maximalRadius
  have hle_lim : (1 / 6 : ℝ) * evalAntideriv subCoeffs 1 / 4096 ≤
      maximalRadius * criticalSlope - maximalTerminalHeight := by
    refine le_of_tendsto_of_tendsto hlim_phi hlim_psi ?_
    filter_upwards [Ioo_mem_nhdsLT maximalRadius_pos] with r hr
    exact (phiBarrier_bounds_psiProfile (Ioo_subset_Ico_self hr)).1
  have hrad := mul_le_mul_of_nonneg_right maximalRadius_le_criticalSlope_mul_sup
    criticalSlope_pos.le
  have hg1 : evalPoly supCoeffs 1 = 8731 := by norm_num [evalPoly, supCoeffs]
  rw [gPoly, hg1] at hrad
  have hrad_val : criticalSlope * ((8731 : ℝ) / 4096) * criticalSlope = 8731 / 12288 := by
    calc criticalSlope * ((8731 : ℝ) / 4096) * criticalSlope
        = criticalSlope ^ 2 * ((8731 : ℝ) / 4096) := by ring
      _ = (1 / 3 : ℝ) * ((8731 : ℝ) / 4096) := by rw [criticalSlope_sq]
      _ = 8731 / 12288 := by norm_num
  rw [evalAntideriv_subCoeffs_one] at hle_lim
  linarith

/-- Certified open-interval enclosure `maximalTerminalHeight ∈ (0.228, 0.229)` (`\label{t2}`). -/
theorem maximalTerminalHeight_mem_Ioo : maximalTerminalHeight ∈ Ioo (0.228 : ℝ) 0.229 :=
  ⟨maximalTerminalHeight_gt, maximalTerminalHeight_lt⟩

end

end Papers.arxiv_2605_11641
