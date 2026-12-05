module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12653.LargeOrderPerturbative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic-Subtracted Quasi-Polynomial Recursion and Two- and Four-Point Series

Formalization of the computable quasi-polynomial recursion for the `x = 0` derivatives of the
quadratic-subtracted loop coefficients `F_L(x, t)` and the exact rational two-point and four-point
expansions through order `g^8` in Section 3.12 of Borinsky, Radkovski, and Rajalingam Kannagi,
"Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2610_12653

/-! ### Computable Quasi-Polynomial Recursion (`k ≥ 1`) and Loop-Order ODE -/

private def evalPolyQ : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * evalPolyQ cs t

private def derivPolyQAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, c :: cs => ((n : ℚ) * c) :: derivPolyQAux (n + 1) cs

private def derivPolyQ : List ℚ → List ℚ
  | [] => []
  | _ :: cs => derivPolyQAux 1 cs

private def addPolyQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPolyQ p q

private def scalePolyQ (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (c * a) :: scalePolyQ c p

private def mulPolyQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => addPolyQ (scalePolyQ a q) (0 :: mulPolyQ p q)

private def solveNonOneQAux : ℕ → ℚ → List ℚ → List ℚ
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, k, a :: q =>
    addPolyQ (scalePolyQ (1 / (2 * (k - 1))) (a :: q))
      (scalePolyQ (-1 / (k - 1)) (solveNonOneQAux fuel k (derivPolyQ (a :: q))))

private def solveNonOneQ (k : ℚ) (q : List ℚ) : List ℚ := solveNonOneQAux q.length k q

private def solveOneQAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, c :: cs => (c / (2 * (n : ℚ))) :: solveOneQAux (n + 1) cs

private def solveOneQ (q : List ℚ) : List ℚ := 0 :: solveOneQAux 1 q

private def addQP : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addPolyQ a b :: addQP p q

private def scaleQP (c : ℚ) (p : List (List ℚ)) : List (List ℚ) := p.map (scalePolyQ c)

private def subQP (p q : List (List ℚ)) : List (List ℚ) := addQP p (scaleQP (-1) q)

private def mulQP0 : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | a :: p, q => addQP (q.map (mulPolyQ a)) ([] :: mulQP0 p q)

private def mulQP1 (p q : List (List ℚ)) : List (List ℚ) := [] :: mulQP0 p q

private def derivQPAux : ℕ → List (List ℚ) → List (List ℚ)
  | _, [] => []
  | k, p :: ps => addPolyQ (scalePolyQ (k : ℚ) p) (derivPolyQ p) :: derivQPAux (k + 1) ps

private def derivQP1 (p : List (List ℚ)) : List (List ℚ) := derivQPAux 1 p

private def solveP0QPAux : ℕ → List (List ℚ) → List (List ℚ)
  | _, [] => []
  | 1, p :: ps => solveOneQ p :: solveP0QPAux 2 ps
  | k, p :: ps => solveNonOneQ (k : ℚ) p :: solveP0QPAux (k + 1) ps

private def solveP0QP1 (p : List (List ℚ)) : List (List ℚ) := solveP0QPAux 1 p

private noncomputable def evalQPAux : ℕ → List (List ℚ) → ℝ → ℝ
  | _, [], _ => 0
  | k, p :: ps, t => Real.exp ((k : ℝ) * t) * evalPolyQ p t + evalQPAux (k + 1) ps t

private noncomputable def evalQP1 (p : List (List ℚ)) (t : ℝ) : ℝ := evalQPAux 1 p t

private def evalQP0 : List (List ℚ) → ℚ
  | [] => 0
  | [] :: ps => evalQP0 ps
  | (c :: _) :: ps => c + evalQP0 ps

private lemma evalQPAux_zero (k : ℕ) (p : List (List ℚ)) :
    evalQPAux k p 0 = (evalQP0 p : ℝ) := by
  induction p generalizing k with
  | nil => simp [evalQPAux, evalQP0]
  | cons a ps ih => cases a <;> simp [evalQPAux, evalPolyQ, evalQP0, ih]

private lemma evalQP1_zero (p : List (List ℚ)) : evalQP1 p 0 = (evalQP0 p : ℝ) :=
  evalQPAux_zero 1 p

private lemma evalPolyQ_add (p q : List ℚ) (t : ℝ) :
    evalPolyQ (addPolyQ p q) t = evalPolyQ p t + evalPolyQ q t := by
  induction p generalizing q with
  | nil => simp [addPolyQ, evalPolyQ]
  | cons a p ih => cases q <;> simp [addPolyQ, evalPolyQ, ih]; ring

private lemma evalPolyQ_scale (c : ℚ) (p : List ℚ) (t : ℝ) :
    evalPolyQ (scalePolyQ c p) t = (c : ℝ) * evalPolyQ p t := by
  induction p with
  | nil => simp [scalePolyQ, evalPolyQ]
  | cons a p ih => simp [scalePolyQ, evalPolyQ, ih]; ring

private lemma evalPolyQ_mul (p q : List ℚ) (t : ℝ) :
    evalPolyQ (mulPolyQ p q) t = evalPolyQ p t * evalPolyQ q t := by
  induction p with
  | nil => simp [mulPolyQ, evalPolyQ]
  | cons a p ih => simp [mulPolyQ, evalPolyQ_add, evalPolyQ_scale, evalPolyQ, ih]; ring

private lemma length_derivPolyQAux (n : ℕ) (p : List ℚ) :
    (derivPolyQAux n p).length = p.length := by
  induction p generalizing n <;> simp [derivPolyQAux, *]

private lemma hasDerivAt_evalPolyQ (p : List ℚ) (t : ℝ) :
    HasDerivAt (evalPolyQ p) (evalPolyQ (derivPolyQ p) t) t := by
  have hgen : ∀ (n : ℕ) (q : List ℚ) (s : ℝ),
      HasDerivAt (fun x ↦ x ^ n * evalPolyQ q x)
        (if n = 0 then evalPolyQ (derivPolyQ q) s
         else s ^ (n - 1) * evalPolyQ (derivPolyQAux n q) s) s := by
    intro n q s; induction q generalizing n with
    | nil => split_ifs <;> simp [evalPolyQ, derivPolyQ, derivPolyQAux, hasDerivAt_const]
    | cons c cs ih =>
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ n * (c : ℝ))
          (if n = 0 then 0 else ((n : ℝ) * (c : ℝ)) * s ^ (n - 1)) s := by
        cases n with
        | zero => simp [hasDerivAt_const]
        | succ m =>
          simpa [Nat.succ_sub_one] using
            ((hasDerivAt_pow (m + 1) s).mul_const (c : ℝ)).congr_deriv (by push_cast; ring)
      have htail := ih (n + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at htail
      rw [show (fun x : ℝ ↦ x ^ n * evalPolyQ (c :: cs) x) =
        fun x ↦ x ^ n * (c : ℝ) + x ^ (n + 1) * evalPolyQ cs x by
        ext x; simp [evalPolyQ, pow_succ]; ring]
      refine (hpow.add htail).congr_deriv ?_
      cases n <;> simp [derivPolyQ, derivPolyQAux, evalPolyQ]; ring
  simpa using hgen 0 p t

private lemma evalQPAux_shift (k : ℕ) (p : List (List ℚ)) (t : ℝ) :
    evalQPAux k p t = Real.exp ((k : ℝ) * t) * evalQPAux 0 p t := by
  induction p generalizing k with
  | nil => simp [evalQPAux]
  | cons a ps ih =>
    have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * t) = Real.exp ((k : ℝ) * t) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    simp only [evalQPAux] at *; rw [ih (k + 1), ih 1, hexp]; simp; ring

private lemma evalQPAux_add (k : ℕ) (p q : List (List ℚ)) (t : ℝ) :
    evalQPAux k (addQP p q) t = evalQPAux k p t + evalQPAux k q t := by
  induction p generalizing k q with
  | nil => simp [addQP, evalQPAux]
  | cons a p ih => cases q <;> simp [addQP, evalQPAux, evalPolyQ_add, ih]; ring

private lemma evalQP1_add (p q : List (List ℚ)) (t : ℝ) :
    evalQP1 (addQP p q) t = evalQP1 p t + evalQP1 q t := evalQPAux_add 1 p q t

private lemma evalQP1_scale (c : ℚ) (p : List (List ℚ)) (t : ℝ) :
    evalQP1 (scaleQP c p) t = (c : ℝ) * evalQP1 p t := by
  have h : ∀ (k : ℕ) (p : List (List ℚ)),
      evalQPAux k (scaleQP c p) t = (c : ℝ) * evalQPAux k p t := by
    intro k p; induction p generalizing k with
    | nil => simp [scaleQP, evalQPAux]
    | cons a p ih =>
      rw [scaleQP, List.map_cons, evalQPAux, evalPolyQ_scale, ← scaleQP, ih, evalQPAux]; ring
  exact h 1 p

private lemma evalQP1_sub (p q : List (List ℚ)) (t : ℝ) :
    evalQP1 (subQP p q) t = evalQP1 p t - evalQP1 q t := by
  rw [subQP, evalQP1_add, evalQP1_scale]; norm_num; ring

private lemma evalQP1_mul (p q : List (List ℚ)) (t : ℝ) :
    evalQP1 (mulQP1 p q) t = evalQP1 p t * evalQP1 q t := by
  have hm : ∀ (k : ℕ) (a : List ℚ) (q : List (List ℚ)),
      evalQPAux k (q.map (mulPolyQ a)) t = evalPolyQ a t * evalQPAux k q t := by
    intro k a q; induction q generalizing k <;> simp [evalQPAux, evalPolyQ_mul, *]; ring
  have h0 : ∀ p q, evalQPAux 0 (mulQP0 p q) t = evalQPAux 0 p t * evalQPAux 0 q t := by
    intro p q; induction p with
    | nil => simp [mulQP0, evalQPAux]
    | cons a p ih =>
      have hs := evalQPAux_shift 1 (mulQP0 p q) t
      have hps := evalQPAux_shift 1 p t
      simp only [mulQP0, evalQPAux, evalQPAux_add, hm, evalPolyQ] at ih ⊢
      rw [hs, hps, ih]; simp; ring
  have hexp : Real.exp ((2 : ℕ) * t) = Real.exp ((1 : ℕ) * t) * Real.exp ((1 : ℕ) * t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : evalQPAux 2 (mulQP0 p q) t = evalQPAux 1 p t * evalQPAux 1 q t := by
    rw [evalQPAux_shift 2, evalQPAux_shift 1 p, evalQPAux_shift 1 q, h0, hexp]; ring
  simpa [evalQP1, mulQP1, evalQPAux, evalPolyQ] using h2

private lemma hasDerivAt_evalQP1 (p : List (List ℚ)) (t : ℝ) :
    HasDerivAt (evalQP1 p) (evalQP1 (derivQP1 p) t) t := by
  have h : ∀ (k : ℕ) (p : List (List ℚ)),
      HasDerivAt (evalQPAux k p) (evalQPAux k (derivQPAux k p) t) t := by
    intro k p; induction p generalizing k with
    | nil => simp [evalQPAux, derivQPAux, hasDerivAt_const]
    | cons a ps ih =>
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp ((k : ℝ) * s))
          ((k : ℝ) * Real.exp ((k : ℝ) * t)) t :=
        ((Real.hasDerivAt_exp ((k : ℝ) * t)).comp t
          ((hasDerivAt_id t).const_mul (k : ℝ))).congr_deriv (by ring)
      change HasDerivAt (fun s ↦ Real.exp ((k : ℝ) * s) * evalPolyQ a s + evalQPAux (k + 1) ps s)
        _ t
      refine ((he.mul (hasDerivAt_evalPolyQ a t)).add (ih (k + 1))).congr_deriv ?_
      simp [evalQPAux, derivQPAux, evalPolyQ_add, evalPolyQ_scale]; ring
  exact h 1 p

private lemma derivPolyQ_solveOneQ (q : List ℚ) :
    derivPolyQ (solveOneQ q) = scalePolyQ (1 / 2) q := by
  have hgen : ∀ (n : ℕ) (p : List ℚ), 1 ≤ n →
      derivPolyQAux n (solveOneQAux n p) = scalePolyQ (1 / 2) p := by
    intro n p hn; induction p generalizing n with
    | nil => rfl
    | cons c cs ih =>
      have hn0 : (n : ℚ) ≠ 0 := by positivity
      simp only [solveOneQAux, derivPolyQAux, scalePolyQ]
      exact congrArg₂ List.cons (by field_simp) (ih (n + 1) (by omega))
  exact hgen 1 q le_rfl

private lemma solveNonOneQ_spec {k : ℚ} (hk : k ≠ 1) (q : List ℚ) (t : ℝ) :
    2 * ((k : ℝ) - 1) * evalPolyQ (solveNonOneQ k q) t +
      2 * evalPolyQ (derivPolyQ (solveNonOneQ k q)) t = evalPolyQ q t := by
  have haux : ∀ (fuel : ℕ) (p : List ℚ), p.length ≤ fuel →
      2 * ((k : ℝ) - 1) * evalPolyQ (solveNonOneQAux fuel k p) t +
        2 * evalPolyQ (derivPolyQ (solveNonOneQAux fuel k p)) t = evalPolyQ p t := by
    intro fuel; induction fuel with
    | zero => intro p hp; cases p <;> simp_all [solveNonOneQAux, evalPolyQ, derivPolyQ]
    | succ f ih =>
      intro p hp; cases p with
      | nil => simp [solveNonOneQAux, evalPolyQ, derivPolyQ]
      | cons a qs =>
        have hih := ih (derivPolyQ (a :: qs))
          (by simp [derivPolyQ, length_derivPolyQAux] at hp ⊢; omega)
        have hderiv : ∀ s : ℝ, evalPolyQ (solveNonOneQAux (f + 1) k (a :: qs)) s =
            (1 / (2 * ((k : ℝ) - 1))) * evalPolyQ (a :: qs) s -
              (1 / ((k : ℝ) - 1)) * evalPolyQ (solveNonOneQAux f k (derivPolyQ (a :: qs))) s := by
          intro s; conv_lhs => rw [solveNonOneQAux]
          rw [evalPolyQ_add, evalPolyQ_scale, evalPolyQ_scale]; push_cast; ring
        have hd_val : evalPolyQ (derivPolyQ (solveNonOneQAux (f + 1) k (a :: qs))) t =
            (1 / (2 * ((k : ℝ) - 1))) * evalPolyQ (derivPolyQ (a :: qs)) t -
              (1 / ((k : ℝ) - 1)) *
                evalPolyQ (derivPolyQ (solveNonOneQAux f k (derivPolyQ (a :: qs)))) t := by
          refine (hasDerivAt_evalPolyQ _ t).unique ?_
          rw [show evalPolyQ (solveNonOneQAux (f + 1) k (a :: qs)) = _ from funext hderiv]
          exact ((hasDerivAt_evalPolyQ _ t).const_mul _).sub
            ((hasDerivAt_evalPolyQ _ t).const_mul _)
        rw [hderiv t, hd_val]
        have hk_r : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
        field_simp; linarith [hih]
  exact haux q.length q le_rfl

private lemma solveP0QP1_spec (q : List (List ℚ)) (t : ℝ) :
    -2 * evalQP1 (solveP0QP1 q) t + 2 * evalQP1 (derivQP1 (solveP0QP1 q)) t = evalQP1 q t := by
  have hgen : ∀ (k : ℕ) (p : List (List ℚ)), 1 ≤ k →
      -2 * evalQPAux k (solveP0QPAux k p) t +
        2 * evalQPAux k (derivQPAux k (solveP0QPAux k p)) t = evalQPAux k p t := by
    intro k p hk; induction p generalizing k with
    | nil => simp [solveP0QPAux, derivQPAux, evalQPAux]
    | cons a ps ih =>
      rcases eq_or_lt_of_le hk with rfl | hgt
      · have hih := ih 2 (by omega)
        simp only [solveP0QPAux, derivQPAux, evalQPAux, evalPolyQ_add, evalPolyQ_scale,
          derivPolyQ_solveOneQ] at hih ⊢
        push_cast; linarith
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hsol := solveNonOneQ_spec (by norm_cast; omega : ((m + 2 : ℕ) : ℚ) ≠ 1) a t
        have hih := ih (m + 3) (by omega)
        simp only [solveP0QPAux, derivQPAux, evalQPAux, evalPolyQ_add,
          evalPolyQ_scale] at hsol hih ⊢
        push_cast at hsol ⊢
        linear_combination Real.exp (((m : ℝ) + 2) * t) * hsol + hih
  exact hgen 1 q le_rfl

private def sumRangeQP (n : ℕ) (f : ℕ → List (List ℚ)) : List (List ℚ) :=
  match n with | 0 => [] | k + 1 => addQP (sumRangeQP k f) (f k)

private lemma evalQP1_sumRangeQP (n : ℕ) (f : ℕ → List (List ℚ)) (t : ℝ) :
    evalQP1 (sumRangeQP n f) t = ∑ k ∈ Finset.range n, evalQP1 (f k) t := by
  induction n with
  | zero => simp [sumRangeQP, evalQP1, evalQPAux]
  | succ k ih => rw [sumRangeQP, evalQP1_add, ih, Finset.sum_range_succ]

private def hatF0QP (m : ℕ) : List (List ℚ) :=
  if m < 2 then [] else [[(-1 : ℚ) ^ m]]

private def hatLoopNextRow (prev : ℕ → ℕ → List (List ℚ)) (k m : ℕ)
    (curRow : List (List (List ℚ))) : List (List ℚ) :=
  let opP0 (p : List (List ℚ)) := subQP (scaleQP 2 (derivQP1 p)) (scaleQP 2 p)
  let t1 := sumRangeQP m fun j' ↦
    let j := j' + 1
    scaleQP (Nat.choose (2 * m) (2 * j) : ℚ)
      (mulQP1 (hatF0QP (j + 1)) (opP0 (curRow.getD (m - j) [])))
  let t2_0 := derivQP1 (prev k m)
  let t2_pos := sumRangeQP m fun j' ↦
    let j := j' + 1
    scaleQP (-(Nat.choose (2 * m) (2 * j) : ℚ))
      (mulQP1 (hatF0QP (j + 1)) (derivQP1 (prev k (m - j))))
  let t3 := prev k (m + 1)
  let t4 := sumRangeQP k fun A' ↦
    let A := A' + 1
    sumRangeQP (m + 1) fun j ↦
      scaleQP (Nat.choose (2 * m) (2 * j) : ℚ)
        (mulQP1 (prev A (j + 1))
          (subQP (opP0 (prev (k + 1 - A) (m - j))) (derivQP1 (prev (k - A) (m - j)))))
  solveP0QP1 (addQP (addQP t1 (addQP t2_0 t2_pos)) (addQP t3 t4))

private def hatLoopLayerRows (prev : ℕ → ℕ → List (List ℚ)) (k : ℕ) :
    ℕ → List (List (List ℚ))
  | 0 => [hatLoopNextRow prev k 0 []]
  | m + 1 => let r := hatLoopLayerRows prev k m; r ++ [hatLoopNextRow prev k (m + 1) r]

private lemma hatLoopLayerRows_length (prev : ℕ → ℕ → List (List ℚ)) (k m : ℕ) :
    (hatLoopLayerRows prev k m).length = m + 1 := by
  induction m <;> simp [hatLoopLayerRows, *]

private lemma hatLoopLayerRows_getD (prev : ℕ → ℕ → List (List ℚ)) (k : ℕ) {m j : ℕ}
    (hj : j ≤ m) :
    (hatLoopLayerRows prev k m).getD j [] = (hatLoopLayerRows prev k j).getD j [] := by
  induction m with
  | zero =>
    have h0 : j = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rfl
    · have hlen : j < (hatLoopLayerRows prev k m).length := by rw [hatLoopLayerRows_length]; omega
      rw [hatLoopLayerRows, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
        ← List.getD_eq_getElem?_getD]
      exact ih (Nat.lt_succ_iff.mp hlt)

private def hatLoopBelow : ℕ → ℕ → ℕ → List (List ℚ)
  | 0, _, m => hatF0QP m
  | k + 1, a, m =>
    if a ≤ k then hatLoopBelow k a m
    else (hatLoopLayerRows (hatLoopBelow k) k m).getD m []

private def hatLoopQP (L m : ℕ) : List (List ℚ) := hatLoopBelow L L m

private lemma hatLoopBelow_of_le {k a m : ℕ} (ha : a ≤ k) :
    hatLoopBelow k a m = hatLoopQP a m := by
  induction k with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le ha with hlt | rfl
    · have hle : a ≤ k := Nat.lt_succ_iff.mp hlt; simp [hatLoopBelow, hle, ih hle]
    · rfl

private lemma hatLoopQP_succ (k m : ℕ) :
    hatLoopQP (k + 1) m =
      hatLoopNextRow (hatLoopBelow k) k m (hatLoopLayerRows (hatLoopBelow k) k (m - 1)) := by
  cases m with
  | zero =>
    change (if k + 1 ≤ k then hatLoopBelow k (k + 1) 0
      else (hatLoopLayerRows (hatLoopBelow k) k 0).getD 0 []) = _
    simp [hatLoopLayerRows, hatLoopNextRow, sumRangeQP]
  | succ m =>
    change (if k + 1 ≤ k then hatLoopBelow k (k + 1) (m + 1)
      else (hatLoopLayerRows (hatLoopBelow k) k (m + 1)).getD (m + 1) []) = _
    simp only [Nat.not_succ_le_self, ↓reduceIte, hatLoopLayerRows]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hatLoopLayerRows_length]),
      hatLoopLayerRows_length, Nat.sub_self]; rfl

/-- Exact `2m`-th `x`-derivative at `x = 0` of the quadratic-subtracted `L`-loop coefficient
`F_L(x, t)` under the minimal-subtraction scheme `\eqref{eq:rencondhat}`. -/
noncomputable def hatLoopEvenDeriv (m L : ℕ) (t : ℝ) : ℝ := evalQP1 (hatLoopQP L m) t

private lemma hatLoopEvenDeriv_eq (m L : ℕ) (t : ℝ) :
    hatLoopEvenDeriv m L t = evalQP1 (hatLoopQP L m) t := by rw [hatLoopEvenDeriv]

/-- Tree-level (`L = 0`) value `F_0^{(2m)}(0, t)` of `hatLoopEvenDeriv`. -/
theorem hatLoopEvenDeriv_zero (m : ℕ) (t : ℝ) :
    hatLoopEvenDeriv m 0 t = if m < 2 then 0 else (-1 : ℝ) ^ m * Real.exp t := by
  rw [hatLoopEvenDeriv_eq, hatLoopQP, hatLoopBelow, hatF0QP]
  split_ifs <;> simp [evalQP1, evalQPAux, evalPolyQ]; ring

/-- Exact `n`-th `x`-derivative at `x = 0` of `F_L(x, t)` (vanishing for odd `n`). -/
noncomputable def hatLoopDeriv (n L : ℕ) (t : ℝ) : ℝ :=
  if Even n then hatLoopEvenDeriv (n / 2) L t else 0

/-- Unfolding equality for `hatLoopDeriv`. -/
theorem hatLoopDeriv_def :
    hatLoopDeriv = fun n L t ↦ if Even n then hatLoopEvenDeriv (n / 2) L t else 0 := by
  funext n L t; rw [hatLoopDeriv]

/-- Pointwise evaluation formula for `hatLoopDeriv`. -/
@[simp, grind =] theorem hatLoopDeriv_apply (n L : ℕ) (t : ℝ) :
    hatLoopDeriv n L t = if Even n then hatLoopEvenDeriv (n / 2) L t else 0 := by
  rw [hatLoopDeriv]

/-- Smooth `t`-differentiability of `hatLoopEvenDeriv m L`. -/
theorem differentiable_hatLoopEvenDeriv (m L : ℕ) :
    Differentiable ℝ (hatLoopEvenDeriv m L) := fun t ↦ by
  rw [show hatLoopEvenDeriv m L = evalQP1 (hatLoopQP L m) from funext (hatLoopEvenDeriv_eq m L)]
  exact (hasDerivAt_evalQP1 (hatLoopQP L m) t).differentiableAt

private noncomputable def polyQToPolynomial : List ℚ → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℝ) + Polynomial.X * polyQToPolynomial cs

private lemma eval_polyQToPolynomial (p : List ℚ) (t : ℝ) :
    (polyQToPolynomial p).eval t = evalPolyQ p t := by
  induction p with
  | nil => simp [polyQToPolynomial, evalPolyQ]
  | cons c cs ih => simp [polyQToPolynomial, evalPolyQ, ih]

private lemma tendsto_pow_mul_exp_atBot (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.exp t) atBot (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_neg_atBot_atTop
  rw [show (fun t : ℝ ↦ t ^ n * Real.exp t) =
    fun t ↦ (-1 : ℝ) ^ n * ((-t) ^ n * Real.exp (-(-t))) by
    ext t; rw [neg_neg, ← mul_assoc, ← mul_pow]; simp]
  simpa using h.const_mul ((-1 : ℝ) ^ n)

private lemma tendsto_pow_mul_exp_mul_evalPolyQ (q : List ℚ) :
    ∀ n : ℕ, Tendsto (fun t : ℝ ↦ t ^ n * Real.exp t * evalPolyQ q t) atBot (𝓝 0) := by
  induction q with
  | nil => intro n; simp [evalPolyQ]
  | cons c cs ih =>
    intro n
    rw [show (fun t : ℝ ↦ t ^ n * Real.exp t * evalPolyQ (c :: cs) t) =
      fun t ↦ t ^ n * Real.exp t * (c : ℝ) + t ^ (n + 1) * Real.exp t * evalPolyQ cs t by
      ext t; simp [evalPolyQ, pow_succ]; ring]
    simpa using ((tendsto_pow_mul_exp_atBot n).mul_const (c : ℝ)).add (ih (n + 1))

private lemma tendsto_evalQPAux_atBot : ∀ (k : ℕ) (ps : List (List ℚ)),
    1 ≤ k → Tendsto (fun t ↦ evalQPAux k ps t) atBot (𝓝 0)
  | _, [], _ => by simp [evalQPAux]
  | k, a :: ps, hk => by
    have he : Tendsto (fun t : ℝ ↦ Real.exp (((k - 1 : ℕ) : ℝ) * t)) atBot
        (𝓝 (if k - 1 = 0 then 1 else 0)) := by
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
      · simp [h0]
      · simp only [hpos.ne', ↓reduceIte]
        exact Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < (k - 1 : ℕ)))
    have ha : Tendsto (fun t : ℝ ↦ Real.exp t * evalPolyQ a t) atBot (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_mul_evalPolyQ a 0
    have hterm : Tendsto (fun t : ℝ ↦ Real.exp ((k : ℝ) * t) * evalPolyQ a t) atBot (𝓝 0) := by
      rw [show (fun t : ℝ ↦ Real.exp ((k : ℝ) * t) * evalPolyQ a t) =
        fun t ↦ Real.exp (((k - 1 : ℕ) : ℝ) * t) * (Real.exp t * evalPolyQ a t) by
        ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2
        rw [Nat.cast_sub hk]; push_cast; ring]
      simpa using he.mul ha
    simpa [evalQPAux] using hterm.add (tendsto_evalQPAux_atBot (k + 1) ps (by omega))

/-- Minimal-subtraction / no-2-valent-vertex scheme choice `\eqref{eq:rencondhat}`:
for all `L ≥ 1` and `m`, `F_L^{(2m)}(0, log α) / α` equals a polynomial `Q(log α)` with
`Q(0) = 0` plus higher-order terms vanishing as `α → 0⁺`. -/
theorem hatLoopEvenDeriv_scheme_choice (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ Q : Polynomial ℝ, Q.eval 0 = 0 ∧
      Tendsto (fun α : ℝ ↦ hatLoopEvenDeriv m L (Real.log α) / α - Q.eval (Real.log α))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
  let p1 : List ℚ := (hatLoopQP (k + 1) m).headD []
  refine ⟨polyQToPolynomial p1, ?_, ?_⟩
  · have hp0 : match p1 with | [] => True | c0 :: _ => c0 = 0 := by
      dsimp [p1]; rw [hatLoopQP_succ, hatLoopNextRow]
      cases addQP _ _ <;> simp [solveP0QP1, solveP0QPAux, solveOneQ]
    cases hp : p1 with
    | nil => simp [polyQToPolynomial]
    | cons c0 _ =>
      have hc0 : c0 = 0 := by simpa [hp] using hp0
      simp [polyQToPolynomial, hc0]
  · have hrem := tendsto_evalQPAux_atBot 1 ((hatLoopQP (k + 1) m).drop 1) le_rfl
    have hev : (fun α : ℝ ↦
          hatLoopEvenDeriv m (k + 1) (Real.log α) / α - (polyQToPolynomial p1).eval (Real.log α))
        =ᶠ[𝓝[>] 0] fun α : ℝ ↦ evalQPAux 1 ((hatLoopQP (k + 1) m).drop 1) (Real.log α) := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [hatLoopEvenDeriv_eq, eval_polyQToPolynomial]
      have hdecomp : ∀ t : ℝ, evalQP1 (hatLoopQP (k + 1) m) t =
          Real.exp t * evalPolyQ p1 t +
            Real.exp t * evalQPAux 1 ((hatLoopQP (k + 1) m).drop 1) t := by
        intro t
        have hdrop : evalQPAux 2 ((hatLoopQP (k + 1) m).drop 1) t =
            Real.exp t * evalQPAux 1 ((hatLoopQP (k + 1) m).drop 1) t := by
          rw [evalQPAux_shift 2, evalQPAux_shift 1, ← mul_assoc, ← Real.exp_add]; congr 2; ring
        cases hqp : hatLoopQP (k + 1) m with
        | nil => simp [p1, hqp, evalQP1, evalQPAux, evalPolyQ]
        | cons a1 rest =>
          have hp1_eq : p1 = a1 := by simp [p1, hqp]
          have hdrop' : evalQPAux 2 rest t = Real.exp t * evalQPAux 1 rest t := by
            simpa [hqp] using hdrop
          simp [evalQP1, evalQPAux, hp1_eq, hdrop']
      rw [hdecomp (Real.log α), Real.exp_log hα]; field_simp [hα.ne']; ring
    exact (hrem.comp Real.tendsto_log_nhdsGT_zero).congr' hev.symm

private lemma sum_range_shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.Ico 1 (n + 1), f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, ← Finset.sum_Ico_succ_top (Nat.succ_pos n)]

/-- Exact `L`-loop ODE recurrence at `x = 0` (`2m`-th `x`-derivative of `\eqref{eq:trloopas}`). -/
theorem hatLoopEvenDeriv_satisfies_leibniz_ode (m : ℕ) {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
        (if j = 0 then (1 : ℝ) else -hatLoopEvenDeriv (j + 1) 0 t) *
        ((-2 * hatLoopEvenDeriv (m - j) L t + 2 * deriv (hatLoopEvenDeriv (m - j) L) t) -
          deriv (hatLoopEvenDeriv (m - j) (L - 1)) t) =
      hatLoopEvenDeriv (m + 1) (L - 1) t +
        ∑ A ∈ Finset.Ico 1 L, ∑ j ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * j) : ℝ) * hatLoopEvenDeriv (j + 1) A t *
            ((-2 * hatLoopEvenDeriv (m - j) (L - A) t +
              2 * deriv (hatLoopEvenDeriv (m - j) (L - A)) t) -
              deriv (hatLoopEvenDeriv (m - j) (L - A - 1)) t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
  let P0 := fun n l s ↦ -2 * hatLoopEvenDeriv n l s + 2 * deriv (hatLoopEvenDeriv n l) s
  let M0 := fun j s ↦ if j = 0 then (1 : ℝ) else -hatLoopEvenDeriv (j + 1) 0 s
  have hderiv_eq : ∀ n l s,
      deriv (hatLoopEvenDeriv n l) s = evalQP1 (derivQP1 (hatLoopQP l n)) s := fun n l s ↦ by
    rw [show hatLoopEvenDeriv n l = evalQP1 (hatLoopQP l n) from funext (hatLoopEvenDeriv_eq n l)]
    exact (hasDerivAt_evalQP1 (hatLoopQP l n) s).deriv
  have hbelow : ∀ a j, a ≤ k → evalQP1 (hatLoopBelow k a j) t = hatLoopEvenDeriv j a t ∧
      evalQP1 (derivQP1 (hatLoopBelow k a j)) t = deriv (hatLoopEvenDeriv j a) t := fun a j ha ↦ by
    rw [hatLoopBelow_of_le ha, hatLoopEvenDeriv_eq, hderiv_eq]; exact ⟨rfl, rfl⟩
  have hrow_eq : ∀ j, j < m →
      evalQP1 ((hatLoopLayerRows (hatLoopBelow k) k (m - 1)).getD j []) t =
        hatLoopEvenDeriv j (k + 1) t ∧
      evalQP1 (derivQP1 ((hatLoopLayerRows (hatLoopBelow k) k (m - 1)).getD j [])) t =
        deriv (hatLoopEvenDeriv j (k + 1)) t := fun j hj ↦ by
    have hget : (hatLoopLayerRows (hatLoopBelow k) k (m - 1)).getD j [] = hatLoopQP (k + 1) j := by
      rw [hatLoopLayerRows_getD (hatLoopBelow k) k (by omega), hatLoopQP, hatLoopBelow]; simp
    rw [hget, hatLoopEvenDeriv_eq, hderiv_eq]; exact ⟨rfl, rfl⟩
  have hf0 : ∀ n, evalQP1 (hatF0QP n) t = hatLoopEvenDeriv n 0 t := fun n ↦ by
    rw [hatLoopEvenDeriv_eq, hatLoopQP, hatLoopBelow]
  let opP0 := fun p ↦ subQP (scaleQP 2 (derivQP1 p)) (scaleQP 2 p)
  let t1 := sumRangeQP m fun j' ↦ scaleQP (Nat.choose (2 * m) (2 * (j' + 1)) : ℚ)
    (mulQP1 (hatF0QP (j' + 1 + 1)) (opP0 ((hatLoopLayerRows (hatLoopBelow k) k (m - 1)).getD
      (m - (j' + 1)) [])))
  let t2 := addQP (derivQP1 (hatLoopBelow k k m)) (sumRangeQP m fun j' ↦
    scaleQP (-(Nat.choose (2 * m) (2 * (j' + 1)) : ℚ))
      (mulQP1 (hatF0QP (j' + 1 + 1)) (derivQP1 (hatLoopBelow k k (m - (j' + 1))))))
  let t4 := sumRangeQP k fun A' ↦ sumRangeQP (m + 1) fun j ↦
    scaleQP (Nat.choose (2 * m) (2 * j) : ℚ) (mulQP1 (hatLoopBelow k (A' + 1) (j + 1))
      (subQP (opP0 (hatLoopBelow k (k + 1 - (A' + 1)) (m - j)))
        (derivQP1 (hatLoopBelow k (k - (A' + 1)) (m - j)))))
  have hsolve : P0 m (k + 1) t =
      evalQP1 t1 t + evalQP1 t2 t + evalQP1 (hatLoopBelow k k (m + 1)) t + evalQP1 t4 t := by
    have h0 := solveP0QP1_spec (addQP (addQP t1 t2) (addQP (hatLoopBelow k k (m + 1)) t4)) t
    rw [← hatLoopNextRow, ← hatLoopQP_succ, ← hatLoopEvenDeriv_eq, ← hderiv_eq] at h0
    rw [evalQP1_add, evalQP1_add, evalQP1_add, evalQP1_add] at h0
    dsimp [P0, t2]; rw [evalQP1_add]; linarith
  have ht1 : evalQP1 t1 t = ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
      hatLoopEvenDeriv (j + 1) 0 t * P0 (m - j) (k + 1) t := by
    dsimp [t1]; rw [evalQP1_sumRangeQP, ← sum_range_shift]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hj_lt : m - (j' + 1) < m := by rw [Finset.mem_range] at hj'; omega
    dsimp [opP0, P0]
    rw [evalQP1_scale, evalQP1_mul, evalQP1_sub, evalQP1_scale, evalQP1_scale, hf0,
      (hrow_eq _ hj_lt).1, (hrow_eq _ hj_lt).2]; push_cast; ring
  have ht2 : evalQP1 t2 t = deriv (hatLoopEvenDeriv m k) t -
      ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
        hatLoopEvenDeriv (j + 1) 0 t * deriv (hatLoopEvenDeriv (m - j) k) t := by
    dsimp [t2]
    rw [evalQP1_add, (hbelow k m le_rfl).2, evalQP1_sumRangeQP, ← sum_range_shift,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [evalQP1_scale, evalQP1_mul, hf0, (hbelow k (m - (j' + 1)) le_rfl).2]; push_cast; ring
  have ht4 : evalQP1 t4 t = ∑ A ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * j) : ℝ) * hatLoopEvenDeriv (j + 1) A t *
        (P0 (m - j) (k + 1 - A) t - deriv (hatLoopEvenDeriv (m - j) (k + 1 - A - 1)) t) := by
    dsimp [t4]; rw [evalQP1_sumRangeQP, ← sum_range_shift]
    refine Finset.sum_congr rfl fun A' hA' ↦ ?_
    have hA_le : A' + 1 ≤ k := by rw [Finset.mem_range] at hA'; omega
    rw [evalQP1_sumRangeQP]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkA : k + 1 - (A' + 1) - 1 = k - (A' + 1) := by omega
    dsimp [opP0, P0]
    rw [evalQP1_scale, evalQP1_mul, evalQP1_sub, evalQP1_sub, evalQP1_scale, evalQP1_scale,
      (hbelow _ _ hA_le).1, (hbelow _ _ (by omega)).1, (hbelow _ _ (by omega)).2,
      (hbelow _ _ (by omega)).2, hkA]; push_cast; ring
  have hlhs : ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * M0 j t *
      (P0 (m - j) (k + 1) t - deriv (hatLoopEvenDeriv (m - j) k) t) =
      (P0 m (k + 1) t - deriv (hatLoopEvenDeriv m k) t) -
        ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
          hatLoopEvenDeriv (j + 1) 0 t *
          (P0 (m - j) (k + 1) t - deriv (hatLoopEvenDeriv (m - j) k) t) := by
    have hneg : ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * M0 j t *
        (P0 (m - j) (k + 1) t - deriv (hatLoopEvenDeriv (m - j) k) t) =
        -∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
          hatLoopEvenDeriv (j + 1) 0 t *
          (P0 (m - j) (k + 1) t - deriv (hatLoopEvenDeriv (m - j) k) t) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
      simp only [M0, ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h))]; ring
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), hneg]
    simp [M0]; ring
  have hsplit : ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
      hatLoopEvenDeriv (j + 1) 0 t *
      (P0 (m - j) (k + 1) t - deriv (hatLoopEvenDeriv (m - j) k) t) =
      (∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
        hatLoopEvenDeriv (j + 1) 0 t * P0 (m - j) (k + 1) t) -
      ∑ j ∈ Finset.Ico 1 (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
        hatLoopEvenDeriv (j + 1) 0 t * deriv (hatLoopEvenDeriv (m - j) k) t := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * M0 j t *
      (P0 (m - j) (k + 1) t - deriv (hatLoopEvenDeriv (m - j) k) t) =
    hatLoopEvenDeriv (m + 1) k t + ∑ A ∈ Finset.Ico 1 (k + 1), ∑ j ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * j) : ℝ) * hatLoopEvenDeriv (j + 1) A t *
        (P0 (m - j) (k + 1 - A) t - deriv (hatLoopEvenDeriv (m - j) (k + 1 - A - 1)) t)
  rw [hlhs, hsplit, hsolve, ht1, ht2, (hbelow k (m + 1) le_rfl).1, ht4]; ring

/-- Explicit Taylor derivatives `∂_x^n F_0(0, t)` at `x = 0` for `n = 0, 2, 4`. -/
theorem iteratedDeriv_hatF0_zero (t : ℝ) :
    iteratedDeriv 0 (fun x ↦ hatF0 x t) 0 = 0 ∧
      iteratedDeriv 2 (fun x ↦ hatF0 x t) 0 = 0 ∧
      iteratedDeriv 4 (fun x ↦ hatF0 x t) 0 = Real.exp t := by
  let f1 : ℝ → ℝ := fun y ↦ -Real.exp t * (Real.sin y - y)
  let f2 : ℝ → ℝ := fun y ↦ -Real.exp t * (Real.cos y - 1)
  let f3 : ℝ → ℝ := fun y ↦ Real.exp t * Real.sin y
  let f4 : ℝ → ℝ := fun y ↦ Real.exp t * Real.cos y
  have hd0 : deriv (fun y ↦ hatF0 y t) = f1 := funext fun y ↦ (hasDerivAt_hatF0_x y t).deriv
  have hd1 : deriv f1 = f2 := funext fun y ↦
    ((((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).const_mul (-Real.exp t)).congr_deriv
      (by ring)).deriv
  have hd2 : deriv f2 = f3 := funext fun y ↦
    ((((Real.hasDerivAt_cos y).sub (hasDerivAt_const y 1)).const_mul (-Real.exp t)).congr_deriv
      (by ring)).deriv
  have hd3 : deriv f3 = f4 := funext fun y ↦ ((Real.hasDerivAt_sin y).const_mul (Real.exp t)).deriv
  refine ⟨by simp [hatF0_apply], ?_, ?_⟩
  · rw [iteratedDeriv_succ', hd0, iteratedDeriv_one, hd1]; simp [f2]
  · rw [iteratedDeriv_succ', hd0, iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2,
      iteratedDeriv_one, hd3]; simp [f4]

private lemma iteratedDeriv_succ_of_Ioo {f g : ℝ → ℝ} (n : ℕ)
    (h : ∀ y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt f (g y) y) :
    iteratedDeriv (n + 1) f 0 = iteratedDeriv n g 0 := by
  have hU : Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hd : deriv f =ᶠ[𝓝 0] g := Eventually.mono hU fun y hy ↦ (h y hy).deriv
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n]

/-- Explicit Taylor derivatives `∂_x^n F_1(0, 0)` at `x = 0, t = 0` for `n = 0, 1, 2, 3, 4`. -/
theorem iteratedDeriv_hatF1_zero :
    iteratedDeriv 0 (fun x ↦ hatF1 x 0) 0 = 0 ∧
      iteratedDeriv 1 (fun x ↦ hatF1 x 0) 0 = 0 ∧
      iteratedDeriv 2 (fun x ↦ hatF1 x 0) 0 = 0 ∧
      iteratedDeriv 3 (fun x ↦ hatF1 x 0) 0 = 0 ∧
      iteratedDeriv 4 (fun x ↦ hatF1 x 0) 0 = 3 := by
  let g0 : ℝ → ℝ := fun y ↦ hatF1 y 0
  let g1 : ℝ → ℝ := fun y ↦
    -Real.sin y / 2 * Real.log (Real.cos y) + (Real.sin y / Real.cos y - Real.sin y) / 2
  let g2 : ℝ → ℝ := fun y ↦
    -Real.cos y / 2 * Real.log (Real.cos y) +
      (Real.cos y ^ 2)⁻¹ / 2 + (Real.cos y)⁻¹ / 2 - Real.cos y
  let g3 : ℝ → ℝ := fun y ↦
    Real.sin y / 2 * Real.log (Real.cos y) + 3 / 2 * Real.sin y +
      Real.sin y * (Real.cos y ^ 2)⁻¹ / 2 + Real.sin y * (Real.cos y ^ 3)⁻¹
  have hd01 : ∀ y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt g0 (g1 y) y := by
    intro y hy
    have hc := (Real.cos_pos_of_mem_Ioo hy).ne'
    have hg0_eq : g0 = fun z ↦ -((1 - Real.cos z) / 2) * Real.log (Real.cos z) := by
      ext z; simp [g0, hatF1_apply, instantonMassM_apply]
    have ha : HasDerivAt (fun z ↦ -((1 - Real.cos z) / 2)) (-Real.sin y / 2) y :=
      ((((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).div_const 2).neg).congr_deriv
        (by ring)
    rw [hg0_eq]; refine (ha.mul ((Real.hasDerivAt_cos y).log hc)).congr_deriv ?_
    dsimp [g1]; field_simp [hc]
  have hd12 : ∀ y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt g1 (g2 y) y := by
    intro y hy
    have hc := (Real.cos_pos_of_mem_Ioo hy).ne'
    have ha : HasDerivAt (fun z ↦ -Real.sin z / 2 * Real.log (Real.cos z))
        (-Real.cos y / 2 * Real.log (Real.cos y) + Real.sin y ^ 2 / (2 * Real.cos y)) y := by
      refine ((((Real.hasDerivAt_sin y).neg.div_const 2).mul
        ((Real.hasDerivAt_cos y).log hc)).congr_deriv ?_)
      simp only [Pi.neg_apply]; field_simp [hc]
    have htan : HasDerivAt (fun z ↦ Real.sin z / Real.cos z) ((Real.cos y ^ 2)⁻¹) y := by
      refine ((Real.hasDerivAt_sin y).div (Real.hasDerivAt_cos y) hc).congr_deriv ?_
      have hid := Real.cos_sq_add_sin_sq y
      field_simp [hc]; linarith [hid]
    have hb : HasDerivAt (fun z ↦ (Real.sin z / Real.cos z - Real.sin z) / 2)
        (((Real.cos y ^ 2)⁻¹ - Real.cos y) / 2) y := (htan.sub (Real.hasDerivAt_sin y)).div_const 2
    refine (ha.add hb).congr_deriv ?_
    dsimp [g2]; rw [Real.sin_sq]; field_simp [hc]; ring
  have hd23 : ∀ y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt g2 (g3 y) y := by
    intro y hy
    have hc := (Real.cos_pos_of_mem_Ioo hy).ne'
    have ha : HasDerivAt (fun z ↦ -Real.cos z / 2 * Real.log (Real.cos z))
        (Real.sin y / 2 * Real.log (Real.cos y) + Real.sin y / 2) y := by
      refine ((((Real.hasDerivAt_cos y).neg.div_const 2).mul
        ((Real.hasDerivAt_cos y).log hc)).congr_deriv ?_)
      simp only [Pi.neg_apply]; field_simp [hc]
    have hb : HasDerivAt (fun z ↦ (Real.cos z ^ 2)⁻¹ / 2)
        (Real.sin y * (Real.cos y ^ 3)⁻¹) y := by
      refine ((((Real.hasDerivAt_cos y).pow 2).inv (pow_ne_zero 2 hc)).div_const 2).congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; field_simp [hc]
    have hc1 : HasDerivAt (fun z ↦ (Real.cos z)⁻¹ / 2) (Real.sin y * (Real.cos y ^ 2)⁻¹ / 2) y :=
      (((Real.hasDerivAt_cos y).inv hc).div_const 2).congr_deriv (by field_simp [hc])
    exact (((ha.add hb).add hc1).sub (Real.hasDerivAt_cos y)).congr_deriv (by dsimp [g3]; ring)
  have hd34 : HasDerivAt g3 3 0 := by
    have ha := ((Real.hasDerivAt_sin 0).div_const 2).mul ((Real.hasDerivAt_cos 0).log (by norm_num))
    have hb := (Real.hasDerivAt_sin 0).const_mul (3 / 2 : ℝ)
    have hc2 := ((Real.hasDerivAt_sin 0).mul (((Real.hasDerivAt_cos 0).pow 2).inv
      (by norm_num))).div_const 2
    have hc3 := (Real.hasDerivAt_sin 0).mul (((Real.hasDerivAt_cos 0).pow 3).inv (by norm_num))
    refine (((ha.add hb).add hc2).add hc3).congr_deriv ?_
    simp; norm_num
  have h1 : iteratedDeriv 1 g0 0 = 0 := by rw [iteratedDeriv_succ_of_Ioo 0 hd01]; simp [g1]
  have h2 : iteratedDeriv 2 g0 0 = 0 := by
    rw [iteratedDeriv_succ_of_Ioo 1 hd01, iteratedDeriv_succ_of_Ioo 0 hd12]; simp [g2]; norm_num
  have h3 : iteratedDeriv 3 g0 0 = 0 := by
    rw [iteratedDeriv_succ_of_Ioo 2 hd01, iteratedDeriv_succ_of_Ioo 1 hd12,
      iteratedDeriv_succ_of_Ioo 0 hd23]; simp [g3]
  have h4 : iteratedDeriv 4 g0 0 = 3 := by
    rw [iteratedDeriv_succ_of_Ioo 3 hd01, iteratedDeriv_succ_of_Ioo 2 hd12,
      iteratedDeriv_succ_of_Ioo 1 hd23, iteratedDeriv_one]
    exact hd34.deriv
  exact ⟨by simp [hatF1_apply], h1, h2, h3, h4⟩

private abbrev Q0 := ℤ × ℕ

private def q0Rat (x : Q0) : ℚ := (x.1 : ℚ) / ((x.2 + 1 : ℕ) : ℚ)

private lemma q0Rat_eq_div {x : Q0} {a b : ℤ} (hb : b ≠ 0)
    (h : x.1 * b = a * ((x.2 + 1 : ℕ) : ℤ)) : q0Rat x = (a : ℚ) / (b : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hd : ((x.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [q0Rat, div_eq_div_iff hd hb']; exact_mod_cast h

private def gcdF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, a, 0 => a
  | f + 1, a, b => gcdF f b (a % b)

private def normQ0 (n : ℤ) (d : ℕ) : Q0 :=
  if n = 0 then (0, 0) else
  let g := gcdF 32 n.natAbs (d + 1)
  if 1 < g ∧ g ∣ n.natAbs ∧ g ∣ d + 1 then (n / (g : ℤ), (d + 1) / g - 1) else (n, d)

private lemma q0Rat_normQ0 (n : ℤ) (d : ℕ) :
    q0Rat (normQ0 n d) = (n : ℚ) / ((d + 1 : ℕ) : ℚ) := by
  dsimp [normQ0, q0Rat]; split_ifs with h0 h
  · simp [h0]
  · obtain ⟨hg1, hgn, hgd⟩ := h
    let g := gcdF 32 n.natAbs (d + 1)
    have hgn' : (g : ℤ) ∣ n := Int.natCast_dvd.mpr hgn
    have hg0 : (g : ℚ) ≠ 0 := by dsimp [g]; positivity
    have hle : g ≤ d + 1 := Nat.le_of_dvd (Nat.succ_pos d) hgd
    have hsub : (d + 1) / g - 1 + 1 = (d + 1) / g :=
      Nat.sub_add_cancel (Nat.div_pos hle (by omega))
    change ((n / (g : ℤ) : ℤ) : ℚ) / (((d + 1) / g - 1 + 1 : ℕ) : ℚ) =
      (n : ℚ) / ((d + 1 : ℕ) : ℚ)
    rw [hsub]
    have hn_eq : (n : ℚ) = ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) := by
      exact_mod_cast (Int.ediv_mul_cancel hgn').symm
    have hd_eq : ((d + 1 : ℕ) : ℚ) = (((d + 1) / g : ℕ) : ℚ) * (g : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hgd).symm
    rw [hn_eq, hd_eq]; field_simp [hg0]
  · rfl

private def ofIntQ0 (z : ℤ) : Q0 := (z, 0)

private lemma q0Rat_ofIntQ0 (z : ℤ) : q0Rat (ofIntQ0 z) = (z : ℚ) := by simp [ofIntQ0, q0Rat]

private def addQ0 (a b : Q0) : Q0 :=
  normQ0 (a.1 * ((b.2 + 1 : ℕ) : ℤ) + b.1 * ((a.2 + 1 : ℕ) : ℤ)) ((a.2 + 1) * (b.2 + 1) - 1)

private lemma q0Rat_addQ0 (a b : Q0) : q0Rat (addQ0 a b) = q0Rat a + q0Rat b := by
  have hpos : 1 ≤ (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [addQ0, q0Rat_normQ0, Nat.sub_add_cancel hpos, q0Rat, q0Rat]
  have ha : ((a.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((b.2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast; field_simp [ha, hb]

private def mulQ0 (a b : Q0) : Q0 := normQ0 (a.1 * b.1) ((a.2 + 1) * (b.2 + 1) - 1)

private lemma q0Rat_mulQ0 (a b : Q0) : q0Rat (mulQ0 a b) = q0Rat a * q0Rat b := by
  have hpos : 1 ≤ (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [mulQ0, q0Rat_normQ0, Nat.sub_add_cancel hpos, q0Rat, q0Rat]
  push_cast; field_simp

private def divIntQ0 (a : Q0) (k : ℤ) : Q0 :=
  if k = 0 then (0, 0)
  else if 0 < k then normQ0 a.1 ((a.2 + 1) * k.natAbs - 1)
  else normQ0 (-a.1) ((a.2 + 1) * k.natAbs - 1)

private lemma q0Rat_divIntQ0 (a : Q0) (k : ℤ) : q0Rat (divIntQ0 a k) = q0Rat a / (k : ℚ) := by
  dsimp [divIntQ0]; split_ifs with hk0 hkpos
  · simp [hk0, q0Rat]
  · have hpos : 1 ≤ (a.2 + 1) * k.natAbs :=
      Nat.mul_pos (Nat.succ_pos _) (Int.natAbs_pos.mpr hk0)
    have hkn : (k.natAbs : ℚ) = (k : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hkpos.le]
    rw [q0Rat_normQ0, Nat.sub_add_cancel hpos, q0Rat, Nat.cast_mul, hkn]
    push_cast; field_simp
  · have hkneg : k < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk0
    have hpos : 1 ≤ (a.2 + 1) * k.natAbs :=
      Nat.mul_pos (Nat.succ_pos _) (Int.natAbs_pos.mpr hk0)
    have hkn : (k.natAbs : ℚ) = -(k : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hkneg.le, Int.cast_neg]
    rw [q0Rat_normQ0, Nat.sub_add_cancel hpos, q0Rat, Nat.cast_mul, hkn]
    push_cast; field_simp

private def addPolyQ0 : List Q0 → List Q0 → List Q0
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addQ0 a b :: addPolyQ0 p q

private def scalePolyQ0 (c : Q0) : List Q0 → List Q0
  | [] => []
  | a :: p => mulQ0 c a :: scalePolyQ0 c p

private def mulPolyQ0 : List Q0 → List Q0 → List Q0
  | [], _ => []
  | a :: p, q => addPolyQ0 (scalePolyQ0 a q) ((0, 0) :: mulPolyQ0 p q)

private def derivPolyQAux0 : ℕ → List Q0 → List Q0
  | _, [] => []
  | n, c :: cs => mulQ0 (ofIntQ0 n) c :: derivPolyQAux0 (n + 1) cs

private def derivPolyQ0 : List Q0 → List Q0
  | [] => []
  | _ :: cs => derivPolyQAux0 1 cs

private def solveOneQAux0 : ℕ → List Q0 → List Q0
  | _, [] => []
  | n, c :: cs => divIntQ0 c (2 * (n : ℤ)) :: solveOneQAux0 (n + 1) cs

private def solveOneQ0 (q : List Q0) : List Q0 := (0, 0) :: solveOneQAux0 1 q

private def solveNonOneQAux0 : ℕ → ℤ → List Q0 → List Q0
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, k, a :: q =>
    addPolyQ0 (scalePolyQ0 (divIntQ0 (1, 0) (2 * (k - 1))) (a :: q))
      (scalePolyQ0 (divIntQ0 (-1, 0) (k - 1)) (solveNonOneQAux0 fuel k (derivPolyQ0 (a :: q))))

private def solveNonOneQ0 (k : ℤ) (q : List Q0) : List Q0 := solveNonOneQAux0 q.length k q

private def addQP0 : List (List Q0) → List (List Q0) → List (List Q0)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addPolyQ0 a b :: addQP0 p q

private def scaleQP0 (c : Q0) (p : List (List Q0)) : List (List Q0) := p.map (scalePolyQ0 c)

private def subQP0 (p q : List (List Q0)) : List (List Q0) := addQP0 p (scaleQP0 (-1, 0) q)

private def mulQP0_0 : List (List Q0) → List (List Q0) → List (List Q0)
  | [], _ => []
  | a :: p, q => addQP0 (q.map (mulPolyQ0 a)) ([] :: mulQP0_0 p q)

private def mulQP1_0 (p q : List (List Q0)) : List (List Q0) := [] :: mulQP0_0 p q

private def derivQPAux0 : ℕ → List (List Q0) → List (List Q0)
  | _, [] => []
  | k, p :: ps => addPolyQ0 (scalePolyQ0 (ofIntQ0 k) p) (derivPolyQ0 p) :: derivQPAux0 (k + 1) ps

private def derivQP1_0 (p : List (List Q0)) : List (List Q0) := derivQPAux0 1 p

private def solveP0QPAux0 : ℕ → List (List Q0) → List (List Q0)
  | _, [] => []
  | 1, p :: ps => solveOneQ0 p :: solveP0QPAux0 2 ps
  | k, p :: ps => solveNonOneQ0 (k : ℤ) p :: solveP0QPAux0 (k + 1) ps

private def solveP0QP1_0 (p : List (List Q0)) : List (List Q0) := solveP0QPAux0 1 p

private def evalQP0_0 : List (List Q0) → Q0
  | [] => (0, 0)
  | [] :: ps => evalQP0_0 ps
  | (c :: _) :: ps => addQ0 c (evalQP0_0 ps)

private def sumRangeQP0 (n : ℕ) (f : ℕ → List (List Q0)) : List (List Q0) :=
  match n with | 0 => [] | k + 1 => addQP0 (sumRangeQP0 k f) (f k)

private def hatF0QP0 (m : ℕ) : List (List Q0) :=
  if m < 2 then [] else [[ofIntQ0 ((-1 : ℤ) ^ m)]]

private def hatLoopNextRow0 (prev : ℕ → ℕ → List (List Q0)) (k m : ℕ)
    (curRow : List (List (List Q0))) : List (List Q0) :=
  let opP0 (p : List (List Q0)) := subQP0 (scaleQP0 (2, 0) (derivQP1_0 p)) (scaleQP0 (2, 0) p)
  let t1 := sumRangeQP0 m fun j' ↦
    let j := j' + 1
    scaleQP0 (ofIntQ0 (Nat.choose (2 * m) (2 * j)))
      (mulQP1_0 (hatF0QP0 (j + 1)) (opP0 (curRow.getD (m - j) [])))
  let t2_0 := derivQP1_0 (prev k m)
  let t2_pos := sumRangeQP0 m fun j' ↦
    let j := j' + 1
    scaleQP0 (ofIntQ0 (-(Nat.choose (2 * m) (2 * j) : ℤ)))
      (mulQP1_0 (hatF0QP0 (j + 1)) (derivQP1_0 (prev k (m - j))))
  let t3 := prev k (m + 1)
  let t4 := sumRangeQP0 k fun A' ↦
    let A := A' + 1
    sumRangeQP0 (m + 1) fun j ↦
      scaleQP0 (ofIntQ0 (Nat.choose (2 * m) (2 * j)))
        (mulQP1_0 (prev A (j + 1))
          (subQP0 (opP0 (prev (k + 1 - A) (m - j))) (derivQP1_0 (prev (k - A) (m - j)))))
  solveP0QP1_0 (addQP0 (addQP0 t1 (addQP0 t2_0 t2_pos)) (addQP0 t3 t4))

private def hatLoopLayerRows0 (prev : ℕ → ℕ → List (List Q0)) (k : ℕ) :
    ℕ → List (List (List Q0))
  | 0 => [hatLoopNextRow0 prev k 0 []]
  | m + 1 => let r := hatLoopLayerRows0 prev k m; r ++ [hatLoopNextRow0 prev k (m + 1) r]

private def hatLoopBelow0 : ℕ → ℕ → ℕ → List (List Q0)
  | 0, _, m => hatF0QP0 m
  | k + 1, a, m =>
    if a ≤ k then hatLoopBelow0 k a m
    else (hatLoopLayerRows0 (hatLoopBelow0 k) k m).getD m []

private def hatLoopQP0 (L m : ℕ) : List (List Q0) := hatLoopBelow0 L L m

private abbrev mapP (p : List Q0) : List ℚ := p.map q0Rat
private abbrev mapQP (p : List (List Q0)) : List (List ℚ) := p.map mapP

private lemma mapP_add (p q : List Q0) : mapP (addPolyQ0 p q) = addPolyQ (mapP p) (mapP q) := by
  induction p generalizing q with
  | nil => simp [addPolyQ0, addPolyQ, mapP]
  | cons a p ih => cases q <;> simp [addPolyQ0, addPolyQ, q0Rat_addQ0, ih]

private lemma mapP_scale (c : Q0) (p : List Q0) :
    mapP (scalePolyQ0 c p) = scalePolyQ (q0Rat c) (mapP p) := by
  induction p <;> simp [scalePolyQ0, scalePolyQ, q0Rat_mulQ0, *]

private lemma mapP_mul (p q : List Q0) : mapP (mulPolyQ0 p q) = mulPolyQ (mapP p) (mapP q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [mulPolyQ0, mulPolyQ, mapP_add, mapP_scale, ih, show q0Rat (0, 0) = 0 by simp [q0Rat]]

private lemma mapP_derivAux (n : ℕ) (p : List Q0) :
    mapP (derivPolyQAux0 n p) = derivPolyQAux n (mapP p) := by
  induction p generalizing n <;> simp [derivPolyQAux0, derivPolyQAux, q0Rat_mulQ0, q0Rat_ofIntQ0, *]

private lemma mapP_deriv (p : List Q0) : mapP (derivPolyQ0 p) = derivPolyQ (mapP p) := by
  cases p <;> simp [derivPolyQ0, derivPolyQ, mapP_derivAux]

private lemma mapP_solveOne (q : List Q0) : mapP (solveOneQ0 q) = solveOneQ (mapP q) := by
  have h : ∀ n p, mapP (solveOneQAux0 n p) = solveOneQAux n (mapP p) := fun n p ↦ by
    induction p generalizing n with
    | nil => rfl
    | cons c cs ih => simp [solveOneQAux0, solveOneQAux, q0Rat_divIntQ0, ih]
  simp [solveOneQ0, solveOneQ, h, show q0Rat (0, 0) = 0 by simp [q0Rat]]

private lemma mapP_solveNonOne (k : ℤ) (q : List Q0) :
    mapP (solveNonOneQ0 k q) = solveNonOneQ (k : ℚ) (mapP q) := by
  have h : ∀ f p, mapP (solveNonOneQAux0 f k p) = solveNonOneQAux f (k : ℚ) (mapP p) := by
    intro f; induction f with
    | zero => intro p; rfl
    | succ f ih =>
      intro p; cases p with
      | nil => rfl
      | cons a p =>
        change mapP (addPolyQ0 _ _) = solveNonOneQAux (f + 1) (k : ℚ) (q0Rat a :: mapP p)
        conv_rhs => rw [solveNonOneQAux]
        rw [mapP_add, mapP_scale, mapP_scale, q0Rat_divIntQ0, q0Rat_divIntQ0]
        change addPolyQ (scalePolyQ _ (q0Rat a :: mapP p))
            (scalePolyQ _ (mapP (solveNonOneQAux0 f k (derivPolyQ0 (a :: p))))) = _
        rw [ih, mapP_deriv]
        simp [q0Rat]
  simp [solveNonOneQ0, solveNonOneQ, h]

private lemma mapQP_add (p q : List (List Q0)) :
    mapQP (addQP0 p q) = addQP (mapQP p) (mapQP q) := by
  induction p generalizing q with
  | nil => simp [addQP0, addQP, mapQP]
  | cons a p ih => cases q <;> simp [addQP0, addQP, mapP_add, ih]

private lemma mapQP_scale (c : Q0) (p : List (List Q0)) :
    mapQP (scaleQP0 c p) = scaleQP (q0Rat c) (mapQP p) := by
  induction p <;> simp [scaleQP0, scaleQP, mapP_scale, *]

private lemma mapQP_sub (p q : List (List Q0)) :
    mapQP (subQP0 p q) = subQP (mapQP p) (mapQP q) := by
  simp [subQP0, subQP, mapQP_add, mapQP_scale, show q0Rat (-1, 0) = -1 by simp [q0Rat]]

private lemma mapQP_mul1 (p q : List (List Q0)) :
    mapQP (mulQP1_0 p q) = mulQP1 (mapQP p) (mapQP q) := by
  have h0 : ∀ a b, mapQP (mulQP0_0 a b) = mulQP0 (mapQP a) (mapQP b) := fun a b ↦ by
    induction a with
    | nil => rfl
    | cons x a ih =>
      change mapQP (addQP0 (b.map (mulPolyQ0 x)) ([] :: mulQP0_0 a b)) =
        addQP ((mapQP b).map (mulPolyQ (mapP x))) ([] :: mulQP0 (mapQP a) (mapQP b))
      rw [mapQP_add]; congr 1
      · induction b <;> simp [mapP_mul, *]
      · exact congrArg (List.cons []) ih
  simp [mulQP1_0, mulQP1, h0]

private lemma mapQP_deriv (p : List (List Q0)) : mapQP (derivQP1_0 p) = derivQP1 (mapQP p) := by
  have h : ∀ k q, mapQP (derivQPAux0 k q) = derivQPAux k (mapQP q) := fun k q ↦ by
    induction q generalizing k <;>
      simp [derivQPAux0, derivQPAux, mapP_add, mapP_scale, mapP_deriv, q0Rat_ofIntQ0, *]
  exact h 1 p

private lemma mapQP_solveP0 (p : List (List Q0)) :
    mapQP (solveP0QP1_0 p) = solveP0QP1 (mapQP p) := by
  have h : ∀ k q, mapQP (solveP0QPAux0 k q) = solveP0QPAux k (mapQP q) := fun k q ↦ by
    induction q generalizing k with
    | nil => rfl
    | cons a q ih =>
      rcases eq_or_ne k 1 with rfl | hk
      · simp [solveP0QPAux0, solveP0QPAux, mapP_solveOne, ih]
      · match k with
        | 0 => simp [solveP0QPAux0, solveP0QPAux, mapP_solveNonOne, ih]
        | k' + 2 => simp [solveP0QPAux0, solveP0QPAux, mapP_solveNonOne, ih]
  exact h 1 p

private lemma mapQP_sumRange (n : ℕ) (f : ℕ → List (List Q0)) :
    mapQP (sumRangeQP0 n f) = sumRangeQP n (fun i ↦ mapQP (f i)) := by
  induction n <;> simp [sumRangeQP0, sumRangeQP, mapQP_add, *]

private lemma mapQP_hatF0 (m : ℕ) : mapQP (hatF0QP0 m) = hatF0QP m := by
  dsimp [hatF0QP0, hatF0QP]; split_ifs <;> simp [q0Rat_ofIntQ0]

private lemma evalQP0_mapQP (p : List (List Q0)) : evalQP0 (mapQP p) = q0Rat (evalQP0_0 p) := by
  induction p with
  | nil => simp [evalQP0_0, evalQP0, q0Rat]
  | cons a p ih => cases a <;> simp [evalQP0_0, evalQP0, q0Rat_addQ0, ih]

private lemma mapQP_hatLoopBelow (k a m : ℕ) :
    mapQP (hatLoopBelow0 k a m) = hatLoopBelow k a m := by
  have h2 : q0Rat (2, 0) = 2 := by simp [q0Rat]
  induction k generalizing a m with
  | zero => exact mapQP_hatF0 m
  | succ k ih =>
    dsimp [hatLoopBelow0, hatLoopBelow]; split_ifs
    · exact ih a m
    · have hrows : ∀ n, (hatLoopLayerRows0 (hatLoopBelow0 k) k n).map mapQP =
          hatLoopLayerRows (hatLoopBelow k) k n := fun n ↦ by
        induction n with
        | zero =>
          simp only [hatLoopLayerRows0, hatLoopLayerRows, List.map_singleton]
          congr 1; simp [hatLoopNextRow0, hatLoopNextRow, mapQP_solveP0, mapQP_add, mapQP_sumRange,
            mapQP_scale, mapQP_mul1, mapQP_hatF0, mapQP_sub, mapQP_deriv, q0Rat_ofIntQ0, h2, ih]
        | succ n ihn =>
          simp only [hatLoopLayerRows0, hatLoopLayerRows, List.map_append, List.map_singleton, ihn]
          congr 2; dsimp [hatLoopNextRow0, hatLoopNextRow]
          have hgetD : ∀ j, mapQP ((hatLoopLayerRows0 (hatLoopBelow0 k) k n).getD j []) =
              (hatLoopLayerRows (hatLoopBelow k) k n).getD j [] := fun j ↦ by
            rw [← ihn, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
            cases (hatLoopLayerRows0 (hatLoopBelow0 k) k n)[j]? <;> rfl
          simp only [mapQP_solveP0, mapQP_add, mapQP_sumRange, mapQP_scale, mapQP_mul1,
            mapQP_hatF0, mapQP_sub, mapQP_deriv, q0Rat_ofIntQ0, h2, ih, hgetD,
            Int.cast_natCast, Int.cast_neg]
      have hget : mapQP ((hatLoopLayerRows0 (hatLoopBelow0 k) k m).getD m []) =
          (hatLoopLayerRows (hatLoopBelow k) k m).getD m [] := by
        rw [← hrows m, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (hatLoopLayerRows0 (hatLoopBelow0 k) k m)[m]? <;> rfl
      exact hget

private lemma evalQP0_hatLoopQP_eq (L m : ℕ) :
    evalQP0 (hatLoopQP L m) = q0Rat (evalQP0_0 (hatLoopQP0 L m)) := by
  rw [hatLoopQP, ← mapQP_hatLoopBelow L L m, evalQP0_mapQP, hatLoopQP0]

/-- Fast memoized table building loop layers `0, …, L` up to derivative index `m + L`. -/
private def hatLoopTable0 : ℕ → ℕ → List (List (List (List Q0)))
  | 0, W => [List.ofFn (fun i : Fin (W + 1) ↦ hatF0QP0 i.1)]
  | k + 1, W =>
    let tbl := hatLoopTable0 k (W + 1)
    let prev (a j : ℕ) : List (List Q0) := (tbl.getD a []).getD j []
    tbl ++ [hatLoopLayerRows0 prev k W]

private lemma hatLoopLayerRows0_length (prev : ℕ → ℕ → List (List Q0)) (k m : ℕ) :
    (hatLoopLayerRows0 prev k m).length = m + 1 := by
  induction m <;> simp [hatLoopLayerRows0, *]

private lemma hatLoopLayerRows0_getD (prev : ℕ → ℕ → List (List Q0)) (k : ℕ) {m j : ℕ}
    (hj : j ≤ m) :
    (hatLoopLayerRows0 prev k m).getD j [] = (hatLoopLayerRows0 prev k j).getD j [] := by
  induction m with
  | zero =>
    have h0 : j = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rfl
    · have hlen : j < (hatLoopLayerRows0 prev k m).length := by
        rw [hatLoopLayerRows0_length]; omega
      rw [hatLoopLayerRows0, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
        ← List.getD_eq_getElem?_getD]
      exact ih (Nat.lt_succ_iff.mp hlt)

private lemma sumRangeQP0_congr {n : ℕ} {f g : ℕ → List (List Q0)}
    (h : ∀ i < n, f i = g i) : sumRangeQP0 n f = sumRangeQP0 n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRangeQP0, sumRangeQP0, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

private lemma hatLoopNextRow0_congr {prev1 prev2 : ℕ → ℕ → List (List Q0)} {k m : ℕ}
    {r : List (List (List Q0))} (h : ∀ a ≤ k, ∀ j ≤ m + 1, prev1 a j = prev2 a j) :
    hatLoopNextRow0 prev1 k m r = hatLoopNextRow0 prev2 k m r := by
  dsimp [hatLoopNextRow0]
  congr 1
  congr 1
  · congr 1
    congr 1
    · rw [h k le_rfl m (by omega)]
    · refine sumRangeQP0_congr fun j' hj' ↦ ?_
      rw [h k le_rfl (m - (j' + 1)) (by omega)]
  · congr 1
    · exact h k le_rfl (m + 1) le_rfl
    · refine sumRangeQP0_congr fun A' hA' ↦ sumRangeQP0_congr fun j hj ↦ ?_
      rw [h (A' + 1) (by omega) (j + 1) (by omega),
        h (k + 1 - (A' + 1)) (by omega) (m - j) (by omega),
        h (k - (A' + 1)) (by omega) (m - j) (by omega)]

private lemma hatLoopLayerRows0_congr {prev1 prev2 : ℕ → ℕ → List (List Q0)} {k m : ℕ}
    (h : ∀ a ≤ k, ∀ j ≤ m + 1, prev1 a j = prev2 a j) :
    hatLoopLayerRows0 prev1 k m = hatLoopLayerRows0 prev2 k m := by
  induction m with
  | zero =>
    simp only [hatLoopLayerRows0]
    exact congrArg (fun x ↦ [x]) (hatLoopNextRow0_congr h)
  | succ m ih =>
    simp only [hatLoopLayerRows0]
    rw [ih (fun a ha j hj ↦ h a ha j (by omega)), hatLoopNextRow0_congr h]

private lemma hatLoopTable0_length (k W : ℕ) : (hatLoopTable0 k W).length = k + 1 := by
  induction k generalizing W <;> simp [hatLoopTable0, *]

private lemma hatLoopTable0_getD (k W a m : ℕ) (ha : a ≤ k) (hm : m ≤ W) :
    ((hatLoopTable0 k W).getD a []).getD m [] = hatLoopBelow0 k a m := by
  induction k generalizing W a m with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [hatLoopTable0, hatLoopBelow0]
    change (List.ofFn (fun i : Fin (W + 1) ↦ hatF0QP0 i.1)).getD m [] = hatF0QP0 m
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hlt : m < W + 1 := by omega
    simp [hlt]
  | succ k ih =>
    dsimp [hatLoopTable0, hatLoopBelow0]
    have hlen : (hatLoopTable0 k (W + 1)).length = k + 1 := hatLoopTable0_length k (W + 1)
    split_ifs with hak
    · have hlt : a < (hatLoopTable0 k (W + 1)).length := by omega
      have hget : (hatLoopTable0 k (W + 1) ++
          [hatLoopLayerRows0 (fun a j ↦ ((hatLoopTable0 k (W + 1)).getD a []).getD j []) k W]).getD
          a [] = (hatLoopTable0 k (W + 1)).getD a [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      rw [hget]
      exact ih (W + 1) a m hak (by omega)
    · have haeq : a = k + 1 := by omega
      subst haeq
      have hget : (hatLoopTable0 k (W + 1) ++
          [hatLoopLayerRows0 (fun a j ↦ ((hatLoopTable0 k (W + 1)).getD a []).getD j []) k W]).getD
          (k + 1) [] =
          hatLoopLayerRows0 (fun a j ↦ ((hatLoopTable0 k (W + 1)).getD a []).getD j []) k W := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      rw [hget, hatLoopLayerRows0_getD _ k hm]
      congr 1
      refine hatLoopLayerRows0_congr fun a' ha' j' hj' ↦ ?_
      exact ih (W + 1) a' j' ha' (by omega)

private lemma hatLoopQP0_eq_table (L m : ℕ) :
    hatLoopQP0 L m = ((hatLoopTable0 L m).getD L []).getD m [] :=
  (hatLoopTable0_getD L m L m le_rfl le_rfl).symm

/-- Exact rational `2m`-th `x`-derivative `\widehat{\Gamma}_{2m, L}` at `x = 0`, `α_ren = 1`. -/
def hatGammaEvenCoeff (m L : ℕ) : ℚ := evalQP0 (hatLoopQP L m)

private lemma hatGammaEvenCoeff_eq_evalQP0 (m L : ℕ) :
    hatGammaEvenCoeff m L = evalQP0 (hatLoopQP L m) := by rw [hatGammaEvenCoeff]

/-- Tree-level value `\widehat{\Gamma}_{2m, 0}`. -/
theorem hatGammaEvenCoeff_zero (m : ℕ) :
    hatGammaEvenCoeff m 0 = if m < 2 then 0 else (-1 : ℚ) ^ m := by
  rw [hatGammaEvenCoeff_eq_evalQP0, hatLoopQP, hatLoopBelow, hatF0QP]
  split_ifs <;> simp [evalQP0]

/-- Evaluation at `t = 0` (`α_ren = 1`) agrees with `hatGammaEvenCoeff`. -/
theorem hatLoopEvenDeriv_at_zero (m L : ℕ) :
    hatLoopEvenDeriv m L 0 = (hatGammaEvenCoeff m L : ℝ) := by
  rw [hatLoopEvenDeriv_eq, evalQP1_zero, hatGammaEvenCoeff_eq_evalQP0]

/-- Rational `n`-th `x`-derivative `\widehat{\Gamma}_{n, L}` at `x = 0`, `α_ren = 1`. -/
def hatGammaCoeff (n L : ℕ) : ℚ := if Even n then hatGammaEvenCoeff (n / 2) L else 0

/-- Unfolding equality for `hatGammaCoeff`. -/
theorem hatGammaCoeff_def :
    hatGammaCoeff = fun n L ↦ if Even n then hatGammaEvenCoeff (n / 2) L else 0 := by
  funext n L; rw [hatGammaCoeff]

/-- Pointwise evaluation formula for `hatGammaCoeff`. -/
@[simp, grind =] theorem hatGammaCoeff_apply (n L : ℕ) :
    hatGammaCoeff n L = if Even n then hatGammaEvenCoeff (n / 2) L else 0 := by
  rw [hatGammaCoeff]

/-- Formal `g`-power series for the quadratic-subtracted two-point function
`∂_φ² \widehat{Γ}^{tr}_{ren}|_{φ=0, α_ren=1}` (`\eqref{eq:quadratic_subtracted_two_four_point}`). -/
def hatTwoPointSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if Even k then hatGammaEvenCoeff 1 (k / 2) else 0

/-- Unfolding equality for `hatTwoPointSeries`. -/
theorem hatTwoPointSeries_def : hatTwoPointSeries =
    PowerSeries.mk fun k ↦ if Even k then hatGammaEvenCoeff 1 (k / 2) else 0 := by
  rw [hatTwoPointSeries]

/-- Coefficient extraction for `hatTwoPointSeries`. -/
@[simp, grind =] theorem coeff_hatTwoPointSeries (k : ℕ) :
    PowerSeries.coeff k hatTwoPointSeries =
      if Even k then hatGammaEvenCoeff 1 (k / 2) else 0 := by
  rw [hatTwoPointSeries_def, PowerSeries.coeff_mk]

/-- Formal `g`-power series for the quadratic-subtracted four-point function
`∂_φ⁴ \widehat{Γ}^{tr}_{ren}|_{φ=0, α_ren=1}` (`\eqref{eq:quadratic_subtracted_two_four_point}`). -/
def hatFourPointSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if 2 ≤ k ∧ Even k then hatGammaEvenCoeff 2 ((k - 2) / 2) else 0

/-- Unfolding equality for `hatFourPointSeries`. -/
theorem hatFourPointSeries_def : hatFourPointSeries =
    PowerSeries.mk fun k ↦ if 2 ≤ k ∧ Even k then hatGammaEvenCoeff 2 ((k - 2) / 2) else 0 := by
  rw [hatFourPointSeries]

/-- Coefficient extraction for `hatFourPointSeries`. -/
@[simp, grind =] theorem coeff_hatFourPointSeries (k : ℕ) :
    PowerSeries.coeff k hatFourPointSeries =
      if 2 ≤ k ∧ Even k then hatGammaEvenCoeff 2 ((k - 2) / 2) else 0 := by
  rw [hatFourPointSeries_def, PowerSeries.coeff_mk]

/-- Exact two-point coefficients through order `g^8`: `0, 0, 1, 35/16, 1253/216`
(`\eqref{eq:quadratic_subtracted_two_four_point}`). -/
theorem hatTwoPointSeries_coeffs :
    PowerSeries.coeff 0 hatTwoPointSeries = 0 ∧
      PowerSeries.coeff 2 hatTwoPointSeries = 0 ∧
      PowerSeries.coeff 4 hatTwoPointSeries = 1 ∧
      PowerSeries.coeff 6 hatTwoPointSeries = 35 / 16 ∧
      PowerSeries.coeff 8 hatTwoPointSeries = 1253 / 216 := by
  simp only [coeff_hatTwoPointSeries, hatGammaEvenCoeff_eq_evalQP0, evalQP0_hatLoopQP_eq,
    hatLoopQP0_eq_table]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (q0Rat_eq_div (a := 0) (b := 1) (by norm_num) (by decide)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 0) (b := 1) (by norm_num) (by decide)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 1) (b := 1) (by norm_num) (by decide)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 35) (b := 16) (by norm_num) (by decide +kernel)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 1253) (b :=
    216) (by norm_num) (by decide +kernel)).trans (by norm_num)

/-- Exact four-point coefficients through order `g^8`: `0, 1, 3, 19/2, 1919/48`
(`\eqref{eq:quadratic_subtracted_two_four_point}`). -/
theorem hatFourPointSeries_coeffs :
    PowerSeries.coeff 0 hatFourPointSeries = 0 ∧
      PowerSeries.coeff 2 hatFourPointSeries = 1 ∧
      PowerSeries.coeff 4 hatFourPointSeries = 3 ∧
      PowerSeries.coeff 6 hatFourPointSeries = 19 / 2 ∧
      PowerSeries.coeff 8 hatFourPointSeries = 1919 / 48 := by
  simp only [coeff_hatFourPointSeries, hatGammaEvenCoeff_eq_evalQP0, evalQP0_hatLoopQP_eq,
    hatLoopQP0_eq_table]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · exact (q0Rat_eq_div (a := 1) (b := 1) (by norm_num) (by decide)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 3) (b := 1) (by norm_num) (by decide)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 19) (b := 2) (by norm_num) (by decide +kernel)).trans (by norm_num)
  · exact (q0Rat_eq_div (a := 1919) (b := 48) (by norm_num) (by decide +kernel)).trans (by norm_num)

end Papers.arxiv_2610_12653
