module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agon Hajdari, Johannes Niederhauser,
   "SATisfying the High School Identities but not Wilkie's Identity", arXiv:2608.16406,
   https://arxiv.org/abs/2608.16406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16406.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Structural Constraints and Pruning Lemmas for Wilkie Countermodels

Algebraic proofs of all structural constraints and pruning lemmas used in Section 2 and Section 3
of arXiv:2608.16406 (*SATisfying the High School Identities but not Wilkie's Identity*,
`main.tex:222–268, 287–294`), together with the canonical `Fin n` relabeling theorem and
unconditional algebraic non-existence of countermodels of cardinality `n ≤ 5`.

## Main results

* `wilkie_P_mul_S_eq_Q_mul_R`: the universal HSI identity `P · S = Q · R`.
* `lemma_L1`–`lemma_L5`: Zhang's divisibility pruning lemmas (`main.tex:236–242`).
* `not_isInteger_left`, `not_isInteger_right`, `one_ne_two`, `one_ne_three`, `two_ne_three`:
  Burris–Lee structural constraints (`main.tex:223–229, 244–248`).
* `lemma_M01`–`lemma_M17`: Zhang's seventeen integer-collapse inequalities (`main.tex:253–267`).
* `five_le_card_of_gba`, `exists_canonical_gba_on_fin`: minimum size `≥ 5` and canonical
  relabeling fixing `1, 2, 3, a = 4, b = 5` (`main.tex:228–229, 247–248, 289–294`).
* `no_gba_of_card_le_four`, `no_gba_of_card_five`, `no_gba_of_card_le_five`: algebraic
  non-existence of GBAs of size at most `5`.
-/

public section

namespace Papers.arxiv_2608_16406

universe u

/-! ### Private `CommSemiring` Extension via Adjoining Zero -/

section OptionSemiring

/-- Wrapper around `Option A` used privately to adjoin an additive zero to an HSI-algebra, giving
a full `CommSemiring` structure so `ring` and `add_pow` apply to positive polynomial identities. -/
private structure WithZeroHSI {A : Type u} (ops : HSIOps A) (h : IsHSIAlgebra ops) where
  val : Option A

private def WithZeroHSI.zero {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    WithZeroHSI ops h := ⟨none⟩

private def WithZeroHSI.of {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops) (x : A) :
    WithZeroHSI ops h := ⟨some x⟩

private theorem WithZeroHSI.of_injective {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops) :
    Function.Injective (WithZeroHSI.of h) := by
  intro x y hxy
  exact Option.some.inj (congrArg WithZeroHSI.val hxy)

private def WithZeroHSI.add {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    WithZeroHSI ops h → WithZeroHSI ops h → WithZeroHSI ops h
  | ⟨none⟩, y => y
  | x, ⟨none⟩ => x
  | ⟨some x⟩, ⟨some y⟩ => ⟨some (ops.add x y)⟩

private def WithZeroHSI.mul {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    WithZeroHSI ops h → WithZeroHSI ops h → WithZeroHSI ops h
  | ⟨none⟩, _ => ⟨none⟩
  | _, ⟨none⟩ => ⟨none⟩
  | ⟨some x⟩, ⟨some y⟩ => ⟨some (ops.mul x y)⟩

private instance instZeroWithZeroHSI {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    Zero (WithZeroHSI ops h) := ⟨WithZeroHSI.zero⟩

private instance instOneWithZeroHSI {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    One (WithZeroHSI ops h) := ⟨WithZeroHSI.of h ops.one⟩

private instance instAddWithZeroHSI {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    Add (WithZeroHSI ops h) := ⟨WithZeroHSI.add⟩

private instance instMulWithZeroHSI {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    Mul (WithZeroHSI ops h) := ⟨WithZeroHSI.mul⟩

private instance instCommSemiringWithZeroHSI {A : Type u} {ops : HSIOps A}
    {h : IsHSIAlgebra ops} : CommSemiring (WithZeroHSI ops h) where
  add_assoc a b c := by
    rcases a with ⟨_ | a⟩ <;> rcases b with ⟨_ | b⟩ <;> rcases c with ⟨_ | c⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.add_assoc a b c)
  zero_add a := by rcases a with ⟨_ | a⟩ <;> rfl
  add_zero a := by rcases a with ⟨_ | a⟩ <;> rfl
  add_comm a b := by
    rcases a with ⟨_ | a⟩ <;> rcases b with ⟨_ | b⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.add_comm a b)
  nsmul := nsmulRec
  left_distrib a b c := by
    rcases a with ⟨_ | a⟩ <;> rcases b with ⟨_ | b⟩ <;> rcases c with ⟨_ | c⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.mul_add a b c)
  right_distrib a b c := by
    rcases a with ⟨_ | a⟩ <;> rcases b with ⟨_ | b⟩ <;> rcases c with ⟨_ | c⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.add_mul a b c)
  zero_mul a := by rcases a with ⟨_ | a⟩ <;> rfl
  mul_zero a := by rcases a with ⟨_ | a⟩ <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨_ | a⟩ <;> rcases b with ⟨_ | b⟩ <;> rcases c with ⟨_ | c⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.mul_assoc a b c)
  one_mul a := by
    rcases a with ⟨_ | a⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.one_mul a)
  mul_one a := by
    rcases a with ⟨_ | a⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.mul_one a)
  mul_comm a b := by
    rcases a with ⟨_ | a⟩ <;> rcases b with ⟨_ | b⟩ <;>
      first | rfl | exact congrArg (WithZeroHSI.of h) (h.mul_comm a b)

private def WithZeroHSI.expOpt {A : Type u} {ops : HSIOps A} {h : IsHSIAlgebra ops} :
    WithZeroHSI ops h → A → WithZeroHSI ops h
  | ⟨none⟩, _ => ⟨none⟩
  | ⟨some x⟩, e => ⟨some (ops.exp x e)⟩

private theorem WithZeroHSI.of_add {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x y : A) : WithZeroHSI.of h (ops.add x y) = WithZeroHSI.of h x + WithZeroHSI.of h y := rfl

private theorem WithZeroHSI.of_mul {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x y : A) : WithZeroHSI.of h (ops.mul x y) = WithZeroHSI.of h x * WithZeroHSI.of h y := rfl

private theorem WithZeroHSI.of_one {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops) :
    WithZeroHSI.of h ops.one = (1 : WithZeroHSI ops h) := rfl

private theorem WithZeroHSI.of_iterMul {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x : A) (k : ℕ) : WithZeroHSI.of h (ops.iterMul x k) = (WithZeroHSI.of h x) ^ (k + 1) := by
  induction k with
  | zero => simp [HSIOps.iterMul_zero]
  | succ k ih =>
    change WithZeroHSI.of h (ops.mul (ops.iterMul x k) x) = (WithZeroHSI.of h x) ^ (k + 1 + 1)
    rw [WithZeroHSI.of_mul h, ih, ← pow_succ]

private theorem WithZeroHSI.of_mulPow {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (x : A) (n : ℕ+) : WithZeroHSI.of h (ops.mulPow x n) = (WithZeroHSI.of h x) ^ n.val := by
  rw [HSIOps.mulPow_eq_iterMul]
  rw [WithZeroHSI.of_iterMul h]
  have hn := n.pos
  have : n.val - 1 + 1 = n.val := by omega
  rw [this]

private theorem WithZeroHSI.expOpt_mul {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (u v : WithZeroHSI ops h) (e : A) :
    WithZeroHSI.expOpt (u * v) e = WithZeroHSI.expOpt u e * WithZeroHSI.expOpt v e := by
  rcases u with ⟨_ | u⟩ <;> rcases v with ⟨_ | v⟩
  · rfl
  · rfl
  · rfl
  · exact congrArg (WithZeroHSI.of h) (h.mul_exp u v e)

private theorem WithZeroHSI.expOpt_one {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (e : A) : WithZeroHSI.expOpt (1 : WithZeroHSI ops h) e = 1 :=
  congrArg (WithZeroHSI.of h) (h.one_exp e)

private theorem WithZeroHSI.expOpt_pow {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
    (u : WithZeroHSI ops h) (k : ℕ) (e : A) :
    WithZeroHSI.expOpt (u ^ k) e = (WithZeroHSI.expOpt u e) ^ k := by
  induction k with
  | zero => simp [WithZeroHSI.expOpt_one h]
  | succ k ih => rw [pow_succ, pow_succ, WithZeroHSI.expOpt_mul h, ih]

end OptionSemiring

/-! ### Fundamental Algebraic Identity and Divisibility Lemmas (L1–L5) -/

section DivisibilityAndIntegerLemmas

variable {A : Type u} {ops : HSIOps A} (h : IsHSIAlgebra ops)
include h

/-- Fundamental polynomial identity in every HSI-algebra: `P(a) · S(a) = Q(a) · R(a)`. -/
public theorem wilkie_P_mul_S_eq_Q_mul_R (a : A) :
    ops.mul (wilkieP ops a) (wilkieS ops a) = ops.mul (wilkieQ ops a) (wilkieR ops a) := by
  apply WithZeroHSI.of_injective h
  simp only [wilkieP_eq, wilkieQ_eq, wilkieR_eq, wilkieS_eq,
    WithZeroHSI.of_mul h, WithZeroHSI.of_add h, WithZeroHSI.of_one h]
  ring

/-- Abstract four-parameter Wilkie identity when a common factor `d` relates `(P, Q)` to `(R, S)`:
if `R = P · d` and `S = Q · d`, then `(P^x + Q^x)^y · (R^y + S^y)^x =
(P^y + Q^y)^x · (R^x + S^x)^y`. -/
public theorem wilkie_general_of_mul_factor {P Q R S d : A} (x y : A)
    (hR : R = ops.mul P d) (hS : S = ops.mul Q d) :
    ops.mul (ops.exp (ops.add (ops.exp P x) (ops.exp Q x)) y)
      (ops.exp (ops.add (ops.exp R y) (ops.exp S y)) x) =
    ops.mul (ops.exp (ops.add (ops.exp P y) (ops.exp Q y)) x)
      (ops.exp (ops.add (ops.exp R x) (ops.exp S x)) y) := by
  have h1 : ops.exp (ops.add (ops.exp R y) (ops.exp S y)) x =
      ops.mul (ops.exp (ops.add (ops.exp P y) (ops.exp Q y)) x) (ops.exp d (ops.mul y x)) := by
    rw [hR, hS, h.mul_exp, h.mul_exp, ← h.add_mul, h.mul_exp, h.exp_exp]
  have h2 : ops.exp (ops.add (ops.exp R x) (ops.exp S x)) y =
      ops.mul (ops.exp (ops.add (ops.exp P x) (ops.exp Q x)) y) (ops.exp d (ops.mul x y)) := by
    rw [hR, hS, h.mul_exp, h.mul_exp, ← h.add_mul, h.mul_exp, h.exp_exp]
  rw [h1, h2, h.mul_comm y x, ← h.mul_assoc, ← h.mul_assoc,
    h.mul_comm (ops.exp (ops.add (ops.exp P x) (ops.exp Q x)) y)]

/-- Specialization of `wilkie_general_of_mul_factor` to Wilkie's identity. -/
public theorem wilkie_of_mul_factor {a b d : A}
    (hR : wilkieR ops a = ops.mul (wilkieP ops a) d)
    (hS : wilkieS ops a = ops.mul (wilkieQ ops a) d) :
    wilkieLHS ops a b = wilkieRHS ops a b :=
  wilkie_general_of_mul_factor h a b hR hS

/-- Abstract four-parameter Wilkie identity when `P · S = Q · R` and `Q = P · d`. -/
private theorem wilkie_general_of_dvd_PQ {P Q R S d : A} (x y : A)
    (hPS : ops.mul P S = ops.mul Q R) (hd : Q = ops.mul P d) :
    ops.mul (ops.exp (ops.add (ops.exp P x) (ops.exp Q x)) y)
      (ops.exp (ops.add (ops.exp R y) (ops.exp S y)) x) =
    ops.mul (ops.exp (ops.add (ops.exp P y) (ops.exp Q y)) x)
      (ops.exp (ops.add (ops.exp R x) (ops.exp S x)) y) := by
  have reduce : ∀ u v : A,
      ops.mul (ops.exp (ops.add (ops.exp P u) (ops.exp Q u)) v)
        (ops.exp (ops.add (ops.exp R v) (ops.exp S v)) u) =
      ops.mul (ops.exp (ops.mul P R) (ops.mul u v))
        (ops.mul (ops.exp (ops.add ops.one (ops.exp d u)) v)
          (ops.exp (ops.add ops.one (ops.exp d v)) u)) := by
    intro u v
    have hPQ : ops.add (ops.exp P u) (ops.exp Q u) =
        ops.mul (ops.exp P u) (ops.add ops.one (ops.exp d u)) := by
      rw [hd, h.mul_exp, h.mul_add, h.mul_one]
    have hPS' : ops.mul P S = ops.mul (ops.mul P R) d := by
      rw [hPS, hd, h.mul_assoc, h.mul_comm d R, ← h.mul_assoc]
    have hPR_RS : ops.mul (ops.exp P v) (ops.add (ops.exp R v) (ops.exp S v)) =
        ops.mul (ops.exp (ops.mul P R) v) (ops.add ops.one (ops.exp d v)) := by
      rw [h.mul_add, ← h.mul_exp, ← h.mul_exp, hPS', h.mul_exp (ops.mul P R) d v, h.mul_add,
        h.mul_one]
    calc
      ops.mul (ops.exp (ops.add (ops.exp P u) (ops.exp Q u)) v)
          (ops.exp (ops.add (ops.exp R v) (ops.exp S v)) u)
        = ops.mul (ops.mul (ops.exp (ops.exp P u) v)
            (ops.exp (ops.add ops.one (ops.exp d u)) v))
            (ops.exp (ops.add (ops.exp R v) (ops.exp S v)) u) := by
          rw [hPQ, h.mul_exp]
      _ = ops.mul (ops.exp (ops.add ops.one (ops.exp d u)) v)
            (ops.mul (ops.exp (ops.exp P v) u)
              (ops.exp (ops.add (ops.exp R v) (ops.exp S v)) u)) := by
          rw [h.exp_exp_comm P u v, h.mul_comm (ops.exp (ops.exp P v) u), h.mul_assoc]
      _ = ops.mul (ops.exp (ops.add ops.one (ops.exp d u)) v)
            (ops.exp (ops.mul (ops.exp P v) (ops.add (ops.exp R v) (ops.exp S v))) u) := by
          rw [← h.mul_exp]
      _ = ops.mul (ops.exp (ops.add ops.one (ops.exp d u)) v)
            (ops.mul (ops.exp (ops.exp (ops.mul P R) v) u)
              (ops.exp (ops.add ops.one (ops.exp d v)) u)) := by
          rw [hPR_RS, h.mul_exp]
      _ = ops.mul (ops.exp (ops.mul P R) (ops.mul u v))
            (ops.mul (ops.exp (ops.add ops.one (ops.exp d u)) v)
              (ops.exp (ops.add ops.one (ops.exp d v)) u)) := by
          rw [h.exp_exp, h.mul_comm v u, ← h.mul_assoc,
            h.mul_comm (ops.exp (ops.add ops.one (ops.exp d u)) v), h.mul_assoc]
  rw [reduce x y, reduce y x, h.mul_comm y x,
    h.mul_comm (ops.exp (ops.add ops.one (ops.exp d y)) x)]

/-- Zhang's divisibility lemma **(L2)**: in any HSI-algebra with Wilkie witness `(a, b)`,
`Q ≠ P · x` for all `x` (`main.tex:237`). -/
public theorem lemma_L2 {a b : A} (hw : IsWilkieWitness ops a b) (x : A) :
    wilkieQ ops a ≠ ops.mul (wilkieP ops a) x := by
  intro hQ
  exact (isWilkieWitness_iff.1 hw)
    (wilkie_general_of_dvd_PQ h a b (wilkie_P_mul_S_eq_Q_mul_R h a) hQ)

/-- Zhang's divisibility lemma **(L3)**: in any HSI-algebra with Wilkie witness `(a, b)`,
`P ≠ Q · x` for all `x` (`main.tex:238`). -/
public theorem lemma_L3 {a b : A} (hw : IsWilkieWitness ops a b) (x : A) :
    wilkieP ops a ≠ ops.mul (wilkieQ ops a) x := by
  intro hP
  have hQR : ops.mul (wilkieQ ops a) (wilkieR ops a) =
      ops.mul (wilkieP ops a) (wilkieS ops a) := (wilkie_P_mul_S_eq_Q_mul_R h a).symm
  have heq := wilkie_general_of_dvd_PQ h a b hQR hP
  apply isWilkieWitness_iff.1 hw
  rw [wilkieLHS_eq, wilkieRHS_eq]
  simpa only [h.add_comm (ops.exp (wilkieQ ops a) _),
    h.add_comm (ops.exp (wilkieS ops a) _)] using heq

/-- Zhang's divisibility lemma **(L4)**: in any HSI-algebra with Wilkie witness `(a, b)`,
`S ≠ R · x` for all `x` (`main.tex:239`). -/
public theorem lemma_L4 {a b : A} (hw : IsWilkieWitness ops a b) (x : A) :
    wilkieS ops a ≠ ops.mul (wilkieR ops a) x := by
  intro hS
  have hRQ : ops.mul (wilkieR ops a) (wilkieQ ops a) =
      ops.mul (wilkieS ops a) (wilkieP ops a) := by
    rw [h.mul_comm (wilkieR ops a), h.mul_comm (wilkieS ops a)]
    exact (wilkie_P_mul_S_eq_Q_mul_R h a).symm
  have heq := wilkie_general_of_dvd_PQ h b a hRQ hS
  apply isWilkieWitness_iff.1 hw
  rw [wilkieLHS_eq, wilkieRHS_eq]
  rw [h.mul_comm (ops.exp (ops.add (ops.exp (wilkieP ops a) a) _) _),
    h.mul_comm (ops.exp (ops.add (ops.exp (wilkieP ops a) b) _) _)]
  exact heq

/-- Zhang's divisibility lemma **(L5)**: in any HSI-algebra with Wilkie witness `(a, b)`,
`R ≠ S · x` for all `x` (`main.tex:240`). -/
public theorem lemma_L5 {a b : A} (hw : IsWilkieWitness ops a b) (x : A) :
    wilkieR ops a ≠ ops.mul (wilkieS ops a) x := by
  intro hR
  have hSP : ops.mul (wilkieS ops a) (wilkieP ops a) =
      ops.mul (wilkieR ops a) (wilkieQ ops a) := by
    rw [h.mul_comm (wilkieS ops a), h.mul_comm (wilkieR ops a)]
    exact wilkie_P_mul_S_eq_Q_mul_R h a
  have heq := wilkie_general_of_dvd_PQ h b a hSP hR
  apply isWilkieWitness_iff.1 hw
  rw [wilkieLHS_eq, wilkieRHS_eq]
  rw [h.mul_comm (ops.exp (ops.add (ops.exp (wilkieP ops a) a) _) _),
    h.mul_comm (ops.exp (ops.add (ops.exp (wilkieP ops a) b) _) _),
    h.add_comm (ops.exp (wilkieP ops a) _), h.add_comm (ops.exp (wilkieP ops a) _),
    h.add_comm (ops.exp (wilkieR ops a) _), h.add_comm (ops.exp (wilkieR ops a) _)]
  exact heq

/-- Core identity behind **(L1)**: if `u · t = v · w` then
`(u + v)^c · (w^c + t^c) = (u^c + v^c) · (w + t)^c` for every `c`. -/
private theorem exp_cross_identity {u v w t : A} (c : A)
    (hcross : ops.mul u t = ops.mul v w) :
    ops.mul (ops.exp (ops.add u v) c) (ops.add (ops.exp w c) (ops.exp t c)) =
    ops.mul (ops.add (ops.exp u c) (ops.exp v c)) (ops.exp (ops.add w t) c) := by
  calc
    ops.mul (ops.exp (ops.add u v) c) (ops.add (ops.exp w c) (ops.exp t c))
      = ops.add (ops.mul (ops.exp (ops.add u v) c) (ops.exp w c))
          (ops.mul (ops.exp (ops.add u v) c) (ops.exp t c)) := h.mul_add _ _ _
    _ = ops.add (ops.exp (ops.mul (ops.add u v) w) c)
          (ops.exp (ops.mul (ops.add u v) t) c) := by rw [← h.mul_exp, ← h.mul_exp]
    _ = ops.add (ops.exp (ops.add (ops.mul u w) (ops.mul v w)) c)
          (ops.exp (ops.add (ops.mul u t) (ops.mul v t)) c) := by rw [h.add_mul, h.add_mul]
    _ = ops.add (ops.exp (ops.add (ops.mul u w) (ops.mul u t)) c)
          (ops.exp (ops.add (ops.mul v w) (ops.mul v t)) c) := by rw [hcross]
    _ = ops.add (ops.exp (ops.mul u (ops.add w t)) c)
          (ops.exp (ops.mul v (ops.add w t)) c) := by rw [← h.mul_add, ← h.mul_add]
    _ = ops.add (ops.mul (ops.exp u c) (ops.exp (ops.add w t) c))
          (ops.mul (ops.exp v c) (ops.exp (ops.add w t) c)) := by rw [h.mul_exp, h.mul_exp]
    _ = ops.mul (ops.add (ops.exp u c) (ops.exp v c)) (ops.exp (ops.add w t) c) :=
      (h.add_mul _ _ _).symm

/-- Zhang's divisibility lemma **(L1)**: in any HSI-algebra with Wilkie witness `(a, b)`,
`b ≠ a · x` for all `x` (`main.tex:236`). -/
public theorem lemma_L1 {a b : A} (hw : IsWilkieWitness ops a b) (x : A) :
    b ≠ ops.mul a x := by
  intro hb
  apply isWilkieWitness_iff.1 hw
  set P := wilkieP ops a
  set Q := wilkieQ ops a
  set R := wilkieR ops a
  set S := wilkieS ops a
  have hcross : ops.mul (ops.exp P a) (ops.exp S a) = ops.mul (ops.exp Q a) (ops.exp R a) := by
    rw [← h.mul_exp, ← h.mul_exp, wilkie_P_mul_S_eq_Q_mul_R h a]
  have hmain := exp_cross_identity h x hcross
  rw [wilkieLHS_eq, wilkieRHS_eq]
  rw [hb]
  calc
    ops.mul (ops.exp (ops.add (ops.exp P a) (ops.exp Q a)) (ops.mul a x))
        (ops.exp (ops.add (ops.exp R (ops.mul a x)) (ops.exp S (ops.mul a x))) a)
      = ops.mul (ops.exp (ops.exp (ops.add (ops.exp P a) (ops.exp Q a)) x) a)
          (ops.exp (ops.add (ops.exp (ops.exp R a) x) (ops.exp (ops.exp S a) x)) a) := by
        rw [h.mul_comm a x, ← h.exp_exp, h.mul_comm x a, ← h.exp_exp R a x, ← h.exp_exp S a x]
    _ = ops.exp (ops.mul (ops.exp (ops.add (ops.exp P a) (ops.exp Q a)) x)
          (ops.add (ops.exp (ops.exp R a) x) (ops.exp (ops.exp S a) x))) a :=
        (h.mul_exp _ _ a).symm
    _ = ops.exp (ops.mul (ops.add (ops.exp (ops.exp P a) x) (ops.exp (ops.exp Q a) x))
          (ops.exp (ops.add (ops.exp R a) (ops.exp S a)) x)) a := by rw [hmain]
    _ = ops.mul (ops.exp (ops.add (ops.exp P (ops.mul a x)) (ops.exp Q (ops.mul a x))) a)
          (ops.exp (ops.add (ops.exp R a) (ops.exp S a)) (ops.mul a x)) := by
        rw [h.mul_exp, h.exp_exp P a x, h.exp_exp Q a x, h.exp_exp, h.mul_comm x a]

/-- Symmetric companion to **(L1)**: `a ≠ b · x` for all `x`. -/
public theorem lemma_L1_symm {a b : A} (hw : IsWilkieWitness ops a b) (x : A) :
    a ≠ ops.mul b x := by
  intro ha
  subst ha
  apply isWilkieWitness_iff.1 hw
  set P := wilkieP ops (ops.mul b x)
  set Q := wilkieQ ops (ops.mul b x)
  set R := wilkieR ops (ops.mul b x)
  set S := wilkieS ops (ops.mul b x)
  have hcross : ops.mul (ops.exp R b) (ops.exp Q b) = ops.mul (ops.exp S b) (ops.exp P b) := by
    rw [← h.mul_exp, ← h.mul_exp, h.mul_comm R Q, h.mul_comm S P,
      (wilkie_P_mul_S_eq_Q_mul_R h _).symm]
  have hmain := exp_cross_identity h x hcross
  rw [wilkieLHS_eq, wilkieRHS_eq]
  calc
    ops.mul (ops.exp (ops.add (ops.exp P (ops.mul b x)) (ops.exp Q (ops.mul b x))) b)
        (ops.exp (ops.add (ops.exp R b) (ops.exp S b)) (ops.mul b x))
      = ops.mul (ops.exp (ops.add (ops.exp (ops.exp P b) x) (ops.exp (ops.exp Q b) x)) b)
          (ops.exp (ops.exp (ops.add (ops.exp R b) (ops.exp S b)) x) b) := by
        rw [← h.exp_exp P b x, ← h.exp_exp Q b x, h.mul_comm b x, ← h.exp_exp]
    _ = ops.exp (ops.mul (ops.exp (ops.add (ops.exp R b) (ops.exp S b)) x)
          (ops.add (ops.exp (ops.exp P b) x) (ops.exp (ops.exp Q b) x))) b := by
        rw [← h.mul_exp, h.mul_comm]
    _ = ops.exp (ops.mul (ops.add (ops.exp (ops.exp R b) x) (ops.exp (ops.exp S b) x))
          (ops.exp (ops.add (ops.exp P b) (ops.exp Q b)) x)) b := by
        rw [hmain]
    _ = ops.mul (ops.exp (ops.add (ops.exp P b) (ops.exp Q b)) (ops.mul b x))
          (ops.exp (ops.add (ops.exp R (ops.mul b x)) (ops.exp S (ops.mul b x))) b) := by
        rw [h.mul_exp, h.exp_exp R b x, h.exp_exp S b x, h.exp_exp, h.mul_comm x b, h.mul_comm]

/-- Any witness pair `(a, b)` has `b ≠ a` (`main.tex:243`). -/
public theorem witness_ne {a b : A} (hw : IsWilkieWitness ops a b) : b ≠ a := by
  simpa only [h.mul_one] using lemma_L1 h hw ops.one

/-! ### Burris–Lee Integer Constraints -/

/-- If `P · S = Q · R` and `y = intElem n` for some `n : ℕ+`, then the four-parameter Wilkie
identity holds. -/
private theorem wilkie_general_of_intElem_right {P Q R S : A} (x : A) (n : ℕ+)
    (hPS : ops.mul P S = ops.mul Q R) :
    ops.mul (ops.exp (ops.add (ops.exp P x) (ops.exp Q x)) (ops.intElem n))
      (ops.exp (ops.add (ops.exp R (ops.intElem n)) (ops.exp S (ops.intElem n))) x) =
    ops.mul (ops.exp (ops.add (ops.exp P (ops.intElem n)) (ops.exp Q (ops.intElem n))) x)
      (ops.exp (ops.add (ops.exp R x) (ops.exp S x)) (ops.intElem n)) := by
  apply WithZeroHSI.of_injective h
  rw [h.exp_intElem_eq_mulPow, h.exp_intElem_eq_mulPow, h.exp_intElem_eq_mulPow,
    h.exp_intElem_eq_mulPow, h.exp_intElem_eq_mulPow, h.exp_intElem_eq_mulPow]
  rw [WithZeroHSI.of_mul h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_mulPow h, WithZeroHSI.of_mulPow h,
    WithZeroHSI.of_add h, WithZeroHSI.of_add h]
  set p : WithZeroHSI ops h := WithZeroHSI.of h P
  set q : WithZeroHSI ops h := WithZeroHSI.of h Q
  set r : WithZeroHSI ops h := WithZeroHSI.of h R
  set s : WithZeroHSI ops h := WithZeroHSI.of h S
  set px : WithZeroHSI ops h := WithZeroHSI.of h (ops.exp P x)
  set qx : WithZeroHSI ops h := WithZeroHSI.of h (ops.exp Q x)
  set rx : WithZeroHSI ops h := WithZeroHSI.of h (ops.exp R x)
  set sx : WithZeroHSI ops h := WithZeroHSI.of h (ops.exp S x)
  have hps : p * s = q * r := congrArg (WithZeroHSI.of h) hPS
  have hps_pow : ∀ k : ℕ, p ^ k * s ^ k = q ^ k * r ^ k := by
    intro k
    rw [← mul_pow, ← mul_pow, hps]
  have hRS_of : WithZeroHSI.of h (ops.exp (ops.add (ops.mulPow R n) (ops.mulPow S n)) x) =
      WithZeroHSI.expOpt (r ^ n.val + s ^ n.val) x := by
    have he : WithZeroHSI.of h (ops.add (ops.mulPow R n) (ops.mulPow S n)) =
        r ^ n.val + s ^ n.val := by
      rw [WithZeroHSI.of_add h, WithZeroHSI.of_mulPow h, WithZeroHSI.of_mulPow h]
    cases hval : r ^ n.val + s ^ n.val with
    | mk o =>
      have ho : o = some (ops.add (ops.mulPow R n) (ops.mulPow S n)) :=
        (congrArg WithZeroHSI.val (he.trans hval)).symm
      subst ho; rfl
  have hPQ_of : WithZeroHSI.of h (ops.exp (ops.add (ops.mulPow P n) (ops.mulPow Q n)) x) =
      WithZeroHSI.expOpt (p ^ n.val + q ^ n.val) x := by
    have he : WithZeroHSI.of h (ops.add (ops.mulPow P n) (ops.mulPow Q n)) =
        p ^ n.val + q ^ n.val := by
      rw [WithZeroHSI.of_add h, WithZeroHSI.of_mulPow h, WithZeroHSI.of_mulPow h]
    cases hval : p ^ n.val + q ^ n.val with
    | mk o =>
      have ho : o = some (ops.add (ops.mulPow P n) (ops.mulPow Q n)) :=
        (congrArg WithZeroHSI.val (he.trans hval)).symm
      subst ho; rfl
  rw [hRS_of, hPQ_of, add_pow, add_pow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n.val := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hexp_term :
      px ^ k * qx ^ (n.val - k) * WithZeroHSI.expOpt (r ^ n.val + s ^ n.val) x =
      WithZeroHSI.expOpt (p ^ n.val + q ^ n.val) x * (rx ^ k * sx ^ (n.val - k)) := by
    have hL : px ^ k * qx ^ (n.val - k) * WithZeroHSI.expOpt (r ^ n.val + s ^ n.val) x =
        WithZeroHSI.expOpt (p ^ k * q ^ (n.val - k) * (r ^ n.val + s ^ n.val)) x := by
      rw [WithZeroHSI.expOpt_mul h, WithZeroHSI.expOpt_mul h,
        WithZeroHSI.expOpt_pow h, WithZeroHSI.expOpt_pow h]
      rfl
    have hR : WithZeroHSI.expOpt (p ^ n.val + q ^ n.val) x * (rx ^ k * sx ^ (n.val - k)) =
        WithZeroHSI.expOpt ((p ^ n.val + q ^ n.val) * (r ^ k * s ^ (n.val - k))) x := by
      rw [WithZeroHSI.expOpt_mul h, WithZeroHSI.expOpt_mul h,
        WithZeroHSI.expOpt_pow h, WithZeroHSI.expOpt_pow h]
      rfl
    rw [hL, hR]
    congr 1
    have hsplit : k + (n.val - k) = n.val := Nat.add_sub_of_le hkn
    have h1 : p ^ k * q ^ (n.val - k) * r ^ n.val = p ^ n.val * (r ^ k * s ^ (n.val - k)) := by
      calc
        p ^ k * q ^ (n.val - k) * r ^ n.val
          = p ^ k * q ^ (n.val - k) * (r ^ k * r ^ (n.val - k)) := by rw [← pow_add, hsplit]
        _ = p ^ k * (q ^ (n.val - k) * r ^ (n.val - k)) * r ^ k := by ring
        _ = p ^ k * (p ^ (n.val - k) * s ^ (n.val - k)) * r ^ k := by rw [hps_pow (n.val - k)]
        _ = (p ^ k * p ^ (n.val - k)) * (r ^ k * s ^ (n.val - k)) := by ring
        _ = p ^ n.val * (r ^ k * s ^ (n.val - k)) := by rw [← pow_add, hsplit]
    have h2 : p ^ k * q ^ (n.val - k) * s ^ n.val = q ^ n.val * (r ^ k * s ^ (n.val - k)) := by
      calc
        p ^ k * q ^ (n.val - k) * s ^ n.val
          = p ^ k * q ^ (n.val - k) * (s ^ k * s ^ (n.val - k)) := by rw [← pow_add, hsplit]
        _ = (p ^ k * s ^ k) * q ^ (n.val - k) * s ^ (n.val - k) := by ring
        _ = (q ^ k * r ^ k) * q ^ (n.val - k) * s ^ (n.val - k) := by rw [hps_pow k]
        _ = (q ^ k * q ^ (n.val - k)) * (r ^ k * s ^ (n.val - k)) := by ring
        _ = q ^ n.val * (r ^ k * s ^ (n.val - k)) := by rw [← pow_add, hsplit]
    rw [_root_.mul_add, _root_.add_mul, h1, h2]
  calc
    px ^ k * qx ^ (n.val - k) * ↑(n.val.choose k) * WithZeroHSI.expOpt (r ^ n.val + s ^ n.val) x
      = ↑(n.val.choose k) *
          (px ^ k * qx ^ (n.val - k) * WithZeroHSI.expOpt (r ^ n.val + s ^ n.val) x) := by ring
    _ = ↑(n.val.choose k) *
          (WithZeroHSI.expOpt (p ^ n.val + q ^ n.val) x * (rx ^ k * sx ^ (n.val - k))) := by
        rw [hexp_term]
    _ = WithZeroHSI.expOpt (p ^ n.val + q ^ n.val) x *
          (rx ^ k * sx ^ (n.val - k) * ↑(n.val.choose k)) := by ring

/-- Burris–Lee constraint: the second component `b` of a Wilkie witness pair cannot be an integer
(`main.tex:244–245`). -/
public theorem not_isInteger_right {a b : A} (hw : IsWilkieWitness ops a b) :
    ¬ ops.IsInteger b := by
  intro hb
  obtain ⟨n, rfl⟩ := (ops.isInteger_iff b).1 hb
  exact (isWilkieWitness_iff.1 hw)
    (wilkie_general_of_intElem_right h a n (wilkie_P_mul_S_eq_Q_mul_R h a))

/-- Burris–Lee constraint: the first component `a` of a Wilkie witness pair cannot be an integer
(`main.tex:244–245`). -/
public theorem not_isInteger_left {a b : A} (hw : IsWilkieWitness ops a b) :
    ¬ ops.IsInteger a := by
  intro ha
  obtain ⟨n, rfl⟩ := (ops.isInteger_iff a).1 ha
  have hRQ : ops.mul (wilkieR ops (ops.intElem n)) (wilkieQ ops (ops.intElem n)) =
      ops.mul (wilkieS ops (ops.intElem n)) (wilkieP ops (ops.intElem n)) := by
    rw [h.mul_comm (wilkieR _ _), h.mul_comm (wilkieS _ _)]
    exact (wilkie_P_mul_S_eq_Q_mul_R h _).symm
  have heq := wilkie_general_of_intElem_right h b n hRQ
  apply isWilkieWitness_iff.1 hw
  rw [wilkieLHS_eq, wilkieRHS_eq]
  rw [h.mul_comm (ops.exp (ops.add (ops.exp (wilkieP ops _) _) _) _),
    h.mul_comm (ops.exp (ops.add (ops.exp (wilkieP ops _) _) _) _)]
  exact heq

/-- Burris–Lee constraint: in any HSI countermodel to Wilkie's identity, `1 ≠ 2`
(`main.tex:226–227`). -/
public theorem one_ne_two {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.one ≠ ops.two := by
  intro h12
  apply lemma_L2 h hw (wilkieP ops a)
  apply WithZeroHSI.of_injective h
  have h21 : (1 : WithZeroHSI ops h) + 1 = 1 := by
    simpa only [HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
      (congrArg (WithZeroHSI.of h) h12).symm
  simp only [wilkieQ_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  calc
    1 + x + x * x = 1 + 1 * x + x * x := by ring
    _ = 1 + (1 + 1) * x + x * x := by rw [h21]
    _ = (1 + x) * (1 + x) := by ring

/-- Burris–Lee constraint: in any HSI countermodel to Wilkie's identity, `2 ≠ 3`
(`main.tex:226–227`). -/
public theorem two_ne_three {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.two ≠ ops.three := by
  intro h23
  have hpow32 : ∀ x : A, ops.mul (ops.mul x x) x = ops.mul x x := by
    intro x
    have := congrArg (ops.exp x) h23
    rw [← HSIOps.intElem_two, ← HSIOps.intElem_three,
      h.exp_intElem_eq_mulPow, h.exp_intElem_eq_mulPow] at this
    exact this.symm
  apply lemma_L4 h hw (wilkieR ops a)
  apply WithZeroHSI.of_injective h
  have h32 : (1 : WithZeroHSI ops h) + 1 + 1 = 1 + 1 := by
    simpa only [HSIOps.three_eq, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
      (congrArg (WithZeroHSI.of h) h23).symm
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  have ha3 : x * x * x = x * x := by
    simpa only [x, WithZeroHSI.of_mul h] using congrArg (WithZeroHSI.of h) (hpow32 a)
  have ha4 : x * x * (x * x) = x * x := by
    calc
      x * x * (x * x) = (x * x * x) * x := by ring
      _ = x * x * x := congrArg (· * x) ha3
      _ = x * x := ha3
  simp only [wilkieS_eq, wilkieR_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  calc
    1 + x * x + x * x * (x * x) = 1 + (1 + 1) * (x * x) := by rw [ha4]; ring
    _ = 1 + (1 + 1 + 1) * (x * x) := congrArg (fun t ↦ 1 + t * (x * x)) h32.symm
    _ = 1 + x * x + x * x + x * x := by ring
    _ = 1 + x * x + x * x + x * x * (x * x) := by rw [ha4]
    _ = (1 + x * x) * (1 + x * x) := by ring
    _ = (1 + x * x * x) * (1 + x * x * x) := by rw [ha3]

/-- Burris–Lee constraint: in any HSI countermodel to Wilkie's identity, `1 ≠ 3`
(`main.tex:226–227`). -/
public theorem one_ne_three {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.one ≠ ops.three := by
  intro h13
  have hpow31 : ∀ x : A, ops.mul (ops.mul x x) x = x := by
    intro x
    have := congrArg (ops.exp x) h13
    rw [← HSIOps.intElem_one, ← HSIOps.intElem_three,
      h.exp_intElem_eq_mulPow, h.exp_intElem_eq_mulPow] at this
    exact this.symm
  apply lemma_L3 h hw (wilkieP ops a)
  apply WithZeroHSI.of_injective h
  have h31 : (1 : WithZeroHSI ops h) + 1 + 1 = 1 := by
    simpa only [HSIOps.three_eq, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
      (congrArg (WithZeroHSI.of h) h13).symm
  have h3u : ∀ u : WithZeroHSI ops h, u + u + u = u := by
    intro u
    calc
      u + u + u = (1 + 1 + 1) * u := by ring
      _ = 1 * u := by rw [h31]
      _ = u := _root_.one_mul u
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  have hx3 : x * x * x = x := by
    simpa only [x, WithZeroHSI.of_mul h] using congrArg (WithZeroHSI.of h) (hpow31 a)
  have hP3 : (1 + x) * (1 + x) * (1 + x) = 1 + x := by
    simpa only [x, WithZeroHSI.of_mul h, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
      congrArg (WithZeroHSI.of h) (hpow31 (ops.add ops.one a))
  have hP_eq : 1 + x + x + x * x = 1 + x := by
    calc
      1 + x + x + x * x
        = 1 + (x + x + x) + (x * x + x * x + x * x) + x := by rw [h3u x, h3u (x * x)]; ring
      _ = 1 + (x + x + x) + (x * x + x * x + x * x) + x * x * x := by rw [hx3]
      _ = (1 + x) * (1 + x) * (1 + x) := by ring
      _ = 1 + x := hP3
  have hQ_eq : 1 + x + x = 1 + x + x * x := by
    calc
      1 + x + x = (1 + x) + x := rfl
      _ = (1 + x + x + x * x) + x := by rw [hP_eq]
      _ = 1 + (x + x + x) + x * x := by ring
      _ = 1 + x + x * x := by rw [h3u x]
  simp only [wilkieP_eq, wilkieQ_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  calc
    1 + x = 1 + x + x + x * x := hP_eq.symm
    _ = (1 + x + x * x) + x * x := by rw [hQ_eq]
    _ = 1 + (x + x + x) + x * x + x * x := by rw [h3u x]
    _ = 1 + x + x + x * x + x * x + x := by ring
    _ = 1 + x + x + x * x + x * x + x * x * x := by rw [hx3]
    _ = (1 + x + x * x) * (1 + x) := by ring

/-! ### Zhang's Integer-Collapse Lemmas (M01–M17) -/

/-- **(M01)**: `1 + a ≠ 1` (`main.tex:254`). -/
public theorem lemma_M01 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.one a ≠ ops.one := by
  intro heq
  apply lemma_L2 h hw (wilkieQ ops a)
  rw [wilkieP_eq, heq, h.one_mul]

/-- **(M02)**: `2 + a ≠ 1` (`main.tex:254`). -/
public theorem lemma_M02 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.two a ≠ ops.one := by
  intro heq
  apply lemma_L3 h hw (wilkieP ops a)
  apply WithZeroHSI.of_injective h
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  have hx : 1 + 1 + x = 1 := by
    simpa only [x, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
      congrArg (WithZeroHSI.of h) heq
  have hQ1 : 1 + x + x * x = 1 := by
    calc
      1 + x + x * x = (1 + 1 + x) + x + x * x := by rw [hx]
      _ = 1 + 1 + x * (1 + 1 + x) := by ring
      _ = 1 + 1 + x * 1 := by rw [hx]
      _ = 1 + 1 + x := by ring
      _ = 1 := hx
  simp only [wilkieP_eq, wilkieQ_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  rw [hQ1, _root_.one_mul]

/-- **(M03)**: `a + a ≠ 1` (`main.tex:255`). -/
public theorem lemma_M03 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add a a ≠ ops.one := by
  intro heq
  apply isWilkieWitness_iff.1 hw
  apply wilkie_of_mul_factor h (d := ops.add a (ops.mul a a))
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : x + x = 1 := by
      simpa only [x, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
        congrArg (WithZeroHSI.of h) heq
    simp only [wilkieR_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
      WithZeroHSI.of_one h]
    calc
      1 + x * x * x = (x + x) + x * x * x := by rw [hx]
      _ = x + 1 * x + x * x * x := by ring
      _ = x + (x + x) * x + x * x * x := by rw [hx]
      _ = (1 + x) * (x + x * x) := by ring
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : x + x = 1 := by
      simpa only [x, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
        congrArg (WithZeroHSI.of h) heq
    simp only [wilkieS_eq, wilkieQ_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
      WithZeroHSI.of_one h]
    calc
      1 + x * x + x * x * (x * x)
        = (x + x) + x * x + x * x * (x * x) := by rw [hx]
      _ = x + 1 * x + 1 * (x * x) + x * x * (x * x) := by ring
      _ = x + (x + x) * x + (x + x) * (x * x) + x * x * (x * x) := by rw [hx]
      _ = (1 + x + x * x) * (x + x * x) := by ring

/-- **(M04)**: `a · a ≠ 1` (`main.tex:256`). -/
public theorem lemma_M04 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul a a ≠ ops.one := by
  intro heq
  apply lemma_L1 h hw (ops.mul a b)
  rw [← h.mul_assoc, heq, h.one_mul]

/-- **(M05)**: `1 + a · a ≠ 1` (`main.tex:256`). -/
public theorem lemma_M05 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.one (ops.mul a a) ≠ ops.one := by
  intro heq
  apply lemma_L2 h hw ops.one
  rw [h.mul_one]
  rw [wilkieQ_eq, wilkieP_eq]
  rw [h.add_assoc, h.add_comm a (ops.mul a a), ← h.add_assoc, heq]

/-- **(M06)**: `a · a · a ≠ 1` (`main.tex:257`). -/
public theorem lemma_M06 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul (ops.mul a a) a ≠ ops.one := by
  intro heq
  apply lemma_L1 h hw (ops.mul (ops.mul a a) b)
  rw [← h.mul_assoc, h.mul_comm a (ops.mul a a), heq, h.one_mul]

/-- **(M07)**: `1 + a ≠ a` (`main.tex:258`). -/
public theorem lemma_M07 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.one a ≠ a := by
  intro heq
  apply lemma_L2 h hw a
  rw [wilkieQ_eq, wilkieP_eq]
  rw [h.add_mul, h.one_mul, heq]

/-- **(M08)**: `2 + a ≠ a` (`main.tex:258`). -/
public theorem lemma_M08 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.two a ≠ a := by
  intro heq
  apply isWilkieWitness_iff.1 hw
  apply wilkie_of_mul_factor h (d := wilkieQ ops a)
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : 1 + 1 + x = x := by
      simpa only [x, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
        congrArg (WithZeroHSI.of h) heq
    simp only [wilkieR_eq, wilkieP_eq, wilkieQ_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
      WithZeroHSI.of_one h]
    calc
      1 + x * x * x = 1 + x * x * (1 + 1 + x) := by rw [hx]
      _ = 1 + x * x + x * x + x * x * x := by ring
      _ = 1 + x * (1 + 1 + x) + x * x + x * x * x := by rw [hx]
      _ = (1 + x) * (1 + x + x * x) := by ring
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : 1 + 1 + x = x := by
      simpa only [x, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
        congrArg (WithZeroHSI.of h) heq
    simp only [wilkieS_eq, wilkieQ_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
      WithZeroHSI.of_one h]
    calc
      1 + x * x + x * x * (x * x)
        = 1 + x * x + x * x * x * x := by ring
      _ = 1 + x * (1 + 1 + x) + x * x * x * (1 + 1 + x) := by rw [hx]
      _ = 1 + x + x + x * x + x * x * x + x * x * x + x * x * (x * x) := by ring
      _ = 1 + x + x + x * x + x * x * (1 + 1 + x) + x * x * x + x * x * (x * x) := by rw [hx]
      _ = (1 + x + x * x) * (1 + x + x * x) := by ring

/-- **(M09)**: `a + a ≠ a` (`main.tex:259`). -/
public theorem lemma_M09 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add a a ≠ a := by
  intro heq
  apply lemma_L2 h hw (wilkieP ops a)
  apply WithZeroHSI.of_injective h
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  have hx : x + x = x := by
    simpa only [x, WithZeroHSI.of_add h] using congrArg (WithZeroHSI.of h) heq
  simp only [wilkieQ_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  calc
    1 + x + x * x = 1 + (x + x) + x * x := by rw [hx]
    _ = (1 + x) * (1 + x) := by ring

/-- **(M10)**: `a · a ≠ a` (`main.tex:260`). -/
public theorem lemma_M10 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul a a ≠ a := by
  intro heq
  apply isWilkieWitness_iff.1 hw
  apply wilkie_of_mul_factor h (d := ops.one)
  · rw [h.mul_one]; rw [wilkieR_eq, wilkieP_eq]; rw [heq, heq]
  · rw [h.mul_one]; rw [wilkieS_eq, wilkieQ_eq, wilkieP_eq]; rw [heq, heq]

/-- **(M11)**: `1 + a · a ≠ a` (`main.tex:260`). -/
public theorem lemma_M11 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.one (ops.mul a a) ≠ a := by
  intro heq
  apply lemma_L4 h hw ops.one
  rw [h.mul_one]
  apply WithZeroHSI.of_injective h
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  have hx : 1 + x * x = x := by
    simpa only [x, WithZeroHSI.of_add h, WithZeroHSI.of_mul h, WithZeroHSI.of_one h] using
      congrArg (WithZeroHSI.of h) heq
  simp only [wilkieS_eq, wilkieR_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  calc
    1 + x * x + x * x * (x * x) = 1 + x * x * (1 + x * x) := by ring
    _ = 1 + x * x * x := by rw [hx]

/-- **(M12)**: `2 + a ≠ 1 + a` (`main.tex:261`). -/
public theorem lemma_M12 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.two a ≠ ops.add ops.one a := by
  intro heq
  apply lemma_L2 h hw (wilkieP ops a)
  apply WithZeroHSI.of_injective h
  set x : WithZeroHSI ops h := WithZeroHSI.of h a
  have hx : 1 + 1 + x = 1 + x := by
    simpa only [x, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_one h] using
      congrArg (WithZeroHSI.of h) heq
  simp only [wilkieQ_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
    WithZeroHSI.of_one h]
  calc
    1 + x + x * x = 1 + (1 + x) * x := by ring
    _ = 1 + (1 + 1 + x) * x := by rw [hx]
    _ = (1 + x) * (1 + x) := by ring

/-- **(M13)**: `a · a ≠ 1 + a` (`main.tex:262`). -/
public theorem lemma_M13 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul a a ≠ ops.add ops.one a := by
  intro heq
  apply lemma_L2 h hw ops.two
  rw [wilkieQ_eq, wilkieP_eq, HSIOps.two_eq]
  rw [heq, h.mul_add, h.mul_one]

/-- **(M14)**: `a · a · a ≠ 1 + a` (`main.tex:263`). -/
public theorem lemma_M14 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul (ops.mul a a) a ≠ ops.add ops.one a := by
  intro heq
  apply lemma_L2 h hw (ops.mul a a)
  rw [wilkieQ_eq, wilkieP_eq]
  rw [h.add_mul, h.one_mul, h.mul_comm a (ops.mul a a), heq, h.add_comm]

/-- **(M15)**: `a · a ≠ 2 + a` (`main.tex:264`). -/
public theorem lemma_M15 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul a a ≠ ops.add ops.two a := by
  intro heq
  apply isWilkieWitness_iff.1 hw
  apply wilkie_of_mul_factor h (d := ops.three)
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : x * x = 1 + 1 + x := by
      simpa only [x, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
        WithZeroHSI.of_one h] using congrArg (WithZeroHSI.of h) heq
    simp only [wilkieR_eq, wilkieP_eq, HSIOps.three_eq, HSIOps.two_eq,
      WithZeroHSI.of_add h, WithZeroHSI.of_mul h, WithZeroHSI.of_one h]
    calc
      1 + x * x * x = 1 + (1 + 1 + x) * x := by rw [hx]
      _ = 1 + x + x + x * x := by ring
      _ = 1 + x + x + (1 + 1 + x) := by rw [hx]
      _ = (1 + x) * (1 + 1 + 1) := by ring
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : x * x = 1 + 1 + x := by
      simpa only [x, HSIOps.two_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
        WithZeroHSI.of_one h] using congrArg (WithZeroHSI.of h) heq
    simp only [wilkieS_eq, wilkieQ_eq, wilkieP_eq, HSIOps.three_eq, HSIOps.two_eq,
      WithZeroHSI.of_add h, WithZeroHSI.of_mul h, WithZeroHSI.of_one h]
    calc
      1 + x * x + x * x * (x * x)
        = 1 + (1 + 1 + x) + (1 + 1 + x) * (1 + 1 + x) := by rw [hx]
      _ = 1 + 1 + 1 + 1 + 1 + 1 + 1 + x + x + x + x + x + x * x := by ring
      _ = 1 + 1 + 1 + 1 + 1 + 1 + 1 + x + x + x + x + x + (1 + 1 + x) := by rw [hx]
      _ = (1 + x + (1 + 1 + x)) * (1 + 1 + 1) := by ring
      _ = (1 + x + x * x) * (1 + 1 + 1) := by rw [hx]

/-- **(M16)**: `a · a ≠ a + a` (`main.tex:265`). -/
public theorem lemma_M16 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.mul a a ≠ ops.add a a := by
  intro heq
  apply isWilkieWitness_iff.1 hw
  apply wilkie_of_mul_factor h (d := wilkieP ops a)
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : x * x = x + x := by
      simpa only [x, WithZeroHSI.of_add h, WithZeroHSI.of_mul h] using
        congrArg (WithZeroHSI.of h) heq
    simp only [wilkieR_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
      WithZeroHSI.of_one h]
    calc
      1 + x * x * x = 1 + (x + x) * x := by rw [hx]
      _ = 1 + x * x + x * x := by ring
      _ = 1 + (x + x) + x * x := by rw [hx]
      _ = (1 + x) * (1 + x) := by ring
  · apply WithZeroHSI.of_injective h
    set x : WithZeroHSI ops h := WithZeroHSI.of h a
    have hx : x * x = x + x := by
      simpa only [x, WithZeroHSI.of_add h, WithZeroHSI.of_mul h] using
        congrArg (WithZeroHSI.of h) heq
    simp only [wilkieS_eq, wilkieQ_eq, wilkieP_eq, WithZeroHSI.of_add h, WithZeroHSI.of_mul h,
      WithZeroHSI.of_one h]
    calc
      1 + x * x + x * x * (x * x)
        = 1 + x * x + x * x * (x + x) := by rw [hx]
      _ = 1 + x * x + x * x * x + x * x * x := by ring
      _ = 1 + (x + x) + (x + x) * x + x * x * x := by rw [hx]
      _ = (1 + x + x * x) * (1 + x) := by ring

/-- **(M17)**: `1 + a · a ≠ a · a` (`main.tex:266`). -/
public theorem lemma_M17 {a b : A} (hw : IsWilkieWitness ops a b) :
    ops.add ops.one (ops.mul a a) ≠ ops.mul a a := by
  intro heq
  apply lemma_L2 h hw a
  rw [wilkieQ_eq, wilkieP_eq]
  rw [h.add_mul, h.one_mul, h.add_assoc, h.add_comm a (ops.mul a a), ← h.add_assoc, heq]

/-! ### Minimum Cardinality `≥ 5` and Canonical Relabeling on `Fin n` -/

/-- Helper 5-tuple function `Fin 5 → A` listing `(1, 2, 3, a, b)`. -/
@[expose] public def fiveTuple (x₀ x₁ x₂ x₃ x₄ : A) : Fin 5 → A
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃
  | ⟨_, _⟩ => x₄

/-- The five elements `1, 2, 3, a, b` are pairwise distinct in any HSI countermodel with witness
`(a, b)` (`main.tex:226–229, 243–248`). -/
public theorem five_distinct_of_witness {a b : A} (hw : IsWilkieWitness ops a b) :
    Function.Injective (fiveTuple ops.one ops.two ops.three a b) := by
  have h12 : ops.one ≠ ops.two := one_ne_two h hw
  have h13 : ops.one ≠ ops.three := one_ne_three h hw
  have h23 : ops.two ≠ ops.three := two_ne_three h hw
  have ha1 : a ≠ ops.one := fun heq ↦ not_isInteger_left h hw ((ops.isInteger_iff a).2 ⟨1, heq⟩)
  have ha2 : a ≠ ops.two := fun heq ↦ not_isInteger_left h hw ((ops.isInteger_iff a).2 ⟨2, heq⟩)
  have ha3 : a ≠ ops.three := fun heq ↦ not_isInteger_left h hw ((ops.isInteger_iff a).2 ⟨3, heq⟩)
  have hb1 : b ≠ ops.one := fun heq ↦ not_isInteger_right h hw ((ops.isInteger_iff b).2 ⟨1, heq⟩)
  have hb2 : b ≠ ops.two := fun heq ↦ not_isInteger_right h hw ((ops.isInteger_iff b).2 ⟨2, heq⟩)
  have hb3 : b ≠ ops.three := fun heq ↦ not_isInteger_right h hw ((ops.isInteger_iff b).2 ⟨3, heq⟩)
  have hba : b ≠ a := witness_ne h hw
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [fiveTuple] at hij <;>
    first
    | rfl
    | exact absurd hij h12
    | exact absurd hij.symm h12
    | exact absurd hij h13
    | exact absurd hij.symm h13
    | exact absurd hij h23
    | exact absurd hij.symm h23
    | exact absurd hij ha1
    | exact absurd hij.symm ha1
    | exact absurd hij ha2
    | exact absurd hij.symm ha2
    | exact absurd hij ha3
    | exact absurd hij.symm ha3
    | exact absurd hij hb1
    | exact absurd hij.symm hb1
    | exact absurd hij hb2
    | exact absurd hij.symm hb2
    | exact absurd hij hb3
    | exact absurd hij.symm hb3
    | exact absurd hij hba
    | exact absurd hij.symm hba

/-- Every finite HSI countermodel to Wilkie's identity has cardinality at least `5`
(`main.tex:226–248, 289`). -/
public theorem five_le_card_of_gba [Fintype A] (hW : ¬ SatisfiesWilkie ops) :
    5 ≤ Fintype.card A := by
  obtain ⟨a, b, hw⟩ := not_satisfiesWilkie_iff.1 hW
  simpa using Fintype.card_le_of_injective _ (five_distinct_of_witness h hw)

end DivisibilityAndIntegerLemmas

/-- No HSI countermodel to Wilkie's identity has cardinality at most `4`. -/
public theorem no_gba_of_card_le_four {n : ℕ} (hn : n ≤ 4) : ¬ ExistsGBAOfCard n := by
  intro hex
  obtain ⟨ops, hHSI, hW⟩ := (existsGBAOfCard_iff n).1 hex
  have h5 := five_le_card_of_gba hHSI hW
  simp at h5
  omega

/-- Auxiliary lemma: given an injective map `f : Fin 5 → Fin n` (`5 ≤ n`), there exists a
bijection `e : Fin n ≃ Fin n` mapping `f i` to `⟨i.val, _⟩` for every `i : Fin 5`. -/
private theorem exists_equiv_fin_sending_five {n : ℕ} (hn : 5 ≤ n)
    (f : Fin 5 → Fin n) (hf : Function.Injective f) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin 5, e (f i) = ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ := by
  classical
  let g : Fin 5 → Fin n := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  have hg : Function.Injective g :=
    fun i j hij ↦ Fin.ext (congrArg (fun k : Fin n ↦ k.val) hij)
  let S : Finset (Fin n) := Finset.univ.image f
  let T : Finset (Fin n) := Finset.univ.image g
  have hScard : S.card = 5 := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hTcard : T.card = 5 := by rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hcompl : (Sᶜ : Finset (Fin n)).card = (Tᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hScard, hTcard]
  have hSmem : ∀ x, x ∈ S ↔ x ∈ Set.range f := fun x ↦ by simp [S]
  have hTmem : ∀ y, y ∈ T ↔ y ∈ Set.range g := fun y ↦ by simp [T]
  let eST' : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} :=
    (Equiv.subtypeEquivRight hSmem).trans <|
      (Equiv.ofInjective f hf).symm.trans <|
        (Equiv.ofInjective g hg).trans (Equiv.subtypeEquivRight (fun y ↦ (hTmem y).symm))
  let eCompl : {x : Fin n // x ∉ S} ≃ {y : Fin n // y ∉ T} :=
    (Equiv.subtypeEquivRight (fun x ↦ (Finset.mem_compl (s := S) (a := x)).symm)).trans <|
      (Finset.equivOfCardEq hcompl).trans
        (Equiv.subtypeEquivRight (fun y ↦ Finset.mem_compl (s := T) (a := y)))
  let e : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S)).symm.trans <|
      (Equiv.sumCongr eST' eCompl).trans (Equiv.sumCompl (· ∈ T))
  refine ⟨e, fun i ↦ ?_⟩
  have hmem : f i ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i)
  change e (f i) = g i
  simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, eST',
    Equiv.subtypeEquivRight_apply]
  have hleft : (Equiv.ofInjective f hf).symm ⟨f i, ⟨i, rfl⟩⟩ = i :=
    Equiv.ofInjective_symm_apply hf i
  simp only [hleft, Equiv.ofInjective_apply]

/-- Canonical relabeling theorem: for `n ≥ 5`, an `n`-element GBA exists if and only if there
exists an HSI-algebra on `Fin n` with `1 = 0`, `2 = 1`, `3 = 2` (so `1 + 1 = 2` and `2 + 1 = 3`)
and Wilkie witness `(a, b) = (3, 4)` (1-indexed `1, 2, 3, 4, 5`; `main.tex:228–229, 247–248,
289–294`). -/
public theorem exists_canonical_gba_on_fin {n : ℕ} (hn : 5 ≤ n) :
    ExistsGBAOfCard n ↔
      ∃ ops : HSIOps (Fin n),
        IsHSIAlgebra ops ∧
        ops.one = ⟨0, by omega⟩ ∧
        ops.add ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧
        ops.add ⟨1, by omega⟩ ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧
        IsWilkieWitness ops ⟨3, by omega⟩ ⟨4, by omega⟩ := by
  constructor
  · intro hex
    obtain ⟨ops, hHSI, hW⟩ := (existsGBAOfCard_iff n).1 hex
    obtain ⟨a, b, hw⟩ := not_satisfiesWilkie_iff.1 hW
    let f : Fin 5 → Fin n := fiveTuple ops.one ops.two ops.three a b
    have hf : Function.Injective f := five_distinct_of_witness hHSI hw
    obtain ⟨e, he⟩ := exists_equiv_fin_sending_five hn f hf
    let ops' : HSIOps (Fin n) := ops.transport e
    have h0 : e ops.one = ⟨0, by omega⟩ := he 0
    have h1 : e ops.two = ⟨1, by omega⟩ := he 1
    have h2 : e ops.three = ⟨2, by omega⟩ := he 2
    have h3 : e a = ⟨3, by omega⟩ := he 3
    have h4 : e b = ⟨4, by omega⟩ := he 4
    refine ⟨ops', ops.transport_isHSIAlgebra hHSI e, h0, ?_, ?_, ?_⟩
    · calc
        ops'.add ⟨0, by omega⟩ ⟨0, by omega⟩ = ops'.add (e ops.one) (e ops.one) := by rw [h0]
        _ = e (ops.add ops.one ops.one) := by
          simpa only [HSIOps.transportEquiv_toEquiv] using
            ((ops.transportEquiv e).map_add ops.one ops.one).symm
        _ = ⟨1, by omega⟩ := h1
    · calc
        ops'.add ⟨1, by omega⟩ ⟨0, by omega⟩ = ops'.add (e ops.two) (e ops.one) := by rw [h1, h0]
        _ = e (ops.add ops.two ops.one) := by
          simpa only [HSIOps.transportEquiv_toEquiv] using
            ((ops.transportEquiv e).map_add ops.two ops.one).symm
        _ = ⟨2, by omega⟩ := h2
    · rw [← h3, ← h4]
      simpa only [HSIOps.transportEquiv_toEquiv] using
        ((ops.transportEquiv e).isWilkieWitness_iff a b).2 hw
  · rintro ⟨ops, hHSI, _, _, _, hw⟩
    exact (existsGBAOfCard_iff n).2
      ⟨ops, hHSI, not_satisfiesWilkie_iff.2 ⟨⟨3, by omega⟩, ⟨4, by omega⟩, hw⟩⟩

/-! ### Algebraic Non-Existence of 5-Element Countermodels -/

/-- No 5-element HSI-algebra refutes Wilkie's identity (pure algebraic proof from Burris–Lee,
**(L1)**, **(L4)**, **(L5)**, and **(M01)**–**(M16)**). -/
public theorem no_gba_of_card_five : ¬ ExistsGBAOfCard 5 := by
  rw [exists_canonical_gba_on_fin (by omega)]
  rintro ⟨ops, h, hone, h11, h21, hw⟩
  set e1 : Fin 5 := 0
  set e2 : Fin 5 := 1
  set e3 : Fin 5 := 2
  set a : Fin 5 := 3
  set b : Fin 5 := 4
  change ops.one = e1 at hone
  change ops.add e1 e1 = e2 at h11
  change ops.add e2 e1 = e3 at h21
  change IsWilkieWitness ops a b at hw
  have htwo : ops.two = e2 := by rw [HSIOps.two_eq]; rw [hone]; exact h11
  have hthree : ops.three = e3 := by rw [HSIOps.three_eq]; rw [htwo, hone]; exact h21
  have ha2_ne1 : ops.mul a a ≠ e1 := by rw [← hone]; exact lemma_M04 h hw
  have ha2_nea : ops.mul a a ≠ a := lemma_M10 h hw
  have ha2_neb : ops.mul a a ≠ b := (lemma_L1 h hw a).symm
  have hP_ne1 : ops.add e1 a ≠ e1 := by rw [← hone]; exact lemma_M01 h hw
  have hP_nea : ops.add e1 a ≠ a := by rw [← hone]; exact lemma_M07 h hw
  have hP_nea2 : ops.add e1 a ≠ ops.mul a a := by
    rw [← hone]; exact (lemma_M13 h hw).symm
  have h2a_ne1 : ops.add e2 a ≠ e1 := by rw [← htwo, ← hone]; exact lemma_M02 h hw
  have h2a_nea : ops.add e2 a ≠ a := by rw [← htwo]; exact lemma_M08 h hw
  have h2a_neP : ops.add e2 a ≠ ops.add e1 a := by rw [← htwo, ← hone]; exact lemma_M12 h hw
  have h2a_nea2 : ops.add e2 a ≠ ops.mul a a := by rw [← htwo]; exact (lemma_M15 h hw).symm
  have h2a_eq : ops.add e2 a = ops.add e1 (ops.add e1 a) := by
    rw [← h11, h.add_assoc]
  have h31_mem : ops.add e3 e1 = e1 ∨ ops.add e3 e1 = e2 ∨ ops.add e3 e1 = e3 := by
    have h4int : ops.IsInteger (ops.add e3 e1) := (ops.isInteger_iff _).2 ⟨4, by
      change ops.add e3 e1 = ops.add (ops.add (ops.add ops.one ops.one) ops.one) ops.one
      rw [hone, h11, h21]⟩
    have h4a : ops.add e3 e1 ≠ a := fun heq ↦ not_isInteger_left h hw (by rw [← heq]; exact h4int)
    have h4b : ops.add e3 e1 ≠ b := fun heq ↦ not_isInteger_right h hw (by rw [← heq]; exact h4int)
    generalize ops.add e3 e1 = x at h4a h4b
    fin_cases x <;> simp_all [e1, e2, e3, a, b]
  have h31_ne1 : ops.add e3 e1 ≠ e1 := by
    intro h41
    have hstep : ∀ k : ℕ, ops.iterOne (k + 3) = ops.iterOne k := by
      intro k
      induction k with
      | zero =>
        change ops.add (ops.add (ops.add ops.one ops.one) ops.one) ops.one = ops.one
        rw [hone, h11, h21, h41]
      | succ k ih =>
        change ops.add (ops.iterOne (k + 3)) ops.one = ops.add (ops.iterOne k) ops.one
        rw [ih]
    have h16_eq_1 : ops.intElem 16 = e1 := by
      change ops.iterOne 15 = e1
      rw [show (15 : ℕ) = 12 + 3 from rfl, hstep,
        show (12 : ℕ) = 9 + 3 from rfl, hstep,
        show (9 : ℕ) = 6 + 3 from rfl, hstep,
        show (6 : ℕ) = 3 + 3 from rfl, hstep,
        show (3 : ℕ) = 0 + 3 from rfl, hstep]
      exact hone
    have h2_pow4 : ops.exp e2 (ops.intElem 4) = ops.intElem 16 := by
      rw [h.exp_intElem_eq_mulPow]
      have h2m : ops.mul e2 e2 = ops.intElem 4 := by
        rw [← htwo, ← HSIOps.intElem_two, ← h.intElem_mul]; rfl
      have h2m3 : ops.mul (ops.mul e2 e2) e2 = ops.intElem 8 := by
        rw [h2m, ← htwo, ← HSIOps.intElem_two, ← h.intElem_mul]; rfl
      change ops.mul (ops.mul (ops.mul e2 e2) e2) e2 = ops.intElem 16
      rw [h2m3, ← htwo, ← HSIOps.intElem_two, ← h.intElem_mul]; rfl
    have h4_eq_1 : ops.intElem 4 = ops.one := by
      change ops.add (ops.add (ops.add ops.one ops.one) ops.one) ops.one = ops.one
      rw [hone, h11, h21, h41]
    have h2_eq_1 : e2 = e1 := by
      calc
        e2 = ops.exp e2 ops.one := (h.exp_one e2).symm
        _ = ops.exp e2 (ops.intElem 4) := by rw [h4_eq_1]
        _ = ops.intElem 16 := h2_pow4
        _ = e1 := h16_eq_1
    exact absurd h2_eq_1 (by decide)
  have h31_23 : ops.add e3 e1 = e2 ∨ ops.add e3 e1 = e3 := by
    rcases h31_mem with h1 | h2 | h3
    · exact absurd h1 h31_ne1
    · exact Or.inl h2
    · exact Or.inr h3
  have haa_ne1 : ops.add a a ≠ e1 := by rw [← hone]; exact lemma_M03 h hw
  have haa_nea : ops.add a a ≠ a := lemma_M09 h hw
  have haa_nea2 : ops.add a a ≠ ops.mul a a := (lemma_M16 h hw).symm
  have haa_neb : ops.add a a ≠ b := by
    have : ops.add a a = ops.mul a e2 := by
      rw [← h11, h.mul_add, ← hone, h.mul_one]
    rw [this]
    exact (lemma_L1 h hw e2).symm
  have ha2_cases : ops.mul a a = e2 ∨ ops.mul a a = e3 := by
    generalize ops.mul a a = x at ha2_ne1 ha2_nea ha2_neb
    fin_cases x <;> simp_all [e1, e2, e3, a, b]
  have hP_cases : ops.add e1 a = e2 ∨ ops.add e1 a = e3 ∨ ops.add e1 a = b := by
    generalize ops.add e1 a = x at hP_ne1 hP_nea
    fin_cases x <;> simp_all [e1, e2, e3, a, b]
  have h2a_cases : ops.add e2 a = e2 ∨ ops.add e2 a = e3 ∨ ops.add e2 a = b := by
    generalize ops.add e2 a = x at h2a_ne1 h2a_nea
    fin_cases x <;> simp_all [e1, e2, e3, a, b]
  rcases ha2_cases with ha2 | ha2
  · rcases hP_cases with hP | hP | hP
    · exact absurd (hP.trans ha2.symm) hP_nea2
    · rw [h2a_eq, hP, h.add_comm e1 e3] at h2a_neP h2a_nea2
      rcases h31_23 with h42 | h43
      · exact h2a_nea2 (h42.trans ha2.symm)
      · exact h2a_neP h43
    · have h2a : ops.add e2 a = e3 := by
        rcases h2a_cases with h2a | h2a | h2a
        · exact absurd (h2a.trans ha2.symm) h2a_nea2
        · exact h2a
        · exact absurd (h2a.trans hP.symm) h2a_neP
      have haa : ops.add a a = e3 := by
        rw [ha2] at haa_nea2
        generalize ops.add a a = x at haa_ne1 haa_nea haa_nea2 haa_neb
        fin_cases x <;> simp_all [e1, e2, e3, a, b]
      have ha3 : ops.mul (ops.mul a a) a = e3 := by
        rw [ha2, ← h11, h.add_mul, ← hone, h.one_mul, haa]
      have ha4 : ops.mul (ops.mul a a) (ops.mul a a) = ops.add e3 e1 := by
        rw [ha2]
        calc
          ops.mul e2 e2 = ops.mul e2 (ops.add e1 e1) := by rw [h11]
          _ = ops.add (ops.mul e2 e1) (ops.mul e2 e1) := h.mul_add _ _ _
          _ = ops.add e2 e2 := by rw [← hone, h.mul_one]
          _ = ops.add e2 (ops.add e1 e1) := by rw [h11]
          _ = ops.add (ops.add e2 e1) e1 := (h.add_assoc _ _ _).symm
          _ = ops.add e3 e1 := by rw [h21]
      rcases h31_23 with h42 | h43
      · have h32 : ops.add e3 e2 = e3 := by
          calc
            ops.add e3 e2 = ops.add e3 (ops.add e1 e1) := by rw [h11]
            _ = ops.add (ops.add e3 e1) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e2 e1 := by rw [h42]
            _ = e3 := h21
        have hR : wilkieR ops a = e2 := by
          rw [wilkieR_eq, hone, ha3, h.add_comm e1 e3, h42]
        have hS : wilkieS ops a = e3 := by
          rw [wilkieS_eq, hone, ha4, ha2, h42, h.add_comm e1 e2, h21, h32]
        have hSR : ops.mul e3 e2 = e2 := by
          calc
            ops.mul e3 e2 = ops.mul e3 (ops.add e1 e1) := by rw [h11]
            _ = ops.add (ops.mul e3 e1) (ops.mul e3 e1) := h.mul_add _ _ _
            _ = ops.add e3 e3 := by rw [← hone, h.mul_one]
            _ = ops.add e3 (ops.add e2 e1) := by rw [h21]
            _ = ops.add (ops.add e3 e2) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e3 e1 := by rw [h32]
            _ = e2 := h42
        exact lemma_L5 h hw e2 (by rw [hR, hS, hSR])
      · have h32 : ops.add e3 e2 = e3 := by
          calc
            ops.add e3 e2 = ops.add e3 (ops.add e1 e1) := by rw [h11]
            _ = ops.add (ops.add e3 e1) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e3 e1 := congrArg (fun t ↦ ops.add t e1) h43
            _ = e3 := h43
        have h33 : ops.add e3 e3 = e3 := by
          calc
            ops.add e3 e3 = ops.add e3 (ops.add e2 e1) := by rw [h21]
            _ = ops.add (ops.add e3 e2) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e3 e1 := by rw [h32]
            _ = e3 := h43
        have hR : wilkieR ops a = e3 := by
          rw [wilkieR_eq, hone, ha3, h.add_comm e1 e3, h43]
        have hS : wilkieS ops a = e3 := by
          rw [wilkieS_eq, hone, ha4, ha2, h43, h.add_comm e1 e2, h21, h33]
        exact lemma_L4 h hw ops.one (by rw [hR, hS, h.mul_one])
  · rcases hP_cases with hP | hP | hP
    · rw [h2a_eq, hP, h.add_comm e1 e2, h21, ha2] at h2a_nea2
      exact h2a_nea2 rfl
    · exact absurd (hP.trans ha2.symm) hP_nea2
    · have h2a : ops.add e2 a = e2 := by
        rcases h2a_cases with h2a | h2a | h2a
        · exact h2a
        · exact absurd (h2a.trans ha2.symm) h2a_nea2
        · exact absurd (h2a.trans hP.symm) h2a_neP
      have haa : ops.add a a = e2 := by
        rw [ha2] at haa_nea2
        generalize ops.add a a = x at haa_ne1 haa_nea haa_nea2 haa_neb
        fin_cases x <;> simp_all [e1, e2, e3, a, b]
      have h33 : ops.add e3 e3 = e2 := by
        calc
          ops.add e3 e3 = ops.add (ops.mul a a) (ops.mul a a) := by rw [ha2]
          _ = ops.mul a (ops.add a a) := (h.mul_add a a a).symm
          _ = ops.mul a e2 := by rw [haa]
          _ = ops.add a a := by rw [← h11, h.mul_add, ← hone, h.mul_one]
          _ = e2 := haa
      rcases h31_23 with h42 | h43
      · have ha3 : ops.mul (ops.mul a a) a = e2 := by
          rw [ha2]
          calc
            ops.mul e3 a = ops.mul (ops.add e2 e1) a := by rw [h21]
            _ = ops.add (ops.mul e2 a) (ops.mul e1 a) := h.add_mul _ _ _
            _ = ops.add (ops.mul (ops.add e1 e1) a) a := by rw [← hone, h.one_mul, hone, h11]
            _ = ops.add (ops.add (ops.mul e1 a) (ops.mul e1 a)) a := by rw [h.add_mul]
            _ = ops.add (ops.add a a) a := by rw [← hone, h.one_mul]
            _ = ops.add e2 a := by rw [haa]
            _ = e2 := h2a
        have hR : wilkieR ops a = e3 := by
          rw [wilkieR_eq, hone, ha3, h.add_comm e1 e2, h21]
        have h22 : ops.add e2 e2 = e2 := by
          calc
            ops.add e2 e2 = ops.add e2 (ops.add e1 e1) := by rw [h11]
            _ = ops.add (ops.add e2 e1) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e3 e1 := by rw [h21]
            _ = e2 := h42
        have h23 : ops.add e2 e3 = e3 := by
          calc
            ops.add e2 e3 = ops.add e2 (ops.add e2 e1) := by rw [h21]
            _ = ops.add (ops.add e2 e2) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e2 e1 := by rw [h22]
            _ = e3 := h21
        have ha4 : ops.mul (ops.mul a a) (ops.mul a a) = e3 := by
          rw [ha2]
          calc
            ops.mul e3 e3 = ops.mul e3 (ops.add e2 e1) := by rw [h21]
            _ = ops.add (ops.mul e3 e2) (ops.mul e3 e1) := h.mul_add _ _ _
            _ = ops.add (ops.mul e3 (ops.add e1 e1)) e3 := by rw [← hone, h.mul_one, hone, h11]
            _ = ops.add (ops.add (ops.mul e3 e1) (ops.mul e3 e1)) e3 := by rw [h.mul_add]
            _ = ops.add (ops.add e3 e3) e3 := by rw [← hone, h.mul_one]
            _ = ops.add e2 e3 := by rw [h33]
            _ = e3 := h23
        have hS : wilkieS ops a = e3 := by
          rw [wilkieS_eq, hone, ha4, ha2, h.add_comm e1 e3, h42, h23]
        exact lemma_L4 h hw ops.one (by rw [hR, hS, h.mul_one])
      · have h32 : ops.add e3 e2 = e3 := by
          calc
            ops.add e3 e2 = ops.add e3 (ops.add e1 e1) := by rw [h11]
            _ = ops.add (ops.add e3 e1) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e3 e1 := congrArg (fun t ↦ ops.add t e1) h43
            _ = e3 := h43
        have h33_eq3 : ops.add e3 e3 = e3 := by
          calc
            ops.add e3 e3 = ops.add e3 (ops.add e2 e1) := by rw [h21]
            _ = ops.add (ops.add e3 e2) e1 := (h.add_assoc _ _ _).symm
            _ = ops.add e3 e1 := by rw [h32]
            _ = e3 := h43
        have : e2 = e3 := h33.symm.trans h33_eq3
        exact absurd this (by decide)

/-- Combined algebraic lower bound: no HSI countermodel to Wilkie's identity has size `≤ 5`. -/
public theorem no_gba_of_card_le_five {n : ℕ} (hn : n ≤ 5) : ¬ ExistsGBAOfCard n := by
  by_cases h4 : n ≤ 4
  · exact no_gba_of_card_le_four h4
  · have h5 : n = 5 := by omega
    subst h5
    exact no_gba_of_card_five

end Papers.arxiv_2608_16406
