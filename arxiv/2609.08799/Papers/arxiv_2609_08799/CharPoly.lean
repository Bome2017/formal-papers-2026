module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2609_08799.Simplicity

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomials of Conjugate `(m, q)`-ary Partitions

This file formalizes Definition 3.1 through Lemma 3.6 of Dietz, Flowers, and Lockard (2026),
*A study of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`), associating a
unique bivariate characteristic polynomial `χ(A) ∈ ℤ[m, q]` (`MvPolynomial (Fin 2) ℤ`) to each
`(R, M)` generating sequence `A`, and proving evaluation recovery, multiplicity-sum expansion,
injectivity, scaling laws, and one- and two-block formulas.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.mVar`,
  `Papers.arxiv_2609_08799.ConjAryPartition.qVar`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly`: the characteristic polynomial
  `χ(A) ∈ ℤ[m, q]`, evaluation recovery `(eval ![m, q] (charPoly ops)) = μ.size`,
  multiplicity-sum expansion `charPoly_eq_partialSum_formula`, and injectivity
  `charPoly_injective`.
- `Papers.arxiv_2609_08799.ConjAryPartition.example_charPoly_M2R`,
  `Papers.arxiv_2609_08799.ConjAryPartition.example_charPoly_M2R2_MRMR`: concrete `(5, 3)` and
  two-block characteristic polynomial examples.
- `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_replicate_R_append_replicate_M`: scaling
  law `χ(R^t A M^s) = m^s q^t χ(A)`.
- `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_single_block`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_two_blocks`: one-block and two-block
  explicit formulas.

## Source correspondence

- Definition 3.1: `charPoly`, `charPoly_eq_partialSum_formula`,
  `eval_charPoly`, `charPoly_injective`.
- Examples 3.2–3.3: `example_charPoly_M2R`, `example_charPoly_M2R2_MRMR`.
- Lemma 3.4: `charPoly_replicate_R_append_replicate_M`.
- Lemma 3.5: `charPoly_single_block`.
- Lemma 3.6: `charPoly_two_blocks`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section CharacteristicPolynomial

/-- Indeterminate `m` in `ℤ[m, q]`. -/
@[expose]
noncomputable def mVar : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- Definitional equation for `mVar`. -/
theorem mVar_def : mVar = MvPolynomial.X 0 := by rfl

/-- Indeterminate `q` in `ℤ[m, q]`. -/
@[expose]
noncomputable def qVar : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

/-- Definitional equation for `qVar`. -/
theorem qVar_def : qVar = MvPolynomial.X 1 := by rfl

/-- Characteristic polynomial `χ(A) ∈ ℤ[m, q]` of an `(R, M)` operator sequence `A`. -/
noncomputable def charPoly : List RMOp → MvPolynomial (Fin 2) ℤ
  | [] => 1
  | .R :: ops => qVar * charPoly ops
  | .M :: ops => charPoly ops + mVar ^ (ops.count .M + 1) - mVar ^ (ops.count .M)

@[simp]
theorem charPoly_nil : charPoly [] = 1 := by rw [charPoly]

@[simp]
theorem charPoly_cons_R (ops : List RMOp) :
    charPoly (.R :: ops) = qVar * charPoly ops := by rw [charPoly]

@[simp]
theorem charPoly_cons_M (ops : List RMOp) :
    charPoly (.M :: ops) = charPoly ops + mVar ^ (ops.count .M + 1) - mVar ^ (ops.count .M) := by
  rw [charPoly]

/-- Evaluation of `mVar` at `![m, q]` equals `m`. -/
@[simp]
theorem eval_mVar (m q : ℤ) : MvPolynomial.eval ![m, q] mVar = m := by simp [mVar]

/-- Evaluation of `qVar` at `![m, q]` equals `q`. -/
@[simp]
theorem eval_qVar (m q : ℤ) : MvPolynomial.eval ![m, q] qVar = q := by simp [qVar]

/-- Evaluating `charPoly ops` at `(m, q)` recovers the partitioned integer
`(applyRM hm hq ops (trivial m q)).size` for every `m, q ≥ 2`. -/
theorem eval_charPoly {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    MvPolynomial.eval ![ (m : ℤ), (q : ℤ) ] (charPoly ops) =
      ((applyRM hm hq ops (trivial m q)).size : ℤ) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R =>
      simp only [charPoly_cons_R, map_mul, eval_qVar, applyRM_cons_R, raise_size, Nat.cast_mul]
      rw [ih]
    | M =>
      simp only [charPoly_cons_M, map_sub, map_add, map_pow, eval_mVar, applyRM_cons_M]
      have hadd := migrate_size_add hm (applyRM hm hq ops (trivial m q))
      have hmax : (applyRM hm hq ops (trivial m q)).maxExp = ops.count .M := by
        rw [applyRM_maxExp, maxExp_trivial hm, zero_add]
      have haddZ : ((migrate hm (applyRM hm hq ops (trivial m q))).size : ℤ) +
          (m : ℤ) ^ (ops.count .M) =
          ((applyRM hm hq ops (trivial m q)).size : ℤ) + (m : ℤ) ^ (ops.count .M + 1) := by
        rw [← hmax]; exact_mod_cast hadd
      linarith

/-- Sequence of partial-sum `q`-exponents `[t_0, ..., t_k]` of `ops(1)_m`. -/
def partialExpSeq : List RMOp → List ℕ
  | [] => [0]
  | .R :: ops => (partialExpSeq ops).map (· + 1)
  | .M :: ops => partialExpSeq ops ++ [0]

@[simp]
theorem partialExpSeq_nil : partialExpSeq [] = [0] := by rw [partialExpSeq]

@[simp]
theorem partialExpSeq_cons_R (ops : List RMOp) :
    partialExpSeq (.R :: ops) = (partialExpSeq ops).map (· + 1) := by rw [partialExpSeq]

@[simp]
theorem partialExpSeq_cons_M (ops : List RMOp) :
    partialExpSeq (.M :: ops) = partialExpSeq ops ++ [0] := by rw [partialExpSeq]

/-- The length of `partialExpSeq ops` is `ops.count .M + 1`. -/
@[simp]
theorem length_partialExpSeq (ops : List RMOp) :
    (partialExpSeq ops).length = ops.count .M + 1 := by
  induction ops with
  | nil => simp
  | cons op ops ih => cases op <;> simp [ih]

/-- Entry `r` of `partialExpSeq ops` gives the exact `q`-exponent of `partialSum r`. -/
theorem partialSum_eq_pow_partialExpSeq {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    ∀ r (hr : r < (partialExpSeq ops).length),
      (applyRM hm hq ops (trivial m q)).partialSum r = q ^ (partialExpSeq ops)[r] := by
  induction ops with
  | nil =>
    intro r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [← totalMult_eq_partialSum_zero hm, totalMult_trivial]
  | cons op ops ih =>
    intro r hr
    cases op with
    | R =>
      simp only [partialExpSeq_cons_R, List.getElem_map, applyRM_cons_R, raise_partialSum,
        pow_succ']
      rw [ih r (by simpa using hr)]
    | M =>
      have hmax : (applyRM hm hq ops (trivial m q)).maxExp = ops.count .M := by
        rw [applyRM_maxExp, maxExp_trivial hm, zero_add]
      have hlen : (partialExpSeq ops).length = ops.count .M + 1 := length_partialExpSeq ops
      have hr' : r < ops.count .M + 1 + 1 := by
        simpa [partialExpSeq_cons_M, hlen] using hr
      rw [applyRM_cons_M]
      by_cases hrtop : r = ops.count .M + 1
      · subst hrtop
        have hget : (partialExpSeq (.M :: ops))[ops.count .M + 1]'hr = 0 := by
          simp only [partialExpSeq_cons_M]
          rw [List.getElem_append_right (by omega : (partialExpSeq ops).length ≤ ops.count .M + 1)]
          simp [hlen]
        rw [hget, ← hmax, migrate_partialSum_succ, pow_zero]
      · have hget : (partialExpSeq (.M :: ops))[r]'hr =
            (partialExpSeq ops)[r]'(by omega) := by
          simp only [partialExpSeq_cons_M]
          exact List.getElem_append_left (by omega : r < (partialExpSeq ops).length)
        rw [hget, migrate_partialSum_le hm _ (by omega : r ≤ _), ih r (by omega)]

/-- `charPoly ops` equals the multiplicity sum
`q^{t_k} m^k + ∑ i < k, (q^{t_i} - q^{t_{i+1}}) m^i` in `ℤ[m, q]`. -/
theorem charPoly_eq_partialSum_formula (ops : List RMOp) :
    let k := ops.count .M
    let t (i : ℕ) := (partialExpSeq ops).getD i 0
    charPoly ops = qVar ^ t k * mVar ^ k +
      ∑ i ∈ Finset.range k, (qVar ^ t i - qVar ^ t (i + 1)) * mVar ^ i := by
  induction ops with
  | nil => simp [List.getD]
  | cons op ops ih =>
    dsimp only at ih ⊢
    set k := ops.count .M
    have hlen : (partialExpSeq ops).length = k + 1 := length_partialExpSeq ops
    cases op with
    | R =>
      have hcount : (.R :: ops).count .M = k := by simp [k]
      have hget : ∀ i ≤ k, (partialExpSeq (.R :: ops)).getD i 0 =
          (partialExpSeq ops).getD i 0 + 1 := fun i hi ↦ by
        simp [partialExpSeq_cons_R, List.getD, hlen, show i < k + 1 by omega]
      rw [charPoly_cons_R, ih, hcount, hget k le_rfl, mul_add, Finset.mul_sum, ← mul_assoc,
        mul_comm qVar (qVar ^ _), ← pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hget i hi.le, hget (i + 1) hi, pow_add, pow_add, pow_one]; ring
    | M =>
      have hcount : (.M :: ops).count .M = k + 1 := by simp [k]
      have hget_le : ∀ i ≤ k, (partialExpSeq (.M :: ops)).getD i 0 =
          (partialExpSeq ops).getD i 0 := fun i hi ↦ by
        simp only [partialExpSeq_cons_M, List.getD]; rw [List.getElem?_append_left (by omega)]
      have hget_top : (partialExpSeq (.M :: ops)).getD (k + 1) 0 = 0 := by
        simp [partialExpSeq_cons_M, List.getD, hlen]
      rw [charPoly_cons_M, ih, hcount, hget_top, pow_zero, one_mul, Finset.sum_range_succ,
        hget_le k le_rfl, hget_top, pow_zero]
      have hsum : ∑ i ∈ Finset.range k,
            (qVar ^ (partialExpSeq (.M :: ops)).getD i 0 -
              qVar ^ (partialExpSeq (.M :: ops)).getD (i + 1) 0) * mVar ^ i =
          ∑ i ∈ Finset.range k,
            (qVar ^ (partialExpSeq ops).getD i 0 -
              qVar ^ (partialExpSeq ops).getD (i + 1) 0) * mVar ^ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; rw [hget_le i hi.le, hget_le (i + 1) hi]
      rw [hsum]; ring

private noncomputable def evalQZero : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![Polynomial.X, 0]

@[simp]
private lemma evalQZero_mVar : evalQZero mVar = Polynomial.X := by simp [evalQZero, mVar]

@[simp]
private lemma evalQZero_qVar : evalQZero qVar = 0 := by simp [evalQZero, qVar]

private lemma evalQZero_charPoly_ne_nil (ops : List RMOp) :
    (evalQZero (charPoly ops)).natDegree ≤ ops.count .M ∧
      (∀ (_op : RMOp) (rest : List RMOp),
        ops = .M :: rest → (evalQZero (charPoly ops)).coeff (ops.count .M) = 1) := by
  induction ops with
  | nil => simp [evalQZero]
  | cons op ops ih =>
    cases op with
    | R =>
      simp only [charPoly_cons_R, map_mul, evalQZero_qVar, zero_mul, Polynomial.natDegree_zero,
        List.count_cons_of_ne (by decide : RMOp.R ≠ .M), Nat.zero_le, true_and]
      intro _ _ h; simp at h
    | M =>
      have hdeg : (evalQZero (charPoly ops)).natDegree ≤ ops.count .M := ih.1
      have hM : evalQZero (charPoly (.M :: ops)) =
          evalQZero (charPoly ops) + Polynomial.X ^ (ops.count .M + 1) -
            Polynomial.X ^ ops.count .M := by simp [charPoly_cons_M]
      have hcoeff_top : (evalQZero (charPoly (.M :: ops))).coeff (ops.count .M + 1) = 1 := by
        have hlt : (evalQZero (charPoly ops)).natDegree < ops.count .M + 1 := by omega
        rw [hM, Polynomial.coeff_sub, Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp [Polynomial.coeff_X_pow]
      have hdeg' : (evalQZero (charPoly (.M :: ops))).natDegree ≤ ops.count .M + 1 := by
        rw [hM]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (by omega) (le_trans (Polynomial.natDegree_X_pow_le _) le_rfl))
        · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
      refine ⟨by simpa using hdeg', fun _ _ _ ↦ by simpa using hcoeff_top⟩

private lemma charPoly_ne_one_of_ne_nil {op : RMOp} {ops : List RMOp} :
    charPoly (op :: ops) ≠ 1 := by
  intro heq
  have hev := congrArg (MvPolynomial.eval ![((2 : ℕ) : ℤ), ((2 : ℕ) : ℤ)]) heq
  rw [eval_charPoly (m := 2) (q := 2) (by omega) (by omega) (op :: ops), map_one] at hev
  have h1 : 1 < (applyRM (m := 2) (q := 2) (by omega) (by omega) (op :: ops)
      (trivial 2 2)).size := by
    cases op with
    | R =>
      rw [applyRM_cons_R, raise_size]
      have hpos := (applyRM (m := 2) (q := 2) (by omega) (by omega) ops (trivial 2 2)).size_pos
      omega
    | M =>
      rw [applyRM_cons_M]
      have hadd := migrate_size_add (by omega : 2 ≤ 2)
        (applyRM (m := 2) (q := 2) (by omega) (by omega) ops (trivial 2 2))
      have hpos := (applyRM (m := 2) (q := 2) (by omega) (by omega) ops (trivial 2 2)).size_pos
      have hpow : 2 ^ (applyRM (m := 2) (q := 2) (by omega) (by omega) ops (trivial 2 2)).maxExp <
          2 ^ ((applyRM (m := 2) (q := 2) (by omega) (by omega) ops (trivial 2 2)).maxExp + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega
  omega

/-- Each `(R, M)` generating sequence has a unique characteristic polynomial in `ℤ[m, q]`. -/
theorem charPoly_injective : Function.Injective charPoly := by
  intro ops₁ ops₂ h
  induction ops₁ generalizing ops₂ with
  | nil =>
    cases ops₂ with
    | nil => rfl
    | cons _ _ => exact absurd h.symm charPoly_ne_one_of_ne_nil
  | cons op₁ ops₁ ih =>
    cases ops₂ with
    | nil => exact absurd h charPoly_ne_one_of_ne_nil
    | cons op₂ ops₂ =>
      cases op₁ <;> cases op₂
      · simp only [charPoly_cons_R] at h
        exact congrArg (.R :: ·) (ih (mul_left_cancel₀ (MvPolynomial.X_ne_zero 1) h))
      · exfalso
        have hz := congrArg evalQZero h
        simp only [charPoly_cons_R, map_mul, evalQZero_qVar, zero_mul] at hz
        have hc := (evalQZero_charPoly_ne_nil (.M :: ops₂)).2 .M ops₂ rfl
        rw [← hz] at hc; simp at hc
      · exfalso
        have hz := congrArg evalQZero h
        simp only [charPoly_cons_R, map_mul, evalQZero_qVar, zero_mul] at hz
        have hc := (evalQZero_charPoly_ne_nil (.M :: ops₁)).2 .M ops₁ rfl
        rw [hz] at hc; simp at hc
      · have hlt_absurd : ∀ a b : List RMOp,
            charPoly (.M :: a) = charPoly (.M :: b) → a.count .M < b.count .M → False := by
          intro a b hab hlt
          have hz := congrArg evalQZero hab
          have hc1 := Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (evalQZero_charPoly_ne_nil (.M :: a)).1 (by simp; omega) :
              (evalQZero (charPoly (.M :: a))).natDegree < (.M :: b).count .M)
          have hc2 := (evalQZero_charPoly_ne_nil (.M :: b)).2 .M b rfl
          rw [hz, hc2] at hc1; omega
        have hcount : ops₁.count .M = ops₂.count .M := by
          rcases lt_trichotomy (ops₁.count .M) (ops₂.count .M) with hlt | heq | hgt
          · exact absurd hlt (fun h1 ↦ hlt_absurd ops₁ ops₂ h h1)
          · exact heq
          · exact absurd hgt (fun h1 ↦ hlt_absurd ops₂ ops₁ h.symm h1)
        simp only [charPoly_cons_M, hcount] at h
        have hsub : charPoly ops₁ = charPoly ops₂ := by
          have h' := congrArg (fun p ↦ p - mVar ^ (ops₂.count .M + 1) + mVar ^ (ops₂.count .M)) h
          simpa using h'
        exact congrArg (.M :: ·) (ih hsub)

end CharacteristicPolynomial

section Section3ExamplesAndLemmas

/-- Characteristic polynomials `χ(M^2 R) = m^2 + q - 1` and `χ(R^3) = q^3`, both evaluating to
`27` at `(5, 3)`. -/
theorem example_charPoly_M2R :
    charPoly [.M, .M, .R] = mVar ^ 2 + qVar - 1 ∧
      charPoly [.R, .R, .R] = qVar ^ 3 ∧
      MvPolynomial.eval ![ (5 : ℤ), (3 : ℤ) ] (charPoly [.M, .M, .R]) = 27 ∧
      MvPolynomial.eval ![ (5 : ℤ), (3 : ℤ) ] (charPoly [.R, .R, .R]) = 27 := by
  have h1 : charPoly [.M, .M, .R] = mVar ^ 2 + qVar - 1 := by simp [charPoly]; ring
  have h2 : charPoly [.R, .R, .R] = qVar ^ 3 := by simp [charPoly]; ring
  refine ⟨h1, h2, ?_, ?_⟩ <;> [rw [h1]; rw [h2]] <;> norm_num

/-- Characteristic polynomials `χ(M^2 R^2) = m^2 + q^2 - 1` and
`χ(MRMR) = m^2 - m + m q - q + q^2`. -/
theorem example_charPoly_M2R2_MRMR :
    charPoly [.M, .M, .R, .R] = mVar ^ 2 + qVar ^ 2 - 1 ∧
      charPoly [.M, .R, .M, .R] = mVar ^ 2 - mVar + mVar * qVar - qVar + qVar ^ 2 := by
  constructor <;> · simp [charPoly]; ring

/-- Prepending `R^t` multiplies `charPoly` by `q^t`. -/
theorem charPoly_replicate_R_append (t : ℕ) (ops : List RMOp) :
    charPoly (List.replicate t .R ++ ops) = qVar ^ t * charPoly ops := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, charPoly_cons_R, ih, pow_add, pow_one]; ring

/-- Appending `M^s` on the right multiplies `charPoly` by `m^s`. -/
theorem charPoly_append_replicate_M (ops : List RMOp) (s : ℕ) :
    charPoly (ops ++ List.replicate s .M) = mVar ^ s * charPoly ops := by
  induction ops with
  | nil =>
    rw [List.nil_append, charPoly_nil, mul_one]
    induction s with
    | zero => simp
    | succ s ih =>
      rw [List.replicate_succ, charPoly_cons_M, ih, count_M_replicate_M, pow_add, pow_one]
      ring
  | cons op ops ih =>
    cases op with
    | R => rw [List.cons_append, charPoly_cons_R, ih, charPoly_cons_R]; ring
    | M =>
      rw [List.cons_append, charPoly_cons_M, ih, charPoly_cons_M, List.count_append,
        count_M_replicate_M]
      have h1 : mVar ^ (ops.count .M + s + 1) = mVar ^ s * mVar ^ (ops.count .M + 1) := by
        rw [← pow_add]; ring_nf
      have h2 : mVar ^ (ops.count .M + s) = mVar ^ s * mVar ^ (ops.count .M) := by
        rw [← pow_add]; ring_nf
      rw [h1, h2]; ring

/-- Prepending `M^u` adds `m^(k + u) - m^k` where `k = tail.count .M`. -/
theorem charPoly_replicate_M_append (u : ℕ) (tail : List RMOp) :
    charPoly (List.replicate u .M ++ tail) =
      charPoly tail + mVar ^ (tail.count .M + u) - mVar ^ (tail.count .M) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append, charPoly_cons_M, ih, List.count_append,
      count_M_replicate_M, add_comm u (tail.count .M), add_assoc (tail.count .M) u 1]
    ring

/-- Appending a single `R` on the right adds `q^(t + 1) - q^t` where `t = ops.count .R`. -/
theorem charPoly_append_R (ops : List RMOp) :
    charPoly (ops ++ [.R]) =
      charPoly ops + qVar ^ (ops.count .R + 1) - qVar ^ (ops.count .R) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R =>
      rw [List.cons_append, charPoly_cons_R, ih, charPoly_cons_R, List.count_cons_self,
        pow_add, pow_add, pow_add, pow_one]
      ring
    | M =>
      have hcM : (ops ++ [RMOp.R]).count RMOp.M = ops.count RMOp.M := by
        rw [List.count_append, show ([RMOp.R] : List RMOp).count RMOp.M = 0 by rfl, add_zero]
      have hcR : (RMOp.M :: ops).count RMOp.R = ops.count RMOp.R :=
        List.count_cons_of_ne (by decide : RMOp.M ≠ RMOp.R)
      rw [List.cons_append, charPoly_cons_M, ih, charPoly_cons_M, hcM, hcR]
      ring

/-- Scaling law `χ(R^t A M^s) = m^s q^t χ(A)`. -/
theorem charPoly_replicate_R_append_replicate_M (t : ℕ) (ops : List RMOp) (s : ℕ) :
    charPoly (List.replicate t .R ++ ops ++ List.replicate s .M) =
      mVar ^ s * qVar ^ t * charPoly ops := by
  rw [charPoly_append_replicate_M, charPoly_replicate_R_append]; ring

/-- Explicit characteristic polynomial of `M^s R^t`: `q^t + m^s - 1`. -/
theorem charPoly_replicate_M_append_R (s t : ℕ) :
    charPoly (List.replicate s .M ++ List.replicate t .R) = qVar ^ t + mVar ^ s - 1 := by
  rw [charPoly_replicate_M_append, count_M_replicate_R, zero_add, pow_zero]
  have hr : charPoly (List.replicate t .R) = qVar ^ t := by
    simpa using charPoly_replicate_R_append t []
  rw [hr]

/-- One-block formula `χ(M^{s_1} R^{t_1}) = q^{t_1} + m^{s_1} - 1 =
(m^{s_1} - 1) + 1 + (q^{t_1} - 1)`. -/
theorem charPoly_single_block (s₁ t₁ : ℕ) :
    charPoly (blocksToOps [(s₁, t₁)]) = qVar ^ t₁ + mVar ^ s₁ - 1 ∧
      charPoly (blocksToOps [(s₁, t₁)]) = (mVar ^ s₁ - 1) + 1 + (qVar ^ t₁ - 1) := by
  have h : charPoly (blocksToOps [(s₁, t₁)]) = qVar ^ t₁ + mVar ^ s₁ - 1 := by
    simpa [blocksToOps_cons, blocksToOps_nil] using charPoly_replicate_M_append_R s₁ t₁
  exact ⟨h, by rw [h]; ring⟩

/-- Two-block formula `χ(M^{s_2} R^{t_2} M^{s_1} R^{t_1}) =
m^{s_1} (m^{s_2} - 1) + m^{s_1} q^{t_2} + q^{t_2} (q^{t_1} - 1)`. -/
theorem charPoly_two_blocks (s₂ t₂ s₁ t₁ : ℕ) :
    charPoly (blocksToOps [(s₂, t₂), (s₁, t₁)]) =
      mVar ^ s₁ * (mVar ^ s₂ - 1) + mVar ^ s₁ * qVar ^ t₂ + qVar ^ t₂ * (qVar ^ t₁ - 1) := by
  have hcons : blocksToOps [(s₂, t₂), (s₁, t₁)] =
      List.replicate s₂ .M ++ (List.replicate t₂ .R ++ blocksToOps [(s₁, t₁)]) := by
    simp [blocksToOps_cons, List.append_assoc]
  rw [hcons, charPoly_replicate_M_append, charPoly_replicate_R_append,
    (charPoly_single_block s₁ t₁).1]
  simp only [List.count_append, count_M_replicate_R, blocksToOps_cons, blocksToOps_nil,
    List.append_nil, count_M_replicate_M, add_zero, zero_add]
  rw [pow_add]; ring

end Section3ExamplesAndLemmas

end Papers.arxiv_2609_08799.ConjAryPartition
