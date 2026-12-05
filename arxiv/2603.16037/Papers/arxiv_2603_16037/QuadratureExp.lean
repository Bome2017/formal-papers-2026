module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.Quadrature

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Certified `Nat` Quadrature Checker for Exponential Distributions (`Exp(1)`)

Provides a linear-time pure-`Nat` secant-tangent quadrature checker `checkExp1` and soundness
theorem `crie_expMeasure_one_bounds_of_check` for `crie (expMeasure 1) 0 (tNum / tDen)`, built on
`LogBounds.expTaylorLo`/`expTaylorHi` and `Quadrature.crie_convex_deriv_nat_quadrature`. Together
with `crie_expMeasure_eq_zero` and `crie_expMeasure_scale`, this certifies all Table 1 `Exp(0.5)`
and `Exp(1)` entries (`ArXiv.tex` L476–486).

## Main declarations

- `expStepBounds`, `expNext`, `expChainTail`, `expBinsLoop`, `checkExp1`: pure-`Nat` iterative
  exponential enclosure chain and linear-time quadrature verifier splitting `[0, tNum / tDen]` at
  `cNum / tDen` into `N1` + `N2` steps.
- `crie_expMeasure_one_bounds_of_check`: soundness theorem reducing `crie (expMeasure 1) 0 T`
  bounds to `checkExp1 ... = true`.

## Source correspondence

- Example 1 and Table 1 (`ArXiv.tex` L456–491) of Chadjiconstantinidis and Bozikas
  (`arXiv:2603.16037`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section ExpCertifier

/-- Scale `10^11` exponential step `(lo, hi)` enclosure from rational step `p / q ≤ 1`. -/
@[expose] def expStepBounds (p q : ℕ) : ℕ × ℕ :=
  let lo := expTaylorLo p q 9
  let hi := expTaylorHi p q 9
  let den := expTaylorDen q 9
  ((100000000000 * den) / hi, (100000000000 * den + lo - 1) / lo)

/-- Next exponential enclosure `(lo, hi)` multiplied by step factor `m = (mLo, mHi)`. -/
@[expose] def expNext (mLo mHi : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1 * mLo) / 100000000000, (p.2 * mHi + 100000000000 - 1) / 100000000000)

/-- Linear-time chain of `n` successor exponential `(lo, hi)` bounds starting after `cur`. -/
@[expose] def expChainTail (mLo mHi : ℕ) : ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, cur =>
    let nxt := expNext mLo mHi cur
    nxt :: expChainTail mLo mHi n nxt

private lemma expChainTail_zero (mLo mHi : ℕ) (cur : ℕ × ℕ) :
    expChainTail mLo mHi 0 cur = [] := rfl

private lemma expChainTail_succ (mLo mHi n : ℕ) (cur : ℕ × ℕ) :
    expChainTail mLo mHi (n + 1) cur =
      expNext mLo mHi cur :: expChainTail mLo mHi n (expNext mLo mHi cur) := rfl

/-- Single-bin quadrature enclosure from adjacent `(p0, p1)` exponential bounds. -/
@[expose] def expBinFrom (hNum hDen eLastLo eLastHi dSLo dSHi : ℕ) (p0 p1 : ℕ × ℕ) : ℕ × ℕ :=
  let sLo0 := ((p0.1 - eLastHi) * 100000000) / dSHi
  let sHi0 := min 100000000 (((p0.2 - eLastLo) * 100000000 + dSLo - 1) / dSLo)
  let sLo1 := ((p1.1 - eLastHi) * 100000000) / dSHi
  let sHi1 := min 100000000 (((p1.2 - eLastLo) * 100000000 + dSLo - 1) / dSLo)
  let duLo := (hNum * p1.1 * 100000000) / (hDen * dSHi)
  let duHi := (hNum * p1.2 * 100000000 + hDen * dSLo - 1) / (hDen * dSLo)
  quadBinBounds hNum sLo0 sHi0 sLo1 sHi1
    (min 100000000 (sLo1 + duLo)) (min 100000000 (sHi1 + duHi)) sLo1 sHi1

/-- Linear-time fold summing `bin` over adjacent `(cur, nxt)` pairs along a tail list. -/
@[expose] def expBinsLoop (bin : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) :
    ℕ × ℕ → List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ
  | _, [], acc => acc
  | cur, nxt :: rest, acc =>
    let b := bin cur nxt
    expBinsLoop bin nxt rest (acc.1 + b.1, acc.2 + b.2)

/-- Certified rational secant-tangent check for `crie (expMeasure 1) 0 (tNum / tDen)`,
splitting `[0, tNum / tDen]` at `cNum / tDen` into `N1` + `N2` steps. -/
@[expose] def checkExp1 (tNum tDen cNum N1 N2 loNum hiNum targetDen : ℕ) : Bool :=
  if 0 < tDen && 0 < N1 && 0 < N2 && 0 < cNum && cNum < tNum &&
      cNum ≤ tDen * N1 && tNum - cNum ≤ tDen * N2 && 0 < targetDen then
    let m1 := expStepBounds cNum (tDen * N1)
    let m2 := expStepBounds (tNum - cNum) (tDen * N2)
    let start : ℕ × ℕ := (100000000000, 100000000000)
    let eMid := Nat.iterate (expNext m1.1 m1.2) N1 start
    let eLast := Nat.iterate (expNext m2.1 m2.2) N2 eMid
    if eLast.2 < 100000000000 then
      let dSLo := 100000000000 - eLast.2
      let dSHi := 100000000000 - eLast.1
      let hDen := tDen * N1 * N2
      let tail1 := expChainTail m1.1 m1.2 N1 start
      let tail2 := expChainTail m2.1 m2.2 N2 eMid
      let acc1 := expBinsLoop (expBinFrom (cNum * N2) hDen eLast.1 eLast.2 dSLo dSHi)
        start tail1 (0, 0)
      let tot := expBinsLoop (expBinFrom ((tNum - cNum) * N1) hDen eLast.1 eLast.2 dSLo dSHi)
        eMid tail2 acc1
      let den := 2 * hDen * 100000000
      loNum * den ≤ targetDen * tot.1 && targetDen * tot.2 ≤ hiNum * den
    else false
  else false

private lemma expStepBounds_spec {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    ((expStepBounds p q).1 : ℝ) / 100000000000 ≤ Real.exp (-((p : ℝ) / q)) ∧
      Real.exp (-((p : ℝ) / q)) ≤ ((expStepBounds p q).2 : ℝ) / 100000000000 := by
  obtain ⟨hlo, hhi⟩ := exp_taylor_bounds_of_nat hq hpq (by decide : 0 < 9)
  have hlo_pos : 0 < expTaylorLo p q 9 := expTaylorLo_pos p hq (by decide)
  have hden_pos : 0 < expTaylorDen q 9 := expTaylorDen_pos hq (by decide)
  have hhi_pos : 0 < expTaylorHi p q 9 := expTaylorHi_pos p hq (by decide)
  have hexp_inv : Real.exp (-((p : ℝ) / q)) = (Real.exp ((p : ℝ) / q))⁻¹ := Real.exp_neg _
  rw [hexp_inv]
  have hinv_lo : (expTaylorDen q 9 : ℝ) / expTaylorHi p q 9 ≤ (Real.exp ((p : ℝ) / q))⁻¹ := by
    calc (expTaylorDen q 9 : ℝ) / expTaylorHi p q 9
        = ((expTaylorHi p q 9 : ℝ) / expTaylorDen q 9)⁻¹ := (inv_div _ _).symm
      _ ≤ (Real.exp ((p : ℝ) / q))⁻¹ := inv_anti₀ (Real.exp_pos _) hhi
  have hinv_hi : (Real.exp ((p : ℝ) / q))⁻¹ ≤ (expTaylorDen q 9 : ℝ) / expTaylorLo p q 9 := by
    have hlo' : (0 : ℝ) < (expTaylorLo p q 9 : ℝ) / expTaylorDen q 9 := by positivity
    calc (Real.exp ((p : ℝ) / q))⁻¹
        ≤ ((expTaylorLo p q 9 : ℝ) / expTaylorDen q 9)⁻¹ := inv_anti₀ hlo' hlo
      _ = (expTaylorDen q 9 : ℝ) / expTaylorLo p q 9 := inv_div _ _
  obtain ⟨hfl, _⟩ := nat_div_le_div_add_one (P := expTaylorDen q 9) (Q := expTaylorHi p q 9)
    (D := 100000000000) hhi_pos (by decide)
  obtain ⟨_, hcl⟩ := nat_div_le_div_add_one (P := expTaylorDen q 9) (Q := expTaylorLo p q 9)
    (D := 100000000000) hlo_pos (by decide)
  rw [mul_comm (expTaylorDen q 9) 100000000000] at hfl hcl
  exact ⟨hfl.trans hinv_lo, hinv_hi.trans hcl⟩

private lemma expNext_iterate_spec {mLo mHi : ℕ} {x0 h : ℝ}
    (hmLo : (mLo : ℝ) / 100000000000 ≤ Real.exp (-h))
    (hmHi : Real.exp (-h) ≤ (mHi : ℝ) / 100000000000)
    {start : ℕ × ℕ}
    (hstart : (start.1 : ℝ) / 100000000000 ≤ Real.exp (-x0) ∧
      Real.exp (-x0) ≤ (start.2 : ℝ) / 100000000000) (n : ℕ) :
    let p := Nat.iterate (expNext mLo mHi) n start
    (p.1 : ℝ) / 100000000000 ≤ Real.exp (-(x0 + n * h)) ∧
      Real.exp (-(x0 + n * h)) ≤ (p.2 : ℝ) / 100000000000 := by
  induction n with
  | zero => simpa using hstart
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [expNext]
    have hexp_eq : Real.exp (-(x0 + ((n + 1 : ℕ) : ℝ) * h)) =
        Real.exp (-(x0 + (n : ℝ) * h)) * Real.exp (-h) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_eq]
    have hmLo_nn : (0 : ℝ) ≤ (mLo : ℝ) / 100000000000 := by positivity
    have hD : (0 : ℝ) < 100000000000 := by norm_num
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul ih.1 hmLo hmLo_nn (Real.exp_pos _).le
      have halg : (((Nat.iterate (expNext mLo mHi) n start).1 * mLo : ℕ) : ℝ) / 100000000000 /
          100000000000 = (((Nat.iterate (expNext mLo mHi) n start).1 : ℝ) / 100000000000) *
            ((mLo : ℝ) / 100000000000) := by push_cast; ring
      have hfl' : (((Nat.iterate (expNext mLo mHi) n start).1 * mLo / 100000000000 : ℕ) : ℝ) /
          100000000000 ≤ (((Nat.iterate (expNext mLo mHi) n start).1 * mLo : ℕ) : ℝ) /
            (100000000000 : ℝ) / 100000000000 := by
        have h1 : (((Nat.iterate (expNext mLo mHi) n start).1 * mLo / 100000000000 : ℕ) : ℝ) ≤
            (((Nat.iterate (expNext mLo mHi) n start).1 * mLo : ℕ) : ℝ) / 100000000000 := by
          rw [le_div_iff₀ hD]
          exact_mod_cast Nat.div_mul_le_self _ 100000000000
        exact div_le_div_of_nonneg_right h1 hD.le
      exact hfl'.trans (halg ▸ hmul)
    · have hmul := mul_le_mul ih.2 hmHi (Real.exp_pos _).le (by positivity)
      have halg : (((Nat.iterate (expNext mLo mHi) n start).2 * mHi : ℕ) : ℝ) / 100000000000 /
          100000000000 = (((Nat.iterate (expNext mLo mHi) n start).2 : ℝ) / 100000000000) *
            ((mHi : ℝ) / 100000000000) := by push_cast; ring
      have hcl : (((Nat.iterate (expNext mLo mHi) n start).2 * mHi : ℕ) : ℝ) / 100000000000 /
          100000000000 ≤
          (((Nat.iterate (expNext mLo mHi) n start).2 * mHi + 100000000000 - 1) / 100000000000 :
            ℕ) / (100000000000 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hD.le
        rw [div_le_iff₀ hD]
        have hlt := Nat.lt_div_mul_add (a :=
          (Nat.iterate (expNext mLo mHi) n start).2 * mHi + 100000000000 - 1)
          (by decide : 0 < 100000000000)
        exact_mod_cast (by omega :
          (Nat.iterate (expNext mLo mHi) n start).2 * mHi ≤
            (((Nat.iterate (expNext mLo mHi) n start).2 * mHi + 100000000000 - 1) / 100000000000) *
              100000000000)
      exact (hmul.trans_eq halg.symm).trans hcl

private lemma expBinsLoop_nil (bin : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (cur acc : ℕ × ℕ) :
    expBinsLoop bin cur [] acc = acc := rfl

private lemma expBinsLoop_cons (bin : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (cur nxt : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) (acc : ℕ × ℕ) :
    expBinsLoop bin cur (nxt :: rest) acc =
      let b := bin cur nxt
      expBinsLoop bin nxt rest (acc.1 + b.1, acc.2 + b.2) := rfl

private lemma expBinsLoop_eq (bin : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ) (mLo mHi n : ℕ)
    (start acc : ℕ × ℕ) :
    expBinsLoop bin start (expChainTail mLo mHi n start) acc =
      (acc.1 + ∑ i : Fin n,
        (bin (Nat.iterate (expNext mLo mHi) i.1 start)
          (Nat.iterate (expNext mLo mHi) (i.1 + 1) start)).1,
       acc.2 + ∑ i : Fin n,
        (bin (Nat.iterate (expNext mLo mHi) i.1 start)
          (Nat.iterate (expNext mLo mHi) (i.1 + 1) start)).2) := by
  induction n generalizing start acc with
  | zero =>
    rw [expChainTail_zero, expBinsLoop_nil]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [expChainTail_succ, expBinsLoop_cons, ih]
    have hs1 : ∑ i : Fin (n + 1),
        (bin (Nat.iterate (expNext mLo mHi) i.1 start)
          (Nat.iterate (expNext mLo mHi) (i.1 + 1) start)).1 =
        (bin start (expNext mLo mHi start)).1 +
          ∑ i : Fin n,
            (bin (Nat.iterate (expNext mLo mHi) i.1 (expNext mLo mHi start))
              (Nat.iterate (expNext mLo mHi) (i.1 + 1) (expNext mLo mHi start))).1 := by
      rw [Fin.sum_univ_succ]
      congr 1
    have hs2 : ∑ i : Fin (n + 1),
        (bin (Nat.iterate (expNext mLo mHi) i.1 start)
          (Nat.iterate (expNext mLo mHi) (i.1 + 1) start)).2 =
        (bin start (expNext mLo mHi start)).2 +
          ∑ i : Fin n,
            (bin (Nat.iterate (expNext mLo mHi) i.1 (expNext mLo mHi start))
              (Nat.iterate (expNext mLo mHi) (i.1 + 1) (expNext mLo mHi start))).2 := by
      rw [Fin.sum_univ_succ]
      congr 1
    rw [hs1, hs2]
    ext <;> dsimp only <;> ring

/-- Certified `Nat` quadrature theorem for `crie (expMeasure 1) 0 (tNum / tDen)`. -/
theorem crie_expMeasure_one_bounds_of_check {tNum tDen cNum N1 N2 loNum hiNum targetDen : ℕ}
    (hchk : checkExp1 tNum tDen cNum N1 N2 loNum hiNum targetDen = true) :
    (loNum : ℝ) / targetDen ≤ crie (expMeasure 1) 0 ((tNum : ℝ) / tDen) ∧
      crie (expMeasure 1) 0 ((tNum : ℝ) / tDen) ≤ (hiNum : ℝ) / targetDen := by
  have hcond : (0 < tDen && 0 < N1 && 0 < N2 && 0 < cNum && cNum < tNum &&
      cNum ≤ tDen * N1 && tNum - cNum ≤ tDen * N2 && 0 < targetDen) = true := by
    by_cases h : (0 < tDen && 0 < N1 && 0 < N2 && 0 < cNum && cNum < tNum &&
        cNum ≤ tDen * N1 && tNum - cNum ≤ tDen * N2 && 0 < targetDen) = true
    · exact h
    · dsimp only [checkExp1] at hchk
      rw [ite_eq_right h] at hchk
      exact absurd hchk Bool.false_ne_true
  have hchk1 := hchk
  dsimp only [checkExp1] at hchk1
  rw [ite_eq_left hcond] at hchk1
  set m1 := expStepBounds cNum (tDen * N1)
  set m2 := expStepBounds (tNum - cNum) (tDen * N2)
  set eMid := Nat.iterate (expNext m1.1 m1.2) N1 (100000000000, 100000000000)
  set eLast := Nat.iterate (expNext m2.1 m2.2) N2 eMid
  have heLast : eLast.2 < 100000000000 := by
    by_contra h
    change (if eLast.2 < 100000000000 then _ else false) = true at hchk1
    rw [ite_eq_right h] at hchk1
    exact Bool.false_ne_true hchk1
  have hchk2 := hchk1
  change (if eLast.2 < 100000000000 then _ else false) = true at hchk2
  rw [ite_eq_left heLast, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk2
  obtain ⟨hlo_chk, hhi_chk⟩ := hchk2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨htDen, hN1⟩, hN2⟩, hc0⟩, hct⟩, hstep1⟩, hstep2⟩, htDen_t⟩ := hcond
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have htDenR : (0 : ℝ) < tDen := Nat.cast_pos.mpr htDen
  let T : ℝ := (tNum : ℝ) / tDen
  have hT_pos : 0 < T := div_pos (Nat.cast_pos.mpr (by omega)) htDenR
  have hdom : (0, T) ∈ intervalDomain (expMeasure 1) := by
    rw [mem_intervalDomain_iff, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq zero_lt_one,
      ite_eq_left le_rfl, ite_eq_left hT_pos.le]
    linarith [Real.exp_lt_exp.mpr (by linarith : -(1 * T) < -(1 * 0))]
  let N := N1 + N2
  let hDen := tDen * N1 * N2
  have hhDen : 0 < hDen := by dsimp [hDen]; positivity
  let x : Fin (N + 1) → ℝ := fun j ↦
    if decide (j.1 ≤ N1) then (j.1 : ℝ) * ((cNum : ℝ) / (tDen * N1 : ℕ))
    else (cNum : ℝ) / tDen +
      ((j.1 - N1 : ℕ) : ℝ) * (((tNum - cNum : ℕ) : ℝ) / (tDen * N2 : ℕ))
  have hx0 : x 0 = 0 := by dsimp [x]; simp
  have hxN : x ⟨N, Nat.lt_succ_self N⟩ = T := by
    dsimp [x, T]
    have hnot : decide (N ≤ N1) = false := decide_eq_false (by dsimp [N]; omega)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, show N - N1 = N2 by dsimp [N]; omega]
    push_cast [Nat.cast_sub hct.le]
    field_simp [htDenR.ne', (Nat.cast_pos.mpr hN2).ne']
    ring
  have hx_split : (N1 : ℝ) * ((cNum : ℝ) / (tDen * N1 : ℕ)) = (cNum : ℝ) / tDen := by
    push_cast; field_simp [htDenR.ne', (Nat.cast_pos.mpr hN1).ne']
  have hx_w : ∀ i : Fin N,
      x i.succ - x i.castSucc =
        (((if decide (i.1 < N1) then cNum * N2 else (tNum - cNum) * N1 : ℕ) : ℝ)) / hDen := by
    intro i
    dsimp [x, hDen]
    by_cases hi : i.1 < N1
    · have hdec : decide (i.1 < N1) = true := decide_eq_true hi
      have hd1 : decide (i.1 ≤ N1) = true := decide_eq_true hi.le
      have hd2 : decide (i.1 + 1 ≤ N1) = true := decide_eq_true hi
      simp only [hdec, hd1, hd2, ↓reduceIte]
      push_cast
      field_simp [htDenR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne']
      ring
    · have hdec : decide (i.1 < N1) = false := decide_eq_false hi
      have hd2 : decide (i.1 + 1 ≤ N1) = false := decide_eq_false (by omega)
      have hsub : i.1 + 1 - N1 = (i.1 - N1) + 1 := by omega
      simp only [hdec, hd2, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : i.1 = N1
      · have hd1 : decide (i.1 ≤ N1) = true := decide_eq_true heq.le
        simp only [hd1, ↓reduceIte]
        rw [heq, hx_split]
        simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
        push_cast
        field_simp [htDenR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne']
        ring
      · have hd1 : decide (i.1 ≤ N1) = false := decide_eq_false (by omega)
        simp only [hd1, Bool.false_eq_true, ↓reduceIte, hsub]
        push_cast
        field_simp [htDenR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne']
        ring
  have hx_mono : Monotone x := by
    have hstep : ∀ i : ℕ, (hi : i < N) →
        x ⟨i, Nat.lt_succ_of_lt hi⟩ ≤ x ⟨i + 1, Nat.succ_lt_succ hi⟩ := fun i hi ↦ by
      have hw := hx_w ⟨i, hi⟩
      change x ⟨i + 1, Nat.succ_lt_succ hi⟩ - x ⟨i, Nat.lt_succ_of_lt hi⟩ = _ at hw
      have hnn : (0 : ℝ) ≤
          (((if decide (i < N1) then cNum * N2 else (tNum - cNum) * N1 : ℕ) : ℝ)) / hDen := by
        positivity
      linarith
    intro a b hab
    induction b using Fin.inductionOn with
    | zero => rw [Fin.le_zero_iff.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (hstep b.1 b.2)
  have hx_pos : ∀ j : Fin (N + 1), 0 ≤ x j := fun j ↦ hx0 ▸ hx_mono (Fin.zero_le j)
  have hm1 := expStepBounds_spec (p := cNum) (q := tDen * N1) (by positivity) hstep1
  have hm2 := expStepBounds_spec (p := tNum - cNum) (q := tDen * N2) (by positivity) hstep2
  have hstart : ((100000000000 : ℕ) : ℝ) / 100000000000 ≤ Real.exp (-0) ∧
      Real.exp (-0) ≤ ((100000000000 : ℕ) : ℝ) / 100000000000 := by simp
  let expSeq : ℕ → ℕ × ℕ := fun j ↦
    if decide (j ≤ N1) then Nat.iterate (expNext m1.1 m1.2) j (100000000000, 100000000000)
    else Nat.iterate (expNext m2.1 m2.2) (j - N1) eMid
  have hexp_pt : ∀ j : Fin (N + 1),
      ((expSeq j.1).1 : ℝ) / 100000000000 ≤ Real.exp (-x j) ∧
        Real.exp (-x j) ≤ ((expSeq j.1).2 : ℝ) / 100000000000 := by
    intro j
    dsimp [expSeq, x]
    by_cases hj : j.1 ≤ N1
    · have hdj : decide (j.1 ≤ N1) = true := decide_eq_true hj
      simp only [hdj, ↓reduceIte]
      have hs := expNext_iterate_spec (x0 := 0) (h := (cNum : ℝ) / ((tDen * N1 : ℕ) : ℝ))
        hm1.1 hm1.2 (start := (100000000000, 100000000000)) hstart j.1
      simpa only [zero_add, Nat.cast_mul] using hs
    · have hdj : decide (j.1 ≤ N1) = false := decide_eq_false hj
      simp only [hdj, Bool.false_eq_true, ↓reduceIte]
      have hmid_spec := expNext_iterate_spec (x0 := 0) (h := (cNum : ℝ) / ((tDen * N1 : ℕ) : ℝ))
        hm1.1 hm1.2 (start := (100000000000, 100000000000)) hstart N1
      rw [zero_add, hx_split] at hmid_spec
      exact expNext_iterate_spec (x0 := (cNum : ℝ) / tDen)
        (h := ((tNum - cNum : ℕ) : ℝ) / ((tDen * N2 : ℕ) : ℝ))
        hm2.1 hm2.2 hmid_spec (j.1 - N1)
  have heLast_spec : (eLast.1 : ℝ) / 100000000000 ≤ Real.exp (-T) ∧
      Real.exp (-T) ≤ (eLast.2 : ℝ) / 100000000000 := by
    have hN_spec := hexp_pt ⟨N, Nat.lt_succ_self N⟩
    rw [hxN] at hN_spec
    dsimp [expSeq] at hN_spec
    have hnot : decide (N ≤ N1) = false := decide_eq_false (by dsimp [N]; omega)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, show N - N1 = N2 by dsimp [N]; omega]
      at hN_spec
    exact hN_spec
  let dSLo := 100000000000 - eLast.2
  let dSHi := 100000000000 - eLast.1
  have hdSLo_pos : 0 < dSLo := Nat.sub_pos_of_lt heLast
  have heLast1_le : eLast.1 ≤ eLast.2 := by
    have h1 := heLast_spec.1.trans heLast_spec.2
    rw [div_le_div_iff_of_pos_right (by norm_num)] at h1
    exact_mod_cast h1
  have hdSHi_pos : 0 < dSHi := Nat.sub_pos_of_lt (heLast1_le.trans_lt heLast)
  have hS0 : survivalFun (expMeasure 1) 0 = 1 := by
    simp [survivalFun_expMeasure_of_nonneg zero_lt_one le_rfl]
  have hST : survivalFun (expMeasure 1) T = Real.exp (-T) := by
    rw [survivalFun_expMeasure_of_nonneg zero_lt_one hT_pos.le]; ring_nf
  have hDeltaS : (dSLo : ℝ) / 100000000000 ≤ 1 - Real.exp (-T) ∧
      1 - Real.exp (-T) ≤ (dSHi : ℝ) / 100000000000 := by
    dsimp [dSLo, dSHi]
    push_cast [Nat.cast_sub heLast.le, Nat.cast_sub (heLast1_le.trans_lt heLast).le]
    constructor <;> linarith [heLast_spec.1, heLast_spec.2]
  have hDelta_pos : 0 < 1 - Real.exp (-T) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT_pos)]
  let s_lo : Fin (N + 1) → ℕ := fun j ↦ (((expSeq j.1).1 - eLast.2) * 100000000) / dSHi
  let s_hi : Fin (N + 1) → ℕ := fun j ↦
    min 100000000 ((((expSeq j.1).2 - eLast.1) * 100000000 + dSLo - 1) / dSLo)
  have hs_b : ∀ j : Fin (N + 1), (s_lo j : ℝ) / 100000000 ≤
      (survivalFun (expMeasure 1) (x j) - survivalFun (expMeasure 1) T) /
        (survivalFun (expMeasure 1) 0 - survivalFun (expMeasure 1) T) ∧
      (survivalFun (expMeasure 1) (x j) - survivalFun (expMeasure 1) T) /
        (survivalFun (expMeasure 1) 0 - survivalFun (expMeasure 1) T) ≤
      (s_hi j : ℝ) / 100000000 ∧ s_hi j ≤ 100000000 := by
    intro j
    have hSj : survivalFun (expMeasure 1) (x j) = Real.exp (-x j) := by
      rw [survivalFun_expMeasure_of_nonneg zero_lt_one (hx_pos j)]; ring_nf
    rw [hS0, hST, hSj]
    have hU_mem : 0 ≤ (Real.exp (-x j) - Real.exp (-T)) / (1 - Real.exp (-T)) ∧
        (Real.exp (-x j) - Real.exp (-T)) / (1 - Real.exp (-T)) ≤ 1 := by
      have hxT : x j ≤ T := hxN ▸ hx_mono (Fin.le_last j)
      refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxT))) hDelta_pos.le,
        (div_le_one hDelta_pos).mpr ?_⟩
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx_pos j))]
    have hnum_lo : (((expSeq j.1).1 - eLast.2 : ℕ) : ℝ) / 100000000000 ≤
        Real.exp (-x j) - Real.exp (-T) := by
      by_cases hle : eLast.2 ≤ (expSeq j.1).1
      · push_cast [Nat.cast_sub hle]
        linarith [(hexp_pt j).1, heLast_spec.2]
      · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero, zero_div]
        exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (hxN ▸ hx_mono (Fin.le_last j))))
    have heLast_le_j : eLast.1 ≤ (expSeq j.1).2 := by
      have hxT : x j ≤ T := hxN ▸ hx_mono (Fin.le_last j)
      have h1 : (eLast.1 : ℝ) / 100000000000 ≤ ((expSeq j.1).2 : ℝ) / 100000000000 :=
        heLast_spec.1.trans ((Real.exp_le_exp.mpr (neg_le_neg hxT)).trans (hexp_pt j).2)
      rw [div_le_div_iff_of_pos_right (by norm_num)] at h1
      exact_mod_cast h1
    have hnum_hi : Real.exp (-x j) - Real.exp (-T) ≤
        (((expSeq j.1).2 - eLast.1 : ℕ) : ℝ) / 100000000000 := by
      push_cast [Nat.cast_sub heLast_le_j]
      linarith [(hexp_pt j).2, heLast_spec.1]
    have hdiv_lo : (((expSeq j.1).1 - eLast.2 : ℕ) : ℝ) / dSHi ≤
        (Real.exp (-x j) - Real.exp (-T)) / (1 - Real.exp (-T)) := by
      have h1 : (((expSeq j.1).1 - eLast.2 : ℕ) : ℝ) / dSHi =
          ((((expSeq j.1).1 - eLast.2 : ℕ) : ℝ) / 100000000000) /
            ((dSHi : ℝ) / 100000000000) := by
        field_simp [(Nat.cast_pos.mpr hdSHi_pos).ne']
      rw [h1]
      exact div_le_div₀
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (hxN ▸ hx_mono (Fin.le_last j)))))
        hnum_lo hDelta_pos hDeltaS.2
    have hdiv_hi : (Real.exp (-x j) - Real.exp (-T)) / (1 - Real.exp (-T)) ≤
        (((expSeq j.1).2 - eLast.1 : ℕ) : ℝ) / dSLo := by
      have h1 : (((expSeq j.1).2 - eLast.1 : ℕ) : ℝ) / dSLo =
          ((((expSeq j.1).2 - eLast.1 : ℕ) : ℝ) / 100000000000) /
            ((dSLo : ℝ) / 100000000000) := by
        field_simp [(Nat.cast_pos.mpr hdSLo_pos).ne']
      rw [h1]
      exact div_le_div₀ (by positivity) hnum_hi
        (div_pos (Nat.cast_pos.mpr hdSLo_pos) (by norm_num)) hDeltaS.1
    obtain ⟨hfl, _⟩ := nat_div_le_div_add_one (P := (expSeq j.1).1 - eLast.2) hdSHi_pos
      (by decide : 0 < 100000000)
    obtain ⟨_, hcl⟩ := nat_div_le_div_add_one (P := (expSeq j.1).2 - eLast.1) hdSLo_pos
      (by decide : 0 < 100000000)
    refine ⟨hfl.trans hdiv_lo, ?_, Nat.min_le_left _ _⟩
    dsimp only [s_hi]
    rw [Nat.cast_min, ← min_div_div_right (by norm_num),
      show ((100000000 : ℕ) : ℝ) / 100000000 = 1 by norm_num]
    exact le_min hU_mem.2 (hdiv_hi.trans hcl)
  have hS_conv : ConvexOn ℝ (Set.Icc 0 T) (survivalFun (expMeasure 1)) := by
    have heq : EqOn (survivalFun (expMeasure 1)) (fun z : ℝ ↦ Real.exp (-z)) (Set.Icc 0 T) :=
      fun z hz ↦ by rw [survivalFun_expMeasure_of_nonneg zero_lt_one hz.1]; ring_nf
    have hconv : ConvexOn ℝ (Set.Icc 0 T) (fun z : ℝ ↦ Real.exp (-z)) :=
      (convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)).subset (subset_univ _) (convex_Icc 0 T)
    exact hconv.congr heq.symm
  let dS : Fin N → ℝ := fun i ↦ Real.exp (-x i.succ)
  have hdS_nn : ∀ i : Fin N, 0 ≤ dS i := fun i ↦ (Real.exp_pos _).le
  have hx_deriv : ∀ i : Fin N,
      HasDerivWithinAt (survivalFun (expMeasure 1)) (-dS i) (Set.Icc 0 T) (x i.succ) := by
    intro i
    have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-x i.succ)) (x i.succ) :=
      ((hasDerivAt_id' (x i.succ)).neg.exp).congr_deriv (by simp)
    exact hd.hasDerivWithinAt.congr (fun z hz ↦ by
      rw [survivalFun_expMeasure_of_nonneg zero_lt_one hz.1]; ring_nf)
      (by rw [survivalFun_expMeasure_of_nonneg zero_lt_one (hx_pos i.succ)]; ring_nf)
  let h_num : Fin N → ℕ :=
    fun i ↦ if decide (i.1 < N1) then cNum * N2 else (tNum - cNum) * N1
  let du_lo : Fin N → ℕ := fun i ↦ (h_num i * (expSeq (i.1 + 1)).1 * 100000000) / (hDen * dSHi)
  let du_hi : Fin N → ℕ := fun i ↦
    (h_num i * (expSeq (i.1 + 1)).2 * 100000000 + hDen * dSLo - 1) / (hDen * dSLo)
  have hdu_b : ∀ i : Fin N, (du_lo i : ℝ) / 100000000 ≤
      (x i.succ - x i.castSucc) * dS i / (survivalFun (expMeasure 1) 0 -
        survivalFun (expMeasure 1) T) ∧
      (x i.succ - x i.castSucc) * dS i / (survivalFun (expMeasure 1) 0 -
        survivalFun (expMeasure 1) T) ≤ (du_hi i : ℝ) / 100000000 := by
    intro i
    rw [hx_w i, hS0, hST]
    have hexp_i := hexp_pt i.succ
    have hdiv_lo : ((h_num i * (expSeq (i.1 + 1)).1 : ℕ) : ℝ) / ((hDen * dSHi : ℕ) : ℝ) ≤
        ((h_num i : ℝ) / hDen) * dS i / (1 - Real.exp (-T)) := by
      have h1 : ((h_num i * (expSeq (i.1 + 1)).1 : ℕ) : ℝ) / ((hDen * dSHi : ℕ) : ℝ) =
          ((h_num i : ℝ) / hDen) * (((expSeq (i.1 + 1)).1 : ℝ) / 100000000000) /
            ((dSHi : ℝ) / 100000000000) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hhDen).ne', (Nat.cast_pos.mpr hdSHi_pos).ne']
      rw [h1]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hexp_i.1 (by positivity)) hDelta_pos hDeltaS.2
    have hdiv_hi : ((h_num i : ℝ) / hDen) * dS i / (1 - Real.exp (-T)) ≤
        ((h_num i * (expSeq (i.1 + 1)).2 : ℕ) : ℝ) / ((hDen * dSLo : ℕ) : ℝ) := by
      have h1 : ((h_num i * (expSeq (i.1 + 1)).2 : ℕ) : ℝ) / ((hDen * dSLo : ℕ) : ℝ) =
          ((h_num i : ℝ) / hDen) * (((expSeq (i.1 + 1)).2 : ℝ) / 100000000000) /
            ((dSLo : ℝ) / 100000000000) := by
        push_cast; field_simp [(Nat.cast_pos.mpr hhDen).ne', (Nat.cast_pos.mpr hdSLo_pos).ne']
      rw [h1]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hexp_i.2 (by positivity)) (by positivity) hDeltaS.1
    obtain ⟨hfl, _⟩ := nat_div_le_div_add_one (P := h_num i * (expSeq (i.1 + 1)).1)
      (Q := hDen * dSHi) (mul_pos hhDen hdSHi_pos) (by decide : 0 < 100000000)
    obtain ⟨_, hcl⟩ := nat_div_le_div_add_one (P := h_num i * (expSeq (i.1 + 1)).2)
      (Q := hDen * dSLo) (mul_pos hhDen hdSLo_pos) (by decide : 0 < 100000000)
    exact ⟨hfl.trans hdiv_lo, hdiv_hi.trans hcl⟩
  have hquad := crie_convex_deriv_nat_quadrature hdom hx0 hxN hx_mono hS_conv hdS_nn hx_deriv
    hx_w hs_b hdu_b
  let expBin1 := fun (i : ℕ) ↦
    expBinFrom (cNum * N2) hDen eLast.1 eLast.2 dSLo dSHi
      (Nat.iterate (expNext m1.1 m1.2) i (100000000000, 100000000000))
      (Nat.iterate (expNext m1.1 m1.2) (i + 1) (100000000000, 100000000000))
  let expBin2 := fun (i : ℕ) ↦
    expBinFrom ((tNum - cNum) * N1) hDen eLast.1 eLast.2 dSLo dSHi
      (Nat.iterate (expNext m2.1 m2.2) i eMid)
      (Nat.iterate (expNext m2.1 m2.2) (i + 1) eMid)
  have hbin1_eq : ∀ i : Fin N1,
      quadBinBounds (h_num (Fin.castAdd N2 i)) (s_lo (Fin.castAdd N2 i).castSucc)
        (s_hi (Fin.castAdd N2 i).castSucc) (s_lo (Fin.castAdd N2 i).succ)
        (s_hi (Fin.castAdd N2 i).succ)
        (min 100000000 (s_lo (Fin.castAdd N2 i).succ + du_lo (Fin.castAdd N2 i)))
        (min 100000000 (s_hi (Fin.castAdd N2 i).succ + du_hi (Fin.castAdd N2 i)))
        (s_lo (Fin.castAdd N2 i).succ) (s_hi (Fin.castAdd N2 i).succ) = expBin1 i.1 := by
    intro i
    have hh : h_num (Fin.castAdd N2 i) = cNum * N2 := ite_eq_left (decide_eq_true i.2)
    have hs0 : expSeq (Fin.castAdd N2 i).castSucc.1 =
        Nat.iterate (expNext m1.1 m1.2) i.1 (100000000000, 100000000000) := by
      dsimp only [expSeq]; exact ite_eq_left (decide_eq_true i.2.le)
    have hs1 : expSeq (Fin.castAdd N2 i).succ.1 =
        Nat.iterate (expNext m1.1 m1.2) (i.1 + 1) (100000000000, 100000000000) := by
      dsimp only [expSeq]; exact ite_eq_left (decide_eq_true (Nat.succ_le_of_lt i.2))
    dsimp only [s_lo, s_hi, du_lo, du_hi, expBin1, expBinFrom]
    rw [hh, hs0]
    simp only [Fin.val_castAdd, Fin.val_succ] at hs1 ⊢
    rw [hs1]
  have hbin2_eq : ∀ i : Fin N2,
      quadBinBounds (h_num (Fin.natAdd N1 i)) (s_lo (Fin.natAdd N1 i).castSucc)
        (s_hi (Fin.natAdd N1 i).castSucc) (s_lo (Fin.natAdd N1 i).succ)
        (s_hi (Fin.natAdd N1 i).succ)
        (min 100000000 (s_lo (Fin.natAdd N1 i).succ + du_lo (Fin.natAdd N1 i)))
        (min 100000000 (s_hi (Fin.natAdd N1 i).succ + du_hi (Fin.natAdd N1 i)))
        (s_lo (Fin.natAdd N1 i).succ) (s_hi (Fin.natAdd N1 i).succ) = expBin2 i.1 := by
    intro i
    have hh : h_num (Fin.natAdd N1 i) = (tNum - cNum) * N1 :=
      ite_eq_right (Bool.eq_false_iff.mp (decide_eq_false (by simp [Fin.val_natAdd])))
    have hs0 : expSeq (Fin.natAdd N1 i).castSucc.1 =
        Nat.iterate (expNext m2.1 m2.2) i.1 eMid := by
      dsimp only [expSeq]
      simp only [Fin.val_castSucc, Fin.val_natAdd]
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left (decide_eq_true (by omega : N1 + i.1 ≤ N1)), hi0, Nat.add_zero,
          Function.iterate_zero, id_eq]
      · rw [ite_eq_right (Bool.eq_false_iff.mp
            (decide_eq_false (by omega : ¬ N1 + i.1 ≤ N1))), Nat.add_sub_cancel_left]
    have hs1 : expSeq (Fin.natAdd N1 i).succ.1 =
        Nat.iterate (expNext m2.1 m2.2) (i.1 + 1) eMid := by
      dsimp only [expSeq]
      simp only [Fin.val_succ, Fin.val_natAdd]
      rw [ite_eq_right (Bool.eq_false_iff.mp
          (decide_eq_false (by omega : ¬ N1 + i.1 + 1 ≤ N1))),
        show N1 + i.1 + 1 - N1 = i.1 + 1 by omega]
    dsimp only [s_lo, s_hi, du_lo, du_hi, expBin2, expBinFrom]
    rw [hh, hs0]
    simp only [Fin.val_natAdd, Fin.val_succ] at hs1 ⊢
    rw [hs1]
  let acc1 := expBinsLoop (expBinFrom (cNum * N2) hDen eLast.1 eLast.2 dSLo dSHi)
    (100000000000, 100000000000) (expChainTail m1.1 m1.2 N1 (100000000000, 100000000000)) (0, 0)
  let tot := expBinsLoop (expBinFrom ((tNum - cNum) * N1) hDen eLast.1 eLast.2 dSLo dSHi)
    eMid (expChainTail m2.1 m2.2 N2 eMid) acc1
  have he1 := expBinsLoop_eq (expBinFrom (cNum * N2) hDen eLast.1 eLast.2 dSLo dSHi)
    m1.1 m1.2 N1 (100000000000, 100000000000) (0, 0)
  have he2 := expBinsLoop_eq (expBinFrom ((tNum - cNum) * N1) hDen eLast.1 eLast.2 dSLo dSHi)
    m2.1 m2.2 N2 eMid acc1
  have he1_1 : acc1.1 = ∑ i : Fin N1, (expBin1 i.1).1 := by
    have h := congrArg Prod.fst he1
    dsimp only at h
    rwa [zero_add] at h
  have he1_2 : acc1.2 = ∑ i : Fin N1, (expBin1 i.1).2 := by
    have h := congrArg Prod.snd he1
    dsimp only at h
    rwa [zero_add] at h
  have he2_1 : tot.1 = acc1.1 + ∑ i : Fin N2, (expBin2 i.1).1 := by
    have h := congrArg Prod.fst he2
    dsimp only at h
    exact h
  have he2_2 : tot.2 = acc1.2 + ∑ i : Fin N2, (expBin2 i.1).2 := by
    have h := congrArg Prod.snd he2
    dsimp only at h
    exact h
  have htot1 :
      ∑ i : Fin N, (quadBinBounds (h_num i) (s_lo i.castSucc) (s_hi i.castSucc)
        (s_lo i.succ) (s_hi i.succ) (min 100000000 (s_lo i.succ + du_lo i))
        (min 100000000 (s_hi i.succ + du_hi i)) (s_lo i.succ) (s_hi i.succ)).1 = tot.1 := by
    rw [Fin.sum_univ_add, he2_1, he1_1]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg Prod.fst (hbin1_eq i)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg Prod.fst (hbin2_eq i)
  have htot2 :
      ∑ i : Fin N, (quadBinBounds (h_num i) (s_lo i.castSucc) (s_hi i.castSucc)
        (s_lo i.succ) (s_hi i.succ) (min 100000000 (s_lo i.succ + du_lo i))
        (min 100000000 (s_hi i.succ + du_hi i)) (s_lo i.succ) (s_hi i.succ)).2 = tot.2 := by
    rw [Fin.sum_univ_add, he2_2, he1_2]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg Prod.snd (hbin1_eq i)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg Prod.snd (hbin2_eq i)
  dsimp only at hquad
  rw [htot1, htot2] at hquad
  have htDen_tR : (0 : ℝ) < targetDen := Nat.cast_pos.mpr htDen_t
  refine ⟨?_, ?_⟩
  · have h1 : (loNum : ℝ) / targetDen ≤ (tot.1 : ℝ) / (2 * hDen * 100000000) := by
      rw [div_le_div_iff₀ htDen_tR (by positivity)]
      exact_mod_cast (show loNum * (2 * hDen * 100000000) ≤ tot.1 * targetDen by
        rw [mul_comm _ targetDen]; exact hlo_chk)
    exact h1.trans hquad.1
  · have h2 : (tot.2 : ℝ) / (2 * hDen * 100000000) ≤ (hiNum : ℝ) / targetDen := by
      rw [div_le_div_iff₀ (by positivity) htDen_tR]
      exact_mod_cast (show tot.2 * targetDen ≤ hiNum * (2 * hDen * 100000000) by
        rw [mul_comm _ targetDen]; exact hhi_chk)
    exact hquad.2.trans h2

end ExpCertifier

end Papers.arxiv_2603_16037
