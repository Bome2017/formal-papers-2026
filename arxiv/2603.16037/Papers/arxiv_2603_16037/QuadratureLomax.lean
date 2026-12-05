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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Certified `Nat` Quadrature Checker for Lomax Distributions (`Lomax(1, α)`)

Provides a pure-`Nat` secant-tangent quadrature checker `checkLomax` and soundness theorem
`crie_lomaxMeasure_bounds_of_check` for `crie (lomaxMeasure 1 α) (p1 / q) (p2 / q)`, built on
`Quadrature.crie_convex_deriv_nat_quadrature`. Together with `crie_lomaxMeasure_scale`, this
certifies all Table 1 Lomax entries (`ArXiv.tex` L476–486).

## Main declarations

- `lomaxPt`, `lomaxBin`, `checkLomax`: pure-`Nat` grid endpoints, bin enclosure, and boolean
  verifier splitting `[p1 / q, p2 / q]` at `pc / q` into `N1` + `N2` subintervals.
- `crie_lomaxMeasure_bounds_of_check`: soundness theorem reducing `crie (lomaxMeasure 1 α)`
  bounds to `checkLomax ... = true`.

## Source correspondence

- Example 1 and Table 1 (`ArXiv.tex` L456–491) of Chadjiconstantinidis and Bozikas
  (`arXiv:2603.16037`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section LomaxCertifier

private lemma lomaxMeasure_one_convexOn (α : ℕ) (hα : 0 < α) :
    ConvexOn ℝ (Set.Ici 0) (survivalFun (lomaxMeasure 1 (α : ℝ))) := by
  have hαR : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have heq : EqOn (survivalFun (lomaxMeasure 1 (α : ℝ)))
      (fun x : ℝ ↦ (1 + x) ^ (-(α : ℝ))) (Set.Ici 0) := fun x hx ↦ by
    rw [survivalFun_lomaxMeasure zero_lt_one hαR (mem_Ici.mp hx), one_div,
      Real.inv_rpow (by linarith [mem_Ici.mp hx]), ← Real.rpow_neg (by linarith [mem_Ici.mp hx])]
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (1 + x) ^ (-(α : ℝ))) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
      (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (by linarith [mem_Ici.mp hx]))
      (f' := fun x : ℝ ↦ -(α : ℝ) * (1 + x) ^ (-(α : ℝ) - 1))
      (f'' := fun x : ℝ ↦ (α : ℝ) * ((α : ℝ) + 1) * (1 + x) ^ (-(α : ℝ) - 2)) ?_ ?_ ?_
    · rw [interior_Ici]
      intro x hx
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
      have hd2 := hd1.rpow_const (p := -(α : ℝ)) (Or.inl (by linarith [mem_Ioi.mp hx]))
      exact (hd2.congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Ici]
      intro x hx
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
      have hd2 := (hd1.rpow_const (p := -(α : ℝ) - 1)
        (Or.inl (by linarith [mem_Ioi.mp hx]))).const_mul (-(α : ℝ))
      exact (hd2.congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Ici]
      intro x hx
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  exact hconv.congr heq.symm

/-- Endpoint survival-ratio bounds `(sLo, sHi)` at index `j ≤ N1 + N2` for `checkLomax`. -/
@[expose] def lomaxPt (α p1 pc p2 q N1 N2 j : ℕ) : ℕ × ℕ :=
  let q1 := (q + p1) ^ α
  let q2 := (q + p2) ^ α
  let dQ := q2 - q1
  let isFirst := decide (j ≤ N1)
  let N' := if isFirst then N1 else N2
  let a := if isFirst then p1 else pc
  let hStep := if isFirst then pc - p1 else p2 - pc
  let k := if isFirst then j else j - N1
  let xd := q * N' + (a * N' + k * hStep)
  let u := xd ^ α
  let sDen := u * dQ
  let sNum := q1 * (N' ^ α * q2 - u)
  ((sNum * 100000000) / sDen, min 100000000 ((sNum * 100000000 + sDen - 1) / sDen))

/-- Single-bin secant-tangent quadrature enclosure for `checkLomax`. -/
@[expose] def lomaxBin (α p1 pc p2 q N1 N2 i : ℕ) : ℕ × ℕ :=
  let q1 := (q + p1) ^ α
  let q2 := (q + p2) ^ α
  let dQ := q2 - q1
  let p0 := lomaxPt α p1 pc p2 q N1 N2 i
  let p1' := lomaxPt α p1 pc p2 q N1 N2 (i + 1)
  let isFirst := decide (i < N1)
  let N' := if isFirst then N1 else N2
  let a := if isFirst then p1 else pc
  let hStep := if isFirst then pc - p1 else p2 - pc
  let k1 := if isFirst then i + 1 else i + 1 - N1
  let hNum := if isFirst then (pc - p1) * N2 else (p2 - pc) * N1
  let xd1 := q * N' + (a * N' + k1 * hStep)
  let dNum := hStep * α * N' ^ α * q1 * q2
  let dDen := xd1 ^ α * xd1 * dQ
  let duLo := (dNum * 100000000) / dDen
  let duHi := (dNum * 100000000 + dDen - 1) / dDen
  quadBinBounds hNum p0.1 p0.2 p1'.1 p1'.2
    (min 100000000 (p1'.1 + duLo)) (min 100000000 (p1'.2 + duHi)) p1'.1 p1'.2

/-- Certified rational secant-tangent check for `crie (lomaxMeasure 1 α) (p1 / q) (p2 / q)`,
splitting `[p1 / q, p2 / q]` at `pc / q` into `N1` + `N2` steps. -/
@[expose] def checkLomax (α p1 pc p2 q N1 N2 loNum hiNum targetDen : ℕ) : Bool :=
  if 0 < α && 0 < q && 0 < N1 && 0 < N2 && p1 < pc && pc < p2 && 0 < targetDen then
    let tot := sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0
    let den := 2 * (q * N1 * N2) * 100000000
    loNum * den ≤ targetDen * tot.1 && targetDen * tot.2 ≤ hiNum * den
  else false

/-- Certified `Nat` quadrature theorem for `lomaxMeasure 1 α`. -/
theorem crie_lomaxMeasure_bounds_of_check {α p1 pc p2 q N1 N2 loNum hiNum targetDen : ℕ}
    (hchk : checkLomax α p1 pc p2 q N1 N2 loNum hiNum targetDen = true) :
    (loNum : ℝ) / targetDen ≤ crie (lomaxMeasure 1 α) ((p1 : ℝ) / q) ((p2 : ℝ) / q) ∧
      crie (lomaxMeasure 1 α) ((p1 : ℝ) / q) ((p2 : ℝ) / q) ≤ (hiNum : ℝ) / targetDen := by
  have hcond : (0 < α && 0 < q && 0 < N1 && 0 < N2 && p1 < pc && pc < p2 && 0 < targetDen) =
      true := by
    by_cases h : (0 < α && 0 < q && 0 < N1 && 0 < N2 && p1 < pc && pc < p2 && 0 < targetDen) =
        true
    · exact h
    · dsimp only [checkLomax] at hchk
      rw [ite_eq_right h] at hchk
      exact absurd hchk Bool.false_ne_true
  have hchk' := hchk
  dsimp only [checkLomax] at hchk'
  rw [ite_eq_left hcond] at hchk'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
  obtain ⟨hlo_chk, hhi_chk⟩ := hchk'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨⟨hα, hq⟩, hN1⟩, hN2⟩, hp1c⟩, hcp2⟩, htDen⟩ := hcond
  have hαR : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one hαR
  let τ₁ : ℝ := (p1 : ℝ) / q
  let τ₂ : ℝ := (p2 : ℝ) / q
  have hτ₁0 : 0 ≤ τ₁ := by positivity
  have hτ₁₂ : τ₁ < τ₂ := div_lt_div_of_pos_right (by exact_mod_cast hp1c.trans hcp2) hqR
  have hdom : (τ₁, τ₂) ∈ intervalDomain (lomaxMeasure 1 α) := by
    have hS1 := survivalFun_lomaxMeasure zero_lt_one hαR hτ₁0
    have hS2 := survivalFun_lomaxMeasure zero_lt_one hαR (hτ₁0.trans hτ₁₂.le)
    rw [survivalFun_def] at hS1 hS2
    rw [mem_intervalDomain_iff]
    have hltS : ((1 : ℝ) / (1 + τ₂)) ^ (α : ℝ) < ((1 : ℝ) / (1 + τ₁)) ^ (α : ℝ) :=
      Real.rpow_lt_rpow (by positivity)
        (one_div_lt_one_div_of_lt (by linarith) (by linarith)) hαR
    linarith
  let N := N1 + N2
  let h_den := q * N1 * N2
  let x : Fin (N + 1) → ℝ := fun j ↦
    if decide (j.1 ≤ N1) then
      ((p1 * N1 + j.1 * (pc - p1) : ℕ) : ℝ) / ((q * N1 : ℕ) : ℝ)
    else
      ((pc * N2 + (j.1 - N1) * (p2 - pc) : ℕ) : ℝ) / ((q * N2 : ℕ) : ℝ)
  have hx0 : x 0 = τ₁ := by
    dsimp [x, τ₁]
    push_cast
    field_simp [hqR.ne']
    ring
  have hxN : x ⟨N, Nat.lt_succ_self N⟩ = τ₂ := by
    dsimp [x, τ₂]
    have hnot : decide (N ≤ N1) = false := decide_eq_false (by dsimp [N]; omega)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, show N - N1 = N2 by dsimp [N]; omega]
    push_cast [Nat.cast_sub hcp2.le]
    field_simp [hqR.ne', (Nat.cast_pos.mpr hN2).ne']
    ring
  have hx_eq_split : ((p1 * N1 + N1 * (pc - p1) : ℕ) : ℝ) / ((q * N1 : ℕ) : ℝ) =
      (pc : ℝ) / q := by
    push_cast [Nat.cast_sub hp1c.le]
    field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne']
    ring
  have hx_w_aux : ∀ i : Fin N,
      x i.succ - x i.castSucc =
        (((if decide (i.1 < N1) then (pc - p1) * N2 else (p2 - pc) * N1 : ℕ) : ℝ)) / h_den := by
    intro i
    dsimp [x, h_den]
    by_cases hi : i.1 < N1
    · have hdec : decide (i.1 < N1) = true := decide_eq_true hi
      have hd1 : decide (i.1 ≤ N1) = true := decide_eq_true hi.le
      have hd2 : decide (i.1 + 1 ≤ N1) = true := decide_eq_true hi
      simp only [hdec, hd1, hd2, ↓reduceIte]
      push_cast [Nat.cast_sub hp1c.le]
      field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne']
      ring
    · have hdec : decide (i.1 < N1) = false := decide_eq_false hi
      have hd2 : decide (i.1 + 1 ≤ N1) = false := decide_eq_false (by omega)
      have hsub : i.1 + 1 - N1 = (i.1 - N1) + 1 := by omega
      simp only [hdec, hd2, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : i.1 = N1
      · have hd1 : decide (i.1 ≤ N1) = true := decide_eq_true heq.le
        simp only [hd1, ↓reduceIte]
        rw [heq, hx_eq_split]
        simp only [Nat.add_sub_cancel_left, one_mul]
        push_cast [Nat.cast_sub hcp2.le]
        field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne']
        ring
      · have hd1 : decide (i.1 ≤ N1) = false := decide_eq_false (by omega)
        simp only [hd1, Bool.false_eq_true, ↓reduceIte, hsub]
        push_cast [Nat.cast_sub hcp2.le]
        field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne']
        ring
  have hx_mono : Monotone x := by
    have hstep : ∀ i : ℕ, (hi : i < N) →
        x ⟨i, Nat.lt_succ_of_lt hi⟩ ≤ x ⟨i + 1, Nat.succ_lt_succ hi⟩ := fun i hi ↦ by
      have hw := hx_w_aux ⟨i, hi⟩
      change x ⟨i + 1, Nat.succ_lt_succ hi⟩ - x ⟨i, Nat.lt_succ_of_lt hi⟩ = _ at hw
      have hnn : (0 : ℝ) ≤
          (((if decide (i < N1) then (pc - p1) * N2 else (p2 - pc) * N1 : ℕ) : ℝ)) / h_den := by
        positivity
      linarith
    intro a b hab
    induction b using Fin.inductionOn with
    | zero =>
      have : a = 0 := Fin.le_zero_iff.mp hab
      subst this; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Fin.le_castSucc_iff.mpr hlt)).trans (hstep b.1 b.2)
  have hx_pos : ∀ j : Fin (N + 1), 0 ≤ x j := fun j ↦ hτ₁0.trans (hx0 ▸ hx_mono (Fin.zero_le j))
  have hS_conv : ConvexOn ℝ (Set.Icc τ₁ τ₂) (survivalFun (lomaxMeasure 1 α)) :=
    (lomaxMeasure_one_convexOn α hα).subset
      (fun _ hz ↦ hτ₁0.trans hz.1) (convex_Icc τ₁ τ₂)
  have hS_deriv_fn : ∀ z ∈ Set.Icc τ₁ τ₂,
      HasDerivWithinAt (survivalFun (lomaxMeasure 1 (α : ℝ)))
        (-(α : ℝ) * (1 + z) ^ (-((α + 1 : ℕ) : ℝ))) (Set.Icc τ₁ τ₂) z := fun z hz ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(α : ℝ)))
        (-(α : ℝ) * (1 + z) ^ (-((α + 1 : ℕ) : ℝ))) z := by
      have h := ((hasDerivAt_id' z).const_add 1).rpow_const (p := -(α : ℝ))
        (Or.inl (by linarith [hτ₁0.trans hz.1]))
      refine h.congr_deriv ?_
      push_cast; ring_nf
    refine hd1.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · rw [survivalFun_lomaxMeasure zero_lt_one hαR (hτ₁0.trans ht.1), one_div,
        Real.inv_rpow (by linarith [hτ₁0.trans ht.1]),
        ← Real.rpow_neg (by linarith [hτ₁0.trans ht.1])]
    · rw [survivalFun_lomaxMeasure zero_lt_one hαR (hτ₁0.trans hz.1), one_div,
        Real.inv_rpow (by linarith [hτ₁0.trans hz.1]),
        ← Real.rpow_neg (by linarith [hτ₁0.trans hz.1])]
  let q1 := (q + p1) ^ α
  let q2 := (q + p2) ^ α
  let dQ := q2 - q1
  have hq12 : q1 < q2 := Nat.pow_lt_pow_left (by omega) hα.ne'
  have hdQ_pos : 0 < dQ := Nat.sub_pos_of_lt hq12
  have hS_sub : survivalFun (lomaxMeasure 1 (α : ℝ)) τ₁ -
      survivalFun (lomaxMeasure 1 (α : ℝ)) τ₂ =
      ((q : ℝ) ^ α * dQ) / ((q1 : ℝ) * q2) := by
    rw [survivalFun_lomaxMeasure zero_lt_one hαR hτ₁0,
      survivalFun_lomaxMeasure zero_lt_one hαR (hτ₁0.trans hτ₁₂.le)]
    dsimp only [τ₁, τ₂, q1, q2, dQ]
    rw [one_div, one_div, Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow,
      show (1 : ℝ) + (p1 : ℝ) / q = ((q + p1 : ℕ) : ℝ) / q by push_cast; field_simp [hqR.ne'],
      show (1 : ℝ) + (p2 : ℝ) / q = ((q + p2 : ℕ) : ℝ) / q by push_cast; field_simp [hqR.ne'],
      div_pow, div_pow, inv_div, inv_div,
      Nat.cast_sub (show (q + p1) ^ α ≤ (q + p2) ^ α from hq12.le)]
    push_cast
    have hq1_pos : (0 : ℝ) < ((q + p1 : ℕ) : ℝ) ^ α := by positivity
    have hq2_pos : (0 : ℝ) < ((q + p2 : ℕ) : ℝ) ^ α := by positivity
    field_simp [hq1_pos.ne', hq2_pos.ne']
  let xM : ℕ → ℕ × ℕ × ℕ := fun j ↦
    if decide (j ≤ N1) then (N1, p1 * N1 + j * (pc - p1), q * N1 + (p1 * N1 + j * (pc - p1)))
    else (N2, pc * N2 + (j - N1) * (p2 - pc), q * N2 + (pc * N2 + (j - N1) * (p2 - pc)))
  have hxM_eq : ∀ j : Fin (N + 1),
      x j = ((xM j.1).2.1 : ℝ) / (q * (xM j.1).1 : ℕ) ∧
        (xM j.1).2.2 = q * (xM j.1).1 + (xM j.1).2.1 := fun j ↦ by
    dsimp [x, xM]
    cases decide (j.1 ≤ N1) <;> exact ⟨rfl, rfl⟩
  have hU_pt : ∀ j : Fin (N + 1),
      let N' := (xM j.1).1
      let xd := (xM j.1).2.2
      N' ^ α * q2 ≥ xd ^ α ∧
      (survivalFun (lomaxMeasure 1 (α : ℝ)) (x j) - survivalFun (lomaxMeasure 1 (α : ℝ)) τ₂) /
        (survivalFun (lomaxMeasure 1 (α : ℝ)) τ₁ - survivalFun (lomaxMeasure 1 (α : ℝ)) τ₂) =
        ((q1 * (N' ^ α * q2 - xd ^ α) : ℕ) : ℝ) / ((xd ^ α * dQ : ℕ) : ℝ) := by
    intro j
    dsimp only
    set N' := (xM j.1).1
    set xn := (xM j.1).2.1
    set xd := (xM j.1).2.2
    have hN'_pos : 0 < N' := by dsimp [N', xM]; split_ifs <;> assumption
    have hxd_nat : xd = q * N' + xn := (hxM_eq j).2
    have hx_le : x j ≤ τ₂ := hxN ▸ hx_mono (Fin.le_last j)
    have hmul_N : xd ≤ N' * (q + p2) := by
      have hx2 : (xn : ℝ) / ((q : ℝ) * N') ≤ (p2 : ℝ) / q := by
        simpa [Nat.cast_mul] using ((hxM_eq j).1.symm.trans_le hx_le)
      have hxd1 : (xd : ℝ) = (q : ℝ) * N' + xn := by exact_mod_cast hxd_nat
      have h1 : (xd : ℝ) / ((q : ℝ) * N') ≤ ((q + p2 : ℕ) : ℝ) / q := by
        rw [hxd1, add_div, div_self (by positivity)]
        have hqN_eq : ((q : ℝ) * N' + (p2 : ℝ) * N') / ((q : ℝ) * N') =
            ((q + p2 : ℕ) : ℝ) / q := by
          push_cast; field_simp [hqR.ne', (Nat.cast_pos.mpr hN'_pos).ne']
        have h2 : (1 : ℝ) + (xn : ℝ) / ((q : ℝ) * N') ≤ 1 + (p2 : ℝ) / q := by linarith
        have h3 : (1 : ℝ) + (p2 : ℝ) / q = ((q + p2 : ℕ) : ℝ) / q := by
          push_cast; field_simp [hqR.ne']
        linarith
      rw [div_le_div_iff₀ (by positivity) hqR] at h1
      exact_mod_cast (by nlinarith : (xd : ℝ) ≤ (N' : ℝ) * ((q + p2 : ℕ) : ℝ))
    have hpow_le : xd ^ α ≤ N' ^ α * q2 := by
      dsimp only [q2]; rw [← mul_pow]; exact Nat.pow_le_pow_left hmul_N α
    refine ⟨hpow_le, ?_⟩
    rw [hS_sub, survivalFun_lomaxMeasure zero_lt_one hαR (hx_pos j),
      survivalFun_lomaxMeasure zero_lt_one hαR (hτ₁0.trans hτ₁₂.le),
      (hxM_eq j).1]
    have h1x : 1 + (xn : ℝ) / ((q * N' : ℕ) : ℝ) = (xd : ℝ) / ((q * N' : ℕ) : ℝ) := by
      rw [hxd_nat]; push_cast; field_simp [hqR.ne', (Nat.cast_pos.mpr hN'_pos).ne']
    have h1t : 1 + τ₂ = ((q + p2 : ℕ) : ℝ) / q := by
      dsimp [τ₂]; push_cast; field_simp [hqR.ne']
    rw [one_div, one_div, Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow,
      h1x, h1t, div_pow, div_pow, inv_div, inv_div]
    push_cast [Nat.cast_sub hpow_le]
    have hq1R : (0 : ℝ) < q1 := by dsimp [q1]; positivity
    have hq2R : (0 : ℝ) < q2 := by dsimp [q2]; positivity
    have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr (by rw [hxd_nat]; positivity)
    have hdQR : (0 : ℝ) < dQ := Nat.cast_pos.mpr hdQ_pos
    field_simp [hqR.ne', (Nat.cast_pos.mpr hN'_pos).ne', hq1R.ne', hq2R.ne', hxdR.ne', hdQR.ne']
    dsimp [q2]; push_cast; ring
  let s_lo : Fin (N + 1) → ℕ := fun j ↦ (lomaxPt α p1 pc p2 q N1 N2 j.1).1
  let s_hi : Fin (N + 1) → ℕ := fun j ↦ (lomaxPt α p1 pc p2 q N1 N2 j.1).2
  have hs_b : ∀ j : Fin (N + 1), (s_lo j : ℝ) / 100000000 ≤
      (survivalFun (lomaxMeasure 1 α) (x j) - survivalFun (lomaxMeasure 1 α) τ₂) /
        (survivalFun (lomaxMeasure 1 α) τ₁ - survivalFun (lomaxMeasure 1 α) τ₂) ∧
      (survivalFun (lomaxMeasure 1 α) (x j) - survivalFun (lomaxMeasure 1 α) τ₂) /
        (survivalFun (lomaxMeasure 1 α) τ₁ - survivalFun (lomaxMeasure 1 α) τ₂) ≤
      (s_hi j : ℝ) / 100000000 ∧ s_hi j ≤ 100000000 := by
    intro j
    obtain ⟨_, hU_eq⟩ := hU_pt j
    have hxd_pos : 0 < (xM j.1).2.2 := by
      rw [(hxM_eq j).2]
      have : 0 < (xM j.1).1 := by dsimp [xM]; split_ifs <;> assumption
      positivity
    have hden_pos : 0 < (xM j.1).2.2 ^ α * dQ := mul_pos (pow_pos hxd_pos α) hdQ_pos
    obtain ⟨hfl, hcl⟩ := nat_div_le_div_add_one
      (P := q1 * ((xM j.1).1 ^ α * q2 - (xM j.1).2.2 ^ α)) hden_pos (by decide : 0 < 100000000)
    have hU_le1 : ((q1 * ((xM j.1).1 ^ α * q2 - (xM j.1).2.2 ^ α) : ℕ) : ℝ) /
        (((xM j.1).2.2 ^ α * dQ : ℕ) : ℝ) ≤ 1 := by
      rw [← hU_eq, div_le_one (survivalFun_sub_pos_of_mem_intervalDomain hdom)]
      exact sub_le_sub_right (antitone_survivalFun _ (hx0 ▸ hx_mono (Fin.zero_le j))) _
    have hs_eq : s_lo j =
        (q1 * ((xM j.1).1 ^ α * q2 - (xM j.1).2.2 ^ α) * 100000000) /
          ((xM j.1).2.2 ^ α * dQ) ∧
        s_hi j = min 100000000 ((q1 * ((xM j.1).1 ^ α * q2 - (xM j.1).2.2 ^ α) * 100000000 +
          (xM j.1).2.2 ^ α * dQ - 1) / ((xM j.1).2.2 ^ α * dQ)) := by
      dsimp only [s_lo, s_hi, lomaxPt, xM]
      cases decide (j.1 ≤ N1) <;> exact ⟨rfl, rfl⟩
    refine ⟨hs_eq.1 ▸ hU_eq ▸ hfl, ?_, hs_eq.2 ▸ Nat.min_le_left _ _⟩
    rw [hs_eq.2, hU_eq, Nat.cast_min, ← min_div_div_right (by norm_num),
      show ((100000000 : ℕ) : ℝ) / 100000000 = 1 by norm_num]
    exact le_min hU_le1 hcl
  let h_num : Fin N → ℕ :=
    fun i ↦ if decide (i.1 < N1) then (pc - p1) * N2 else (p2 - pc) * N1
  let dS : Fin N → ℝ := fun i ↦ (α : ℝ) * (1 + x i.succ) ^ (-((α + 1 : ℕ) : ℝ))
  have hdS_nn : ∀ i : Fin N, 0 ≤ dS i := fun i ↦
    mul_nonneg hαR.le (Real.rpow_nonneg (by linarith [hx_pos i.succ]) _)
  have hx_deriv : ∀ i : Fin N,
      HasDerivWithinAt (survivalFun (lomaxMeasure 1 α)) (-dS i) (Set.Icc τ₁ τ₂) (x i.succ) := by
    intro i
    have hmem : x i.succ ∈ Set.Icc τ₁ τ₂ :=
      ⟨hx0 ▸ hx_mono (Fin.zero_le _), hxN ▸ hx_mono (Fin.le_last _)⟩
    convert hS_deriv_fn (x i.succ) hmem using 2
    dsimp [dS]; ring
  let duNat : Fin N → ℕ × ℕ := fun i ↦
    let isFirst := decide (i.1 < N1)
    let N' := if isFirst then N1 else N2
    let a := if isFirst then p1 else pc
    let hStep := if isFirst then pc - p1 else p2 - pc
    let k1 := if isFirst then i.1 + 1 else i.1 + 1 - N1
    let xd1 := q * N' + (a * N' + k1 * hStep)
    (hStep * α * N' ^ α * q1 * q2, xd1 ^ α * xd1 * dQ)
  have hdu_eq : ∀ i : Fin N,
      (x i.succ - x i.castSucc) * dS i /
        (survivalFun (lomaxMeasure 1 α) τ₁ - survivalFun (lomaxMeasure 1 α) τ₂) =
        ((duNat i).1 : ℝ) / ((duNat i).2 : ℝ) := by
    intro i
    rw [hx_w_aux i, hS_sub]
    dsimp only [dS, duNat]
    by_cases hi : i.1 < N1
    · have hdec : decide (i.1 < N1) = true := decide_eq_true hi
      have hd1 : decide (i.1 + 1 ≤ N1) = true := decide_eq_true hi
      have hx1 : x i.succ =
          ((p1 * N1 + (i.1 + 1) * (pc - p1) : ℕ) : ℝ) / ((q * N1 : ℕ) : ℝ) := by
        dsimp [x]; simp only [hd1, ↓reduceIte]
      simp only [hdec, ↓reduceIte]
      have h1x : 1 + x i.succ =
          ((q * N1 + (p1 * N1 + (i.1 + 1) * (pc - p1)) : ℕ) : ℝ) / ((q * N1 : ℕ) : ℝ) := by
        rw [hx1]; push_cast; field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne']
      rw [h1x, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
      push_cast
      have hxd1_pos : (0 : ℝ) < (q : ℝ) * N1 + (p1 * N1 + (i.1 + 1) * ((pc : ℝ) - p1)) := by
        have : (0 : ℝ) ≤ (pc : ℝ) - p1 := sub_nonneg.mpr (Nat.cast_le.mpr hp1c.le)
        positivity
      have hq1R : (0 : ℝ) < q1 := by dsimp [q1]; positivity
      have hq2R : (0 : ℝ) < q2 := by dsimp [q2]; positivity
      have hdQR : (0 : ℝ) < dQ := Nat.cast_pos.mpr hdQ_pos
      dsimp only [h_den]
      push_cast [Nat.cast_sub hp1c.le]
      field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne',
        hxd1_pos.ne', hq1R.ne', hq2R.ne', hdQR.ne']
      ring
    · have hdec : decide (i.1 < N1) = false := decide_eq_false hi
      have hd1 : decide (i.1 + 1 ≤ N1) = false := decide_eq_false (by omega)
      have hx1 : x i.succ =
          ((pc * N2 + (i.1 + 1 - N1) * (p2 - pc) : ℕ) : ℝ) / ((q * N2 : ℕ) : ℝ) := by
        dsimp [x]; simp only [hd1, Bool.false_eq_true, ↓reduceIte]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have h1x : 1 + x i.succ =
          ((q * N2 + (pc * N2 + (i.1 + 1 - N1) * (p2 - pc)) : ℕ) : ℝ) / ((q * N2 : ℕ) : ℝ) := by
        rw [hx1]; push_cast; field_simp [hqR.ne', (Nat.cast_pos.mpr hN2).ne']
      rw [h1x, Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
      push_cast [Nat.cast_sub hcp2.le]
      have hxd1_pos : (0 : ℝ) <
          (q : ℝ) * N2 + (pc * N2 + ((i.1 + 1 - N1 : ℕ) : ℝ) * ((p2 : ℝ) - pc)) := by
        have : (0 : ℝ) ≤ (p2 : ℝ) - pc := sub_nonneg.mpr (Nat.cast_le.mpr hcp2.le)
        positivity
      have hq1R : (0 : ℝ) < q1 := by dsimp [q1]; positivity
      have hq2R : (0 : ℝ) < q2 := by dsimp [q2]; positivity
      have hdQR : (0 : ℝ) < dQ := Nat.cast_pos.mpr hdQ_pos
      dsimp only [h_den]; push_cast
      field_simp [hqR.ne', (Nat.cast_pos.mpr hN1).ne', (Nat.cast_pos.mpr hN2).ne',
        hxd1_pos.ne', hq1R.ne', hq2R.ne', hdQR.ne']
      ring
  let du_lo : Fin N → ℕ := fun i ↦ ((duNat i).1 * 100000000) / (duNat i).2
  let du_hi : Fin N → ℕ := fun i ↦ ((duNat i).1 * 100000000 + (duNat i).2 - 1) / (duNat i).2
  have hdu_b : ∀ i : Fin N, (du_lo i : ℝ) / 100000000 ≤
      (x i.succ - x i.castSucc) * dS i / (survivalFun (lomaxMeasure 1 α) τ₁ -
        survivalFun (lomaxMeasure 1 α) τ₂) ∧
      (x i.succ - x i.castSucc) * dS i / (survivalFun (lomaxMeasure 1 α) τ₁ -
        survivalFun (lomaxMeasure 1 α) τ₂) ≤ (du_hi i : ℝ) / 100000000 := by
    intro i
    have hden_pos : 0 < (duNat i).2 := by
      dsimp [duNat]; split_ifs <;> positivity
    rw [hdu_eq i]
    exact nat_div_le_div_add_one hden_pos (by decide : 0 < 100000000)
  have hquad := crie_convex_deriv_nat_quadrature hdom hx0 hxN hx_mono hS_conv hdS_nn hx_deriv
    hx_w_aux hs_b hdu_b
  change ((∑ i : Fin N, (lomaxBin α p1 pc p2 q N1 N2 i.1).1 : ℕ) : ℝ) /
      (2 * h_den * 100000000) ≤ crie (lomaxMeasure 1 α) τ₁ τ₂ ∧
    crie (lomaxMeasure 1 α) τ₁ τ₂ ≤
      ((∑ i : Fin N, (lomaxBin α p1 pc p2 q N1 N2 i.1).2 : ℕ) : ℝ) /
      (2 * h_den * 100000000) at hquad
  have hsum_eq := sumPairsAux_eq (lomaxBin α p1 pc p2 q N1 N2) N 0 0
  rw [zero_add, zero_add] at hsum_eq
  have htot1 : (sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0).1 =
      ∑ i : Fin N, (lomaxBin α p1 pc p2 q N1 N2 i.1).1 := congrArg Prod.fst hsum_eq
  have htot2 : (sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0).2 =
      ∑ i : Fin N, (lomaxBin α p1 pc p2 q N1 N2 i.1).2 := congrArg Prod.snd hsum_eq
  rw [← htot1, ← htot2] at hquad
  have htDenR : (0 : ℝ) < targetDen := Nat.cast_pos.mpr htDen
  refine ⟨?_, ?_⟩
  · have h1 : ((loNum : ℝ) / targetDen) ≤
        ((sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0).1 : ℝ) /
          (2 * h_den * 100000000) := by
      rw [div_le_div_iff₀ htDenR (by positivity)]
      exact_mod_cast (show loNum * (2 * h_den * 100000000) ≤
          (sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0).1 * targetDen by
        dsimp only [h_den]; rw [mul_comm _ targetDen]; exact hlo_chk)
    exact h1.trans hquad.1
  · have h2 : ((sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0).2 : ℝ) /
          (2 * h_den * 100000000) ≤ (hiNum : ℝ) / targetDen := by
      rw [div_le_div_iff₀ (by positivity) htDenR]
      exact_mod_cast (show (sumPairsAux (lomaxBin α p1 pc p2 q N1 N2) (N1 + N2) 0 0).2 *
          targetDen ≤ hiNum * (2 * h_den * 100000000) by
        dsimp only [h_den]; rw [mul_comm _ targetDen]; exact hhi_chk)
    exact hquad.2.trans h2

end LomaxCertifier

end Papers.arxiv_2603_16037
