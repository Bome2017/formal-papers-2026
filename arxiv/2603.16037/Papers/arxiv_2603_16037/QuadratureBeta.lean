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
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Certified `Nat` Quadrature Checker for `Beta(3 / 10, 1)`

Provides a pure-`Nat` secant-tangent quadrature checker `checkBeta03` and soundness theorem
`crie_betaMeasure_three_tenths_bounds_of_check` for `crie (betaMeasure (3 / 10) 1) (p1 / q)
(p2 / q)`, built on binary-search 10th-root floor enclosures (`tenthRootFloorAux`) and
`Quadrature.crie_convex_deriv_nat_quadrature`. Together with `crie_powerMeasure`, this certifies
all 9 Table 1 `PD(0.3, 0.9)` entries (`ArXiv.tex` L464–474).

## Main declarations

- `tenthRootFloorAux`, `betaPt`, `betaBin`, `checkBeta03`: pure-`Nat` binary search for
  `⌊65536 * (u / v)^(1 / 10)⌋`, point/bin enclosures, and verifier on uniform `N`-bin grids.
- `crie_betaMeasure_three_tenths_bounds_of_check`: soundness theorem reducing
  `crie (betaMeasure (3 / 10) 1)` bounds to `checkBeta03 ... = true`.

## Source correspondence

- Example 1 and Table 1 (`ArXiv.tex` L456–491) of Chadjiconstantinidis and Bozikas
  (`arXiv:2603.16037`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

section BetaCertifier

/-- Binary search for `⌊65536 * (u / v) ^ (1 / 10)⌋`. -/
@[expose] def tenthRootFloorAux (uW10 v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := (lo + hi + 1) / 2
    if mid ^ 10 * v ≤ uW10 then tenthRootFloorAux uW10 v k mid hi
    else tenthRootFloorAux uW10 v k lo (mid - 1)

/-- 10th-root floor table entry `⌊65536 * (u / v) ^ (1 / 10)⌋` via 17-step binary search. -/
@[expose] def betaW (u v : ℕ) : ℕ :=
  tenthRootFloorAux (u * 65536 ^ 10) v 17 0 65536

/-- Certified rational point `(ok, (aLo, aHi))` at scale `65536^3` for
`((p1 * N + j * (p2 - p1)) / (q * N))^(3 / 10)`. -/
@[expose] def betaPt (p1 p2 q N j : ℕ) : Bool × ℕ × ℕ :=
  let v := q * N
  let u := p1 * N + j * (p2 - p1)
  let w := betaW u v
  let ok := w ^ 10 * v ≤ u * 65536 ^ 10 && u * 65536 ^ 10 ≤ (w + 1) ^ 10 * v
  (ok, (w ^ 3, if u == v then 65536 ^ 3 else (w + 1) ^ 3))

/-- Single-bin secant-tangent quadrature enclosure for `checkBeta03`. -/
@[expose] def betaBin (p1 p2 q N i : ℕ) : ℕ × ℕ :=
  let a0Hi := (betaPt p1 p2 q N 0).2.2
  let aNLo := (betaPt p1 p2 q N N).2.1
  let aNHi := (betaPt p1 p2 q N N).2.2
  let dALo := aNLo - a0Hi
  let dAHi := aNHi - (betaPt p1 p2 q N 0).2.1
  let a0 := (betaPt p1 p2 q N i).2
  let a1 := (betaPt p1 p2 q N (i + 1)).2
  let u1 := p1 * N + (i + 1) * (p2 - p1)
  let sLo0 := ((aNLo - a0.2) * 100000000) / dAHi
  let sHi0 := min 100000000 (((aNHi - a0.1) * 100000000 + dALo - 1) / dALo)
  let sLo1 := ((aNLo - a1.2) * 100000000) / dAHi
  let sHi1 := min 100000000 (((aNHi - a1.1) * 100000000 + dALo - 1) / dALo)
  let duLo := (3 * (p2 - p1) * a1.1 * 100000000) / (10 * u1 * dAHi)
  let duHi := (3 * (p2 - p1) * a1.2 * 100000000 + 10 * u1 * dALo - 1) / (10 * u1 * dALo)
  quadBinBounds (p2 - p1) sLo0 sHi0 sLo1 sHi1
    (min 100000000 (sLo1 + duLo)) (min 100000000 (sHi1 + duHi)) sLo1 sHi1

/-- Certified `Nat` secant-tangent checker for `crie (betaMeasure (3 / 10) 1) (p1 / q) (p2 / q)`
with `N` uniform subintervals and `W = 65536` 10th-root floor table. -/
@[expose] def checkBeta03 (p1 p2 q N loNum hiNum targetDen : ℕ) : Bool :=
  if 0 < q && 0 < N && 0 < p1 && p1 < p2 && p2 ≤ q && 0 < targetDen then
    let allOk := (List.finRange (N + 1)).all (fun j ↦ (betaPt p1 p2 q N j.1).1)
    let a0Hi := (betaPt p1 p2 q N 0).2.2
    let aNLo := (betaPt p1 p2 q N N).2.1
    if allOk && a0Hi < aNLo then
      let tot := sumPairsAux (betaBin p1 p2 q N) N 0 0
      let den := 2 * (q * N) * 100000000
      loNum * den ≤ targetDen * tot.1 && targetDen * tot.2 ≤ hiNum * den
    else false
  else false

private lemma betaMeasure_three_tenths_convexOn :
    ConvexOn ℝ (Set.Icc 0 1) (survivalFun (betaMeasure (3 / 10 : ℝ) 1)) := by
  have hc0 : (0 : ℝ) < 3 / 10 := by norm_num
  have heq : EqOn (survivalFun (betaMeasure (3 / 10 : ℝ) 1))
      (fun x : ℝ ↦ 1 - x ^ (3 / 10 : ℝ)) (Set.Icc 0 1) := fun x hx ↦
    survivalFun_betaMeasure_one hc0 hx.1 hx.2
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ ↦ x ^ (3 / 10 : ℝ)) :=
    (Real.concaveOn_rpow (by norm_num) (by norm_num)).subset Icc_subset_Ici_self
      (convex_Icc 0 1)
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ ↦ 1 + -x ^ (3 / 10 : ℝ)) :=
    (convexOn_const (1 : ℝ) (convex_Icc 0 1)).add hconc.neg
  exact hconv.congr fun x hx ↦ by dsimp only; rw [← sub_eq_add_neg, heq hx]

private lemma betaPt_spec {p1 p2 q N j : ℕ} (hq : 0 < q) (hN : 0 < N) (hp12 : p1 ≤ p2)
    (hp2q : p2 ≤ q) (hj : j ≤ N) (hj_ok : (betaPt p1 p2 q N j).1 = true) :
    ((betaPt p1 p2 q N j).2.1 : ℝ) / ((65536 ^ 3 : ℕ) : ℝ) ≤
        (((p1 * N + j * (p2 - p1) : ℕ) : ℝ) / ((q * N : ℕ) : ℝ)) ^ (3 / 10 : ℝ) ∧
      (((p1 * N + j * (p2 - p1) : ℕ) : ℝ) / ((q * N : ℕ) : ℝ)) ^ (3 / 10 : ℝ) ≤
        ((betaPt p1 p2 q N j).2.2 : ℝ) / ((65536 ^ 3 : ℕ) : ℝ) := by
  dsimp only [betaPt] at hj_ok ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hj_ok
  set v := q * N
  set u := p1 * N + j * (p2 - p1)
  set w := betaW u v
  have hv : (0 : ℝ) < v := Nat.cast_pos.mpr (mul_pos hq hN)
  have hW : (0 : ℝ) < (65536 : ℕ) := by positivity
  have hW3 : (0 : ℝ) < ((65536 ^ 3 : ℕ) : ℝ) := by positivity
  have hmem01 : 0 ≤ (u : ℝ) / v ∧ (u : ℝ) / v ≤ 1 := by
    refine ⟨by positivity, (div_le_one hv).mpr ?_⟩
    have huv : u ≤ v := by
      dsimp only [u, v]
      calc p1 * N + j * (p2 - p1) ≤ p1 * N + N * (p2 - p1) := by gcongr
        _ = (p1 + (p2 - p1)) * N := by ring
        _ = p2 * N := by rw [Nat.add_sub_cancel' hp12]
        _ ≤ q * N := Nat.mul_le_mul_right N hp2q
    exact_mod_cast huv
  have hw_lo : (w : ℝ) / (65536 : ℕ) ≤ ((u : ℝ) / v) ^ (1 / 10 : ℝ) := by
    have h10 : ((w : ℝ) / (65536 : ℕ)) ^ (10 : ℕ) ≤ (u : ℝ) / v := by
      rw [div_pow, div_le_iff₀ (pow_pos hW 10), div_mul_eq_mul_div, le_div_iff₀ hv]
      exact_mod_cast hj_ok.1
    have hr : (w : ℝ) / (65536 : ℕ) ≤ ((u : ℝ) / v) ^ (10 : ℝ)⁻¹ :=
      (Real.le_rpow_inv_iff_of_pos (by positivity) hmem01.1 (by norm_num)).mpr
        (by rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h10)
    simpa only [one_div] using hr
  have hw_hi : ((u : ℝ) / v) ^ (1 / 10 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) / (65536 : ℕ) := by
    have h10 : (u : ℝ) / v ≤ (((w + 1 : ℕ) : ℝ) / (65536 : ℕ)) ^ (10 : ℕ) := by
      rw [div_pow, le_div_iff₀ (pow_pos hW 10), div_mul_eq_mul_div, div_le_iff₀ hv]
      exact_mod_cast hj_ok.2
    have hr : ((u : ℝ) / v) ^ (10 : ℝ)⁻¹ ≤ ((w + 1 : ℕ) : ℝ) / (65536 : ℕ) :=
      (Real.rpow_inv_le_iff_of_pos hmem01.1 (by positivity) (by norm_num)).mpr
        (by rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h10)
    simpa only [one_div] using hr
  have hpow_eq : ((u : ℝ) / v) ^ (3 / 10 : ℝ) = (((u : ℝ) / v) ^ (1 / 10 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast (((u : ℝ) / v) ^ (1 / 10 : ℝ)) 3, ← Real.rpow_mul hmem01.1]
    norm_num
  rw [hpow_eq]
  refine ⟨?_, ?_⟩
  · have h1 := pow_le_pow_left₀ (by positivity) hw_lo 3
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow] at h1
    exact h1
  · split_ifs with huv
    · have huv' : u = v := beq_iff_eq.mp huv
      have hx1 : (u : ℝ) / v = 1 := by rw [huv', div_self hv.ne']
      rw [hx1, Real.one_rpow, one_pow, div_self hW3.ne']
    · have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hmem01.1 _) hw_hi 3
      rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow] at h1
      exact h1

/-- Certified `Nat` quadrature theorem for `crie (betaMeasure (3 / 10) 1) (p1 / q) (p2 / q)`. -/
theorem crie_betaMeasure_three_tenths_bounds_of_check {p1 p2 q N loNum hiNum targetDen : ℕ}
    (hchk : checkBeta03 p1 p2 q N loNum hiNum targetDen = true) :
    (loNum : ℝ) / targetDen ≤ crie (betaMeasure (3 / 10) 1) ((p1 : ℝ) / q) ((p2 : ℝ) / q) ∧
      crie (betaMeasure (3 / 10) 1) ((p1 : ℝ) / q) ((p2 : ℝ) / q) ≤ (hiNum : ℝ) / targetDen := by
  have hcond : (0 < q && 0 < N && 0 < p1 && p1 < p2 && p2 ≤ q && 0 < targetDen) = true := by
    by_cases h : (0 < q && 0 < N && 0 < p1 && p1 < p2 && p2 ≤ q && 0 < targetDen) = true
    · exact h
    · dsimp only [checkBeta03] at hchk
      rw [ite_eq_right h] at hchk
      exact absurd hchk Bool.false_ne_true
  have hchk1 := hchk
  dsimp only [checkBeta03] at hchk1
  rw [ite_eq_left hcond] at hchk1
  let W3 := 65536 ^ 3
  let allOk := (List.finRange (N + 1)).all (fun j ↦ (betaPt p1 p2 q N j.1).1)
  let a0Hi := (betaPt p1 p2 q N 0).2.2
  let aNLo := (betaPt p1 p2 q N N).2.1
  let aNHi := (betaPt p1 p2 q N N).2.2
  let dALo := aNLo - a0Hi
  let dAHi := aNHi - (betaPt p1 p2 q N 0).2.1
  have hsub_cond : (allOk && decide (a0Hi < aNLo)) = true := by
    by_cases h : (allOk && decide (a0Hi < aNLo)) = true
    · exact h
    · change (if (allOk && decide (a0Hi < aNLo)) = true then _ else false) = true at hchk1
      rw [ite_eq_right h] at hchk1
      exact absurd hchk1 Bool.false_ne_true
  have hchk2 := hchk1
  change (if (allOk && decide (a0Hi < aNLo)) = true then _ else false) = true at hchk2
  rw [ite_eq_left hsub_cond, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk2
  obtain ⟨hlo_chk, hhi_chk⟩ := hchk2
  rw [Bool.and_eq_true, decide_eq_true_eq] at hsub_cond
  obtain ⟨hallOk, ha0N⟩ := hsub_cond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨hq, hN⟩, hp1⟩, hp12⟩, hp2q⟩, htDen⟩ := hcond
  have hc0 : (0 : ℝ) < 3 / 10 := by norm_num
  have _ := isProbabilityMeasureBeta hc0 zero_lt_one
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let τ₁ : ℝ := (p1 : ℝ) / q
  let τ₂ : ℝ := (p2 : ℝ) / q
  have hτ₁_pos : 0 < τ₁ := div_pos (Nat.cast_pos.mpr hp1) hqR
  have hτ₁₂ : τ₁ < τ₂ := div_lt_div_of_pos_right (by exact_mod_cast hp12) hqR
  have hτ₂_le1 : τ₂ ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hp2q)
  have hdom : (τ₁, τ₂) ∈ intervalDomain (betaMeasure (3 / 10) 1) := by
    rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc0 ⟨hτ₁_pos.le, hτ₁₂.le.trans hτ₂_le1⟩,
      cdf_betaMeasure_one_right hc0 ⟨hτ₁_pos.le.trans hτ₁₂.le, hτ₂_le1⟩]
    exact Real.rpow_lt_rpow hτ₁_pos.le hτ₁₂ hc0
  let hDen := q * N
  have hhDen : 0 < hDen := mul_pos hq hN
  let x : Fin (N + 1) → ℝ := fun j ↦
    ((p1 * N + j.1 * (p2 - p1) : ℕ) : ℝ) / ((q * N : ℕ) : ℝ)
  have hx0 : x 0 = τ₁ := by
    dsimp [x, τ₁]; simp only [zero_mul, add_zero, Nat.cast_mul]
    field_simp [hqR.ne', (Nat.cast_pos.mpr hN).ne']
  have hxN : x ⟨N, Nat.lt_succ_self N⟩ = τ₂ := by
    dsimp [x, τ₂]; push_cast [Nat.cast_sub hp12.le]
    field_simp [hqR.ne', (Nat.cast_pos.mpr hN).ne']; ring
  have hx_w : ∀ i : Fin N, x i.succ - x i.castSucc = ((p2 - p1 : ℕ) : ℝ) / hDen := by
    intro i; dsimp [x, hDen]; push_cast [Nat.cast_sub hp12.le]; ring
  have hx_mono : Monotone x := fun a b hab ↦ by
    dsimp [x]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right _ (Fin.le_def.mp hab)) _)
      (by positivity)
  have hx_mem01 : ∀ j : Fin (N + 1), x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨hτ₁_pos.le.trans (hx0 ▸ hx_mono (Fin.zero_le j)),
     (hxN ▸ hx_mono (Fin.le_last j)).trans hτ₂_le1⟩
  have hW3 : (0 : ℝ) < (W3 : ℝ) := by dsimp [W3]; positivity
  have ha_spec : ∀ j : Fin (N + 1),
      ((betaPt p1 p2 q N j.1).2.1 : ℝ) / W3 ≤ (x j) ^ (3 / 10 : ℝ) ∧
        (x j) ^ (3 / 10 : ℝ) ≤ ((betaPt p1 p2 q N j.1).2.2 : ℝ) / W3 := fun j ↦
    betaPt_spec hq hN hp12.le hp2q (Nat.le_of_lt_succ j.2)
      ((List.all_eq_true.mp hallOk) j (List.mem_finRange j))
  have ha0 : ((betaPt p1 p2 q N 0).2.1 : ℝ) / W3 ≤ τ₁ ^ (3 / 10 : ℝ) ∧
      τ₁ ^ (3 / 10 : ℝ) ≤ (a0Hi : ℝ) / W3 := by
    have h0 := ha_spec 0
    rw [Fin.val_zero, hx0] at h0
    exact h0
  have haN : (aNLo : ℝ) / W3 ≤ τ₂ ^ (3 / 10 : ℝ) ∧
      τ₂ ^ (3 / 10 : ℝ) ≤ (aNHi : ℝ) / W3 := by
    have hN' := ha_spec ⟨N, Nat.lt_succ_self N⟩
    rw [hxN] at hN'
    exact hN'
  have hdA_pos : 0 < τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hτ₁_pos.le hτ₁₂ hc0)
  have ha0_le_N : (betaPt p1 p2 q N 0).2.1 ≤ aNHi := by
    have h1 : ((betaPt p1 p2 q N 0).2.1 : ℝ) / W3 ≤ (aNHi : ℝ) / W3 :=
      ha0.1.trans ((Real.rpow_le_rpow hτ₁_pos.le hτ₁₂.le hc0.le).trans haN.2)
    rw [div_le_div_iff_of_pos_right hW3] at h1; exact_mod_cast h1
  have hdA_b : (dALo : ℝ) / W3 ≤ τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ) ∧
      τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ) ≤ (dAHi : ℝ) / W3 := by
    dsimp [dALo, dAHi]
    push_cast [Nat.cast_sub ha0N.le, Nat.cast_sub ha0_le_N]
    constructor <;> linarith [ha0.1, ha0.2, haN.1, haN.2]
  have hdALo_pos : 0 < dALo := Nat.sub_pos_of_lt ha0N
  have hdAHi_pos : 0 < dAHi := lt_of_lt_of_le hdALo_pos (by
    have h0' : (betaPt p1 p2 q N 0).2.1 ≤ a0Hi := by
      have h1 : ((betaPt p1 p2 q N 0).2.1 : ℝ) / W3 ≤ (a0Hi : ℝ) / W3 := ha0.1.trans ha0.2
      rw [div_le_div_iff_of_pos_right hW3] at h1; exact_mod_cast h1
    have hN' : aNLo ≤ aNHi := by
      have h1 : (aNLo : ℝ) / W3 ≤ (aNHi : ℝ) / W3 := haN.1.trans haN.2
      rw [div_le_div_iff_of_pos_right hW3] at h1; exact_mod_cast h1
    omega)
  let s_lo : Fin (N + 1) → ℕ := fun j ↦ ((aNLo - (betaPt p1 p2 q N j.1).2.2) * 100000000) / dAHi
  let s_hi : Fin (N + 1) → ℕ := fun j ↦
    min 100000000 (((aNHi - (betaPt p1 p2 q N j.1).2.1) * 100000000 + dALo - 1) / dALo)
  have hs_b : ∀ j : Fin (N + 1), (s_lo j : ℝ) / 100000000 ≤
      (survivalFun (betaMeasure (3 / 10) 1) (x j) - survivalFun (betaMeasure (3 / 10) 1) τ₂) /
        (survivalFun (betaMeasure (3 / 10) 1) τ₁ - survivalFun (betaMeasure (3 / 10) 1) τ₂) ∧
      (survivalFun (betaMeasure (3 / 10) 1) (x j) - survivalFun (betaMeasure (3 / 10) 1) τ₂) /
        (survivalFun (betaMeasure (3 / 10) 1) τ₁ - survivalFun (betaMeasure (3 / 10) 1) τ₂) ≤
      (s_hi j : ℝ) / 100000000 ∧ s_hi j ≤ 100000000 := by
    intro j
    rw [survivalFun_betaMeasure_one hc0 (hx_mem01 j).1 (hx_mem01 j).2,
      survivalFun_betaMeasure_one hc0 hτ₁_pos.le (hτ₁₂.le.trans hτ₂_le1),
      survivalFun_betaMeasure_one hc0 (hτ₁_pos.le.trans hτ₁₂.le) hτ₂_le1]
    have hsub_eq : ((1 - (x j) ^ (3 / 10 : ℝ)) - (1 - τ₂ ^ (3 / 10 : ℝ))) /
        ((1 - τ₁ ^ (3 / 10 : ℝ)) - (1 - τ₂ ^ (3 / 10 : ℝ))) =
        (τ₂ ^ (3 / 10 : ℝ) - (x j) ^ (3 / 10 : ℝ)) /
          (τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ)) := by ring_nf
    rw [hsub_eq]
    have haj := ha_spec j
    have hU_le1 : (τ₂ ^ (3 / 10 : ℝ) - (x j) ^ (3 / 10 : ℝ)) /
        (τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ)) ≤ 1 := by
      rw [div_le_one hdA_pos]
      exact sub_le_sub_left (Real.rpow_le_rpow hτ₁_pos.le (hx0 ▸ hx_mono (Fin.zero_le j)) hc0.le) _
    have hnum_lo : ((aNLo - (betaPt p1 p2 q N j.1).2.2 : ℕ) : ℝ) / W3 ≤
        τ₂ ^ (3 / 10 : ℝ) - (x j) ^ (3 / 10 : ℝ) := by
      by_cases hle : (betaPt p1 p2 q N j.1).2.2 ≤ aNLo
      · push_cast [Nat.cast_sub hle]
        linarith [haN.1, haj.2]
      · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero, zero_div]
        exact sub_nonneg.mpr (Real.rpow_le_rpow (hx_mem01 j).1 (hxN ▸ hx_mono (Fin.le_last j))
          hc0.le)
    have hj_le_N : (betaPt p1 p2 q N j.1).2.1 ≤ aNHi := by
      have h1 : ((betaPt p1 p2 q N j.1).2.1 : ℝ) / W3 ≤ (aNHi : ℝ) / W3 :=
        haj.1.trans ((Real.rpow_le_rpow (hx_mem01 j).1 (hxN ▸ hx_mono (Fin.le_last j))
          hc0.le).trans haN.2)
      rw [div_le_div_iff_of_pos_right hW3] at h1; exact_mod_cast h1
    have hnum_hi : τ₂ ^ (3 / 10 : ℝ) - (x j) ^ (3 / 10 : ℝ) ≤
        ((aNHi - (betaPt p1 p2 q N j.1).2.1 : ℕ) : ℝ) / W3 := by
      push_cast [Nat.cast_sub hj_le_N]
      linarith [haN.2, haj.1]
    have hdiv_lo : ((aNLo - (betaPt p1 p2 q N j.1).2.2 : ℕ) : ℝ) / dAHi ≤
        (τ₂ ^ (3 / 10 : ℝ) - (x j) ^ (3 / 10 : ℝ)) / (τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ)) := by
      rw [show ((aNLo - (betaPt p1 p2 q N j.1).2.2 : ℕ) : ℝ) / dAHi =
        (((aNLo - (betaPt p1 p2 q N j.1).2.2 : ℕ) : ℝ) / W3) / ((dAHi : ℝ) / W3) by
        field_simp [(Nat.cast_pos.mpr hdAHi_pos).ne']]
      exact div_le_div₀
        (sub_nonneg.mpr (Real.rpow_le_rpow (hx_mem01 j).1 (hxN ▸ hx_mono (Fin.le_last j)) hc0.le))
        hnum_lo hdA_pos hdA_b.2
    have hdiv_hi : (τ₂ ^ (3 / 10 : ℝ) - (x j) ^ (3 / 10 : ℝ)) /
          (τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ)) ≤
        ((aNHi - (betaPt p1 p2 q N j.1).2.1 : ℕ) : ℝ) / dALo := by
      rw [show ((aNHi - (betaPt p1 p2 q N j.1).2.1 : ℕ) : ℝ) / dALo =
        (((aNHi - (betaPt p1 p2 q N j.1).2.1 : ℕ) : ℝ) / W3) / ((dALo : ℝ) / W3) by
        field_simp [(Nat.cast_pos.mpr hdALo_pos).ne']]
      exact div_le_div₀ (by positivity) hnum_hi (div_pos (Nat.cast_pos.mpr hdALo_pos) hW3) hdA_b.1
    obtain ⟨hfl, _⟩ := nat_div_le_div_add_one (P := aNLo - (betaPt p1 p2 q N j.1).2.2) hdAHi_pos
      (by decide : 0 < 100000000)
    obtain ⟨_, hcl⟩ := nat_div_le_div_add_one (P := aNHi - (betaPt p1 p2 q N j.1).2.1) hdALo_pos
      (by decide : 0 < 100000000)
    refine ⟨hfl.trans hdiv_lo, ?_, Nat.min_le_left _ _⟩
    dsimp only [s_hi]
    rw [Nat.cast_min, ← min_div_div_right (by norm_num),
      show ((100000000 : ℕ) : ℝ) / 100000000 = 1 by norm_num]
    exact le_min hU_le1 (hdiv_hi.trans hcl)
  have hS_conv : ConvexOn ℝ (Set.Icc τ₁ τ₂) (survivalFun (betaMeasure (3 / 10) 1)) :=
    betaMeasure_three_tenths_convexOn.subset
      (fun _ hz ↦ ⟨hτ₁_pos.le.trans hz.1, hz.2.trans hτ₂_le1⟩) (convex_Icc τ₁ τ₂)
  let dS : Fin N → ℝ := fun i ↦ (3 / 10 : ℝ) * (x i.succ) ^ (-7 / 10 : ℝ)
  have hdS_nn : ∀ i : Fin N, 0 ≤ dS i := fun i ↦ by positivity
  have hx_succ_pos : ∀ i : Fin N, 0 < x i.succ := fun i ↦
    lt_of_lt_of_le hτ₁_pos (hx0 ▸ hx_mono (Fin.zero_le i.succ))
  have hx_deriv : ∀ i : Fin N,
      HasDerivWithinAt (survivalFun (betaMeasure (3 / 10) 1)) (-dS i)
        (Set.Icc τ₁ τ₂) (x i.succ) := by
    intro i
    have hd : HasDerivAt (fun z : ℝ ↦ 1 - z ^ (3 / 10 : ℝ)) (-dS i) (x i.succ) := by
      have h1 := ((hasDerivAt_id (x i.succ)).rpow_const (p := (3 / 10 : ℝ))
        (Or.inl (hx_succ_pos i).ne')).const_sub 1
      refine h1.congr_deriv ?_
      dsimp only [dS]
      norm_num
    exact hd.hasDerivWithinAt.congr (fun z hz ↦ survivalFun_betaMeasure_one hc0
      (hτ₁_pos.le.trans hz.1) (hz.2.trans hτ₂_le1))
      (survivalFun_betaMeasure_one hc0 (hx_succ_pos i).le (hx_mem01 i.succ).2)
  have hS12_eq : survivalFun (betaMeasure (3 / 10) 1) τ₁ -
      survivalFun (betaMeasure (3 / 10) 1) τ₂ = τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ) := by
    rw [survivalFun_betaMeasure_one hc0 hτ₁_pos.le (hτ₁₂.le.trans hτ₂_le1),
      survivalFun_betaMeasure_one hc0 (hτ₁_pos.le.trans hτ₁₂.le) hτ₂_le1]
    ring
  let u1Fn : Fin N → ℕ := fun i ↦ p1 * N + (i.1 + 1) * (p2 - p1)
  have hu1_pos : ∀ i : Fin N, 0 < u1Fn i := fun i ↦ by dsimp [u1Fn]; positivity
  let du_lo : Fin N → ℕ := fun i ↦
    (3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.1 * 100000000) / (10 * u1Fn i * dAHi)
  let du_hi : Fin N → ℕ := fun i ↦
    (3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.2 * 100000000 + 10 * u1Fn i * dALo - 1) /
      (10 * u1Fn i * dALo)
  have hdu_b : ∀ i : Fin N, (du_lo i : ℝ) / 100000000 ≤
      (x i.succ - x i.castSucc) * dS i /
        (survivalFun (betaMeasure (3 / 10) 1) τ₁ - survivalFun (betaMeasure (3 / 10) 1) τ₂) ∧
      (x i.succ - x i.castSucc) * dS i /
        (survivalFun (betaMeasure (3 / 10) 1) τ₁ - survivalFun (betaMeasure (3 / 10) 1) τ₂) ≤
      (du_hi i : ℝ) / 100000000 := by
    intro i
    rw [hx_w i, hS12_eq]
    have hrpow_id : dS i = (3 / 10 : ℝ) * ((x i.succ) ^ (3 / 10 : ℝ) / x i.succ) := by
      dsimp only [dS]
      rw [← Real.rpow_sub_one (hx_succ_pos i).ne']
      norm_num
    have hx_u1 : x i.succ = (u1Fn i : ℝ) / hDen := by dsimp [x, u1Fn, hDen]
    have hprod_eq : (((p2 - p1 : ℕ) : ℝ) / hDen) * dS i =
        ((3 * (p2 - p1) : ℕ) : ℝ) * (x i.succ) ^ (3 / 10 : ℝ) / (10 * u1Fn i) := by
      rw [hrpow_id, hx_u1]
      push_cast
      have h1 : (0 : ℝ) < hDen := Nat.cast_pos.mpr hhDen
      have h2 : (0 : ℝ) < u1Fn i := Nat.cast_pos.mpr (hu1_pos i)
      field_simp [h1.ne', h2.ne']
    rw [hprod_eq]
    have ha1 := ha_spec i.succ
    have hdiv_lo : ((3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.1 : ℕ) : ℝ) /
          ((10 * u1Fn i * dAHi : ℕ) : ℝ) ≤
        (((3 * (p2 - p1) : ℕ) : ℝ) * (x i.succ) ^ (3 / 10 : ℝ) / (10 * u1Fn i)) /
          (τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ)) := by
      have h1 : ((3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.1 : ℕ) : ℝ) /
            ((10 * u1Fn i * dAHi : ℕ) : ℝ) =
          (((3 * (p2 - p1) : ℕ) : ℝ) * (((betaPt p1 p2 q N (i.1 + 1)).2.1 : ℝ) / W3) /
            (10 * u1Fn i)) / ((dAHi : ℝ) / W3) := by
        push_cast; field_simp [(Nat.cast_pos.mpr (hu1_pos i)).ne',
          (Nat.cast_pos.mpr hdAHi_pos).ne']
      rw [h1]
      exact div_le_div₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha1.1 (by positivity))
          (by positivity)) hdA_pos hdA_b.2
    have hdiv_hi : (((3 * (p2 - p1) : ℕ) : ℝ) * (x i.succ) ^ (3 / 10 : ℝ) / (10 * u1Fn i)) /
          (τ₂ ^ (3 / 10 : ℝ) - τ₁ ^ (3 / 10 : ℝ)) ≤
        ((3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.2 : ℕ) : ℝ) /
          ((10 * u1Fn i * dALo : ℕ) : ℝ) := by
      have h1 : ((3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.2 : ℕ) : ℝ) /
            ((10 * u1Fn i * dALo : ℕ) : ℝ) =
          (((3 * (p2 - p1) : ℕ) : ℝ) * (((betaPt p1 p2 q N (i.1 + 1)).2.2 : ℝ) / W3) /
            (10 * u1Fn i)) / ((dALo : ℝ) / W3) := by
        push_cast; field_simp [(Nat.cast_pos.mpr (hu1_pos i)).ne',
          (Nat.cast_pos.mpr hdALo_pos).ne']
      rw [h1]
      exact div_le_div₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha1.2 (by positivity))
          (by positivity)) (by positivity) hdA_b.1
    obtain ⟨hfl, _⟩ := nat_div_le_div_add_one
      (P := 3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.1)
      (Q := 10 * u1Fn i * dAHi) (mul_pos (mul_pos (by decide) (hu1_pos i)) hdAHi_pos)
      (by decide : 0 < 100000000)
    obtain ⟨_, hcl⟩ := nat_div_le_div_add_one
      (P := 3 * (p2 - p1) * (betaPt p1 p2 q N (i.1 + 1)).2.2)
      (Q := 10 * u1Fn i * dALo) (mul_pos (mul_pos (by decide) (hu1_pos i)) hdALo_pos)
      (by decide : 0 < 100000000)
    exact ⟨hfl.trans hdiv_lo, hdiv_hi.trans hcl⟩
  have hquad := crie_convex_deriv_nat_quadrature hdom hx0 hxN hx_mono hS_conv hdS_nn hx_deriv
    hx_w hs_b hdu_b
  have hbin_eq : ∀ i : Fin N,
      quadBinBounds (p2 - p1) (s_lo i.castSucc) (s_hi i.castSucc) (s_lo i.succ) (s_hi i.succ)
        (min 100000000 (s_lo i.succ + du_lo i)) (min 100000000 (s_hi i.succ + du_hi i))
        (s_lo i.succ) (s_hi i.succ) = betaBin p1 p2 q N i.1 := fun i ↦ by
    dsimp only [betaBin, s_lo, s_hi, du_lo, du_hi, u1Fn, Fin.val_castSucc, Fin.val_succ]
  have hsum_eq1 :
      ∑ i : Fin N, (quadBinBounds (p2 - p1) (s_lo i.castSucc) (s_hi i.castSucc)
        (s_lo i.succ) (s_hi i.succ) (min 100000000 (s_lo i.succ + du_lo i))
        (min 100000000 (s_hi i.succ + du_hi i)) (s_lo i.succ) (s_hi i.succ)).1 =
      (sumPairsAux (betaBin p1 p2 q N) N 0 0).1 := by
    have hs := congrArg Prod.fst (sumPairsAux_eq (betaBin p1 p2 q N) N 0 0)
    dsimp only at hs
    rw [zero_add] at hs
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Prod.fst (hbin_eq i)
  have hsum_eq2 :
      ∑ i : Fin N, (quadBinBounds (p2 - p1) (s_lo i.castSucc) (s_hi i.castSucc)
        (s_lo i.succ) (s_hi i.succ) (min 100000000 (s_lo i.succ + du_lo i))
        (min 100000000 (s_hi i.succ + du_hi i)) (s_lo i.succ) (s_hi i.succ)).2 =
      (sumPairsAux (betaBin p1 p2 q N) N 0 0).2 := by
    have hs := congrArg Prod.snd (sumPairsAux_eq (betaBin p1 p2 q N) N 0 0)
    dsimp only at hs
    rw [zero_add] at hs
    rw [hs]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Prod.snd (hbin_eq i)
  dsimp only at hquad
  rw [hsum_eq1, hsum_eq2] at hquad
  have htDenR : (0 : ℝ) < targetDen := Nat.cast_pos.mpr htDen
  refine ⟨?_, ?_⟩
  · have h1 : (loNum : ℝ) / targetDen ≤
        ((sumPairsAux (betaBin p1 p2 q N) N 0 0).1 : ℝ) / (2 * hDen * 100000000) := by
      rw [div_le_div_iff₀ htDenR (by positivity)]
      exact_mod_cast (show loNum * (2 * hDen * 100000000) ≤
          (sumPairsAux (betaBin p1 p2 q N) N 0 0).1 * targetDen by
        dsimp only [hDen]; rw [mul_comm _ targetDen]; exact hlo_chk)
    exact h1.trans hquad.1
  · have h2 : ((sumPairsAux (betaBin p1 p2 q N) N 0 0).2 : ℝ) / (2 * hDen * 100000000) ≤
        (hiNum : ℝ) / targetDen := by
      rw [div_le_div_iff₀ (by positivity) htDenR]
      exact_mod_cast (show (sumPairsAux (betaBin p1 p2 q N) N 0 0).2 * targetDen ≤
          hiNum * (2 * hDen * 100000000) by
        dsimp only [hDen]; rw [mul_comm _ targetDen]; exact hhi_chk)
    exact hquad.2.trans h2

end BetaCertifier

end Papers.arxiv_2603_16037
