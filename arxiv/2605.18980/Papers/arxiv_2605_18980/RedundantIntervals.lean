module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18980.Defs
public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma

import Papers.arxiv_2605_18980.Compactification
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Removing Redundant Intervals from Semialgebraic Sets (Section 4.4)

Formalization of Section 4.4 (`sec:remov-redund-strictl-9`, `main.tex:1184-1589`) of
`arXiv:2605.18980v1`:

1. **Order and one-sided sign preservation** (`sec:remov-redund-strictl-2`, `main.tex:1243-1284`):
   - `evenLiftExponent` ($\gamma_1, \gamma_2$ of `eqref{item:let-h-=}`),
   - `add_evenLift_preserves_order_and_sign` and `removeBetween_preserves_order_and_sign`.
2. **Elimination on redundant closed intervals** (`sec:remov-redund-strictl-7`,
   `main.tex:1368-1396`):
   - `algRemoveBetweenAlpha`, `algRemoveBetweenAlpha_spec`, and `removeBetween_alpha_exists`.
   - *Repair (`main.tex:1371-1372, 1380`)*: the paper wrote `(c_{j+1} - d_j)/2` and
     `(c_{k+1} - d_k)/2` instead of the true midpoints `m₁ := (d_j + c_{j+1}) / 2` and
     `m₂ := (d_k + c_{k+1}) / 2` inside `(d_j, c_{k+1})`.
3. **Elimination on the full open gap** (`sec:remov-redund-strictl-5`, `main.tex:1398-1474`):
   - `removeBetween_eps_exists` (uniformly for all `ε₁' ∈ (0, ε₁]`, `ε₂' ∈ (0, ε₂]`).
4. **Algorithm 4 (`algRemoveStrictPosBet`, `main.tex:1479-1514`)**:
   - *Repairs*: (a) the `while` loop runs while the gap intersection is nonempty (`≠ ∅`, not
     `= ∅`), and (b) `h` is recomputed at the halved `ε₁, ε₂`.
   - `algRemoveStrictPosBet` and `algRemoveStrictPosBet_spec`.
5. **Algorithm 5 (`algRemoveStrictPosLeft`, `main.tex:1523-1572`) and symmetric right variant
   (`algRemoveStrictPosRight`, `main.tex:1518-1520`)**:
   - *Repairs*: (a) loop index runs from `i = 0` to `j` (not `1` to `j`), (b) endpoint is
     `c_{j+1}` (not `c_{k+1}`), (c) loop condition is `≠ ∅` (not `= ∅`), and (d) `h` is
     recomputed at the halved `ε`.
   - `algRemoveStrictPosLeft`, `algRemoveStrictPosLeft_spec`, `algRemoveStrictPosRight`, and
     `algRemoveStrictPosRight_spec`.
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Order and One-Sided Sign Preservation -/

section OrderAndSignPreservation

/-- The smallest even integer strictly greater than `n`: `n + 1` if `n` is odd and `n + 2` if
`n` is even (`\eqref{item:let-h-=}`, `main.tex:1243-1255`). -/
def evenLiftExponent (n : ℕ) : ℕ :=
  if Odd n then n + 1 else n + 2

/-- Definitional formula for `evenLiftExponent`. -/
theorem evenLiftExponent_def (n : ℕ) :
    evenLiftExponent n = if Odd n then n + 1 else n + 2 := by rfl

/-- Evaluation formula for `evenLiftExponent`. -/
@[simp, grind =]
theorem evenLiftExponent_apply (n : ℕ) :
    evenLiftExponent n = if Odd n then n + 1 else n + 2 := by rfl

/-- `evenLiftExponent n = n + 1` when `n` is odd. -/
theorem evenLiftExponent_of_odd {n : ℕ} (hn : Odd n) : evenLiftExponent n = n + 1 := by
  simp [hn]

/-- `evenLiftExponent n = n + 2` when `n` is even. -/
theorem evenLiftExponent_of_even {n : ℕ} (hn : Even n) : evenLiftExponent n = n + 2 := by
  simp [Nat.not_odd_iff_even.mpr hn]

/-- `evenLiftExponent n` is always even. -/
theorem even_evenLiftExponent (n : ℕ) : Even (evenLiftExponent n) := by
  rw [evenLiftExponent_def]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
    simp only [hno, ↓reduceIte]
    exact ⟨k + 1, by omega⟩
  · have ho : Odd n := ⟨k, hk⟩
    simp only [ho, ↓reduceIte]
    exact ⟨k + 1, by omega⟩

/-- `n < evenLiftExponent n` for every `n : ℕ`. -/
theorem lt_evenLiftExponent (n : ℕ) : n < evenLiftExponent n := by
  rw [evenLiftExponent_def]
  split_ifs <;> omega

/-- `n + 1 ≤ evenLiftExponent n` for every `n : ℕ`. -/
theorem succ_le_evenLiftExponent (n : ℕ) : n + 1 ≤ evenLiftExponent n :=
  lt_evenLiftExponent n

/-- `0 < evenLiftExponent n` for every `n : ℕ`. -/
theorem evenLiftExponent_pos (n : ℕ) : 0 < evenLiftExponent n :=
  Nat.zero_lt_of_lt (lt_evenLiftExponent n)

/-- **Proposition `sec:remov-redund-strictl-2` (abstract form)** (`main.tex:1269-1284`):
adding a polynomial `p` divisible by `(X - C r) ^ evenLiftExponent (f.rootMultiplicity r)` to a
nonzero polynomial `f` preserves nonvanishing, root multiplicity, and both one-sided derivative
signs at `r`. -/
theorem add_evenLift_preserves_order_and_sign {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f p : K[X]} (hf : f ≠ 0) {r : K}
    (hp : (X - C r) ^ evenLiftExponent (f.rootMultiplicity r) ∣ p) :
    f + p ≠ 0 ∧
      (f + p).rootMultiplicity r = f.rootMultiplicity r ∧
      (f + p).derivSignLeft r = f.derivSignLeft r ∧
      (f + p).derivSignRight r = f.derivSignRight r := by
  have hdvd : (X - C r) ^ (f.rootMultiplicity r + 1) ∣ p :=
    (pow_dvd_pow (X - C r) (succ_le_evenLiftExponent (f.rootMultiplicity r))).trans hp
  have hR := derivSignRight_add_eq_left_of_dvd hf hdvd
  have hne : f + p ≠ 0 := by
    intro h0
    rw [h0, derivSignRight_zero] at hR
    exact hf ((derivSignRight_eq_zero_iff f r).mp hR.symm)
  exact ⟨hne, rootMultiplicity_add_eq_left_of_dvd hf hdvd,
    derivSignLeft_add_eq_left_of_dvd hf hdvd, hR⟩

/-- **Proposition `sec:remov-redund-strictl-2`** (`main.tex:1269-1284`): adding
`p := C α * ((X - C d) ^ γ₁ * (X - C c') ^ γ₂) * ((X - C (d + ε₁)) * (X - C (c' - ε₂)))`
to `f ≠ 0` preserves nonvanishing, root multiplicity, and both one-sided derivative signs at `d`
and `c'`. -/
theorem removeBetween_preserves_order_and_sign {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hf : f ≠ 0) (α d c' ε₁ ε₂ : K) :
    let p : K[X] :=
      C α * ((X - C d) ^ evenLiftExponent (f.rootMultiplicity d) *
        (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
        ((X - C (d + ε₁)) * (X - C (c' - ε₂)))
    f + p ≠ 0 ∧
      (f + p).rootMultiplicity d = f.rootMultiplicity d ∧
      (f + p).derivSignLeft d = f.derivSignLeft d ∧
      (f + p).derivSignRight d = f.derivSignRight d ∧
      (f + p).rootMultiplicity c' = f.rootMultiplicity c' ∧
      (f + p).derivSignLeft c' = f.derivSignLeft c' ∧
      (f + p).derivSignRight c' = f.derivSignRight c' := by
  dsimp only
  have hdvd_d : (X - C d) ^ evenLiftExponent (f.rootMultiplicity d) ∣
      C α * ((X - C d) ^ evenLiftExponent (f.rootMultiplicity d) *
        (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
        ((X - C (d + ε₁)) * (X - C (c' - ε₂))) :=
    ⟨C α * (X - C c') ^ evenLiftExponent (f.rootMultiplicity c') *
      ((X - C (d + ε₁)) * (X - C (c' - ε₂))), by ring⟩
  have hdvd_c' : (X - C c') ^ evenLiftExponent (f.rootMultiplicity c') ∣
      C α * ((X - C d) ^ evenLiftExponent (f.rootMultiplicity d) *
        (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
        ((X - C (d + ε₁)) * (X - C (c' - ε₂))) :=
    ⟨C α * (X - C d) ^ evenLiftExponent (f.rootMultiplicity d) *
      ((X - C (d + ε₁)) * (X - C (c' - ε₂))), by ring⟩
  obtain ⟨hne, hmd, hLd, hRd⟩ := add_evenLift_preserves_order_and_sign hf hdvd_d
  obtain ⟨_, hmc, hLc, hRc⟩ := add_evenLift_preserves_order_and_sign hf hdvd_c'
  exact ⟨hne, hmd, hLd, hRd, hmc, hLc, hRc⟩

end OrderAndSignPreservation

/-! ### Private Algebraic and Order Helpers -/

section PrivateHelpers

private lemma even_pow_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : Even n) (x : K) : 0 ≤ x ^ n := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, pow_mul]
  exact pow_nonneg (sq_nonneg x) k

private lemma even_pow_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : Even n) {x : K} (hx : x ≠ 0) : 0 < x ^ n := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hx) k

private lemma isSumSq_C_mul_even_pow {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {α : K} (hα : 0 ≤ α) {n : ℕ} (hn : Even n)
    (r : K) : IsSumSq (C α * (X - C r) ^ n) := by
  obtain ⟨s, hs⟩ := IsRealClosed.le_iff_isSquare_sub.mp (by simpa using hα)
  rw [sub_zero] at hs
  obtain ⟨k, rfl⟩ := hn
  have h1 : IsSumSq (C α) := by
    rw [hs, map_mul]
    exact (IsSquare.mul_self (C s)).isSumSq
  have h2 : IsSumSq ((X - C r) ^ (k + k)) := by
    rw [← two_mul, mul_comm 2 k, pow_mul]
    exact (IsSquare.sq ((X - C r) ^ k)).isSumSq
  exact h1.mul h2

private lemma orderedIntervalFamily_mem_Icc_bounds {K : Type*} [LinearOrder K] {m : ℕ}
    {c d : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily c d) {x : K}
    (hx : x ∈ unionIcc c d) : c 0 ≤ x ∧ x ≤ d (Fin.last m) := by
  have ho' := isOrderedIntervalFamily_iff.mp ho
  obtain ⟨i, hci, hdi⟩ := mem_unionIcc_iff.mp hx
  have hc0 : c 0 ≤ c i := by
    rcases eq_or_ne (0 : Fin (m + 1)) i with rfl | hne
    · rfl
    · exact (ho.a_lt_a (Fin.pos_iff_ne_zero.mpr hne.symm)).le
  have hdm : d i ≤ d (Fin.last m) := by
    rcases eq_or_ne i (Fin.last m) with rfl | hne
    · rfl
    · exact ((ho'.2 i (Fin.last m) (lt_of_le_of_ne (Fin.le_last i) hne)).trans_le
        (ho'.1 _)).le
  exact ⟨hc0.trans hci, hdi.trans hdm⟩

private lemma exists_eval_le_half_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g : K[X]) {a : K} (ha : g.eval a < 0) :
    ∃ u : K, a < u ∧ ∀ x ∈ Set.Icc a u, g.eval x ≤ g.eval a / 2 := by
  let p : K[X] := g - C (g.eval a / 2)
  have hpa : p.eval a < 0 := by simp only [p, eval_sub, eval_C]; linarith
  have hR : p.derivSignRight a = -1 := by
    rw [derivSignRight_eq_sign_eval p hpa.ne, sign_neg hpa]
  obtain ⟨_, u, _, hau, _, hpR⟩ := p.exists_derivSignLeft_derivSignRight a
  refine ⟨(a + u) / 2, by linarith, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | hax
  · linarith
  · have hxu : x < u := by linarith [hx.2]
    have hneg : p.eval x < 0 := sign_eq_neg_one_iff.mp ((hpR x ⟨hax, hxu⟩).trans hR)
    simp only [p, eval_sub, eval_C, sub_neg] at hneg
    exact hneg.le

private lemma exists_eval_le_half_left {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g : K[X]) {b : K} (hb : g.eval b < 0) :
    ∃ l : K, l < b ∧ ∀ x ∈ Set.Icc l b, g.eval x ≤ g.eval b / 2 := by
  let p : K[X] := g - C (g.eval b / 2)
  have hpb : p.eval b < 0 := by simp only [p, eval_sub, eval_C]; linarith
  have hL : p.derivSignLeft b = -1 := by
    rw [derivSignLeft_eq_sign_eval p hpb.ne, sign_neg hpb]
  obtain ⟨l, _, hlb, _, hpL, _⟩ := p.exists_derivSignLeft_derivSignRight b
  refine ⟨(l + b) / 2, by linarith, fun x hx ↦ ?_⟩
  rcases hx.2.eq_or_lt with rfl | hxb
  · linarith
  · have hlx : l < x := by linarith [hx.1]
    have hneg : p.eval x < 0 := sign_eq_neg_one_iff.mp ((hpL x ⟨hlx, hxb⟩).trans hL)
    simp only [p, eval_sub, eval_C, sub_neg] at hneg
    exact hneg.le

private lemma compNeg_ne_zero_iff {K : Type*} [CommRing K] {p : K[X]} :
    compNeg p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; apply h; simp [hp, compNeg_def]
  · intro hp h0; apply hp
    have := congrArg compNeg h0
    simpa [compNeg_def] using this

private lemma rootMultiplicity_compNeg {K : Type*} [Field K] (p : K[X]) (b : K) :
    (compNeg p).rootMultiplicity (-b) = p.rootMultiplicity b := by
  by_cases hp : p = 0
  · simp [hp, compNeg_def]
  have hcp : compNeg p ≠ 0 := compNeg_ne_zero_iff.mpr hp
  have hdvd_iff : ∀ k : ℕ, (X - C (-b)) ^ k ∣ compNeg p ↔ (X - C b) ^ k ∣ p := by
    intro k
    have hpow : compNeg ((X - C (-b)) ^ k) = (C (-1 : K)) ^ k * (X - C b) ^ k := by
      rw [← compNegRingHom_apply, map_pow, compNegRingHom_apply, compNeg_def, sub_comp,
        X_comp, C_comp, C_neg]
      rw [show (-X - -C b : K[X]) = C (-1 : K) * (X - C b) by rw [map_neg, map_one]; ring,
        mul_pow]
    have hpow2 : compNeg ((X - C b) ^ k) = (C (-1 : K)) ^ k * (X - C (-b)) ^ k := by
      rw [← compNegRingHom_apply, map_pow, compNegRingHom_apply, compNeg_def, sub_comp,
        X_comp, C_comp]
      rw [show (-X - C b : K[X]) = C (-1 : K) * (X - C (-b)) by
        rw [map_neg, map_one, C_neg]; ring, mul_pow]
    have hunit : IsUnit ((C (-1 : K)) ^ k) := (isUnit_C.mpr (by norm_num)).pow k
    constructor
    · rintro ⟨q, hq⟩
      have hq' := congrArg compNegRingHom hq
      rw [map_mul, compNegRingHom_apply, compNegRingHom_apply, compNegRingHom_apply,
        compNeg_compNeg, hpow] at hq'
      exact hunit.mul_left_dvd.mp ⟨compNeg q, hq'⟩
    · rintro ⟨q, hq⟩
      have hq' := congrArg compNegRingHom hq
      rw [map_mul, compNegRingHom_apply, compNegRingHom_apply, compNegRingHom_apply,
        hpow2] at hq'
      exact hunit.mul_left_dvd.mp ⟨compNeg q, hq'⟩
  refine le_antisymm ?_ ?_
  · rw [le_rootMultiplicity_iff hp, ← hdvd_iff]
    exact pow_rootMultiplicity_dvd _ _
  · rw [le_rootMultiplicity_iff hcp, hdvd_iff]
    exact pow_rootMultiplicity_dvd _ _

private lemma derivSignLeft_compNeg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K[X]) (b : K) : (compNeg p).derivSignLeft (-b) = p.derivSignRight b := by
  by_cases hp : p = 0
  · simp [hp, compNeg_def]
  obtain ⟨_, u, _, hbu, _, hpR⟩ := p.exists_derivSignLeft_derivSignRight b
  obtain ⟨l', _, hl'b, _, hcpL, _⟩ := (compNeg p).exists_derivSignLeft_derivSignRight (-b)
  obtain ⟨y, hyl, hyr⟩ := exists_between (max_lt hl'b (neg_lt_neg hbu))
  have hy1 : y ∈ Set.Ioo l' (-b) := ⟨(le_max_left _ _).trans_lt hyl, hyr⟩
  have hy2 : -y ∈ Set.Ioo b u :=
    ⟨by linarith, by linarith [(le_max_right l' (-u)).trans_lt hyl]⟩
  have hs1 := hcpL y hy1
  have hs2 := hpR (-y) hy2
  rw [eval_compNeg] at hs1
  exact hs1.symm.trans hs2

private lemma derivSignRight_compNeg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : K[X]) (b : K) :
    (compNeg p).derivSignRight (-b) = p.derivSignLeft b := by
  have h := derivSignLeft_compNeg (compNeg p) (-b)
  simpa [compNeg_compNeg, neg_neg] using h.symm

end PrivateHelpers

/-! ### Elimination on Redundant Closed Intervals -/

section RemoveBetweenAlpha

private lemma eval_q_mul_h_mid_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : K[X]) {d_j c' : K} {m : ℕ} {c d : Fin (m + 1) → K} (hdc : d_j < c 0)
    (ho : IsOrderedIntervalFamily c d) (hdc' : d (Fin.last m) < c') {x : K}
    (hx : x ∈ unionIcc c d) :
    (((X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
        (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
      ((X - C ((d_j + c 0) / 2)) * (X - C ((d (Fin.last m) + c') / 2)))).eval x < 0 := by
  obtain ⟨hc0x, hxdm⟩ := orderedIntervalFamily_mem_Icc_bounds ho hx
  have hm₁_lt : (d_j + c 0) / 2 < x := by linarith
  have hlt_m₂ : x < (d (Fin.last m) + c') / 2 := by linarith
  have hdj_lt : d_j < x := hdc.trans_le hc0x
  have hlt_c' : x < c' := hxdm.trans_lt hdc'
  have hq1 : 0 < (x - d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) :=
    even_pow_pos (even_evenLiftExponent _) (sub_ne_zero.mpr hdj_lt.ne')
  have hq2 : 0 < (x - c') ^ evenLiftExponent (f.rootMultiplicity c') :=
    even_pow_pos (even_evenLiftExponent _) (sub_ne_zero.mpr hlt_c'.ne)
  have hh : (x - (d_j + c 0) / 2) * (x - (d (Fin.last m) + c') / 2) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hm₁_lt) (sub_neg.mpr hlt_m₂)
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  exact mul_neg_of_pos_of_neg (mul_pos hq1 hq2) hh

/-- Explicit multiplier `α` for **Proposition `sec:remov-redund-strictl-7`**
(`main.tex:1368-1396, 1496-1506`), using the repaired midpoints `m₁ := (d_j + c 0) / 2` and
`m₂ := (d (Fin.last m) + c') / 2` inside `(d_j, c')`. -/
noncomputable def algRemoveBetweenAlpha {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) (d_j c' : K) {m : ℕ}
    (c d : Fin (m + 1) → K) : K := by
  classical
  exact if hcond : d_j < c 0 ∧ IsOrderedIntervalFamily c d ∧ d (Fin.last m) < c' then
    let m₁ := (d_j + c 0) / 2
    let m₂ := (d (Fin.last m) + c') / 2
    let q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
      (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
    let h := (X - C m₁) * (X - C m₂)
    let ho := (isOrderedIntervalFamily_iff.mp hcond.2.1).1
    let αFun : Fin (m + 1) → K := fun i ↦
      let xf := (f.exists_isMaxOn_Icc (ho i)).choose
      let xp := ((q * h).exists_isMaxOn_Icc (ho i)).choose
      max 0 (-(f.eval xf) / ((q * h).eval xp))
    1 + max 1 (Finset.univ.sup' Finset.univ_nonempty αFun)
  else 1

/-- Correctness of `algRemoveBetweenAlpha` (**Proposition `sec:remov-redund-strictl-7`**,
repaired midpoints). -/
theorem algRemoveBetweenAlpha_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) {d_j c' : K} {m : ℕ}
    {c d : Fin (m + 1) → K} (hdc : d_j < c 0) (hord : IsOrderedIntervalFamily c d)
    (hdc' : d (Fin.last m) < c') :
    let m₁ := (d_j + c 0) / 2
    let m₂ := (d (Fin.last m) + c') / 2
    let q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
      (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
    let h := (X - C m₁) * (X - C m₂)
    let α := algRemoveBetweenAlpha f d_j c' c d
    0 < α ∧
      (∀ x ∈ unionIcc c d, (q * h).eval x < 0) ∧
      (∀ x ∈ unionIcc c d, (f + C α * (q * h)).eval x < 0) := by
  classical
  have hcond : d_j < c 0 ∧ IsOrderedIntervalFamily c d ∧ d (Fin.last m) < c' :=
    ⟨hdc, hord, hdc'⟩
  dsimp only
  set m₁ := (d_j + c 0) / 2
  set m₂ := (d (Fin.last m) + c') / 2
  set q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
    (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
  set h := (X - C m₁) * (X - C m₂)
  have hqh_neg : ∀ x ∈ unionIcc c d, (q * h).eval x < 0 := fun x hx ↦
    eval_q_mul_h_mid_neg f hdc hord hdc' hx
  have hα_eq : algRemoveBetweenAlpha f d_j c' c d =
      1 + max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦
        let ho := (isOrderedIntervalFamily_iff.mp hcond.2.1).1
        let xf := (f.exists_isMaxOn_Icc (ho i)).choose
        let xp := ((q * h).exists_isMaxOn_Icc (ho i)).choose
        max 0 (-(f.eval xf) / ((q * h).eval xp))) := by
    dsimp only [algRemoveBetweenAlpha]
    split_ifs with h'
    · rfl
    · exact False.elim (h' hcond)
  have hα_pos : 0 < algRemoveBetweenAlpha f d_j c' c d := by
    rw [hα_eq]; exact add_pos_of_pos_of_nonneg one_pos (le_trans zero_le_one (le_max_left _ _))
  refine ⟨hα_pos, hqh_neg, fun x hx ↦ ?_⟩
  obtain ⟨i, hci, hdi⟩ := mem_unionIcc_iff.mp hx
  have ho_i := (isOrderedIntervalFamily_iff.mp hcond.2.1).1 i
  set xf := (f.exists_isMaxOn_Icc ho_i).choose
  set xp := ((q * h).exists_isMaxOn_Icc ho_i).choose
  have hxf := (f.exists_isMaxOn_Icc ho_i).choose_spec
  have hxp := ((q * h).exists_isMaxOn_Icc ho_i).choose_spec
  have hfx_le : f.eval x ≤ f.eval xf := hxf.2 ⟨hci, hdi⟩
  have hpx_le : (q * h).eval x ≤ (q * h).eval xp := hxp.2 ⟨hci, hdi⟩
  have hxp_mem : xp ∈ unionIcc c d := mem_unionIcc_iff.mpr ⟨i, hxp.1⟩
  have hxp_neg : (q * h).eval xp < 0 := hqh_neg xp hxp_mem
  have hratio_lt : -(f.eval xf) / (q * h).eval xp < algRemoveBetweenAlpha f d_j c' c d := by
    have hle_sup : -(f.eval xf) / (q * h).eval xp ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) ↦
          let ho := (isOrderedIntervalFamily_iff.mp hcond.2.1).1
          let xf' := (f.exists_isMaxOn_Icc (ho j)).choose
          let xp' := ((q * h).exists_isMaxOn_Icc (ho j)).choose
          max 0 (-(f.eval xf') / ((q * h).eval xp'))) :=
      (le_max_right 0 _).trans (Finset.le_sup' (f := fun j : Fin (m + 1) ↦
        let ho := (isOrderedIntervalFamily_iff.mp hcond.2.1).1
        let xf' := (f.exists_isMaxOn_Icc (ho j)).choose
        let xp' := ((q * h).exists_isMaxOn_Icc (ho j)).choose
        max 0 (-(f.eval xf') / ((q * h).eval xp'))) (Finset.mem_univ i))
    rw [hα_eq]
    exact lt_of_le_of_lt (hle_sup.trans (le_max_right _ _)) (lt_one_add _)
  have hmul_lt : algRemoveBetweenAlpha f d_j c' c d * (q * h).eval xp < -(f.eval xf) :=
    (div_lt_iff_of_neg hxp_neg).mp hratio_lt
  have hmul_le : algRemoveBetweenAlpha f d_j c' c d * (q * h).eval x ≤
      algRemoveBetweenAlpha f d_j c' c d * (q * h).eval xp :=
    mul_le_mul_of_nonneg_left hpx_le hα_pos.le
  rw [eval_add, eval_mul, eval_C]
  linarith

/-- Existential form of **Proposition `sec:remov-redund-strictl-7`** (`main.tex:1368-1396`,
repaired midpoints). -/
theorem removeBetween_alpha_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) {d_j c' : K} {m : ℕ}
    {c d : Fin (m + 1) → K} (hdc : d_j < c 0) (hord : IsOrderedIntervalFamily c d)
    (hdc' : d (Fin.last m) < c') :
    let m₁ := (d_j + c 0) / 2
    let m₂ := (d (Fin.last m) + c') / 2
    let q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
      (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
    let h := (X - C m₁) * (X - C m₂)
    ∃ α : K, 0 < α ∧
      (∀ x ∈ unionIcc c d, (q * h).eval x < 0) ∧
      (∀ x ∈ unionIcc c d, (f + C α * (q * h)).eval x < 0) :=
  ⟨algRemoveBetweenAlpha f d_j c' c d, algRemoveBetweenAlpha_spec f hdc hord hdc'⟩

end RemoveBetweenAlpha

/-! ### Elimination on the Full Open Gap -/

section RemoveBetweenEps

private lemma removeBetween_eps_left_region {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hf0 : f ≠ 0) {α d_j c' : K} (hα : 0 < α)
    {m : ℕ} {c d : Fin (m + 1) → K} (hdc : d_j < c 0) (ho : IsOrderedIntervalFamily c d)
    (hdc' : d (Fin.last m) < c')
    (hneg_out : ∀ x ∈ Set.Ioo d_j c', x ∉ unionIcc c d → f.eval x < 0) :
    ∃ ε₁ ∈ Set.Ioo 0 ((c 0 - d_j) / 2),
      ∀ ε₁' ∈ Set.Ioc 0 ε₁, ∀ ε₂' ∈ Set.Ioo 0 ((c' - d (Fin.last m)) / 2),
        ∀ x ∈ Set.Ioo d_j (d_j + ε₁'),
          (f + C α * ((X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
            (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
            ((X - C (d_j + ε₁')) * (X - C (c' - ε₂')))).eval x < 0 := by
  let r₁ := f.rootMultiplicity d_j
  let γ₁ := evenLiftExponent r₁
  let γ₂ := evenLiftExponent (f.rootMultiplicity c')
  let f₁ := f /ₘ (X - C d_j) ^ r₁
  have hfac : (X - C d_j) ^ r₁ * f₁ = f := by
    have hdiv := modByMonic_add_div f ((X - C d_j) ^ r₁)
    rwa [(modByMonic_eq_zero_iff_dvd ((monic_X_sub_C d_j).pow r₁)).mpr
      (pow_rootMultiplicity_dvd f d_j), zero_add] at hdiv
  have hf₁_ne : f₁.eval d_j ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero d_j hf0
  have hc0dm : c 0 ≤ d (Fin.last m) :=
    (orderedIntervalFamily_mem_Icc_bounds ho
      (mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩)).2
  have hf₁_neg : f₁.eval d_j < 0 := by
    rcases hf₁_ne.lt_or_gt with hlt | hpos
    · exact hlt
    · exfalso
      obtain ⟨u, hdu, hu⟩ := exists_eval_le_half_right (-f₁) (a := d_j)
        (by simp only [eval_neg, Left.neg_neg_iff]; exact hpos)
      obtain ⟨x, hdx, hxmin⟩ := exists_between (lt_min hdu hdc)
      have hxc0 : x < c 0 := hxmin.trans_le (min_le_right _ _)
      have hx_out : x ∉ unionIcc c d := fun hx ↦
        hxc0.not_ge (orderedIntervalFamily_mem_Icc_bounds ho hx).1
      have hfx_neg := hneg_out x ⟨hdx, hxc0.trans (hc0dm.trans_lt hdc')⟩ hx_out
      have hf₁x_pos : 0 < f₁.eval x := by
        have hle := hu x ⟨hdx.le, (hxmin.trans_le (min_le_left _ _)).le⟩
        simp only [eval_neg] at hle; linarith
      have hfeq : f.eval x = (x - d_j) ^ r₁ * f₁.eval x := by
        rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      linarith [mul_pos (pow_pos (sub_pos.mpr hdx) r₁) hf₁x_pos]
  obtain ⟨u₁, hdu₁, hu₁⟩ := exists_eval_le_half_right f₁ (a := d_j) hf₁_neg
  let B₁ : K := -(f₁.eval d_j / 2)
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; linarith
  have hdj_c' : d_j < c' := hdc.trans (hc0dm.trans_lt hdc')
  let M₁ : K := α * (c' - d_j) ^ (γ₂ + 2)
  have hM₁_pos : 0 < M₁ := mul_pos hα (pow_pos (sub_pos.mpr hdj_c') _)
  let ε₁₀ : K := (c 0 - d_j) / 2
  have hε₁₀_pos : 0 < ε₁₀ := by dsimp [ε₁₀]; linarith
  let ε₁ : K := min (min (ε₁₀ / 2) (1 / 2)) (min ((u₁ - d_j) / 2) (B₁ / (2 * M₁)))
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (half_pos hε₁₀_pos) (by norm_num))
    (lt_min (half_pos (sub_pos.mpr hdu₁)) (div_pos hB₁_pos (mul_pos two_pos hM₁_pos)))
  have hε₁_lt : ε₁ < ε₁₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁₀_pos))
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, fun ε₁' hε₁' ε₂' hε₂' x hx ↦ ?_⟩
  have hε₁_one : ε₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_u₁ : ε₁ ≤ (u₁ - d_j) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_B₁ : ε₁ ≤ B₁ / (2 * M₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hx_dj : 0 < x - d_j := sub_pos.mpr hx.1
  have hx_lt_ε₁ : x - d_j < ε₁ := (sub_lt_iff_lt_add'.mpr hx.2).trans_le hε₁'.2
  have hgap_pow : 1 ≤ γ₁ - r₁ := by
    have h := succ_le_evenLiftExponent r₁; dsimp [γ₁]; omega
  have hpow_le : (x - d_j) ^ (γ₁ - r₁) ≤ ε₁ :=
    (pow_le_of_le_one hx_dj.le (by linarith) (Nat.ne_zero_of_lt hgap_pow)).trans hx_lt_ε₁.le
  have hx_lt_c'ε₂' : x < c' - ε₂' := by
    dsimp [ε₁₀] at hε₁_lt
    linarith [hx.2, hε₁'.2, hε₁_lt, hc0dm, hdc', hε₂'.2]
  have hx_lt_c' : x < c' := by linarith [hε₂'.1]
  have hpow_c' : (x - c') ^ γ₂ ≤ (c' - d_j) ^ γ₂ := by
    rw [show x - c' = -(c' - x) by ring, (even_evenLiftExponent _).neg_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx_lt_c'.le) (by linarith [hx.1]) γ₂
  have hlin1_nn : 0 ≤ (d_j + ε₁') - x := by linarith [hx.2]
  have hlin1_le : (d_j + ε₁') - x ≤ c' - d_j := by
    dsimp [ε₁₀] at hε₁_lt; linarith [hx.1, hε₁'.2, hε₁_lt, hc0dm, hdc']
  have hlin2_nn : 0 ≤ (c' - ε₂') - x := by linarith
  have hlin2_le : (c' - ε₂') - x ≤ c' - d_j := by linarith [hx.1, hε₂'.1]
  have hlin_le : (x - (d_j + ε₁')) * (x - (c' - ε₂')) ≤ (c' - d_j) ^ 2 := by
    rw [show (x - (d_j + ε₁')) * (x - (c' - ε₂')) =
        ((d_j + ε₁') - x) * ((c' - ε₂') - x) by ring, pow_two]
    exact mul_le_mul hlin1_le hlin2_le hlin2_nn (sub_nonneg.mpr hdj_c'.le)
  have hrem_le : α * (x - d_j) ^ (γ₁ - r₁) * (x - c') ^ γ₂ *
      ((x - (d_j + ε₁')) * (x - (c' - ε₂'))) ≤ ε₁ * M₁ := by
    have h1 := mul_le_mul hpow_le hpow_c' (even_pow_nonneg (even_evenLiftExponent _) _) hε₁_pos.le
    have h2 := mul_le_mul h1 hlin_le (mul_nonneg hlin1_nn hlin2_nn |> fun h ↦ by linarith)
      (mul_nonneg hε₁_pos.le (pow_nonneg (sub_nonneg.mpr hdj_c'.le) _))
    calc α * (x - d_j) ^ (γ₁ - r₁) * (x - c') ^ γ₂ *
          ((x - (d_j + ε₁')) * (x - (c' - ε₂')))
        = α * ((x - d_j) ^ (γ₁ - r₁) * (x - c') ^ γ₂ *
          ((x - (d_j + ε₁')) * (x - (c' - ε₂')))) := by ring
      _ ≤ α * (ε₁ * (c' - d_j) ^ γ₂ * (c' - d_j) ^ 2) := mul_le_mul_of_nonneg_left h2 hα.le
      _ = ε₁ * M₁ := by dsimp [M₁]; rw [pow_add]; ring
  have hrem_lt : α * (x - d_j) ^ (γ₁ - r₁) * (x - c') ^ γ₂ *
      ((x - (d_j + ε₁')) * (x - (c' - ε₂'))) < B₁ := by
    have hmul := (le_div_iff₀ (mul_pos two_pos hM₁_pos)).mp hε₁_B₁
    exact hrem_le.trans_lt (by linarith)
  have hf₁x_le : f₁.eval x ≤ -B₁ :=
    (hu₁ x ⟨hx.1.le, by linarith [hx_lt_ε₁]⟩).trans_eq (by dsimp [B₁]; ring)
  have hγ₁_eq : r₁ + (γ₁ - r₁) = γ₁ := Nat.add_sub_of_le (lt_evenLiftExponent r₁).le
  have hfac_eval : (f + C α * ((X - C d_j) ^ γ₁ * (X - C c') ^ γ₂) *
      ((X - C (d_j + ε₁')) * (X - C (c' - ε₂')))).eval x =
      (x - d_j) ^ r₁ * (f₁.eval x + α * (x - d_j) ^ (γ₁ - r₁) * (x - c') ^ γ₂ *
        ((x - (d_j + ε₁')) * (x - (c' - ε₂')))) := by
    have hpow_split : (x - d_j) ^ γ₁ = (x - d_j) ^ r₁ * (x - d_j) ^ (γ₁ - r₁) := by
      rw [← pow_add, hγ₁_eq]
    have hfev : f.eval x = (x - d_j) ^ r₁ * f₁.eval x := by
      rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [hfev, hpow_split]; ring
  rw [hfac_eval]
  exact mul_neg_of_pos_of_neg (pow_pos hx_dj r₁) (by linarith)

private lemma removeBetween_eps_right_region {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hf0 : f ≠ 0) {α d_j c' : K} (hα : 0 < α)
    {m : ℕ} {c d : Fin (m + 1) → K} (hdc : d_j < c 0) (ho : IsOrderedIntervalFamily c d)
    (hdc' : d (Fin.last m) < c')
    (hneg_out : ∀ x ∈ Set.Ioo d_j c', x ∉ unionIcc c d → f.eval x < 0) :
    ∃ ε₂ ∈ Set.Ioo 0 ((c' - d (Fin.last m)) / 2),
      ∀ ε₁' ∈ Set.Ioo 0 ((c 0 - d_j) / 2), ∀ ε₂' ∈ Set.Ioc 0 ε₂,
        ∀ x ∈ Set.Ioo (c' - ε₂') c',
          (f + C α * ((X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
            (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
            ((X - C (d_j + ε₁')) * (X - C (c' - ε₂')))).eval x < 0 := by
  let r₂ := f.rootMultiplicity c'
  let γ₁ := evenLiftExponent (f.rootMultiplicity d_j)
  let γ₂ := evenLiftExponent r₂
  let f₂ := f /ₘ (X - C c') ^ r₂
  have hfac : (X - C c') ^ r₂ * f₂ = f := by
    have hdiv := modByMonic_add_div f ((X - C c') ^ r₂)
    rwa [(modByMonic_eq_zero_iff_dvd ((monic_X_sub_C c').pow r₂)).mpr
      (pow_rootMultiplicity_dvd f c'), zero_add] at hdiv
  have hf₂_ne : f₂.eval c' ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero c' hf0
  have hc0dm : c 0 ≤ d (Fin.last m) :=
    (orderedIntervalFamily_mem_Icc_bounds ho
      (mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩)).2
  let s₂ : K := (-1 : K) ^ r₂
  have hs₂_ne : s₂ ≠ 0 := pow_ne_zero r₂ (by norm_num)
  have hsf₂_neg : s₂ * f₂.eval c' < 0 := by
    rcases (mul_ne_zero hs₂_ne hf₂_ne).lt_or_gt with hlt | hpos
    · exact hlt
    · exfalso
      obtain ⟨l, hlc', hl⟩ := exists_eval_le_half_left (-(C s₂ * f₂)) (b := c')
        (by simp only [eval_neg, eval_mul, eval_C, Left.neg_neg_iff]; exact hpos)
      obtain ⟨x, hxmin, hxc'⟩ := exists_between (max_lt hlc' hdc')
      have hdm_x : d (Fin.last m) < x := (le_max_right _ _).trans_lt hxmin
      have hx_out : x ∉ unionIcc c d := fun hx ↦
        hdm_x.not_ge (orderedIntervalFamily_mem_Icc_bounds ho hx).2
      have hfx_neg := hneg_out x ⟨hdc.trans (hc0dm.trans_lt hdm_x), hxc'⟩ hx_out
      have hsf₂x_pos : 0 < s₂ * f₂.eval x := by
        have hle := hl x ⟨((le_max_left _ _).trans_lt hxmin).le, hxc'.le⟩
        simp only [eval_neg, eval_mul, eval_C] at hle; linarith
      have hfeq : f.eval x = (c' - x) ^ r₂ * (s₂ * f₂.eval x) := by
        rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
          show x - c' = -(c' - x) by ring, neg_pow]
        dsimp [s₂]; ring
      linarith [mul_pos (pow_pos (sub_pos.mpr hxc') r₂) hsf₂x_pos]
  obtain ⟨l₂, hl₂c', hl₂⟩ := exists_eval_le_half_left (C s₂ * f₂) (b := c') (by simp [hsf₂_neg])
  let B₂ : K := -(s₂ * f₂.eval c' / 2)
  have hB₂_pos : 0 < B₂ := by dsimp [B₂]; linarith
  have hdj_c' : d_j < c' := hdc.trans (hc0dm.trans_lt hdc')
  let M₂ : K := α * (c' - d_j) ^ (γ₁ + 2)
  have hM₂_pos : 0 < M₂ := mul_pos hα (pow_pos (sub_pos.mpr hdj_c') _)
  let ε₂₀ : K := (c' - d (Fin.last m)) / 2
  have hε₂₀_pos : 0 < ε₂₀ := by dsimp [ε₂₀]; linarith
  let ε₂ : K := min (min (ε₂₀ / 2) (1 / 2)) (min ((c' - l₂) / 2) (B₂ / (2 * M₂)))
  have hε₂_pos : 0 < ε₂ := lt_min (lt_min (half_pos hε₂₀_pos) (by norm_num))
    (lt_min (half_pos (sub_pos.mpr hl₂c')) (div_pos hB₂_pos (mul_pos two_pos hM₂_pos)))
  have hε₂_lt : ε₂ < ε₂₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₂₀_pos))
  refine ⟨ε₂, ⟨hε₂_pos, hε₂_lt⟩, fun ε₁' hε₁' ε₂' hε₂' x hx ↦ ?_⟩
  have hε₂_one : ε₂ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂_l₂ : ε₂ ≤ (c' - l₂) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂_B₂ : ε₂ ≤ B₂ / (2 * M₂) := (min_le_right _ _).trans (min_le_right _ _)
  have hc'_x : 0 < c' - x := sub_pos.mpr hx.2
  have hc'_x_lt_ε₂ : c' - x < ε₂ := (by linarith [hx.1] : c' - x < ε₂').trans_le hε₂'.2
  have hgap_pow : 1 ≤ γ₂ - r₂ := by
    have h := succ_le_evenLiftExponent r₂; dsimp [γ₂]; omega
  have hpow_le : (c' - x) ^ (γ₂ - r₂) ≤ ε₂ :=
    (pow_le_of_le_one hc'_x.le (by linarith) (Nat.ne_zero_of_lt hgap_pow)).trans hc'_x_lt_ε₂.le
  have hdj_ε₁'_lt_x : d_j + ε₁' < x := by
    dsimp [ε₂₀] at hε₂_lt
    linarith [hx.1, hε₂'.2, hε₂_lt, hc0dm, hdc, hε₁'.2]
  have hdj_lt_x : d_j < x := by linarith [hε₁'.1]
  have hpow_dj : (x - d_j) ^ γ₁ ≤ (c' - d_j) ^ γ₁ :=
    pow_le_pow_left₀ (sub_nonneg.mpr hdj_lt_x.le) (by linarith [hx.2]) γ₁
  have hlin1_nn : 0 ≤ x - (d_j + ε₁') := by linarith
  have hlin1_le : x - (d_j + ε₁') ≤ c' - d_j := by linarith [hx.2, hε₁'.1]
  have hlin2_nn : 0 ≤ x - (c' - ε₂') := by linarith [hx.1]
  have hlin2_le : x - (c' - ε₂') ≤ c' - d_j := by
    dsimp [ε₂₀] at hε₂_lt; linarith [hx.2, hε₂'.2, hε₂_lt, hdc, hc0dm]
  have hlin_le : (x - (d_j + ε₁')) * (x - (c' - ε₂')) ≤ (c' - d_j) ^ 2 := by
    rw [pow_two]; exact mul_le_mul hlin1_le hlin2_le hlin2_nn (sub_nonneg.mpr hdj_c'.le)
  have hrem_le : α * (x - d_j) ^ γ₁ * (c' - x) ^ (γ₂ - r₂) *
      ((x - (d_j + ε₁')) * (x - (c' - ε₂'))) ≤ ε₂ * M₂ := by
    have h1 := mul_le_mul hpow_le hpow_dj (even_pow_nonneg (even_evenLiftExponent _) _) hε₂_pos.le
    have h2 := mul_le_mul h1 hlin_le (mul_nonneg hlin1_nn hlin2_nn)
      (mul_nonneg hε₂_pos.le (pow_nonneg (sub_nonneg.mpr hdj_c'.le) _))
    calc α * (x - d_j) ^ γ₁ * (c' - x) ^ (γ₂ - r₂) *
          ((x - (d_j + ε₁')) * (x - (c' - ε₂')))
        = α * ((c' - x) ^ (γ₂ - r₂) * (x - d_j) ^ γ₁ *
          ((x - (d_j + ε₁')) * (x - (c' - ε₂')))) := by ring
      _ ≤ α * (ε₂ * (c' - d_j) ^ γ₁ * (c' - d_j) ^ 2) := mul_le_mul_of_nonneg_left h2 hα.le
      _ = ε₂ * M₂ := by dsimp [M₂]; rw [pow_add]; ring
  have hrem_lt : α * (x - d_j) ^ γ₁ * (c' - x) ^ (γ₂ - r₂) *
      ((x - (d_j + ε₁')) * (x - (c' - ε₂'))) < B₂ := by
    have hmul := (le_div_iff₀ (mul_pos two_pos hM₂_pos)).mp hε₂_B₂
    linarith
  have hsf₂x_le : s₂ * f₂.eval x ≤ -B₂ := by
    have hle := hl₂ x ⟨by linarith [hc'_x_lt_ε₂], hx.2.le⟩
    simp only [eval_mul, eval_C] at hle
    exact hle.trans_eq (by dsimp [B₂]; ring)
  have hγ₂_eq : r₂ + (γ₂ - r₂) = γ₂ := Nat.add_sub_of_le (lt_evenLiftExponent r₂).le
  have hfac_eval : (f + C α * ((X - C d_j) ^ γ₁ * (X - C c') ^ γ₂) *
      ((X - C (d_j + ε₁')) * (X - C (c' - ε₂')))).eval x =
      (c' - x) ^ r₂ * (s₂ * f₂.eval x + α * (x - d_j) ^ γ₁ * (c' - x) ^ (γ₂ - r₂) *
        ((x - (d_j + ε₁')) * (x - (c' - ε₂')))) := by
    have hpow_split : (x - c') ^ γ₂ = (c' - x) ^ r₂ * (c' - x) ^ (γ₂ - r₂) := by
      rw [show x - c' = -(c' - x) by ring, (even_evenLiftExponent _).neg_pow, ← pow_add, hγ₂_eq]
    have hfev : f.eval x = (c' - x) ^ r₂ * (s₂ * f₂.eval x) := by
      rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
        show x - c' = -(c' - x) by ring, neg_pow]
      dsimp [s₂]; ring
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [hfev, hpow_split]; ring
  rw [hfac_eval]
  exact mul_neg_of_pos_of_neg (pow_pos hc'_x r₂) (by linarith)

private lemma removeBetween_middle_regions {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} {α d_j c' : K} (hα : 0 < α) {m : ℕ}
    {c d : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily c d)
    (hneg_out : ∀ x ∈ Set.Ioo d_j c', x ∉ unionIcc c d → f.eval x < 0)
    (hneg_in : ∀ x ∈ unionIcc c d, (f + C α * (((X - C d_j) ^ evenLiftExponent
      (f.rootMultiplicity d_j) * (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
      ((X - C ((d_j + c 0) / 2)) * (X - C ((d (Fin.last m) + c') / 2))))).eval x < 0)
    {ε₁' ε₂' : K} (hε₁' : ε₁' ∈ Set.Ioc 0 ((c 0 - d_j) / 2))
    (hε₂' : ε₂' ∈ Set.Ioc 0 ((c' - d (Fin.last m)) / 2))
    {x : K} (hx1 : d_j + ε₁' ≤ x) (hx2 : x ≤ c' - ε₂') :
    (f + C α * ((X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
      (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
      ((X - C (d_j + ε₁')) * (X - C (c' - ε₂')))).eval x < 0 := by
  let m₁ := (d_j + c 0) / 2
  let m₂ := (d (Fin.last m) + c') / 2
  have hdj_x : d_j < x := by linarith [hε₁'.1]
  have hx_c' : x < c' := by linarith [hε₂'.1]
  have hαq_pos : 0 < α * ((x - d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
      (x - c') ^ evenLiftExponent (f.rootMultiplicity c')) :=
    mul_pos hα (mul_pos
      (even_pow_pos (even_evenLiftExponent _) (sub_ne_zero.mpr hdj_x.ne'))
      (even_pow_pos (even_evenLiftExponent _) (sub_ne_zero.mpr hx_c'.ne)))
  by_cases hx_in : x ∈ unionIcc c d
  · obtain ⟨hc0x, hxdm⟩ := orderedIntervalFamily_mem_Icc_bounds ho hx_in
    have h1 : 0 ≤ x - m₁ := sub_nonneg.mpr (by dsimp [m₁]; linarith)
    have h2 : x - m₂ ≤ 0 := sub_nonpos.mpr (by dsimp [m₂]; linarith)
    have hm₁_ge : d_j + ε₁' ≤ m₁ := by dsimp [m₁]; linarith [hε₁'.2]
    have hm₂_le : m₂ ≤ c' - ε₂' := by dsimp [m₂]; linarith [hε₂'.2]
    have hh_le : (x - (d_j + ε₁')) * (x - (c' - ε₂')) ≤ (x - m₁) * (x - m₂) := by nlinarith
    have hin := hneg_in x hx_in
    rw [← mul_assoc (C α)] at hin
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hin ⊢
    have hmul := mul_le_mul_of_nonneg_left hh_le hαq_pos.le
    dsimp [m₁, m₂] at hmul
    linarith
  · have hfx : f.eval x < 0 := hneg_out x ⟨hdj_x, hx_c'⟩ hx_in
    have hh' : (x - (d_j + ε₁')) * (x - (c' - ε₂')) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) (sub_nonpos.mpr hx2)
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    linarith [mul_nonpos_of_nonneg_of_nonpos hαq_pos.le hh']

/-- **Proposition `sec:remov-redund-strictl-5`** (`main.tex:1398-1474`), uniform in
`(ε₁', ε₂') ∈ (0, ε₁] × (0, ε₂]` so that halving bisection in Algorithm 4 terminates. -/
theorem removeBetween_eps_exists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f : K[X]} (hf0 : f ≠ 0) {α d_j c' : K} (hα : 0 < α) {m : ℕ}
    {c d : Fin (m + 1) → K} (hdc : d_j < c 0) (ho : IsOrderedIntervalFamily c d)
    (hdc' : d (Fin.last m) < c')
    (hneg_out : ∀ x ∈ Set.Ioo d_j c', x ∉ unionIcc c d → f.eval x < 0)
    (hneg_in : ∀ x ∈ unionIcc c d, (f + C α * (((X - C d_j) ^ evenLiftExponent
      (f.rootMultiplicity d_j) * (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
      ((X - C ((d_j + c 0) / 2)) * (X - C ((d (Fin.last m) + c') / 2))))).eval x < 0) :
    ∃ ε₁ ∈ Set.Ioo 0 ((c 0 - d_j) / 2), ∃ ε₂ ∈ Set.Ioo 0 ((c' - d (Fin.last m)) / 2),
      ∀ ε₁' ∈ Set.Ioc 0 ε₁, ∀ ε₂' ∈ Set.Ioc 0 ε₂, ∀ x ∈ Set.Ioo d_j c',
        (f + C α * ((X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
          (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')) *
          ((X - C (d_j + ε₁')) * (X - C (c' - ε₂')))).eval x < 0 := by
  obtain ⟨ε₁, hε₁, hL⟩ := removeBetween_eps_left_region hf0 hα hdc ho hdc' hneg_out
  obtain ⟨ε₂, hε₂, hR⟩ := removeBetween_eps_right_region hf0 hα hdc ho hdc' hneg_out
  refine ⟨ε₁, hε₁, ε₂, hε₂, fun ε₁' hε₁' ε₂' hε₂' x hx ↦ ?_⟩
  have hε₁'_oo : ε₁' ∈ Set.Ioo 0 ((c 0 - d_j) / 2) := ⟨hε₁'.1, hε₁'.2.trans_lt hε₁.2⟩
  have hε₂'_oo : ε₂' ∈ Set.Ioo 0 ((c' - d (Fin.last m)) / 2) := ⟨hε₂'.1, hε₂'.2.trans_lt hε₂.2⟩
  rcases lt_or_ge x (d_j + ε₁') with hxL | hxL
  · exact hL ε₁' hε₁' ε₂' hε₂'_oo x ⟨hx.1, hxL⟩
  · rcases lt_or_ge (c' - ε₂') x with hxR | hxR
    · exact hR ε₁' hε₁'_oo ε₂' hε₂' x ⟨hxR, hx.2⟩
    · exact removeBetween_middle_regions hα ho hneg_out hneg_in
        ⟨hε₁'.1, hε₁'_oo.2.le⟩ ⟨hε₂'.1, hε₂'_oo.2.le⟩ hxL hxR

end RemoveBetweenEps

/-! ### Algorithm 4 (`algRemoveStrictPosBet`, Repaired) -/

section AlgRemoveStrictPosBet

private lemma exists_two_pow_div_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {a b : K} (ha : 0 < a) (hb : 0 < b) :
    ∃ n : ℕ, a / (2 : K) ^ n ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hb ha)
  refine ⟨n + 1, ?_⟩
  have hpow : ((n : K) + 1) ≤ (2 : K) ^ (n + 1) := by
    have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ (m + 1) := by
      intro m
      induction m with
      | zero => decide
      | succ k ih =>
        calc k + 1 + 1 ≤ 2 ^ (k + 1) + 1 := Nat.succ_le_succ ih
          _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add_left Nat.one_le_two_pow _
          _ = 2 ^ (k + 1 + 1) := by rw [pow_succ]; ring
    exact_mod_cast hnat n
  have hpos1 : (0 : K) < (n : K) + 1 := by exact_mod_cast Nat.succ_pos n
  have h1 : (1 : K) / (2 : K) ^ (n + 1) ≤ 1 / ((n : K) + 1) :=
    one_div_le_one_div_of_le hpos1 hpow
  have h2 : a / (2 : K) ^ (n + 1) = a * (1 / (2 : K) ^ (n + 1)) := by ring
  rw [h2]
  have h3 : a * (1 / ((n : K) + 1)) < b := by
    have hmul := mul_lt_mul_of_pos_left hn ha
    rwa [mul_div_cancel₀ _ ha.ne'] at hmul
  exact (mul_le_mul_of_nonneg_left h1 ha.le).trans h3.le

private lemma removeBetween_bisect_terminates {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {f : K[X]} (hf0 : f ≠ 0)
    {d_j c' : K} {m : ℕ} {c d : Fin (m + 1) → K} (hdc : d_j < c 0)
    (ho : IsOrderedIntervalFamily c d) (hdc' : d (Fin.last m) < c')
    (hS : uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = unionIcc c d) :
    let ε₁₀ := (c 0 - d_j) / 2
    let ε₂₀ := (c' - d (Fin.last m)) / 2
    let α := algRemoveBetweenAlpha f d_j c' c d
    let q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
      (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
    ∃ n : ℕ, ∀ x ∈ Set.Ioo d_j (d_j + ε₁₀ / (2 : K) ^ n) ∪
        Set.Ioo (c' - ε₂₀ / (2 : K) ^ n) c',
      (f + C α * q * ((X - C (d_j + ε₁₀ / (2 : K) ^ n)) *
        (X - C (c' - ε₂₀ / (2 : K) ^ n)))).eval x < 0 := by
  dsimp only
  set ε₁₀ := (c 0 - d_j) / 2
  set ε₂₀ := (c' - d (Fin.last m)) / 2
  set α := algRemoveBetweenAlpha f d_j c' c d
  set q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
    (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
  obtain ⟨hα, _, hneg_in⟩ := algRemoveBetweenAlpha_spec f hdc ho hdc'
  have hneg_out : ∀ x ∈ Set.Ioo d_j c', x ∉ unionIcc c d → f.eval x < 0 := by
    intro x hx hx_not
    rw [← hS] at hx_not
    by_contra! hnn
    exact hx_not ⟨fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn, hx⟩
  obtain ⟨ε₁, hε₁, ε₂, hε₂, h_all⟩ :=
    removeBetween_eps_exists hf0 hα hdc ho hdc' hneg_out hneg_in
  have hε₁₀ : 0 < ε₁₀ := by dsimp [ε₁₀]; linarith
  have hε₂₀ : 0 < ε₂₀ := by dsimp [ε₂₀]; linarith
  obtain ⟨n, hn⟩ := exists_two_pow_div_le (lt_max_iff.mpr (Or.inl hε₁₀)) (lt_min hε₁.1 hε₂.1)
  have h2pow : (0 : K) < (2 : K) ^ n := pow_pos two_pos n
  have h1 : ε₁₀ / (2 : K) ^ n ∈ Set.Ioc 0 ε₁ :=
    ⟨div_pos hε₁₀ h2pow, (div_le_div_of_nonneg_right (le_max_left _ _) h2pow.le).trans
      (hn.trans (min_le_left _ _))⟩
  have h2 : ε₂₀ / (2 : K) ^ n ∈ Set.Ioc 0 ε₂ :=
    ⟨div_pos hε₂₀ h2pow, (div_le_div_of_nonneg_right (le_max_right _ _) h2pow.le).trans
      (hn.trans (min_le_right _ _))⟩
  refine ⟨n, fun x hx ↦ h_all _ h1 _ h2 x ?_⟩
  have hc0dm : c 0 ≤ d (Fin.last m) :=
    (orderedIntervalFamily_mem_Icc_bounds ho
      (mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩)).2
  have hd_le₁ : ε₁₀ / (2 : K) ^ n < ε₁₀ := h1.2.trans_lt hε₁.2
  have hd_le₂ : ε₂₀ / (2 : K) ^ n < ε₂₀ := h2.2.trans_lt hε₂.2
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact ⟨hx1, by dsimp [ε₁₀] at hd_le₁; linarith⟩
  · exact ⟨by dsimp [ε₂₀] at hd_le₂; linarith, hx2⟩

private lemma algRemoveStrictPosBet_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {f : K[X]} (hf0 : f ≠ 0)
    {d_j c' : K}
    (hS_ex : ∃ (m : ℕ) (c d : Fin (m + 1) → K),
      IsOrderedIntervalFamily c d ∧ d_j < c 0 ∧ d (Fin.last m) < c' ∧
      uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = unionIcc c d) :
    ∃ h αq : K[X],
      (∀ x ∈ Set.Ioo d_j c', (f + αq * h).eval x < 0) ∧
      IsSumSq αq ∧
      (∀ x : K, x ∉ Set.Ioo d_j c' → 0 < h.eval x) ∧
      (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) ∣ αq * h ∧
      (X - C c') ^ evenLiftExponent (f.rootMultiplicity c') ∣ αq * h := by
  classical
  obtain ⟨m, c, d, ho, hdc, hdc', hS⟩ := hS_ex
  set ε₁₀ := (c 0 - d_j) / 2
  set ε₂₀ := (c' - d (Fin.last m)) / 2
  set α := algRemoveBetweenAlpha f d_j c' c d
  set q := (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) *
    (X - C c') ^ evenLiftExponent (f.rootMultiplicity c')
  set n := @Nat.find _ (Classical.decPred _)
    (removeBetween_bisect_terminates hf0 hdc ho hdc' hS)
  have hspec := @Nat.find_spec _ (Classical.decPred _)
    (removeBetween_bisect_terminates hf0 hdc ho hdc' hS)
  change ∀ x ∈ Set.Ioo d_j (d_j + ε₁₀ / (2 : K) ^ n) ∪
      Set.Ioo (c' - ε₂₀ / (2 : K) ^ n) c',
    (f + C α * q * ((X - C (d_j + ε₁₀ / (2 : K) ^ n)) *
      (X - C (c' - ε₂₀ / (2 : K) ^ n)))).eval x < 0 at hspec
  set h := (X - C (d_j + ε₁₀ / (2 : K) ^ n)) * (X - C (c' - ε₂₀ / (2 : K) ^ n))
  obtain ⟨hα, _, hneg_in⟩ := algRemoveBetweenAlpha_spec f hdc ho hdc'
  have hneg_out : ∀ x ∈ Set.Ioo d_j c', x ∉ unionIcc c d → f.eval x < 0 := by
    intro x hx hx_not
    rw [← hS] at hx_not
    by_contra! hnn
    exact hx_not ⟨fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn, hx⟩
  have h2pow_pos : (0 : K) < (2 : K) ^ n := pow_pos two_pos n
  have h2pow_ge1 : (1 : K) ≤ (2 : K) ^ n := one_le_pow₀ (by norm_num)
  have hε₁₀ : 0 < ε₁₀ := by dsimp [ε₁₀]; linarith
  have hε₂₀ : 0 < ε₂₀ := by dsimp [ε₂₀]; linarith
  have hε₁_pos : 0 < ε₁₀ / (2 : K) ^ n := div_pos hε₁₀ h2pow_pos
  have hε₂_pos : 0 < ε₂₀ / (2 : K) ^ n := div_pos hε₂₀ h2pow_pos
  have hε₁_le : ε₁₀ / (2 : K) ^ n ≤ ε₁₀ := div_le_self hε₁₀.le h2pow_ge1
  have hε₂_le : ε₂₀ / (2 : K) ^ n ≤ ε₂₀ := div_le_self hε₂₀.le h2pow_ge1
  have hc0dm : c 0 ≤ d (Fin.last m) :=
    (orderedIntervalFamily_mem_Icc_bounds ho
      (mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩)).2
  have hr₁_lt_r₂ : d_j + ε₁₀ / (2 : K) ^ n < c' - ε₂₀ / (2 : K) ^ n := by
    dsimp [ε₁₀, ε₂₀] at hε₁_le hε₂_le
    linarith
  refine ⟨h, C α * q, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rcases lt_or_ge x (d_j + ε₁₀ / (2 : K) ^ n) with hxL | hxL
    · exact hspec x (Or.inl ⟨hx.1, hxL⟩)
    · rcases lt_or_ge (c' - ε₂₀ / (2 : K) ^ n) x with hxR | hxR
      · exact hspec x (Or.inr ⟨hxR, hx.2⟩)
      · exact removeBetween_middle_regions hα ho hneg_out hneg_in
          ⟨hε₁_pos, hε₁_le⟩ ⟨hε₂_pos, hε₂_le⟩ hxL hxR
  · have h1 := isSumSq_C_mul_even_pow hα.le (even_evenLiftExponent (f.rootMultiplicity d_j)) d_j
    have h2 := isSumSq_C_mul_even_pow zero_le_one
      (even_evenLiftExponent (f.rootMultiplicity c')) c'
    simpa [q, mul_assoc] using h1.mul h2
  · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    dsimp [h]
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C]
    rcases hx with hle | hge
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  · exact ⟨C α * (X - C c') ^ evenLiftExponent (f.rootMultiplicity c') * h, by dsimp [q]; ring⟩
  · exact ⟨C α * (X - C d_j) ^ evenLiftExponent (f.rootMultiplicity d_j) * h, by dsimp [q]; ring⟩

/-- **Algorithm 4 (`algRemoveStrictPosBet`, `main.tex:1479-1514`, repaired)**:
given `f : K[X]` and gap endpoints `d_j, c' : K`, returns `(h, αq)` computed via `Nat.find`
bisection halving `ε₁, ε₂` when `uniBasicClosedSet {f} ∩ Set.Ioo d_j c'` is a nonempty ordered
interval family inside `(d_j, c')`, and returns `(1, 0)` otherwise.

*Repairs (`main.tex:1508-1512`)*: (a) the `while` loop condition tests nonemptiness (`≠ ∅`, not
`= ∅`), and (b) `h` is recomputed at the updated `ε₁, ε₂`. -/
noncomputable def algRemoveStrictPosBet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] (f : K[X]) (d_j c' : K) :
    K[X] × K[X] := by
  classical
  exact if hcond : f ≠ 0 ∧ d_j < c' ∧
      ∃ (m : ℕ) (c d : Fin (m + 1) → K),
        IsOrderedIntervalFamily c d ∧ d_j < c 0 ∧ d (Fin.last m) < c' ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = unionIcc c d then
    let ex := algRemoveStrictPosBet_exists hcond.1 hcond.2.2
    (ex.choose, ex.choose_spec.choose)
  else (1, 0)

/-- Specification of **Algorithm 4 (`algRemoveStrictPosBet`)** (`main.tex:1479-1514`, repaired):
returns `p' := f + res.2 * res.1` (`= f` when `S(f) ∩ (d_j, c') = ∅`) with `p' ∈ QM(G)`,
`p' < 0` on `(d_j, c')`, preserved nonvanishing / root multiplicity / one-sided signs at `d_j`
and `c'`, and `0 ≤ p'` wherever `0 ≤ f` outside `(d_j, c')`. -/
theorem algRemoveStrictPosBet_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f : K[X]} (hf0 : f ≠ 0)
    (hfQM : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) {d_j c' : K}
    (hdc : d_j < c') (hG_empty : uniBasicClosedSet (G : Set K[X]) ∩ Set.Ioo d_j c' = ∅)
    (hInt : uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = ∅ ∨
      ∃ (m : ℕ) (c d : Fin (m + 1) → K),
        IsOrderedIntervalFamily c d ∧ d_j < c 0 ∧ d (Fin.last m) < c' ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = unionIcc c d) :
    let res := algRemoveStrictPosBet f d_j c'
    let p' := f + res.2 * res.1
    p' ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) ∧
      (∀ x ∈ Set.Ioo d_j c', p'.eval x < 0) ∧
      IsSumSq res.2 ∧
      (∀ x : K, x ∉ Set.Ioo d_j c' → 0 < res.1.eval x) ∧
      p' ≠ 0 ∧
      p'.rootMultiplicity d_j = f.rootMultiplicity d_j ∧
      p'.derivSignLeft d_j = f.derivSignLeft d_j ∧
      p'.derivSignRight d_j = f.derivSignRight d_j ∧
      p'.rootMultiplicity c' = f.rootMultiplicity c' ∧
      p'.derivSignLeft c' = f.derivSignLeft c' ∧
      p'.derivSignRight c' = f.derivSignRight c' ∧
      ∀ x : K, x ∉ Set.Ioo d_j c' → 0 ≤ f.eval x → 0 ≤ p'.eval x := by
  classical
  dsimp only
  rcases hInt with hS_empty | hS_ex
  · have hno : ¬ (f ≠ 0 ∧ d_j < c' ∧
        ∃ (m : ℕ) (c d : Fin (m + 1) → K),
          IsOrderedIntervalFamily c d ∧ d_j < c 0 ∧ d (Fin.last m) < c' ∧
          uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = unionIcc c d) := by
      rintro ⟨_, _, m, c, d, ho, _, _, hS⟩
      have hc0_mem : c 0 ∈ unionIcc c d :=
        mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩
      rw [← hS, hS_empty] at hc0_mem
      exact Set.notMem_empty (c 0) hc0_mem
    have hres : algRemoveStrictPosBet f d_j c' = (1, 0) := by
      simp only [algRemoveStrictPosBet, hno, ↓reduceDIte]
    rw [hres, zero_mul, add_zero]
    refine ⟨hfQM, fun x hx ↦ ?_, .zero, fun _ _ ↦ by simp, hf0,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h ↦ h⟩
    by_contra! hnn
    have hmem : x ∈ uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' :=
      ⟨fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn, hx⟩
    rw [hS_empty] at hmem
    exact Set.notMem_empty x hmem
  · have hcond : f ≠ 0 ∧ d_j < c' ∧
        ∃ (m : ℕ) (c d : Fin (m + 1) → K),
          IsOrderedIntervalFamily c d ∧ d_j < c 0 ∧ d (Fin.last m) < c' ∧
          uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioo d_j c' = unionIcc c d :=
      ⟨hf0, hdc, hS_ex⟩
    let ex := algRemoveStrictPosBet_exists hcond.1 hcond.2.2
    have hres : algRemoveStrictPosBet f d_j c' = (ex.choose, ex.choose_spec.choose) := by
      dsimp only [algRemoveStrictPosBet]
      split_ifs with h'
      · rfl
      · exact False.elim (h' hcond)
    obtain ⟨hneg_all, hαq_ss, hh_pos_out, hdvd_d, hdvd_c'⟩ := ex.choose_spec.choose_spec
    rw [hres]
    dsimp only
    set h := ex.choose
    set αq := ex.choose_spec.choose
    have hh_pos_G : h ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) := by
      rw [mem_posPlusSet_iff]
      intro x hx
      refine hh_pos_out x fun hx_oo ↦ ?_
      have hx_inter : x ∈ uniBasicClosedSet (G : Set K[X]) ∩ Set.Ioo d_j c' := ⟨hx, hx_oo⟩
      rw [hG_empty] at hx_inter
      exact Set.notMem_empty x hx_inter
    have hh_QM : h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
      shang_certificate_posPlus hbd hh_pos_G
    have hp'_QM : f + αq * h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
      (AddSubmonoid.quadraticModuleClosure (G : Set K[X])).add_mem hfQM
        ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).isSumSq_mul_mem hαq_ss hh_QM)
    obtain ⟨hne, hmd, hLd, hRd⟩ := add_evenLift_preserves_order_and_sign hf0 hdvd_d
    obtain ⟨_, hmc, hLc, hRc⟩ := add_evenLift_preserves_order_and_sign hf0 hdvd_c'
    refine ⟨hp'_QM, hneg_all, hαq_ss, hh_pos_out, hne, hmd, hLd, hRd, hmc, hLc, hRc,
      fun x hx hfx ↦ ?_⟩
    have hαq_nn : 0 ≤ αq.eval x :=
      eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
        ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hαq_ss) (by simp)
    have hprod_nn : 0 ≤ (αq * h).eval x := by
      rw [eval_mul]
      exact mul_nonneg hαq_nn (hh_pos_out x hx).le
    rw [eval_add]
    linarith

end AlgRemoveStrictPosBet

/-! ### Algorithm 5 (`algRemoveStrictPosLeft`, Repaired) and Symmetric Right Variant -/

section AlgRemoveStrictPosLeftRight

private lemma eval_q_mul_h_left_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : K[X]) {a : K} {m : ℕ} {c d : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily c d)
    (hda : d (Fin.last m) < a) {x : K} (hx : x ∈ unionIcc c d) :
    ((X - C a) ^ evenLiftExponent (f.rootMultiplicity a) *
      (X - C ((d (Fin.last m) + a) / 2))).eval x < 0 := by
  have hxdm : x ≤ d (Fin.last m) := (orderedIntervalFamily_mem_Icc_bounds ho hx).2
  have hxm : x < (d (Fin.last m) + a) / 2 := by linarith
  have hxa : x < a := hxdm.trans_lt hda
  have hq : 0 < (x - a) ^ evenLiftExponent (f.rootMultiplicity a) :=
    even_pow_pos (even_evenLiftExponent _) (sub_ne_zero.mpr hxa.ne)
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  exact mul_neg_of_pos_of_neg hq (sub_neg.mpr hxm)

private lemma removeLeft_alpha_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (f : K[X]) {a : K} {m : ℕ}
    {c d : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily c d) (hda : d (Fin.last m) < a) :
    let m₁ := (d (Fin.last m) + a) / 2
    let q := (X - C a) ^ evenLiftExponent (f.rootMultiplicity a)
    let h := X - C m₁
    ∃ α : K, 0 < α ∧ (∀ x ∈ unionIcc c d, (q * h).eval x < 0) ∧
      (∀ x ∈ unionIcc c d, (f + C α * (q * h)).eval x < 0) := by
  classical
  dsimp only
  set m₁ := (d (Fin.last m) + a) / 2
  set q := (X - C a) ^ evenLiftExponent (f.rootMultiplicity a)
  set h := X - C m₁
  have hqh_neg : ∀ x ∈ unionIcc c d, (q * h).eval x < 0 := fun x hx ↦
    eval_q_mul_h_left_neg f ho hda hx
  have ho' := (isOrderedIntervalFamily_iff.mp ho).1
  let αFun : Fin (m + 1) → K := fun i ↦
    let xf := (f.exists_isMaxOn_Icc (ho' i)).choose
    let xp := ((q * h).exists_isMaxOn_Icc (ho' i)).choose
    max 0 (-(f.eval xf) / ((q * h).eval xp))
  let α : K := 1 + max 1 (Finset.univ.sup' Finset.univ_nonempty αFun)
  have hα_pos : 0 < α :=
    add_pos_of_pos_of_nonneg one_pos (le_trans zero_le_one (le_max_left _ _))
  refine ⟨α, hα_pos, hqh_neg, fun x hx ↦ ?_⟩
  obtain ⟨i, hci, hdi⟩ := mem_unionIcc_iff.mp hx
  set xf := (f.exists_isMaxOn_Icc (ho' i)).choose
  set xp := ((q * h).exists_isMaxOn_Icc (ho' i)).choose
  have hxf := (f.exists_isMaxOn_Icc (ho' i)).choose_spec
  have hxp := ((q * h).exists_isMaxOn_Icc (ho' i)).choose_spec
  have hfx_le : f.eval x ≤ f.eval xf := hxf.2 ⟨hci, hdi⟩
  have hpx_le : (q * h).eval x ≤ (q * h).eval xp := hxp.2 ⟨hci, hdi⟩
  have hxp_neg : (q * h).eval xp < 0 := hqh_neg xp (mem_unionIcc_iff.mpr ⟨i, hxp.1⟩)
  have hratio_lt : -(f.eval xf) / (q * h).eval xp < α := by
    have hle_sup : -(f.eval xf) / (q * h).eval xp ≤
        Finset.univ.sup' Finset.univ_nonempty αFun :=
      (le_max_right 0 _).trans (Finset.le_sup' αFun (Finset.mem_univ i))
    exact lt_of_le_of_lt (hle_sup.trans (le_max_right _ _)) (lt_one_add _)
  have hmul_lt : α * (q * h).eval xp < -(f.eval xf) :=
    (div_lt_iff_of_neg hxp_neg).mp hratio_lt
  have hmul_le : α * (q * h).eval x ≤ α * (q * h).eval xp :=
    mul_le_mul_of_nonneg_left hpx_le hα_pos.le
  rw [eval_add, eval_mul, eval_C]
  linarith

private lemma removeLeft_nonstrip {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f : K[X]} {α a : K} (hα : 0 < α) {m : ℕ} {c d : Fin (m + 1) → K}
    (hneg_out : ∀ x < a, x ∉ unionIcc c d → f.eval x < 0)
    (hneg_in : ∀ x ∈ unionIcc c d, (f + C α * ((X - C a) ^ evenLiftExponent
      (f.rootMultiplicity a) * (X - C ((d (Fin.last m) + a) / 2)))).eval x < 0)
    {ε' : K} (hε' : ε' ∈ Set.Ioc 0 ((a - d (Fin.last m)) / 2))
    {x : K} (hx : x ≤ a - ε') :
    (f + C α * (X - C a) ^ evenLiftExponent (f.rootMultiplicity a) *
      (X - C (a - ε'))).eval x < 0 := by
  let m₁ := (d (Fin.last m) + a) / 2
  have hxa : x < a := by linarith [hε'.1]
  have hαq_pos : 0 < α * (x - a) ^ evenLiftExponent (f.rootMultiplicity a) :=
    mul_pos hα (even_pow_pos (even_evenLiftExponent _) (sub_ne_zero.mpr hxa.ne))
  by_cases hx_in : x ∈ unionIcc c d
  · have hin := hneg_in x hx_in
    have hm₁_le : m₁ ≤ a - ε' := by dsimp [m₁]; linarith [hε'.2]
    rw [← mul_assoc (C α)] at hin
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hin ⊢
    have hmul : α * (x - a) ^ evenLiftExponent (f.rootMultiplicity a) * (x - (a - ε')) ≤
        α * (x - a) ^ evenLiftExponent (f.rootMultiplicity a) * (x - m₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hαq_pos.le
    dsimp [m₁] at hmul
    linarith
  · have hfx := hneg_out x hxa hx_in
    have hh'_nonpos : x - (a - ε') ≤ 0 := sub_nonpos.mpr hx
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    linarith [mul_nonpos_of_nonneg_of_nonpos hαq_pos.le hh'_nonpos]

private lemma removeLeft_eps_exists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f : K[X]} (hf0 : f ≠ 0) {α a : K} (hα : 0 < α) {m : ℕ} {c d : Fin (m + 1) → K}
    (ho : IsOrderedIntervalFamily c d) (hda : d (Fin.last m) < a)
    (hneg_out : ∀ x < a, x ∉ unionIcc c d → f.eval x < 0)
    (hneg_in : ∀ x ∈ unionIcc c d, (f + C α * ((X - C a) ^ evenLiftExponent
      (f.rootMultiplicity a) * (X - C ((d (Fin.last m) + a) / 2)))).eval x < 0) :
    ∃ ε ∈ Set.Ioo 0 ((a - d (Fin.last m)) / 2), ∀ ε' ∈ Set.Ioc 0 ε, ∀ x < a,
      (f + C α * (X - C a) ^ evenLiftExponent (f.rootMultiplicity a) *
        (X - C (a - ε'))).eval x < 0 := by
  let r := f.rootMultiplicity a
  let γ := evenLiftExponent r
  let f₁ := f /ₘ (X - C a) ^ r
  have hfac : (X - C a) ^ r * f₁ = f := by
    have hm : ((X - C a) ^ r).Monic := (monic_X_sub_C a).pow r
    have hdiv := modByMonic_add_div f ((X - C a) ^ r)
    rw [(modByMonic_eq_zero_iff_dvd hm).mpr (pow_rootMultiplicity_dvd f a), zero_add] at hdiv
    exact hdiv
  have hf₁_ne : f₁.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hf0
  let s : K := (-1 : K) ^ r
  have hs_ne : s ≠ 0 := pow_ne_zero r (by norm_num)
  have hsf₁_neg : s * f₁.eval a < 0 := by
    rcases (mul_ne_zero hs_ne hf₁_ne).lt_or_gt with hlt | hpos
    · exact hlt
    · exfalso
      obtain ⟨l, hla, hl⟩ := exists_eval_le_half_left (-(C s * f₁)) (b := a)
        (by simp only [eval_neg, eval_mul, eval_C, Left.neg_neg_iff]; exact hpos)
      obtain ⟨x, hxmin, hxa⟩ := exists_between (max_lt hla hda)
      have hx_out : x ∉ unionIcc c d := fun hx ↦
        ((le_max_right _ _).trans_lt hxmin).not_ge (orderedIntervalFamily_mem_Icc_bounds ho hx).2
      have hfx := hneg_out x hxa hx_out
      have hsf₁x_pos : 0 < s * f₁.eval x := by
        have hle := hl x ⟨((le_max_left _ _).trans_lt hxmin).le, hxa.le⟩
        simp only [eval_neg, eval_mul, eval_C] at hle
        linarith
      have hfeq : f.eval x = (a - x) ^ r * (s * f₁.eval x) := by
        rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
          show x - a = -(a - x) by ring, neg_pow]
        dsimp [s]; ring
      linarith [mul_pos (pow_pos (sub_pos.mpr hxa) r) hsf₁x_pos]
  obtain ⟨l₁, hl₁a, hl₁⟩ := exists_eval_le_half_left (C s * f₁) (b := a) (by simp [hsf₁_neg])
  let B : K := -(s * f₁.eval a / 2)
  have hB_pos : 0 < B := by dsimp [B]; linarith
  let ε₀ : K := (a - d (Fin.last m)) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  let M : K := max α 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right α 1)
  let ε : K := min (min (ε₀ / 2) (1 / 2)) (min ((a - l₁) / 2) (B / (2 * M)))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₀_pos) (by norm_num))
    (lt_min (half_pos (sub_pos.mpr hl₁a)) (div_pos hB_pos (mul_pos two_pos hM_pos)))
  have hε_lt : ε < ε₀ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀_pos))
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun ε' hε' x hxa ↦ ?_⟩
  rcases le_or_gt x (a - ε') with hle | hgt
  · exact removeLeft_nonstrip hα hneg_out hneg_in ⟨hε'.1, le_trans hε'.2 hε_lt.le⟩ hle
  · have hε_one : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_l₁ : ε ≤ (a - l₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_B : ε ≤ B / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hax : 0 < a - x := sub_pos.mpr hxa
    have hax_lt : a - x < ε := by linarith [hε'.2]
    have hpow_le : (a - x) ^ (γ - r) ≤ 1 := pow_le_one₀ hax.le (by linarith)
    have hlin_pos : 0 < x - (a - ε') := sub_pos.mpr hgt
    have hlin_lt : x - (a - ε') < ε := by linarith [hε'.2]
    have hrem_lt : α * (a - x) ^ (γ - r) * (x - (a - ε')) < B := by
      have h1 : (a - x) ^ (γ - r) * (x - (a - ε')) ≤ ε :=
        (mul_le_mul hpow_le hlin_lt.le hlin_pos.le zero_le_one).trans_eq (one_mul ε)
      have h2 : α * ((a - x) ^ (γ - r) * (x - (a - ε'))) ≤ M * ε :=
        (mul_le_mul_of_nonneg_left h1 hα.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left α 1) hε_pos.le)
      have hmul := (le_div_iff₀ (mul_pos two_pos hM_pos)).mp hε_B
      linarith
    have hsf₁x_le : s * f₁.eval x ≤ -B := by
      have hl₁x : l₁ ≤ x := by linarith [hax_lt]
      have hle := hl₁ x ⟨hl₁x, hxa.le⟩
      simp only [eval_mul, eval_C] at hle
      exact hle.trans_eq (by dsimp [B]; ring)
    have hγ_eq : r + (γ - r) = γ := Nat.add_sub_of_le (lt_evenLiftExponent r).le
    have hfac_eval : (f + C α * (X - C a) ^ γ * (X - C (a - ε'))).eval x =
        (a - x) ^ r * (s * f₁.eval x + α * (a - x) ^ (γ - r) * (x - (a - ε'))) := by
      have hpow_split : (x - a) ^ γ = (a - x) ^ r * (a - x) ^ (γ - r) := by
        rw [show x - a = -(a - x) by ring, (even_evenLiftExponent _).neg_pow, ← pow_add, hγ_eq]
      have hfev : f.eval x = (a - x) ^ r * (s * f₁.eval x) := by
        rw [← hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
          show x - a = -(a - x) by ring, neg_pow]
        dsimp [s]; ring
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      rw [hfev, hpow_split]
      ring
    rw [hfac_eval]
    exact mul_neg_of_pos_of_neg (pow_pos hax r) (by linarith)

private lemma algRemoveStrictPosLeft_exists {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {f : K[X]} (hf0 : f ≠ 0) {a : K}
    (hS_ex : ∃ (m : ℕ) (c d : Fin (m + 1) → K),
      IsOrderedIntervalFamily c d ∧ d (Fin.last m) < a ∧
      uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = unionIcc c d) :
    ∃ h αq : K[X],
      (∀ x < a, (f + αq * h).eval x < 0) ∧
      IsSumSq αq ∧
      (∀ x : K, a ≤ x → 0 < h.eval x) ∧
      (X - C a) ^ evenLiftExponent (f.rootMultiplicity a) ∣ αq * h := by
  classical
  obtain ⟨m, c, d, ho, hda, hS⟩ := hS_ex
  obtain ⟨α, hα, _, hneg_in⟩ := removeLeft_alpha_exists f ho hda
  have hneg_out : ∀ x < a, x ∉ unionIcc c d → f.eval x < 0 := by
    intro x hxa hx_not
    rw [← hS] at hx_not
    by_contra! hnn
    exact hx_not ⟨fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn, hxa⟩
  set ε₀ := (a - d (Fin.last m)) / 2
  set q := (X - C a) ^ evenLiftExponent (f.rootMultiplicity a)
  have hterm : ∃ n : ℕ, ∀ x ∈ Set.Ioo (a - ε₀ / (2 : K) ^ n) a,
      (f + C α * q * (X - C (a - ε₀ / (2 : K) ^ n))).eval x < 0 := by
    obtain ⟨ε, hε, h_all⟩ := removeLeft_eps_exists hf0 hα ho hda hneg_out hneg_in
    have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
    obtain ⟨n, hn⟩ := exists_two_pow_div_le hε₀ hε.1
    have h2pow : (0 : K) < (2 : K) ^ n := pow_pos two_pos n
    exact ⟨n, fun x hx ↦ h_all (ε₀ / (2 : K) ^ n) ⟨div_pos hε₀ h2pow, hn⟩ x hx.2⟩
  set n := @Nat.find _ (Classical.decPred _) hterm
  have hspec := @Nat.find_spec _ (Classical.decPred _) hterm
  change ∀ x ∈ Set.Ioo (a - ε₀ / (2 : K) ^ n) a,
    (f + C α * q * (X - C (a - ε₀ / (2 : K) ^ n))).eval x < 0 at hspec
  have h2pow_pos : (0 : K) < (2 : K) ^ n := pow_pos two_pos n
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hε_pos : 0 < ε₀ / (2 : K) ^ n := div_pos hε₀ h2pow_pos
  have hε_le : ε₀ / (2 : K) ^ n ≤ ε₀ := div_le_self hε₀.le (one_le_pow₀ (by norm_num))
  set h := X - C (a - ε₀ / (2 : K) ^ n)
  refine ⟨h, C α * q, fun x hxa ↦ ?_,
    isSumSq_C_mul_even_pow hα.le (even_evenLiftExponent _) a, fun x hax ↦ ?_,
    ⟨C α * h, by dsimp [q]; ring⟩⟩
  · rcases le_or_gt x (a - ε₀ / (2 : K) ^ n) with hle | hgt
    · exact removeLeft_nonstrip hα hneg_out hneg_in ⟨hε_pos, hε_le⟩ hle
    · exact hspec x ⟨hgt, hxa⟩
  · simp only [h, eval_sub, eval_X, eval_C]
    linarith

/-- **Algorithm 5 (`algRemoveStrictPosLeft`, `main.tex:1523-1572`, repaired)**:
given `f : K[X]` and `a : K`, returns `(h, αq)` computed via `Nat.find` bisection halving `ε`
when `uniBasicClosedSet {f} ∩ Set.Iio a` is a nonempty ordered interval family inside `Set.Iio a`,
and returns `(1, 0)` otherwise.

*Repairs (`main.tex:1548-1570`)*: (a) index loop runs `i = 0 to j` (not `1 to j`), (b) endpoint
is `c_{j+1}` (not `c_{k+1}`), (c) `while` condition is `≠ ∅` (not `= ∅`), and (d) `h` is
recomputed at the updated `ε`. -/
noncomputable def algRemoveStrictPosLeft {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] (f : K[X]) (a : K) :
    K[X] × K[X] := by
  classical
  exact if hcond : f ≠ 0 ∧ ∃ (m : ℕ) (c d : Fin (m + 1) → K),
      IsOrderedIntervalFamily c d ∧ d (Fin.last m) < a ∧
      uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = unionIcc c d then
    let ex := algRemoveStrictPosLeft_exists hcond.1 hcond.2
    (ex.choose, ex.choose_spec.choose)
  else (1, 0)

/-- Specification of **Algorithm 5 (`algRemoveStrictPosLeft`)** (`main.tex:1523-1572`, repaired):
returns `p' := f + res.2 * res.1` (`= f` when `S(f) ∩ (-∞, a) = ∅`) with `p' ∈ QM(G)`,
`p' < 0` on `(-∞, a)`, preserved nonvanishing / root multiplicity / one-sided signs at `a`, and
`0 ≤ p'` wherever `0 ≤ f` on `[a, ∞)`. -/
theorem algRemoveStrictPosLeft_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f : K[X]} (hf0 : f ≠ 0)
    (hfQM : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) {a : K}
    (hGa : uniBasicClosedSet (G : Set K[X]) ⊆ Set.Ici a)
    (hInt : uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = ∅ ∨
      ∃ (m : ℕ) (c d : Fin (m + 1) → K),
        IsOrderedIntervalFamily c d ∧ d (Fin.last m) < a ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = unionIcc c d) :
    let res := algRemoveStrictPosLeft f a
    let p' := f + res.2 * res.1
    p' ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) ∧
      (∀ x < a, p'.eval x < 0) ∧
      IsSumSq res.2 ∧
      (∀ x : K, a ≤ x → 0 < res.1.eval x) ∧
      p' ≠ 0 ∧
      p'.rootMultiplicity a = f.rootMultiplicity a ∧
      p'.derivSignLeft a = f.derivSignLeft a ∧
      p'.derivSignRight a = f.derivSignRight a ∧
      ∀ x : K, a ≤ x → 0 ≤ f.eval x → 0 ≤ p'.eval x := by
  classical
  dsimp only
  rcases hInt with hS_empty | hS_ex
  · have hno : ¬ (f ≠ 0 ∧ ∃ (m : ℕ) (c d : Fin (m + 1) → K),
        IsOrderedIntervalFamily c d ∧ d (Fin.last m) < a ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = unionIcc c d) := by
      rintro ⟨_, m, c, d, ho, _, hS⟩
      have hc0_mem : c 0 ∈ unionIcc c d :=
        mem_unionIcc_iff.mpr ⟨0, le_rfl, (isOrderedIntervalFamily_iff.mp ho).1 0⟩
      rw [← hS, hS_empty] at hc0_mem
      exact Set.notMem_empty (c 0) hc0_mem
    have hres : algRemoveStrictPosLeft f a = (1, 0) := by
      simp only [algRemoveStrictPosLeft, hno, ↓reduceDIte]
    rw [hres, zero_mul, add_zero]
    refine ⟨hfQM, fun x hx ↦ ?_, .zero, fun _ _ ↦ by simp, hf0, rfl, rfl, rfl, fun _ _ h ↦ h⟩
    by_contra! hnn
    have hmem : x ∈ uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a :=
      ⟨fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hnn, hx⟩
    rw [hS_empty] at hmem
    exact Set.notMem_empty x hmem
  · have hcond : f ≠ 0 ∧ ∃ (m : ℕ) (c d : Fin (m + 1) → K),
        IsOrderedIntervalFamily c d ∧ d (Fin.last m) < a ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Iio a = unionIcc c d := ⟨hf0, hS_ex⟩
    let ex := algRemoveStrictPosLeft_exists hcond.1 hcond.2
    have hres : algRemoveStrictPosLeft f a = (ex.choose, ex.choose_spec.choose) := by
      dsimp only [algRemoveStrictPosLeft]
      split_ifs
      rfl
    obtain ⟨hneg, hαq_ss, hh_pos, hdvd⟩ := ex.choose_spec.choose_spec
    rw [hres]
    dsimp only
    set h := ex.choose
    set αq := ex.choose_spec.choose
    have hh_pos_G : h ∈ posPlusSet (uniBasicClosedSet (G : Set K[X])) := by
      rw [mem_posPlusSet_iff]
      exact fun x hx ↦ hh_pos x (hGa hx)
    have hh_QM : h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
      shang_certificate_posPlus hbd hh_pos_G
    have hp'_QM : f + αq * h ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) :=
      (AddSubmonoid.quadraticModuleClosure (G : Set K[X])).add_mem hfQM
        ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).isSumSq_mul_mem hαq_ss hh_QM)
    obtain ⟨hne, hma, hLa, hRa⟩ := add_evenLift_preserves_order_and_sign hf0 hdvd
    refine ⟨hp'_QM, hneg, hαq_ss, hh_pos, hne, hma, hLa, hRa, fun x hx hfx ↦ ?_⟩
    have hαq_nn : 0 ≤ αq.eval x :=
      eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
        ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hαq_ss) (by simp)
    have hprod_nn : 0 ≤ (αq * h).eval x := by
      rw [eval_mul]
      exact mul_nonneg hαq_nn (hh_pos x hx).le
    rw [eval_add]
    linarith

/-- Symmetric right counterpart of **Algorithm 5 (`algRemoveStrictPosRight`)**
(`main.tex:1518-1520`), removing intervals of `S(f)` inside `(b, ∞)` via `compNeg` (`X ↦ -X`)
applied to `algRemoveStrictPosLeft (compNeg f) (-b)`. -/
noncomputable def algRemoveStrictPosRight {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] (f : K[X]) (b : K) :
    K[X] × K[X] :=
  let res := algRemoveStrictPosLeft (compNeg f) (-b)
  (compNeg res.1, compNeg res.2)

/-- Specification of `algRemoveStrictPosRight` (`main.tex:1518-1520`): returns
`p' := f + res.2 * res.1` (`= f` when `S(f) ∩ (b, ∞) = ∅`) with `p' ∈ QM(G)`, `p' < 0` on
`(b, ∞)`, preserved nonvanishing / root multiplicity / one-sided signs at `b`, and `0 ≤ p'`
wherever `0 ≤ f` on `(-∞, b]`. -/
theorem algRemoveStrictPosRight_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B) {f : K[X]} (hf0 : f ≠ 0)
    (hfQM : f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) {b : K}
    (hGb : uniBasicClosedSet (G : Set K[X]) ⊆ Set.Iic b)
    (hInt : uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioi b = ∅ ∨
      ∃ (m : ℕ) (c d : Fin (m + 1) → K),
        IsOrderedIntervalFamily c d ∧ b < c 0 ∧
        uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioi b = unionIcc c d) :
    let res := algRemoveStrictPosRight f b
    let p' := f + res.2 * res.1
    p' ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) ∧
      (∀ x : K, b < x → p'.eval x < 0) ∧
      IsSumSq res.2 ∧
      (∀ x : K, x ≤ b → 0 < res.1.eval x) ∧
      p' ≠ 0 ∧
      p'.rootMultiplicity b = f.rootMultiplicity b ∧
      p'.derivSignLeft b = f.derivSignLeft b ∧
      p'.derivSignRight b = f.derivSignRight b ∧
      ∀ x : K, x ≤ b → 0 ≤ f.eval x → 0 ≤ p'.eval x := by
  classical
  let G' : Finset K[X] := G.image compNeg
  have hG'_mem : ∀ x : K, x ∈ uniBasicClosedSet (G' : Set K[X]) ↔
      -x ∈ uniBasicClosedSet (G : Set K[X]) := by
    intro x
    simp only [mem_uniBasicClosedSet_iff, Finset.mem_coe, G', Finset.mem_image]
    constructor
    · intro h g hg; simpa [eval_compNeg] using h (compNeg g) ⟨g, hg, rfl⟩
    · rintro h _ ⟨g, hg, rfl⟩; simpa [eval_compNeg] using h g hg
  have hbd' : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G' : Set K[X]), |x| ≤ B := by
    obtain ⟨B, hB⟩ := hbd
    exact ⟨B, fun x hx ↦ by simpa [abs_neg] using hB (-x) ((hG'_mem x).mp hx)⟩
  have hG'_le : uniBasicClosedSet (G' : Set K[X]) ⊆ Set.Ici (-b) := by
    intro x hx
    have hxb := hGb ((hG'_mem x).mp hx)
    simp only [Set.mem_Iic] at hxb
    simp only [Set.mem_Ici]
    linarith
  have hf'_ne : compNeg f ≠ 0 := compNeg_ne_zero_iff.mpr hf0
  have hf'_QM : compNeg f ∈ AddSubmonoid.quadraticModuleClosure (G' : Set K[X]) := by
    rw [show (G' : Set K[X]) = compNeg '' (G : Set K[X]) by simp [G']]
    exact compNeg_mem_quadraticModuleClosure_image hfQM
  have hInt' : uniBasicClosedSet ({compNeg f} : Set K[X]) ∩ Set.Iio (-b) = ∅ ∨
      ∃ (m : ℕ) (c' d' : Fin (m + 1) → K),
        IsOrderedIntervalFamily c' d' ∧ d' (Fin.last m) < -b ∧
        uniBasicClosedSet ({compNeg f} : Set K[X]) ∩ Set.Iio (-b) = unionIcc c' d' := by
    rcases hInt with hS_empty | ⟨m, c, d, ho, hbc0, hS_eq⟩
    · left
      ext x
      simp only [Set.mem_inter_iff, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq,
        eval_compNeg, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
      intro ⟨hx1, hx2⟩
      have hx' : -x ∈ uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioi b :=
        ⟨fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hx1,
          show b < -x by linarith⟩
      rw [hS_empty] at hx'
      exact hx'
    · right
      let c' : Fin (m + 1) → K := fun i ↦ -d (Fin.rev i)
      let d' : Fin (m + 1) → K := fun i ↦ -c (Fin.rev i)
      have ho' : IsOrderedIntervalFamily c' d' := by
        rw [isOrderedIntervalFamily_iff]
        have ho0 := isOrderedIntervalFamily_iff.mp ho
        refine ⟨fun i ↦ neg_le_neg (ho0.1 (Fin.rev i)), fun i j hij ↦ ?_⟩
        exact neg_lt_neg (ho0.2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij))
      have hd'b : d' (Fin.last m) < -b := by
        dsimp [d']; rw [Fin.rev_last]; exact neg_lt_neg hbc0
      refine ⟨m, c', d', ho', hd'b, ?_⟩
      ext x
      have hmem : x ∈ uniBasicClosedSet ({compNeg f} : Set K[X]) ∩ Set.Iio (-b) ↔
          -x ∈ uniBasicClosedSet ({f} : Set K[X]) ∩ Set.Ioi b := by
        simp only [Set.mem_inter_iff, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff,
          forall_eq, eval_compNeg, Set.mem_Iio, Set.mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
      rw [hmem, hS_eq, mem_unionIcc_iff, mem_unionIcc_iff]
      constructor
      · rintro ⟨i, hci, hdi⟩
        refine ⟨Fin.rev i, ?_, ?_⟩ <;> dsimp [c', d'] <;> rw [Fin.rev_rev] <;> linarith
      · rintro ⟨i, hci, hdi⟩
        refine ⟨Fin.rev i, ?_, ?_⟩ <;> dsimp [c', d'] at hci hdi <;> linarith
  obtain ⟨hpL_QM, hnegL, hssL, hhL, hneL, hrmL, hLL, hRL, hnnL⟩ :=
    algRemoveStrictPosLeft_spec hbd' hf'_ne hf'_QM hG'_le hInt'
  dsimp only [algRemoveStrictPosRight]
  set resL := algRemoveStrictPosLeft (compNeg f) (-b)
  have hp'_eq : f + compNeg resL.2 * compNeg resL.1 =
      compNeg (compNeg f + resL.2 * resL.1) := by
    conv_rhs => rw [← compNegRingHom_apply, map_add, map_mul]
    simp
  have hG_img : compNeg '' (G' : Set K[X]) = (G : Set K[X]) := by
    ext g
    simp only [Set.mem_image, Finset.mem_coe, G', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨h, hg, rfl⟩, rfl⟩; simpa [compNeg_compNeg] using hg
    · intro hg; exact ⟨compNeg g, ⟨g, hg, rfl⟩, compNeg_compNeg g⟩
  refine ⟨?_, ?_, IsSumSq.compNeg hssL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp'_eq, ← hG_img]
    exact compNeg_mem_quadraticModuleClosure_image hpL_QM
  · intro x hbx
    rw [hp'_eq, eval_compNeg]
    exact hnegL (-x) (by linarith)
  · intro x hxb
    rw [eval_compNeg]
    exact hhL (-x) (by linarith)
  · rw [hp'_eq]
    exact compNeg_ne_zero_iff.mpr hneL
  · rw [hp'_eq, ← neg_neg b, rootMultiplicity_compNeg, hrmL, rootMultiplicity_compNeg, neg_neg]
  · rw [hp'_eq, ← neg_neg b, derivSignLeft_compNeg, hRL, derivSignRight_compNeg, neg_neg]
  · rw [hp'_eq, ← neg_neg b, derivSignRight_compNeg, hLL, derivSignLeft_compNeg, neg_neg]
  · intro x hxb hfx
    rw [hp'_eq, eval_compNeg]
    exact hnnL (-x) (by linarith) (by simpa [eval_compNeg] using hfx)

end AlgRemoveStrictPosLeftRight

end Papers.arxiv_2605_18980

