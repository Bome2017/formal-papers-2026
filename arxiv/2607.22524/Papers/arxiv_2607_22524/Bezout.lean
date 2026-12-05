module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junye Ji, "Machine-Checked Arithmetic Bit
   Complexity of the Kannan-Bachem Smith Normal Form in Lean 4", arXiv:2607.22524,
   https://arxiv.org/abs/2607.22524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22524.BinarySize
public import Papers.arxiv_2607_22524.SignMagnitude

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded XGCD, Opaque Bezout Block, Reversible Steps, and Arithmetic Traces

Value-producing bounded extended GCD, the opaque bounded Bezout block, reversible elementary
row/column step matrices, and the designated arithmetic-leaf trace grammar for Junye Ji,
*Machine-Checked Arithmetic Bit Complexity of the Kannan--Bachem Smith Normal Form in Lean 4*
(`arXiv:2607.22524`), Sections 4.1, 6.1--6.3, and Appendix A.1.

## Main definitions

* `BoundedXgcdResult`, `boundedXgcdRun`: value-producing bounded XGCD with structural cost.
* `BoundedBezoutResult`, `boundedBezoutRun`: opaque bounded Bezout block returning `g, s, t, p, q`,
  mutually inverse `2 × 2` matrices, and path-sensitive cost `B_Bez(x, y)`.
* `bezoutRowStep`, `rowAddStep`, `rowScaleStep`, `permRowStep`: reversible elementary row steps.
* `ArithCharge`, `ArithCharge.cost`, `traceCost`: designated seven-leaf arithmetic trace grammar.

## Main results

* `boundedXgcdRun_spec`, `boundedXgcdRun_cost_le`: correctness, coefficient bounds, and `X(w)`.
* `boundedBezoutRun_spec`, `boundedBezoutRun_cost_le`: correctness, `2 × 2` mutual inverses,
  and `Scalar(w)` bound (`eq:scalarapp`).
* `bezoutRowStep_mul_apply`, `rowAddStep_mul_apply`, `rowScaleStep_mul_apply`,
  `permRowStep_mul_apply`: entry formulas for elementary row updates.
-/

public section

namespace Papers.arxiv_2607_22524

/-! ### Bounded XGCD (Section 6.1, Appendix A.1) -/

/-- Result of a bounded-XGCD run on `(x, y)`. -/
@[ext] structure BoundedXgcdResult where
  /-- Nonnegative greatest common divisor `g = gcd(x, y)`. -/
  gcd : ℤ
  /-- First Bezout coefficient `s`. -/
  coeffA : ℤ
  /-- Second Bezout coefficient `t`. -/
  coeffB : ℤ
  /-- Exact stored arithmetic cost `X(x, y)`. -/
  cost : ℕ

/-- Inner Euclidean loop accumulating exact sign-magnitude primitive costs on nonnegative
magnitudes `(r₀, r₁)`. -/
def boundedXgcdLoop (r₀ r₁ : ℕ) (s₀ t₀ s₁ t₁ : ℤ) (acc : ℕ) : ℕ × ℤ × ℤ × ℕ :=
  if hr₁ : r₁ = 0 then
    (r₀, s₀, t₀, acc + 1)
  else
    let cmp := magCmpRun (r₀ : ℤ) (r₁ : ℤ)
    let dm := signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)
    let q := dm.quot
    let r₂ := dm.rem.natAbs
    let ms := signMagnitudeMulRun q s₁
    let s₂ := signMagnitudeAddRun s₀ (-ms.val)
    let mt := signMagnitudeMulRun q t₁
    let t₂ := signMagnitudeAddRun t₀ (-mt.val)
    let stepCost := 1 + cmp.cost + dm.cost + ms.cost + s₂.cost + mt.cost + t₂.cost
    have hlt : r₂ < r₁ := by
      have hrem := (signMagnitudeDivModRun_val (r₀ : ℤ) (r₁ : ℤ)).2
      change dm.rem.natAbs < r₁
      rw [hrem]
      have hcast : ((r₀ : ℤ) % (r₁ : ℤ)).natAbs = r₀ % r₁ := by omega
      rw [hcast]
      exact Nat.mod_lt r₀ (Nat.pos_of_ne_zero hr₁)
    boundedXgcdLoop r₁ r₂ s₁ t₁ s₂.val t₂.val (acc + stepCost)
termination_by r₁

/-- Value-producing bounded-XGCD execution on `(x, y)` (Section 6.1, Appendix A.1). -/
def boundedXgcdRun (x y : ℤ) : BoundedXgcdResult :=
  let ux := normUnitVal x
  let uy := normUnitVal y
  if x = 0 && y = 0 then
    ⟨0, 0, 0, 3⟩
  else
    let loopRes := boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2
    let g := (loopRes.1 : ℤ)
    let s := ux * loopRes.2.1
    let t := uy * loopRes.2.2.1
    ⟨g, s, t, loopRes.2.2.2⟩

private theorem altern_step {s₀ s₁ : ℤ} {q : ℕ} (hss : s₀ * s₁ ≤ 0) :
    s₁ * (s₀ - (q : ℤ) * s₁) ≤ 0 ∧
    (s₀ - (q : ℤ) * s₁).natAbs = s₀.natAbs + q * s₁.natAbs := by
  rcases lt_trichotomy s₁ 0 with hs1 | rfl | hs1
  · have hs0 : 0 ≤ s₀ := by nlinarith
    have hq : 0 ≤ (q : ℤ) := Int.natCast_nonneg q
    have hs2 : 0 ≤ s₀ - (q : ℤ) * s₁ := by nlinarith
    constructor
    · nlinarith
    · have hcast : ((s₀ - (q : ℤ) * s₁).natAbs : ℤ) = ((s₀.natAbs + q * s₁.natAbs : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_nonneg hs2, abs_of_nonneg hs0, abs_of_neg hs1]
        ring
      exact Int.ofNat.inj hcast
  · simp
  · have hs0 : s₀ ≤ 0 := by nlinarith
    have hq : 0 ≤ (q : ℤ) := Int.natCast_nonneg q
    have hs2 : s₀ - (q : ℤ) * s₁ ≤ 0 := by nlinarith
    constructor
    · nlinarith
    · have hcast : ((s₀ - (q : ℤ) * s₁).natAbs : ℤ) = ((s₀.natAbs + q * s₁.natAbs : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_nonpos hs2, abs_of_nonpos hs0, abs_of_pos hs1]
        ring
      exact Int.ofNat.inj hcast

private theorem stepCost_le_euclid_add_red {w r₀ r₁ : ℕ} {s₀ t₀ s₁ t₁ : ℤ}
    (hr₀ : r₀.size ≤ w) (hr₁ : r₁.size ≤ w)
    (hs₀ : integerBitLength s₀ ≤ w) (hs₁ : integerBitLength s₁ ≤ w)
    (ht₀ : integerBitLength t₀ ≤ w) (ht₁ : integerBitLength t₁ ≤ w)
    (hqs : integerBitLength (((r₀ : ℤ) / (r₁ : ℤ)) * s₁) ≤ w)
    (hqt : integerBitLength (((r₀ : ℤ) / (r₁ : ℤ)) * t₁) ≤ w) :
    1 + (magCmpRun (r₀ : ℤ) (r₁ : ℤ)).cost +
      (signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)).cost +
      (signMagnitudeMulRun (signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)).quot s₁).cost +
      (signMagnitudeAddRun s₀
        (-(signMagnitudeMulRun (signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)).quot s₁).val)).cost +
      (signMagnitudeMulRun (signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)).quot t₁).cost +
      (signMagnitudeAddRun t₀
        (-(signMagnitudeMulRun (signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)).quot t₁).val)).cost ≤
      xgcdEuclidCost w + xgcdRedCost w := by
  set dm := signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)
  set q := dm.quot
  have hcmp : (magCmpRun (r₀ : ℤ) (r₁ : ℤ)).cost ≤ 2 * w + 1 := by
    have h := magCmpRun_cost_le (r₀ : ℤ) (r₁ : ℤ)
    rw [integerBitLength_natCast, integerBitLength_natCast] at h
    omega
  have hdm : dm.cost ≤ divCost w w := by
    have h := signMagnitudeDivModRun_cost_le (r₀ : ℤ) (r₁ : ℤ)
    rw [integerBitLength_natCast, integerBitLength_natCast] at h
    exact le_trans h (divCost_mono hr₀ hr₁)
  have hq_eq : q = (r₀ : ℤ) / (r₁ : ℤ) := (signMagnitudeDivModRun_val (r₀ : ℤ) (r₁ : ℤ)).1
  have hq_bl : integerBitLength q ≤ w := by
    rw [hq_eq]
    have h := integerBitLength_ediv_le (r₀ : ℤ) (r₁ : ℤ)
    rw [integerBitLength_natCast] at h
    exact le_trans h hr₀
  have hms_val : (signMagnitudeMulRun q s₁).val = ((r₀ : ℤ) / (r₁ : ℤ)) * s₁ := by
    rw [signMagnitudeMulRun_val, hq_eq]
  have hmt_val : (signMagnitudeMulRun q t₁).val = ((r₀ : ℤ) / (r₁ : ℤ)) * t₁ := by
    rw [signMagnitudeMulRun_val, hq_eq]
  have hcw : w + 1 ≤ xgcdCoeffWidth w := succ_le_xgcdCoeffWidth w
  have hrw : w + 2 ≤ xgcdRedWidth w := add_two_le_xgcdRedWidth w
  have hms : (signMagnitudeMulRun q s₁).cost ≤ mulCost (w + 1) (xgcdCoeffWidth w) :=
    le_trans (signMagnitudeMulRun_cost_le q s₁) (mulCost_mono (by omega) (by omega))
  have hs₂ : (signMagnitudeAddRun s₀ (-(signMagnitudeMulRun q s₁).val)).cost ≤
      addCost (xgcdCoeffWidth w) (w + 1 + xgcdCoeffWidth w) := by
    refine le_trans (signMagnitudeAddRun_cost_le s₀ (-(signMagnitudeMulRun q s₁).val)) ?_
    rw [integerBitLength_neg, hms_val]
    exact addCost_mono (by omega) (by omega)
  have hmt : (signMagnitudeMulRun q t₁).cost ≤ mulCost (xgcdRedWidth w + 1) w :=
    le_trans (signMagnitudeMulRun_cost_le q t₁) (mulCost_mono (by omega) ht₁)
  have ht₂ : (signMagnitudeAddRun t₀ (-(signMagnitudeMulRun q t₁).val)).cost ≤
      addCost (xgcdRedWidth w) (xgcdRedWidth w + 1 + w) := by
    refine le_trans (signMagnitudeAddRun_cost_le t₀ (-(signMagnitudeMulRun q t₁).val)) ?_
    rw [integerBitLength_neg, hmt_val]
    exact addCost_mono (by omega) (by omega)
  exact xgcd_step_le_euclid_add_red (by omega : 1 + (magCmpRun (r₀ : ℤ) (r₁ : ℤ)).cost ≤ 2 * w + 2)
    hdm hms hs₂ hmt ht₂

private theorem boundedXgcdLoop_spec (a b w : ℕ) (haw : a.size ≤ w) (hbw : b.size ≤ w)
    (hw1 : 1 ≤ w) :
    ∀ (r₀ r₁ : ℕ) (s₀ t₀ s₁ t₁ : ℤ) (acc : ℕ),
      r₀ ≤ max a b → r₁ ≤ max a b →
      s₀ * (a : ℤ) + t₀ * (b : ℤ) = (r₀ : ℤ) →
      s₁ * (a : ℤ) + t₁ * (b : ℤ) = (r₁ : ℤ) →
      Nat.gcd r₀ r₁ = Nat.gcd a b →
      s₀.natAbs * r₁ + s₁.natAbs * r₀ = b →
      t₀.natAbs * r₁ + t₁.natAbs * r₀ = a →
      s₀ * s₁ ≤ 0 → t₀ * t₁ ≤ 0 →
      s₀.natAbs ≤ max 1 b → t₀.natAbs ≤ max 1 a →
      s₁.natAbs ≤ max 1 b → t₁.natAbs ≤ max 1 a →
      (b ≠ 0 → s₀.natAbs ≤ b) → (a ≠ 0 → t₀.natAbs ≤ a) →
      (b ≠ 0 → s₁.natAbs ≤ b) → (a ≠ 0 → t₁.natAbs ≤ a) →
      let res := boundedXgcdLoop r₀ r₁ s₀ t₀ s₁ t₁ acc
      res.1 = Nat.gcd a b ∧
      res.2.1 * (a : ℤ) + res.2.2.1 * (b : ℤ) = (res.1 : ℤ) ∧
      res.2.1.natAbs ≤ max 1 b ∧
      res.2.2.1.natAbs ≤ max 1 a ∧
      (b ≠ 0 → res.2.1.natAbs ≤ b) ∧
      (a ≠ 0 → res.2.2.1.natAbs ≤ a) ∧
      res.2.2.2 ≤ acc + 1 +
        (r₀.size + r₁.size + if r₀ < r₁ then 1 else 0) * (xgcdEuclidCost w + xgcdRedCost w) := by
  intro r₀ r₁
  induction r₁ using Nat.strong_induction_on generalizing r₀ with
  | ind r₁ ih =>
    intro s₀ t₀ s₁ t₁ acc hr₀ hr₁ hlin₀ hlin₁ hgcd hsbal htbal hss htt
      hs₀m ht₀m hs₁m ht₁m hs₀b ht₀a hs₁b ht₁a
    rw [boundedXgcdLoop]
    by_cases h1 : r₁ = 0
    · simp only [h1, ↓reduceDIte]
      subst h1
      rw [Nat.gcd_zero_right] at hgcd
      refine ⟨hgcd, hlin₀, hs₀m, ht₀m, hs₀b, ht₀a, Nat.le_add_right _ _⟩
    · simp only [h1, ↓reduceDIte]
      have hr₁pos : 0 < r₁ := Nat.pos_of_ne_zero h1
      have hdm := signMagnitudeDivModRun_val (r₀ : ℤ) (r₁ : ℤ)
      set dm := signMagnitudeDivModRun (r₀ : ℤ) (r₁ : ℤ)
      set q := dm.quot
      set r₂ := dm.rem.natAbs
      have hq_eq : q = (r₀ : ℤ) / (r₁ : ℤ) := hdm.1
      have hrem_eq : dm.rem = (r₀ : ℤ) % (r₁ : ℤ) := hdm.2
      have hq_nat : q = ((r₀ / r₁ : ℕ) : ℤ) := by rw [hq_eq]; omega
      have hr₂_eq : r₂ = r₀ % r₁ := by
        change dm.rem.natAbs = r₀ % r₁
        rw [hrem_eq]; omega
      have hr₂_lt : r₂ < r₁ := by rw [hr₂_eq]; exact Nat.mod_lt r₀ hr₁pos
      have hms_val : (signMagnitudeMulRun q s₁).val = q * s₁ := signMagnitudeMulRun_val q s₁
      have hs₂_val : (signMagnitudeAddRun s₀ (-(signMagnitudeMulRun q s₁).val)).val =
          s₀ - q * s₁ := by
        rw [signMagnitudeAddRun_val, hms_val, sub_eq_add_neg]
      have hmt_val : (signMagnitudeMulRun q t₁).val = q * t₁ := signMagnitudeMulRun_val q t₁
      have ht₂_val : (signMagnitudeAddRun t₀ (-(signMagnitudeMulRun q t₁).val)).val =
          t₀ - q * t₁ := by
        rw [signMagnitudeAddRun_val, hmt_val, sub_eq_add_neg]
      have halts := altern_step (q := r₀ / r₁) hss
      have haltt := altern_step (q := r₀ / r₁) htt
      rw [← hq_nat] at halts haltt
      have hsbal' : s₁.natAbs * r₂ + (s₀ - q * s₁).natAbs * r₁ = b := by
        rw [halts.2, hr₂_eq]
        have hdiv : r₁ * (r₀ / r₁) + r₀ % r₁ = r₀ := Nat.div_add_mod r₀ r₁
        have hmul : s₁.natAbs * (r₀ % r₁) + (s₀.natAbs + r₀ / r₁ * s₁.natAbs) * r₁ =
            s₀.natAbs * r₁ + s₁.natAbs * (r₁ * (r₀ / r₁) + r₀ % r₁) := by ring
        rw [hmul, hdiv]
        exact hsbal
      have htbal' : t₁.natAbs * r₂ + (t₀ - q * t₁).natAbs * r₁ = a := by
        rw [haltt.2, hr₂_eq]
        have hdiv : r₁ * (r₀ / r₁) + r₀ % r₁ = r₀ := Nat.div_add_mod r₀ r₁
        have hmul : t₁.natAbs * (r₀ % r₁) + (t₀.natAbs + r₀ / r₁ * t₁.natAbs) * r₁ =
            t₀.natAbs * r₁ + t₁.natAbs * (r₁ * (r₀ / r₁) + r₀ % r₁) := by ring
        rw [hmul, hdiv]
        exact htbal
      have hs₂_le_b : (s₀ - q * s₁).natAbs ≤ b := by
        have h1' : (s₀ - q * s₁).natAbs * 1 ≤ (s₀ - q * s₁).natAbs * r₁ :=
          Nat.mul_le_mul_left _ hr₁pos
        omega
      have ht₂_le_a : (t₀ - q * t₁).natAbs ≤ a := by
        have h1' : (t₀ - q * t₁).natAbs * 1 ≤ (t₀ - q * t₁).natAbs * r₁ :=
          Nat.mul_le_mul_left _ hr₁pos
        omega
      have hlin₂ : (s₀ - q * s₁) * (a : ℤ) + (t₀ - q * t₁) * (b : ℤ) = (r₂ : ℤ) := by
        have hdiv : (r₁ : ℤ) * q + (r₂ : ℤ) = (r₀ : ℤ) := by
          rw [hq_nat, hr₂_eq]
          exact_mod_cast Nat.div_add_mod r₀ r₁
        calc (s₀ - q * s₁) * (a : ℤ) + (t₀ - q * t₁) * (b : ℤ)
            = (s₀ * (a : ℤ) + t₀ * (b : ℤ)) - q * (s₁ * (a : ℤ) + t₁ * (b : ℤ)) := by ring
          _ = (r₀ : ℤ) - q * (r₁ : ℤ) := by rw [hlin₀, hlin₁]
          _ = (r₂ : ℤ) := by linarith
      have hgcd' : Nat.gcd r₁ r₂ = Nat.gcd a b := by
        rw [hr₂_eq, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      have hmax_w : (max a b).size ≤ w := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact hbw
        · rw [max_eq_left hba]; exact haw
      have h1w : (1 : ℕ).size ≤ w := by simpa using hw1
      have hmax1a : (max 1 a).size ≤ w := by
        rcases le_total 1 a with h | h
        · rw [max_eq_right h]; exact haw
        · rw [max_eq_left h]; exact h1w
      have hmax1b : (max 1 b).size ≤ w := by
        rcases le_total 1 b with h | h
        · rw [max_eq_right h]; exact hbw
        · rw [max_eq_left h]; exact h1w
      have hstep := stepCost_le_euclid_add_red (w := w) (r₀ := r₀) (r₁ := r₁)
        (s₀ := s₀) (t₀ := t₀) (s₁ := s₁) (t₁ := t₁)
        (le_trans (Nat.size_le_size hr₀) hmax_w)
        (le_trans (Nat.size_le_size hr₁) hmax_w)
        (le_trans (Nat.size_le_size hs₀m) hmax1b)
        (le_trans (Nat.size_le_size hs₁m) hmax1b)
        (le_trans (Nat.size_le_size ht₀m) hmax1a)
        (le_trans (Nat.size_le_size ht₁m) hmax1a)
        (by
          rw [integerBitLength_eq_natAbs_size, ← hq_eq, Int.natAbs_mul, hq_nat, Int.natAbs_natCast]
          have hqle : r₀ / r₁ * s₁.natAbs ≤ b := by omega
          exact le_trans (Nat.size_le_size hqle) hbw)
        (by
          rw [integerBitLength_eq_natAbs_size, ← hq_eq, Int.natAbs_mul, hq_nat, Int.natAbs_natCast]
          have hqle : r₀ / r₁ * t₁.natAbs ≤ a := by omega
          exact le_trans (Nat.size_le_size hqle) haw)
      have hmeas : r₁.size + r₂.size + (if r₁ < r₂ then 1 else 0) + 1 ≤
          r₀.size + r₁.size + (if r₀ < r₁ then 1 else 0) := by
        have hnotlt : ¬ r₁ < r₂ := not_lt.mpr (le_of_lt hr₂_lt)
        simp only [hnotlt, ↓reduceIte, add_zero]
        by_cases hlt01 : r₀ < r₁
        · simp only [hlt01, ↓reduceIte]
          have hr2eq : r₂ = r₀ := by rw [hr₂_eq, Nat.mod_eq_of_lt hlt01]
          rw [hr2eq]
          omega
        · simp only [hlt01, ↓reduceIte, add_zero]
          have hge : r₁ ≤ r₀ := Nat.le_of_not_lt hlt01
          rcases Nat.eq_zero_or_pos r₂ with hr2z | hr2pos
          · rw [hr2z, Nat.size_zero]
            have hr0pos : 0 < r₀.size := Nat.size_pos.mpr (lt_of_lt_of_le hr₁pos hge)
            omega
          · have h2r2 : 2 * r₂ ≤ r₀ := by
              have hdiv := Nat.div_add_mod r₀ r₁
              have hq1 : 1 ≤ r₀ / r₁ := Nat.div_pos hge hr₁pos
              have hm1 : r₁ * 1 ≤ r₁ * (r₀ / r₁) := Nat.mul_le_mul_left r₁ hq1
              omega
            have hbridge := binary_size_bridge hr2pos h2r2
            omega
      have hrec := ih r₂ hr₂_lt r₁ s₁ t₁
        (signMagnitudeAddRun s₀ (-(signMagnitudeMulRun q s₁).val)).val
        (signMagnitudeAddRun t₀ (-(signMagnitudeMulRun q t₁).val)).val
        (acc + (1 + (magCmpRun (r₀ : ℤ) (r₁ : ℤ)).cost + dm.cost +
          (signMagnitudeMulRun q s₁).cost +
          (signMagnitudeAddRun s₀ (-(signMagnitudeMulRun q s₁).val)).cost +
          (signMagnitudeMulRun q t₁).cost +
          (signMagnitudeAddRun t₀ (-(signMagnitudeMulRun q t₁).val)).cost))
        hr₁ (le_trans (le_of_lt hr₂_lt) hr₁) hlin₁ (by rw [hs₂_val, ht₂_val]; exact hlin₂)
        hgcd' (by rw [hs₂_val]; exact hsbal') (by rw [ht₂_val]; exact htbal')
        (by rw [hs₂_val]; exact halts.1) (by rw [ht₂_val]; exact haltt.1)
        hs₁m ht₁m
        (by rw [hs₂_val]; exact le_trans hs₂_le_b (le_max_right 1 b))
        (by rw [ht₂_val]; exact le_trans ht₂_le_a (le_max_right 1 a))
        hs₁b ht₁a
        (by rw [hs₂_val]; intro _; exact hs₂_le_b)
        (by rw [ht₂_val]; intro _; exact ht₂_le_a)
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      set K := xgcdEuclidCost w + xgcdRedCost w
      set sc := 1 + (magCmpRun (r₀ : ℤ) (r₁ : ℤ)).cost + dm.cost +
        (signMagnitudeMulRun q s₁).cost +
        (signMagnitudeAddRun s₀ (-(signMagnitudeMulRun q s₁).val)).cost +
        (signMagnitudeMulRun q t₁).cost +
        (signMagnitudeAddRun t₀ (-(signMagnitudeMulRun q t₁).val)).cost
      have hsc : sc ≤ K := hstep
      have hmul : (r₁.size + r₂.size + (if r₁ < r₂ then 1 else 0) + 1) * K ≤
          (r₀.size + r₁.size + (if r₀ < r₁ then 1 else 0)) * K :=
        Nat.mul_le_mul_right K hmeas
      rw [Nat.succ_mul] at hmul
      have hcost : (boundedXgcdLoop r₁ r₂ s₁ t₁
          (signMagnitudeAddRun s₀ (-(signMagnitudeMulRun q s₁).val)).val
          (signMagnitudeAddRun t₀ (-(signMagnitudeMulRun q t₁).val)).val (acc + sc)).2.2.2 ≤
          acc + sc + 1 + (r₁.size + r₂.size + if r₁ < r₂ then 1 else 0) * K :=
        hrec.2.2.2.2.2.2
      calc _ ≤ acc + sc + 1 + (r₁.size + r₂.size + if r₁ < r₂ then 1 else 0) * K := hcost
        _ ≤ acc + K + 1 + (r₁.size + r₂.size + if r₁ < r₂ then 1 else 0) * K := by
            have := Nat.add_le_add_left hsc acc
            have := Nat.add_le_add_right this 1
            exact Nat.add_le_add_right this _
        _ = acc + 1 + ((r₁.size + r₂.size + if r₁ < r₂ then 1 else 0) * K + K) := by ring
        _ ≤ acc + 1 + (r₀.size + r₁.size + if r₀ < r₁ then 1 else 0) * K :=
            Nat.add_le_add_left hmul (acc + 1)

/-- Functional specification of `boundedXgcdRun x y`: computes `gcd(x, y) ≥ 0`, Bezout
identity `s * x + t * y = g`, divisibility, and bounded Bezout coefficients. -/
theorem boundedXgcdRun_spec (x y : ℤ) :
    let r := boundedXgcdRun x y
    0 ≤ r.gcd ∧
    r.gcd ∣ x ∧ r.gcd ∣ y ∧
    r.coeffA * x + r.coeffB * y = r.gcd ∧
    ((x ≠ 0 ∨ y ≠ 0) → 0 < r.gcd) ∧
    (x = 0 ∧ y = 0 → r.gcd = 0 ∧ r.coeffA = 0 ∧ r.coeffB = 0) ∧
    r.coeffA.natAbs ≤ max 1 y.natAbs ∧
    r.coeffB.natAbs ≤ max 1 x.natAbs ∧
    (y ≠ 0 → r.coeffA.natAbs ≤ y.natAbs) ∧
    (x ≠ 0 → r.coeffB.natAbs ≤ x.natAbs) := by
  unfold boundedXgcdRun
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    simp
  · have hcond : (x = 0 && y = 0) = false := by
      cases hx : decide (x = 0) <;> cases hy : decide (y = 0)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true hx, of_decide_eq_true hy⟩ hxy
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set w := max (integerBitLength x) (integerBitLength y)
    have hw1 : 1 ≤ w := by
      rcases not_and_or.mp hxy with hx | hy
      · have : 0 < integerBitLength x := Nat.size_pos.mpr (Int.natAbs_pos.mpr hx)
        omega
      · have : 0 < integerBitLength y := Nat.size_pos.mpr (Int.natAbs_pos.mpr hy)
        omega
    have hloop := boundedXgcdLoop_spec x.natAbs y.natAbs w (le_max_left _ _) (le_max_right _ _)
      hw1 x.natAbs y.natAbs 1 0 0 1 2 (le_max_left _ _) (le_max_right _ _)
      (by ring) (by ring) rfl (by ring) (by ring) (by omega) (by omega)
      (le_max_left _ _) (by omega) (by omega) (le_max_left _ _)
      (fun hb ↦ Nat.pos_of_ne_zero hb) (fun _ ↦ Nat.zero_le _)
      (fun _ ↦ Nat.zero_le _) (fun ha ↦ Nat.pos_of_ne_zero ha)
    have hgcd_pos : 0 < Nat.gcd x.natAbs y.natAbs := by
      rcases not_and_or.mp hxy with hx | hy
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hx)
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hy)
    have hux : (normUnitVal x).natAbs = 1 := by
      have h := congr_arg Int.natAbs (normUnitVal_mul_self x)
      rw [Int.natAbs_mul] at h
      exact Nat.eq_one_of_mul_eq_one_right h
    have huy : (normUnitVal y).natAbs = 1 := by
      have h := congr_arg Int.natAbs (normUnitVal_mul_self y)
      rw [Int.natAbs_mul] at h
      exact Nat.eq_one_of_mul_eq_one_right h
    refine ⟨Int.natCast_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hloop.1]
      exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · rw [hloop.1]
      exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    · calc (normUnitVal x * (boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).2.1) * x +
          (normUnitVal y * (boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).2.2.1) * y
          = (boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).2.1 * (normUnitVal x * x) +
            (boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).2.2.1 * (normUnitVal y * y) := by ring
        _ = (boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).2.1 * (x.natAbs : ℤ) +
            (boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).2.2.1 * (y.natAbs : ℤ) := by
              rw [normUnitVal_mul, normUnitVal_mul]
        _ = ((boundedXgcdLoop x.natAbs y.natAbs 1 0 0 1 2).1 : ℤ) := hloop.2.1
    · intro _
      rw [hloop.1]
      exact Int.natCast_pos.mpr hgcd_pos
    · intro h0; exact absurd h0 hxy
    · rw [Int.natAbs_mul, hux, one_mul]; exact hloop.2.2.1
    · rw [Int.natAbs_mul, huy, one_mul]; exact hloop.2.2.2.1
    · intro hy; rw [Int.natAbs_mul, hux, one_mul]
      exact hloop.2.2.2.2.1 (Int.natAbs_ne_zero.mpr hy)
    · intro hx; rw [Int.natAbs_mul, huy, one_mul]
      exact hloop.2.2.2.2.2.1 (Int.natAbs_ne_zero.mpr hx)

/-- Verified Appendix A.1 cost bound for bounded XGCD:
`(boundedXgcdRun x y).cost ≤ X(w)` whenever `bitlen(x) ≤ w` and `bitlen(y) ≤ w`. -/
theorem boundedXgcdRun_cost_le {x y : ℤ} {w : ℕ}
    (hx : integerBitLength x ≤ w) (hy : integerBitLength y ≤ w) :
    (boundedXgcdRun x y).cost ≤ xgcdBound w := by
  unfold boundedXgcdRun
  by_cases hxy : x = 0 ∧ y = 0
  · rcases hxy with ⟨rfl, rfl⟩
    simpa using three_le_xgcdBound w
  · have hcond : (x = 0 && y = 0) = false := by
      cases hx0 : decide (x = 0) <;> cases hy0 : decide (y = 0)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true hx0, of_decide_eq_true hy0⟩ hxy
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hw1 : 1 ≤ w := by
      rcases not_and_or.mp hxy with hx0 | hy0
      · have : 0 < integerBitLength x := Nat.size_pos.mpr (Int.natAbs_pos.mpr hx0)
        omega
      · have : 0 < integerBitLength y := Nat.size_pos.mpr (Int.natAbs_pos.mpr hy0)
        omega
    have hloop := boundedXgcdLoop_spec x.natAbs y.natAbs w hx hy hw1
      x.natAbs y.natAbs 1 0 0 1 2 (le_max_left _ _) (le_max_right _ _)
      (by ring) (by ring) rfl (by ring) (by ring) (by omega) (by omega)
      (le_max_left _ _) (by omega) (by omega) (le_max_left _ _)
      (fun hb ↦ Nat.pos_of_ne_zero hb) (fun _ ↦ Nat.zero_le _)
      (fun _ ↦ Nat.zero_le _) (fun ha ↦ Nat.pos_of_ne_zero ha)
    have hmeas : x.natAbs.size + y.natAbs.size + (if x.natAbs < y.natAbs then 1 else 0) ≤
        2 * w + 1 := by
      have hx' : x.natAbs.size ≤ w := hx
      have hy' : y.natAbs.size ≤ w := hy
      split_ifs <;> omega
    exact le_trans hloop.2.2.2.2.2.2 (xgcd_loop_le_xgcdBound hmeas)

/-! ### Opaque bounded Bezout block (Section 6.1) -/

/-- Result of an opaque bounded Bezout block run on `(x, y)` (Section 3.2, Section 6.1). -/
@[ext] structure BoundedBezoutResult where
  /-- Nonnegative gcd `g = gcd(x, y)`. -/
  gcd : ℤ
  /-- First Bezout coefficient `s`. -/
  coeffA : ℤ
  /-- Second Bezout coefficient `t`. -/
  coeffB : ℤ
  /-- Exact quotient `p = x / g` (or `1` when `g = 0`). -/
  quotA : ℤ
  /-- Exact quotient `q = y / g` (or `0` when `g = 0`). -/
  quotB : ℤ
  /-- Forward `2 × 2` unimodular row matrix `[[s, t], [-q, p]]` (or `I₂` when `g = 0`). -/
  fwdMat : Matrix (Fin 2) (Fin 2) ℤ
  /-- Inverse `2 × 2` unimodular row matrix `[[p, -t], [q, s]]` (or `I₂` when `g = 0`). -/
  invMat : Matrix (Fin 2) (Fin 2) ℤ
  /-- Path-sensitive stored block cost `B_Bez(x, y)` (`main.tex:517-521`). -/
  cost : ℕ

/-- Execute the opaque bounded Bezout block on `(x, y)` (Section 6.1): one bounded-XGCD run,
one gcd zero test, and when `g ≠ 0` two quotient/remainder runs. -/
def boundedBezoutRun (x y : ℤ) : BoundedBezoutResult :=
  let xg := boundedXgcdRun x y
  if xg.gcd = 0 then
    ⟨0, 1, 0, 1, 0, 1, 1, xg.cost + 1⟩
  else
    let qx := signMagnitudeDivModRun x xg.gcd
    let qy := signMagnitudeDivModRun y xg.gcd
    let p := qx.quot
    let q := qy.quot
    let s := xg.coeffA
    let t := xg.coeffB
    let fwd := Matrix.of fun i j : Fin 2 ↦
      match i.val, j.val with
      | 0, 0 => s
      | 0, 1 => t
      | 1, 0 => -q
      | _, _ => p
    let inv := Matrix.of fun i j : Fin 2 ↦
      match i.val, j.val with
      | 0, 0 => p
      | 0, 1 => -t
      | 1, 0 => q
      | _, _ => s
    ⟨xg.gcd, s, t, p, q, fwd, inv, xg.cost + 1 + qx.cost + qy.cost⟩

/-- Full functional specification of `boundedBezoutRun x y`: exact gcd, exact quotients,
`2 × 2` mutual inverse identities, elimination identities, and coefficient bounds. -/
theorem boundedBezoutRun_spec (x y : ℤ) :
    let r := boundedBezoutRun x y
    0 ≤ r.gcd ∧
    r.gcd ∣ x ∧ r.gcd ∣ y ∧
    ((x ≠ 0 ∨ y ≠ 0) → 0 < r.gcd) ∧
    r.fwdMat * r.invMat = 1 ∧
    r.invMat * r.fwdMat = 1 ∧
    r.fwdMat 0 0 * x + r.fwdMat 0 1 * y = r.gcd ∧
    r.fwdMat 1 0 * x + r.fwdMat 1 1 * y = 0 ∧
    (y ≠ 0 → (r.fwdMat 0 0).natAbs ≤ y.natAbs) ∧
    (x ≠ 0 → (r.fwdMat 0 1).natAbs ≤ x.natAbs) ∧
    (r.fwdMat 0 0).natAbs ≤ max 1 y.natAbs ∧
    (r.fwdMat 0 1).natAbs ≤ max 1 x.natAbs ∧
    (y = 0 → r.fwdMat 0 1 = 0) ∧
    (r.fwdMat 1 0).natAbs ≤ y.natAbs ∧
    (r.fwdMat 1 1).natAbs ≤ max 1 x.natAbs := by
  unfold boundedBezoutRun
  have hxg := boundedXgcdRun_spec x y
  set xg := boundedXgcdRun x y
  by_cases hg : xg.gcd = 0
  · simp only [hg, ↓reduceIte]
    have hx0 : x = 0 := by
      have := hxg.2.1; rw [hg] at this; exact zero_dvd_iff.mp this
    have hy0 : y = 0 := by
      have := hxg.2.2.1; rw [hg] at this; exact zero_dvd_iff.mp this
    subst hx0; subst hy0
    refine ⟨le_refl 0, dvd_refl 0, dvd_refl 0, by simp, Matrix.one_mul 1, Matrix.one_mul 1,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · simp only [hg, ↓reduceIte]
    have hqx := signMagnitudeDivModRun_val x xg.gcd
    have hqy := signMagnitudeDivModRun_val y xg.gcd
    have hpx : (x / xg.gcd) * xg.gcd = x := Int.ediv_mul_cancel hxg.2.1
    have hqy_eq : (y / xg.gcd) * xg.gcd = y := Int.ediv_mul_cancel hxg.2.2.1
    have hbez : xg.coeffA * (x / xg.gcd) + xg.coeffB * (y / xg.gcd) = 1 := by
      have hmul : (xg.coeffA * (x / xg.gcd) + xg.coeffB * (y / xg.gcd)) * xg.gcd =
          1 * xg.gcd := by
        calc (xg.coeffA * (x / xg.gcd) + xg.coeffB * (y / xg.gcd)) * xg.gcd
            = xg.coeffA * ((x / xg.gcd) * xg.gcd) + xg.coeffB * ((y / xg.gcd) * xg.gcd) := by ring
          _ = xg.coeffA * x + xg.coeffB * y := by rw [hpx, hqy_eq]
          _ = xg.gcd := hxg.2.2.2.1
          _ = 1 * xg.gcd := (one_mul _).symm
      exact Int.eq_of_mul_eq_mul_right hg hmul
    have hfinv :
        (Matrix.of fun i j : Fin 2 ↦
          match i.val, j.val with
          | 0, 0 => xg.coeffA | 0, 1 => xg.coeffB
          | 1, 0 => -(signMagnitudeDivModRun y xg.gcd).quot
          | _, _ => (signMagnitudeDivModRun x xg.gcd).quot) *
        (Matrix.of fun i j : Fin 2 ↦
          match i.val, j.val with
          | 0, 0 => (signMagnitudeDivModRun x xg.gcd).quot | 0, 1 => -xg.coeffB
          | 1, 0 => (signMagnitudeDivModRun y xg.gcd).quot | _, _ => xg.coeffA) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hqx.1, hqy.1] <;> linarith
    have hinvf :
        (Matrix.of fun i j : Fin 2 ↦
          match i.val, j.val with
          | 0, 0 => (signMagnitudeDivModRun x xg.gcd).quot | 0, 1 => -xg.coeffB
          | 1, 0 => (signMagnitudeDivModRun y xg.gcd).quot | _, _ => xg.coeffA) *
        (Matrix.of fun i j : Fin 2 ↦
          match i.val, j.val with
          | 0, 0 => xg.coeffA | 0, 1 => xg.coeffB
          | 1, 0 => -(signMagnitudeDivModRun y xg.gcd).quot
          | _, _ => (signMagnitudeDivModRun x xg.gcd).quot) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hqx.1, hqy.1] <;> linarith
    have helim1 : -(signMagnitudeDivModRun y xg.gcd).quot * x +
        (signMagnitudeDivModRun x xg.gcd).quot * y = 0 := by
      rw [hqx.1, hqy.1]
      have : -(y / xg.gcd) * ((x / xg.gcd) * xg.gcd) +
          (x / xg.gcd) * ((y / xg.gcd) * xg.gcd) = 0 := by ring
      rwa [hpx, hqy_eq] at this
    refine ⟨hxg.1, hxg.2.1, hxg.2.2.1, hxg.2.2.2.2.1, hfinv, hinvf, hxg.2.2.2.1, helim1,
      hxg.2.2.2.2.2.2.2.2.1, hxg.2.2.2.2.2.2.2.2.2,
      hxg.2.2.2.2.2.2.1, hxg.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro hy0
      subst hy0
      have hxne : x ≠ 0 := by
        intro hx0; subst hx0
        exact hg (hxg.2.2.2.2.2.1 ⟨rfl, rfl⟩).1
      change (boundedXgcdRun x 0).coeffB = 0
      simp [boundedXgcdRun, boundedXgcdLoop, hxne]
    · simp only [Matrix.of_apply, Fin.val_one, Fin.val_zero, Int.natAbs_neg, hqy.1]
      exact natAbs_ediv_le y xg.gcd
    · simp only [Matrix.of_apply, Fin.val_one, hqx.1]
      exact le_trans (natAbs_ediv_le x xg.gcd) (le_max_right 1 x.natAbs)

/-- Verified cost bound for `boundedBezoutRun x y`:
`B_Bez(x, y) ≤ Scalar(w)` whenever `bitlen(x) ≤ w` and `bitlen(y) ≤ w`. -/
theorem boundedBezoutRun_cost_le {x y : ℤ} {w : ℕ}
    (hx : integerBitLength x ≤ w) (hy : integerBitLength y ≤ w) :
    (boundedBezoutRun x y).cost ≤ scalarBound w := by
  unfold boundedBezoutRun
  have hxg_cost := boundedXgcdRun_cost_le hx hy
  have hxg_spec := boundedXgcdRun_spec x y
  set xg := boundedXgcdRun x y
  by_cases hg : xg.gcd = 0
  · simp only [hg, ↓reduceIte]
    exact le_trans (by omega : xg.cost + 1 ≤ xg.cost + 1 + 0 + 0)
      (bezout_cost_le_scalarBound hxg_cost (Nat.zero_le _) (Nat.zero_le _))
  · simp only [hg, ↓reduceIte]
    have hg_bl : integerBitLength xg.gcd ≤ w := by
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y ≠ 0 := by
          intro h; subst h; exact hg (hxg_spec.2.2.2.2.2.1 ⟨rfl, rfl⟩).1
        exact le_trans (integerBitLength_le_of_dvd hy0 hxg_spec.2.2.1) hy
      · exact le_trans (integerBitLength_le_of_dvd hx0 hxg_spec.2.1) hx
    have hqx := le_trans (signMagnitudeDivModRun_cost_le x xg.gcd) (divCost_mono hx hg_bl)
    have hqy := le_trans (signMagnitudeDivModRun_cost_le y xg.gcd) (divCost_mono hy hg_bl)
    exact bezout_cost_le_scalarBound hxg_cost hqx hqy

/-! ### Reversible elementary row and column transformations (Section 4.1) -/

private theorem sum_univ_eq_add_of_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (f : Fin n → ℤ) (hf : ∀ k : Fin n, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin n, f k = f i + f j :=
  Finset.sum_eq_add i j hij (fun k _ hk ↦ hf k hk.1 hk.2)
    (fun h ↦ absurd (Finset.mem_univ i) h)
    (fun h ↦ absurd (Finset.mem_univ j) h)

private theorem two_by_two_embed_mul {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (P Q : Matrix (Fin 2) (Fin 2) ℤ) (hPQ : P * Q = 1) :
    (Matrix.of fun a b : Fin n ↦
      if a = i ∧ b = i then P 0 0
      else if a = i ∧ b = j then P 0 1
      else if a = j ∧ b = i then P 1 0
      else if a = j ∧ b = j then P 1 1
      else if a = b then 1 else 0) *
    (Matrix.of fun a b : Fin n ↦
      if a = i ∧ b = i then Q 0 0
      else if a = i ∧ b = j then Q 0 1
      else if a = j ∧ b = i then Q 1 0
      else if a = j ∧ b = j then Q 1 1
      else if a = b then 1 else 0) = 1 := by
  have h00 : P 0 0 * Q 0 0 + P 0 1 * Q 1 0 = 1 := by
    have := congr_fun (congr_fun hPQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : P 0 0 * Q 0 1 + P 0 1 * Q 1 1 = 0 := by
    have := congr_fun (congr_fun hPQ 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : P 1 0 * Q 0 0 + P 1 1 * Q 1 0 = 0 := by
    have := congr_fun (congr_fun hPQ 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : P 1 0 * Q 0 1 + P 1 1 * Q 1 1 = 1 := by
    have := congr_fun (congr_fun hPQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  ext a b
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by
      simp [hai, hki, hkj, Ne.symm hki])]
    by_cases hbi : b = i
    · simp [hai, hbi, hij, Ne.symm hij, h00, Matrix.one_apply]
    · by_cases hbj : b = j
      · simp [hai, hbj, hij, Ne.symm hij, h01]
      · simp [hai, hbi, hbj, hij, Ne.symm hij, Ne.symm hbi, Ne.symm hbj]
  · by_cases haj : a = j
    · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by
        simp [haj, hki, hkj, Ne.symm hkj, Ne.symm hij])]
      by_cases hbi : b = i
      · simp [haj, hbi, hij, Ne.symm hij, h10]
      · by_cases hbj : b = j
        · simp [haj, hbj, hij, Ne.symm hij, h11, Matrix.one_apply]
        · simp [haj, hbi, hbj, hij, Ne.symm hij, Ne.symm hbi, Ne.symm hbj]
    · rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [hai, haj]
        · simp [hai, haj, hab]
      · intro k _ hka
        simp [hai, haj, Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Embed a `2 × 2` bounded Bezout run on distinct rows `i ≠ j` into a `ReversibleStep n`. -/
def bezoutRowStepOfRun {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (r : BoundedBezoutResult) (hf : r.fwdMat * r.invMat = 1) (hi : r.invMat * r.fwdMat = 1) :
    ReversibleStep n where
  fwd := Matrix.of fun a b : Fin n ↦
    if a = i ∧ b = i then r.fwdMat 0 0
    else if a = i ∧ b = j then r.fwdMat 0 1
    else if a = j ∧ b = i then r.fwdMat 1 0
    else if a = j ∧ b = j then r.fwdMat 1 1
    else if a = b then 1 else 0
  inv := Matrix.of fun a b : Fin n ↦
    if a = i ∧ b = i then r.invMat 0 0
    else if a = i ∧ b = j then r.invMat 0 1
    else if a = j ∧ b = i then r.invMat 1 0
    else if a = j ∧ b = j then r.invMat 1 1
    else if a = b then 1 else 0
  inv_mul := two_by_two_embed_mul i j hij r.invMat r.fwdMat hi
  mul_inv := two_by_two_embed_mul i j hij r.fwdMat r.invMat hf

/-- Embed `boundedBezoutRun x y` on distinct rows `i ≠ j` into a `ReversibleStep n`. -/
def bezoutRowStep {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x y : ℤ) : ReversibleStep n :=
  let r := boundedBezoutRun x y
  have h := boundedBezoutRun_spec x y
  bezoutRowStepOfRun i j hij r h.2.2.2.2.1 h.2.2.2.2.2.1

/-- Reversible row-addition shear adding `c` times row `j` to row `i` (`i ≠ j`). -/
def rowAddStep {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) : ReversibleStep n where
  fwd := Matrix.of fun a b : Fin n ↦
    if a = i ∧ b = j then c else if a = b then 1 else 0
  inv := Matrix.of fun a b : Fin n ↦
    if a = i ∧ b = j then -c else if a = b then 1 else 0
  inv_mul := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hai : a = i
    · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by simp [hai, hkj, Ne.symm hki])]
      by_cases hbi : b = i
      · simp [hai, hbi, hij, Ne.symm hij, Matrix.one_apply]
      · by_cases hbj : b = j
        · simp [hai, hbj, hij, Ne.symm hij]
        · simp [hai, hbj, hij, Ne.symm hij, Ne.symm hbi, Ne.symm hbj]
    · rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [hai]
        · simp [hai, hab]
      · intro k _ hka; simp [hai, Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  mul_inv := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hai : a = i
    · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by simp [hai, hkj, Ne.symm hki])]
      by_cases hbi : b = i
      · simp [hai, hbi, hij, Ne.symm hij, Matrix.one_apply]
      · by_cases hbj : b = j
        · simp [hai, hbj, hij, Ne.symm hij]
        · simp [hai, hbj, hij, Ne.symm hij, Ne.symm hbi, Ne.symm hbj]
    · rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp [hai]
        · simp [hai, hab]
      · intro k _ hka; simp [hai, Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Reversible row-scaling step multiplying row `i` by `u ∈ {1, -1}` (`u * u = 1`). -/
def rowScaleStep {n : ℕ} (i : Fin n) (u : ℤ) (hu : u * u = 1) : ReversibleStep n where
  fwd := Matrix.of fun a b : Fin n ↦
    if a = b then (if a = i then u else 1) else 0
  inv := Matrix.of fun a b : Fin n ↦
    if a = b then (if a = i then u else 1) else 0
  inv_mul := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; by_cases hai : a = i <;> simp [hai, hu]
      · simp [hab]
    · intro k _ hka; simp [Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  mul_inv := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; by_cases hai : a = i <;> simp [hai, hu]
      · simp [hab]
    · intro k _ hka; simp [Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Reversible permutation matrix step corresponding to `σ : Equiv.Perm (Fin n)`
(`(permRowStep σ).fwd * A` has row `i` equal to row `σ i` of `A`). -/
def permRowStep {n : ℕ} (σ : Equiv.Perm (Fin n)) : ReversibleStep n where
  fwd := Matrix.of fun a b : Fin n ↦ if σ a = b then 1 else 0
  inv := Matrix.of fun a b : Fin n ↦ if σ.symm a = b then 1 else 0
  inv_mul := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm a)]
    · simp only [Matrix.of_apply, ↓reduceIte, one_mul, Equiv.apply_symm_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_inv := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
    · simp only [Matrix.of_apply, ↓reduceIte, one_mul, Equiv.symm_apply_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Entry formula for multiplying on the left by `bezoutRowStepOfRun`. -/
theorem bezoutRowStepOfRun_mul_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (r : BoundedBezoutResult) (hf : r.fwdMat * r.invMat = 1) (hi : r.invMat * r.fwdMat = 1)
    (A : Matrix (Fin n) (Fin n) ℤ) (a c : Fin n) :
    ((bezoutRowStepOfRun i j hij r hf hi).fwd * A) a c =
      if a = i then r.fwdMat 0 0 * A i c + r.fwdMat 0 1 * A j c
      else if a = j then r.fwdMat 1 0 * A i c + r.fwdMat 1 1 * A j c
      else A a c := by
  dsimp only [bezoutRowStepOfRun]
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by simp [hai, hki, hkj, Ne.symm hki])]
    simp [hai, Ne.symm hij]
  · by_cases haj : a = j
    · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by
        simp [haj, hki, hkj, Ne.symm hkj, Ne.symm hij])]
      simp [haj, hij, Ne.symm hij]
    · rw [Finset.sum_eq_single a]
      · simp [hai, haj]
      · intro k _ hka; simp [hai, haj, Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Entry formula for multiplying on the left by `bezoutRowStep`. -/
theorem bezoutRowStep_mul_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (x y : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (a c : Fin n) :
    ((bezoutRowStep i j hij x y).fwd * A) a c =
      let r := boundedBezoutRun x y
      if a = i then r.fwdMat 0 0 * A i c + r.fwdMat 0 1 * A j c
      else if a = j then r.fwdMat 1 0 * A i c + r.fwdMat 1 1 * A j c
      else A a c :=
  bezoutRowStepOfRun_mul_apply i j hij (boundedBezoutRun x y)
    (boundedBezoutRun_spec x y).2.2.2.2.1 (boundedBezoutRun_spec x y).2.2.2.2.2.1 A a c

/-- Entry formula for multiplying on the left by `rowAddStep`. -/
theorem rowAddStep_mul_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) :
    ((rowAddStep i j hij c).fwd * A) a b =
      if a = i then A i b + c * A j b else A a b := by
  dsimp only [rowAddStep]
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · rw [sum_univ_eq_add_of_zero hij _ (fun k hki hkj ↦ by simp [hai, hkj, Ne.symm hki])]
    simp [hai, hij]
  · rw [Finset.sum_eq_single a]
    · simp [hai]
    · intro k _ hka; simp [hai, Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Entry formula for multiplying on the left by `rowScaleStep`. -/
theorem rowScaleStep_mul_apply {n : ℕ} (i : Fin n) (u : ℤ) (hu : u * u = 1)
    (A : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) :
    ((rowScaleStep i u hu).fwd * A) a b =
      if a = i then u * A i b else A a b := by
  dsimp only [rowScaleStep]
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · by_cases hai : a = i <;> simp [hai]
  · intro k _ hka; simp [Ne.symm hka]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Entry formula for multiplying on the left by `permRowStep σ`. -/
theorem permRowStep_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n) :
    ((permRowStep σ).fwd * A) a b = A (σ a) b := by
  dsimp only [permRowStep]
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entry bit-length bound for `permRowStep`: every entry is in `{0, 1}`, so width `≤ 1`. -/
theorem permRowStep_bitLength_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matrixBitLength (permRowStep σ).fwd ≤ 1 ∧ matrixBitLength (permRowStep σ).inv ≤ 1 := by
  constructor <;> rw [matrixBitLength_le_iff] <;> intro a b <;>
    dsimp only [permRowStep, Matrix.of_apply] <;> split_ifs <;> simp

/-! ### Designated arithmetic-leaf trace grammar (Section 6.1--6.3) -/

/-- Designated sign-magnitude arithmetic charge leaves (Table `tab:primitives`, Section 6.3).
Each leaf records its operands, its stored primitive run, and a proof that the run is exactly
the named primitive on those operands. -/
inductive ArithCharge where
  /-- Zero test on operand `x` (exact cost `1`). -/
  | zeroTest (x : ℤ)
  /-- Structural magnitude comparison on `(x, y)` (exact cost `run.cost`). -/
  | magCmp (x y : ℤ) (run : MagCmpResult) (hrun : run = magCmpRun x y)
  /-- Sign-magnitude addition on `(x, y)` (exact cost `run.cost`). -/
  | add (x y : ℤ) (run : AddResult) (hrun : run = signMagnitudeAddRun x y)
  /-- Sign-magnitude multiplication on `(x, y)` (exact cost `run.cost`). -/
  | mul (x y : ℤ) (run : MulResult) (hrun : run = signMagnitudeMulRun x y)
  /-- Sign-magnitude Euclidean quotient/remainder on `(x, y)` (exact cost `run.cost`). -/
  | divMod (x y : ℤ) (run : DivModResult) (hrun : run = signMagnitudeDivModRun x y)
  /-- Normalization unit on `x` (exact cost `1`). -/
  | normUnit (x : ℤ)
  /-- Opaque bounded Bezout block on `(x, y)` (exact path-sensitive cost `run.cost`). -/
  | bezoutBlock (x y : ℤ) (run : BoundedBezoutResult) (hrun : run = boundedBezoutRun x y)

/-- Exact stored arithmetic cost of a single charge leaf (Table `tab:primitives`). -/
def ArithCharge.cost : ArithCharge → ℕ
  | .zeroTest _ => 1
  | .magCmp _ _ run _ => run.cost
  | .add _ _ run _ => run.cost
  | .mul _ _ run _ => run.cost
  | .divMod _ _ run _ => run.cost
  | .normUnit _ => 1
  | .bezoutBlock _ _ run _ => run.cost

/-- Cost of a `zeroTest` leaf is `1`. -/
@[simp] theorem ArithCharge.cost_zeroTest (x : ℤ) : (ArithCharge.zeroTest x).cost = 1 := by rfl

/-- Cost of a `magCmp` leaf equals `run.cost`. -/
@[simp] theorem ArithCharge.cost_magCmp (x y : ℤ) (run : MagCmpResult) (h : run = magCmpRun x y) :
    (ArithCharge.magCmp x y run h).cost = run.cost := by rfl

/-- Cost of an `add` leaf equals `run.cost`. -/
@[simp] theorem ArithCharge.cost_add (x y : ℤ) (run : AddResult)
    (h : run = signMagnitudeAddRun x y) :
    (ArithCharge.add x y run h).cost = run.cost := by rfl

/-- Cost of a `mul` leaf equals `run.cost`. -/
@[simp] theorem ArithCharge.cost_mul (x y : ℤ) (run : MulResult)
    (h : run = signMagnitudeMulRun x y) :
    (ArithCharge.mul x y run h).cost = run.cost := by rfl

/-- Cost of a `divMod` leaf equals `run.cost`. -/
@[simp] theorem ArithCharge.cost_divMod (x y : ℤ) (run : DivModResult)
    (h : run = signMagnitudeDivModRun x y) :
    (ArithCharge.divMod x y run h).cost = run.cost := by rfl

/-- Cost of a `normUnit` leaf is `1`. -/
@[simp] theorem ArithCharge.cost_normUnit (x : ℤ) : (ArithCharge.normUnit x).cost = 1 := by rfl

/-- Cost of a `bezoutBlock` leaf equals `run.cost`. -/
@[simp] theorem ArithCharge.cost_bezoutBlock (x y : ℤ) (run : BoundedBezoutResult)
    (h : run = boundedBezoutRun x y) :
    (ArithCharge.bezoutBlock x y run h).cost = run.cost := by rfl

/-- Total arithmetic cost of a flat trace `T`, defined as the sum fold `\sum_{e \in T} cost(e)`
(Section 2.4, Proposition 6.1). -/
def traceCost (t : List ArithCharge) : ℕ :=
  t.foldl (fun acc e ↦ acc + e.cost) 0

private theorem foldl_add_cost (t : List ArithCharge) (init : ℕ) :
    t.foldl (fun acc e ↦ acc + e.cost) init = init + (t.map ArithCharge.cost).sum := by
  induction t generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- `traceCost` equals the sum of leaf costs `(t.map ArithCharge.cost).sum`. -/
theorem traceCost_eq_sum (t : List ArithCharge) :
    traceCost t = (t.map ArithCharge.cost).sum := by
  unfold traceCost
  simpa using foldl_add_cost t 0

/-- `traceCost [] = 0`. -/
@[simp] theorem traceCost_nil : traceCost [] = 0 := by
  simp [traceCost]

/-- `traceCost (e :: t) = e.cost + traceCost t`. -/
@[simp] theorem traceCost_cons (e : ArithCharge) (t : List ArithCharge) :
    traceCost (e :: t) = e.cost + traceCost t := by
  simp [traceCost_eq_sum]

/-- `traceCost (t₁ ++ t₂) = traceCost t₁ + traceCost t₂`. -/
@[simp] theorem traceCost_append (t₁ t₂ : List ArithCharge) :
    traceCost (t₁ ++ t₂) = traceCost t₁ + traceCost t₂ := by
  simp [traceCost_eq_sum]

/-- `traceCost` of a flattened list of traces equals the sum of component trace costs. -/
theorem traceCost_flatten (ts : List (List ArithCharge)) :
    traceCost ts.flatten = (ts.map traceCost).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

end Papers.arxiv_2607_22524

end
