module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-!
# `t`-Wise Independent Hash Families and Heavy-Hitter Binary Search

This module formalizes two algorithmic primitives used in Section 8 (`oracle-implications.tex`)
and Appendix C (`deferred_proofs.tex:75-100`) of `arXiv:2608.19158` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Fact (`cor:twise_hash`, `oracle-implications.tex:45-47`)**: an explicit `t`-wise independent
  family of Boolean functions `{0, 1}^m → {0, 1}` built on top of
  `Cslib.Probability.trinomialPolyHash` (`TrinomialField`), using at most `3 * t * max m 1` seed
  bits (`O(t m)`), fooling every degree-`t` Boolean function exactly, and equipped with a computable
  Horner bitwise evaluator (`trinomialHornerEval`).
* **Proposition (`prop:heavy_hitters`, `oracle-implications.tex:109-119`,
  `deferred_proofs.tex:75-100`)**: branch-and-prune heavy-hitter identification
  (`heavyHitterSearch`) given an interval-weight estimation oracle `est`, achieving both
  heavy-index recovery and no-heavy-index certification with failure probability at most `δ` using
  at most `(2 ⌈log₂ N⌉ + 1) · max(1, ⌊4 M / τ⌋)` oracle calls.

## Main definitions

* `Papers.arxiv_2608_19158.twiseHashDeg`, `twiseHashSeedBits`: field degree and seed bit-length
  of the explicit `t`-wise independent hash family.
* `Papers.arxiv_2608_19158.twiseFinHash`, `twiseBoolHash`: exact `t`-wise independent families
  into `Bool` on `Fin (2 ^ m)` and `Fin m → Bool`.
* `Papers.arxiv_2608_19158.trinomialHornerEval`: computable Horner bitwise evaluator matching
  `trinomialPolyEval`.
* `Papers.arxiv_2608_19158.intervalWeight`, `heavyHitterSearch`, `heavyHitterQueryBudget`:
  interval weight sum and branch-and-prune heavy-hitter finder.

## Main results

* `Papers.arxiv_2608_19158.twiseHashSeedBits_le`: seed bit-length is at most `3 * t * max m 1`.
* `Papers.arxiv_2608_19158.isKWiseIndependentHash_twiseFinHash`,
  `isKWiseIndependentHash_twiseBoolHash`: exact `t`-wise independence (`cor:twise_hash`).
* `Papers.arxiv_2608_19158.expect_twiseFinHash_eq_expect_of_mem_lowDegree`: exact expectation
  preservation for degree-`t` real functions on the Boolean cube.
* `Papers.arxiv_2608_19158.trinomialHornerEval_eq`: exact agreement between computable Horner
  evaluation and algebraic polynomial evaluation over `TrinomialField`.
* `Papers.arxiv_2608_19158.heavy_hitters`: full correctness and failure-probability guarantee
  (`prop:heavy_hitters`).
-/

public section

open scoped BigOperators ENNReal
open Finset Cslib Cslib.BitString Cslib.Probability

namespace Papers.arxiv_2608_19158

/-! ### Part A: `t`-Wise Independent Hash Families (`cor:twise_hash`) -/

/-- Binary bijection `Fin (2 ^ 1) ≃ Bool` mapping `0 ↦ false` and `1 ↦ true`. -/
private def finTwoEquivBool : Fin (2 ^ 1) ≃ Bool where
  toFun b := decide (b.val = 1)
  invFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv b := by
    fin_cases b <;> decide
  right_inv b := by
    cases b <;> decide

/-- Selected trinomial field degree `2 * 3 ^ s` for `m`-bit keys and `1`-bit outputs. -/
def twiseHashDeg (m : ℕ) : ℕ :=
  trinomialDeg (2 ^ m) 1

/-- Number of random seed bits used by the `t`-wise independent hash family on `m`-bit inputs. -/
def twiseHashSeedBits (m t : ℕ) : ℕ :=
  t * twiseHashDeg m

/-- Seed bit-length bound for `cor:twise_hash`: `t * deg ≤ 3 * t * max m 1` (`O(t m)` bits). -/
theorem twiseHashSeedBits_le (m t : ℕ) :
    twiseHashSeedBits m t ≤ 3 * t * max m 1 := by
  have hdeg : twiseHashDeg m ≤ 3 * max (Nat.clog 2 (max (2 ^ m) 2)) (max 1 1) :=
    trinomialDeg_le_three_mul (2 ^ m) 1
  have hclog : Nat.clog 2 (max (2 ^ m) 2) = max m 1 := by
    by_cases hm : m = 0
    · subst hm; decide
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm1
      rw [max_eq_left h2m, max_eq_left hm1, Nat.clog_pow 2 m one_lt_two]
  have hmax : max (max m 1) (max 1 1) = max m 1 := by simp
  rw [hclog, hmax] at hdeg
  unfold twiseHashSeedBits
  calc t * twiseHashDeg m ≤ t * (3 * max m 1) := Nat.mul_le_mul_left t hdeg
    _ = 3 * t * max m 1 := by ring

/-- Explicit `t`-wise independent Boolean hash family indexed by `Fin (2 ^ m)`. -/
noncomputable def twiseFinHash (m t : ℕ) :
    (Fin t → Fin (2 ^ twiseHashDeg m)) → Fin (2 ^ m) → Bool :=
  fun c u ↦
    finTwoEquivBool
      (trinomialPolyHash (trinomialStep (2 ^ m) 1) t (2 ^ m) 1 c u)

/-- Explicit `t`-wise independent Boolean hash family on `m`-bit strings `Fin m → Bool`. -/
noncomputable def twiseBoolHash (m t : ℕ) :
    (Fin t → Fin (2 ^ twiseHashDeg m)) → (Fin m → Bool) → Bool :=
  fun c x ↦ twiseFinHash m t c (BitString.equivFin m x)

/-- **`cor:twise_hash` (indexed form)**: `twiseFinHash m t` is an exact `t`-wise independent hash
family from `Fin (2 ^ m)` to `Bool`. -/
theorem isKWiseIndependentHash_twiseFinHash (m t : ℕ) :
    IsKWiseIndependentHash t (twiseFinHash m t) := by
  have hU : 2 ^ m ≤ 2 ^ (2 * 3 ^ trinomialStep (2 ^ m) 1) := le_two_pow_trinomialDeg (2 ^ m) 1
  have hM : 1 ≤ 2 * 3 ^ trinomialStep (2 ^ m) 1 := le_trinomialDeg (2 ^ m) 1
  exact (isKWiseIndependentHash_trinomialPolyHash hU hM).map_equiv finTwoEquivBool

/-- **`cor:twise_hash` (bit-string form)**: `twiseBoolHash m t` is an exact `t`-wise independent
hash family from `Fin m → Bool` to `Bool`. -/
theorem isKWiseIndependentHash_twiseBoolHash (m t : ℕ) :
    IsKWiseIndependentHash t (twiseBoolHash m t) :=
  (isKWiseIndependentHash_twiseFinHash m t).comp (BitString.equivFin m).injective

/-- **Exact fooling of degree-`t` real functions**: sampling `c` uniformly at random from the
`t`-wise independent family preserves the exact expectation of any `f ∈ lowDegree ℝ (Fin (2^m)) t`
(used in `claim:approx_expectation`, `oracle-implications.tex:62-65`). -/
theorem expect_twiseFinHash_eq_expect_of_mem_lowDegree {m t : ℕ}
    {f : (Fin (2 ^ m) → Bool) → ℝ} (hf : f ∈ lowDegree ℝ (Fin (2 ^ m)) t) :
    𝔼 c : Fin t → Fin (2 ^ twiseHashDeg m), f (twiseFinHash m t c) =
      𝔼 x : Fin (2 ^ m) → Bool, f x := by
  have hk : IsKWiseIndependent t
      ((PMF.uniformOfFintype (Fin t → Fin (2 ^ twiseHashDeg m))).map (twiseFinHash m t)) :=
    (isKWiseIndependentHash_twiseFinHash m t).isKWiseIndependent_map
  have hEq := hk.sum_mul_eq_expect_of_mem_lowDegree hf
  rw [← hEq]
  have hmap : ∀ x : Fin (2 ^ m) → Bool,
      (((PMF.uniformOfFintype (Fin t → Fin (2 ^ twiseHashDeg m))).map
          (twiseFinHash m t)) x).toReal =
        ((Finset.univ.filter fun c ↦ twiseFinHash m t c = x).card : ℝ) /
          (Fintype.card (Fin t → Fin (2 ^ twiseHashDeg m)) : ℝ) := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · have h1 : (∑ a : Fin t → Fin (2 ^ twiseHashDeg m),
            (@ite ℝ≥0∞ (x = twiseFinHash m t a) (Classical.propDecidable _)
              (PMF.uniformOfFintype (Fin t → Fin (2 ^ twiseHashDeg m)) a) 0).toReal) =
          ∑ c : Fin t → Fin (2 ^ twiseHashDeg m),
            if twiseFinHash m t c = x then
              ((Fintype.card (Fin t → Fin (2 ^ twiseHashDeg m)) : ℝ))⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : twiseFinHash m t c = x
        · rw [ite_eq_left hc.symm, ite_eq_left hc, PMF.uniformOfFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc, ENNReal.toReal_zero]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · intro c _
      split_ifs
      · rw [PMF.uniformOfFintype_apply]
        exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      · exact ENNReal.zero_ne_top
  have hfiber : ∑ x : Fin (2 ^ m) → Bool,
      (((PMF.uniformOfFintype (Fin t → Fin (2 ^ twiseHashDeg m))).map
          (twiseFinHash m t)) x).toReal * f x =
      𝔼 c : Fin t → Fin (2 ^ twiseHashDeg m), f (twiseFinHash m t c) := by
    simp_rw [hmap, div_mul_eq_mul_div, ← Finset.sum_div, Finset.expect_eq_sum_div_card,
      Finset.card_univ]
    congr 1
    have hgrp : ∀ x : Fin (2 ^ m) → Bool,
        ((Finset.univ.filter fun c ↦ twiseFinHash m t c = x).card : ℝ) * f x =
          ∑ c ∈ Finset.univ.filter (fun c ↦ twiseFinHash m t c = x),
            f (twiseFinHash m t c) := fun x ↦ by
      calc ((Finset.univ.filter fun c ↦ twiseFinHash m t c = x).card : ℝ) * f x
          = ∑ _c ∈ Finset.univ.filter (fun c ↦ twiseFinHash m t c = x), f x := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ c ∈ Finset.univ.filter (fun c ↦ twiseFinHash m t c = x),
              f (twiseFinHash m t c) :=
            Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
    simp_rw [hgrp]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  exact hfiber.symm

/-- Computable Horner bitwise evaluator for a polynomial over `TrinomialField s`, using only
bitwise XOR, carryless multiplication `Cslib.clmul`, and 4-limb reduction
`Cslib.reduceTrinomialCode`. -/
def trinomialHornerEval (s : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => c ^^^ reduceTrinomialCode s (clmul (trinomialHornerEval s cs x) x)

/-- Exact agreement between computable `trinomialHornerEval` and algebraic `trinomialPolyEval`
over `TrinomialField s`. -/
theorem trinomialHornerEval_eq (s k U : ℕ) (hU : U ≤ 2 ^ (2 * 3 ^ s))
    (c : Fin k → Fin (2 ^ (2 * 3 ^ s))) (u : Fin U) :
    trinomialHornerEval s (List.ofFn fun j : Fin k ↦ (c j).val) u.val =
      (trinomialPolyEval s k U c u).val := by
  let xF : TrinomialField s := AdjoinRoot.mk (trinomial s) (polyOfCode u.val)
  have hxF : (TrinomialField.equivFin s xF).val = u.val :=
    TrinomialField.val_equivFin_mk_polyOfCode s (lt_of_lt_of_le u.isLt hU)
  suffices h : ∀ (k : ℕ) (c : Fin k → Fin (2 ^ (2 * 3 ^ s))),
      trinomialHornerEval s (List.ofFn fun j : Fin k ↦ (c j).val) u.val =
        (TrinomialField.equivFin s
          (polynomialHash (fun j ↦ (TrinomialField.equivFin s).symm (c j)) xF)).val from
    h k c
  intro k
  induction k with
  | zero =>
    intro c
    simp only [List.ofFn_zero, trinomialHornerEval, polynomialHash, Finset.univ_eq_empty,
      Finset.sum_empty]
    have h0 : (0 : TrinomialField s) = AdjoinRoot.mk (trinomial s) (polyOfCode 0) := by simp
    rw [h0, TrinomialField.val_equivFin_mk_polyOfCode s (by positivity)]
  | succ k ih =>
    intro c
    rw [List.ofFn_succ, trinomialHornerEval, ih (fun j ↦ c j.succ)]
    set c0 : TrinomialField s := (TrinomialField.equivFin s).symm (c 0)
    set rest : TrinomialField s :=
      polynomialHash (fun j : Fin k ↦ (TrinomialField.equivFin s).symm (c j.succ)) xF
    have hc0 : (TrinomialField.equivFin s c0).val = (c 0).val := by
      simp [c0]
    have hsplit : polynomialHash (fun j : Fin (k + 1) ↦ (TrinomialField.equivFin s).symm (c j)) xF =
        c0 + rest * xF := by
      simp only [polynomialHash, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ, Finset.sum_mul, c0, rest, mul_assoc]
    rw [hsplit, TrinomialField.val_equivFin_add, TrinomialField.val_equivFin_mul, hc0, hxF]

/-- Computable bit-level evaluator for `twiseFinHash m t` (evaluating the low bit via
`trinomialHornerEval` in `t` Horner steps of `O(m^2)` bitwise operations). -/
theorem twiseFinHash_eq_horner (m t : ℕ)
    (c : Fin t → Fin (2 ^ twiseHashDeg m)) (u : Fin (2 ^ m)) :
    twiseFinHash m t c u =
      decide (trinomialHornerEval (trinomialStep (2 ^ m) 1)
        (List.ofFn fun j : Fin t ↦ (c j).val) u.val % 2 = 1) := by
  unfold twiseFinHash finTwoEquivBool
  simp only [Equiv.coe_fn_mk, trinomialPolyHash, pow_one]
  rw [trinomialHornerEval_eq (trinomialStep (2 ^ m) 1) t (2 ^ m)
    (le_two_pow_trinomialDeg (2 ^ m) 1) c u]

/-! ### Part B: Branch-and-Prune Heavy-Hitter Finder (`prop:heavy_hitters`) -/

/-- Sum of weights `W j` over the half-open index interval `[a, b) ∩ [0, N)`. -/
def intervalWeight {N : ℕ} (W : Fin N → ℝ) (a b : ℕ) : ℝ :=
  ∑ j : Fin N, if a ≤ j.val ∧ j.val < b then W j else 0

/-- Unfolding lemma for `intervalWeight`. -/
lemma intervalWeight_eq {N : ℕ} (W : Fin N → ℝ) (a b : ℕ) :
    intervalWeight W a b = ∑ j : Fin N, if a ≤ j.val ∧ j.val < b then W j else 0 := by
  rfl

lemma intervalWeight_singleton {N : ℕ} (W : Fin N → ℝ) (i : Fin N) :
    intervalWeight W i.val (i.val + 1) = W i := by
  unfold intervalWeight
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    rw [ite_eq_right (by omega)]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma le_intervalWeight_of_mem {N : ℕ} {W : Fin N → ℝ} (hW : ∀ j, 0 ≤ W j)
    {a b : ℕ} {i : Fin N} (ha : a ≤ i.val) (hb : i.val < b) :
    W i ≤ intervalWeight W a b := by
  unfold intervalWeight
  have hmem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  calc W i = (if a ≤ i.val ∧ i.val < b then W i else 0) := by simp [ha, hb]
    _ ≤ ∑ j : Fin N, if a ≤ j.val ∧ j.val < b then W j else 0 :=
      Finset.single_le_sum (f := fun j : Fin N ↦ if a ≤ j.val ∧ j.val < b then W j else 0)
        (fun j _ ↦ by split_ifs <;> [exact hW j; exact le_rfl]) hmem

/-- Split a half-open interval `(a, b)` into two halves if `b - a ≥ 2`, or keep it as a singleton
list if `b - a ≤ 1`. -/
def splitInterval (ab : ℕ × ℕ) : List (ℕ × ℕ) :=
  if ab.2 - ab.1 ≤ 1 then [ab]
  else
    let m := (ab.1 + ab.2) / 2
    [(ab.1, m), (m, ab.2)]

/-- Query an interval estimation oracle `est` independently on every interval in `xs`. -/
noncomputable def queryList (est : ℕ → ℕ → PMF ℝ) :
    List (ℕ × ℕ) → PMF (List ((ℕ × ℕ) × ℝ))
  | [] => PMF.pure []
  | ab :: rest =>
    (est ab.1 ab.2).bind fun w ↦
      (queryList est rest).map fun rs ↦ (ab, w) :: rs

/-- Threshold filter predicate for `heavyHitterStep`. -/
private noncomputable def isAboveHalfTau (τ : ℝ) (p : (ℕ × ℕ) × ℝ) : Bool :=
  @decide (τ / 2 < p.2) (Classical.propDecidable _)

private lemma isAboveHalfTau_eq_true (τ : ℝ) (p : (ℕ × ℕ) × ℝ) :
    isAboveHalfTau τ p = true ↔ τ / 2 < p.2 := by
  unfold isAboveHalfTau
  exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff

/-- Threshold filter predicate for `verifyLeaves`. -/
private noncomputable def isVerifiedLeaf (N : ℕ) (τ : ℝ) (p : (ℕ × ℕ) × ℝ) : Bool :=
  @decide (3 * τ / 4 ≤ p.2 ∧ p.1.1 < N) (Classical.propDecidable _)

private lemma isVerifiedLeaf_eq_true (N : ℕ) (τ : ℝ) (p : (ℕ × ℕ) × ℝ) :
    isVerifiedLeaf N τ p = true ↔ 3 * τ / 4 ≤ p.2 ∧ p.1.1 < N := by
  unfold isVerifiedLeaf
  exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff

/-- One branch-and-prune level: split all active intervals, estimate each child, retain those with
estimate strictly exceeding `τ / 2`, and cap the surviving list at `B` intervals. -/
noncomputable def heavyHitterStep (est : ℕ → ℕ → PMF ℝ) (τ : ℝ) (B : ℕ)
    (active : List (ℕ × ℕ)) : PMF (List (ℕ × ℕ)) :=
  (queryList est (active.flatMap splitInterval)).map fun res ↦
    ((res.filter (isAboveHalfTau τ)).map Prod.fst).take B

/-- Run `ℓ` levels of branch-and-prune starting from `active`. -/
noncomputable def heavyHitterLevels (est : ℕ → ℕ → PMF ℝ) (τ : ℝ) (B : ℕ) :
    ℕ → List (ℕ × ℕ) → PMF (List (ℕ × ℕ))
  | 0, active => PMF.pure active
  | ℓ + 1, active => (heavyHitterLevels est τ B ℓ active).bind (heavyHitterStep est τ B)

/-- Leaf verification step: estimate each surviving singleton interval and return the first index
with estimate `≥ 3 τ / 4`, or `none` if none passes. -/
noncomputable def verifyLeaves (N : ℕ) (est : ℕ → ℕ → PMF ℝ) (τ : ℝ)
    (leaves : List (ℕ × ℕ)) : PMF (Option (Fin N)) :=
  (queryList est leaves).map fun res ↦
    match res.find? (isVerifiedLeaf N τ) with
    | none => none
    | some p => if h : p.1.1 < N then some ⟨p.1.1, h⟩ else none

/-- **Branch-and-prune heavy-hitter algorithm** (`prop:heavy_hitters`,
`deferred_proofs.tex:79-91`): performs `L = ⌈log₂ N⌉` halving levels with branching cap
`B = max 1 ⌊4 M / τ⌋`, followed by leaf verification at threshold `3 τ / 4`. -/
noncomputable def heavyHitterSearch (N : ℕ) (est : ℕ → ℕ → PMF ℝ) (M τ : ℝ) :
    PMF (Option (Fin N)) :=
  let L := Nat.clog 2 N
  let B := max 1 (Nat.floor (4 * M / τ))
  (heavyHitterLevels est τ B L [(0, N)]).bind (verifyLeaves N est τ)

/-- Exact unconditional upper bound on the number of oracle calls made by `heavyHitterSearch`. -/
noncomputable def heavyHitterQueryBudget (N : ℕ) (M τ : ℝ) : ℕ :=
  (2 * Nat.clog 2 N + 1) * max 1 (Nat.floor (4 * M / τ))

/-! #### PMF Union-Bound and Interval-Packing Helpers -/

private lemma toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact tsum_le_tsum fun a ↦ Set.indicator_le_self s μ a

private lemma toOuterMeasure_bind_apply {α β : Type*} (μ : PMF α) (f : α → PMF β) (s : Set β) :
    (μ.bind f).toOuterMeasure s = ∑' a : α, μ a * (f a).toOuterMeasure s := by
  rw [PMF.toOuterMeasure_apply]
  have h1 : ∀ b : β, s.indicator (μ.bind f) b = ∑' a : α, μ a * s.indicator (f a) b := fun b ↦ by
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, PMF.bind_apply]
    · simp only [Set.indicator_of_notMem hb, mul_zero, tsum_zero]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]

private lemma toOuterMeasure_map_apply {α β : Type*} (μ : PMF α) (g : α → β) (s : Set β) :
    (μ.map g).toOuterMeasure s = μ.toOuterMeasure (g ⁻¹' s) := by
  rw [PMF.map, toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : g a ∈ s
  · have hp : (PMF.pure (g a)).toOuterMeasure s = 1 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_single (g a)]
      · simp [Set.indicator_of_mem ha]
      · intro b hb; by_cases hbs : b ∈ s <;> simp [Set.indicator, hbs, PMF.pure_apply, hb]
    rw [Function.comp_apply, hp, mul_one, Set.indicator_of_mem (show a ∈ g ⁻¹' s from ha)]
  · have hp : (PMF.pure (g a)).toOuterMeasure s = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro b
      by_cases hb : b = g a
      · subst hb; simp [Set.indicator_of_notMem ha]
      · by_cases hbs : b ∈ s <;> simp [Set.indicator, hbs, PMF.pure_apply, hb]
    rw [Function.comp_apply, hp, mul_zero, Set.indicator_of_notMem (show a ∉ g ⁻¹' s from ha)]

private lemma toOuterMeasure_bind_compl_le {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (P : α → Prop) (Q : β → Prop) {r₁ r₂ : ℝ≥0∞}
    (hp : μ.toOuterMeasure {a | ¬ P a} ≤ r₁)
    (hf : ∀ a, P a → (f a).toOuterMeasure {b | ¬ Q b} ≤ r₂) :
    (μ.bind f).toOuterMeasure {b | ¬ Q b} ≤ r₁ + r₂ := by
  rw [toOuterMeasure_bind_apply]
  have hpt : ∀ a : α, μ a * (f a).toOuterMeasure {b | ¬ Q b} ≤
      {a | ¬ P a}.indicator μ a + μ a * r₂ := fun a ↦ by
    by_cases ha : P a
    · calc μ a * (f a).toOuterMeasure {b | ¬ Q b}
          ≤ μ a * r₂ := by gcongr; exact hf a ha
        _ ≤ {a | ¬ P a}.indicator μ a + μ a * r₂ := le_add_self
    · calc μ a * (f a).toOuterMeasure {b | ¬ Q b}
          ≤ μ a * 1 := by gcongr; exact toOuterMeasure_le_one _ _
        _ = μ a := mul_one _
        _ = {a | ¬ P a}.indicator μ a := (Set.indicator_of_mem ha μ).symm
        _ ≤ {a | ¬ P a}.indicator μ a + μ a * r₂ := le_self_add
  calc ∑' a : α, μ a * (f a).toOuterMeasure {b | ¬ Q b}
      ≤ ∑' a : α, ({a | ¬ P a}.indicator μ a + μ a * r₂) := tsum_le_tsum hpt
    _ = (∑' a : α, {a | ¬ P a}.indicator μ a) + ∑' a : α, μ a * r₂ := tsum_add
    _ = μ.toOuterMeasure {a | ¬ P a} + (∑' a : α, μ a) * r₂ := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ = μ.toOuterMeasure {a | ¬ P a} + r₂ := by rw [μ.tsum_coe, one_mul]
    _ ≤ r₁ + r₂ := by gcongr

private lemma toOuterMeasure_queryList_bad_le {N : ℕ} {W : Fin N → ℝ}
    {est : ℕ → ℕ → PMF ℝ} {ε : ℝ} {γ : ℝ≥0∞}
    (hest : ∀ a b, a < b → b ≤ N →
      (est a b).toOuterMeasure {w | ε ≤ |w - intervalWeight W a b|} ≤ γ) :
    ∀ xs : List (ℕ × ℕ), (∀ ab ∈ xs, ab.1 < ab.2 ∧ ab.2 ≤ N) →
      (queryList est xs).toOuterMeasure
        {rs | ¬ (rs.map Prod.fst = xs ∧
          ∀ p ∈ rs, |p.2 - intervalWeight W p.1.1 p.1.2| < ε)} ≤
        (xs.length : ℝ≥0∞) * γ := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simp only [queryList, List.length_nil, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro rs
    by_cases hrs : rs = []
    · subst hrs; simp [Set.indicator]
    · simp [Set.indicator, PMF.pure_apply, hrs]
  | cons ab rest ih =>
    intro hvalid
    have hab := hvalid ab (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1 < x.2 ∧ x.2 ≤ N := fun x hx ↦
      hvalid x (List.mem_cons_of_mem ab hx)
    simp only [queryList, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hstep := toOuterMeasure_bind_compl_le (est ab.1 ab.2)
      (fun w ↦ (queryList est rest).map fun rs ↦ (ab, w) :: rs)
      (fun w ↦ |w - intervalWeight W ab.1 ab.2| < ε)
      (fun rs ↦ rs.map Prod.fst = ab :: rest ∧
        ∀ p ∈ rs, |p.2 - intervalWeight W p.1.1 p.1.2| < ε)
      (by
        convert hest ab.1 ab.2 hab.1 hab.2 using 2
        ext w; simp [not_lt])
      (fun w hw ↦ by
        rw [toOuterMeasure_map_apply]
        have hsub : ((fun rs ↦ (ab, w) :: rs) ⁻¹'
            {rs | ¬ (rs.map Prod.fst = ab :: rest ∧
              ∀ p ∈ rs, |p.2 - intervalWeight W p.1.1 p.1.2| < ε)}) ⊆
            {rs | ¬ (rs.map Prod.fst = rest ∧
              ∀ p ∈ rs, |p.2 - intervalWeight W p.1.1 p.1.2| < ε)} := by
          intro rs hrs ⟨hmap, hall⟩
          apply hrs
          refine ⟨by simp [hmap], ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hw
          · exact hall p hp'
        exact ((queryList est rest).toOuterMeasure.mono hsub).trans (ih hrest))
    exact hstep.trans (by rw [add_comm])

private lemma sum_intervalWeight_le_of_pairwise {N : ℕ} {W : Fin N → ℝ} (hW : ∀ j, 0 ≤ W j) :
    ∀ (xs : List (ℕ × ℕ)) (lb : ℕ),
      (∀ ab ∈ xs, lb ≤ ab.1 ∧ ab.1 ≤ ab.2) →
      xs.Pairwise (fun x y ↦ x.2 ≤ y.1) →
      (xs.map fun ab ↦ intervalWeight W ab.1 ab.2).sum ≤
        ∑ j : Fin N, if lb ≤ j.val then W j else 0 := by
  intro xs
  induction xs with
  | nil =>
    intro lb _ _
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hW j; exact le_rfl]
  | cons ab rest ih =>
    intro lb hbounds hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hhead, htail⟩ := hpw
    obtain ⟨hlb, hab⟩ := hbounds ab (List.mem_cons_self ..)
    have hrest_b : ∀ y ∈ rest, ab.2 ≤ y.1 ∧ y.1 ≤ y.2 := fun y hy ↦
      ⟨hhead y hy, (hbounds y (List.mem_cons_of_mem ab hy)).2⟩
    have hih := ih ab.2 hrest_b htail
    simp only [List.map_cons, List.sum_cons]
    calc intervalWeight W ab.1 ab.2 + (rest.map fun ab ↦ intervalWeight W ab.1 ab.2).sum
        ≤ intervalWeight W ab.1 ab.2 + ∑ j : Fin N, if ab.2 ≤ j.val then W j else 0 := by gcongr
      _ = ∑ j : Fin N, ((if ab.1 ≤ j.val ∧ j.val < ab.2 then W j else 0) +
            if ab.2 ≤ j.val then W j else 0) := by
          unfold intervalWeight; rw [Finset.sum_add_distrib]
      _ ≤ ∑ j : Fin N, if lb ≤ j.val then W j else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases h1 : ab.1 ≤ j.val ∧ j.val < ab.2
          · have h2 : ¬ ab.2 ≤ j.val := by omega
            have h3 : lb ≤ j.val := by omega
            simp [h1, h2, h3]
          · by_cases h2 : ab.2 ≤ j.val
            · have h3 : lb ≤ j.val := by omega
              simp [h1, h2, h3]
            · simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs <;> [exact hW j; exact le_rfl]

private lemma list_sum_gt_of_all_gt {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ l : List α, l ≠ [] → (∀ x ∈ l, c < f x) → (l.length : ℝ) * c < (l.map f).sum := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hall
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    have ha := hall a (List.mem_cons_self ..)
    by_cases hr : rest = []
    · subst hr; simp; linarith
    · have hrest := ih hr (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))
      linarith

private lemma length_splitInterval_le (ab : ℕ × ℕ) : (splitInterval ab).length ≤ 2 := by
  unfold splitInterval; split_ifs <;> simp

private lemma length_flatMap_splitInterval_le (xs : List (ℕ × ℕ)) :
    (xs.flatMap splitInterval).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons ab rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_splitInterval_le ab
    omega

private lemma pairwise_flatMap_splitInterval :
    ∀ xs : List (ℕ × ℕ),
      (∀ ab ∈ xs, ab.1 < ab.2) →
      xs.Pairwise (fun x y ↦ x.2 ≤ y.1) →
      (xs.flatMap splitInterval).Pairwise (fun x y ↦ x.2 ≤ y.1) := by
  intro xs
  induction xs with
  | nil => intro _ _; simp
  | cons ab rest ih =>
    intro hlt hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hhead, htail⟩ := hpw
    have hab := hlt ab (List.mem_cons_self ..)
    have hrest_lt : ∀ y ∈ rest, y.1 < y.2 := fun y hy ↦ hlt y (List.mem_cons_of_mem ab hy)
    have hmem_split : ∀ c ∈ splitInterval ab, ab.1 ≤ c.1 ∧ c.2 ≤ ab.2 := by
      intro c hc
      unfold splitInterval at hc
      split_ifs at hc with h1
      · rcases List.mem_singleton.mp hc with rfl; exact ⟨le_rfl, le_rfl⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨le_rfl, by omega⟩
        · rcases List.mem_singleton.mp hc' with rfl; exact ⟨by omega, le_rfl⟩
    have hmem_flat : ∀ y ∈ rest.flatMap splitInterval, ab.2 ≤ y.1 := by
      intro y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨z, hz, hyz⟩ := hy
      have hzb : ab.2 ≤ z.1 := hhead z hz
      unfold splitInterval at hyz
      split_ifs at hyz with h1
      · rcases List.mem_singleton.mp hyz with rfl; exact hzb
      · rcases List.mem_cons.mp hyz with rfl | hyz'
        · exact hzb
        · rcases List.mem_singleton.mp hyz' with rfl
          have := hrest_lt z hz
          omega
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hrest_lt htail, fun c hc y hy ↦ (hmem_split c hc).2.trans (hmem_flat y hy)⟩
    unfold splitInterval
    split_ifs with h1
    · simp
    · simp

private lemma splitInterval_props {ab : ℕ × ℕ} {N k : ℕ}
    (hlt : ab.1 < ab.2) (hb : ab.2 ≤ N) (hlen : ab.2 - ab.1 ≤ 2 ^ (k + 1)) :
    (∀ c ∈ splitInterval ab, c.1 < c.2 ∧ c.2 ≤ N ∧ c.2 - c.1 ≤ 2 ^ k) ∧
      ∀ idx : ℕ, ab.1 ≤ idx → idx < ab.2 →
        ∃ c ∈ splitInterval ab, c.1 ≤ idx ∧ idx < c.2 := by
  unfold splitInterval
  split_ifs with h1
  · constructor
    · intro c hc
      rcases List.mem_singleton.mp hc with rfl
      refine ⟨hlt, hb, ?_⟩
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
      omega
    · intro idx hlo hhi
      exact ⟨ab, List.mem_singleton_self ab, hlo, hhi⟩
  · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    constructor
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨by omega, by omega, by omega⟩
      · rcases List.mem_singleton.mp hc' with rfl
        exact ⟨by omega, hb, by omega⟩
    · intro idx hlo hhi
      by_cases hmid : idx < (ab.1 + ab.2) / 2
      · exact ⟨(ab.1, (ab.1 + ab.2) / 2), List.mem_cons_self .., hlo, hmid⟩
      · exact ⟨((ab.1 + ab.2) / 2, ab.2),
          List.mem_cons_of_mem _ (List.mem_singleton_self _), by omega, hhi⟩

/-- Level-`ℓ` structural invariant for branch-and-prune heavy-hitter search. -/
private def LevelInv {N : ℕ} (W : Fin N → ℝ) (M τ : ℝ) (L ℓ : ℕ)
    (active : List (ℕ × ℕ)) : Prop :=
  active.length ≤ max 1 (Nat.floor (4 * M / τ)) ∧
  (∀ ab ∈ active, ab.1 < ab.2 ∧ ab.2 ≤ N ∧ ab.2 - ab.1 ≤ 2 ^ (L - ℓ)) ∧
  active.Pairwise (fun x y ↦ x.2 ≤ y.1) ∧
  ∀ i : Fin N, τ ≤ W i → ∃ ab ∈ active, ab.1 ≤ i.val ∧ i.val < ab.2

private lemma heavyHitterStep_bad_le {N : ℕ} {W : Fin N → ℝ} (hW : ∀ j, 0 ≤ W j)
    {M τ : ℝ} (hsum : ∑ j : Fin N, W j ≤ M) (hτ : 0 < τ)
    {est : ℕ → ℕ → PMF ℝ} {γ : ℝ≥0∞}
    (hest : ∀ a b, a < b → b ≤ N →
      (est a b).toOuterMeasure {w | τ / 4 ≤ |w - intervalWeight W a b|} ≤ γ)
    {L ℓ : ℕ} (hℓ : ℓ < L) {active : List (ℕ × ℕ)}
    (hinv : LevelInv W M τ L ℓ active) :
    let B := max 1 (Nat.floor (4 * M / τ))
    (heavyHitterStep est τ B active).toOuterMeasure
      {nxt | ¬ LevelInv W M τ L (ℓ + 1) nxt} ≤ (2 * B : ℝ≥0∞) * γ := by
  intro B
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun j _ ↦ hW j).trans hsum
  obtain ⟨hlen, hprops, hpw, htrack⟩ := hinv
  let children := active.flatMap splitInterval
  have hchild_valid : ∀ c ∈ children, c.1 < c.2 ∧ c.2 ≤ N ∧ c.2 - c.1 ≤ 2 ^ (L - (ℓ + 1)) := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨ab, hab, hcab⟩ := hc
    obtain ⟨h1, h2, h3⟩ := hprops ab hab
    have hsub : L - ℓ = (L - (ℓ + 1)) + 1 := by omega
    rw [hsub] at h3
    exact (splitInterval_props h1 h2 h3).1 c hcab
  have hchild_pw : children.Pairwise (fun x y ↦ x.2 ≤ y.1) :=
    pairwise_flatMap_splitInterval active (fun ab hab ↦ (hprops ab hab).1) hpw
  have hchild_len : children.length ≤ 2 * B :=
    (length_flatMap_splitInterval_le active).trans (Nat.mul_le_mul_left 2 hlen)
  unfold heavyHitterStep
  rw [toOuterMeasure_map_apply]
  have hgood_imp : ∀ res : List ((ℕ × ℕ) × ℝ),
      res.map Prod.fst = children ∧
      (∀ p ∈ res, |p.2 - intervalWeight W p.1.1 p.1.2| < τ / 4) →
      LevelInv W M τ L (ℓ + 1) (((res.filter (isAboveHalfTau τ)).map Prod.fst).take B) := by
    intro res ⟨hmap, hgood⟩
    set kept := (res.filter (isAboveHalfTau τ)).map Prod.fst
    have hsub_kept : kept.Sublist children := by
      rw [← hmap]
      exact (List.filter_sublist).map Prod.fst
    have hkept_pw : kept.Pairwise (fun x y ↦ x.2 ≤ y.1) := hchild_pw.sublist hsub_kept
    have hkept_valid : ∀ c ∈ kept, c.1 < c.2 ∧ c.2 ≤ N ∧ c.2 - c.1 ≤ 2 ^ (L - (ℓ + 1)) :=
      fun c hc ↦ hchild_valid c (hsub_kept.subset hc)
    have hkept_wt : ∀ c ∈ kept, τ / 4 < intervalWeight W c.1 c.2 := by
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      rw [List.mem_filter] at hp
      have hgt : τ / 2 < p.2 := (isAboveHalfTau_eq_true τ p).mp hp.2
      have herr := (abs_lt.mp (hgood p hp.1)).2
      linarith
    have hkept_len : kept.length ≤ B := by
      by_cases hempty : kept = []
      · simp [hempty]
      · have hsum_gt : (kept.length : ℝ) * (τ / 4) <
            (kept.map fun c ↦ intervalWeight W c.1 c.2).sum :=
          list_sum_gt_of_all_gt (fun c ↦ intervalWeight W c.1 c.2) (τ / 4) kept hempty hkept_wt
        have hsum_le : (kept.map fun c ↦ intervalWeight W c.1 c.2).sum ≤ M := by
          calc (kept.map fun c ↦ intervalWeight W c.1 c.2).sum
              ≤ ∑ j : Fin N, if 0 ≤ j.val then W j else 0 :=
                sum_intervalWeight_le_of_pairwise hW kept 0
                  (fun c hc ↦ ⟨Nat.zero_le _, (hkept_valid c hc).1.le⟩) hkept_pw
            _ = ∑ j : Fin N, W j := by simp
            _ ≤ M := hsum
        have hlt_real : (kept.length : ℝ) < 4 * M / τ := by
          rw [lt_div_iff₀ hτ]
          linarith
        have hle_floor : kept.length ≤ Nat.floor (4 * M / τ) :=
          (Nat.le_floor_iff (by positivity : 0 ≤ 4 * M / τ)).mpr hlt_real.le
        exact hle_floor.trans (le_max_right 1 _)
    have htake : kept.take B = kept := List.take_of_length_le hkept_len
    rw [htake]
    refine ⟨hkept_len, hkept_valid, hkept_pw, ?_⟩
    intro i hi
    obtain ⟨ab, hab, hlo, hhi⟩ := htrack i hi
    obtain ⟨h1, h2, h3⟩ := hprops ab hab
    have hsub : L - ℓ = (L - (ℓ + 1)) + 1 := by omega
    rw [hsub] at h3
    obtain ⟨c, hcab, hclo, hchi⟩ := (splitInterval_props h1 h2 h3).2 i.val hlo hhi
    have hc_child : c ∈ children := List.mem_flatMap.mpr ⟨ab, hab, hcab⟩
    rw [← hmap, List.mem_map] at hc_child
    obtain ⟨p, hp, rfl⟩ := hc_child
    have hwi : τ ≤ intervalWeight W p.1.1 p.1.2 :=
      hi.trans (le_intervalWeight_of_mem hW hclo hchi)
    have herr := (abs_lt.mp (hgood p hp)).1
    have hgt : τ / 2 < p.2 := by linarith
    refine ⟨p.1, List.mem_map.mpr ⟨p, List.mem_filter.mpr
      ⟨hp, (isAboveHalfTau_eq_true τ p).mpr hgt⟩, rfl⟩, hclo, hchi⟩
  calc (queryList est children).toOuterMeasure
        ((fun res ↦ ((res.filter (isAboveHalfTau τ)).map Prod.fst).take B) ⁻¹'
          {nxt | ¬ LevelInv W M τ L (ℓ + 1) nxt})
      ≤ (queryList est children).toOuterMeasure
          {res | ¬ (res.map Prod.fst = children ∧
            ∀ p ∈ res, |p.2 - intervalWeight W p.1.1 p.1.2| < τ / 4)} :=
        (queryList est children).toOuterMeasure.mono fun res hbad hgood ↦ hbad (hgood_imp res hgood)
    _ ≤ (children.length : ℝ≥0∞) * γ :=
        toOuterMeasure_queryList_bad_le hest children
          (fun c hc ↦ ⟨(hchild_valid c hc).1, (hchild_valid c hc).2.1⟩)
    _ ≤ (2 * B : ℝ≥0∞) * γ := by
        have hcast : (children.length : ℝ≥0∞) ≤ (2 * B : ℝ≥0∞) := by
          exact_mod_cast hchild_len
        gcongr

/-- **Proposition (`prop:heavy_hitters`, `oracle-implications.tex:109-119`,
`deferred_proofs.tex:75-100`)**: given weights `W : Fin N → ℝ` (`N ≥ 1`) with `0 ≤ W j` and
`∑ j, W j ≤ M`, threshold `τ > 0`, failure probability `δ > 0`, and an interval estimation oracle
`est` with error `< τ / 4` except with probability `≤ γ := δ / ((2 ⌈log₂ N⌉ + 1) · max(1, ⌊4M/τ⌋))`,
`heavyHitterSearch N est M τ` satisfies both:
(i) if `∃ i*, τ ≤ W i*`, it returns `some i` with `τ / 2 ≤ W i` with probability `≥ 1 - δ`;
(ii) if `∀ i, W i < τ / 2`, it returns `none` with probability `≥ 1 - δ`. -/
theorem heavy_hitters {N : ℕ} (hN : 1 ≤ N) {W : Fin N → ℝ} (hW : ∀ j, 0 ≤ W j)
    {M τ δ : ℝ} (hsum : ∑ j : Fin N, W j ≤ M) (hτ : 0 < τ)
    (est : ℕ → ℕ → PMF ℝ)
    (hest : ∀ a b, a < b → b ≤ N →
      (est a b).toOuterMeasure {w | τ / 4 ≤ |w - intervalWeight W a b|} ≤
        ENNReal.ofReal (δ / (heavyHitterQueryBudget N M τ : ℝ))) :
    let out := heavyHitterSearch N est M τ
    ((∃ i : Fin N, τ ≤ W i) →
      out.toOuterMeasure {o | ¬ ∃ i : Fin N, o = some i ∧ τ / 2 ≤ W i} ≤ ENNReal.ofReal δ) ∧
    ((∀ i : Fin N, W i < τ / 2) →
      out.toOuterMeasure {o | o ≠ none} ≤ ENNReal.ofReal δ) := by
  intro out
  set L := Nat.clog 2 N
  set B := max 1 (Nat.floor (4 * M / τ))
  set γ : ℝ≥0∞ := ENNReal.ofReal (δ / (heavyHitterQueryBudget N M τ : ℝ))
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hbudget_eq : heavyHitterQueryBudget N M τ = (2 * L + 1) * B := rfl
  have hbudget_pos : (0 : ℝ) < (heavyHitterQueryBudget N M τ : ℝ) := by
    rw [hbudget_eq]; exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) hB_pos)
  -- Level-by-level induction up to `L`.
  have hlevels : ∀ ℓ : ℕ, ℓ ≤ L →
      (heavyHitterLevels est τ B ℓ [(0, N)]).toOuterMeasure
        {active | ¬ LevelInv W M τ L ℓ active} ≤ ((2 * B * ℓ : ℕ) : ℝ≥0∞) * γ := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      simp only [heavyHitterLevels, mul_zero, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
      have hinv0 : LevelInv W M τ L 0 [(0, N)] := by
        refine ⟨le_max_left 1 _, ?_, by simp, ?_⟩
        · intro ab hab
          rcases List.mem_singleton.mp hab with rfl
          refine ⟨hN, le_rfl, ?_⟩
          simpa using Nat.le_pow_clog one_lt_two N
        · intro i _
          exact ⟨(0, N), List.mem_singleton_self _, Nat.zero_le _, i.isLt⟩
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro a
      by_cases ha : a = [(0, N)]
      · subst ha; simp [Set.indicator, hinv0]
      · simp [Set.indicator, PMF.pure_apply, ha]
    | succ ℓ ih =>
      intro hℓ
      have hstep := toOuterMeasure_bind_compl_le
        (heavyHitterLevels est τ B ℓ [(0, N)]) (heavyHitterStep est τ B)
        (LevelInv W M τ L ℓ) (LevelInv W M τ L (ℓ + 1))
        (ih (Nat.le_of_succ_le hℓ))
        (fun active hinv ↦ heavyHitterStep_bad_le hW hsum hτ hest hℓ hinv)
      calc (heavyHitterLevels est τ B (ℓ + 1) [(0, N)]).toOuterMeasure
            {active | ¬ LevelInv W M τ L (ℓ + 1) active}
          ≤ ((2 * B * ℓ : ℕ) : ℝ≥0∞) * γ + (2 * B : ℝ≥0∞) * γ := hstep
        _ = ((2 * B * (ℓ + 1) : ℕ) : ℝ≥0∞) * γ := by
          rw [← add_mul]; congr 1; push_cast; ring
  -- Combine level failure with leaf verification failure.
  have hbudget_mul : (((2 * B * L : ℕ) : ℝ≥0∞) * γ) + (B : ℝ≥0∞) * γ ≤ ENNReal.ofReal δ := by
    have hsum_coeff : (((2 * B * L : ℕ) : ℝ≥0∞) + (B : ℝ≥0∞)) =
        (heavyHitterQueryBudget N M τ : ℝ≥0∞) := by
      rw [hbudget_eq]; push_cast; ring
    rw [← add_mul, hsum_coeff]
    have hnat : (heavyHitterQueryBudget N M τ : ℝ≥0∞) =
        ENNReal.ofReal (heavyHitterQueryBudget N M τ : ℝ) := (ENNReal.ofReal_natCast _).symm
    rw [hnat, ← ENNReal.ofReal_mul hbudget_pos.le, mul_div_cancel₀ _ hbudget_pos.ne']
  -- Leaf-verification bound for both cases (i) and (ii).
  have hleaf_case1 : (∃ i : Fin N, τ ≤ W i) →
      ∀ leaves : List (ℕ × ℕ), LevelInv W M τ L L leaves →
      (verifyLeaves N est τ leaves).toOuterMeasure
        {o | ¬ ∃ i : Fin N, o = some i ∧ τ / 2 ≤ W i} ≤ (B : ℝ≥0∞) * γ := by
    rintro ⟨iStar, hiStar⟩ leaves ⟨hlen, hprops, _, htrack⟩
    unfold verifyLeaves
    rw [toOuterMeasure_map_apply]
    have hgood_imp : ∀ res : List ((ℕ × ℕ) × ℝ),
        res.map Prod.fst = leaves ∧
        (∀ p ∈ res, |p.2 - intervalWeight W p.1.1 p.1.2| < τ / 4) →
        ∃ i : Fin N,
          (match res.find? (isVerifiedLeaf N τ) with
            | none => none
            | some p => if h : p.1.1 < N then some ⟨p.1.1, h⟩ else none) = some i ∧
          τ / 2 ≤ W i := by
      intro res ⟨hmap, hgood⟩
      have hsingle : ∀ ab ∈ leaves, ab.2 = ab.1 + 1 ∧ ab.1 < N := fun ab hab ↦ by
        obtain ⟨h1, h2, h3⟩ := hprops ab hab
        simp only [Nat.sub_self, pow_zero] at h3
        omega
      obtain ⟨ab, hab, hlo, hhi⟩ := htrack iStar hiStar
      have hab_eq := hsingle ab hab
      have hab_fst : ab.1 = iStar.val := by omega
      have hab_mem : ab ∈ res.map Prod.fst := by rwa [hmap]
      rw [List.mem_map] at hab_mem
      obtain ⟨pStar, hpStar, hpStar_fst⟩ := hab_mem
      have hpStar_wt : intervalWeight W pStar.1.1 pStar.1.2 = W iStar := by
        rw [hpStar_fst, hab_eq.1, hab_fst]; exact intervalWeight_singleton W iStar
      have hpStar_pass : isVerifiedLeaf N τ pStar = true := by
        have herr := (abs_lt.mp (hgood pStar hpStar)).1
        rw [hpStar_wt] at herr
        exact (isVerifiedLeaf_eq_true N τ pStar).mpr ⟨by linarith,
          by rw [hpStar_fst]; exact hab_eq.2⟩
      cases hfind : res.find? (isVerifiedLeaf N τ) with
      | none =>
        have := List.find?_eq_none.mp hfind pStar hpStar
        exact absurd hpStar_pass this
      | some p =>
        have hp_mem := List.mem_of_find?_eq_some hfind
        have hp_dec := List.find?_some hfind
        have hp_pred := (isVerifiedLeaf_eq_true N τ p).mp hp_dec
        have hp_leaf : p.1 ∈ leaves := by
          rw [← hmap]; exact List.mem_map.mpr ⟨p, hp_mem, rfl⟩
        have hp_single := hsingle p.1 hp_leaf
        have hp_wt : intervalWeight W p.1.1 p.1.2 = W ⟨p.1.1, hp_pred.2⟩ := by
          rw [hp_single.1]; exact intervalWeight_singleton W ⟨p.1.1, hp_pred.2⟩
        have herr := (abs_lt.mp (hgood p hp_mem)).2
        rw [hp_wt] at herr
        refine ⟨⟨p.1.1, hp_pred.2⟩, by simp [hp_pred.2], by linarith⟩
    calc (queryList est leaves).toOuterMeasure
          ((fun res ↦ match res.find? (isVerifiedLeaf N τ) with
              | none => none
              | some p => if h : p.1.1 < N then some ⟨p.1.1, h⟩ else none) ⁻¹'
            {o | ¬ ∃ i : Fin N, o = some i ∧ τ / 2 ≤ W i})
        ≤ (queryList est leaves).toOuterMeasure
            {res | ¬ (res.map Prod.fst = leaves ∧
              ∀ p ∈ res, |p.2 - intervalWeight W p.1.1 p.1.2| < τ / 4)} :=
          (queryList est leaves).toOuterMeasure.mono fun res hbad hgood ↦ hbad (hgood_imp res hgood)
      _ ≤ (leaves.length : ℝ≥0∞) * γ :=
          toOuterMeasure_queryList_bad_le hest leaves
            (fun ab hab ↦ ⟨(hprops ab hab).1, (hprops ab hab).2.1⟩)
      _ ≤ (B : ℝ≥0∞) * γ := by gcongr
  have hleaf_case2 : (∀ i : Fin N, W i < τ / 2) →
      ∀ leaves : List (ℕ × ℕ), LevelInv W M τ L L leaves →
      (verifyLeaves N est τ leaves).toOuterMeasure {o | o ≠ none} ≤ (B : ℝ≥0∞) * γ := by
    intro hsmall leaves ⟨hlen, hprops, _, _⟩
    unfold verifyLeaves
    rw [toOuterMeasure_map_apply]
    have hgood_imp : ∀ res : List ((ℕ × ℕ) × ℝ),
        res.map Prod.fst = leaves ∧
        (∀ p ∈ res, |p.2 - intervalWeight W p.1.1 p.1.2| < τ / 4) →
        (match res.find? (isVerifiedLeaf N τ) with
          | none => none
          | some p => if h : p.1.1 < N then some (⟨p.1.1, h⟩ : Fin N) else none) = none := by
      intro res ⟨hmap, hgood⟩
      have hnone : res.find? (isVerifiedLeaf N τ) = none := by
        rw [List.find?_eq_none]
        intro p hp hdec
        have hp_pred := (isVerifiedLeaf_eq_true N τ p).mp hdec
        have hp_leaf : p.1 ∈ leaves := by
          rw [← hmap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hprops p.1 hp_leaf
        simp only [Nat.sub_self, pow_zero] at h3
        have hp_single : p.1.2 = p.1.1 + 1 := by omega
        have hp_wt : intervalWeight W p.1.1 p.1.2 = W ⟨p.1.1, hp_pred.2⟩ := by
          rw [hp_single]; exact intervalWeight_singleton W ⟨p.1.1, hp_pred.2⟩
        have herr := (abs_lt.mp (hgood p hp)).2
        have hlt := hsmall ⟨p.1.1, hp_pred.2⟩
        rw [hp_wt] at herr
        linarith
      simp [hnone]
    calc (queryList est leaves).toOuterMeasure
          ((fun res ↦ match res.find? (isVerifiedLeaf N τ) with
              | none => none
              | some p => if h : p.1.1 < N then some (⟨p.1.1, h⟩ : Fin N) else none) ⁻¹'
            {o | o ≠ none})
        ≤ (queryList est leaves).toOuterMeasure
            {res | ¬ (res.map Prod.fst = leaves ∧
              ∀ p ∈ res, |p.2 - intervalWeight W p.1.1 p.1.2| < τ / 4)} :=
          (queryList est leaves).toOuterMeasure.mono fun res hbad hgood ↦ hbad (hgood_imp res hgood)
      _ ≤ (leaves.length : ℝ≥0∞) * γ :=
          toOuterMeasure_queryList_bad_le hest leaves
            (fun ab hab ↦ ⟨(hprops ab hab).1, (hprops ab hab).2.1⟩)
      _ ≤ (B : ℝ≥0∞) * γ := by gcongr
  constructor
  · intro hex
    exact (toOuterMeasure_bind_compl_le (heavyHitterLevels est τ B L [(0, N)])
      (verifyLeaves N est τ) (LevelInv W M τ L L)
      (fun o ↦ ∃ i : Fin N, o = some i ∧ τ / 2 ≤ W i)
      (hlevels L le_rfl) (hleaf_case1 hex)).trans hbudget_mul
  · intro hsmall
    have hstep := toOuterMeasure_bind_compl_le (heavyHitterLevels est τ B L [(0, N)])
      (verifyLeaves N est τ) (LevelInv W M τ L L) (fun o ↦ o = none)
      (hlevels L le_rfl) (hleaf_case2 hsmall)
    exact hstep.trans hbudget_mul

end Papers.arxiv_2608_19158
