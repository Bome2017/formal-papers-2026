module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Podolskii and Morgan Prior,
   "Alternation Depth of Threshold Decision Lists", lipics-icalp-2026-148, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.148. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2026_148.Defs
public import CslibFrontier.Computability.Communication.Discrepancy
import CslibFrontier.Foundations.Data.Code.Hadamard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Lower Bounds for `ELDL` (Section 5, Part 1)

This module proves:

* `advantage` and `advantage_eq_abs_sub`: the advantage `|f⁻¹(1) ∩ S| - |f⁻¹(0) ∩ S|` in absolute
  value, and its relation `advantage (A ×ˢ B) f ≤ |X| * |Y| * Disc_U(f)` to the uniform-distribution
  discrepancy (`Cslib.Communication.discrepancy`);
* **Lemma 39** (`advantage_blocky_le`, `advantage_eltf₂_query_le`): if `Disc_U(f) ≤ d`, then `f`
  has advantage at most `|X| * |Y| * √d` on any blocky system of rectangles, and at most
  `2 * |X| * |Y| * √d` on the firing set of any `ELTF₂` query (with arbitrary trigger);
* **Theorem 40** (`eldl_size_lower_bound_of_discrepancy`): if `Disc_U(f) ≤ d` (`d > 0`) and `f`
  is `c`-balanced (`|f⁻¹(b)| ≥ c · 2^{2n}` for both `b`), then every `ELDL` of alternation depth
  `k` computing `f` has size at least `(c / 4) * k * d ^ (-1 / (2 * k))`;
* **Corollary 41** (`ip_eldl_size_lower_bound`): every `ELDL` of alternation depth `k` computing
  the inner product function `IP_n` (`n ≥ 1`) has size at least `(1 / 16) * k * 2 ^ (n / (4 * k))`.
-/

public section

namespace Papers.lipics_icalp_2026_148

open Cslib Cslib.BitString Cslib.Probability Finset

section DiscrepancyBounds

/-- The *advantage* of a Boolean function `f : X × Y → Bool` on a subset `S : Finset (X × Y)` is
`||{(x, y) ∈ S | f(x, y) = true}| - |{(x, y) ∈ S | f(x, y) = false}||`, written via `signVal`. -/
@[expose] noncomputable def advantage {X Y : Type*}
    (S : Finset (X × Y)) (f : X × Y → Bool) : ℝ :=
  |∑ p ∈ S, signVal (f p)|

/-- `advantage S f` equals `|#{p ∈ S | f p = true} - #{p ∈ S | f p = false}|`. -/
theorem advantage_eq_abs_sub {X Y : Type*} (S : Finset (X × Y)) (f : X × Y → Bool) :
    advantage S f =
      |((S.filter fun p => f p = true).card : ℝ) - ((S.filter fun p => f p = false).card : ℝ)| := by
  classical
  have hsum : ∑ p ∈ S, signVal (f p) =
      ((S.filter fun p => f p = false).card : ℝ) - ((S.filter fun p => f p = true).card : ℝ) := by
    have hpt : ∀ p ∈ S, signVal (f p) =
        (if f p = false then (1 : ℝ) else 0) - (if f p = true then (1 : ℝ) else 0) := by
      intro p _
      cases f p <;> simp [signVal]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  unfold advantage
  rw [hsum, abs_sub_comm]

/-- Trivial upper bound: `advantage S f ≤ S.card`. -/
theorem advantage_le_card {X Y : Type*} (S : Finset (X × Y)) (f : X × Y → Bool) :
    advantage S f ≤ (S.card : ℝ) := by
  unfold advantage
  calc |∑ p ∈ S, signVal (f p)|
      ≤ ∑ p ∈ S, |signVal (f p)| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ _p ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun p _ => by simp
    _ = (S.card : ℝ) := by simp

/-- On a monochromatic set `S` (`∀ p ∈ S, f p = b`), `advantage S f = S.card`. -/
theorem advantage_eq_card_of_mono {X Y : Type*} {S : Finset (X × Y)} {f : X × Y → Bool} {b : Bool}
    (hmono : ∀ p ∈ S, f p = b) : advantage S f = (S.card : ℝ) := by
  unfold advantage
  have hsum : ∑ p ∈ S, signVal (f p) = (S.card : ℝ) * signVal b := by
    rw [Finset.sum_congr rfl fun p hp => by rw [hmono p hp], Finset.sum_const, nsmul_eq_mul]
  rw [hsum, abs_mul, abs_signVal, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Advantage on a combinatorial rectangle `A ×ˢ B` is bounded by `|X| * |Y| * Disc_U(f)`. -/
theorem advantage_rect_le_card_mul_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X × Y → Bool) (A : Finset X) (B : Finset Y) :
    advantage (A ×ˢ B) f ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
        Cslib.Communication.discrepancy (PMF.uniformOfFintype (X × Y)) (Function.curry f) := by
  have hdisc := Cslib.Communication.abs_sum_le_discrepancy
    (PMF.uniformOfFintype (X × Y)) (Function.curry f) A B
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by positivity
  have hpmf : ∀ p : X × Y,
      (PMF.uniformOfFintype (X × Y) p).toReal =
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ := by
    intro p
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, Nat.cast_mul]
  have hsum_eq :
      ∑ x ∈ A, ∑ y ∈ B, (PMF.uniformOfFintype (X × Y) (x, y)).toReal *
          signVal (Function.curry f x y) =
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
          ∑ p ∈ A ×ˢ B, signVal (f p) := by
    simp_rw [hpmf, ← Finset.mul_sum, Finset.sum_product]
    rfl
  rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)] at hdisc
  unfold advantage
  exact (inv_mul_le_iff₀ hcard_pos).mp hdisc

/-- **Lemma 39 (blocky system)**: If `Disc_U(f) ≤ d`, then `f` has advantage at most
`|X| * |Y| * √d` on the support of any blocky matrix (`IsBlockyMatrix q`). -/
theorem advantage_blocky_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f q : X × Y → Bool} {d : ℝ} (hd : 0 ≤ d)
    (hdisc : Cslib.Communication.discrepancy (PMF.uniformOfFintype (X × Y)) (Function.curry f) ≤ d)
    (hq : IsBlockyMatrix q) :
    advantage (Finset.univ.filter fun p => q p = true) f ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * Real.sqrt d := by
  classical
  obtain ⟨m, A, B, ⟨hdisjA, hdisjB⟩, hiff⟩ := hq
  let Af (i : Fin m) : Finset X := Finset.univ.filter fun x => x ∈ A i
  let Bf (i : Fin m) : Finset Y := Finset.univ.filter fun y => y ∈ B i
  have hpart : (Finset.univ.filter fun p : X × Y => q p = true) =
      Finset.univ.biUnion fun i : Fin m => Af i ×ˢ Bf i := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Af, Bf, hiff]
  have hdisjR : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun i => Af i ×ˢ Bf i) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Af, Bf] at h1 h2
    exact Set.disjoint_left.mp (hdisjA hij) h1.1 h2.1
  let N : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
  have hN_nonneg : 0 ≤ N := by positivity
  -- Triangle inequality over the disjoint rectangles `Af i ×ˢ Bf i`.
  have htri : advantage (Finset.univ.filter fun p => q p = true) f ≤
      ∑ i : Fin m, advantage (Af i ×ˢ Bf i) f := by
    unfold advantage
    rw [hpart, Finset.sum_biUnion hdisjR]
    exact Finset.abs_sum_le_sum_abs ..
  -- Geometric-mean bound on each rectangle: `Adv(R_i) ≤ √(N * d) * √|Af i| * √|Bf i|`.
  have hrect : ∀ i : Fin m,
      advantage (Af i ×ˢ Bf i) f ≤
        Real.sqrt (N * d) * (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) := by
    intro i
    have h1 : advantage (Af i ×ˢ Bf i) f ≤ ((Af i).card : ℝ) * ((Bf i).card : ℝ) := by
      have := advantage_le_card (Af i ×ˢ Bf i) f
      simpa [Finset.card_product] using this
    have h2 : advantage (Af i ×ˢ Bf i) f ≤ N * d :=
      (advantage_rect_le_card_mul_discrepancy f (Af i) (Bf i)).trans
        (mul_le_mul_of_nonneg_left hdisc hN_nonneg)
    have hnn : 0 ≤ advantage (Af i ×ˢ Bf i) f := abs_nonneg _
    have hsq : (advantage (Af i ×ˢ Bf i) f) ^ 2 ≤
        (Real.sqrt (N * d) * (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hN_nonneg hd),
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), sq]
      exact mul_le_mul h2 h1 hnn (mul_nonneg hN_nonneg hd)
    have hrhs_nn : 0 ≤ Real.sqrt (N * d) *
        (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) := by positivity
    nlinarith [sq_nonneg (advantage (Af i ×ˢ Bf i) f -
      Real.sqrt (N * d) * (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)))]
  -- Disjointness bounds `∑ |Af i| ≤ |X|` and `∑ |Bf i| ≤ |Y|`.
  have hsumA : ∑ i : Fin m, ((Af i).card : ℝ) ≤ (Fintype.card X : ℝ) := by
    have hdisjAf : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Af := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact Set.disjoint_left.mp (hdisjA hij) h1' h2'
    have hnat : ∑ i : Fin m, (Af i).card ≤ Fintype.card X := by
      rw [← Finset.card_biUnion hdisjAf]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  have hsumB : ∑ i : Fin m, ((Bf i).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
    have hdisjBf : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Bf := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact Set.disjoint_left.mp (hdisjB hij) h1' h2'
    have hnat : ∑ i : Fin m, (Bf i).card ≤ Fintype.card Y := by
      rw [← Finset.card_biUnion hdisjBf]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  -- Cauchy-Schwarz: `(∑ √|Af i| √|Bf i|)² ≤ (∑ |Af i|) (∑ |Bf i|) ≤ N`.
  have hcs_sq : (∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) ^ 2 ≤
      N := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i => Real.sqrt ((Af i).card : ℝ)) (fun i => Real.sqrt ((Bf i).card : ℝ))
    have h2 : ∑ i : Fin m, (Real.sqrt ((Af i).card : ℝ)) ^ 2 =
        ∑ i : Fin m, ((Af i).card : ℝ) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
    have h3 : ∑ i : Fin m, (Real.sqrt ((Bf i).card : ℝ)) ^ 2 =
        ∑ i : Fin m, ((Bf i).card : ℝ) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
    rw [h2, h3] at h1
    exact h1.trans (mul_le_mul hsumA hsumB (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Nat.cast_nonneg _))
  have hcs : ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ) ≤
      Real.sqrt N := by
    have hnn : 0 ≤ ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) ^ 2 ≤
        (Real.sqrt N) ^ 2 := by rw [Real.sq_sqrt hN_nonneg]; exact hcs_sq
    nlinarith [sq_nonneg (Real.sqrt N -
      ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)),
      Real.sqrt_nonneg N]
  calc advantage (Finset.univ.filter fun p => q p = true) f
      ≤ ∑ i : Fin m, advantage (Af i ×ˢ Bf i) f := htri
    _ ≤ ∑ i : Fin m, Real.sqrt (N * d) *
          (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) :=
        Finset.sum_le_sum fun i _ => hrect i
    _ = Real.sqrt (N * d) *
          ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.sqrt (N * d) * Real.sqrt N :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = N * Real.sqrt d := by
        rw [Real.sqrt_mul hN_nonneg d]
        calc Real.sqrt N * Real.sqrt d * Real.sqrt N
            = (Real.sqrt N * Real.sqrt N) * Real.sqrt d := by ring
          _ = N * Real.sqrt d := by rw [Real.mul_self_sqrt hN_nonneg]

/-- **Lemma 39 (general `ELTF₂` query with arbitrary trigger `a`)**: If `Disc_U(f) ≤ d` (`d ≥ 0`),
then for every `ELTF₂` query `q` and every trigger `a : Bool`, the advantage of `f` on
`{p | q p = a}` is at most `2 * |X| * |Y| * √d`. -/
theorem advantage_eltf₂_query_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {f q : (ι₁ → Bool) × (ι₂ → Bool) → Bool} {d : ℝ} (hd : 0 ≤ d)
    (hdisc : Cslib.Communication.discrepancy
      (PMF.uniformOfFintype ((ι₁ → Bool) × (ι₂ → Bool))) (Function.curry f) ≤ d)
    (hq : IsELTF₂ q) (a : Bool) :
    advantage (Finset.univ.filter fun p => q p = a) f ≤
      2 * (Fintype.card (ι₁ → Bool) : ℝ) * (Fintype.card (ι₂ → Bool) : ℝ) * Real.sqrt d := by
  let N : ℝ := (Fintype.card (ι₁ → Bool) : ℝ) * (Fintype.card (ι₂ → Bool) : ℝ)
  have hN_nonneg : 0 ≤ N := by positivity
  cases a
  · -- `a = false`: `{p | q p = false} = univ \ {p | q p = true}`.
    by_cases hd1 : 1 ≤ d
    · have hsqrt : 1 ≤ Real.sqrt d := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
      have hcard : ((Finset.univ.filter fun p => q p = false).card : ℝ) ≤ N := by
        have hnat : (Finset.univ.filter fun p => q p = false).card ≤
            Fintype.card (ι₁ → Bool) * Fintype.card (ι₂ → Bool) := by
          simpa [Fintype.card_prod] using
            Finset.card_le_univ (Finset.univ.filter fun p => q p = false)
        have hcast : ((Finset.univ.filter fun p => q p = false).card : ℝ) ≤
            ((Fintype.card (ι₁ → Bool) * Fintype.card (ι₂ → Bool) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [N, Nat.cast_mul] using hcast
      have htriv := (advantage_le_card _ f).trans hcard
      nlinarith
    · push Not at hd1
      have hd_le_sqrt : d ≤ Real.sqrt d := by
        have hsq : d ^ 2 ≤ (Real.sqrt d) ^ 2 := by
          rw [Real.sq_sqrt hd, sq]
          nlinarith
        nlinarith [Real.sqrt_nonneg d, sq_nonneg (Real.sqrt d - d)]
      let Strue := Finset.univ.filter fun p : (ι₁ → Bool) × (ι₂ → Bool) => q p = true
      let Sfalse := Finset.univ.filter fun p : (ι₁ → Bool) × (ι₂ → Bool) => q p = false
      have hpart : ∑ p ∈ Finset.univ, signVal (f p) =
          (∑ p ∈ Strue, signVal (f p)) + (∑ p ∈ Sfalse, signVal (f p)) := by
        rw [← Finset.sum_union]
        · congr 1
          ext p
          simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases q p <;> simp
        · rw [Finset.disjoint_left]
          intro p h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          rw [h1'] at h2'; cases h2'
      have hsub : ∑ p ∈ Sfalse, signVal (f p) =
          (∑ p ∈ Finset.univ, signVal (f p)) - (∑ p ∈ Strue, signVal (f p)) := by linarith
      have htri : advantage Sfalse f ≤ advantage Finset.univ f + advantage Strue f := by
        unfold advantage
        rw [hsub]
        exact abs_sub ..
      have huniv : advantage Finset.univ f ≤ N * d := by
        have h1 : (Finset.univ : Finset ((ι₁ → Bool) × (ι₂ → Bool))) =
            Finset.univ ×ˢ Finset.univ := by ext ⟨x, y⟩; simp
        rw [h1]
        exact (advantage_rect_le_card_mul_discrepancy f Finset.univ Finset.univ).trans
          (mul_le_mul_of_nonneg_left hdisc hN_nonneg)
      have htrue : advantage Strue f ≤ N * Real.sqrt d :=
        advantage_blocky_le hd hdisc (isBlockyMatrix_of_isELTF₂ hq)
      have hNd : N * d ≤ N * Real.sqrt d := mul_le_mul_of_nonneg_left hd_le_sqrt hN_nonneg
      change advantage Sfalse f ≤ 2 * (Fintype.card (ι₁ → Bool) : ℝ) *
        (Fintype.card (ι₂ → Bool) : ℝ) * Real.sqrt d
      have hgoal : 2 * (Fintype.card (ι₁ → Bool) : ℝ) * (Fintype.card (ι₂ → Bool) : ℝ) *
          Real.sqrt d = N * Real.sqrt d + N * Real.sqrt d := by dsimp [N]; ring
      linarith
  · -- `a = true`: directly from `advantage_blocky_le`!
    have h1 := advantage_blocky_le hd hdisc (isBlockyMatrix_of_isELTF₂ hq)
    have hnn : 0 ≤ (Fintype.card (ι₁ → Bool) : ℝ) * (Fintype.card (ι₂ → Bool) : ℝ) *
        Real.sqrt d := by positivity
    linarith

/-- Helper AM-GM inequality on `Fin k`: if `k ≥ 1`, `s_i ≥ 0`, and `∑ s_i ≤ s`, then
`∏ s_i ≤ (s / k) ^ k`. -/
private theorem prod_le_div_pow_of_sum_le {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) (s : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i : Fin k, f i ≤ s) :
    ∏ i : Fin k, f i ≤ (s / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_nn : 0 ≤ s := le_trans (Finset.sum_nonneg fun i _ => hf i) hsum
  by_cases hs0 : s = 0
  · subst hs0
    have hall0 : ∀ i : Fin k, f i = 0 := by
      intro i
      have hle : f i ≤ ∑ j : Fin k, f j :=
        Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
      linarith [hf i]
    have hprod0 : ∏ i : Fin k, f i = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (hall0 _)]
    rw [hprod0, zero_div, zero_pow (by omega)]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let μ : ℝ := s / (k : ℝ)
    have hμ_pos : 0 < μ := div_pos hs_pos hk_pos
    have hstep : ∀ i : Fin k, f i / μ ≤ Real.exp (f i / μ - 1) := fun i => by
      have := Real.add_one_le_exp (f i / μ - 1)
      linarith
    have hprod_div : ∏ i : Fin k, (f i / μ) ≤ 1 := by
      have hprod_ind : ∀ S : Finset (Fin k),
          ∏ i ∈ S, (f i / μ) ≤ ∏ i ∈ S, Real.exp (f i / μ - 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (hstep a) ih
            (Finset.prod_nonneg fun i _ => div_nonneg (hf i) (le_of_lt hμ_pos))
            (Real.exp_nonneg _)
      calc ∏ i : Fin k, (f i / μ)
          ≤ ∏ i : Fin k, Real.exp (f i / μ - 1) := hprod_ind Finset.univ
        _ = Real.exp (∑ i : Fin k, (f i / μ - 1)) := (Real.exp_sum Finset.univ _).symm
        _ ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            have hdiv : (∑ i : Fin k, f i) / μ ≤ (k : ℝ) := by
              rw [div_le_iff₀ hμ_pos]
              have : (k : ℝ) * μ = s := mul_div_cancel₀ s (ne_of_gt hk_pos)
              linarith
            linarith
        _ = 1 := Real.exp_zero
    have hprod_eq : ∏ i : Fin k, (f i / μ) = (∏ i : Fin k, f i) / μ ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq, div_le_one (pow_pos hμ_pos k)] at hprod_div
    exact hprod_div

/-- **Theorem 40**: Let `f : BitString n × BitString n → Bool` have uniform discrepancy at most
`d > 0` and be `c`-balanced (`|f⁻¹(b)| ≥ c · 2^{2n}` for both `b`, with `c > 0`). Then every `ELDL`
of alternation depth `k` computing `f` has `k ≥ 1` and size at least
`(c / 4) * k * d ^ (-(1 : ℝ) / (2 * k))`. -/
theorem eldl_size_lower_bound_of_discrepancy {n : ℕ}
    {f : BitString n × BitString n → Bool} {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hdisc : Cslib.Communication.discrepancy
      (PMF.uniformOfFintype (BitString n × BitString n)) (Function.curry f) ≤ d)
    (hbal : ∀ b : Bool,
      c * (2 ^ (2 * n) : ℝ) ≤ ((Finset.univ.filter fun p => f p = b).card : ℝ))
    (L : DecisionList (BitString n × BitString n))
    (hELTF : L.UsesClass IsELTF₂) (hcomp : L.Computes f) :
    1 ≤ L.altDepth ∧
      (c / 4) * (L.altDepth : ℝ) * d ^ (-(1 : ℝ) / (2 * (L.altDepth : ℝ))) ≤ (L.size : ℝ) := by
  classical
  let M : DecisionList (BitString n × BitString n) := L.trim
  have hM_ELTF : M.UsesClass IsELTF₂ := L.trim_usesClass hELTF
  have hM_comp : M.Computes f := fun p => (L.trim_eval p).trans (hcomp p)
  have hM_sz : M.size ≤ L.size := L.trim_size_le
  have hM_depth : M.altDepth = L.altDepth := L.trim_altDepth
  -- First, `L.altDepth ≥ 1` because `f` is non-constant (`c > 0`).
  have hk_pos : 1 ≤ L.altDepth := by
    by_contra hk0
    have h0 : M.altDepth = 0 := by omega
    have hnil : M.layers = [] := List.eq_nil_of_length_eq_zero (by rw [M.layers_length, h0])
    have hent_nil : M.trim.entries = [] := by
      have := DecisionList.groupLayers_flatten M.trim.entries
      change (M.layers.map Prod.snd).flatten = M.trim.entries at this
      rw [hnil] at this
      exact this.symm
    have hconst : ∀ p, f p = M.default := by
      intro p
      rw [← hM_comp p, ← M.trim_eval]
      change DecisionList.evalList M.trim.entries M.trim.default p = M.default
      rw [hent_nil]
      rfl
    have hfilt_empty : (Finset.univ.filter fun p => f p = !M.default) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hconst p]
      cases M.default <;> decide
    have hbal' := hbal (!M.default)
    rw [hfilt_empty, Finset.card_empty, Nat.cast_zero] at hbal'
    have hpos : 0 < c * (2 ^ (2 * n) : ℝ) := by positivity
    linarith
  refine ⟨hk_pos, ?_⟩
  -- Also `c ≤ 1` since `|f⁻¹(true)| + |f⁻¹(false)| = 2^{2n}`.
  have hc_le_one : c ≤ 1 := by
    have hbt := hbal true
    have hbf := hbal false
    have hsum_card : (Finset.univ.filter fun p => f p = true).card +
        (Finset.univ.filter fun p => f p = false).card = 2 ^ (2 * n) := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : (Finset.univ.filter fun p => f p = true) ∪
            (Finset.univ.filter fun p => f p = false) = Finset.univ := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; cases f p <;> simp
        rw [hunion, Finset.card_univ, Fintype.card_prod]
        simp [Fintype.card_bool, ← pow_add, two_mul]
      · rw [Finset.disjoint_left]
        intro p h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
    have hsumR : ((Finset.univ.filter fun p => f p = true).card : ℝ) +
        ((Finset.univ.filter fun p => f p = false).card : ℝ) = (2 ^ (2 * n) : ℝ) := by
      exact_mod_cast hsum_card
    have h2pos : (0 : ℝ) < (2 ^ (2 * n) : ℝ) := by positivity
    nlinarith
  let k : ℕ := M.layers.length
  have hk_eq : k = L.altDepth := M.layers_length.trans hM_depth
  have hk_ge1 : 1 ≤ k := by omega
  let sLay (i : Fin k) : ℕ := (M.layers.get i).2.length
  have hsLay_pos : ∀ i : Fin k, 1 ≤ sLay i := fun i => by
    have hne := (DecisionList.layers_mem_nonempty (List.get_mem M.layers i)).1
    exact List.length_pos_of_ne_nil hne
  have hsLay_sum : ∑ i : Fin k, sLay i ≤ L.size := by
    have hsum_list : ∀ l : List (Bool × List (DecisionListEntry (BitString n × BitString n))),
        ∑ i : Fin l.length, (l.get i).2.length = (l.map fun p => p.2.length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        have hlen : (a :: as).length = as.length + 1 := List.length_cons
        have hlhs : ∑ i : Fin (a :: as).length, ((a :: as).get i).2.length =
            ∑ i : Fin (as.length + 1), ((a :: as).get ⟨i.1, by omega⟩).2.length :=
          Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
        rw [hlhs, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
        have htail : ∑ i : Fin as.length, ((a :: as).get ⟨i.succ.1, by omega⟩).2.length =
            ∑ i : Fin as.length, (as.get i).2.length :=
          Finset.sum_congr rfl fun i _ => rfl
        rw [htail, ih]
        rfl
    have h1 : ∑ i : Fin k, sLay i = (M.layers.map fun p => p.2.length).sum := hsum_list M.layers
    rw [h1]
    exact M.layers_sum_length_le.trans hM_sz
  let firesLayer (i : Fin k) (p : BitString n × BitString n) : Prop :=
    ∃ e ∈ (M.layers.get i).2, e.query p = e.trigger
  let covLayer (i : Fin k) : Finset (BitString n × BitString n) :=
    Finset.univ.filter fun p => firesLayer i p ∧ ∀ j : Fin k, j.1 < i.1 → ¬ firesLayer j p
  -- Helper: if `p` fires layer `i` and no layer `< i`, then `f p = (M.layers.get i).1`.
  have heval_layer : ∀ (i : Fin k) (p : BitString n × BitString n),
      firesLayer i p → (∀ j : Fin k, j.1 < i.1 → ¬ firesLayer j p) →
      f p = (M.layers.get i).1 := by
    intro i p hfi hprev
    rw [← hM_comp p, ← M.trim_eval]
    have hflat : M.trim.entries = (M.layers.map Prod.snd).flatten :=
      (DecisionList.groupLayers_flatten M.trim.entries).symm
    let lay := M.layers.get i
    have happ : M.layers = M.layers.take i.1 ++ lay :: M.layers.drop (i.1 + 1) := by
      have h1 := List.take_append_drop i.1 M.layers
      have h2 : M.layers.drop i.1 = lay :: M.layers.drop (i.1 + 1) := by
        rw [List.drop_eq_getElem_cons i.2]
        simp [lay, List.get_eq_getElem]
      rw [h2] at h1
      exact h1.symm
    change DecisionList.evalList M.trim.entries M.trim.default p = lay.1
    rw [hflat, happ, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      DecisionList.evalList_append, DecisionList.evalList_append]
    rw [DecisionList.evalList_eq_default_of_not_firesAny]
    · exact DecisionList.evalList_eq_of_const_output
        (DecisionList.layers_mem_nonempty (List.get_mem M.layers i)).2 hfi
    · intro e' he' hf'
      simp only [List.mem_flatten, List.mem_map] at he'
      obtain ⟨l, ⟨pair, hpair, rfl⟩, he'⟩ := he'
      obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hpair
      have hlt_i : idx < i.1 := lt_of_lt_of_le (by simpa using hlt) (Nat.min_le_left _ _)
      have hlt_k : idx < k := lt_trans hlt_i i.2
      have hget' : M.layers.get ⟨idx, hlt_k⟩ = pair := by
        simpa [List.get_eq_getElem, List.getElem_take] using hget
      rw [← hget'] at he'
      exact hprev ⟨idx, hlt_k⟩ hlt_i ⟨e', he', hf'⟩
  -- Helper: cardinality of `BitString n` is `2 ^ n`.
  have hcard_bs : (Fintype.card (BitString n) : ℝ) * (Fintype.card (BitString n) : ℝ) =
      (2 ^ (2 * n) : ℝ) := by
    have h1 : Fintype.card (BitString n) = 2 ^ n := by simp [Fintype.card_bool]
    rw [h1]
    push_cast
    rw [← pow_add, two_mul]
  -- Inductive bound on `|covLayer r|` for `r : Fin k`:
  -- `|covLayer r| ≤ 2 ^ (r + 1) * 2 ^ (2n) * √d * ∏_{j ≤ r} s_j`.
  let prefProd (r : ℕ) : ℝ :=
    ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ r), (sLay j : ℝ)
  have hprod_ge1 : ∀ S : Finset (Fin k), 1 ≤ ∏ j ∈ S, (sLay j : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : (1 : ℝ) ≤ (sLay a : ℝ) := by exact_mod_cast hsLay_pos a
      nlinarith
  have hpref_ge1 : ∀ r : ℕ, 1 ≤ prefProd r := fun r => hprod_ge1 _
  have hpref_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → prefProd r₁ ≤ prefProd r₂ := by
    intro r₁ r₂ hle
    let S₁ := Finset.univ.filter fun j : Fin k => j.1 ≤ r₁
    let S₂ := Finset.univ.filter fun j : Fin k => j.1 ≤ r₂
    have hsub : S₁ ⊆ S₂ := fun j hj => by
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have hsplit : prefProd r₂ = prefProd r₁ * ∏ j ∈ S₂ \ S₁, (sLay j : ℝ) := by
      dsimp only [prefProd]
      rw [← Finset.prod_sdiff hsub, mul_comm]
    rw [hsplit]
    have hnn1 : 0 ≤ prefProd r₁ := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    exact le_mul_of_one_le_right hnn1 (hprod_ge1 (S₂ \ S₁))
  have hcov_bound : ∀ (r : ℕ) (hr : r < k),
      ((covLayer ⟨r, hr⟩).card : ℝ) ≤
        (2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prefProd r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      let ri : Fin k := ⟨r, hr⟩
      let lay := M.layers.get ri
      have hlay_mem : lay ∈ M.layers := List.get_mem M.layers ri
      -- First bound each entry `e ∈ lay.2`: its firing subset of `covLayer ri` has size
      -- at most `2 ^ (r + 1) * 2 ^ (2n) * √d * (if r = 0 then 1 else prefProd (r - 1))`.
      let prevP : ℝ := if r = 0 then 1 else prefProd (r - 1)
      have hprevP_ge1 : 1 ≤ prevP := by
        dsimp only [prevP]
        split_ifs
        · exact le_refl 1
        · exact hpref_ge1 (r - 1)
      have hentry_bound : ∀ e ∈ lay.2,
          ((covLayer ri ∩ Finset.univ.filter (fun p => e.query p = e.trigger)).card : ℝ) ≤
            (2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP := by
        intro e he
        let Fe : Finset (BitString n × BitString n) :=
          Finset.univ.filter fun p => e.query p = e.trigger
        let FePos : Finset (BitString n × BitString n) := Fe.filter fun p => f p = lay.1
        let FeNeg : Finset (BitString n × BitString n) := Fe.filter fun p => f p = !lay.1
        -- `covLayer ri ∩ Fe ⊆ FePos`.
        have hsubPos : covLayer ri ∩ Fe ⊆ FePos := by
          intro p hp
          obtain ⟨hcov, hfe⟩ := Finset.mem_inter.mp hp
          obtain ⟨hfi, hprev⟩ := (Finset.mem_filter.mp hcov).2
          exact Finset.mem_filter.mpr ⟨hfe, heval_layer ri p hfi hprev⟩
        -- `FeNeg ⊆ ⋃_{j < r} covLayer j`.
        have hsubNeg : FeNeg ⊆
            (Finset.univ.filter fun j : Fin k => j.1 < r).biUnion covLayer := by
          intro p hp
          obtain ⟨hfe, hfp⟩ := Finset.mem_filter.mp hp
          have hfe' : e.query p = e.trigger := (Finset.mem_filter.mp hfe).2
          -- Some layer `< r` must fire on `p`, else layer `r` outputs `lay.1 ≠ f p`!
          have hex : ∃ j : ℕ, ∃ hj : j < k, j < r ∧ firesLayer ⟨j, hj⟩ p := by
            by_contra hnone
            push Not at hnone
            have hfp_eq := heval_layer ri p ⟨e, he, hfe'⟩ (fun j hj => hnone j.1 j.2 hj)
            have hfp' : f p = lay.1 := hfp_eq
            rw [hfp'] at hfp
            cases hl : lay.1 <;> simp [hl] at hfp
          let jMin : ℕ := Nat.find hex
          obtain ⟨hj_k, hj_r, hj_fire⟩ := Nat.find_spec hex
          refine Finset.mem_biUnion.mpr
            ⟨⟨jMin, hj_k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_r⟩, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_fire, fun j' hj' hf' => ?_⟩
          exact Nat.find_min hex hj' ⟨j'.2, lt_trans hj' hj_r, hf'⟩
        -- Bound `|FeNeg|`:
        have hneg_bound : (FeNeg.card : ℝ) ≤
            ((2 : ℝ) ^ (r + 1) - 2) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP := by
          have hle1 : (FeNeg.card : ℝ) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), ((covLayer j).card : ℝ) := by
            have hnat : FeNeg.card ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), (covLayer j).card :=
              (Finset.card_le_card hsubNeg).trans Finset.card_biUnion_le
            exact_mod_cast hnat
          have hsum_pow : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r),
              (2 : ℝ) ^ (j.1 + 1) = (2 : ℝ) ^ (r + 1) - 2 := by
            have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r),
                (2 : ℝ) ^ (j.1 + 1) = ∑ t ∈ Finset.range r, (2 : ℝ) ^ (t + 1) := by
              refine Finset.sum_nbij (fun j => j.1) ?_ ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ heq; exact Fin.ext heq
              · intro t ht
                have htr : t < r := Finset.mem_range.mp ht
                exact ⟨⟨t, lt_trans htr hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩, rfl⟩
              · intro _ _; rfl
            rw [hbij]
            have hgeom : ∀ m : ℕ, ∑ t ∈ Finset.range m, (2 : ℝ) ^ (t + 1) =
                (2 : ℝ) ^ (m + 1) - 2 := by
              intro m
              induction m with
              | zero => simp
              | succ m' ihm => rw [Finset.sum_range_succ, ihm]; ring
            exact hgeom r
          have hle2 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), ((covLayer j).card : ℝ) ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r),
                (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr : j.1 < r := (Finset.mem_filter.mp hj).2
            have hih := ih j.1 hjr j.2
            have hp_le : prefProd j.1 ≤ prevP := by
              have hrne : r ≠ 0 := by omega
              simp only [prevP, hrne, ↓reduceIte]
              exact hpref_mono (by omega)
            have hnn : 0 ≤ (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d := by positivity
            exact hih.trans (mul_le_mul_of_nonneg_left hp_le hnn)
          calc (FeNeg.card : ℝ)
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r),
                  (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP :=
                hle1.trans hle2
            _ = (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), (2 : ℝ) ^ (j.1 + 1)) *
                  ((2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = ((2 : ℝ) ^ (r + 1) - 2) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP := by
                rw [hsum_pow]; ring
        -- From Lemma 39, `|FePos| - |FeNeg| ≤ advantage Fe f ≤ 2 * 2^(2n) * √d`.
        have hadv : (FePos.card : ℝ) - (FeNeg.card : ℝ) ≤ advantage Fe f := by
          rw [advantage_eq_abs_sub]
          cases hlay1 : lay.1
          · have h1 : FePos = Fe.filter fun p => f p = false := by simp [FePos, hlay1]
            have h2 : FeNeg = Fe.filter fun p => f p = true := by simp [FeNeg, hlay1]
            rw [h1, h2, abs_sub_comm]
            exact le_abs_self _
          · have h1 : FePos = Fe.filter fun p => f p = true := by simp [FePos, hlay1]
            have h2 : FeNeg = Fe.filter fun p => f p = false := by simp [FeNeg, hlay1]
            rw [h1, h2]
            exact le_abs_self _
        have hlem39 : advantage Fe f ≤ 2 * (2 ^ (2 * n) : ℝ) * Real.sqrt d := by
          have hq := M.layers_mem_usesClass hM_ELTF hlay_mem e he
          have h1 := advantage_eltf₂_query_le (le_of_lt hd) hdisc hq e.trigger
          have hmul : 2 * (Fintype.card (BitString n) : ℝ) * (Fintype.card (BitString n) : ℝ) *
              Real.sqrt d = 2 * (2 ^ (2 * n) : ℝ) * Real.sqrt d := by
            rw [mul_assoc 2, hcard_bs]
          have h2 : advantage Fe f ≤ 2 * (Fintype.card (BitString n) : ℝ) *
              (Fintype.card (BitString n) : ℝ) * Real.sqrt d := h1
          linarith [hmul]
        have hpos_le : ((covLayer ri ∩ Fe).card : ℝ) ≤ (FePos.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubPos
        have h2nn : 0 ≤ 2 * (2 ^ (2 * n) : ℝ) * Real.sqrt d := by positivity
        have hterm : 2 * (2 ^ (2 * n) : ℝ) * Real.sqrt d ≤
            2 * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP :=
          le_mul_of_one_le_right h2nn hprevP_ge1
        linarith
      -- Union over all `e ∈ lay.2`!
      have hcov_sub : covLayer ri ⊆
          (lay.2.toFinset).biUnion fun e =>
            covLayer ri ∩ Finset.univ.filter (fun p => e.query p = e.trigger) := by
        intro p hp
        obtain ⟨⟨e, he, hfe⟩, _⟩ := (Finset.mem_filter.mp hp).2
        refine Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, ?_⟩
        exact Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfe⟩⟩
      have hcov_card : ((covLayer ri).card : ℝ) ≤
          (sLay ri : ℝ) * ((2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP) := by
        have h1 : ((covLayer ri).card : ℝ) ≤
            ∑ e ∈ lay.2.toFinset,
              ((covLayer ri ∩ Finset.univ.filter (fun p => e.query p = e.trigger)).card : ℝ) := by
          have hnat : (covLayer ri).card ≤
              ∑ e ∈ lay.2.toFinset,
                (covLayer ri ∩ Finset.univ.filter (fun p => e.query p = e.trigger)).card :=
            (Finset.card_le_card hcov_sub).trans Finset.card_biUnion_le
          exact_mod_cast hnat
        have h2 : ∑ e ∈ lay.2.toFinset,
              ((covLayer ri ∩ Finset.univ.filter (fun p => e.query p = e.trigger)).card : ℝ) ≤
            ((lay.2.toFinset).card : ℝ) *
              ((2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP) := by
          calc ∑ e ∈ lay.2.toFinset,
                ((covLayer ri ∩ Finset.univ.filter (fun p => e.query p = e.trigger)).card : ℝ)
              ≤ ∑ _e ∈ lay.2.toFinset,
                  ((2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP) :=
                Finset.sum_le_sum fun e he => hentry_bound e (List.mem_toFinset.mp he)
            _ = ((lay.2.toFinset).card : ℝ) * _ := by simp
        have h3 : ((lay.2.toFinset).card : ℝ) ≤ (sLay ri : ℝ) := by
          exact_mod_cast List.toFinset_card_le lay.2
        have hnn : 0 ≤ (2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP := by positivity
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 hnn)
      have hprod_step : (sLay ri : ℝ) * prevP = prefProd r := by
        dsimp only [prevP, prefProd]
        split_ifs with hr0
        · subst hr0
          have hfilt : (Finset.univ.filter fun j : Fin k => j.1 ≤ 0) = {ri} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, ri]
            omega
          rw [hfilt, Finset.prod_singleton, mul_one]
        · have hfilt : (Finset.univ.filter fun j : Fin k => j.1 ≤ r) =
              insert ri (Finset.univ.filter fun j : Fin k => j.1 ≤ r - 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ri]
            omega
          have hnot : ri ∉ (Finset.univ.filter fun j : Fin k => j.1 ≤ r - 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ri]
            omega
          rw [hfilt, Finset.prod_insert hnot]
      calc ((covLayer ri).card : ℝ)
          ≤ (sLay ri : ℝ) * ((2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prevP) :=
            hcov_card
        _ = (2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * ((sLay ri : ℝ) * prevP) := by
            ring
        _ = (2 : ℝ) ^ (r + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * prefProd r := by
            rw [hprod_step]
  -- Every input `p` with `f p = !M.default` must be covered by some layer `j : Fin k`.
  have hcover_all : (Finset.univ.filter fun p => f p = !M.default) ⊆
      Finset.univ.biUnion covLayer := by
    intro p hp
    have hfp : f p = !M.default := (Finset.mem_filter.mp hp).2
    have hex : ∃ j : ℕ, ∃ hj : j < k, firesLayer ⟨j, hj⟩ p := by
      by_contra hnone
      push Not at hnone
      have heval : M.eval p = M.default := by
        rw [← M.trim_eval]
        change DecisionList.evalList M.trim.entries M.default p = M.default
        apply DecisionList.evalList_eq_default_of_not_firesAny
        intro e he hf
        rw [← DecisionList.groupLayers_flatten M.trim.entries] at he
        simp only [List.mem_flatten, List.mem_map] at he
        obtain ⟨l, ⟨pair, hpair, rfl⟩, he⟩ := he
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hpair
        rw [← hj] at he
        exact hnone j.1 j.2 ⟨e, he, hf⟩
      rw [hM_comp p] at heval
      rw [heval] at hfp
      cases hdef : M.default <;> simp [hdef] at hfp
    let jMin : ℕ := Nat.find hex
    obtain ⟨hj_k, hj_fire⟩ := Nat.find_spec hex
    refine Finset.mem_biUnion.mpr ⟨⟨jMin, hj_k⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_fire,
      fun j' hj' hf' => Nat.find_min hex hj' ⟨j'.2, hf'⟩⟩
  -- Total bound: `c * 2^(2n) ≤ 2^(k + 1) * 2^(2n) * √d * ∏_{j : Fin k} sLay j`.
  have hprod_all : prefProd (k - 1) = ∏ j : Fin k, (sLay j : ℝ) := by
    dsimp only [prefProd]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := j.2
    omega
  have hsum_all_pow : ∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ (k + 1) := by
    have hbij : ∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1) = ∑ t ∈ Finset.range k, (2 : ℝ) ^ (t + 1) := by
      refine Finset.sum_nbij (fun j => j.1) (fun j _ => Finset.mem_range.mpr j.2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hbij]
    have hgeom : ∀ m : ℕ, ∑ t ∈ Finset.range m, (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ (m + 1) - 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hgeom k]
    linarith
  have htotal : c * (2 ^ (2 * n) : ℝ) ≤
      (2 : ℝ) ^ (k + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ j : Fin k, (sLay j : ℝ) := by
    have h1 := hbal (!M.default)
    have h2 : ((Finset.univ.filter fun p => f p = !M.default).card : ℝ) ≤
        ∑ j : Fin k, ((covLayer j).card : ℝ) := by
      have hnat : (Finset.univ.filter fun p => f p = !M.default).card ≤
          ∑ j : Fin k, (covLayer j).card :=
        (Finset.card_le_card hcover_all).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have h3 : ∑ j : Fin k, ((covLayer j).card : ℝ) ≤
        ∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d *
          ∏ t : Fin k, (sLay t : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hcov := hcov_bound j.1 j.2
      have hp : prefProd j.1 ≤ ∏ t : Fin k, (sLay t : ℝ) := by
        rw [← hprod_all]; exact hpref_mono (by have := j.2; omega)
      have hnn : 0 ≤ (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d := by positivity
      exact hcov.trans (mul_le_mul_of_nonneg_left hp hnn)
    have h4 : ∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d *
          ∏ t : Fin k, (sLay t : ℝ) ≤
        (2 : ℝ) ^ (k + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ t : Fin k, (sLay t : ℝ) := by
      have heq : ∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d *
            ∏ t : Fin k, (sLay t : ℝ) =
          (∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1)) *
            ((2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ t : Fin k, (sLay t : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      have hnn : 0 ≤ (2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ t : Fin k, (sLay t : ℝ) := by
        refine mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      calc (∑ j : Fin k, (2 : ℝ) ^ (j.1 + 1)) *
              ((2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ t : Fin k, (sLay t : ℝ))
          ≤ (2 : ℝ) ^ (k + 1) * ((2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ t : Fin k, (sLay t : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_all_pow hnn
        _ = (2 : ℝ) ^ (k + 1) * (2 ^ (2 * n) : ℝ) * Real.sqrt d * ∏ t : Fin k, (sLay t : ℝ) := by
            ring
    exact (h1.trans h2).trans (h3.trans h4)
  -- Cancel `2 ^ (2n) > 0` and apply AM-GM!
  have h2n_pos : (0 : ℝ) < (2 ^ (2 * n) : ℝ) := by positivity
  have hcancel : c ≤ (2 : ℝ) ^ (k + 1) * Real.sqrt d * ∏ j : Fin k, (sLay j : ℝ) := by
    have : c * (2 ^ (2 * n) : ℝ) ≤
        ((2 : ℝ) ^ (k + 1) * Real.sqrt d * ∏ j : Fin k, (sLay j : ℝ)) * (2 ^ (2 * n) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right this h2n_pos
  have hamgm : ∏ j : Fin k, (sLay j : ℝ) ≤ ((L.size : ℝ) / (k : ℝ)) ^ k :=
    prod_le_div_pow_of_sum_le hk_ge1 (fun j => (sLay j : ℝ)) (L.size : ℝ)
      (fun _ => Nat.cast_nonneg _) (by exact_mod_cast hsLay_sum)
  have hpow_ineq : (c / 2) * d ^ (-(1 : ℝ) / 2) ≤ (2 * (L.size : ℝ) / (k : ℝ)) ^ k := by
    have h1 : c ≤ (2 : ℝ) ^ (k + 1) * Real.sqrt d * ((L.size : ℝ) / (k : ℝ)) ^ k :=
      hcancel.trans (mul_le_mul_of_nonneg_left hamgm (by positivity))
    have h2 : c / 2 ≤ Real.sqrt d * (2 * (L.size : ℝ) / (k : ℝ)) ^ k := by
      have hpow : (2 : ℝ) ^ (k + 1) * ((L.size : ℝ) / (k : ℝ)) ^ k =
          2 * (2 * (L.size : ℝ) / (k : ℝ)) ^ k := by
        rw [pow_succ, mul_div_assoc, mul_pow]; ring
      have h2' : c ≤ 2 * (Real.sqrt d * (2 * (L.size : ℝ) / (k : ℝ)) ^ k) := by
        calc c ≤ (2 : ℝ) ^ (k + 1) * Real.sqrt d * ((L.size : ℝ) / (k : ℝ)) ^ k := h1
          _ = Real.sqrt d * ((2 : ℝ) ^ (k + 1) * ((L.size : ℝ) / (k : ℝ)) ^ k) := by ring
          _ = 2 * (Real.sqrt d * (2 * (L.size : ℝ) / (k : ℝ)) ^ k) := by rw [hpow]; ring
      linarith
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    have hinv : d ^ (-(1 : ℝ) / 2) = (Real.sqrt d)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hd)]
      congr 1; ring
    rw [hinv, mul_comm, inv_mul_le_iff₀ hsqrt_pos]
    exact h2
  -- Raise both sides to the `(1 / k)`-th power!
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1k_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  have h1k_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_rpos]
    exact_mod_cast hk_ge1
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_ineq (le_of_lt h1k_pos)
  have hrhs_eq : ((2 * (L.size : ℝ) / (k : ℝ)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) =
      2 * (L.size : ℝ) / (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hk_rpos)
    rw [this, Real.rpow_one]
  rw [hrhs_eq, Real.mul_rpow (by positivity) (by positivity)] at hrpow
  have hc2_le : c / 2 ≤ (c / 2) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hle1 : c / 2 ≤ 1 := by linarith
    have hpos : 0 < c / 2 := by positivity
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 h1k_le1
  have hd_exp : (d ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / (k : ℝ)) = d ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
    rw [← Real.rpow_mul (le_of_lt hd)]
    congr 1; ring
  rw [hd_exp] at hrpow
  have hfinal : (c / 2) * d ^ (-(1 : ℝ) / (2 * (k : ℝ))) ≤ 2 * (L.size : ℝ) / (k : ℝ) :=
    (mul_le_mul_of_nonneg_right hc2_le (by positivity)).trans hrpow
  have hfinal2 : (c / 4) * (k : ℝ) * d ^ (-(1 : ℝ) / (2 * (k : ℝ))) ≤ (L.size : ℝ) := by
    have := (le_div_iff₀ hk_rpos).mp hfinal
    linarith
  simpa [hk_eq] using hfinal2

/-- Balance of the inner product function `IP_n`: for every `n ≥ 1` and `b : Bool`,
`|{p | ipFn p = b}| ≥ (1 / 4) * 2 ^ (2 * n)`. -/
theorem ipFn_balanced {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (1 / 4 : ℝ) * (2 ^ (2 * n) : ℝ) ≤
      ((Finset.univ.filter fun p : BitString n × BitString n => ipFn p = b).card : ℝ) := by
  classical
  have hodd := Cslib.BitString.two_mul_card_dotProduct_eq_true_add_two_pow (ι := Fin n)
  simp only [Fintype.card_fin] at hodd
  have htrue_eq : (Finset.univ.filter fun p : BitString n × BitString n => ipFn p = true) =
      Finset.univ.filter fun p : BitString n × BitString n => p.1 ⬝ᵥ p.2 = true := rfl
  have htot : (Finset.univ.filter fun p : BitString n × BitString n => ipFn p = true).card +
      (Finset.univ.filter fun p : BitString n × BitString n => ipFn p = false).card =
        2 ^ n * 2 ^ n := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : (Finset.univ.filter fun p : BitString n × BitString n => ipFn p = true) ∪
          (Finset.univ.filter fun p : BitString n × BitString n => ipFn p = false) =
            Finset.univ := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases ipFn p <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_prod]
      simp [Fintype.card_bool]
    · rw [Finset.disjoint_left]
      intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; cases h2'
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  have h2ge : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h2nR : (2 ^ (2 * n) : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by exact_mod_cast h2n
  have hoddR : 2 * ((Finset.univ.filter fun p : BitString n × BitString n =>
      ipFn p = true).card : ℝ) + (2 ^ n : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
    exact_mod_cast hodd
  have htotR : ((Finset.univ.filter fun p : BitString n × BitString n =>
        ipFn p = true).card : ℝ) +
      ((Finset.univ.filter fun p : BitString n × BitString n =>
        ipFn p = false).card : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
    exact_mod_cast htot
  have h2geR : (2 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h2ge
  cases b
  · rw [h2nR]
    nlinarith
  · rw [h2nR]
    nlinarith

/-- **Corollary 41**: Every `ELDL` of alternation depth `k` computing the inner product function
`IP_n` (`n ≥ 1`) has `k ≥ 1` and size at least `(1 / 16) * k * 2 ^ (n / (4 * k))`. -/
theorem ip_eldl_size_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (L : DecisionList (BitString n × BitString n))
    (hELTF : L.UsesClass IsELTF₂) (hcomp : L.Computes ipFn) :
    1 ≤ L.altDepth ∧
      (1 / 16 : ℝ) * (L.altDepth : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (4 * (L.altDepth : ℝ))) ≤
        (L.size : ℝ) := by
  have hdisc_sq := Cslib.Communication.discrepancy_dotProduct_sq_mul_two_pow_le n
  have hcurry : Function.curry (ipFn (n := n)) = fun x y : BitString n => x ⬝ᵥ y := rfl
  let d : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 2)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  have hdisc_le : Cslib.Communication.discrepancy
      (PMF.uniformOfFintype (BitString n × BitString n)) (Function.curry ipFn) ≤ d := by
    rw [hcurry]
    have hnn := Cslib.Communication.discrepancy_nonneg
      (ν := PMF.uniformOfFintype (BitString n × BitString n))
      (f := fun x y : BitString n => x ⬝ᵥ y)
    have hsq_eq : d ^ 2 * (2 : ℝ) ^ n = 1 := by
      dsimp only [d]
      have hpow2 : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hpow2, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num),
        neg_add_cancel, Real.rpow_zero]
    have hsq_le : (Cslib.Communication.discrepancy
        (PMF.uniformOfFintype (BitString n × BitString n))
        (fun x y : BitString n => x ⬝ᵥ y)) ^ 2 ≤ d ^ 2 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmul : (Cslib.Communication.discrepancy
          (PMF.uniformOfFintype (BitString n × BitString n))
          (fun x y : BitString n => x ⬝ᵥ y)) ^ 2 * (2 : ℝ) ^ n ≤ d ^ 2 * (2 : ℝ) ^ n := by
        rw [hsq_eq]; exact hdisc_sq
      exact le_of_mul_le_mul_right hmul h2pos
    nlinarith [sq_nonneg (d - Cslib.Communication.discrepancy
      (PMF.uniformOfFintype (BitString n × BitString n))
      (fun x y : BitString n => x ⬝ᵥ y))]
  obtain ⟨hk_pos, hsz⟩ := eldl_size_lower_bound_of_discrepancy hd_pos
    (by norm_num : (0 : ℝ) < 1 / 4) hdisc_le (ipFn_balanced hn) L hELTF hcomp
  refine ⟨hk_pos, ?_⟩
  have hrpow_eq : d ^ (-(1 : ℝ) / (2 * (L.altDepth : ℝ))) =
      (2 : ℝ) ^ ((n : ℝ) / (4 * (L.altDepth : ℝ))) := by
    dsimp only [d]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hrpow_eq] at hsz
  have hconst : ((1 / 4 : ℝ) / 4) = (1 / 16 : ℝ) := by norm_num
  rwa [hconst] at hsz

end DiscrepancyBounds

end Papers.lipics_icalp_2026_148
