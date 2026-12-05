module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.lipics_icalp_2026_132.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.lipics_icalp_2026_132.PermUpperLower

/-!
# Degree Truncation over Min-Plus Semirings (`§3.3`)

If a multivariate polynomial `P` is functionally equal over `R` (`MinPlusReal`) or `R⁺`
(`MinPlusNNReal`) to a polynomial `h` of total degree at most `D`, then its formal degree-`≤ D`
truncation `truncPoly D P` is also functionally equal to `h`. The proof evaluates along a positive
Vandermonde ray avoiding the finitely many pairwise affine tie hyperplanes between high-degree
monomials of `P` and monomials of `h`.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- Total degree of a monomial exponent vector `m : Fin N →₀ ℕ`. -/
@[expose] def monomDeg {N : ℕ} (m : Fin N →₀ ℕ) : ℕ :=
  ∑ i : Fin N, m i

theorem monomDeg_eq {N : ℕ} (m : Fin N →₀ ℕ) : monomDeg m = ∑ i : Fin N, m i := rfl

theorem monomDeg_eq_sum {N : ℕ} (m : Fin N →₀ ℕ) :
    monomDeg m = m.sum (fun _ k => k) := by
  rw [monomDeg, Finsupp.sum_fintype]
  intro _
  rfl

theorem monomDeg_add {N : ℕ} (a b : Fin N →₀ ℕ) :
    monomDeg (a + b) = monomDeg a + monomDeg b := by
  simp [monomDeg, Finset.sum_add_distrib]

/-- Formal degree-`≤ D` truncation of a multivariate polynomial. -/
@[expose] noncomputable def truncPoly {N : ℕ} {K : Type*} [CommSemiring K]
    (D : ℕ) (P : MvPolynomial (Fin N) K) : MvPolynomial (Fin N) K :=
  ∑ m ∈ P.support.filter (fun m => monomDeg m ≤ D), MvPolynomial.monomial m (P.coeff m)

theorem truncPoly_eq {N : ℕ} {K : Type*} [CommSemiring K]
    (D : ℕ) (P : MvPolynomial (Fin N) K) :
    truncPoly D P =
      ∑ m ∈ P.support.filter (fun m => monomDeg m ≤ D), MvPolynomial.monomial m (P.coeff m) := rfl

private noncomputable def highPoly {N : ℕ} {K : Type*} [CommSemiring K]
    (D : ℕ) (P : MvPolynomial (Fin N) K) : MvPolynomial (Fin N) K :=
  ∑ m ∈ P.support.filter (fun m => D < monomDeg m), MvPolynomial.monomial m (P.coeff m)

private theorem truncPoly_add_highPoly {N : ℕ} {K : Type*} [CommSemiring K]
    (D : ℕ) (P : MvPolynomial (Fin N) K) :
    truncPoly D P + highPoly D P = P := by
  classical
  rw [truncPoly, highPoly, ← Finset.sum_union]
  · have hpart : P.support.filter (fun m => monomDeg m ≤ D) ∪
        P.support.filter (fun m => D < monomDeg m) = P.support := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      · intro hm
        rcases le_or_gt (monomDeg m) D with h | h
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr ⟨hm, h⟩
    rw [hpart]
    exact P.as_sum.symm
  · rw [Finset.disjoint_filter]
    intro m _ h1 h2
    omega

theorem totalDegree_truncPoly_le {N : ℕ} {K : Type*} [CommSemiring K]
    (D : ℕ) (P : MvPolynomial (Fin N) K) :
    (truncPoly D P).totalDegree ≤ D := by
  rw [truncPoly]
  refine totalDegree_finsetSum_le fun m hm => ?_
  have hdeg : monomDeg m ≤ D := (Finset.mem_filter.mp hm).2
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype]
  · exact hdeg
  · intro _; rfl

private theorem coeff_mem_highPoly {N : ℕ} {K : Type*} [CommSemiring K]
    {D : ℕ} {P : MvPolynomial (Fin N) K} {m : Fin N →₀ ℕ}
    (hm : m ∈ (highPoly D P).support) :
    m ∈ P.support ∧ D < monomDeg m ∧ (highPoly D P).coeff m = P.coeff m := by
  classical
  have hmem : m ∈ P.support.filter (fun m => D < monomDeg m) := by
    by_contra hnot
    have hc0 : (∑ a ∈ P.support.filter (fun m => D < monomDeg m),
        (MvPolynomial.monomial a (P.coeff a)).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h; exact absurd ha hnot
      · rfl
    have hcoeff : (highPoly D P).coeff m = 0 := by
      rw [highPoly, MvPolynomial.coeff_sum]
      exact hc0
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
  have hflt := Finset.mem_filter.mp hmem
  refine ⟨hflt.1, hflt.2, ?_⟩
  rw [highPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro b _ hbm
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro hbm'
    exact absurd hbm' hbm
  · intro hnot
    exact absurd hmem hnot

private theorem bCode_eq_iff {N B : ℕ} (f g : Fin N → ℕ)
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B)
    (heq : ∑ i : Fin N, f i * B ^ i.val = ∑ i : Fin N, g i * B ^ i.val) :
    f = g := by
  induction N with
  | zero =>
    funext i
    exact i.elim0
  | succ N ih =>
    have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have hf0 : f 0 < B := hf 0
    have hg0 : g 0 < B := hg 0
    have hsplit : ∀ h : Fin (N + 1) → ℕ,
        ∑ i : Fin (N + 1), h i * B ^ i.val =
          h 0 + B * ∑ j : Fin N, h j.succ * B ^ j.val := fun h => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit f, hsplit g] at heq
    have h0mod : f 0 = g 0 := by
      have h1 := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at h1
      exact h1
    have hrest : ∑ j : Fin N, f j.succ * B ^ j.val = ∑ j : Fin N, g j.succ * B ^ j.val := by
      have h1 := congrArg (· / B) (by rw [h0mod] at heq; exact heq :
        g 0 + B * ∑ j : Fin N, f j.succ * B ^ j.val =
          g 0 + B * ∑ j : Fin N, g j.succ * B ^ j.val)
      rw [Nat.add_mul_div_left _ _ hB0, Nat.add_mul_div_left _ _ hB0,
        Nat.div_eq_of_lt hg0, zero_add, zero_add] at h1
      exact h1
    have hsuc := ih (fun j => f j.succ) (fun j => g j.succ)
      (fun j => hf j.succ) (fun j => hg j.succ) hrest
    funext i
    induction i using Fin.cases with
    | zero => exact h0mod
    | succ j => exact congrFun hsuc j

private theorem minTropical_exists_mem_eq_sum {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {ι : Type*} (s : Finset ι) (f : ι → MinTropical R) (hs : s.Nonempty) :
    ∃ a ∈ s, ∑ i ∈ s, f i = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s' ha ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
    · obtain ⟨b, hb, hbeq⟩ := ih hs'
      rw [Finset.sum_insert ha, hbeq]
      rcases le_total (f a) (f b) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a s', MinTropical.add_eq_left hle⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, MinTropical.add_eq_right hle⟩

private theorem polyFunEq_truncPoly_of_embed {R : Type*}
    [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (toReal : R →+ ℝ) (hmono : StrictMono toReal)
    (fromNNReal : NNReal →+ R) (htoreal : ∀ t : NNReal, toReal (fromNNReal t) = (t : ℝ))
    {N D : ℕ} {P h : MvPolynomial (Fin N) (MinTropical (WithTop R))}
    (hEq : PolyFunEq P h) (hdeg : h.totalDegree ≤ D) :
    PolyFunEq (truncPoly D P) h := by
  classical
  intro x₀
  have htrunc_ge : eval x₀ P ≤ eval x₀ (truncPoly D P) := by
    nth_rw 1 [← truncPoly_add_highPoly D P]
    rw [map_add]
    rcases le_total (eval x₀ (truncPoly D P)) (eval x₀ (highPoly D P)) with hle | hle
    · rw [MinTropical.add_eq_left hle]
    · rw [MinTropical.add_eq_right hle]; exact hle
  rw [hEq x₀] at htrunc_ge
  apply le_antisymm _ htrunc_ge
  by_contra! hlt
  have hh_ne0 : eval x₀ h ≠ 0 := fun h0 => by
    rw [h0] at hlt
    exact (not_lt_of_ge (MinTropical.le_zero (eval x₀ (truncPoly D P)))) hlt
  have hP_lt : eval x₀ (highPoly D P) < eval x₀ (truncPoly D P) := by
    have hpeq : eval x₀ h = eval x₀ (truncPoly D P) + eval x₀ (highPoly D P) := by
      rw [← hEq x₀]
      nth_rw 1 [← truncPoly_add_highPoly D P]
      rw [map_add]
    rcases le_total (eval x₀ (truncPoly D P)) (eval x₀ (highPoly D P)) with hle | hle
    · rw [MinTropical.add_eq_left hle] at hpeq
      exact absurd hpeq (ne_of_lt hlt)
    · have heq' : eval x₀ h = eval x₀ (highPoly D P) := by
        rwa [MinTropical.add_eq_right hle] at hpeq
      rwa [← heq']
  have hh_eq_high : eval x₀ (highPoly D P) = eval x₀ h := by
    have hpeq : eval x₀ h = eval x₀ (truncPoly D P) + eval x₀ (highPoly D P) := by
      rw [← hEq x₀]
      nth_rw 1 [← truncPoly_add_highPoly D P]
      rw [map_add]
    rw [MinTropical.add_eq_right (le_of_lt hP_lt)] at hpeq
    exact hpeq.symm
  have hhigh_ne : (highPoly D P).support.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hp0 : highPoly D P = 0 := by rw [← MvPolynomial.support_eq_empty]; exact hem
    rw [hp0, map_zero] at hP_lt
    exact (not_lt_of_ge (MinTropical.le_zero (eval x₀ (truncPoly D P)))) hP_lt
  have hm₀_ex : ∃ m₀ ∈ (highPoly D P).support,
      eval x₀ (highPoly D P) = eval x₀ (MvPolynomial.monomial m₀ ((highPoly D P).coeff m₀)) := by
    have hsum : eval x₀ (highPoly D P) =
        ∑ m ∈ (highPoly D P).support,
          eval x₀ (MvPolynomial.monomial m ((highPoly D P).coeff m)) := by
      conv_lhs => rw [(highPoly D P).as_sum, map_sum]
    obtain ⟨m₀, hm₀, hmin⟩ := minTropical_exists_mem_eq_sum (highPoly D P).support
      (fun m => eval x₀ (MvPolynomial.monomial m ((highPoly D P).coeff m))) hhigh_ne
    exact ⟨m₀, hm₀, hsum.trans hmin⟩
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := hm₀_ex
  have hm₀_fin : ∀ i, m₀ i ≠ 0 → x₀ i ≠ 0 := by
    intro i hi hxi
    have hev0 : eval x₀ (MvPolynomial.monomial m₀ ((highPoly D P).coeff m₀)) = 0 := by
      rw [eval_monomial, Finsupp.prod]
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simp [hxi, zero_pow hi])
    rw [hev0] at hm₀_eq
    have h0eq : eval x₀ h = 0 := hh_eq_high.symm.trans hm₀_eq
    exact hh_ne0 h0eq
  let B : ℕ := max P.totalDegree h.totalDegree + 2
  let code : (Fin N →₀ ℕ) → ℕ := fun m => ∑ i : Fin N, m i * B ^ i.val
  let ray : NNReal → Fin N → MinTropical (WithTop R) := fun t i =>
    match (x₀ i).untrop with
    | ⊤ => 0
    | (r : R) => MinTropical.trop ((r + fromNNReal (t * (B : NNReal) ^ i.val) : R) : WithTop R)
  have hray_ge : ∀ (t : NNReal) (i : Fin N), x₀ i ≤ ray t i := by
    intro t i
    change (x₀ i).untrop ≤ (ray t i).untrop
    dsimp only [ray]
    cases hxi : (x₀ i).untrop with
    | top => exact le_rfl
    | coe r =>
      simp only [MinTropical.untrop_trop, WithTop.coe_le_coe, ← hmono.le_iff_le, map_add, htoreal]
      exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
  have hray_zero_iff : ∀ (t : NNReal) (i : Fin N), ray t i = 0 ↔ x₀ i = 0 := by
    intro t i
    dsimp only [ray]
    cases hxi : (x₀ i).untrop with
    | top =>
      exact ⟨fun _ => MinTropical.untrop_injective hxi, fun _ => rfl⟩
    | coe r =>
      constructor
      · intro h0
        have := congrArg MinTropical.untrop h0
        simp at this
      · intro hx0
        have htop : (x₀ i).untrop = ⊤ := congrArg MinTropical.untrop hx0
        exact absurd (htop.symm.trans hxi) WithTop.top_ne_coe
  have hmono_ray : ∀ (Q : MvPolynomial (Fin N) (MinTropical (WithTop R))) (m : Fin N →₀ ℕ),
      Q.coeff m ≠ 0 → (∀ i, m i ≠ 0 → x₀ i ≠ 0) →
      ∃ a₀ : ℝ, (∀ t : NNReal, ∃ r : R,
        (eval (ray t) (MvPolynomial.monomial m (Q.coeff m))).untrop = (r : WithTop R) ∧
          toReal r = a₀ + (t : ℝ) * (code m : ℝ)) := by
    intro Q m hQc hfin
    have hx_ex : ∀ i : Fin N, m i ≠ 0 → ∃ r : R, (x₀ i).untrop = (r : WithTop R) := fun i hi =>
      (WithTop.ne_top_iff_exists.mp (fun ht => hfin i hi (MinTropical.untrop_injective ht))).imp
        fun _ h => h.symm
    have hc_ex : ∃ rc : R, (Q.coeff m).untrop = (rc : WithTop R) :=
      (WithTop.ne_top_iff_exists.mp (fun ht => hQc (MinTropical.untrop_injective ht))).imp
        fun _ h => h.symm
    obtain ⟨rc, hrc⟩ := hc_ex
    let r₀ : Fin N → R := fun i =>
      match (x₀ i).untrop with
      | ⊤ => 0
      | (r : R) => r
    have hr₀_eq : ∀ i, m i ≠ 0 → (x₀ i).untrop = (r₀ i : WithTop R) := fun i hi => by
      obtain ⟨r, hr⟩ := hx_ex i hi
      simp only [r₀, hr]
    refine ⟨toReal rc + ∑ i : Fin N, (m i : ℝ) * toReal (r₀ i), fun t => ?_⟩
    let valR : R := rc + ∑ i : Fin N, m i • (r₀ i + fromNNReal (t * (B : NNReal) ^ i.val))
    refine ⟨valR, ?_, ?_⟩
    · have hprod : ∀ s : Finset (Fin N), (∀ i ∈ s, m i ≠ 0) →
          (∏ i ∈ s, ray t i ^ m i).untrop =
            ((∑ i ∈ s, m i • (r₀ i + fromNNReal (t * (B : NNReal) ^ i.val)) : R) :
              WithTop R) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, WithTop.coe_add, MinTropical.untrop_mul,
            ih fun i hi => hs i (Finset.mem_insert_of_mem hi)]
          congr 1
          have ha_ne : m a ≠ 0 := hs a (Finset.mem_insert_self a s')
          have ha_eq := hr₀_eq a ha_ne
          have hray_a : (ray t a).untrop =
              ((r₀ a + fromNNReal (t * (B : NNReal) ^ a.val) : R) : WithTop R) := by
            dsimp only [ray]
            cases hxa : (x₀ a).untrop with
            | top => exact absurd (hxa.symm.trans ha_eq) WithTop.top_ne_coe
            | coe r =>
              have hreq : r = r₀ a := WithTop.coe_injective (hxa.symm.trans ha_eq)
              rw [hreq, MinTropical.untrop_trop]
          have hpow : ∀ k : ℕ, (ray t a ^ k).untrop =
              ((k • (r₀ a + fromNNReal (t * (B : NNReal) ^ a.val)) : R) : WithTop R) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, MinTropical.untrop_mul, ihk, hray_a, ← WithTop.coe_add, succ_nsmul]
          exact hpow (m a)
      rw [eval_monomial, MinTropical.untrop_mul, hrc, Finsupp.prod]
      have hpr := hprod m.support (fun i hi => Finsupp.mem_support_iff.mp hi)
      have hsum_all : ∑ i : Fin N, m i • (r₀ i + fromNNReal (t * (B : NNReal) ^ i.val)) =
          ∑ i ∈ m.support, m i • (r₀ i + fromNNReal (t * (B : NNReal) ^ i.val)) :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          have := Finsupp.notMem_support_iff.mp hi
          simp [this]).symm
      rw [hpr, ← hsum_all, ← WithTop.coe_add]
    · simp only [valR, map_add, map_sum, map_nsmul, nsmul_eq_mul, htoreal, NNReal.coe_mul,
        NNReal.coe_pow, NNReal.coe_natCast]
      have hcode_split : (code m : ℝ) = ∑ i : Fin N, (m i : ℝ) * (B : ℝ) ^ i.val := by
        simp [code, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      rw [hcode_split, Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm]
      ring
  let highFin := (highPoly D P).support.filter (fun m => ∀ i, m i ≠ 0 → x₀ i ≠ 0)
  let hFin := h.support.filter (fun m => ∀ i, m i ≠ 0 → x₀ i ≠ 0)
  have hm₀_highFin : m₀ ∈ highFin := Finset.mem_filter.mpr ⟨hm₀, hm₀_fin⟩
  have ha_high : ∀ m ∈ highFin, ∃ a : ℝ, ∀ t : NNReal, ∃ r : R,
      (eval (ray t) (MvPolynomial.monomial m ((highPoly D P).coeff m))).untrop = (r : WithTop R) ∧
        toReal r = a + (t : ℝ) * (code m : ℝ) := fun m hm =>
    hmono_ray (highPoly D P) m (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm).1)
      (Finset.mem_filter.mp hm).2
  have ha_h : ∀ m ∈ hFin, ∃ a : ℝ, ∀ t : NNReal, ∃ r : R,
      (eval (ray t) (MvPolynomial.monomial m (h.coeff m))).untrop = (r : WithTop R) ∧
        toReal r = a + (t : ℝ) * (code m : ℝ) := fun m hm =>
    hmono_ray h m (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm).1)
      (Finset.mem_filter.mp hm).2
  choose aHigh haHigh using fun m : {m // m ∈ highFin} => ha_high m.1 m.2
  choose aH haH using fun m : {m // m ∈ hFin} => ha_h m.1 m.2
  let crossRoot : {m // m ∈ highFin} → {m // m ∈ hFin} → ℝ := fun m₁ m₂ =>
    (aH m₂ - aHigh m₁) / ((code m₁.1 : ℝ) - (code m₂.1 : ℝ))
  let posRoots : Finset ℝ :=
    (Finset.univ : Finset ({m // m ∈ highFin} × {m // m ∈ hFin})).image
      (fun p => if 0 < crossRoot p.1 p.2 then crossRoot p.1 p.2 else 1)
  let rMin : ℝ := insert 1 posRoots |>.min' (Finset.insert_nonempty _ _)
  have hrMin_pos : 0 < rMin := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx'
      split_ifs with hp
      · exact hp
      · exact zero_lt_one
  have hm₀_val := haHigh ⟨m₀, hm₀_highFin⟩ 0
  obtain ⟨rm₀, hm₀_eval0, hm₀_real0⟩ := hm₀_val
  have hm₀_ray0 : ray 0 = x₀ := by
    funext i
    dsimp only [ray]
    cases hxi : (x₀ i).untrop with
    | top => exact (MinTropical.untrop_injective hxi).symm
    | coe r =>
      apply MinTropical.untrop_injective
      simp [hxi.symm]
  rw [hm₀_ray0, ← hm₀_eq] at hm₀_eval0
  let tBound : ℝ :=
    match (eval x₀ (truncPoly D P)).untrop with
    | ⊤ => rMin / 2
    | (rt : R) => min (rMin / 2) ((toReal rt - toReal rm₀) / ((code m₀ : ℝ) + 1) / 2)
  have htBound_pos : 0 < tBound := by
    dsimp only [tBound]
    cases htr : (eval x₀ (truncPoly D P)).untrop with
    | top => linarith
    | coe rt =>
      have hltR : rm₀ < rt := by
        rw [← WithTop.coe_lt_coe, ← hm₀_eval0, ← htr]
        exact hP_lt
      have hlt_real : toReal rm₀ < toReal rt := hmono hltR
      have hpos1 : 0 < (toReal rt - toReal rm₀) / ((code m₀ : ℝ) + 1) / 2 := by
        apply div_pos (div_pos (sub_pos.mpr hlt_real) (by positivity)) (by norm_num)
      exact lt_min (by linarith) hpos1
  let tStar : NNReal := ⟨tBound, le_of_lt htBound_pos⟩
  have htStar_pos : 0 < (tStar : ℝ) := htBound_pos
  have htStar_lt_rMin : (tStar : ℝ) < rMin := by
    have hle : (tStar : ℝ) ≤ rMin / 2 := by
      change tBound ≤ rMin / 2
      dsimp only [tBound]
      split
      · exact le_rfl
      · exact min_le_left _ _
    linarith
  have hhigh_lt_trunc : eval (ray tStar) (highPoly D P) < eval (ray tStar) (truncPoly D P) := by
    obtain ⟨r₀, hr₀_eq, hr₀_real⟩ := haHigh ⟨m₀, hm₀_highFin⟩ tStar
    have hle_m₀ : eval (ray tStar) (highPoly D P) ≤
        eval (ray tStar) (MvPolynomial.monomial m₀ ((highPoly D P).coeff m₀)) := by
      conv_lhs => rw [(highPoly D P).as_sum, map_sum]
      rw [← Finset.add_sum_erase _ _ hm₀]
      rcases le_total
          (eval (ray tStar) (MvPolynomial.monomial m₀ ((highPoly D P).coeff m₀)))
          (∑ i ∈ (highPoly D P).support.erase m₀,
            eval (ray tStar) (MvPolynomial.monomial i ((highPoly D P).coeff i))) with hle | hle
      · rw [MinTropical.add_eq_left hle]
      · rw [MinTropical.add_eq_right hle]; exact hle
    refine lt_of_le_of_lt hle_m₀ ?_
    change (eval (ray tStar) (MvPolynomial.monomial m₀ ((highPoly D P).coeff m₀))).untrop <
      (eval (ray tStar) (truncPoly D P)).untrop
    rw [hr₀_eq]
    have htr_le : eval x₀ (truncPoly D P) ≤ eval (ray tStar) (truncPoly D P) :=
      mvPolynomial_eval_mono (truncPoly D P) (hray_ge tStar)
    have htr_untrop :
        (eval x₀ (truncPoly D P)).untrop ≤ (eval (ray tStar) (truncPoly D P)).untrop :=
      htr_le
    refine lt_of_lt_of_le ?_ htr_untrop
    cases htr_eq : (eval x₀ (truncPoly D P)).untrop with
    | top => exact WithTop.coe_lt_top _
    | coe rt =>
      rw [WithTop.coe_lt_coe, ← hmono.lt_iff_lt, hr₀_real]
      have hreal0 : aHigh ⟨m₀, hm₀_highFin⟩ = toReal rm₀ := by
        simpa using hm₀_real0.symm
      have ht_le : (tStar : ℝ) ≤ (toReal rt - toReal rm₀) / ((code m₀ : ℝ) + 1) / 2 := by
        change tBound ≤ _
        dsimp only [tBound]
        rw [htr_eq]
        exact min_le_right _ _
      have hltR : rm₀ < rt := by
        rw [← WithTop.coe_lt_coe, ← hm₀_eval0, ← htr_eq]
        exact hP_lt
      have hsub_pos : 0 < toReal rt - toReal rm₀ := sub_pos.mpr (hmono hltR)
      have hc0_pos : (0 : ℝ) < (code m₀ : ℝ) + 1 := by positivity
      calc aHigh ⟨m₀, hm₀_highFin⟩ + (tStar : ℝ) * (code m₀ : ℝ)
          = toReal rm₀ + (tStar : ℝ) * (code m₀ : ℝ) := by rw [hreal0]
        _ ≤ toReal rm₀ +
            ((toReal rt - toReal rm₀) / ((code m₀ : ℝ) + 1) / 2) * (code m₀ : ℝ) := by
          gcongr
        _ ≤ toReal rm₀ + (toReal rt - toReal rm₀) / 2 := by
          have hmul : ((toReal rt - toReal rm₀) / ((code m₀ : ℝ) + 1) / 2) * (code m₀ : ℝ) ≤
              (toReal rt - toReal rm₀) / 2 := by
            rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        _ < toReal rt := by linarith
  have hh_eq_high_t : eval (ray tStar) (highPoly D P) = eval (ray tStar) h := by
    have hpeq : eval (ray tStar) h =
        eval (ray tStar) (truncPoly D P) + eval (ray tStar) (highPoly D P) := by
      rw [← hEq (ray tStar)]
      nth_rw 1 [← truncPoly_add_highPoly D P]
      rw [map_add]
    rw [MinTropical.add_eq_right (le_of_lt hhigh_lt_trunc)] at hpeq
    exact hpeq.symm
  have hh_t_ne0 : eval (ray tStar) h ≠ 0 := by
    rw [← hh_eq_high_t]
    intro h0
    have hlt' : (eval (ray tStar) (highPoly D P)).untrop <
        (eval (ray tStar) (truncPoly D P)).untrop := hhigh_lt_trunc
    have htop : (eval (ray tStar) (highPoly D P)).untrop = ⊤ := congrArg MinTropical.untrop h0
    rw [htop] at hlt'
    exact (not_lt_of_ge le_top) hlt'
  have hm₁_ex : ∃ m₁ ∈ (highPoly D P).support,
      eval (ray tStar) (highPoly D P) =
        eval (ray tStar) (MvPolynomial.monomial m₁ ((highPoly D P).coeff m₁)) := by
    have hsum : eval (ray tStar) (highPoly D P) =
        ∑ m ∈ (highPoly D P).support,
          eval (ray tStar) (MvPolynomial.monomial m ((highPoly D P).coeff m)) := by
      conv_lhs => rw [(highPoly D P).as_sum, map_sum]
    obtain ⟨m₁, hm₁, hmin⟩ := minTropical_exists_mem_eq_sum (highPoly D P).support
      (fun m => eval (ray tStar) (MvPolynomial.monomial m ((highPoly D P).coeff m))) hhigh_ne
    exact ⟨m₁, hm₁, hsum.trans hmin⟩
  obtain ⟨m₁, hm₁, hm₁_eq⟩ := hm₁_ex
  have hh_ne : h.support.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hp0 : h = 0 := by rw [← MvPolynomial.support_eq_empty]; exact hem
    exact hh_t_ne0 (by simp [hp0])
  have hm₂_ex : ∃ m₂ ∈ h.support,
      eval (ray tStar) h = eval (ray tStar) (MvPolynomial.monomial m₂ (h.coeff m₂)) := by
    have hsum : eval (ray tStar) h =
        ∑ m ∈ h.support, eval (ray tStar) (MvPolynomial.monomial m (h.coeff m)) := by
      conv_lhs => rw [h.as_sum, map_sum]
    obtain ⟨m₂, hm₂, hmin⟩ := minTropical_exists_mem_eq_sum h.support
      (fun m => eval (ray tStar) (MvPolynomial.monomial m (h.coeff m))) hh_ne
    exact ⟨m₂, hm₂, hsum.trans hmin⟩
  obtain ⟨m₂, hm₂, hm₂_eq⟩ := hm₂_ex
  have hm₁_fin : m₁ ∈ highFin := by
    refine Finset.mem_filter.mpr ⟨hm₁, fun i hi hxi => ?_⟩
    have hev0 : eval (ray tStar) (MvPolynomial.monomial m₁ ((highPoly D P).coeff m₁)) = 0 := by
      rw [eval_monomial, Finsupp.prod]
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        (by simp [(hray_zero_iff tStar i).mpr hxi, zero_pow hi])
    rw [hev0] at hm₁_eq
    exact hh_t_ne0 (hh_eq_high_t.symm.trans hm₁_eq)
  have hm₂_fin : m₂ ∈ hFin := by
    refine Finset.mem_filter.mpr ⟨hm₂, fun i hi hxi => ?_⟩
    have hev0 : eval (ray tStar) (MvPolynomial.monomial m₂ (h.coeff m₂)) = 0 := by
      rw [eval_monomial, Finsupp.prod]
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
        (by simp [(hray_zero_iff tStar i).mpr hxi, zero_pow hi])
    rw [hev0] at hm₂_eq
    exact hh_t_ne0 hm₂_eq
  have hne_deg : m₁ ≠ m₂ := by
    intro heq
    have hm1_deg : D < monomDeg m₁ := (coeff_mem_highPoly hm₁).2.1
    have hm2_deg : monomDeg m₂ ≤ D := by
      rw [monomDeg_eq_sum]
      exact (MvPolynomial.le_totalDegree hm₂).trans hdeg
    subst heq
    omega
  have hm₁_lt_B : ∀ i, m₁ i < B := fun i => by
    have hPmem := (coeff_mem_highPoly hm₁).1
    have hle_deg : m₁ i ≤ P.totalDegree := by
      calc m₁ i ≤ ∑ j : Fin N, m₁ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = m₁.sum (fun _ k => k) := monomDeg_eq_sum m₁
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hPmem
    omega
  have hm₂_lt_B : ∀ i, m₂ i < B := fun i => by
    have hle_deg : m₂ i ≤ h.totalDegree := by
      calc m₂ i ≤ ∑ j : Fin N, m₂ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = m₂.sum (fun _ k => k) := monomDeg_eq_sum m₂
        _ ≤ h.totalDegree := MvPolynomial.le_totalDegree hm₂
    omega
  have hcode_ne : code m₁ ≠ code m₂ := fun hc =>
    hne_deg (Finsupp.ext (congrFun (bCode_eq_iff m₁ m₂ hm₁_lt_B hm₂_lt_B hc)))
  obtain ⟨r₁, hr₁_eval, hr₁_real⟩ := haHigh ⟨m₁, hm₁_fin⟩ tStar
  obtain ⟨r₂, hr₂_eval, hr₂_real⟩ := haH ⟨m₂, hm₂_fin⟩ tStar
  have hr_eq : r₁ = r₂ := by
    apply WithTop.coe_injective
    rw [← hr₁_eval, ← hr₂_eval, ← hm₁_eq, ← hm₂_eq, hh_eq_high_t]
  have hreal_eq : aHigh ⟨m₁, hm₁_fin⟩ + (tStar : ℝ) * (code m₁ : ℝ) =
      aH ⟨m₂, hm₂_fin⟩ + (tStar : ℝ) * (code m₂ : ℝ) := by
    rw [← hr₁_real, ← hr₂_real, hr_eq]
  have hslope_ne : (code m₁ : ℝ) - (code m₂ : ℝ) ≠ 0 := by
    intro h0
    exact hcode_ne (Nat.cast_injective (sub_eq_zero.mp h0))
  have ht_root : (tStar : ℝ) = crossRoot ⟨m₁, hm₁_fin⟩ ⟨m₂, hm₂_fin⟩ := by
    dsimp only [crossRoot]
    rw [eq_div_iff hslope_ne]
    linarith
  have hr_mem : (tStar : ℝ) ∈ insert 1 posRoots := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(⟨m₁, hm₁_fin⟩, ⟨m₂, hm₂_fin⟩),
      Finset.mem_univ _, ?_⟩)
    rw [← ht_root, ite_eq_left_iff]
    intro hn
    exact absurd htStar_pos hn
  exact (not_lt_of_ge (Finset.min'_le _ _ hr_mem)) htStar_lt_rMin

/-- **Degree Truncation (`§3.3`) over `R` (`MinPlusReal`)**: if `P` functionally equals `h` with
`h.totalDegree ≤ D`, then `truncPoly D P` also functionally equals `h`. -/
theorem polyFunEq_truncPoly_real {N D : ℕ} {P h : MvPolynomial (Fin N) MinPlusReal}
    (hEq : PolyFunEq P h) (hdeg : h.totalDegree ≤ D) :
    PolyFunEq (truncPoly D P) h :=
  polyFunEq_truncPoly_of_embed (AddMonoidHom.id ℝ) strictMono_id NNReal.toRealHom
    (fun _ => rfl) hEq hdeg

/-- **Degree Truncation (`§3.3`) over `R⁺` (`MinPlusNNReal`)**: if `P` functionally equals `h` with
`h.totalDegree ≤ D`, then `truncPoly D P` also functionally equals `h`. -/
theorem polyFunEq_truncPoly_nnreal {N D : ℕ} {P h : MvPolynomial (Fin N) MinPlusNNReal}
    (hEq : PolyFunEq P h) (hdeg : h.totalDegree ≤ D) :
    PolyFunEq (truncPoly D P) h :=
  polyFunEq_truncPoly_of_embed NNReal.toRealHom (Subtype.strictMono_coe _) (AddMonoidHom.id NNReal)
    (fun _ => rfl) hEq hdeg

end Papers.lipics_icalp_2026_132
