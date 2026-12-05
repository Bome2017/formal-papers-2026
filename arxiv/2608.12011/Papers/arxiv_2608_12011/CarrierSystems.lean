module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2608_12011.HyperBessel
public import Papers.arxiv_2608_12011.MBell
public import Papers.arxiv_2608_12011.MStirling

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.ODE.Gronwall

/-!
# Carrier Systems, Exponential-Scaling Expansions, and Generalized Dobiński Formulas

This module formalizes the carrier-system expansion, linear ODE uniqueness, modified Bessel
e.g.f. representation, Bessel--Touchard polynomials, and generalized Dobiński formulas from
Vencislav Popov's preprint (`arXiv:2608.12011`), under standard Lean axioms.

## Main definitions

* `carrierTouchard` and `formalCarrierTouchard`: the carrier-weighted Touchard sums
  `∑ k ≤ n, S_m(n, k) * x^k * f_{k mod m}(x)` on `ℝ` and in `PowerSeries R`.
* `besselDobinskiSum` and `generalDobinskiSum`: the Dobiński-type infinite sums
  `∑' k, (m * k)^n / (m^k * k!)^m` for `m = 2` and general `m`.
* `mTouchardPoly` and `besselTouchardPoly`: the generalized $m$-Touchard polynomials
  `∑ k ≤ n, S_m(n, k) * X^k` in `R[X]` and their `m = 2` specialization over `ℝ`.

## Main results

* `formalEulerDerivOp_iterate_eq_formalCarrierTouchard` and
  `eulerDerivOp_iterate_eq_carrierTouchard`: formal and analytic carrier-system expansions of
  `(xD)^n f_0` into `mStirlingSecond`.
* `hasSum_carrierTouchard_mul_pow_div_factorial`: exponential-scaling Taylor expansion
  `f_0(x * exp t) = ∑' n, (t^n / n!) * carrierTouchard m f n x` proved via linear ODE uniqueness,
  specialized to `(I₀, I₁)`, `(K₀, -K₁)`, and `hyperBessel m`.
* `eq_zero_of_iteratedDeriv_eq_exp_mul`, `eq_sum_egfFun_mBellPrim_of_iteratedDeriv_eq`, and
  `linearIndependent_egfFun_mBellPrim`: global uniqueness and $m$-dimensional basis structure for
  the ODE `y^(m)(x) = exp(m * x) * y(x)`.
* `egfFun_isMBellSeq_two_eq` and `existsUnique_egfFun_isMBellSeq_two`: characterization of `2`-Bell
  e.g.f.s as unique linear combinations of `I₀(exp x)` and `K₀(exp x)`, with explicit weights for
  `A351143`, `A351028`, and `A007472`.
* `hasSum_besselI_exp`, `besselDobinskiSum_eq`, `hasSum_besselK_exp`, and
  `hasSum_hyperBessel_zero_exp`, `generalDobinskiSum_eq`: Dobiński formulas for `m = 2` and
  general `m ≥ 1`.
* `hasSum_besselTouchardPoly` and analytic proofs of the `m = 2` row-sum and parity-sum
  identities.

## Source correspondence

* Section 3 (`thm-m2-egf`, `thm-bessel-dobiski`, `thm-besselk-dobinski`, `eq-first-order-system`).
* Section 4.1 (`thm-carrier-expansion`, `thm-bb-polynomials`, `cor-2bell-rowsums`).
* Section 7.2 (`thm-general-carrier-expansion`, `mTouchardPoly`) and Section 7.3
  (`thm-general-dobinski`, `rem-solution-space`).
-/

@[expose] public section

namespace Papers.arxiv_2608_12011

open Filter Finset Nat
open scoped ContDiff Polynomial Topology

/-! ### 1. Carrier-Touchard Sums and Carrier Expansions -/

section CarrierExpansion

/-- The analytic carrier-Touchard sum
`∑ k ≤ n, mStirlingSecond m n k * x^k * f ⟨k % m, _⟩ x`. -/
noncomputable def carrierTouchard (m : ℕ) [NeZero m] (f : Fin m → ℝ → ℝ) (n : ℕ)
    (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (mStirlingSecond m n k : ℝ) * x ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x

/-- Definitional unfolding of `carrierTouchard`. -/
theorem carrierTouchard_def (m : ℕ) [NeZero m] (f : Fin m → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    carrierTouchard m f n x =
      ∑ k ∈ Finset.range (n + 1),
        (mStirlingSecond m n k : ℝ) * x ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x :=
  rfl

@[simp]
theorem carrierTouchard_zero (m : ℕ) [NeZero m] (f : Fin m → ℝ → ℝ) (x : ℝ) :
    carrierTouchard m f 0 x = f 0 x := by
  simp [carrierTouchard_def]

/-- Evaluation of `carrierTouchard m f n 1` as a primitive `m`-Bell linear combination of
`f r 1`. -/
theorem carrierTouchard_one_eq_sum_mBellPrim {m : ℕ} [NeZero m] (f : Fin m → ℝ → ℝ)
    (n : ℕ) :
    carrierTouchard m f n 1 = ∑ r : Fin m, (mBellPrim m r.1 n : ℝ) * f r 1 := by
  have hm : 1 ≤ m := NeZero.pos m
  rw [carrierTouchard_def]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (n + 1)) (t := (Finset.univ : Finset (Fin m)))
    (g := fun k ↦ (⟨k % m, Nat.mod_lt k hm⟩ : Fin m)) (fun _ _ ↦ Finset.mem_univ _)
    (fun k ↦ (mStirlingSecond m n k : ℝ) * (1 : ℝ) ^ k * f ⟨k % m, Nat.mod_lt k hm⟩ 1)
  rw [← hpart]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilter : (Finset.range (n + 1)).filter
      (fun k ↦ (⟨k % m, Nat.mod_lt k hm⟩ : Fin m) = r) =
      (Finset.range (n + 1)).filter (· % m = r.1) := by
    ext k; simp [Fin.ext_iff]
  rw [hfilter, Finset.sum_congr rfl (fun k hk ↦ by
    have hfin : (⟨k % m, Nat.mod_lt k hm⟩ : Fin m) = r := Fin.ext (Finset.mem_filter.mp hk).2
    rw [one_pow, mul_one, hfin]),
    ← Finset.sum_mul, ← Nat.cast_sum, sum_filter_mod_mStirlingSecond_eq_mBellPrim hm r.2 n]

/-- The formal carrier-Touchard sum in `PowerSeries R`:
`∑ k ≤ n, (mStirlingSecond m n k : R) • X^k * f ⟨k % m, _⟩`. -/
noncomputable def formalCarrierTouchard {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (f : Fin m → PowerSeries R) (n : ℕ) : PowerSeries R :=
  ∑ k ∈ Finset.range (n + 1),
    (mStirlingSecond m n k : R) • PowerSeries.X ^ k *
      f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩

/-- Definitional unfolding of `formalCarrierTouchard`. -/
theorem formalCarrierTouchard_def {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (f : Fin m → PowerSeries R) (n : ℕ) :
    formalCarrierTouchard m f n =
      ∑ k ∈ Finset.range (n + 1),
        (mStirlingSecond m n k : R) • PowerSeries.X ^ k *
          f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ :=
  rfl

@[simp]
theorem formalCarrierTouchard_zero {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (f : Fin m → PowerSeries R) :
    formalCarrierTouchard m f 0 = f 0 := by
  simp [formalCarrierTouchard_def]

private lemma sum_range_mStirlingSecond_step {M : Type*} [AddCommMonoid M]
    (m n : ℕ) (term : ℕ → ℕ → M) (hadd : ∀ c₁ c₂ k, term (c₁ + c₂) k = term c₁ k + term c₂ k)
    (hzero : ∀ k, term 0 k = 0) :
    ∑ k ∈ Finset.range (n + 1),
        (term (m * (k / m) * mStirlingSecond m n k) k + term (mStirlingSecond m n k) (k + 1)) =
      ∑ k ∈ Finset.range (n + 2), term (mStirlingSecond m (n + 1) k) k := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (n + 1), term (m * (k / m) * mStirlingSecond m n k) k =
      ∑ k ∈ Finset.range (n + 2), term (m * (k / m) * mStirlingSecond m n k) k := by
    rw [Finset.sum_range_succ _ (n + 1), mStirlingSecond_eq_zero_of_lt n.lt_succ_self,
      mul_zero, hzero, add_zero]
  have h2 : ∑ k ∈ Finset.range (n + 1), term (mStirlingSecond m n k) (k + 1) =
      ∑ k ∈ Finset.range (n + 2),
        if k = 0 then 0 else term (mStirlingSecond m n (k - 1)) k := by
    rw [Finset.sum_range_succ'
      (fun k ↦ if k = 0 then 0 else term (mStirlingSecond m n (k - 1)) k) (n + 1)]
    simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp [hzero]
  | succ k => simp [mStirlingSecond_succ_succ, hadd]

private lemma formalEulerDerivOp_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (g : ι → PowerSeries R) :
    formalEulerDerivOp (∑ i ∈ s, g i) = ∑ i ∈ s, formalEulerDerivOp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, formalEulerDerivOp_add, ih, Finset.sum_insert ha]

private lemma formalEulerDerivOp_nsmul_nat {R : Type*} [CommRing R] (c : ℕ)
    (G : PowerSeries R) :
    formalEulerDerivOp ((c : R) • G) = (c : R) • formalEulerDerivOp G := by
  rw [PowerSeries.smul_eq_C_mul G (c : R), PowerSeries.smul_eq_C_mul _ (c : R),
    formalEulerDerivOp_C_mul]

private lemma formalEulerDerivOp_single_term {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {f : Fin m → PowerSeries R} (hf : IsFormalCarrierSystem m f) (k : ℕ) :
    formalEulerDerivOp (PowerSeries.X ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩) =
      ((m * (k / m) : ℕ) : R) •
          (PowerSeries.X ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩) +
        PowerSeries.X ^ (k + 1) * f ⟨(k + 1) % m, Nat.mod_lt (k + 1) (NeZero.pos m)⟩ := by
  let r : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
  let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  have hsys := (isFormalCarrierSystem_def m f).mp hf r
  have hr'_eq : r' = ⟨(k + 1) % m, Nat.mod_lt (k + 1) (NeZero.pos m)⟩ := by
    ext; simp [r', r, Nat.add_mod]
  have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  have hk_split : (k : PowerSeries R) =
      ((m * (k / m) : ℕ) : PowerSeries R) + (r.1 : PowerSeries R) := by
    calc (k : PowerSeries R)
        = ((m * (k / m) + k % m : ℕ) : PowerSeries R) := by rw [← hdiv]
      _ = ((m * (k / m) : ℕ) : PowerSeries R) + (r.1 : PowerSeries R) := by push_cast; rfl
  have hsmul : ((m * (k / m) : ℕ) : R) • (PowerSeries.X ^ k * f r) =
      ((m * (k / m) : ℕ) : PowerSeries R) * (PowerSeries.X ^ k * f r) := by
    rw [PowerSeries.smul_eq_C_mul, map_natCast]
  rw [formalEulerDerivOp_mul, formalEulerDerivOp_X_pow, hsmul, ← hr'_eq,
    eq_sub_of_add_eq hsys, hk_split, pow_succ]
  ring

/-- Formal carrier-system expansion (`thm-carrier-expansion` and
`thm-general-carrier-expansion` in `PowerSeries R`):
for any `IsFormalCarrierSystem m f`, `(xD)^n f_0 = formalCarrierTouchard m f n`. -/
theorem formalEulerDerivOp_iterate_eq_formalCarrierTouchard {R : Type*} [CommRing R]
    {m : ℕ} [NeZero m] {f : Fin m → PowerSeries R} (hf : IsFormalCarrierSystem m f)
    (n : ℕ) :
    formalEulerDerivOp^[n] (f 0) = formalCarrierTouchard m f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, formalCarrierTouchard_def, formalEulerDerivOp_sum]
    let term : ℕ → ℕ → PowerSeries R := fun c k ↦
      (c : R) • PowerSeries.X ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
    have hterm : ∀ k ∈ Finset.range (n + 1),
        formalEulerDerivOp (term (mStirlingSecond m n k) k) =
          term (m * (k / m) * mStirlingSecond m n k) k +
            term (mStirlingSecond m n k) (k + 1) := by
      intro k _
      dsimp only [term]
      rw [smul_mul_assoc, formalEulerDerivOp_nsmul_nat, formalEulerDerivOp_single_term hf k,
        smul_add, smul_smul, smul_mul_assoc, smul_mul_assoc, ← Nat.cast_mul,
        mul_comm (mStirlingSecond m n k)]
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_mStirlingSecond_step m n term
      (fun c₁ c₂ k ↦ by simp [term, add_smul]) (fun k ↦ by simp [term])

/-- Expanded formal carrier-system identity in `PowerSeries R`. -/
theorem formalEulerDerivOp_iterate_eq_sum {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {f : Fin m → PowerSeries R} (hf : IsFormalCarrierSystem m f) (n : ℕ) :
    formalEulerDerivOp^[n] (f 0) =
      ∑ k ∈ Finset.range (n + 1),
        (mStirlingSecond m n k : R) • PowerSeries.X ^ k *
          f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ := by
  rw [formalEulerDerivOp_iterate_eq_formalCarrierTouchard hf n, formalCarrierTouchard_def]

/-- Formal carrier-system identity specialized to `hyperBesselPS R m`. -/
theorem formalEulerDerivOp_iterate_hyperBesselPS (R : Type*) [CommRing R] [Algebra ℚ R]
    (m : ℕ) [NeZero m] (n : ℕ) :
    formalEulerDerivOp^[n] (hyperBesselPS R m 0) =
      formalCarrierTouchard m (fun r ↦ hyperBesselPS R m r.1) n :=
  formalEulerDerivOp_iterate_eq_formalCarrierTouchard
    (isFormalCarrierSystem_hyperBesselPS R m) n

private lemma hasDerivAt_carrierTouchard_term {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (n k : ℕ) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt
      (fun y ↦ (mStirlingSecond m n k : ℝ) * y ^ k *
        f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ y)
      ((mStirlingSecond m n k : ℝ) *
        ((k : ℝ) * x ^ (k - 1) * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x +
          x ^ k * deriv (f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩) x)) x := by
  let r : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
  have hdiff := (hf.differentiableOn r x hx).differentiableAt (hf.isOpen.mem_nhds hx)
  exact (((hasDerivAt_pow k x).const_mul (mStirlingSecond m n k : ℝ)).mul
    hdiff.hasDerivAt).congr_deriv (by ring)

/-- Analytic carrier-system expansion (`thm-carrier-expansion` and
`thm-general-carrier-expansion` on an open `U ⊆ (0, ∞)`):
`(xD)^n (f 0) x = carrierTouchard m f n x` for every `x ∈ U`. -/
theorem eulerDerivOp_iterate_eq_carrierTouchard {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) {x : ℝ} (hx : x ∈ U) (n : ℕ) :
    (eulerDerivOp^[n] (f 0)) x = carrierTouchard m f n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : eulerDerivOp^[n] (f 0) =ᶠ[𝓝 x] carrierTouchard m f n :=
      Filter.eventually_of_mem (hf.isOpen.mem_nhds hx) fun _ hy ↦ ih hy
    have hd' : HasDerivAt
        (fun y ↦ ∑ k ∈ Finset.range (n + 1),
          (mStirlingSecond m n k : ℝ) * y ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ y)
        (∑ k ∈ Finset.range (n + 1), (mStirlingSecond m n k : ℝ) *
          ((k : ℝ) * x ^ (k - 1) * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x +
            x ^ k * deriv (f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩) x)) x :=
      HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_carrierTouchard_term hf n k hx
    have hfun : (fun y ↦ ∑ k ∈ Finset.range (n + 1),
        (mStirlingSecond m n k : ℝ) * y ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ y) =
        carrierTouchard m f n := by ext y; rw [carrierTouchard_def]
    rw [hfun] at hd'
    rw [Function.iterate_succ_apply', eulerDerivOp_apply, hev.deriv_eq, hd'.deriv, Finset.mul_sum]
    let term : ℕ → ℕ → ℝ := fun c k ↦
      (c : ℝ) * x ^ k * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x
    have hterm : ∀ k ∈ Finset.range (n + 1),
        x * ((mStirlingSecond m n k : ℝ) *
          ((k : ℝ) * x ^ (k - 1) * f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x +
            x ^ k * deriv (f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩) x)) =
          term (m * (k / m) * mStirlingSecond m n k) k +
            term (mStirlingSecond m n k) (k + 1) := by
      intro k _
      let r : Fin m := ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩
      let r' : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      have hstep : x * deriv (f r) x + (r.1 : ℝ) * f r x = x * f r' x := hf.eq_step r hx
      have hr'_eq : r' = ⟨(k + 1) % m, Nat.mod_lt (k + 1) (NeZero.pos m)⟩ := by
        ext; simp [r', r, Nat.add_mod]
      have hdiv : (k : ℝ) - (r.1 : ℝ) = ((m * (k / m) : ℕ) : ℝ) := by
        have hnat : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
        have hcast : (k : ℝ) = ((m * (k / m) : ℕ) : ℝ) + ((k % m : ℕ) : ℝ) := by exact_mod_cast hnat
        change (k : ℝ) - ((k % m : ℕ) : ℝ) = _; linarith
      have h1 : x * ((k : ℝ) * x ^ (k - 1)) = (k : ℝ) * x ^ k := by
        cases k with
        | zero => simp
        | succ k => rw [mul_left_comm, ← _root_.pow_succ']; simp
      have hxd : x * ((k : ℝ) * x ^ (k - 1) * f r x + x ^ k * deriv (f r) x) =
          ((m * (k / m) : ℕ) : ℝ) * x ^ k * f r x + x ^ (k + 1) * f r' x := by
        calc
          x * ((k : ℝ) * x ^ (k - 1) * f r x + x ^ k * deriv (f r) x)
              = (x * ((k : ℝ) * x ^ (k - 1))) * f r x + x ^ k * (x * deriv (f r) x) := by ring
          _ = (k : ℝ) * x ^ k * f r x + x ^ k * (x * f r' x - (r.1 : ℝ) * f r x) := by
              rw [h1, eq_sub_of_add_eq hstep]
          _ = ((k : ℝ) - (r.1 : ℝ)) * x ^ k * f r x + (x ^ k * x) * f r' x := by ring
          _ = ((m * (k / m) : ℕ) : ℝ) * x ^ k * f r x + x ^ (k + 1) * f r' x := by
              rw [hdiv, ← pow_succ]
      dsimp only [term]
      rw [mul_left_comm, hxd, hr'_eq]
      simp only [Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hterm]
    exact (sum_range_mStirlingSecond_step m n term
      (fun c₁ c₂ k ↦ by simp [term, add_mul]) (fun k ↦ by simp [term])).trans
      (carrierTouchard_def m f (n + 1) x).symm

private lemma contDiffAt_differentiableAt_iteratedDeriv {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {m k : ℕ} {y : ℝ → ℝ} (hy : ContDiffOn ℝ m y U₀) (hk : k < m) {s : ℝ} (hs : s ∈ U₀) :
    DifferentiableAt ℝ (iteratedDeriv k y) s := by
  have hlt : (k : ℕ∞ω) < (m : ℕ∞ω) := by exact_mod_cast hk
  have hd_at := ((hy.differentiableOn_iteratedDerivWithin hlt hU₀.uniqueDiffOn) s
    hs).differentiableAt (hU₀.mem_nhds hs)
  have heq : iteratedDerivWithin k y U₀ =ᶠ[𝓝 s] iteratedDeriv k y :=
    Filter.eventually_of_mem (hU₀.mem_nhds hs) fun _ hu ↦ iteratedDerivWithin_of_isOpen hU₀ hu
  exact hd_at.congr_of_eventuallyEq heq.symm

/-- Local Grönwall uniqueness on a compact interval `[a, b]` inside an open set `U₀` for
`iteratedDeriv m y s = A * Real.exp (m * s) * y s` with vanishing derivatives of order `< m`
at `c ∈ [a, b]`. -/
theorem eq_zero_on_Icc_of_iteratedDeriv_eq_mul_exp {m : ℕ} (hm : 1 ≤ m)
    {U₀ : Set ℝ} (hU₀ : IsOpen U₀) {a b c A : ℝ} (hsub : Set.Icc a b ⊆ U₀)
    (hc : c ∈ Set.Icc a b) {y : ℝ → ℝ} (hy : ContDiffOn ℝ m y U₀)
    (hode : ∀ s ∈ U₀, iteratedDeriv m y s = A * Real.exp (m * s) * y s)
    (h0 : ∀ j < m, iteratedDeriv j y c = 0) :
    ∀ s ∈ Set.Icc a b, y s = 0 := by
  let Y : ℝ → Fin m → ℝ := fun s j ↦ iteratedDeriv j.1 y s
  let Y' : ℝ → Fin m → ℝ := fun s j ↦
    if hj : j.1 + 1 < m then Y s ⟨j.1 + 1, hj⟩ else A * Real.exp (m * s) * Y s ⟨0, hm⟩
  have hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt Y (Y' s) (Set.Icc a b) s := by
    intro s hs
    have hsU : s ∈ U₀ := hsub hs
    refine (hasDerivAt_pi.mpr fun j ↦ ?_).hasDerivWithinAt
    have hd : HasDerivAt (fun u ↦ iteratedDeriv j.1 y u) (iteratedDeriv (j.1 + 1) y s) s := by
      rw [iteratedDeriv_succ]
      exact (contDiffAt_differentiableAt_iteratedDeriv hU₀ hy j.2 hsU).hasDerivAt
    refine hd.congr_deriv ?_
    dsimp only [Y', Y]
    split_ifs with hj
    · rfl
    · have hjm : j.1 + 1 = m := by omega
      rw [hjm, hode s hsU, iteratedDeriv_zero]
  set M : ℝ := max |a| |b|
  set K : ℝ := max 1 (|A| * Real.exp ((m : ℝ) * M))
  have hbound : ∀ s ∈ Set.Icc a b, ‖Y' s‖ ≤ K * ‖Y s‖ := by
    intro s hs
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg (Y s)))).mpr
      fun j ↦ ?_
    dsimp only [Y']
    split_ifs with hj
    · have hle1 : ‖Y s ⟨j.1 + 1, hj⟩‖ ≤ ‖Y s‖ := norm_le_pi_norm (Y s) ⟨j.1 + 1, hj⟩
      have hK1 : 1 ≤ K := le_max_left _ _
      nlinarith [norm_nonneg (Y s)]
    · have hs_le : s ≤ M := hs.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
      have hexp : Real.exp ((m : ℝ) * s) ≤ Real.exp ((m : ℝ) * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg m))
      have hY0 : ‖Y s ⟨0, hm⟩‖ ≤ ‖Y s‖ := norm_le_pi_norm (Y s) ⟨0, hm⟩
      have hKA : |A| * Real.exp ((m : ℝ) * M) ≤ K := le_max_right _ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |A| * Real.exp ((m : ℝ) * s) * |Y s ⟨0, hm⟩|
            ≤ (|A| * Real.exp ((m : ℝ) * M)) * ‖Y s‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg A))
                (by simpa [Real.norm_eq_abs] using hY0) (abs_nonneg _) (by positivity)
        _ ≤ K * ‖Y s‖ := mul_le_mul_of_nonneg_right hKA (norm_nonneg (Y s))
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hderiv hbound hc
    (funext fun j ↦ h0 j.1 j.2)
  intro s hs
  simpa [Y] using congrFun (hzero s hs) ⟨0, hm⟩

/-- Shift recurrence for `carrierTouchard` with respect to `m`:
`carrierTouchard m f (n + m) x = x ^ m * ∑ j ≤ n, C(n, j) * m^(n - j) * carrierTouchard m f j x`.
-/
theorem carrierTouchard_add (m : ℕ) [NeZero m] (f : Fin m → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    carrierTouchard m f (n + m) x =
      x ^ m * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (m : ℝ) ^ (n - j) * carrierTouchard m f j x := by
  have hm : 1 ≤ m := NeZero.pos m
  rw [carrierTouchard_def]
  have hshift : ∀ k ∈ Finset.range (n + m + 1),
      (mStirlingSecond m (n + m) k : ℝ) * x ^ k *
        f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x =
      if m ≤ k then
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * (m : ℝ) ^ (n - j) *
            ((mStirlingSecond m j (k - m) : ℝ) * x ^ k *
              f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ x)
      else 0 := by
    intro k _
    have hs := congrArg (Nat.cast (R := ℝ)) (mStirlingSecond_shift_ite hm n k)
    split_ifs with hmk
    · simp only [ite_eq_right (not_lt.mpr hmk)] at hs
      push_cast at hs
      rw [hs, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [ite_eq_left (lt_of_not_ge hmk), Nat.cast_zero, Finset.sum_const_zero,
        mul_zero] at hs
      rw [hs, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hshift, ← Finset.sum_filter]
  have hfilter :
      (Finset.range (n + m + 1)).filter (fun k ↦ m ≤ k) =
        Finset.image (fun k' ↦ k' + m) (Finset.range (n + 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - m, by omega, Nat.sub_add_cancel h2⟩,
      fun ⟨k', h1, h2⟩ ↦ by omega⟩
  rw [hfilter, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have hterm : ∀ k' ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (m : ℝ) ^ (n - j) *
          ((mStirlingSecond m j (k' + m - m) : ℝ) * x ^ (k' + m) *
            f ⟨(k' + m) % m, Nat.mod_lt (k' + m) (NeZero.pos m)⟩ x)) =
      x ^ m * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (m : ℝ) ^ (n - j) *
          ((mStirlingSecond m j k' : ℝ) * x ^ k' *
            f ⟨k' % m, Nat.mod_lt k' (NeZero.pos m)⟩ x) := by
    intro k' _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : (⟨(k' + m) % m, Nat.mod_lt (k' + m) (NeZero.pos m)⟩ : Fin m) =
        ⟨k' % m, Nat.mod_lt k' (NeZero.pos m)⟩ := by ext; simp [Nat.add_mod_right]
    rw [Nat.add_sub_cancel, hmod, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum, carrierTouchard_def]
  congr 1
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) ?_).symm
  intro k _ hkj
  simp [mStirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hkj))]

private lemma bell_mono_le {n k : ℕ} (h : n ≤ k) : Nat.bell n ≤ Nat.bell k := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [Nat.bell_succ]
    calc Nat.bell k = k.choose 0 * (k - 0).bell := by simp
      _ ≤ ∑ i ∈ Finset.Iic k, k.choose i * (k - i).bell :=
        Finset.single_le_sum (f := fun i ↦ k.choose i * (k - i).bell)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le k))

private lemma abs_carrierTouchard_le {m : ℕ} [NeZero m] (f : Fin m → ℝ → ℝ)
    (n : ℕ) (x : ℝ) :
    |carrierTouchard m f n x| ≤
      (∑ r ∈ Finset.range m, |carrierTouchard m f r x|) *
        (max 1 |x| * m) ^ n * (Nat.bell n : ℝ) := by
  have hm : 1 ≤ m := NeZero.pos m
  let A : ℝ := ∑ r ∈ Finset.range m, |carrierTouchard m f r x|
  let C : ℝ := max 1 |x|
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC1 : 1 ≤ C := le_max_left _ _
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · have hleA : |carrierTouchard m f n x| ≤ A :=
        Finset.single_le_sum (f := fun r ↦ |carrierTouchard m f r x|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
      have hbell1 : (1 : ℝ) ≤ (Nat.bell n : ℝ) := by
        exact_mod_cast (by simpa using bell_mono_le (Nat.zero_le n) : 1 ≤ Nat.bell n)
      have hprod1 : 1 ≤ (C * (m : ℝ)) ^ n * (Nat.bell n : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC1 hm1)) hbell1
      calc
        |carrierTouchard m f n x| ≤ A * 1 := by simpa using hleA
        _ ≤ A * ((C * (m : ℝ)) ^ n * (Nat.bell n : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod1 hA_nonneg
        _ = A * (C * (m : ℝ)) ^ n * (Nat.bell n : ℝ) := by ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
      rw [carrierTouchard_add m f k x, abs_mul, abs_pow]
      have hsum_le :
          |∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (m : ℝ) ^ (k - j) * carrierTouchard m f j x| ≤
            ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (m : ℝ) ^ (k - j) *
                (A * (C * (m : ℝ)) ^ j * (Nat.bell j : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hj_lt : j < k + m := by rw [Finset.mem_range] at hj; omega
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left (ih j hj_lt) (by positivity)
      have hterm :
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (m : ℝ) ^ (k - j) *
              (A * (C * (m : ℝ)) ^ j * (Nat.bell j : ℝ)) ≤
            A * C ^ k * (m : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * (Nat.bell j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hCj : C ^ j ≤ C ^ k := pow_le_pow_right₀ hC1 hj_le
        have hmj : (m : ℝ) ^ (k - j) * (m : ℝ) ^ j = (m : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        rw [mul_pow]
        calc
          (k.choose j : ℝ) * (m : ℝ) ^ (k - j) *
              (A * (C ^ j * (m : ℝ) ^ j) * (Nat.bell j : ℝ))
              = A * C ^ j * ((m : ℝ) ^ (k - j) * (m : ℝ) ^ j) *
                  ((k.choose j : ℝ) * (Nat.bell j : ℝ)) := by ring
          _ ≤ A * C ^ k * (m : ℝ) ^ k * ((k.choose j : ℝ) * (Nat.bell j : ℝ)) := by
              rw [hmj]; gcongr
      have hbell_eq :
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (Nat.bell j : ℝ) =
            (Nat.bell (k + 1) : ℝ) := by
        have hnat : ∑ j ∈ Finset.range (k + 1), k.choose j * Nat.bell j = Nat.bell (k + 1) := by
          rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show k + 1 - 1 - j = k - j by omega, Nat.choose_symm hj_le]
        exact_mod_cast hnat
      have hbell_mono : (Nat.bell (k + 1) : ℝ) ≤ (Nat.bell (k + m) : ℝ) := by
        exact_mod_cast bell_mono_le (by omega)
      have hm_pow : (m : ℝ) ^ k ≤ (m : ℝ) ^ (k + m) := pow_le_pow_right₀ hm1 (by omega)
      have hx_pow : |x| ^ m ≤ C ^ m := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) m
      calc
        |x| ^ m * |∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (m : ℝ) ^ (k - j) * carrierTouchard m f j x|
            ≤ C ^ m * (A * C ^ k * (m : ℝ) ^ k * (Nat.bell (k + 1) : ℝ)) :=
              mul_le_mul hx_pow (hsum_le.trans (hterm.trans_eq (by rw [hbell_eq])))
                (abs_nonneg _) (by positivity)
        _ ≤ C ^ m * (A * C ^ k * (m : ℝ) ^ (k + m) * (Nat.bell (k + m) : ℝ)) := by gcongr
        _ = A * (C * (m : ℝ)) ^ (k + m) * (Nat.bell (k + m) : ℝ) := by
            rw [mul_pow, pow_add C k m]; ring

/-- Absolute summability of the exponential-scaling Touchard series for every `r : ℝ`. -/
theorem summable_abs_carrierTouchard_mul_pow_div_factorial {m : ℕ} [NeZero m]
    (f : Fin m → ℝ → ℝ) (x r : ℝ) :
    Summable (fun n : ℕ ↦ |carrierTouchard m f n x| * r ^ n / (n ! : ℝ)) := by
  let A : ℝ := ∑ s ∈ Finset.range m, |carrierTouchard m f s x|
  let C : ℝ := max 1 |x|
  have hdom :
      Summable (fun n : ℕ ↦ A * ((Nat.bell n : ℝ) * (C * (m : ℝ) * |r|) ^ n / (n ! : ℝ))) :=
    (summable_bell_mul_pow_div_factorial (C * (m : ℝ) * |r|)).mul_left A
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
  have hle := abs_carrierTouchard_le f n x
  calc
    |carrierTouchard m f n x| * |r| ^ n / (n ! : ℝ)
        ≤ (A * (C * (m : ℝ)) ^ n * (Nat.bell n : ℝ)) * |r| ^ n / (n ! : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
            (by positivity)
    _ = A * ((Nat.bell n : ℝ) * (C * (m : ℝ) * |r|) ^ n / (n ! : ℝ)) := by
          rw [mul_pow]; ring

private lemma contDiffOn_carrierTouchard {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (n : ℕ) :
    ContDiffOn ℝ ∞ (carrierTouchard m f n) U := by
  have hc : ContDiffOn ℝ ∞ (fun y ↦ ∑ k ∈ Finset.range (n + 1),
      (mStirlingSecond m n k : ℝ) * y ^ k *
        f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ y) U :=
    ContDiffOn.sum fun k _ ↦ ((contDiffOn_const.mul (contDiffOn_id.pow k)).mul
      (hf.contDiffOn_infty ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩))
  have heq : (fun y ↦ ∑ k ∈ Finset.range (n + 1),
      (mStirlingSecond m n k : ℝ) * y ^ k *
        f ⟨k % m, Nat.mod_lt k (NeZero.pos m)⟩ y) = carrierTouchard m f n := by
    ext y; rw [carrierTouchard_def]
  exact heq ▸ hc

private lemma iteratedDeriv_comp_mul_exp {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) (x : ℝ) (k : ℕ) :
    ∀ s ∈ {u : ℝ | x * Real.exp u ∈ U},
      iteratedDeriv k (fun u ↦ f 0 (x * Real.exp u)) s =
        (eulerDerivOp^[k] (f 0)) (x * Real.exp s) := by
  let U₀ : Set ℝ := {u : ℝ | x * Real.exp u ∈ U}
  have hU₀ : IsOpen U₀ := hf.isOpen.preimage (continuous_const.mul Real.continuous_exp)
  induction k with
  | zero => intro s _; simp
  | succ k ih =>
    intro s hs
    have hev : iteratedDeriv k (fun u ↦ f 0 (x * Real.exp u)) =ᶠ[𝓝 s]
        fun u ↦ carrierTouchard m f k (x * Real.exp u) :=
      Filter.eventually_of_mem (hU₀.mem_nhds hs) fun u hu ↦ by
        rw [ih u hu, eulerDerivOp_iterate_eq_carrierTouchard hf hu k]
    have hdiff_c : DifferentiableAt ℝ (carrierTouchard m f k) (x * Real.exp s) :=
      ((contDiffOn_carrierTouchard hf k).differentiableOn (by simp) _ hs).differentiableAt
        (hf.isOpen.mem_nhds hs)
    have hcomp : HasDerivAt (carrierTouchard m f k ∘ fun u ↦ x * Real.exp u)
        (deriv (carrierTouchard m f k) (x * Real.exp s) * (x * Real.exp s)) s :=
      hdiff_c.hasDerivAt.comp s ((Real.hasDerivAt_exp s).const_mul x)
    have hev_y : carrierTouchard m f k =ᶠ[𝓝 (x * Real.exp s)] eulerDerivOp^[k] (f 0) :=
      Filter.eventually_of_mem (hf.isOpen.mem_nhds hs) fun y hy ↦
        (eulerDerivOp_iterate_eq_carrierTouchard hf hy k).symm
    rw [iteratedDeriv_succ, hev.deriv_eq,
      show (fun u ↦ carrierTouchard m f k (x * Real.exp u)) =
        carrierTouchard m f k ∘ fun u ↦ x * Real.exp u from rfl,
      hcomp.deriv, mul_comm, Function.iterate_succ_apply', ← eulerDerivOp_apply,
      eulerDerivOp_congr_of_eventuallyEq hev_y]

private lemma egfFun_at_zero (a : ℕ → ℝ) : egfFun a 0 = a 0 := by
  rw [egfFun_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

private lemma deriv_egfFun_at_zero {a : ℕ → ℝ}
    (ha : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ))) :
    deriv (egfFun a) 0 = a 1 := by
  rw [(hasDerivAt_egfFun_of_summable ha 0).deriv, egfFun_at_zero, leftShift_apply]

/-- Exponential-scaling Taylor expansion (`thm-carrier-expansion` /
`thm-general-carrier-expansion`): if `IsCarrierSystemOn m U f`, `0 < x`, and
`∀ s : ℝ, |s| ≤ |t| → x * Real.exp s ∈ U`, then
`HasSum (fun n ↦ (t^n / n!) * carrierTouchard m f n x) (f 0 (x * Real.exp t))`. -/
theorem hasSum_carrierTouchard_mul_pow_div_factorial {m : ℕ} [NeZero m] {U : Set ℝ}
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m U f) {x t : ℝ} (hx : 0 < x)
    (ht : ∀ s : ℝ, |s| ≤ |t| → x * Real.exp s ∈ U) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * carrierTouchard m f n x)
      (f 0 (x * Real.exp t)) := by
  have hm : 1 ≤ m := NeZero.pos m
  let V : ℕ → ℝ := fun n ↦ carrierTouchard m f n x
  have hV_sum : ∀ r : ℝ, Summable (fun n : ℕ ↦ |V n| * r ^ n / (n ! : ℝ)) :=
    fun r ↦ summable_abs_carrierTouchard_mul_pow_div_factorial f x r
  let g : ℝ → ℝ := egfFun V
  have hg_cd : ContDiff ℝ m g :=
    ((analyticOnNhd_egfFun_of_summable hV_sum).contDiff).of_le le_top
  have hg_ode : ∀ s : ℝ, iteratedDeriv m g s = x ^ m * Real.exp (m * s) * g s := by
    intro s
    rw [iteratedDeriv_egfFun_of_summable hV_sum m s, mul_assoc,
      egfFun_binomTransform_iterate_of_summable hV_sum m s, egfFun_def, egfFun_def,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [leftShift_iterate, binomTransform_iterate]
    have hV_add := carrierTouchard_add m f n x
    simp only [V] at hV_add ⊢
    rw [hV_add]; ring
  let U₀ : Set ℝ := {s : ℝ | x * Real.exp s ∈ U}
  have hU₀ : IsOpen U₀ := hf.isOpen.preimage (continuous_const.mul Real.continuous_exp)
  have hh_cd : ContDiffOn ℝ m (fun s ↦ f 0 (x * Real.exp s)) U₀ :=
    ((hf.contDiffOn_infty 0).comp (contDiff_const.mul Real.contDiff_exp).contDiffOn
      fun _ hs ↦ hs).of_le (by exact_mod_cast le_top)
  have hh_ode : ∀ s ∈ U₀,
      iteratedDeriv m (fun u ↦ f 0 (x * Real.exp u)) s =
        x ^ m * Real.exp (m * s) * f 0 (x * Real.exp s) := fun s hs ↦ by
    rw [iteratedDeriv_comp_mul_exp hf x m s hs, hf.eulerDerivOp_iterate_primary hs, mul_pow,
      ← Real.exp_nat_mul]
  let y : ℝ → ℝ := fun s ↦ f 0 (x * Real.exp s) - g s
  have hy_ode : ∀ s ∈ U₀, iteratedDeriv m y s = x ^ m * Real.exp (m * s) * y s := fun s hs ↦ by
    change iteratedDeriv m (fun u ↦ f 0 (x * Real.exp u) - g u) s = _
    rw [iteratedDeriv_fun_sub (hh_cd.contDiffAt (hU₀.mem_nhds hs)) hg_cd.contDiffAt,
      hh_ode s hs, hg_ode s]
    dsimp only [y]; ring
  have h0_mem : (0 : ℝ) ∈ U₀ := ht 0 (by simp)
  have hy0 : ∀ j < m, iteratedDeriv j y 0 = 0 := by
    intro j hj
    have hj_le : (j : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hj.le
    have h1 := (hh_cd.contDiffAt (hU₀.mem_nhds h0_mem)).of_le hj_le
    have h2 : ContDiffAt ℝ j g 0 := (hg_cd.of_le hj_le).contDiffAt
    change iteratedDeriv j (fun u ↦ f 0 (x * Real.exp u) - g u) 0 = 0
    rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_comp_mul_exp hf x j 0 h0_mem,
      iteratedDeriv_egfFun_of_summable hV_sum j 0, egfFun_at_zero, leftShift_iterate, zero_add]
    have hx_mem : x ∈ U := by simpa [U₀] using h0_mem
    rw [Real.exp_zero, mul_one, eulerDerivOp_iterate_eq_carrierTouchard hf hx_mem j]
    simp [V]
  have hzero := eq_zero_on_Icc_of_iteratedDeriv_eq_mul_exp hm hU₀ (fun s hs ↦ ht s (abs_le.mpr hs))
    ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ (hh_cd.sub hg_cd.contDiffOn) hy_ode hy0 t
    (abs_le.mp le_rfl)
  have hft : f 0 (x * Real.exp t) = g t := sub_eq_zero.mp hzero
  have hs_t : Summable (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * V n) := by
    refine Summable.of_norm_bounded (hV_sum |t|) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
    exact (by ring : |t| ^ n / (n ! : ℝ) * |V n| = |V n| * |t| ^ n / (n ! : ℝ)).le
  have hg_eq : ∑' n : ℕ, (t ^ n / (n ! : ℝ)) * V n = g t := by
    dsimp only [g]; rw [egfFun_def]; exact tsum_congr fun n ↦ by ring
  have hpos_x : 0 < x := hx
  have hsum := hs_t.hasSum
  rwa [hg_eq, ← hft] at hsum

/-- Specialization of the exponential-scaling expansion to any carrier system on `(0, ∞)`. -/
theorem hasSum_carrierTouchard_of_Ioi {m : ℕ} [NeZero m] {f : Fin m → ℝ → ℝ}
    (hf : IsCarrierSystemOn m (Set.Ioi 0) f) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * carrierTouchard m f n x)
      (f 0 (x * Real.exp t)) :=
  hasSum_carrierTouchard_mul_pow_div_factorial hf hx fun s _ ↦ mul_pos hx (Real.exp_pos s)

/-- Carrier-expansion Taylor series for `(I₀, I₁)` on `(0, ∞)`. -/
theorem hasSum_carrierTouchard_besselI {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (t ^ n / (n ! : ℝ)) * carrierTouchard 2 ![Real.besselI 0, Real.besselI 1] n x)
      (Real.besselI 0 (x * Real.exp t)) :=
  hasSum_carrierTouchard_of_Ioi isCarrierSystemOn_besselI hx t

/-- Carrier-expansion Taylor series for `(K₀, -K₁)` on `(0, ∞)`. -/
theorem hasSum_carrierTouchard_besselK {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (t ^ n / (n ! : ℝ)) *
          carrierTouchard 2 ![Real.besselK 0, fun y ↦ -Real.besselK 1 y] n x)
      (Real.besselK 0 (x * Real.exp t)) :=
  hasSum_carrierTouchard_of_Ioi isCarrierSystemOn_besselK hx t

/-- Carrier-expansion Taylor series for the hyper-Bessel carrier system on `(0, ∞)`. -/
theorem hasSum_carrierTouchard_hyperBessel (m : ℕ) [NeZero m] {x : ℝ} (hx : 0 < x)
    (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (t ^ n / (n ! : ℝ)) * carrierTouchard m (fun r ↦ hyperBessel m r.1) n x)
      (hyperBessel m 0 (x * Real.exp t)) :=
  hasSum_carrierTouchard_of_Ioi (isCarrierSystemOn_hyperBessel m) hx t

end CarrierExpansion

/-! ### 2. Global Linear ODE Uniqueness and Solution Space (`rem-solution-space`) -/

section ODEUniqueness

/-- Global uniqueness for the $m$-Bell ODE `y^(m)(x) = exp (m * x) * y(x)` on `ℝ`:
if `y` is `C^m`, satisfies the ODE everywhere, and `y^(j)(0) = 0` for all `j < m`, then `y ≡ 0`.
-/
theorem eq_zero_of_iteratedDeriv_eq_exp_mul {m : ℕ} (hm : 1 ≤ m) {y : ℝ → ℝ}
    (hy : ContDiff ℝ m y)
    (hode : ∀ x : ℝ, iteratedDeriv m y x = Real.exp (m * x) * y x)
    (h0 : ∀ j < m, iteratedDeriv j y 0 = 0) (x : ℝ) :
    y x = 0 := by
  have hode' : ∀ s ∈ (Set.univ : Set ℝ),
      iteratedDeriv m y s = (1 : ℝ) * Real.exp (m * s) * y s := fun s _ ↦ by
    rw [one_mul, hode s]
  exact eq_zero_on_Icc_of_iteratedDeriv_eq_mul_exp hm isOpen_univ (Set.subset_univ _)
    ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ hy.contDiffOn hode' h0 x (abs_le.mp le_rfl)

private lemma iteratedDeriv_egfFun_mBellPrim_zero {m : ℕ} (hm : 1 ≤ m) (r j : ℕ)
    (hj : j < m) :
    iteratedDeriv j (egfFun (fun n ↦ (mBellPrim m r n : ℝ))) 0 = if j = r then 1 else 0 := by
  have hsum : ∀ u : ℝ, Summable (fun n : ℕ ↦ |(mBellPrim m r n : ℝ)| * u ^ n / (n ! : ℝ)) :=
    fun u ↦ summable_abs_egfFun_of_isMBellSeq hm (isMBellSeq_cast_mBellPrim hm r) u
  rw [iteratedDeriv_egfFun_of_summable hsum j 0, egfFun_at_zero, leftShift_iterate, zero_add]
  simp [mBellPrim_lt hj]

/-- Every `C^m` solution of `y^(m)(x) = exp (m * x) * y(x)` on `ℝ` is the linear combination of
the `m` primitive $m$-Bell e.g.f.s determined by its initial jet `(y(0), ..., y^(m-1)(0))`. -/
theorem eq_sum_egfFun_mBellPrim_of_iteratedDeriv_eq {m : ℕ} (hm : 1 ≤ m) {y : ℝ → ℝ}
    (hy : ContDiff ℝ m y)
    (hode : ∀ x : ℝ, iteratedDeriv m y x = Real.exp (m * x) * y x) (x : ℝ) :
    y x =
      ∑ r ∈ Finset.range m,
        iteratedDeriv r y 0 * egfFun (fun n ↦ (mBellPrim m r n : ℝ)) x := by
  let basis : ℕ → ℝ → ℝ := fun r t ↦ egfFun (fun n ↦ (mBellPrim m r n : ℝ)) t
  let g : ℝ → ℝ := fun t ↦ ∑ r ∈ Finset.range m, iteratedDeriv r y 0 * basis r t
  have hbas_cd : ∀ r : ℕ, ContDiff ℝ m (basis r) := fun r ↦
    (contDiff_egfFun_of_isMBellSeq hm (isMBellSeq_cast_mBellPrim hm r)).of_le le_top
  have hbas_ode : ∀ r : ℕ, ∀ t : ℝ, iteratedDeriv m (basis r) t = Real.exp (m * t) * basis r t :=
    fun r t ↦ iteratedDeriv_egfFun_of_isMBellSeq hm (isMBellSeq_cast_mBellPrim hm r) t
  have hg_cd : ContDiff ℝ m g := ContDiff.sum fun r _ ↦ contDiff_const.mul (hbas_cd r)
  have hdiff_ode : ∀ t : ℝ,
      iteratedDeriv m (fun u ↦ y u - g u) t = Real.exp (m * t) * (y t - g t) := by
    intro t
    have hsum_d : iteratedDeriv m g t =
        ∑ r ∈ Finset.range m, iteratedDeriv r y 0 * iteratedDeriv m (basis r) t := by
      have h1 : iteratedDeriv m g t =
          ∑ r ∈ Finset.range m, iteratedDeriv m (fun u ↦ iteratedDeriv r y 0 * basis r u) t := by
        simpa only [g] using
          iteratedDeriv_fun_sum (fun r _ ↦ (contDiff_const.mul (hbas_cd r)).contDiffAt)
      rw [h1]
      exact Finset.sum_congr rfl fun r _ ↦ iteratedDeriv_const_mul_field (iteratedDeriv r y 0) _
    rw [iteratedDeriv_fun_sub hy.contDiffAt hg_cd.contDiffAt, hode t, hsum_d]
    have hterm : ∑ r ∈ Finset.range m, iteratedDeriv r y 0 * iteratedDeriv m (basis r) t =
        Real.exp (m * t) * g t := by
      simp_rw [hbas_ode, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hterm]; ring
  have hdiff_0 : ∀ j < m, iteratedDeriv j (fun u ↦ y u - g u) 0 = 0 := by
    intro j hj
    have hj_le : (j : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hj.le
    have hsum_j : iteratedDeriv j g 0 =
        ∑ r ∈ Finset.range m, iteratedDeriv r y 0 * iteratedDeriv j (basis r) 0 := by
      have h1 : iteratedDeriv j g 0 =
          ∑ r ∈ Finset.range m, iteratedDeriv j (fun u ↦ iteratedDeriv r y 0 * basis r u) 0 := by
        simpa only [g] using iteratedDeriv_fun_sum
          (fun r _ ↦ (contDiff_const.mul ((hbas_cd r).of_le hj_le)).contDiffAt)
      rw [h1]
      exact Finset.sum_congr rfl fun r _ ↦ iteratedDeriv_const_mul_field (iteratedDeriv r y 0) _
    rw [iteratedDeriv_fun_sub ((hy.of_le hj_le).contDiffAt) ((hg_cd.of_le hj_le).contDiffAt),
      hsum_j]
    have hdelta : ∑ r ∈ Finset.range m, iteratedDeriv r y 0 * iteratedDeriv j (basis r) 0 =
        iteratedDeriv j y 0 := by
      have hterm : ∀ r ∈ Finset.range m,
          iteratedDeriv r y 0 * iteratedDeriv j (basis r) 0 =
            if r = j then iteratedDeriv j y 0 else 0 := fun r _ ↦ by
        rw [iteratedDeriv_egfFun_mBellPrim_zero hm r j hj]
        by_cases hrj : r = j
        · subst hrj; simp
        · simp [hrj, Ne.symm hrj]
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.mem_range.mpr hj]
    rw [hdelta, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_iteratedDeriv_eq_exp_mul hm (hy.sub hg_cd) hdiff_ode hdiff_0 x)

/-- The `m` primitive $m$-Bell exponential generating functions are linearly independent over `ℝ`.
-/
theorem linearIndependent_egfFun_mBellPrim (m : ℕ) :
    LinearIndependent ℝ (fun r : Fin m ↦ fun x : ℝ ↦
      egfFun (fun n ↦ (mBellPrim m r.1 n : ℝ)) x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact linearIndependent_empty_type
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    let basis : Fin m → ℝ → ℝ := fun r x ↦ egfFun (fun n ↦ (mBellPrim m r.1 n : ℝ)) x
    have hbas_cd : ∀ r : Fin m, ContDiff ℝ j.1 (basis r) := fun r ↦
      (contDiff_egfFun_of_isMBellSeq hm (isMBellSeq_cast_mBellPrim hm r.1)).of_le le_top
    have hsum_fun : (∑ r : Fin m, fun x ↦ c r * basis r x) = 0 := by
      ext x; simpa [basis, Finset.sum_apply] using congrFun hc x
    have hd : iteratedDeriv j.1 (∑ r : Fin m, fun x ↦ c r * basis r x) 0 = 0 := by
      rw [hsum_fun]; simp
    have hsum_d : iteratedDeriv j.1 (∑ r : Fin m, fun x ↦ c r * basis r x) 0 =
        ∑ r : Fin m, c r * iteratedDeriv j.1 (basis r) 0 := by
      have h1 : iteratedDeriv j.1 (∑ r : Fin m, fun x ↦ c r * basis r x) 0 =
          ∑ r : Fin m, iteratedDeriv j.1 (fun x ↦ c r * basis r x) 0 := by
        simpa only [Finset.sum_fn] using
          iteratedDeriv_fun_sum (fun r _ ↦ (contDiff_const.mul (hbas_cd r)).contDiffAt)
      rw [h1]
      exact Finset.sum_congr rfl fun r _ ↦ iteratedDeriv_const_mul_field (c r) (basis r)
    rw [hsum_d] at hd
    have hterm : ∀ r : Fin m,
        c r * iteratedDeriv j.1 (basis r) 0 = if r = j then c j else 0 := by
      intro r
      rw [iteratedDeriv_egfFun_mBellPrim_zero hm r.1 j.1 j.2]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne : j.1 ≠ r.1 := fun h ↦ hrj (Fin.ext h.symm)
        simp [hrj, hne]
    simp_rw [hterm] at hd
    simpa using hd

end ODEUniqueness

/-! ### 3. The `m = 2` E.G.F. Characterization and First-Order System (`thm-m2-egf`) -/

section BesselBellEGF

/-- First-order linear system (`eq-first-order-system`) satisfied by any modulus-`2` carrier
system on `(0, ∞)` composed with `Real.exp`:
`X' = exp x * Y` and `Y' = exp x * X - Y`. -/
theorem hasDerivAt_comp_exp_of_isCarrierSystemOn_two {f : Fin 2 → ℝ → ℝ}
    (hf : IsCarrierSystemOn 2 (Set.Ioi 0) f) (x : ℝ) :
    HasDerivAt (fun t ↦ f 0 (Real.exp t)) (Real.exp x * f 1 (Real.exp x)) x ∧
      HasDerivAt (fun t ↦ f 1 (Real.exp t))
        (Real.exp x * f 0 (Real.exp x) - f 1 (Real.exp x)) x := by
  have hx : Real.exp x ∈ Set.Ioi (0 : ℝ) := Real.exp_pos x
  have hd0 := ((hf.differentiableOn 0 _ hx).differentiableAt
    (hf.isOpen.mem_nhds hx)).hasDerivAt.comp x (Real.hasDerivAt_exp x)
  have hd1 := ((hf.differentiableOn 1 _ hx).differentiableAt
    (hf.isOpen.mem_nhds hx)).hasDerivAt.comp x (Real.hasDerivAt_exp x)
  have hstep0 := hf.eq_step 0 hx
  have hstep1 := hf.eq_step 1 hx
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.mod_succ,
    Fin.val_one, Nat.cast_one, one_mul, Nat.mod_self] at hstep0 hstep1
  change Real.exp x * deriv (f 0) (Real.exp x) = Real.exp x * f 1 (Real.exp x) at hstep0
  change Real.exp x * deriv (f 1) (Real.exp x) + f 1 (Real.exp x) =
    Real.exp x * f 0 (Real.exp x) at hstep1
  refine ⟨hd0.congr_deriv ?_, hd1.congr_deriv ?_⟩ <;> linarith

/-- First-order system (`eq-first-order-system`) satisfied by `(I₀(e^x), I₁(e^x))`. -/
theorem hasDerivAt_besselI_comp_exp (x : ℝ) :
    HasDerivAt (fun t ↦ Real.besselI 0 (Real.exp t))
        (Real.exp x * Real.besselI 1 (Real.exp x)) x ∧
      HasDerivAt (fun t ↦ Real.besselI 1 (Real.exp t))
        (Real.exp x * Real.besselI 0 (Real.exp x) - Real.besselI 1 (Real.exp x)) x :=
  hasDerivAt_comp_exp_of_isCarrierSystemOn_two isCarrierSystemOn_besselI x

/-- First-order system (`eq-first-order-system`) satisfied by `(K₀(e^x), -K₁(e^x))`. -/
theorem hasDerivAt_besselK_comp_exp (x : ℝ) :
    HasDerivAt (fun t ↦ Real.besselK 0 (Real.exp t))
        (Real.exp x * (-Real.besselK 1 (Real.exp x))) x ∧
      HasDerivAt (fun t ↦ -Real.besselK 1 (Real.exp t))
        (Real.exp x * Real.besselK 0 (Real.exp x) - (-Real.besselK 1 (Real.exp x))) x :=
  hasDerivAt_comp_exp_of_isCarrierSystemOn_two isCarrierSystemOn_besselK x

/-- Every `C^1` solution pair `(X, Y)` of `X' = exp x * Y, Y' = exp x * X - Y` has `C^2` first
component solving `X''(x) = exp (2 * x) * X(x)`. -/
theorem contDiff_and_iteratedDeriv_two_of_firstOrderSystem {X Y : ℝ → ℝ}
    (hX : ∀ x : ℝ, HasDerivAt X (Real.exp x * Y x) x)
    (hY : ∀ x : ℝ, HasDerivAt Y (Real.exp x * X x - Y x) x) :
    ContDiff ℝ 2 X ∧ ∀ x : ℝ, iteratedDeriv 2 X x = Real.exp (2 * x) * X x := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun x ↦ (hX x).continuousAt
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun x ↦ (hY x).continuousAt
  have hY' : deriv Y = fun x ↦ Real.exp x * X x - Y x := funext fun x ↦ (hY x).deriv
  have hY_cd : ContDiff ℝ 1 Y := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hY x).differentiableAt, hY'.symm ▸ (Real.continuous_exp.mul hXc).sub hYc⟩
  have hX' : deriv X = fun x ↦ Real.exp x * Y x := funext fun x ↦ (hX x).deriv
  have hX_cd : ContDiff ℝ 2 X := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hX x).differentiableAt, by simp, hX'.symm ▸ Real.contDiff_exp.mul hY_cd⟩
  refine ⟨hX_cd, fun x ↦ ?_⟩
  have hd2 : HasDerivAt (fun t ↦ Real.exp t * Y t)
      (Real.exp x * Y x + Real.exp x * (Real.exp x * X x - Y x)) x :=
    (Real.hasDerivAt_exp x).mul (hY x)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (deriv X) x = deriv (fun t ↦ Real.exp t * Y t) x by rw [hX'],
    hd2.deriv, two_mul, Real.exp_add]
  ring

/-- Any solution pair `(X, Y)` of `X' = exp x * Y, Y' = exp x * X - Y` satisfies
`X x = X 0 * egfFun (mBellPrim 2 0) x + Y 0 * egfFun (mBellPrim 2 1) x`. -/
theorem eq_of_firstOrderSystem {X Y : ℝ → ℝ}
    (hX : ∀ x : ℝ, HasDerivAt X (Real.exp x * Y x) x)
    (hY : ∀ x : ℝ, HasDerivAt Y (Real.exp x * X x - Y x) x) (x : ℝ) :
    X x =
      X 0 * egfFun (fun n ↦ (mBellPrim 2 0 n : ℝ)) x +
        Y 0 * egfFun (fun n ↦ (mBellPrim 2 1 n : ℝ)) x := by
  have h := contDiff_and_iteratedDeriv_two_of_firstOrderSystem hX hY
  have hsol := eq_sum_egfFun_mBellPrim_of_iteratedDeriv_eq (by decide) h.1 h.2 x
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hsol
  simpa [iteratedDeriv_one, (hX 0).deriv] using hsol

private lemma contDiff_and_ode_comp_exp_of_isCarrierSystemOn {m : ℕ} [NeZero m]
    {f : Fin m → ℝ → ℝ} (hf : IsCarrierSystemOn m (Set.Ioi 0) f) :
    ContDiff ℝ m (fun x ↦ f 0 (Real.exp x)) ∧
      ∀ x : ℝ, iteratedDeriv m (fun t ↦ f 0 (Real.exp t)) x =
        Real.exp (m * x) * f 0 (Real.exp x) := by
  have hcd : ContDiff ℝ m (fun x ↦ f 0 (Real.exp x)) :=
    ((hf.contDiffOn_infty 0).comp_contDiff Real.contDiff_exp fun x ↦ Real.exp_pos x).of_le
      (by exact_mod_cast le_top)
  refine ⟨hcd, fun x ↦ ?_⟩
  have heq : (fun t ↦ f 0 (Real.exp t)) = fun t ↦ f 0 (1 * Real.exp t) := by ext t; rw [one_mul]
  have hx_mem : x ∈ {u : ℝ | 1 * Real.exp u ∈ Set.Ioi 0} := by simpa using Real.exp_pos x
  rw [heq, iteratedDeriv_comp_mul_exp hf 1 m x hx_mem,
    hf.eulerDerivOp_iterate_primary hx_mem, one_mul, ← Real.exp_nat_mul]

/-- Every real `2`-Bell e.g.f. equals a concrete Wronskian-weighted linear combination of
`I₀(exp x)` and `K₀(exp x)` (`thm-m2-egf`). -/
theorem egfFun_isMBellSeq_two_eq {a : ℕ → ℝ} (ha : IsMBellSeq 2 a) (x : ℝ) :
    egfFun a x =
      (a 0 * Real.besselK 1 1 + a 1 * Real.besselK 0 1) * Real.besselI 0 (Real.exp x) +
        (a 0 * Real.besselI 1 1 - a 1 * Real.besselI 0 1) * Real.besselK 0 (Real.exp x) := by
  let p : ℝ := a 0 * Real.besselK 1 1 + a 1 * Real.besselK 0 1
  let q : ℝ := a 0 * Real.besselI 1 1 - a 1 * Real.besselI 0 1
  let g : ℝ → ℝ := fun t ↦ p * Real.besselI 0 (Real.exp t) + q * Real.besselK 0 (Real.exp t)
  have hI' : ContDiff ℝ 2 (fun u ↦ Real.besselI 0 (Real.exp u)) ∧
      ∀ t : ℝ, iteratedDeriv 2 (fun u ↦ Real.besselI 0 (Real.exp u)) t =
        Real.exp (2 * t) * Real.besselI 0 (Real.exp t) := by
    simpa using contDiff_and_ode_comp_exp_of_isCarrierSystemOn isCarrierSystemOn_besselI
  have hK' : ContDiff ℝ 2 (fun u ↦ Real.besselK 0 (Real.exp u)) ∧
      ∀ t : ℝ, iteratedDeriv 2 (fun u ↦ Real.besselK 0 (Real.exp u)) t =
        Real.exp (2 * t) * Real.besselK 0 (Real.exp t) := by
    simpa using contDiff_and_ode_comp_exp_of_isCarrierSystemOn isCarrierSystemOn_besselK
  have hg_cd : ContDiff ℝ 2 g := (contDiff_const.mul hI'.1).add (contDiff_const.mul hK'.1)
  have hg_ode : ∀ t : ℝ, iteratedDeriv 2 g t = Real.exp (2 * t) * g t := fun t ↦ by
    change iteratedDeriv 2 (fun u ↦
      p * Real.besselI 0 (Real.exp u) + q * Real.besselK 0 (Real.exp u)) t = _
    rw [iteratedDeriv_fun_add (contDiff_const.mul hI'.1).contDiffAt
      (contDiff_const.mul hK'.1).contDiffAt, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, hI'.2 t, hK'.2 t]
    dsimp only [g]; ring
  have ha_cd : ContDiff ℝ 2 (egfFun a) :=
    (contDiff_egfFun_of_isMBellSeq (by decide) ha).of_le le_top
  have ha_sum : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ)) :=
    fun r ↦ summable_abs_egfFun_of_isMBellSeq (by decide) ha r
  have hw := bessel_wronskian (by norm_num : (0 : ℝ) < 1)
  simp only [inv_one] at hw
  have h0_eq : g 0 = egfFun a 0 := by
    rw [egfFun_at_zero]; dsimp only [g, p, q]; rw [Real.exp_zero]; linear_combination a 0 * hw
  have h1_eq : deriv g 0 = deriv (egfFun a) 0 := by
    have hd := ((hasDerivAt_besselI_comp_exp 0).1.const_mul p).fun_add
      ((hasDerivAt_besselK_comp_exp 0).1.const_mul q)
    change deriv (fun u ↦
      p * Real.besselI 0 (Real.exp u) + q * Real.besselK 0 (Real.exp u)) 0 = _
    rw [hd.deriv, deriv_egfFun_at_zero ha_sum, Real.exp_zero]
    dsimp only [p, q]; linear_combination a 1 * hw
  have hdiff_0 : ∀ j < 2, iteratedDeriv j (fun t ↦ egfFun a t - g t) 0 = 0 := by
    intro j hj
    have hj_le : (j : ℕ∞ω) ≤ (2 : ℕ) := by exact_mod_cast hj.le
    rw [iteratedDeriv_fun_sub (ha_cd.of_le hj_le).contDiffAt (hg_cd.of_le hj_le).contDiffAt]
    interval_cases j <;> simp [h0_eq, h1_eq]
  have hdiff_ode : ∀ t : ℝ,
      iteratedDeriv 2 (fun u ↦ egfFun a u - g u) t = Real.exp (2 * t) * (egfFun a t - g t) :=
    fun t ↦ by
      rw [iteratedDeriv_fun_sub ha_cd.contDiffAt hg_cd.contDiffAt,
        iteratedDeriv_egfFun_of_isMBellSeq (by decide) ha t, hg_ode t]
      norm_cast
      ring
  exact sub_eq_zero.mp
    (eq_zero_of_iteratedDeriv_eq_exp_mul (by decide) (ha_cd.sub hg_cd) hdiff_ode hdiff_0 x)

/-- Uniqueness of the Bessel coefficients `(p, q)` in `egfFun a x = p * I₀(e^x) + q * K₀(e^x)`
(`thm-m2-egf`). -/
theorem existsUnique_egfFun_isMBellSeq_two {a : ℕ → ℝ} (ha : IsMBellSeq 2 a) :
    ∃! pq : ℝ × ℝ,
      ∀ x : ℝ, egfFun a x = pq.1 * Real.besselI 0 (Real.exp x) +
        pq.2 * Real.besselK 0 (Real.exp x) := by
  refine ⟨(a 0 * Real.besselK 1 1 + a 1 * Real.besselK 0 1,
      a 0 * Real.besselI 1 1 - a 1 * Real.besselI 0 1),
    fun x ↦ egfFun_isMBellSeq_two_eq ha x, ?_⟩
  rintro ⟨p, q⟩ hpq
  have ha_sum : ∀ r : ℝ, Summable (fun n : ℕ ↦ |a n| * r ^ n / (n ! : ℝ)) :=
    fun r ↦ summable_abs_egfFun_of_isMBellSeq (by decide) ha r
  have hfun : egfFun a = fun x ↦ p * Real.besselI 0 (Real.exp x) +
      q * Real.besselK 0 (Real.exp x) := funext hpq
  have hd := ((hasDerivAt_besselI_comp_exp 0).1.const_mul p).fun_add
    ((hasDerivAt_besselK_comp_exp 0).1.const_mul q)
  have h0_eq : a 0 = p * Real.besselI 0 1 + q * Real.besselK 0 1 := by
    simpa [egfFun_at_zero, Real.exp_zero] using hpq 0
  have h1_eq : a 1 = p * Real.besselI 1 1 - q * Real.besselK 1 1 := by
    have hderiv := deriv_egfFun_at_zero ha_sum
    rw [hfun, hd.deriv] at hderiv
    simp only [Real.exp_zero] at hderiv
    linarith
  have hw := bessel_wronskian (by norm_num : (0 : ℝ) < 1)
  simp only [inv_one] at hw
  ext
  · linear_combination -Real.besselK 1 1 * h0_eq - Real.besselK 0 1 * h1_eq - p * hw
  · linear_combination -Real.besselI 1 1 * h0_eq + Real.besselI 0 1 * h1_eq - q * hw

/-- Explicit Bessel e.g.f. for the primitive `2`-Bell sequence `mBellPrim 2 0` (OEIS A351143). -/
theorem egfFun_mBellPrim_two_zero (x : ℝ) :
    egfFun (fun n ↦ (mBellPrim 2 0 n : ℝ)) x =
      Real.besselK 1 1 * Real.besselI 0 (Real.exp x) +
        Real.besselI 1 1 * Real.besselK 0 (Real.exp x) := by
  simpa using egfFun_isMBellSeq_two_eq (isMBellSeq_cast_mBellPrim (R := ℝ) (by decide) 0) x

/-- Explicit Bessel e.g.f. for the primitive `2`-Bell sequence `mBellPrim 2 1` (OEIS A351028). -/
theorem egfFun_mBellPrim_two_one (x : ℝ) :
    egfFun (fun n ↦ (mBellPrim 2 1 n : ℝ)) x =
      Real.besselK 0 1 * Real.besselI 0 (Real.exp x) -
        Real.besselI 0 1 * Real.besselK 0 (Real.exp x) := by
  simpa [sub_eq_add_neg] using
    egfFun_isMBellSeq_two_eq (isMBellSeq_cast_mBellPrim (R := ℝ) (by decide) 1) x

/-- Explicit Bessel e.g.f. for the composite `2`-Bell sequence `mBell 2` (OEIS A007472). -/
theorem egfFun_mBell_two (x : ℝ) :
    egfFun (fun n ↦ (mBell 2 n : ℝ)) x =
      (Real.besselK 0 1 + Real.besselK 1 1) * Real.besselI 0 (Real.exp x) +
        (Real.besselI 1 1 - Real.besselI 0 1) * Real.besselK 0 (Real.exp x) := by
  simpa [add_comm (Real.besselK 1 1)] using
    egfFun_isMBellSeq_two_eq (isMBellSeq_cast_mBell (R := ℝ) (by decide)) x

end BesselBellEGF

/-! ### 4. Generalized Dobiński Formulas (`thm-general-dobinski`, `thm-bessel-dobiski`,
`thm-besselk-dobinski`) -/

section Dobinski

/-- The generalized Dobiński sum `S_m(n) = ∑' k, (m * k)^n / (m^k * k!)^m`. -/
noncomputable def generalDobinskiSum (m n : ℕ) : ℝ :=
  ∑' k : ℕ, ((m * k : ℝ) ^ n) / (((m : ℝ) ^ k * (k ! : ℝ)) ^ m)

/-- Definitional unfolding of `generalDobinskiSum`. -/
theorem generalDobinskiSum_def (m n : ℕ) :
    generalDobinskiSum m n =
      ∑' k : ℕ, ((m * k : ℝ) ^ n) / (((m : ℝ) ^ k * (k ! : ℝ)) ^ m) :=
  rfl

/-- The `m = 2` Bessel--Dobiński sum `S(n) = ∑' k, (2 * k)^n / (2^k * k!)^2`. -/
noncomputable def besselDobinskiSum (n : ℕ) : ℝ :=
  ∑' k : ℕ, ((2 * k : ℝ) ^ n) / ((2 ^ k * (k ! : ℝ)) ^ 2)

/-- Definitional unfolding of `besselDobinskiSum`. -/
theorem besselDobinskiSum_def (n : ℕ) :
    besselDobinskiSum n = ∑' k : ℕ, ((2 * k : ℝ) ^ n) / ((2 ^ k * (k ! : ℝ)) ^ 2) :=
  rfl

/-- Coincidence `besselDobinskiSum n = generalDobinskiSum 2 n`. -/
theorem besselDobinskiSum_eq_generalDobinskiSum (n : ℕ) :
    besselDobinskiSum n = generalDobinskiSum 2 n := by
  rw [besselDobinskiSum_def, generalDobinskiSum_def]
  norm_num

private noncomputable def dobinskiGrid (m : ℕ) (u : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((m * p.1 : ℝ) * u) ^ p.2 / (p.2 ! : ℝ) / (((m : ℝ) ^ p.1 * (p.1 ! : ℝ)) ^ m)

private lemma tsum_dobinskiGrid_col {m : ℕ} (hm : 1 ≤ m) (u : ℝ) (k : ℕ) :
    ∑' n : ℕ, dobinskiGrid m u (k, n) = (Real.exp u / m) ^ (m * k) / ((k ! : ℝ) ^ m) := by
  have hexp : ∑' n : ℕ, ((m * k : ℝ) * u) ^ n / (n ! : ℝ) = Real.exp ((m * k : ℝ) * u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((m * k : ℝ) * u)).symm
  simp only [dobinskiGrid, tsum_div_const, hexp]
  rw [mul_pow, ← pow_mul (m : ℝ) k m, mul_comm k m, div_pow, ← Real.exp_nat_mul]
  have hm_ne : (m : ℝ) ^ (m * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hk_ne : (k ! : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have he_eq : Real.exp (((m * k : ℕ) : ℝ) * u) = Real.exp ((m * k : ℝ) * u) := by push_cast; rfl
  rw [he_eq]
  field_simp [hm_ne, hk_ne]

private lemma summable_dobinskiGrid_abs {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Summable (dobinskiGrid m |x|) := by
  have hg_nonneg : ∀ p, 0 ≤ dobinskiGrid m |x| p := fun p ↦ by
    dsimp only [dobinskiGrid]; positivity
  have hg_row : ∀ k : ℕ, Summable (fun n ↦ dobinskiGrid m |x| (k, n)) := fun k ↦
    ((Real.summable_pow_div_factorial ((m * k : ℝ) * |x|)).div_const
      (((m : ℝ) ^ k * (k ! : ℝ)) ^ m)).congr fun _ ↦ rfl
  have hg_col : Summable (fun k ↦ ∑' n, dobinskiGrid m |x| (k, n)) :=
    (summable_hyperBessel_zero hm (Real.exp |x|)).congr fun k ↦
      (tsum_dobinskiGrid_col hm |x| k).symm
  exact (summable_prod_of_nonneg hg_nonneg).mpr ⟨hg_row, hg_col⟩

private lemma norm_dobinskiGrid_eq (m : ℕ) (x : ℝ) (p : ℕ × ℕ) :
    ‖dobinskiGrid m x p‖ = dobinskiGrid m |x| p := by
  dsimp only [dobinskiGrid]
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg p.1)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p.2 !)),
    abs_of_nonneg (pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) p.1)
      (Nat.cast_nonneg (α := ℝ) (p.1 !))) m)]

/-- Summability of the defining series of `generalDobinskiSum m n` (`1 ≤ m`). -/
theorem summable_generalDobinskiSum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Summable (fun k : ℕ ↦ ((m * k : ℝ) ^ n) / (((m : ℝ) ^ k * (k ! : ℝ)) ^ m)) := by
  have hswap : Summable (fun p : ℕ × ℕ ↦ dobinskiGrid m |(1 : ℝ)| (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_dobinskiGrid_abs hm 1)
  have hcol := ((summable_prod_of_nonneg (fun p : ℕ × ℕ ↦ by
    dsimp only [dobinskiGrid]; positivity)).mp hswap).1 n
  refine (hcol.mul_left (n ! : ℝ)).congr fun k ↦ ?_
  have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [dobinskiGrid]; simp only [abs_one, mul_one]; field_simp [hne]

/-- Generalized Dobiński e.g.f. (`thm-general-dobinski`, `1 ≤ m`):
`∑ n, generalDobinskiSum m n * x^n / n! = hyperBessel m 0 (exp x)`. -/
theorem hasSum_hyperBessel_zero_exp {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasSum (fun n : ℕ ↦ generalDobinskiSum m n * x ^ n / (n ! : ℝ))
      (hyperBessel m 0 (Real.exp x)) := by
  have hf_norm : Summable (fun p : ℕ × ℕ ↦ ‖dobinskiGrid m x p‖) :=
    (summable_dobinskiGrid_abs hm x).congr fun p ↦ (norm_dobinskiGrid_eq m x p).symm
  have hf : Summable (dobinskiGrid m x) := hf_norm.of_norm
  have hf_swap_norm : Summable (fun p : ℕ × ℕ ↦ ‖dobinskiGrid m x (p.2, p.1)‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf_norm
  have hsplit := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf_swap_norm
  have hrow_n : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖dobinskiGrid m x (k, n)‖) := fun n ↦
    (hsplit.1 n).congr fun _ ↦ rfl
  have hcol_n : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖dobinskiGrid m x (k, n)‖) :=
    hsplit.2.congr fun _ ↦ tsum_congr fun _ ↦ rfl
  have houter : Summable (fun n : ℕ ↦ ∑' k : ℕ, dobinskiGrid m x (k, n)) :=
    hcol_n.of_norm_bounded fun n ↦ norm_tsum_le_tsum_norm (hrow_n n)
  have hterm_n : ∀ n : ℕ,
      generalDobinskiSum m n * x ^ n / (n ! : ℝ) = ∑' k : ℕ, dobinskiGrid m x (k, n) := by
    intro n
    have heq : (fun k : ℕ ↦ dobinskiGrid m x (k, n)) = fun k : ℕ ↦
        (((m * (k : ℝ)) ^ n) / (((m : ℝ) ^ k * (k ! : ℝ)) ^ m)) * (x ^ n / (n ! : ℝ)) := by
      ext k; simp only [dobinskiGrid, mul_pow]; ring
    rw [heq, tsum_mul_right, generalDobinskiSum_def]; ring
  have hcomm : ∑' k : ℕ, ∑' n : ℕ, dobinskiGrid m x (k, n) =
      ∑' n : ℕ, ∑' k : ℕ, dobinskiGrid m x (k, n) :=
    (Summable.tsum_comm' (f := fun k n ↦ dobinskiGrid m x (k, n)) hf
      (fun k ↦ ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf_norm).1 k |>.of_norm)
      (fun n ↦ (hrow_n n).of_norm)).symm
  have hlhs : ∑' k : ℕ, ∑' n : ℕ, dobinskiGrid m x (k, n) = hyperBessel m 0 (Real.exp x) := by
    rw [hyperBessel_zero_right hm]
    exact tsum_congr (tsum_dobinskiGrid_col hm x)
  have hsum := houter.hasSum
  rw [← hcomm, hlhs] at hsum
  exact hsum.congr_fun hterm_n

/-- Generalized Dobiński formula (`thm-general-dobinski`, `1 ≤ m`):
`generalDobinskiSum m n = ∑ r < m, (mBellPrim m r n : ℝ) * hyperBessel m r 1`. -/
theorem generalDobinskiSum_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    generalDobinskiSum m n =
      ∑ r ∈ Finset.range m, (mBellPrim m r n : ℝ) * hyperBessel m r 1 := by
  have : NeZero m := ⟨by omega⟩
  let a : ℕ → ℝ := generalDobinskiSum m
  let b : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.range m, (mBellPrim m r k : ℝ) * hyperBessel m r 1
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ tsum_nonneg fun j ↦ by positivity
  have ha_sum : ∀ r : ℝ, Summable (fun k : ℕ ↦ |a k| * r ^ k / (k ! : ℝ)) := fun r ↦ by
    refine Summable.of_norm_bounded (hasSum_hyperBessel_zero_exp hm |r|).summable fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_pow,
      abs_of_nonneg (ha_nonneg k), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k !))]
  have hb_seq : IsMBellSeq m b := by
    rw [isMBellSeq_def]
    intro k
    dsimp only [b]
    simp_rw [mBellPrim_add hm, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hb_sum : ∀ r : ℝ, Summable (fun k : ℕ ↦ |b k| * r ^ k / (k ! : ℝ)) :=
    fun r ↦ summable_abs_egfFun_of_isMBellSeq hm hb_seq r
  have hegf_eq : egfFun a = egfFun b := by
    ext t
    have h1 := hasSum_hyperBessel_zero_exp hm t
    have h2 := hasSum_carrierTouchard_hyperBessel m one_pos t
    rw [one_mul] at h2
    have heq_b : ∀ k : ℕ, carrierTouchard m (fun r ↦ hyperBessel m r.1) k 1 = b k := fun k ↦ by
      rw [carrierTouchard_one_eq_sum_mBellPrim]
      exact Fin.sum_univ_eq_sum_range (fun r ↦ (mBellPrim m r k : ℝ) * hyperBessel m r 1) m
    have h2' : HasSum (fun k : ℕ ↦ b k * t ^ k / (k ! : ℝ)) (hyperBessel m 0 (Real.exp t)) :=
      h2.congr_fun fun k ↦ by rw [heq_b k]; ring
    rw [egfFun_def, egfFun_def, h1.tsum_eq, h2'.tsum_eq]
  have hn := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f 0) hegf_eq
  rw [iteratedDeriv_egfFun_of_summable ha_sum n 0,
    iteratedDeriv_egfFun_of_summable hb_sum n 0, egfFun_at_zero, egfFun_at_zero] at hn
  simpa using hn

/-- The function `x ↦ hyperBessel m 0 (Real.exp x)` is `C^m` and solves
`y^(m)(x) = exp (m * x) * y x` (`thm-general-dobinski`, `1 ≤ m`). -/
theorem iteratedDeriv_hyperBessel_zero_comp_exp {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ m (fun x ↦ hyperBessel m 0 (Real.exp x)) ∧
      ∀ x : ℝ, iteratedDeriv m (fun t ↦ hyperBessel m 0 (Real.exp t)) x =
        Real.exp (m * x) * hyperBessel m 0 (Real.exp x) := by
  have : NeZero m := ⟨by omega⟩
  simpa using contDiff_and_ode_comp_exp_of_isCarrierSystemOn (isCarrierSystemOn_hyperBessel m)

/-- Specialization of `generalDobinskiSum` to `m = 1` (classical Dobiński formula). -/
theorem generalDobinskiSum_one_eq (n : ℕ) :
    generalDobinskiSum 1 n = (Nat.bell n : ℝ) * Real.exp 1 := by
  rw [generalDobinskiSum_eq le_rfl n, Finset.range_one, Finset.sum_singleton,
    hyperBessel_one_zero, ← mBell_one_eq_bell n, mBell_def, Finset.range_one,
    Finset.sum_singleton]

/-- Specialization of `hasSum_hyperBessel_zero_exp` to `m = 1`:
`∑ n, generalDobinskiSum 1 n * x^n / n! = exp (exp x)`. -/
theorem hasSum_exp_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ generalDobinskiSum 1 n * x ^ n / (n ! : ℝ)) (Real.exp (Real.exp x)) := by
  simpa [hyperBessel_one_zero] using hasSum_hyperBessel_zero_exp le_rfl x

/-- Dobiński-like e.g.f. for `I₀(exp x)` (`thm-bessel-dobiski`). -/
theorem hasSum_besselI_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ besselDobinskiSum n * x ^ n / (n ! : ℝ))
      (Real.besselI 0 (Real.exp x)) := by
  simp_rw [besselDobinskiSum_eq_generalDobinskiSum]
  simpa [hyperBessel_two_zero] using hasSum_hyperBessel_zero_exp (by decide : 1 ≤ 2) x

/-- Dobiński-like coefficient formula (`thm-bessel-dobiski`):
`besselDobinskiSum n = mBellPrim 2 0 n * I₀(1) + mBellPrim 2 1 n * I₁(1)`. -/
theorem besselDobinskiSum_eq (n : ℕ) :
    besselDobinskiSum n =
      (mBellPrim 2 0 n : ℝ) * Real.besselI 0 1 +
        (mBellPrim 2 1 n : ℝ) * Real.besselI 1 1 := by
  rw [besselDobinskiSum_eq_generalDobinskiSum, generalDobinskiSum_eq (by decide) n,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    hyperBessel_two_zero, hyperBessel_two_one]

/-- Dobiński-like Maclaurin expansion of `K₀(exp x)` (`thm-besselk-dobinski`). -/
theorem hasSum_besselK_exp (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        ((mBellPrim 2 0 n : ℝ) * Real.besselK 0 1 -
          (mBellPrim 2 1 n : ℝ) * Real.besselK 1 1) * x ^ n / (n ! : ℝ))
      (Real.besselK 0 (Real.exp x)) := by
  have h := hasSum_carrierTouchard_besselK one_pos x
  rw [one_mul] at h
  refine h.congr_fun fun n ↦ ?_
  rw [carrierTouchard_one_eq_sum_mBellPrim, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  ring

end Dobinski

/-! ### 5. $m$-Touchard Polynomials, Bessel--Touchard Polynomials, and Analytic Row Sums -/

section TouchardPolynomials

/-- The $m$-Touchard polynomials `ℬ^{(m)}_n(X) = ∑ k ≤ n, mStirlingSecond m n k • X^k`. -/
noncomputable def mTouchardPoly (R : Type*) [Semiring R] (m n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), (mStirlingSecond m n k : R) • Polynomial.X ^ k

/-- Definitional unfolding of `mTouchardPoly`. -/
theorem mTouchardPoly_def (R : Type*) [Semiring R] (m n : ℕ) :
    mTouchardPoly R m n =
      ∑ k ∈ Finset.range (n + 1), (mStirlingSecond m n k : R) • Polynomial.X ^ k :=
  rfl

/-- The Bessel--Touchard polynomials `ℬ_n = mTouchardPoly ℝ 2 n`. -/
noncomputable def besselTouchardPoly (n : ℕ) : ℝ[X] :=
  mTouchardPoly ℝ 2 n

/-- Definitional unfolding of `besselTouchardPoly`. -/
theorem besselTouchardPoly_def (n : ℕ) :
    besselTouchardPoly n = mTouchardPoly ℝ 2 n :=
  rfl

/-- Coefficient of `X^k` in `mTouchardPoly R m n`. -/
@[simp]
theorem coeff_mTouchardPoly (R : Type*) [Semiring R] (m n k : ℕ) :
    (mTouchardPoly R m n).coeff k = (mStirlingSecond m n k : R) := by
  rw [mTouchardPoly_def, Polynomial.finsetSum_coeff]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [mStirlingSecond_eq_zero_of_lt hnk, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_lt : j < k := lt_of_le_of_lt hj_le hnk
    simp [hj_lt.ne']

/-- Evaluation of `mTouchardPoly R m n` at `x : R`. -/
theorem eval_mTouchardPoly (R : Type*) [Semiring R] (m n : ℕ) (x : R) :
    (mTouchardPoly R m n).eval x =
      ∑ k ∈ Finset.range (n + 1), (mStirlingSecond m n k : R) * x ^ k := by
  rw [mTouchardPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, Polynomial.eval_X_pow, smul_eq_mul]

private lemma hasSum_bessel_carrier_combo {x : ℝ} (hx : 0 < x) (t p q : ℝ) :
    HasSum
      (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (mStirlingSecond 2 n k : ℝ) * x ^ k *
            (if k % 2 = 0 then p * Real.besselI 0 x + q * Real.besselK 0 x
              else p * Real.besselI 1 x - q * Real.besselK 1 x))
      (p * Real.besselI 0 (x * Real.exp t) + q * Real.besselK 0 (x * Real.exp t)) := by
  refine ((hasSum_carrierTouchard_besselI hx t).mul_left p |>.add
    ((hasSum_carrierTouchard_besselK hx t).mul_left q)).congr_fun fun n ↦ ?_
  rw [carrierTouchard_def, carrierTouchard_def]
  have hterm :
      p * ((t ^ n / (n ! : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), (mStirlingSecond 2 n k : ℝ) * x ^ k *
            (![Real.besselI 0, Real.besselI 1] ⟨k % 2, Nat.mod_lt k zero_lt_two⟩ x)) +
        q * ((t ^ n / (n ! : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), (mStirlingSecond 2 n k : ℝ) * x ^ k *
            (![Real.besselK 0, fun y ↦ -Real.besselK 1 y]
              ⟨k % 2, Nat.mod_lt k zero_lt_two⟩ x)) =
      (t ^ n / (n ! : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), (mStirlingSecond 2 n k : ℝ) * x ^ k *
          (p * (![Real.besselI 0, Real.besselI 1] ⟨k % 2, Nat.mod_lt k zero_lt_two⟩ x) +
            q * (![Real.besselK 0, fun y ↦ -Real.besselK 1 y]
              ⟨k % 2, Nat.mod_lt k zero_lt_two⟩ x)) := by
    rw [mul_left_comm p, mul_left_comm q, ← mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hterm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [hk]
  · simp [hk, sub_eq_add_neg]

/-- Generating function for the Bessel--Touchard polynomials (`thm-bb-polynomials`): for `0 < x`
and `t : ℝ`,
`∑ n, (t^n / n!) * (mTouchardPoly ℝ 2 n).eval x =`
`x * (K₀(x) + K₁(x)) * I₀(x e^t) + x * (I₁(x) - I₀(x)) * K₀(x e^t)`. -/
theorem hasSum_besselTouchardPoly {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * (mTouchardPoly ℝ 2 n).eval x)
      (x * (Real.besselK 0 x + Real.besselK 1 x) * Real.besselI 0 (x * Real.exp t) +
        x * (Real.besselI 1 x - Real.besselI 0 x) * Real.besselK 0 (x * Real.exp t)) := by
  have h := hasSum_bessel_carrier_combo hx t
    (x * (Real.besselK 0 x + Real.besselK 1 x))
    (x * (Real.besselI 1 x - Real.besselI 0 x))
  have hw := bessel_wronskian hx
  have h0 : x * (Real.besselK 0 x + Real.besselK 1 x) * Real.besselI 0 x +
      x * (Real.besselI 1 x - Real.besselI 0 x) * Real.besselK 0 x = 1 := by
    linear_combination x * hw + mul_inv_cancel₀ hx.ne'
  have h1 : x * (Real.besselK 0 x + Real.besselK 1 x) * Real.besselI 1 x -
      x * (Real.besselI 1 x - Real.besselI 0 x) * Real.besselK 1 x = 1 := by
    linear_combination x * hw + mul_inv_cancel₀ hx.ne'
  refine h.congr_fun fun n ↦ ?_
  rw [eval_mTouchardPoly]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [h0, h1]

/-- Generating function stated directly for `besselTouchardPoly` (`thm-bb-polynomials`). -/
theorem hasSum_besselTouchardPoly_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * (besselTouchardPoly n).eval x)
      (x * (Real.besselK 0 x + Real.besselK 1 x) * Real.besselI 0 (x * Real.exp t) +
        x * (Real.besselI 1 x - Real.besselI 0 x) * Real.besselK 0 (x * Real.exp t)) := by
  simpa only [besselTouchardPoly_def] using hasSum_besselTouchardPoly hx t

/-- Even-column bivariate generating function for Bessel--Stirling numbers (`cor-2bell-rowsums`). -/
theorem hasSum_even_mStirlingSecond_two {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) *
        ∑ k ∈ (Finset.range (n + 1)).filter (· % 2 = 0),
          (mStirlingSecond 2 n k : ℝ) * x ^ k)
      (x * Real.besselK 1 x * Real.besselI 0 (x * Real.exp t) +
        x * Real.besselI 1 x * Real.besselK 0 (x * Real.exp t)) := by
  have h := hasSum_bessel_carrier_combo hx t (x * Real.besselK 1 x) (x * Real.besselI 1 x)
  have hw := bessel_wronskian hx
  have h0 : x * Real.besselK 1 x * Real.besselI 0 x +
      x * Real.besselI 1 x * Real.besselK 0 x = 1 := by
    linear_combination x * hw + mul_inv_cancel₀ hx.ne'
  refine h.congr_fun fun n ↦ ?_
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [h0, mul_one]
  · ring

/-- Odd-column bivariate generating function for Bessel--Stirling numbers (`cor-2bell-rowsums`). -/
theorem hasSum_odd_mStirlingSecond_two {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) *
        ∑ k ∈ (Finset.range (n + 1)).filter (· % 2 = 1),
          (mStirlingSecond 2 n k : ℝ) * x ^ k)
      (x * Real.besselK 0 x * Real.besselI 0 (x * Real.exp t) +
        -(x * Real.besselI 0 x) * Real.besselK 0 (x * Real.exp t)) := by
  have h := hasSum_bessel_carrier_combo hx t (x * Real.besselK 0 x) (-(x * Real.besselI 0 x))
  have hw := bessel_wronskian hx
  have h1 : x * Real.besselK 0 x * Real.besselI 1 x -
      -(x * Real.besselI 0 x) * Real.besselK 1 x = 1 := by
    linear_combination x * hw + mul_inv_cancel₀ hx.ne'
  refine h.congr_fun fun n ↦ ?_
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> split_ifs <;> try omega
  · ring
  · rw [h1, mul_one]

private lemma nat_eq_of_hasSum_egf_eq {a b : ℕ → ℕ} {G : ℝ → ℝ}
    (ha : ∀ t : ℝ, HasSum (fun n : ℕ ↦ (t ^ n / (n ! : ℝ)) * (a n : ℝ)) (G t))
    (hb : ∀ t : ℝ, egfFun (fun n : ℕ ↦ (b n : ℝ)) t = G t)
    (hb_sum : ∀ r : ℝ, Summable (fun n : ℕ ↦ |(b n : ℝ)| * r ^ n / (n ! : ℝ))) (n : ℕ) :
    a n = b n := by
  have ha_sum : ∀ r : ℝ, Summable (fun k : ℕ ↦ |(a k : ℝ)| * r ^ k / (k ! : ℝ)) := fun r ↦ by
    refine Summable.of_norm_bounded (ha |r|).summable fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (a k)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k !))]
    exact (by ring : (a k : ℝ) * |r| ^ k / (k ! : ℝ) = (|r| ^ k / (k ! : ℝ)) * (a k : ℝ)).le
  have hegf_eq : egfFun (fun k ↦ (a k : ℝ)) = egfFun (fun k ↦ (b k : ℝ)) := by
    ext t
    have h1' : egfFun (fun k ↦ (a k : ℝ)) t = G t := by
      rw [egfFun_def, ← (ha t).tsum_eq]
      exact tsum_congr fun k ↦ by ring
    rw [h1', hb t]
  have hn := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv n f 0) hegf_eq
  rw [iteratedDeriv_egfFun_of_summable ha_sum n 0,
    iteratedDeriv_egfFun_of_summable hb_sum n 0, egfFun_at_zero, egfFun_at_zero] at hn
  simpa using hn

/-- Analytic `G(t, 1)` proof of the `m = 2` row-sum identity (`cor-2bell-rowsums`). -/
theorem sum_mStirlingSecond_two_eq_mBell_analytic (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), mStirlingSecond 2 n k = mBell 2 n := by
  refine nat_eq_of_hasSum_egf_eq
    (a := fun k ↦ ∑ j ∈ Finset.range (k + 1), mStirlingSecond 2 k j)
    (b := mBell 2)
    (G := fun t ↦
      (Real.besselK 0 1 + Real.besselK 1 1) * Real.besselI 0 (Real.exp t) +
        (Real.besselI 1 1 - Real.besselI 0 1) * Real.besselK 0 (Real.exp t))
    (fun t ↦ by simpa [eval_mTouchardPoly] using hasSum_besselTouchardPoly one_pos t)
    egfFun_mBell_two
    (fun r ↦ summable_abs_egfFun_of_isMBellSeq (by decide) (isMBellSeq_cast_mBell (by decide)) r)
    n

/-- Analytic proof of the `m = 2` even-column row-sum identity (`cor-2bell-rowsums`). -/
theorem sum_filter_even_mStirlingSecond_two_analytic (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (· % 2 = 0), mStirlingSecond 2 n k =
      mBellPrim 2 0 n := by
  refine nat_eq_of_hasSum_egf_eq
    (a := fun k ↦ ∑ j ∈ (Finset.range (k + 1)).filter (· % 2 = 0), mStirlingSecond 2 k j)
    (b := mBellPrim 2 0)
    (G := fun t ↦
      Real.besselK 1 1 * Real.besselI 0 (Real.exp t) +
        Real.besselI 1 1 * Real.besselK 0 (Real.exp t))
    (fun t ↦ by simpa using hasSum_even_mStirlingSecond_two one_pos t)
    egfFun_mBellPrim_two_zero
    (fun r ↦ summable_abs_egfFun_of_isMBellSeq (by decide)
      (isMBellSeq_cast_mBellPrim (by decide) 0) r) n

/-- Analytic proof of the `m = 2` odd-column row-sum identity (`cor-2bell-rowsums`). -/
theorem sum_filter_odd_mStirlingSecond_two_analytic (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (· % 2 = 1), mStirlingSecond 2 n k =
      mBellPrim 2 1 n := by
  refine nat_eq_of_hasSum_egf_eq
    (a := fun k ↦ ∑ j ∈ (Finset.range (k + 1)).filter (· % 2 = 1), mStirlingSecond 2 k j)
    (b := mBellPrim 2 1)
    (G := fun t ↦
      Real.besselK 0 1 * Real.besselI 0 (Real.exp t) -
        Real.besselI 0 1 * Real.besselK 0 (Real.exp t))
    (fun t ↦ by simpa [sub_eq_add_neg] using hasSum_odd_mStirlingSecond_two one_pos t)
    egfFun_mBellPrim_two_one
    (fun r ↦ summable_abs_egfFun_of_isMBellSeq (by decide)
      (isMBellSeq_cast_mBellPrim (by decide) 1) r) n

end TouchardPolynomials

end Papers.arxiv_2608_12011
