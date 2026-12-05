module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2608_02861.PlanarSpectralReduction
public import Papers.arxiv_2608_02861.UnitaryDevelopment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Straight-Line Bessel Formula, Degree-4 Non-Commutativity, and Path-Space Uniqueness

This module formalizes Corollary `cor:bessel` (`\label{eq:bessel}`), Example `ex:d2`, and Remark
`rem:pathspace-uniqueness` from Section 4 of Aniceto, Cass, and Crew, "Topological Recursion and
Quantum Path Signatures" (`arXiv:2608.02861v1`), under standard Lean axioms:

- Straight-line paths `linePath v`, their iterated path signature `pathSig_linePath`, the
  alternating Catalan series `hasSum_planarWilsonLine_linePath`, and the closed-form Bessel
  identity `planarWilsonLine_linePath_eq_besselJ` (`\label{cor:bessel}`, `\label{eq:bessel}`).
- Explicit degree-$4$ planar moments `planarMoment_two_values` ($M_{0011} = M_{0110} = 1$,
  $M_{0101} = 0$) and the degree-$4$ simplex pairing formula `evSeries_homogPart_four_planarMGF`
  (`\label{ex:d2}`).
- Agreement of the adjacent and nested degree-$4$ noncrossing pairing integrals on straight lines
  (`deg4_pairings_eq_on_linePath`) and strict separation on the smooth planar parabola
  `parabolaPath2D` over $[0, 1]$ (`deg4_pairings_lt_on_parabolaPath2D`,
  `deg4_pairings_ne_on_parabolaPath2D`).
- Path-space uniqueness `planarWilsonLine_unique_of_solves` for continuous solutions of the
  planar path development equation via `eq_of_quadratic_twoSimplex_volterra`, together with
  explicit non-injectivity witnesses for fixed-path evaluation
  (`evSeries_not_injective_on_linePath_of_two_le`, `evSeries_not_injective_on_fixed_path`,
  `\label{rem:pathspace-uniqueness}`).

## Main declarations

- `Papers.«arxiv-2608.02861».linePath`, `Papers.«arxiv-2608.02861».pathSig_linePath`,
  `Papers.«arxiv-2608.02861».hasSum_planarWilsonLine_linePath`,
  `Papers.«arxiv-2608.02861».planarWilsonLine_linePath_eq_besselJ`,
  `Papers.«arxiv-2608.02861».planarWilsonLine_linePath_eq_one_of_zero`
- `Papers.«arxiv-2608.02861».planarMoment_two_values`,
  `Papers.«arxiv-2608.02861».deg4PairingAdjacent`, `Papers.«arxiv-2608.02861».deg4PairingNested`,
  `Papers.«arxiv-2608.02861».evSeries_homogPart_four_planarMGF`,
  `Papers.«arxiv-2608.02861».evSeries_homogPart_four_planarMGF_eq_add`,
  `Papers.«arxiv-2608.02861».parabolaPath2D`,
  `Papers.«arxiv-2608.02861».deg4_pairings_eq_on_linePath`,
  `Papers.«arxiv-2608.02861».deg4_pairings_lt_on_parabolaPath2D`,
  `Papers.«arxiv-2608.02861».deg4_pairings_ne_on_parabolaPath2D`
- `Papers.«arxiv-2608.02861».planarWilsonLine_unique_of_solves`,
  `Papers.«arxiv-2608.02861».evSeries_not_injective_on_linePath_of_two_le`,
  `Papers.«arxiv-2608.02861».evSeries_not_injective_on_fixed_path`
-/

public section

open Filter Finset MeasureTheory Real TauCeti
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

/-! ### Straight-Line Paths and the Bessel Function Formula -/

section StraightLineAndBessel

variable {d : ℕ}

/-- Straight-line smooth path $\gamma_v(t) = t v$ in $\mathbb{R}^d$ (`\label{cor:bessel}`). -/
noncomputable def linePath {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : SmoothPath d :=
  ⟨fun t ↦ t • v, contDiff_id.smul contDiff_const⟩

theorem linePath_apply (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (linePath v).1 t = t • v := by
  unfold linePath; rfl

@[simp]
theorem deriv_linePath (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (linePath v).1 t = v := by
  have hd : HasDerivAt (fun u : ℝ ↦ u • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  exact hd.deriv

theorem deriv_linePath_coord (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (μ : Fin d) :
    deriv (linePath v).1 t μ = v μ := by
  rw [deriv_linePath]

/-- Signature components of a straight-line path $\gamma_v(t) = t v$:
$S^w_{s,t}(\gamma_v) = \frac{(t - s)^{|w|}}{|w|!} \prod_{k} v^{w_k}$. -/
theorem pathSig_linePath (v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) (w : List (Fin d)) :
    pathSig (linePath v).1 s t w =
      ((t - s) ^ w.length / (w.length.factorial : ℝ)) * (w.map fun μ ↦ v μ).prod := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w μ ih =>
    rw [pathSig_append_singleton]
    simp_rw [ih, deriv_linePath_coord]
    have hfac : ∀ u : ℝ,
        ((u - s) ^ w.length / (w.length.factorial : ℝ)) * (w.map fun ν ↦ v ν).prod * v μ =
        ((w.map fun ν ↦ v ν).prod * v μ) * ((u - s) ^ w.length / (w.length.factorial : ℝ)) :=
      fun _ ↦ by ring
    simp_rw [hfac, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ w.length) s, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero w.length), sub_zero]
    rw [List.length_append, List.length_singleton, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, Nat.factorial_succ]
    push_cast; rw [div_div]; ring

private lemma sum_sq_coord_eq_norm_sq (v : EuclideanSpace ℝ (Fin d)) :
    ∑ μ : Fin d, (v μ : ℂ) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hr : ∑ μ : Fin d, v μ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp [← hr]

/-- **Alternating Catalan series for straight-line planar Wilson lines (`\label{cor:bessel}`)**:
$\mathcal{W}(\gamma_v; 0, \tau) = \sum_{n=0}^\infty (-1)^n C_n
\frac{(\tau \|v\|)^{2n}}{(2n)!}$. -/
theorem hasSum_planarWilsonLine_linePath (v : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (catalan n : ℂ) *
        (((τ * ‖v‖) ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ))
      (planarWilsonLine d (linePath v) 0 τ) := by
  have hbase := hasSum_evSeries_nc2Series_even (linePath v) 0 τ
  rw [← planarMGF_eq_nc2Series, ← planarWilsonLine_def] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hterm : ∀ f : Fin (2 * n) → Fin d,
      nc2Coeff d (List.ofFn f) * (pathSig (linePath v).1 0 τ (List.ofFn f) : ℂ) =
      (wordCoeff (planarMGF d) (List.ofFn f) * ∏ k : Fin (2 * n), (v (f k) : ℂ)) *
        ((τ ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ) := fun f ↦ by
    rw [pathSig_linePath, sub_zero, List.length_ofFn, List.map_ofFn, List.prod_ofFn,
      planarMGF_wordCoeff, planarMoment_eq_nc2Coeff]
    push_cast
    have hprod : (∏ i : Fin (2 * n), (((fun μ : Fin d ↦ v μ) ∘ f) i : ℂ)) =
        ∏ k : Fin (2 * n), (v (f k) : ℂ) := Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hprod]; ring
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f, ← Finset.sum_mul,
    sum_planarMGF_mul_prod_even d n (fun μ ↦ (v μ : ℂ)), sum_sq_coord_eq_norm_sq]
  push_cast
  rw [mul_pow, pow_mul, mul_div_assoc]
  ring

private lemma catalan_mul_factorial_mul_factorial_succ (n : ℕ) :
    catalan n * (n.factorial * (n + 1).factorial) = (2 * n).factorial := by
  have h1 : (n + 1) * catalan n = (2 * n).choose n := by
    rw [← Nat.centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]
  have h2 : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega] using this
  rw [Nat.factorial_succ]
  calc catalan n * (n.factorial * ((n + 1) * n.factorial))
      = ((n + 1) * catalan n) * n.factorial * n.factorial := by ring
    _ = (2 * n).choose n * n.factorial * n.factorial := by rw [h1]
    _ = (2 * n).factorial := h2

private lemma hasSum_catalan_div_two_mul_factorial_eq_regularizedHGFun (w : ℂ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (catalan n : ℂ) *
        (w ^ (2 * n) / ((2 * n).factorial : ℂ)))
      (Complex.regularizedHGFun 0 {2} (-w ^ 2)) := by
  have hs := Complex.summable_pow_mul_regularizedHGFunCoeff_zero (b := {(2 : ℂ)}) (-w ^ 2)
  have hsum_eq : Complex.regularizedHGFun 0 {2} (-w ^ 2) =
      ∑' n : ℕ, (-w ^ 2) ^ n * Complex.regularizedHGFunCoeff 0 {2} n := by
    rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      ← FormalMultilinearSeries.ofScalarsSum]
    exact tsum_congr fun n ↦ by simp
  rw [hsum_eq]
  refine hs.hasSum.congr_fun fun n ↦ ?_
  have hgam : Complex.Gamma ((2 : ℂ) + (n : ℂ)) = ((n + 1).factorial : ℂ) := by
    rw [show (2 : ℂ) + (n : ℂ) = (((n + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hcoeff : Complex.regularizedHGFunCoeff 0 {2} n =
      1 / ((n.factorial : ℂ) * ((n + 1).factorial : ℂ)) := by
    rw [Complex.regularizedHGFunCoeff]
    simp [hgam]
  have hcat_c : (catalan n : ℂ) * ((n.factorial : ℂ) * ((n + 1).factorial : ℂ)) =
      ((2 * n).factorial : ℂ) := by
    exact_mod_cast catalan_mul_factorial_mul_factorial_succ n
  have hfac1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac2 : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hfac2n : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hneg : (-w ^ 2) ^ n = (-1 : ℂ) ^ n * w ^ (2 * n) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [hcoeff, hneg]
  field_simp [hfac1, hfac2, hfac2n]
  rw [← hcat_c]
  ring

/-- **Bessel closed form for straight-line paths (`\label{cor:bessel}`, `\label{eq:bessel}`)**:
when $\tau \|v\| \ne 0$,
$\mathcal{W}(\gamma_v; 0, \tau) = J_1(2 \tau \|v\|) / (\tau \|v\|)$. -/
theorem planarWilsonLine_linePath_eq_besselJ {v : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (h : τ * ‖v‖ ≠ 0) :
    planarWilsonLine d (linePath v) 0 τ =
      Complex.besselJ 1 (2 * (τ * ‖v‖ : ℂ)) / (τ * ‖v‖ : ℂ) := by
  set w : ℂ := ((τ * ‖v‖ : ℝ) : ℂ)
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hbes : Complex.besselJ 1 (2 * w) / w = Complex.regularizedHGFun 0 {2} (-w ^ 2) := by
    rw [Complex.besselJ_def]
    dsimp only
    rw [show (2 * w) / 2 = w by ring, Complex.cpow_one, show (1 : ℂ) + 1 = 2 by norm_num]
    exact mul_div_cancel_left₀ _ hw
  rw [show (τ * ‖v‖ : ℂ) = w by simp [w], hbes]
  have h1 := hasSum_planarWilsonLine_linePath v τ
  have h2 := hasSum_catalan_div_two_mul_factorial_eq_regularizedHGFun w
  exact h1.unique (h2.congr_fun fun n ↦ by simp [w])

/-- Degenerate straight-line case: when $\tau \|v\| = 0$, $\mathcal{W}(\gamma_v; 0, \tau) = 1$. -/
theorem planarWilsonLine_linePath_eq_one_of_zero {v : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (h : τ * ‖v‖ = 0) :
    planarWilsonLine d (linePath v) 0 τ = 1 := by
  have h1 := hasSum_planarWilsonLine_linePath v τ
  have hc : (τ : ℂ) * (‖v‖ : ℂ) = 0 := by exact_mod_cast h
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (catalan n : ℂ) *
      (((τ * ‖v‖) ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ)) 1 := by
    have h0 : (-1 : ℂ) ^ 0 * (catalan 0 : ℂ) *
        ((((τ : ℂ) * (‖v‖ : ℂ)) ^ (2 * 0) / ((2 * 0).factorial : ℂ))) = 1 := by simp
    have hterm : (fun n : ℕ ↦ (-1 : ℂ) ^ n * (catalan n : ℂ) *
        (((τ * ‖v‖) ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ)) =
        fun n : ℕ ↦ (-1 : ℂ) ^ n * (catalan n : ℂ) *
          (((τ : ℂ) * (‖v‖ : ℂ)) ^ (2 * n) / ((2 * n).factorial : ℂ)) := by
      ext n; push_cast; rfl
    rw [hterm, ← h0]
    refine hasSum_single 0 fun n hn ↦ ?_
    simp [hc, Nat.mul_ne_zero two_ne_zero hn]
  exact h1.unique h2

end StraightLineAndBessel

/-! ### Ordered vs. Symmetrised Moments in $d = 2$ and Path-Space Uniqueness -/

section DegreeFourAndUniqueness

/-- **Explicit degree-$4$ planar moments in $d = 2$ (`\label{ex:d2}`)**:
$M_{0011} = 1$, $M_{0110} = 1$, and $M_{0101} = 0$. -/
theorem planarMoment_two_values :
    planarMoment 2 [0, 0, 1, 1] = 1 ∧
    planarMoment 2 [0, 1, 1, 0] = 1 ∧
    planarMoment 2 [0, 1, 0, 1] = 0 := by
  have h2 : ∀ a b : Fin 2, planarMoment 2 [a, b] = if a = b then -1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · simpa [hab] using planarMoment_sd 2 [a] b
    · simpa [hab] using planarMoment_sd 2 [a] b
  have h1 : ∀ a : Fin 2, planarMoment 2 [a] = 0 := fun a ↦
    planarMoment_odd (by simp : Odd ([a] : List (Fin 2)).length)
  have h0011 : planarMoment 2 [0, 0, 1, 1] = 1 := by
    have h := planarMoment_sd 2 [0, 0, 1] 1
    simpa [Fin.sum_univ_three, h2, h1, planarMoment_nil] using h
  have h0110 : planarMoment 2 [0, 1, 1, 0] = 1 := by
    have h := planarMoment_sd 2 [0, 1, 1] 0
    simpa [Fin.sum_univ_three, h2, h1, planarMoment_nil] using h
  have h0101 : planarMoment 2 [0, 1, 0, 1] = 0 := by
    have h := planarMoment_sd 2 [0, 1, 0] 1
    simpa [Fin.sum_univ_three, h2, h1, planarMoment_nil] using h
  exact ⟨h0011, h0110, h0101⟩

variable {d : ℕ}

/-- Adjacent degree-$4$ noncrossing pairing integral
$\int_{\Delta_4[s,t]} \langle\dot\gamma(t_0), \dot\gamma(t_1)\rangle
\langle\dot\gamma(t_2), \dot\gamma(t_3)\rangle$. -/
noncomputable def deg4PairingAdjacent (γ : SmoothPath d) (s t : ℝ) : ℝ :=
  ∫ u in simplexSet 4 s t,
    inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 1)) *
      inner ℝ (deriv γ.1 (u 2)) (deriv γ.1 (u 3))

theorem deg4PairingAdjacent_def (γ : SmoothPath d) (s t : ℝ) :
    deg4PairingAdjacent γ s t =
      ∫ u in simplexSet 4 s t,
        inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 1)) *
          inner ℝ (deriv γ.1 (u 2)) (deriv γ.1 (u 3)) := by
  unfold deg4PairingAdjacent; rfl

/-- Nested degree-$4$ noncrossing pairing integral
$\int_{\Delta_4[s,t]} \langle\dot\gamma(t_0), \dot\gamma(t_3)\rangle
\langle\dot\gamma(t_1), \dot\gamma(t_2)\rangle$. -/
noncomputable def deg4PairingNested (γ : SmoothPath d) (s t : ℝ) : ℝ :=
  ∫ u in simplexSet 4 s t,
    inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 3)) *
      inner ℝ (deriv γ.1 (u 1)) (deriv γ.1 (u 2))

theorem deg4PairingNested_def (γ : SmoothPath d) (s t : ℝ) :
    deg4PairingNested γ s t =
      ∫ u in simplexSet 4 s t,
        inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 3)) *
          inner ℝ (deriv γ.1 (u 1)) (deriv γ.1 (u 2)) := by
  unfold deg4PairingNested; rfl

private lemma integrableOn_simplex4_of_continuous {f : (Fin 4 → ℝ) → ℝ} (hf : Continuous f)
    (s t : ℝ) : IntegrableOn f (simplexSet 4 s t) := by
  refine (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ : Fin 4 ↦ isCompact_Icc (a := s) (b := t))).mono_set ?_
  intro u hu k _
  exact ⟨(hu.1 k).1.le, (hu.1 k).2.le⟩

private lemma hasExpGrowth_finset_sum {ι : Type*} (S : Finset ι) (F : ι → NCSeries d)
    (hF : ∀ i ∈ S, HasExpGrowth (F i)) : HasExpGrowth (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasExpGrowth_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact hasExpGrowth_add (hF a (Finset.mem_insert_self a S))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma evSeries_finset_sum {ι : Type*} (S : Finset ι) (F : ι → NCSeries d)
    (hF : ∀ i ∈ S, HasExpGrowth (F i)) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    evSeries (∑ i ∈ S, F i) γ s t = ∑ i ∈ S, evSeries (F i) γ s t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evSeries_add (hF a (Finset.mem_insert_self a S))
        (hasExpGrowth_finset_sum S F fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hγ,
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

/-- **Degree-$4$ planar Wilson line formula (`\label{ex:d2}`)**:
for any $d \ge 0$, smooth path $\gamma$, and $s \le t$,
$\mathrm{ev}_\gamma(W_{(4)})_{s,t} =
\int_{\Delta_4[s,t]} \bigl[\langle\dot\gamma(t_0), \dot\gamma(t_1)\rangle
\langle\dot\gamma(t_2), \dot\gamma(t_3)\rangle +
\langle\dot\gamma(t_0), \dot\gamma(t_3)\rangle
\langle\dot\gamma(t_1), \dot\gamma(t_2)\rangle\bigr]$. -/
theorem evSeries_homogPart_four_planarMGF (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    evSeries (homogPart 4 (planarMGF d)) γ.1 s t =
      ((∫ u in simplexSet 4 s t,
        inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 1)) *
          inner ℝ (deriv γ.1 (u 2)) (deriv γ.1 (u 3)) +
        inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 3)) *
          inner ℝ (deriv γ.1 (u 1)) (deriv γ.1 (u 2)) : ℝ) : ℂ) := by
  have h4 := homogPart_four_ncSpectral (planarMGF_solves_ncSpectral d)
  have hword : ∀ μ ν : Fin d,
      ncVar μ * (ncVar ν ^ 2) * ncVar μ + (ncVar ν ^ 2) * (ncVar μ ^ 2) =
        ncWord [μ, ν, ν, μ] + ncWord [ν, ν, μ, μ] := fun μ ν ↦ by
    simp only [sq, ncVar_eq_ncWord, ncWord_mul]; rfl
  simp_rw [hword] at h4
  rw [h4, evSeries_finset_sum Finset.univ _
    (fun μ _ ↦ hasExpGrowth_finset_sum Finset.univ _ fun ν _ ↦
      hasExpGrowth_add (hasExpGrowth_ncWord _) (hasExpGrowth_ncWord _)) γ.contDiff_one]
  have hinner_ev : ∀ μ : Fin d,
      evSeries (∑ ν : Fin d, (ncWord [μ, ν, ν, μ] + ncWord [ν, ν, μ, μ])) γ.1 s t =
        ∑ ν : Fin d, ((pathSig γ.1 s t [μ, ν, ν, μ] + pathSig γ.1 s t [ν, ν, μ, μ] : ℝ) : ℂ) :=
    fun μ ↦ by
      rw [evSeries_finset_sum Finset.univ _
        (fun ν _ ↦ hasExpGrowth_add (hasExpGrowth_ncWord _) (hasExpGrowth_ncWord _)) γ.contDiff_one]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [evSeries_add (hasExpGrowth_ncWord _) (hasExpGrowth_ncWord _) γ.contDiff_one,
        evSeries_ncWord, evSeries_ncWord, Complex.ofReal_add]
  simp_rw [hinner_ev, ← Complex.ofReal_sum]
  congr 1
  have hps : ∀ (a b c e : Fin d),
      pathSig γ.1 s t [a, b, c, e] =
        ∫ u in simplexSet 4 s t,
          deriv γ.1 (u 0) a * deriv γ.1 (u 1) b * deriv γ.1 (u 2) c * deriv γ.1 (u 3) e :=
    fun a b c e ↦ by
      rw [pathSig_eq_simplexIntegral γ.contDiff_one hst [a, b, c, e]]
      refine setIntegral_congr_fun (measurableSet_simplexSet 4 s t) fun u _ ↦ ?_
      simp [Fin.prod_univ_four, mul_assoc]
  have hint_prod : ∀ (a b c e : Fin d),
      IntegrableOn (fun u : Fin 4 → ℝ ↦
        deriv γ.1 (u 0) a * deriv γ.1 (u 1) b * deriv γ.1 (u 2) c * deriv γ.1 (u 3) e)
        (simplexSet 4 s t) := fun a b c e ↦
    integrableOn_simplex4_of_continuous
      (((((continuous_coord_deriv γ.contDiff_one a).comp (continuous_apply 0)).mul
        ((continuous_coord_deriv γ.contDiff_one b).comp (continuous_apply 1))).mul
        ((continuous_coord_deriv γ.contDiff_one c).comp (continuous_apply 2))).mul
        ((continuous_coord_deriv γ.contDiff_one e).comp (continuous_apply 3))) s t
  simp_rw [hps]
  have hsum_int1 : ∀ μ : Fin d,
      (∑ ν : Fin d,
        ((∫ u in simplexSet 4 s t,
            deriv γ.1 (u 0) μ * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) ν * deriv γ.1 (u 3) μ) +
         (∫ u in simplexSet 4 s t,
            deriv γ.1 (u 0) ν * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) μ * deriv γ.1 (u 3) μ))) =
      ∫ u in simplexSet 4 s t, ∑ ν : Fin d,
        (deriv γ.1 (u 0) μ * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) ν * deriv γ.1 (u 3) μ +
         deriv γ.1 (u 0) ν * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) μ * deriv γ.1 (u 3) μ) :=
    fun μ ↦ by
      simp_rw [← integral_add (hint_prod μ _ _ μ) (hint_prod _ _ μ μ)]
      exact (MeasureTheory.integral_finsetSum Finset.univ
        fun ν _ ↦ (hint_prod μ ν ν μ).add (hint_prod ν ν μ μ)).symm
  simp_rw [hsum_int1]
  have hsum_int2 :
      (∑ μ : Fin d, ∫ u in simplexSet 4 s t, ∑ ν : Fin d,
        (deriv γ.1 (u 0) μ * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) ν * deriv γ.1 (u 3) μ +
         deriv γ.1 (u 0) ν * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) μ * deriv γ.1 (u 3) μ)) =
      ∫ u in simplexSet 4 s t, ∑ μ : Fin d, ∑ ν : Fin d,
        (deriv γ.1 (u 0) μ * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) ν * deriv γ.1 (u 3) μ +
         deriv γ.1 (u 0) ν * deriv γ.1 (u 1) ν * deriv γ.1 (u 2) μ * deriv γ.1 (u 3) μ) :=
    (MeasureTheory.integral_finsetSum Finset.univ fun μ _ ↦
      integrable_finsetSum Finset.univ fun ν _ ↦ (hint_prod μ ν ν μ).add (hint_prod ν ν μ μ)).symm
  rw [hsum_int2]
  refine setIntegral_congr_fun (measurableSet_simplexSet 4 s t) fun u _ ↦ ?_
  have hinner_eq : ∀ x y : EuclideanSpace ℝ (Fin d),
      inner ℝ x y = ∑ μ : Fin d, x μ * y μ := fun x y ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
  rw [hinner_eq, hinner_eq, hinner_eq, hinner_eq, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  · refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Decomposition of the degree-$4$ planar Wilson line into the adjacent and nested pairing
integrals. -/
theorem evSeries_homogPart_four_planarMGF_eq_add (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    evSeries (homogPart 4 (planarMGF d)) γ.1 s t =
      ((deg4PairingAdjacent γ s t + deg4PairingNested γ s t : ℝ) : ℂ) := by
  rw [evSeries_homogPart_four_planarMGF γ hst, deg4PairingAdjacent_def, deg4PairingNested_def]
  have hcont_inn : ∀ i j : Fin 4, Continuous (fun u : Fin 4 → ℝ ↦
      inner ℝ (deriv γ.1 (u i)) (deriv γ.1 (u j))) := fun i j ↦
    ((γ.contDiff_one.continuous_deriv le_rfl).comp (continuous_apply i)).inner
      ((γ.contDiff_one.continuous_deriv le_rfl).comp (continuous_apply j))
  have hint1 : IntegrableOn (fun u : Fin 4 → ℝ ↦
      inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 1)) *
        inner ℝ (deriv γ.1 (u 2)) (deriv γ.1 (u 3))) (simplexSet 4 s t) :=
    integrableOn_simplex4_of_continuous ((hcont_inn 0 1).mul (hcont_inn 2 3)) s t
  have hint2 : IntegrableOn (fun u : Fin 4 → ℝ ↦
      inner ℝ (deriv γ.1 (u 0)) (deriv γ.1 (u 3)) *
        inner ℝ (deriv γ.1 (u 1)) (deriv γ.1 (u 2))) (simplexSet 4 s t) :=
    integrableOn_simplex4_of_continuous ((hcont_inn 0 3).mul (hcont_inn 1 2)) s t
  rw [integral_add hint1 hint2]

/-- On any straight-line path $\gamma_v(t) = t v$, the two degree-$4$ noncrossing pairing
integrals coincide (`\label{ex:d2}`). -/
theorem deg4_pairings_eq_on_linePath (v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    deg4PairingAdjacent (linePath v) s t = deg4PairingNested (linePath v) s t := by
  rw [deg4PairingAdjacent_def, deg4PairingNested_def]
  simp only [deriv_linePath]

/-- Smooth curved planar path $\gamma(t) = (t, t^2)$ in $\mathbb{R}^2$ used to separate the
adjacent and nested degree-$4$ noncrossing pairings (`\label{ex:d2}`). -/
noncomputable def parabolaPath2D : SmoothPath 2 :=
  ⟨fun t : ℝ ↦
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (t ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
    (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)⟩

theorem deriv_parabolaPath2D (t : ℝ) :
    deriv parabolaPath2D.1 t =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((2 * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact hp.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact (h1.add h2).deriv

private lemma inner_deriv_parabolaPath2D (a b : ℝ) :
    inner ℝ (deriv parabolaPath2D.1 a) (deriv parabolaPath2D.1 b) = 1 + 4 * a * b := by
  rw [deriv_parabolaPath2D, deriv_parabolaPath2D, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single]
  ring

/-- Strict separation of the two degree-$4$ noncrossing pairing integrals on the smooth parabola
$\gamma(t) = (t, t^2)$ over $[0, 1]$ (`\label{ex:d2}`):
$\int_{\Delta_4[0,1]} \langle\dot\gamma(t_0),\dot\gamma(t_3)\rangle
\langle\dot\gamma(t_1),\dot\gamma(t_2)\rangle <
\int_{\Delta_4[0,1]} \langle\dot\gamma(t_0),\dot\gamma(t_1)\rangle
\langle\dot\gamma(t_2),\dot\gamma(t_3)\rangle$. -/
theorem deg4_pairings_lt_on_parabolaPath2D :
    deg4PairingNested parabolaPath2D 0 1 < deg4PairingAdjacent parabolaPath2D 0 1 := by
  rw [← sub_pos, deg4PairingAdjacent_def, deg4PairingNested_def]
  have hcont_inn : ∀ i j : Fin 4, Continuous (fun u : Fin 4 → ℝ ↦
      inner ℝ (deriv parabolaPath2D.1 (u i)) (deriv parabolaPath2D.1 (u j))) := fun i j ↦
    ((parabolaPath2D.contDiff_one.continuous_deriv le_rfl).comp (continuous_apply i)).inner
      ((parabolaPath2D.contDiff_one.continuous_deriv le_rfl).comp (continuous_apply j))
  have hint1 : IntegrableOn (fun u : Fin 4 → ℝ ↦
      inner ℝ (deriv parabolaPath2D.1 (u 0)) (deriv parabolaPath2D.1 (u 1)) *
        inner ℝ (deriv parabolaPath2D.1 (u 2)) (deriv parabolaPath2D.1 (u 3)))
      (simplexSet 4 0 1) :=
    integrableOn_simplex4_of_continuous ((hcont_inn 0 1).mul (hcont_inn 2 3)) 0 1
  have hint2 : IntegrableOn (fun u : Fin 4 → ℝ ↦
      inner ℝ (deriv parabolaPath2D.1 (u 0)) (deriv parabolaPath2D.1 (u 3)) *
        inner ℝ (deriv parabolaPath2D.1 (u 1)) (deriv parabolaPath2D.1 (u 2)))
      (simplexSet 4 0 1) :=
    integrableOn_simplex4_of_continuous ((hcont_inn 0 3).mul (hcont_inn 1 2)) 0 1
  rw [← integral_sub hint1 hint2]
  have hdiff_eq : ∀ u : Fin 4 → ℝ,
      inner ℝ (deriv parabolaPath2D.1 (u 0)) (deriv parabolaPath2D.1 (u 1)) *
        inner ℝ (deriv parabolaPath2D.1 (u 2)) (deriv parabolaPath2D.1 (u 3)) -
      inner ℝ (deriv parabolaPath2D.1 (u 0)) (deriv parabolaPath2D.1 (u 3)) *
        inner ℝ (deriv parabolaPath2D.1 (u 1)) (deriv parabolaPath2D.1 (u 2)) =
      4 * (u 3 - u 1) * (u 2 - u 0) := fun u ↦ by
    simp only [inner_deriv_parabolaPath2D]; ring
  simp_rw [hdiff_eq]
  have hcont_diff : Continuous (fun u : Fin 4 → ℝ ↦ 4 * (u 3 - u 1) * (u 2 - u 0)) :=
    (continuous_const.mul ((continuous_apply 3).sub (continuous_apply 1))).mul
      ((continuous_apply 2).sub (continuous_apply 0))
  have hint_diff : IntegrableOn (fun u : Fin 4 → ℝ ↦ 4 * (u 3 - u 1) * (u 2 - u 0))
      (simplexSet 4 0 1) := integrableOn_simplex4_of_continuous hcont_diff 0 1
  have hpos_on : ∀ u ∈ simplexSet 4 0 1, 0 < 4 * (u 3 - u 1) * (u 2 - u 0) := fun u hu ↦ by
    have h13 : u 1 < u 3 := hu.2 (by decide : (1 : Fin 4) < 3)
    have h02 : u 0 < u 2 := hu.2 (by decide : (0 : Fin 4) < 2)
    have h1 : 0 < u 3 - u 1 := sub_pos.mpr h13
    have h2 : 0 < u 2 - u 0 := sub_pos.mpr h02
    positivity
  have hopen : IsOpen (simplexSet 4 0 1) := by
    have hset : simplexSet 4 0 1 =
        (⋂ k : Fin 4, {u : Fin 4 → ℝ | 0 < u k ∧ u k < 1}) ∩
        (⋂ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, {u : Fin 4 → ℝ | u p.1.1 < u p.1.2}) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Prod.forall, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hb, hm⟩; exact ⟨hb, fun i j hij ↦ hm hij⟩
      · rintro ⟨hb, hm⟩; exact ⟨hb, fun i j hij ↦ hm i j hij⟩
    rw [hset]
    refine (isOpen_iInter_of_finite fun k ↦
      (isOpen_lt continuous_const (continuous_apply k)).inter
        (isOpen_lt (continuous_apply k) continuous_const)).inter
      (isOpen_iInter_of_finite fun p ↦
        isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))
  have hne : (simplexSet 4 0 1).Nonempty := by
    refine ⟨fun k : Fin 4 ↦ ((k.1 : ℝ) + 1) / 5, fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · have hk : (k.1 : ℝ) ≤ 3 := by exact_mod_cast (show k.1 ≤ 3 by omega)
      constructor <;> linarith
    · have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
      linarith
  have hvol_pos : 0 < volume (simplexSet 4 0 1) := hopen.measure_pos volume hne
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_simplexSet 4 0 1) fun u hu ↦ (hpos_on u hu).le)
    hint_diff]
  have hsub : simplexSet 4 0 1 ⊆
      Function.support (fun u : Fin 4 → ℝ ↦ 4 * (u 3 - u 1) * (u 2 - u 0)) ∩ simplexSet 4 0 1 :=
    fun u hu ↦ ⟨(hpos_on u hu).ne', hu⟩
  exact hvol_pos.trans_le (measure_mono hsub)

/-- On the smooth parabola `parabolaPath2D` over $[0, 1]$, the two degree-$4$ noncrossing pairing
integrals are distinct (`\label{ex:d2}`). -/
theorem deg4_pairings_ne_on_parabolaPath2D :
    deg4PairingAdjacent parabolaPath2D 0 1 ≠ deg4PairingNested parabolaPath2D 0 1 :=
  deg4_pairings_lt_on_parabolaPath2D.ne'

/-- **Path-space uniqueness for the planar path development equation
(`\label{rem:pathspace-uniqueness}`)**: any jointly continuous solution $F$ of
$F(s, t) = 1 - \int_s^t \int_s^r F(s, u)\,F(u, r)\,
\langle\dot\gamma(u), \dot\gamma(r)\rangle\,\mathrm{d}u\,\mathrm{d}r$
for $a \le s \le t \le b$ agrees with `planarWilsonLine d γ` on $a \le s \le t \le b$. -/
theorem planarWilsonLine_unique_of_solves (γ : SmoothPath d) {a b : ℝ} {F : ℝ → ℝ → ℂ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      F s t = 1 - ∫ r in s..t, ∫ u in s..r,
        F s u * F u r * ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ))
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    F s t = planarWilsonLine d γ s t := by
  let K : ℝ → ℝ → ℂ := fun u r ↦ ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)
  have hK : Continuous (Function.uncurry K) :=
    Complex.continuous_ofReal.comp
      (((γ.contDiff_one.continuous_deriv le_rfl).comp continuous_fst).inner
        ((γ.contDiff_one.continuous_deriv le_rfl).comp continuous_snd))
  have hW_cont : Continuous (Function.uncurry (planarWilsonLine d γ)) :=
    continuous_planarWilsonLine d γ
  have hW : ∀ s' t', a ≤ s' → s' ≤ t' → t' ≤ b →
      planarWilsonLine d γ s' t' =
        1 - ∫ r in s'..t', ∫ u in s'..r,
          planarWilsonLine d γ s' u * planarWilsonLine d γ u r * K u r := by
    intro s' t' _ hs't' _
    simpa [pathConv_def, K] using planarWilsonLine_solves_planar_eq γ hs't'
  exact eq_of_quadratic_twoSimplex_volterra hK hF_cont hW_cont hF hW s t has hst htb

/-- **Non-injectivity of fixed-path evaluation for $d \ge 2$
(`\label{rem:pathspace-uniqueness}`)**: on the coordinate axis straight-line path along $e_0$,
the nonzero exponential-growth series $\hat{x}_1$ evaluates to $0$ on every interval $[s, t]$. -/
theorem evSeries_not_injective_on_linePath_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ (γ : SmoothPath d) (Ω : NCSeriesExp d),
      Ω ≠ 0 ∧ ∀ s t : ℝ, evSeries Ω.1 γ.1 s t = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let μ₁ : Fin d := ⟨1, by omega⟩
  refine ⟨linePath e₀, ncVarExp μ₁, ?_, fun s t ↦ ?_⟩
  · intro h0
    have hcoeff := congrArg (fun X : NCSeriesExp d ↦ wordCoeff X.1 [μ₁]) h0
    simp [ncVarExp_coe] at hcoeff
  · rw [ncVarExp_coe, ncVar_eq_ncWord, evSeries_ncWord, pathSig_linePath]
    have he0 : e₀ μ₁ = 0 := by
      simp [e₀, μ₁, EuclideanSpace.single, Fin.ext_iff]
    simp [he0]

/-- **Non-injectivity of evaluation at any fixed `(γ, s, t)` (`\label{rem:pathspace-uniqueness}`)**:
for every $d \ge 1$, smooth path $\gamma$, and endpoints $s, t \in \mathbb{R}$, the map
$\Omega \mapsto \mathrm{ev}_\gamma(\Omega)_{s,t}$ on `NCSeriesExp d` is not injective. -/
theorem evSeries_not_injective_on_fixed_path {d : ℕ} (hd : 1 ≤ d) (γ : SmoothPath d)
    (s t : ℝ) :
    ¬ Function.Injective (fun Ω : NCSeriesExp d ↦ evSeries Ω.1 γ.1 s t) := by
  intro hinj
  let μ₀ : Fin d := ⟨0, by omega⟩
  let c : ℂ := (pathSig γ.1 s t [μ₀] : ℂ)
  let Ω₁ : NCSeriesExp d := ncVarExp μ₀
  let Ω₂ : NCSeriesExp d := c • (1 : NCSeriesExp d)
  have hev : evSeries Ω₁.1 γ.1 s t = evSeries Ω₂.1 γ.1 s t := by
    dsimp only [Ω₁, Ω₂]
    rw [ncVarExp_coe, ncVar_eq_ncWord, evSeries_ncWord, NCSeriesExp.coe_smul,
      NCSeriesExp.coe_one, evSeries_smul, evSeries_one, mul_one]
  have heq := hinj hev
  have hcoeff := congrArg (fun X : NCSeriesExp d ↦ wordCoeff X.1 [μ₀]) heq
  simp [Ω₁, Ω₂, ncVarExp_coe] at hcoeff

end DegreeFourAndUniqueness

end Papers.arxiv_2608_02861
