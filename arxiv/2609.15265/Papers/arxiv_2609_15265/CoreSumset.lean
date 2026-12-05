module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michalis Kokkinos, Oliver Roche-Newton,
"Growth beyond exponent $3/2$ for convexity and iterated sum sets", arXiv:2609.15265 (v1),
https://arxiv.org/abs/2609.15265v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2609_15265/README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexSumset.InverseDeriv
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.ConvexSumset.CurveIncidence
import PaperLib.Combinatorics.Additive.ConvexSumset.InverseSqueezing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Topology.Algebra.Order.UpperLower

/-!
# Pure-Sum Convexity Growth Beyond Exponent 3/2

This module formalizes the core pure-sum super-`3/2` growth theorem of Roche-Newton in the
generalized form stated as Theorem `\label{core}` in Michalis Kokkinos and Oliver Roche-Newton,
*Growth beyond exponent 3/2 for convexity and iterated sum sets* (`arXiv:2609.15265`, Section 2):

1. **Arbitrary-interval pure-sum bound (`roche_newton_pure_sum_bound`)**: for every `M : ℕ`, there
   exists `c > 0` such that for any interval `I : Set ℝ` (`I.OrdConnected`), any strictly convex
   or strictly concave function `f : ℝ → ℝ` on `I` whose positive-step shift-difference inverses
   `Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)` have `iteratedDerivWithin`-regular
   derivatives of orders `< 4` and at most `M` combined zeroes across orders `1` through `4` on
   the range `Real.shiftDiff f d '' I.shiftDomain d`, and any finite subset `A ⊆ I`,
   $$c \, |A|^{3/2 + 1/162} \le \max \{|16A|, |13 f(A)|\}.$$
   The proof handles arbitrary (not necessarily open) order-connected intervals `I` by passing to
   `interior I` after discarding at most the two extremal points of `A`, combining the inverse-shift
   sum-difference bound with Ruzsa's triangle inequality and the eight-fold
   Elekes–Nathanson–Ruzsa estimate, and absorbing the logarithmic factor into the positive exponent
   slack `711 / 8 - 59 * (122 / 81) = 7 / 648`. The proof relies solely on standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.
2. **Open-interval ambient-derivative specialization (`roche_newton_pure_sum_bound_of_isOpen`)**:
   packages `C^4` regularity on an open order-connected interval `U` and ambient `iteratedDeriv`
   zero-count bounds directly for the polynomial, quadratic-branch, and negative-power
   applications.
3. **Intended-domain joint-satisfiability checks (`roche_newton_pure_sum_bound_exp_witness`,
   `roche_newton_pure_sum_bound_Ici_witness`)**: instantiates `roche_newton_pure_sum_bound 0` on
   `f = Real.exp` over `I = Set.univ` and the non-open half-line `I = Set.Ici 0`.

## Main declarations

* `Papers.arxiv_2609_15265.roche_newton_pure_sum_bound`: Theorem `\label{core}` for arbitrary
  order-connected intervals `I : Set ℝ`.
* `Papers.arxiv_2609_15265.roche_newton_pure_sum_bound_of_isOpen`: specialization of
  `roche_newton_pure_sum_bound` to open order-connected intervals `U` with `ContDiffOn ℝ 4 f U` and
  ambient `iteratedDeriv` zero bounds.
* `Papers.arxiv_2609_15265.roche_newton_pure_sum_bound_exp_witness`: joint satisfiability check on
  `Real.exp` over `ℝ`.
* `Papers.arxiv_2609_15265.roche_newton_pure_sum_bound_Ici_witness`: joint satisfiability check on
  `Real.exp` over the non-open half-line `Set.Ici 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`), Section 2:

* Theorem `\label{core}` (lines 135–149): `roche_newton_pure_sum_bound`,
  `roche_newton_pure_sum_bound_of_isOpen`. The stray unused `let m \in \N` in line 136 is omitted.

## Formalization Notes

None.
-/

public section

open Filter
open scoped BigOperators ContDiff Finset Pointwise Topology

namespace Papers.arxiv_2609_15265

/-! ### 1. Interior Reduction and Sumset Arithmetic Helpers -/

private lemma card_nsmul_le_of_le_core {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (B : Finset ℝ) :
    #(k • B) ≤ #(l • B) :=
  Finset.card_nsmul_mono (Nat.one_le_iff_ne_zero.mp hk) hkl

private lemma exists_interior_subset_card_ge {I : Set ℝ} (hI : I.OrdConnected) {A : Finset ℝ}
    (hAI : (↑A : Set ℝ) ⊆ I) (hA : 6 ≤ #A) :
    ∃ A' : Finset ℝ, A' ⊆ A ∧ (↑A' : Set ℝ) ⊆ interior I ∧ A'.Nonempty ∧ #A ≤ 2 * #A' := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  set a_min : ℝ := A.min' hAne
  set a_max : ℝ := A.max' hAne
  have ha_min : a_min ∈ A := A.min'_mem hAne
  have ha_max : a_max ∈ A := A.max'_mem hAne
  have hne_mm : a_max ≠ a_min := by
    intro heq
    have hsub : A ⊆ {a_min} := fun x hx ↦
      Finset.mem_singleton.mpr (le_antisymm (heq ▸ A.le_max' x hx) (A.min'_le x hx))
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega
  set A' : Finset ℝ := (A.erase a_min).erase a_max
  have hA'_sub : A' ⊆ A := ((A.erase a_min).erase_subset a_max).trans (A.erase_subset a_min)
  have hA'_card : #A' = #A - 2 := by
    have hmem : a_max ∈ A.erase a_min := Finset.mem_erase.mpr ⟨hne_mm, ha_max⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem ha_min]
    omega
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  have hA'_int : (↑A' : Set ℝ) ⊆ interior I := by
    intro x hx
    simp only [Finset.mem_coe, A', Finset.mem_erase] at hx
    have hlo : a_min < x := lt_of_le_of_ne (A.min'_le x hx.2.2) hx.2.1.symm
    have hhi : x < a_max := lt_of_le_of_ne (A.le_max' x hx.2.2) hx.1
    have hIoo : Set.Ioo a_min a_max ⊆ I :=
      Set.Ioo_subset_Icc_self.trans (hI.out (hAI ha_min) (hAI ha_max))
    exact mem_interior.mpr ⟨Set.Ioo a_min a_max, hIoo, isOpen_Ioo, hlo, hhi⟩
  exact ⟨A', hA'_sub, hA'_int, hA'_ne, by omega⟩

private lemma ruzsa_eight_sub_seven_sq_le (A' : Finset ℝ) :
    (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) * (#((8 : ℕ) • A') : ℝ) ≤
      (#((16 : ℕ) • A') : ℝ) ^ 2 := by
  have htri := Finset.ruzsa_triangle_inequality_sub_add_add
    ((8 : ℕ) • A') ((8 : ℕ) • A') ((7 : ℕ) • A')
  have h88 : (8 : ℕ) • A' + (8 : ℕ) • A' = (16 : ℕ) • A' := by
    rw [← add_nsmul]
  have h78 : (7 : ℕ) • A' + (8 : ℕ) • A' = (15 : ℕ) • A' := by
    rw [← add_nsmul]
  have h15_16 : #((15 : ℕ) • A') ≤ #((16 : ℕ) • A') :=
    card_nsmul_le_of_le_core (by decide) (by decide) A'
  rw [h88, h78] at htri
  have hnat : #((8 : ℕ) • A' - (7 : ℕ) • A') * #((8 : ℕ) • A') ≤ #((16 : ℕ) • A') ^ 2 := by
    calc #((8 : ℕ) • A' - (7 : ℕ) • A') * #((8 : ℕ) • A')
      _ ≤ #((16 : ℕ) • A') * #((15 : ℕ) • A') := htri
      _ ≤ #((16 : ℕ) • A') * #((16 : ℕ) • A') := Nat.mul_le_mul_left _ h15_16
      _ = #((16 : ℕ) • A') ^ 2 := by ring
  exact_mod_cast hnat

private lemma ruzsa_five_sub_four_sq_le (B' : Finset ℝ) :
    (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) * (#((8 : ℕ) • B') : ℝ) ≤
      (#((13 : ℕ) • B') : ℝ) ^ 2 := by
  have htri := Finset.ruzsa_triangle_inequality_sub_add_add
    ((5 : ℕ) • B') ((8 : ℕ) • B') ((4 : ℕ) • B')
  have h58 : (5 : ℕ) • B' + (8 : ℕ) • B' = (13 : ℕ) • B' := by
    rw [← add_nsmul]
  have h48 : (4 : ℕ) • B' + (8 : ℕ) • B' = (12 : ℕ) • B' := by
    rw [← add_nsmul]
  have h12_13 : #((12 : ℕ) • B') ≤ #((13 : ℕ) • B') :=
    card_nsmul_le_of_le_core (by decide) (by decide) B'
  rw [h58, h48] at htri
  have hnat : #((5 : ℕ) • B' - (4 : ℕ) • B') * #((8 : ℕ) • B') ≤ #((13 : ℕ) • B') ^ 2 := by
    calc #((5 : ℕ) • B' - (4 : ℕ) • B') * #((8 : ℕ) • B')
      _ ≤ #((13 : ℕ) • B') * #((12 : ℕ) • B') := htri
      _ ≤ #((13 : ℕ) • B') * #((13 : ℕ) • B') := Nat.mul_le_mul_left _ h12_13
      _ = #((13 : ℕ) • B') ^ 2 := by ring
  exact_mod_cast hnat

private lemma log_two_mul_pow_le_const_mul_rpow (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℝ}, 1 ≤ n →
      (Real.log (2 * n)) ^ D ≤ K * n ^ ((7 : ℝ) / 648) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨1, one_pos, fun {n} hn ↦ ?_⟩
    simpa using Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 7 / 648)
  · set ε : ℝ := (7 : ℝ) / (648 * (D : ℝ))
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hε : 0 < ε := by positivity
    set K : ℝ := (2 ^ ε / ε) ^ D
    have hK : 0 < K := by positivity
    refine ⟨K, hK, fun {n} hn ↦ ?_⟩
    have hn_pos : 0 < n := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * n) ≤ (2 * n) ^ ε / ε :=
      Real.log_le_rpow_div (by positivity) hε
    have hrpow_mul : (2 * n) ^ ε / ε = (2 ^ ε / ε) * n ^ ε := by
      rw [Real.mul_rpow (by positivity) hn_pos.le, mul_div_right_comm]
    rw [hrpow_mul] at hlog_le
    have hpow := pow_le_pow_left₀ hlog_nn hlog_le D
    rw [mul_pow] at hpow
    have hnpow : (n ^ ε) ^ D = n ^ ((7 : ℝ) / 648) := by
      rw [← Real.rpow_natCast (n ^ ε) D, ← Real.rpow_mul hn_pos.le]
      congr 1
      dsimp [ε]
      field_simp [hD_pos.ne']
    rwa [hnpow] at hpow

private lemma eqOn_iteratedDeriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {g₁ g₂ : ℝ → ℝ}
    (heq : Set.EqOn g₁ g₂ U) (k : ℕ) : Set.EqOn (iteratedDeriv k g₁) (iteratedDeriv k g₂) U :=
  fun _ hy ↦ (Filter.EventuallyEq.iteratedDeriv
    (eventually_of_mem (hU.mem_nhds hy) fun _ hz ↦ heq hz) k).eq_of_nhds

private lemma transfer_invShift_to_interior {I : Set ℝ} (hI : I.OrdConnected) {M : ℕ}
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f)
    (hdiff : ∀ ⦃d : ℝ⦄, 0 < d → ∀ k < 4,
      DifferentiableOn ℝ
        (iteratedDerivWithin k
          (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
          (Real.shiftDiff f d '' I.shiftDomain d))
        (Real.shiftDiff f d '' I.shiftDomain d))
    (hzero : ∀ ⦃d : ℝ⦄, 0 < d →
      ∑ k ∈ Finset.Icc 1 4,
        {y ∈ Real.shiftDiff f d '' I.shiftDomain d |
          iteratedDerivWithin k
            (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
            (Real.shiftDiff f d '' I.shiftDomain d) y = 0}.encard ≤
        (M : ℕ∞)) :
    (∀ ⦃d : ℝ⦄, 0 < d → ∀ k < 4,
      DifferentiableOn ℝ
        (iteratedDeriv k (Function.invFunOn (Real.shiftDiff f d) ((interior I).shiftDomain d)))
        (Real.shiftDiff f d '' (interior I).shiftDomain d)) ∧
    (∀ ⦃d : ℝ⦄, 0 < d →
      ∑ k ∈ Finset.Icc 1 4,
        {y ∈ Real.shiftDiff f d '' (interior I).shiftDomain d |
          iteratedDeriv k
            (Function.invFunOn (Real.shiftDiff f d) ((interior I).shiftDomain d)) y = 0}.encard ≤
        (M : ℕ∞)) := by
  let J : Set ℝ := interior I
  have hJI : J ⊆ I := interior_subset
  have hJ_ord : J.OrdConnected := hI.interior
  have hfJ : StrictConvexOn ℝ J f ∨ StrictConcaveOn ℝ J f :=
    hf.imp (fun h ↦ h.subset hJI hJ_ord.convex) (fun h ↦ h.subset hJI hJ_ord.convex)
  have hfJ_cont : ContinuousOn f J :=
    hfJ.elim (fun h ↦ h.convexOn.continuousOn isOpen_interior)
      (fun h ↦ h.concaveOn.continuousOn isOpen_interior)
  have haux : ∀ {d : ℝ}, 0 < d →
      IsOpen (Real.shiftDiff f d '' J.shiftDomain d) ∧
      Real.shiftDiff f d '' J.shiftDomain d ⊆ Real.shiftDiff f d '' I.shiftDomain d ∧
      Set.EqOn (Function.invFunOn (Real.shiftDiff f d) (J.shiftDomain d))
        (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
        (Real.shiftDiff f d '' J.shiftDomain d) := by
    intro d hd
    have hU : IsOpen (Real.shiftDiff f d '' J.shiftDomain d) :=
      (IsOpen.image_and_ordConnected_of_mono_or_anti (isOpen_interior.shiftDomain d)
        (hJ_ord.shiftDomain d) (Real.continuousOn_shiftDiff hfJ_cont d)
        (hfJ.imp (fun h ↦ h.strictMonoOn_shiftDiff hd)
          (fun h ↦ h.strictAntiOn_shiftDiff hd))).1
    have hUR : Real.shiftDiff f d '' J.shiftDomain d ⊆ Real.shiftDiff f d '' I.shiftDomain d :=
      Set.image_mono (Set.shiftDomain_mono hJI d)
    have hinjI : Set.InjOn (Real.shiftDiff f d) (I.shiftDomain d) :=
      hf.elim (fun h ↦ h.injOn_shiftDiff hd) (fun h ↦ h.injOn_shiftDiff hd)
    refine ⟨hU, hUR, ?_⟩
    rintro _ ⟨x, hxJ, rfl⟩
    rw [(hinjI.mono (Set.shiftDomain_mono hJI d)).leftInvOn_invFunOn hxJ,
      hinjI.leftInvOn_invFunOn (Set.shiftDomain_mono hJI d hxJ)]
  refine ⟨fun d hd k hk ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨hU, hUR, heq⟩ := haux hd
    have hdiff_ambi := Real.differentiableOn_iteratedDeriv_of_isOpen_subset hUR hU (hdiff hd) k hk
    exact hdiff_ambi.congr (eqOn_iteratedDeriv_of_isOpen hU heq k)
  · obtain ⟨hU, hUR, heq⟩ := haux hd
    refine (Finset.sum_le_sum fun k _ ↦ Set.encard_le_encard fun y hy ↦ ?_).trans (hzero hd)
    refine ⟨hUR hy.1, ?_⟩
    rw [Real.iteratedDerivWithin_eq_iteratedDeriv_of_isOpen_subset hUR hU _ k hy.1,
      ← eqOn_iteratedDeriv_of_isOpen hU heq k hy.1]
    exact hy.2

/-! ### 2. Main Pure-Sum Theorem -/

/-- **Roche–Newton pure-sum super-`3/2` growth theorem**: for every `M : ℕ`, there exists a
constant `c > 0` depending only on `M` such that for every interval `I : Set ℝ` (`I.OrdConnected`),
every function `f : ℝ → ℝ` that is strictly convex or strictly concave on `I` and whose
positive-step forward shift-difference inverses
`Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d)` have `iteratedDerivWithin`-differentiable
derivatives of order `< 4` and at most `M` combined zeroes across orders `1` through `4` on
`Real.shiftDiff f d '' I.shiftDomain d`, and every finite subset `A ⊆ I`,
$$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |13 f(A)|\}.$$ -/
theorem roche_newton_pure_sum_bound (M : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {I : Set ℝ}, I.OrdConnected →
        ∀ {f : ℝ → ℝ}, (StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f) →
          (∀ ⦃d : ℝ⦄, 0 < d → ∀ k < 4,
            DifferentiableOn ℝ
              (iteratedDerivWithin k
                (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
                (Real.shiftDiff f d '' I.shiftDomain d))
              (Real.shiftDiff f d '' I.shiftDomain d)) →
          (∀ ⦃d : ℝ⦄, 0 < d →
            ∑ k ∈ Finset.Icc 1 4,
              {y ∈ Real.shiftDiff f d '' I.shiftDomain d |
                iteratedDerivWithin k
                  (Function.invFunOn (Real.shiftDiff f d) (I.shiftDomain d))
                  (Real.shiftDiff f d '' I.shiftDomain d) y = 0}.encard ≤
              (M : ℕ∞)) →
          ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ I →
            c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
              (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := by
  obtain ⟨C₄, D₄, hC₄, hRN⟩ :=
    Finset.exists_const_card_eight_sub_seven_pow_mul_five_sub_four_pow_ge M
  obtain ⟨c_ENR, hc_ENR, hENR⟩ := Finset.exists_const_card_eight_nsmul_mul_ge
  obtain ⟨K_log, hK_log, hlog_bound⟩ := log_two_mul_pow_le_const_mul_rpow D₄
  set c₁ : ℝ := c_ENR ^ 16 / (C₄ * K_log)
  have hc₁ : 0 < c₁ := by positivity
  set c_big : ℝ := c₁ ^ ((1 : ℝ) / 59) / (2 : ℝ) ^ ((122 : ℝ) / 81)
  have hc_big : 0 < c_big := by positivity
  set c : ℝ := min ((1 : ℝ) / 25) c_big
  have hc : 0 < c := lt_min (by norm_num) hc_big
  refine ⟨c, hc, fun {I} hI {f} hf hdiff hzero {A} hAI ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hexp_ne : (3 : ℝ) / 2 + (1 : ℝ) / 162 ≠ 0 := by norm_num
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero]
    exact le_max_of_le_left (Nat.cast_nonneg _)
  by_cases hA5 : #A ≤ 5
  · have hA16_pos : 1 ≤ #((16 : ℕ) • A) := Finset.card_pos.mpr hAne.nsmul
    have hmax1 : (1 : ℝ) ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast hA16_pos)
    have hA_le5 : (#A : ℝ) ≤ 5 := by exact_mod_cast hA5
    have hpow_le : (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤ 25 := by
      calc (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
        _ ≤ (5 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le5 (by norm_num)
        _ ≤ (5 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 25 := by norm_num
    calc c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
      _ ≤ ((1 : ℝ) / 25) * 25 :=
          mul_le_mul (min_le_left _ _) hpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by norm_num)
      _ = 1 := by norm_num
      _ ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := hmax1
  have hA6 : 6 ≤ #A := by omega
  obtain ⟨A', hA'A, hA'int, hA'ne, hA_le_2A'⟩ := exists_interior_subset_card_ge hI hAI hA6
  let J : Set ℝ := interior I
  have hJ_ord : J.OrdConnected := hI.interior
  have hfJ : StrictConvexOn ℝ J f ∨ StrictConcaveOn ℝ J f :=
    hf.imp (fun h ↦ h.subset interior_subset hJ_ord.convex)
      (fun h ↦ h.subset interior_subset hJ_ord.convex)
  obtain ⟨hdiffJ, hzeroJ⟩ := transfer_invShift_to_interior hI hf hdiff hzero
  have hRN' := hRN isOpen_interior hJ_ord hfJ hdiffJ hzeroJ hA'int hA'ne
  have hENR' := hENR hfJ hA'int
  let B' : Finset ℝ := A'.image f
  let M₀ : ℝ := max (#((16 : ℕ) • A') : ℝ) (#((13 : ℕ) • B') : ℝ)
  have hM₀_ge_16 : (#((16 : ℕ) • A') : ℝ) ≤ M₀ := le_max_left _ _
  have hM₀_ge_13 : (#((13 : ℕ) • B') : ℝ) ≤ M₀ := le_max_right _ _
  have h8B'_le_M₀ : (#((8 : ℕ) • B') : ℝ) ≤ M₀ :=
    (Nat.cast_le.mpr (card_nsmul_le_of_le_core (by decide) (by decide) B')).trans hM₀_ge_13
  have hM₀_nn : 0 ≤ M₀ := le_max_of_le_left (Nat.cast_nonneg _)
  have hRuzsaA : (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) * (#((8 : ℕ) • A') : ℝ) ≤ M₀ ^ 2 :=
    (ruzsa_eight_sub_seven_sq_le A').trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_ge_16 2)
  have hRuzsaB : (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) * (#((8 : ℕ) • B') : ℝ) ≤ M₀ ^ 2 :=
    (ruzsa_five_sub_four_sq_le B').trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_ge_13 2)
  have hprod_le_M :
      (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) ^ 16 * (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) ^ 11 *
          ((#((8 : ℕ) • A') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 16 ≤
        M₀ ^ 59 := by
    have hnnA : 0 ≤ (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) * (#((8 : ℕ) • A') : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hnnB : 0 ≤ (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) * (#((8 : ℕ) • B') : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h16 :
        ((#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) * (#((8 : ℕ) • A') : ℝ)) ^ 16 ≤ (M₀ ^ 2) ^ 16 :=
      pow_le_pow_left₀ hnnA hRuzsaA 16
    have h11 :
        ((#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 11 ≤ (M₀ ^ 2) ^ 11 :=
      pow_le_pow_left₀ hnnB hRuzsaB 11
    have h5 : (#((8 : ℕ) • B') : ℝ) ^ 5 ≤ M₀ ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h8B'_le_M₀ 5
    have h16_nn : 0 ≤ ((#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) * (#((8 : ℕ) • A') : ℝ)) ^ 16 :=
      pow_nonneg hnnA 16
    have h11_nn : 0 ≤ ((#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 11 :=
      pow_nonneg hnnB 11
    have hM2_nn : 0 ≤ (M₀ ^ 2) ^ 16 := pow_nonneg (sq_nonneg M₀) 16
    have h5_nn : 0 ≤ (#((8 : ℕ) • B') : ℝ) ^ 5 := pow_nonneg (Nat.cast_nonneg _) 5
    have hcomb := mul_le_mul (mul_le_mul h16 h11 h11_nn hM2_nn) h5 h5_nn
      (mul_nonneg hM2_nn (pow_nonneg (sq_nonneg M₀) 11))
    calc (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) ^ 16 * (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) ^ 11 *
          ((#((8 : ℕ) • A') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 16
      _ = (((#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) * (#((8 : ℕ) • A') : ℝ)) ^ 16 *
            ((#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 11) *
          (#((8 : ℕ) • B') : ℝ) ^ 5 := by ring
      _ ≤ ((M₀ ^ 2) ^ 16 * (M₀ ^ 2) ^ 11) * M₀ ^ 5 := hcomb
      _ = M₀ ^ 59 := by ring
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) := Nat.cast_pos.mpr hA'ne.card_pos
  have hA'_ge1 : (1 : ℝ) ≤ (#A' : ℝ) := by exact_mod_cast hA'ne.card_pos
  have hENR16 :
      c_ENR ^ 16 * (#A' : ℝ) ^ ((383 : ℝ) / 8) ≤
        ((#((8 : ℕ) • A') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 16 := by
    have hnr_nn : 0 ≤ c_ENR * (#A' : ℝ) ^ ((383 : ℝ) / 128) :=
      mul_nonneg hc_ENR.le (Real.rpow_nonneg hA'_pos.le _)
    have hp := pow_le_pow_left₀ hnr_nn hENR' 16
    rw [mul_pow, ← Real.rpow_natCast ((#A' : ℝ) ^ ((383 : ℝ) / 128)) 16,
      ← Real.rpow_mul hA'_pos.le] at hp
    have hexp : ((383 : ℝ) / 128) * ((16 : ℕ) : ℝ) = (383 : ℝ) / 8 := by norm_num
    rwa [hexp] at hp
  have hmain_59 :
      c_ENR ^ 16 * (#A' : ℝ) ^ ((711 : ℝ) / 8) ≤
        C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ * M₀ ^ 59 := by
    have hlog_nn : 0 ≤ Real.log (2 * (#A' : ℝ)) := Real.log_nonneg (by linarith)
    have hRN_pos : 0 ≤ C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ :=
      mul_nonneg hC₄.le (pow_nonneg hlog_nn D₄)
    have hENR_lhs_nn : 0 ≤ c_ENR ^ 16 * (#A' : ℝ) ^ ((383 : ℝ) / 8) :=
      mul_nonneg (pow_nonneg hc_ENR.le 16) (Real.rpow_nonneg hA'_pos.le _)
    have hRN_rhs_nn :
        0 ≤ C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ *
          (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) ^ 16 *
          (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) ^ 11 :=
      mul_nonneg (mul_nonneg hRN_pos (pow_nonneg (Nat.cast_nonneg _) 16))
        (pow_nonneg (Nat.cast_nonneg _) 11)
    have hmul1 := mul_le_mul hRN' hENR16 hENR_lhs_nn hRN_rhs_nn
    have hmul2 := mul_le_mul_of_nonneg_left hprod_le_M hRN_pos
    have hr : (#A' : ℝ) ^ 41 * (#A' : ℝ) ^ ((383 : ℝ) / 8) = (#A' : ℝ) ^ ((711 : ℝ) / 8) := by
      rw [← Real.rpow_natCast (#A' : ℝ) 41, ← Real.rpow_add hA'_pos]
      congr 1
      norm_num
    calc c_ENR ^ 16 * (#A' : ℝ) ^ ((711 : ℝ) / 8)
      _ = ((#A' : ℝ) ^ 41) * (c_ENR ^ 16 * (#A' : ℝ) ^ ((383 : ℝ) / 8)) := by
          rw [← hr]; ring
      _ ≤ (C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ *
            (#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) ^ 16 *
            (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) ^ 11) *
          ((#((8 : ℕ) • A') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 16 := hmul1
      _ = (C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄) *
          ((#((8 : ℕ) • A' - (7 : ℕ) • A') : ℝ) ^ 16 *
            (#((5 : ℕ) • B' - (4 : ℕ) • B') : ℝ) ^ 11 *
            ((#((8 : ℕ) • A') : ℝ) * (#((8 : ℕ) • B') : ℝ)) ^ 16) := by ring
      _ ≤ (C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄) * M₀ ^ 59 := hmul2
      _ = C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ * M₀ ^ 59 := by ring
  have hlog_A' : (Real.log (2 * (#A' : ℝ))) ^ D₄ ≤ K_log * (#A' : ℝ) ^ ((7 : ℝ) / 648) :=
    hlog_bound hA'_ge1
  have hA'_slack_pos : 0 < (#A' : ℝ) ^ ((7 : ℝ) / 648) := Real.rpow_pos_of_pos hA'_pos _
  have hsplit : (#A' : ℝ) ^ ((711 : ℝ) / 8) =
      (#A' : ℝ) ^ ((7 : ℝ) / 648) * (#A' : ℝ) ^ (((59 : ℕ) : ℝ) * ((122 : ℝ) / 81)) := by
    rw [← Real.rpow_add hA'_pos]
    congr 1
    norm_num
  have hbound_59 :
      c_ENR ^ 16 * ((#A' : ℝ) ^ ((122 : ℝ) / 81)) ^ 59 ≤ (C₄ * K_log) * M₀ ^ 59 := by
    have hM59_nn : 0 ≤ M₀ ^ 59 := pow_nonneg hM₀_nn 59
    have hstep1 :
        C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ * M₀ ^ 59 ≤
          ((C₄ * K_log) * M₀ ^ 59) * (#A' : ℝ) ^ ((7 : ℝ) / 648) := by
      calc C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ * M₀ ^ 59
        _ ≤ C₄ * (K_log * (#A' : ℝ) ^ ((7 : ℝ) / 648)) * M₀ ^ 59 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_A' hC₄.le) hM59_nn
        _ = ((C₄ * K_log) * M₀ ^ 59) * (#A' : ℝ) ^ ((7 : ℝ) / 648) := by ring
    have hstep2 :
        (c_ENR ^ 16 * (#A' : ℝ) ^ (((59 : ℕ) : ℝ) * ((122 : ℝ) / 81))) *
            (#A' : ℝ) ^ ((7 : ℝ) / 648) ≤
          ((C₄ * K_log) * M₀ ^ 59) * (#A' : ℝ) ^ ((7 : ℝ) / 648) := by
      calc (c_ENR ^ 16 * (#A' : ℝ) ^ (((59 : ℕ) : ℝ) * ((122 : ℝ) / 81))) *
              (#A' : ℝ) ^ ((7 : ℝ) / 648)
        _ = c_ENR ^ 16 * (#A' : ℝ) ^ ((711 : ℝ) / 8) := by
            rw [hsplit]; ring
        _ ≤ C₄ * (Real.log (2 * (#A' : ℝ))) ^ D₄ * M₀ ^ 59 := hmain_59
        _ ≤ ((C₄ * K_log) * M₀ ^ 59) * (#A' : ℝ) ^ ((7 : ℝ) / 648) := hstep1
    have hcancel := le_of_mul_le_mul_right hstep2 hA'_slack_pos
    have hrpow_59 : (#A' : ℝ) ^ (((59 : ℕ) : ℝ) * ((122 : ℝ) / 81)) =
        ((#A' : ℝ) ^ ((122 : ℝ) / 81)) ^ 59 := by
      rw [mul_comm, Real.rpow_mul hA'_pos.le, Real.rpow_natCast]
    rwa [← hrpow_59]
  have hc₁_59 : (c₁ ^ ((1 : ℝ) / 59)) ^ 59 = c₁ := by
    rw [← Real.rpow_natCast (c₁ ^ ((1 : ℝ) / 59)) 59, ← Real.rpow_mul hc₁.le]
    norm_num
  have hpow59 : (c₁ ^ ((1 : ℝ) / 59) * (#A' : ℝ) ^ ((122 : ℝ) / 81)) ^ 59 ≤ M₀ ^ 59 := by
    rw [mul_pow, hc₁_59]
    have hdiv : c_ENR ^ 16 * ((#A' : ℝ) ^ ((122 : ℝ) / 81)) ^ 59 / (C₄ * K_log) ≤ M₀ ^ 59 :=
      (div_le_iff₀ (mul_pos hC₄ hK_log)).mpr (by rw [mul_comm (M₀ ^ 59)]; exact hbound_59)
    calc c₁ * ((#A' : ℝ) ^ ((122 : ℝ) / 81)) ^ 59
      _ = (c_ENR ^ 16 * ((#A' : ℝ) ^ ((122 : ℝ) / 81)) ^ 59) / (C₄ * K_log) := by
          dsimp [c₁]; ring
      _ ≤ M₀ ^ 59 := hdiv
  have hA'_M₀ : c₁ ^ ((1 : ℝ) / 59) * (#A' : ℝ) ^ ((122 : ℝ) / 81) ≤ M₀ :=
    (pow_le_pow_iff_left₀ (mul_nonneg (Real.rpow_nonneg hc₁.le _) (Real.rpow_nonneg hA'_pos.le _))
      hM₀_nn (by decide : 59 ≠ 0)).mp hpow59
  have hA_rpow : (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
      (2 : ℝ) ^ ((122 : ℝ) / 81) * (#A' : ℝ) ^ ((122 : ℝ) / 81) := by
    have hexp : (3 : ℝ) / 2 + (1 : ℝ) / 162 = (122 : ℝ) / 81 := by norm_num
    have h2A' : (#A : ℝ) ≤ 2 * (#A' : ℝ) := by exact_mod_cast hA_le_2A'
    rw [hexp, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA'_pos.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2A' (by norm_num)
  have hM₀_le_M : M₀ ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := by
    have h16_sub : #((16 : ℕ) • A') ≤ #((16 : ℕ) • A) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left hA'A)
    have h13_sub : #((13 : ℕ) • B') ≤ #((13 : ℕ) • A.image f) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left (Finset.image_subset_image hA'A))
    exact max_le_max (Nat.cast_le.mpr h16_sub) (Nat.cast_le.mpr h13_sub)
  have h2pow_ne : (2 : ℝ) ^ ((122 : ℝ) / 81) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  calc c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
    _ ≤ c_big * ((2 : ℝ) ^ ((122 : ℝ) / 81) * (#A' : ℝ) ^ ((122 : ℝ) / 81)) :=
        mul_le_mul (min_le_right _ _) hA_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc_big.le
    _ = c₁ ^ ((1 : ℝ) / 59) * (#A' : ℝ) ^ ((122 : ℝ) / 81) := by
        dsimp [c_big]; field_simp [h2pow_ne]
    _ ≤ M₀ := hA'_M₀
    _ ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := hM₀_le_M

/-- Open-interval specialization of `roche_newton_pure_sum_bound`: when `U : Set ℝ` is open and
order-connected and `f : ℝ → ℝ` is `C^4` on `U`, it suffices to bound the combined zeroes of the
ambient `iteratedDeriv k (Function.invFunOn (Real.shiftDiff f d) (U.shiftDomain d))` (`1 ≤ k ≤ 4`)
on the range `Real.shiftDiff f d '' U.shiftDomain d`. -/
theorem roche_newton_pure_sum_bound_of_isOpen (M : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {U : Set ℝ}, IsOpen U → U.OrdConnected →
        ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 4 f U → (StrictConvexOn ℝ U f ∨ StrictConcaveOn ℝ U f) →
          (∀ ⦃d : ℝ⦄, 0 < d →
            ∑ k ∈ Finset.Icc 1 4,
              {y ∈ Real.shiftDiff f d '' U.shiftDomain d |
                iteratedDeriv k
                  (Function.invFunOn (Real.shiftDiff f d) (U.shiftDomain d)) y = 0}.encard ≤
              (M : ℕ∞)) →
          ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ U →
            c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
              (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := by
  obtain ⟨c, hc, hcore⟩ := roche_newton_pure_sum_bound M
  refine ⟨c, hc, fun {U} hU_open hU_ord {f} hf4 hf hzero {A} hAU ↦ ?_⟩
  have hR_open : ∀ {d : ℝ}, 0 < d → IsOpen (Real.shiftDiff f d '' U.shiftDomain d) := fun {d} hd ↦
    (IsOpen.image_and_ordConnected_of_mono_or_anti (hU_open.shiftDomain d)
      (hU_ord.shiftDomain d)
      (Real.continuousOn_shiftDiff (hf4.continuousOn) d)
      (hf.imp (fun h ↦ h.strictMonoOn_shiftDiff hd)
        (fun h ↦ h.strictAntiOn_shiftDiff hd))).1
  have hdiff_within : ∀ ⦃d : ℝ⦄, 0 < d → ∀ k < 4,
      DifferentiableOn ℝ
        (iteratedDerivWithin k
          (Function.invFunOn (Real.shiftDiff f d) (U.shiftDomain d))
          (Real.shiftDiff f d '' U.shiftDomain d))
        (Real.shiftDiff f d '' U.shiftDomain d) := fun d hd k hk ↦ by
    have hambi := Real.differentiableOn_iteratedDeriv_invFunOn_shiftDiff hU_open hf4 hf hd hk
    exact hambi.congr (fun _ hy ↦ iteratedDerivWithin_of_isOpen (hR_open hd) hy)
  have hzero_within : ∀ ⦃d : ℝ⦄, 0 < d →
      ∑ k ∈ Finset.Icc 1 4,
        {y ∈ Real.shiftDiff f d '' U.shiftDomain d |
          iteratedDerivWithin k
            (Function.invFunOn (Real.shiftDiff f d) (U.shiftDomain d))
            (Real.shiftDiff f d '' U.shiftDomain d) y = 0}.encard ≤
        (M : ℕ∞) := fun d hd ↦ by
    refine (Finset.sum_le_sum fun k _ ↦ Set.encard_le_encard fun y hy ↦ ?_).trans (hzero hd)
    refine ⟨hy.1, ?_⟩
    have heq := iteratedDerivWithin_of_isOpen (hR_open hd)
      (f := Function.invFunOn (Real.shiftDiff f d) (U.shiftDomain d)) (n := k) hy.1
    exact heq.symm.trans hy.2
  exact hcore hU_ord hf hdiff_within hzero_within hAU

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

/-- Joint satisfiability witness for `roche_newton_pure_sum_bound 0` on `f = Real.exp` and
`I = Set.univ`. -/
theorem roche_newton_pure_sum_bound_exp_witness :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ,
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A) #((13 : ℕ) • A.image Real.exp) : ℝ) := by
  obtain ⟨c, hc, hopen⟩ := roche_newton_pure_sum_bound_of_isOpen 0
  refine ⟨c, hc, fun A ↦
    hopen isOpen_univ Set.ordConnected_univ (Real.contDiff_exp (n := 4)).contDiffOn
      (Or.inl strictConvexOn_exp) (fun d hd ↦ ?_) (Set.subset_univ _)⟩
  obtain ⟨_, himg, _, hzero⟩ := Real.exp_shiftDiff_invFunOn_deriv_zero_encard hd
  rw [Set.shiftDomain_univ, himg, hzero]
  exact zero_le

/-- Joint satisfiability witness for `roche_newton_pure_sum_bound 0` on the non-open
half-line `I = Set.Ici 0` with `f = Real.exp`. -/
theorem roche_newton_pure_sum_bound_Ici_witness :
    ∃ c : ℝ, 0 < c ∧
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ Set.Ici 0 →
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A) #((13 : ℕ) • A.image Real.exp) : ℝ) := by
  obtain ⟨c, hc, hcore⟩ := roche_newton_pure_sum_bound 0
  have hf_conv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) Real.exp :=
    strictConvexOn_exp.subset (Set.subset_univ _) (convex_Ici 0)
  have haux : ∀ {d : ℝ}, 0 < d →
      UniqueDiffOn ℝ (Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d) ∧
      (Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d) ⊆ Set.Ioi 0 ∧
      ∀ k ≤ 4, Set.EqOn
        (iteratedDerivWithin k
          (Function.invFunOn (Real.shiftDiff Real.exp d) ((Set.Ici (0 : ℝ)).shiftDomain d))
          (Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d))
        (iteratedDeriv k (Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ))
        (Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d) := by
    intro d hd
    set cd : ℝ := Real.exp d - 1
    have hcd : 0 < cd := sub_pos.2 (Real.one_lt_exp_iff.2 hd)
    have hshift : (Set.Ici (0 : ℝ)).shiftDomain d = Set.Ici 0 := by
      ext x
      simp only [Set.mem_shiftDomain_iff, Set.mem_Ici]
      exact ⟨And.left, fun hx ↦ ⟨hx, by linarith⟩⟩
    have hh_eq : ∀ x, Real.shiftDiff Real.exp d x = cd * Real.exp x := fun x ↦ by
      simp only [Real.shiftDiff_apply, Real.exp_add, cd]
      ring
    have himg : Real.shiftDiff Real.exp d '' Set.Ici 0 = Set.Ici cd := by
      ext y
      simp only [Set.mem_image, Set.mem_Ici, hh_eq]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        calc cd = cd * Real.exp 0 := by simp
          _ ≤ cd * Real.exp x :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) hcd.le
      · have h1 : 1 ≤ y / cd := (one_le_div hcd).2 hy
        refine ⟨Real.log (y / cd), Real.log_nonneg h1, ?_⟩
        rw [Real.exp_log (zero_lt_one.trans_le h1), mul_div_cancel₀ _ hcd.ne']
    set R : Set ℝ := Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d
    have hR_eq : R = Set.Ici cd := by rw [← hshift] at himg; exact himg
    have hR_ud : UniqueDiffOn ℝ R := hR_eq ▸ uniqueDiffOn_Ici cd
    have hR_sub : R ⊆ Set.Ioi 0 := hR_eq ▸ Set.Ici_subset_Ioi.2 hcd
    have hinj : Set.InjOn (Real.shiftDiff Real.exp d) Set.univ := by
      simpa using strictConvexOn_exp.injOn_shiftDiff hd
    have heq_g : Set.EqOn
        (Function.invFunOn (Real.shiftDiff Real.exp d) ((Set.Ici (0 : ℝ)).shiftDomain d))
        (Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ) R := by
      rintro _ ⟨x, hx, rfl⟩
      rw [(hinj.mono (Set.subset_univ _)).leftInvOn_invFunOn hx,
        hinj.leftInvOn_invFunOn trivial]
    obtain ⟨_, himg_univ, hderiv_univ, _⟩ := Real.exp_shiftDiff_invFunOn_deriv_zero_encard hd
    have hcd_univ : ContDiffOn ℝ 4 (Real.shiftDiff Real.exp d) Set.univ :=
      Set.shiftDomain_univ d ▸
        Real.contDiffOn_shiftDiff (I := Set.univ) (Real.contDiff_exp (n := 4)).contDiffOn d
    have hg_cd : ContDiffOn ℝ 4
        (Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ) (Set.Ioi 0) := by
      rw [← himg_univ]
      exact hcd_univ.invFunOn_of_deriv_ne_zero isOpen_univ (by norm_num) hinj
        (fun x _ ↦ hderiv_univ x)
    refine ⟨hR_ud, hR_sub, fun k hk y hy ↦ ?_⟩
    have hg_at : ContDiffAt ℝ k (Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ) y :=
      (hg_cd.of_le (by exact_mod_cast hk)).contDiffAt (isOpen_Ioi.mem_nhds (hR_sub hy))
    rw [iteratedDerivWithin_congr heq_g hy, iteratedDerivWithin_eq_iteratedDeriv hR_ud hg_at hy]
  refine ⟨c, hc, fun {A} hA ↦
    hcore Set.ordConnected_Ici (Or.inl hf_conv) (fun d hd k hk ↦ ?_) (fun d hd ↦ ?_) hA⟩
  · obtain ⟨_, hR_sub, heq_iter⟩ := haux hd
    obtain ⟨_, himg_univ, _, _⟩ := Real.exp_shiftDiff_invFunOn_deriv_zero_encard hd
    have hambi := Real.differentiableOn_iteratedDeriv_invFunOn_shiftDiff isOpen_univ
      (Real.contDiff_exp (n := 4)).contDiffOn (Or.inl strictConvexOn_exp) hd hk
    rw [Set.shiftDomain_univ, himg_univ] at hambi
    exact (hambi.mono hR_sub).congr (heq_iter k (by omega))
  · obtain ⟨_, hR_sub, heq_iter⟩ := haux hd
    obtain ⟨_, _, _, hzero_univ⟩ := Real.exp_shiftDiff_invFunOn_deriv_zero_encard hd
    have hle :
        ∑ k ∈ Finset.Icc 1 4,
          {y ∈ Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d |
            iteratedDerivWithin k
              (Function.invFunOn (Real.shiftDiff Real.exp d) ((Set.Ici (0 : ℝ)).shiftDomain d))
              (Real.shiftDiff Real.exp d '' (Set.Ici (0 : ℝ)).shiftDomain d) y = 0}.encard ≤
        ∑ k ∈ Finset.Icc 1 4,
          {y ∈ Set.Ioi (0 : ℝ) |
            iteratedDeriv k (Function.invFunOn (Real.shiftDiff Real.exp d) Set.univ) y =
              0}.encard := by
      refine Finset.sum_le_sum fun k hk ↦ Set.encard_le_encard fun y hy ↦ ?_
      refine ⟨hR_sub hy.1, ?_⟩
      rw [← heq_iter k (Finset.mem_Icc.1 hk).2 hy.1]
      exact hy.2
    rw [hzero_univ] at hle
    exact hle.trans zero_le

end Papers.arxiv_2609_15265
