module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.QuantumOps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2-Local Complementation Unitary and Uniqueness Lemmas

This module proves Proposition 1 (`claudet2024local`, `main.tex:357-359`) implementing 2-local
complementation on graph states via local unitaries, together with Appendix Lemma 5
(`lemma:1lc_Xrotation`, `main.tex:866-871`) and Appendix Lemma 6 (`lemma:2lc_Xrotation`,
`main.tex:883-886`).

## Main results

* `twoLocalComp_unitary` (Proposition 1): exact unitary implementation of $G \star^2 S$.
* `luEquiv_of_twoLocalComp`: 2-local complementation implies LU-equivalence.
* `oneLC_xRotation` (Appendix Lemma 5): uniqueness of $Z$-angles and resulting graph for $X(\pi/2)$.
* `twoLC_xRotation`, `twoLC_xRotation_unique` (Appendix Lemma 6): characterization of 2-incidence
  via $X(\pi/4)$ and uniqueness of $Z$-angles and resulting graph.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma neg_one_pow_eq_ite_odd (n : ℕ) :
    (-1 : ℂ) ^ n = if Odd n then -1 else 1 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
  · rw [hodd.neg_one_pow, ite_eq_left hodd]

private lemma cexp_I_mul_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma cexp_I_mul_nat_mul_pi (n : ℕ) :
    Complex.exp (Complex.I * ((n : ℝ) * Real.pi)) = (-1 : ℂ) ^ n := by
  have h : Complex.I * ((n : ℝ) * Real.pi) = n * (Complex.I * Real.pi) := by push_cast; ring
  rw [h, Complex.exp_nat_mul, cexp_I_mul_pi]

private lemma cexp_I_mul_int_mul_two_pi (k : ℤ) :
    Complex.exp (Complex.I * ((k : ℝ) * (2 * Real.pi))) = 1 := by
  have h : Complex.I * ((k : ℝ) * (2 * Real.pi)) = k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]

section TwoLCOps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 1 (`claudet2024local`, `main.tex:357-359`)**:
A 2-local complementation on a 2-incident independent set `S` is implemented on a graph state
with local unitaries:
$\bigotimes_{u \in S} X(\pi/4) \bigotimes_{v \in V \setminus S} Z(-\frac{\pi}{4}|N_G(v) \cap S|)
 |G\rangle = |G \star^2 S\rangle$. -/
theorem twoLocalComp_unitary (G : SimpleGraph V) (S : Finset V)
    (hS : IsTwoIncident G (S : Set V)) :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    tensorLin (fun v ↦ if v ∈ S then xRot (Real.pi / 4)
      else zRot (-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ))) (graphState G) =
      graphState (twoLocalComp G (S : Set V)) := by
  classical
  rw [isTwoIncident_iff] at hS
  rcases hS with ⟨hInd, hPair, hTrip⟩
  ext y
  rw [tensorLin_xRot_zRot_graphState G S hInd]
  rw [graphState_ofLp_eq_graphPhase, graphState_ofLp_eq_graphPhase]
  set Y := Sᶜ.filter fun v ↦ y v = 1
  -- Compute exponent of `I * (π / 4)` from Z-rotations and X-rotations.
  have hprodZ :
      (∏ v ∈ Sᶜ, if y v = 0 then (1 : ℂ) else
        Complex.exp (Complex.I *
          ((-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (Real.pi / 4) *
        (- (∑ u ∈ S, ((Y.filter (G.Adj u)).card : ℤ) : ℤ) : ℂ)) := by
    have h1 :
        (∏ v ∈ Sᶜ, if y v = 0 then (1 : ℂ) else
          Complex.exp (Complex.I *
            ((-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ) : ℝ) : ℂ))) =
        ∏ v ∈ Y, Complex.exp (Complex.I * (Real.pi / 4) *
          (- ((S.filter (G.Adj v)).card : ℤ) : ℂ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun v ↦ y v = 1)]
      have hnot : (∏ v ∈ Sᶜ.filter (fun v ↦ ¬ y v = 1),
          if y v = 0 then (1 : ℂ) else
            Complex.exp (Complex.I *
              ((-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ) : ℝ) : ℂ))) = 1 := by
        refine Finset.prod_eq_one fun v hv ↦ ?_
        have hv0 : y v = 0 := (zmod2_cases (y v)).resolve_right (Finset.mem_filter.mp hv).2
        simp [hv0]
      rw [hnot, mul_one]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv1 : y v = 1 := (Finset.mem_filter.mp hv).2
      have hv0 : y v ≠ 0 := by rw [hv1]; decide
      rw [ite_eq_right hv0]; congr 1; push_cast; ring
    rw [h1, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    have hcnt : ∑ v ∈ Y, (S.filter (G.Adj v)).card = ∑ u ∈ S, (Y.filter (G.Adj u)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [G.adj_comm v u]
    have hcast : (∑ v ∈ Y, (- ((S.filter (G.Adj v)).card : ℤ) : ℂ)) =
        (- ((∑ u ∈ S, (Y.filter (G.Adj u)).card : ℕ) : ℤ) : ℂ) := by
      rw [← hcnt]; simp [Finset.sum_neg_distrib]
    simpa [Int.cast_sum] using hcast
  have hprodX :
      (∏ u ∈ S, if Odd (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) =
      Complex.exp (Complex.I * (Real.pi / 4) *
        ((∑ u ∈ S, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℤ) : ℂ)) := by
    have h1 : ∀ u ∈ S,
        (if Odd (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) =
        Complex.exp (Complex.I * (Real.pi / 4) *
          ((((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℂ)) := by
      intro u _
      have heq : (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1) = Y.filter (G.Adj u) := by
        ext v; simp only [Finset.mem_filter, Y]; tauto
      rw [heq]
      rcases Nat.even_or_odd (Y.filter (G.Adj u)).card with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hno : ¬ Odd (Y.filter (G.Adj u)).card := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
        have hm : (Y.filter (G.Adj u)).card % 2 = 0 := by omega
        simp [hno, hm]
      · have ho : Odd (Y.filter (G.Adj u)).card := ⟨k, hk⟩
        have hm : (Y.filter (G.Adj u)).card % 2 = 1 := by omega
        simp [ho, hm]
    rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2; simp [Int.cast_sum]
  rw [hprodZ, hprodX, ← Complex.exp_add, ← mul_add]
  -- By `mod_two_mod_eight`, the sum mod 8 equals `-2 * Σ C(d_u, 2) + 4 * Σ C(d_u, 3)`.
  -- By 2-incidence: every 3-subset count is even (`4 * even ≡ 0 mod 8`), and every 2-subset count
  -- `c_T` is even (`-2 * c_T ≡ 4 * (c_T / 2) mod 8`, where `c_T / 2` is odd iff `c_T % 4 = 2`)!
  have htrip_even : Even (∑ T ∈ Y.powersetCard 3, (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card) := by
    refine Finset.even_sum _ fun T hT ↦ ?_
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT.2
    have ha : a ∈ (S : Set V)ᶜ := by simpa [Y] using (Finset.mem_filter.mp (hT.1 (by simp))).1
    have hb : b ∈ (S : Set V)ᶜ := by simpa [Y] using (Finset.mem_filter.mp (hT.1 (by simp))).1
    have hc : c ∈ (S : Set V)ᶜ := by simpa [Y] using (Finset.mem_filter.mp (hT.1 (by simp))).1
    have hev := hTrip a ha b hb c hc hab hac hbc
    rw [ncard_triple_eq_card G S a b c] at hev
    convert hev using 2
    ext u; simp
  have hpair_even : ∀ T ∈ Y.powersetCard 2, Even (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
    have ha : a ∈ (S : Set V)ᶜ := by simpa [Y] using (Finset.mem_filter.mp (hT.1 (by simp))).1
    have hb : b ∈ (S : Set V)ᶜ := by simpa [Y] using (Finset.mem_filter.mp (hT.1 (by simp))).1
    have hev := hPair a ha b hb hab
    rw [ncard_common_eq_card G S a b] at hev
    convert hev using 2
    ext u; simp
  have hexp_eq :
      Complex.exp (Complex.I * (Real.pi / 4) *
        ((-(∑ u ∈ S, ((Y.filter (G.Adj u)).card : ℤ) : ℤ) : ℂ) +
          ((∑ u ∈ S, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℤ) : ℂ))) =
      ∏ T ∈ Y.powersetCard 2,
        if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then (-1 : ℂ) else 1 := by
    have hdvd8 : (8 : ℤ) ∣
        ((∑ u ∈ S, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ)) -
          (∑ u ∈ S, ((Y.filter (G.Adj u)).card : ℤ)) +
          2 * (∑ u ∈ S, ((Y.filter (G.Adj u)).card.choose 2 : ℤ)) -
          4 * (∑ u ∈ S, ((Y.filter (G.Adj u)).card.choose 3 : ℤ))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun u _ ↦ mod_two_mod_eight _
    obtain ⟨q₁, hq₁⟩ := hdvd8
    have hsum2 : (∑ u ∈ S, ((Y.filter (G.Adj u)).card.choose 2 : ℤ)) =
        ∑ T ∈ Y.powersetCard 2, ((S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card : ℤ) := by
      exact_mod_cast sum_choose_eq_sum_powersetCard G S Y 2
    have hsum3 : (∑ u ∈ S, ((Y.filter (G.Adj u)).card.choose 3 : ℤ)) =
        ∑ T ∈ Y.powersetCard 3, ((S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card : ℤ) := by
      exact_mod_cast sum_choose_eq_sum_powersetCard G S Y 3
    obtain ⟨m3, hm3⟩ := htrip_even
    have hdvd8_full : (8 : ℤ) ∣
        ((∑ u ∈ S, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ)) -
          (∑ u ∈ S, ((Y.filter (G.Adj u)).card : ℤ)) -
          4 * (∑ T ∈ Y.powersetCard 2,
            if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then (1 : ℤ) else 0)) := by
      have hpair_mod : (8 : ℤ) ∣
          (2 * (∑ T ∈ Y.powersetCard 2, ((S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card : ℤ)) +
            4 * (∑ T ∈ Y.powersetCard 2,
              if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then (1 : ℤ) else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.dvd_sum fun T hT ↦ ?_
        obtain ⟨k, hk⟩ := hpair_even T hT
        by_cases hmod : (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2
        · rw [ite_eq_left hmod]
          refine ⟨(k + 1) / 2, ?_⟩
          omega
        · rw [ite_eq_right hmod]
          refine ⟨k / 2, ?_⟩
          omega
      obtain ⟨q₂, hq₂⟩ := hpair_mod
      refine ⟨q₁ + m3 - q₂, ?_⟩
      have hm3' : (∑ T ∈ Y.powersetCard 3, ((S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card : ℤ)) =
          2 * (m3 : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hm3; push_cast at this; linarith
      rw [hsum2, hsum3, hm3'] at hq₁
      linarith
    obtain ⟨q, hq⟩ := hdvd8_full
    set count2 : ℕ :=
      (Y.powersetCard 2).sum fun T ↦
        if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then 1 else 0
    have hsplit :
        Complex.I * (Real.pi / 4) *
          ((-(∑ u ∈ S, ((Y.filter (G.Adj u)).card : ℤ) : ℤ) : ℂ) +
            ((∑ u ∈ S, (((Y.filter (G.Adj u)).card % 2 : ℕ) : ℤ) : ℤ) : ℂ)) =
        Complex.I * ((q : ℝ) * (2 * Real.pi)) + Complex.I * ((count2 : ℝ) * Real.pi) := by
      have hqC := congrArg (Int.cast (R := ℂ)) hq
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hqC
      have hcntC : ((∑ T ∈ Y.powersetCard 2,
          if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then (1 : ℤ) else 0 : ℤ) : ℂ) =
          (count2 : ℂ) := by
        simp only [count2, Int.cast_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> simp
      rw [hcntC] at hqC
      simp only [Complex.ofReal_intCast, Complex.ofReal_natCast]
      linear_combination (Complex.I * (Real.pi / 4)) * hqC
    rw [hsplit, Complex.exp_add, cexp_I_mul_int_mul_two_pi, one_mul, cexp_I_mul_nat_mul_pi]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    split_ifs <;> norm_num
  rw [hexp_eq]
  -- Now identify the product over `Y.powersetCard 2` times `graphPhase G y` with
  -- `graphPhase (twoLocalComp G S) y`.
  have hphase_ratio :
      (∏ T ∈ Y.powersetCard 2,
          if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then (-1 : ℂ) else 1) *
        graphPhase G y = graphPhase (twoLocalComp G (S : Set V)) y := by
    rw [graphPhase_eq, graphPhase_eq]
    have hG_all : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
        (∏ e ∈ H.edgeFinset, if ∀ v ∈ e, y v = 1 then (-1 : ℂ) else 1) =
        ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
          if e ∈ H.edgeFinset ∧ ∀ v ∈ e, y v = 1 then (-1 : ℂ) else 1 := by
      intro H _
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag)
        (· ∈ H.edgeFinset)]
      have hsub : (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter (· ∈ H.edgeFinset) =
          H.edgeFinset := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun he ↦ H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp he)
      have hnot : (∏ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter
          (· ∉ H.edgeFinset), if e ∈ H.edgeFinset ∧ ∀ v ∈ e, y v = 1 then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      rw [hsub, hnot, mul_one]
      exact Finset.prod_congr rfl fun e he ↦ by simp [he]
    have hT_all :
        (∏ T ∈ Y.powersetCard 2,
          if (S.filter fun u ↦ ∀ v ∈ T, G.Adj u v).card % 4 = 2 then (-1 : ℂ) else 1) =
        ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
          if (∀ v ∈ e, y v = 1) ∧
              (S.filter fun u ↦ ∀ v ∈ e, G.Adj u v).card % 4 = 2 then (-1 : ℂ) else 1 := by
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag)
        (fun e ↦ ∀ v ∈ e, v ∈ Y)]
      have hnot : (∏ e ∈ (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag).filter
          (fun e ↦ ¬ ∀ v ∈ e, v ∈ Y),
          if (∀ v ∈ e, y v = 1) ∧ (S.filter fun u ↦ ∀ v ∈ e, G.Adj u v).card % 4 = 2
          then (-1 : ℂ) else 1) = 1 := by
        refine Finset.prod_eq_one fun e he ↦ ?_
        have hnotY := (Finset.mem_filter.mp he).2
        by_cases hy1 : ∀ v ∈ e, y v = 1
        · have hexA : ∃ w ∈ e, w ∈ S := by
            push Not at hnotY
            obtain ⟨w, hwe, hwY⟩ := hnotY
            refine ⟨w, hwe, ?_⟩
            by_contra hwS
            exact hwY (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hwS, hy1 w hwe⟩)
          obtain ⟨w, hwe, hwS⟩ := hexA
          have hemp : (S.filter fun u ↦ ∀ v ∈ e, G.Adj u v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro u hu
            have huS := (Finset.mem_filter.mp hu).1
            have hadj := (Finset.mem_filter.mp hu).2 w hwe
            exact hInd huS hwS (G.ne_of_adj hadj) hadj
          rw [hemp, Finset.card_empty]
          simp
        · simp [hy1]
      rw [hnot, mul_one]
      refine Finset.prod_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        induction e using Sym2.ind with
        | _ a b =>
          rw [Finset.mem_powersetCard]
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he.1
          refine ⟨fun w hw ↦ he.2 w (Sym2.mem_toFinset.mp hw), ?_⟩
          rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have h1 : a₁ ∈ s(a₂, b₂) := by
              rw [← Sym2.mem_toFinset, ← heq, Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _
            have h2 : b₁ ∈ s(a₂, b₂) := by
              rw [← Sym2.mem_toFinset, ← heq, Sym2.mem_toFinset]; exact Sym2.mem_mk_right _ _
            simp only [Sym2.mk_isDiag_iff] at he₁ he₂
            simp only [Sym2.mem_iff] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (he₁.1 rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (he₁.1 rfl).elim
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
        refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
          Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨hab, hT.1 (by simp), hT.1 (by simp)⟩
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hy1 : ∀ v ∈ e, y v = 1 := fun v hv ↦ (Finset.mem_filter.mp (he.2 v hv)).2
        have hset : (S.filter fun u ↦ ∀ v ∈ e, G.Adj u v) =
            S.filter fun u ↦ ∀ v ∈ e.toFinset, G.Adj u v := by
          ext u; simp [Sym2.mem_toFinset]
        refine if_congr ?_ rfl rfl
        rw [hset]; exact and_iff_right hy1
    rw [hT_all, hG_all G, hG_all (twoLocalComp G (S : Set V)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
      have hcard_eq : (S.filter fun u ↦ ∀ v ∈ s(a, b), G.Adj u v).card =
          Set.ncard {u ∈ (S : Set V) | G.Adj u a ∧ G.Adj u b} := by
        rw [ncard_common_eq_card G S a b]
        congr 1; ext u; simp [Sym2.mem_iff]
      rw [hcard_eq]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, twoLocalComp_adj, hab,
        ne_eq, not_false_eq_true, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        Finset.mem_coe]
      by_cases hyab : y a = 1 ∧ y b = 1
      · by_cases hadj : G.Adj a b <;>
          by_cases hm : Set.ncard {u | u ∈ S ∧ G.Adj u a ∧ G.Adj u b} % 4 = 2 <;>
          simp [hyab, hadj, hm]
      · simp [hyab]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) * hphase_ratio

/-- Every 2-local complementation on a 2-incident set implements an LU-equivalence. -/
theorem luEquiv_of_twoLocalComp (G : SimpleGraph V) (S : Set V) (hS : IsTwoIncident G S) :
    LUEquiv (graphState G) (graphState (twoLocalComp G S)) := by
  classical
  rw [luEquiv_iff]
  let Sf : Finset V := S.toFinset
  have hSf : (Sf : Set V) = S := Set.coe_toFinset S
  refine ⟨0, fun v ↦ if v ∈ Sf then xRot (Real.pi / 4)
      else zRot (-(Real.pi / 4) * ((Sf.filter (G.Adj v)).card : ℝ)), ?_⟩
  simpa [hSf] using twoLocalComp_unitary G Sf (hSf.symm ▸ hS)

/-- **Appendix Lemma 5 (`lemma:1lc_Xrotation`, `main.tex:866-871`)**:
Given a graph `G` and an independent set `A`, if there exist angles `θ` such that
$\bigotimes_{u \in A} X(\pi/2) \bigotimes_{v \in V \setminus A} Z(\theta_v) |G\rangle =
 |G'\rangle$, then for each $v \in V \setminus A$,
$\theta_v \equiv -\frac{\pi}{2}|N_G(v) \cap A| \pmod{2\pi}$ (hence a multiple of $\pi/2$),
and $G' = G \star^1 A$. -/
theorem oneLC_xRotation (G G' : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (θ : V → ℝ)
    (h : tensorLin (fun v ↦ if v ∈ A then xRot (Real.pi / 2) else zRot (θ v)) (graphState G) =
      graphState G') :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    (∀ v ∈ Aᶜ, ∃ k : ℤ,
      θ v + (Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ) = 2 * Real.pi * k) ∧
    G' = localCompSet G (A : Set V) := by
  classical
  let ψ : V → ℝ := fun v ↦
    if v ∈ A then 0 else θ v + (Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ)
  have hcomp :
      tensorLin (fun v ↦ zRot (ψ v)) (graphState (localCompSet G (A : Set V))) = graphState G' := by
    rw [← localCompSet_unitary G A hA]
    have hmul := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ zRot (ψ v))
        (fun v ↦ if v ∈ A then xRot (Real.pi / 2)
          else zRot (-(Real.pi / 2) * ((A.filter (G.Adj v)).card : ℝ))))
      (graphState G)
    rw [LinearMap.comp_apply] at hmul
    rw [hmul, ← h]
    congr 2
    funext v
    by_cases hv : v ∈ A
    · simp [ψ, hv]
    · simp only [ψ, hv, ↓reduceIte, ← zRot_add]
      congr 1
      have hcard :
          (@Finset.filter V (G.Adj v) (Classical.decRel G.Adj v) A).card =
            (A.filter (G.Adj v)).card := by
        congr 1
      rw [hcard]; ring
  obtain ⟨hψ, hG'⟩ := angle_is_zero (localCompSet G (A : Set V)) G' ψ hcomp
  refine ⟨fun v hv ↦ ?_, hG'⟩
  have hnotA : v ∉ A := Finset.mem_compl.mp hv
  simpa [ψ, hnotA] using hψ v

/-- **Appendix Lemma 6 (`lemma:2lc_Xrotation`, `main.tex:883-886`)**:
Given a graph `G` and an independent set `S`, there exist angles `θ` such that
$\bigotimes_{u \in S} X(\frac{\pi}{4}) \bigotimes_{v \in V \setminus S} Z(\theta_v) |G\rangle$
is a graph state if and only if `S` is 2-incident; in that case each $\theta_v$ ($v \notin S$)
satisfies $\theta_v \equiv -\frac{\pi}{4}|N_G(v) \cap S| \pmod{2\pi}$ and the resulting graph
state is $|G \star^2 S\rangle$. -/
theorem twoLC_xRotation (G : SimpleGraph V) (S : Finset V) (hInd : G.IsIndepSet (S : Set V)) :
    (∃ (θ : V → ℝ) (G' : SimpleGraph V),
      tensorLin (fun v ↦ if v ∈ S then xRot (Real.pi / 4) else zRot (θ v)) (graphState G) =
        graphState G') ↔ IsTwoIncident G (S : Set V) := by
  classical
  constructor
  · rintro ⟨θ, G', h⟩
    have hnorm_ne : ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card V) ≠ 0 := by
      refine pow_ne_zero _ (inv_ne_zero ?_)
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    -- Extract the phase equation on every `y` supported on `Sᶜ`.
    have hphase_eq : ∀ y : V → ZMod 2,
        (∏ v ∈ Sᶜ, if y v = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ v)) *
        (∏ u ∈ S, if Odd (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
          Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
        graphPhase G' y * graphPhase G y := by
      intro y
      have hy := congrFun (congrArg WithLp.ofLp h) y
      rw [tensorLin_xRot_zRot_graphState G S hInd, graphState_ofLp_eq_graphPhase,
        graphState_ofLp_eq_graphPhase] at hy
      have h1 :
          ((∏ v ∈ Sᶜ, if y v = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ v)) *
            (∏ u ∈ S, if Odd (Sᶜ.filter fun v ↦ G.Adj u v ∧ y v = 1).card then
              Complex.exp (Complex.I * (Real.pi / 4)) else 1) * graphPhase G y) =
          graphPhase G' y := by
        apply mul_left_cancel₀ hnorm_ne
        push_cast at hy
        linear_combination hy
      rw [← h1, mul_assoc, graphPhase_mul_self, mul_one]
    -- Step 1: evaluate at singletons `Pi.single v 1` (`v ∈ Sᶜ`) to pin `cexp (I * θ v)`.
    have hθ_val : ∀ v ∈ Sᶜ,
        Complex.exp (Complex.I * θ v) =
          Complex.exp (Complex.I * (-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ))) := by
      intro v hv
      have h1 := hphase_eq (Pi.single v (1 : ZMod 2))
      rw [graphPhase_single, graphPhase_single, mul_one] at h1
      have hZ : (∏ w ∈ Sᶜ, if (Pi.single v (1 : ZMod 2) : V → ZMod 2) w = 0 then (1 : ℂ) else
          Complex.exp (Complex.I * θ w)) = Complex.exp (Complex.I * θ v) := by
        rw [Finset.prod_eq_single v]
        · simp
        · intro w _ hw; simp [Pi.single_eq_of_ne hw]
        · intro hm; exact (hm hv).elim
      have hX : (∏ u ∈ S, if Odd (Sᶜ.filter fun w ↦ G.Adj u w ∧
          (Pi.single v (1 : ZMod 2) : V → ZMod 2) w = 1).card then
          Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
          Complex.exp (Complex.I * ((Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ))) := by
        have hterm : ∀ u ∈ S,
            (if Odd (Sᶜ.filter fun w ↦ G.Adj u w ∧
                (Pi.single v (1 : ZMod 2) : V → ZMod 2) w = 1).card then
              Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
            if G.Adj v u then Complex.exp (Complex.I * (Real.pi / 4)) else 1 := by
          intro u _
          have hf : (Sᶜ.filter fun w ↦ G.Adj u w ∧
              (Pi.single v (1 : ZMod 2) : V → ZMod 2) w = 1) =
              if G.Adj v u then {v} else ∅ := by
            ext w
            by_cases hadj : G.Adj v u
            · simp only [Finset.mem_filter, ite_eq_left hadj, Finset.mem_singleton]
              constructor
              · rintro ⟨_, _, hw1⟩
                by_contra hne
                rw [Pi.single_eq_of_ne hne] at hw1
                exact (by decide : (0 : ZMod 2) ≠ 1) hw1
              · rintro rfl; exact ⟨hv, hadj.symm, by simp⟩
            · simp only [Finset.mem_filter, ite_eq_right hadj, Finset.notMem_empty, iff_false]
              rintro ⟨_, huw, hw1⟩
              have hwv : w = v := by
                by_contra hne
                rw [Pi.single_eq_of_ne hne] at hw1
                exact (by decide : (0 : ZMod 2) ≠ 1) hw1
              exact hadj (hwv ▸ huw.symm)
          rw [hf]
          by_cases hadj : G.Adj v u
          · simp [hadj, show Odd (1 : ℕ) by decide]
          · simp [hadj, show ¬ Odd (0 : ℕ) by decide]
        rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
          mul_one, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hZ, hX] at h1
      have hmul := congrArg (· * Complex.exp (Complex.I *
        (-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ)))) h1
      rw [one_mul, mul_assoc, ← Complex.exp_add] at hmul
      have hz0 : Complex.I * ((Real.pi / 4 : ℂ) * ((S.filter (G.Adj v)).card : ℂ)) +
          Complex.I * (-(Real.pi / 4 : ℂ) * ((S.filter (G.Adj v)).card : ℂ)) = 0 := by ring
      simpa [hz0] using hmul
    -- Step 2: pair phase equation for any distinct `p, q ∈ Sᶜ`.
    have hpair_eq_exp : ∀ p q : V, p ∈ Sᶜ → q ∈ Sᶜ → p ≠ q →
        Complex.exp (Complex.I * (-(Real.pi / 2) *
          ((S.filter fun a ↦ G.Adj a p ∧ G.Adj a q).card : ℝ))) =
        graphPhase G' (Pi.single p (1 : ZMod 2) + Pi.single q (1 : ZMod 2)) *
          graphPhase G (Pi.single p (1 : ZMod 2) + Pi.single q (1 : ZMod 2)) := by
      intro p q hp hq hpq
      set y : V → ZMod 2 := Pi.single p (1 : ZMod 2) + Pi.single q (1 : ZMod 2)
      have h2 := hphase_eq y
      have hY2 : Sᶜ.filter (fun z ↦ y z = 1) = {p, q} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, y,
          Pi.add_apply]
        by_cases hzp : z = p
        · subst hzp; simp [hp, Pi.single_eq_of_ne hpq]
        · by_cases hzq : z = q
          · subst hzq; simp [hq, Pi.single_eq_of_ne hpq.symm]
          · simp [hzp, hzq]
      have hZ2 : (∏ z ∈ Sᶜ, if y z = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ z)) =
          Complex.exp (Complex.I * (-(Real.pi / 4) *
            (((S.filter (G.Adj p)).card + (S.filter (G.Adj q)).card : ℕ) : ℝ))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun z ↦ y z = 1)]
        have hnot : (∏ z ∈ Sᶜ.filter (fun z ↦ ¬ y z = 1),
            if y z = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ z)) = 1 :=
          Finset.prod_eq_one fun z hz ↦ by
            have hz0 := (zmod2_cases (y z)).resolve_right (Finset.mem_filter.mp hz).2
            simp [hz0]
        rw [hnot, mul_one, hY2, Finset.prod_pair hpq]
        have h1 : y p ≠ 0 := by simp [y, Pi.single_eq_of_ne hpq]
        have h2' : y q ≠ 0 := by simp [y, Pi.single_eq_of_ne hpq.symm]
        rw [ite_eq_right h1, ite_eq_right h2', hθ_val p hp, hθ_val q hq, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hX2 : (∏ a ∈ S, if Odd (Sᶜ.filter fun z ↦ G.Adj a z ∧ y z = 1).card then
          Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
          Complex.exp (Complex.I * ((Real.pi / 4) *
            ((((S.filter (G.Adj p)).card + (S.filter (G.Adj q)).card : ℤ) -
              2 * ((S.filter fun a ↦ G.Adj a p ∧ G.Adj a q).card : ℤ)) : ℂ))) := by
        have hterm : ∀ a ∈ S,
            (if Odd (Sᶜ.filter fun z ↦ G.Adj a z ∧ y z = 1).card then
              Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
            Complex.exp (Complex.I * ((Real.pi / 4) *
              (((if G.Adj a p then (1 : ℤ) else 0) + (if G.Adj a q then (1 : ℤ) else 0) -
                2 * (if G.Adj a p ∧ G.Adj a q then (1 : ℤ) else 0)) : ℂ))) := by
          intro a _
          have hf : (Sᶜ.filter fun z ↦ G.Adj a z ∧ y z = 1) =
              ({p, q} : Finset V).filter (G.Adj a) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, y,
              Pi.add_apply]
            by_cases hzp : z = p
            · subst hzp; simp [hp, Pi.single_eq_of_ne hpq]
            · by_cases hzq : z = q
              · subst hzq; simp [hq, Pi.single_eq_of_ne hpq.symm]
              · simp [hzp, hzq]
          rw [hf]
          by_cases hap : G.Adj a p <;> by_cases haq : G.Adj a q
          · have hf2 : ({p, q} : Finset V).filter (G.Adj a) = {p, q} := by
              ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hap) (· ▸ haq)⟩⟩
            rw [hf2, Finset.card_pair hpq]
            simp [hap, haq, show ¬ Odd (2 : ℕ) by decide]; norm_num
          · have hf1 : ({p, q} : Finset V).filter (G.Adj a) = {p} := by
              ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h, ha⟩ ↦ h.elim id (fun hz ↦ (haq (hz ▸ ha)).elim),
                     fun h ↦ ⟨Or.inl h, h ▸ hap⟩⟩
            rw [hf1, Finset.card_singleton]; simp [hap, haq, show Odd (1 : ℕ) by decide]
          · have hf1 : ({p, q} : Finset V).filter (G.Adj a) = {q} := by
              ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h, ha⟩ ↦ h.elim (fun hz ↦ (hap (hz ▸ ha)).elim) id,
                     fun h ↦ ⟨Or.inr h, h ▸ haq⟩⟩
            rw [hf1, Finset.card_singleton]; simp [hap, haq, show Odd (1 : ℕ) by decide]
          · have hf0 : ({p, q} : Finset V).filter (G.Adj a) = ∅ := by
              ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, ha⟩
              · exact hap ha
              · exact haq ha
            rw [hf0, Finset.card_empty]; simp [hap, haq, show ¬ Odd (0 : ℕ) by decide]
        rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
        congr 1
        simp_rw [← mul_assoc (Complex.I) (Real.pi / 4 : ℂ), ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hfp : (∑ a ∈ S, (((if G.Adj a p then (1 : ℤ) else 0) : ℤ) : ℂ)) =
            ((S.filter (G.Adj p)).card : ℂ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : G.Adj p a <;> simp [h, G.adj_comm a p]
        have hfq : (∑ a ∈ S, (((if G.Adj a q then (1 : ℤ) else 0) : ℤ) : ℂ)) =
            ((S.filter (G.Adj q)).card : ℂ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : G.Adj q a <;> simp [h, G.adj_comm a q]
        have hfpq : (∑ a ∈ S, (((if G.Adj a p ∧ G.Adj a q then (1 : ℤ) else 0) : ℤ) : ℂ)) =
            ((S.filter fun a ↦ G.Adj a p ∧ G.Adj a q).card : ℂ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : G.Adj a p ∧ G.Adj a q <;> simp [h]
        rw [hfp, hfq, hfpq]; push_cast; ring
      rw [hZ2, hX2, ← Complex.exp_add] at h2
      rw [← h2]; congr 1; push_cast; ring
    -- Step 2b: even pairs follow by squaring `hpair_eq_exp`.
    have hPair : ∀ u ∈ (S : Set V)ᶜ, ∀ v ∈ (S : Set V)ᶜ, u ≠ v →
        Even (Set.ncard {a ∈ (S : Set V) | G.Adj a u ∧ G.Adj a v}) := by
      intro u hu v hv huv
      have hu' : u ∈ Sᶜ := by simpa using hu
      have hv' : v ∈ Sᶜ := by simpa using hv
      have h2 := hpair_eq_exp u v hu' hv' huv
      rw [graphPhase_pair G' huv, graphPhase_pair G huv] at h2
      set c := (S.filter fun a ↦ G.Adj a u ∧ G.Adj a v).card
      have hsq : Complex.exp (Complex.I * (-(Real.pi / 2) * (c : ℝ))) ^ 2 = 1 := by
        rw [h2]; split_ifs <;> norm_num
      rw [← Complex.exp_nat_mul] at hsq
      have hsq2 : (2 : ℕ) * (Complex.I * (-(Real.pi / 2) * (c : ℝ))) =
          -(Complex.I * ((c : ℝ) * Real.pi)) := by push_cast; ring
      rw [hsq2, Complex.exp_neg, cexp_I_mul_nat_mul_pi, inv_eq_one, neg_one_pow_eq_ite_odd] at hsq
      rw [ncard_common_eq_card G S u v]
      by_contra hnot_ev
      have hodd : Odd c := Nat.not_even_iff_odd.mp hnot_ev
      rw [ite_eq_left hodd] at hsq
      norm_num at hsq
    -- Step 3: evaluate at triples `e_u + e_v + e_w` (`u, v, w ∈ Sᶜ` distinct) for even triples.
    have hTrip : ∀ u ∈ (S : Set V)ᶜ, ∀ v ∈ (S : Set V)ᶜ, ∀ w ∈ (S : Set V)ᶜ,
        u ≠ v → u ≠ w → v ≠ w →
        Even (Set.ncard {a ∈ (S : Set V) | G.Adj a u ∧ G.Adj a v ∧ G.Adj a w}) := by
      intro u hu v hv w hw huv huw hvw
      have hu' : u ∈ Sᶜ := by simpa using hu
      have hv' : v ∈ Sᶜ := by simpa using hv
      have hw' : w ∈ Sᶜ := by simpa using hw
      set y : V → ZMod 2 :=
        Pi.single u (1 : ZMod 2) + Pi.single v (1 : ZMod 2) + Pi.single w (1 : ZMod 2)
      have h3 := hphase_eq y
      have hphase3 : ∀ H : SimpleGraph V,
          graphPhase H y =
            graphPhase H (Pi.single u 1 + Pi.single v 1) *
            graphPhase H (Pi.single u 1 + Pi.single w 1) *
            graphPhase H (Pi.single v 1 + Pi.single w 1) := by
        intro H
        rw [graphPhase_eq, graphPhase_pair H huv, graphPhase_pair H huw, graphPhase_pair H hvw]
        have hterm : ∀ e ∈ H.edgeFinset,
            (if ∀ z ∈ e, y z = 1 then (-1 : ℂ) else 1) =
              (if e = s(u, v) then (-1 : ℂ) else 1) *
              (if e = s(u, w) then (-1 : ℂ) else 1) *
              (if e = s(v, w) then (-1 : ℂ) else 1) := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := H.ne_of_adj (H.mem_edgeFinset.mp he)
            have hval : ∀ z : V, y z = 1 ↔ z = u ∨ z = v ∨ z = w := by
              intro z
              simp only [y, Pi.add_apply]
              by_cases hzu : z = u
              · subst hzu; simp [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne huw]
              · by_cases hzv : z = v
                · subst hzv; simp [Pi.single_eq_of_ne huv.symm, Pi.single_eq_of_ne hvw]
                · by_cases hzw : z = w
                  · subst hzw; simp [Pi.single_eq_of_ne huw.symm, Pi.single_eq_of_ne hvw.symm]
                  · simp [hzu, hzv, hzw]
            have hiff : (∀ z ∈ s(a, b), y z = 1) ↔
                s(a, b) = s(u, v) ∨ s(a, b) = s(u, w) ∨ s(a, b) = s(v, w) := by
              simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, hval, Sym2.eq_iff]
              constructor
              · rintro ⟨ha | ha | ha, hb | hb | hb⟩
                · exact (hab (ha.trans hb.symm)).elim
                · exact Or.inl (Or.inl ⟨ha, hb⟩)
                · exact Or.inr (Or.inl (Or.inl ⟨ha, hb⟩))
                · exact Or.inl (Or.inr ⟨ha, hb⟩)
                · exact (hab (ha.trans hb.symm)).elim
                · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
                · exact Or.inr (Or.inl (Or.inr ⟨ha, hb⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))
                · exact (hab (ha.trans hb.symm)).elim
              · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
                  (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
            have hne12 : s(u, v) ≠ s(u, w) := by
              intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hvw h2
              · exact huw h1
            have hne13 : s(u, v) ≠ s(v, w) := by
              intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact huv h1
              · exact huw h1
            have hne23 : s(u, w) ≠ s(v, w) := by
              intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact huv h1
              · exact huw h1
            by_cases h1 : s(a, b) = s(u, v)
            · rw [ite_eq_left (hiff.mpr (Or.inl h1)), ite_eq_left h1,
                ite_eq_right (h1 ▸ hne12), ite_eq_right (h1 ▸ hne13)]; ring
            · by_cases h2 : s(a, b) = s(u, w)
              · rw [ite_eq_left (hiff.mpr (Or.inr (Or.inl h2))), ite_eq_right h1,
                  ite_eq_left h2, ite_eq_right (h2 ▸ hne23)]; ring
              · by_cases h3 : s(a, b) = s(v, w)
                · rw [ite_eq_left (hiff.mpr (Or.inr (Or.inr h3))), ite_eq_right h1,
                    ite_eq_right h2, ite_eq_left h3]; ring
                · rw [ite_eq_right (mt hiff.mp (by tauto)), ite_eq_right h1,
                    ite_eq_right h2, ite_eq_right h3]; ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_ite_eq', Finset.prod_ite_eq', Finset.prod_ite_eq']
        simp [H.mem_edgeFinset]
      set Y : Finset V := {u, v, w}
      have hY_eq : Sᶜ.filter (fun z ↦ y z = 1) = Y := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Y, y,
          Pi.add_apply]
        by_cases hzu : z = u
        · subst hzu; simp [hu', Pi.single_eq_of_ne huv, Pi.single_eq_of_ne huw]
        · by_cases hzv : z = v
          · subst hzv; simp [hv', Pi.single_eq_of_ne huv.symm, Pi.single_eq_of_ne hvw]
          · by_cases hzw : z = w
            · subst hzw; simp [hw', Pi.single_eq_of_ne huw.symm, Pi.single_eq_of_ne hvw.symm]
            · simp [hzu, hzv, hzw]
      -- Now evaluate LHS of `h3` cleanly using `Y = {u, v, w}`!
      have hZ3 : (∏ z ∈ Sᶜ, if y z = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ z)) =
          Complex.exp (Complex.I * (-(Real.pi / 4) *
            (((S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card +
              (S.filter (G.Adj w)).card : ℕ) : ℝ))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun z ↦ y z = 1)]
        have hnot : (∏ z ∈ Sᶜ.filter (fun z ↦ ¬ y z = 1),
            if y z = 0 then (1 : ℂ) else Complex.exp (Complex.I * θ z)) = 1 :=
          Finset.prod_eq_one fun z hz ↦ by
            have hz0 := (zmod2_cases (y z)).resolve_right (Finset.mem_filter.mp hz).2
            simp [hz0]
        rw [hnot, mul_one, hY_eq]
        rw [Finset.prod_insert (by simp [huv, huw]), Finset.prod_pair hvw]
        have hyu : y u ≠ 0 := by simp [y, Pi.single_eq_of_ne huv, Pi.single_eq_of_ne huw]
        have hyv : y v ≠ 0 := by simp [y, Pi.single_eq_of_ne huv.symm, Pi.single_eq_of_ne hvw]
        have hyw : y w ≠ 0 := by simp [y, Pi.single_eq_of_ne huw.symm, Pi.single_eq_of_ne hvw.symm]
        rw [ite_eq_right hyu, ite_eq_right hyv, ite_eq_right hyw,
          hθ_val u hu', hθ_val v hv', hθ_val w hw', ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hX3 : (∏ a ∈ S, if Odd (Sᶜ.filter fun z ↦ G.Adj a z ∧ y z = 1).card then
          Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
          Complex.exp (Complex.I * ((Real.pi / 4) *
            ((((S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card +
              (S.filter (G.Adj w)).card : ℤ) -
              2 * ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a v).card : ℤ) -
              2 * ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a w).card : ℤ) -
              2 * ((S.filter fun a ↦ G.Adj a v ∧ G.Adj a w).card : ℤ) +
              4 * ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a v ∧ G.Adj a w).card : ℤ)) : ℂ))) := by
        have hterm : ∀ a ∈ S,
            (if Odd (Sᶜ.filter fun z ↦ G.Adj a z ∧ y z = 1).card then
              Complex.exp (Complex.I * (Real.pi / 4)) else 1) =
            Complex.exp (Complex.I * ((Real.pi / 4) *
              (((if G.Adj a u then (1 : ℤ) else 0) + (if G.Adj a v then (1 : ℤ) else 0) +
                (if G.Adj a w then (1 : ℤ) else 0) -
                2 * (if G.Adj a u ∧ G.Adj a v then (1 : ℤ) else 0) -
                2 * (if G.Adj a u ∧ G.Adj a w then (1 : ℤ) else 0) -
                2 * (if G.Adj a v ∧ G.Adj a w then (1 : ℤ) else 0) +
                4 * (if G.Adj a u ∧ G.Adj a v ∧ G.Adj a w then (1 : ℤ) else 0)) : ℂ))) := by
          intro a _
          have hf : (Sᶜ.filter fun z ↦ G.Adj a z ∧ y z = 1) = Y.filter (G.Adj a) := by
            rw [← hY_eq]; ext z; simp [and_left_comm, and_comm]
          rw [hf]
          have hcard : (Y.filter (G.Adj a)).card =
              (if G.Adj a u then 1 else 0) + (if G.Adj a v then 1 else 0) +
                (if G.Adj a w then 1 else 0) := by
            simp only [Y, Finset.filter_insert, Finset.filter_singleton]
            by_cases hau : G.Adj a u <;> by_cases hav : G.Adj a v <;> by_cases haw : G.Adj a w <;>
              simp [hau, hav, haw, huv, huw, hvw]
          rw [hcard]
          by_cases hau : G.Adj a u <;> by_cases hav : G.Adj a v <;> by_cases haw : G.Adj a w <;>
            simp [hau, hav, haw, show Odd (1 : ℕ) by decide, show Odd (3 : ℕ) by decide,
              show ¬ Odd (0 : ℕ) by decide, show ¬ Odd (2 : ℕ) by decide] <;>
            norm_num
        rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
        congr 1
        simp_rw [← mul_assoc (Complex.I) (Real.pi / 4 : ℂ), ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : ∀ z : V, (∑ a ∈ S, (((if G.Adj a z then (1 : ℤ) else 0) : ℤ) : ℂ)) =
            ((S.filter (G.Adj z)).card : ℂ) := fun z ↦ by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : G.Adj z a <;> simp [h, G.adj_comm a z]
        have h2 : ∀ p q : V,
            (∑ a ∈ S, (((if G.Adj a p ∧ G.Adj a q then (1 : ℤ) else 0) : ℤ) : ℂ)) =
              ((S.filter fun a ↦ G.Adj a p ∧ G.Adj a q).card : ℂ) := fun p q ↦ by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : G.Adj a p ∧ G.Adj a q <;> simp [h]
        have h3' :
            (∑ a ∈ S, (((if G.Adj a u ∧ G.Adj a v ∧ G.Adj a w then (1 : ℤ) else 0) : ℤ) : ℂ)) =
            ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a v ∧ G.Adj a w).card : ℂ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h : G.Adj a u ∧ G.Adj a v ∧ G.Adj a w <;> simp [h]
        rw [h1 u, h1 v, h1 w, h2 u v, h2 u w, h2 v w, h3']; push_cast; ring
      rw [hZ3, hX3, ← Complex.exp_add, hphase3 G', hphase3 G] at h3
      have hrhs :
          (graphPhase G' (Pi.single u 1 + Pi.single v 1) *
            graphPhase G' (Pi.single u 1 + Pi.single w 1) *
            graphPhase G' (Pi.single v 1 + Pi.single w 1)) *
          (graphPhase G (Pi.single u 1 + Pi.single v 1) *
            graphPhase G (Pi.single u 1 + Pi.single w 1) *
            graphPhase G (Pi.single v 1 + Pi.single w 1)) =
          Complex.exp (Complex.I * (-(Real.pi / 2) *
              ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a v).card : ℝ))) *
          Complex.exp (Complex.I * (-(Real.pi / 2) *
              ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a w).card : ℝ))) *
          Complex.exp (Complex.I * (-(Real.pi / 2) *
              ((S.filter fun a ↦ G.Adj a v ∧ G.Adj a w).card : ℝ))) := by
        rw [hpair_eq_exp u v hu' hv' huv, hpair_eq_exp u w hu' hw' huw,
          hpair_eq_exp v w hv' hw' hvw]
        ring
      rw [hrhs, ← Complex.exp_add, ← Complex.exp_add] at h3
      set t := (S.filter fun a ↦ G.Adj a u ∧ G.Adj a v ∧ G.Adj a w).card
      have hlhs :
          Complex.exp (Complex.I * (-(Real.pi / 4) *
              (((S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card +
                (S.filter (G.Adj w)).card : ℕ) : ℝ)) +
            Complex.I * ((Real.pi / 4) *
              ((((S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card +
                (S.filter (G.Adj w)).card : ℤ) -
                2 * ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a v).card : ℤ) -
                2 * ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a w).card : ℤ) -
                2 * ((S.filter fun a ↦ G.Adj a v ∧ G.Adj a w).card : ℤ) +
                4 * (t : ℤ)) : ℂ))) =
          Complex.exp (Complex.I * ((t : ℝ) * Real.pi)) *
            Complex.exp (Complex.I * (-(Real.pi / 2) *
              ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a v).card : ℝ)) +
              Complex.I * (-(Real.pi / 2) *
                ((S.filter fun a ↦ G.Adj a u ∧ G.Adj a w).card : ℝ)) +
              Complex.I * (-(Real.pi / 2) *
                ((S.filter fun a ↦ G.Adj a v ∧ G.Adj a w).card : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hlhs] at h3
      have ht1 : Complex.exp (Complex.I * ((t : ℝ) * Real.pi)) = 1 := by
        simpa using h3
      rw [cexp_I_mul_nat_mul_pi, neg_one_pow_eq_ite_odd] at ht1
      rw [ncard_triple_eq_card G S u v w]
      by_contra hnot_ev
      have hodd : Odd t := Nat.not_even_iff_odd.mp hnot_ev
      rw [ite_eq_left hodd] at ht1
      norm_num at ht1
    exact (isTwoIncident_iff _ _).mpr ⟨hInd, hPair, hTrip⟩
  · intro h2inc
    refine ⟨fun v ↦ -(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ),
      twoLocalComp G (S : Set V), twoLocalComp_unitary G S h2inc⟩

/-- **Uniqueness part of Appendix Lemma 6 (`lemma:2lc_Xrotation`)**:
whenever $\bigotimes_{u \in S} X(\pi/4) \bigotimes_{v \in V \setminus S} Z(\theta_v) |G\rangle =
 |G'\rangle$ for an independent set `S`, we have `IsTwoIncident G S`,
$\theta_v \equiv -\frac{\pi}{4}|N_G(v) \cap S| \pmod{2\pi}$ for all $v \notin S$,
and $G' = G \star^2 S$. -/
theorem twoLC_xRotation_unique (G G' : SimpleGraph V) (S : Finset V)
    (hInd : G.IsIndepSet (S : Set V)) (θ : V → ℝ)
    (h : tensorLin (fun v ↦ if v ∈ S then xRot (Real.pi / 4) else zRot (θ v)) (graphState G) =
      graphState G') :
    let : DecidableRel G.Adj := Classical.decRel G.Adj
    IsTwoIncident G (S : Set V) ∧
    (∀ v ∈ Sᶜ, ∃ k : ℤ,
      θ v + (Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ) = 2 * Real.pi * k) ∧
    G' = twoLocalComp G (S : Set V) := by
  classical
  have h2inc : IsTwoIncident G (S : Set V) := (twoLC_xRotation G S hInd).mp ⟨θ, G', h⟩
  let ψ : V → ℝ := fun v ↦
    if v ∈ S then 0 else θ v + (Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ)
  have hcomp :
      tensorLin (fun v ↦ zRot (ψ v)) (graphState (twoLocalComp G (S : Set V))) =
        graphState G' := by
    rw [← twoLocalComp_unitary G S h2inc]
    have hmul := LinearMap.congr_fun
      (tensorLin_comp (fun v ↦ zRot (ψ v))
        (fun v ↦ if v ∈ S then xRot (Real.pi / 4)
          else zRot (-(Real.pi / 4) * ((S.filter (G.Adj v)).card : ℝ))))
      (graphState G)
    rw [LinearMap.comp_apply] at hmul
    rw [hmul, ← h]
    congr 2
    funext v
    by_cases hv : v ∈ S
    · simp [ψ, hv]
    · simp only [ψ, hv, ↓reduceIte, ← zRot_add]
      congr 1
      have hcard :
          (@Finset.filter V (G.Adj v) (Classical.decRel G.Adj v) S).card =
            (S.filter (G.Adj v)).card := by
        congr 1
      rw [hcard]; ring
  obtain ⟨hψ, hG'⟩ := angle_is_zero (twoLocalComp G (S : Set V)) G' ψ hcomp
  refine ⟨h2inc, fun v hv ↦ ?_, hG'⟩
  have hnotS : v ∉ S := Finset.mem_compl.mp hv
  simpa [ψ, hnotS] using hψ v


end TwoLCOps

end Papers.arxiv_2603_25219

end
