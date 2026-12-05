module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.RandLowerBoundTools
public import Papers.arxiv_2610_18777.RandUpperBoundHigh

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Tightness Support: Layer Existence and Stopped-Process Lemmas

Provides the probabilistic layer-existence lemma (`exists_good_layer`) and the stopped-process
tail, prefix-restriction, and removal-counting lemmas used in `GreedyTightness.lean` to prove
Theorem `ub:thm:greedy-tightness` (`k-round-ub.tex:742-862`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Probability.PMF

/-! ### Step 1: Probabilistic existence of a single regular and robust layer -/

/-- Existence of a single regular and robust bipartite layer (`ub:eq:greedy-regularity` and
`ub:eq:greedy-robustness` for one layer `T_j` with `64 log n ≤ h p`). -/
theorem exists_good_layer {n h : ℕ} {p : ℝ} (hn : 4 ≤ n) (hh : 1 ≤ h)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hmu : 64 * Real.log (n : ℝ) ≤ (h : ℝ) * p) :
    ∃ E : Fin n × Fin h → Bool,
      (∀ u : Fin n, ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ) ≤
        2 * (h : ℝ) * p) ∧
      (∀ W : Finset (Fin h), (3 : ℝ) / 4 * (h : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun u : Fin n ↦
          ((W.filter fun w ↦ E (u, w) = true).card : ℝ) < (h : ℝ) * p / 4).card : ℝ) ≤
          64 / p) := by
  classical
  by_cases hp_eq : p = 1
  · subst hp_eq
    refine ⟨fun _ ↦ true, fun u ↦ ?_, fun W hW ↦ ?_⟩
    · simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      linarith [Nat.cast_nonneg (α := ℝ) h]
    · have hfilt : (Finset.univ.filter fun u : Fin n ↦
          ((W.filter fun _ ↦ (true : Bool) = true).card : ℝ) < (h : ℝ) * 1 / 4) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_true,
          Finset.notMem_empty, iff_false, not_lt]
        linarith [Nat.cast_nonneg (α := ℝ) h]
      rw [hfilt, Finset.card_empty]; norm_num
  set μ := pi fun _ : Fin n × Fin h ↦ bernoulliPMF p hp0.le hp1
  have hlogn_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith
    rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
    exact h4
  -- Bad event 1: some `u` has degree `> 2 h p`.
  let bad1 : Set (Fin n × Fin h → Bool) :=
    {E | ∃ u : Fin n, 2 * (h : ℝ) * p <
      ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ)}
  have hbad1 : pmfProb μ bad1 ≤ 1 / 4 := by
    have hsub : bad1 ⊆ ⋃ u ∈ (Finset.univ : Finset (Fin n)),
        {E | 2 * (h : ℝ) * p <
          ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ)} := by
      intro E hE
      rcases hE with ⟨u, hu⟩
      exact Set.mem_biUnion (Finset.mem_univ u) hu
    have hunion : pmfProb μ bad1 ≤
        ∑ u : Fin n, pmfProb μ
          {E | 2 * (h : ℝ) * p <
            ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ)} :=
      (pmfProb_mono μ hsub).trans (pmfProb_biUnion_le μ Finset.univ _)
    have hterm : ∀ u : Fin n,
        pmfProb μ {E | 2 * (h : ℝ) * p <
          ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ)} ≤
        Real.exp (-16 * Real.log (n : ℝ)) := by
      intro u
      let S : Finset (Fin n × Fin h) := Finset.univ.image fun w : Fin h ↦ (u, w)
      have hScard : S.card = h := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).2),
          Finset.card_univ, Fintype.card_fin]
      have hfilt_eq : ∀ E : Fin n × Fin h → Bool,
          (Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card =
            (S.filter fun e ↦ E e = true).card := by
        intro E
        symm
        refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
        · intro e he
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he ⊢
          rcases he.1 with ⟨w, rfl⟩
          exact he.2
        · intro e₁ he₁ e₂ he₂ heq
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
          rcases he₁.1 with ⟨w₁, rfl⟩
          rcases he₂.1 with ⟨w₂, rfl⟩
          dsimp only at heq
          rw [heq]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨(u, w), Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, hw⟩, rfl⟩
      have hprob := pmfProb_bernoulli_sum_gt_add p hp0.le hp1 S (t := 2 * (h : ℝ) * p)
      simp_rw [hScard, ← hfilt_eq] at hprob
      refine hprob.trans (Real.exp_le_exp.mpr ?_)
      have hlog2 := five_eighths_le_log_two
      have hhp : 0 ≤ (h : ℝ) * p := by positivity
      nlinarith
    have hsum : (∑ u : Fin n, pmfProb μ {E | 2 * (h : ℝ) * p <
        ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ)}) ≤
        (n : ℝ) * Real.exp (-16 * Real.log (n : ℝ)) := by
      calc
        _ ≤ ∑ _u : Fin n, Real.exp (-16 * Real.log (n : ℝ)) := Finset.sum_le_sum fun u _ ↦ hterm u
        _ = (n : ℝ) * Real.exp (-16 * Real.log (n : ℝ)) := by simp
    refine (hunion.trans hsum).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have heq : (n : ℝ) * Real.exp (-16 * Real.log (n : ℝ)) = Real.exp (-15 * Real.log (n : ℝ)) := by
      have hn_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      calc
        (n : ℝ) * Real.exp (-16 * Real.log (n : ℝ))
            = Real.exp (Real.log (n : ℝ)) * Real.exp (-16 * Real.log (n : ℝ)) := by rw [← hn_exp]
        _ = Real.exp (Real.log (n : ℝ) + -16 * Real.log (n : ℝ)) := (Real.exp_add _ _).symm
        _ = Real.exp (-15 * Real.log (n : ℝ)) := by congr 1; ring
    rw [heq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg2
  -- Bad event 2: some `W` with `|W| ≥ 3h/4` has `> 64 / p` vertices with `deg_W(u) < h p / 4`.
  let bad2 : Set (Fin n × Fin h → Bool) :=
    {E | ∃ W : Finset (Fin h), (3 : ℝ) / 4 * (h : ℝ) ≤ (W.card : ℝ) ∧
      64 / p < ((Finset.univ.filter fun u : Fin n ↦
        ((W.filter fun w ↦ E (u, w) = true).card : ℝ) < (h : ℝ) * p / 4).card : ℝ)}
  have hbad2 : pmfProb μ bad2 ≤ 1 / 4 := by
    set m : ℕ := ⌈64 / p⌉₊
    by_cases hmn : n < m
    · have hn_lt : (n : ℝ) < 64 / p := Nat.lt_ceil.mp hmn
      have hempty : bad2 = ∅ := by
        ext E
        simp only [bad2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨W, _, hgt⟩
        have hle : ((Finset.univ.filter fun u : Fin n ↦
            ((W.filter fun w ↦ E (u, w) = true).card : ℝ) < (h : ℝ) * p / 4).card : ℝ) ≤
            (n : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        linarith
      rw [hempty, pmfProb_empty]; norm_num
    · push Not at hmn
      have hm_ge : 64 / p ≤ (m : ℝ) := Nat.le_ceil _
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
        intro hm0; have : (m : ℝ) = 0 := by exact_mod_cast hm0
        have : (0 : ℝ) < 64 / p := by positivity
        linarith)
      let Wset : Finset (Finset (Fin h)) :=
        Finset.univ.filter fun W : Finset (Fin h) ↦ (3 : ℝ) / 4 * (h : ℝ) ≤ (W.card : ℝ)
      let Uset : Finset (Finset (Fin n)) := Finset.powersetCard m Finset.univ
      let pairs := Uset ×ˢ Wset
      have hsub : bad2 ⊆ ⋃ uw ∈ pairs,
          {E | (((uw.1 ×ˢ uw.2).filter fun e ↦ E e = true).card : ℝ) <
            (m : ℝ) * ((h : ℝ) * p / 4)} := by
        rintro E ⟨W, hW, hgt⟩
        set badU := Finset.univ.filter fun u : Fin n ↦
          ((W.filter fun w ↦ E (u, w) = true).card : ℝ) < (h : ℝ) * p / 4
        have hm_le : m ≤ badU.card := Nat.ceil_le.mpr hgt.le
        obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hm_le
        refine Set.mem_biUnion (x := (U, W)) (Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩) ?_
        have hsum_eq : (((U ×ˢ W).filter fun e ↦ E e = true).card : ℝ) =
            ∑ u ∈ U, ((W.filter fun w ↦ E (u, w) = true).card : ℝ) := by
          have hnat : ((U ×ˢ W).filter fun e ↦ E e = true).card =
              ∑ u ∈ U, (W.filter fun w ↦ E (u, w) = true).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact_mod_cast hnat
        change (((U ×ˢ W).filter fun e ↦ E e = true).card : ℝ) < (m : ℝ) * ((h : ℝ) * p / 4)
        rw [hsum_eq]
        have hlt_each : ∀ u ∈ U, ((W.filter fun w ↦ E (u, w) = true).card : ℝ) <
            (h : ℝ) * p / 4 := fun u hu ↦ (Finset.mem_filter.mp (hUsub hu)).2
        have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
        calc
          ∑ u ∈ U, ((W.filter fun w ↦ E (u, w) = true).card : ℝ)
              < ∑ _u ∈ U, ((h : ℝ) * p / 4) := Finset.sum_lt_sum_of_nonempty hU_ne hlt_each
          _ = (m : ℝ) * ((h : ℝ) * p / 4) := by simp [hUcard]
      have hprob_le : pmfProb μ bad2 ≤
          ∑ uw ∈ pairs, pmfProb μ
            {E | (((uw.1 ×ˢ uw.2).filter fun e ↦ E e = true).card : ℝ) <
              (m : ℝ) * ((h : ℝ) * p / 4)} :=
        (pmfProb_mono μ hsub).trans (pmfProb_biUnion_le μ pairs _)
      have heach : ∀ uw ∈ pairs,
          pmfProb μ {E | (((uw.1 ×ˢ uw.2).filter fun e ↦ E e = true).card : ℝ) <
            (m : ℝ) * ((h : ℝ) * p / 4)} ≤
          Real.exp (-(7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p) := by
        intro uw huw
        rw [Finset.mem_product] at huw
        have hUcard : uw.1.card = m := (Finset.mem_powersetCard.mp huw.1).2
        have hWcard : (3 : ℝ) / 4 * (h : ℝ) ≤ (uw.2.card : ℝ) := (Finset.mem_filter.mp huw.2).2
        have hb := pmfProb_bernoulli_sum_lt p hp0.le hp1 (uw.1 ×ˢ uw.2)
          ((m : ℝ) * ((h : ℝ) * p / 4))
        refine hb.trans (Real.exp_le_exp.mpr ?_)
        have hcard_prod : ((uw.1 ×ˢ uw.2).card : ℝ) = (m : ℝ) * (uw.2.card : ℝ) := by
          rw [Finset.card_product, hUcard, Nat.cast_mul]
        rw [hcard_prod]
        have hmp : 0 ≤ (m : ℝ) * p := by positivity
        nlinarith
      have hsum_le : pmfProb μ bad2 ≤
          (pairs.card : ℝ) * Real.exp (-(7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p) := by
        calc
          pmfProb μ bad2 ≤ ∑ _uw ∈ pairs, Real.exp (-(7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p) :=
            hprob_le.trans (Finset.sum_le_sum heach)
          _ = (pairs.card : ℝ) * Real.exp (-(7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p) := by simp
      have hcard_pairs : (pairs.card : ℝ) ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ) + (h : ℝ)) := by
        have hU_le : Uset.card ≤ n ^ m := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n m
        have hW_le : Wset.card ≤ 2 ^ h := by
          calc
            Wset.card ≤ (Finset.univ : Finset (Finset (Fin h))).card := Finset.card_filter_le _ _
            _ = 2 ^ h := by simp
        have hp_nat : pairs.card ≤ n ^ m * 2 ^ h := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul hU_le hW_le
        have hp_r : (pairs.card : ℝ) ≤ (n : ℝ) ^ m * (2 : ℝ) ^ h := by exact_mod_cast hp_nat
        have hn_pow : (n : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < n)]
        have h2_pow : (2 : ℝ) ^ h ≤ Real.exp (h : ℝ) := by
          rw [show (h : ℝ) = (h : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) h
        calc
          (pairs.card : ℝ) ≤ (n : ℝ) ^ m * (2 : ℝ) ^ h := hp_r
          _ ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ)) * Real.exp (h : ℝ) := by
                rw [hn_pow]
                exact mul_le_mul_of_nonneg_left h2_pow (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * Real.log (n : ℝ) + (h : ℝ)) := (Real.exp_add _ _).symm
      refine hsum_le.trans ?_
      calc
        (pairs.card : ℝ) * Real.exp (-(7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p)
            ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ) + (h : ℝ)) *
                Real.exp (-(7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p) :=
              mul_le_mul_of_nonneg_right hcard_pairs (Real.exp_pos _).le
        _ = Real.exp ((m : ℝ) * Real.log (n : ℝ) + (h : ℝ) -
              (7 / 32 : ℝ) * (m : ℝ) * (h : ℝ) * p) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-2) := by
              apply Real.exp_le_exp.mpr
              have hmh1 : 64 * (h : ℝ) ≤ (m : ℝ) * (h : ℝ) * p := by
                have h1 : 64 ≤ (m : ℝ) * p := (div_le_iff₀ hp0).mp hm_ge
                have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) h)
                linarith
              have hmh2 : 64 * (m : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) * (h : ℝ) * p := by
                have h2 := mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg (α := ℝ) m)
                linarith
              have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              nlinarith
        _ ≤ 1 / 4 := hexp_neg2
  have hbad_union : pmfProb μ (bad1 ∪ bad2) < 1 := by
    have h1 := pmfProb_union_le μ bad1 bad2
    linarith
  have hnot_all : ¬ ∀ E, E ∈ bad1 ∪ bad2 := by
    intro hall
    have huniv : bad1 ∪ bad2 = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, pmfProb_eq_expect] at hbad_union
    simp only [Set.mem_univ, ↓reduceIte, pmfExpect_const] at hbad_union
    linarith
  push Not at hnot_all
  rcases hnot_all with ⟨E, hnot⟩
  simp only [Set.mem_union, not_or] at hnot
  refine ⟨E, ?_, ?_⟩
  · intro u
    by_contra hlt
    push Not at hlt
    exact hnot.1 ⟨u, hlt⟩
  · intro W hW
    by_contra hlt
    push Not at hlt
    exact hnot.2 ⟨W, hW, hlt⟩

/-! ### Step 2: General stopped-process helpers for `indepNbrGreedyHigh` (`t = 1`) -/

/-- Upper-tail probability from `pmfExpect_exp_pos_runStepSum_le_one`: if `runStepComp ≤ c`
everywhere, then `Pr[runStepSum ≥ t] ≤ exp(-(t - (e - 1) c))`. -/
theorem pmfProb_runStepSum_ge_le_exp {σ : Type*} {m : ℕ} {β : Fin m → Type*}
    [∀ i, Fintype (β i)]
    (p : ∀ i, PMF (β i)) (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ)
    (h01 : ∀ i s x, val i s x = 0 ∨ val i s x = 1) (s : σ)
    {c t : ℝ} (hcomp : ∀ ω, runStepComp p upd val s ω ≤ c) :
    pmfProb (pi p) {ω | t ≤ runStepSum upd val s ω} ≤
      Real.exp (-(t - (Real.exp 1 - 1) * c)) := by
  classical
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmgf := pmfExpect_exp_pos_runStepSum_le_one p upd val h01 s
  have hmarkov : Real.exp (t - (Real.exp 1 - 1) * c) *
      pmfProb (pi p) {ω | t ≤ runStepSum upd val s ω} ≤
      pmfExpect (pi p) (fun ω ↦
        Real.exp (runStepSum upd val s ω - (Real.exp 1 - 1) * runStepComp p upd val s ω)) := by
    rw [pmfProb_eq_expect, ← pmfExpect_smul]
    refine pmfExpect_mono (pi p) fun ω ↦ ?_
    split_ifs with h
    · rw [mul_one]
      have ht : t ≤ runStepSum upd val s ω := h
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (hcomp ω) he1
      linarith
    · rw [mul_zero]; exact (Real.exp_pos _).le
  have h1 := hmarkov.trans hmgf
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(t - (Real.exp 1 - 1) * c))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at h2
  exact h2

/-- Relating `runStepSum` and `runStepComp` of a general step functional `val` on the `highStepUpd`
trajectory (with `t = 1`) to a direct `Finset` sum over steps `i < m` (with `m ≤ k * n`). -/
theorem high_runStep_eq_sum {n k : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (m : ℕ) (hm : m ≤ k * n)
    (val : ∀ _ : Fin m, GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → ℝ)
    (ω : HighTape n k 1) :
    let p : Fin m → PMF (Fin 1 → Equiv.Perm (Fin n)) :=
      fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
    let upd : ∀ _ : Fin m, GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → GreedyState n :=
      fun i ↦ highStepUpd (k := k) hn G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩
    let ω' : Fin m → (Fin 1 → Equiv.Perm (Fin n)) :=
      fun i ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩
    runStepSum upd val (GreedyState.init n) ω' =
      ∑ i : Fin m, val i (highStateAt hn G ω i.1 (le_trans i.isLt.le hm)) (ω' i) ∧
    runStepComp p upd val (GreedyState.init n) ω' =
      ∑ i : Fin m, pmfExpect (p i) (val i (highStateAt hn G ω i.1 (le_trans i.isLt.le hm))) := by
  have hgen : ∀ (d : ℕ) (hd : d ≤ m) (st : GreedyState n),
      st = highStateAt hn G ω (m - d) (by omega) →
      (runStepSum
        (fun i : Fin d ↦ highStepUpd (k := k) hn G ⟨m - d + i.1, by have := i.isLt; omega⟩)
        (fun i : Fin d ↦ val ⟨m - d + i.1, by have := i.isLt; omega⟩)
        st (fun i : Fin d ↦ ω ⟨m - d + i.1, by have := i.isLt; omega⟩) =
        ∑ i : Fin d, val ⟨m - d + i.1, by have := i.isLt; omega⟩
          (highStateAt hn G ω (m - d + i.1) (by have := i.isLt; omega))
          (ω ⟨m - d + i.1, by have := i.isLt; omega⟩)) ∧
      (runStepComp
        (fun _ : Fin d ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun i : Fin d ↦ highStepUpd (k := k) hn G ⟨m - d + i.1, by have := i.isLt; omega⟩)
        (fun i : Fin d ↦ val ⟨m - d + i.1, by have := i.isLt; omega⟩)
        st (fun i : Fin d ↦ ω ⟨m - d + i.1, by have := i.isLt; omega⟩) =
        ∑ i : Fin d, pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (val ⟨m - d + i.1, by have := i.isLt; omega⟩
            (highStateAt hn G ω (m - d + i.1) (by have := i.isLt; omega)))) := by
    intro d
    induction d with
    | zero =>
      intro _ _ _
      rw [runStepSum_zero, runStepComp_zero]; simp
    | succ d ih =>
      intro hd st hst
      set j := m - (d + 1)
      have hnext : highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) =
          highStateAt hn G ω (m - d) (by omega) := by
        have hstep : highStateAt hn G ω (j + 1) (by omega) =
            highStateAt hn G ω (m - d) (by omega) := by congr 1; omega
        rw [← hstep, highStateAt_succ, hst]
      have hih := ih (by omega) _ hnext
      have hidx : ∀ i : Fin d, (⟨j + i.succ.1, by have := i.isLt; omega⟩ : Fin m) =
          ⟨m - d + i.1, by have := i.isLt; omega⟩ := fun i ↦ Fin.ext (by simp; omega)
      have hcast_sum : ∀ (f₁ f₂ : Fin d → Fin m), (∀ i, f₁ i = f₂ i) →
          ∀ s₀,
          runStepSum
            (fun i ↦ highStepUpd (k := k) hn G ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩)
            (fun i ↦ val (f₁ i)) s₀
            (fun i ↦ ω ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩) =
          runStepSum
            (fun i ↦ highStepUpd (k := k) hn G ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩)
            (fun i ↦ val (f₂ i)) s₀
            (fun i ↦ ω ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩) := by
        intro f₁ f₂ hf s₀; have : f₁ = f₂ := funext hf; subst this; rfl
      have hcast_comp : ∀ (f₁ f₂ : Fin d → Fin m), (∀ i, f₁ i = f₂ i) →
          ∀ s₀,
          runStepComp
            (fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
            (fun i ↦ highStepUpd (k := k) hn G ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩)
            (fun i ↦ val (f₁ i)) s₀
            (fun i ↦ ω ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩) =
          runStepComp
            (fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
            (fun i ↦ highStepUpd (k := k) hn G ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩)
            (fun i ↦ val (f₂ i)) s₀
            (fun i ↦ ω ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩) := by
        intro f₁ f₂ hf s₀; have : f₁ = f₂ := funext hf; subst this; rfl
      have hst0 : highStepUpd (k := k) hn G ⟨j + (0 : Fin (d + 1)).1, by omega⟩ st
            (ω ⟨j + (0 : Fin (d + 1)).1, by omega⟩) =
          highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) := by
        simp only [Fin.val_zero, Nat.add_zero]
      constructor
      · rw [runStepSum_succ, Fin.sum_univ_succ]
        congr 1
        · simp only [Fin.val_zero, Nat.add_zero]
          rw [hst]
        · rw [hcast_sum (fun i ↦ ⟨j + i.succ.1, by have := i.isLt; omega⟩)
            (fun i ↦ ⟨m - d + i.1, by have := i.isLt; omega⟩) hidx]
          rw [hst0, hih.1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfeq : ∀ (a b : Fin m), a = b →
              val a (highStateAt hn G ω a.1 (le_trans a.isLt.le hm))
                (ω ⟨a.1, lt_of_lt_of_le a.isLt hm⟩) =
              val b (highStateAt hn G ω b.1 (le_trans b.isLt.le hm))
                (ω ⟨b.1, lt_of_lt_of_le b.isLt hm⟩) := by rintro a _ rfl; rfl
          exact (hfeq _ _ (hidx i)).symm
      · rw [runStepComp_succ, Fin.sum_univ_succ]
        congr 1
        · simp only [Fin.val_zero, Nat.add_zero]
          rw [hst]
        · rw [hcast_comp (fun i ↦ ⟨j + i.succ.1, by have := i.isLt; omega⟩)
            (fun i ↦ ⟨m - d + i.1, by have := i.isLt; omega⟩) hidx]
          rw [hst0, hih.2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfeq : ∀ (a b : Fin m), a = b →
              pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
                (val a (highStateAt hn G ω a.1 (le_trans a.isLt.le hm))) =
              pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
                (val b (highStateAt hn G ω b.1 (le_trans b.isLt.le hm))) := by
            rintro a _ rfl; rfl
          exact (hfeq _ _ (hidx i)).symm
  have h := hgen m le_rfl (GreedyState.init n) (by
    simpa using (highStateAt_zero hn G ω (Nat.zero_le _)).symm)
  have hidx0 : ∀ i : Fin m, (⟨m - m + i.1, by have := i.isLt; omega⟩ : Fin m) = i :=
    fun i ↦ Fin.ext (by simp)
  have hcast_sum0 : ∀ (f₁ f₂ : Fin m → Fin m), (∀ i, f₁ i = f₂ i) →
      runStepSum
        (fun i ↦ highStepUpd (k := k) hn G ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩)
        (fun i ↦ val (f₁ i)) (GreedyState.init n)
        (fun i ↦ ω ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩) =
      runStepSum
        (fun i ↦ highStepUpd (k := k) hn G ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩)
        (fun i ↦ val (f₂ i)) (GreedyState.init n)
        (fun i ↦ ω ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩) := by
    intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
  have hcast_comp0 : ∀ (f₁ f₂ : Fin m → Fin m), (∀ i, f₁ i = f₂ i) →
      runStepComp
        (fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun i ↦ highStepUpd (k := k) hn G ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩)
        (fun i ↦ val (f₁ i)) (GreedyState.init n)
        (fun i ↦ ω ⟨(f₁ i).1, lt_of_lt_of_le (f₁ i).isLt hm⟩) =
      runStepComp
        (fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun i ↦ highStepUpd (k := k) hn G ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩)
        (fun i ↦ val (f₂ i)) (GreedyState.init n)
        (fun i ↦ ω ⟨(f₂ i).1, lt_of_lt_of_le (f₂ i).isLt hm⟩) := by
    intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
  constructor
  · rw [hcast_sum0 _ id hidx0] at h
    refine h.1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hfeq : ∀ (a b : Fin m), a = b →
        val a (highStateAt hn G ω a.1 (le_trans a.isLt.le hm))
          (ω ⟨a.1, lt_of_lt_of_le a.isLt hm⟩) =
        val b (highStateAt hn G ω b.1 (le_trans b.isLt.le hm))
          (ω ⟨b.1, lt_of_lt_of_le b.isLt hm⟩) := by rintro a _ rfl; rfl
    exact hfeq _ _ (hidx0 i)
  · rw [hcast_comp0 _ id hidx0] at h
    refine h.2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hfeq : ∀ (a b : Fin m), a = b →
        pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (val a (highStateAt hn G ω a.1 (le_trans a.isLt.le hm))) =
        pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (val b (highStateAt hn G ω b.1 (le_trans b.isLt.le hm))) := by rintro a _ rfl; rfl
    exact hfeq _ _ (hidx0 i)

/-- Every right vertex `v` removed from `R` by step `m` (i.e. `v ∉ (highStateAt ... m).R`) must
have been sampled at some earlier step `i < m` (with `t = 1`) by an active left vertex. -/
theorem highStateAt_notMem_R_imp_sampled {n k : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k 1) :
    ∀ (m : ℕ) (hm : m ≤ k * n) (v : Fin n),
      v ∉ (highStateAt hn G ω m hm).R →
      ∃ i : Fin m,
        let st := highStateAt hn G ω i.1 (le_trans i.isLt.le hm)
        let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        u ∈ st.L ∧ sampleNbr G st.Rstart u (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) = some v
  | 0, hm, v, hv => by
      rw [highStateAt_zero, GreedyState.init_R] at hv
      exact absurd (Finset.mem_univ v) hv
  | m + 1, hm, v, hv => by
      by_cases hvm : v ∈ (highStateAt hn G ω m (by omega)).R
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
        rw [highStateAt_succ, highStepUpd_eq] at hv
        dsimp only at hv
        set st := highStateAt hn G ω m (by omega)
        set u : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
        by_cases huL : u ∈ st.L
        · simp only [huL, ↓reduceIte] at hv
          cases hfa : firstAvail st.R
              (fun a : Fin 1 ↦ sampleNbr G st.Rstart u (ω ⟨m, hm⟩ a)) with
          | none =>
            simp only [hfa] at hv
            split_ifs at hv <;> exact absurd hvm hv
          | some w =>
            simp only [hfa] at hv
            have hvw : v = w := by
              split_ifs at hv
              · by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, hvm⟩)
              · by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, hvm⟩)
            subst hvw
            have hmem := firstAvail_eq_some_spec hfa
            obtain ⟨a, ha⟩ := hmem.2
            have ha0 : a = 0 := Subsingleton.elim a 0
            subst ha0
            exact ⟨huL, ha⟩
        · simp only [huL, ↓reduceIte] at hv
          split_ifs at hv <;> exact absurd hvm hv
      · obtain ⟨i, hi⟩ := highStateAt_notMem_R_imp_sampled hn G ω m (by omega) v hvm
        exact ⟨⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

/-- For any right set `S`, the number of right vertices in `S` removed from `R` by step `m` is at
most the number of steps in which some active left vertex samples a neighbour in `S`. -/
theorem card_removed_le_sample_sum {n k : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k 1) (m : ℕ) (hm : m ≤ k * n) (S : Finset (Fin n)) :
    ((S \ (highStateAt hn G ω m hm).R).card : ℝ) ≤
      ∑ i : Fin m,
        let st := highStateAt hn G ω i.1 (le_trans i.isLt.le hm)
        let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        if u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) =
            some v then (1 : ℝ) else 0 := by
  classical
  have hnat : (S \ (highStateAt hn G ω m hm).R).card ≤
      (Finset.univ.filter fun i : Fin m ↦
        let st := highStateAt hn G ω i.1 (le_trans i.isLt.le hm)
        let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) =
          some v).card := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [highStateAt_zero, GreedyState.init_R]
      have : S \ Finset.univ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ S)
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let hitSet := Finset.univ.filter fun i : Fin m ↦
        let st := highStateAt hn G ω i.1 (le_trans i.isLt.le hm)
        let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        u ∈ st.L ∧ ∃ v ∈ S,
          sampleNbr G st.Rstart u (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) = some v
      have hmap : ∀ v ∈ S \ (highStateAt hn G ω m hm).R,
          ∃ i ∈ hitSet,
            sampleNbr G (highStateAt hn G ω i.1 (le_trans i.isLt.le hm)).Rstart
              ⟨i.1 % n, Nat.mod_lt i.1 hn⟩ (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) = some v := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        obtain ⟨i, huL, hsn⟩ := highStateAt_notMem_R_imp_sampled hn G ω m hm v hv.2
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huL, v, hv.1, hsn⟩, hsn⟩
      let f : Fin n → Fin m := fun v ↦
        if hv : v ∈ S \ (highStateAt hn G ω m hm).R then (hmap v hv).choose else ⟨0, hm_pos⟩
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro v hv
        rw [Finset.mem_coe] at hv
        simp only [Finset.mem_coe, f, hv, ↓reduceDIte]
        exact (hmap v hv).choose_spec.1
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe] at hv₁ hv₂
        simp only [f, hv₁, hv₂, ↓reduceDIte] at heq
        have h1 := (hmap v₁ hv₁).choose_spec.2
        have h2 := (hmap v₂ hv₂).choose_spec.2
        rw [heq] at h1
        rw [h1] at h2
        exact Option.some.inj h2
  have hsum : (∑ i : Fin m,
      let st := highStateAt hn G ω i.1 (le_trans i.isLt.le hm)
      let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
      if u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) =
          some v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin m ↦
        let st := highStateAt hn G ω i.1 (le_trans i.isLt.le hm)
        let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u (ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ 0) =
          some v).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  exact_mod_cast hnat

/-- Restriction of a `pi` expectation on `Fin N` to a prefix `Fin m` (`m ≤ N`) when the
function only depends on the first `m` coordinates. -/
theorem pmfExpect_pi_prefix {N : ℕ} {β : Type*} [Fintype β]
    (p : PMF β) (m : ℕ) (hm : m ≤ N) (g : (Fin m → β) → ℝ) :
    pmfExpect (pi fun _ : Fin N ↦ p)
      (fun ω ↦ g fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
    pmfExpect (pi fun _ : Fin m ↦ p) g := by
  have heq : N = m + (N - m) := by omega
  revert hm g heq
  generalize hdiff : N - m = d
  intro hm g heq
  subst heq
  let e : (Fin (m + d) → β) ≃ (Fin m → β) × (Fin d → β) :=
    { toFun := fun ω ↦ (fun i ↦ ω (Fin.castAdd d i), fun j ↦ ω (Fin.natAdd m j))
      invFun := fun p' i ↦ if hi : i.1 < m then p'.1 ⟨i.1, hi⟩ else p'.2 ⟨i.1 - m, by omega⟩
      left_inv := fun ω ↦ by
        funext i
        by_cases hi : i.1 < m
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨a, b⟩ ↦ by
        ext i
        · simp [i.isLt]
        · have : ¬ (m + i.1 < m) := by omega
          simp [this] }
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpi : ∀ b : Fin d → β,
      ((pi fun _ : Fin (m + d) ↦ p) (e.symm (a, b))).toReal =
      ((pi fun _ : Fin m ↦ p) a).toReal * ((pi fun _ : Fin d ↦ p) b).toReal := by
    intro b
    simp only [pi_apply, ENNReal.toReal_prod]
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [e, i.isLt]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have : ¬ (m + j.1 < m) := by omega
      simp [e, this]
  have hg_eq : ∀ b : Fin d → β,
      g (fun i : Fin m ↦ e.symm (a, b) ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) = g a := by
    intro b; congr 1; funext i; simp [e, i.isLt]
  simp_rw [hpi, hg_eq, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum1 : (∑ b : Fin d → β, ((pi fun _ : Fin d ↦ p) b).toReal) = 1 := by
    have := pmfExpect_const (pi fun _ : Fin d ↦ p) (1 : ℝ)
    rw [pmfExpect_eq_sum] at this
    simpa using this
  rw [hsum1, one_mul]

/-- Prefix probability identity matching `pmfExpect_pi_prefix`. -/
theorem pmfProb_pi_prefix {N : ℕ} {β : Type*} [Finite β]
    (p : PMF β) (m : ℕ) (hm : m ≤ N) (E : Set (Fin m → β)) :
    pmfProb (pi fun _ : Fin N ↦ p)
      {ω | (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) ∈ E} =
    pmfProb (pi fun _ : Fin m ↦ p) E := by
  classical
  have _ : Fintype β := Fintype.ofFinite β
  rw [pmfProb_eq_expect, pmfProb_eq_expect]
  exact pmfExpect_pi_prefix p m hm (fun ω' ↦ if ω' ∈ E then (1 : ℝ) else 0)

end Papers.arxiv_2610_18777
