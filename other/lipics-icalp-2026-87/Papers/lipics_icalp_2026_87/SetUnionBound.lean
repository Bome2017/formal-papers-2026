module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Gillat Kol, Raghuvansh R.
   Saxena, and Zhijun Zhang, "White-Box Adversarial Streaming Lower Bounds Beyond Two-Party
   Communication", lipics-icalp-2026-87, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_87.SetUnionAdv
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set-Union Lower Bound (Lemma 11)

This module proves Lemma 11 from Section 4 of `lipics-icalp-2026-87` via the hybrid adversary
reduction over `SetUnionAdv.lean` and the repaired hypergeometric tail bounds from
`HypergeometricTail.lean`.

## Main results

* `Papers.lipics_icalp_2026_87.setUnion_hybrid_bound`: general hybrid reduction showing any
  `(k' + 1)`-party white-box protocol solving `SU_{k'+1,n,t,w}` with communication `C` and
  probability `δ` satisfies `2 * δ - 1 ≤ k' * 2 ^ C * ε`, where `ε` bounds the hypergeometric tail.
* `Papers.lipics_icalp_2026_87.lemma_11_lt_half`: Lemma 11 under `w < 1 / 2` and `2 * k * t ≤ n`.
* `Papers.lipics_icalp_2026_87.lemma_11_slack`: Lemma 11 under `2 * k * t ≤ (1 - w) * n`.
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset
open scoped ENNReal

private lemma sum_tsum_eq_tsum_sum {α β : Type*} [Fintype α] (f : α → β → ℝ)
    (hf : ∀ a, Summable (f a)) :
    (∑ a : α, ∑' b : β, f a b) = ∑' b : β, ∑ a : α, f a b := by
  classical
  have haux : ∀ s : Finset α, (∑ a ∈ s, ∑' b, f a b) = ∑' b, ∑ a ∈ s, f a b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← (hf a).tsum_add (summable_sum fun x _ => hf x)]
      refine tsum_congr fun b => by rw [Finset.sum_insert ha]
  exact haux Finset.univ

private lemma hybrid_step_rec {n t C : ℕ} (ht : t ≤ n) (w ε : ℝ) (hw1 : w ≤ 1) (hε0 : 0 ≤ ε) :
    ∀ (e rem : ℕ) (π : WhiteBoxProtocol (rem + e) (fun _ => ↥(kSubsets n t)) Bool)
      (_ : π.CommLE C)
      (_ : (rem + 2) * t ≤ n)
      (_ : ∀ X' : Finset (Fin n), X'.card ≤ (rem + 1) * t →
        (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) /
          (n.choose t : ℝ) ≤ ε)
      (mOf : ↥(kSubsets n t) → π.Msg)
      (dOf : ↥(kSubsets n t) →
        DetWhiteBoxAdversary (rem + e) (fun _ => ↥(kSubsets n t)) π.Rand)
      (_ : ∀ x₀ : ↥(kSubsets n t), ∀ x ∈ (advInputs π.rand (dOf x₀).toRand).support,
        (∀ p : Fin (rem + e + 1), p.val ≤ e → x p = x₀) ∧
        (t : ℝ) + (rem : ℝ) * (t : ℝ) * w ≤
          ((Finset.univ.biUnion fun p => (x p).1).card : ℝ)),
    ∃ nextAdv : ↥(kSubsets n t) →
        WhiteBoxAdversary (rem + e) (fun _ => ↥(kSubsets n t)) π.Rand,
      (∀ x₀ : ↥(kSubsets n t), ∀ x ∈ (advInputs π.rand (nextAdv x₀)).support,
        (∀ p : Fin (rem + e + 1), p.val < e → x p = x₀) ∧
        (t : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) * w ≤
          ((x₀.1 ∪ Finset.univ.biUnion fun p => (x p).1).card : ℝ)) ∧
      ∑ x₀ : ↥(kSubsets n t), yesProb (protoWithInit π (mOf x₀)) (dOf x₀).toRand ≤
        ∑ x₀ : ↥(kSubsets n t), yesProb (protoWithInit π (mOf x₀)) (nextAdv x₀) +
          (n.choose t : ℝ) * (2 : ℝ) ^ C * ε
  | 0, rem, π, hComm, hRem_n, hTail_rem, mOf, dOf, hSpec => by
    classical
    obtain ⟨enc, henc⟩ := hComm
    let _ : Finite π.Msg := Finite.of_injective enc henc
    let _ : Fintype π.Msg := Fintype.ofFinite π.Msg
    let T : ℝ := (t : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) * w
    have hU (x₀ : ↥(kSubsets n t)) : x₀.1.card + (rem + 1) * t ≤ n := by
      rw [(mem_powersetCard.mp x₀.2).2]
      nlinarith
    have hU_lower (x₀ : ↥(kSubsets n t)) :
        T ≤ (x₀.1.card : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) := by
      rw [(mem_powersetCard.mp x₀.2).2]
      dsimp only [T]
      have hnn : (0 : ℝ) ≤ ((rem + 1 : ℕ) : ℝ) * (t : ℝ) := by positivity
      nlinarith
    let cand (σ : FiberPerm mOf) (x₀ : ↥(kSubsets n t)) :
        WhiteBoxAdversary rem (fun _ => ↥(kSubsets n t)) π.Rand :=
      coupledTailDet T rem x₀.1 (hU x₀) (hU_lower x₀) (dOf (σ.1 x₀))
    let fσ (σ : FiberPerm mOf) : ℝ :=
      ∑ x₀ : ↥(kSubsets n t), yesProb (protoWithInit π (mOf x₀)) (cand σ x₀)
    have hchoose_pos : (0 : ℝ) < (n.choose t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by nlinarith : t ≤ n)
    have hcard_perm_pos : (0 : ℝ) < Fintype.card (FiberPerm mOf) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (fiberPerm_nonempty mOf)
    have hterm_le (σ : FiberPerm mOf) (y : ↥(kSubsets n t)) :
        yesProb (protoWithInit π (mOf y)) (dOf y).toRand -
          yesProb (protoWithInit π (mOf (σ.1.symm y))) (cand σ (σ.1.symm y)) ≤
          ((advInputs π.rand (dOf y).toRand).toOuterMeasure
            {x_suf | (((σ.1.symm y).1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < T}
            ).toReal := by
      have hm_eq : mOf (σ.1.symm y) = mOf y := by
        simpa [Equiv.apply_symm_apply] using (σ.2 (σ.1.symm y)).symm
      have hy_eq : σ.1 (σ.1.symm y) = y := σ.1.apply_symm_apply y
      have hsub := yesProb_sub_coupledTailDet_le T rem
        (protoWithInit π (mOf (σ.1.symm y))) (σ.1.symm y).1 (hU (σ.1.symm y))
        (hU_lower (σ.1.symm y)) (dOf (σ.1 (σ.1.symm y)))
      dsimp only [cand]
      rw [hy_eq, hm_eq] at hsub ⊢
      refine hsub.trans_eq ?_
      congr 1
      have hfst : ((protoWithInit π (mOf y)).run (dOf y).toRand).map Prod.fst =
          advInputs π.rand (dOf y).toRand := by
        have h := run_map_fst_eq_advInputs (protoWithInit π (mOf y)) (dOf y).toRand
        exact h
      rw [← hfst, PMF.toOuterMeasure_map_apply]
      rfl
    have havg :
        (∑ σ : FiberPerm mOf,
          (∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σ)) /
          (Fintype.card (FiberPerm mOf) : ℝ) ≤
          (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε := by
      have hreidx (σ : FiberPerm mOf) :
          fσ σ = ∑ y : ↥(kSubsets n t),
            yesProb (protoWithInit π (mOf (σ.1.symm y))) (cand σ (σ.1.symm y)) := by
        simpa [fσ] using (Fintype.sum_equiv σ.1.symm _ _ fun _ => rfl).symm
      have hsum_diff (σ : FiberPerm mOf) :
          ∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σ ≤
            ∑ y : ↥(kSubsets n t),
              ((advInputs π.rand (dOf y).toRand).toOuterMeasure
                {x_suf | (((σ.1.symm y).1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                  T}).toReal := by
        rw [hreidx σ, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun y _ => hterm_le σ y
      have houter_le (b y : ↥(kSubsets n t))
          (hx_suf : ∀ x ∈ (advInputs π.rand (dOf y).toRand).support,
            (t : ℝ) + (rem : ℝ) * (t : ℝ) * w ≤
              ((Finset.univ.biUnion fun p => (x p).1).card : ℝ)) :
          ((advInputs π.rand (dOf y).toRand).toOuterMeasure
            {x_suf | ((b.1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < T}).toReal ≤
            ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
              (advInputs π.rand (dOf y).toRand x_suf).toReal *
                (if ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < (t : ℝ) * w
                  then (1 : ℝ) else 0) := by
        let μ := advInputs π.rand (dOf y).toRand
        rw [PMF.toOuterMeasure_apply, tsum_fintype]
        have htop : ∀ x_suf,
            ({x_suf | ((b.1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < T}
              : Set _).indicator (⇑μ) x_suf ≠ ⊤ := fun x_suf => by
          by_cases hx : ((b.1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < T
          · simp [Set.indicator, hx, PMF.apply_ne_top]
          · simp [Set.indicator, hx]
        rw [ENNReal.toReal_sum fun x_suf _ => htop x_suf]
        refine Finset.sum_le_sum fun x_suf _ => ?_
        by_cases hsupp : x_suf ∈ μ.support
        · have hX'_lo := hx_suf x_suf hsupp
          have hcard_un :
              (b.1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card =
                (Finset.univ.biUnion fun q => (x_suf q).1).card +
                  (b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card := by
            rw [union_comm]
            have h1 := card_sdiff_add_card_inter b.1 (Finset.univ.biUnion fun q => (x_suf q).1)
            have h2 := card_union_add_card_inter (Finset.univ.biUnion fun q => (x_suf q).1) b.1
            rw [inter_comm] at h2
            omega
          by_cases hlt : ((b.1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < T
          · have hsdiff : ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                (t : ℝ) * w := by
              have hcard_un_r : ((b.1 ∪ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) =
                  ((Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) +
                    ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) := by
                exact_mod_cast hcard_un
              dsimp only [T] at hlt
              push_cast at hlt
              linarith
            dsimp only [μ]
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, hlt, hsdiff, ↓reduceIte, mul_one]
            exact le_rfl
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hlt, ↓reduceIte,
              ENNReal.toReal_zero]
            split_ifs <;> positivity
        · have h0 : μ x_suf = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
          dsimp only [μ] at h0 ⊢
          simp [Set.indicator_apply, h0]
      let μ (y : ↥(kSubsets n t)) := advInputs π.rand (dOf y).toRand
      have hsum_bound :
          (∑ σ : FiberPerm mOf,
            (∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σ)) /
            (Fintype.card (FiberPerm mOf) : ℝ) ≤
            ∑ y : ↥(kSubsets n t), ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
              (μ y x_suf).toReal *
                ((∑ σ : FiberPerm mOf,
                  (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                      (t : ℝ) * w then (1 : ℝ) else 0)) /
                  (Fintype.card (FiberPerm mOf) : ℝ)) := by
        have hstep1 :
            ∑ σ : FiberPerm mOf,
              (∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σ) ≤
              ∑ σ : FiberPerm mOf, ∑ y : ↥(kSubsets n t),
                ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
                  (μ y x_suf).toReal *
                    (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                        (t : ℝ) * w then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun σ _ => (hsum_diff σ).trans
            (Finset.sum_le_sum fun y _ => houter_le (σ.1.symm y) y fun x hx => (hSpec y x hx).2)
        have hswap :
            (∑ σ : FiberPerm mOf, ∑ y : ↥(kSubsets n t),
              ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
                (μ y x_suf).toReal *
                  (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                      (t : ℝ) * w then (1 : ℝ) else 0)) =
              ∑ y : ↥(kSubsets n t), ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
                (μ y x_suf).toReal *
                  ∑ σ : FiberPerm mOf,
                    (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                        (t : ℝ) * w then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_suf _ => ?_
          rw [Finset.mul_sum]
        calc
          (∑ σ : FiberPerm mOf,
            (∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σ)) /
              (Fintype.card (FiberPerm mOf) : ℝ)
              ≤ (∑ y : ↥(kSubsets n t), ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
                  (μ y x_suf).toReal *
                    ∑ σ : FiberPerm mOf,
                      (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                          (t : ℝ) * w then (1 : ℝ) else 0)) /
                  (Fintype.card (FiberPerm mOf) : ℝ) := by
                gcongr
                exact hstep1.trans_eq hswap
          _ = _ := by
                simp only [Finset.sum_div, mul_div_assoc]
      let invPerm : FiberPerm mOf ≃ FiberPerm mOf :=
        { toFun := fun σ => ⟨σ.1.symm, fun a => by
            simpa [Equiv.apply_symm_apply] using (σ.2 (σ.1.symm a)).symm⟩
          invFun := fun σ => ⟨σ.1.symm, fun a => by
            simpa [Equiv.apply_symm_apply] using (σ.2 (σ.1.symm a)).symm⟩
          left_inv := fun σ => Subtype.ext σ.1.symm_symm
          right_inv := fun σ => Subtype.ext σ.1.symm_symm }
      have hterm_inner (y : ↥(kSubsets n t)) (x_suf : Fin (rem + 1) → ↥(kSubsets n t)) :
          (μ y x_suf).toReal *
            ((∑ σ : FiberPerm mOf,
              (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                  (t : ℝ) * w then (1 : ℝ) else 0)) /
              (Fintype.card (FiberPerm mOf) : ℝ)) ≤
            (μ y x_suf).toReal *
              ((n.choose t : ℝ) * ε /
                ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ)) := by
        by_cases hsupp : x_suf ∈ (μ y).support
        · have hX'_card : (Finset.univ.biUnion fun q => (x_suf q).1).card ≤ (rem + 1) * t := by
            refine (card_biUnion_le).trans ?_
            have hq : ∀ q : Fin (rem + 1), (x_suf q).1.card = t := fun q =>
              (mem_powersetCard.mp (x_suf q).2).2
            rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
          have htail := hTail_rem (Finset.univ.biUnion fun q => (x_suf q).1) hX'_card
          have hinv :
              (∑ σ : FiberPerm mOf,
                (if (((σ.1.symm y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                    (t : ℝ) * w then (1 : ℝ) else 0)) =
                ∑ τ : FiberPerm mOf,
                  (if (((τ.1 y).1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                      (t : ℝ) * w then (1 : ℝ) else 0) :=
            Fintype.sum_equiv invPerm _ _ fun _ => rfl
          rw [hinv, sum_fiberPerm_apply mOf y
            (fun b => if ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < (t : ℝ) * w
              then (1 : ℝ) else 0)]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hsub_card :
              (∑ b ∈ Finset.univ.filter (fun b : ↥(kSubsets n t) => mOf b = mOf y),
                if ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < (t : ℝ) * w
                  then (1 : ℝ) else 0) ≤
                (((kSubsets n t).filter fun S =>
                  ((S \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < (t : ℝ) * w).card :
                  ℝ) := by
            have h1 :
                (∑ b ∈ Finset.univ.filter (fun b : ↥(kSubsets n t) => mOf b = mOf y),
                  if ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) < (t : ℝ) * w
                    then (1 : ℝ) else 0) =
                  ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y ∧
                    ((b.1 \ Finset.univ.biUnion fun q => (x_suf q).1).card : ℝ) <
                      (t : ℝ) * w).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2
              ext b
              simp
            rw [h1]
            exact_mod_cast Finset.card_le_card_of_injOn (fun b : ↥(kSubsets n t) => b.1)
              (fun b hb => by
                have hb' := (mem_filter.mp hb).2
                exact mem_filter.mpr ⟨b.2, hb'.2⟩)
              (fun b₁ _ b₂ _ h => Subtype.ext h)
          refine hsub_card.trans ?_
          rw [div_le_iff₀ hchoose_pos] at htail
          linarith
        · have h0 : μ y x_suf = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
          simp [h0]
      have hμ_sum (y : ↥(kSubsets n t)) :
          ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t), (μ y x_suf).toReal = 1 :=
        Cslib.Probability.PMF.sum_toReal (μ y)
      have hsum_y :
          (∑ y : ↥(kSubsets n t),
            (n.choose t : ℝ) * ε /
              ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ)) ≤
            (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε := by
        have hfact :
            (∑ y : ↥(kSubsets n t),
              (n.choose t : ℝ) * ε /
                ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ)) =
              (n.choose t : ℝ) * ∑ y : ↥(kSubsets n t),
                ε / ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hfact, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (↥(kSubsets n t))))
          (t := (Finset.univ : Finset (↥(kSubsets n t))).image mOf)
          (g := mOf) (fun y _ => mem_image_of_mem mOf (mem_univ y))]
        have hfib (m : π.Msg) (hm : m ∈ (Finset.univ : Finset (↥(kSubsets n t))).image mOf) :
            (∑ y ∈ Finset.univ.filter (fun y => mOf y = m),
              ε / ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ)) =
              ε := by
          obtain ⟨y₀, _, rfl⟩ := mem_image.mp hm
          have hne : (Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y₀).Nonempty :=
            ⟨y₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
          have hpos :
              (0 : ℝ) < (Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y₀).card :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
          have hcon :
              ∑ y ∈ Finset.univ.filter (fun y => mOf y = mOf y₀),
                ε / ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ) =
                ∑ _y ∈ Finset.univ.filter (fun y => mOf y = mOf y₀),
                  ε / ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y₀).card :
                    ℝ) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [(mem_filter.mp hy).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul]
          field_simp
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hε0
        exact_mod_cast Finset.card_le_univ _
      refine hsum_bound.trans ?_
      refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x_suf _ =>
        hterm_inner y x_suf).trans ?_
      have hcol : ∀ y : ↥(kSubsets n t),
          ∑ x_suf : Fin (rem + 1) → ↥(kSubsets n t),
            (μ y x_suf).toReal *
              ((n.choose t : ℝ) * ε /
                ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ)) =
            (n.choose t : ℝ) * ε /
              ((Finset.univ.filter fun b : ↥(kSubsets n t) => mOf b = mOf y).card : ℝ) := by
        intro y
        rw [← Finset.sum_mul, hμ_sum y, one_mul]
      simpa only [hcol] using hsum_y
    have hex_σ : ∃ σStar : FiberPerm mOf,
        ∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σStar ≤
          (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε := by
      by_contra hcontra
      push Not at hcontra
      have hgt :
          (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε <
            (∑ σ : FiberPerm mOf,
              (∑ y : ↥(kSubsets n t), yesProb (protoWithInit π (mOf y)) (dOf y).toRand - fσ σ)) /
              (Fintype.card (FiberPerm mOf) : ℝ) := by
        rw [lt_div_iff₀ hcard_perm_pos]
        have hconst :
            (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε *
                (Fintype.card (FiberPerm mOf) : ℝ) =
              ∑ _σ : FiberPerm mOf, (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        rw [hconst]
        exact Finset.sum_lt_sum (fun σ _ => (hcontra σ).le)
          ⟨⟨Equiv.refl _, fun _ => rfl⟩, Finset.mem_univ _, hcontra _⟩
      linarith
    obtain ⟨σStar, hσStar⟩ := hex_σ
    have hcard_msg : (Fintype.card π.Msg : ℝ) ≤ (2 : ℝ) ^ C := by
      exact_mod_cast (WhiteBoxProtocol.CommLE.card_le ⟨enc, henc⟩)
    refine ⟨cand σStar, fun x₀ x hx => ⟨fun p hp => absurd hp (by omega), ?_⟩, ?_⟩
    · exact coupledTailDet_union_ge T rem π.rand x₀.1 (hU x₀) (hU_lower x₀)
        (dOf (σStar.1 x₀)) x hx
    · have hb : (n.choose t : ℝ) * (Fintype.card π.Msg : ℝ) * ε ≤
          (n.choose t : ℝ) * (2 : ℝ) ^ C * ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_msg (Nat.cast_nonneg _)) hε0
      dsimp only [fσ] at hσStar
      linarith
  | e + 1, rem, π, hComm, hRem_n, hTail_rem, mOf, dOf, hSpec => by
    classical
    have hhead (x₀ : ↥(kSubsets n t)) : detStepHead (dOf x₀) = x₀ :=
      detStepHead_eq_of_support π.rand (dOf x₀) x₀ fun x hx =>
        (hSpec x₀ x hx).1 0 (Nat.zero_le _)
    let π' : WhiteBoxProtocol (rem + e) (fun _ => ↥(kSubsets n t)) Bool := π.tail π.init
    have hComm' : π'.CommLE C := WhiteBoxProtocol.CommLE.tail hComm π.init
    have hex_r (r₀ : π.Rand 0) (hr₀ : r₀ ∈ (π.rand 0).support) :
        ∃ nextAdv_r : ↥(kSubsets n t) →
          WhiteBoxAdversary (rem + e) (fun _ => ↥(kSubsets n t)) π'.Rand,
          (∀ x₀ : ↥(kSubsets n t), ∀ x ∈ (advInputs π'.rand (nextAdv_r x₀)).support,
            (∀ p : Fin (rem + e + 1), p.val < e → x p = x₀) ∧
            (t : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) * w ≤
              ((x₀.1 ∪ Finset.univ.biUnion fun p => (x p).1).card : ℝ)) ∧
          ∑ x₀ : ↥(kSubsets n t),
            yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
              (detStepTail (dOf x₀) r₀).toRand ≤
            ∑ x₀ : ↥(kSubsets n t),
              yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀)) (nextAdv_r x₀) +
                (n.choose t : ℝ) * (2 : ℝ) ^ C * ε := by
      refine hybrid_step_rec ht w ε hw1 hε0 e rem π' hComm' hRem_n hTail_rem
        (fun x₀ => π.step 0 (mOf x₀) x₀ r₀) (fun x₀ => detStepTail (dOf x₀) r₀)
        fun x₀ x hx => ?_
      have hmem : Fin.cons x₀ x ∈ (advInputs π.rand (dOf x₀).toRand).support := by
        have hd_eq : (dOf x₀).toRand = WhiteBoxAdversary.step (PMF.pure x₀)
            (fun _ r => (detStepTail (dOf x₀) r).toRand) := by
          cases hd : dOf x₀ with
          | step y₀ nxt =>
            have hy : y₀ = x₀ := by simpa [hd] using hhead x₀
            subst hy
            rfl
        rw [hd_eq, advInputs_step]
        simp only [PMF.pure_bind, PMF.support_bind, PMF.support_map,
          Set.mem_iUnion, Set.mem_image]
        exact ⟨r₀, hr₀, x, hx, rfl⟩
      have hs := hSpec x₀ (Fin.cons x₀ x) hmem
      refine ⟨fun p hp => by simpa using hs.1 p.succ (Nat.succ_le_succ hp), ?_⟩
      have hx0_eq : x 0 = x₀ := by
        have hpv : ((0 : Fin (rem + e + 1)).succ).val = 1 := by simp
        simpa using hs.1 (0 : Fin (rem + e + 1)).succ (by rw [hpv]; omega)
      have hbi : (Finset.univ.biUnion fun p : Fin (rem + e + 2) =>
          (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x p).1) =
          Finset.univ.biUnion fun p : Fin (rem + e + 1) => (x p).1 := by
        ext a
        simp only [mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨p, hp⟩
          cases p using Fin.cases with
          | zero => exact ⟨0, by simpa [hx0_eq] using hp⟩
          | succ q => exact ⟨q, by simpa using hp⟩
        · rintro ⟨q, hq⟩
          exact ⟨q.succ, by simpa using hq⟩
      have hs2 : (t : ℝ) + (rem : ℝ) * (t : ℝ) * w ≤
          ((Finset.univ.biUnion fun p : Fin (rem + e + 2) =>
            (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x p).1).card : ℝ) := hs.2
      rw [hbi] at hs2
      exact hs2
    let dummy (x₀ : ↥(kSubsets n t)) :
        WhiteBoxAdversary (rem + e) (fun _ => ↥(kSubsets n t)) π'.Rand :=
      pureTuple (rem + e) fun _ => x₀
    let nextAdv (x₀ : ↥(kSubsets n t)) :
        WhiteBoxAdversary (rem + (e + 1)) (fun _ => ↥(kSubsets n t)) π.Rand :=
      WhiteBoxAdversary.step (PMF.pure x₀) fun _ r₀ =>
        if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀ else dummy x₀
    refine ⟨nextAdv, fun x₀ x hx => ?_, ?_⟩
    · dsimp only [nextAdv] at hx
      rw [advInputs_step] at hx
      simp only [PMF.pure_bind, PMF.support_bind, PMF.support_map,
        Set.mem_iUnion, Set.mem_image] at hx
      rcases hx with ⟨r₀, hr₀, x', hx', rfl⟩
      simp only [hr₀, ↓reduceDIte] at hx'
      have hrSpec := (Classical.choose_spec (hex_r r₀ hr₀)).1 x₀ x' hx'
      refine ⟨fun p hp => ?_, ?_⟩
      · cases p using Fin.cases with
        | zero => rfl
        | succ q => exact hrSpec.1 q (Nat.lt_of_succ_lt_succ hp)
      · have hbi : x₀.1 ∪ Finset.univ.biUnion (fun p : Fin (rem + (e + 1) + 1) =>
            (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' p).1) =
            x₀.1 ∪ Finset.univ.biUnion (fun p : Fin (rem + e + 1) => (x' p).1) := by
          ext a
          simp only [mem_union, mem_biUnion, mem_univ, true_and]
          constructor
          · rintro (ha | ⟨p, hp⟩)
            · exact Or.inl ha
            · cases p using Fin.cases with
              | zero => exact Or.inl (by simpa using hp)
              | succ q => exact Or.inr ⟨q, by simpa using hp⟩
          · rintro (ha | ⟨q, hq⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨q.succ, by simpa using hq⟩
        rw [hbi]
        exact hrSpec.2
    · have hd_prob (x₀ : ↥(kSubsets n t)) :
          yesProb (protoWithInit π (mOf x₀)) (dOf x₀).toRand =
            ∑' r₀, (π.rand 0 r₀).toReal *
              yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
                (detStepTail (dOf x₀) r₀).toRand := by
        have hrun_eq : (protoWithInit π (mOf x₀)).run (dOf x₀).toRand =
            (protoWithInit π (mOf x₀)).run
              (WhiteBoxAdversary.step (PMF.pure x₀)
                (fun _ r => (detStepTail (dOf x₀) r).toRand)) := by
          cases hd : dOf x₀ with
          | step y₀ nxt =>
            have hy : y₀ = x₀ := by simpa [hd] using hhead x₀
            subst hy
            rfl
        change (((protoWithInit π (mOf x₀)).run (dOf x₀).toRand).toOuterMeasure
          {p | p.2 = true}).toReal = _
        rw [hrun_eq]
        refine (yesProb_withInit_eq_tail π (mOf x₀) (PMF.pure x₀)
          (fun _ r => (detStepTail (dOf x₀) r).toRand)).trans ?_
        refine (tsum_eq_single x₀ fun a ha => ?_).trans ?_
        · simp [PMF.pure_apply, ha]
        · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
          rfl
      have hn_prob (x₀ : ↥(kSubsets n t)) :
          yesProb (protoWithInit π (mOf x₀)) (nextAdv x₀) =
            ∑' r₀, (π.rand 0 r₀).toReal *
              yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
                (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                  else dummy x₀) := by
        change (((protoWithInit π (mOf x₀)).run (nextAdv x₀)).toOuterMeasure
          {p | p.2 = true}).toReal = _
        refine (yesProb_withInit_eq_tail π (mOf x₀) (PMF.pure x₀)
          (fun _ r₀ => if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
            else dummy x₀)).trans ?_
        refine (tsum_eq_single x₀ fun a ha => ?_).trans ?_
        · simp [PMF.pure_apply, ha]
        · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
          rfl
      have hsumm_d (x₀ : ↥(kSubsets n t)) :
          Summable fun r₀ => (π.rand 0 r₀).toReal *
            yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
              (detStepTail (dOf x₀) r₀).toRand :=
        Summable.of_nonneg_of_le
          (fun r₀ => mul_nonneg ENNReal.toReal_nonneg (WhiteBoxProtocol.successProb_nonneg _ _ _))
          (fun r₀ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (WhiteBoxProtocol.successProb_le_one _ _ _))
          (Cslib.Probability.PMF.summable_toReal (π.rand 0))
      have hsumm_n (x₀ : ↥(kSubsets n t)) :
          Summable fun r₀ => (π.rand 0 r₀).toReal *
            yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
              (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                else dummy x₀) :=
        Summable.of_nonneg_of_le
          (fun r₀ => mul_nonneg ENNReal.toReal_nonneg (WhiteBoxProtocol.successProb_nonneg _ _ _))
          (fun r₀ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (WhiteBoxProtocol.successProb_le_one _ _ _))
          (Cslib.Probability.PMF.summable_toReal (π.rand 0))
      have h_lhs_swap :
          (∑ x₀ : ↥(kSubsets n t), yesProb (protoWithInit π (mOf x₀)) (dOf x₀).toRand) =
            ∑' r₀, ∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
              yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
                (detStepTail (dOf x₀) r₀).toRand := by
        rw [Finset.sum_congr rfl fun x₀ _ => hd_prob x₀]
        exact sum_tsum_eq_tsum_sum _ hsumm_d
      have h_rhs_swap :
          (∑ x₀ : ↥(kSubsets n t), yesProb (protoWithInit π (mOf x₀)) (nextAdv x₀)) =
            ∑' r₀, ∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
              yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
                (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                  else dummy x₀) := by
        rw [Finset.sum_congr rfl fun x₀ _ => hn_prob x₀]
        exact sum_tsum_eq_tsum_sum _ hsumm_n
      rw [h_lhs_swap, h_rhs_swap]
      have hr_le (r₀ : π.Rand 0) :
          (∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
            yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
              (detStepTail (dOf x₀) r₀).toRand) ≤
          (∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
            yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
              (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                else dummy x₀)) +
            (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε) := by
        by_cases hr₀ : r₀ ∈ (π.rand 0).support
        · simp only [← Finset.mul_sum, hr₀, ↓reduceDIte, ← mul_add]
          exact mul_le_mul_of_nonneg_left (Classical.choose_spec (hex_r r₀ hr₀)).2
            ENNReal.toReal_nonneg
        · have h0 : π.rand 0 r₀ = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr₀
          simp [h0]
      have hsumm_lhs : Summable fun r₀ => ∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
          yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
            (detStepTail (dOf x₀) r₀).toRand :=
        summable_sum fun x₀ _ => hsumm_d x₀
      have hsumm_rhs1 : Summable fun r₀ => ∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
          yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
            (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
              else dummy x₀) :=
        summable_sum fun x₀ _ => hsumm_n x₀
      have hsumm_c : Summable fun r₀ =>
          (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε) :=
        (Cslib.Probability.PMF.summable_toReal (π.rand 0)).mul_right _
      have htsum_tot :
          (∑' r₀, (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε)) =
            (n.choose t : ℝ) * (2 : ℝ) ^ C * ε := by
        rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]
      calc
        ∑' r₀, ∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
            yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
              (detStepTail (dOf x₀) r₀).toRand
            ≤ ∑' r₀, ((∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
                yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
                  (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                    else dummy x₀)) +
                (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε)) :=
              hsumm_lhs.tsum_le_tsum hr_le (hsumm_rhs1.add hsumm_c)
        _ = (∑' r₀, ∑ x₀ : ↥(kSubsets n t), (π.rand 0 r₀).toReal *
              yesProb (protoWithInit π' (π.step 0 (mOf x₀) x₀ r₀))
                (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                  else dummy x₀)) +
              ∑' r₀, (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε) :=
            hsumm_rhs1.tsum_add hsumm_c
        _ = _ := by rw [htsum_tot]

private lemma qSup_bddAbove {k' n t : ℕ} (ht : t ≤ n) (w : ℝ) (i : ℕ)
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool) :
    BddAbove { yesProb π adv | (adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) π.Rand)
      (_ : HybridAdv π.rand ht w i adv) } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨adv, _, rfl⟩
  exact WhiteBoxProtocol.successProb_le_one _ _ _

private lemma hybrid_step_eq {k' n t C i : ℕ} (ht : t ≤ n) (hn : (k' + 1) * t ≤ n)
    (hi1 : 1 ≤ i) (hik : i ≤ k') {w ε : ℝ} (hw1 : w ≤ 1) (hε0 : 0 ≤ ε)
    (hTail : ∀ X' : Finset (Fin n), X'.card ≤ k' * t →
      (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) /
        (n.choose t : ℝ) ≤ ε)
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool) (hComm : π.CommLE C) :
    qSup ht w i π ≤ qSup ht w (i + 1) π + (2 : ℝ) ^ C * ε := by
  classical
  have hne : { yesProb π adv | (adv : WhiteBoxAdversary k' (fun _ => ↥(kSubsets n t)) π.Rand)
      (_ : HybridAdv π.rand ht w i adv) }.Nonempty := by
    obtain ⟨adv, hadv⟩ := hybridAdv_ne_empty_of_le ht hn w hw1 π.rand hi1 (by omega)
    exact ⟨yesProb π adv, adv, hadv, rfl⟩
  refine csSup_le hne ?_
  clear hne
  rintro _ ⟨adv, hadv, rfl⟩
  let rem := i - 1
  let e := k' - i
  have hk_eq : k' = (rem + e) + 1 := by omega
  revert π adv hadv hComm
  rw [hk_eq]
  intro π hComm adv hadv
  obtain ⟨detNext, hdet_hyb, hdet_le⟩ := exists_tailDet_ge_yesProb ht w i π adv hadv
  have hpick_eq : (advInputs π.rand adv).map (fun x => x 0) = unifKSubsets n t ht := hadv.2
  rw [hpick_eq] at hdet_hyb hdet_le
  have hRem_n : (rem + 2) * t ≤ n := by
    have : rem + 2 ≤ rem + e + 2 := by omega
    nlinarith
  have hTail_rem : ∀ X' : Finset (Fin n), X'.card ≤ (rem + 1) * t →
      (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) /
        (n.choose t : ℝ) ≤ ε := fun X' hX' =>
    hTail X' (hX'.trans (Nat.mul_le_mul_right t (by omega)))
  let π' := π.tail π.init
  have hComm' : π'.CommLE C := WhiteBoxProtocol.CommLE.tail hComm π.init
  have hex_r (r₀ : π.Rand 0) (hr₀ : r₀ ∈ (π.rand 0).support) :
      ∃ nextAdv_r : ↥(kSubsets n t) →
        WhiteBoxAdversary (rem + e) (fun _ => ↥(kSubsets n t)) π'.Rand,
        (∀ x₀ : ↥(kSubsets n t), ∀ x ∈ (advInputs π'.rand (nextAdv_r x₀)).support,
          (∀ p : Fin (rem + e + 1), p.val < e → x p = x₀) ∧
          (t : ℝ) + ((rem + 1 : ℕ) : ℝ) * (t : ℝ) * w ≤
            ((x₀.1 ∪ Finset.univ.biUnion fun p => (x p).1).card : ℝ)) ∧
        ∑ x₀ : ↥(kSubsets n t),
          yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand ≤
          ∑ x₀ : ↥(kSubsets n t),
            yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (nextAdv_r x₀) +
              (n.choose t : ℝ) * (2 : ℝ) ^ C * ε := by
    refine hybrid_step_rec ht w ε hw1 hε0 e rem π' hComm' hRem_n hTail_rem
      (fun x₀ => π.step 0 π.init x₀ r₀) (fun x₀ => detNext x₀ r₀) fun x₀ x hx => ?_
    have hmem : Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x ∈
        (advInputs π.rand (tailDetAdv (unifKSubsets n t ht) detNext)).support := by
      rw [tailDetAdv_eq, advInputs_step]
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image]
      refine ⟨x₀, ?_, r₀, hr₀, x, hx, rfl⟩
      simp [PMF.mem_support_iff, unifKSubsets_apply]
    have htype := hdet_hyb.1 (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x) hmem
    have hprefix : ∀ p : Fin (rem + e + 1), p.val ≤ e → x p = x₀ := fun p hp => by
      have hrem_i : rem + e + 1 + 1 - i = e + 1 := by dsimp only [rem, e]; omega
      have hps : p.succ.val = p.val + 1 := rfl
      have h0v : (0 : Fin (rem + e + 2)).val = 0 := rfl
      have hp' : p.succ.val ≤ rem + e + 1 + 1 - i := by rw [hrem_i, hps]; omega
      have h0' : (0 : Fin (rem + e + 2)).val ≤ rem + e + 1 + 1 - i := by rw [hrem_i, h0v]; omega
      simpa using htype.1 p.succ 0 hp' h0'
    have hx0_eq : x 0 = x₀ := hprefix 0 (Nat.zero_le e)
    have hbi : (Finset.univ.biUnion fun p : Fin (rem + e + 2) =>
        (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x p).1) =
        Finset.univ.biUnion fun p : Fin (rem + e + 1) => (x p).1 := by
      ext a
      simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨p, hp⟩
        cases p using Fin.cases with
        | zero => exact ⟨0, by simpa [hx0_eq] using hp⟩
        | succ q => exact ⟨q, by simpa using hp⟩
      · rintro ⟨q, hq⟩
        exact ⟨q.succ, by simpa using hq⟩
    have hun : (t : ℝ) + (rem : ℝ) * (t : ℝ) * w ≤
        ((Finset.univ.biUnion fun p : Fin (rem + e + 1) => (x p).1).card : ℝ) := by
      have hsub := htype.2
      have hrem_r : ((i : ℝ) - 1) = (rem : ℝ) := by
        rw [Nat.cast_sub hi1, Nat.cast_one]
      rw [hbi, hrem_r] at hsub
      exact hsub
    exact ⟨hprefix, hun⟩
  let dummy (x₀ : ↥(kSubsets n t)) :
      WhiteBoxAdversary (rem + e) (fun _ => ↥(kSubsets n t)) π'.Rand :=
    pureTuple (rem + e) fun _ => x₀
  let advNew : WhiteBoxAdversary (rem + e + 1) (fun _ => ↥(kSubsets n t)) π.Rand :=
    WhiteBoxAdversary.step (unifKSubsets n t ht) fun x₀ r₀ =>
      if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀ else dummy x₀
  have hhyb_new : HybridAdv π.rand ht w (i + 1) advNew := by
    refine ⟨fun x hx => ?_, ?_⟩
    · dsimp only [advNew] at hx
      rw [advInputs_step] at hx
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hx
      rcases hx with ⟨x₀, _, r₀, hr₀, x', hx', rfl⟩
      simp only [hr₀, ↓reduceDIte] at hx'
      have hrSpec := (Classical.choose_spec (hex_r r₀ hr₀)).1 x₀ x' hx'
      refine ⟨fun p₁ p₂ hp₁ hp₂ => ?_, ?_⟩
      · have heq₀ (p : Fin (rem + e + 2)) (hp : p.val ≤ rem + e + 1 + 1 - (i + 1)) :
            Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' p = x₀ := by
          cases p using Fin.cases with
          | zero => rfl
          | succ q =>
            have hrem_i : rem + e + 1 + 1 - (i + 1) = e := by dsimp only [rem, e]; omega
            have hqv : (q.succ : Fin (rem + e + 2)).val = q.val + 1 := rfl
            have hq : q.val < e := by rw [hrem_i, hqv] at hp; omega
            exact hrSpec.1 q hq
        rw [heq₀ p₁ hp₁, heq₀ p₂ hp₂]
      · have hbi : (Finset.univ.biUnion fun p : Fin (rem + e + 2) =>
            (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' p).1) =
            x₀.1 ∪ Finset.univ.biUnion (fun p : Fin (rem + e + 1) => (x' p).1) := by
          ext a
          simp only [mem_biUnion, mem_univ, true_and, mem_union]
          constructor
          · rintro ⟨p, hp⟩
            cases p using Fin.cases with
            | zero => exact Or.inl (by simpa using hp)
            | succ q => exact Or.inr ⟨q, by simpa using hp⟩
          · rintro (ha | ⟨q, hq⟩)
            · exact ⟨0, by simpa using ha⟩
            · exact ⟨q.succ, by simpa using hq⟩
        have hrem_r : (((i + 1 : ℕ) : ℝ) - 1) = ((rem + 1 : ℕ) : ℝ) := by
          push_cast
          have : (i : ℝ) = (rem : ℝ) + 1 := by
            have : i = rem + 1 := by omega
            exact_mod_cast this
          linarith
        rw [hbi, hrem_r]
        exact hrSpec.2
    · dsimp only [advNew]
      rw [advInputs_step]
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      have hconst (x₀ : ↥(kSubsets n t)) :
          ((π.rand 0).bind fun r₀ =>
            (advInputs (fun j => π.rand j.succ)
              (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                else dummy x₀)).bind fun x' =>
                  PMF.pure (Fin.cons (α := fun _ => ↥(kSubsets n t)) x₀ x' 0)) =
            PMF.pure x₀ := by
        exact (congrArg ((π.rand 0).bind ·)
          (funext fun r₀ => by simp only [Fin.cons_zero, PMF.bind_const])).trans
            (PMF.bind_const (π.rand 0) (PMF.pure x₀))
      exact (congrArg ((unifKSubsets n t ht).bind ·) (funext hconst)).trans (PMF.bind_pure _)
  have hchoose_pos : (0 : ℝ) < (n.choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (by nlinarith : t ≤ n)
  have hprob_tail :
      yesProb π (tailDetAdv (unifKSubsets n t ht) detNext) ≤
        yesProb π advNew + (2 : ℝ) ^ C * ε := by
    have h1 :
        yesProb π (tailDetAdv (unifKSubsets n t ht) detNext) =
          (n.choose t : ℝ)⁻¹ * ∑' r₀, (π.rand 0 r₀).toReal *
            ∑ x₀ : ↥(kSubsets n t),
              yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand := by
      simp only [tailDetAdv_eq, yesProb_eq, WhiteBoxProtocol.successProb_eq]
      refine (yesProb_withInit_eq_tail π π.init (unifKSubsets n t ht)
        (fun x₀ r₀ => (detNext x₀ r₀).toRand)).trans ?_
      have hunif (x₀ : ↥(kSubsets n t)) : (unifKSubsets n t ht x₀).toReal = (n.choose t : ℝ)⁻¹ := by
        rw [unifKSubsets_apply, ENNReal.toReal_inv]
        simp
      simp_rw [hunif, tsum_fintype, ← Finset.mul_sum]
      congr 1
      have hsumm (x₀ : ↥(kSubsets n t)) : Summable fun r₀ => (π.rand 0 r₀).toReal *
          (((π.tail (π.step 0 π.init x₀ r₀)).run (detNext x₀ r₀).toRand).toOuterMeasure
            {p | p.2 = true}).toReal :=
        Summable.of_nonneg_of_le
          (fun r₀ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (fun r₀ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _))
          (Cslib.Probability.PMF.summable_toReal (π.rand 0))
      exact (sum_tsum_eq_tsum_sum _ hsumm).trans (tsum_congr fun r₀ => by rw [Finset.mul_sum]; rfl)
    have h2 :
        yesProb π advNew =
          (n.choose t : ℝ)⁻¹ * ∑' r₀, (π.rand 0 r₀).toReal *
            ∑ x₀ : ↥(kSubsets n t),
              yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
                (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                  else dummy x₀) := by
      dsimp only [advNew]
      simp only [yesProb_eq, WhiteBoxProtocol.successProb_eq]
      refine (yesProb_withInit_eq_tail π π.init (unifKSubsets n t ht)
        (fun x₀ r₀ => if hr₀ : r₀ ∈ (π.rand 0).support
          then (Classical.choose (hex_r r₀ hr₀)) x₀ else dummy x₀)).trans ?_
      have hunif (x₀ : ↥(kSubsets n t)) : (unifKSubsets n t ht x₀).toReal = (n.choose t : ℝ)⁻¹ := by
        rw [unifKSubsets_apply, ENNReal.toReal_inv]
        simp
      simp_rw [hunif, tsum_fintype, ← Finset.mul_sum]
      congr 1
      have hsumm (x₀ : ↥(kSubsets n t)) : Summable fun r₀ => (π.rand 0 r₀).toReal *
          (((π.tail (π.step 0 π.init x₀ r₀)).run
            (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
              else dummy x₀)).toOuterMeasure {p | p.2 = true}).toReal :=
        Summable.of_nonneg_of_le
          (fun r₀ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (fun r₀ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _))
          (Cslib.Probability.PMF.summable_toReal (π.rand 0))
      exact (sum_tsum_eq_tsum_sum _ hsumm).trans (tsum_congr fun r₀ => by rw [Finset.mul_sum]; rfl)
    rw [h1, h2]
    have hsummL : Summable fun r₀ => (π.rand 0 r₀).toReal *
        ∑ x₀ : ↥(kSubsets n t),
          yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand := by
      refine Summable.of_nonneg_of_le
        (fun r₀ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => WhiteBoxProtocol.successProb_nonneg _ _ _))
        (fun r₀ => ?_)
        ((Cslib.Probability.PMF.summable_toReal (π.rand 0)).mul_right (n.choose t : ℝ))
      have hle : ∑ x₀ : ↥(kSubsets n t),
          yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand ≤
          (n.choose t : ℝ) := by
        have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (↥(kSubsets n t)))
          (fun x₀ => yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand)
          1 (fun x₀ _ => WhiteBoxProtocol.successProb_le_one _ _ _)
        simpa [Finset.card_univ, Fintype.card_coe, card_kSubsets] using hs
      exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    have hsummR : Summable fun r₀ => (π.rand 0 r₀).toReal *
        ∑ x₀ : ↥(kSubsets n t),
          yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
            (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
              else dummy x₀) := by
      refine Summable.of_nonneg_of_le
        (fun r₀ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => WhiteBoxProtocol.successProb_nonneg _ _ _))
        (fun r₀ => ?_)
        ((Cslib.Probability.PMF.summable_toReal (π.rand 0)).mul_right (n.choose t : ℝ))
      have hle : ∑ x₀ : ↥(kSubsets n t),
          yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
            (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
              else dummy x₀) ≤ (n.choose t : ℝ) := by
        have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (↥(kSubsets n t)))
          (fun x₀ => yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
            (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
              else dummy x₀))
          1 (fun x₀ _ => WhiteBoxProtocol.successProb_le_one _ _ _)
        simpa [Finset.card_univ, Fintype.card_coe, card_kSubsets] using hs
      exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    have hsummC : Summable fun r₀ =>
        (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε) :=
      (Cslib.Probability.PMF.summable_toReal (π.rand 0)).mul_right _
    have htsum_ineq :
        (∑' r₀, (π.rand 0 r₀).toReal *
          ∑ x₀ : ↥(kSubsets n t),
            yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand) ≤
          (∑' r₀, (π.rand 0 r₀).toReal *
            ∑ x₀ : ↥(kSubsets n t),
              yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
                (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                  else dummy x₀)) + (n.choose t : ℝ) * (2 : ℝ) ^ C * ε := by
      have htot :
          (∑' r₀, (π.rand 0 r₀).toReal * ((n.choose t : ℝ) * (2 : ℝ) ^ C * ε)) =
            (n.choose t : ℝ) * (2 : ℝ) ^ C * ε := by
        rw [tsum_mul_right, Cslib.Probability.PMF.tsum_toReal, one_mul]
      refine (hsummL.tsum_le_tsum (fun r₀ => ?_) (hsummR.add hsummC)).trans_eq ?_
      · by_cases hr₀ : r₀ ∈ (π.rand 0).support
        · simp only [hr₀, ↓reduceDIte, ← mul_add]
          exact mul_le_mul_of_nonneg_left (Classical.choose_spec (hex_r r₀ hr₀)).2
            ENNReal.toReal_nonneg
        · have h0 : π.rand 0 r₀ = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr₀
          simp [h0]
      · rw [hsummR.tsum_add hsummC, htot]
    calc
      (n.choose t : ℝ)⁻¹ * ∑' r₀, (π.rand 0 r₀).toReal *
          ∑ x₀ : ↥(kSubsets n t),
            yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀)) (detNext x₀ r₀).toRand
          ≤ (n.choose t : ℝ)⁻¹ *
              ((∑' r₀, (π.rand 0 r₀).toReal *
                ∑ x₀ : ↥(kSubsets n t),
                  yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
                    (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                      else dummy x₀)) + (n.choose t : ℝ) * (2 : ℝ) ^ C * ε) :=
            mul_le_mul_of_nonneg_left htsum_ineq (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (n.choose t : ℝ)⁻¹ * ∑' r₀, (π.rand 0 r₀).toReal *
            ∑ x₀ : ↥(kSubsets n t),
              yesProb (protoWithInit π' (π.step 0 π.init x₀ r₀))
                (if hr₀ : r₀ ∈ (π.rand 0).support then (Classical.choose (hex_r r₀ hr₀)) x₀
                  else dummy x₀) + (2 : ℝ) ^ C * ε := by
            rw [mul_add]
            congr 1
            field_simp
  have hsup : yesProb π advNew ≤ qSup ht w (i + 1) π :=
    le_csSup (qSup_bddAbove ht w (i + 1) π) ⟨advNew, hhyb_new, rfl⟩
  linarith

private lemma toOuterMeasure_le_of_support {α : Type*} (μ : PMF α) (s t : Set α)
    (h : ∀ a ∈ μ.support, a ∈ s → a ∈ t) :
    μ.toOuterMeasure s ≤ μ.toOuterMeasure t := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · by_cases hs : a ∈ s
    · simp [Set.indicator, hs, h a ha hs]
    · simp [Set.indicator, hs]
  · have h0 : μ a = 0 := (PMF.apply_eq_zero_iff _ _).mpr ha
    simp [Set.indicator, h0]

/-- General hybrid reduction for `SU_{k'+1,n,t,w}` (Lemma 11 template). -/
theorem setUnion_hybrid_bound {k' n t C : ℕ} {w δ ε : ℝ} (hk : 1 ≤ k')
    (hn : (k' + 1) * t ≤ n) (hw1 : w ≤ 1) (hε0 : 0 ≤ ε)
    (hTail : ∀ X' : Finset (Fin n), X'.card ≤ k' * t →
      (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < t * w).card : ℝ) /
        (n.choose t : ℝ) ≤ ε)
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool)
    (hComm : π.CommLE C) (hSol : π.Solves δ (setUnionRel (k' + 1) n t w)) :
    2 * δ - 1 ≤ (k' : ℝ) * (2 : ℝ) ^ C * ε := by
  have ht : t ≤ n := by nlinarith
  have hchain : ∀ d : ℕ, 1 ≤ d → d ≤ k' + 1 →
      qSup ht w 1 π ≤ qSup ht w d π + ((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ C * ε := by
    intro d hd1 hdk
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have ih' := ih (by omega) (by omega)
        have hstep := hybrid_step_eq ht hn (by omega : 1 ≤ d) (by omega : d ≤ k')
          hw1 hε0 hTail π hComm
        have hcast : (((d + 1 - 1 : ℕ) : ℝ)) = ((d - 1 : ℕ) : ℝ) + 1 := by
          have : d + 1 - 1 = (d - 1) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        linarith
  have htop := hchain (k' + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at htop
  have h1 : δ ≤ qSup ht w 1 π := by
    have hyes : δ ≤ yesProb π (uniformYesAdv ht) := by
      refine (hSol (uniformYesAdv ht)).trans ?_
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      refine toOuterMeasure_le_of_support _ _ _ fun p hp_supp hp_rel => ?_
      have hhyb := hybridAdv_uniformYesAdv ht w π.rand (k' := k')
      have hfst_supp : p.1 ∈ (advInputs π.rand (uniformYesAdv ht)).support := by
        rw [← run_map_fst_eq_advInputs π _, PMF.support_map]
        exact ⟨p, hp_supp, rfl⟩
      have htype := (hhyb.1 p.1 hfst_supp).1
      have hYes : SetUnionYes p.1 := fun p₁ p₂ => htype p₁ p₂ (by omega) (by omega)
      exact hp_rel.1 hYes
    exact hyes.trans (le_csSup (qSup_bddAbove ht w 1 π)
      ⟨uniformYesAdv ht, hybridAdv_uniformYesAdv ht w π.rand, rfl⟩)
  have hbot : qSup ht w (k' + 1) π ≤ 1 - δ := by
    obtain ⟨adv0, hadv0⟩ := hybridAdv_ne_empty_of_le ht hn w hw1 π.rand (by omega) le_rfl
    refine csSup_le ⟨yesProb π adv0, adv0, hadv0, rfl⟩ ?_
    rintro _ ⟨adv, hadv, rfl⟩
    have hfalse : δ ≤ π.successProb (fun _ y => y = false) adv := by
      refine (hSol adv).trans ?_
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      refine toOuterMeasure_le_of_support _ _ _ fun p hp_supp hp_rel => ?_
      have hfst_supp : p.1 ∈ (advInputs π.rand adv).support := by
        rw [← run_map_fst_eq_advInputs π adv, PMF.support_map]
        exact ⟨p, hp_supp, rfl⟩
      have htype := (hadv.1 p.1 hfst_supp).2
      have hNo : SetUnionNo (k' + 1) n t w p.1 :=
        (SetUnionNo_iff _ _ _ _ _).mpr (by simpa using htype)
      exact hp_rel.2 hNo
    have hcomp : yesProb π adv + π.successProb (fun _ y => y = false) adv = 1 := by
      simp only [yesProb_eq, WhiteBoxProtocol.successProb_eq]
      have hcompl : {p : (Fin (k' + 1) → ↥(kSubsets n t)) × Bool | p.2 = true}ᶜ =
          {p | p.2 = false} := by
        ext p; cases p.2 <;> simp
      have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (π.run adv)
        {p : (Fin (k' + 1) → ↥(kSubsets n t)) × Bool | p.2 = true}
      rwa [hcompl] at hc
    linarith
  linarith

/-- **Lemma 11** (`w < 1/2`, `2 * k * t ≤ n`): any `(k'+1)`-party white-box protocol with
communication `C` solving `SU_{k'+1,n,t,w}` with probability `δ` satisfies
`2 * δ - 1 ≤ k' * 2^C * exp(- t * (1/2 - w)^2 / 2)`. -/
theorem lemma_11_lt_half {k' n t C : ℕ} {w δ : ℝ} (hk : 1 ≤ k')
    (hn : 2 * (k' + 1) * t ≤ n) (hw0 : 0 < w) (hw_half : w < 1 / 2)
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool)
    (hComm : π.CommLE C) (hSol : π.Solves δ (setUnionRel (k' + 1) n t w)) :
    2 * δ - 1 ≤ (k' : ℝ) * (2 : ℝ) ^ C * Real.exp (- (t : ℝ) * (1 / 2 - w) ^ 2 / 2) :=
  setUnion_hybrid_bound hk (by nlinarith) (by linarith) (Real.exp_pos _).le
    (fun X' hX' => hypergeometric_tail_lt_half (by omega : 2 ≤ k' + 1) hw0 hw_half hn X' hX')
    π hComm hSol

/-- **Lemma 11 (repaired slack regime)** (`2 * k * t ≤ (1 - w) * n`): works for arbitrary
`w ∈ (0, 1)`, giving `2 * δ - 1 ≤ k' * 2^C * exp(-(log(3/2) - 1/3) * t * (1 - w))`. -/
theorem lemma_11_slack {k' n t C : ℕ} {w δ : ℝ} (hk : 1 ≤ k')
    (hn : 2 * ((k' + 1 : ℕ) : ℝ) * (t : ℝ) ≤ (1 - w) * (n : ℝ)) (hw0 : 0 < w) (hw1 : w < 1)
    (π : WhiteBoxProtocol k' (fun _ => ↥(kSubsets n t)) Bool)
    (hComm : π.CommLE C) (hSol : π.Solves δ (setUnionRel (k' + 1) n t w)) :
    2 * δ - 1 ≤ (k' : ℝ) * (2 : ℝ) ^ C *
      Real.exp (- (Real.log (3 / 2) - 1 / 3) * (t : ℝ) * (1 - w)) := by
  have hn_nat : (k' + 1) * t ≤ n := by
    have h1 : ((k' + 1 : ℕ) : ℝ) * (t : ℝ) ≤ 2 * ((k' + 1 : ℕ) : ℝ) * (t : ℝ) := by
      have : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) * (t : ℝ) := by positivity
      linarith
    have h2 : (1 - w) * (n : ℝ) ≤ (n : ℝ) := by
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h3 : (((k' + 1) * t : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_mul]
      linarith
    exact_mod_cast h3
  exact setUnion_hybrid_bound hk hn_nat hw1.le (Real.exp_pos _).le
    (fun X' hX' => hypergeometric_tail_slack (by omega : 2 ≤ k' + 1) hw0 hw1
      (by simpa using hn) X' (by simpa using hX'))
    π hComm hSol

end Papers.lipics_icalp_2026_87
