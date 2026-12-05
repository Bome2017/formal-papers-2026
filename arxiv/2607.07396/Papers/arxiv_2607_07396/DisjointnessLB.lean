module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_07396.DisjointnessSetup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information Lower Bound for Unique Set-Disjointness (Theorem 6.1)

This module proves **Theorem 6.1 (`thm:disj_info_lb`)** of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`):

- `disjDist`: balanced input distribution supported on pairs `(X, Y)` with `#(X ∩ Y) ≤ 1`.
- `disjDist_card_inter_le_one`, `disjDist_balanced`.
- `disj_info_lb`: `IC(π) ≥ k / 28000000000000` for every protocol succeeding with probability
  `≥ 0.501` over `disjDist k`.
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2607_07396

public section

section DisjointnessLB

open CommProtocol

private theorem bind_uniform_bool_toReal {α : Type*} (p : Bool → PMF α) (a : α) :
    (((uniformOfFintype Bool).bind p) a).toReal =
      (1 / 2 : ℝ) * (p false a).toReal + (1 / 2 : ℝ) * (p true a).toReal := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private theorem disjBYJKSVec_info_lb {k : ℕ} (hk : 1 ≤ k)
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (hcorr : (501 / 1000 : ℝ) ≤
      π.successProb (disjBYJKSVec k hk) (fun x y a ↦ a = uniqueDisjVec k x y)) :
    (k : ℝ) / 14000000 - 1 ≤ π.infoCost (disjBYJKSVec k hk) := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- Step 1: Lower bound `h²(P0, P1)` from `successProb ≥ 501 / 1000`.
  let P0 := (disjZeroVec k).bind fun xy ↦ outView π xy.1 xy.2
  let P1 := (disjOneVec k hk).bind fun xy ↦ outView π xy.1 xy.2
  have hzero_disj : ∀ xy ∈ (disjZeroVec k).support, uniqueDisjVec k xy.1 xy.2 = false := by
    rintro ⟨x, y⟩ hmem
    rw [PMF.mem_support_iff, disjZeroVec_apply] at hmem
    rw [uniqueDisjVec_eq_false_iff]
    rintro i ⟨hx, hy⟩
    apply hmem
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by dsimp only at hx hy; rw [hx, hy]; exact coordDisjDist_apply_true_true)
  have hone_at_int : ∀ (i : Fin k) (xy : (Fin k → Bool) × (Fin k → Bool)),
      xy ∈ (disjOneAtVec k i).support → uniqueDisjVec k xy.1 xy.2 = true := by
    rintro i ⟨x, y⟩ hmem
    rw [PMF.mem_support_iff, disjOneAtVec_apply] at hmem
    have hi : (PMF.pure (true, true)) (x i, y i) ≠ 0 := by
      intro h0; apply hmem
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)
    have hxy : (x i, y i) = (true, true) := by
      by_contra hne; exact hi (by simp [PMF.pure_apply, hne])
    exact uniqueDisjVec_eq_true_iff.mpr ⟨i, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2⟩
  have hone_int : ∀ xy ∈ (disjOneVec k hk).support, uniqueDisjVec k xy.1 xy.2 = true := by
    rintro xy hmem
    rw [disjOneVec_eq_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨i, _, hi⟩
    exact hone_at_int i xy hi
  have hsuc_eq : π.successProb (disjBYJKSVec k hk) (fun x y a ↦ a = uniqueDisjVec k x y) =
      (1 / 2 : ℝ) * (P0.toOuterMeasure {t | t.2.2 = false}).toReal +
        (1 / 2 : ℝ) * (P1.toOuterMeasure {t | t.2.2 = true}).toReal := by
    have hfull_split : π.fullLaw (disjBYJKSVec k hk) =
        (uniformOfFintype Bool).bind fun b ↦
          if b then π.fullLaw (disjOneVec k hk) else π.fullLaw (disjZeroVec k) := by
      rw [disjBYJKSVec_eq_bind, CommProtocol.fullLaw_bind]
      refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun b ↦ ?_)
      cases b <;> rfl
    rw [successProb, toOuterMeasure_toReal_eq_sum_ite, hfull_split]
    have hsum_b : ∀ (ω : π.Outcome),
        (((uniformOfFintype Bool).bind fun b ↦
            if b then π.fullLaw (disjOneVec k hk) else π.fullLaw (disjZeroVec k)) ω).toReal =
          (1 / 2 : ℝ) * (π.fullLaw (disjZeroVec k) ω).toReal +
            (1 / 2 : ℝ) * (π.fullLaw (disjOneVec k hk) ω).toReal := fun ω ↦ by
      simpa using bind_uniform_bool_toReal
        (fun b ↦ if b then π.fullLaw (disjOneVec k hk) else π.fullLaw (disjZeroVec k)) ω
    simp_rw [hsum_b, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 2
    · rw [show P0 = (π.fullLaw (disjZeroVec k)).map fun ω ↦
          (π.transcriptOf ω, ω.2.2.1, π.outOf ω) from (bind_outView_eq_map_fullLaw π _),
        PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h0 : π.fullLaw (disjZeroVec k) ω = 0
      · simp [h0]
      · have hxy : (ω.1, ω.2.1) ∈ (disjZeroVec k).support := by
          rw [PMF.mem_support_iff]; intro hz
          apply h0; rw [π.fullLaw_apply, hz]; simp
        have hd := hzero_disj (ω.1, ω.2.1) hxy
        simp [Set.mem_ofPred_eq, hd]
    · rw [show P1 = (π.fullLaw (disjOneVec k hk)).map fun ω ↦
          (π.transcriptOf ω, ω.2.2.1, π.outOf ω) from (bind_outView_eq_map_fullLaw π _),
        PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h0 : π.fullLaw (disjOneVec k hk) ω = 0
      · simp [h0]
      · have hxy : (ω.1, ω.2.1) ∈ (disjOneVec k hk).support := by
          rw [PMF.mem_support_iff]; intro hz
          apply h0; rw [π.fullLaw_apply, hz]; simp
        have hd := hone_int (ω.1, ω.2.1) hxy
        simp [Set.mem_ofPred_eq, hd]
  have hcomp0 : (P0.toOuterMeasure {t | t.2.2 = false}).toReal +
      (P0.toOuterMeasure {t | t.2.2 = true}).toReal = 1 := by
    rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite,
      ← Finset.sum_add_distrib]
    trans ∑ t : π.Transcript × π.Pub × Bool, (P0 t).toReal
    · refine Finset.sum_congr rfl fun ⟨_, _, b⟩ _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      cases b <;> simp
    · exact sum_toReal P0
  have hdiff : (1 / 500 : ℝ) ≤ (P1.toOuterMeasure {t | t.2.2 = true}).toReal -
      (P0.toOuterMeasure {t | t.2.2 = true}).toReal := by linarith
  have hdist_ge : (1 / 500 : ℝ) ≤ dist P0 P1 := by
    have h1 : (P1.toOuterMeasure {t | t.2.2 = true}).toReal -
        (P0.toOuterMeasure {t | t.2.2 = true}).toReal ≤ dist P0 P1 := by
      rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite, dist_eq]
      have hsub : (∑ t, (P1 t).toReal * if t ∈ {t | t.2.2 = true} then (1 : ℝ) else 0) -
          (∑ t, (P0 t).toReal * if t ∈ {t | t.2.2 = true} then (1 : ℝ) else 0) =
          ∑ t, if t.2.2 = true then (P1 t).toReal - (P0 t).toReal else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t.2.2 = true <;> simp [Set.mem_ofPred_eq, ht]
      have hcompl : (∑ t, if t.2.2 = true then (P1 t).toReal - (P0 t).toReal else 0) =
          ∑ t, if t.2.2 = false then (P0 t).toReal - (P1 t).toReal else 0 := by
        have hz : ∑ t, ((P1 t).toReal - (P0 t).toReal) = 0 := by
          rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
        have hpart : ∑ t, ((P1 t).toReal - (P0 t).toReal) =
            (∑ t, if t.2.2 = true then (P1 t).toReal - (P0 t).toReal else 0) -
              ∑ t, if t.2.2 = false then (P0 t).toReal - (P1 t).toReal else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          cases t.2.2 <;> simp
        linarith
      have hle1 : (∑ t, if t.2.2 = true then (P1 t).toReal - (P0 t).toReal else 0) ≤
          ∑ t, if t.2.2 = true then |(P0 t).toReal - (P1 t).toReal| else 0 :=
        Finset.sum_le_sum fun t _ ↦ by
          split_ifs
          · rw [abs_sub_comm]; exact le_abs_self _
          · exact le_rfl
      have hle2 : (∑ t, if t.2.2 = false then (P0 t).toReal - (P1 t).toReal else 0) ≤
          ∑ t, if t.2.2 = false then |(P0 t).toReal - (P1 t).toReal| else 0 :=
        Finset.sum_le_sum fun t _ ↦ by
          split_ifs
          · exact le_abs_self _
          · exact le_rfl
      have htot : (∑ t, if t.2.2 = true then |(P0 t).toReal - (P1 t).toReal| else 0) +
          (∑ t, if t.2.2 = false then |(P0 t).toReal - (P1 t).toReal| else 0) =
          ∑ t, |(P0 t).toReal - (P1 t).toReal| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        cases t.2.2 <;> simp
      linarith
    linarith
  have hhell_ge : (1 / 500000 : ℝ) ≤ hellingerSq P0 P1 := by
    have hd := dist_le_sqrt_two_mul_hellingerDist P0 P1
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 500) (hdist_ge.trans hd) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num), hellingerDist_sq] at hsq
    linarith
  -- Step 2: Average `hellingerSq` over coordinate `i : Fin k` and selector `d : Fin k → Bool`.
  have havg_hell : (k : ℝ) / 500000 ≤
      ∑ i : Fin k, hellingerSq P0 ((disjOneAtVec k i).bind fun xy ↦ outView π xy.1 xy.2) := by
    have hP1 : P1 = (uniformOfFintype (Fin k)).bind fun i ↦
        (disjOneAtVec k i).bind fun xy ↦ outView π xy.1 xy.2 := by
      simp only [P1, disjOneVec_eq_bind, PMF.bind_bind]
    have hP0 : P0 = (uniformOfFintype (Fin k)).bind fun _ ↦ P0 := by
      simp [PMF.bind_const]
    have hconv := hellingerSq_bind_le_sum (uniformOfFintype (Fin k)) (fun _ ↦ P0)
      (fun i ↦ (disjOneAtVec k i).bind fun xy ↦ outView π xy.1 xy.2)
    rw [← hP0, ← hP1, tsum_fintype] at hconv
    simp only [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum] at hconv
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left (hhell_ge.trans hconv) hk_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
    linarith
  have hcoord_hell (i : Fin k) := disjBYJKSVec_coord_hell_le π i
  let μd : (Fin k → Bool) → PMF ((Fin k → Bool) × (Fin k → Bool)) := disjSelectorLaw
  have hMI_d (d : Fin k → Bool) := disjBYJKSVec_MI_of_selector π d
  -- Step 5: Average `hMI_d` over `d : Fin k → Bool` and relate to `π.infoCost (disjZeroVec k)`.
  have havg_IC : (1 / 4 : ℝ) * ∑ i : Fin k, ∑ d : Fin k → Bool,
      ((uniformOfFintype (Fin k → Bool) d).toReal *
        (hellingerSq (coordBlockView π i d false false) (coordBlockView π i d false true) +
          hellingerSq (coordBlockView π i d false false) (coordBlockView π i d true false))) ≤
      (∑ d : Fin k → Bool,
        (uniformOfFintype (Fin k → Bool) d).toReal * π.infoCost (μd d)) + 2 := by
    have h1 := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hMI_d d)
        (ENNReal.toReal_nonneg (a := uniformOfFintype (Fin k → Bool) d))
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul] at h1
    have hflip (i : Fin k) :
        (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
          (if d i then hellingerSq (coordBlockView π i d false false)
              (coordBlockView π i d true false)
            else hellingerSq (coordBlockView π i d false false)
              (coordBlockView π i d false true))) =
        (1 / 2 : ℝ) * ∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
          (hellingerSq (coordBlockView π i d false false) (coordBlockView π i d false true) +
            hellingerSq (coordBlockView π i d false false) (coordBlockView π i d true false)) := by
      let boolNot : Bool ≃ Bool :=
        { toFun := (!·), invFun := (!·), left_inv := Bool.not_not, right_inv := Bool.not_not }
      let swap_i : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.piCongrRight fun j ↦
        if j = i then boolNot else Equiv.refl Bool
      have hcbv (d : Fin k → Bool) (u v : Bool) :
          coordBlockView π i (swap_i d) u v = coordBlockView π i d u v :=
        coordBlockView_congr_ne π i (fun j hji ↦ by simp [swap_i, hji]) u v
      have hsum_swap :
          (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
            (if d i then hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false)
              else hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d false true))) =
          (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
            (if d i then hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d false true)
              else hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false))) := by
        rw [← Fintype.sum_equiv swap_i _ _ fun d ↦ ?_]
        have hsi : swap_i d i = !(d i) := by simp [swap_i, boolNot]
        rw [uniformOfFintype_apply, uniformOfFintype_apply, hsi]
        simp only [hcbv]
        cases d i <;> rfl
      have hadd : (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
            (if d i then hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false)
              else hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d false true))) +
          (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
            (if d i then hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d false true)
              else hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false))) =
          ∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
            (hellingerSq (coordBlockView π i d false false) (coordBlockView π i d false true) +
              hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        cases d i <;> simp <;> ring
      linarith
    have hcomm : (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
          ((1 / 2 : ℝ) * ∑ i : Fin k,
            if d i then hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false)
              else hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d false true))) =
        (1 / 4 : ℝ) * ∑ i : Fin k, ∑ d : Fin k → Bool,
          (uniformOfFintype (Fin k → Bool) d).toReal *
            (hellingerSq (coordBlockView π i d false false) (coordBlockView π i d false true) +
              hellingerSq (coordBlockView π i d false false)
                (coordBlockView π i d true false)) := by
      have hstep : (∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
            ((1 / 2 : ℝ) * ∑ i : Fin k,
              if d i then hellingerSq (coordBlockView π i d false false)
                  (coordBlockView π i d true false)
                else hellingerSq (coordBlockView π i d false false)
                  (coordBlockView π i d false true))) =
          (1 / 2 : ℝ) * ∑ i : Fin k, ∑ d : Fin k → Bool,
            (uniformOfFintype (Fin k → Bool) d).toReal *
              (if d i then hellingerSq (coordBlockView π i d false false)
                  (coordBlockView π i d true false)
                else hellingerSq (coordBlockView π i d false false)
                  (coordBlockView π i d false true)) := by
        simp_rw [← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hstep]
      simp_rw [hflip, ← Finset.mul_sum]
      ring
    linarith
  -- Step 6: `∑ d, p(d) IC(μd d) ≤ IC(disjZeroVec k) ≤ 2 * IC(disjBYJKSVec k)`.
  have hD_le_zero :
      (∑ d : Fin k → Bool,
        (uniformOfFintype (Fin k → Bool) d).toReal * π.infoCost (μd d)) ≤
      π.infoCost (disjZeroVec k) := by
    let νJ : PMF ((Fin k → Bool) × π.Outcome) :=
      (uniformOfFintype (Fin k → Bool)).bind fun d ↦
        (π.fullLaw (μd d)).map fun ω ↦ (d, ω)
    have hmarg_ω : νJ.map Prod.snd = π.fullLaw (disjZeroVec k) := by
      have h1 : νJ.map Prod.snd =
          π.fullLaw ((uniformOfFintype (Fin k → Bool)).bind μd) := by
        rw [CommProtocol.fullLaw_bind]
        simp only [νJ, PMF.map_bind, PMF.map_comp]
        refine congrArg (PMF.bind _) (funext fun d ↦ ?_)
        exact PMF.map_id _
      rw [h1, show (uniformOfFintype (Fin k → Bool)).bind μd = disjZeroVec k from
        bind_disjSelectorLaw_eq_disjZeroVec k]
    have hcond_d (d : Fin k → Bool) :
        (conditionalSnd (νJ.map fun p ↦ (p.1, p)) d).map Prod.snd = π.fullLaw (μd d) := by
      have hfd : (νJ.map Prod.fst) d = uniformOfFintype (Fin k → Bool) d := by
        simp only [νJ, PMF.map_bind, PMF.map_comp]
        have hc (d' : Fin k → Bool) :
            (π.fullLaw (μd d')).map (Prod.fst ∘ fun ω ↦ (d', ω)) = PMF.pure d' := by
          change (π.fullLaw (μd d')).map (Function.const π.Outcome d') = PMF.pure d'
          exact PMF.map_const _ _
        simp_rw [hc, PMF.bind_pure]
      have hne : (νJ.map Prod.fst) d ≠ 0 := by
        rw [hfd, uniformOfFintype_apply]; exact ENNReal.inv_ne_zero.mpr (by simp)
      ext ω
      rw [PMF.map_apply, tsum_eq_single (d, ω)]
      · simp only [↓reduceIte]
        rw [conditionalSnd_map_prodMk_apply νJ Prod.fst hne, hfd]
        simp only [↓reduceIte]
        dsimp only [νJ]
        rw [PMF.bind_apply, tsum_eq_single d]
        · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
            ENNReal.mul_div_right_comm,
            ENNReal.div_self (by simp [uniformOfFintype_apply]) (PMF.apply_ne_top _ _), one_mul]
        · intro d' hd'
          rw [mul_eq_zero]; right; rw [PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun _ ↦ by
            rw [ite_eq_right]; intro h; exact hd' (congrArg Prod.fst h).symm
      · rintro ⟨d', ω'⟩ hne'
        by_cases hω : ω' = ω
        · subst hω
          have hd' : d' ≠ d := fun h ↦ hne' (by subst h; rfl)
          rw [ite_eq_left rfl, conditionalSnd_map_prodMk_apply νJ Prod.fst hne]
          simp [hd']
        · rw [ite_eq_right (fun h ↦ absurd h.symm hω)]
    have hind_M : condMutualInfo (νJ.map fun p ↦
        (((p.2.2.1, p.2.2.2.1), p.2.1), p.1, π.transcriptOf p.2)) = 0 := by
      refine condMutualInfo_eq_zero_of_apply_eq_mul _
        (fun c d ↦ uniformOfFintype (Fin k → Bool) d * μd d (c.2, c.1.1))
        (fun c m ↦ π.pubDist c.1.2 * π.aliceWeight m c.1.2 c.2 * π.bobWeightObs m c.1.2 c.1.1)
        fun ⟨⟨y, pub⟩, x⟩ d m ↦ ?_
      rw [PMF.map_apply]
      trans uniformOfFintype (Fin k → Bool) d *
          ((π.fullLaw (μd d)).map fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω)) (x, y, pub, m)
      · rw [tsum_prod', tsum_eq_single d]
        · rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ω ↦ ?_
          have hν : νJ (d, ω) = uniformOfFintype (Fin k → Bool) d * π.fullLaw (μd d) ω := by
            dsimp only [νJ]
            rw [PMF.bind_apply, tsum_eq_single d]
            · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
            · intro d' hd'
              rw [mul_eq_zero]; right; rw [PMF.map_apply]
              exact tsum_eq_zero_iff.mpr fun _ ↦ by
                rw [ite_eq_right]; intro h; exact hd' (congrArg Prod.fst h).symm
          by_cases h : (x, y, pub, m) = (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω)
          · have h' : (((y, pub), x), d, m) =
                (((ω.2.1, ω.2.2.1), ω.1), d, π.transcriptOf ω) := by
              simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨⟨h.2.1, h.2.2.1⟩, h.1⟩, trivial, h.2.2.2⟩
            rw [ite_eq_left h, ite_eq_left h', hν]
          · have h' : (((y, pub), x), d, m) ≠
                (((ω.2.1, ω.2.2.1), ω.1), d, π.transcriptOf ω) := by
              intro hc; apply h; simp only [Prod.mk.injEq] at hc ⊢
              exact ⟨hc.1.2, hc.1.1.1, hc.1.1.2, hc.2.2⟩
            rw [ite_eq_right (fun hc ↦ absurd hc h), ite_eq_right (fun hc ↦ absurd hc h'), mul_zero]
        · intro d' hd'
          exact tsum_eq_zero_iff.mpr fun _ ↦ by
            rw [ite_eq_right]; intro h; exact hd' (congrArg (fun t ↦ t.2.1) h).symm
      · rw [π.joint_X_Y_R_M_apply]; dsimp only; ring
    have hind_M' : condMutualInfo (νJ.map fun p ↦
        (((p.2.1, p.2.2.2.1), p.2.2.1), p.1, π.transcriptOf p.2)) = 0 := by
      have hre := condMutualInfo_map_congr_cond νJ (fun p ↦ p.1) (fun p ↦ π.transcriptOf p.2)
        (C := fun p ↦ ((p.2.2.1, p.2.2.2.1), p.2.1))
        (C' := fun p ↦ ((p.2.1, p.2.2.2.1), p.2.2.1))
        (e := fun t : ((Fin k → Bool) × π.Pub) × (Fin k → Bool) ↦ ((t.2, t.1.2), t.1.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
      exact hre.trans hind_M
    have hA_le := condMutualInfo_le_of_condIndep νJ (fun p ↦ (p.2.2.1, p.2.2.2.1)) (fun p ↦ p.1)
      (fun p ↦ p.2.1) (fun p ↦ π.transcriptOf p.2) hind_M
    have hB_le := condMutualInfo_le_of_condIndep νJ (fun p ↦ (p.2.1, p.2.2.2.1)) (fun p ↦ p.1)
      (fun p ↦ p.2.2.1) (fun p ↦ π.transcriptOf p.2) hind_M'
    have hA_sum : condMutualInfo (νJ.map fun p ↦
          (((p.2.2.1, p.2.2.2.1), p.1), p.2.1, π.transcriptOf p.2)) =
        ∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
          condMutualInfo ((π.fullLaw (μd d)).map fun ω ↦
            ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) := by
      rw [condMutualInfo_map_congr_cond νJ (fun p ↦ p.2.1) (fun p ↦ π.transcriptOf p.2)
        (C := fun p ↦ (p.1, (p.2.2.1, p.2.2.2.1))) (C' := fun p ↦ ((p.2.2.1, p.2.2.2.1), p.1))
        (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl),
        condMutualInfo_map_eq_sum_cond]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hfd : (νJ.map Prod.fst) d = uniformOfFintype (Fin k → Bool) d := by
        simp only [νJ, PMF.map_bind, PMF.map_comp]
        have hc (d' : Fin k → Bool) :
            (π.fullLaw (μd d')).map (Prod.fst ∘ fun ω ↦ (d', ω)) = PMF.pure d' := by
          change (π.fullLaw (μd d')).map (Function.const π.Outcome d') = PMF.pure d'
          exact PMF.map_const _ _
        simp_rw [hc, PMF.bind_pure]
      rw [hfd, ← hcond_d d, PMF.map_comp]; rfl
    have hB_sum : condMutualInfo (νJ.map fun p ↦
          (((p.2.1, p.2.2.2.1), p.1), p.2.2.1, π.transcriptOf p.2)) =
        ∑ d : Fin k → Bool, (uniformOfFintype (Fin k → Bool) d).toReal *
          condMutualInfo ((π.fullLaw (μd d)).map fun ω ↦
            ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) := by
      rw [condMutualInfo_map_congr_cond νJ (fun p ↦ p.2.2.1) (fun p ↦ π.transcriptOf p.2)
        (C := fun p ↦ (p.1, (p.2.1, p.2.2.2.1))) (C' := fun p ↦ ((p.2.1, p.2.2.2.1), p.1))
        (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl),
        condMutualInfo_map_eq_sum_cond]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hfd : (νJ.map Prod.fst) d = uniformOfFintype (Fin k → Bool) d := by
        simp only [νJ, PMF.map_bind, PMF.map_comp]
        have hc (d' : Fin k → Bool) :
            (π.fullLaw (μd d')).map (Prod.fst ∘ fun ω ↦ (d', ω)) = PMF.pure d' := by
          change (π.fullLaw (μd d')).map (Function.const π.Outcome d') = PMF.pure d'
          exact PMF.map_const _ _
        simp_rw [hc, PMF.bind_pure]
      rw [hfd, ← hcond_d d, PMF.map_comp]; rfl
    have hIC_zero : π.infoCost (disjZeroVec k) =
        condMutualInfo (νJ.map fun p ↦ ((p.2.2.1, p.2.2.2.1), p.2.1, π.transcriptOf p.2)) +
          condMutualInfo (νJ.map fun p ↦ ((p.2.1, p.2.2.2.1), p.2.2.1, π.transcriptOf p.2)) := by
      rw [infoCost_eq_add, ← hmarg_ω, PMF.map_comp, PMF.map_comp]; rfl
    rw [hIC_zero]
    simp_rw [infoCost_eq_add, mul_add, Finset.sum_add_distrib]
    linarith
  have hzero_le_two_IC : (1 / 2 : ℝ) * π.infoCost (disjZeroVec k) ≤
      π.infoCost (disjBYJKSVec k hk) := by
    let νB := π.fullLaw (disjBYJKSVec k hk)
    let B : π.Outcome → Bool := fun ω ↦ uniqueDisjVec k ω.1 ω.2.1
    have hB_detA : condMutualInfo (νB.map fun ω ↦
        (((ω.2.1, ω.2.2.1), ω.1), B ω, π.transcriptOf ω)) = 0 := by
      rw [condMutualInfo_map_symm]
      exact condMutualInfo_map_eq_zero_of_determined νB _ (fun ω ↦ π.transcriptOf ω) B
        (fun c ↦ uniqueDisjVec k c.2 c.1.1) (fun _ _ ↦ rfl)
    have hB_detB : condMutualInfo (νB.map fun ω ↦
        (((ω.1, ω.2.2.1), ω.2.1), B ω, π.transcriptOf ω)) = 0 := by
      rw [condMutualInfo_map_symm]
      exact condMutualInfo_map_eq_zero_of_determined νB _ (fun ω ↦ π.transcriptOf ω) B
        (fun c ↦ uniqueDisjVec k c.1.1 c.2) (fun _ _ ↦ rfl)
    have hA_le := condMutualInfo_le_of_condIndep νB (fun ω ↦ (ω.2.1, ω.2.2.1)) B
      (fun ω ↦ ω.1) π.transcriptOf hB_detA
    have hB_le := condMutualInfo_le_of_condIndep νB (fun ω ↦ (ω.1, ω.2.2.1)) B
      (fun ω ↦ ω.2.1) π.transcriptOf hB_detB
    have hfull_split : νB = (uniformOfFintype Bool).bind fun b ↦
        if b then π.fullLaw (disjOneVec k hk) else π.fullLaw (disjZeroVec k) := by
      dsimp only [νB]
      rw [disjBYJKSVec_eq_bind, CommProtocol.fullLaw_bind]
      refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun b ↦ ?_)
      cases b <;> rfl
    have hB_marg : (νB.map B) false = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, hfull_split]
      trans ∑' ω : π.Outcome, (2 : ℝ≥0∞)⁻¹ * π.fullLaw (disjZeroVec k) ω
      · refine tsum_congr fun ω ↦ ?_
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
          Bool.false_eq_true]
        by_cases hB : false = B ω
        · rw [ite_eq_left hB]
          have h10 : π.fullLaw (disjOneVec k hk) ω = 0 := by
            by_contra hne
            have hxy : (ω.1, ω.2.1) ∈ (disjOneVec k hk).support := by
              rw [PMF.mem_support_iff]; intro hz; apply hne; rw [π.fullLaw_apply, hz]; simp
            exact Bool.noConfusion (hB.trans (hone_int _ hxy))
          simp [h10]
        · rw [ite_eq_right (fun h ↦ absurd h hB)]
          have h00 : π.fullLaw (disjZeroVec k) ω = 0 := by
            by_contra hne
            have hxy : (ω.1, ω.2.1) ∈ (disjZeroVec k).support := by
              rw [PMF.mem_support_iff]; intro hz; apply hne; rw [π.fullLaw_apply, hz]; simp
            exact hB (hzero_disj _ hxy).symm
          simp [h00]
      · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    have hcond_false : conditionalSnd (νB.map fun ω ↦ (B ω, ω)) false =
        π.fullLaw (disjZeroVec k) := by
      have hne : (νB.map B) false ≠ 0 := by
        rw [hB_marg]; exact ENNReal.inv_ne_zero.mpr (by norm_num)
      ext ω
      rw [conditionalSnd_map_prodMk_apply νB B hne, hB_marg]
      by_cases hB : B ω = false
      · rw [ite_eq_left hB, hfull_split, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
          Bool.false_eq_true]
        have h10 : π.fullLaw (disjOneVec k hk) ω = 0 := by
          by_contra hne'
          have hxy : (ω.1, ω.2.1) ∈ (disjOneVec k hk).support := by
            rw [PMF.mem_support_iff]; intro hz; apply hne'; rw [π.fullLaw_apply, hz]; simp
          exact Bool.noConfusion (hB.symm.trans (hone_int _ hxy))
        rw [h10, mul_zero, zero_add, ENNReal.mul_div_right_comm,
          ENNReal.div_self (ENNReal.inv_ne_zero.mpr (by norm_num)) (by simp), one_mul]
      · rw [ite_eq_right (fun h ↦ absurd h hB), ENNReal.zero_div]
        symm
        by_contra hne'
        have hxy : (ω.1, ω.2.1) ∈ (disjZeroVec k).support := by
          rw [PMF.mem_support_iff]; intro hz; apply hne'; rw [π.fullLaw_apply, hz]; simp
        exact hB (hzero_disj _ hxy)
    have hA_split : (1 / 2 : ℝ) *
        condMutualInfo ((π.fullLaw (disjZeroVec k)).map fun ω ↦
          ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) ≤
        condMutualInfo (νB.map fun ω ↦ (((ω.2.1, ω.2.2.1), B ω), ω.1, π.transcriptOf ω)) := by
      have hrhs : condMutualInfo (νB.map fun ω ↦
            (((ω.2.1, ω.2.2.1), B ω), ω.1, π.transcriptOf ω)) =
          ((νB.map B) true).toReal *
            condMutualInfo ((conditionalSnd (νB.map fun ω ↦ (B ω, ω)) true).map fun ω ↦
              ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) +
          (1 / 2 : ℝ) * condMutualInfo ((π.fullLaw (disjZeroVec k)).map fun ω ↦
            ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) := by
        rw [condMutualInfo_map_congr_cond νB (fun ω ↦ ω.1) π.transcriptOf
          (C := fun ω ↦ (B ω, (ω.2.1, ω.2.2.1))) (C' := fun ω ↦ ((ω.2.1, ω.2.2.1), B ω))
          (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl),
          condMutualInfo_map_eq_sum_cond, Fintype.sum_bool, hB_marg, hcond_false]
        simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      have hnn : 0 ≤ ((νB.map B) true).toReal *
          condMutualInfo ((conditionalSnd (νB.map fun ω ↦ (B ω, ω)) true).map fun ω ↦
            ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) :=
        mul_nonneg ENNReal.toReal_nonneg (condMutualInfo_nonneg _)
      linarith
    have hB_split : (1 / 2 : ℝ) *
        condMutualInfo ((π.fullLaw (disjZeroVec k)).map fun ω ↦
          ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) ≤
        condMutualInfo (νB.map fun ω ↦ (((ω.1, ω.2.2.1), B ω), ω.2.1, π.transcriptOf ω)) := by
      have hrhs : condMutualInfo (νB.map fun ω ↦
            (((ω.1, ω.2.2.1), B ω), ω.2.1, π.transcriptOf ω)) =
          ((νB.map B) true).toReal *
            condMutualInfo ((conditionalSnd (νB.map fun ω ↦ (B ω, ω)) true).map fun ω ↦
              ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) +
          (1 / 2 : ℝ) * condMutualInfo ((π.fullLaw (disjZeroVec k)).map fun ω ↦
            ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) := by
        rw [condMutualInfo_map_congr_cond νB (fun ω ↦ ω.2.1) π.transcriptOf
          (C := fun ω ↦ (B ω, (ω.1, ω.2.2.1))) (C' := fun ω ↦ ((ω.1, ω.2.2.1), B ω))
          (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl),
          condMutualInfo_map_eq_sum_cond, Fintype.sum_bool, hB_marg, hcond_false]
        simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      have hnn : 0 ≤ ((νB.map B) true).toReal *
          condMutualInfo ((conditionalSnd (νB.map fun ω ↦ (B ω, ω)) true).map fun ω ↦
            ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) :=
        mul_nonneg ENNReal.toReal_nonneg (condMutualInfo_nonneg _)
      linarith
    rw [infoCost_eq_add, infoCost_eq_add]
    linarith
  -- Step 7: Combine Steps 2–6.
  have hsum_coord : (k : ℝ) / 500000 ≤
      (7 / 2 : ℝ) * ∑ i : Fin k, ∑ d : Fin k → Bool,
        ((uniformOfFintype (Fin k → Bool) d).toReal *
          (hellingerSq (coordBlockView π i d false false) (coordBlockView π i d false true) +
            hellingerSq (coordBlockView π i d false false) (coordBlockView π i d true false))) := by
    rw [Finset.mul_sum]
    exact havg_hell.trans (Finset.sum_le_sum fun i _ ↦ hcoord_hell i)
  linarith

/-- Lower bound on `IC(π)` under `disjSmallVec k`: `1 / 1000000 ≤ π.infoCost`. -/
private theorem disjSmallVec_info_lb {k : ℕ} (hk : 1 ≤ k)
    (π : CommProtocol (Fin k → Bool) (Fin k → Bool) Bool)
    (hcorr : (501 / 1000 : ℝ) ≤
      π.successProb (disjSmallVec k hk) (fun x y a ↦ a = uniqueDisjVec k x y)) :
    (1 / 1000000 : ℝ) ≤ π.infoCost (disjSmallVec k hk) := by
  classical
  let x₀ : Fin k → Bool := fun _ ↦ false
  let x₁ : Fin k → Bool := fun i ↦ decide (i.val = 0)
  let y₀ : Fin k → Bool := fun i ↦ decide (i.val = 0)
  have hne_x : x₀ ≠ x₁ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    simp [x₀, x₁] at this
  have hdisj0 : uniqueDisjVec k x₀ y₀ = false :=
    uniqueDisjVec_eq_false_iff.mpr fun _ h ↦ by simp [x₀] at h
  have hdisj1 : uniqueDisjVec k x₁ y₀ = true :=
    uniqueDisjVec_eq_true_iff.mpr ⟨⟨0, by omega⟩, by simp [x₁], by simp [y₀]⟩
  let P₀ := outView π x₀ y₀
  let P₁ := outView π x₁ y₀
  have hfull_eq : π.fullLaw (disjSmallVec k hk) =
      (uniformOfFintype Bool).bind fun b ↦
        π.fullLaw (PMF.pure (if b then x₁ else x₀, y₀)) := by
    rw [disjSmallVec_eq_map, CommProtocol.fullLaw_map]
    refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun b ↦ ?_)
    cases b <;> simp [x₀, x₁, y₀]
  have hP_eq : ((π.fullLaw (disjSmallVec k hk)).map fun ω ↦
        (ω.1, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) =
      ((uniformOfFintype Bool).bind fun b ↦
        (if b then P₁ else P₀).map fun t ↦ (if b then x₁ else x₀, t)) := by
    rw [hfull_eq, PMF.map_bind]
    refine congrArg (PMF.bind (uniformOfFintype Bool)) (funext fun b ↦ ?_)
    have hsupp : ∀ ω ∈ (π.fullLaw (PMF.pure (if b then x₁ else x₀, y₀))).support,
        ω.1 = if b then x₁ else x₀ := fun ω hω ↦ by
      rw [PMF.mem_support_iff, π.fullLaw_apply] at hω
      by_contra hne
      apply hω
      have : (ω.1, ω.2.1) ≠ (if b then x₁ else x₀, y₀) := fun h ↦ hne (congrArg Prod.fst h)
      simp [PMF.pure_apply, this]
    rw [show (if b then P₁ else P₀) = outView π (if b then x₁ else x₀) y₀ by cases b <;> rfl,
      outView_eq_map, PMF.map_comp]
    ext p
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases h0 : π.fullLaw (PMF.pure (if b then x₁ else x₀, y₀)) ω = 0
    · simp [h0]
    · rw [hsupp ω ((PMF.mem_support_iff _ _).mpr h0)]; rfl
  -- From `successProb ≥ 501 / 1000`, `dist P₀ P₁ ≥ 1 / 500`, so `h²(P₀, P₁) ≥ 1 / 500000`.
  have hsuc : π.successProb (disjSmallVec k hk) (fun x y a ↦ a = uniqueDisjVec k x y) =
      (1 / 2 : ℝ) * (P₀.toOuterMeasure {t | t.2.2 = false}).toReal +
        (1 / 2 : ℝ) * (P₁.toOuterMeasure {t | t.2.2 = true}).toReal := by
    rw [successProb, toOuterMeasure_toReal_eq_sum_ite, hfull_eq]
    have hsum_b (ω : π.Outcome) :
        (((uniformOfFintype Bool).bind fun b ↦
            π.fullLaw (PMF.pure (if b then x₁ else x₀, y₀))) ω).toReal =
          (1 / 2 : ℝ) * (π.fullLaw (PMF.pure (x₀, y₀)) ω).toReal +
            (1 / 2 : ℝ) * (π.fullLaw (PMF.pure (x₁, y₀)) ω).toReal := by
      simpa using bind_uniform_bool_toReal
        (fun b ↦ π.fullLaw (PMF.pure (if b then x₁ else x₀, y₀))) ω
    simp_rw [hsum_b, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 2
    · rw [show P₀ = (π.fullLaw (PMF.pure (x₀, y₀))).map fun ω ↦
          (π.transcriptOf ω, ω.2.2.1, π.outOf ω) from rfl,
        PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h0 : π.fullLaw (PMF.pure (x₀, y₀)) ω = 0
      · simp [h0]
      · have hxy : (ω.1, ω.2.1) = (x₀, y₀) := by
          by_contra hne; apply h0; rw [π.fullLaw_apply]; simp [PMF.pure_apply, hne]
        rcases Prod.mk.inj hxy with ⟨h1, h2⟩
        simp [Set.mem_ofPred_eq, h1, h2, hdisj0]
    · rw [show P₁ = (π.fullLaw (PMF.pure (x₁, y₀))).map fun ω ↦
          (π.transcriptOf ω, ω.2.2.1, π.outOf ω) from rfl,
        PMF.toOuterMeasure_map_apply, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h0 : π.fullLaw (PMF.pure (x₁, y₀)) ω = 0
      · simp [h0]
      · have hxy : (ω.1, ω.2.1) = (x₁, y₀) := by
          by_contra hne; apply h0; rw [π.fullLaw_apply]; simp [PMF.pure_apply, hne]
        rcases Prod.mk.inj hxy with ⟨h1, h2⟩
        simp [Set.mem_ofPred_eq, h1, h2, hdisj1]
  have hcomp0 : (P₀.toOuterMeasure {t | t.2.2 = false}).toReal +
      (P₀.toOuterMeasure {t | t.2.2 = true}).toReal = 1 := by
    rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite,
      ← Finset.sum_add_distrib]
    trans ∑ t : π.Transcript × π.Pub × Bool, (P₀ t).toReal
    · refine Finset.sum_congr rfl fun ⟨_, _, b⟩ _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      cases b <;> simp
    · exact sum_toReal P₀
  have hdist_ge : (1 / 500 : ℝ) ≤ dist P₀ P₁ := by
    have hdiff : (1 / 500 : ℝ) ≤ (P₁.toOuterMeasure {t | t.2.2 = true}).toReal -
        (P₀.toOuterMeasure {t | t.2.2 = true}).toReal := by linarith
    have hle : (P₁.toOuterMeasure {t | t.2.2 = true}).toReal -
        (P₀.toOuterMeasure {t | t.2.2 = true}).toReal ≤ dist P₀ P₁ := by
      rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite, dist_eq]
      have hsub : (∑ t, (P₁ t).toReal * if t ∈ {t | t.2.2 = true} then (1 : ℝ) else 0) -
          (∑ t, (P₀ t).toReal * if t ∈ {t | t.2.2 = true} then (1 : ℝ) else 0) =
          ∑ t, if t.2.2 = true then (P₁ t).toReal - (P₀ t).toReal else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t.2.2 = true <;> simp [Set.mem_ofPred_eq, ht]
      have hcompl : (∑ t, if t.2.2 = true then (P₁ t).toReal - (P₀ t).toReal else 0) =
          ∑ t, if t.2.2 = false then (P₀ t).toReal - (P₁ t).toReal else 0 := by
        have hz : ∑ t, ((P₁ t).toReal - (P₀ t).toReal) = 0 := by
          rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
        have hpart : ∑ t, ((P₁ t).toReal - (P₀ t).toReal) =
            (∑ t, if t.2.2 = true then (P₁ t).toReal - (P₀ t).toReal else 0) -
              ∑ t, if t.2.2 = false then (P₀ t).toReal - (P₁ t).toReal else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; cases t.2.2 <;> simp
        linarith
      have h1 : (∑ t, if t.2.2 = true then (P₁ t).toReal - (P₀ t).toReal else 0) ≤
          ∑ t, if t.2.2 = true then |(P₀ t).toReal - (P₁ t).toReal| else 0 :=
        Finset.sum_le_sum fun t _ ↦ by
          split_ifs
          · rw [abs_sub_comm]; exact le_abs_self _
          · exact le_rfl
      have h2 : (∑ t, if t.2.2 = false then (P₀ t).toReal - (P₁ t).toReal else 0) ≤
          ∑ t, if t.2.2 = false then |(P₀ t).toReal - (P₁ t).toReal| else 0 :=
        Finset.sum_le_sum fun t _ ↦ by
          split_ifs
          · exact le_abs_self _
          · exact le_rfl
      have htot : (∑ t, if t.2.2 = true then |(P₀ t).toReal - (P₁ t).toReal| else 0) +
          (∑ t, if t.2.2 = false then |(P₀ t).toReal - (P₁ t).toReal| else 0) =
          ∑ t, |(P₀ t).toReal - (P₁ t).toReal| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_; cases t.2.2 <;> simp
      linarith
    linarith
  have hhell : (1 / 500000 : ℝ) ≤ hellingerSq P₀ P₁ := by
    have hd := dist_le_sqrt_two_mul_hellingerDist P₀ P₁
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 500) (hdist_ge.trans hd) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num), hellingerDist_sq] at hsq
    linarith
  -- Step 2: `(1/2) h²(P₀, P₁) ≤ I(X ; (M, R, A)) = I(X ; (M, A) | Y, R) = I(X ; M | Y, R) ≤ IC`.
  set ν := π.fullLaw (disjSmallVec k hk)
  have hMI_ge : (1 / 1000000 : ℝ) ≤
      mutualInfo (ν.map fun ω ↦ (ω.1, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) := by
    have h1 := half_hellingerSq_le_mutualInfo_bool P₀ P₁
    let J := (uniformOfFintype Bool).bind fun b ↦ (if b then P₁ else P₀).map fun t ↦ (b, t)
    let inj : Bool → (Fin k → Bool) := fun b ↦ if b then x₁ else x₀
    have hinj : Function.Injective inj := fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · exact (hne_x h).elim
      · exact (hne_x h.symm).elim
      · rfl
    have hmap : ν.map (fun ω ↦ (ω.1, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) =
        J.map (Prod.map inj id) := by
      rw [hP_eq]
      simp only [J, PMF.map_bind, PMF.map_comp]
      rfl
    have hMI_eq : mutualInfo (J.map (Prod.map inj id)) = mutualInfo J := by
      have hid : (fun p : Bool × (π.Transcript × π.Pub × Bool) ↦ (p.1, p.2)) = id :=
        funext fun ⟨_, _⟩ ↦ rfl
      have hJ : mutualInfo J = entropy (J.map Prod.fst) + entropy (J.map Prod.snd) - entropy J := by
        simpa only [hid, PMF.map_id] using mutualInfo_map J Prod.fst Prod.snd
      have hJm : mutualInfo (J.map (Prod.map inj id)) =
          entropy (J.map (inj ∘ Prod.fst)) + entropy (J.map Prod.snd) -
            entropy (J.map (Prod.map inj id)) := by
        have hpm : Prod.map inj (id : π.Transcript × π.Pub × Bool → _) =
            fun ω ↦ ((inj ∘ Prod.fst) ω, ω.2) := rfl
        rw [hpm]
        exact mutualInfo_map J (inj ∘ Prod.fst) Prod.snd
      rw [hJm, hJ, ← PMF.map_comp, entropy_map_of_injective _ hinj,
        entropy_map_of_injective _ (hinj.prodMap Function.injective_id)]
    rw [hmap, hMI_eq]; linarith
  have hY_const : ∀ ω ∈ ν.support, ω.2.1 = y₀ := fun ω hω ↦ by
    rw [PMF.mem_support_iff, π.fullLaw_apply] at hω
    have hμ : (ω.1, ω.2.1) ∈ (disjSmallVec k hk).support := by
      rw [PMF.mem_support_iff]; intro hz; apply hω; simp [hz]
    rw [disjSmallVec_eq_map, PMF.mem_support_map_iff] at hμ
    rcases hμ with ⟨b, _, hb⟩
    exact (Prod.mk.inj hb).2.symm
  have hXR_ind : mutualInfo (ν.map fun ω ↦ (ω.2.2.1, ω.1)) = 0 := by
    have h1 : (ν.map fun ω ↦ (ω.2.2.1, ω.1)) =
        π.pubDist.bind fun pub' ↦ ((disjSmallVec k hk).map Prod.fst).map fun x' ↦ (pub', x') := by
      have hstep : (ν.map fun ω ↦ (ω.2.2.1, ω.1)) =
          (disjSmallVec k hk).bind fun xy ↦ π.pubDist.bind fun pub' ↦ PMF.pure (pub', xy.1) :=
        CommProtocol.map_fullLaw_of_inputs_pub π (disjSmallVec k hk) (fun x _ pub' ↦ (pub', x))
      rw [hstep]
      ext ⟨p₀, x₀'⟩
      rw [PMF.bind_apply, PMF.bind_apply]
      simp_rw [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
      rw [tsum_fintype, tsum_fintype]
      simp_rw [tsum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pub' _ ↦ ?_
      rw [← Finset.mul_sum]
      trans π.pubDist pub' * ∑ xy, if (p₀, x₀') = (pub', xy.1) then disjSmallVec k hk xy else 0
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ ↦ ?_
        split_ifs <;> ring
      · congr 1
        by_cases hp : p₀ = pub'
        · subst hp
          simp only [Prod.mk.injEq, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun xy _ ↦ ?_
          by_cases h : x₀' = xy.1 <;> simp [h]
        · simp only [Prod.mk.injEq, hp, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [h1]
    exact mutualInfo_bind_map_prodMk _ _
  have hMI_eq_cond : mutualInfo (ν.map fun ω ↦ (ω.1, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) =
      condMutualInfo (ν.map fun ω ↦
        ((ω.2.1, ω.2.2.1), ω.1, (π.transcriptOf ω, π.outOf ω))) := by
    rw [mutualInfo_map, condMutualInfo_map]
    rw [mutualInfo_map] at hXR_ind
    have e1 : entropy (ν.map fun ω ↦ (ω.2.1, ω.2.2.1)) = entropy (ν.map fun ω ↦ ω.2.2.1) :=
      entropy_map_eq_of_comp ν (e := fun pub : π.Pub ↦ (y₀, pub))
        (fun _ _ h ↦ (Prod.mk.inj h).2) (fun ω hω ↦ Prod.ext (hY_const ω hω) rfl)
    have e2 : entropy (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1)) =
        entropy (ν.map fun ω ↦ (ω.2.2.1, ω.1)) :=
      entropy_map_eq_of_comp ν (e := fun t : π.Pub × (Fin k → Bool) ↦ ((y₀, t.1), t.2))
        (fun _ _ h ↦ by grind) (fun ω hω ↦ Prod.ext (Prod.ext (hY_const ω hω) rfl) rfl)
    have e3 : entropy (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), (π.transcriptOf ω, π.outOf ω))) =
        entropy (ν.map fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω)) :=
      entropy_map_eq_of_comp ν
        (e := fun t : π.Transcript × π.Pub × Bool ↦ ((y₀, t.2.1), (t.1, t.2.2)))
        (fun _ _ h ↦ by grind) (fun ω hω ↦ Prod.ext (Prod.ext (hY_const ω hω) rfl) rfl)
    have e4 : entropy (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, (π.transcriptOf ω, π.outOf ω))) =
        entropy (ν.map fun ω ↦ (ω.1, (π.transcriptOf ω, ω.2.2.1, π.outOf ω))) :=
      entropy_map_eq_of_comp ν
        (e := fun t : (Fin k → Bool) × (π.Transcript × π.Pub × Bool) ↦
          ((y₀, t.2.2.1), t.1, (t.2.1, t.2.2.2)))
        (fun _ _ h ↦ by grind) (fun ω hω ↦ Prod.ext (Prod.ext (hY_const ω hω) rfl) rfl)
    linarith
  have hpair : condMutualInfo (ν.map fun ω ↦
        ((ω.2.1, ω.2.2.1), ω.1, (π.transcriptOf ω, π.outOf ω))) =
      condMutualInfo (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) := by
    rw [condMutualInfo_map_pair_right]
    have h0 : condMutualInfo (ν.map fun ω ↦
        (((ω.2.1, ω.2.2.1), π.transcriptOf ω), ω.1, π.outOf ω)) =
        0 := by
      have hre := condMutualInfo_map_congr_cond ν (fun ω ↦ ω.1) π.outOf
        (C := fun ω ↦ (π.transcriptOf ω, ω.2.1, ω.2.2.1))
        (C' := fun ω ↦ ((ω.2.1, ω.2.2.1), π.transcriptOf ω))
        (e := fun t : π.Transcript × (Fin k → Bool) × π.Pub ↦ ((t.2.1, t.2.2), t.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
      exact hre.trans (condMutualInfo_X_out_eq_zero π (disjSmallVec k hk))
    linarith
  have hnn : 0 ≤ condMutualInfo (ν.map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) :=
    condMutualInfo_nonneg _
  rw [infoCost_eq_add]
  linarith

/-- Hard distribution `disjDist k` on `Finset (Fin k) × Finset (Fin k)` for **Theorem 6.1**
(`thm:disj_info_lb`): uses `disjSmallVec` for `k < 28000000` and `disjBYJKSVec` for
`k ≥ 28000000`, transported along `vecToFinsetEquiv k`. -/
noncomputable def disjDist (k : ℕ) (hk : 1 ≤ k) : PMF (Finset (Fin k) × Finset (Fin k)) :=
  (if k < 28000000 then disjSmallVec k hk else disjBYJKSVec k hk).map
    fun xy ↦ (vecToFinsetEquiv k xy.1, vecToFinsetEquiv k xy.2)

/-- Every pair `(X, Y)` in the support of `disjDist k` satisfies `#(X ∩ Y) ≤ 1`. -/
theorem disjDist_card_inter_le_one {k : ℕ} (hk : 1 ≤ k) :
    ∀ p ∈ (disjDist k hk).support, (p.1 ∩ p.2).card ≤ 1 := by
  rintro ⟨X, Y⟩ hmem
  rw [disjDist, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨x, y⟩, hxy, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  rw [card_inter_vecToFinsetEquiv]
  split_ifs at hxy with hlt
  · rw [disjSmallVec_eq_map, PMF.mem_support_map_iff] at hxy
    rcases hxy with ⟨b, _, hb⟩
    rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
    refine (Finset.card_le_card (s := Finset.univ.filter fun i : Fin k ↦
        (if i.val = 0 then b else false) = true ∧ decide (i.val = 0) = true)
      (t := {⟨0, by omega⟩}) fun i hi ↦ ?_).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
    rw [Finset.mem_singleton]
    exact Fin.ext hi.2
  · rw [disjBYJKSVec_eq_bind, PMF.mem_support_bind_iff] at hxy
    rcases hxy with ⟨b, _, hb⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_iff, disjZeroVec_apply] at hb
      have hempty : Finset.univ.filter (fun i : Fin k ↦ x i = true ∧ y i = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro i _ ⟨hx, hy⟩
        apply hb
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hx, hy]; exact coordDisjDist_apply_true_true)
      simp [hempty]
    · simp only [↓reduceIte, disjOneVec_eq_bind, PMF.mem_support_bind_iff] at hb
      rcases hb with ⟨i₀, _, hi₀⟩
      rw [PMF.mem_support_iff, disjOneAtVec_apply] at hi₀
      refine (Finset.card_le_card (t := {i₀}) fun i hi ↦ ?_).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hne
      have hne' : i ≠ i₀ := by simpa using hne
      apply hi₀
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hne', ↓reduceIte]
      rw [hi.1, hi.2]; exact coordDisjDist_apply_true_true

/-- `disjDist k` is balanced: `E[sign (UniqueDisj k X Y)] = 0`. -/
theorem disjDist_balanced {k : ℕ} (hk : 1 ≤ k) :
    pmfExpect (disjDist k hk) (fun xy ↦ sign (UniqueDisj k xy.1 xy.2)) = 0 := by
  classical
  rw [disjDist, pmfExpect_map]
  simp only [uniqueDisj_vecToFinsetEquiv]
  split_ifs with hlt
  · rw [disjSmallVec_eq_map, pmfExpect_map, pmfExpect_eq_sum, Fintype.sum_bool]
    have h0 : uniqueDisjVec k (fun _ : Fin k ↦ false)
        (fun i ↦ decide (i.val = 0)) = false :=
      uniqueDisjVec_eq_false_iff.mpr fun _ h ↦ by simp at h
    have h1 : uniqueDisjVec k (fun i : Fin k ↦ decide (i.val = 0))
        (fun i ↦ decide (i.val = 0)) = true :=
      uniqueDisjVec_eq_true_iff.mpr ⟨⟨0, by omega⟩, by simp, by simp⟩
    have hf0 : (fun i : Fin k ↦ if i.val = 0 then false else false) = fun _ ↦ false :=
      funext fun _ ↦ by split_ifs <;> rfl
    have hf1 : (fun i : Fin k ↦ if i.val = 0 then true else false) =
        fun i ↦ decide (i.val = 0) :=
      funext fun i ↦ by by_cases h : i.val = 0 <;> simp [h]
    rw [hf0, hf1, h0, h1]
    simp [uniformOfFintype_apply]
  · rw [pmfExpect_eq_sum, disjBYJKSVec_eq_bind]
    have hsplit (xy : (Fin k → Bool) × (Fin k → Bool)) :
        (((uniformOfFintype Bool).bind fun b ↦
            if b then disjOneVec k hk else disjZeroVec k) xy).toReal =
          (1 / 2 : ℝ) * (disjZeroVec k xy).toReal +
            (1 / 2 : ℝ) * (disjOneVec k hk xy).toReal := by
      simpa using bind_uniform_bool_toReal
        (fun b ↦ if b then disjOneVec k hk else disjZeroVec k) xy
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hs0 : ∑ xy, (disjZeroVec k xy).toReal * sign (uniqueDisjVec k xy.1 xy.2) = -1 := by
      trans ∑ xy, (disjZeroVec k xy).toReal * (-1 : ℝ)
      · refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
        by_cases h0 : disjZeroVec k (x, y) = 0
        · simp [h0]
        · have hf : uniqueDisjVec k x y = false := by
            rw [disjZeroVec_apply] at h0
            rw [uniqueDisjVec_eq_false_iff]
            rintro i ⟨hx, hy⟩; apply h0
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (by rw [hx, hy]; exact coordDisjDist_apply_true_true)
          simp [hf]
      · rw [← Finset.sum_mul, sum_toReal]; ring
    have hs1 : ∑ xy, (disjOneVec k hk xy).toReal * sign (uniqueDisjVec k xy.1 xy.2) = 1 := by
      trans ∑ xy, (disjOneVec k hk xy).toReal * (1 : ℝ)
      · refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
        by_cases h0 : disjOneVec k hk (x, y) = 0
        · simp [h0]
        · have ht : uniqueDisjVec k x y = true := by
            have hmem : (x, y) ∈ (disjOneVec k hk).support := (PMF.mem_support_iff _ _).mpr h0
            rw [disjOneVec_eq_bind, PMF.mem_support_bind_iff] at hmem
            rcases hmem with ⟨i, _, hi⟩
            rw [PMF.mem_support_iff, disjOneAtVec_apply] at hi
            have hxy : (x i, y i) = (true, true) := by
              by_contra hne; apply hi
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hne])
            exact uniqueDisjVec_eq_true_iff.mpr ⟨i, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2⟩
          simp [ht]
      · rw [← Finset.sum_mul, sum_toReal]; ring
    rw [hs0, hs1]; ring

/-- Pull a protocol on `Finset (Fin k)` back to `Fin k → Bool` along `vecToFinsetEquiv k`. -/
private def pullbackVec {k : ℕ} (π : CommProtocol (Finset (Fin k)) (Finset (Fin k)) Bool) :
    CommProtocol (Fin k → Bool) (Fin k → Bool) Bool where
  rounds := π.rounds
  Msg := π.Msg
  Pub := π.Pub
  PrivA := π.PrivA
  PrivB := π.PrivB
  pubDist := π.pubDist
  privADist := π.privADist
  privBDist := π.privBDist
  speaker := π.speaker
  sendA t prev x := π.sendA t prev (vecToFinsetEquiv k x)
  sendB t prev y := π.sendB t prev (vecToFinsetEquiv k y)
  out m y := π.out m (vecToFinsetEquiv k y)

/-- **Theorem 6.1 (`thm:disj_info_lb`, `6-lower_bounds.tex:17-19`)**: for every `k ≥ 1`, any
protocol deciding `UniqueDisj k` with probability `≥ 0.501` over the balanced distribution
`disjDist k` (supported on pairs with `#(X ∩ Y) ≤ 1`) has internal information cost
`IC(π) ≥ k / 28000000000000`. -/
theorem disj_info_lb {k : ℕ} (hk : 1 ≤ k)
    (π : CommProtocol (Finset (Fin k)) (Finset (Fin k)) Bool)
    (hcorr : (501 / 1000 : ℝ) ≤
      π.successProb (disjDist k hk) (fun x y a ↦ a = UniqueDisj k x y)) :
    (k : ℝ) / 28000000000000 ≤ π.infoCost (disjDist k hk) := by
  classical
  let μV := if k < 28000000 then disjSmallVec k hk else disjBYJKSVec k hk
  let eV := vecToFinsetEquiv k
  let πV := pullbackVec π
  let eO : πV.Outcome ≃ π.Outcome :=
    { toFun := fun ω ↦ (eV ω.1, eV ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      invFun := fun ω ↦ (eV.symm ω.1, eV.symm ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      left_inv := fun ω ↦ by simp [eV]
      right_inv := fun ω ↦ by simp [eV] }
  have hlaw : π.fullLaw (disjDist k hk) = (πV.fullLaw μV).map eO := by
    ext ⟨X, Y, pub, ra, rb⟩
    rw [map_equiv_apply, π.fullLaw_apply, πV.fullLaw_apply, disjDist]
    have hmap : (μV.map fun xy ↦ (eV xy.1, eV xy.2)) (X, Y) = μV (eV.symm X, eV.symm Y) := by
      change (μV.map (eV.prodCongr eV)) (X, Y) = _
      exact map_equiv_apply μV (eV.prodCongr eV) (X, Y)
    rw [show (if k < 28000000 then disjSmallVec k hk else disjBYJKSVec k hk) = μV from rfl,
      show vecToFinsetEquiv k = eV from rfl, hmap]; rfl
  have htr : ∀ ω : πV.Outcome, π.transcriptOf (eO ω) = πV.transcriptOf ω := fun ω ↦ by
    have h := (πV.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
      (πV.transcriptOf ω)).mp rfl
    exact (π.transcript_eq_iff _ _ _ _ _ _).mpr ⟨fun t hsp ↦ h.1 t hsp, fun t hsp ↦ h.2 t hsp⟩
  have hout : ∀ ω : πV.Outcome, π.outOf (eO ω) = πV.outOf ω := fun ω ↦ by
    rw [outOf_eq, outOf_eq, htr ω]; rfl
  have hcorrV : (501 / 1000 : ℝ) ≤
      πV.successProb μV (fun x y a ↦ a = uniqueDisjVec k x y) := by
    refine hcorr.trans (le_of_eq ?_)
    rw [successProb, successProb, hlaw, PMF.toOuterMeasure_map_apply]
    congr 2; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hout ω]
    dsimp only [eO, Equiv.coe_fn_mk, eV]
    rw [uniqueDisj_vecToFinsetEquiv]
  have hIC_eq : πV.infoCost μV = π.infoCost (disjDist k hk) := by
    rw [infoCost_eq_add, infoCost_eq_add, hlaw, PMF.map_comp, PMF.map_comp]
    let tr : πV.Outcome → πV.Transcript := fun ω ↦ π.transcriptOf (eO ω)
    set ν₀ := πV.fullLaw μV
    congr 1
    · change condMutualInfo (ν₀.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, πV.transcriptOf ω)) =
        condMutualInfo (ν₀.map fun ω ↦ ((eV ω.2.1, ω.2.2.1), eV ω.1, tr ω))
      rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ eV ω.1) tr
        (C := fun ω ↦ (ω.2.1, ω.2.2.1)) (C' := fun ω ↦ (eV ω.2.1, ω.2.2.1))
        (e := Prod.map eV id) (eV.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl),
        condMutualInfo_map_congr ν₀ _ (fun ω ↦ eV ω.1) Function.injective_id
          (T := πV.transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
        condMutualInfo_map_symm ν₀ _ (fun ω ↦ eV ω.1),
        condMutualInfo_map_congr ν₀ _ πV.transcriptOf eV.injective
          (T := fun ω ↦ ω.1) (T' := fun ω ↦ eV ω.1) (fun _ _ ↦ rfl), condMutualInfo_map_symm]
    · change condMutualInfo (ν₀.map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, πV.transcriptOf ω)) =
        condMutualInfo (ν₀.map fun ω ↦ ((eV ω.1, ω.2.2.1), eV ω.2.1, tr ω))
      rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ eV ω.2.1) tr
        (C := fun ω ↦ (ω.1, ω.2.2.1)) (C' := fun ω ↦ (eV ω.1, ω.2.2.1))
        (e := Prod.map eV id) (eV.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl),
        condMutualInfo_map_congr ν₀ _ (fun ω ↦ eV ω.2.1) Function.injective_id
          (T := πV.transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
        condMutualInfo_map_symm ν₀ _ (fun ω ↦ eV ω.2.1),
        condMutualInfo_map_congr ν₀ _ πV.transcriptOf eV.injective
          (T := fun ω ↦ ω.2.1) (T' := fun ω ↦ eV ω.2.1) (fun _ _ ↦ rfl), condMutualInfo_map_symm]
  rw [← hIC_eq]
  by_cases hlt : k < 28000000
  · have hμ : μV = disjSmallVec k hk := ite_eq_left hlt
    rw [hμ] at hcorrV ⊢
    have hlb := disjSmallVec_info_lb hk πV hcorrV
    have hkR : (k : ℝ) ≤ 28000000 := by exact_mod_cast hlt.le
    linarith
  · have hμ : μV = disjBYJKSVec k hk := ite_eq_right hlt
    rw [hμ] at hcorrV ⊢
    have hlb := disjBYJKSVec_info_lb hk πV hcorrV
    have hkR : (28000000 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_lt hlt
    linarith

end DisjointnessLB


end

end Papers.arxiv_2607_07396
