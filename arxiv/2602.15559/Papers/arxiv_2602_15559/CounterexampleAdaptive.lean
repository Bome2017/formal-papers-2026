module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15559.CounterexampleAdaptiveSetup

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Chebyshev

/-!
# Adaptive-Experiment Counterexample to Unguarded `thm:studentized` and `thm:selfnorm`

This module formalizes `exists_adaptiveExperiment_counterexample_thm_studentized`, verifying
on the adaptive experiment constructed in `CounterexampleAdaptiveSetup` that every standing
assumption wrt `dataFiltration` (`IsDeterministicScoredSet`, `IsSUTVA`, `IsIIDArrivals`,
`IsLoggingIntegrity`, `IsExogenousPropensity`, `IsSeqRandomized`, `HasOverlap`,
`HasOutcomeMoments`, uniform 4th-moment potential-outcome bound, `IsPredictableNuis`,
`HasNuisStability`, `HasVarGrowth`) as well as all explicit conditions (i)–(iii) of
`thm:selfnorm` (`V_𝒯^2 →^P ∞`, `P(Q_𝒯 > 0) → 1`, `Q_𝒯 / V_𝒯^2 →^P 1`, and the Lyapunov
fourth-moment condition) hold, yet filtration nesting `ℱ_n(j) ≤ ℱ_{n+1}(j)` fails and both
`S_𝒯 / √Q_𝒯 ⇒ N(0, 1)` and `√|𝒯_n| (θ̂_n - θ_0) / √V̂_n ⇒ N(0, 1)` fail.

## Source correspondence

Formalizes a counterexample witness for `manuscript3.tex`
(`arXiv:2602.15559v1`):
* `\label{thm:studentized}` (`manuscript3.tex:801-814`) & `\label{thm:selfnorm}`
  (`manuscript3.tex:1204-1216`): `exists_adaptiveExperiment_counterexample_thm_studentized`.

## Formalization notes

* Without filtration nesting `ℱ_n(j) ≤ ℱ_{n+1}(j)` or conditional stabilization relative to an
  `ℱ_{n,0}`-measurable random scale `σ_n`, both unguarded `thm:selfnorm` and unguarded
  `thm:studentized` fail even under all standing adaptive-experiment assumptions.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Phase-2 Law, Anti-Concentration, and Main Refutation Proof -/

section RefutationProof

private noncomputable def cBit (b : Bool) : ℝ :=
  if b then 1 / (2 * pExp) else 1 / (2 * (1 - pExp))

private noncomputable def zPhase2 (n : ℕ) (ω_R : RadSeq) (ω_W : WienerSeq) : ℝ :=
  ∑ t ∈ Finset.Icc (n + 2) (2 * (n + 1)), cBit (bBit t ω_R) *
    (gluedWienerProcess (tGrid n t) ω_W - gluedWienerProcess (tGrid n (t - 1)) ω_W)

private noncomputable def vPhase2 (n : ℕ) (ω_R : RadSeq) : ℝ≥0 :=
  ((n : ℝ≥0) + 1)⁻¹ * ∑ t ∈ Finset.Icc (n + 2) (2 * (n + 1)),
    NNReal.mk (cBit (bBit t ω_R) ^ 2) (sq_nonneg _)

private lemma hasLaw_zPhase2 (n : ℕ) (ω_R : RadSeq) :
    HasLaw (zPhase2 n ω_R) (gaussianReal 0 (vPhase2 n ω_R)) stdWienerInfinitePi := by
  let Zp (k : ℕ) (ω_W : WienerSeq) : ℝ :=
    ∑ j ∈ Finset.range k, cBit (bBit (n + 2 + j) ω_R) *
      (gluedWienerProcess (tGrid n (n + 2 + j)) ω_W -
        gluedWienerProcess (tGrid n (n + 1 + j)) ω_W)
  let vp (k : ℕ) : ℝ≥0 :=
    ((n : ℝ≥0) + 1)⁻¹ * ∑ j ∈ Finset.range k,
      NNReal.mk (cBit (bBit (n + 2 + j) ω_R) ^ 2) (sq_nonneg _)
  have hZ_ind (k : ℕ) : HasLaw (Zp k) (gaussianReal 0 (vp k)) stdWienerInfinitePi := by
    induction k with
    | zero =>
      have hz : Zp 0 = fun _ ↦ (0 : ℝ) := by ext ω_W; simp [Zp]
      have hv0 : vp 0 = 0 := by simp [vp]
      rw [hz, hv0, gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
    | succ k ih =>
      let u : ℝ≥0 := tGrid n (n + 1 + k)
      let v : ℝ≥0 := tGrid n (n + 2 + k)
      let δ : ℝ≥0 := v - u
      have huδ : u + δ = v := add_tsub_cancel_of_le (tGrid_mono n (by omega))
      let Δk : WienerSeq → ℝ := fun ω_W ↦
        cBit (bBit (n + 2 + k) ω_R) * (gluedWienerProcess v ω_W - gluedWienerProcess u ω_W)
      have hΔ_law : HasLaw Δk (gaussianReal 0
          (NNReal.mk (cBit (bBit (n + 2 + k) ω_R) ^ 2) (sq_nonneg _) * ((n : ℝ≥0) + 1)⁻¹))
          stdWienerInfinitePi := by
        have hraw : HasLaw (fun ω_W ↦ gluedWienerProcess v ω_W - gluedWienerProcess u ω_W)
            (gaussianReal 0 ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) stdWienerInfinitePi := by
          have hsub := hasLaw_sub_gluedWienerProcess (tGrid_mono n (by omega : n + 1 + k ≤
            n + 2 + k))
          have hd : v - u = (1 : ℝ≥0) / ((n : ℝ≥0) + 1) := by
            dsimp only [u, v]
            rw [show n + 1 + k = n + 2 + k - 1 by omega]
            exact tGrid_sub_pred (n := n) (t := n + 2 + k) (by omega)
          rwa [hd] at hsub
        simpa only [Δk, one_div, mul_zero] using
          gaussianReal_const_mul hraw (cBit (bBit (n + 2 + k) ω_R))
      have hshift := isPreBrownianReal_gluedWienerProcess.indepFun_shift u
      let G : WienerSeq → Set.Iic u → ℝ := fun ω_W x ↦ gluedWienerProcess x.1 ω_W
      have hG_Δ : IndepFun G (fun ω_W ↦ gluedWienerProcess v ω_W - gluedWienerProcess u ω_W)
          stdWienerInfinitePi := by
        simpa only [Function.comp_def, id_eq, huδ] using
          hshift.symm.comp measurable_id (measurable_pi_apply δ)
      let φL : (Set.Iic u → ℝ) → ℝ := fun f ↦
        ∑ j : Finset.range k, cBit (bBit (n + 2 + j.1) ω_R) *
          (f ⟨tGrid n (n + 2 + j.1), tGrid_mono n (by
            have hj := Finset.mem_range.mp j.2; omega)⟩ -
           f ⟨tGrid n (n + 1 + j.1), tGrid_mono n (by
            have hj := Finset.mem_range.mp j.2; omega)⟩)
      have hφL_meas : Measurable φL :=
        Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
          ((measurable_pi_apply _).sub (measurable_pi_apply _))
      have hZp_eq : Zp k = φL ∘ G := by
        ext ω_W; dsimp only [Function.comp_apply, φL, G, Zp]
        exact (Finset.sum_coe_sort (Finset.range k) _).symm
      have hΔ_eq : Δk = (fun y ↦ cBit (bBit (n + 2 + k) ω_R) * y) ∘
          (fun ω_W ↦ gluedWienerProcess v ω_W - gluedWienerProcess u ω_W) := rfl
      have hind_k : IndepFun (Zp k) Δk stdWienerInfinitePi := by
        rw [hZp_eq, hΔ_eq]; exact hG_Δ.comp hφL_meas (measurable_const.mul measurable_id)
      have hsum_eq : Zp (k + 1) = Zp k + Δk := by
        ext ω_W; simp only [Zp, Pi.add_apply, Δk, u, v, Finset.sum_range_succ]
      have hv_eq : vp (k + 1) = vp k +
          NNReal.mk (cBit (bBit (n + 2 + k) ω_R) ^ 2) (sq_nonneg _) * ((n : ℝ≥0) + 1)⁻¹ := by
        simp only [vp, Finset.sum_range_succ, mul_add]; ring
      have hadd_map := gaussianReal_add_gaussianReal_of_indepFun hind_k ih hΔ_law
      rw [zero_add, ← hv_eq, ← hsum_eq] at hadd_map
      have hZp1_meas : Measurable (Zp (k + 1)) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
          ((measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _))
      exact ⟨hZp1_meas.aemeasurable, hadd_map⟩
  have hZ_eq : zPhase2 n ω_R = Zp (n + 1) := by
    ext ω_W; dsimp only [zPhase2, Zp]
    refine Finset.sum_bij (fun t _ ↦ t - (n + 2)) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
    · rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_Icc.mp ht₁ with ⟨h1, _⟩; rcases Finset.mem_Icc.mp ht₂ with ⟨h2, _⟩; omega
    · exact ⟨n + 2 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩
    · rcases Finset.mem_Icc.mp ht with ⟨h1, _⟩
      have he1 : n + 2 + (t - (n + 2)) = t := by omega
      have he2 : n + 1 + (t - (n + 2)) = t - 1 := by omega
      rw [he1, he2]
  have hv_eq : vPhase2 n ω_R = vp (n + 1) := by
    dsimp only [vPhase2, vp]; congr 1
    refine Finset.sum_bij (fun t _ ↦ t - (n + 2)) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
    · rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_Icc.mp ht₁ with ⟨h1, _⟩; rcases Finset.mem_Icc.mp ht₂ with ⟨h2, _⟩; omega
    · exact ⟨n + 2 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by omega⟩
    · rcases Finset.mem_Icc.mp ht with ⟨h1, _⟩; rw [show n + 2 + (t - (n + 2)) = t by omega]
  rw [hZ_eq, hv_eq]; exact hZ_ind (n + 1)

private lemma indepFun_wiener1_zPhase2 (n : ℕ) (ω_R : RadSeq) :
    IndepFun (gluedWienerProcess 1) (zPhase2 n ω_R) stdWienerInfinitePi := by
  have hshift := isPreBrownianReal_gluedWienerProcess.indepFun_shift 1
  let L : (Set.Iic (1 : ℝ≥0) → ℝ) → ℝ := fun f ↦ f ⟨1, le_rfl⟩
  let R : (ℝ≥0 → ℝ) → ℝ := fun g ↦ ∑ t ∈ Finset.Icc (n + 2) (2 * (n + 1)),
    cBit (bBit t ω_R) * (g (tGrid n t - 1) - g (tGrid n (t - 1) - 1))
  have hL_meas : Measurable L := measurable_pi_apply (⟨1, le_rfl⟩ : Set.Iic (1 : ℝ≥0))
  have hR_meas : Measurable R := Finset.measurable_sum _ fun t _ ↦
    measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hcomp := hshift.symm.comp hL_meas hR_meas
  have hL_eq : L ∘ (fun ω_W (t : Set.Iic (1 : ℝ≥0)) ↦ gluedWienerProcess t.1 ω_W) =
      gluedWienerProcess 1 := rfl
  have hR_eq : R ∘ (fun ω_W (t : ℝ≥0) ↦ gluedWienerProcess (1 + t) ω_W -
      gluedWienerProcess 1 ω_W) = zPhase2 n ω_R := by
    ext ω_W; dsimp only [Function.comp_apply, R, zPhase2]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht2 : n + 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have h1a : 1 ≤ tGrid n t := by rw [← tGrid_mid n]; exact tGrid_mono n (by omega)
    have h1b : 1 ≤ tGrid n (t - 1) := by rw [← tGrid_mid n]; exact tGrid_mono n (by omega)
    rw [add_tsub_cancel_of_le h1a, add_tsub_cancel_of_le h1b]; ring
  rwa [hL_eq, hR_eq] at hcomp

private lemma eventually_probReal_scoreSum_pos_le :
    ∀ᶠ n in atTop, P_ex.real {ω | 0 < scoreSum (Tn_ex n) (centeredScore
      (scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n) (m0_ex n) (m0_ex n)
        (pin_ex n)) (targetATE (Ypotn_ex n) P_ex)) ω} ≤ 0.46 := by
  let ξn := fun n ↦ centeredScore (scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n)
    (m0_ex n) (m0_ex n) (pin_ex n)) (targetATE (Ypotn_ex n) P_ex)
  have hξ_p1 (n t : ℕ) (ω : SpaceΩ₀) (h : t ≤ n + 1 ∨ wProc 1 ω ≤ 0) :
      ξn n t ω = eta n t ω := by
    have hpi : pin_ex n t ω = 1 / 2 := by
      rw [pin_ex_apply]; rcases h with h1 | h2
      · simp only [h1, ↓reduceIte]
      · simp only [h2, ↓reduceIte, ite_self]
    simp only [ξn, centeredScore_apply, targetATE_ex_eq_zero, sub_zero, scoredOutcome_apply,
      drScore_apply, m0_ex_apply, Yn_ex_apply, realizedOutcome_apply, hpi]
    cases hA : An_ex n t ω <;> simp [Ypotn_ex_apply, hA]; ring
  have hξ_p2 (n t : ℕ) (ω : SpaceΩ₀) (ht : n + 1 < t) (hW : 0 < wProc 1 ω) :
      ξn n t ω = cBit (bBit t ω.2) * eta n t ω := by
    have hpi : pin_ex n t ω = pExp := by
      rw [pin_ex_apply]; simp only [not_le.mpr ht, not_le.mpr hW, ↓reduceIte]
    have hA : An_ex n t ω = bBit t ω.2 := An_ex_eq_bBit ht hW
    simp only [ξn, centeredScore_apply, targetATE_ex_eq_zero, sub_zero, scoredOutcome_apply,
      drScore_apply, m0_ex_apply, Yn_ex_apply, realizedOutcome_apply, Set.indicator_apply,
      Set.mem_ofPred_eq, hpi, hA]
    cases bBit t ω.2 <;> simp [Ypotn_ex_apply, cBit] <;> ring
  have hS_nonpos (n : ℕ) (ω : SpaceΩ₀) (hW : wProc 1 ω ≤ 0) :
      scoreSum (Tn_ex n) (ξn n) ω = √((n : ℝ) + 1) * wProc 2 ω := by
    rw [scoreSum_apply, Tn_ex_def, Finset.sum_congr rfl fun t _ ↦ hξ_p1 n t ω (Or.inr hW)]
    simp_rw [eta_apply, ← Finset.mul_sum]; congr 1
    have hid : ∑ t ∈ Finset.Icc 1 (2 * (n + 1)), dW n t ω =
        ∑ j ∈ Finset.range (2 * (n + 1)),
          (wProc (tGrid n (j + 1)) ω - wProc (tGrid n j) ω) := by
      refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_)
        (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
      · rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_Icc.mp ht₁ with ⟨h1, _⟩; rcases Finset.mem_Icc.mp ht₂ with ⟨h2, _⟩; omega
      · exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
          by omega⟩
      · rcases Finset.mem_Icc.mp ht with ⟨h1, _⟩; simp [dW_apply, Nat.sub_add_cancel h1]
    rw [hid, Finset.sum_range_sub (fun j ↦ wProc (tGrid n j) ω) (2 * (n + 1)), tGrid_end,
      tGrid_zero, show wProc 0 ω = 0 from by rw [wProc_apply, gluedWienerProcess_zero], sub_zero]
  have hS_pos (n : ℕ) (ω : SpaceΩ₀) (hW : 0 < wProc 1 ω) :
      scoreSum (Tn_ex n) (ξn n) ω = √((n : ℝ) + 1) * (wProc 1 ω + zPhase2 n ω.2 ω.1) := by
    have hpart : Tn_ex n = Finset.Icc 1 (n + 1) ∪ Finset.Icc (n + 2) (2 * (n + 1)) := by
      ext t; simp only [Tn_ex_def, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (n + 1)) (Finset.Icc (n + 2) (2 * (n + 1))) :=
      Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        rcases Finset.mem_Icc.mp h1 with ⟨_, a⟩; rcases Finset.mem_Icc.mp h2 with ⟨b, _⟩; omega
    rw [scoreSum_apply, hpart, Finset.sum_union hdisj]
    have hleft : ∑ t ∈ Finset.Icc 1 (n + 1), ξn n t ω = √((n : ℝ) + 1) * wProc 1 ω := by
      rw [Finset.sum_congr rfl fun t ht ↦ hξ_p1 n t ω (Or.inl (Finset.mem_Icc.mp ht).2)]
      simp_rw [eta_apply, ← Finset.mul_sum]; congr 1
      have hid : ∑ t ∈ Finset.Icc 1 (n + 1), dW n t ω = ∑ j ∈ Finset.range (n + 1),
          (wProc (tGrid n (j + 1)) ω - wProc (tGrid n j) ω) := by
        refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_)
          (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
        · rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
        · rcases Finset.mem_Icc.mp ht₁ with ⟨h1, _⟩; rcases Finset.mem_Icc.mp ht₂ with ⟨h2, _⟩
          omega
        · exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
            by omega⟩
        · rcases Finset.mem_Icc.mp ht with ⟨h1, _⟩; simp [dW_apply, Nat.sub_add_cancel h1]
      rw [hid, Finset.sum_range_sub (fun j ↦ wProc (tGrid n j) ω) (n + 1), tGrid_mid,
        tGrid_zero, show wProc 0 ω = 0 from by rw [wProc_apply, gluedWienerProcess_zero], sub_zero]
    have hright : ∑ t ∈ Finset.Icc (n + 2) (2 * (n + 1)), ξn n t ω =
        √((n : ℝ) + 1) * zPhase2 n ω.2 ω.1 := by
      rw [Finset.sum_congr rfl fun t ht ↦ hξ_p2 n t ω (by have := (Finset.mem_Icc.mp ht).1; omega)
        hW]
      simp_rw [eta_apply, show ∀ t, cBit (bBit t ω.2) * (√((n : ℝ) + 1) * dW n t ω) =
          √((n : ℝ) + 1) * (cBit (bBit t ω.2) * dW n t ω) from fun _ ↦ by ring,
        ← Finset.mul_sum, dW_apply, wProc_apply]
      rfl
    rw [hleft, hright, mul_add]
  have hP_nonpos (n : ℕ) :
      P_ex.real {ω | wProc 1 ω ≤ 0 ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω} = 1 / 8 := by
    have hset : {ω : SpaceΩ₀ | wProc 1 ω ≤ 0 ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω} =
        Prod.fst ⁻¹' {ω_W : WienerSeq | gluedWienerProcess 1 ω_W ≤ 0 ∧
          0 < gluedWienerProcess 2 ω_W} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; constructor
      · rintro ⟨h1, hS⟩; rw [hS_nonpos n ω h1, wProc_apply] at hS
        rw [wProc_apply] at h1
        have hsq : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        exact ⟨h1, (mul_pos_iff_of_pos_left hsq).mp hS⟩
      · rintro ⟨h1, h2⟩
        have h1' : wProc 1 ω ≤ 0 := by rwa [wProc_apply]
        refine ⟨h1', ?_⟩; rw [hS_nonpos n ω h1', wProc_apply]
        exact mul_pos (Real.sqrt_pos.mpr (by positivity)) h2
    have hm : MeasurableSet {ω_W : WienerSeq | gluedWienerProcess 1 ω_W ≤ 0 ∧
        0 < gluedWienerProcess 2 ω_W} :=
      ((measurable_gluedWienerProcess 1) measurableSet_Iic).inter
        ((measurable_gluedWienerProcess 2) measurableSet_Ioi)
    rw [hset, measureReal_def, ← Measure.map_apply measurable_fst hm, P_ex_def,
      Measure.map_fst_prod, measure_univ, one_smul, ← measureReal_def]
    exact probReal_wiener_one_nonpos_two_pos
  let indB (t : ℕ) (ω_R : RadSeq) : ℝ := if bBit t ω_R then 1 else 0
  let G_rad (n : ℕ) : Set RadSeq :=
    {ω_R | ((n : ℝ) + 1) * pExp / 2 ≤ ∑ t ∈ Finset.Icc (n + 2) (2 * (n + 1)), indB t ω_R}
  have hindB_meas (t : ℕ) : Measurable (indB t) :=
    Measurable.ite ((measurable_bBit_rad t) (measurableSet_singleton true))
      measurable_const measurable_const
  have hG_rad_meas (n : ℕ) : MeasurableSet (G_rad n) :=
    (Finset.measurable_sum _ fun t _ ↦ hindB_meas t) measurableSet_Ici
  have hG_compl_prob : ∀ᶠ n in atTop, P_Rad.real (G_rad n)ᶜ ≤ 0.015 := by
    have hlim : Tendsto (fun n : ℕ ↦ 4 / (((n : ℝ) + 1) * pExp)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const pExp_pos)
    refine (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.015))).mono fun n hn ↦ ?_
    let s := Finset.Icc (n + 2) (2 * (n + 1))
    have hcard_s : s.card = n + 1 := by simp [s, Nat.card_Icc]; omega
    let D (ω_R : RadSeq) : ℝ := ∑ t ∈ s, (indB t ω_R - pExp)
    have hint_single (t : ℕ) : ∫ ω_R, indB t ω_R ∂P_Rad = pExp := by
      have heq : indB t = {ω_R : RadSeq | bBit t ω_R = true}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω_R; simp only [indB, Set.indicator_apply, Set.mem_ofPred_eq]
      have hms : MeasurableSet {ω_R : RadSeq | bBit t ω_R = true} :=
        (measurable_bBit_rad t) (measurableSet_singleton true)
      rw [heq, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        measure_bBit_true t, ENNReal.toReal_ofReal pExp_pos.le]
    have hD_sq_int : Integrable (fun ω_R ↦ ‖D ω_R‖ ^ 2) P_Rad := by
      refine Integrable.mono' (integrable_const ((s.card : ℝ) ^ 2))
        ((Finset.measurable_sum s fun t _ ↦ (hindB_meas t).sub measurable_const).norm.pow_const
          2).aestronglyMeasurable (.of_forall fun ω_R ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      have h1 : ∀ t, |indB t ω_R - pExp| ≤ 1 := fun t ↦ by
        dsimp only [indB]; split_ifs
        · rw [abs_of_nonneg (by linarith [pExp_lt_half])]; linarith [pExp_pos]
        · rw [zero_sub, abs_neg, abs_of_pos pExp_pos]
          exact pExp_lt_half.le.trans (by norm_num)
      have hbd : |D ω_R| ≤ (s.card : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans <| by
        simpa using Finset.sum_le_sum fun t _ ↦ h1 t
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hD_sq_val : ∫ ω_R, ‖D ω_R‖ ^ 2 ∂P_Rad ≤ ((n : ℝ) + 1) * pExp := by
      have hind_sub : iIndepFun (fun t ω_R ↦ indB t ω_R - pExp) P_Rad :=
        iIndepFun_bBit.comp (fun _ b ↦ (if b then (1 : ℝ) else 0) - pExp)
          fun _ ↦ Measurable.sub (Measurable.ite (measurable_id (measurableSet_singleton true))
            measurable_const measurable_const) measurable_const
      have hp_int (j k : ℕ) : Integrable (fun ω_R ↦
          (indB j ω_R - pExp) * (indB k ω_R - pExp)) P_Rad :=
        Integrable.mono' (integrable_const (1 : ℝ))
          (((hindB_meas j).sub measurable_const).mul
            ((hindB_meas k).sub measurable_const)).aestronglyMeasurable (.of_forall fun ω_R ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 (t : ℕ) : |indB t ω_R - pExp| ≤ 1 := by
              dsimp only [indB]; split_ifs
              · rw [abs_of_nonneg (by linarith [pExp_lt_half])]; linarith [pExp_pos]
              · rw [zero_sub, abs_neg, abs_of_pos pExp_pos]
                exact pExp_lt_half.le.trans (by norm_num)
            exact (mul_le_mul (h1 j) (h1 k) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      rw [show (fun ω_R ↦ ‖D ω_R‖ ^ 2) = fun ω_R ↦
          ∑ j ∈ s, ∑ k ∈ s, (indB j ω_R - pExp) * (indB k ω_R - pExp) by
          ext ω_R; rw [Real.norm_eq_abs, sq_abs, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _]
      rw [integral_finsetSum s fun j _ ↦ integrable_finsetSum s fun k _ ↦ hp_int j k]
      calc ∑ j ∈ s, ∫ ω_R, ∑ k ∈ s, (indB j ω_R - pExp) * (indB k ω_R - pExp) ∂P_Rad
          = ∑ j ∈ s, ∑ k ∈ s, ∫ ω_R, (indB j ω_R - pExp) * (indB k ω_R - pExp) ∂P_Rad :=
            Finset.sum_congr rfl fun j _ ↦ integral_finsetSum s fun k _ ↦ hp_int j k
        _ ≤ ∑ _ ∈ s, pExp := Finset.sum_le_sum fun j hj ↦ ?_
        _ = ((n : ℝ) + 1) * pExp := by simp [hcard_s]
      rw [Finset.sum_eq_single j]
      · have hsq_eq : (fun ω_R ↦ (indB j ω_R - pExp) * (indB j ω_R - pExp)) =
            fun ω_R ↦ (1 - 2 * pExp) * indB j ω_R + pExp ^ 2 := by
          ext ω_R; dsimp only [indB]; split_ifs <;> ring
        have hbi : Integrable (indB j) P_Rad :=
          Integrable.mono' (integrable_const (1 : ℝ)) (hindB_meas j).aestronglyMeasurable
            (.of_forall fun ω_R ↦ by dsimp only [indB]; split_ifs <;> simp)
        rw [hsq_eq, integral_add (hbi.const_mul _) (integrable_const _), integral_const_mul,
          hint_single j, integral_const, probReal_univ, one_smul]
        nlinarith [sq_nonneg pExp]
      · intro k _ hkj
        have hz (r : ℕ) : ∫ ω_R, (indB r ω_R - pExp) ∂P_Rad = 0 := by
          have hbi : Integrable (indB r) P_Rad :=
            Integrable.mono' (integrable_const (1 : ℝ)) (hindB_meas r).aestronglyMeasurable
              (.of_forall fun ω_R ↦ by dsimp only [indB]; split_ifs <;> simp)
          rw [integral_sub hbi (integrable_const _), hint_single r, integral_const, probReal_univ,
            one_smul, sub_self]
        have hjk : IndepFun (fun ω_R ↦ indB j ω_R - pExp)
            (fun ω_R ↦ indB k ω_R - pExp) P_Rad := hind_sub.indepFun hkj.symm
        rw [hjk.integral_fun_mul_eq_mul_integral
            ((hindB_meas j).sub measurable_const).aestronglyMeasurable
            ((hindB_meas k).sub measurable_const).aestronglyMeasurable,
          hz j, zero_mul]
      · intro hj'; exact absurd hj hj'
    have hε_pos : 0 < ((n : ℝ) + 1) * pExp / 2 := by have := pExp_pos; positivity
    have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hD_sq_int hε_pos
    have hsub_G : (G_rad n)ᶜ ⊆ {ω_R | ((n : ℝ) + 1) * pExp / 2 ≤ ‖D ω_R‖} := fun ω_R hω_R ↦ by
      simp only [G_rad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω_R
      have hDeq : D ω_R = (∑ t ∈ s, indB t ω_R) - ((n : ℝ) + 1) * pExp := by
        simp [D, Finset.sum_sub_distrib, hcard_s]
      change ((n : ℝ) + 1) * pExp / 2 ≤ ‖D ω_R‖
      rw [Real.norm_eq_abs, hDeq, abs_of_nonpos (by linarith)]; linarith
    refine (measureReal_mono hsub_G).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans
      ?_ |>.trans hn)
    rw [ENNReal.toReal_ofReal (by positivity)]
    refine (div_le_div_of_nonneg_right hD_sq_val (by positivity)).trans_eq ?_
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hp0 : pExp ≠ 0 := pExp_pos.ne'
    field_simp [hn0, hp0]; norm_num
  refine hG_compl_prob.mono fun n hn_compl ↦ ?_
  have hS_meas (t : ℕ) : Measurable (ξn n t) := by
    have hm_score : Measurable (scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n)
        (m0_ex n) (m0_ex n) (pin_ex n) t) := by
      have heq : scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n) (m0_ex n) (m0_ex n) (pin_ex n) t =
          fun ω ↦ {ω' | An_ex n t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pin_ex n t ω *
            Yn_ex n t ω -
            {ω' | An_ex n t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pin_ex n t ω) *
              Yn_ex n t ω := by
        ext ω; simp only [scoredOutcome_apply, drScore_apply, m0_ex_apply, sub_zero, add_zero]
      rw [heq]
      have hind1 : Measurable ({ω' | An_ex n t ω' = true}.indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator ((measurable_An_ex n t) (measurableSet_singleton true))
      have hind0 : Measurable ({ω' | An_ex n t ω' = false}.indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator ((measurable_An_ex n t) (measurableSet_singleton false))
      exact ((hind1.div (measurable_pin_ex n t)).mul (measurable_Yn_ex n t)).sub
        ((hind0.div (measurable_const.sub (measurable_pin_ex n t))).mul (measurable_Yn_ex n t))
    rw [show ξn n t = fun ω ↦ scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n)
        (m0_ex n) (m0_ex n) (pin_ex n) t ω - targetATE (Ypotn_ex n) P_ex from
      funext fun _ ↦ centeredScore_apply ..]
    exact hm_score.sub measurable_const
  have hS_sum_meas : Measurable (scoreSum (Tn_ex n) (ξn n)) := by
    rw [scoreSum_def]; exact Finset.measurable_sum _ fun t _ ↦ hS_meas t
  let E_good : Set SpaceΩ₀ :=
    {ω | ω.2 ∈ G_rad n ∧ 0 < wProc 1 ω ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω}
  have hE_good_meas : MeasurableSet E_good :=
    (measurable_snd (hG_rad_meas n)).inter
      ((measurableSet_lt measurable_const (measurable_wProc 1)).inter
        (measurableSet_lt measurable_const hS_sum_meas))
  have h_sub_pos : {ω : SpaceΩ₀ | 0 < wProc 1 ω ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω} ⊆
      (Prod.snd ⁻¹' (G_rad n)ᶜ) ∪ E_good := fun ω ⟨h1, h2⟩ ↦ by
    by_cases hG : ω.2 ∈ G_rad n
    · exact Or.inr ⟨hG, h1, h2⟩
    · exact Or.inl hG
  have hE_good_le : P_ex.real E_good ≤ 0.315 := by
    rw [measureReal_def, P_ex_def, Measure.prod_apply_symm hE_good_meas]
    have hpt (ω_R : RadSeq) :
        stdWienerInfinitePi ((fun ω_W ↦ (ω_W, ω_R)) ⁻¹' E_good) ≤ ENNReal.ofReal 0.315 := by
      by_cases hG : ω_R ∈ G_rad n
      · have hv_ge : (2048 : ℝ) ≤ (vPhase2 n ω_R : ℝ) := by
          have hc_term (t : ℕ) : (1 / (4 * pExp ^ 2)) * indB t ω_R ≤ cBit (bBit t ω_R) ^ 2 := by
            dsimp only [indB, cBit]; split_ifs
            · rw [mul_one, div_pow, one_pow, mul_pow]; norm_num
            · rw [mul_zero]; positivity
          have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.Icc (n + 2) (2 * (n + 1))) ↦
            hc_term t
          rw [← Finset.mul_sum] at hsum_le
          have h1 : ((n : ℝ) + 1) / (8 * pExp) ≤
              ∑ t ∈ Finset.Icc (n + 2) (2 * (n + 1)), cBit (bBit t ω_R) ^ 2 := by
            refine le_trans ?_ hsum_le
            have hmul := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 1 / (4 * pExp ^ 2))
            refine le_trans ?_ hmul
            have hp0 : pExp ≠ 0 := pExp_pos.ne'
            field_simp [hp0]; ring_nf; rfl
          have h2048 : (2048 : ℝ) = 1 / (8 * pExp) := by rw [pExp_def]; norm_num
          rw [h2048, vPhase2, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sum]
          simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_mk]
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          refine h1.trans_eq' ?_; have hp0 : pExp ≠ 0 := pExp_pos.ne'; field_simp [hp0]
        have hW1_law : HasLaw (gluedWienerProcess 1) (gaussianReal 0 1) stdWienerInfinitePi := by
          have h0 := hasLaw_sub_gluedWienerProcess (zero_le : 0 ≤ (1 : ℝ≥0))
          rwa [tsub_zero, show gluedWienerProcess 1 - gluedWienerProcess 0 = gluedWienerProcess 1 by
            ext ω; simp [gluedWienerProcess_zero]] at h0
        have hle_real := probReal_indep_gaussian_sum_pos_le hv_ge hW1_law
          (hasLaw_zPhase2 n ω_R) (indepFun_wiener1_zPhase2 n ω_R)
        have hslice : (fun ω_W ↦ (ω_W, ω_R)) ⁻¹' E_good =
            {ω_W : WienerSeq | 0 < gluedWienerProcess 1 ω_W ∧
              0 < gluedWienerProcess 1 ω_W + zPhase2 n ω_R ω_W} := by
          ext ω_W
          simp only [Set.mem_preimage, E_good, Set.mem_ofPred_eq, hG, true_and, wProc_apply]
          constructor
          · rintro ⟨h1, hS⟩; rw [hS_pos n (ω_W, ω_R) (by rwa [wProc_apply]), wProc_apply] at hS
            exact ⟨h1, (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (by positivity))).mp hS⟩
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
            rw [hS_pos n (ω_W, ω_R) (by rwa [wProc_apply]), wProc_apply]
            exact mul_pos (Real.sqrt_pos.mpr (by positivity)) h2
        rw [hslice, ← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hle_real
      · have hslice : (fun ω_W ↦ (ω_W, ω_R)) ⁻¹' E_good = ∅ := by
          ext ω_W; simp [E_good, hG]
        simp [hslice]
    have hlint : ∫⁻ ω_R, stdWienerInfinitePi ((fun ω_W ↦ (ω_W, ω_R)) ⁻¹' E_good) ∂P_Rad ≤
        ENNReal.ofReal 0.315 := by
      refine (lintegral_mono hpt).trans_eq ?_
      simp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hP_pos : P_ex.real {ω | 0 < wProc 1 ω ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω} ≤ 0.33 := by
    have hsnd : P_ex.real (Prod.snd ⁻¹' (G_rad n)ᶜ) = P_Rad.real (G_rad n)ᶜ := by
      rw [measureReal_def, ← Measure.map_apply measurable_snd (hG_rad_meas n).compl, P_ex_def,
        Measure.map_snd_prod, measure_univ, one_smul, ← measureReal_def]
    have hle := (measureReal_mono (μ := P_ex) h_sub_pos).trans (measureReal_union_le _ _)
    rw [hsnd] at hle; linarith
  have hsplit_all : {ω : SpaceΩ₀ | 0 < scoreSum (Tn_ex n) (ξn n) ω} =
      {ω | wProc 1 ω ≤ 0 ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω} ∪
        {ω | 0 < wProc 1 ω ∧ 0 < scoreSum (Tn_ex n) (ξn n) ω} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
    · intro hS; rcases lt_or_ge 0 (wProc 1 ω) with h | h
      · exact Or.inr ⟨h, hS⟩
      · exact Or.inl ⟨h, hS⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hle_all := (measureReal_mono (subset_of_eq hsplit_all)).trans
    (measureReal_union_le (μ := P_ex) _ _)
  rw [hP_nonpos n] at hle_all
  linarith

/-- **Counterexample to unguarded `thm:studentized` and `thm:selfnorm`** (`manuscript3.tex:801-814`,
`1204-1216`): there exists a concrete adaptive experiment on a standard Borel probability space
satisfying ALL standing assumptions wrt `dataFiltration` (`IsDeterministicScoredSet`, `IsSUTVA`,
`IsIIDArrivals`, `IsLoggingIntegrity`, `IsExogenousPropensity`, `IsSeqRandomized`, `HasOverlap`,
`HasOutcomeMoments`, uniform 4th-moment bound, `IsPredictableNuis`, `HasNuisStability`,
`HasVarGrowth`) as well as ALL explicit hypotheses (i)–(iii) of `thm:selfnorm`
(`V_𝒯^2 →^P ∞`, `P(Q_𝒯 > 0) → 1`, `Q_𝒯 / V_𝒯^2 →^P 1`, and the Lyapunov condition), yet failing
filtration nesting and failing BOTH `S_𝒯 / √Q_𝒯 ⇒ N(0, 1)` and
`√|𝒯_n| (θ̂_n - θ_0) / √V̂_n ⇒ N(0, 1)`. -/
theorem exists_adaptiveExperiment_counterexample_thm_studentized :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (_ : @StandardBorelSpace Ω₀ mΩ₀)
      (P₀ : @Measure Ω₀ mΩ₀) (_ : @IsProbabilityMeasure Ω₀ mΩ₀ P₀)
      (Xn : ℕ → ℕ → Ω₀ → Unit) (An : ℕ → ℕ → Ω₀ → Bool) (Yn pin : ℕ → ℕ → Ω₀ → ℝ)
      (Ypotn : ℕ → ℕ → Bool → Ω₀ → ℝ) (m0n m1n : ℕ → ℕ → Ω₀ → Unit → ℝ)
      (Tn : ℕ → Finset ℕ) (hn : ℕ → ℕ)
      (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
      (hYn : ∀ n s, Measurable (Yn n s)) (hpin : ∀ n s, Measurable (pin n s))
      (ε C_nuis M_Y vLow : ℝ),
      IsDeterministicScoredSet Tn hn ∧
      (∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) P₀ (Tn n)) ∧
      (∀ n, IsIIDArrivals (dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (Ypotn n) P₀ (Tn n)) ∧
      (∀ n, IsLoggingIntegrity (dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (An n) (pin n) P₀ (Tn n)) ∧
      (∀ n, IsExogenousPropensity (dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (Ypotn n) (pin n) P₀ (hXn n) (Tn n)) ∧
      (∀ n, IsSeqRandomized (dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (An n) (Ypotn n) (pin n) P₀
        (fun s ↦ preTreatSigma_le _ (hXn n s) (hpin n s)) (Tn n)) ∧
      (0 < ε ∧ ∀ n, HasOverlap (pin n) P₀ (Tn n) ε) ∧
      (∀ n, HasOutcomeMoments (Ypotn n) P₀) ∧
      (0 ≤ M_Y ∧ ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂P₀ ≤ M_Y) ∧
      (∀ n, IsPredictableNuis (dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n)) (m0n n) (m1n n) (Tn n)) ∧
      HasNuisStability Xn m0n m1n (fun _ ↦ P₀) Tn C_nuis ∧
      HasVarGrowth (fun n ↦ dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n)) (fun _ ↦ P₀) Tn
        (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) P₀)) vLow ∧
      (∀ R : ℝ, Tendsto (fun n ↦ P₀.real {ω | predQuadVar
        (dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n)) P₀
        (Tn n) (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) P₀)) ω < R}) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ P₀.real {ω | 0 < realizedQuadVar (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω}) atTop (𝓝 1) ∧
      (∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤ |realizedQuadVar (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω / predQuadVar
        (dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n)) P₀
        (Tn n) (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) P₀)) ω - 1|}) atTop (𝓝 0)) ∧
      (∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤ (predQuadVar
        (dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n)) P₀
        (Tn n) (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) P₀)) ω)⁻¹ ^ 2 * ∑ t ∈ Tn n, ∫ ω', |centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀) t ω'| ^ (4 : ℕ) ∂P₀}) atTop (𝓝 0)) ∧
      ¬ (∀ n j,
        dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n) j ≤
        dataFiltration (Xn (n + 1)) (An (n + 1)) (Yn (n + 1)) (pin (n + 1))
          (hXn (n + 1)) (hAn (n + 1)) (hYn (n + 1)) (hpin (n + 1)) j) ∧
      ¬ TendstoInDistribution (fun n ω ↦
        scoreSum (Tn n) (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n)
          (pin n)) (targetATE (Ypotn n) P₀)) ω /
        √(realizedQuadVar (Tn n) (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n)
          (m1n n) (pin n)) (targetATE (Ypotn n) P₀)) ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) ∧
      ¬ TendstoInDistribution (fun n ω ↦
        √((Tn n).card : ℝ) * (ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n)
          (pin n)) ω - targetATE (Ypotn n) P₀) /
        √(sampleVarEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) := by
  have : StandardBorelSpace SpaceΩ₀ := inferInstance
  obtain ⟨hDet, hSUTVA, hIID, hLog, hExog, hSeq, hOverlap, hMom, hMY, hPred, hNuis, hVG⟩ :=
    ex_standing_assumptions
  let ℱn : ℕ → Filtration ℕ inferInstance := fun n ↦
    dataFiltration (Xn_ex n) (An_ex n) (Yn_ex n) (pin_ex n)
      (measurable_Xn_ex n) (measurable_An_ex n) (measurable_Yn_ex n) (measurable_pin_ex n)
  let φn := fun n ↦ scoredOutcome (An_ex n) (Xn_ex n) (Yn_ex n) (m0_ex n)
    (m0_ex n) (pin_ex n)
  let ξn := fun n ↦ centeredScore (φn n) (targetATE (Ypotn_ex n) P_ex)
  have hAdapt := adapted_dataFiltration_of_isDeterministicScoredSet
    measurable_Xn_ex measurable_An_ex measurable_Yn_ex measurable_pin_ex hDet
  have hMDS : IsMartingaleDiffArray (zeroPadScored Tn_ex ξn) ℱn hn_ex (fun _ ↦ P_ex) := by
    rw [zeroPadScored_def]
    exact isMartingaleDiffArray_centeredScore measurable_Xn_ex measurable_An_ex
      (fun n s a ↦ by
        have heq : Ypotn_ex n s a = fun ω ↦
            (if a = true then (1 / 2 : ℝ) else -(1 / 2)) *
              (√((n : ℝ) + 1) * (wProc (tGrid n s) ω - wProc (tGrid n (s - 1)) ω)) := by
          ext ω; simp only [Ypotn_ex_apply, eta_apply, dW_apply]; split_ifs <;> rfl
        rw [heq]
        exact measurable_const.mul (measurable_const.mul
          ((measurable_wProc _).sub (measurable_wProc _))))
      measurable_pin_ex
      (fun n s ↦ preTreatSigma_le _ (measurable_Xn_ex n s) (measurable_pin_ex n s))
      hDet hSUTVA hIID hLog hExog hSeq hOverlap hMom hPred hNuis hAdapt
  obtain ⟨C4, hC4_nn, _, hBdd4⟩ := uniform_fourth_moment_bound
    (fun n t _ ↦ measurable_An_ex n t) (fun n t _ ↦ (measurable_pin_ex n t).aestronglyMeasurable)
    hSUTVA (fun n t ht ↦ ((isIIDArrivals_iff ..).mp (hIID n) t ht).1) hMom
    zero_le_one hMY hOverlap hNuis
  have hvLow_pos : 0 < ((1 / 2 : ℝ) / (1 - pExp)) :=
    div_pos (by norm_num) (by linarith [pExp_lt_half])
  have hCard : Tendsto (fun n ↦ (Tn_ex n).card) atTop atTop :=
    ((hasVarGrowth_iff ..).mp hVG).2.1
  have hVG_prob := ((hasVarGrowth_iff ..).mp hVG).2.2
  have hV_lt : Tendsto (fun n ↦ P_ex.real {ω | predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω <
      ((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ)}) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hVG_prob).congr'
      (.of_forall fun n ↦ ?_) |>.trans (by simp)
    have hm : MeasurableSet {ω | ((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ) ≤
        predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω} := by
      have hsm : StronglyMeasurable (predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n)) := by
        rw [predQuadVar_def]; exact Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
          stronglyMeasurable_condExp.mono ((ℱn n).le (t - 1))
      exact hsm.measurable measurableSet_Ici
    rw [show {ω | predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω <
          ((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ)} =
        {ω | ((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ) ≤
          predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω}ᶜ by ext ω; simp [not_le],
      probReal_compl_eq_one_sub hm]
  have hV_inf (R : ℝ) : Tendsto (fun n ↦ P_ex.real {ω | predQuadVar (ℱn n) P_ex (Tn_ex n)
      (ξn n) ω < R}) atTop (𝓝 0) := by
    have hbig : Tendsto (fun n ↦ ((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hCard).const_mul_atTop hvLow_pos
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hV_lt
    filter_upwards [hbig.eventually (eventually_ge_atTop R)] with n hn
    exact measureReal_mono fun ω (hω : predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω < R) ↦
      lt_of_lt_of_le hω hn
  have hQ_pos := tendsto_prob_realizedQuadVar_pos_of_hasVarGrowth hDet hMDS
    (fun n t ht ↦ (hBdd4 n t ht).1) (fun n t ht ↦ (hBdd4 n t ht).2) hVG
  have hQV_ratio := tendstoInProbability_realizedQuadVar_div_predQuadVar hDet hMDS
    (fun n t ht ↦ (hBdd4 n t ht).1) (fun n t ht ↦ (hBdd4 n t ht).2) hVG
  have hLyap (η : ℝ) (hη : 0 < η) : Tendsto (fun n ↦ P_ex.real {ω | η ≤
      (predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω)⁻¹ ^ 2 *
        ∑ t ∈ Tn_ex n, ∫ ω', |ξn n t ω'| ^ (4 : ℕ) ∂P_ex}) atTop (𝓝 0) := by
    have hdiv_zero : Tendsto (fun n ↦ C4 / (((1 / 2 : ℝ) / (1 - pExp)) ^ 2 *
        ((Tn_ex n).card : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := C4)).div_atTop
        ((tendsto_natCast_atTop_atTop.comp hCard).const_mul_atTop (sq_pos_of_pos hvLow_pos))
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hV_lt
    filter_upwards [hCard.eventually (eventually_ge_atTop 1),
      hdiv_zero.eventually (gt_mem_nhds hη)] with n h1n hsmall
    refine measureReal_mono fun ω hω ↦ ?_
    by_contra hnot; simp only [Set.mem_ofPred_eq, not_lt] at hnot
    have hc_pos : (0 : ℝ) < (Tn_ex n).card := Nat.cast_pos.mpr h1n
    have hV_pos : 0 < ((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ) := mul_pos hvLow_pos hc_pos
    have hsum_le : ∑ t ∈ Tn_ex n, ∫ ω', |ξn n t ω'| ^ (4 : ℕ) ∂P_ex ≤ C4 * ((Tn_ex n).card : ℝ) :=
      (Finset.sum_le_sum fun t ht ↦ (hBdd4 n t ht).2).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm])
    have hinv_le : (predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω)⁻¹ ^ 2 ≤
        (((1 / 2 : ℝ) / (1 - pExp)) * ((Tn_ex n).card : ℝ))⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hV_pos.le.trans hnot)) (inv_anti₀ hV_pos hnot) 2
    have hprod_le : (predQuadVar (ℱn n) P_ex (Tn_ex n) (ξn n) ω)⁻¹ ^ 2 *
        ∑ t ∈ Tn_ex n, ∫ ω', |ξn n t ω'| ^ (4 : ℕ) ∂P_ex ≤
        C4 / (((1 / 2 : ℝ) / (1 - pExp)) ^ 2 * ((Tn_ex n).card : ℝ)) := by
      have h1 := mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun t _ ↦
        integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (by positivity)
      refine h1.trans_eq ?_; field_simp [hvLow_pos.ne', hc_pos.ne']
    exact not_lt_of_ge hω (hprod_le.trans_lt hsmall)
  have hS_aem (n : ℕ) : AEMeasurable (scoreSum (Tn_ex n) (ξn n)) P_ex := by
    rw [scoreSum_def]
    exact Finset.aemeasurable_fun_sum _ fun t ht ↦ by
      have hcc := Finset.mem_Icc.mp ((isDeterministicScoredSet_iff ..).mp hDet n ht)
      rw [show ξn n t = zeroPadScored Tn_ex ξn n (t - 1) from funext fun ω ↦ by
        simp [zeroPadScored_apply, show t - 1 + 1 = t by omega, ht]]
      exact (hMDS.stronglyMeasurable_ambient n (by omega)).aemeasurable
  have hQ_aem (n : ℕ) : AEMeasurable (realizedQuadVar (Tn_ex n) (ξn n)) P_ex := by
    rw [realizedQuadVar_def]
    exact Finset.aemeasurable_fun_sum _ fun t ht ↦ by
      have hcc := Finset.mem_Icc.mp ((isDeterministicScoredSet_iff ..).mp hDet n ht)
      rw [show ξn n t = zeroPadScored Tn_ex ξn n (t - 1) from funext fun ω ↦ by
        simp [zeroPadScored_apply, show t - 1 + 1 = t by omega, ht]]
      exact ((hMDS.stronglyMeasurable_ambient n (by omega)).pow 2).aemeasurable
  have hφ_aem (n : ℕ) (t : ℕ) (ht : t ∈ Tn_ex n) : AEMeasurable (φn n t) P_ex := by
    have hcc := Finset.mem_Icc.mp ((isDeterministicScoredSet_iff ..).mp hDet n ht)
    rw [show φn n t = fun ω ↦ zeroPadScored Tn_ex ξn n (t - 1) ω + targetATE (Ypotn_ex n) P_ex from
      funext fun ω ↦ by
        simp [zeroPadScored_apply, show t - 1 + 1 = t by omega, ht, ξn, centeredScore_apply]]
    exact ((hMDS.stronglyMeasurable_ambient n (by omega)).add stronglyMeasurable_const).aemeasurable
  have hVhat_aem (n : ℕ) : AEMeasurable (sampleVarEst (Tn_ex n) (φn n)) P_ex := by
    rw [sampleVarEst_def]
    have hate : AEMeasurable (ateEst (Tn_ex n) (φn n)) P_ex := by
      rw [ateEst_def]; exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ (hφ_aem n))
    exact aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum _ fun t ht ↦ ((hφ_aem n t ht).sub hate).pow_const 2)
  have hW_aem (n : ℕ) : AEMeasurable (fun ω ↦ √((Tn_ex n).card : ℝ) *
      (ateEst (Tn_ex n) (φn n) ω - targetATE (Ypotn_ex n) P_ex)) P_ex := by
    have hate : AEMeasurable (ateEst (Tn_ex n) (φn n)) P_ex := by
      rw [ateEst_def]; exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ (hφ_aem n))
    exact aemeasurable_const.mul (hate.sub aemeasurable_const)
  have hnot_sn : ¬ TendstoInDistribution (fun n ω ↦
      scoreSum (Tn_ex n) (ξn n) ω / √(realizedQuadVar (Tn_ex n) (ξn n) ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P_ex) (gaussianReal 0 1) := by
    intro hclt
    have hhalf := (tendsto_prob_pos_of_div_sqrt_tendstoInDistribution hS_aem hQ_aem hclt).2
    obtain ⟨n, hn_gt, hn_le⟩ :=
      (((tendsto_order.mp hhalf).1 (0.46 : ℝ) (by norm_num)).and
        eventually_probReal_scoreSum_pos_le).exists
    exact not_lt_of_ge hn_le hn_gt
  have hnot_stud : ¬ TendstoInDistribution (fun n ω ↦
      √((Tn_ex n).card : ℝ) * (ateEst (Tn_ex n) (φn n) ω - targetATE (Ypotn_ex n) P_ex) /
        √(sampleVarEst (Tn_ex n) (φn n) ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P_ex) (gaussianReal 0 1) := by
    intro hclt
    have hhalf := (tendsto_prob_pos_of_div_sqrt_tendstoInDistribution hW_aem hVhat_aem hclt).2
    have heq_set (n : ℕ) :
        {ω | 0 < √((Tn_ex n).card : ℝ) *
          (ateEst (Tn_ex n) (φn n) ω - targetATE (Ypotn_ex n) P_ex)} =
        {ω | 0 < scoreSum (Tn_ex n) (ξn n) ω} := by
      have hc_pos : (0 : ℝ) < (Tn_ex n).card :=
        Nat.cast_pos.mpr (by rw [Tn_ex_def, Nat.card_Icc]; omega)
      ext ω
      simp only [Set.mem_ofPred_eq, ateEst_apply, scoreSum_apply, ξn, centeredScore_apply,
        targetATE_ex_eq_zero, sub_zero]
      rw [mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr hc_pos),
        mul_pos_iff_of_pos_left (inv_pos.mpr hc_pos)]
    simp_rw [heq_set] at hhalf
    obtain ⟨n, hn_gt, hn_le⟩ :=
      (((tendsto_order.mp hhalf).1 (0.46 : ℝ) (by norm_num)).and
        eventually_probReal_scoreSum_pos_le).exists
    exact not_lt_of_ge hn_le hn_gt
  exact ⟨SpaceΩ₀, inferInstance, inferInstance, P_ex, inferInstance, Xn_ex, An_ex, Yn_ex, pin_ex,
    Ypotn_ex, m0_ex, m0_ex, Tn_ex, hn_ex, measurable_Xn_ex, measurable_An_ex, measurable_Yn_ex,
    measurable_pin_ex, pExp, 0, 1, (1 / 2) / (1 - pExp), hDet, hSUTVA, hIID, hLog, hExog, hSeq,
    ⟨pExp_pos, hOverlap⟩, hMom, ⟨zero_le_one, hMY⟩, hPred, hNuis, hVG, hV_inf, hQ_pos, hQV_ratio,
    hLyap, ex_not_nested_dataFiltration, hnot_sn, hnot_stud⟩

end RefutationProof

end Papers.arxiv_2602_15559

end
