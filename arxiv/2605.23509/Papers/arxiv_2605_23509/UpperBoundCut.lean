module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.UpperBoundAnalysis
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Cut Analysis of `globpart` (Sections 4–5)

This module proves the charging and expected edge-cut theorems of Kumar, Lahiri, and Seshadhri
(`arXiv:2605.23509`, Sections 4–5) unconditionally under standard Lean axioms:

- `claim_new_charging`: Claim `clm:newcharging` (`main.tex:1192-1194`).
- `claim_cut_val_bound`: Claim `clm:cutvalbnd` (`main.tex:1186-1188`).
- `theorem_edge_cut_bound`: Theorem `thm:edgecut:bnd` (`main.tex:1028-1031`).
- `globpart_cut_bound_two_thirds`: Markov `≥ 2/3` success probability bound on `UbSeed`.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph
open scoped BigOperators

public section

private theorem one_sub_pow_le_quad {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ c : ℕ, (1 - δ) ^ c ≤ 1 - (c : ℝ) * δ + (c : ℝ) ^ 2 * δ ^ 2 / 2
  | 0 => by simp
  | c + 1 => by
      have ih := one_sub_pow_le_quad hδ0 hδ1 c
      have h1 : (1 - δ) ^ (c + 1) = (1 - δ) * (1 - δ) ^ c := by rw [pow_succ, mul_comm]
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith only [hδ1] : 0 ≤ 1 - δ)
      have hcube : 0 ≤ (c : ℝ) ^ 2 * δ ^ 3 / 2 := by positivity
      have hsq : 0 ≤ δ ^ 2 / 2 := by positivity
      rw [h1]
      push_cast
      nlinarith only [hmul, hcube, hsq]

private theorem mul_le_two_mul_one_sub_pow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {c : ℕ} (hcδ : (c : ℝ) * δ ≤ 1) :
    (c : ℝ) * δ ≤ 2 * (1 - (1 - δ) ^ c) := by
  have hq := one_sub_pow_le_quad hδ0 hδ1 c
  have hc0 : 0 ≤ (c : ℝ) * δ := by positivity
  have hsq : (c : ℝ) ^ 2 * δ ^ 2 ≤ (c : ℝ) * δ := by
    have : (c : ℝ) ^ 2 * δ ^ 2 = ((c : ℝ) * δ) * ((c : ℝ) * δ) := by ring
    nlinarith only [this, hc0, hcδ]
  linarith only [hq, hsq]

/-! ### 1. Claim `clm:newcharging` (`main.tex:1192-1194`) -/

/-- **Claim `clm:newcharging` (`main.tex:1192-1194`)**: the expected total number of free-vertex
captures (with repetitions) across all `ubHBar r ε` phases is at most `2 * n` (and hence `≤ 4 * n`).
-/
theorem claim_new_charging {n d N r : ℕ} (hn1 : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (L : Fin n ↪ Fin N) {ε : ℝ} :
    ∑ h : Fin (ubHBar r ε),
      (𝔼 seed : UbSeed r N ε,
        ∑ v : Fin n,
          (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
            globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ)) ≤
      2 * (n : ℝ) := by
  classical
  have hρ0 := ubRho_pos r ε
  have hφ0 := ubPhi_pos r ε
  have hδ0 := ubDelta_pos r ε
  have hδ1 := ubDelta_le_one r ε
  obtain ⟨hδ_ball, hball_b⟩ := ub_delta_ball_le r ε
  have hrewrite :
      ∑ h : Fin (ubHBar r ε),
        (𝔼 seed : UbSeed r N ε,
          ∑ v : Fin n,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
              globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ)) =
      ∑ u : Fin n, ∑ h : Fin (ubHBar r ε),
        𝔼 seed : UbSeed r N ε,
          ∑ v : Fin n,
            if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v ∧
              u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h _
    rw [← ubExpect_sum]
    congr 1; funext seed
    have hinner : ∀ v : Fin n,
        (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
            (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
          globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
            (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) =
        ∑ u : Fin n,
          if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h v ∧
            u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0 := by
      intro v
      rw [Finset.sum_boole]
      congr 2; ext u; simp
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hrewrite]
  have hper_uh : ∀ (u : Fin n) (h : Fin (ubHBar r ε)),
      (𝔼 seed : UbSeed r N ε,
        ∑ v : Fin n,
          if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h v ∧
            u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0) ≤
      2 * (𝔼 seed : UbSeed r N ε,
        ((if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
            (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0) -
        (if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
            (ubDecodeS2 r N ε hn1 seed.2.2) (h.1 + 1) then (1 : ℝ) else 0))) := by
    intro u h
    rw [← ubExpect_const_mul]
    have hswapL : ∀ f : UbSeed r N ε → ℝ,
        (𝔼 seed : UbSeed r N ε, f seed) =
        𝔼 p : UbSeedT r N ε × UbSeedS2 r N ε, 𝔼 sH : UbSeedH r N ε, f (sH, p.1, p.2) := by
      intro f; rw [ubExpectProdEq, ubExpect_comm]
    rw [hswapL, hswapL]
    apply ubExpect_mono; rintro ⟨sT, sS2⟩
    rw [ubExpectPiSplit h, ubExpectPiSplit h]
    apply ubExpect_mono; intro restH
    let sH_of : (Fin (ubBwise r ε * ubFieldH r N ε) → Bool) → UbSeedH r N ε :=
      fun cur i => if hi : i = h then cur else restH ⟨i, hi⟩
    let Ffixed := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
      (ubDecodeH r N ε (sH_of (fun _ => false))) (ubDecodeT r N ε sT)
      (ubDecodeS2 r N ε hn1 sS2) h.1
    let kfixed := findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed (ubDecodeS2 r N ε hn1 sS2 h)
    have hFh_const : ∀ cur,
        globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
          (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT) (ubDecodeS2 r N ε hn1 sS2) h.1 =
        Ffixed := fun cur => globpartFree_congr_prefix G d _ _ L _ _ _ _ _ _ _ h.1
          fun h' hlt => ⟨by
            funext x
            simp [ubDecodeH_apply, sH_of, Fin.ne_of_val_ne (Nat.ne_of_lt hlt)], rfl, rfl⟩
    have hkh_const : ∀ cur,
        globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
          (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT) (ubDecodeS2 r N ε hn1 sS2) h =
        kfixed := fun cur => by rw [globpartK_eq, hFh_const cur]
    by_cases huF : u ∈ Ffixed
    · let Su : Finset (Fin n) := univ.filter fun v =>
        u ∈ cluster G d (ubRho r ε) (ubPhi r ε) L v ((ubDecodeT r N ε sT h (L v)).1 + 1) kfixed
      have hSu_sub_IB : Su ⊆ inverseBall G d (ubRho r ε) (ubSteps r ε) u := by
        intro v hv
        have huC := (mem_filter.mp hv).2
        have hsupp := (cluster_spec G hd (le_of_lt hρ0) (le_of_lt hφ0) L v
          ((ubDecodeT r N ε sT h (L v)).1 + 1) kfixed).2.2 huC
        rw [mem_truncSupp] at hsupp
        rw [mem_inverseBall]
        exact ⟨⟨(ubDecodeT r N ε sT h (L v)).1 + 1,
          Nat.succ_lt_succ (ubDecodeT r N ε sT h (L v)).2⟩, hsupp⟩
      have hSu_card : (#Su : ℝ) ≤ (ubSteps r ε : ℝ) / ubRho r ε := by
        have h1 : (#Su : ℝ) ≤ (#(inverseBall G d (ubRho r ε) (ubSteps r ε) u) : ℝ) := by
          exact_mod_cast Finset.card_le_card hSu_sub_IB
        have h2 := claim_ball_size G hd hdeg hρ0 (ubRho_lt_half r ε) (ubSteps_pos r ε) u
        exact h1.trans h2
      have hSu_le_b : #Su ≤ ubBwise r ε := by
        have : (#Su : ℝ) ≤ (ubBwise r ε : ℝ) := hSu_card.trans hball_b
        exact_mod_cast this
      have hSu_δ : (#Su : ℝ) * ubDelta r ε ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right hSu_card (le_of_lt hδ0)
        linarith only [h1, hδ_ball]
      let hhash :
          (Fin (ubBwise r ε * ubFieldH r N ε) → Bool) → Fin n → Fin (2 ^ ubFieldH r N ε) :=
        fun cur v => polyHashBits (ubBwise r ε) (ubFieldH r N ε) N
          (ubFieldH_pos r N ε) (ubFieldH_ge_N r N ε) cur (L v)
      have hh_ind : Cslib.Probability.IsKWiseIndependentHash (ubBwise r ε) hhash :=
        (isKWiseIndependentHash_polyHashBits (ubBwise r ε) (ubFieldH r N ε) N
          (ubFieldH_pos r N ε) (ubFieldH_ge_N r N ε)).comp L.injective
      let ber : Fin (2 ^ ubFieldH r N ε) → Bool := fun y =>
        decide (y.1 < 2 ^ (ubFieldH r N ε - ubDeltaExp r ε))
      have hber_mean :
          (𝔼 y : Fin (2 ^ ubFieldH r N ε), if ber y then (1 : ℝ) else 0) = ubDelta r ε := by
        have h1 := expect_ber_threshold (ubFieldH r N ε) (ubDeltaExp r ε)
          (ubFieldH_ge_deltaExp r N ε)
        have hrew : (𝔼 y : Fin (2 ^ ubFieldH r N ε), if ber y then (1 : ℝ) else 0) =
            𝔼 y : Fin (2 ^ ubFieldH r N ε),
              if y.1 < 2 ^ (ubFieldH r N ε - ubDeltaExp r ε) then (1 : ℝ) else 0 := by
          congr 1; funext y; simp [ber]
        rw [hrew, h1, ubDelta_eq_inv_pow]
      have hber_eq : ∀ cur v, ber (hhash cur v) = ubDecodeH r N ε (sH_of cur) h (L v) := by
        intro cur v
        rw [ubDecodeH_apply, kwiseBer_apply]
        simp [ber, hhash, sH_of]
      have hLHS : (𝔼 cur,
          ∑ v : Fin n,
            if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h v ∧
              u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h.1 then (1 : ℝ) else 0) =
          (#Su : ℝ) * ubDelta r ε := by
        have hterm : ∀ cur,
            (∑ v : Fin n,
              if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                  (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                  (ubDecodeS2 r N ε hn1 sS2) h v ∧
                u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                  (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                  (ubDecodeS2 r N ε hn1 sS2) h.1 then (1 : ℝ) else 0) =
            ∑ v ∈ Su, if ber (hhash cur v) then (1 : ℝ) else 0 := by
          intro cur
          rw [← Finset.sum_subset (subset_univ Su)]
          · apply Finset.sum_congr rfl; intro v hv
            rw [hFh_const cur]
            have huC := (mem_filter.mp hv).2
            simp only [globpartCluster_eq, hkh_const cur, huF, and_true, ← hber_eq cur v]
            by_cases hb : ber (hhash cur v) = true <;> simp [hb, huC]
          · intro v _ hvNot
            rw [hFh_const cur]
            have huNot : u ∉ cluster G d (ubRho r ε) (ubPhi r ε) L v
                ((ubDecodeT r N ε sT h (L v)).1 + 1) kfixed := fun hc =>
              hvNot (mem_filter.mpr ⟨mem_univ v, hc⟩)
            simp only [globpartCluster_eq, hkh_const cur, huF, and_true]
            by_cases hH : ubDecodeH r N ε (sH_of cur) h (L v) = true
            · simp [hH, huNot]
            · simp [hH]
        simp_rw [hterm]
        rw [ubExpect_sum]
        have hper_v : ∀ v ∈ Su,
            (𝔼 cur, if ber (hhash cur v) then (1 : ℝ) else 0) = ubDelta r ε := by
          intro v _
          have h1 : #{v} ≤ ubBwise r ε := by
            rw [Finset.card_singleton]; have := ubBHalf_ge_four r ε
            rw [ubBwise_eq_two_mul]; omega
          have hexp := hh_ind.expect_prod h1 (fun _ y => if ber y then (1 : ℝ) else 0)
          simpa only [Finset.prod_singleton, hber_mean] using hexp
        rw [Finset.sum_congr rfl hper_v, Finset.sum_const, nsmul_eq_mul]
      have hRHS : (𝔼 cur,
          2 * ((if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
              (ubDecodeS2 r N ε hn1 sS2) h.1 then (1 : ℝ) else 0) -
            (if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
              (ubDecodeS2 r N ε hn1 sS2) (h.1 + 1) then (1 : ℝ) else 0))) =
          2 * (1 - (1 - ubDelta r ε) ^ #Su) := by
        rw [ubExpect_const_mul]
        congr 1
        have hdiff : ∀ cur,
            ((if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h.1 then (1 : ℝ) else 0) -
              (if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) (h.1 + 1) then (1 : ℝ) else 0)) =
            1 - ∏ v ∈ Su, (if ber (hhash cur v) then (0 : ℝ) else 1) := by
          intro cur
          rw [globpartFree_succ, hFh_const cur]
          simp only [huF, ↓reduceIte, mem_sdiff, true_and, mem_biUnion, mem_univ]
          have hcapt_iff : (∃ v : Fin n, u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L
              (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
              (ubSamples r ε) (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
              (ubDecodeS2 r N ε hn1 sS2) h v) ↔
              ∃ v ∈ Su, ber (hhash cur v) = true := by
            constructor
            · rintro ⟨v, hv⟩
              rw [globpartCluster_eq, hkh_const cur, ← hber_eq cur v] at hv
              split_ifs at hv with hb
              · exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩, hb⟩
              · exact (Finset.notMem_empty _ hv).elim
            · rintro ⟨v, hvSu, hb⟩
              refine ⟨v, ?_⟩
              simp only [globpartCluster_eq, hkh_const cur, ← hber_eq cur v, hb, ↓reduceIte]
              exact (mem_filter.mp hvSu).2
          by_cases hex : ∃ v ∈ Su, ber (hhash cur v) = true
          · have hnot_mem : ¬ (¬ ∃ v : Fin n, u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L
                (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
                (ubSamples r ε) (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h v) := fun h => h (hcapt_iff.mpr hex)
            simp only [hnot_mem, ↓reduceIte, sub_zero]
            rcases hex with ⟨v₀, hv₀, hb₀⟩
            have hprod0 : ∏ v ∈ Su, (if ber (hhash cur v) then (0 : ℝ) else 1) = 0 :=
              Finset.prod_eq_zero hv₀ (by simp [hb₀])
            rw [hprod0, sub_zero]
          · have hmem : ¬ ∃ v : Fin n, u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L
                (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
                (ubSamples r ε) (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h v := fun h => hex (hcapt_iff.mp h)
            simp only [hmem, not_false_eq_true, ↓reduceIte, sub_self]
            have hprod1 : ∏ v ∈ Su, (if ber (hhash cur v) then (0 : ℝ) else 1) = 1 :=
              Finset.prod_eq_one fun v hv => by
                have hnb : ¬ ber (hhash cur v) = true := fun hb => hex ⟨v, hv, hb⟩
                simp [hnb]
            rw [hprod1, sub_self]
        simp_rw [hdiff]
        rw [ubExpect_sub, Fintype.expect_const]
        congr 1
        have hexp := hh_ind.expect_prod hSu_le_b (fun _ y => if ber y then (0 : ℝ) else 1)
        rw [hexp]
        have hcomp_mean : (𝔼 y : Fin (2 ^ ubFieldH r N ε), if ber y then (0 : ℝ) else 1) =
            1 - ubDelta r ε := by
          have h1 : ∀ y : Fin (2 ^ ubFieldH r N ε),
              (if ber y then (0 : ℝ) else 1) = 1 - (if ber y then (1 : ℝ) else 0) := by
            intro y; split_ifs <;> norm_num
          simp_rw [h1]
          rw [ubExpect_sub, Fintype.expect_const, hber_mean]
        simp only [hcomp_mean, Finset.prod_const]
      rw [hLHS, hRHS]
      exact mul_le_two_mul_one_sub_pow (le_of_lt hδ0) hδ1 hSu_δ
    · have hL0 : ∀ cur,
          (∑ v : Fin n,
            if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h v ∧
              u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
                (ubDecodeS2 r N ε hn1 sS2) h.1 then (1 : ℝ) else 0) = 0 := by
        intro cur; rw [hFh_const cur]; simp [huF]
      have hR0 : ∀ cur,
          2 * ((if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
              (ubDecodeS2 r N ε hn1 sS2) h.1 then (1 : ℝ) else 0) -
            (if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
              (ubDecodeS2 r N ε hn1 sS2) (h.1 + 1) then (1 : ℝ) else 0)) = 0 := by
        intro cur
        have huNot_next : u ∉ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
            (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε (sH_of cur)) (ubDecodeT r N ε sT)
            (ubDecodeS2 r N ε hn1 sS2) (h.1 + 1) := by
          rw [globpartFree_succ, hFh_const cur, mem_sdiff]
          exact fun hmem => huF hmem.1
        rw [hFh_const cur]; simp [huF, huNot_next]
      dsimp only [sH_of] at hL0 hR0
      simp_rw [hL0, hR0]
      exact le_rfl
  have hper_u : ∀ u : Fin n,
      (∑ h : Fin (ubHBar r ε),
        𝔼 seed : UbSeed r N ε,
          ∑ v : Fin n,
            if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v ∧
              u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0) ≤ 2 := by
    intro u
    have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ univ) => hper_uh u h
    rw [← Finset.mul_sum] at hsum_le
    have htele : ∀ seed : UbSeed r N ε,
        (∑ h : Fin (ubHBar r ε),
          ((if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0) -
          (if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) (h.1 + 1) then (1 : ℝ) else 0))) ≤ 1 := by
      intro seed
      let f : ℕ → ℝ := fun k =>
        if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
          (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
          (ubDecodeS2 r N ε hn1 seed.2.2) k then 1 else 0
      have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, (f i - f (i + 1)) = f 0 - f m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
      change ∑ h : Fin (ubHBar r ε), (f h.1 - f (h.1 + 1)) ≤ 1
      rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i + 1)), hrange]
      have hf0 : f 0 = 1 := by simp [f, globpartFree_zero]
      have hfm : 0 ≤ f (ubHBar r ε) := by dsimp only [f]; split_ifs <;> norm_num
      linarith only [hf0, hfm]
    have hexp_le1 : (𝔼 seed : UbSeed r N ε,
        ∑ h : Fin (ubHBar r ε),
          ((if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0) -
          (if u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2) (h.1 + 1) then (1 : ℝ) else 0))) ≤ 1 :=
      (ubExpect_mono htele).trans_eq (Fintype.expect_const _)
    rw [ubExpect_sum] at hexp_le1
    linarith only [hsum_le, hexp_le1]
  calc
    (∑ u : Fin n, ∑ h : Fin (ubHBar r ε),
        𝔼 seed : UbSeed r N ε,
          ∑ v : Fin n,
            if u ∈ globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v ∧
              u ∈ globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1 then (1 : ℝ) else 0)
        ≤ ∑ _u : Fin n, (2 : ℝ) := Finset.sum_le_sum fun u _ => hper_u u
    _ = 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-! ### 2. Claim `clm:cutvalbnd`, Theorem `thm:edgecut:bnd`, and `2/3` Markov Bound -/

/-- Phase-`h` lower bound on expected free captures averaged over `sT h`: whenever `GoodPhase h`
holds, `𝔼_{sT h}[∑_v #(C_{h,v} ∩ F_h)] ≥ (c_v / 8) * c_t * c_f * δ * k_h * n`, and
`∑_v cutEdgeCount G C_{h,v} ≤ (ε / 48) * d * 𝔼_{sT h}[∑_v #(C_{h,v} ∩ F_h)]`. -/
private theorem phase_T_expect_bounds {n d N r : ℕ} (hn1 : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n ↪ Fin N) {ε : ℝ} (hε0 : 0 < ε) (h : Fin (ubHBar r ε))
    (sH : UbSeedH r N ε) (restT : {i : Fin (ubHBar r ε) // i ≠ h} →
      (Fin (ubBwise r ε * ubFieldT r N ε) → Bool)) (sS2 : UbSeedS2 r N ε) :
    let sT_of : (Fin (ubBwise r ε * ubFieldT r N ε) → Bool) → UbSeedT r N ε :=
      fun cur i => if hi : i = h then cur else restT ⟨i, hi⟩
    let Ffixed := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
      (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of (fun _ => false)))
      (ubDecodeS2 r N ε hn1 sS2) h.1
    let kfixed := findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed (ubDecodeS2 r N ε hn1 sS2 h)
    GoodPhase hn1 G d L ε h (sH, sT_of (fun _ => false), sS2) →
      ((1 ≤ kfixed →
        (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε * (kfixed : ℝ) * (n : ℝ) ≤
          𝔼 cur, ∑ v : Fin n,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
                (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ)) ∧
      (𝔼 cur, ∑ v : Fin n,
        (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
            (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
            (ubDecodeS2 r N ε hn1 sS2) h v) : ℝ)) ≤
        (ε / 48) * (d : ℝ) *
          (𝔼 cur, ∑ v : Fin n,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
                (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ))) := by
  classical
  intro sT_of Ffixed kfixed hGood
  have hρ0 := ubRho_pos r ε
  have hφ0 := ubPhi_pos r ε
  have hδ0 := ubDelta_pos r ε
  have hcv0 := ubCv_pos r hε0
  have hct0 := ubCt_pos r hε0
  have hcf0 := ubCf_pos r hε0
  have hℓ_pos : (0 : ℝ) < (ubSteps r ε : ℝ) := by exact_mod_cast ubSteps_pos r ε
  have hFh_const : ∀ cur,
      globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur)) (ubDecodeS2 r N ε hn1 sS2) h.1 =
      Ffixed := fun cur => globpartFree_congr_prefix G d _ _ L _ _ _ _ _ _ _ h.1
        fun h' hlt => ⟨rfl,
          by funext x; simp [ubDecodeT_apply, sT_of, Fin.ne_of_val_ne (Nat.ne_of_lt hlt)]; rfl,
          rfl⟩
  have hkh_const : ∀ cur,
      globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur)) (ubDecodeS2 r N ε hn1 sS2) h =
      kfixed := fun cur => by rw [globpartK_eq, hFh_const cur]
  have hVh_ub := hGood.card_Vh_le
  have hVh_viab : 1 ≤ kfixed →
      (ubCv r ε / 8) * ubDelta r ε * (n : ℝ) ≤
        (viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubSteps r ε)
          Ffixed (univ.filter fun v => ubDecodeH r N ε sH h (L v) = true) kfixed : ℝ) := by
    intro hk1
    have hv := hGood.viableCount_ge (by rw [hkh_const (fun _ => false)]; exact hk1)
    rwa [hkh_const (fun _ => false)] at hv
  let Vh : Finset (Fin n) := univ.filter fun v => ubDecodeH r N ε sH h (L v) = true
  have hT_unif : ∀ (v : Fin n) (f : Fin (ubSteps r ε) → ℝ),
      (𝔼 cur : Fin (ubBwise r ε * ubFieldT r N ε) → Bool,
        f (ubDecodeT r N ε (sT_of cur) h (L v))) =
      (∑ t : Fin (ubSteps r ε), f t) / (ubSteps r ε : ℝ) := by
    intro v f
    have hind := isKWiseIndependentHash_kwiseUnif (ubBwise r ε) (ubFieldT r N ε) N
      (ubStepsExp r ε) (ubFieldT_pos r N ε) (ubFieldT_ge_N r N ε) (ubFieldT_ge_stepsExp r N ε)
    have h1b : 1 ≤ ubBwise r ε := by
      have := ubBHalf_ge_four r ε; rw [ubBwise_eq_two_mul]; omega
    have hEq : ∀ cur, ubDecodeT r N ε (sT_of cur) h (L v) =
        kwiseUnif (ubBwise r ε) (ubFieldT r N ε) N (ubStepsExp r ε)
          (ubFieldT_pos r N ε) (ubFieldT_ge_N r N ε) (ubFieldT_ge_stepsExp r N ε) cur (L v) := by
      intro cur; simp [ubDecodeT_apply, sT_of]; rfl
    simp_rw [hEq]
    have h1 : #{L v} ≤ ubBwise r ε := by rw [Finset.card_singleton]; exact h1b
    have hexp := hind.expect_prod h1 (fun _ t => f t)
    simp only [Finset.prod_singleton] at hexp
    rw [hexp]
    change (𝔼 y : Fin (ubSteps r ε), f y) = _
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hcap_ge : 1 ≤ kfixed →
      (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε * (kfixed : ℝ) * (n : ℝ) ≤
        𝔼 cur, ∑ v : Fin n,
          (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
              (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ) := by
    intro hk1
    rw [ubExpect_sum]
    let Vgood := Vh.filter fun v =>
      IsViable G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubSteps r ε) Ffixed kfixed v
    have hper_v : ∀ v ∈ Vgood,
        ubCt r ε * (ubCf r ε * (kfixed : ℝ)) ≤
          𝔼 cur, (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
              (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ) := by
      intro v hv
      have hvH : ubDecodeH r N ε sH h (L v) = true := (mem_filter.mp (mem_filter.mp hv).1).2
      have hviab := (mem_filter.mp hv).2
      have hrew : ∀ cur,
          (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
              (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
              (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ) =
          (#(cluster G d (ubRho r ε) (ubPhi r ε) L v
              ((ubDecodeT r N ε (sT_of cur) h (L v)).1 + 1) kfixed ∩ Ffixed) : ℝ) := by
        intro cur; simp only [globpartCluster_eq, hvH, ↓reduceIte, hkh_const cur]
      simp_rw [hrew]
      rw [hT_unif v (fun t =>
        (#(cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1) kfixed ∩ Ffixed) : ℝ))]
      rw [le_div_iff₀ hℓ_pos]
      let Tgood := (univ : Finset (Fin (ubSteps r ε))).filter fun t =>
        ubCf r ε * (kfixed : ℝ) ≤
          (#(cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1) kfixed ∩ Ffixed) : ℝ)
      calc
        ubCt r ε * (ubCf r ε * (kfixed : ℝ)) * (ubSteps r ε : ℝ)
            = (ubCt r ε * (ubSteps r ε : ℝ)) * (ubCf r ε * (kfixed : ℝ)) := by ring
        _ ≤ (#Tgood : ℝ) * (ubCf r ε * (kfixed : ℝ)) :=
              mul_le_mul_of_nonneg_right hviab (by positivity)
        _ = ∑ _t ∈ Tgood, (ubCf r ε * (kfixed : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Tgood,
              (#(cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1) kfixed ∩ Ffixed) : ℝ) :=
              Finset.sum_le_sum fun t ht => (mem_filter.mp ht).2
        _ ≤ ∑ t : Fin (ubSteps r ε),
              (#(cluster G d (ubRho r ε) (ubPhi r ε) L v (t.1 + 1) kfixed ∩ Ffixed) : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hVgood_ge : (ubCv r ε / 8) * ubDelta r ε * (n : ℝ) ≤ (#Vgood : ℝ) := by
      have h1 := hVh_viab hk1
      have hvc : viableCountIn G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
          (ubSteps r ε) Ffixed Vh kfixed = #Vgood :=
        viableCountIn_eq G d _ _ L _ _ _ Ffixed Vh Vgood kfixed (fun v => by simp [Vgood])
      rwa [hvc] at h1
    calc
      (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε * (kfixed : ℝ) * (n : ℝ)
          = ((ubCv r ε / 8) * ubDelta r ε * (n : ℝ)) *
              (ubCt r ε * (ubCf r ε * (kfixed : ℝ))) := by ring
      _ ≤ (#Vgood : ℝ) * (ubCt r ε * (ubCf r ε * (kfixed : ℝ))) :=
            mul_le_mul_of_nonneg_right hVgood_ge (by positivity)
      _ = ∑ _v ∈ Vgood, (ubCt r ε * (ubCf r ε * (kfixed : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Vgood, 𝔼 cur,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
                (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ) :=
            Finset.sum_le_sum hper_v
      _ ≤ ∑ v : Fin n, 𝔼 cur,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
                (ubDecodeS2 r N ε hn1 sS2) h v ∩ Ffixed) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun v =>
              ubExpect_nonneg fun _ => Nat.cast_nonneg _
  refine ⟨hcap_ge, ?_⟩
  by_cases hk1 : 1 ≤ kfixed
  · have hcut_pt : ∀ cur,
        (∑ v : Fin n,
          (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
              (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
              (ubDecodeS2 r N ε hn1 sS2) h v) : ℝ)) ≤
        4 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ) * ubDelta r ε * (n : ℝ) := by
      intro cur
      have hsum_Vh : (∑ v : Fin n,
            (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
                (ubDecodeS2 r N ε hn1 sS2) h v) : ℝ)) =
          ∑ v ∈ Vh, (cutEdgeCount G (cluster G d (ubRho r ε) (ubPhi r ε) L v
            ((ubDecodeT r N ε (sT_of cur) h (L v)).1 + 1) kfixed) : ℝ) := by
        rw [← Finset.sum_subset (subset_univ Vh)]
        · apply Finset.sum_congr rfl; intro v hv
          have hvH := (mem_filter.mp hv).2
          simp only [globpartCluster_eq, hvH, ↓reduceIte, hkh_const cur]
        · intro v _ hvNot
          have hvF : ubDecodeH r N ε sH h (L v) = false :=
            Bool.eq_false_iff.mpr fun hb => hvNot (mem_filter.mpr ⟨mem_univ v, hb⟩)
          simp [globpartCluster_eq, hvF, cutEdgeCount_empty]
      rw [hsum_Vh]
      have hper : ∀ v ∈ Vh,
          (cutEdgeCount G (cluster G d (ubRho r ε) (ubPhi r ε) L v
            ((ubDecodeT r N ε (sT_of cur) h (L v)).1 + 1) kfixed) : ℝ) ≤
          2 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ) := by
        intro v _
        have hsp := cluster_spec G hd (le_of_lt hρ0) (le_of_lt hφ0) L v
          ((ubDecodeT r N ε (sT_of cur) h (L v)).1 + 1) kfixed
        have hcardR : (#(cluster G d (ubRho r ε) (ubPhi r ε) L v
            ((ubDecodeT r N ε (sT_of cur) h (L v)).1 + 1) kfixed) : ℝ) ≤ 2 * (kfixed : ℝ) := by
          exact_mod_cast hsp.2.1
        calc
          (cutEdgeCount G _ : ℝ) ≤ ubPhi r ε * (d : ℝ) * (#_ : ℝ) := hsp.1
          _ ≤ ubPhi r ε * (d : ℝ) * (2 * (kfixed : ℝ)) :=
                mul_le_mul_of_nonneg_left hcardR (by positivity)
          _ = 2 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ) := by ring
      calc
        ∑ v ∈ Vh, (cutEdgeCount G _ : ℝ)
            ≤ ∑ _v ∈ Vh, (2 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ)) := Finset.sum_le_sum hper
        _ = (#Vh : ℝ) * (2 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * ubDelta r ε * (n : ℝ)) * (2 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ)) :=
              mul_le_mul_of_nonneg_right hVh_ub (by positivity)
        _ = 4 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ) * ubDelta r ε * (n : ℝ) := by ring
    have hexp_cut : (𝔼 cur, ∑ v : Fin n,
          (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
              (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
              (ubDecodeS2 r N ε hn1 sS2) h v) : ℝ)) ≤
        4 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ) * ubDelta r ε * (n : ℝ) :=
      (ubExpect_mono hcut_pt).trans_eq (Fintype.expect_const _)
    have hratio := ub_phi_ratio_le r hε0
    have hden_pos : 0 < (ubCv r ε / 8) * ubCt r ε * ubCf r ε := by positivity
    have hphi_le : 4 * ubPhi r ε ≤ (ε / 48) * ((ubCv r ε / 8) * ubCt r ε * ubCf r ε) :=
      (div_le_iff₀ hden_pos).mp hratio
    have hcap := hcap_ge hk1
    calc
      (𝔼 cur, ∑ v : Fin n, (cutEdgeCount G _ : ℝ))
          ≤ 4 * ubPhi r ε * (d : ℝ) * (kfixed : ℝ) * ubDelta r ε * (n : ℝ) := hexp_cut
      _ ≤ ((ε / 48) * ((ubCv r ε / 8) * ubCt r ε * ubCf r ε)) *
            ((d : ℝ) * (kfixed : ℝ) * ubDelta r ε * (n : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right hphi_le
              (by positivity : (0 : ℝ) ≤ (d : ℝ) * (kfixed : ℝ) * ubDelta r ε * (n : ℝ))
            linarith only [h1]
      _ = (ε / 48) * (d : ℝ) *
            ((ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε * (kfixed : ℝ) * (n : ℝ)) := by
            ring
      _ ≤ (ε / 48) * (d : ℝ) * (𝔼 cur, ∑ v : Fin n, (#(_ ∩ Ffixed) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcap (by positivity)
  · have hk0 : kfixed = 0 := by omega
    have hzero : ∀ cur,
        (∑ v : Fin n,
          (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
              (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur))
              (ubDecodeS2 r N ε hn1 sS2) h v) : ℝ)) = 0 := by
      intro cur
      apply Finset.sum_eq_zero; intro v _
      rw [globpartCluster_eq, hkh_const cur, hk0]
      split_ifs
      · rw [cluster_zero, cutEdgeCount_empty, Nat.cast_zero]
      · simp [cutEdgeCount_empty]
    simp_rw [hzero]
    rw [Fintype.expect_const]
    exact mul_nonneg (by positivity)
      (ubExpect_nonneg fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- **Claim `clm:cutvalbnd` (`main.tex:1186-1188`)**: expected crossing edge count of `globpartPart`
is bounded in terms of the total expected free-vertex captures plus the free-set remainder:
`𝔼[crossingEdgeCount G (globpartPart ...)] ≤`
`(ε / 48) * d * (∑ h, 𝔼[∑ v, #(C_{h,v} ∩ F_h)]) + (ε / 12) * d * n`. -/
theorem claim_cut_val_bound {n d N r : ℕ} (hd : 1 ≤ d) (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (L : Fin n ↪ Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : ubMinN r ε ≤ n) :
    have hn1 : 1 ≤ n := (by have := ubMinN_ge_two r ε; omega)
    (𝔼 seed : UbSeed r N ε,
      (crossingEdgeCount G (globpartPart G d (ubRho r ε) (ubPhi r ε) L
        (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
        (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
        (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ)) ≤
      (ε / 48) * (d : ℝ) *
        (∑ h : Fin (ubHBar r ε),
          𝔼 seed : UbSeed r N ε,
            ∑ v : Fin n,
              (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                  (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                  (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
                globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                  (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                  (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ)) +
      (ε / 12) * (d : ℝ) * (n : ℝ) := by
  classical
  intro hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcv0 := ubCv_pos r hε0
  have hct0 := ubCt_pos r hε0
  have hcf0 := ubCf_pos r hε0
  have hδ0 := ubDelta_pos r ε
  have hHpos : (0 : ℝ) < (ubHBar r ε : ℝ) := by exact_mod_cast ubHBar_pos r ε
  let AllGood : UbSeed r N ε → Prop := fun seed =>
    ∀ h : Fin (ubHBar r ε), GoodPhase hn1 G d L ε h seed
  let Fend : UbSeed r N ε → Finset (Fin n) := fun seed =>
    globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
      (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1) (ubDecodeS2 r N ε hn1 seed.2.2)
      (ubHBar r ε)
  have hcross_triv : ∀ P : Fin n → Finset (Fin n),
      (crossingEdgeCount G P : ℝ) ≤ (n : ℝ) * (d : ℝ) / 2 := by
    intro P
    have hnat : 2 * crossingEdgeCount G P ≤ n * d := by
      rw [two_mul_crossingEdgeCount G P]
      have hsub : ((univ : Finset (Fin n × Fin n)).filter
            fun p => G.Adj p.1 p.2 ∧ P p.1 ≠ P p.2) ⊆
          univ.biUnion fun u : Fin n => (G.neighborFinset u).image fun w => (u, w) := by
        rintro ⟨u, w⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp
        exact mem_biUnion.mpr ⟨u, mem_univ u,
          mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hp.1, rfl⟩⟩
      calc
        #((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ P p.1 ≠ P p.2)
            ≤ #(univ.biUnion fun u : Fin n => (G.neighborFinset u).image fun w => (u, w)) :=
              Finset.card_le_card hsub
        _ ≤ ∑ u : Fin n, #((G.neighborFinset u).image fun w => (u, w)) := Finset.card_biUnion_le
        _ ≤ ∑ u : Fin n, #(G.neighborFinset u) :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ u : Fin n, G.degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ ∑ _u : Fin n, d := Finset.sum_le_sum fun u _ => hdeg u
        _ = n * d := by simp
    have hreal : 2 * (crossingEdgeCount G P : ℝ) ≤ (n : ℝ) * (d : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]
  have hbadAll : (𝔼 seed : UbSeed r N ε, if AllGood seed then (0 : ℝ) else 1) ≤ ε / 24 := by
    have h1 := theorem_findr_v2 hd hnN G hdeg hfree L hε0 hε1 hn
    have heq : (𝔼 seed : UbSeed r N ε, if AllGood seed then (0 : ℝ) else 1) =
        𝔼 seed : UbSeed r N ε,
          propInd (¬ ∀ h : Fin (ubHBar r ε), GoodPhase hn1 G d L ε h seed) := by
      congr 1; funext seed
      by_cases hall : AllGood seed
      · simp only [hall, ↓reduceIte]
        exact (propInd_of_false (not_not.mpr hall)).symm
      · simp only [hall, ↓reduceIte]
        exact (propInd_of_true hall).symm
    rw [heq]; exact h1
  have hcutoff : (𝔼 seed : UbSeed r N ε,
      if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) ≤
      ε / 24 := by
    let α : ℝ := (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε
    have hα_pos : 0 < α := by positivity
    have hper_h : ∀ h : Fin (ubHBar r ε),
        (𝔼 seed : UbSeed r N ε,
          if GoodPhase hn1 G d L ε h seed ∧ ubBeta ε * (n : ℝ) ≤
            (#(globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) then (1 : ℝ) else 0) * (α * (n : ℝ)) ≤
        𝔼 seed : UbSeed r N ε,
          ∑ v : Fin n,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
              globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) := by
      intro h
      rw [mul_comm, ← ubExpect_const_mul]
      have hswap : ∀ f : UbSeed r N ε → ℝ,
          (𝔼 seed : UbSeed r N ε, f seed) =
          𝔼 sH : UbSeedH r N ε, 𝔼 sS2 : UbSeedS2 r N ε, 𝔼 sT : UbSeedT r N ε,
            f (sH, sT, sS2) := by
        intro f; rw [ubExpectProdEq]; congr 1; funext sH; rw [ubExpectProdEq, ubExpect_comm]
      rw [hswap, hswap]
      apply ubExpect_mono; intro sH
      apply ubExpect_mono; intro sS2
      rw [ubExpectPiSplit h, ubExpectPiSplit h]
      apply ubExpect_mono; intro restT
      let sT_of : (Fin (ubBwise r ε * ubFieldT r N ε) → Bool) → UbSeedT r N ε :=
        fun cur i => if hi : i = h then cur else restT ⟨i, hi⟩
      let Ffixed := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
        (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of (fun _ => false)))
        (ubDecodeS2 r N ε hn1 sS2) h.1
      have hFh_const : ∀ cur,
          globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur)) (ubDecodeS2 r N ε hn1 sS2) h.1 =
          Ffixed := fun cur => globpartFree_congr_prefix G d _ _ L _ _ _ _ _ _ _ h.1
            fun h' hlt => ⟨rfl,
              by funext x; simp [ubDecodeT_apply, sT_of, Fin.ne_of_val_ne (Nat.ne_of_lt hlt)]; rfl,
              rfl⟩
      have hG_const : ∀ cur,
          GoodPhase hn1 G d L ε h (sH, sT_of cur, sS2) ↔
          GoodPhase hn1 G d L ε h (sH, sT_of (fun _ => false), sS2) := by
        intro cur
        exact goodPhase_iff_of_free_eq G d L ε h sH (sT_of cur) (sT_of (fun _ => false)) sS2
          (by rw [hFh_const cur, hFh_const (fun _ => false)])
      dsimp only [sT_of] at hFh_const hG_const ⊢
      simp_rw [hFh_const, hG_const]
      by_cases hcond : GoodPhase hn1 G d L ε h
          (sH, (fun i => if hi : i = h then (fun _ => false) else restT ⟨i, hi⟩), sS2) ∧
          ubBeta ε * (n : ℝ) ≤ (#Ffixed : ℝ)
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, mul_one, Fintype.expect_const]
        have hk1_glob : 1 ≤ globpartK G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of (fun _ => false)))
            (ubDecodeS2 r N ε hn1 sS2) h := hcond.1.2.1 hcond.2
        have hk1 : 1 ≤ findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
            (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed (ubDecodeS2 r N ε hn1 sS2 h) := by
          rwa [globpartK_eq] at hk1_glob
        have hcap := (phase_T_expect_bounds hn1 hd G L hε0 h sH restT sS2 hcond.1).1 hk1
        have hk1R : (1 : ℝ) ≤ (findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
            (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed
            (ubDecodeS2 r N ε hn1 sS2 h) : ℝ) := by exact_mod_cast hk1
        have h1 : α * (n : ℝ) ≤
            (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε *
              (findrPhase G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubSamples r ε) Ffixed
                (ubDecodeS2 r N ε hn1 sS2 h) : ℝ) * (n : ℝ) := by
          dsimp only [α]
          have hmul := mul_le_mul_of_nonneg_left hk1R
            (by positivity : (0 : ℝ) ≤ (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε)
          have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hn_pos)
          linarith only [hmul2]
        exact h1.trans hcap
      · simp only [hcond, ↓reduceIte, mul_zero, Fintype.expect_const]
        exact ubExpect_nonneg fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hmono_h : ∀ h : Fin (ubHBar r ε),
        (𝔼 seed : UbSeed r N ε,
          if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) ≤
        𝔼 seed : UbSeed r N ε,
          if GoodPhase hn1 G d L ε h seed ∧ ubBeta ε * (n : ℝ) ≤
            (#(globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) then (1 : ℝ) else 0 := by
      intro h
      apply ubExpect_mono; intro seed
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        refine ⟨h1.1 h, h1.2.trans ?_⟩
        exact_mod_cast Finset.card_le_card (globpartFree_anti G d _ _ L _ _ _ _ _ _ _ _ _ _
          (le_of_lt h.2))
      · norm_num
      · exact le_rfl
    have hsum_cut : (ubHBar r ε : ℝ) *
        (𝔼 seed : UbSeed r N ε,
          if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) *
        (α * (n : ℝ)) ≤ 2 * (n : ℝ) := by
      calc
        (ubHBar r ε : ℝ) *
            (𝔼 seed : UbSeed r N ε,
              if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) *
            (α * (n : ℝ))
            = ∑ _h : Fin (ubHBar r ε),
                (𝔼 seed : UbSeed r N ε,
                  if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) *
                (α * (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ h : Fin (ubHBar r ε),
              (𝔼 seed : UbSeed r N ε,
                if GoodPhase hn1 G d L ε h seed ∧ ubBeta ε * (n : ℝ) ≤
                  (#(globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                      (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                      (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) then (1 : ℝ) else 0) *
              (α * (n : ℝ)) :=
              Finset.sum_le_sum fun h _ =>
                mul_le_mul_of_nonneg_right (hmono_h h) (by positivity)
        _ ≤ ∑ h : Fin (ubHBar r ε),
              𝔼 seed : UbSeed r N ε,
                ∑ v : Fin n,
                  (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                      (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                      (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                      (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
                    globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                      (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                      (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) :=
              Finset.sum_le_sum fun h _ => hper_h h
        _ ≤ 2 * (n : ℝ) := claim_new_charging hn1 hd G hdeg L
    have hdiv_n : (ubHBar r ε : ℝ) * α *
        (𝔼 seed : UbSeed r N ε,
          if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) ≤ 2 := by
      have h1 : (ubHBar r ε : ℝ) * α *
          (𝔼 seed : UbSeed r N ε,
            if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) *
          (n : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hsum_cut]
      exact le_of_mul_le_mul_right h1 hn_pos
    have hcut_par := ub_hbar_cutoff_le r hε0
    calc
      (𝔼 seed : UbSeed r N ε,
          if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0)
          ≤ 2 / ((ubHBar r ε : ℝ) * α) := (le_div_iff₀ (mul_pos hHpos hα_pos)).mpr
              (by linarith only [hdiv_n])
      _ = 2 / ((ubHBar r ε : ℝ) * (ubCv r ε / 8) * ubCt r ε * ubCf r ε * ubDelta r ε) := by
            dsimp only [α]; ring
      _ ≤ ε / 24 := hcut_par
  have hgood_cut : ∀ h : Fin (ubHBar r ε),
      (𝔼 seed : UbSeed r N ε,
        if GoodPhase hn1 G d L ε h seed then
          ∑ v : Fin n,
            (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ)
        else 0) ≤
      (ε / 48) * (d : ℝ) *
        (𝔼 seed : UbSeed r N ε,
          ∑ v : Fin n,
            (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
              globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ)) := by
    intro h
    rw [← ubExpect_const_mul]
    have hswap : ∀ f : UbSeed r N ε → ℝ,
        (𝔼 seed : UbSeed r N ε, f seed) =
        𝔼 sH : UbSeedH r N ε, 𝔼 sS2 : UbSeedS2 r N ε, 𝔼 sT : UbSeedT r N ε,
          f (sH, sT, sS2) := by
      intro f; rw [ubExpectProdEq]; congr 1; funext sH; rw [ubExpectProdEq, ubExpect_comm]
    rw [hswap, hswap]
    apply ubExpect_mono; intro sH
    apply ubExpect_mono; intro sS2
    rw [ubExpectPiSplit h, ubExpectPiSplit h]
    apply ubExpect_mono; intro restT
    let sT_of : (Fin (ubBwise r ε * ubFieldT r N ε) → Bool) → UbSeedT r N ε :=
      fun cur i => if hi : i = h then cur else restT ⟨i, hi⟩
    let Ffixed := globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
      (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
      (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of (fun _ => false)))
      (ubDecodeS2 r N ε hn1 sS2) h.1
    have hFh_const : ∀ cur,
        globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
          (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε sH) (ubDecodeT r N ε (sT_of cur)) (ubDecodeS2 r N ε hn1 sS2) h.1 =
        Ffixed := fun cur => globpartFree_congr_prefix G d _ _ L _ _ _ _ _ _ _ h.1
          fun h' hlt => ⟨rfl,
            by funext x; simp [ubDecodeT_apply, sT_of, Fin.ne_of_val_ne (Nat.ne_of_lt hlt)]; rfl,
            rfl⟩
    have hG_const : ∀ cur,
        GoodPhase hn1 G d L ε h (sH, sT_of cur, sS2) ↔
        GoodPhase hn1 G d L ε h (sH, sT_of (fun _ => false), sS2) := by
      intro cur
      exact goodPhase_iff_of_free_eq G d L ε h sH (sT_of cur) (sT_of (fun _ => false)) sS2
        (by rw [hFh_const cur, hFh_const (fun _ => false)])
    dsimp only [sT_of] at hFh_const hG_const ⊢
    simp_rw [hFh_const, hG_const]
    rw [ubExpect_const_mul]
    by_cases hg : GoodPhase hn1 G d L ε h
        (sH, (fun i => if hi : i = h then (fun _ => false) else restT ⟨i, hi⟩), sS2)
    · simp only [hg, ↓reduceIte]
      exact (phase_T_expect_bounds hn1 hd G L hε0 h sH restT sS2 hg).2
    · simp only [hg, ↓reduceIte, Fintype.expect_const]
      exact mul_nonneg (by positivity)
        (ubExpect_nonneg fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hpoint : ∀ seed : UbSeed r N ε,
      (crossingEdgeCount G (globpartPart G d (ubRho r ε) (ubPhi r ε) L
        (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
        (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
        (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ) ≤
      (∑ h : Fin (ubHBar r ε),
        if GoodPhase hn1 G d L ε h seed then
          ∑ v : Fin n,
            (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ)
        else 0) +
      (ubBeta ε * (n : ℝ)) * (d : ℝ) / 2 +
      ((n : ℝ) * (d : ℝ) / 2) *
        (if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) +
      ((n : ℝ) * (d : ℝ) / 2) * (if AllGood seed then (0 : ℝ) else 1) := by
    intro seed
    have hsum_nn : 0 ≤ ∑ h : Fin (ubHBar r ε),
        if GoodPhase hn1 G d L ε h seed then
          ∑ v : Fin n,
            (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ)
        else 0 := Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          · exact le_rfl
    by_cases hall : AllGood seed
    · have hcut_det := crossingEdgeCount_globpartPart_le G hdeg (ubRho r ε) (ubPhi r ε) L
        (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
        (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
        (ubDecodeS2 r N ε hn1 seed.2.2)
      have hsum_eq :
          (∑ h : Fin (ubHBar r ε),
            if GoodPhase hn1 G d L ε h seed then
              ∑ v : Fin n,
                (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε)
                    (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
                    (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                    (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ)
            else 0) =
          ∑ h : Fin (ubHBar r ε), ∑ v : Fin n,
            (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ) :=
        Finset.sum_congr rfl fun h _ => by simp [hall h]
      rw [hsum_eq]
      by_cases hbig : ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ)
      · simp only [hall, hbig, and_self, ↓reduceIte, mul_one, mul_zero, add_zero]
        have htriv := hcross_triv (globpartPart G d (ubRho r ε) (ubPhi r ε) L
          (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
          (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
          (ubDecodeS2 r N ε hn1 seed.2.2))
        have hβnn : 0 ≤ (ubBeta ε * (n : ℝ)) * (d : ℝ) / 2 := by
          have := ubBeta_pos hε0; positivity
        have hSnn : 0 ≤ ∑ h : Fin (ubHBar r ε), ∑ v : Fin n,
            (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith only [htriv, hβnn, hSnn]
      · simp only [hall, hbig, and_false, ↓reduceIte, mul_zero, add_zero]
        have hsmall : (#(Fend seed) : ℝ) ≤ ubBeta ε * (n : ℝ) := le_of_not_ge hbig
        have hmul : (#(Fend seed) : ℝ) * (d : ℝ) / 2 ≤ (ubBeta ε * (n : ℝ)) * (d : ℝ) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg d))
            (by norm_num)
        linarith only [hcut_det, hmul]
    · simp only [hall, false_and, ↓reduceIte, mul_zero, add_zero, mul_one]
      have htriv := hcross_triv (globpartPart G d (ubRho r ε) (ubPhi r ε) L
        (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
        (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
        (ubDecodeS2 r N ε hn1 seed.2.2))
      have hβnn : 0 ≤ (ubBeta ε * (n : ℝ)) * (d : ℝ) / 2 := by
        have := ubBeta_pos hε0; positivity
      linarith only [htriv, hβnn, hsum_nn]
  have hexp_all := ubExpect_mono hpoint
  simp only [ubExpect_add, ubExpect_sum, Fintype.expect_const,
    ubExpect_const_mul] at hexp_all
  have hterm1 : (∑ h : Fin (ubHBar r ε),
        𝔼 seed : UbSeed r N ε,
          if GoodPhase hn1 G d L ε h seed then
            ∑ v : Fin n,
              (cutEdgeCount G (globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε)
                  (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                  (ubDecodeS2 r N ε hn1 seed.2.2) h v) : ℝ)
          else 0) ≤
      (ε / 48) * (d : ℝ) *
        ∑ h : Fin (ubHBar r ε),
          𝔼 seed : UbSeed r N ε,
            ∑ v : Fin n,
              (#(globpartCluster G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                  (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                  (ubDecodeS2 r N ε hn1 seed.2.2) h v ∩
                globpartFree G d (ubRho r ε) (ubPhi r ε) L (ubCt r ε) (ubCf r ε) (ubCv r ε)
                  (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
                  (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                  (ubDecodeS2 r N ε hn1 seed.2.2) h.1) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => hgood_cut h
  have hterm2 : (ubBeta ε * (n : ℝ)) * (d : ℝ) / 2 = (ε / 24) * (d : ℝ) * (n : ℝ) := by
    rw [ubBeta_eq_div]; ring
  have hterm3 : ((n : ℝ) * (d : ℝ) / 2) *
      (𝔼 seed : UbSeed r N ε,
        if AllGood seed ∧ ubBeta ε * (n : ℝ) ≤ (#(Fend seed) : ℝ) then (1 : ℝ) else 0) ≤
      (ε / 48) * (d : ℝ) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcutoff
      (by positivity : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) / 2)
    linarith only [h1]
  have hterm4 : ((n : ℝ) * (d : ℝ) / 2) *
      (𝔼 seed : UbSeed r N ε, if AllGood seed then (0 : ℝ) else 1) ≤
      (ε / 48) * (d : ℝ) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hbadAll
      (by positivity : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) / 2)
    linarith only [h1]
  linarith only [hexp_all, hterm1, hterm2, hterm3, hterm4]

/-- **Theorem `thm:edgecut:bnd` (`main.tex:1028-1031`, strengthened to
`≤ (ε / 3) * d * n ≤ ε * d * n`)**: the expected number of edges cut by `globpart` on any
`K_r`-minor-free `d`-bounded-degree graph (`ubMinN r ε ≤ n ≤ N`, `d ≥ 1`, `0 < ε ≤ 1`) is at most
`(ε / 3) * d * n` (and in particular at most `ε * d * n`). -/
theorem theorem_edge_cut_bound {n d N r : ℕ} (hd : 1 ≤ d) (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (L : Fin n ↪ Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : ubMinN r ε ≤ n) :
    have hn1 : 1 ≤ n := (by have := ubMinN_ge_two r ε; omega)
    (𝔼 seed : UbSeed r N ε,
      (crossingEdgeCount G (globpartPart G d (ubRho r ε) (ubPhi r ε) L
        (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
        (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
        (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ)) ≤
      (ε / 3) * (d : ℝ) * (n : ℝ) := by
  intro hn1
  have h1 := claim_cut_val_bound hd hnN G hdeg hfree L hε0 hε1 hn
  have h2 := claim_new_charging hn1 hd G hdeg L (r := r) (ε := ε)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (ε / 48) * (d : ℝ))
  have h4 : (ε / 48) * (d : ℝ) * (2 * (n : ℝ)) + (ε / 12) * (d : ℝ) * (n : ℝ) =
      (ε / 8) * (d : ℝ) * (n : ℝ) := by ring
  have h5 : (0 : ℝ) ≤ ε * (d : ℝ) * (n : ℝ) := by positivity
  linarith only [h1, h3, h4, h5]

/-- **Markov cut bound (`≥ 2/3` success probability)**: for at least `2/3` of all structured seeds
`seed : UbSeed r N ε`, `globpartPart` cuts at most `ε * d * n` edges. -/
theorem globpart_cut_bound_two_thirds {n d N r : ℕ} (hd : 1 ≤ d) (hnN : n ≤ N)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (L : Fin n ↪ Fin N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : ubMinN r ε ≤ n) :
    have hn1 : 1 ≤ n := (by have := ubMinN_ge_two r ε; omega)
    let good : Finset (UbSeed r N ε) := univ.filter fun seed =>
      (crossingEdgeCount G (globpartPart G d (ubRho r ε) (ubPhi r ε) L
        (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
        (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
        (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ) ≤ ε * (d : ℝ) * (n : ℝ)
    (2 : ℝ) / 3 * (Fintype.card (UbSeed r N ε) : ℝ) ≤ (#good : ℝ) := by
  classical
  intro hn1 good
  have hE := theorem_edge_cut_bound hd hnN G hdeg hfree L hε0 hε1 hn
  let bad : Finset (UbSeed r N ε) := univ \ good
  have hbad_markov : (ε * (d : ℝ) * (n : ℝ)) *
      ((#bad : ℝ) / (Fintype.card (UbSeed r N ε) : ℝ)) ≤ (ε / 3) * (d : ℝ) * (n : ℝ) := by
    have hpt : ∀ seed : UbSeed r N ε,
        (if seed ∈ bad then ε * (d : ℝ) * (n : ℝ) else 0) ≤
        (crossingEdgeCount G (globpartPart G d (ubRho r ε) (ubPhi r ε) L
          (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
          (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
          (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ) := by
      intro seed
      by_cases hmem : seed ∈ bad
      · simp only [hmem, ↓reduceIte]
        have hnot : seed ∉ good := (Finset.mem_sdiff.mp hmem).2
        have hgt : ε * (d : ℝ) * (n : ℝ) <
            (crossingEdgeCount G (globpartPart G d (ubRho r ε) (ubPhi r ε) L
              (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε) (ubHBar r ε)
              (ubSamples r ε) (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
              (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ) := by
          by_contra hle; push Not at hle; exact hnot (mem_filter.mpr ⟨mem_univ seed, hle⟩)
        exact le_of_lt hgt
      · simp only [hmem, ↓reduceIte]; exact Nat.cast_nonneg _
    have h1 := (ubExpect_mono hpt).trans hE
    have h2 : (𝔼 seed : UbSeed r N ε, if seed ∈ bad then ε * (d : ℝ) * (n : ℝ) else 0) =
        (ε * (d : ℝ) * (n : ℝ)) * ((#bad : ℝ) / (Fintype.card (UbSeed r N ε) : ℝ)) := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    linarith only [h1, h2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hεdn_pos : 0 < ε * (d : ℝ) * (n : ℝ) := by positivity
  have hbad_frac : (#bad : ℝ) / (Fintype.card (UbSeed r N ε) : ℝ) ≤ 1 / 3 := by
    have h1 : (ε * (d : ℝ) * (n : ℝ)) * ((#bad : ℝ) / (Fintype.card (UbSeed r N ε) : ℝ)) ≤
        (ε * (d : ℝ) * (n : ℝ)) * (1 / 3) := by linarith only [hbad_markov]
    exact le_of_mul_le_mul_left h1 hεdn_pos
  have htot_pos : (0 : ℝ) < (Fintype.card (UbSeed r N ε) : ℝ) := by
    have : 0 < Fintype.card (UbSeed r N ε) := Fintype.card_pos
    exact_mod_cast this
  have hbad_card : (#bad : ℝ) ≤ (1 / 3 : ℝ) * (Fintype.card (UbSeed r N ε) : ℝ) := by
    have := (div_le_iff₀ htot_pos).mp hbad_frac
    linarith only [this]
  have hadd : (#good : ℝ) + (#bad : ℝ) = (Fintype.card (UbSeed r N ε) : ℝ) := by
    have hnat : #good + #bad = Fintype.card (UbSeed r N ε) := by
      rw [add_comm]
      simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (subset_univ good)
    exact_mod_cast hnat
  linarith only [hbad_card, hadd]

end

end Papers.arxiv_2605_23509
