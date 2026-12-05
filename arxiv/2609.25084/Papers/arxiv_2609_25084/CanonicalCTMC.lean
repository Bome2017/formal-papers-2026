module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2609_25084.StationaryMarkovChain

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Canonical Continuous-Time Finite-State Markov Chain on ℝ

Borel–Cantelli right-dyadic stabilization of the projective-limit Markov chain on `ℚ → S` to a
jointly measurable, strict-sense stationary, mean-square-continuous process `ctmcProcess` on `ℝ`,
with exact marginal expectations, two-time covariances, and asymptotic decorrelation under
irreducibility.

## Main declarations

* `Papers.«arxiv-2609.25084».rightDyadic`, `Papers.«arxiv-2609.25084».ctmcProcess`.
* `Papers.«arxiv-2609.25084».measurable_uncurry_ctmcProcess`,
  `Papers.«arxiv-2609.25084».measurable_ctmcProcess_eval`.
* `Papers.«arxiv-2609.25084».isStationaryProcess_ctmcProcess`,
  `Papers.«arxiv-2609.25084».integral_ctmcProcess`,
  `Papers.«arxiv-2609.25084».integral_mul_ctmcProcess`,
  `Papers.«arxiv-2609.25084».covariance_ctmcProcess`,
  `Papers.«arxiv-2609.25084».isMeanSquareContinuous_ctmcProcess`,
  `Papers.«arxiv-2609.25084».tendsto_covariance_ctmcProcess_of_isIrreducible`.

## Source correspondence

`main.tex` (`arXiv:2609.25084v1`):
* Section `\label{sec:cycle}` (`\label{lem:cycle}`), Section `\label{sec:positive}`
  (`\label{lem:positivecov}`), and Section `\label{sec:service}` (`\label{thm:servicecriterion}`):
  stationary finite-state CTMC realization, mean-square continuity, and mixing.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2609_25084

section DyadicAndProcess

/-- Right-dyadic approximation `(⌊2^n * t⌋ + 1) / 2^n : ℚ` of `t : ℝ` at scale `n`. -/
@[expose] public noncomputable def rightDyadic (n : ℕ) (t : ℝ) : ℚ :=
  ((⌊(2 : ℝ) ^ n * t⌋ + 1 : ℤ) : ℚ) / (2 : ℚ) ^ n

/-- Definitional expansion of `rightDyadic`. -/
public theorem rightDyadic_def (n : ℕ) (t : ℝ) :
    rightDyadic n t = ((⌊(2 : ℝ) ^ n * t⌋ + 1 : ℤ) : ℚ) / (2 : ℚ) ^ n := rfl

private lemma lt_rightDyadic_and_le (n : ℕ) (t : ℝ) :
    t < (rightDyadic n t : ℝ) ∧ (rightDyadic n t : ℝ) ≤ t + (1 / 2 : ℝ) ^ n := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hr : (rightDyadic n t : ℝ) = ((⌊(2 : ℝ) ^ n * t⌋ : ℝ) + 1) / (2 : ℝ) ^ n := by
    simp [rightDyadic]
  rw [hr]
  refine ⟨(lt_div_iff₀ h2pos).mpr (by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * t)]), ?_⟩
  rw [div_le_iff₀ h2pos, add_mul, one_div, inv_pow, inv_mul_cancel₀ h2pos.ne']
  linarith [Int.floor_le ((2 : ℝ) ^ n * t)]

private lemma floor_two_pow_succ (n : ℕ) (t : ℝ) :
    ⌊(2 : ℝ) ^ (n + 1) * t⌋ = 2 * ⌊(2 : ℝ) ^ n * t⌋ ∨
      ⌊(2 : ℝ) ^ (n + 1) * t⌋ = 2 * ⌊(2 : ℝ) ^ n * t⌋ + 1 := by
  set k := ⌊(2 : ℝ) ^ n * t⌋
  have hlo : 2 * k ≤ ⌊(2 : ℝ) ^ (n + 1) * t⌋ := Int.le_floor.mpr
    (by push_cast; rw [pow_succ']; linarith [Int.floor_le ((2 : ℝ) ^ n * t)])
  have hhi : ⌊(2 : ℝ) ^ (n + 1) * t⌋ < 2 * k + 2 := Int.floor_lt.mpr
    (by push_cast; rw [pow_succ']; linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * t)])
  omega

private def dyadicPt (m : ℕ) (j : ℤ) : ℚ := (j : ℚ) / (2 : ℚ) ^ m

private lemma dyadicPt_double (m : ℕ) (j : ℤ) : dyadicPt (m + 1) (2 * j) = dyadicPt m j := by
  simp only [dyadicPt, Int.cast_mul, Int.cast_ofNat, pow_succ']; field_simp

private def dyadicThreeGrid (m : ℕ) (k : ℤ) : List ℚ :=
  [dyadicPt m k, dyadicPt (m + 1) (2 * k + 1), dyadicPt m (k + 1)]

private lemma sortedLT_dyadicThreeGrid (m : ℕ) (k : ℤ) : (dyadicThreeGrid m k).SortedLT := by
  have h1 : dyadicPt m k < dyadicPt (m + 1) (2 * k + 1) := by
    rw [← dyadicPt_double m k]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have h2 : dyadicPt (m + 1) (2 * k + 1) < dyadicPt m (k + 1) := by
    rw [← dyadicPt_double m (k + 1)]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    norm_num; linarith
  simp [dyadicThreeGrid, List.sortedLT_iff_pairwise, h1, h2, h1.trans h2]

private lemma dyadicIco_card (M m : ℕ) :
    (Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m)).card = 2 * M * 2 ^ m := by
  rw [Int.card_Ico, show (M : ℤ) * 2 ^ m - -(M : ℤ) * 2 ^ m = ((2 * M * 2 ^ m : ℕ) : ℤ) from by
    push_cast; ring, Int.toNat_natCast]

private lemma rightDyadic_succ_of_floor_succ {n : ℕ} {t : ℝ}
    (h : ⌊(2 : ℝ) ^ (n + 1) * t⌋ = 2 * ⌊(2 : ℝ) ^ n * t⌋ + 1) :
    rightDyadic (n + 1) t = rightDyadic n t := by
  simp only [rightDyadic, h]
  rw [show ((2 * ⌊(2 : ℝ) ^ n * t⌋ + 1 + 1 : ℤ) : ℚ) =
    2 * ((⌊(2 : ℝ) ^ n * t⌋ + 1 : ℤ) : ℚ) by push_cast; ring, pow_succ']
  field_simp

variable {S : Type*}

private def GoodDyadicPath (ω : ℚ → S) : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ m ≥ N,
    ∀ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
      have _ := Classical.decEq S
      ctmcGridJumpCount (dyadicThreeGrid m k) ω ≤ 1

private lemma dyadic_const_of_eq_endpoints {ω : ℚ → S} {M N r : ℕ}
    (hω : ∀ m ≥ N, ∀ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
      have _ := Classical.decEq S
      ctmcGridJumpCount (dyadicThreeGrid m k) ω ≤ 1)
    (hr : N ≤ r) {k : ℤ} (hk : k ∈ Finset.Ico (-(M : ℤ) * 2 ^ r) ((M : ℤ) * 2 ^ r))
    (heq : ω (dyadicPt r k) = ω (dyadicPt r (k + 1))) :
    ∀ d : ℕ, ∀ j : ℤ, 2 ^ d * k ≤ j → j ≤ 2 ^ d * (k + 1) →
      ω (dyadicPt (r + d) j) = ω (dyadicPt r k) := by
  classical
  intro d
  induction d with
  | zero =>
    intro j hj1 hj2
    rcases (by omega : j = k ∨ j = k + 1) with rfl | rfl <;> [simp; exact heq.symm]
  | succ d ih =>
    intro j hj1 hj2
    have hk_mem := Finset.mem_Ico.mp hk
    rcases Int.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [← add_assoc, ← two_mul, dyadicPt_double (r + d) q]
      exact ih q (by rw [pow_succ', mul_assoc] at hj1; omega)
        (by rw [pow_succ', mul_assoc] at hj2; omega)
    · have hq1 : (2 : ℤ) ^ d * k ≤ q := by rw [pow_succ', mul_assoc] at hj1; omega
      have hq2 : q < (2 : ℤ) ^ d * (k + 1) := by rw [pow_succ', mul_assoc] at hj2; omega
      have hq_mem : q ∈ Finset.Ico (-(M : ℤ) * 2 ^ (r + d)) ((M : ℤ) * 2 ^ (r + d)) := by
        rw [Finset.mem_Ico, pow_add]
        exact ⟨by nlinarith [pow_pos (by positivity : (0 : ℤ) < 2) d],
          by nlinarith [pow_pos (by positivity : (0 : ℤ) < 2) d]⟩
      have hjump := hω (r + d) (by omega) q hq_mem
      by_contra hne
      simp only [dyadicThreeGrid, ctmcGridJumpCount_cons_cons, ctmcGridJumpCount_singleton,
        add_zero] at hjump
      have h1 : ω (dyadicPt (r + d) q) ≠ ω (dyadicPt (r + d + 1) (2 * q + 1)) := by
        rw [ih q hq1 hq2.le]; exact Ne.symm hne
      have h2 : ω (dyadicPt (r + d + 1) (2 * q + 1)) ≠ ω (dyadicPt (r + d) (q + 1)) := by
        rw [ih (q + 1) (by omega) hq2]; exact hne
      simp [h1, h2] at hjump

private lemma dyadic_rightDyadic_const {ω : ℚ → S} {M N r : ℕ}
    (hω : ∀ m ≥ N, ∀ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
      have _ := Classical.decEq S
      ctmcGridJumpCount (dyadicThreeGrid m k) ω ≤ 1)
    (hr : N ≤ r) {k : ℤ} (hk : k ∈ Finset.Ico (-(M : ℤ) * 2 ^ r) ((M : ℤ) * 2 ^ r))
    (heq : ω (dyadicPt r k) = ω (dyadicPt r (k + 1)))
    {s : ℝ} (hs1 : (dyadicPt r k : ℝ) ≤ s) (hs2 : s < (dyadicPt r (k + 1) : ℝ))
    {m : ℕ} (hm : r ≤ m) : ω (rightDyadic m s) = ω (dyadicPt r k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  simp only [dyadicPt] at hs1 hs2; push_cast at hs1 hs2
  have hlo : ((2 ^ d * k : ℤ) : ℝ) ≤ (2 : ℝ) ^ (r + d) * s := by
    calc ((2 ^ d * k : ℤ) : ℝ) = (2 : ℝ) ^ d * (k : ℝ) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ d * (s * (2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ h2r).mp hs1) h2d.le
      _ = (2 : ℝ) ^ (r + d) * s := by rw [pow_add]; ring
  have hhi : (2 : ℝ) ^ (r + d) * s < ((2 ^ d * (k + 1) : ℤ) : ℝ) := by
    calc (2 : ℝ) ^ (r + d) * s = (2 : ℝ) ^ d * (s * (2 : ℝ) ^ r) := by rw [pow_add]; ring
      _ < (2 : ℝ) ^ d * ((k : ℝ) + 1) :=
          mul_lt_mul_of_pos_left ((lt_div_iff₀ h2r).mp hs2) h2d
      _ = ((2 ^ d * (k + 1) : ℤ) : ℝ) := by push_cast; ring
  exact dyadic_const_of_eq_endpoints hω hr hk heq d (⌊(2 : ℝ) ^ (r + d) * s⌋ + 1)
    (by linarith [Int.le_floor.mpr hlo]) (by linarith [Int.floor_lt.mpr hhi])

private lemma floor_mem_dyadicIco {M : ℕ} {t : ℝ} (ht1 : -(M : ℝ) ≤ t)
    (ht2 : t < (M : ℝ)) (r : ℕ) :
    ⌊(2 : ℝ) ^ r * t⌋ ∈ Finset.Ico (-(M : ℤ) * 2 ^ r) ((M : ℤ) * 2 ^ r) := by
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  exact Finset.mem_Ico.mpr
    ⟨Int.le_floor.mpr (by push_cast; nlinarith), Int.floor_lt.mpr (by push_cast; nlinarith)⟩

private lemma exists_nat_abs_lt (t : ℝ) :
    ∃ M : ℕ, 0 < M ∧ -(M : ℝ) ≤ t ∧ t < (M : ℝ) := by
  let M : ℕ := Int.toNat ⌈|t|⌉ + 1
  have h3 : (Int.toNat ⌈|t|⌉ : ℝ) = (⌈|t|⌉ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg (abs_nonneg t))]
  have hM_ge : |t| < (M : ℝ) := by push_cast [M]; linarith [Int.le_ceil |t|]
  exact ⟨M, Nat.succ_pos _, by linarith [(abs_le.mp hM_ge.le).1], (abs_lt.mp hM_ge).2⟩

private lemma dyadic_stabilizes_of_not_eq {ω : ℚ → S} {M N : ℕ} {t : ℝ}
    (ht1 : -(M : ℝ) ≤ t) (ht2 : t < (M : ℝ))
    (hN : ∀ m ≥ N, ∀ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
      have _ := Classical.decEq S
      ctmcGridJumpCount (dyadicThreeGrid m k) ω ≤ 1)
    (hne : ∀ r ≥ N, ω (dyadicPt r ⌊(2 : ℝ) ^ r * t⌋) ≠ ω (dyadicPt r (⌊(2 : ℝ) ^ r * t⌋ + 1))) :
    ∀ r ≥ N, ω (rightDyadic r t) = ω (rightDyadic N t) := by
  classical
  intro r hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : ω (rightDyadic (N + d + 1) t) = ω (rightDyadic (N + d) t) := by
      rcases floor_two_pow_succ (N + d) t with hfl | hfl
      · have hjump := hN (N + d) (by omega) ⌊(2 : ℝ) ^ (N + d) * t⌋
          (floor_mem_dyadicIco ht1 ht2 (N + d))
        have hne' := hne (N + d + 1) (by omega)
        rw [hfl, dyadicPt_double (N + d) ⌊(2 : ℝ) ^ (N + d) * t⌋] at hne'
        simp only [dyadicThreeGrid, ctmcGridJumpCount_cons_cons, ctmcGridJumpCount_singleton,
          add_zero] at hjump
        have hright : rightDyadic (N + d + 1) t =
            dyadicPt (N + d + 1) (2 * ⌊(2 : ℝ) ^ (N + d) * t⌋ + 1) := by
          simp [rightDyadic, dyadicPt, hfl]
        by_contra hdiff
        have hd1 : ω (dyadicPt (N + d) ⌊(2 : ℝ) ^ (N + d) * t⌋) ≠
            ω (dyadicPt (N + d + 1) (2 * ⌊(2 : ℝ) ^ (N + d) * t⌋ + 1)) := by
          simpa [rightDyadic, dyadicPt, hfl] using hne'
        have hd2 : ω (dyadicPt (N + d + 1) (2 * ⌊(2 : ℝ) ^ (N + d) * t⌋ + 1)) ≠
            ω (dyadicPt (N + d) (⌊(2 : ℝ) ^ (N + d) * t⌋ + 1)) := by
          rw [← hright]
          simpa [rightDyadic, dyadicPt] using hdiff
        simp [hd1, hd2] at hjump
      · rw [rightDyadic_succ_of_floor_succ hfl]
    rw [← add_assoc, hstep, ih (by omega)]

private lemma goodDyadicPath_local_const {ω : ℚ → S} (hω : GoodDyadicPath ω) (t : ℝ) :
    ∃ u : S, ∃ δ > 0, ∀ s ∈ Set.Ico t (t + δ), ∀ᶠ m : ℕ in atTop, ω (rightDyadic m s) = u := by
  classical
  obtain ⟨M, _, ht1, ht2⟩ := exists_nat_abs_lt t
  obtain ⟨N, hN⟩ := hω M
  by_cases heq : ∃ r ≥ N, ω (dyadicPt r ⌊(2 : ℝ) ^ r * t⌋) = ω (dyadicPt r (⌊(2 : ℝ) ^ r * t⌋ + 1))
  · obtain ⟨r, hr, hreq⟩ := heq
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hlt := (lt_rightDyadic_and_le r t).1
    refine ⟨ω (dyadicPt r ⌊(2 : ℝ) ^ r * t⌋), (rightDyadic r t : ℝ) - t, sub_pos.mpr hlt,
      fun s hs ↦ eventually_atTop.mpr ⟨r, fun m hm ↦ ?_⟩⟩
    have hs1 : (dyadicPt r ⌊(2 : ℝ) ^ r * t⌋ : ℝ) ≤ s := by
      simp only [dyadicPt]; push_cast
      exact le_trans ((div_le_iff₀ h2r).mpr (by linarith [Int.floor_le ((2 : ℝ) ^ r * t)])) hs.1
    have hs2 : s < (dyadicPt r (⌊(2 : ℝ) ^ r * t⌋ + 1) : ℝ) := by
      have h2 := hs.2
      simp only [rightDyadic, dyadicPt] at h2 ⊢
      push_cast at h2 ⊢
      linarith
    exact dyadic_rightDyadic_const hN hr (floor_mem_dyadicIco ht1 ht2 r) hreq hs1 hs2 hm
  · push Not at heq
    have hstab := dyadic_stabilizes_of_not_eq ht1 ht2 hN heq
    refine ⟨ω (rightDyadic N t), (rightDyadic N t : ℝ) - t,
      sub_pos.mpr (lt_rightDyadic_and_le N t).1, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hts
    · exact eventually_atTop.mpr ⟨N, hstab⟩
    · have hs_lt : s < (rightDyadic N t : ℝ) := by linarith [hs.2]
      obtain ⟨r₀, hr₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hts) (by norm_num : (1 / 2 : ℝ) < 1)
      let R₀ := max (N + 1) r₀
      have hr₀_lt : (1 / 2 : ℝ) ^ R₀ < s - t :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)) hr₀
      let S_fin := (Finset.range (R₀ + 1)).filter fun r ↦ N ≤ r ∧ s < (rightDyadic r t : ℝ)
      have hS_ne : S_fin.Nonempty := ⟨N, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), le_rfl, hs_lt⟩⟩
      let R : ℕ := S_fin.max' hS_ne
      have hR_mem := Finset.mem_filter.mp (S_fin.max'_mem hS_ne)
      have hRr₀ : R < R₀ := by
        by_contra hle
        have hRr₀_eq : R = R₀ := le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hR_mem.1))
          (not_lt.mp hle)
        have hR2 : s < (rightDyadic R₀ t : ℝ) := by
          have := hR_mem.2.2
          change s < (rightDyadic R t : ℝ) at this
          rwa [hRr₀_eq] at this
        linarith [(lt_rightDyadic_and_le R₀ t).2, hR2]
      have hs_ge : (rightDyadic (R + 1) t : ℝ) ≤ s := not_lt.mp fun hlt' ↦ by
        have := Finset.le_max' S_fin (R + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hlt'⟩)
        omega
      have hfl_eq : ⌊(2 : ℝ) ^ (R + 1) * t⌋ = 2 * ⌊(2 : ℝ) ^ R * t⌋ := by
        rcases floor_two_pow_succ R t with h | h
        · exact h
        · exfalso
          linarith [show (rightDyadic (R + 1) t : ℝ) = (rightDyadic R t : ℝ) from
            congrArg Rat.cast (rightDyadic_succ_of_floor_succ h), hR_mem.2.2]
      have hk' : 2 * ⌊(2 : ℝ) ^ R * t⌋ + 1 ∈
          Finset.Ico (-(M : ℤ) * 2 ^ (R + 1)) ((M : ℤ) * 2 ^ (R + 1)) := by
        have hkR := Finset.mem_Ico.mp (floor_mem_dyadicIco ht1 ht2 R)
        rw [Finset.mem_Ico, pow_succ', ← mul_assoc, ← mul_assoc]
        exact ⟨by nlinarith, by nlinarith⟩
      have hleft_pt : dyadicPt (R + 1) (2 * ⌊(2 : ℝ) ^ R * t⌋ + 1) = rightDyadic (R + 1) t := by
        simp [rightDyadic, dyadicPt, hfl_eq]
      have hright_pt : dyadicPt (R + 1) (2 * ⌊(2 : ℝ) ^ R * t⌋ + 1 + 1) = rightDyadic R t := by
        simp only [rightDyadic, dyadicPt]
        rw [show (2 * ⌊(2 : ℝ) ^ R * t⌋ + 1 + 1 : ℤ) = 2 * (⌊(2 : ℝ) ^ R * t⌋ + 1) by omega,
          Int.cast_mul, Int.cast_ofNat, pow_succ']
        field_simp
      have heq_end : ω (dyadicPt (R + 1) (2 * ⌊(2 : ℝ) ^ R * t⌋ + 1)) =
          ω (dyadicPt (R + 1) (2 * ⌊(2 : ℝ) ^ R * t⌋ + 1 + 1)) := by
        rw [hleft_pt, hright_pt, hstab (R + 1) (by omega), hstab R hR_mem.2.1]
      refine eventually_atTop.mpr ⟨R + 1, fun m hm ↦ ?_⟩
      have hres := dyadic_rightDyadic_const hN (by omega : N ≤ R + 1) hk' heq_end
        (by simpa [hleft_pt] using hs_ge) (by simpa [hright_pt] using hR_mem.2.2) hm
      rwa [hleft_pt, hstab (R + 1) (by omega)] at hres

private lemma goodDyadicPath_stabilizes {ω : ℚ → S} (hω : GoodDyadicPath ω) (t : ℝ) :
    ∃ s : S, ∀ᶠ m : ℕ in atTop, ω (rightDyadic m t) = s :=
  let ⟨u, _, hδ, h⟩ := goodDyadicPath_local_const hω t
  ⟨u, h t ⟨le_rfl, by linarith⟩⟩

/-- The canonical continuous-time Markov process `ctmcProcess : ℝ → (ℚ → S) → S` obtained as
the right-dyadic limit `lim_{m → ∞} ω (rightDyadic m t)` along rational sample paths, falling
back to `ω 0` on the null set where the right-dyadic limit does not stabilize. -/
@[expose] public noncomputable def ctmcProcess (t : ℝ) (ω : ℚ → S) : S :=
  have _ := Classical.propDecidable
  if h : ∃ s : S, ∀ᶠ m : ℕ in atTop, ω (rightDyadic m t) = s then h.choose else ω 0

/-- Definitional expansion of `ctmcProcess`. -/
public theorem ctmcProcess_def (t : ℝ) (ω : ℚ → S) :
    ctmcProcess t ω =
      have _ := Classical.propDecidable
      if h : ∃ s : S, ∀ᶠ m : ℕ in atTop, ω (rightDyadic m t) = s then h.choose else ω 0 := rfl

private lemma ctmcProcess_eq_of_eventuallyEq {t : ℝ} {ω : ℚ → S} {s : S}
    (h : ∀ᶠ m : ℕ in atTop, ω (rightDyadic m t) = s) : ctmcProcess t ω = s := by
  have hex : ∃ u : S, ∀ᶠ m : ℕ in atTop, ω (rightDyadic m t) = u := ⟨s, h⟩
  simp only [ctmcProcess, hex, ↓reduceDIte]
  obtain ⟨m, hm1, hm2⟩ := (hex.choose_spec.and h).exists
  exact hm1.symm.trans hm2

private lemma goodDyadicPath_eventually_eq_right {ω : ℚ → S} (hω : GoodDyadicPath ω) (t : ℝ) :
    ∃ δ > 0, ∀ s ∈ Set.Ico t (t + δ), ctmcProcess s ω = ctmcProcess t ω := by
  obtain ⟨u, δ, hδ, h⟩ := goodDyadicPath_local_const hω t
  exact ⟨δ, hδ, fun s hs ↦ by
    rw [ctmcProcess_eq_of_eventuallyEq (h s hs),
      ctmcProcess_eq_of_eventuallyEq (h t ⟨le_rfl, by linarith⟩)]⟩

end DyadicAndProcess

section ProcessMeasurability

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma ae_goodDyadicPath {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    ∀ᵐ ω ∂(ctmcPathMeasure Q π), GoodDyadicPath ω := by
  classical
  have hSne : Nonempty S := hπ_prob.nonempty
  set Λ : ℝ := Q.maxDepartureRate + 1
  have hΛ0 : 0 ≤ Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler (S := S)]
  have hM (M : ℕ) : ∀ᵐ ω ∂(ctmcPathMeasure Q π), ∃ N : ℕ, ∀ m ≥ N,
      ∀ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
        ctmcGridJumpCount (dyadicThreeGrid m k) ω ≤ 1 := by
    let B (m : ℕ) : Set (ℚ → S) :=
      {ω : ℚ → S | ∃ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
        2 ≤ ctmcGridJumpCount (dyadicThreeGrid m k) ω}
    have hB_le (m : ℕ) : ctmcPathMeasure Q π (B m) ≤
        ENNReal.ofReal (2 * (M : ℝ) * Λ ^ 2 * (1 / 2 : ℝ) ^ m) := by
      have hU : B m = ⋃ k ∈ Finset.Ico (-(M : ℤ) * 2 ^ m) ((M : ℤ) * 2 ^ m),
          {ω : ℚ → S | 2 ≤ ctmcGridJumpCount (dyadicThreeGrid m k) ω} := by
        ext ω; simp [B]
      rw [hU]
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hk (k : ℤ) : ctmcPathMeasure Q π
          {ω : ℚ → S | 2 ≤ ctmcGridJumpCount (dyadicThreeGrid m k) ω} ≤
          ENNReal.ofReal (Λ ^ 2 * (1 / 4 : ℝ) ^ m) := by
        have hle : (dyadicPt m k : ℝ) ≤ (dyadicPt m (k + 1) : ℝ) := by
          simp only [dyadicPt]; push_cast;
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hmem : ∀ q ∈ dyadicThreeGrid m k,
            (dyadicPt m k : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (dyadicPt m (k + 1) : ℝ) := by
          intro q hq
          simp only [dyadicThreeGrid, List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨le_rfl, hle⟩
          · simp only [dyadicPt]; push_cast
            have h2p : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
            rw [pow_succ']
            constructor <;> [rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ (by positivity)]] <;>
              linarith [(div_mul_cancel₀ (k : ℝ) h2p.ne').symm,
                (div_mul_cancel₀ ((k : ℝ) + 1) h2p.ne').symm]
          · exact ⟨hle, le_rfl⟩
        have h2j := ctmcPathMeasure_twoJump_le hQ hπ_prob hπ hle (sortedLT_dyadicThreeGrid m k) hmem
        have hdiff : ((dyadicPt m (k + 1) : ℝ) - (dyadicPt m k : ℝ)) ^ 2 = (1 / 4 : ℝ) ^ m := by
          simp only [dyadicPt]; push_cast
          rw [← sub_div, add_sub_cancel_left, div_pow, one_pow, ← pow_mul, mul_comm m 2, pow_mul]
          norm_num
          rw [one_div, inv_pow]
        simpa [Λ, hdiff] using h2j
      refine (Finset.sum_le_sum fun k _ ↦ hk k).trans ?_
      rw [Finset.sum_const, dyadicIco_card M m, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      have hpow : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      refine (calc (2 * (M : ℝ) * (2 : ℝ) ^ m) * (Λ ^ 2 * (1 / 4 : ℝ) ^ m)
          = 2 * (M : ℝ) * Λ ^ 2 * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by ring
        _ = 2 * (M : ℝ) * Λ ^ 2 * (1 / 2 : ℝ) ^ m := by rw [hpow]).le
    have hsum : (∑' m : ℕ, ctmcPathMeasure Q π (B m)) ≠ ⊤ := by
      have hs := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) <
        1)).mul_left
        (2 * (M : ℝ) * Λ ^ 2)
      refine ne_top_of_le_ne_top
        (b := ENNReal.ofReal (∑' m : ℕ, 2 * (M : ℝ) * Λ ^ 2 * (1 / 2 : ℝ) ^ m))
        ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hs]
      exact tsum_le_tsum hB_le
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    exact ⟨N, fun m hm k hk ↦ Nat.lt_succ_iff.mp (not_le.mp fun hle ↦ hN m hm ⟨k, hk, hle⟩)⟩
  filter_upwards [ae_all_iff.mpr hM] with ω hω M
  obtain ⟨N, hN⟩ := hω M
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  convert hN m hm k hk

public section

omit [Fintype S] in
/-- Joint measurability `(t, ω) ↦ ctmcProcess t ω` from `ℝ × (ℚ → S)` to `S`. -/
theorem measurable_uncurry_ctmcProcess [Finite S] :
    Measurable (Function.uncurry (ctmcProcess (S := S))) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hE (m : ℕ) (u : S) :
      MeasurableSet {p : ℝ × (ℚ → S) | p.2 (rightDyadic m p.1) = u} := by
    have heq : {p : ℝ × (ℚ → S) | p.2 (rightDyadic m p.1) = u} =
        ⋃ k : ℤ, (Set.Ico ((k : ℝ) / 2 ^ m) (((k + 1 : ℤ) : ℝ) / 2 ^ m)) ×ˢ
          {ω : ℚ → S | ω (((k + 1 : ℤ) : ℚ) / 2 ^ m) = u} := by
      ext ⟨t, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ico]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      constructor
      · intro h
        refine ⟨⌊(2 : ℝ) ^ m * t⌋, ⟨?_, ?_⟩, by simpa [rightDyadic] using h⟩
        · exact (div_le_iff₀ h2p).mpr (by linarith [Int.floor_le ((2 : ℝ) ^ m * t)])
        · push_cast
          exact (lt_div_iff₀ h2p).mpr (by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * t)])
      · rintro ⟨k, ⟨hk1, hk2⟩, hω⟩
        have hfl : ⌊(2 : ℝ) ^ m * t⌋ = k := Int.floor_eq_iff.mpr
          ⟨by linarith [(div_le_iff₀ h2p).mp hk1],
            (by push_cast at hk2; linarith [(lt_div_iff₀ h2p).mp hk2])⟩
        simpa [rightDyadic, hfl] using hω
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.prod measurableSet_Ico
      (MeasurableSet.preimage (measurableSet_singleton u)
        (measurable_pi_apply (((k + 1 : ℤ) : ℚ) / 2 ^ m)))
  have hgood : MeasurableSet
      {p : ℝ × (ℚ → S) | ∃ u : S, ∀ᶠ m : ℕ in atTop, p.2 (rightDyadic m p.1) = u} := by
    rw [show {p : ℝ × (ℚ → S) | ∃ u : S, ∀ᶠ m : ℕ in atTop, p.2 (rightDyadic m p.1) = u} =
        ⋃ u : S, ⋃ N : ℕ, ⋂ m ≥ N, {p : ℝ × (ℚ → S) | p.2 (rightDyadic m p.1) = u} from by
      ext p; simp [eventually_atTop]]
    exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hE m u
  intro A _
  rw [show Function.uncurry (ctmcProcess (S := S)) ⁻¹' A =
      ⋃ s ∈ A, {p : ℝ × (ℚ → S) | ctmcProcess p.1 p.2 = s} from by
    ext p; simp [Function.uncurry]]
  refine Set.Finite.measurableSet_biUnion (Set.toFinite A) fun s _ ↦ ?_
  have hs_eq : {p : ℝ × (ℚ → S) | ctmcProcess p.1 p.2 = s} =
      (⋃ N : ℕ, ⋂ m ≥ N, {p : ℝ × (ℚ → S) | p.2 (rightDyadic m p.1) = s}) ∪
        ({p : ℝ × (ℚ → S) | ∃ u : S, ∀ᶠ m : ℕ in atTop, p.2 (rightDyadic m p.1) = u}ᶜ ∩
          {p : ℝ × (ℚ → S) | p.2 0 = s}) := by
    ext ⟨t, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_inter_iff]
    by_cases h : ∃ u : S, ∀ᶠ m : ℕ in atTop, ω (rightDyadic m t) = u
    · have hex : ∃ s' : S, ∃ N : ℕ, ∀ m ≥ N, ω (rightDyadic m t) = s' := by
        obtain ⟨u, hu⟩ := h; exact ⟨u, eventually_atTop.mp hu⟩
      constructor
      · intro hct; left
        have hct' : hex.choose = s := by simpa [ctmcProcess, hex] using hct
        simpa [hct'] using hex.choose_spec
      · rintro (hN | ⟨hno, _⟩)
        · exact ctmcProcess_eq_of_eventuallyEq (eventually_atTop.mpr hN)
        · exact absurd h hno
    · have hnot : ¬∃ s' : S, ∃ N : ℕ, ∀ m ≥ N, ω (rightDyadic m t) = s' := by
        rintro ⟨s', N, hN⟩; exact h ⟨s', eventually_atTop.mpr ⟨N, hN⟩⟩
      have h0 : ctmcProcess t ω = ω 0 := by simp [ctmcProcess, hnot]
      rw [h0]
      exact ⟨fun h0' ↦ Or.inr ⟨h, h0'⟩, fun H ↦ H.elim
        (fun ⟨N, hN⟩ ↦ absurd ⟨s, eventually_atTop.mpr ⟨N, hN⟩⟩ h) (·.2)⟩
  rw [hs_eq]
  have hpi0 : MeasurableSet {p : ℝ × (ℚ → S) | p.2 0 = s} :=
    MeasurableSet.preimage (measurableSet_singleton s)
      ((measurable_pi_apply (0 : ℚ)).comp measurable_snd)
  exact (MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iInter fun _ ↦ hE m s).union (hgood.compl.inter hpi0)

omit [Fintype S] in
/-- Measurability of the time-slice evaluation `ω ↦ ctmcProcess t ω`. -/
theorem measurable_ctmcProcess_eval [Finite S] (t : ℝ) : Measurable (ctmcProcess (S := S) t) :=
  measurable_uncurry_ctmcProcess.comp (measurable_const.prodMk measurable_id)

/-- Almost surely under `ctmcPathMeasure Q π`, `ω (rightDyadic m t)` stabilizes to
`ctmcProcess t ω` for every `t : ℝ`. -/
theorem ae_eventually_eq_rightDyadic_ctmcProcess {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    ∀ᵐ ω ∂(ctmcPathMeasure Q π), ∀ t : ℝ, ∀ᶠ m : ℕ in atTop,
      ω (rightDyadic m t) = ctmcProcess t ω := by
  filter_upwards [ae_goodDyadicPath hQ hπ_prob hπ] with ω hω t
  obtain ⟨s, hs⟩ := goodDyadicPath_stabilizes hω t
  rwa [ctmcProcess_eq_of_eventuallyEq hs]

/-- Almost surely under `ctmcPathMeasure Q π`, `s ↦ ctmcProcess s ω` is right-constant at every
`t : ℝ`. -/
theorem ae_eventually_eq_right_ctmcProcess {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    ∀ᵐ ω ∂(ctmcPathMeasure Q π), ∀ t : ℝ, ∀ᶠ s in 𝓝[≥] t,
      ctmcProcess s ω = ctmcProcess t ω := by
  filter_upwards [ae_goodDyadicPath hQ hπ_prob hπ] with ω hω t
  obtain ⟨δ, hδ, hconst⟩ := goodDyadicPath_eventually_eq_right hω t
  exact eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨δ, hδ, fun s hs1 hs2 ↦ hconst s
      ⟨hs2, by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hs1)).2]⟩⟩)

/-- Almost surely under `ctmcPathMeasure Q π`, `s ↦ ctmcProcess s ω` is right-continuous at every
`t : ℝ` for any topology on `S`. -/
theorem ae_continuousWithinAt_right_ctmcProcess [TopologicalSpace S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) :
    ∀ᵐ ω ∂(ctmcPathMeasure Q π), ∀ t : ℝ,
      ContinuousWithinAt (fun s ↦ ctmcProcess s ω) (Set.Ici t) t := by
  filter_upwards [ae_eventually_eq_right_ctmcProcess hQ hπ_prob hπ] with ω hω t
  exact continuousWithinAt_const.congr_of_eventuallyEq (hω t) rfl

/-- Almost surely under `ctmcPathMeasure Q π`, `s ↦ f (ctmcProcess s ω)` is right-continuous at
every `t : ℝ` for any `f : S → ℝ`. -/
theorem ae_continuousWithinAt_right_comp_ctmcProcess {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f : S → ℝ) :
    ∀ᵐ ω ∂(ctmcPathMeasure Q π), ∀ t : ℝ,
      ContinuousWithinAt (fun s ↦ f (ctmcProcess s ω)) (Set.Ici t) t := by
  filter_upwards [ae_eventually_eq_right_ctmcProcess hQ hπ_prob hπ] with ω hω t
  exact continuousWithinAt_const.congr_of_eventuallyEq ((hω t).mono fun _ h ↦ congrArg f h) rfl

end

end ProcessMeasurability

section StationaryChainProperties

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma integrable_finset_sum_helper {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_helper {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, ∑ i ∈ s, g i ω ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hg' : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_helper μ s g hg'), ih hg']

private noncomputable def ctmcRealTransProd [DecidableEq S] (Q : Matrix S S ℝ) :
    List ℝ → (ℝ → S) → ℝ
  | [], _ | [_], _ => 1
  | t₀ :: t₁ :: ts, y =>
      NormedSpace.exp ((t₁ - t₀) • Q) (y t₀) (y t₁) * ctmcRealTransProd Q (t₁ :: ts) y

private noncomputable def ctmcRealListWeight [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ) :
    List ℝ → (ℝ → S) → ℝ
  | [], _ => 1
  | t₀ :: ts, y => π (y t₀) * ctmcRealTransProd Q (t₀ :: ts) y

private noncomputable def ctmcApproxTransProd [DecidableEq S] (Q : Matrix S S ℝ) (m : ℕ) :
    List ℝ → (ℝ → S) → ℝ
  | [], _ | [_], _ => 1
  | t₀ :: t₁ :: ts, x =>
      NormedSpace.exp (((rightDyadic m t₁ : ℝ) - (rightDyadic m t₀ : ℝ)) • Q) (x t₀) (x t₁) *
        ctmcApproxTransProd Q m (t₁ :: ts) x

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctmcRealTransProd_nonneg [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    ∀ {l : List ℝ}, l.SortedLT → ∀ y : ℝ → S, 0 ≤ ctmcRealTransProd Q l y
  | [], _, _ | [_], _, _ => zero_le_one
  | t₀ :: t₁ :: ts, hl, y =>
    mul_nonneg ((Matrix.isStochasticMatrix_exp_smul hQ
      (sub_nonneg.mpr ((List.sortedLT_cons.mp hl).1 t₁ (by simp)).le)).nonneg (y t₀) (y t₁))
      (ctmcRealTransProd_nonneg hQ (List.sortedLT_cons.mp hl).2 y)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctmcRealListWeight_nonneg [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) :
    ∀ {l : List ℝ}, l.SortedLT → ∀ y : ℝ → S, 0 ≤ ctmcRealListWeight Q π l y
  | [], _, _ => zero_le_one
  | t₀ :: _, hl, y => mul_nonneg (hπ_prob.nonneg (y t₀)) (ctmcRealTransProd_nonneg hQ hl y)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctmcRealTransProd_map_add [DecidableEq S] (Q : Matrix S S ℝ) (h : ℝ) (x : ℝ → S) :
    ∀ l : List ℝ,
      ctmcRealTransProd Q (l.map (· + h)) (fun t ↦ x (t - h)) = ctmcRealTransProd Q l x
  | [] | [_] => rfl
  | t₀ :: t₁ :: ts => by
    have ih := ctmcRealTransProd_map_add Q h x (t₁ :: ts)
    simp only [List.map_cons] at ih ⊢
    simp only [ctmcRealTransProd, add_sub_add_right_eq_sub, add_sub_cancel_right, ih]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctmcRealListWeight_map_add [DecidableEq S] (Q : Matrix S S ℝ) (π : S → ℝ)
    (h : ℝ) (x : ℝ → S) :
    ∀ l : List ℝ,
      ctmcRealListWeight Q π (l.map (· + h)) (fun t ↦ x (t - h)) = ctmcRealListWeight Q π l x
  | [] => rfl
  | t₀ :: ts => by
    simp only [List.map_cons, ctmcRealListWeight, add_sub_cancel_right]
    rw [← List.map_cons (f := (· + h)) (a := t₀) (l := ts), ctmcRealTransProd_map_add]

private lemma sortedLT_map_rightDyadic :
    ∀ {l : List ℝ}, l.SortedLT →
      ∀ᶠ m : ℕ in atTop, (l.map (rightDyadic m)).SortedLT ∧
        ∀ t₁ ∈ l, ∀ t₂ ∈ l, rightDyadic m t₁ = rightDyadic m t₂ → t₁ = t₂
  | [], _ => by simp [List.sortedLT_iff_pairwise]
  | [t₀], _ => by simp [List.sortedLT_iff_pairwise]
  | t₀ :: t₁ :: ts, hl => by
    have hlt : t₀ < t₁ := (List.sortedLT_cons.mp hl).1 t₁ (by simp)
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop M₀,
      sortedLT_map_rightDyadic (List.sortedLT_cons.mp hl).2] with m hm ⟨hsort_tail, hinj_tail⟩
    have hq01 : rightDyadic m t₀ < rightDyadic m t₁ := by
      have h1 := (lt_rightDyadic_and_le m t₀).2
      have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      exact_mod_cast (by linarith [(lt_rightDyadic_and_le m t₁).1] :
        (rightDyadic m t₀ : ℝ) < (rightDyadic m t₁ : ℝ))
    have hlt_all : ∀ q ∈ (t₁ :: ts).map (rightDyadic m), rightDyadic m t₀ < q := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hq01
      · exact hq01.trans ((List.sortedLT_cons.mp hsort_tail).1 _ (List.mem_map_of_mem ht))
    refine ⟨List.sortedLT_cons.mpr ⟨hlt_all, hsort_tail⟩, fun a ha b hb hab ↦ ?_⟩
    rcases List.mem_cons.mp ha with ha_eq | ha
    · rcases List.mem_cons.mp hb with hb_eq | hb
      · exact ha_eq.trans hb_eq.symm
      · rw [ha_eq] at hab
        exact absurd hab (hlt_all _ (List.mem_map_of_mem hb)).ne
    · rcases List.mem_cons.mp hb with hb_eq | hb
      · rw [hb_eq] at hab
        exact absurd hab.symm (hlt_all _ (List.mem_map_of_mem ha)).ne
      · exact hinj_tail a ha b hb hab

private lemma tendsto_rightDyadic (t : ℝ) :
    Tendsto (fun m : ℕ ↦ (rightDyadic m t : ℝ)) atTop (𝓝 t) := by
  have ht : Tendsto (fun m : ℕ ↦ t + (1 / 2 : ℝ) ^ m) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun m ↦ (lt_rightDyadic_and_le m t).1.le) (fun m ↦ (lt_rightDyadic_and_le m t).2)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma ctmcTransProd_map_rightDyadic [DecidableEq S] (Q : Matrix S S ℝ) (m : ℕ)
    (x : ℝ → S) (y : ℚ → S) :
    ∀ l : List ℝ, (∀ t ∈ l, y (rightDyadic m t) = x t) →
      ctmcTransProd Q (l.map (rightDyadic m)) y = ctmcApproxTransProd Q m l x
  | [], _ | [_], _ => rfl
  | t₀ :: t₁ :: ts, hy => by
    simp only [List.map_cons, ctmcTransProd, ctmcApproxTransProd, Rat.cast_sub]
    rw [hy t₀ (by simp), hy t₁ (by simp),
      ← List.map_cons (f := rightDyadic m) (a := t₁) (l := ts),
      ctmcTransProd_map_rightDyadic Q m x y (t₁ :: ts) fun t ht ↦ hy t (by simp [ht])]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma tendsto_ctmcApproxTransProd [DecidableEq S] (Q : Matrix S S ℝ) (x : ℝ → S) :
    ∀ l : List ℝ, Tendsto (fun m ↦ ctmcApproxTransProd Q m l x) atTop (𝓝 (ctmcRealTransProd Q l x))
  | [] | [_] => tendsto_const_nhds
  | t₀ :: t₁ :: ts => by
    simp only [ctmcApproxTransProd, ctmcRealTransProd]
    have hmat : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • Q) (x t₀) (x t₁)) :=
      (continuous_apply_apply (x t₀) (x t₁)).comp (Matrix.continuous_exp_smul Q)
    exact (hmat.continuousAt.tendsto.comp
      ((tendsto_rightDyadic t₁).sub (tendsto_rightDyadic t₀))).mul
      (tendsto_ctmcApproxTransProd Q x (t₁ :: ts))

private lemma ctmcPathMeasure_real_list_eq [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0)
    {l : List ℝ} (hl : l.SortedLT) (x : ℝ → S) :
    ctmcPathMeasure Q π {ω : ℚ → S | ∀ t ∈ l, ctmcProcess t ω = x t} =
      ENNReal.ofReal (ctmcRealListWeight Q π l x) := by
  classical
  have _ : IsProbabilityMeasure (ctmcPathMeasure Q π) :=
    isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hSne : Nonempty S := hπ_prob.nonempty
  let P := ctmcPathMeasure Q π
  let E : Set (ℚ → S) := {ω : ℚ → S | ∀ t ∈ l, ctmcProcess t ω = x t}
  let Em (m : ℕ) : Set (ℚ → S) := {ω : ℚ → S | ∀ t ∈ l, ω (rightDyadic m t) = x t}
  have hEm_meas (m : ℕ) : MeasurableSet (Em m) := by
    rw [show Em m = ⋂ t ∈ l.toFinset, (fun ω : ℚ → S ↦ ω (rightDyadic m t)) ⁻¹' {x t} from by
      ext ω; simp [Em]]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      (measurable_pi_apply (rightDyadic m t)) (measurableSet_singleton _)
  have hlim_ind : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (Em m).indicator (fun _ ↦ (1 : ℝ)) ω) atTop
      (𝓝 (E.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    filter_upwards [ae_eventually_eq_rightDyadic_ctmcProcess hQ hπ_prob hπ] with ω hω
    have hfin : ∀ᶠ m in atTop, ∀ t ∈ l, ω (rightDyadic m t) = ctmcProcess t ω := by
      have hall : ∀ l' : List ℝ,
          ∀ᶠ m in atTop, ∀ t ∈ l', ω (rightDyadic m t) = ctmcProcess t ω := by
        intro l'
        induction l' with
        | nil => simp
        | cons t ts ih =>
          exact (hω t).and ih |>.mono fun m ⟨h1, h2⟩ s hs ↦
            (List.mem_cons.mp hs).elim (fun h ↦ h ▸ h1) (h2 s)
      exact hall l
    refine tendsto_const_nhds.congr' (hfin.mono fun m hm ↦ ?_)
    have heqv : ω ∈ Em m ↔ ω ∈ E := forall₂_congr fun t ht ↦ by rw [hm t ht]
    by_cases hmem : ω ∈ E <;> simp [Em, E, hmem, heqv.mpr, (mt heqv.mp)]
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (measurable_const.indicator (hEm_meas m)).aestronglyMeasurable)
    (integrable_const 1)
    (fun m ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; by_cases h : ω ∈ Em m <;> simp [h])
    hlim_ind
  have hEm_eval : ∀ᶠ m : ℕ in atTop,
      (∫ ω, (Em m).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        if hl_nil : l = [] then 1 else
          π (x (l.head hl_nil)) * ctmcApproxTransProd Q m l x := by
    filter_upwards [sortedLT_map_rightDyadic hl] with m ⟨hsort, hinj⟩
    let y : ℚ → S := fun q ↦ if h : ∃ t ∈ l, rightDyadic m t = q then x h.choose
      else Classical.arbitrary S
    have hy (t : ℝ) (ht : t ∈ l) : y (rightDyadic m t) = x t := by
      have hex : ∃ t' ∈ l, rightDyadic m t' = rightDyadic m t := ⟨t, ht, rfl⟩
      simp only [y, hex, ↓reduceDIte]
      rw [hinj hex.choose hex.choose_spec.1 t ht hex.choose_spec.2]
    have hEm_eq : Em m = {ω : ℚ → S | ∀ q ∈ l.map (rightDyadic m), ω q = y q} := by
      ext ω
      simp only [Em, Set.mem_ofPred_eq, List.mem_map]
      exact ⟨fun h q ⟨t, ht, hqt⟩ ↦ by rw [← hqt, hy t ht, h t ht],
        fun h t ht ↦ by simpa [hy t ht] using h (rightDyadic m t) ⟨t, ht, rfl⟩⟩
    rw [show (Em m).indicator (fun _ ↦ (1 : ℝ)) = (Em m).indicator 1 from rfl,
      integral_indicator_one (hEm_meas m), Measure.real_def, hEm_eq,
      ctmcPathMeasure_list_eq hQ hπ_prob hπ hsort y,
      ENNReal.toReal_ofReal (ctmcListWeight_nonneg hQ hπ_prob hsort y)]
    cases l with
    | nil => simp [ctmcListWeight_nil]
    | cons t₀ ts =>
      simp only [List.map_cons, ctmcListWeight_cons, hy t₀ (by simp), List.head_cons,
        reduceCtorEq, ↓reduceDIte]
      rw [← List.map_cons (f := rightDyadic m) (a := t₀) (l := ts),
        ctmcTransProd_map_rightDyadic Q m x y (t₀ :: ts) hy]
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      if hl_nil : l = [] then (1 : ℝ) else π (x (l.head hl_nil)) * ctmcApproxTransProd Q m l x)
      atTop (𝓝 (ctmcRealListWeight Q π l x)) := by
    cases l with
    | nil => simp [ctmcRealListWeight]
    | cons t₀ ts =>
      simp only [reduceCtorEq, ↓reduceDIte, List.head_cons, ctmcRealListWeight]
      exact tendsto_const_nhds.mul (tendsto_ctmcApproxTransProd Q x (t₀ :: ts))
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ t ∈ l.toFinset, (ctmcProcess t) ⁻¹' {x t} from by ext ω; simp [E]]
    exact Finset.measurableSet_biInter _ fun t _ ↦
      (measurable_ctmcProcess_eval t) (measurableSet_singleton _)
  have hreal : P.real E = ctmcRealListWeight Q π l x := by
    have h1 := hlim_int.congr' hEm_eval
    rw [show E.indicator (fun _ ↦ (1 : ℝ)) = E.indicator 1 from rfl,
      integral_indicator_one hE_meas] at h1
    exact tendsto_nhds_unique h1 hlim_rhs
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E), ← Measure.real_def, hreal]

public section

/-- The continuous-time process `t ↦ f (ctmcProcess t ω)` is strict-sense stationary under
`ctmcPathMeasure Q π` for any observable `f : S → ℝ`. -/
theorem isStationaryProcess_ctmcProcess {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f : S → ℝ) :
    IsStationaryProcess (ctmcPathMeasure Q π) (fun t ω ↦ f (ctmcProcess t ω)) := by
  classical
  have _ : IsProbabilityMeasure (ctmcPathMeasure Q π) :=
    isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hSne : Nonempty S := hπ_prob.nonempty
  let P := ctmcPathMeasure Q π
  have hf_meas : Measurable f := fun A _ ↦ DiscreteMeasurableSpace.forall_measurableSet (f ⁻¹' A)
  refine ⟨hf_meas.comp measurable_uncurry_ctmcProcess, fun h ↦ ?_⟩
  let X : (ℚ → S) → (ℝ → S) := fun ω t ↦ ctmcProcess t ω
  let Xh : (ℚ → S) → (ℝ → S) := fun ω t ↦ ctmcProcess (t + h) ω
  have hX_meas : Measurable X := Measurable.of_eval measurable_ctmcProcess_eval
  have hXh_meas : Measurable Xh := Measurable.of_eval fun t ↦ measurable_ctmcProcess_eval (t + h)
  have hmap_eq : P.map Xh = P.map X := by
    let Fam : ∀ J : Finset ℝ, Measure (∀ _ : J, S) := fun J ↦ (P.map X).map J.restrict
    have _ : ∀ J, IsProbabilityMeasure (Fam J) := fun J ↦
      ⟨by rw [Measure.map_apply (Finset.measurable_restrict J) MeasurableSet.univ,
            Set.preimage_univ, Measure.map_apply hX_meas MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
    refine IsProjectiveLimit.unique (P := Fam) (fun J ↦ ?_) (fun _ ↦ rfl)
    refine Measure.ext_of_singleton fun x ↦ ?_
    let y : ℝ → S := fun t ↦ if ht : t ∈ J then x ⟨t, ht⟩ else Classical.arbitrary S
    have hsort : J.sort.SortedLT := Finset.sortedLT_sort J
    have hsort_h : (J.sort.map (· + h)).SortedLT :=
      List.sortedLT_iff_pairwise.mpr (hsort.pairwise.map _ fun _ _ hlt ↦ add_lt_add_left hlt h)
    have hpre1 : X ⁻¹' (J.restrict ⁻¹' {x}) = {ω : ℚ → S | ∀ t ∈ J.sort, ctmcProcess t ω = y t} :=
      by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Finset.restrict_def,
        Subtype.forall, Set.mem_ofPred_eq, Finset.mem_sort, X]
      exact ⟨fun H t ht ↦ by simp [y, ht, H t ht], fun H t ht ↦ by simpa [y, ht] using H t ht⟩
    have hpre2 : Xh ⁻¹' (J.restrict ⁻¹' {x}) =
        {ω : ℚ → S | ∀ s ∈ J.sort.map (· + h), ctmcProcess s ω = y (s - h)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Finset.restrict_def,
        Subtype.forall, Set.mem_ofPred_eq, List.mem_map, Finset.mem_sort, Xh]
      exact ⟨fun H s ⟨t, ht, hst⟩ ↦ by rw [← hst, add_sub_cancel_right]; simp [y, ht, H t ht],
        fun H t ht ↦ by simpa [y, ht] using H (t + h) ⟨t, ht, rfl⟩⟩
    rw [Measure.map_apply (Finset.measurable_restrict J) (measurableSet_singleton x),
      Measure.map_apply hXh_meas ((Finset.measurable_restrict J) (measurableSet_singleton x)),
      Measure.map_apply (Finset.measurable_restrict J) (measurableSet_singleton x),
      Measure.map_apply hX_meas ((Finset.measurable_restrict J) (measurableSet_singleton x)),
      hpre1, hpre2, ctmcPathMeasure_real_list_eq hQ hπ_prob hπ hsort y,
      ctmcPathMeasure_real_list_eq hQ hπ_prob hπ hsort_h (fun s ↦ y (s - h)),
      ctmcRealListWeight_map_add]
  have hidX : IdentDistrib Xh X P P := ⟨hXh_meas.aemeasurable, hX_meas.aemeasurable, hmap_eq⟩
  exact hidX.comp (Measurable.of_eval fun t ↦ hf_meas.comp (measurable_pi_apply t))

/-- Exact stationary marginal expectation `∫ ω, f (ctmcProcess t ω) ∂(ctmcPathMeasure Q π) =
∑ x, π x * f x`. -/
theorem integral_ctmcProcess {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f : S → ℝ) (t : ℝ) :
    ∫ ω, f (ctmcProcess t ω) ∂(ctmcPathMeasure Q π) = ∑ x : S, π x * f x := by
  classical
  have _ : IsProbabilityMeasure (ctmcPathMeasure Q π) :=
    isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hfun : (fun ω : ℚ → S ↦ f (ctmcProcess t ω)) =
      fun ω : ℚ → S ↦ ∑ x : S, ({ω : ℚ → S | ctmcProcess t ω = x}).indicator (fun _ ↦ f x) ω := by
    ext ω
    simp [Set.indicator_apply]
  have hm (x : S) : MeasurableSet {ω : ℚ → S | ctmcProcess t ω = x} :=
    (measurable_ctmcProcess_eval t) (measurableSet_singleton x)
  rw [hfun, integral_finset_sum_helper _ _ _ fun x _ ↦ (integrable_const _).indicator (hm x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator_const (f x) (hm x), smul_eq_mul, Measure.real_def]
  have hmeas_eq := ctmcPathMeasure_real_list_eq hQ hπ_prob hπ
    (by simp [List.sortedLT_iff_pairwise] : ([t] : List ℝ).SortedLT) (fun _ ↦ x)
  simp only [List.mem_singleton, forall_eq, ctmcRealListWeight, ctmcRealTransProd,
    mul_one] at hmeas_eq
  rw [hmeas_eq, ENNReal.toReal_ofReal (hπ_prob.nonneg x)]

/-- Exact two-time correlation for `0 ≤ t`:
`∫ ω, f (ctmcProcess 0 ω) * g (ctmcProcess t ω) ∂(ctmcPathMeasure Q π) =
∑ x, ∑ y, π x * f x * NormedSpace.exp (t • Q) x y * g y`. -/
theorem integral_mul_ctmcProcess [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f g : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, f (ctmcProcess 0 ω) * g (ctmcProcess t ω) ∂(ctmcPathMeasure Q π) =
      ∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * g y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [integral_ctmcProcess hQ hπ_prob hπ (fun x ↦ f x * g x) 0]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mul_assoc]
  · have _ : IsProbabilityMeasure (ctmcPathMeasure Q π) :=
      isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
    have hfun : (fun ω : ℚ → S ↦ f (ctmcProcess 0 ω) * g (ctmcProcess t ω)) =
        fun ω : ℚ → S ↦ ∑ p : S × S,
          ({ω : ℚ → S | ctmcProcess 0 ω = p.1 ∧ ctmcProcess t ω = p.2}).indicator
            (fun _ ↦ f p.1 * g p.2) ω := by
      ext ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (ctmcProcess 0 ω, ctmcProcess t ω)
        (fun p _ hp ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1.symm h2.symm) hp)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hm (p : S × S) : MeasurableSet {ω : ℚ → S | ctmcProcess 0 ω = p.1 ∧ ctmcProcess t ω =
      p.2} :=
      ((measurable_ctmcProcess_eval 0) (measurableSet_singleton p.1)).inter
        ((measurable_ctmcProcess_eval t) (measurableSet_singleton p.2))
    rw [hfun, integral_finset_sum_helper _ _ _ fun p _ ↦ (integrable_const _).indicator (hm p),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator_const (f x * g y) (hm (x, y)), smul_eq_mul, Measure.real_def]
    have hsort : ([0, t] : List ℝ).SortedLT := by simp [List.sortedLT_iff_pairwise, ht_pos]
    let z : ℝ → S := fun s ↦ if s = 0 then x else y
    have hset : {ω : ℚ → S | ctmcProcess 0 ω = x ∧ ctmcProcess t ω = y} =
        {ω : ℚ → S | ∀ s ∈ ([0, t] : List ℝ), ctmcProcess s ω = z s} := by
      ext ω; simp [z, ht_pos.ne']
    have hmeas_eq := ctmcPathMeasure_real_list_eq hQ hπ_prob hπ hsort z
    have hnn : 0 ≤ π x * NormedSpace.exp (t • Q) x y :=
      mul_nonneg (hπ_prob.nonneg x) ((Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg x y)
    simp only [ctmcRealListWeight, ctmcRealTransProd, z, ↓reduceIte, ht_pos.ne', sub_zero,
      mul_one] at hmeas_eq
    rw [hset, hmeas_eq, ENNReal.toReal_ofReal hnn]; ring

/-- Exact two-time covariance for `0 ≤ t`. -/
theorem covariance_ctmcProcess [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f g : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cov[fun ω ↦ f (ctmcProcess 0 ω), fun ω ↦ g (ctmcProcess t ω); ctmcPathMeasure Q π] =
      (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * g y) -
        (∑ x : S, π x * f x) * (∑ y : S, π y * g y) := by
  have _ : IsProbabilityMeasure (ctmcPathMeasure Q π) :=
    isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hSne : Nonempty S := hπ_prob.nonempty
  have hmem (u : S → ℝ) (s : ℝ) : MemLp (fun ω ↦ u (ctmcProcess s ω)) 2 (ctmcPathMeasure Q π) := by
    set B := Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ |u x|)
    have hu_meas : Measurable u := fun A _ ↦ DiscreteMeasurableSpace.forall_measurableSet (u ⁻¹' A)
    exact MemLp.of_bound ((hu_meas.comp (measurable_ctmcProcess_eval s)).aestronglyMeasurable)
      B (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using Finset.le_sup' (fun x : S ↦ |u x|) (Finset.mem_univ _))
  rw [ProbabilityTheory.covariance_eq_sub (hmem f 0) (hmem g t)]
  change (∫ ω, f (ctmcProcess 0 ω) * g (ctmcProcess t ω) ∂(ctmcPathMeasure Q π)) -
      (∫ ω, f (ctmcProcess 0 ω) ∂(ctmcPathMeasure Q π)) *
        (∫ ω, g (ctmcProcess t ω) ∂(ctmcPathMeasure Q π)) = _
  rw [integral_mul_ctmcProcess hQ hπ_prob hπ f g ht, integral_ctmcProcess hQ hπ_prob hπ f 0,
    integral_ctmcProcess hQ hπ_prob hπ g t]

/-- Mean-square continuity of `t ↦ f (ctmcProcess t ω)` under `ctmcPathMeasure Q π` for any
observable `f : S → ℝ`. -/
theorem isMeanSquareContinuous_ctmcProcess {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f : S → ℝ) :
    IsMeanSquareContinuous (ctmcPathMeasure Q π) (fun t ω ↦ f (ctmcProcess t ω)) := by
  classical
  have _ : IsProbabilityMeasure (ctmcPathMeasure Q π) :=
    isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ
  have hstat := isStationaryProcess_ctmcProcess hQ hπ_prob hπ f
  have hSne : Nonempty S := hπ_prob.nonempty
  intro t₀
  have hid : (fun t : ℝ ↦ ∫ ω,
    (f (ctmcProcess t ω) - f (ctmcProcess t₀ ω)) ^ 2 ∂(ctmcPathMeasure Q π)) =
      fun t : ℝ ↦ 2 * (∑ x : S, π x * (f x) ^ 2) -
        2 * (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (|t - t₀| • Q) x y * f y) := by
    ext t
    have hint1 : Integrable (fun ω ↦ (f (ctmcProcess t ω)) ^ 2) (ctmcPathMeasure Q π) := by
      have hm := (hstat.measurable_eval t).pow_const 2
      set B := Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ (f x) ^ 2)
      exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ by
        have hnn : (0 : ℝ) ≤ (f (ctmcProcess t ω)) ^ 2 := sq_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using
          Finset.le_sup' (fun x : S ↦ (f x) ^ 2) (Finset.mem_univ _))
    have hint2 : Integrable (fun ω ↦ (f (ctmcProcess t₀ ω)) ^ 2) (ctmcPathMeasure Q π) := by
      have hm := (hstat.measurable_eval t₀).pow_const 2
      set B := Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ (f x) ^ 2)
      exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ by
        have hnn : (0 : ℝ) ≤ (f (ctmcProcess t₀ ω)) ^ 2 := sq_nonneg _
        simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using
          Finset.le_sup' (fun x : S ↦ (f x) ^ 2) (Finset.mem_univ _))
    have hint3 : Integrable (fun ω ↦ 2 * (f (ctmcProcess t ω) * f (ctmcProcess t₀ ω)))
        (ctmcPathMeasure Q π) := by
      have hm := ((hstat.measurable_eval t).mul (hstat.measurable_eval t₀)).const_mul 2
      set B := 2 * Finset.univ.sup' Finset.univ_nonempty
        (fun p : S × S ↦ |f p.1 * f p.2|)
      exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ by
        have hle := Finset.le_sup' (fun p : S × S ↦ |f p.1 * f p.2|)
          (Finset.mem_univ (ctmcProcess t ω, ctmcProcess t₀ ω))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left hle (by norm_num))
    have hsq_eq : (fun ω ↦ (f (ctmcProcess t ω) - f (ctmcProcess t₀ ω)) ^ 2) =
        fun ω ↦ ((fun ω ↦ (f (ctmcProcess t ω)) ^ 2) + (fun ω ↦ (f (ctmcProcess t₀ ω)) ^ 2)) ω -
          2 * (f (ctmcProcess t ω) * f (ctmcProcess t₀ ω)) := by ext ω; simp; ring
    rw [hsq_eq, MeasureTheory.integral_sub (hint1.add hint2) hint3]
    simp only [Pi.add_apply]
    rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul]
    have hs1 : ∫ ω, (f (ctmcProcess t ω)) ^ 2 ∂(ctmcPathMeasure Q π) = ∑ x : S, π x * (f x) ^ 2 :=
      integral_ctmcProcess hQ hπ_prob hπ (fun x ↦ (f x) ^ 2) t
    have hs2 : ∫ ω, (f (ctmcProcess t₀ ω)) ^ 2 ∂(ctmcPathMeasure Q π) = ∑ x : S, π x * (f x) ^ 2 :=
      integral_ctmcProcess hQ hπ_prob hπ (fun x ↦ (f x) ^ 2) t₀
    have hs3 : ∫ ω, f (ctmcProcess t ω) * f (ctmcProcess t₀ ω) ∂(ctmcPathMeasure Q π) =
        ∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (|t - t₀| • Q) x y * f y := by
      rcases le_total t₀ t with hle | hle
      · have habs : |t - t₀| = t - t₀ := abs_of_nonneg (sub_nonneg.mpr hle)
        have hst : ∫ ω, f (ctmcProcess t ω) * f (ctmcProcess t₀ ω) ∂(ctmcPathMeasure Q π) =
            ∫ ω, f (ctmcProcess 0 ω) * f (ctmcProcess (t - t₀) ω) ∂(ctmcPathMeasure Q π) := by
          simpa only [mul_comm] using hstat.integral_mul_eq t₀ t
        rw [hst, habs]
        exact integral_mul_ctmcProcess hQ hπ_prob hπ f f (sub_nonneg.mpr hle)
      · have habs : |t - t₀| = t₀ - t := by
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [hstat.integral_mul_eq t t₀, habs]
        exact integral_mul_ctmcProcess hQ hπ_prob hπ f f (sub_nonneg.mpr hle)
    rw [hs1, hs2, hs3]; ring
  rw [hid]
  let g : ℝ → ℝ := fun t ↦ 2 * (∑ x : S, π x * (f x) ^ 2) -
    2 * (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (|t - t₀| • Q) x y * f y)
  have hcont : Continuous g := by
    refine continuous_const.sub (continuous_const.mul ?_)
    exact continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
      ((continuous_const.mul ((continuous_apply_apply x y).comp
        ((Matrix.continuous_exp_smul Q).comp (continuous_id.sub continuous_const |>.abs)))).mul
          continuous_const)
  have hval : g t₀ = 0 := by
    simp [g, Matrix.one_apply, sq, mul_assoc]
  have ht : Tendsto g (𝓝 t₀) (𝓝 (g t₀)) := hcont.continuousAt
  rw [hval] at ht
  exact ht

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Entrywise convergence `exp (t • Q) x y → π y` as `t → ∞` for an irreducible Markov generator. -/
theorem tendsto_exp_smul_of_isIrreducible [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (x y : S) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q) x y) atTop (𝓝 (π y)) := by
  have h := hQ.tendsto_vecMul_exp_smul_apply_of_isIrreducible hIrr hπ hπ_prob
    (isProbDist_pi_single x) y
  refine h.congr fun t ↦ ?_
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Asymptotic decorrelation (`cov → 0`) as `t → ∞` for any observables on an irreducible
stationary Markov chain. -/
theorem tendsto_covariance_ctmcProcess_of_isIrreducible [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ : π ᵥ* Q = 0) (f g : S → ℝ) :
    Tendsto (fun t : ℝ ↦
      cov[fun ω ↦ f (ctmcProcess 0 ω), fun ω ↦ g (ctmcProcess t ω); ctmcPathMeasure Q π])
      atTop (𝓝 0) := by
  have hcov : ∀ᶠ t : ℝ in atTop,
      cov[fun ω ↦ f (ctmcProcess 0 ω), fun ω ↦ g (ctmcProcess t ω); ctmcPathMeasure Q π] =
        (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * g y) -
          (∑ x : S, π x * f x) * (∑ y : S, π y * g y) :=
    (eventually_ge_atTop 0).mono fun t ht ↦ covariance_ctmcProcess hQ hπ_prob hπ f g ht
  have hlim : Tendsto (fun t : ℝ ↦
      (∑ x : S, ∑ y : S, π x * f x * NormedSpace.exp (t • Q) x y * g y) -
        (∑ x : S, π x * f x) * (∑ y : S, π y * g y)) atTop
      (𝓝 ((∑ x : S, ∑ y : S, π x * f x * π y * g y) -
        (∑ x : S, π x * f x) * (∑ y : S, π y * g y))) :=
    (tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦
      ((tendsto_const_nhds.mul (tendsto_exp_smul_of_isIrreducible hQ hIrr hπ_prob hπ x y)).mul
        tendsto_const_nhds)).sub tendsto_const_nhds
  have hzero : (∑ x : S, ∑ y : S, π x * f x * π y * g y) -
      (∑ x : S, π x * f x) * (∑ y : S, π y * g y) = 0 := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsum : ∀ x : S, ∑ y : S, π x * f x * π y * g y = ∑ y : S, π x * f x * (π y * g y) :=
      fun x ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hsum, sub_self]
  rw [hzero] at hlim
  exact hlim.congr' (EventuallyEq.symm hcov)

end

end StationaryChainProperties

end Papers.arxiv_2609_25084
