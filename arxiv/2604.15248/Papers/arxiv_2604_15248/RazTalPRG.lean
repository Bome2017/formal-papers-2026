module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15248.RazTalWalk
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-2 Pseudorandomness of the Raz–Tal Distribution

This module proves the unconditional Chattopadhyay–Hatami–Lovett–Tal / Raz–Tal level-2
pseudorandomness theorem for the Raz–Tal distribution `D_n` (`razTalDist n`): for every
`[0, 1]`-valued function `p : (BitString (n + 1) → Bool) → ℝ` whose level-2 Fourier growth is
uniformly bounded by `L` under all restrictions (`∀ ρ, fourierGrowth 2 (restrictFun p ρ) ≤ L`),

`|𝔼_{(f,g) ~ D_n}[p(f, g)] - 𝔼_{(f,g) ~ U_n}[p(f, g)]| ≤ 4 L ε² / √(2^n) + 8 · 2^n · exp(-3 n)`

where `ε² = rtVar n = 1 / (24 n)` (`abs_expectRazTal_sub_expectUniform_le`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped BigOperators NNReal ENNReal

/-! ## Stopped Gaussian Walk and Level-2 Pseudorandomness Theorem -/

/-- Stopped `t`-step walk on `ℝ^{{0,1}^{n+1}}`: freezes immediately once any coordinate exceeds
`1 / 2` in absolute value. -/
private noncomputable def walkStep {n t : ℕ} (ω : Fin t → BitString n → ℝ) :
    ℕ → (BitString (n + 1) → ℝ)
  | 0 => 0
  | k + 1 =>
    if hk : k < t then
      if ∀ bx, |walkStep ω k bx| ≤ 1 / 2 then
        walkStep ω k + rtJointVec (ω ⟨k, hk⟩)
      else
        walkStep ω k
    else
      walkStep ω k

private lemma walkStep_congr {n t : ℕ} {ω₁ ω₂ : Fin t → BitString n → ℝ} (k : ℕ)
    (h : ∀ j : Fin t, j.1 < k → ω₁ j = ω₂ j) :
    walkStep ω₁ k = walkStep ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    simp only [walkStep, hprev]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rfl
    · rfl

private lemma measurable_walkStep {n t : ℕ} (k : ℕ) :
    Measurable (fun ω : Fin t → BitString n → ℝ ↦ walkStep ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [walkStep]
    by_cases hk : k < t
    · simp only [hk, ↓reduceDIte]
      have hset : MeasurableSet {ω : Fin t → BitString n → ℝ |
          ∀ bx : BitString (n + 1), |walkStep ω k bx| ≤ 1 / 2} := by
        have heq : {ω : Fin t → BitString n → ℝ | ∀ bx, |walkStep ω k bx| ≤ 1 / 2} =
            ⋂ bx : BitString (n + 1), {ω | |walkStep ω k bx| ≤ 1 / 2} := by
          ext ω; simp
        rw [heq]
        exact MeasurableSet.iInter fun bx ↦
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply bx).comp ih))
            measurable_const
      have hadd : Measurable (fun ω : Fin t → BitString n → ℝ ↦
          walkStep ω k + rtJointVec (ω ⟨k, hk⟩)) :=
        ih.add (continuous_rtJointVec.measurable.comp (measurable_pi_apply (⟨k, hk⟩ : Fin t)))
      exact Measurable.ite hset hadd ih
    · simp only [hk, ↓reduceDIte]
      exact ih

private lemma abs_walkStep_le {n t : ℕ} (ω : Fin t → BitString n → ℝ) (k : ℕ)
    (bx : BitString (n + 1)) :
    |walkStep ω k bx| ≤ 1 / 2 + ∑ j : Fin t, |rtJointVec (ω j) bx| := by
  induction k with
  | zero =>
    simp only [walkStep, Pi.zero_apply, abs_zero]
    have hnn : 0 ≤ ∑ j : Fin t, |rtJointVec (ω j) bx| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  | succ k ih =>
    simp only [walkStep]
    split_ifs with hk hle
    · simp only [Pi.add_apply]
      have h1 : |walkStep ω k bx + rtJointVec (ω ⟨k, hk⟩) bx| ≤
          |walkStep ω k bx| + |rtJointVec (ω ⟨k, hk⟩) bx| := abs_add_le _ _
      have h2 : |walkStep ω k bx| ≤ 1 / 2 := hle bx
      have h3 : |rtJointVec (ω ⟨k, hk⟩) bx| ≤ ∑ j : Fin t, |rtJointVec (ω j) bx| :=
        Finset.single_le_sum (f := fun j : Fin t ↦ |rtJointVec (ω j) bx|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin t))
      linarith
    · exact ih
    · exact ih

private lemma sum_pow_le_card_pow_sum {α : Type*} (s : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) {m : ℕ} (hm : 1 ≤ m) :
    (∑ a ∈ s, f a) ^ m ≤ (s.card : ℝ) ^ m * ∑ a ∈ s, f a ^ m := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s f hs
    have hsum : ∑ a ∈ s, f a ≤ (s.card : ℝ) * f a₀ := by
      calc ∑ a ∈ s, f a ≤ ∑ _a ∈ s, f a₀ := Finset.sum_le_sum fun a ha ↦ hmax a ha
        _ = (s.card : ℝ) * f a₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ a ∈ s, f a) ^ m
        ≤ ((s.card : ℝ) * f a₀) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg hf) hsum m
      _ = (s.card : ℝ) ^ m * f a₀ ^ m := mul_pow _ _ _
      _ ≤ (s.card : ℝ) ^ m * ∑ a ∈ s, f a ^ m :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun a ↦ f a ^ m)
              (fun a ha ↦ pow_nonneg (hf a ha) m) ha₀) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    cases m with
    | zero => omega
    | succ m => simp

private lemma hasLaw_eval_rtJointVec_pi (n t : ℕ) (v : ℝ≥0)
    (j : Fin t) (bx : BitString (n + 1)) :
    HasLaw (fun ω : Fin t → BitString n → ℝ ↦ rtJointVec (ω j) bx) (gaussianReal 0 v)
      (Measure.pi fun _ : Fin t ↦ gaussianVec n v) := by
  have hm_ev : Measurable (fun ω : Fin t → BitString n → ℝ ↦ ω j) := measurable_pi_apply j
  have hm_c : Measurable (fun X : BitString n → ℝ ↦ rtJointVec X bx) :=
    ((continuous_apply bx).comp continuous_rtJointVec).measurable
  refine ⟨(hm_c.comp hm_ev).aemeasurable, ?_⟩
  rw [show (fun ω : Fin t → BitString n → ℝ ↦ rtJointVec (ω j) bx) =
      (fun X ↦ rtJointVec X bx) ∘ (fun ω ↦ ω j) from rfl,
    ← Measure.map_map hm_c hm_ev,
    (measurePreserving_eval (fun _ : Fin t ↦ gaussianVec n v) j).map_eq]
  exact (hasLaw_rtJointVec_coord n v bx).map_eq

private lemma integrable_multilinearExt_walkStep (n t : ℕ) (v : ℝ≥0)
    (p : (BitString (n + 1) → Bool) → ℝ) (k : ℕ) :
    Integrable (fun ω : Fin t → BitString n → ℝ ↦ multilinearExt p (walkStep ω k))
      (Measure.pi fun _ : Fin t ↦ gaussianVec n v) := by
  let P := Measure.pi fun _ : Fin t ↦ gaussianVec n v
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  let M : ℕ := 2 * 2 ^ n
  have hM1 : 1 ≤ M := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  let R : (Fin t → BitString n → ℝ) → ℝ := fun ω ↦
    1 + ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx|
  let dom : (Fin t → BitString n → ℝ) → ℝ := fun ω ↦
    fourierL1 p * ((2 : ℝ) ^ M * (1 + ((t : ℝ) * (M : ℝ)) ^ M *
      ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx| ^ M))
  have hdom_int : Integrable dom P := by
    have hsum_int : Integrable (fun ω ↦
        ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx| ^ M) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun bx _ ↦
        integrable_abs_pow_of_hasLaw_gaussianReal (hasLaw_eval_rtJointVec_pi n t v j bx) M
    exact (((integrable_const (1 : ℝ)).add (hsum_int.const_mul _)).const_mul _).const_mul _
  refine hdom_int.mono'
    ((continuous_multilinearExt (p := p)).measurable.comp
      (measurable_walkStep k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hR1 : 1 ≤ R ω := by
    dsimp only [R]
    have hnn : 0 ≤ ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hwalk_le_R : ∀ bx : BitString (n + 1), |walkStep ω k bx| ≤ R ω := by
    intro bx
    calc |walkStep ω k bx|
        ≤ 1 / 2 + ∑ j : Fin t, |rtJointVec (ω j) bx| := abs_walkStep_le ω k bx
      _ ≤ 1 + ∑ j : Fin t, ∑ bx' : BitString (n + 1), |rtJointVec (ω j) bx'| := by
          have hle : ∑ j : Fin t, |rtJointVec (ω j) bx| ≤
              ∑ j : Fin t, ∑ bx' : BitString (n + 1), |rtJointVec (ω j) bx'| :=
            Finset.sum_le_sum fun j _ ↦
              Finset.single_le_sum (f := fun bx' : BitString (n + 1) ↦ |rtJointVec (ω j) bx'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ bx)
          linarith
  have hmulti : |multilinearExt p (walkStep ω k)| ≤ fourierL1 p * (R ω) ^ M := by
    rw [multilinearExt_eq_sum, fourierL1_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hcard : S.card ≤ M := by
      calc S.card ≤ Fintype.card (BitString (n + 1)) := Finset.card_le_univ S
        _ = 2 ^ (n + 1) := by simp
        _ = M := by simp [M, pow_succ, mul_comm]
    calc ∏ bx ∈ S, |walkStep ω k bx|
        ≤ ∏ _bx ∈ S, R ω :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun bx _ ↦ hwalk_le_R bx)
      _ = (R ω) ^ S.card := Finset.prod_const _
      _ ≤ (R ω) ^ M := pow_le_pow_right₀ hR1 hcard
  have hRM : (R ω) ^ M ≤ (2 : ℝ) ^ M * (1 + ((t : ℝ) * (M : ℝ)) ^ M *
      ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx| ^ M) := by
    let Ssum := ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx|
    have hSnn : 0 ≤ Ssum :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hadd : (1 + Ssum) ^ M ≤ (2 : ℝ) ^ M * (1 + Ssum ^ M) := by
      have hmax : 1 + Ssum ≤ 2 * max 1 Ssum := by
        linarith [le_max_left 1 Ssum, le_max_right 1 Ssum]
      calc (1 + Ssum) ^ M ≤ (2 * max 1 Ssum) ^ M :=
            pow_le_pow_left₀ (by linarith) hmax M
        _ = (2 : ℝ) ^ M * (max 1 Ssum) ^ M := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ M * (1 + Ssum ^ M) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 Ssum with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hSnn M]
    have hSsum_pow : Ssum ^ M ≤ ((t : ℝ) * (M : ℝ)) ^ M *
        ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx| ^ M := by
      have hbound := sum_pow_le_card_pow_sum
        (Finset.univ : Finset (Fin t × BitString (n + 1)))
        (fun p : Fin t × BitString (n + 1) ↦ |rtJointVec (ω p.1) p.2|)
        (fun _ _ ↦ abs_nonneg _) hM1
      have hcard : ((Finset.univ : Finset (Fin t × BitString (n + 1))).card : ℝ) =
          (t : ℝ) * (M : ℝ) := by
        simp [M, pow_succ, mul_comm]
      rw [hcard] at hbound
      simpa only [Ssum, Fintype.sum_prod_type] using hbound
    calc (R ω) ^ M = (1 + Ssum) ^ M := rfl
      _ ≤ (2 : ℝ) ^ M * (1 + Ssum ^ M) := hadd
      _ ≤ (2 : ℝ) ^ M * (1 + ((t : ℝ) * (M : ℝ)) ^ M *
            ∑ j : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω j) bx| ^ M) := by
          gcongr
  exact hmulti.trans (mul_le_mul_of_nonneg_left hRM (by
    rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma walkStep_eq_partialSum_of_good {n t : ℕ} {ω : Fin t → BitString n → ℝ}
    (hgood : ∀ k ≤ t, ∀ bx : BitString (n + 1), |coordPartialSum bx k ω| ≤ 1 / 2)
    {k : ℕ} (hk : k ≤ t) :
    ∀ bx : BitString (n + 1), walkStep ω k bx = coordPartialSum bx k ω := by
  induction k with
  | zero =>
    intro bx
    simp [walkStep, coordPartialSum_apply]
  | succ k ih =>
    have hk' : k < t := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hk')
    have hle : ∀ bx : BitString (n + 1), |walkStep ω k bx| ≤ 1 / 2 := fun bx ↦ by
      rw [hprev bx]
      exact hgood k (Nat.le_of_lt hk') bx
    intro bx
    have hws : walkStep ω (k + 1) = walkStep ω k + rtJointVec (ω ⟨k, hk'⟩) := by
      simp only [walkStep, hk', ↓reduceDIte]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
    rw [hws, Pi.add_apply, hprev bx]
    rw [coordPartialSum_apply, coordPartialSum_apply]
    have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter (fun j : Fin t ↦ j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk'⟩ : Fin t) ∉ Finset.univ.filter (fun j : Fin t ↦ j.1 < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private lemma walkStep_exceed_one_exists_jump {n t : ℕ} {ω : Fin t → BitString n → ℝ}
    {bx₀ : BitString (n + 1)} (hgt : 1 < |walkStep ω t bx₀|) :
    ∃ k : Fin t,
      (∀ bx : BitString (n + 1), |walkStep ω t bx| ≤ 1 / 2 + |rtJointVec (ω k) bx|) ∧
      1 / 2 < |rtJointVec (ω k) bx₀| := by
  classical
  have hex : ∃ m : ℕ, ∃ bx : BitString (n + 1), 1 / 2 < |walkStep ω m bx| :=
    ⟨t, bx₀, by linarith⟩
  let m₀ := Nat.find hex
  have hm₀ : ∃ bx, 1 / 2 < |walkStep ω m₀ bx| := Nat.find_spec hex
  have hm₀_le : m₀ ≤ t := Nat.find_min' hex ⟨bx₀, by linarith⟩
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀
    obtain ⟨bx, hbx⟩ := hm₀
    simp only [walkStep, Pi.zero_apply, abs_zero] at hbx
    linarith
  have hprev_le : ∀ bx : BitString (n + 1), |walkStep ω (m₀ - 1) bx| ≤ 1 / 2 := by
    intro bx
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (Nat.sub_lt hm₀_pos Nat.one_pos) ⟨bx, hlt⟩
  have hfreeze : ∀ r : ℕ, m₀ ≤ r → walkStep ω r = walkStep ω m₀ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ r hr ih =>
      simp only [walkStep, ih]
      split_ifs with hrt hle
      · exfalso
        obtain ⟨bx, hbx⟩ := hm₀
        linarith [hle bx]
      · rfl
      · rfl
  have hwt : walkStep ω t = walkStep ω m₀ := hfreeze t hm₀_le
  have hlt_t : m₀ - 1 < t := by omega
  let k : Fin t := ⟨m₀ - 1, hlt_t⟩
  have hstep : walkStep ω m₀ = walkStep ω (m₀ - 1) + rtJointVec (ω k) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm₀_pos]
    simp only [walkStep, hlt_t, ↓reduceDIte]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hprev_le h
  refine ⟨k, fun bx ↦ ?_, ?_⟩
  · rw [hwt, hstep, Pi.add_apply]
    have h1 := abs_add_le (walkStep ω (m₀ - 1) bx) (rtJointVec (ω k) bx)
    linarith [hprev_le bx]
  · have h0 : |walkStep ω t bx₀| ≤ 1 / 2 + |rtJointVec (ω k) bx₀| := by
      rw [hwt, hstep, Pi.add_apply]
      have h1 := abs_add_le (walkStep ω (m₀ - 1) bx₀) (rtJointVec (ω k) bx₀)
      linarith [hprev_le bx₀]
    linarith

/-- One-step integral bound for a single increment of `walkStep` on `u` with
`∀ bx, |u bx| ≤ 1 / 2`. -/
private lemma abs_integral_multilinearExt_step_le {n : ℕ} (v : ℝ≥0) (hv1 : (v : ℝ) ≤ 1)
    {p : (BitString (n + 1) → Bool) → ℝ}
    {u : BitString (n + 1) → ℝ} (hu : ∀ bx, |u bx| ≤ 1 / 2)
    {L : ℝ} (hL : ∀ ρ : Restriction (BitString (n + 1)),
      fourierGrowth 2 (restrictFun p ρ) ≤ L) :
    |∫ X, (multilinearExt p (u + rtJointVec X) - multilinearExt p u) ∂gaussianVec n v| ≤
      4 * L * (v : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
        (Real.sqrt (v : ℝ)) ^ 3 *
          (fourierL1 p * ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 3 ≤ S.card),
            (S.card : ℝ) * ∫ z, |z| ^ S.card ∂gaussianReal 0 1) := by
  let μ := gaussianVec n v
  have hexp : ∀ X : BitString n → ℝ,
      multilinearExt p (u + rtJointVec X) - multilinearExt p u =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S ≠ ∅),
          multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx := by
    intro X
    rw [multilinearExt_add]
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun S : Finset (BitString (n + 1)) ↦
        multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx)
      (Finset.mem_univ ∅)).symm
    have hfilt : Finset.univ.erase (∅ : Finset (BitString (n + 1))) =
        Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S ≠ ∅) := by
      ext S; simp [Finset.mem_erase]
    rw [hsplit, hfilt, multilinearDeriv_empty, Finset.prod_empty, mul_one, add_sub_cancel_left]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun S _ ↦ (integrable_prod_rtJointVec n v S).const_mul _]
  have hsplit_card :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S ≠ ∅),
          ∫ X, multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx ∂μ =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S.card = 2),
          ∫ X, multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx ∂μ) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 3 ≤ S.card),
          ∫ X, multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx ∂μ) := by
    let F : Finset (BitString (n + 1)) → ℝ := fun S ↦
      ∫ X, multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx ∂μ
    have hcard1 : ∀ S : Finset (BitString (n + 1)), S.card = 1 → F S = 0 := by
      intro S hS1
      obtain ⟨bx, rfl⟩ := Finset.card_eq_one.mp hS1
      dsimp only [F]
      simp_rw [Finset.prod_singleton]
      rw [integral_const_mul, integral_rtJointVec_eq_zero, mul_zero]
    have hpart1 :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S ≠ ∅), F S =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 2 ≤ S.card), F S := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS ⊢
        refine ⟨Finset.mem_univ S, ?_⟩
        intro hemp; rw [hemp] at hS; simp at hS
      · intro S hS hnot2
        rw [Finset.mem_filter] at hS hnot2
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS.2)
        have hlt2 : S.card < 2 := by
          by_contra hge
          exact hnot2 ⟨Finset.mem_univ S, not_lt.mp hge⟩
        exact hcard1 S (by omega)
    rw [hpart1]
    have hdisj : Disjoint
        (Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S.card = 2))
        (Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 3 ≤ S.card)) := by
      rw [Finset.disjoint_filter]
      intro S _ h2 h3; omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [hsplit_card]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S.card = 2),
            |∫ X, multilinearDeriv p S u * ∏ bx ∈ S, rtJointVec X bx ∂μ|
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S.card = 2),
            |multilinearDeriv p S u| * ((v : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rw [integral_const_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          obtain ⟨bx₁, bx₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
          simpa [Finset.prod_pair hne] using abs_integral_mul_rtJointVec_le n v hne
      _ = (∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ S.card = 2),
            |multilinearDeriv p S u|) * ((v : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) := by
          rw [← Finset.sum_mul]
      _ ≤ ((2 : ℝ) ^ 2 * L) * ((v : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) := by
          refine mul_le_mul_of_nonneg_right (sum_abs_multilinearDeriv_le p 2 hu hL) (by positivity)
      _ = 4 * L * (v : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu1 : ∀ bx, |u bx| ≤ 1 := fun bx ↦ (hu bx).trans (by norm_num)
    have hsq1 : Real.sqrt (v : ℝ) ≤ 1 := by
      calc Real.sqrt (v : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hv1
        _ = 1 := Real.sqrt_one
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hS3 : 3 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [integral_const_mul, abs_mul]
    have hpow : (Real.sqrt (v : ℝ)) ^ S.card ≤ (Real.sqrt (v : ℝ)) ^ 3 :=
      pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsq1 hS3
    have hint_nn : 0 ≤ ∫ z, |z| ^ S.card ∂gaussianReal 0 1 :=
      integral_nonneg fun z ↦ by positivity
    calc |multilinearDeriv p S u| * |∫ X, ∏ bx ∈ S, rtJointVec X bx ∂μ|
        ≤ fourierL1 p * ((S.card : ℝ) * (Real.sqrt (v : ℝ)) ^ S.card *
            ∫ z, |z| ^ S.card ∂gaussianReal 0 1) :=
          mul_le_mul (abs_multilinearDeriv_le_fourierL1 p S hu1)
            (abs_integral_prod_rtJointVec_le n v hSne) (abs_nonneg _)
            (by rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ fourierL1 p * ((S.card : ℝ) * (Real.sqrt (v : ℝ)) ^ 3 *
            ∫ z, |z| ^ S.card ∂gaussianReal 0 1) := by
          gcongr
          rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      _ = (Real.sqrt (v : ℝ)) ^ 3 *
            (fourierL1 p * ((S.card : ℝ) * ∫ z, |z| ^ S.card ∂gaussianReal 0 1)) := by ring

private lemma walkStep_telescope_le {n m : ℕ} {vt : ℝ≥0}
    (hvt_le1 : (vt : ℝ) ≤ 1)
    {p : (BitString (n + 1) → Bool) → ℝ}
    {L : ℝ} (hL : ∀ ρ : Restriction (BitString (n + 1)),
      fourierGrowth 2 (restrictFun p ρ) ≤ L) :
    let t : ℕ := m + 1
    let P := Measure.pi fun _ : Fin t ↦ gaussianVec n vt
    let C_high : ℝ :=
      fourierL1 p * ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 3 ≤ S.card),
        (S.card : ℝ) * ∫ z, |z| ^ S.card ∂gaussianReal 0 1
    |∫ ω, multilinearExt p (walkStep ω t) ∂P - expectUniform n p| ≤
      (t : ℝ) * (4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) +
        (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ 3 * C_high := by
  dsimp only
  let t : ℕ := m + 1
  let P := Measure.pi fun _ : Fin t ↦ gaussianVec n vt
  let C_high : ℝ :=
    fourierL1 p * ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 3 ≤ S.card),
      (S.card : ℝ) * ∫ z, |z| ^ S.card ∂gaussianReal 0 1
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hU_P : expectUniform n p = ∫ ω, multilinearExt p (walkStep ω 0) ∂P := by
    have h0 : ∀ ω : Fin t → BitString n → ℝ,
        multilinearExt p (walkStep ω 0) = expectUniform n p := by
      intro ω
      unfold walkStep
      rw [multilinearExt_eq_sum, expectUniform_eq_fourierCoeff]
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S _ hS
        obtain ⟨bx, hbx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        rw [Finset.prod_eq_zero hbx (by simp), mul_zero]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    simp_rw [h0]
    simp
  rw [hU_P]
  have hdiff_sum :
      ∫ ω, multilinearExt p (walkStep ω t) ∂P - ∫ ω, multilinearExt p (walkStep ω 0) ∂P =
        ∑ k : Fin t, ∫ ω, (multilinearExt p (walkStep ω (k.1 + 1)) -
          multilinearExt p (walkStep ω k.1)) ∂P := by
    have h1 : ∀ k : Fin t,
        ∫ ω, (multilinearExt p (walkStep ω (k.1 + 1)) -
          multilinearExt p (walkStep ω k.1)) ∂P =
          ∫ ω, multilinearExt p (walkStep ω (k.1 + 1)) ∂P -
            ∫ ω, multilinearExt p (walkStep ω k.1) ∂P := fun k ↦
      integral_sub (integrable_multilinearExt_walkStep n t vt p (k.1 + 1))
        (integrable_multilinearExt_walkStep n t vt p k.1)
    simp_rw [h1]
    have hfin : ∑ k : Fin t, (∫ ω, multilinearExt p (walkStep ω (k.1 + 1)) ∂P -
        ∫ ω, multilinearExt p (walkStep ω k.1) ∂P) =
        ∑ k ∈ Finset.range t, (∫ ω, multilinearExt p (walkStep ω (k + 1)) ∂P -
          ∫ ω, multilinearExt p (walkStep ω k) ∂P) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, multilinearExt p (walkStep ω (k + 1)) ∂P -
        ∫ ω, multilinearExt p (walkStep ω k) ∂P) t
    rw [hfin, Finset.sum_range_sub (fun k ↦ ∫ ω, multilinearExt p (walkStep ω k) ∂P) t]
  rw [hdiff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_step : ∀ k : Fin t,
      |∫ ω, (multilinearExt p (walkStep ω (k.1 + 1)) -
          multilinearExt p (walkStep ω k.1)) ∂P| ≤
        4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
          (Real.sqrt (vt : ℝ)) ^ 3 * C_high := by
    intro k
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ BitString n → ℝ) k
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianVec n vt) k
    let Q := Measure.pi fun _ : Fin m ↦ gaussianVec n vt
    have : IsProbabilityMeasure Q := by unfold Q; infer_instance
    let g : (BitString n → ℝ) × (Fin m → BitString n → ℝ) → ℝ := fun z ↦
      multilinearExt p (walkStep (e.symm z) (k.1 + 1)) -
        multilinearExt p (walkStep (e.symm z) k.1)
    have hcomp : (fun ω : Fin t → BitString n → ℝ ↦
        multilinearExt p (walkStep ω (k.1 + 1)) - multilinearExt p (walkStep ω k.1)) =
        g ∘ e := by
      funext ω
      simp [g]
    have hg_int : Integrable g ((gaussianVec n vt).prod Q) := by
      have hintP : Integrable (g ∘ e) P := by
        rw [← hcomp]
        exact (integrable_multilinearExt_walkStep n t vt p (k.1 + 1)).sub
          (integrable_multilinearExt_walkStep n t vt p k.1)
      have hme : Measurable g :=
        ((continuous_multilinearExt (p := p)).measurable.comp
          ((measurable_walkStep (k.1 + 1)).comp e.symm.measurable)).sub
          ((continuous_multilinearExt (p := p)).measurable.comp
            ((measurable_walkStep k.1).comp e.symm.measurable))
      have hmap : P.map e = (gaussianVec n vt).prod Q := hmp.map_eq
      rw [← hmap]
      exact (integrable_map_measure hme.aestronglyMeasurable e.measurable.aemeasurable).mpr hintP
    have hint_eq : ∫ ω, (multilinearExt p (walkStep ω (k.1 + 1)) -
        multilinearExt p (walkStep ω k.1)) ∂P =
        ∫ z, g z ∂(gaussianVec n vt).prod Q := by
      rw [hcomp]
      exact hmp.integral_comp' (g := g)
    rw [hint_eq, integral_prod_symm g hg_int]
    have hnorm : |∫ ω', ∫ X, g (X, ω') ∂gaussianVec n vt ∂Q| ≤
        ∫ ω', |∫ X, g (X, ω') ∂gaussianVec n vt| ∂Q := by
      have h := norm_integral_le_integral_norm (μ := Q)
        (fun ω' ↦ ∫ X, g (X, ω') ∂gaussianVec n vt)
      simpa only [Real.norm_eq_abs] using h
    refine hnorm.trans ?_
    have hinner : ∀ ω' : Fin m → BitString n → ℝ,
        |∫ X, g (X, ω') ∂gaussianVec n vt| ≤
          4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
            (Real.sqrt (vt : ℝ)) ^ 3 * C_high := by
      intro ω'
      let u : BitString (n + 1) → ℝ := walkStep (e.symm (0, ω')) k.1
      have hu_eq : ∀ X : BitString n → ℝ, walkStep (e.symm (X, ω')) k.1 = u := by
        intro X
        refine walkStep_congr k.1 fun j hj ↦ ?_
        have hne : j ≠ k := by intro h; rw [h] at hj; omega
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
        simp [e]
      have hXk : ∀ X : BitString n → ℝ, e.symm (X, ω') k = X := by
        intro X
        simp [e]
      have hstep_eq : ∀ X : BitString n → ℝ,
          g (X, ω') = if ∀ bx, |u bx| ≤ 1 / 2 then
            multilinearExt p (u + rtJointVec X) - multilinearExt p u else 0 := by
        intro X
        dsimp only [g]
        have hklt : k.1 < m + 1 := k.isLt
        have hfin : (⟨k.1, hklt⟩ : Fin (m + 1)) = k := Fin.ext rfl
        conv_lhs => rw [walkStep]
        simp only [hklt, ↓reduceDIte, hu_eq X, hfin, hXk X]
        split_ifs <;> ring
      simp_rw [hstep_eq]
      by_cases hu : ∀ bx, |u bx| ≤ 1 / 2
      · have hfn : (fun X : BitString n → ℝ ↦
            if ∀ bx, |u bx| ≤ 1 / 2 then
              multilinearExt p (u + rtJointVec X) - multilinearExt p u
            else 0) = fun X ↦ multilinearExt p (u + rtJointVec X) - multilinearExt p u :=
          funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
        rw [hfn]
        exact abs_integral_multilinearExt_step_le vt hvt_le1 hu hL
      · have hfn : (fun X : BitString n → ℝ ↦
            if ∀ bx, |u bx| ≤ 1 / 2 then
              multilinearExt p (u + rtJointVec X) - multilinearExt p u
            else 0) = fun _ ↦ (0 : ℝ) :=
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu
        rw [hfn, integral_zero, abs_zero]
        have hLnn : 0 ≤ L := by
          have h0 := hL (fun _ ↦ none)
          have hgnn : 0 ≤ fourierGrowth 2 (restrictFun p (fun _ ↦ none)) := by
            rw [fourierGrowth_eq_sum]
            exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          exact hgnn.trans h0
        have hChnn : 0 ≤ C_high := by
          refine mul_nonneg (by
            rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
          exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (integral_nonneg fun z ↦ by positivity)
        positivity
    calc ∫ ω', |∫ X, g (X, ω') ∂gaussianVec n vt| ∂Q
        ≤ ∫ _ω', (4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
            (Real.sqrt (vt : ℝ)) ^ 3 * C_high) ∂Q := by
          refine integral_mono ?_ (integrable_const _) hinner
          exact (hg_int.integral_prod_right).abs
      _ = 4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
            (Real.sqrt (vt : ℝ)) ^ 3 * C_high := by simp
  calc ∑ k : Fin t, |∫ ω, (multilinearExt p (walkStep ω (k.1 + 1)) -
          multilinearExt p (walkStep ω k.1)) ∂P|
      ≤ ∑ _k : Fin t, (4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
          (Real.sqrt (vt : ℝ)) ^ 3 * C_high) := Finset.sum_le_sum fun k _ ↦ hper_step k
    _ = (t : ℝ) * (4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) +
          (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ 3 * C_high := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma expectRazTal_sub_walkStep_le {n m : ℕ} (hn : 1 ≤ n) {vt : ℝ≥0}
    (htv_eq : (m + 1) • vt = rtVar n)
    {p : (BitString (n + 1) → Bool) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) :
    let t : ℕ := m + 1
    let P := Measure.pi fun _ : Fin t ↦ gaussianVec n vt
    let E : ℕ := 2 * 2 ^ n + 4
    let C_tail : ℝ :=
      (1 + fourierL1 p) * (2 : ℝ) ^ E * (2 * (2 : ℝ) ^ n) *
        ∫ z, |z| ^ E ∂gaussianReal 0 1
    |expectRazTal n p - ∫ ω, multilinearExt p (walkStep ω t) ∂P| ≤
      8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) +
        C_tail * ((t : ℝ) * (Real.sqrt (vt : ℝ)) ^ E) := by
  dsimp only
  let t : ℕ := m + 1
  let P := Measure.pi fun _ : Fin t ↦ gaussianVec n vt
  let E : ℕ := 2 * 2 ^ n + 4
  let C_tail : ℝ :=
    (1 + fourierL1 p) * (2 : ℝ) ^ E * (2 * (2 : ℝ) ^ n) *
      ∫ z, |z| ^ E ∂gaussianReal 0 1
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hrt_coe : ((rtVar n : ℝ≥0) : ℝ) = (24 * (n : ℝ))⁻¹ := rfl
  have hRT_P : expectRazTal n p =
      ∫ ω, multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) ∂P := by
    rw [expectRazTal_eq_integral, ← htv_eq, ← map_sum_gaussianVec n t vt]
    have hm_sum : Measurable (fun ω : Fin t → BitString n → ℝ ↦ fun x ↦ ∑ j : Fin t, ω j x) :=
      Measurable.of_eval fun x ↦
        Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply x).comp (measurable_pi_apply j)
    have hcont_f : Continuous (fun X : BitString n → ℝ ↦
        multilinearExt p (trncVec (rtJointVec X))) :=
      (continuous_multilinearExt (p := p)).comp
        ((continuous_pi fun bx ↦ continuous_trnc.comp (continuous_apply bx)).comp
          continuous_rtJointVec)
    rw [integral_map hm_sum.aemeasurable hcont_f.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    apply congrArg (multilinearExt p)
    apply congrArg trncVec
    funext bx
    rw [rtJointVec_sum, coordPartialSum_apply]
    have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < t) = Finset.univ := by
      ext j; simp
    rw [hfilt]
  rw [hRT_P]
  have htrnc_int : Integrable (fun ω ↦
      multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω))) P := by
    have hcont : Continuous (fun ω : Fin t → BitString n → ℝ ↦
        multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω))) :=
      (continuous_multilinearExt (p := p)).comp
        (continuous_pi fun bx ↦ continuous_trnc.comp (continuous_coordPartialSum bx t))
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmem := multilinearExt_mem_Icc hp0 hp1
      (z := trncVec (fun bx ↦ coordPartialSum bx t ω)) (fun bx ↦ abs_trnc_le_one _)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hmem.1], hmem.2⟩
  rw [← integral_sub htrnc_int (integrable_multilinearExt_walkStep n t vt p t)]
  have hnorm : |∫ ω, (multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
        multilinearExt p (walkStep ω t)) ∂P| ≤
      ∫ ω, |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
        multilinearExt p (walkStep ω t)| ∂P := by
    have h := norm_integral_le_integral_norm (μ := P)
      (fun ω ↦ multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
        multilinearExt p (walkStep ω t))
    simpa only [Real.norm_eq_abs] using h
  refine hnorm.trans ?_
  let bad : Set (Fin t → BitString n → ℝ) :=
    {ω | ∃ k ≤ t, ∃ bx : BitString (n + 1), 1 / 2 < |coordPartialSum bx k ω|}
  have hmeas_bad : MeasurableSet bad := by
    have heq : bad = ⋃ k : Fin (t + 1), ⋃ bx : BitString (n + 1),
        {ω | 1 / 2 < |coordPartialSum bx k.1 ω|} := by
      ext ω; simp only [bad, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨k, hk, bx, h⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, bx, h⟩,
        fun ⟨k, bx, h⟩ ↦ ⟨k.1, Nat.le_of_lt_succ k.isLt, bx, h⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun bx ↦
      measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_coordPartialSum bx k.1)).measurable
  let tailFun : (Fin t → BitString n → ℝ) → ℝ := fun ω ↦
    (1 + fourierL1 p) * (2 : ℝ) ^ E *
      ∑ k : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω k) bx| ^ E
  have hpt : ∀ ω : Fin t → BitString n → ℝ,
      |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
        multilinearExt p (walkStep ω t)| ≤
        bad.indicator (fun _ ↦ (1 : ℝ)) ω + tailFun ω := by
    intro ω
    have htail_nn : 0 ≤ tailFun ω := by
      dsimp only [tailFun]
      have hfnn : 0 ≤ fourierL1 p := by
        rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    by_cases hbad : ω ∈ bad
    · rw [Set.indicator_of_mem hbad]
      by_cases hw1 : ∀ bx : BitString (n + 1), |walkStep ω t bx| ≤ 1
      · have h1 := multilinearExt_mem_Icc hp0 hp1
          (z := trncVec (fun bx ↦ coordPartialSum bx t ω)) (fun bx ↦ abs_trnc_le_one _)
        have h2 := multilinearExt_mem_Icc hp0 hp1 (z := walkStep ω t) hw1
        have hdiff : |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
            multilinearExt p (walkStep ω t)| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        linarith
      · push Not at hw1
        obtain ⟨bx₀, hbx₀⟩ := hw1
        obtain ⟨k₀, hwk₀, hgt_half⟩ := walkStep_exceed_one_exists_jump hbx₀
        obtain ⟨bx_max, _, hmax⟩ := Finset.exists_max_image
          (Finset.univ : Finset (BitString (n + 1)))
          (fun bx ↦ |rtJointVec (ω k₀) bx|) Finset.univ_nonempty
        let Mval : ℝ := |rtJointVec (ω k₀) bx_max|
        have hMhalf : 1 / 2 < Mval := lt_of_lt_of_le hgt_half (hmax bx₀ (Finset.mem_univ bx₀))
        have h2M1 : 1 < 2 * Mval := by linarith
        have hw_le_2M : ∀ bx : BitString (n + 1), |walkStep ω t bx| ≤ 2 * Mval := fun bx ↦ by
          have h1 := hwk₀ bx
          have h2 := hmax bx (Finset.mem_univ bx)
          linarith
        have hmulti_w : |multilinearExt p (walkStep ω t)| ≤
            fourierL1 p * (2 * Mval) ^ E := by
          rw [multilinearExt_eq_sum, fourierL1_eq_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun S _ ↦ ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hcard : S.card ≤ E := by
            calc S.card ≤ Fintype.card (BitString (n + 1)) := Finset.card_le_univ S
              _ = 2 ^ (n + 1) := by simp
              _ ≤ E := by simp [E, pow_succ]; omega
          calc ∏ bx ∈ S, |walkStep ω t bx|
              ≤ ∏ _bx ∈ S, (2 * Mval) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun bx _ ↦ hw_le_2M bx)
            _ = (2 * Mval) ^ S.card := Finset.prod_const _
            _ ≤ (2 * Mval) ^ E := pow_le_pow_right₀ h2M1.le hcard
        have htrnc_le1 : |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω))| ≤ 1 := by
          have h1 := multilinearExt_mem_Icc hp0 hp1
            (z := trncVec (fun bx ↦ coordPartialSum bx t ω)) (fun bx ↦ abs_trnc_le_one _)
          rw [abs_le]; exact ⟨by linarith [h1.1], h1.2⟩
        have h1_le_pow : (1 : ℝ) ≤ (2 * Mval) ^ E := one_le_pow₀ h2M1.le
        have hM_in_sum : Mval ^ E ≤
            ∑ k : Fin t, ∑ bx : BitString (n + 1), |rtJointVec (ω k) bx| ^ E :=
          (Finset.single_le_sum (f := fun bx : BitString (n + 1) ↦ |rtJointVec (ω k₀) bx| ^ E)
            (fun _ _ ↦ by positivity) (Finset.mem_univ bx_max)).trans
            (Finset.single_le_sum
              (f := fun k : Fin t ↦ ∑ bx : BitString (n + 1), |rtJointVec (ω k) bx| ^ E)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ k₀))
        have hle_tail : |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
            multilinearExt p (walkStep ω t)| ≤ tailFun ω := by
          calc |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
                  multilinearExt p (walkStep ω t)|
              ≤ |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω))| +
                  |multilinearExt p (walkStep ω t)| := abs_sub _ _
            _ ≤ (2 * Mval) ^ E + fourierL1 p * (2 * Mval) ^ E := by linarith
            _ = (1 + fourierL1 p) * (2 : ℝ) ^ E * Mval ^ E := by rw [mul_pow]; ring
            _ ≤ tailFun ω := by
                dsimp only [tailFun]
                have hfnn : 0 ≤ fourierL1 p := by
                  rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                exact mul_le_mul_of_nonneg_left hM_in_sum (by positivity)
        linarith
    · have hgood : ∀ k ≤ t, ∀ bx : BitString (n + 1), |coordPartialSum bx k ω| ≤ 1 / 2 := by
        intro k hk bx
        by_contra hgt
        push Not at hgt
        exact hbad ⟨k, hk, bx, hgt⟩
      have heq_vec : trncVec (fun bx ↦ coordPartialSum bx t ω) = walkStep ω t := by
        funext bx
        rw [walkStep_eq_partialSum_of_good hgood le_rfl bx]
        exact trnc_eq_self_of_abs_le_one ((hgood t le_rfl bx).trans (by norm_num))
      rw [heq_vec, sub_self, abs_zero, Set.indicator_of_notMem hbad, zero_add]
      exact htail_nn
  have htail_int : Integrable tailFun P :=
    (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun bx _ ↦
      integrable_abs_pow_of_hasLaw_gaussianReal
        (hasLaw_eval_rtJointVec_pi n t vt k bx) E).const_mul _
  have hind_int : Integrable (bad.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hmeas_bad
  calc ∫ ω, |multilinearExt p (trncVec (fun bx ↦ coordPartialSum bx t ω)) -
          multilinearExt p (walkStep ω t)| ∂P
      ≤ ∫ ω, (bad.indicator (fun _ ↦ (1 : ℝ)) ω + tailFun ω) ∂P :=
        integral_mono
          (htrnc_int.sub (integrable_multilinearExt_walkStep n t vt p t)).abs
          (hind_int.add htail_int) hpt
    _ = P.real bad + ∫ ω, tailFun ω ∂P := by
        rw [integral_add hind_int htail_int, integral_indicator_const _ hmeas_bad,
          smul_eq_mul, mul_one]
    _ ≤ 8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) +
          C_tail * ((t : ℝ) * (Real.sqrt (vt : ℝ)) ^ E) := by
        refine add_le_add ?_ ?_
        · have hlev := levy_maximal_rtJointVec n t vt (lam := 1 / 2) (by norm_num)
          have hexp_eq : -(1 / 2 : ℝ) ^ 2 / (2 * ((t • vt : ℝ≥0) : ℝ)) = -(3 : ℝ) * (n : ℝ) := by
            rw [htv_eq, hrt_coe]
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp
            ring
          rw [hexp_eq] at hlev
          exact hlev
        · dsimp only [tailFun]
          rw [integral_const_mul,
            integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun bx _ ↦
              integrable_abs_pow_of_hasLaw_gaussianReal
                (hasLaw_eval_rtJointVec_pi n t vt k bx) E]
          have hinner : ∀ k : Fin t,
              ∫ ω, ∑ bx : BitString (n + 1), |rtJointVec (ω k) bx| ^ E
                ∂(Measure.pi fun _ : Fin t ↦ gaussianVec n vt) =
                (2 * (2 : ℝ) ^ n) * ((Real.sqrt (vt : ℝ)) ^ E *
                  ∫ z, |z| ^ E ∂gaussianReal 0 1) := by
            intro k
            rw [integral_finsetSum _ fun bx _ ↦
              integrable_abs_pow_of_hasLaw_gaussianReal
                (hasLaw_eval_rtJointVec_pi n t vt k bx) E]
            simp_rw [integral_abs_pow_of_hasLaw_gaussianReal
              (hasLaw_eval_rtJointVec_pi n t vt k _) E]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, pow_succ]
            push_cast
            ring
          change (1 + fourierL1 p) * (2 : ℝ) ^ E *
            ∑ k : Fin t, ∫ ω, ∑ bx : BitString (n + 1), |rtJointVec (ω k) bx| ^ E
              ∂(Measure.pi fun _ : Fin t ↦ gaussianVec n vt) ≤ _
          simp_rw [hinner]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [C_tail]
          exact le_of_eq (by ring)

/-- **Chattopadhyay–Hatami–Lovett–Tal / Raz–Tal Level-2 Pseudorandomness Theorem**:
for every `n ≥ 1` and every `[0, 1]`-valued function `p : (BitString (n + 1) → Bool) → ℝ` whose
level-2 Fourier growth is uniformly bounded by `L` under all restrictions,
`|𝔼_{D_n}[p] - 𝔼_{U_n}[p]| ≤ 4 L · rtVar n / √(2^n) + 8 · 2^n · exp(-3 n)`. -/
theorem abs_expectRazTal_sub_expectUniform_le {n : ℕ} (hn : 1 ≤ n)
    {p : (BitString (n + 1) → Bool) → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    {L : ℝ} (hL : ∀ ρ : Restriction (BitString (n + 1)),
      fourierGrowth 2 (restrictFun p ρ) ≤ L) :
    |expectRazTal n p - expectUniform n p| ≤
      4 * L * ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
        8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) := by
  let C_high : ℝ :=
    fourierL1 p * ∑ S ∈ Finset.univ.filter (fun S : Finset (BitString (n + 1)) ↦ 3 ≤ S.card),
      (S.card : ℝ) * ∫ z, |z| ^ S.card ∂gaussianReal 0 1
  let E : ℕ := 2 * 2 ^ n + 4
  let C_tail : ℝ :=
    (1 + fourierL1 p) * (2 : ℝ) ^ E * (2 * (2 : ℝ) ^ n) *
      ∫ z, |z| ^ E ∂gaussianReal 0 1
  have hC_high_nn : 0 ≤ C_high := by
    refine mul_nonneg (by rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun z ↦ by positivity)
  have hC_tail_nn : 0 ≤ C_tail := by
    refine mul_nonneg ?_ (integral_nonneg fun z ↦ by positivity)
    have hfnn : 0 ≤ fourierL1 p := by
      rw [fourierL1_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hrt_coe : ((rtVar n : ℝ≥0) : ℝ) = (24 * (n : ℝ))⁻¹ := rfl
  have hrt_le1 : ((rtVar n : ℝ≥0) : ℝ) ≤ 1 := by
    rw [hrt_coe]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact inv_le_one_of_one_le₀ (by linarith)
  have hbound_t : ∀ m : ℕ,
      |expectRazTal n p - expectUniform n p| ≤
        4 * L * ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
          8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ)) +
          (C_high + C_tail) / Real.sqrt (((m + 1 : ℕ) : ℝ)) := by
    intro m
    let t : ℕ := m + 1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    let vt : ℝ≥0 := ⟨((24 * (n : ℝ) * (t : ℝ))⁻¹), by positivity⟩
    have hvt_coe : (vt : ℝ) = ((rtVar n : ℝ≥0) : ℝ) / (t : ℝ) := by
      change (24 * (n : ℝ) * (t : ℝ))⁻¹ = (24 * (n : ℝ))⁻¹ / (t : ℝ)
      field_simp
    have htv_eq : t • vt = rtVar n := by
      ext
      rw [NNReal.coe_nsmul, nsmul_eq_mul]
      change (t : ℝ) * (24 * (n : ℝ) * (t : ℝ))⁻¹ = (24 * (n : ℝ))⁻¹
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
      field_simp
    have hvt_le1 : (vt : ℝ) ≤ 1 := by
      rw [hvt_coe]
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact (div_le_self (NNReal.coe_nonneg _) ht1).trans hrt_le1
    have htele := walkStep_telescope_le (n := n) (m := m) hvt_le1 hL
    have hcomp := expectRazTal_sub_walkStep_le (n := n) (m := m) hn htv_eq hp0 hp1
    have h1 : (t : ℝ) * (4 * L * (vt : ℝ) / Real.sqrt ((2 : ℝ) ^ n)) =
        4 * L * ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
      rw [hvt_coe]
      have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
      field_simp
    have hrt_sq : Real.sqrt (vt : ℝ) ≤ (Real.sqrt (t : ℝ))⁻¹ := by
      rw [hvt_coe, Real.sqrt_div (NNReal.coe_nonneg _)]
      have hs1 : Real.sqrt ((rtVar n : ℝ≥0) : ℝ) ≤ 1 := by
        calc Real.sqrt ((rtVar n : ℝ≥0) : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrt_le1
          _ = 1 := Real.sqrt_one
      calc Real.sqrt ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt (t : ℝ)
          ≤ 1 / Real.sqrt (t : ℝ) := by gcongr
        _ = (Real.sqrt (t : ℝ))⁻¹ := one_div _
    have hs_id : (t : ℝ) * ((Real.sqrt (t : ℝ))⁻¹) ^ 3 = (Real.sqrt (t : ℝ))⁻¹ := by
      have hsq : (t : ℝ) = Real.sqrt (t : ℝ) ^ 2 := (Real.sq_sqrt ht_pos.le).symm
      have hsne : Real.sqrt (t : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
      calc (t : ℝ) * ((Real.sqrt (t : ℝ))⁻¹) ^ 3
          = Real.sqrt (t : ℝ) ^ 2 * ((Real.sqrt (t : ℝ))⁻¹) ^ 3 := by rw [← hsq]
        _ = (Real.sqrt (t : ℝ))⁻¹ := by field_simp
    have hpow3 : (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ 3 ≤ (Real.sqrt (t : ℝ))⁻¹ := by
      have hcube : (Real.sqrt (vt : ℝ)) ^ 3 ≤ ((Real.sqrt (t : ℝ))⁻¹) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_sq 3
      calc (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ 3
          ≤ (t : ℝ) * ((Real.sqrt (t : ℝ))⁻¹) ^ 3 := by gcongr
        _ = (Real.sqrt (t : ℝ))⁻¹ := hs_id
    have hpowE : (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ E ≤ (Real.sqrt (t : ℝ))⁻¹ := by
      have hE3 : 3 ≤ E := by dsimp only [E]; omega
      have hs_le1 : (Real.sqrt (t : ℝ))⁻¹ ≤ 1 := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hs1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (t : ℝ) := Real.sqrt_le_sqrt ht1
        exact inv_le_one_of_one_le₀ hs1
      have hstep1 : (Real.sqrt (vt : ℝ)) ^ E ≤ ((Real.sqrt (t : ℝ))⁻¹) ^ 3 :=
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_sq E).trans
          (pow_le_pow_of_le_one (by positivity) hs_le1 hE3)
      calc (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ E
          ≤ (t : ℝ) * ((Real.sqrt (t : ℝ))⁻¹) ^ 3 := by gcongr
        _ = (Real.sqrt (t : ℝ))⁻¹ := hs_id
    have htri : |expectRazTal n p - expectUniform n p| ≤
        |expectRazTal n p - ∫ ω, multilinearExt p (walkStep ω t)
            ∂(Measure.pi fun _ : Fin t ↦ gaussianVec n vt)| +
          |∫ ω, multilinearExt p (walkStep ω t)
            ∂(Measure.pi fun _ : Fin t ↦ gaussianVec n vt) - expectUniform n p| := by
      have heq : expectRazTal n p - expectUniform n p =
          (expectRazTal n p - ∫ ω, multilinearExt p (walkStep ω t)
            ∂(Measure.pi fun _ : Fin t ↦ gaussianVec n vt)) +
            (∫ ω, multilinearExt p (walkStep ω t)
              ∂(Measure.pi fun _ : Fin t ↦ gaussianVec n vt) - expectUniform n p) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hC1 : (t : ℝ) * (Real.sqrt (vt : ℝ)) ^ 3 * C_high ≤ C_high / Real.sqrt (t : ℝ) := by
      rw [div_eq_mul_inv, mul_comm C_high]
      exact mul_le_mul_of_nonneg_right hpow3 hC_high_nn
    have hC2 : C_tail * ((t : ℝ) * (Real.sqrt (vt : ℝ)) ^ E) ≤ C_tail / Real.sqrt (t : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpowE hC_tail_nn
    have hsum_div : C_high / Real.sqrt (t : ℝ) + C_tail / Real.sqrt (t : ℝ) =
        (C_high + C_tail) / Real.sqrt (((m + 1 : ℕ) : ℝ)) := by
      rw [← add_div]
    dsimp only at htele hcomp
    linarith [htri, htele, hcomp, h1, hC1, hC2, hsum_div]
  by_contra hlt
  push Not at hlt
  let A : ℝ := 4 * L * ((rtVar n : ℝ≥0) : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
    8 * (2 : ℝ) ^ n * Real.exp (-(3 : ℝ) * (n : ℝ))
  let δ : ℝ := |expectRazTal n p - expectUniform n p| - A
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (((C_high + C_tail) / δ) ^ 2)
  have hmt : ((C_high + C_tail) / δ) ^ 2 < ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hsqrt : (C_high + C_tail) / δ < Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ (C_high + C_tail) / δ := div_nonneg (add_nonneg hC_high_nn hC_tail_nn) hδ.le
    calc (C_high + C_tail) / δ
        = Real.sqrt (((C_high + C_tail) / δ) ^ 2) := (Real.sqrt_sq hnn).symm
      _ < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hmt
  have hdiv : (C_high + C_tail) / Real.sqrt ((m + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)))]
    have hmul := (div_lt_iff₀ hδ).mp hsqrt
    linarith
  have hbm := hbound_t m
  dsimp only [A, δ] at hdiv
  linarith

end Papers.arxiv_2604_15248
