module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.MatchingMartingale
public import Papers.arxiv_2608_18536.StationaryTail

import Mathlib.Tactic.Positivity

/-!
# Low-Weight Jump Bounds and Escape-Time Killed Kernel (Lemma 3.8)

This module formalizes the low-weight multiplicative growth tail bound (Lemma 3.8) and the
killed sub-kernel prefix representation for the escape time
$T_{\mathrm{esc}}(w, [a, n/2))$ from Section 3.2 of Emile Anand, Elia Gorokhovsky, Jennifer Hritz,
and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.weightChainMarkovKernel_low_weight_jump_le`,
  `Papers.arxiv_2608_18536.sum_weightChainKernel_le_of_low_weight`: Lemma 3.8.
* `Papers.arxiv_2608_18536.escapeIntervalCompl`,
  `Papers.arxiv_2608_18536.confinedWeightProb`,
  `Papers.arxiv_2608_18536.weightChainHittingTail_escape_eq_sum_confined`: escape target
  $[a, n/2)^c$, killed transition weights inside $[a, n/2)$, and prefix-law identity.

## Source correspondence

* `arxiv_ver.tex`, Section 3.2 (lines 825–845).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Lemma 3.8: Large Jumps from Low Weight -/

/-- **Lemma 3.8 (Large jumps from low weight, lines 825–836)**:
for even $n$, $1 \le w < n / 2$, and $\gamma = (1 - p_{11 \to 11}) / 4$,
$\Pr[X_{t+1} \le (1 + \gamma) w \mid X_t = w] \le \exp(-\gamma^2 w / 32)$. -/
theorem weightChainMarkovKernel_low_weight_jump_le {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : Fin (n + 1)} (hw1 : 1 ≤ w.1) (hwh : 2 * w.1 < n) :
    let gamma : ℝ := (1 - K (true, true) (true, true)) / 4
    (weightChainMarkovKernel hn hK w).real {ℓ | (ℓ.1 : ℝ) ≤ (1 + gamma) * (w.1 : ℝ)} ≤
      Real.exp (-gamma ^ 2 * (w.1 : ℝ) / 32) := by
  intro gamma
  have hn2 : 2 ≤ n := by omega
  have hw_le : w.1 ≤ n := by omega
  have hexp := n_mul_driftPoly_le_oneStepExpectedWeight hn hn2 hK hw_le
  have h1mp : 0 < 1 - K (true, true) (true, true) := sub_pos.mpr hK.p11_lt_one
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have hwr : (0 : ℝ) < w.1 := by exact_mod_cast hw1
  have hnr : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hdiv_gt : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have h34_gt : (1 / 4 : ℝ) < 3 / 4 - (w.1 : ℝ) / n := by
    have hn_pos : (0 : ℝ) < n := by linarith
    have hwn : (w.1 : ℝ) / n < 1 / 2 := by
      rw [div_lt_iff₀ hn_pos]
      linarith [show (2 : ℝ) * (w.1 : ℝ) < n by exact_mod_cast hwh]
    linarith
  have hdrift_gt : (1 + 2 * gamma) * (w.1 : ℝ) < oneStepExpectedWeight n K w.1 := by
    have hpoly : (n : ℝ) * driftPoly n (K (true, true) (true, true)) ((w.1 : ℝ) / n) =
        (w.1 : ℝ) + 2 * ((n : ℝ) / ((n : ℝ) - 1)) *
          (1 - K (true, true) (true, true)) * (w.1 : ℝ) * (3 / 4 - (w.1 : ℝ) / n) := by
      rw [driftPoly_def]
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0]
    have hlower : 2 * gamma * (w.1 : ℝ) <
        2 * ((n : ℝ) / ((n : ℝ) - 1)) * (1 - K (true, true) (true, true)) *
          (w.1 : ℝ) * (3 / 4 - (w.1 : ℝ) / n) := by
      have hg2 : 2 * gamma * (w.1 : ℝ) =
          2 * 1 * (1 - K (true, true) (true, true)) * (w.1 : ℝ) * (1 / 4) := by
        dsimp [gamma]; ring
      rw [hg2]
      have hmid : 2 * 1 * (1 - K (true, true) (true, true)) * (w.1 : ℝ) * (1 / 4) <
          2 * ((n : ℝ) / ((n : ℝ) - 1)) * (1 - K (true, true) (true, true)) *
            (w.1 : ℝ) * (1 / 4) := by
        have hp : 0 < 2 * (1 - K (true, true) (true, true)) * (w.1 : ℝ) * (1 / 4) := by positivity
        linarith [mul_lt_mul_of_pos_right hdiv_gt hp]
      refine hmid.trans ?_
      have hp2 : 0 < 2 * ((n : ℝ) / ((n : ℝ) - 1)) *
          (1 - K (true, true) (true, true)) * (w.1 : ℝ) := by positivity
      exact mul_lt_mul_of_pos_left h34_gt hp2
    linarith
  have hsub : {ℓ : Fin (n + 1) | (ℓ.1 : ℝ) ≤ (1 + gamma) * (w.1 : ℝ)} ⊆
      {ℓ : Fin (n + 1) | (ℓ.1 : ℝ) - oneStepExpectedWeight n K w.1 ≤ -(gamma * (w.1 : ℝ))} := by
    intro ℓ hℓ
    change (ℓ.1 : ℝ) ≤ (1 + gamma) * (w.1 : ℝ) at hℓ
    change (ℓ.1 : ℝ) - oneStepExpectedWeight n K w.1 ≤ -(gamma * (w.1 : ℝ))
    linarith
  have htail := (measureReal_mono hsub).trans
    (weightChainMarkovKernel_lower_tail hn hK w (mul_nonneg hgamma.le hwr.le))
  refine htail.trans_eq ?_
  congr 1
  have hwnz : (w.1 : ℝ) ≠ 0 := hwr.ne'
  field_simp [hwnz]

/-- Kernel-sum form of Lemma 3.8 on `weightChainKernel`. -/
lemma sum_weightChainKernel_le_of_low_weight {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {w : ℕ} (hw1 : 1 ≤ w) (hwh : 2 * w < n) :
    let gamma : ℝ := (1 - K (true, true) (true, true)) / 4
    ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ (ℓ : ℝ) ≤ (1 + gamma) * (w : ℝ)),
        weightChainKernel n K w ℓ ≤
      Real.exp (-gamma ^ 2 * (w : ℝ) / 32) := by
  intro gamma
  let wFin : Fin (n + 1) := ⟨w, by omega⟩
  have hjump := weightChainMarkovKernel_low_weight_jump_le hn hK (w := wFin) hw1 hwh
  let S : Set (Fin (n + 1)) := {ℓ | (ℓ.1 : ℝ) ≤ (1 + gamma) * (w : ℝ)}
  have hmeas : ((weightChainMarkovKernel hn hK wFin) S).toReal =
      ∑ ℓ ∈ S.toFinset, weightChainKernel n K w ℓ := by
    have ht := Measure.tsum_indicator_apply_singleton (weightChainMarkovKernel hn hK wFin) S
      (Set.toFinite S).measurableSet
    rw [tsum_fintype] at ht
    rw [← ht]
    simp_rw [Set.indicator_apply, weightChainMarkovKernel_apply_singleton]
    have hfilt : Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ ℓ ∈ S) = S.toFinset := by
      ext ℓ; simp
    rw [← Finset.sum_filter (p := fun ℓ : Fin (n + 1) ↦ ℓ ∈ S), hfilt]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦ weightChainKernel_nonneg hK w ℓ.1,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun ℓ _ ↦ weightChainKernel_nonneg hK w ℓ.1)]
  have hsum_eq : ∑ ℓ ∈ S.toFinset, weightChainKernel n K w ℓ =
      ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ (ℓ : ℝ) ≤ (1 + gamma) * (w : ℝ)),
        weightChainKernel n K w ℓ := by
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ.1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, S] at hℓ
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ℓ.2, hℓ⟩
    · intro ℓ₁ _ ℓ₂ _ h; exact Fin.ext h
    · intro ℓ hℓ
      rw [Finset.mem_filter, Finset.mem_range] at hℓ
      refine ⟨⟨ℓ, hℓ.1⟩, ?_, rfl⟩
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq, S]; exact hℓ.2
    · intro _ _; rfl
  rw [← hsum_eq, ← hmeas]
  exact hjump

/-! ### 2. Killed Sub-Kernel Recursion for Escape from $[a, n/2)$ -/

/-- Complement of $[a, n/2)$ inside `Fin (n + 1)`, i.e. the target escape set for
$T_{\mathrm{esc}}(w, [a, n/2))$ (`arxiv_ver.tex`, lines 841–843). -/
def escapeIntervalCompl (n a : ℕ) : Set (Fin (n + 1)) :=
  {u | ¬ (a ≤ u.1 ∧ 2 * u.1 < n)}

@[simp] lemma mem_escapeIntervalCompl (n a : ℕ) (u : Fin (n + 1)) :
    u ∈ escapeIntervalCompl n a ↔ ¬ (a ≤ u.1 ∧ 2 * u.1 < n) := Iff.rfl

/-- Probability mass of weight-chain paths of length `t` starting at `w` that remain strictly
inside $[a, n/2)$ at all times $0, \dots, t$ and end at `u`. -/
noncomputable def confinedWeightProb (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (a : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, w, u => if a ≤ w ∧ 2 * w < n ∧ w = u then 1 else 0
  | t + 1, w, u =>
      if a ≤ u ∧ 2 * u < n then
        ∑ v ∈ Finset.range (n + 1),
          confinedWeightProb n K a t w v * weightChainKernel n K v u
      else 0

@[simp] lemma confinedWeightProb_zero (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (a w u : ℕ) :
    confinedWeightProb n K a 0 w u = if a ≤ w ∧ 2 * w < n ∧ w = u then 1 else 0 := rfl

lemma confinedWeightProb_succ (n : ℕ) (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (a t w u : ℕ) :
    confinedWeightProb n K a (t + 1) w u =
      if a ≤ u ∧ 2 * u < n then
        ∑ v ∈ Finset.range (n + 1),
          confinedWeightProb n K a t w v * weightChainKernel n K v u
      else 0 := rfl

lemma confinedWeightProb_nonneg {n : ℕ} {K : (Bool × Bool) → (Bool × Bool) → ℝ}
    (hK : IsReversibleTwoBitKernel K) (a : ℕ) :
    ∀ t w u : ℕ, 0 ≤ confinedWeightProb n K a t w u
  | 0, w, u => by simp only [confinedWeightProb_zero]; split_ifs <;> norm_num
  | t + 1, w, u => by
      simp only [confinedWeightProb_succ]; split_ifs
      · exact Finset.sum_nonneg fun v _ ↦
          mul_nonneg (confinedWeightProb_nonneg hK a t w v) (weightChainKernel_nonneg hK v u)
      · exact le_rfl

lemma confinedWeightProb_eq_zero_of_notMem {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (a : ℕ) : ∀ (t w u : ℕ), ¬ (a ≤ u ∧ 2 * u < n) → confinedWeightProb n K a t w u = 0
  | 0, w, u, hu => by
      simp only [confinedWeightProb_zero]
      split_ifs with h
      · exfalso; exact hu ⟨h.2.2 ▸ h.1, h.2.2 ▸ h.2.1⟩
      · rfl
  | t + 1, w, u, hu => by
      simp only [confinedWeightProb_succ, hu, ↓reduceIte]

lemma confinedWeightProb_le_of_add {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (a : ℕ) (t s w : ℕ) :
    ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a (t + s) w u ≤
      ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a t w u := by
  induction s with
  | zero => simp
  | succ s ih =>
    refine le_trans ?_ ih
    rw [← Nat.add_assoc]
    have hrew :
        (∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a (t + s + 1) w u) ≤
          ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
            confinedWeightProb n K a (t + s) w v * weightChainKernel n K v u := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simp only [confinedWeightProb_succ]; split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun v _ ↦
          mul_nonneg (confinedWeightProb_nonneg hK a (t + s) w v) (weightChainKernel_nonneg hK v u)
    refine hrew.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    rw [← Finset.mul_sum, sum_weightChainKernel hn hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)),
      mul_one]

lemma sum_confinedWeightProb_le_one {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (a t w : ℕ) :
    ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a t w u ≤ 1 := by
  have hle := confinedWeightProb_le_of_add hn hK a 0 t w
  rw [zero_add] at hle
  refine hle.trans ?_
  by_cases hw : a ≤ w ∧ 2 * w < n ∧ w ≤ n
  · rw [Finset.sum_eq_single w]
    · simp [hw.1, hw.2.1]
    · intro u _ hu; simp [Ne.symm hu]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hw.2.2))).elim
  · refine (Finset.sum_eq_zero fun u hu ↦ ?_).trans_le zero_le_one
    simp only [confinedWeightProb_zero]
    split_ifs with h
    · exfalso; apply hw
      have hu' : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      exact ⟨h.1, h.2.1, h.2.2 ▸ hu'⟩
    · rfl

lemma confinedWeightProb_add {n : ℕ} (K : (Bool × Bool) → (Bool × Bool) → ℝ)
    (a : ℕ) (t₁ t₂ w u : ℕ) :
    confinedWeightProb n K a (t₁ + t₂) w u =
      ∑ v ∈ Finset.range (n + 1),
        confinedWeightProb n K a t₁ w v * confinedWeightProb n K a t₂ v u := by
  induction t₂ generalizing u with
  | zero =>
    simp only [Nat.add_zero, confinedWeightProb_zero]
    by_cases hu : a ≤ u ∧ 2 * u < n ∧ u ≤ n
    · rw [Finset.sum_eq_single u]
      · simp [hu.1, hu.2.1]
      · intro v _ hvu; simp [hvu]
      · intro hnu; exact (hnu (Finset.mem_range.mpr (Nat.lt_succ_of_le hu.2.2))).elim
    · refine (confinedWeightProb_eq_zero_of_notMem K a t₁ w u fun h ↦
        hu ⟨h.1, h.2, by omega⟩).trans ?_
      symm
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvn : v ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      split_ifs with hv'
      · exfalso; rcases hv' with ⟨hv1, hv2, rfl⟩; exact hu ⟨hv1, hv2, hvn⟩
      · exact mul_zero _
  | succ t₂ ih =>
    rw [← Nat.add_assoc, confinedWeightProb_succ]
    split_ifs with hu
    · simp_rw [ih]
      have hcomm :
          (∑ v ∈ Finset.range (n + 1),
              (∑ m ∈ Finset.range (n + 1),
                confinedWeightProb n K a t₁ w m * confinedWeightProb n K a t₂ m v) *
              weightChainKernel n K v u) =
            ∑ m ∈ Finset.range (n + 1),
              confinedWeightProb n K a t₁ w m *
                ∑ v ∈ Finset.range (n + 1),
                  confinedWeightProb n K a t₂ m v * weightChainKernel n K v u := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hcomm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [confinedWeightProb_succ, hu]
    · symm
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [confinedWeightProb_eq_zero_of_notMem K a (t₂ + 1) v u hu, mul_zero]

private lemma hittingAfter_gt_iff_forall_le {α : Type*} (S : Set α) (ω : ℕ → α) (t : ℕ) :
    (t : WithTop ℕ) < MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S 0 ω ↔
      ∀ k ≤ t, ω k ∉ S := by
  constructor
  · intro h k hk
    exact MeasureTheory.notMem_of_lt_hittingAfter
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hk) h) (Nat.zero_le k)
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hne : MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S 0 ω ≠ ⊤ :=
      fun htop ↦ by simp [htop] at hle
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    obtain ⟨s, hs_eq⟩ := WithTop.ne_top_iff_exists.mp hne
    have hst : s ≤ t := by
      rw [← hs_eq] at hle
      exact WithTop.coe_le_coe.mp hle
    rw [← hs_eq] at hmem
    exact h s hst hmem

theorem weightChainHittingTail_escape_eq_sum_confined {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (w₀ : Fin (n + 1)) (a t : ℕ) :
    weightChainHittingTailProb hn hK w₀ (escapeIntervalCompl n a) t =
      ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a t w₀.1 u := by
  classical
  rw [weightChainHittingTailProb_def, Measure.real_def]
  let P := markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)
  change (P {ω : ℕ → Fin (n + 1) |
    (t : WithTop ℕ) <
      MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
        (escapeIntervalCompl n a) 0 ω}).toReal = _
  have hpre :
      {ω : ℕ → Fin (n + 1) |
        (t : WithTop ℕ) <
          MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
            (escapeIntervalCompl n a) 0 ω} =
      (fun (ω : ℕ → Fin (n + 1)) (i : Fin (t + 1)) ↦ ω i.1) ⁻¹'
        {v : Fin (t + 1) → Fin (n + 1) | ∀ i : Fin (t + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hittingAfter_gt_iff_forall_le,
      mem_escapeIntervalCompl, not_not]
    exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [hpre]
  let pref : ∀ s : ℕ, (ℕ → Fin (n + 1)) → Fin (s + 1) → Fin (n + 1) :=
    fun s ω i ↦ ω i.1
  have hpref_meas (s : ℕ) : Measurable (pref s) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmap_sum (s : ℕ) (F : Finset (Fin (s + 1) → Fin (n + 1))) :
      (P.map (pref s)) (F : Set (Fin (s + 1) → Fin (n + 1))) =
        ∑ v ∈ F,
          ((Measure.dirac w₀) {v 0} *
            ∏ i : Fin s, weightChainMarkovKernel hn hK (v i.castSucc) {v i.succ}) := by
    have ht := Measure.tsum_indicator_apply_singleton (P.map (pref s)) (F : Set _)
      (Finset.countable_toSet F).measurableSet
    rw [tsum_fintype] at ht
    rw [← ht]
    simp_rw [Set.indicator_apply, Finset.mem_coe]
    rw [← Finset.sum_filter (p := fun v : Fin (s + 1) → Fin (n + 1) ↦ v ∈ F)]
    have hfilt : Finset.univ.filter (fun v : Fin (s + 1) → Fin (n + 1) ↦ v ∈ F) = F := by
      ext v; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact markovChainLaw_map_prefix_apply_singleton (Measure.dirac w₀)
      (weightChainMarkovKernel hn hK) s v
  let F_s : ∀ s : ℕ, Fin (n + 1) → Finset (Fin (s + 1) → Fin (n + 1)) := fun s z ↦
    Finset.univ.filter fun v : Fin (s + 1) → Fin (n + 1) ↦
      (∀ i : Fin (s + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n) ∧ v (Fin.last s) = z
  have hF_coe (s : ℕ) (u : Fin (n + 1)) :
      (F_s s u : Set (Fin (s + 1) → Fin (n + 1))) =
        {v : Fin (s + 1) → Fin (n + 1) |
          (∀ i : Fin (s + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n) ∧ v (Fin.last s) = u} := by
    ext v; simp [F_s]
  have hpref_mass : ∀ (s : ℕ) (u : Fin (n + 1)),
      (P.map (pref s)) {v : Fin (s + 1) → Fin (n + 1) |
          (∀ i : Fin (s + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n) ∧ v (Fin.last s) = u} =
        ENNReal.ofReal (confinedWeightProb n K a s w₀.1 u.1) := by
    intro s; induction s with
    | zero =>
      intro u
      rw [← hF_coe 0 u, hmap_sum 0 (F_s 0 u)]
      simp only [Fintype.prod_empty, mul_one, confinedWeightProb_zero]
      by_cases hw : a ≤ w₀.1 ∧ 2 * w₀.1 < n ∧ w₀.1 = u.1
      · have hwu : w₀ = u := Fin.ext hw.2.2
        subst hwu
        simp only [hw.1, hw.2.1, and_self, ↓reduceIte, ENNReal.ofReal_one]
        let v₀ : Fin 1 → Fin (n + 1) := fun _ ↦ w₀
        rw [Finset.sum_eq_single v₀]
        · simp [v₀]
        · intro v _ hne
          have h0 : v 0 ≠ w₀ := fun h ↦ hne (funext fun i ↦ by
            rw [Subsingleton.elim i 0]; exact h)
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          simp [h0]
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ ⟨hw.1, hw.2.1⟩, rfl⟩
      · simp only [hw, ↓reduceIte, ENNReal.ofReal_zero]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [Finset.mem_filter] at hv
        have hne : v 0 ≠ w₀ := fun heq ↦ by
          have h0 := hv.2.1 0
          have hu : v 0 = u := by simpa [Fin.last_zero] using hv.2.2
          rw [heq] at h0 hu
          exact hw ⟨h0.1, h0.2, congrArg Fin.val hu⟩
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hne]
    | succ s ih =>
      intro u
      rw [← hF_coe (s + 1) u, hmap_sum (s + 1) (F_s (s + 1) u)]
      let e : (Fin (s + 1) → Fin (n + 1)) × Fin (n + 1) ≃ (Fin (s + 2) → Fin (n + 1)) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun v ↦ (Fin.init v, v (Fin.last (s + 1)))
          left_inv := fun p ↦ Prod.ext
            (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc])
            (by simp)
          right_inv := Fin.snoc_init_self }
      rw [Finset.sum_filter, ← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      by_cases hu : a ≤ u.1 ∧ 2 * u.1 < n
      · simp only [confinedWeightProb_succ, hu, and_self, reduceIte]
        have hcol (v₀ : Fin (s + 1) → Fin (n + 1)) :
            (∑ x : Fin (n + 1),
                if (∀ i : Fin (s + 2), a ≤ (e (v₀, x) i).1 ∧ 2 * (e (v₀, x) i).1 < n) ∧
                    e (v₀, x) (Fin.last (s + 1)) = u then
                  (Measure.dirac w₀) {(e (v₀, x)) 0} *
                    ∏ i : Fin (s + 1),
                      weightChainMarkovKernel hn hK ((e (v₀, x)) i.castSucc)
                        {(e (v₀, x)) i.succ}
                else 0) =
              if ∀ i : Fin (s + 1), a ≤ (v₀ i).1 ∧ 2 * (v₀ i).1 < n then
                ((Measure.dirac w₀) {v₀ 0} *
                  ∏ i : Fin s, weightChainMarkovKernel hn hK (v₀ i.castSucc) {v₀ i.succ}) *
                    ENNReal.ofReal (weightChainKernel n K (v₀ (Fin.last s)).1 u.1)
              else 0 := by
          rw [Finset.sum_eq_single u]
          · have hmem : ((∀ i : Fin (s + 2), a ≤ (e (v₀, u) i).1 ∧ 2 * (e (v₀, u) i).1 < n) ∧
                  e (v₀, u) (Fin.last (s + 1)) = u) ↔
                ∀ i : Fin (s + 1), a ≤ (v₀ i).1 ∧ 2 * (v₀ i).1 < n := by
              simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, and_true, Fin.forall_fin_succ']
              simp [hu]
            by_cases hv₀ : ∀ i : Fin (s + 1), a ≤ (v₀ i).1 ∧ 2 * (v₀ i).1 < n
            · split_ifs with hL
              · have h0 : (Fin.snoc v₀ u : Fin (s + 2) → Fin (n + 1)) 0 = v₀ 0 := by simp
                have hprod : (∏ i : Fin (s + 1), weightChainMarkovKernel hn hK
                    ((Fin.snoc v₀ u : Fin (s + 2) → Fin (n + 1)) i.castSucc)
                    {(Fin.snoc v₀ u : Fin (s + 2) → Fin (n + 1)) i.succ}) =
                  (∏ i : Fin s, weightChainMarkovKernel hn hK (v₀ i.castSucc) {v₀ i.succ}) *
                    weightChainMarkovKernel hn hK (v₀ (Fin.last s)) {u} := by
                  rw [Fin.prod_univ_castSucc]
                  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_
                  · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
                  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
                dsimp [e]; rw [h0, hprod, ← mul_assoc, weightChainMarkovKernel_apply_singleton]
              · exact absurd (hmem.mpr hv₀) hL
            · simp [hmem, hv₀]
          · intro x _ hx
            have hnot : ¬ ((∀ i : Fin (s + 2), a ≤ (e (v₀, x) i).1 ∧ 2 * (e (v₀, x) i).1 < n) ∧
                e (v₀, x) (Fin.last (s + 1)) = u) := fun hm ↦ by
              apply hx
              have hlast : (Fin.snoc v₀ x : Fin (s + 2) → Fin (n + 1)) (Fin.last (s + 1)) = u :=
                hm.2
              simpa [Fin.snoc_last] using hlast
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ u)).elim
        simp_rw [hcol]
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (s + 1) → Fin (n + 1)))
          (fun v₀ ↦ v₀ (Fin.last s))]
        have hstep_z (z : Fin (n + 1)) :
            (∑ v₀ ∈ Finset.univ.filter (fun v₀ : Fin (s + 1) → Fin (n + 1) ↦
                v₀ (Fin.last s) = z),
              if ∀ i : Fin (s + 1), a ≤ (v₀ i).1 ∧ 2 * (v₀ i).1 < n then
                ((Measure.dirac w₀) {v₀ 0} *
                  ∏ i : Fin s, weightChainMarkovKernel hn hK (v₀ i.castSucc) {v₀ i.succ}) *
                    ENNReal.ofReal (weightChainKernel n K (v₀ (Fin.last s)).1 u.1)
              else 0) =
              ENNReal.ofReal (confinedWeightProb n K a s w₀.1 z.1) *
                ENNReal.ofReal (weightChainKernel n K z.1 u.1) := by
          have hite :
              (∑ v₀ ∈ Finset.univ.filter (fun v₀ : Fin (s + 1) → Fin (n + 1) ↦
                  v₀ (Fin.last s) = z),
                if ∀ i : Fin (s + 1), a ≤ (v₀ i).1 ∧ 2 * (v₀ i).1 < n then
                  ((Measure.dirac w₀) {v₀ 0} *
                    ∏ i : Fin s, weightChainMarkovKernel hn hK (v₀ i.castSucc) {v₀ i.succ}) *
                      ENNReal.ofReal (weightChainKernel n K (v₀ (Fin.last s)).1 u.1)
                else 0) =
                (∑ v₀ ∈ F_s s z,
                  (Measure.dirac w₀) {v₀ 0} *
                    ∏ i : Fin s, weightChainMarkovKernel hn hK (v₀ i.castSucc) {v₀ i.succ}) *
                  ENNReal.ofReal (weightChainKernel n K z.1 u.1) := by
            rw [Finset.sum_filter, Finset.sum_mul]
            simp_rw [F_s, Finset.sum_filter]
            refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
            by_cases hz : v₀ (Fin.last s) = z <;> by_cases hv : ∀ i, a ≤ (v₀ i).1 ∧ 2 * (v₀ i).1 < n
            · simp [hz, hv]
            · simp [hz, hv]
            · simp [hz, hv]
            · simp [hz, hv]
          rw [hite]
          congr 1
          rw [← ih z, ← hF_coe s z, hmap_sum s (F_s s z)]
        simp_rw [hstep_z]
        rw [← Fin.sum_univ_eq_sum_range (f := fun z ↦
          confinedWeightProb n K a s w₀.1 z * weightChainKernel n K z u.1)]
        rw [ENNReal.ofReal_sum_of_nonneg fun (z : Fin (n + 1)) _ ↦
          mul_nonneg (confinedWeightProb_nonneg hK a s w₀.1 z.1)
            (weightChainKernel_nonneg hK z.1 u.1)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [ENNReal.ofReal_mul (confinedWeightProb_nonneg hK a s w₀.1 z.1)]
      · simp only [confinedWeightProb_succ, hu, ↓reduceIte, ENNReal.ofReal_zero]
        refine Finset.sum_eq_zero fun v₀ _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hm
        · exfalso; apply hu
          have hx_eq : x = u := by simpa [e, Fin.snoc_last] using hm.2
          subst hx_eq
          simpa [e, Fin.snoc_last] using hm.1 (Fin.last (s + 1))
        · rfl
  have hfib_sum :
      (P.map (pref t)) {v : Fin (t + 1) → Fin (n + 1) |
          ∀ i : Fin (t + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n} =
        ∑ u : Fin (n + 1),
          (P.map (pref t)) {v : Fin (t + 1) → Fin (n + 1) |
            (∀ i : Fin (t + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n) ∧ v (Fin.last t) = u} := by
    have hunion : {v : Fin (t + 1) → Fin (n + 1) |
        ∀ i : Fin (t + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n} =
        ⋃ u ∈ (Finset.univ : Finset (Fin (n + 1))),
          {v : Fin (t + 1) → Fin (n + 1) |
            (∀ i : Fin (t + 1), a ≤ (v i).1 ∧ 2 * (v i).1 < n) ∧ v (Fin.last t) = u} := by
      ext v; simp
    rw [hunion]
    refine MeasureTheory.measure_biUnion_finset ?_ (fun _ _ ↦ (Set.toFinite _).measurableSet)
    intro u₁ _ u₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro v h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [← Measure.map_apply (hpref_meas t) (Set.toFinite _).measurableSet, hfib_sum]
  simp_rw [hpref_mass t]
  rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ confinedWeightProb_nonneg hK a t w₀.1 u.1,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦ confinedWeightProb_nonneg hK a t w₀.1 u.1),
    Fin.sum_univ_eq_sum_range]

end Papers.arxiv_2608_18536
