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

public import Papers.arxiv_2608_18536.EscapePotential

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Logarithmic Escape-Time Tail Bound (Lemma 3.9)

This module proves the logarithmic escape-time bound out of $[a, n/2)$ (Lemma 3.9, lines
846–910) from Section 3.2 of Emile Anand, Elia Gorokhovsky,
Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random
Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `weightChainHittingTail_escape_le`: Lemma 3.9, proving $\Pr[T_{\mathrm{esc}}(w, [a, n/2)) > c
  \log n] \le n^{-ma}$
  for all even $n$, $1 \le a \le w < n / 2$, and $t \ge c \log n$.

## Source correspondence

* `arxiv_ver.tex`, Section 3.2 (lines 846–910).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Weight-Doubling Permutations and Killed-Kernel Block Decay -/

private def doublePairFun (n u : ℕ) (h2u : 2 * u ≤ n) (i : Fin n) : Fin n :=
  if _ : i.1 < 2 * u then
    if i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩
    else ⟨u + i.1 / 2, by omega⟩
  else i

private def doublePairInvFun (n u : ℕ) (h2u : 2 * u ≤ n) (i : Fin n) : Fin n :=
  if _ : i.1 < u then ⟨2 * i.1, by omega⟩
  else if _ : i.1 < 2 * u then ⟨2 * (i.1 - u) + 1, by omega⟩
  else i

private def doublePairPerm (n u : ℕ) (h2u : 2 * u ≤ n) : Equiv.Perm (Fin n) where
  toFun := doublePairFun n u h2u
  invFun := doublePairInvFun n u h2u
  left_inv i := by
    apply Fin.ext
    dsimp only [doublePairFun, doublePairInvFun]
    by_cases h1 : i.1 < 2 * u
    · by_cases h2 : i.1 % 2 = 0
      · have hlt : (⟨i.1 / 2, by omega⟩ : Fin n).1 < u := by dsimp; omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte, hlt]; omega
      · have hnot : ¬ (⟨u + i.1 / 2, by omega⟩ : Fin n).1 < u := by dsimp; omega
        have hlt2 : (⟨u + i.1 / 2, by omega⟩ : Fin n).1 < 2 * u := by dsimp; omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte, hnot, hlt2]; omega
    · have hnot1 : ¬ i.1 < u := by omega
      simp only [h1, ↓reduceDIte, hnot1]
  right_inv i := by
    apply Fin.ext
    dsimp only [doublePairFun, doublePairInvFun]
    by_cases h1 : i.1 < u
    · have hlt : (⟨2 * i.1, by omega⟩ : Fin n).1 < 2 * u := by dsimp; omega
      have hmod : (⟨2 * i.1, by omega⟩ : Fin n).1 % 2 = 0 := by dsimp; omega
      simp only [h1, ↓reduceDIte, hlt, hmod, ↓reduceIte]; omega
    · by_cases h2 : i.1 < 2 * u
      · have hlt : (⟨2 * (i.1 - u) + 1, by omega⟩ : Fin n).1 < 2 * u := by dsimp; omega
        have hmod : (⟨2 * (i.1 - u) + 1, by omega⟩ : Fin n).1 % 2 ≠ 0 := by dsimp; omega
        simp only [h1, ↓reduceDIte, h2, hlt, hmod, ↓reduceIte]; omega
      · simp only [h1, ↓reduceDIte, h2]

private lemma weightChainKernel_double_ge {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {u : ℕ} (h2u : 2 * u < n) :
    let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
    p12 ^ u / (n.factorial : ℝ) ≤ weightChainKernel n K u (2 * u) := by
  intro p12
  let K' := symmetrizeTwoBitKernel K
  have hK' := hK.symmetrize
  obtain ⟨_, hp10, hp12_pos, _⟩ := symmetrizeTwoBitKernel_to_11_vals hK
  let σ := doublePairPerm n u h2u.le
  let y₀ := canonicalWeightString n u
  let z := canonicalWeightString n (2 * u)
  have hcond : stringChainCondProb K' σ y₀ z = p12 ^ u := by
    rw [stringChainCondProb_def]
    have hprod_k : ∀ k : Fin (n / 2),
        K' (y₀ (σ (pairFirstIdx k)), y₀ (σ (pairSecondIdx k)))
          (z (σ (pairFirstIdx k)), z (σ (pairSecondIdx k))) =
          if k.1 < u then p12 else 1 := fun k ↦ by
      have h1_val : (σ (pairFirstIdx k)).1 =
          if k.1 < u then k.1 else 2 * k.1 := by
        dsimp only [σ, doublePairPerm, Equiv.coe_fn_mk, doublePairFun]
        by_cases hk : k.1 < u
        · have h1 : 2 * k.1 < 2 * u := by omega
          have h2 : (2 * k.1) % 2 = 0 := by omega
          simp [hk, h1, h2]
        · have h1 : ¬ 2 * k.1 < 2 * u := by omega
          simp [hk, h1]
      have h2_val : (σ (pairSecondIdx k)).1 =
          if k.1 < u then u + k.1 else 2 * k.1 + 1 := by
        dsimp only [σ, doublePairPerm, Equiv.coe_fn_mk, doublePairFun]
        by_cases hk : k.1 < u
        · have h1 : 2 * k.1 + 1 < 2 * u := by omega
          simp [hk, h1]; omega
        · have h1 : ¬ 2 * k.1 + 1 < 2 * u := by omega
          simp [hk, h1]
      by_cases hk : k.1 < u
      · simp only [hk, ↓reduceIte]
        have hy1 : y₀ (σ (pairFirstIdx k)) = true := by
          simp [y₀, canonicalWeightString_def, h1_val, hk]
        have hy2 : y₀ (σ (pairSecondIdx k)) = false := by
          simp [y₀, canonicalWeightString_def, h2_val, hk]
        have hz1 : z (σ (pairFirstIdx k)) = true := by
          simp only [z, canonicalWeightString_def, h1_val, hk, ↓reduceIte, decide_eq_true_eq]
          omega
        have hz2 : z (σ (pairSecondIdx k)) = true := by
          simp only [z, canonicalWeightString_def, h2_val, hk, ↓reduceIte, decide_eq_true_eq]
          omega
        dsimp only [K']; rw [hy1, hy2, hz1, hz2, hp10]
      · simp only [hk, ↓reduceIte]
        have hy1 : y₀ (σ (pairFirstIdx k)) = false := by
          simp only [y₀, canonicalWeightString_def, h1_val, hk, ↓reduceIte,
            decide_eq_false_iff_not, not_lt]; omega
        have hy2 : y₀ (σ (pairSecondIdx k)) = false := by
          simp only [y₀, canonicalWeightString_def, h2_val, hk, ↓reduceIte,
            decide_eq_false_iff_not, not_lt]; omega
        have hz1 : z (σ (pairFirstIdx k)) = false := by
          simp only [z, canonicalWeightString_def, h1_val, hk, ↓reduceIte,
            decide_eq_false_iff_not, not_lt]; omega
        have hz2 : z (σ (pairSecondIdx k)) = false := by
          simp only [z, canonicalWeightString_def, h2_val, hk, ↓reduceIte,
            decide_eq_false_iff_not, not_lt]; omega
        dsimp only [K']; rw [hy1, hy2, hz1, hz2, hK'.zero_to_zero]
    simp_rw [hprod_k, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter fun k : Fin (n / 2) ↦ k.1 < u).card = u := by
      have himg : (Finset.univ.filter fun k : Fin (n / 2) ↦ k.1 < u) =
          Finset.univ.image (fun j : Fin u ↦ (⟨j.1, by omega⟩ : Fin (n / 2))) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
        Fin.ext (by simpa [Fin.ext_iff] using h)), Finset.card_fin]
    rw [hcard]
  have hker : stringChainCondProb K' σ y₀ z / (n.factorial : ℝ) ≤
      stringChainKernel K' y₀ z := by
    rw [stringChainKernel_def]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Finset.single_le_sum (fun τ _ ↦ stringChainCondProb_nonneg hK' τ y₀ z)
      (Finset.mem_univ σ)
  have hw_le : stringChainKernel K' y₀ z ≤ weightChainKernel n K' u (2 * u) := by
    have hu_le : u ≤ n := by omega
    rw [weightChainKernel_def]
    simp only [hu_le, ↓reduceIte]
    exact Finset.single_le_sum (fun z' _ ↦ stringChainKernel_nonneg hK' y₀ z')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bitStringWeight_canonicalWeightString (by omega)⟩)
  rw [← weightChainKernel_symmetrizeTwoBitKernel n K]
  exact hcond ▸ hker.trans hw_le

private lemma confinedWeightProb_one {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} {a u v : ℕ}
    (hau : a ≤ u) (hu : 2 * u < n) :
    confinedWeightProb n K a 1 u v =
      if a ≤ v ∧ 2 * v < n then weightChainKernel n K u v else 0 := by
  rw [confinedWeightProb_succ]
  split_ifs with hv
  · simp_rw [confinedWeightProb_zero]
    rw [Finset.sum_eq_single u]
    · simp [hau, hu]
    · intro x _ hx; simp [hx.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rfl

private lemma confinedWeightProb_doubling_le {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {N₀ : ℕ} (hnN : n ≤ N₀) :
    let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
    let eta := p12 ^ N₀ / (N₀.factorial : ℝ)
    ∀ j a u : ℕ, 1 ≤ a → a ≤ u → 2 * u < n → n ≤ 2 * (2 ^ j * u) →
      ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j u v ≤ 1 - eta ^ j := by
  intro p12 eta j
  obtain ⟨_, _, hp12_pos, hp12_le⟩ := symmetrizeTwoBitKernel_to_11_vals hK
  have heta_pos : 0 < eta := by dsimp [eta]; positivity
  have heta_le : eta ≤ 1 := by
    dsimp [eta]
    exact div_le_one_of_le₀
      ((pow_le_one₀ hp12_pos.le hp12_le).trans (by exact_mod_cast Nat.factorial_pos N₀))
      (by positivity)
  induction j with
  | zero =>
    intro a u _ _ hu hnle
    exfalso; simp at hnle; omega
  | succ j ih =>
    intro a u ha1 hau hu hnle
    have hstep_eta : eta ≤ weightChainKernel n K u (2 * u) := by
      refine le_trans ?_ (weightChainKernel_double_ge hK hu)
      dsimp [eta]
      refine div_le_div₀ (by positivity)
        (pow_le_pow_of_le_one hp12_pos.le hp12_le (by omega)) (by positivity)
        (by exact_mod_cast Nat.factorial_le hnN)
    by_cases h2u_ge : n ≤ 2 * (2 * u)
    · have h1 := confinedWeightProb_le_of_add hn hK a 1 j u
      rw [Nat.add_comm 1 j] at h1
      refine h1.trans ?_
      have hsub : ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a 1 u v ≤ 1 - eta := by
        have hzero : confinedWeightProb n K a 1 u (2 * u) = 0 := by
          rw [confinedWeightProb_one hau hu]
          simp only [not_lt.mpr h2u_ge, and_false, ↓reduceIte]
        have hmem : 2 * u ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hle_k : ∀ v ∈ (Finset.range (n + 1)).erase (2 * u),
            confinedWeightProb n K a 1 u v ≤ weightChainKernel n K u v := fun v _ ↦ by
          rw [confinedWeightProb_one hau hu]
          split_ifs
          · exact le_rfl
          · exact weightChainKernel_nonneg hK u v
        calc
          ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a 1 u v
              = confinedWeightProb n K a 1 u (2 * u) +
                  ∑ v ∈ (Finset.range (n + 1)).erase (2 * u),
                    confinedWeightProb n K a 1 u v :=
                (Finset.add_sum_erase _ _ hmem).symm
          _ ≤ 0 + ∑ v ∈ (Finset.range (n + 1)).erase (2 * u), weightChainKernel n K u v := by
              rw [hzero]; exact add_le_add le_rfl (Finset.sum_le_sum hle_k)
          _ = (∑ v ∈ Finset.range (n + 1), weightChainKernel n K u v) -
                weightChainKernel n K u (2 * u) := by
              rw [zero_add, ← Finset.add_sum_erase (Finset.range (n + 1)) _ hmem]; ring
          _ ≤ 1 - eta := by
              rw [sum_weightChainKernel hn hK (by omega)]; linarith
      refine hsub.trans ?_
      have : eta ^ (j + 1) ≤ eta := by
        simpa [pow_one] using pow_le_pow_of_le_one heta_pos.le heta_le (by omega : 1 ≤ j + 1)
      linarith
    · rw [not_le] at h2u_ge
      have hadd : ∀ v : ℕ, confinedWeightProb n K a (j + 1) u v =
          ∑ w ∈ Finset.range (n + 1),
            confinedWeightProb n K a 1 u w * confinedWeightProb n K a j w v := fun v ↦ by
        rw [Nat.add_comm j 1]; exact confinedWeightProb_add K a 1 j u v
      simp_rw [hadd]
      rw [Finset.sum_comm]
      have hcomm :
          (∑ w ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
              confinedWeightProb n K a 1 u w * confinedWeightProb n K a j w v) =
            ∑ w ∈ Finset.range (n + 1), confinedWeightProb n K a 1 u w *
              ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j w v :=
        Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hcomm]
      have hmem : 2 * u ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h2u_ih : ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j (2 * u) v ≤
          1 - eta ^ j :=
        ih a (2 * u) ha1 (by omega) h2u_ge (by
          calc n ≤ 2 * (2 ^ (j + 1) * u) := hnle
          _ = 2 * (2 ^ j * (2 * u)) := by rw [pow_succ]; ring)
      have h2u_c1 : eta ≤ confinedWeightProb n K a 1 u (2 * u) := by
        have hau2 : a ≤ 2 * u := by omega
        rw [confinedWeightProb_one hau hu]
        simp only [hau2, h2u_ge, and_self, ↓reduceIte]
        exact hstep_eta
      have hrest : ∀ w ∈ (Finset.range (n + 1)).erase (2 * u),
          confinedWeightProb n K a 1 u w *
              (∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j w v) ≤
            confinedWeightProb n K a 1 u w := fun w _ ↦
        mul_le_of_le_one_right (confinedWeightProb_nonneg hK a 1 u w)
          (sum_confinedWeightProb_le_one hn hK a j w)
      calc
        ∑ w ∈ Finset.range (n + 1), confinedWeightProb n K a 1 u w *
            ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j w v
            = confinedWeightProb n K a 1 u (2 * u) *
                (∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j (2 * u) v) +
                ∑ w ∈ (Finset.range (n + 1)).erase (2 * u),
                  confinedWeightProb n K a 1 u w *
                    ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a j w v :=
              (Finset.add_sum_erase _ _ hmem).symm
        _ ≤ confinedWeightProb n K a 1 u (2 * u) * (1 - eta ^ j) +
              ∑ w ∈ (Finset.range (n + 1)).erase (2 * u), confinedWeightProb n K a 1 u w := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left h2u_ih (confinedWeightProb_nonneg hK a 1 u (2 * u)))
              (Finset.sum_le_sum hrest)
        _ = (∑ w ∈ Finset.range (n + 1), confinedWeightProb n K a 1 u w) -
              confinedWeightProb n K a 1 u (2 * u) * eta ^ j := by
            rw [← Finset.add_sum_erase (Finset.range (n + 1))
              (fun w ↦ confinedWeightProb n K a 1 u w) hmem]; ring
        _ ≤ 1 - eta * eta ^ j := by
            have h1 := sum_confinedWeightProb_le_one hn hK a 1 u
            have h2 : eta * eta ^ j ≤ confinedWeightProb n K a 1 u (2 * u) * eta ^ j :=
              mul_le_mul_of_nonneg_right h2u_c1 (pow_nonneg heta_pos.le j)
            linarith
        _ = 1 - eta ^ (j + 1) := by rw [pow_succ']

private lemma confinedWeightProb_block_iter_le {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    (a M : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ u : ℕ, a ≤ u → 2 * u < n →
      ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a M u v ≤ q) :
    ∀ b w₀ : ℕ,
      ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a (b * M) w₀ v ≤ q ^ b := by
  intro b; induction b with
  | zero =>
    intro w₀; simp only [Nat.zero_mul, pow_zero]
    exact sum_confinedWeightProb_le_one hn hK a 0 w₀
  | succ b ih =>
    intro w₀
    rw [Nat.succ_mul]
    have hadd : ∀ v : ℕ, confinedWeightProb n K a (b * M + M) w₀ v =
        ∑ u ∈ Finset.range (n + 1),
          confinedWeightProb n K a (b * M) w₀ u * confinedWeightProb n K a M u v :=
      fun v ↦ confinedWeightProb_add K a (b * M) M w₀ v
    simp_rw [hadd]
    rw [Finset.sum_comm]
    have hcomm :
        (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
            confinedWeightProb n K a (b * M) w₀ u * confinedWeightProb n K a M u v) =
          ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a (b * M) w₀ u *
            ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a M u v :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    have hterm : ∀ u ∈ Finset.range (n + 1),
        confinedWeightProb n K a (b * M) w₀ u *
            (∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a M u v) ≤
          confinedWeightProb n K a (b * M) w₀ u * q := fun u _ ↦ by
      by_cases hu : a ≤ u ∧ 2 * u < n
      · exact mul_le_mul_of_nonneg_left (hstep u hu.1 hu.2)
          (confinedWeightProb_nonneg hK a (b * M) w₀ u)
      · rw [confinedWeightProb_eq_zero_of_notMem K a (b * M) w₀ u hu]; simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih w₀) hq

/-! ### 2. Regime Helpers and Main Theorem: Lemma 3.9 -/

private lemma escape_oneStep_large_a {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {C_hi : ℝ} (hC_hi : 0 < C_hi)
    (h1 : 2 * C_hi ≤ ((1 - K (true, true) (true, true)) / 4) ^ 2 / 64 *
      Real.log (1 + (1 - K (true, true) (true, true)) / 4))
    (h2 : 2 * C_hi ≤ ((1 - K (true, true) (true, true)) / 4) ^ 2 / 64)
    {a₀ a' u : ℕ} (ha₀ : Real.log 2 / C_hi ≤ (a₀ : ℝ))
    (ha'1 : 1 ≤ a') (ha'₀ : a₀ ≤ a') (ha'u : a' ≤ u) (hu : 2 * u < n) :
    let gamma := (1 - K (true, true) (true, true)) / 4
    let theta := gamma ^ 2 / 64
    ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n),
        weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a' : ℝ)) ≤
      Real.exp (-C_hi * (a' : ℝ)) := by
  intro gamma theta
  have h1mp : 0 < 1 - K (true, true) (true, true) := sub_pos.mpr hK.p11_lt_one
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  refine (relRatio_sum_le_split hn hK ha'1 ha'u hu).trans ?_
  have hsum2 :
      Real.exp (-theta * Real.log (1 + gamma) * (a' : ℝ)) +
          Real.exp (-gamma ^ 2 * (u : ℝ) / 32) * ((u : ℝ) / (a' : ℝ)) ^ (theta * (a' : ℝ)) ≤
        Real.exp (-theta * Real.log (1 + gamma) * (a' : ℝ)) +
          Real.exp (-gamma ^ 2 * (a' : ℝ) / 64) :=
    add_le_add le_rfl (exp_gamma_rpow_le hgamma ha'1 ha'u)
  refine hsum2.trans ?_
  have ha'_log : Real.log 2 ≤ C_hi * (a' : ℝ) := by
    have ha'r : Real.log 2 / C_hi ≤ (a' : ℝ) := ha₀.trans (by exact_mod_cast ha'₀)
    exact (div_le_iff₀' hC_hi).mp ha'r
  have hhalf_hi : Real.exp (-C_hi * (a' : ℝ)) ≤ 1 / 2 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by norm_num), Real.log_exp,
      one_div, Real.log_inv]
    linarith
  have ha'_nn : 0 ≤ (a' : ℝ) := Nat.cast_nonneg _
  have hspl : Real.exp (-(2 * C_hi) * (a' : ℝ)) =
      Real.exp (-C_hi * (a' : ℝ)) * Real.exp (-C_hi * (a' : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht1 : Real.exp (-theta * Real.log (1 + gamma) * (a' : ℝ)) ≤
      1 / 2 * Real.exp (-C_hi * (a' : ℝ)) := by
    have hexp2 : Real.exp (-theta * Real.log (1 + gamma) * (a' : ℝ)) ≤
        Real.exp (-(2 * C_hi) * (a' : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : 2 * C_hi * (a' : ℝ) ≤ theta * Real.log (1 + gamma) * (a' : ℝ) :=
        mul_le_mul_of_nonneg_right h1 ha'_nn
      linarith
    exact hexp2.trans (hspl ▸ mul_le_mul_of_nonneg_right hhalf_hi (Real.exp_pos _).le)
  have ht2 : Real.exp (-gamma ^ 2 * (a' : ℝ) / 64) ≤
      1 / 2 * Real.exp (-C_hi * (a' : ℝ)) := by
    have hexp2 : Real.exp (-gamma ^ 2 * (a' : ℝ) / 64) ≤
        Real.exp (-(2 * C_hi) * (a' : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : 2 * C_hi * (a' : ℝ) ≤ gamma ^ 2 / 64 * (a' : ℝ) :=
        mul_le_mul_of_nonneg_right h2 ha'_nn
      linarith
    exact hexp2.trans (hspl ▸ mul_le_mul_of_nonneg_right hhalf_hi (Real.exp_pos _).le)
  linarith

private lemma escape_oneStep_large_u {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {a₀ u₀ a' u : ℕ} (ha₀ : 1 ≤ a₀)
    (hu₀ : 64 * Real.log (2 / (1 - Real.exp (-(((1 - K (true, true) (true, true)) / 4) ^ 2 /
        64) * Real.log (1 + (1 - K (true, true) (true, true)) / 4)))) /
      ((1 - K (true, true) (true, true)) / 4) ^ 2 ≤ (u₀ : ℝ))
    (ha'1 : 1 ≤ a') (ha'₀ : a' ≤ a₀) (ha'u : a' ≤ u) (hu₀u : u₀ ≤ u) (hu : 2 * u < n) :
    let gamma := (1 - K (true, true) (true, true)) / 4
    let theta := gamma ^ 2 / 64
    let q₁ := Real.exp (-theta * Real.log (1 + gamma))
    let C_mid := -Real.log ((1 + q₁) / 2) / (a₀ : ℝ)
    ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n),
        weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a' : ℝ)) ≤
      Real.exp (-C_mid * (a' : ℝ)) := by
  intro gamma theta q₁ C_mid
  have h1mp : 0 < 1 - K (true, true) (true, true) := sub_pos.mpr hK.p11_lt_one
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have hlog1g : 0 < Real.log (1 + gamma) := Real.log_pos (by linarith)
  have hq₁_pos : 0 < q₁ := Real.exp_pos _
  have hq₁_lt : q₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [htheta, hlog1g])
  refine (relRatio_sum_le_split hn hK ha'1 ha'u hu).trans ?_
  have ht1 : Real.exp (-theta * Real.log (1 + gamma) * (a' : ℝ)) ≤ q₁ := by
    dsimp [q₁]
    refine Real.exp_le_exp.mpr ?_
    have ha1r : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'1
    have hneg : -(theta * Real.log (1 + gamma)) * (a' : ℝ) ≤
        -(theta * Real.log (1 + gamma)) * 1 :=
      mul_le_mul_of_nonpos_left ha1r (neg_nonpos.mpr (mul_pos htheta hlog1g).le)
    linarith
  have h2_le : Real.exp (-gamma ^ 2 * (u : ℝ) / 64) ≤ (1 - q₁) / 2 := by
    have hur_ge : 64 * Real.log (2 / (1 - q₁)) / gamma ^ 2 ≤ (u : ℝ) :=
      hu₀.trans (by exact_mod_cast hu₀u)
    have hmul_u : Real.log (2 / (1 - q₁)) ≤ gamma ^ 2 * (u : ℝ) / 64 := by
      have h : 64 * Real.log (2 / (1 - q₁)) ≤ (u : ℝ) * gamma ^ 2 :=
        (div_le_iff₀ (pow_pos hgamma 2)).mp hur_ge
      linarith
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by linarith), Real.log_exp,
      show (1 - q₁) / 2 = (2 / (1 - q₁))⁻¹ by field_simp, Real.log_inv]
    linarith
  have hexp_u : Real.exp (-gamma ^ 2 * (u : ℝ) / 32) *
      ((u : ℝ) / (a' : ℝ)) ^ (theta * (a' : ℝ)) ≤ (1 - q₁) / 2 := by
    have har : (0 : ℝ) < a' := by exact_mod_cast ha'1
    have hur : (0 : ℝ) < u := by exact_mod_cast le_trans ha'1 ha'u
    have hdiv_pos : 0 < (u : ℝ) / (a' : ℝ) := div_pos hur har
    have hlog : Real.log ((u : ℝ) / (a' : ℝ)) ≤ (u : ℝ) / (a' : ℝ) :=
      (Real.log_le_sub_one_of_pos hdiv_pos).trans (by linarith)
    have hta : 0 ≤ theta * (a' : ℝ) := by positivity
    have hmul : theta * (a' : ℝ) * Real.log ((u : ℝ) / (a' : ℝ)) ≤
        gamma ^ 2 * (u : ℝ) / 64 := by
      calc theta * (a' : ℝ) * Real.log ((u : ℝ) / (a' : ℝ))
          ≤ theta * (a' : ℝ) * ((u : ℝ) / (a' : ℝ)) := mul_le_mul_of_nonneg_left hlog hta
        _ = gamma ^ 2 * (u : ℝ) / 64 := by dsimp [theta]; field_simp [har.ne']
    have hle : Real.exp (-gamma ^ 2 * (u : ℝ) / 32) *
        ((u : ℝ) / (a' : ℝ)) ^ (theta * (a' : ℝ)) ≤ Real.exp (-gamma ^ 2 * (u : ℝ) / 64) := by
      rw [Real.rpow_def_of_pos hdiv_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_; linarith
    exact hle.trans h2_le
  have hmid_exp : (1 + q₁) / 2 ≤ Real.exp (-C_mid * (a' : ℝ)) := by
    have hlog_neg : Real.log ((1 + q₁) / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    have hC_mid : 0 < C_mid := div_pos (neg_pos.mpr hlog_neg) (by exact_mod_cast ha₀)
    have hexp_eq : (1 + q₁) / 2 = Real.exp (-C_mid * (a₀ : ℝ)) := by
      have ha₀nz : (a₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : a₀ ≠ 0)
      dsimp [C_mid]
      rw [show -(-Real.log ((1 + q₁) / 2) / (a₀ : ℝ)) * (a₀ : ℝ) =
          Real.log ((1 + q₁) / 2) by field_simp [ha₀nz], Real.exp_log (by linarith)]
    rw [hexp_eq]
    refine Real.exp_le_exp.mpr ?_
    have ha'le : (a' : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha'₀
    have hneg : -C_mid * (a₀ : ℝ) ≤ -C_mid * (a' : ℝ) :=
      mul_le_mul_of_nonpos_left ha'le (neg_nonpos.mpr hC_mid.le)
    exact hneg
  linarith

private lemma escape_oneStep_small_u {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {a₀ U a' u : ℕ} (hU : 1 ≤ U) (ha'1 : 1 ≤ a') (ha'₀ : a' ≤ a₀)
    (ha'u : a' ≤ u) (huU : u ≤ U) (hu : 2 * u < n)
    (hn_eps : let gamma := (1 - K (true, true) (true, true)) / 4
      let theta := gamma ^ 2 / 64
      let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
      let C_lo := (p12 * theta / (2 * ((U : ℝ) + 1))) / 2
      (U : ℝ) ^ 2 * (U : ℝ) ^ (theta * (a₀ : ℝ)) ≤
        ((1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a₀ : ℝ))) * (n : ℝ)) :
    let gamma := (1 - K (true, true) (true, true)) / 4
    let theta := gamma ^ 2 / 64
    let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
    let C_lo := (p12 * theta / (2 * ((U : ℝ) + 1))) / 2
    ∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n),
        weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a' : ℝ)) ≤
      Real.exp (-C_lo * (a' : ℝ)) := by
  intro gamma theta p12 C_lo
  have hK' := hK.symmetrize
  have h1mp : 0 < 1 - K (true, true) (true, true) := sub_pos.mpr hK.p11_lt_one
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have htheta : 0 < theta := by dsimp [theta]; positivity
  let C_g : ℝ := p12 * theta / (2 * ((U : ℝ) + 1))
  have hC_g : 0 < C_g := by dsimp [C_g, p12]; positivity
  have hC_lo : 0 < C_lo := by dsimp [C_lo]; exact div_pos hC_g (by norm_num)
  let K' := symmetrizeTwoBitKernel K
  let y₀ := canonicalWeightString n u
  let bad := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ has11Pair n y₀ σ)
  have hsum_rew :
      (∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n),
          weightChainKernel n K u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a' : ℝ))) =
        (∑ σ : Equiv.Perm (Fin n), ∑ z ∈ Finset.univ.filter
            (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
            stringChainCondProb K' σ y₀ z *
              ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ))) / (n.factorial : ℝ) := by
    simp_rw [← weightChainKernel_symmetrizeTwoBitKernel n K]
    have h1 :
        (∑ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n),
            weightChainKernel n K' u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a' : ℝ))) =
          ∑ z ∈ Finset.univ.filter
              (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
              stringChainKernel K' y₀ z *
                ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ)) := by
      have hterm_ℓ : ∀ ℓ ∈ (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n),
          weightChainKernel n K' u ℓ * ((u : ℝ) / (ℓ : ℝ)) ^ (theta * (a' : ℝ)) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ bitStringWeight z = ℓ),
              stringChainKernel K' y₀ z *
                ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ)) := fun ℓ _ ↦ by
        have hu_le : u ≤ n := by omega
        rw [weightChainKernel_def]; simp only [hu_le, ↓reduceIte, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hterm_ℓ, ← Finset.sum_fiberwise_of_maps_to
        (t := (Finset.range (n + 1)).filter (fun ℓ : ℕ ↦ a' ≤ ℓ ∧ 2 * ℓ < n))
        (g := bitStringWeight) (fun z hz ↦ by
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bitStringWeight_le z)), hz.2⟩)]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr (by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨by rw [h]; exact (Finset.mem_filter.mp hℓ).2, h⟩, fun h ↦ h.2⟩)
        fun _ _ ↦ rfl
    rw [h1]
    simp_rw [stringChainKernel_def, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum_rew, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun σ ↦ has11Pair n y₀ σ), add_div]
  have hbad_bound :
      (∑ σ ∈ bad, ∑ z ∈ Finset.univ.filter
          (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
          stringChainCondProb K' σ y₀ z *
            ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ))) / (n.factorial : ℝ) ≤
        ((U : ℝ) ^ 2 / (n : ℝ)) * (U : ℝ) ^ (theta * (a₀ : ℝ)) := by
    have hσ_le : ∀ σ ∈ bad,
        (∑ z ∈ Finset.univ.filter
            (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
            stringChainCondProb K' σ y₀ z *
              ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ))) ≤
          (U : ℝ) ^ (theta * (a₀ : ℝ)) := fun σ _ ↦ by
      have hterm : ∀ z ∈ Finset.univ.filter
          (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
          stringChainCondProb K' σ y₀ z *
              ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ)) ≤
            stringChainCondProb K' σ y₀ z * (U : ℝ) ^ (theta * (a₀ : ℝ)) := fun z hz ↦ by
        have hzpos : (1 : ℝ) ≤ (bitStringWeight z : ℝ) := by
          exact_mod_cast le_trans ha'1 (Finset.mem_filter.mp hz).2.1
        have hdiv_le : (u : ℝ) / (bitStringWeight z : ℝ) ≤ (U : ℝ) :=
          (div_le_self (by positivity) hzpos).trans (by exact_mod_cast huU)
        have hp1 : ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ)) ≤
            (U : ℝ) ^ (theta * (a' : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        have hp2 : (U : ℝ) ^ (theta * (a' : ℝ)) ≤ (U : ℝ) ^ (theta * (a₀ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hU)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast ha'₀) htheta.le)
        exact mul_le_mul_of_nonneg_left (hp1.trans hp2) (stringChainCondProb_nonneg hK' σ y₀ z)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_of_le_one_left (by positivity) ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ stringChainCondProb_nonneg hK' σ y₀ _)).trans_eq
        (sum_stringChainCondProb hn hK' σ y₀)
    refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum hσ_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((card_has11Pair_div_le (n := n) (u := u) (by omega) (by omega)).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast huU) 2)
          (Nat.cast_nonneg _)))
      (by positivity)
  have hgood_bound :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ¬has11Pair n y₀ σ),
          ∑ z ∈ Finset.univ.filter
            (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
            stringChainCondProb K' σ y₀ z *
              ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ))) / (n.factorial : ℝ) ≤
        Real.exp (-C_g * (a' : ℝ)) := by
    have hgood_le : ∀ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) ↦ ¬has11Pair n y₀ σ),
        (∑ z ∈ Finset.univ.filter
            (fun z : Fin n → Bool ↦ a' ≤ bitStringWeight z ∧ 2 * bitStringWeight z < n),
            stringChainCondProb K' σ y₀ z *
              ((u : ℝ) / (bitStringWeight z : ℝ)) ^ (theta * (a' : ℝ))) ≤
          Real.exp (-C_g * (a' : ℝ)) := fun σ hσ ↦
      goodPerm_relRatio_le hn hK ha'1 ha'u huU hu (Finset.mem_filter.mp hσ).2
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hgood_le) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq
      (by simp [Fintype.card_perm, Fintype.card_fin])
  have hfirst : Real.exp (-C_g * (a' : ℝ)) ≤
      Real.exp (-C_lo) * Real.exp (-C_lo * (a' : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have ha'1_r : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'1
    have hmul : C_lo * 1 ≤ C_lo * (a' : ℝ) := mul_le_mul_of_nonneg_left ha'1_r hC_lo.le
    have hCg_eq : C_g = 2 * C_lo := by dsimp [C_lo, C_g]; ring
    rw [hCg_eq]; linarith
  have hsecond : ((U : ℝ) ^ 2 / (n : ℝ)) * (U : ℝ) ^ (theta * (a₀ : ℝ)) ≤
      (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a' : ℝ)) := by
    have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hN_eps : ((U : ℝ) ^ 2 * (U : ℝ) ^ (theta * (a₀ : ℝ))) / (n : ℝ) ≤
        (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a₀ : ℝ)) :=
      (div_le_iff₀ hnr).mpr hn_eps
    have h1 : 0 ≤ 1 - Real.exp (-C_lo) :=
      sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC_lo)).le
    have ha'le : (a' : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha'₀
    have heps_le : (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a₀ : ℝ)) ≤
        (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a' : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h1
      exact mul_le_mul_of_nonpos_left ha'le (neg_nonpos.mpr hC_lo.le)
    calc ((U : ℝ) ^ 2 / (n : ℝ)) * (U : ℝ) ^ (theta * (a₀ : ℝ))
        = ((U : ℝ) ^ 2 * (U : ℝ) ^ (theta * (a₀ : ℝ))) / (n : ℝ) := by ring
      _ ≤ (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a₀ : ℝ)) := hN_eps
      _ ≤ (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a' : ℝ)) := heps_le
  linarith

private lemma escape_confined_potential_iter {n : ℕ}
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {theta C_rate : ℝ} {a w₀ : ℕ}
    (haw : a ≤ w₀) (hw_half : 2 * w₀ < n) (hw_le : w₀ ≤ n)
    (h1step : ∀ u : ℕ, a ≤ u → 2 * u < n →
      ∑ ℓ ∈ Finset.range (n + 1), weightChainKernel n K u ℓ * escapePotential n theta a ℓ ≤
        Real.exp (-C_rate * (a : ℝ)) * escapePotential n theta a u)
    (s : ℕ) :
    ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a s w₀ u * escapePotential n theta a u ≤
      Real.exp (-C_rate * (a : ℝ) * (s : ℝ)) * escapePotential n theta a w₀ := by
  induction s with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    rw [Finset.sum_eq_single w₀]
    · simp only [confinedWeightProb_zero]
      split_ifs with h
      · simp
      · exfalso; exact h ⟨haw, hw_half, trivial⟩
    · intro u _ hu; simp [confinedWeightProb_zero, hu.symm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hw_le))).elim
  | succ s ih =>
    have hstep_s :
        ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a (s + 1) w₀ u *
            escapePotential n theta a u =
          ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a s w₀ v *
            ∑ u ∈ Finset.range (n + 1),
              weightChainKernel n K v u * escapePotential n theta a u := by
      have hrew : ∀ u ∈ Finset.range (n + 1),
          confinedWeightProb n K a (s + 1) w₀ u * escapePotential n theta a u =
            (∑ v ∈ Finset.range (n + 1),
              confinedWeightProb n K a s w₀ v * weightChainKernel n K v u) *
              escapePotential n theta a u := fun u _ ↦ by
        rw [confinedWeightProb_succ]
        split_ifs with hu
        · rfl
        · rw [escapePotential_def]; simp [hu]
      rw [Finset.sum_congr rfl hrew]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep_s]
    have hinner : ∀ v ∈ Finset.range (n + 1),
        confinedWeightProb n K a s w₀ v *
            (∑ u ∈ Finset.range (n + 1), weightChainKernel n K v u * escapePotential n theta a u) ≤
          confinedWeightProb n K a s w₀ v *
            (Real.exp (-C_rate * (a : ℝ)) * escapePotential n theta a v) := fun v _ ↦ by
      by_cases hv : a ≤ v ∧ 2 * v < n
      · exact mul_le_mul_of_nonneg_left (h1step v hv.1 hv.2)
          (confinedWeightProb_nonneg hK a s w₀ v)
      · rw [confinedWeightProb_eq_zero_of_notMem K a s w₀ v hv]; simp
    refine (Finset.sum_le_sum hinner).trans ?_
    have hfac : (∑ v ∈ Finset.range (n + 1),
        confinedWeightProb n K a s w₀ v *
          (Real.exp (-C_rate * (a : ℝ)) * escapePotential n theta a v)) =
        Real.exp (-C_rate * (a : ℝ)) *
          ∑ v ∈ Finset.range (n + 1),
            confinedWeightProb n K a s w₀ v * escapePotential n theta a v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring

private lemma escape_small_n_bound {n : ℕ} (hn : Even n)
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m : ℝ} (hm : 0 < m) {N₀ : ℕ} (hN₀4 : 4 ≤ N₀) (hn4 : 4 ≤ n) (hn_lt : n < N₀)
    {a w₀ t : ℕ} (ha1 : 1 ≤ a) (haw : a ≤ w₀) (hw_half : 2 * w₀ < n)
    (ht_ge : let p12 := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
      let delta₀ := (p12 ^ N₀ / (N₀.factorial : ℝ)) ^ N₀
      (N₀ : ℝ) * ((m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) + 1) ≤ (t : ℝ)) :
    ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a t w₀ u ≤ (n : ℝ) ^ (-m * (a : ℝ)) := by
  let p12 : ℝ := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
  let delta₀ : ℝ := (p12 ^ N₀ / (N₀.factorial : ℝ)) ^ N₀
  change (N₀ : ℝ) * ((m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) + 1) ≤ (t : ℝ)
    at ht_ge
  obtain ⟨_, _, hp12_pos, hp12_le⟩ := symmetrizeTwoBitKernel_to_11_vals hK
  let eta := p12 ^ N₀ / (N₀.factorial : ℝ)
  have heta_pos : 0 < eta := by dsimp [eta, p12]; positivity
  have heta_lt1 : eta < 1 := by
    dsimp [eta]
    have hfact24 : (24 : ℝ) ≤ (N₀.factorial : ℝ) := by
      exact_mod_cast (show 24 ≤ N₀.factorial from
        (by decide : 24 = Nat.factorial 4).symm ▸ Nat.factorial_le hN₀4)
    have hp1 : p12 ^ N₀ ≤ 1 := pow_le_one₀ hp12_pos.le hp12_le
    rw [div_lt_one (by positivity)]; linarith
  have hdelta₀_pos : 0 < delta₀ := pow_pos heta_pos N₀
  have hdelta₀_lt1 : delta₀ < 1 := pow_lt_one₀ heta_pos.le heta_lt1 (by omega)
  have hlog_neg : Real.log (1 - delta₀) < 0 := Real.log_neg (by linarith) (by linarith)
  have hdoub := confinedWeightProb_doubling_le hn hK hn_lt.le
  have hblock : ∀ u : ℕ, a ≤ u → 2 * u < n →
      ∑ v ∈ Finset.range (n + 1), confinedWeightProb n K a N₀ u v ≤ 1 - delta₀ := by
    intro u hau hu
    have hn_pow : n ≤ 2 * (2 ^ n * u) := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 1 ≤ u := le_trans ha1 hau
      calc n ≤ 2 ^ n := h1.le
        _ ≤ 2 * (2 ^ n * u) := by nlinarith
    have hle_sub := confinedWeightProb_le_of_add hn hK a n (N₀ - n) u
    rw [Nat.add_sub_cancel' hn_lt.le] at hle_sub
    refine hle_sub.trans ?_
    have hsub := hdoub n a u ha1 hau hu hn_pow
    refine hsub.trans ?_
    have heta_pow : delta₀ ≤ eta ^ n := pow_le_pow_of_le_one heta_pos.le heta_lt1.le hn_lt.le
    linarith
  let b : ℕ := t / N₀
  have hb_mul : b * N₀ ≤ t := Nat.div_mul_le_self t N₀
  have hstep_b := confinedWeightProb_le_of_add hn hK a (b * N₀) (t - b * N₀) w₀
  rw [Nat.add_sub_cancel' hb_mul] at hstep_b
  refine hstep_b.trans
    ((confinedWeightProb_block_iter_le hn hK a N₀ (by linarith) hblock b w₀).trans ?_)
  have hb_real :
      (m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) ≤ (b : ℝ) := by
    have hN₀_pos : (0 : ℝ) < N₀ := by positivity
    have hlt_b_nat : t < (b + 1) * N₀ := by
      dsimp only [b]
      nlinarith [Nat.div_add_mod t N₀, Nat.mod_lt t (by omega : 0 < N₀)]
    have hlt_b : (t : ℝ) < ((b : ℝ) + 1) * (N₀ : ℝ) := by exact_mod_cast hlt_b_nat
    have h1 : (m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) + 1 <
        (b : ℝ) + 1 := by
      nlinarith
    linarith
  have hnr : (0 : ℝ) < n := by positivity
  rw [← Real.rpow_natCast (1 - delta₀) b, Real.rpow_def_of_pos (by linarith),
    Real.rpow_def_of_pos hnr]
  refine Real.exp_le_exp.mpr ?_
  have hlog_b : (b : ℝ) * Real.log (1 - delta₀) ≤ -(m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) := by
    have hneg : 0 < -Real.log (1 - delta₀) := neg_pos.mpr hlog_neg
    linarith [(div_le_iff₀ hneg).mp hb_real]
  have haN : (a : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show a ≤ N₀ by omega)
  have hlogN : Real.log n ≤ Real.log (N₀ : ℝ) := Real.log_le_log hnr (by exact_mod_cast hn_lt.le)
  have hlogn_pos : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
  have hmn_le : m * (a : ℝ) * Real.log n ≤ m * (N₀ : ℝ) * Real.log (N₀ : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left haN hm.le) hlogN hlogn_pos (by positivity)
  linarith

/-- **Lemma 3.9 (Logarithmic escape-time bound, lines 846–910)**:
for any reversible two-bit kernel $K$ and any $m > 0$, there exists $c > 0$ depending only on $m$
and $K$ such that for every even $n$, every $a, w_0 \in \{0, \dots, n\}$ with
$1 \le a \le w_0 < n / 2$, and every $t \ge c \log n$,
$\Pr_{w_0}[T_{\mathrm{esc}}(w_0, [a, n/2)) > t] \le n^{-ma}$. -/
theorem weightChainHittingTail_escape_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {m : ℝ} (hm : 0 < m) :
    ∃ c > 0, ∀ {n : ℕ} (hn : Even n) (a w₀ : Fin (n + 1)) (t : ℕ),
      1 ≤ a.1 → a.1 ≤ w₀.1 → 2 * w₀.1 < n →
      c * Real.log n ≤ (t : ℝ) →
      weightChainHittingTailProb hn hK w₀ (escapeIntervalCompl n a.1) t ≤
        (n : ℝ) ^ (-m * (a.1 : ℝ)) := by
  let gamma : ℝ := (1 - K (true, true) (true, true)) / 4
  let theta : ℝ := gamma ^ 2 / 64
  have h1mp : 0 < 1 - K (true, true) (true, true) := sub_pos.mpr hK.p11_lt_one
  have hgamma : 0 < gamma := by dsimp [gamma]; positivity
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have hlog1g : 0 < Real.log (1 + gamma) := Real.log_pos (by linarith)
  let C_hi : ℝ := min (theta * Real.log (1 + gamma)) (gamma ^ 2 / 64) / 2
  have hC_hi : 0 < C_hi := by dsimp [C_hi]; positivity
  let a₀ : ℕ := Nat.ceil (Real.log 2 / C_hi) + 1
  have ha₀_pos : 1 ≤ a₀ := Nat.le_add_left 1 _
  let q₁ : ℝ := Real.exp (-theta * Real.log (1 + gamma))
  have hq₁_pos : 0 < q₁ := Real.exp_pos _
  have hq₁_lt : q₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [htheta, hlog1g])
  let u₀ : ℕ := Nat.ceil (64 * Real.log (2 / (1 - q₁)) / gamma ^ 2) + 1
  let C_mid : ℝ := -Real.log ((1 + q₁) / 2) / (a₀ : ℝ)
  have hC_mid : 0 < C_mid := div_pos
    (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) (by exact_mod_cast ha₀_pos)
  let U : ℕ := max a₀ u₀
  have hU1 : 1 ≤ U := ha₀_pos.trans (le_max_left _ _)
  obtain ⟨_, _, hp12_pos, hp12_le⟩ := symmetrizeTwoBitKernel_to_11_vals hK
  let p12 : ℝ := (3 : ℝ) / 2 * (1 - K (true, true) (true, true))
  let C_lo : ℝ := (p12 * theta / (2 * ((U : ℝ) + 1))) / 2
  have hC_lo : 0 < C_lo := by dsimp [C_lo, p12]; positivity
  let eps : ℝ := (1 - Real.exp (-C_lo)) * Real.exp (-C_lo * (a₀ : ℝ))
  have heps : 0 < eps :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC_lo))) (Real.exp_pos _)
  let N₀ : ℕ := max (max (2 * U + 2) 4)
    (Nat.ceil ((U : ℝ) ^ 2 * (U : ℝ) ^ (theta * (a₀ : ℝ)) / eps) + 1)
  have hN₀_ge4 : 4 ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  let C_rate : ℝ := min C_hi (min C_mid C_lo)
  have hC_rate : 0 < C_rate := lt_min hC_hi (lt_min hC_mid hC_lo)
  let c_large : ℝ := (m + theta) / C_rate
  have hc_large : 0 < c_large := div_pos (add_pos hm htheta) hC_rate
  let eta : ℝ := p12 ^ N₀ / (N₀.factorial : ℝ)
  have heta_pos : 0 < eta := by dsimp [eta]; positivity
  have heta_lt1 : eta < 1 := by
    dsimp [eta]
    have hfact24 : (24 : ℝ) ≤ (N₀.factorial : ℝ) := by
      exact_mod_cast (show 24 ≤ N₀.factorial from
        (by decide : 24 = Nat.factorial 4).symm ▸ Nat.factorial_le hN₀_ge4)
    rw [div_lt_one (by positivity)]; linarith [pow_le_one₀ hp12_pos.le hp12_le (n := N₀)]
  let delta₀ : ℝ := eta ^ N₀
  have hdelta₀_pos : 0 < delta₀ := pow_pos heta_pos N₀
  have hdelta₀_lt1 : delta₀ < 1 := pow_lt_one₀ heta_pos.le heta_lt1 (by omega)
  have hlog_neg : Real.log (1 - delta₀) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c_small : ℝ :=
    (N₀ : ℝ) * ((m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) + 1) /
      Real.log 4
  have hc_small : 0 < c_small := by
    have hN₀r : (1 : ℝ) < N₀ := by exact_mod_cast (by omega : 1 < N₀)
    have hlogN₀ : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀r
    have hneg : 0 < -Real.log (1 - delta₀) := neg_pos.mpr hlog_neg
    dsimp [c_small]; positivity
  let c : ℝ := max c_large c_small
  refine ⟨c, lt_of_lt_of_le hc_large (le_max_left _ _), fun {n} hn a w₀ t ha1 haw hw_half ht ↦ ?_⟩
  have hn4 : 4 ≤ n := by obtain ⟨k, hk⟩ := hn; omega
  have hnr : (0 : ℝ) < n := by positivity
  rw [weightChainHittingTail_escape_eq_sum_confined hn hK w₀ a.1 t]
  by_cases hn_big : N₀ ≤ n
  · have h1step : ∀ u : ℕ, a.1 ≤ u → 2 * u < n →
        ∑ ℓ ∈ Finset.range (n + 1), weightChainKernel n K u ℓ * escapePotential n theta a.1 ℓ ≤
          Real.exp (-C_rate * (a.1 : ℝ)) * escapePotential n theta a.1 u := by
      intro u hau hu
      have hu1 : 1 ≤ u := le_trans ha1 hau
      rw [oneStep_potential_eq_of_low theta hau hu hu1, mul_comm (Real.exp (-C_rate * (a.1 : ℝ)))]
      refine mul_le_mul_of_nonneg_left ?_ escapePotential_nonneg
      by_cases ha₀_le : a₀ ≤ a.1
      · have hhi := escape_oneStep_large_a hn hK hC_hi
          (by change 2 * C_hi ≤ theta * Real.log (1 + gamma)
              dsimp [C_hi]
              linarith [min_le_left (theta * Real.log (1 + gamma)) (gamma ^ 2 / 64)])
          (by change 2 * C_hi ≤ gamma ^ 2 / 64
              dsimp [C_hi]
              linarith [min_le_right (theta * Real.log (1 + gamma)) (gamma ^ 2 / 64)])
          (Nat.le_ceil _ |>.trans (by exact_mod_cast Nat.le_add_right _ 1))
          ha1 ha₀_le hau hu
        refine hhi.trans (Real.exp_le_exp.mpr ?_)
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)
      · have ha'₀ : a.1 ≤ a₀ := (not_le.mp ha₀_le).le
        by_cases hu₀_le : u₀ ≤ u
        · have hmid := escape_oneStep_large_u hn hK ha₀_pos
            (Nat.le_ceil _ |>.trans (by exact_mod_cast Nat.le_add_right _ 1))
            ha1 ha'₀ hau hu₀_le hu
          refine hmid.trans (Real.exp_le_exp.mpr ?_)
          exact mul_le_mul_of_nonneg_right
            (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))) (Nat.cast_nonneg _)
        · have huU : u ≤ U := (not_le.mp hu₀_le).le.trans (le_max_right _ _)
          have hn_eps : (U : ℝ) ^ 2 * (U : ℝ) ^ (theta * (a₀ : ℝ)) ≤ eps * (n : ℝ) := by
            have hn_ge : (U : ℝ) ^ 2 * (U : ℝ) ^ (theta * (a₀ : ℝ)) / eps ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (by
                exact_mod_cast le_trans ((Nat.le_add_right _ 1).trans (le_max_right _ _)) hn_big)
            exact ((div_le_iff₀ heps).mp hn_ge).trans_eq (mul_comm _ _)
          have hlo := escape_oneStep_small_u hn hK hU1 ha1 ha'₀ hau huU hu hn_eps
          refine hlo.trans (Real.exp_le_exp.mpr ?_)
          exact mul_le_mul_of_nonneg_right
            (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))) (Nat.cast_nonneg _)
    have hpot := escape_confined_potential_iter hK haw hw_half
      (Nat.lt_succ_iff.mp w₀.2) h1step t
    have hmarkov : ∑ u ∈ Finset.range (n + 1), confinedWeightProb n K a.1 t w₀.1 u ≤
        ∑ u ∈ Finset.range (n + 1),
          confinedWeightProb n K a.1 t w₀.1 u * escapePotential n theta a.1 u := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hu : a.1 ≤ u ∧ 2 * u < n
      · exact le_mul_of_one_le_right (confinedWeightProb_nonneg hK a.1 t w₀.1 u)
          (one_le_escapePotential htheta.le hu.1 hu.2)
      · rw [confinedWeightProb_eq_zero_of_notMem K a.1 t w₀.1 u hu]; simp
    refine hmarkov.trans (hpot.trans ?_)
    have hpot_le := escapePotential_le_rpow (n := n) htheta.le (a := a.1) (le_trans ha1 haw)
    refine (mul_le_mul_of_nonneg_left hpot_le (Real.exp_pos _).le).trans ?_
    rw [Real.rpow_def_of_pos hnr, Real.rpow_def_of_pos hnr, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlogn_pos : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    have ht_large : c_large * Real.log n ≤ (t : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogn_pos).trans ht
    have ht_rate : (m + theta) * Real.log n ≤ C_rate * (t : ℝ) := by
      have hdiv : (m + theta) * Real.log n / C_rate ≤ (t : ℝ) := by
        simpa [c_large, div_mul_eq_mul_div] using ht_large
      exact (div_le_iff₀' hC_rate).mp hdiv
    have hmul_a : ((m + theta) * Real.log n) * (a.1 : ℝ) ≤ (C_rate * (t : ℝ)) * (a.1 : ℝ) :=
      mul_le_mul_of_nonneg_right ht_rate (Nat.cast_nonneg _)
    linarith
  · rw [not_le] at hn_big
    have hlogn_pos : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    have ht_sm : c_small * Real.log n ≤ (t : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogn_pos).trans ht
    have hlog4_n : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn4)
    have ht_ge :
        (N₀ : ℝ) * ((m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) + 1) ≤
          (t : ℝ) := by
      have hc_mul : c_small * Real.log 4 ≤ c_small * Real.log n :=
        mul_le_mul_of_nonneg_left hlog4_n hc_small.le
      have h4 : c_small * Real.log 4 =
          (N₀ : ℝ) * ((m * (N₀ : ℝ) * Real.log (N₀ : ℝ)) / (-Real.log (1 - delta₀)) + 1) := by
        dsimp [c_small]; field_simp [hlog4_pos.ne']
      linarith
    exact escape_small_n_bound hn hK hm hN₀_ge4 hn4 hn_big ha1 haw hw_half ht_ge

end Papers.arxiv_2608_18536
