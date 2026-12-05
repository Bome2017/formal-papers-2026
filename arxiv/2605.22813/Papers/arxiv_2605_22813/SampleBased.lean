module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-Based Testers and Distinguishing Bounds

This module formalizes Claim 2.6 (`claim:sample_based_ub general`, `main.tex:478-490`) and
Section 4 (*Sample-Based Testers for All Affine Invariant Families*, `main.tex:835-891`) of
`arXiv:2605.22813`.

## Main results

* `distinguishProb_ge`: **Claim 2.6** (`claim:sample_based_ub general`) — $M$ uniform i.i.d.
  samples distinguish every pair of distinct functions in $\mathcal{F}$ with probability at least
  $1 - (1 - \delta)^M \binom{N}{2} \ge 1 - e^{-\delta M} N^2$.
* `sampleBased_soundness_with_eps`: **Lemma 4.1**
  (`lm: sample-based soundness with epsilon parameter`) — with
  $s \ge \ln(2|\mathcal{C}_n|)/\varepsilon$, the sample-based tester rejects every $\varepsilon$-far
  function with probability at least $1/4$ (in fact $1/2$).
* `sampleBased_oblivious_soundness`: **Lemma 4.2** (`lm: sample-based lifted codes soundness`) —
  with $s \ge 10\ln|\mathcal{C}_n|/\delta(\mathcal{C}_n)$, the sample-based tester rejects every
  $\varepsilon$-far function with probability at least $\min\{1/4,\; s\varepsilon/8\}$.
* `oblivious_sampleBased_tester`: **Theorem 4.3** (`thm: oblivious sample-based tester`) —
  repeating the oblivious tester yields a one-sided-error sample-based $\varepsilon$-tester with
  query complexity $O(s + 1/\varepsilon)$.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset

section Helpers

/-- Elementary exponential lower bound: for `0 ≤ ε ≤ 1` and `m : ℕ`,
`min (1 / 2) (m * ε / 2) ≤ 1 - (1 - ε) ^ m` (`main.tex:879`). -/
theorem one_sub_pow_ge_min {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ) :
    min ((1 : ℝ) / 2) ((m : ℝ) * ε / 2) ≤ 1 - (1 - ε) ^ m := by
  have h1 : (1 - ε) ^ m ≤ Real.exp (-(m : ℝ) * ε) := by
    have hbase : 1 - ε ≤ Real.exp (-ε) := by
      have := Real.add_one_le_exp (-ε)
      linarith
    calc
      (1 - ε) ^ m ≤ (Real.exp (-ε)) ^ m :=
        pow_le_pow_left₀ (by linarith) hbase m
      _ = Real.exp ((m : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) m).symm
      _ = Real.exp (-(m : ℝ) * ε) := by ring_nf
  by_cases hmε : (m : ℝ) * ε ≤ 1
  · -- For `0 ≤ x ≤ 1`, `exp (-x) ≤ 1 - x / 2` because `exp (-x) ≤ 1 - x + x^2 / 2`
    -- Equivalently `1 + x / 2 ≤ (1 + x / 2) ...` Wait: check `exp (-x) ≤ 1 / (1 + x) ≤ 1 - x / 2`!
    have hx0 : 0 ≤ (m : ℝ) * ε := by positivity
    have hexp_inv : Real.exp (-(m : ℝ) * ε) ≤ 1 / (1 + (m : ℝ) * ε) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((m : ℝ) * ε)])
    have hfrac : 1 / (1 + (m : ℝ) * ε) ≤ 1 - (m : ℝ) * ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact (min_le_right _ _).trans (by linarith)
  · push Not at hmε
    have hexp_le : Real.exp (-(m : ℝ) * ε) ≤ 1 / 2 := by
      have h1' : Real.exp (-(m : ℝ) * ε) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpos : (0 : ℝ) < 2 := by norm_num
        rw [one_div]
        exact inv_anti₀ hpos he
      exact h1'.trans h2'
    exact (min_le_left _ _).trans (by linarith)

variable {F : Type*} [Field F] [Fintype F]

/-- Exact probability that `M` i.i.d. uniform samples from `Fin n → F` all agree on two functions
`f, g : (Fin n → F) → F` equals `(1 - relHammingDist f g) ^ M`. -/
theorem prob_agree_on_samples {n : ℕ} (M : ℕ) (f g : (Fin n → F) → F)
    [DecidablePred (fun S : Fin M → (Fin n → F) ↦ ∀ i : Fin M, f (S i) = g (S i))] :
    ((Finset.univ.filter fun S : Fin M → (Fin n → F) ↦
        ∀ i : Fin M, f (S i) = g (S i)).card : ℝ) /
      (Fintype.card (Fin M → (Fin n → F)) : ℝ) = (1 - relHammingDist f g) ^ M := by
  classical
  let A : Finset (Fin n → F) := Finset.univ.filter fun x ↦ f x = g x
  have hflt : (Finset.univ.filter fun S : Fin M → (Fin n → F) ↦
      ∀ i : Fin M, f (S i) = g (S i)) = Fintype.piFinset (fun _ : Fin M ↦ A) := by
    ext S
    simp [A, Fintype.mem_piFinset]
  have hcard_eq :
      (@Finset.card _ (@Finset.filter _
        (fun S : Fin M → (Fin n → F) ↦ ∀ i : Fin M, f (S i) = g (S i)) _ Finset.univ)) =
      (Fintype.piFinset (fun _ : Fin M ↦ A)).card := by
    rw [← hflt]
  rw [hcard_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard_dom : Fintype.card (Fin M → (Fin n → F)) = (Fintype.card F ^ n) ^ M := by
    simp
  rw [hcard_dom]
  push_cast
  rw [← div_pow]
  congr 1
  have hsum : A.card + hammingDist f g = Fintype.card F ^ n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → F)))
      (p := fun x ↦ f x = g x)
    simpa [A, hammingDist, Fintype.card_fun] using h1
  rw [relHammingDist_eq_div]
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := card_field_pow_pos F n
  have hsumR : (A.card : ℝ) + (hammingDist f g : ℝ) = (Fintype.card F : ℝ) ^ n := by
    exact_mod_cast hsum
  field_simp
  linarith

end Helpers

section Claim26

variable {F : Type*} [Field F] [Fintype F]

/-- Event that a sample tuple `S : Fin M → (Fin n → F)` distinguishes every pair of distinct
functions in `C` (`main.tex:484`). -/
def Distinguishes {n M : ℕ} (C : Set ((Fin n → F) → F)) (S : Fin M → (Fin n → F)) : Prop :=
  ∀ f₁ ∈ C, ∀ f₂ ∈ C, f₁ ≠ f₂ → ∃ i : Fin M, f₁ (S i) ≠ f₂ (S i)

/-- Probability that `M` uniform samples distinguish every pair of distinct functions in `C`. -/
noncomputable def distinguishProb {n : ℕ} (C : Set ((Fin n → F) → F)) (M : ℕ) : ℝ :=
  ((@Finset.filter (Fin M → (Fin n → F)) (fun S ↦ Distinguishes C S)
      (Classical.decPred _) Finset.univ).card : ℝ) /
    (Fintype.card (Fin M → (Fin n → F)) : ℝ)

omit [Field F] [Fintype F] in
/-- If `S` distinguishes `C`, then at most one function in `C` agrees with `f` on `S`
(`main.tex:484`). -/
theorem unique_of_distinguishes {n M : ℕ} {C : Set ((Fin n → F) → F)} {S : Fin M → (Fin n → F)}
    (hD : Distinguishes C S) (f : (Fin n → F) → F) {g₁ g₂ : (Fin n → F) → F}
    (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C)
    (ha₁ : ∀ i, g₁ (S i) = f (S i)) (ha₂ : ∀ i, g₂ (S i) = f (S i)) : g₁ = g₂ := by
  by_contra hne
  obtain ⟨i, hi⟩ := hD g₁ hg₁ g₂ hg₂ hne
  exact hi ((ha₁ i).trans (ha₂ i).symm)

/-- **Claim 2.6** (`claim:sample_based_ub general`, `main.tex:478-490`):
Choosing `M` uniform samples with replacement from `Fin n → F`, every pair of distinct functions
in `C` disagrees on at least one sample with probability at least
`1 - (1 - δ)^M * Nat.choose N 2 ≥ 1 - exp (-δ * M) * N^2`, where `N = C.ncard` and
`δ = codeMinDist C`. -/
theorem distinguishProb_ge {n : ℕ} (C : Set ((Fin n → F) → F)) (M : ℕ) :
    1 - (1 - codeMinDist C) ^ M * ((C.ncard.choose 2 : ℕ) : ℝ) ≤ distinguishProb C M ∧
      1 - Real.exp (-codeMinDist C * (M : ℝ)) * ((C.ncard : ℝ) ^ 2) ≤
        1 - (1 - codeMinDist C) ^ M * ((C.ncard.choose 2 : ℕ) : ℝ) := by
  classical
  have hfin : C.Finite := Set.toFinite C
  let Cfin : Finset ((Fin n → F) → F) := hfin.toFinset
  have hCcard : Cfin.card = C.ncard := by
    rw [Set.ncard_eq_toFinset_card C hfin]
  have hpos_dom : (0 : ℝ) < (Fintype.card (Fin M → (Fin n → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin M → (Fin n → F))
  -- First prove the lower bound via unordered pairs `Cfin.powersetCard 2`
  have hfirst :
      1 - (1 - codeMinDist C) ^ M * ((C.ncard.choose 2 : ℕ) : ℝ) ≤ distinguishProb C M := by
    unfold distinguishProb
    set bad : Finset (Fin M → (Fin n → F)) :=
      Finset.univ.filter fun S ↦ ¬ Distinguishes C S
    set good : Finset (Fin M → (Fin n → F)) :=
      Finset.univ.filter fun S ↦ Distinguishes C S
    have hcomp : good.card + bad.card = Fintype.card (Fin M → (Fin n → F)) := by
      simpa [good, bad] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M → (Fin n → F))))
          (p := fun S ↦ Distinguishes C S)
    have hgood_eq : (good.card : ℝ) / (Fintype.card (Fin M → (Fin n → F)) : ℝ) =
        1 - (bad.card : ℝ) / (Fintype.card (Fin M → (Fin n → F)) : ℝ) := by
      have hcompR : (good.card : ℝ) + (bad.card : ℝ) =
          (Fintype.card (Fin M → (Fin n → F)) : ℝ) := by exact_mod_cast hcomp
      field_simp
      linarith
    rw [hgood_eq]
    suffices hbad : (bad.card : ℝ) / (Fintype.card (Fin M → (Fin n → F)) : ℝ) ≤
        (1 - codeMinDist C) ^ M * ((C.ncard.choose 2 : ℕ) : ℝ) by linarith
    -- Cover `bad` by the union over unordered 2-element subsets `p ∈ Cfin.powersetCard 2`
    let badPair (p : Finset ((Fin n → F) → F)) : Finset (Fin M → (Fin n → F)) :=
      Finset.univ.filter fun S ↦ ∀ f₁ ∈ p, ∀ f₂ ∈ p, ∀ i : Fin M, f₁ (S i) = f₂ (S i)
    have hsub : bad ⊆ (Cfin.powersetCard 2).biUnion badPair := by
      intro S hS
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Distinguishes,
        not_forall, not_exists, not_not] at hS
      obtain ⟨f₁, hf₁, f₂, hf₂, hne, hagree⟩ := hS
      refine Finset.mem_biUnion.mpr ⟨{f₁, f₂}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hne⟩
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact hfin.mem_toFinset.mpr hf₁
        · rw [Finset.mem_singleton.mp hg']; exact hfin.mem_toFinset.mpr hf₂
      · simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and]
        intro g₁ hg₁ g₂ hg₂ i
        rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
        rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
        · rfl
        · rw [Finset.mem_singleton.mp hg₂']; exact hagree i
        · rw [Finset.mem_singleton.mp hg₁']; exact (hagree i).symm
        · rw [Finset.mem_singleton.mp hg₁', Finset.mem_singleton.mp hg₂']
    have hcard_le : (bad.card : ℝ) ≤ ∑ p ∈ Cfin.powersetCard 2, ((badPair p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hpair_bound : ∀ p ∈ Cfin.powersetCard 2,
        ((badPair p).card : ℝ) / (Fintype.card (Fin M → (Fin n → F)) : ℝ) ≤
          (1 - codeMinDist C) ^ M := by
      intro p hp
      rw [Finset.mem_powersetCard] at hp
      obtain ⟨f₁, f₂, hne, rfl⟩ := Finset.card_eq_two.mp hp.2
      have hf₁ : f₁ ∈ C := hfin.mem_toFinset.mp (hp.1 (by simp))
      have hf₂ : f₂ ∈ C := hfin.mem_toFinset.mp (hp.1 (by simp))
      have hbad_eq : badPair {f₁, f₂} =
          Finset.univ.filter fun S : Fin M → (Fin n → F) ↦ ∀ i : Fin M, f₁ (S i) = f₂ (S i) := by
        ext S
        simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h i; exact h f₁ (by simp) f₂ (by simp) i
        · intro h g₁ hg₁ g₂ hg₂ i
          rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
          rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
          · rfl
          · rw [Finset.mem_singleton.mp hg₂']; exact h i
          · rw [Finset.mem_singleton.mp hg₁']; exact (h i).symm
          · rw [Finset.mem_singleton.mp hg₁', Finset.mem_singleton.mp hg₂']
      rw [hbad_eq, prob_agree_on_samples]
      have hdist_le : codeMinDist C ≤ relHammingDist f₁ f₂ := codeMinDist_le hf₁ hf₂ hne
      have hdist_le1 : relHammingDist f₁ f₂ ≤ 1 := relHammingDist_le_one f₁ f₂
      exact pow_le_pow_left₀ (by linarith) (by linarith) M
    calc
      (bad.card : ℝ) / (Fintype.card (Fin M → (Fin n → F)) : ℝ)
        ≤ (∑ p ∈ Cfin.powersetCard 2, ((badPair p).card : ℝ)) /
            (Fintype.card (Fin M → (Fin n → F)) : ℝ) := by gcongr
      _ = ∑ p ∈ Cfin.powersetCard 2,
            ((badPair p).card : ℝ) / (Fintype.card (Fin M → (Fin n → F)) : ℝ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ _p ∈ Cfin.powersetCard 2, (1 - codeMinDist C) ^ M :=
          Finset.sum_le_sum hpair_bound
      _ = ((Cfin.powersetCard 2).card : ℝ) * (1 - codeMinDist C) ^ M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (1 - codeMinDist C) ^ M * ((C.ncard.choose 2 : ℕ) : ℝ) := by
          rw [Finset.card_powersetCard, hCcard, mul_comm]
  refine ⟨hfirst, ?_⟩
  by_cases hnt : C.Nontrivial
  · have hδ0 : 0 ≤ codeMinDist C := le_of_lt (codeMinDist_pos hnt)
    have hδ1 : codeMinDist C ≤ 1 := codeMinDist_le_one hnt
    have hpow : (1 - codeMinDist C) ^ M ≤ Real.exp (-codeMinDist C * (M : ℝ)) := by
      have hbase : 1 - codeMinDist C ≤ Real.exp (-codeMinDist C) := by
        linarith [Real.add_one_le_exp (-codeMinDist C)]
      calc
        (1 - codeMinDist C) ^ M ≤ (Real.exp (-codeMinDist C)) ^ M :=
          pow_le_pow_left₀ (by linarith) hbase M
        _ = Real.exp ((M : ℝ) * (-codeMinDist C)) := (Real.exp_nat_mul _ M).symm
        _ = Real.exp (-codeMinDist C * (M : ℝ)) := by ring_nf
    have hch : ((C.ncard.choose 2 : ℕ) : ℝ) ≤ (C.ncard : ℝ) ^ 2 := by
      have hnat : C.ncard.choose 2 ≤ C.ncard ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      exact_mod_cast hnat
    have hmul : (1 - codeMinDist C) ^ M * ((C.ncard.choose 2 : ℕ) : ℝ) ≤
        Real.exp (-codeMinDist C * (M : ℝ)) * (C.ncard : ℝ) ^ 2 :=
      mul_le_mul hpow hch (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
    linarith
  · have hle1 : C.ncard ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hnt ((Set.one_lt_ncard hfin).mp hgt)
    have hch0 : C.ncard.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0]
    simp only [Nat.cast_zero, mul_zero, sub_zero, tsub_le_iff_right, le_add_iff_nonneg_right]
    positivity

omit [Field F] [Fintype F] in
theorem distinguishes_iff {n M : ℕ} (C : Set ((Fin n → F) → F)) (S : Fin M → (Fin n → F)) :
    Distinguishes C S ↔ ∀ f₁ ∈ C, ∀ f₂ ∈ C, f₁ ≠ f₂ → ∃ i : Fin M, f₁ (S i) ≠ f₂ (S i) :=
  Iff.rfl

omit [Field F] in
theorem distinguishProb_eq {n : ℕ} (C : Set ((Fin n → F) → F)) (M : ℕ)
    [DecidablePred (fun S : Fin M → (Fin n → F) ↦ Distinguishes C S)] :
    distinguishProb C M =
      ((Finset.univ.filter fun S : Fin M → (Fin n → F) ↦ Distinguishes C S).card : ℝ) /
        (Fintype.card (Fin M → (Fin n → F)) : ℝ) := by
  unfold distinguishProb
  convert rfl

end Claim26

section Section4

variable {F : Type*} [Field F] [Fintype F]

/-- **Lemma 4.1** (`lm: sample-based soundness with epsilon parameter`, `main.tex:847-856`):
If `f` is `ε`-far from `C` (`0 < ε`, `C.Nonempty`) and `s ≥ ln (2 |C|) / ε`, then the
`s`-sample sample-based tester rejects `f` with probability at least `1 / 2` (hence `≥ 1 / 4`). -/
theorem sampleBased_soundness_with_eps {n s : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : C.Nonempty) {f : (Fin n → F) → F} {ε : ℝ} (hε : 0 < ε) (hfar : IsFar f C ε)
    (hs : Real.log (2 * (C.ncard : ℝ)) / ε ≤ (s : ℝ)) :
    (1 : ℝ) / 4 ≤ sampleBasedRejectProb C s f := by
  classical
  have hfin : C.Finite := Set.toFinite C
  let Cfin : Finset ((Fin n → F) → F) := hfin.toFinset
  have hCcard : Cfin.card = C.ncard := (Set.ncard_eq_toFinset_card C hfin).symm
  have hNpos : (0 : ℝ) < (C.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfin).mpr hC
  have hpos_dom : (0 : ℝ) < (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin s → (Fin n → F))
  rw [sampleBasedRejectProb_eq_div]
  set rej : Finset (Fin s → (Fin n → F)) :=
    Finset.univ.filter fun S ↦ ¬ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i)
  set acc : Finset (Fin s → (Fin n → F)) :=
    Finset.univ.filter fun S ↦ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i)
  have hcomp : acc.card + rej.card = Fintype.card (Fin s → (Fin n → F)) := by
    simpa [acc, rej] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s → (Fin n → F))))
        (p := fun S ↦ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i))
  have hrej_eq : (rej.card : ℝ) / (Fintype.card (Fin s → (Fin n → F)) : ℝ) =
      1 - (acc.card : ℝ) / (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
    have hcompR : (acc.card : ℝ) + (rej.card : ℝ) =
        (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by exact_mod_cast hcomp
    field_simp; linarith
  rw [hrej_eq]
  -- Union bound on `acc` over `g ∈ Cfin`
  have hsub : acc ⊆ Cfin.biUnion fun g ↦
      Finset.univ.filter fun S : Fin s → (Fin n → F) ↦ ∀ i : Fin s, f (S i) = g (S i) := by
    intro S hS
    simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨g, hg, hagree⟩ := hS
    refine Finset.mem_biUnion.mpr ⟨g, hfin.mem_toFinset.mpr hg, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i ↦ (hagree i).symm
  have hacc_le : (acc.card : ℝ) / (Fintype.card (Fin s → (Fin n → F)) : ℝ) ≤
      (C.ncard : ℝ) * Real.exp (-ε * (s : ℝ)) := by
    have h1 : (acc.card : ℝ) ≤ ∑ g ∈ Cfin,
        ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm : ∀ g ∈ Cfin,
        ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) /
          (Fintype.card (Fin s → (Fin n → F)) : ℝ) ≤ Real.exp (-ε * (s : ℝ)) := by
      intro g hg
      rw [prob_agree_on_samples]
      have hdist : ε ≤ relHammingDist f g :=
        (le_distToFamily_iff hC).mp ((isFar_iff f C ε).mp hfar) g (hfin.mem_toFinset.mp hg)
      have hle1 : relHammingDist f g ≤ 1 := relHammingDist_le_one f g
      have hbase : 1 - relHammingDist f g ≤ Real.exp (-ε) := by
        linarith [Real.add_one_le_exp (-ε)]
      calc
        (1 - relHammingDist f g) ^ s ≤ (Real.exp (-ε)) ^ s :=
          pow_le_pow_left₀ (by linarith) hbase s
        _ = Real.exp ((s : ℝ) * (-ε)) := (Real.exp_nat_mul _ s).symm
        _ = Real.exp (-ε * (s : ℝ)) := by ring_nf
    calc
      (acc.card : ℝ) / (Fintype.card (Fin s → (Fin n → F)) : ℝ)
        ≤ (∑ g ∈ Cfin, ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
            ∀ i : Fin s, f (S i) = g (S i)).card : ℝ)) /
            (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by gcongr
      _ = ∑ g ∈ Cfin, ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
            ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) /
            (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ _g ∈ Cfin, Real.exp (-ε * (s : ℝ)) := Finset.sum_le_sum hterm
      _ = (C.ncard : ℝ) * Real.exp (-ε * (s : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hCcard]
  have hexp : Real.exp (-ε * (s : ℝ)) ≤ 1 / (2 * (C.ncard : ℝ)) := by
    have hmul : Real.log (2 * (C.ncard : ℝ)) ≤ ε * (s : ℝ) := by
      linarith [(div_le_iff₀ hε).mp hs]
    calc
      Real.exp (-ε * (s : ℝ)) ≤ Real.exp (-Real.log (2 * (C.ncard : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (2 * (C.ncard : ℝ))))⁻¹ := Real.exp_neg _
      _ = (2 * (C.ncard : ℝ))⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = 1 / (2 * (C.ncard : ℝ)) := (one_div _).symm
  have hhalf : (C.ncard : ℝ) * Real.exp (-ε * (s : ℝ)) ≤ 1 / 2 := by
    calc
      (C.ncard : ℝ) * Real.exp (-ε * (s : ℝ))
        ≤ (C.ncard : ℝ) * (1 / (2 * (C.ncard : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp
  linarith

/-- **Lemma 4.2** (`lm: sample-based lifted codes soundness`, `main.tex:863-882`):
Let `f` be `ε`-far from a nonempty family `C` (`0 ≤ ε`). If `s ≥ 10 * ln |C| / δ(C)` (which
reduces to `0 ≤ s` when `|C| ≤ 1`), then the `s`-sample sample-based tester rejects `f` with
probability at least `min (1 / 4) (s * ε / 8)`. -/
theorem sampleBased_oblivious_soundness {n s : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : C.Nonempty) {f : (Fin n → F) → F} {ε : ℝ} (hε0 : 0 ≤ ε) (hfar : IsFar f C ε)
    (hs : C.Nontrivial → 10 * Real.log (C.ncard : ℝ) / codeMinDist C ≤ (s : ℝ)) :
    min ((1 : ℝ) / 4) ((s : ℝ) * ε / 8) ≤ sampleBasedRejectProb C s f := by
  classical
  have hε1 : ε ≤ 1 := ((isFar_iff f C ε).mp hfar).trans (distToFamily_le_one f hC)
  by_cases hnt : C.Nontrivial
  · -- Split `s = s₁ + s₂` with `s₁ = s / 2` and `s₂ = s - s / 2`
    let s₁ : ℕ := s / 2
    let s₂ : ℕ := s - s / 2
    have hs_eq : s₁ + s₂ = s := Nat.add_sub_of_le (Nat.div_le_self s 2)
    have hs₂_ge : (s : ℝ) / 2 ≤ (s₂ : ℝ) := by
      have : s ≤ 2 * s₂ := by omega
      have hcast : (s : ℝ) ≤ 2 * (s₂ : ℝ) := by exact_mod_cast this
      linarith
    have hs₁_ge : ((s : ℝ) - 1) / 2 ≤ (s₁ : ℝ) := by
      have : s ≤ 2 * s₁ + 1 := by omega
      have hcast : (s : ℝ) ≤ 2 * (s₁ : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hδpos : 0 < codeMinDist C := codeMinDist_pos hnt
    have hδle1 : codeMinDist C ≤ 1 := codeMinDist_le_one hnt
    have hNge2 : 2 ≤ C.ncard := (Set.one_lt_ncard (Set.toFinite C)).mpr hnt
    have hNge2R : (2 : ℝ) ≤ (C.ncard : ℝ) := by exact_mod_cast hNge2
    -- Step 1: show `distinguishProb C s₁ ≥ 1 / 2`
    have hdist_half : (1 : ℝ) / 2 ≤ distinguishProb C s₁ := by
      have hD := (distinguishProb_ge C s₁).1
      have hδs₁ : 5 * Real.log (C.ncard : ℝ) - 1 / 2 ≤ codeMinDist C * (s₁ : ℝ) := by
        have hs' : 10 * Real.log (C.ncard : ℝ) ≤ codeMinDist C * (s : ℝ) := by
          linarith [(div_le_iff₀ hδpos).mp (hs hnt)]
        nlinarith
      have hpow : (1 - codeMinDist C) ^ s₁ ≤
          Real.exp (1 / 2) * ((C.ncard : ℝ) ^ 5)⁻¹ := by
        have hbase : 1 - codeMinDist C ≤ Real.exp (-codeMinDist C) := by
          linarith [Real.add_one_le_exp (-codeMinDist C)]
        calc
          (1 - codeMinDist C) ^ s₁ ≤ (Real.exp (-codeMinDist C)) ^ s₁ :=
            pow_le_pow_left₀ (by linarith) hbase s₁
          _ = Real.exp (-(codeMinDist C * (s₁ : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (1 / 2 - 5 * Real.log (C.ncard : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (1 / 2) * Real.exp (-(5 * Real.log (C.ncard : ℝ))) := by
              rw [sub_eq_add_neg, Real.exp_add]
          _ = Real.exp (1 / 2) * ((C.ncard : ℝ) ^ 5)⁻¹ := by
              congr 1
              rw [Real.exp_neg, show (5 : ℝ) * Real.log (C.ncard : ℝ) =
                  ((5 : ℕ) : ℝ) * Real.log (C.ncard : ℝ) by norm_num,
                Real.exp_nat_mul, Real.exp_log (by linarith)]
      have hch : ((C.ncard.choose 2 : ℕ) : ℝ) ≤ (C.ncard : ℝ) ^ 2 / 2 := by
        have hnat : 2 * C.ncard.choose 2 ≤ C.ncard ^ 2 := by
          rw [Nat.choose_two_right, sq]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hcast : 2 * ((C.ncard.choose 2 : ℕ) : ℝ) ≤ (C.ncard : ℝ) ^ 2 := by
          exact_mod_cast hnat
        linarith
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 4 := by
          rw [← Real.exp_add]
          norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      have hprod : (1 - codeMinDist C) ^ s₁ * ((C.ncard.choose 2 : ℕ) : ℝ) ≤ 1 / 2 := by
        have hN3 : (8 : ℝ) ≤ (C.ncard : ℝ) ^ 3 := by nlinarith
        have hcalc : Real.exp (1 / 2) * ((C.ncard : ℝ) ^ 5)⁻¹ * ((C.ncard : ℝ) ^ 2 / 2) =
            Real.exp (1 / 2) / (2 * (C.ncard : ℝ) ^ 3) := by
          have hN0 : (C.ncard : ℝ) ≠ 0 := by linarith
          field_simp
        calc
          (1 - codeMinDist C) ^ s₁ * ((C.ncard.choose 2 : ℕ) : ℝ)
            ≤ Real.exp (1 / 2) * ((C.ncard : ℝ) ^ 5)⁻¹ * ((C.ncard : ℝ) ^ 2 / 2) :=
              mul_le_mul hpow hch (Nat.cast_nonneg _) (by positivity)
          _ = Real.exp (1 / 2) / (2 * (C.ncard : ℝ) ^ 3) := hcalc
          _ ≤ 2 / (2 * 8) := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
          _ ≤ 1 / 2 := by norm_num
      linarith
    -- Step 2: product decomposition `Fin s → X ≃ (Fin s₁ → X) × (Fin s₂ → X)`
    let eIdx : Fin s₁ ⊕ Fin s₂ ≃ Fin s :=
      finSumFinEquiv.trans (finCongr hs_eq)
    let eProd : (Fin s → (Fin n → F)) ≃
        (Fin s₁ → (Fin n → F)) × (Fin s₂ → (Fin n → F)) :=
      { toFun := fun S ↦ (fun a ↦ S (eIdx (Sum.inl a)), fun b ↦ S (eIdx (Sum.inr b)))
        invFun := fun p i ↦ Sum.elim p.1 p.2 (eIdx.symm i)
        left_inv := fun S ↦ by
          funext i
          dsimp only
          cases h : eIdx.symm i with
          | inl a => rw [Sum.elim_inl, ← h, Equiv.apply_symm_apply]
          | inr b => rw [Sum.elim_inr, ← h, Equiv.apply_symm_apply]
        right_inv := fun p ↦ by
          ext a <;> simp }
    have hcard_prod : Fintype.card (Fin s → (Fin n → F)) =
        Fintype.card (Fin s₁ → (Fin n → F)) * Fintype.card (Fin s₂ → (Fin n → F)) := by
      rw [Fintype.card_congr eProd, Fintype.card_prod]
    let rejSet : Finset ((Fin s₁ → (Fin n → F)) × (Fin s₂ → (Fin n → F))) :=
      Finset.univ.filter fun p ↦
        ¬ ∃ g ∈ C, (∀ i, g (p.1 i) = f (p.1 i)) ∧ (∀ j, g (p.2 j) = f (p.2 j))
    have hrej_card :
        (Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ¬ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i)).card = rejSet.card := by
      refine Finset.card_bij (fun S _ ↦ eProd S) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ eProd.injective h) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rejSet] at hS ⊢
        rintro ⟨g, hg, h1, h2⟩
        refine hS ⟨g, hg, fun i ↦ ?_⟩
        cases hsum : eIdx.symm i with
        | inl a =>
          have hia : eIdx (Sum.inl a) = i := by rw [← hsum]; simp
          have := h1 a
          simpa [eProd, hia] using this
        | inr b =>
          have hib : eIdx (Sum.inr b) = i := by rw [← hsum]; simp
          have := h2 b
          simpa [eProd, hib] using this
      · intro p hp
        refine ⟨eProd.symm p, ?_, eProd.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rejSet] at hp ⊢
        rintro ⟨g, hg, hall⟩
        refine hp ⟨g, hg, fun a ↦ ?_, fun b ↦ ?_⟩
        · simpa [eProd] using hall (eIdx (Sum.inl a))
        · simpa [eProd] using hall (eIdx (Sum.inr b))
    -- For each `S₁` with `Distinguishes C S₁`, lower-bound the fiber over `S₁`
    have hfiber : ∀ S₁ : Fin s₁ → (Fin n → F), Distinguishes C S₁ →
        min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) * (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) ≤
          ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
            ¬ ∃ g ∈ C, (∀ i, g (S₁ i) = f (S₁ i)) ∧ (∀ j, g (S₂ j) = f (S₂ j))).card : ℝ) := by
      intro S₁ hD
      have hpos₂ : (0 : ℝ) < (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Fin s₂ → (Fin n → F))
      by_cases hex : ∃ g ∈ C, ∀ i, g (S₁ i) = f (S₁ i)
      · obtain ⟨g, hg, hagree⟩ := hex
        have hsub : (Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)) ⊆
            (Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∃ g' ∈ C, (∀ i, g' (S₁ i) = f (S₁ i)) ∧ (∀ j, g' (S₂ j) = f (S₂ j))) := by
          intro S₂ hS₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₂ ⊢
          rintro ⟨g', hg', ha₁, ha₂⟩
          have heq : g' = g := unique_of_distinguishes hD f hg' hg ha₁ hagree
          subst heq
          exact hS₂ fun j ↦ (ha₂ j).symm
        have hcomp₂ :
            ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
                ¬ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) /
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) =
            1 - (1 - relHammingDist f g) ^ s₂ := by
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin s₂ → (Fin n → F))))
            (p := fun S₂ ↦ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j))
          have hsumR :
              ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
                ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) +
              ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
                ¬ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) =
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) := by exact_mod_cast hsum
          have hp := prob_agree_on_samples s₂ f g
          have hdiv : ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) /
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) +
            ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) /
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) = 1 := by
            rw [← add_div, hsumR, div_self (ne_of_gt hpos₂)]
          linarith
        have hdist_ge : ε ≤ relHammingDist f g :=
          (le_distToFamily_iff hC).mp ((isFar_iff f C ε).mp hfar) g hg
        have hdist_le1 : relHammingDist f g ≤ 1 := relHammingDist_le_one f g
        have hpow_le : (1 - relHammingDist f g) ^ s₂ ≤ (1 - ε) ^ s₂ :=
          pow_le_pow_left₀ (by linarith) (by linarith) s₂
        have hmin_le : min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) ≤ 1 - (1 - ε) ^ s₂ := by
          calc
            min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4)
              ≤ min ((1 : ℝ) / 2) ((s₂ : ℝ) * ε / 2) := min_le_min_left _ (by nlinarith)
            _ ≤ 1 - (1 - ε) ^ s₂ := one_sub_pow_ge_min hε0 hε1 s₂
        have hcard_mono :
            ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) ≤
            ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∃ g' ∈ C, (∀ i, g' (S₁ i) = f (S₁ i)) ∧ (∀ j, g' (S₂ j) = f (S₂ j))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hfinal : min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) ≤
            ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∀ j : Fin s₂, f (S₂ j) = g (S₂ j)).card : ℝ) /
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) := by
          rw [hcomp₂]; linarith
        exact ((le_div_iff₀ hpos₂).mp hfinal).trans hcard_mono
      · have hall : (Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
            ¬ ∃ g ∈ C, (∀ i, g (S₁ i) = f (S₁ i)) ∧ (∀ j, g (S₂ j) = f (S₂ j))) = Finset.univ := by
          ext S₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rintro ⟨g, hg, ha₁, -⟩
          exact hex ⟨g, hg, ha₁⟩
        rw [hall, Finset.card_univ]
        have hle1 : min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) ≤ 1 :=
          (min_le_left _ _).trans (by norm_num)
        nlinarith
    -- Sum `hfiber` over all `S₁` satisfying `Distinguishes C S₁`
    have hsum_rej :
        ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁),
          ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
            ¬ ∃ g ∈ C, (∀ i, g (S₁ i) = f (S₁ i)) ∧ (∀ j, g (S₂ j) = f (S₂ j))).card : ℝ) ≤
        (rejSet.card : ℝ) := by
      have hnat :
          ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁),
            (Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
              ¬ ∃ g ∈ C, (∀ i, g (S₁ i) = f (S₁ i)) ∧ (∀ j, g (S₂ j) = f (S₂ j))).card ≤
          rejSet.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun x ↦ (x.1, x.2)) ?_ ?_
        · rintro ⟨S₁, S₂⟩ hx
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩)
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Sigma.ext h.1 (heq_of_eq h.2)
      exact_mod_cast hnat
    have hlow :
        min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) *
          ((Finset.univ.filter fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁).card : ℝ) *
          (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) ≤ (rejSet.card : ℝ) := by
      calc
        min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) *
            ((Finset.univ.filter fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁).card : ℝ) *
            (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ)
          = ∑ _S₁ ∈ Finset.univ.filter (fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁),
              min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) *
                (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁),
              ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin n → F) ↦
                ¬ ∃ g ∈ C, (∀ i, g (S₁ i) = f (S₁ i)) ∧
                  (∀ j, g (S₂ j) = f (S₂ j))).card : ℝ) :=
            Finset.sum_le_sum fun S₁ hS₁ ↦ hfiber S₁ (Finset.mem_filter.mp hS₁).2
        _ ≤ (rejSet.card : ℝ) := hsum_rej
    rw [sampleBasedRejectProb_eq_div, hrej_card, hcard_prod]
    push_cast
    have hpos₁ : (0 : ℝ) < (Fintype.card (Fin s₁ → (Fin n → F)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin s₁ → (Fin n → F))
    have hpos₂ : (0 : ℝ) < (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin s₂ → (Fin n → F))
    have hmul_min : min ((1 : ℝ) / 4) ((s : ℝ) * ε / 8) =
        ((1 : ℝ) / 2) * min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num; congr 1; ring
    rw [hmul_min]
    calc
      ((1 : ℝ) / 2) * min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4)
        ≤ distinguishProb C s₁ * min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) := by
            have hm0 : 0 ≤ min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) :=
              le_min (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_right hdist_half hm0
      _ = (min ((1 : ℝ) / 2) ((s : ℝ) * ε / 4) *
            ((Finset.univ.filter fun S₁ : Fin s₁ → (Fin n → F) ↦ Distinguishes C S₁).card : ℝ) *
            (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ)) /
            ((Fintype.card (Fin s₁ → (Fin n → F)) : ℝ) *
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ)) := by
            unfold distinguishProb
            field_simp
      _ ≤ (rejSet.card : ℝ) /
            ((Fintype.card (Fin s₁ → (Fin n → F)) : ℝ) *
              (Fintype.card (Fin s₂ → (Fin n → F)) : ℝ)) := by
            gcongr
  · -- Degenerate case `|C| = 1`: `C = {g}`
    obtain ⟨g, hg⟩ := hC
    have hCeq : ∀ g' ∈ C, g' = g := fun g' hg' ↦ by
      by_contra hne
      exact hnt ⟨g', hg', g, hg, hne⟩
    have hpos_dom : (0 : ℝ) < (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin s → (Fin n → F))
    have hflt_eq : (Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ¬ ∃ g' ∈ C, ∀ i : Fin s, g' (S i) = f (S i)) =
        (Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ¬ ∀ i : Fin s, f (S i) = g (S i)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h ha; exact h ⟨g, hg, fun i ↦ (ha i).symm⟩
      · rintro h ⟨g', hg', ha⟩
        rw [hCeq g' hg'] at ha
        exact h fun i ↦ (ha i).symm
    have hrej_eq : sampleBasedRejectProb C s f = 1 - (1 - relHammingDist f g) ^ s := by
      rw [sampleBasedRejectProb_eq_div, hflt_eq]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s → (Fin n → F))))
        (p := fun S ↦ ∀ i : Fin s, f (S i) = g (S i))
      have hsumR :
          ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
            ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) +
          ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
            ¬ ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) =
          (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by exact_mod_cast hsum
      have hp := prob_agree_on_samples s f g
      have hdiv :
          ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
            ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) /
            (Fintype.card (Fin s → (Fin n → F)) : ℝ) +
          ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
            ¬ ∀ i : Fin s, f (S i) = g (S i)).card : ℝ) /
            (Fintype.card (Fin s → (Fin n → F)) : ℝ) = 1 := by
        rw [← add_div, hsumR, div_self (ne_of_gt hpos_dom)]
      linarith
    rw [hrej_eq]
    have hdist_ge : ε ≤ relHammingDist f g :=
      (le_distToFamily_iff ⟨g, hg⟩).mp ((isFar_iff f C ε).mp hfar) g hg
    have hdist_le1 : relHammingDist f g ≤ 1 := relHammingDist_le_one f g
    have hpow : (1 - relHammingDist f g) ^ s ≤ (1 - ε) ^ s :=
      pow_le_pow_left₀ (by linarith) (by linarith) s
    calc
      min ((1 : ℝ) / 4) ((s : ℝ) * ε / 8)
        ≤ min ((1 : ℝ) / 2) ((s : ℝ) * ε / 2) := by
          gcongr <;> linarith
      _ ≤ 1 - (1 - ε) ^ s := one_sub_pow_ge_min hε0 hε1 s
      _ ≤ 1 - (1 - relHammingDist f g) ^ s := by linarith

/-- Rejection probability of `r` independent repetitions of the `s`-sample sample-based tester:
draws `r` independent tuples of `s` samples (total `r * s` samples) and rejects iff at least one
repetition rejects (`main.tex:889`). -/
noncomputable def repeatedSampleBasedRejectProb {n : ℕ} (C : Set ((Fin n → F) → F))
    (s r : ℕ) (f : (Fin n → F) → F) : ℝ :=
  let _ : DecidablePred (fun S : Fin r → Fin s → (Fin n → F) ↦
      ∃ j : Fin r, ¬ ∃ g ∈ C, ∀ i : Fin s, g (S j i) = f (S j i)) := Classical.decPred _
  ((Finset.univ.filter fun S : Fin r → Fin s → (Fin n → F) ↦
      ∃ j : Fin r, ¬ ∃ g ∈ C, ∀ i : Fin s, g (S j i) = f (S j i)).card : ℝ) /
    (Fintype.card (Fin r → Fin s → (Fin n → F)) : ℝ)

theorem repeatedSampleBasedRejectProb_eq {n : ℕ} (C : Set ((Fin n → F) → F)) (s r : ℕ)
    (f : (Fin n → F) → F) :
    repeatedSampleBasedRejectProb C s r f = 1 - (1 - sampleBasedRejectProb C s f) ^ r := by
  classical
  let A : Finset (Fin s → (Fin n → F)) :=
    Finset.univ.filter fun S ↦ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i)
  have hpos_s : (0 : ℝ) < (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin s → (Fin n → F))
  have hpos_r : (0 : ℝ) < (Fintype.card (Fin r → Fin s → (Fin n → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin r → Fin s → (Fin n → F))
  have hacc_eq : 1 - sampleBasedRejectProb C s f =
      (A.card : ℝ) / (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by
    rw [sampleBasedRejectProb_eq_div]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s → (Fin n → F))))
      (p := fun S ↦ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i))
    have hsumR : (A.card : ℝ) +
        ((Finset.univ.filter fun S : Fin s → (Fin n → F) ↦
          ¬ ∃ g ∈ C, ∀ i : Fin s, g (S i) = f (S i)).card : ℝ) =
        (Fintype.card (Fin s → (Fin n → F)) : ℝ) := by exact_mod_cast hsum
    field_simp; linarith
  have hall_acc : (Finset.univ.filter fun S : Fin r → Fin s → (Fin n → F) ↦
        ¬ ∃ j : Fin r, ¬ ∃ g ∈ C, ∀ i : Fin s, g (S j i) = f (S j i)) =
      Fintype.piFinset (fun _ : Fin r ↦ A) := by
    ext S
    simp [A, Fintype.mem_piFinset]
  have hsum_r := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r → Fin s → (Fin n → F))))
    (p := fun S ↦ ∃ j : Fin r, ¬ ∃ g ∈ C, ∀ i : Fin s, g (S j i) = f (S j i))
  rw [hall_acc, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    at hsum_r
  have hcard_r : Fintype.card (Fin r → Fin s → (Fin n → F)) =
      (Fintype.card (Fin s → (Fin n → F))) ^ r := by
    simp
  have hsumR :
      ((Finset.univ.filter fun S : Fin r → Fin s → (Fin n → F) ↦
        ∃ j : Fin r, ¬ ∃ g ∈ C, ∀ i : Fin s, g (S j i) = f (S j i)).card : ℝ) +
      (A.card : ℝ) ^ r = (Fintype.card (Fin s → (Fin n → F)) : ℝ) ^ r := by
    rw [Finset.card_univ, hcard_r] at hsum_r
    have := congrArg (Nat.cast (R := ℝ)) hsum_r
    push_cast at this
    exact this
  unfold repeatedSampleBasedRejectProb
  rw [hacc_eq, div_pow, hcard_r]
  push_cast
  have hpow_pos : (0 : ℝ) < (Fintype.card (Fin s → (Fin n → F)) : ℝ) ^ r := pow_pos hpos_s r
  have hsumR' :
      (@Finset.card _ (@Finset.filter _
        (fun S : Fin r → Fin s → (Fin n → F) ↦
          ∃ j : Fin r, ¬ ∃ g ∈ C, ∀ i : Fin s, g (S j i) = f (S j i))
        (Classical.decPred _) Finset.univ) : ℝ) +
      (A.card : ℝ) ^ r = (Fintype.card (Fin s → (Fin n → F)) : ℝ) ^ r := by
    convert hsumR
  field_simp
  linarith

/-- **Theorem 4.3** (`thm: oblivious sample-based tester`, `main.tex:885-891`):
For every nonempty family `C` and every proximity parameter `0 < ε`, there exists a one-sided
error sample-based tester using `Q = r * s ≤ 18 * s + 16 / ε` samples (with
`s = ⌈10 ln |C| / δ(C)⌉ + 1`) that accepts every `f ∈ C` with probability `1` and rejects every
`ε`-far function with probability at least `2 / 3`. -/
theorem oblivious_sampleBased_tester {n : ℕ} {C : Set ((Fin n → F) → F)} (hC : C.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : Decidable C.Nontrivial := Classical.dec _
    let s : ℕ := if C.Nontrivial then
        Nat.ceil (10 * Real.log (C.ncard : ℝ) / codeMinDist C) + 1
      else 1
    ∃ r : ℕ,
      (∀ f ∈ C, repeatedSampleBasedRejectProb C s r f = 0) ∧
      (∀ f, IsFar f C ε → (2 : ℝ) / 3 ≤ repeatedSampleBasedRejectProb C s r f) ∧
      ((r * s : ℕ) : ℝ) ≤ 18 * (s : ℝ) + 16 / ε := by
  intro _ s
  have hs_pos : 0 < s := by
    dsimp only [s]; split_ifs <;> omega
  have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs_ge : C.Nontrivial → 10 * Real.log (C.ncard : ℝ) / codeMinDist C ≤ (s : ℝ) := by
    intro hnt
    dsimp only [s]
    simp only [hnt, ↓reduceIte]
    have := Nat.le_ceil (10 * Real.log (C.ncard : ℝ) / codeMinDist C)
    push_cast
    linarith
  let r : ℕ := Nat.ceil (8 + 16 / ((s : ℝ) * ε))
  refine ⟨r, ?_, ?_, ?_⟩
  · intro f hf
    rw [repeatedSampleBasedRejectProb_eq, sampleBasedRejectProb_eq_zero_of_mem s hf]
    simp
  · intro f hfar
    rw [repeatedSampleBasedRejectProb_eq]
    have hbase := sampleBased_oblivious_soundness hC (le_of_lt hε) hfar hs_ge
    have hp_le1 : sampleBasedRejectProb C s f ≤ 1 := sampleBasedRejectProb_le_one C s f
    have hr_ge : 8 + 16 / ((s : ℝ) * ε) ≤ (r : ℝ) := Nat.le_ceil _
    have hpr : 2 ≤ (r : ℝ) * sampleBasedRejectProb C s f := by
      have hm := le_min_iff.mp (le_refl (min ((1 : ℝ) / 4) ((s : ℝ) * ε / 8)))
      rcases le_total ((1 : ℝ) / 4) ((s : ℝ) * ε / 8) with hle | hle
      · rw [min_eq_left hle] at hbase
        have hr8 : (8 : ℝ) ≤ (r : ℝ) := by
          have : (0 : ℝ) ≤ 16 / ((s : ℝ) * ε) := by positivity
          linarith
        nlinarith
      · rw [min_eq_right hle] at hbase
        have hr16 : 16 / ((s : ℝ) * ε) ≤ (r : ℝ) := by linarith
        have hmul : 2 ≤ (r : ℝ) * ((s : ℝ) * ε / 8) := by
          have h1 : 16 ≤ (r : ℝ) * ((s : ℝ) * ε) := (div_le_iff₀ (by positivity)).mp hr16
          linarith
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        exact hmul.trans (mul_le_mul_of_nonneg_left hbase hr0)
    have hpow : (1 - sampleBasedRejectProb C s f) ^ r ≤ Real.exp (-2) := by
      have h1 : 1 - sampleBasedRejectProb C s f ≤ Real.exp (-sampleBasedRejectProb C s f) := by
        linarith [Real.add_one_le_exp (-sampleBasedRejectProb C s f)]
      calc
        (1 - sampleBasedRejectProb C s f) ^ r
          ≤ (Real.exp (-sampleBasedRejectProb C s f)) ^ r :=
            pow_le_pow_left₀ (by linarith) h1 r
        _ = Real.exp (-((r : ℝ) * sampleBasedRejectProb C s f)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) he2
    linarith
  · have hr_lt : (r : ℝ) < (8 + 16 / ((s : ℝ) * ε)) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    have hmul : (r : ℝ) * (s : ℝ) ≤ (9 + 16 / ((s : ℝ) * ε)) * (s : ℝ) := by
      nlinarith
    have hsimp : (9 + 16 / ((s : ℝ) * ε)) * (s : ℝ) = 9 * (s : ℝ) + 16 / ε := by
      field_simp
    linarith

end Section4

end Papers.arxiv_2605_22813
