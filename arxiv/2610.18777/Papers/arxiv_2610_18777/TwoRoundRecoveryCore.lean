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

public import Papers.arxiv_2610_18777.TwoRoundRecoveryBase

import CslibFrontier.Probability.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Round Layer-Recovery Algorithm: Stage-2 and Stage-3 Concentration Bounds

Core probabilistic bounds for Section 3.6 (`prop:two-round-layer-recovery`,
`k-round-lb-updated.tex:1153-1265`) of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`):

- `prob_acceptedSetA_small_le`: conditional on `GoodA cA`, Round 1 recovers an accepted set `S ⊆ T₂`
  of size at least `g * ℓ / 32` except with probability `exp(-g / 512)`.
- `rowResp`, `rowJointDist`, `distR2Joint`, `prob_rowResp_uniform`: exact `Equiv.swap`-symmetry of
  Round 2 responses across any `S ⊆ T₂`.
- `prob_round2_matched_small_le`: conditional on `S ⊆ T₂` with `1 ≤ |S| ≤ n / 2`, Round 2 matches at
  least `|S| / 16` distinct right vertices in `S` except with probability `exp(-|S|² / (128 n))`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Probability
open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Stage-2 (Round 1 accepted set `S`) concentration bound -/

/-- Elementary power-difference lower bound: for `0 ≤ b ≤ a` and `b ≤ 1`,
`ℓ * (a - b) * b ^ ℓ ≤ a ^ ℓ - b ^ ℓ`. -/
private theorem pow_sub_pow_ge {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (hb1 : b ≤ 1) (ℓ : ℕ) :
    (ℓ : ℝ) * (a - b) * b ^ ℓ ≤ a ^ ℓ - b ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [h1]
    have hstep1 : (m : ℝ) * (a - b) * b ^ (m + 1) ≤ a * (a ^ m - b ^ m) := by
      calc
        (m : ℝ) * (a - b) * b ^ (m + 1)
            = b * ((m : ℝ) * (a - b) * b ^ m) := by ring
        _ ≤ b * (a ^ m - b ^ m) := mul_le_mul_of_nonneg_left ih hb0
        _ ≤ a * (a ^ m - b ^ m) :=
              mul_le_mul_of_nonneg_right hba (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba m))
    have hstep2 : (a - b) * b ^ (m + 1) ≤ (a - b) * b ^ m := by
      have : b ^ (m + 1) ≤ b ^ m := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hb0 m) hb1
      exact mul_le_mul_of_nonneg_left this (sub_nonneg.mpr hba)
    push_cast
    linarith

/-- Stage-2 concentration bound: for any `cA` satisfying `GoodA`, with probability at least
`1 - exp(-g / 512)` over `ω₁ ~ distR1`, we have `g * ℓ / 32 ≤ |acceptedSetA hgt cA ω₁|`. -/
theorem prob_acceptedSetA_small_le {n g t ℓ : ℕ} {a₀ : ℝ}
    (hn : 1 ≤ n) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hgt : g * t ≤ n / 2)
    {cA : Fin n → ColA n} (hGood : GoodA a₀ hgt cA)
    (hbl : ((4 * a₀ + 2) * (n : ℝ) ^ (3 / 4 : ℝ) + 1) * (ℓ : ℝ) ≤ (n : ℝ) / 2)
    (hgl : (g : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) / 2) :
    pmfProb (distR1 n g ℓ hn)
      {ω₁ | ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32} ≤
      Real.exp (-(g : ℝ) / 512) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ1 := distR1 n g ℓ hn
  set p1 : PMF (Fin ℓ → Fin n) := pi fun _ : Fin ℓ ↦ uniformOfFintype (Fin n)
  have hμ1_eq : μ1 = pi fun _ : Fin g ↦ p1 := distR1_eq hn
  rw [GoodA_iff] at hGood
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set Z : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦
      (cA v).1 = Fin.last 2 ∧ ∀ uA : Fin (n / 2), (cA v).2 uA = false
  have hZ_card : (n : ℝ) / 4 ≤ (Z.card : ℝ) := hGood.2.2.2
  let Bj : Fin g → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun v : Fin n ↦ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true
  have hBj_card : ∀ j : Fin g, (Bj j).card ≤
      (Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card +
      (Finset.univ.filter fun v : Fin n ↦
        (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card := by
    intro j
    calc
      (Bj j).card
          ≤ ((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2) ∪
              (Finset.univ.filter fun v : Fin n ↦
                (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true)).card := by
            refine Finset.card_le_card fun v hv ↦ ?_
            have hv' := (Finset.mem_filter.mp hv).2
            by_cases hlt : (cA v).1.1 < 2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            · have hlast : (cA v).1 = Fin.last 2 := by
                have := (cA v).1.isLt
                exact Fin.ext (by simp only [Fin.val_last]; omega)
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast, hv'⟩)
      _ ≤ _ := Finset.card_union_le _ _
  have hBj_le : ∀ j : Fin g, ((Bj j).card : ℝ) ≤ (4 * a₀ + 2) * (n : ℝ) ^ (3 / 4 : ℝ) := fun j ↦ by
    have hcast : ((Bj j).card : ℝ) ≤
        ((Finset.univ.filter fun v : Fin n ↦ (cA v).1.1 < 2).card : ℝ) +
        ((Finset.univ.filter fun v : Fin n ↦
          (cA v).1 = Fin.last 2 ∧ ∃ i : Fin t, (cA v).2 (groupIdx hgt j i) = true).card : ℝ) := by
      exact_mod_cast hBj_card j
    linarith [hGood.1, hGood.2.1 j]
  have hprob_avoid : ∀ B : Finset (Fin n),
      pmfProb p1 {x : Fin ℓ → Fin n | ∀ r : Fin ℓ, x r ∉ B} =
        (1 - (B.card : ℝ) / (n : ℝ)) ^ ℓ := fun B ↦ by
    rw [pmfProb_eq_expect]
    have hL : (fun x : Fin ℓ → Fin n ↦
        if x ∈ {x : Fin ℓ → Fin n | ∀ r : Fin ℓ, x r ∉ B} then (1 : ℝ) else 0) =
        fun x ↦ ∏ r : Fin ℓ, if x r ∉ B then (1 : ℝ) else 0 := by
      funext x
      by_cases h : ∀ r : Fin ℓ, x r ∉ B
      · have hm : x ∈ {x : Fin ℓ → Fin n | ∀ r : Fin ℓ, x r ∉ B} := h
        simp only [hm, ↓reduceIte]
        symm; exact Finset.prod_eq_one fun r _ ↦ by simp [h r]
      · have hm : x ∉ {x : Fin ℓ → Fin n | ∀ r : Fin ℓ, x r ∉ B} := h
        simp only [hm, ↓reduceIte]
        push Not at h; obtain ⟨r₀, hr₀⟩ := h
        symm; exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [hL, pmfExpect_pi_prod (fun _ : Fin ℓ ↦ uniformOfFintype (Fin n))
      (fun _ v ↦ if v ∉ B then (1 : ℝ) else 0)]
    have h1 : pmfExpect (uniformOfFintype (Fin n)) (fun v ↦ if v ∉ B then (1 : ℝ) else 0) =
        1 - (B.card : ℝ) / (n : ℝ) := by
      rw [pmfExpect_uniform, Finset.sum_boole, Fintype.card_fin]
      have hcomp : (Finset.univ.filter fun v : Fin n ↦ v ∉ B).card + B.card = n := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
        have heq : Finset.univ \ B = Finset.univ.filter fun v : Fin n ↦ v ∉ B := by ext v; simp
        rw [heq] at this; simpa using this
      have hcast : ((Finset.univ.filter fun v : Fin n ↦ v ∉ B).card : ℝ) =
          (n : ℝ) - (B.card : ℝ) := by
        have : ((Finset.univ.filter fun v : Fin n ↦ v ∉ B).card : ℝ) + (B.card : ℝ) = (n : ℝ) := by
          exact_mod_cast hcomp
        linarith
      rw [hcast, sub_div, div_self hn_pos.ne']
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  have hsingle : ∀ z ∈ Z, ∀ j : Fin g,
      (ℓ : ℝ) / (2 * (n : ℝ)) ≤
        pmfProb p1 {x : Fin ℓ → Fin n | (∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z} := by
    intro z hz j
    have hz_not : z ∉ Bj j := by
      have hz0 := (Finset.mem_filter.mp hz).2.2
      intro hmem
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hmem).2
      have := hz0 (groupIdx hgt j i)
      rw [hi] at this; exact Bool.noConfusion this
    set E_av := {x : Fin ℓ → Fin n | ∀ r : Fin ℓ, x r ∉ Bj j}
    set E_avz := {x : Fin ℓ → Fin n | ∀ r : Fin ℓ, x r ∉ insert z (Bj j)}
    set E_hit := {x : Fin ℓ → Fin n | (∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z}
    have hdisj : Disjoint E_avz E_hit := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r, hr⟩ := hx2.2
      exact hx1 r (hr ▸ Finset.mem_insert_self z (Bj j))
    have hunion : E_avz ∪ E_hit = E_av := by
      ext x
      simp only [Set.mem_union, E_avz, E_hit, E_av, Set.mem_ofPred_eq, Finset.mem_insert, not_or]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact fun r ↦ (h r).2
        · exact h
      · intro h
        by_cases hex : ∃ r : Fin ℓ, x r = z
        · exact Or.inr ⟨h, hex⟩
        · push Not at hex; exact Or.inl fun r ↦ ⟨hex r, h r⟩
    have hadd : pmfProb p1 E_av = pmfProb p1 E_avz + pmfProb p1 E_hit := by
      rw [← hunion]; exact pmfProb_union_disjoint p1 hdisj
    rw [hprob_avoid (Bj j), hprob_avoid (insert z (Bj j)),
      Finset.card_insert_of_notMem hz_not, Nat.cast_add, Nat.cast_one] at hadd
    have hhit_eq : pmfProb p1 E_hit =
        (1 - ((Bj j).card : ℝ) / (n : ℝ)) ^ ℓ - (1 - (((Bj j).card : ℝ) + 1) / (n : ℝ)) ^ ℓ := by
      linarith
    rw [hhit_eq]
    set a := 1 - ((Bj j).card : ℝ) / (n : ℝ)
    set b := 1 - (((Bj j).card : ℝ) + 1) / (n : ℝ)
    have hbj1_le : (((Bj j).card : ℝ) + 1) * (ℓ : ℝ) ≤ (n : ℝ) / 2 := by
      have : (((Bj j).card : ℝ) + 1) * (ℓ : ℝ) ≤
          ((4 * a₀ + 2) * (n : ℝ) ^ (3 / 4 : ℝ) + 1) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hBj_le j]) (Nat.cast_nonneg _)
      linarith
    have hb_ge_half : (1 / 2 : ℝ) ≤ b := by
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hle : ((Bj j).card : ℝ) + 1 ≤ (n : ℝ) / 2 := by nlinarith
      dsimp only [b]
      have : (((Bj j).card : ℝ) + 1) / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
      linarith
    have hba : b ≤ a := by
      dsimp only [a, b]
      have : ((Bj j).card : ℝ) / (n : ℝ) ≤ (((Bj j).card : ℝ) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      linarith
    have hb1 : b ≤ 1 := by
      dsimp only [b]
      have : 0 ≤ (((Bj j).card : ℝ) + 1) / (n : ℝ) :=
        div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Bj j).card]) hn_pos.le
      linarith
    have hpow_ge := pow_sub_pow_ge (by linarith : 0 ≤ b) hba hb1 ℓ
    have hab : a - b = 1 / (n : ℝ) := by dsimp only [a, b]; field_simp [hn_pos.ne']; ring
    have hbpow : (1 / 2 : ℝ) ≤ b ^ ℓ := by
      have hbern := one_add_mul_le_pow (a := -((((Bj j).card : ℝ) + 1) / (n : ℝ)))
        (by dsimp only [b] at hb_ge_half; linarith) ℓ
      have hmul : (ℓ : ℝ) * ((((Bj j).card : ℝ) + 1) / (n : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]; linarith
      have hb_eq : 1 + -((((Bj j).card : ℝ) + 1) / (n : ℝ)) = b := by dsimp only [b]; ring
      rw [hb_eq] at hbern
      linarith
    rw [hab] at hpow_ge
    have hcalc : (ℓ : ℝ) / (2 * (n : ℝ)) ≤ (ℓ : ℝ) * (1 / (n : ℝ)) * b ^ ℓ := by
      have : (ℓ : ℝ) / (2 * (n : ℝ)) = (ℓ : ℝ) * (1 / (n : ℝ)) * (1 / 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hbpow (by positivity)
    exact hcalc.trans hpow_ge
  have hmean_ge : (g : ℝ) * (ℓ : ℝ) / 16 ≤
      ∑ ω₁ : Fin g → Fin ℓ → Fin n, (μ1 ω₁).toReal * ((acceptedSetA hgt cA ω₁).card : ℝ) := by
    have h1e : (1 / 2 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
      have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
        rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith
      linarith
    have hper_z : ∀ z ∈ Z, (g : ℝ) * (ℓ : ℝ) / (4 * (n : ℝ)) ≤
        pmfProb μ1 {ω₁ | z ∈ acceptedSetA hgt cA ω₁} := fun z hz ↦ by
      have hmiss : pmfProb μ1 {ω₁ | z ∉ acceptedSetA hgt cA ω₁} ≤
          (1 - (ℓ : ℝ) / (2 * (n : ℝ))) ^ g := by
        have hsub : {ω₁ : Fin g → Fin ℓ → Fin n | z ∉ acceptedSetA hgt cA ω₁} ⊆
            {ω₁ | ∀ j : Fin g, ¬ ((∀ r : Fin ℓ, ω₁ j r ∉ Bj j) ∧ ∃ r : Fin ℓ, ω₁ j r = z)} := by
          intro ω₁ hnot j ⟨hav, r, hr⟩
          apply hnot
          rw [acceptedSetA_eq]
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
          have hacc : ∀ i : Fin t, ∀ v ∈ groupTargetSet ω₁ j,
              (cA v).2 (groupIdx hgt j i) = false := by
            intro i v hv
            rw [groupTargetSet_eq] at hv
            rcases Finset.mem_image.mp hv with ⟨r', _, rfl⟩
            have hnotBj := hav r'
            simp only [Bj, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
              Bool.not_eq_true] at hnotBj
            exact hnotBj i
          rw [ite_eq_left hacc, groupTargetSet_eq]
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
        refine (pmfProb_mono μ1 hsub).trans ?_
        rw [pmfProb_eq_expect]
        have hL : (fun ω₁ : Fin g → Fin ℓ → Fin n ↦
            if ω₁ ∈ {ω₁ | ∀ j : Fin g,
                ¬ ((∀ r : Fin ℓ, ω₁ j r ∉ Bj j) ∧ ∃ r : Fin ℓ, ω₁ j r = z)}
            then (1 : ℝ) else 0) =
            fun ω₁ ↦ ∏ j : Fin g,
              if ¬ ((∀ r : Fin ℓ, ω₁ j r ∉ Bj j) ∧ ∃ r : Fin ℓ, ω₁ j r = z)
              then (1 : ℝ) else 0 := by
          funext ω₁
          by_cases h : ∀ j : Fin g, ¬ ((∀ r : Fin ℓ, ω₁ j r ∉ Bj j) ∧ ∃ r : Fin ℓ, ω₁ j r = z)
          · have hm : ω₁ ∈ {ω₁ | ∀ j : Fin g,
                ¬ ((∀ r : Fin ℓ, ω₁ j r ∉ Bj j) ∧ ∃ r : Fin ℓ, ω₁ j r = z)} := h
            simp only [hm, ↓reduceIte]; symm; exact Finset.prod_eq_one fun j _ ↦ by simp [h j]
          · have hm : ω₁ ∉ {ω₁ | ∀ j : Fin g,
                ¬ ((∀ r : Fin ℓ, ω₁ j r ∉ Bj j) ∧ ∃ r : Fin ℓ, ω₁ j r = z)} := h
            simp only [hm, ↓reduceIte]; push Not at h; obtain ⟨j₀, hj₀⟩ := h
            symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
        rw [hμ1_eq, hL, pmfExpect_pi_prod (fun _ : Fin g ↦ p1)
          (fun j x ↦ if ¬ ((∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z)
                     then (1 : ℝ) else 0)]
        have hfac : ∀ j : Fin g,
            pmfExpect p1 (fun x ↦
              if ¬ ((∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z) then (1 : ℝ) else 0) ≤
            1 - (ℓ : ℝ) / (2 * (n : ℝ)) := fun j ↦ by
          have hcomp := pmfProb_compl p1
            {x : Fin ℓ → Fin n | (∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z}
          have heq : pmfExpect p1 (fun x ↦
              if ¬ ((∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z) then (1 : ℝ) else 0) =
              pmfProb p1 ({x : Fin ℓ → Fin n |
                (∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z})ᶜ := by
            rw [pmfProb_eq_expect]; rfl
          rw [heq]; linarith [hsingle z hz j]
        calc
          ∏ j : Fin g, pmfExpect p1 (fun x ↦
              if ¬ ((∀ r : Fin ℓ, x r ∉ Bj j) ∧ ∃ r : Fin ℓ, x r = z) then (1 : ℝ) else 0)
              ≤ ∏ _j : Fin g, (1 - (ℓ : ℝ) / (2 * (n : ℝ))) :=
                Finset.prod_le_prod₀
                  (fun _ _ ↦ pmfExpect_nonneg _ fun _ ↦ by split_ifs <;> norm_num)
                  (fun j _ ↦ hfac j)
          _ = (1 - (ℓ : ℝ) / (2 * (n : ℝ))) ^ g := by simp
      have hcomp := pmfProb_compl μ1 {ω₁ | z ∈ acceptedSetA hgt cA ω₁}
      have hset : ({ω₁ : Fin g → Fin ℓ → Fin n | z ∈ acceptedSetA hgt cA ω₁})ᶜ =
          {ω₁ | z ∉ acceptedSetA hgt cA ω₁} := rfl
      rw [hset] at hcomp
      have hge1 : 1 - (1 - (ℓ : ℝ) / (2 * (n : ℝ))) ^ g ≤
          pmfProb μ1 {ω₁ | z ∈ acceptedSetA hgt cA ω₁} := by linarith
      have hp_le1 : (ℓ : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
        have : (ℓ : ℝ) ≤ (n : ℝ) / 2 := by nlinarith
        rw [div_le_one (by positivity)]; linarith
      have hstep := one_sub_pow_ge_one_sub_inv_exp_mul_min (by positivity) hp_le1 hg
      have hmin_eq : min (1 : ℝ) ((g : ℝ) * ((ℓ : ℝ) / (2 * (n : ℝ)))) =
          (g : ℝ) * (ℓ : ℝ) / (2 * (n : ℝ)) := by
        have hle1 : (g : ℝ) * ((ℓ : ℝ) / (2 * (n : ℝ))) ≤ 1 := by
          rw [mul_div_assoc', div_le_one (by positivity)]; linarith
        rw [min_eq_right hle1]; ring
      rw [hmin_eq] at hstep
      have h2 : (g : ℝ) * (ℓ : ℝ) / (4 * (n : ℝ)) ≤
          (1 - (Real.exp 1)⁻¹) * ((g : ℝ) * (ℓ : ℝ) / (2 * (n : ℝ))) := by
        have : (g : ℝ) * (ℓ : ℝ) / (4 * (n : ℝ)) =
            (1 / 2) * ((g : ℝ) * (ℓ : ℝ) / (2 * (n : ℝ))) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right h1e (by positivity)
      exact h2.trans (hstep.trans hge1)
    calc
      (g : ℝ) * (ℓ : ℝ) / 16
          = ((n : ℝ) / 4) * ((g : ℝ) * (ℓ : ℝ) / (4 * (n : ℝ))) := by
            field_simp [hn_pos.ne']; ring
      _ ≤ (Z.card : ℝ) * ((g : ℝ) * (ℓ : ℝ) / (4 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hZ_card (by positivity)
      _ = ∑ _z ∈ Z, (g : ℝ) * (ℓ : ℝ) / (4 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z, pmfProb μ1 {ω₁ | z ∈ acceptedSetA hgt cA ω₁} := Finset.sum_le_sum hper_z
      _ = ∑ ω₁ : Fin g → Fin ℓ → Fin n,
            (μ1 ω₁).toReal * ((Z ∩ acceptedSetA hgt cA ω₁).card : ℝ) := by
          simp_rw [pmfProb_eq_expect, pmfExpect_eq_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          have : (∑ z ∈ Z, if ω₁ ∈ {ω₁ | z ∈ acceptedSetA hgt cA ω₁} then (1 : ℝ) else 0) =
              ((Z.filter fun z ↦ z ∈ acceptedSetA hgt cA ω₁).card : ℝ) := by
            simp only [Set.mem_ofPred_eq, Finset.sum_boole]
          rw [this]; rfl
      _ ≤ ∑ ω₁ : Fin g → Fin ℓ → Fin n,
            (μ1 ω₁).toReal * ((acceptedSetA hgt cA ω₁).card : ℝ) := by
          refine Finset.sum_le_sum fun ω₁ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  -- Bounded differences with `c_j = ℓ`.
  have hbd : HasBoundedDifferences
      (fun ω₁ : Fin g → Fin ℓ → Fin n ↦ ((acceptedSetA hgt cA ω₁).card : ℝ))
      (fun _ : Fin g ↦ (ℓ : ℝ)) := by
    intro ω₁ j a
    set S1 := acceptedSetA hgt cA (Function.update ω₁ j a)
    set S2 := acceptedSetA hgt cA ω₁
    have hdiff1 : (S1 \ S2).card ≤ ℓ := by
      have hsub : S1 \ S2 ⊆ groupTargetSet (Function.update ω₁ j a) j := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv2⟩
        dsimp only [S1, S2] at hv1 hv2
        rw [acceptedSetA_eq] at hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨j', _, hvj'⟩
        by_cases hj : j' = j
        · subst hj; split_ifs at hvj' with hacc
          · exact hvj'
          · exact absurd hvj' (Finset.notMem_empty v)
        · exfalso; apply hv2
          refine Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', ?_⟩
          have hgt_eq : groupTargetSet (Function.update ω₁ j a) j' = groupTargetSet ω₁ j' := by
            simp [groupTargetSet_eq, Function.update_of_ne hj]
          rwa [← hgt_eq]
      exact (Finset.card_le_card hsub).trans
        (by rw [groupTargetSet_eq]; exact Finset.card_image_le.trans (by simp))
    have hdiff2 : (S2 \ S1).card ≤ ℓ := by
      have hsub : S2 \ S1 ⊆ groupTargetSet ω₁ j := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hv2, hv1⟩
        dsimp only [S1, S2] at hv1 hv2
        rw [acceptedSetA_eq] at hv1 hv2
        rcases Finset.mem_biUnion.mp hv2 with ⟨j', _, hvj'⟩
        by_cases hj : j' = j
        · subst hj; split_ifs at hvj' with hacc
          · exact hvj'
          · exact absurd hvj' (Finset.notMem_empty v)
        · exfalso; apply hv1
          refine Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', ?_⟩
          have hgt_eq : groupTargetSet (Function.update ω₁ j a) j' = groupTargetSet ω₁ j' := by
            simp [groupTargetSet_eq, Function.update_of_ne hj]
          rwa [hgt_eq]
      exact (Finset.card_le_card hsub).trans
        (by rw [groupTargetSet_eq]; exact Finset.card_image_le.trans (by simp))
    have hle1 : S1.card ≤ S2.card + (S1 \ S2).card := by
      have hsub : S1 ⊆ S2 ∪ (S1 \ S2) := fun v hv ↦ by
        by_cases hv2 : v ∈ S2
        · exact Finset.mem_union_left _ hv2
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hv2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle2 : S2.card ≤ S1.card + (S2 \ S1).card := by
      have hsub : S2 ⊆ S1 ∪ (S2 \ S1) := fun v hv ↦ by
        by_cases hv1 : v ∈ S1
        · exact Finset.mem_union_left _ hv1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hv1⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [abs_le]
    have hc1 : (S1.card : ℝ) ≤ (S2.card : ℝ) + (ℓ : ℝ) := by exact_mod_cast hle1.trans (by omega)
    have hc2 : (S2.card : ℝ) ≤ (S1.card : ℝ) + (ℓ : ℝ) := by exact_mod_cast hle2.trans (by omega)
    exact ⟨by linarith, by linarith⟩
  have hε : 0 ≤ (g : ℝ) * (ℓ : ℝ) / 32 := by positivity
  have hmcd := hbd.pi_le_mean_sub (fun _ : Fin g ↦ p1) hε
  rw [← pmfProb_eq_toOuterMeasure, ← hμ1_eq] at hmcd
  have hsub : {ω₁ : Fin g → Fin ℓ → Fin n |
      ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32} ⊆
      {ω₁ | ((acceptedSetA hgt cA ω₁).card : ℝ) ≤
        (∑ y, (μ1 y).toReal * ((acceptedSetA hgt cA y).card : ℝ)) -
          (g : ℝ) * (ℓ : ℝ) / 32} := by
    intro ω₁ hω₁; simp only [Set.mem_ofPred_eq] at hω₁ ⊢; linarith
  refine (pmfProb_mono μ1 hsub).trans (hmcd.trans (le_of_eq (congrArg Real.exp ?_)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hg_ne : (g : ℝ) ≠ 0 := by positivity
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
  field_simp [hg_ne, hℓ_ne]
  ring

/-! ### Stage-3 (Round 2 matching size) concentration bound -/

/-- Single-row Round 2 response from row vector `r : Fin n → Bool` and permutation `π`. -/
noncomputable def rowResp {n : ℕ} (S : Finset (Fin n)) (u : Fin n) (r : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) : Option (Fin n) :=
  dem (fun p : Fin n × Fin n ↦ r p.2) ⟨u, randPrefixPerm S π⟩

/-- `rowResp` agrees with `dem` on an assembled configuration for any `L_B` vertex `idx`. -/
theorem dem_assembleCfg_eq_rowResp {n : ℕ} (cA : Fin n → ColA n)
    (rB : Fin (n - n / 2) → Fin n → Bool) (S : Finset (Fin n)) (idx : Fin (n - n / 2))
    (π : Equiv.Perm (Fin n)) :
    dem (assembleCfg cA rB).graph ⟨⟨n / 2 + idx.1, by omega⟩, randPrefixPerm S π⟩ =
      rowResp S ⟨n / 2 + idx.1, by omega⟩ (rB idx) π := by
  have hrow : ∀ v : Fin n,
      (assembleCfg cA rB).graph (⟨n / 2 + idx.1, by omega⟩, v) = rB idx v :=
    assembleCfg_graph_LB cA rB idx
  unfold rowResp
  cases h : dem (fun p : Fin n × Fin n ↦ rB idx p.2)
      ⟨⟨n / 2 + idx.1, by omega⟩, randPrefixPerm S π⟩ with
  | none =>
    rw [dem_eq_none_iff]; intro v; rw [hrow]; exact dem_eq_none_iff.mp h v
  | some v =>
    rw [dem_eq_some_iff]
    have hv := dem_eq_some_iff.mp h
    exact ⟨by rw [hrow]; exact hv.1, fun w hw ↦ by rw [hrow]; exact hv.2 w hw⟩

/-- Joint distribution of one `L_B` row's edges and random permutation. -/
noncomputable def rowJointDist {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    PMF ((Fin n → Bool) × Equiv.Perm (Fin n)) :=
  (rowBDist hn cA).bind fun r ↦ (uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ (r, π)

/-- Product of `rowJointDist` across all `n - n / 2` vertices of `L_B`. -/
noncomputable def distR2Joint {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    PMF (Fin (n - n / 2) → (Fin n → Bool) × Equiv.Perm (Fin n)) :=
  pi fun _ : Fin (n - n / 2) ↦ rowJointDist hn cA

/-- Exact uniformity across `S`: if `S ⊆ T₂`, then every `v₁, v₂ ∈ S` has identical single-row
return probability under `rowJointDist`. -/
theorem prob_rowResp_uniform {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n)
    (S : Finset (Fin n)) (hST2 : ∀ v ∈ S, (cA v).1 = Fin.last 2) (u : Fin n)
    {v₁ v₂ : Fin n} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) :
    pmfProb (rowJointDist hn cA) {p | rowResp S u p.1 p.2 = some v₁} =
      pmfProb (rowJointDist hn cA) {p | rowResp S u p.1 p.2 = some v₂} := by
  classical
  let τ : Equiv.Perm (Fin n) := Equiv.swap v₁ v₂
  have hτS : ∀ x : Fin n, τ x ∈ S ↔ x ∈ S := fun x ↦ by
    by_cases h1 : x = v₁
    · subst h1; simp [τ, hv₁, hv₂]
    · by_cases h2 : x = v₂
      · subst h2; simp [τ, hv₁, hv₂]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτ_layer : ∀ x : Fin n, (cA (τ x)).1 = (cA x).1 := fun x ↦ by
    by_cases h1 : x = v₁
    · subst h1
      have hx := hST2 x hv₁; have hv := hST2 v₂ hv₂
      simp [τ, hx, hv]
    · by_cases h2 : x = v₂
      · subst h2
        have hx := hST2 x hv₂; have hv := hST2 v₁ hv₁
        simp [τ, hx, hv]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let Φ : ((Fin n → Bool) × Equiv.Perm (Fin n)) ≃ ((Fin n → Bool) × Equiv.Perm (Fin n)) :=
    { toFun := fun p ↦ (fun x ↦ p.1 (τ x), p.2.trans τ)
      invFun := fun p ↦ (fun x ↦ p.1 (τ x), p.2.trans τ)
      left_inv := fun ⟨r, π⟩ ↦ by apply Prod.ext <;> [funext x; ext x] <;> simp [τ]
      right_inv := fun ⟨r, π⟩ ↦ by apply Prod.ext <;> [funext x; ext x] <;> simp [τ] }
  have hmass : ∀ p, (rowJointDist hn cA (Φ p)).toReal = (rowJointDist hn cA p).toReal :=
    fun ⟨r, π⟩ ↦ by
      have hraw : ∀ q : (Fin n → Bool) × Equiv.Perm (Fin n),
          rowJointDist hn cA q =
            rowBDist hn cA q.1 * uniformOfFintype (Equiv.Perm (Fin n)) q.2 := by
        intro q
        simp only [rowJointDist, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single q.1]
        · congr 1
          rw [tsum_eq_single q.2]
          · simp
          · intro π' hπ'
            have hne : q ≠ (q.1, π') := fun h ↦ hπ' (congrArg Prod.snd h).symm
            simp [hne]
        · intro r' hr'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun π' ↦ ?_)
          have hne : q ≠ (r', π') := fun h ↦ hr' (congrArg Prod.fst h).symm
          simp [hne]
      rw [hraw (Φ (r, π)), hraw (r, π)]
      congr 1
      simp only [Φ, Equiv.coe_fn_mk, uniformOfFintype_apply]
      congr 1
      rw [rowBDist_eq]
      simp only [pi_apply]
      rw [← Equiv.prod_comp τ]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hlay := hτ_layer x
      simp only [hlay, τ, Equiv.swap_apply_self]
  have hequiv : ∀ p : (Fin n → Bool) × Equiv.Perm (Fin n),
      rowResp S u (Φ p).1 (Φ p).2 = some v₁ ↔ rowResp S u p.1 p.2 = some v₂ := fun ⟨r, π⟩ ↦ by
    dsimp only [rowResp, Φ, Equiv.coe_fn_mk]
    rw [randPrefixPerm_trans_equiv S π τ hτS]
    have hsymm : (fun p : Fin n × Fin n ↦ r (τ p.2)) =
        (fun p : Fin n × Fin n ↦ r (τ.symm p.2)) := by funext p; simp [τ]
    rw [hsymm, dem_trans_perm (fun p : Fin n × Fin n ↦ r p.2) u (randPrefixPerm S π) τ]
    cases dem (fun p : Fin n × Fin n ↦ r p.2) ⟨u, randPrefixPerm S π⟩ with
    | none => simp
    | some w =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro h; have := congrArg τ h; simpa [τ] using this
      · intro h; subst h; simp [τ]
  rw [pmfProb_eq_sum, pmfProb_eq_sum, ← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Set.mem_ofPred_eq, hequiv p, hmass p]

/-- Stage-3 concentration bound: for any `cA` and `S ⊆ T₂` with `1 ≤ |S| ≤ n / 2`, with
probability at least `1 - exp(-|S|² / (128 n))` over `(rB, ω₂) ~ distR2Joint`, at least `|S| / 16`
distinct vertices of `S` are returned by `L_B`. -/
theorem prob_round2_matched_small_le {n : ℕ} (hn : 2 ≤ n) (cA : Fin n → ColA n)
    (S : Finset (Fin n)) (hST2 : ∀ v ∈ S, (cA v).1 = Fin.last 2)
    (hS_pos : 1 ≤ S.card) (hS_le : (S.card : ℝ) ≤ (n : ℝ) / 2) :
    let hn1 : 1 ≤ n := by omega
    pmfProb (distR2Joint hn1 cA)
      {y | ((S.filter fun v ↦
        ∃ idx : Fin (n - n / 2),
          rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v).card : ℝ) ≤
        (S.card : ℝ) / 16} ≤
      Real.exp (-((S.card : ℝ) ^ 2) / (128 * (n : ℝ))) := by
  classical
  intro hn1
  set μ2 := distR2Joint hn1 cA
  set m : ℕ := S.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hS_pos
  have h1e : (1 / 2 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
      rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  have hsingle_row : ∀ (u : Fin n) (v : Fin n), v ∈ S →
      1 / (2 * (n : ℝ)) ≤ pmfProb (rowJointDist hn1 cA) {p | rowResp S u p.1 p.2 = some v} := by
    intro u v hvS
    have hsum_eq : ∑ w ∈ S, pmfProb (rowJointDist hn1 cA) {p | rowResp S u p.1 p.2 = some w} =
        pmfProb (rowJointDist hn1 cA) {p | ∃ w ∈ S, rowResp S u p.1 p.2 = some w} := by
      rw [pmfProb_eq_sum]; simp_rw [pmfProb_eq_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      by_cases hex : ∃ w ∈ S, rowResp S u p.1 p.2 = some w
      · rcases hex with ⟨w₀, hw₀, hw₀_eq⟩
        have hex' : ∃ w ∈ S, rowResp S u p.1 p.2 = some w := ⟨w₀, hw₀, hw₀_eq⟩
        rw [ite_eq_left hex']
        rw [Finset.sum_eq_single w₀]
        · rw [ite_eq_left hw₀_eq]
        · intro w _ hne
          rw [ite_eq_right (by rw [hw₀_eq]; exact fun h ↦ hne (Option.some.inj h).symm)]
        · intro hnot; exact absurd hw₀ hnot
      · rw [ite_eq_right hex]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [ite_eq_right (fun h ↦ hex ⟨w, hw, h⟩)]
    have hconst : ∑ w ∈ S, pmfProb (rowJointDist hn1 cA) {p | rowResp S u p.1 p.2 = some w} =
        (m : ℝ) * pmfProb (rowJointDist hn1 cA) {p | rowResp S u p.1 p.2 = some v} := by
      rw [Finset.sum_congr rfl fun w hw ↦ prob_rowResp_uniform hn1 cA S hST2 u hw hvS,
        Finset.sum_const, nsmul_eq_mul]
    have htot_eq : pmfProb (rowJointDist hn1 cA) {p | ∃ w ∈ S, rowResp S u p.1 p.2 = some w} =
        1 - (1 - 1 / (n : ℝ)) ^ m := by
      have hset : {p : (Fin n → Bool) × Equiv.Perm (Fin n) |
          ∃ w ∈ S, rowResp S u p.1 p.2 = some w} = {p | ∃ w ∈ S, p.1 w = true} := by
        ext ⟨r, π⟩; simp only [Set.mem_ofPred_eq, rowResp]
        exact dem_randPrefixPerm_mem_iff (fun q : Fin n × Fin n ↦ r q.2) u S π
      rw [hset]
      have hmarg : pmfProb (rowJointDist hn1 cA) {p | ∃ w ∈ S, p.1 w = true} =
          pmfProb (rowBDist hn1 cA) {r | ∃ w ∈ S, r w = true} := by
        rw [pmfProb_eq_sum, pmfProb_eq_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hraw : ∀ π : Equiv.Perm (Fin n),
            (rowJointDist hn1 cA (r, π)).toReal =
            (rowBDist hn1 cA r).toReal * (uniformOfFintype (Equiv.Perm (Fin n)) π).toReal := by
          intro π
          have h1 : rowJointDist hn1 cA (r, π) =
              rowBDist hn1 cA r * uniformOfFintype (Equiv.Perm (Fin n)) π := by
            simp only [rowJointDist, PMF.bind_apply, PMF.map_apply]
            rw [tsum_eq_single r]
            · congr 1
              rw [tsum_eq_single π]
              · simp
              · intro π' hπ'
                have hne : (r, π) ≠ (r, π') := fun h ↦ hπ' (congrArg Prod.snd h).symm
                simp [hne]
            · intro r' hr'
              refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun π' ↦ ?_)
              have hne : (r, π) ≠ (r', π') := fun h ↦ hr' (congrArg Prod.fst h).symm
              simp [hne]
          rw [h1, ENNReal.toReal_mul]
        have hsum1 : ∑ π : Equiv.Perm (Fin n),
            (uniformOfFintype (Equiv.Perm (Fin n)) π).toReal = 1 := by
          have := pmfExpect_const (uniformOfFintype (Equiv.Perm (Fin n))) (1 : ℝ)
          rw [pmfExpect_eq_sum] at this
          simpa only [mul_one] using this
        by_cases hr : ∃ w ∈ S, r w = true
        · simp only [Set.mem_ofPred_eq, hr, ↓reduceIte, hraw, ← Finset.mul_sum, hsum1, mul_one]
        · simp only [Set.mem_ofPred_eq, hr, ↓reduceIte, Finset.sum_const_zero]
      rw [hmarg]
      have hcomp := pmfProb_compl (rowBDist hn1 cA) {r : Fin n → Bool | ∀ w ∈ S, r w = false}
      have hcset : ({r : Fin n → Bool | ∀ w ∈ S, r w = false})ᶜ =
          {r : Fin n → Bool | ∃ w ∈ S, r w = true} := by
        ext r
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_false, exists_prop]
      rw [hcset] at hcomp
      have hall : pmfProb (rowBDist hn1 cA) {r : Fin n → Bool | ∀ w ∈ S, r w = false} =
          (1 - 1 / (n : ℝ)) ^ m := by
        rw [pmfProb_eq_expect]
        have hL : (fun r : Fin n → Bool ↦
            if r ∈ {r : Fin n → Bool | ∀ w ∈ S, r w = false} then (1 : ℝ) else 0) =
            fun r ↦ ∏ w : Fin n, if w ∈ S then (if r w = false then (1 : ℝ) else 0) else 1 := by
          funext r
          by_cases h : ∀ w ∈ S, r w = false
          · have hm : r ∈ {r : Fin n → Bool | ∀ w ∈ S, r w = false} := h
            simp only [hm, ↓reduceIte]; symm
            exact Finset.prod_eq_one fun w _ ↦ by
              by_cases hw : w ∈ S
              · simp [hw, h w hw]
              · simp [hw]
          · have hm : r ∉ {r : Fin n → Bool | ∀ w ∈ S, r w = false} := h
            simp only [hm, ↓reduceIte]; push Not at h; obtain ⟨w₀, hw₀S, hr₀⟩ := h
            symm; exact Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [hw₀S, hr₀])
        rw [rowBDist_eq, hL, pmfExpect_pi_prod _
          (fun w b ↦ if w ∈ S then (if b = false then (1 : ℝ) else 0) else 1)]
        have hfac : ∀ w : Fin n,
            pmfExpect (bernoulliPMF (layerEdgeProb n 2 (cA w).1)
              (layerEdgeProb_mem_Icc (k := 2) hn1 (cA w).1).1
              (layerEdgeProb_mem_Icc (k := 2) hn1 (cA w).1).2)
              (fun b ↦ if w ∈ S then (if b = false then (1 : ℝ) else 0) else 1) =
            if w ∈ S then 1 - 1 / (n : ℝ) else 1 := fun w ↦ by
          by_cases hw : w ∈ S
          · simp only [hw, ↓reduceIte, pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal]
            rw [hST2 w hw, layerEdgeProb_last (by omega : 1 ≤ 2), one_div]
            simp
          · simp [hw, pmfExpect_const]
        simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hcard : (Finset.univ.filter fun w : Fin n ↦ w ∈ S).card = m := by
          congr 1; ext w; simp
        rw [hcard]
      linarith
    have hge := one_sub_pow_ge_one_sub_inv_exp_mul_min
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      (by rw [one_div_le hn_pos zero_lt_one, div_one]; exact_mod_cast hn1) hS_pos
    have hmin_eq : min (1 : ℝ) ((m : ℝ) * (1 / (n : ℝ))) = (m : ℝ) / (n : ℝ) := by
      have hle1 : (m : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hn_pos]; linarith
      rw [min_eq_right hle1, mul_one_div]
    rw [hmin_eq] at hge
    have htot_ge : (m : ℝ) / (2 * (n : ℝ)) ≤
        (m : ℝ) * pmfProb (rowJointDist hn1 cA) {p | rowResp S u p.1 p.2 = some v} := by
      rw [← hconst, hsum_eq, htot_eq]
      have : (m : ℝ) / (2 * (n : ℝ)) = (1 / 2) * ((m : ℝ) / (n : ℝ)) := by ring
      exact (this ▸ mul_le_mul_of_nonneg_right h1e (by positivity)).trans hge
    have : (m : ℝ) * (1 / (2 * (n : ℝ))) ≤
        (m : ℝ) * pmfProb (rowJointDist hn1 cA) {p | rowResp S u p.1 p.2 = some v} := by
      linarith [show (m : ℝ) * (1 / (2 * (n : ℝ))) = (m : ℝ) / (2 * (n : ℝ)) by ring]
    exact le_of_mul_le_mul_left this hm_pos
  let fM : (Fin (n - n / 2) → (Fin n → Bool) × Equiv.Perm (Fin n)) → ℝ := fun y ↦
    ((S.filter fun v ↦
      ∃ idx : Fin (n - n / 2),
        rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v).card : ℝ)
  have hmB_pos : 1 ≤ n - n / 2 := by omega
  have hmB_ge : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
    have h2 : ((n - n / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.div_le_self n 2)
    have h3 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    linarith
  have hmean_ge : (m : ℝ) / 8 ≤ ∑ y, (μ2 y).toReal * fM y := by
    have hper_v : ∀ v ∈ S, (1 / 8 : ℝ) ≤
        pmfProb μ2 {y | ∃ idx : Fin (n - n / 2),
          rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v} := fun v hvS ↦ by
      have hmiss : pmfProb μ2 {y | ∀ idx : Fin (n - n / 2),
          rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v} ≤
          (1 - 1 / (2 * (n : ℝ))) ^ (n - n / 2) := by
        rw [pmfProb_eq_expect]
        have hL : (fun y : Fin (n - n / 2) → (Fin n → Bool) × Equiv.Perm (Fin n) ↦
            if y ∈ {y | ∀ idx : Fin (n - n / 2),
              rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v}
            then (1 : ℝ) else 0) =
            fun y ↦ ∏ idx : Fin (n - n / 2),
              if rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v
              then (1 : ℝ) else 0 := by
          funext y
          by_cases h : ∀ idx : Fin (n - n / 2),
              rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v
          · have hm : y ∈ {y | ∀ idx : Fin (n - n / 2),
                rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v} := h
            simp only [hm, ↓reduceIte]; symm; exact Finset.prod_eq_one fun idx _ ↦ by simp [h idx]
          · have hm : y ∉ {y | ∀ idx : Fin (n - n / 2),
                rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v} := h
            simp only [hm, ↓reduceIte]; push Not at h; obtain ⟨idx₀, hidx₀⟩ := h
            symm; exact Finset.prod_eq_zero (Finset.mem_univ idx₀) (by simp [hidx₀])
        change pmfExpect (pi fun _ : Fin (n - n / 2) ↦ rowJointDist hn1 cA) _ ≤ _
        rw [hL, pmfExpect_pi_prod (fun _ : Fin (n - n / 2) ↦ rowJointDist hn1 cA)
          (fun idx p ↦
            if rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 ≠ some v then (1 : ℝ) else 0)]
        have hfac : ∀ idx : Fin (n - n / 2),
            pmfExpect (rowJointDist hn1 cA)
              (fun p ↦
                if rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 ≠ some v then (1 : ℝ) else 0) ≤
            1 - 1 / (2 * (n : ℝ)) := fun idx ↦ by
          have hcomp := pmfProb_compl (rowJointDist hn1 cA)
            {p | rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 = some v}
          have heq : pmfExpect (rowJointDist hn1 cA)
              (fun p ↦
                if rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 ≠ some v then (1 : ℝ) else 0) =
              pmfProb (rowJointDist hn1 cA)
                ({p | rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 = some v})ᶜ := by
            rw [pmfProb_eq_expect]; rfl
          rw [heq]; linarith [hsingle_row ⟨n / 2 + idx.1, by omega⟩ v hvS]
        have hfac_nn : ∀ idx : Fin (n - n / 2),
            0 ≤ pmfExpect (rowJointDist hn1 cA)
              (fun p ↦
                if rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 ≠ some v then (1 : ℝ) else 0) :=
          fun _ ↦ pmfExpect_nonneg _ fun _ ↦ by split_ifs <;> norm_num
        calc
          ∏ idx : Fin (n - n / 2), pmfExpect (rowJointDist hn1 cA)
              (fun p ↦
                if rowResp S ⟨n / 2 + idx.1, by omega⟩ p.1 p.2 ≠ some v then (1 : ℝ) else 0)
              ≤ ∏ _idx : Fin (n - n / 2), (1 - 1 / (2 * (n : ℝ))) :=
                Finset.prod_le_prod₀ (fun idx _ ↦ hfac_nn idx) (fun idx _ ↦ hfac idx)
          _ = (1 - 1 / (2 * (n : ℝ))) ^ (n - n / 2) := by simp
      have hcomp := pmfProb_compl μ2 {y | ∃ idx : Fin (n - n / 2),
        rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v}
      have hcset : ({y : Fin (n - n / 2) → (Fin n → Bool) × Equiv.Perm (Fin n) |
          ∃ idx : Fin (n - n / 2),
            rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v})ᶜ =
          {y | ∀ idx : Fin (n - n / 2),
            rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 ≠ some v} := by
        ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists]
      rw [hcset] at hcomp
      have hge1 : 1 - (1 - 1 / (2 * (n : ℝ))) ^ (n - n / 2) ≤
          pmfProb μ2 {y | ∃ idx : Fin (n - n / 2),
            rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v} := by linarith
      have hp_le1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
      have hstep := one_sub_pow_ge_one_sub_inv_exp_mul_min (by positivity) hp_le1 hmB_pos
      have hmin_ge : (1 / 4 : ℝ) ≤ min 1 (((n - n / 2 : ℕ) : ℝ) * (1 / (2 * (n : ℝ)))) := by
        refine le_min (by norm_num) ?_
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      have h2 : (1 / 8 : ℝ) ≤
          (1 - (Real.exp 1)⁻¹) * min 1 (((n - n / 2 : ℕ) : ℝ) * (1 / (2 * (n : ℝ)))) := by
        nlinarith
      exact h2.trans (hstep.trans hge1)
    calc
      (m : ℝ) / 8 = ∑ _v ∈ S, (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S, pmfProb μ2 {y | ∃ idx : Fin (n - n / 2),
            rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 = some v} :=
            Finset.sum_le_sum hper_v
      _ = ∑ y, (μ2 y).toReal * fM y := by
            simp_rw [pmfProb_eq_expect, pmfExpect_eq_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.mul_sum]; congr 1
            simp only [Set.mem_ofPred_eq, Finset.sum_boole, fM]
  have hbd : HasBoundedDifferences fM (fun _ : Fin (n - n / 2) ↦ (1 : ℝ)) := by
    intro y idx a
    set T1 := S.filter fun v ↦
      ∃ j : Fin (n - n / 2),
        rowResp S ⟨n / 2 + j.1, by omega⟩ ((Function.update y idx a) j).1
          ((Function.update y idx a) j).2 = some v
    set T2 := S.filter fun v ↦
      ∃ j : Fin (n - n / 2),
        rowResp S ⟨n / 2 + j.1, by omega⟩ (y j).1 (y j).2 = some v
    have hdiff1 : (T1 \ T2).card ≤ 1 := by
      cases h : rowResp S ⟨n / 2 + idx.1, by omega⟩ a.1 a.2 with
      | none =>
        have hempty : T1 \ T2 = ∅ := by
          ext v; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
          intro hv1; rcases Finset.mem_filter.mp hv1 with ⟨hvS, j, hj⟩
          refine Finset.mem_filter.mpr ⟨hvS, j, ?_⟩
          by_cases hji : j = idx
          · subst hji; simp [Function.update_self, h] at hj
          · simpa [Function.update_of_ne hji] using hj
        rw [hempty]; simp
      | some w =>
        have hsub : T1 \ T2 ⊆ {w} := by
          intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv2⟩
          rcases Finset.mem_filter.mp hv1 with ⟨hvS, j, hj⟩
          by_cases hji : j = idx
          · subst hji; simp only [Function.update_self, h, Option.some.injEq] at hj
            exact Finset.mem_singleton.mpr hj.symm
          · exfalso; apply hv2; refine Finset.mem_filter.mpr ⟨hvS, j, ?_⟩
            simpa [Function.update_of_ne hji] using hj
        exact (Finset.card_le_card hsub).trans (by simp)
    have hdiff2 : (T2 \ T1).card ≤ 1 := by
      cases h : rowResp S ⟨n / 2 + idx.1, by omega⟩ (y idx).1 (y idx).2 with
      | none =>
        have hempty : T2 \ T1 = ∅ := by
          ext v; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
          intro hv2; rcases Finset.mem_filter.mp hv2 with ⟨hvS, j, hj⟩
          refine Finset.mem_filter.mpr ⟨hvS, j, ?_⟩
          by_cases hji : j = idx
          · subst hji; rw [h] at hj; cases hj
          · simpa [Function.update_of_ne hji] using hj
        rw [hempty]; simp
      | some w =>
        have hsub : T2 \ T1 ⊆ {w} := by
          intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hv2, hv1⟩
          rcases Finset.mem_filter.mp hv2 with ⟨hvS, j, hj⟩
          by_cases hji : j = idx
          · subst hji; rw [h, Option.some.injEq] at hj
            exact Finset.mem_singleton.mpr hj.symm
          · exfalso; apply hv1; refine Finset.mem_filter.mpr ⟨hvS, j, ?_⟩
            simpa [Function.update_of_ne hji] using hj
        exact (Finset.card_le_card hsub).trans (by simp)
    have hle1 : T1.card ≤ T2.card + (T1 \ T2).card := by
      have hsub : T1 ⊆ T2 ∪ (T1 \ T2) := fun v hv ↦ by
        by_cases hv2 : v ∈ T2
        · exact Finset.mem_union_left _ hv2
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hv2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle2 : T2.card ≤ T1.card + (T2 \ T1).card := by
      have hsub : T2 ⊆ T1 ∪ (T2 \ T1) := fun v hv ↦ by
        by_cases hv1 : v ∈ T1
        · exact Finset.mem_union_left _ hv1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hv1⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [abs_le]
    have hc1 : (T1.card : ℝ) ≤ (T2.card : ℝ) + 1 := by exact_mod_cast hle1.trans (by omega)
    have hc2 : (T2.card : ℝ) ≤ (T1.card : ℝ) + 1 := by exact_mod_cast hle2.trans (by omega)
    exact ⟨by linarith, by linarith⟩
  have hε : 0 ≤ (m : ℝ) / 16 := by positivity
  have hmcd := hbd.pi_le_mean_sub (fun _ : Fin (n - n / 2) ↦ rowJointDist hn1 cA) hε
  rw [← pmfProb_eq_toOuterMeasure] at hmcd
  have hsub : {y | fM y ≤ (m : ℝ) / 16} ⊆
      {y | fM y ≤ (∑ y', (μ2 y').toReal * fM y') - (m : ℝ) / 16} := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy ⊢; linarith
  refine (pmfProb_mono μ2 hsub).trans (hmcd.trans (Real.exp_le_exp.mpr ?_))
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmB_le_n : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (n / 2)
  have hmB_pos_r : (0 : ℝ) < ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast hmB_pos
  have hnum : -2 * ((m : ℝ) / 16) ^ 2 = -((m : ℝ) ^ 2 / 128) := by ring
  rw [hnum, neg_div, neg_div, neg_le_neg_iff]
  have h1 : (m : ℝ) ^ 2 / (128 * (n : ℝ)) = ((m : ℝ) ^ 2 / 128) / (n : ℝ) := by ring
  rw [h1]
  exact div_le_div_of_nonneg_left (by positivity) hmB_pos_r hmB_le_n

/-- Unfolding lemma for `rowJointDist`. -/
theorem rowJointDist_eq {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    rowJointDist hn cA = (rowBDist hn cA).bind fun r ↦
      (uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ (r, π) := by rfl

/-- Unfolding lemma for `distR2Joint`. -/
theorem distR2Joint_eq {n : ℕ} (hn : 1 ≤ n) (cA : Fin n → ColA n) :
    distR2Joint hn cA = pi fun _ : Fin (n - n / 2) ↦ rowJointDist hn cA := by rfl

end Papers.arxiv_2610_18777
