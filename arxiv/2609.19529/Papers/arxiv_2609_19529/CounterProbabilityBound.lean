/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.BlockMarkovCombinatorics

/-!
# Counter Collision Probability Bound and Surprise Separation (`lemma:probability_bound`)

This module formalizes Appendix `sec:proof_probability_bound` (`lemma:probability_bound`) and
Eq. `eq:MC_surprise_separation` of Nakul, Muthukumar, and Pananjady (`arXiv:2609.19529v1`):

- `counterStepMat` and `sum_unif_counterStepMat_pow_ge_le`: elementary matrix-power tail bound
  `P_Unif(L_m ≥ a) ≤ (ℓ - min a ℓ) / ℓ` proved by strong induction on `m`.
- `lemma_probability_bound` (`lemma:probability_bound`): for `ℓ ≥ 2` and `n ≥ 2 * ℓ`,
  `P(N_{L_{n+1}} = 0) ≤ 1 / 2`.
- `mc_surprise_separation` (`eq:MC_surprise_separation`): for `1/2 ≤ q < p ≤ 3/4`,
  `9 / 20 * (p - q) ≤ surpriseProb_q - surpriseProb_p`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2609_19529

section ProbabilityBoundAndSeparation

/-- Single-step counter transition matrix on `Fin ℓ`. -/
def counterStepMat (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ := fun r r' ↦
  if r.1 = 0 then (ℓ : ℝ)⁻¹ else if r'.1 + 1 = r.1 then 1 else 0

lemma counterStepMat_def (ℓ : ℕ) (r r' : Fin ℓ) :
    counterStepMat ℓ r r' =
      if r.1 = 0 then (ℓ : ℝ)⁻¹ else if r'.1 + 1 = r.1 then 1 else 0 := by rfl

lemma counterStepMat_nonneg (ℓ : ℕ) (r r' : Fin ℓ) : 0 ≤ counterStepMat ℓ r r' := by
  rw [counterStepMat_def]
  split_ifs <;> positivity

lemma counterStepMat_pow_nonneg (ℓ m : ℕ) (r r' : Fin ℓ) : 0 ≤ (counterStepMat ℓ ^ m) r r' := by
  induction m generalizing r with
  | zero =>
    rw [pow_zero]
    by_cases h : r = r' <;> simp [Matrix.one_apply, h]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (counterStepMat_nonneg ℓ r s) (ih s)

private lemma counterStepMat_pow_add_le {ℓ : ℕ} (k d : ℕ) (r₀ r : Fin ℓ) (hk : k ≤ r₀.1) :
    (counterStepMat ℓ ^ (k + d)) r₀ r =
      (counterStepMat ℓ ^ d) ⟨r₀.1 - k, by have := r₀.isLt; omega⟩ r := by
  induction k generalizing r₀ with
  | zero => simp
  | succ k ih =>
    have hne : r₀.1 ≠ 0 := by omega
    let r₁ : Fin ℓ := ⟨r₀.1 - 1, by have := r₀.isLt; omega⟩
    rw [show k + 1 + d = 1 + (k + d) by omega, pow_add, pow_one, Matrix.mul_apply]
    have hsum : ∑ s : Fin ℓ, counterStepMat ℓ r₀ s * (counterStepMat ℓ ^ (k + d)) s r =
        (counterStepMat ℓ ^ (k + d)) r₁ r := by
      rw [Finset.sum_eq_single r₁]
      · have hm : counterStepMat ℓ r₀ r₁ = 1 := by
          rw [counterStepMat_def, ite_eq_right hne, ite_eq_left (by dsimp [r₁]; omega)]
        rw [hm, one_mul]
      · intro s _ hs
        have hm : counterStepMat ℓ r₀ s = 0 := by
          rw [counterStepMat_def, ite_eq_right hne,
            ite_eq_right fun h ↦ hs (Fin.ext (by dsimp [r₁]; omega))]
        rw [hm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r₁) h
    have hr1_le : k ≤ r₁.1 := by dsimp [r₁]; omega
    have hidx : (⟨r₁.1 - k, by have := r₁.isLt; omega⟩ : Fin ℓ) =
        ⟨r₀.1 - (k + 1), by have := r₀.isLt; omega⟩ := by
      refine Fin.ext ?_
      change r₁.1 - k = r₀.1 - (k + 1)
      have hr1 : r₁.1 = r₀.1 - 1 := rfl
      omega
    rw [hsum, ih r₁ hr1_le, hidx]

private lemma counterStepMat_pow_zero_row {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (d : ℕ) (r : Fin ℓ) :
    (counterStepMat ℓ ^ (1 + d)) ⟨0, hℓ⟩ r =
      ∑ s : Fin ℓ, (ℓ : ℝ)⁻¹ * (counterStepMat ℓ ^ d) s r := by
  rw [pow_add, pow_one, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [counterStepMat_def, ite_eq_left rfl]

private lemma card_fin_filter_ge (ℓ a : ℕ) :
    (Finset.univ.filter fun r : Fin ℓ ↦ a ≤ r.1).card = ℓ - min a ℓ := by
  have hbij : Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1) =
      (Finset.univ : Finset (Fin (ℓ - min a ℓ))).image fun i ↦
        ⟨min a ℓ + i.1, by have := i.isLt; omega⟩ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      refine ⟨⟨r.1 - min a ℓ, by have := r.isLt; omega⟩, ?_⟩
      exact Fin.ext (by simp; omega)
    · rintro ⟨i, rfl⟩; simp; omega
  rw [hbij, Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]

private lemma sum_unif_counterStepMat_pow_ge_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ (m a : ℕ),
      ∑ r₀ : Fin ℓ, (ℓ : ℝ)⁻¹ *
          ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
            (counterStepMat ℓ ^ m) r₀ r ≤
        ((ℓ - min a ℓ : ℕ) : ℝ) / ℓ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a
    have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    rcases m with _ | m'
    · have hterm : ∀ r₀ : Fin ℓ,
          ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
            (counterStepMat ℓ ^ 0) r₀ r =
          if a ≤ r₀.1 then (1 : ℝ) else 0 := fun r₀ ↦ by
        rw [pow_zero]
        by_cases h : a ≤ r₀.1
        · rw [ite_eq_left h, Finset.sum_eq_single r₀]
          · simp
          · intro r _ hr
            rw [Matrix.one_apply_ne (Ne.symm hr)]
          · intro hr
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, h⟩) hr
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne : r₀ ≠ r := fun heq ↦ h (heq ▸ (Finset.mem_filter.mp hr).2)
          rw [Matrix.one_apply_ne hne]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_boole, card_fin_filter_ge]
      ring_nf; rfl
    · let m := m' + 1
      have hterm_lt : ∀ r₀ : Fin ℓ, r₀.1 < m →
          (ℓ : ℝ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
            (counterStepMat ℓ ^ m) r₀ r ≤
          (ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ) := fun r₀ hr₀ ↦ by
        have hm_eq : m = r₀.1 + (1 + (m - r₀.1 - 1)) := by omega
        have hstep : ∀ r : Fin ℓ, (counterStepMat ℓ ^ m) r₀ r =
            ∑ s : Fin ℓ, (ℓ : ℝ)⁻¹ * (counterStepMat ℓ ^ (m - r₀.1 - 1)) s r := fun r ↦ by
          conv_lhs => rw [hm_eq]
          rw [counterStepMat_pow_add_le r₀.1 _ r₀ r le_rfl]
          have h0 : (⟨r₀.1 - r₀.1, by omega⟩ : Fin ℓ) = ⟨0, hℓ⟩ := Fin.ext (by simp)
          rw [h0, counterStepMat_pow_zero_row hℓ]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have hih := ih (m - r₀.1 - 1) (by omega) a
        rw [← Finset.mul_sum] at hih
        exact mul_le_mul_of_nonneg_left hih (by positivity)
      have hterm_ge : ∀ r₀ : Fin ℓ, m ≤ r₀.1 →
          (ℓ : ℝ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
            (counterStepMat ℓ ^ m) r₀ r =
          (ℓ : ℝ)⁻¹ * (if m + a ≤ r₀.1 then (1 : ℝ) else 0) := fun r₀ hr₀ ↦ by
        congr 1
        have hpt : ∀ r : Fin ℓ, (counterStepMat ℓ ^ m) r₀ r =
            if (⟨r₀.1 - m, by omega⟩ : Fin ℓ) = r then 1 else 0 := fun r ↦ by
          have := counterStepMat_pow_add_le m 0 r₀ r hr₀
          simpa [Matrix.one_apply] using this
        simp_rw [hpt]
        by_cases hma : m + a ≤ r₀.1
        · rw [ite_eq_left hma, Finset.sum_eq_single ⟨r₀.1 - m, by omega⟩]
          · simp
          · intro r _ hr; simp [Ne.symm hr]
          · intro hr
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) hr
        · rw [ite_eq_right hma]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have har := (Finset.mem_filter.mp hr).2
          have hne : (⟨r₀.1 - m, by omega⟩ : Fin ℓ) ≠ r := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [hne]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin ℓ)) (fun r₀ ↦ r₀.1 < m)]
      have hsum1 : ∑ r₀ ∈ Finset.univ.filter (fun r₀ : Fin ℓ ↦ r₀.1 < m),
            (ℓ : ℝ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
              (counterStepMat ℓ ^ m) r₀ r ≤
          ((min m ℓ : ℕ) : ℝ) * ((ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ)) := by
        have hcard1 : (Finset.univ.filter fun r₀ : Fin ℓ ↦ r₀.1 < m).card = min m ℓ := by
          let emb : Fin (min m ℓ) → Fin ℓ := fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
          have hinj_emb : Function.Injective emb :=
            fun i j h ↦ Fin.ext (congrArg (Fin.val (n := ℓ)) h)
          have hbij : Finset.univ.filter (fun r₀ : Fin ℓ ↦ r₀.1 < m) = Finset.univ.image emb := by
            ext r₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
            exact ⟨fun h ↦ ⟨⟨r₀.1, lt_min h r₀.isLt⟩, rfl⟩,
              fun ⟨i, hi⟩ ↦ hi ▸ lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
          rw [hbij, Finset.card_image_of_injective Finset.univ hinj_emb, Finset.card_univ,
            Fintype.card_fin]
        calc ∑ r₀ ∈ Finset.univ.filter (fun r₀ : Fin ℓ ↦ r₀.1 < m), _
            ≤ ∑ _r₀ ∈ Finset.univ.filter (fun r₀ : Fin ℓ ↦ r₀.1 < m),
                (ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ) :=
              Finset.sum_le_sum fun r₀ hr₀ ↦ hterm_lt r₀ (Finset.mem_filter.mp hr₀).2
          _ = _ := by rw [Finset.sum_const, hcard1, nsmul_eq_mul]
      have hsum2 : ∑ r₀ ∈ Finset.univ.filter (fun r₀ : Fin ℓ ↦ ¬ r₀.1 < m),
            (ℓ : ℝ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
              (counterStepMat ℓ ^ m) r₀ r =
          (ℓ : ℝ)⁻¹ * ((ℓ - min (m + a) ℓ : ℕ) : ℝ) := by
        have hrew : ∀ r₀ ∈ Finset.univ.filter (fun r₀ : Fin ℓ ↦ ¬ r₀.1 < m),
            (ℓ : ℝ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ a ≤ r.1),
              (counterStepMat ℓ ^ m) r₀ r =
            (ℓ : ℝ)⁻¹ * (if m + a ≤ r₀.1 then (1 : ℝ) else 0) :=
          fun r₀ hr₀ ↦ hterm_ge r₀ (not_lt.mp (Finset.mem_filter.mp hr₀).2)
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        congr 1
        have hfilt2 : (Finset.univ.filter fun r₀ : Fin ℓ ↦ ¬ r₀.1 < m).filter
            (fun r₀ : Fin ℓ ↦ m + a ≤ r₀.1) =
            Finset.univ.filter (fun r₀ : Fin ℓ ↦ m + a ≤ r₀.1) := by
          ext r₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [Finset.sum_boole, Finset.filter_filter]
        have hfilt_eq : Finset.univ.filter (fun r₀ : Fin ℓ ↦ ¬ r₀.1 < m ∧ m + a ≤ r₀.1) =
            Finset.univ.filter (fun r₀ : Fin ℓ ↦ m + a ≤ r₀.1) := by
          ext r₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt_eq, card_fin_filter_ge]
      have hcomb : ((min m ℓ : ℕ) : ℝ) * ((ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ)) +
          (ℓ : ℝ)⁻¹ * ((ℓ - min (m + a) ℓ : ℕ) : ℝ) ≤
          ((ℓ - min a ℓ : ℕ) : ℝ) / ℓ := by
        rcases le_or_gt ℓ m with hmℓ | hmℓ
        · have hm1 : min m ℓ = ℓ := min_eq_right hmℓ
          have hm2 : min (m + a) ℓ = ℓ := min_eq_right (le_trans hmℓ (Nat.le_add_right m a))
          rw [hm1, hm2, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
          have : (ℓ : ℝ) * ((ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ)) =
              ((ℓ - min a ℓ : ℕ) : ℝ) / ℓ := by field_simp [hℓ_pos.ne']
          linarith
        · have hm1 : min m ℓ = m := min_eq_left hmℓ.le
          rw [hm1]
          rcases le_or_gt (m + a) ℓ with hma | hma
          · have hm2 : min (m + a) ℓ = m + a := min_eq_left hma
            have haℓ : a ≤ ℓ := by omega
            have hmin_a : min a ℓ = a := min_eq_left haℓ
            rw [hm2, hmin_a]
            have h1 : ((ℓ - a : ℕ) : ℝ) = (ℓ : ℝ) - a := Nat.cast_sub haℓ
            have h2 : ((ℓ - (m + a) : ℕ) : ℝ) = (ℓ : ℝ) - m - a := by
              rw [Nat.cast_sub hma]; push_cast; ring
            rw [h1, h2, show (m : ℝ) * ((ℓ : ℝ)⁻¹ * (((ℓ : ℝ) - a) / ℓ)) +
                (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) - m - a) =
                (((ℓ : ℝ) - a) / ℓ) - (m : ℝ) * (a : ℝ) / (ℓ * ℓ) by
              field_simp [hℓ_pos.ne']; ring]
            have hnonneg : 0 ≤ (m : ℝ) * (a : ℝ) / (ℓ * ℓ) := by positivity
            linarith
          · have hm2 : min (m + a) ℓ = ℓ := min_eq_right hma.le
            rw [hm2, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
            have hm_le_r : (m : ℝ) ≤ ℓ := by exact_mod_cast hmℓ.le
            have hfac_nonneg : 0 ≤ (ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ) := by positivity
            calc (m : ℝ) * ((ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ))
                ≤ (ℓ : ℝ) * ((ℓ : ℝ)⁻¹ * (((ℓ - min a ℓ : ℕ) : ℝ) / ℓ)) :=
                  mul_le_mul_of_nonneg_right hm_le_r hfac_nonneg
              _ = ((ℓ - min a ℓ : ℕ) : ℝ) / ℓ := by field_simp [hℓ_pos.ne']
      linarith

private lemma sum_prod_counterStepMat_eq_pow {ℓ : ℕ} :
    ∀ (m : ℕ) (r_init : Fin ℓ) (f : Fin ℓ → ℝ),
      (∑ L ∈ Finset.univ.filter (fun L : Fin (m + 1) → Fin ℓ ↦ L 0 = r_init),
          (∏ i : Fin m, counterStepMat ℓ (L i.castSucc) (L i.succ)) * f (L (Fin.last m))) =
        ∑ r : Fin ℓ, (counterStepMat ℓ ^ m) r_init r * f r := by
  intro m
  induction m with
  | zero =>
    intro r_init f
    have heq : (Finset.univ.filter fun L : Fin 1 → Fin ℓ ↦ L 0 = r_init) =
        {fun _ ↦ r_init} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ by rw [h]⟩
    rw [heq, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero]
    rw [Finset.sum_eq_single r_init]
    · simp
    · intro r _ hr; rw [Matrix.one_apply_ne (Ne.symm hr), zero_mul]
    · intro h; exact absurd (Finset.mem_univ r_init) h
  | succ m ih =>
    intro r_init f
    have hbij : (∑ L ∈ Finset.univ.filter (fun L : Fin (m + 2) → Fin ℓ ↦ L 0 = r_init),
          (∏ i : Fin (m + 1), counterStepMat ℓ (L i.castSucc) (L i.succ)) *
            f (L (Fin.last (m + 1)))) =
        ∑ L' : Fin (m + 1) → Fin ℓ,
          (counterStepMat ℓ r_init (L' 0) *
            ∏ i : Fin m, counterStepMat ℓ (L' i.castSucc) (L' i.succ)) * f (L' (Fin.last m)) := by
      refine (Finset.sum_bij (fun L' _ ↦ Fin.cons r_init L')
        (fun L' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun L₁ _ L₂ _ h ↦ by simpa using congrArg Fin.tail h)
        (fun L hL ↦ ⟨Fin.tail L, Finset.mem_univ _,
          by simpa [(Finset.mem_filter.mp hL).2] using Fin.cons_self_tail L⟩)
        (fun L' _ ↦ ?_)).symm
      rw [Fin.prod_univ_succ]
      simp
    rw [hbij]
    have hpart : (∑ L' : Fin (m + 1) → Fin ℓ,
          (counterStepMat ℓ r_init (L' 0) *
            ∏ i : Fin m, counterStepMat ℓ (L' i.castSucc) (L' i.succ)) * f (L' (Fin.last m))) =
        ∑ r₁ : Fin ℓ, counterStepMat ℓ r_init r₁ *
          ∑ L' ∈ Finset.univ.filter (fun L' : Fin (m + 1) → Fin ℓ ↦ L' 0 = r₁),
            (∏ i : Fin m, counterStepMat ℓ (L' i.castSucc) (L' i.succ)) * f (L' (Fin.last m)) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (m + 1) → Fin ℓ)) (fun L' ↦ L' 0)]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L' hL' ↦ ?_
      rw [(Finset.mem_filter.mp hL').2]
      ring
    rw [hpart]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    ring

private lemma isValidCounterPath_descent {ℓ n : ℕ} {L : Fin (n + 1) → Fin ℓ}
    (hL : IsValidCounterPath ℓ n L) :
    ∀ (s t : ℕ), (hs : s ≤ n) → (hs0 : s + t ≤ n) → t ≤ (L ⟨s, by omega⟩).1 →
      (L ⟨s + t, by omega⟩).1 + t = (L ⟨s, by omega⟩).1 := by
  intro s t hs hst hle
  induction t with
  | zero => simp
  | succ t ih =>
    have iht := ih (by omega) (by omega)
    let i : Fin n := ⟨s + t, by omega⟩
    have hne : (L i.castSucc).1 ≠ 0 := by
      have : i.castSucc = ⟨s + t, by omega⟩ := rfl
      rw [this]; omega
    have hdrop := (isValidCounterPath_iff _ _ _).mp hL i hne
    have h1 : i.castSucc = ⟨s + t, by omega⟩ := Fin.ext rfl
    have h2 : i.succ = ⟨s + (t + 1), by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [h1, h2] at hdrop
    omega

/-- Lemma `lemma:probability_bound`: for `ℓ ≥ 2` and `n ≥ 2 * ℓ`, under the counter law of the
block Markov chain, `P(N_{L_{n+1}} = 0) ≤ 1 / 2`. -/
lemma lemma_probability_bound {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 * ℓ ≤ n) :
    ∑ L ∈ Finset.univ.filter (fun L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L} ↦
        counterCount L.1 = 0),
      counterPathWeight ℓ n L.1 ≤ 1 / 2 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  let E : Finset (Fin (n + 1) → Fin ℓ) :=
    Finset.univ.filter fun L ↦ IsValidCounterPath ℓ n L ∧ counterCount L = 0
  have hsub_eq :
      (∑ L ∈ Finset.univ.filter (fun L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L} ↦
          counterCount L.1 = 0), counterPathWeight ℓ n L.1) =
        ∑ L ∈ E, counterPathWeight ℓ n L := by
    refine Finset.sum_bij (fun L _ ↦ L.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hL ⊢
      exact ⟨L.2, hL⟩
    · intro L hL
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hL
      exact ⟨⟨L, hL.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL.2⟩, rfl⟩
  rw [hsub_eq]
  let getR2 (L : Fin (n + 1) → Fin ℓ) : Fin ℓ := L ⟨(L 0).1 + 1, by have := (L 0).isLt; omega⟩
  rw [← Finset.sum_fiberwise E (fun L ↦ L 0)]
  have houter : ∀ r₀ : Fin ℓ,
      (∑ L ∈ E.filter (fun L ↦ L 0 = r₀), counterPathWeight ℓ n L) ≤
        blockCounterStationary ℓ r₀ * (((ℓ - 1 : ℕ) : ℝ) / (2 * ℓ)) := by
    intro r₀
    rw [← Finset.sum_fiberwise (E.filter fun L ↦ L 0 = r₀) getR2]
    have hinner : ∀ r₂ : Fin ℓ,
        (∑ L ∈ (E.filter fun L ↦ L 0 = r₀).filter (fun L ↦ getR2 L = r₂),
          counterPathWeight ℓ n L) ≤
          blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹ * (((ℓ - (r₂.1 + 1) : ℕ) : ℝ) / ℓ) := by
      intro r₂
      let S := (E.filter fun L ↦ L 0 = r₀).filter (fun L ↦ getR2 L = r₂)
      let k₂ : ℕ := r₀.1 + r₂.1 + 2
      have hk₂ : k₂ ≤ n := by have := r₀.isLt; have := r₂.isLt; dsimp [k₂]; omega
      let d : ℕ := n - k₂
      have hkd : k₂ + d = n := by omega
      let tailMap (L : Fin (n + 1) → Fin ℓ) : Fin (d + 1) → Fin ℓ :=
        fun j ↦ L ⟨k₂ + j.1, by omega⟩
      have hinj : Set.InjOn tailMap S := by
        intro L₁ hL₁ L₂ hL₂ htail
        simp only [Finset.mem_coe, S, Finset.mem_filter, E, Finset.mem_univ, true_and] at hL₁ hL₂
        funext t
        refine Fin.ext ?_
        by_cases htk : k₂ ≤ t.1
        · have h := congrFun htail ⟨t.1 - k₂, by omega⟩
          dsimp only [tailMap] at h
          have heq_idx : (⟨k₂ + (t.1 - k₂), by omega⟩ : Fin (n + 1)) = t :=
            Fin.ext (by dsimp; omega)
          rw [heq_idx] at h
          exact congrArg Fin.val h
        · have hL1_0 : L₁ 0 = r₀ := hL₁.1.2
          have hL2_0 : L₂ 0 = r₀ := hL₂.1.2
          have hz1 : (L₁ ⟨0, Nat.succ_pos n⟩).1 = r₀.1 := congrArg Fin.val hL1_0
          have hz2 : (L₂ ⟨0, Nat.succ_pos n⟩).1 = r₀.1 := congrArg Fin.val hL2_0
          have hr2_1 : L₁ ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩ = r₂ := by
            simpa [getR2, hL1_0] using hL₁.2
          have hr2_2 : L₂ ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩ = r₂ := by
            simpa [getR2, hL2_0] using hL₂.2
          have hx1 : (L₁ ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩).1 = r₂.1 := congrArg Fin.val hr2_1
          have hx2 : (L₂ ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩).1 = r₂.1 := congrArg Fin.val hr2_2
          by_cases ht1 : t.1 ≤ r₀.1
          · have d1 := isValidCounterPath_descent hL₁.1.1.1 0 t.1 (Nat.zero_le n) (by omega)
              (by rw [hz1]; exact ht1)
            have d2 := isValidCounterPath_descent hL₂.1.1.1 0 t.1 (Nat.zero_le n) (by omega)
              (by rw [hz2]; exact ht1)
            have heqt : (⟨0 + t.1, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by simp)
            rw [heqt] at d1 d2
            omega
          · have ht_sub : t.1 - (r₀.1 + 1) ≤ r₂.1 := by dsimp [k₂] at htk; omega
            have d1 := isValidCounterPath_descent hL₁.1.1.1 (r₀.1 + 1) (t.1 - (r₀.1 + 1))
              (by have := r₀.isLt; omega) (by omega) (by rw [hx1]; exact ht_sub)
            have d2 := isValidCounterPath_descent hL₂.1.1.1 (r₀.1 + 1) (t.1 - (r₀.1 + 1))
              (by have := r₀.isLt; omega) (by omega) (by rw [hx2]; exact ht_sub)
            have heqt : (⟨(r₀.1 + 1) + (t.1 - (r₀.1 + 1)), by omega⟩ : Fin (n + 1)) = t :=
              Fin.ext (by dsimp; omega)
            rw [heqt] at d1 d2
            omega
      have hwt : ∀ L ∈ S,
          counterPathWeight ℓ n L =
            blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹ * (ℓ : ℝ)⁻¹ *
              ∏ j : Fin d, counterStepMat ℓ ((tailMap L) j.castSucc) ((tailMap L) j.succ) := by
        intro L hLS
        simp only [S, Finset.mem_filter, E, Finset.mem_univ, true_and] at hLS
        rcases hLS with ⟨⟨⟨hLv, _⟩, hL0⟩, hLr2⟩
        have hz : (L ⟨0, Nat.succ_pos n⟩).1 = r₀.1 := congrArg Fin.val hL0
        have hLr2' : L ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩ = r₂ := by
          simpa [getR2, hL0] using hLr2
        have hx : (L ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩).1 = r₂.1 := congrArg Fin.val hLr2'
        rw [counterPathWeight_def, ite_eq_left hLv, hL0]
        let t1 : Fin n := ⟨r₀.1, by have := r₀.isLt; omega⟩
        let t2 : Fin n := ⟨r₀.1 + 1 + r₂.1, by have := r₀.isLt; have := r₂.isLt; omega⟩
        have ht10 : (L t1.castSucc).1 = 0 := by
          have d1 := isValidCounterPath_descent hLv 0 r₀.1 (Nat.zero_le n) (by omega)
            (by rw [hz])
          have hc : t1.castSucc = ⟨0 + r₀.1, by have := r₀.isLt; omega⟩ := Fin.ext (by simp [t1])
          rw [hc]; omega
        have ht20 : (L t2.castSucc).1 = 0 := by
          have d2 := isValidCounterPath_descent hLv (r₀.1 + 1) r₂.1
            (by have := r₀.isLt; omega) (by have := r₀.isLt; have := r₂.isLt; omega)
            (by rw [hx])
          have hc : t2.castSucc = ⟨(r₀.1 + 1) + r₂.1, by have := r₀.isLt; have := r₂.isLt; omega⟩ :=
            Fin.ext (by simp [t2])
          rw [hc]; omega
        have hpre_ne : ∀ i : Fin n, i.1 < k₂ → i ≠ t1 → i ≠ t2 → (L i.castSucc).1 ≠ 0 := by
          intro i hik hit1 hit2
          by_cases hi1 : i.1 < r₀.1
          · have d1 := isValidCounterPath_descent hLv 0 i.1 (Nat.zero_le n) (by omega)
              (by rw [hz]; exact hi1.le)
            have hc : i.castSucc = ⟨0 + i.1, by omega⟩ := Fin.ext (by simp)
            rw [hc]; omega
          · have hi_gt : r₀.1 + 1 ≤ i.1 := by
              have : i.1 ≠ r₀.1 := fun h ↦ hit1 (Fin.ext h)
              omega
            have hi_lt2 : i.1 - (r₀.1 + 1) < r₂.1 := by
              have : i.1 ≠ r₀.1 + 1 + r₂.1 := fun h ↦ hit2 (Fin.ext h)
              dsimp [k₂] at hik; omega
            have d2 := isValidCounterPath_descent hLv (r₀.1 + 1) (i.1 - (r₀.1 + 1))
              (by have := r₀.isLt; omega) (by omega) (by rw [hx]; exact hi_lt2.le)
            have hc : i.castSucc = ⟨(r₀.1 + 1) + (i.1 - (r₀.1 + 1)), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hc]; omega
        have hsplit : (∏ i : Fin n, if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) =
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₂),
              if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k₂),
              if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k₂) _).symm
        have hpre_prod : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₂),
            if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) = (ℓ : ℝ)⁻¹ * (ℓ : ℝ)⁻¹ := by
          have ht1_mem : t1 ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [t1, k₂]; omega⟩
          have ht2_mem : t2 ∈ (Finset.univ.filter (fun i : Fin n ↦ i.1 < k₂)).erase t1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp [t1, t2] at this; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [t2, k₂]; omega⟩⟩
          rw [← Finset.mul_prod_erase _ _ ht1_mem, ← Finset.mul_prod_erase _ _ ht2_mem,
            ite_eq_left ht10, ite_eq_left ht20]
          have hones : ∏ i ∈ ((Finset.univ.filter (fun i : Fin n ↦ i.1 < k₂)).erase t1).erase t2,
              (if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by
              have h1 := Finset.ne_of_mem_erase hi
              have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              have hk := (Finset.mem_filter.mp (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase hi))).2
              rw [ite_eq_right (hpre_ne i hk h2 h1)]
          rw [hones, mul_one]
        have hsuf_prod : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k₂),
              if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) =
            ∏ j : Fin d, counterStepMat ℓ ((tailMap L) j.castSucc) ((tailMap L) j.succ) := by
          refine Finset.prod_bij (fun i hi ↦ ⟨i.1 - k₂, by
            have := i.isLt
            have := not_lt.mp (Finset.mem_filter.mp hi).2
            dsimp [d]; omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := not_lt.mp (Finset.mem_filter.mp hi₁).2
            have h2 := not_lt.mp (Finset.mem_filter.mp hi₂).2
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro j _
            refine ⟨⟨k₂ + j.1, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by simp)⟩
          · intro i hi
            have hik := not_lt.mp (Finset.mem_filter.mp hi).2
            let j : Fin d := ⟨i.1 - k₂, by have := i.isLt; dsimp [d]; omega⟩
            have hc1 : tailMap L j.castSucc = L i.castSucc :=
              congrArg L (Fin.ext (by dsimp [j]; omega))
            have hc2 : tailMap L j.succ = L i.succ :=
              congrArg L (Fin.ext (by dsimp [j]; omega))
            change (if (L i.castSucc).1 = 0 then (ℓ : ℝ)⁻¹ else 1) =
              counterStepMat ℓ (tailMap L j.castSucc) (tailMap L j.succ)
            rw [hc1, hc2, counterStepMat_def]
            by_cases h0 : (L i.castSucc).1 = 0
            · rw [ite_eq_left h0, ite_eq_left h0]
            · rw [ite_eq_right h0, ite_eq_right h0,
                ite_eq_left ((isValidCounterPath_iff _ _ _).mp hLv i h0)]
        rw [hsplit, hpre_prod, hsuf_prod]
        ring
      have himg_prop : ∀ L ∈ S, r₂.1 + 1 ≤ ((tailMap L) (Fin.last d)).1 := by
        intro L hLS
        simp only [S, Finset.mem_filter, E, Finset.mem_univ, true_and] at hLS
        rcases hLS with ⟨⟨⟨hLv, hcnt0⟩, hL0⟩, hLr2⟩
        have hLr2' : L ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩ = r₂ := by
          simpa [getR2, hL0] using hLr2
        have hlast_eq : (tailMap L) (Fin.last d) = L (Fin.last n) :=
          congrArg L (Fin.ext (by dsimp [tailMap]; omega))
        rw [hlast_eq]
        by_contra hlt
        push Not at hlt
        let s : ℕ := r₂.1 - (L (Fin.last n)).1
        let t_hit : Fin n := ⟨r₀.1 + 1 + s, by have := r₀.isLt; have := r₂.isLt; omega⟩
        have hx : (L ⟨r₀.1 + 1, by have := r₀.isLt; omega⟩).1 = r₂.1 := congrArg Fin.val hLr2'
        have d2 := isValidCounterPath_descent hLv (r₀.1 + 1) s
          (by have := r₀.isLt; omega) (by have := r₀.isLt; have := r₂.isLt; omega)
          (by rw [hx]; dsimp [s]; omega)
        have hhit : L t_hit.castSucc = L (Fin.last n) := by
          apply Fin.ext
          have hc : t_hit.castSucc = ⟨(r₀.1 + 1) + s, by omega⟩ := Fin.ext (by simp [t_hit])
          rw [hc]; omega
        exact (counterCount_eq_zero_iff L).mp hcnt0 t_hit hhit
      let F := Finset.univ.filter fun L' : Fin (d + 1) → Fin ℓ ↦ r₂.1 + 1 ≤ (L' (Fin.last d)).1
      calc ∑ L ∈ S, counterPathWeight ℓ n L
          = ∑ L ∈ S, (blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹) * ((ℓ : ℝ)⁻¹ *
              ∏ j : Fin d, counterStepMat ℓ ((tailMap L) j.castSucc) ((tailMap L) j.succ)) := by
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            rw [hwt L hL]; ring
        _ = (blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹) *
              ∑ L ∈ S, (ℓ : ℝ)⁻¹ *
                ∏ j : Fin d, counterStepMat ℓ ((tailMap L) j.castSucc) ((tailMap L) j.succ) := by
            rw [← Finset.mul_sum]
        _ ≤ (blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹) *
              ∑ L' ∈ F, (ℓ : ℝ)⁻¹ *
                ∏ j : Fin d, counterStepMat ℓ (L' j.castSucc) (L' j.succ) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (blockCounterStationary_nonneg ℓ r₀)
              (by positivity))
            rw [← Finset.sum_image (f := fun L' ↦ (ℓ : ℝ)⁻¹ *
              ∏ j : Fin d, counterStepMat ℓ (L' j.castSucc) (L' j.succ)) hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun L' _ _ ↦
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ counterStepMat_nonneg _ _ _)
            intro L' hL'
            obtain ⟨L, hLS, rfl⟩ := Finset.mem_image.mp hL'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg_prop L hLS⟩
        _ = (blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹) *
              ∑ r_init : Fin ℓ, (ℓ : ℝ)⁻¹ *
                ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ r₂.1 + 1 ≤ r.1),
                  (counterStepMat ℓ ^ d) r_init r := by
            congr 1
            rw [Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ
              (fun L' : Fin (d + 1) → Fin ℓ ↦ L' 0)]
            refine Finset.sum_congr rfl fun r_init _ ↦ ?_
            rw [Finset.mul_sum]
            have hsum_f := sum_prod_counterStepMat_eq_pow (ℓ := ℓ) d r_init
              (fun r ↦ if r₂.1 + 1 ≤ r.1 then (1 : ℝ) else 0)
            have hleft : ∑ L' ∈ Finset.univ.filter (fun L' : Fin (d + 1) → Fin ℓ ↦ L' 0 = r_init),
                (if r₂.1 + 1 ≤ (L' (Fin.last d)).1 then
                  (ℓ : ℝ)⁻¹ * ∏ j : Fin d, counterStepMat ℓ (L' j.castSucc) (L' j.succ) else 0) =
                (ℓ : ℝ)⁻¹ * ∑ L' ∈ Finset.univ.filter
                    (fun L' : Fin (d + 1) → Fin ℓ ↦ L' 0 = r_init),
                  (∏ j : Fin d, counterStepMat ℓ (L' j.castSucc) (L' j.succ)) *
                    (if r₂.1 + 1 ≤ (L' (Fin.last d)).1 then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun L' _ ↦ ?_
              split_ifs <;> ring
            rw [hleft, hsum_f, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
        _ ≤ (blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹) *
              (((ℓ - min (r₂.1 + 1) ℓ : ℕ) : ℝ) / ℓ) := by
            exact mul_le_mul_of_nonneg_left
              (sum_unif_counterStepMat_pow_ge_le hℓ1 d (r₂.1 + 1))
              (mul_nonneg (blockCounterStationary_nonneg ℓ r₀) (by positivity))
        _ = blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹ * (((ℓ - (r₂.1 + 1) : ℕ) : ℝ) / ℓ) := by
            rw [min_eq_left r₂.isLt, mul_assoc]
    calc ∑ r₂ : Fin ℓ, ∑ L ∈ (E.filter fun L ↦ L 0 = r₀).filter (fun L ↦ getR2 L = r₂),
            counterPathWeight ℓ n L
        ≤ ∑ r₂ : Fin ℓ, blockCounterStationary ℓ r₀ * (ℓ : ℝ)⁻¹ *
            (((ℓ - (r₂.1 + 1) : ℕ) : ℝ) / ℓ) := Finset.sum_le_sum fun r₂ _ ↦ hinner r₂
      _ = blockCounterStationary ℓ r₀ *
            (((∑ r₂ : Fin ℓ, ((ℓ - (r₂.1 + 1) : ℕ) : ℝ)) : ℝ) / (ℓ * ℓ)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
          field_simp [hℓ_pos.ne']
      _ = blockCounterStationary ℓ r₀ * (((ℓ - 1 : ℕ) : ℝ) / (2 * ℓ)) := by
          congr 1
          have hsum_nat : ∑ r₂ : Fin ℓ, (ℓ - (r₂.1 + 1)) = ℓ * (ℓ - 1) / 2 := by
            have heq : ∑ r₂ : Fin ℓ, (ℓ - (r₂.1 + 1)) = ∑ i ∈ Finset.range ℓ, i := by
              refine Finset.sum_bij (fun r₂ _ ↦ ℓ - (r₂.1 + 1))
                (fun r₂ _ ↦ Finset.mem_range.mpr (by omega))
                (fun a _ b _ h ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega))
                (fun i hi ↦ ⟨⟨ℓ - 1 - i, by rw [Finset.mem_range] at hi; omega⟩,
                  Finset.mem_univ _, by rw [Finset.mem_range] at hi; dsimp; omega⟩)
                (fun _ _ ↦ rfl)
            rw [heq, Finset.sum_range_id]
          have hcast_sum : ∑ r₂ : Fin ℓ, ((ℓ - (r₂.1 + 1) : ℕ) : ℝ) =
              ((ℓ * (ℓ - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
          have htwo : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) := by
            rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring,
                Nat.mul_div_right _ (by positivity)]
            · rw [show 2 * k + 1 - 1 = 2 * k by omega,
                show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
                Nat.mul_div_right _ (by positivity)]
          have htwo_r : 2 * ((ℓ * (ℓ - 1) / 2 : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by
            exact_mod_cast htwo
          rw [hcast_sum]
          field_simp [hℓ_pos.ne']
          linarith
  calc ∑ r₀ : Fin ℓ, ∑ L ∈ E.filter (fun L ↦ L 0 = r₀), counterPathWeight ℓ n L
      ≤ ∑ r₀ : Fin ℓ, blockCounterStationary ℓ r₀ * (((ℓ - 1 : ℕ) : ℝ) / (2 * ℓ)) :=
        Finset.sum_le_sum fun r₀ _ ↦ houter r₀
    _ = (∑ r₀ : Fin ℓ, blockCounterStationary ℓ r₀) * (((ℓ - 1 : ℕ) : ℝ) / (2 * ℓ)) := by
        rw [← Finset.sum_mul]
    _ = ((ℓ - 1 : ℕ) : ℝ) / (2 * ℓ) := by
        rw [(isProbDist_blockCounterStationary hℓ1).sum_eq_one, one_mul]
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hle : ((ℓ - 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le ℓ 1
        linarith

/-- Equation `eq:MC_surprise_separation`: for `1/2 ≤ q < p ≤ 3/4`, `ℓ ≥ 2`, `n ≥ 2 * ℓ`, and
alphabet size `k = 16 * n`, the Markov-chain surprise probabilities satisfy
`9 / 20 * (p - q) ≤ S(n; q) - S(n; p)`. -/
theorem mc_surprise_separation {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 * ℓ ≤ n)
    {q p : ℝ} (hq : 1 / 2 ≤ q) (hqp : q < p) (hp : p ≤ 3 / 4) :
    (9 / 20 : ℝ) * (p - q) ≤
      surpriseProb (blockMarkovLaw (16 * n) ℓ (by omega) (by omega) q (by linarith) (by linarith))
          (fun t ω ↦ ω t) n -
        surpriseProb (blockMarkovLaw (16 * n) ℓ (by omega) (by omega) p (by linarith) (by linarith))
          (fun t ω ↦ ω t) n := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ 16 * n := by omega
  rw [mc_surprise_representation hk1 hℓ1 (by linarith) (by linarith),
    mc_surprise_representation hk1 hℓ1 (by linarith) (by linarith),
    ← Finset.sum_sub_distrib]
  let S_pos := Finset.univ.filter fun L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L} ↦
    1 ≤ counterCount L.1
  let S_zero := Finset.univ.filter fun L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L} ↦
    counterCount L.1 = 0
  have hterm_ge : ∀ L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L},
      counterPathWeight ℓ n L.1 * iidSurpriseProb (16 * n) (counterCount L.1) q -
        counterPathWeight ℓ n L.1 * iidSurpriseProb (16 * n) (counterCount L.1) p ≥
      if 1 ≤ counterCount L.1 then counterPathWeight ℓ n L.1 * ((9 / 10 : ℝ) * (p - q)) else 0 := by
    intro L
    rw [← mul_sub]
    by_cases hc : 1 ≤ counterCount L.1
    · rw [ite_eq_left hc]
      exact mul_le_mul_of_nonneg_left
        (lemma_rate_q hn1 hc (counterCount_le L.1) hq hqp hp) (counterPathWeight_nonneg L.1)
    · have hc0 : counterCount L.1 = 0 := by omega
      rw [ite_eq_right hc, hc0, iidSurpriseProb_zero hk1 q, iidSurpriseProb_zero hk1 p, sub_self,
        mul_zero]
  have hsum_pos : ∑ L ∈ S_pos, counterPathWeight ℓ n L.1 ≥ 1 / 2 := by
    have hdisj : Disjoint S_pos S_zero :=
      Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by omega
    have hunion : S_pos ∪ S_zero = Finset.univ := by
      ext L
      simp only [S_pos, S_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _; by_cases h : 1 ≤ counterCount L.1 <;> [left; right] <;> omega
    have htot := sum_counterPathWeight_eq_one (ℓ := ℓ) (m := n) hℓ1
    rw [← hunion, Finset.sum_union hdisj] at htot
    linarith [lemma_probability_bound hℓ hn]
  calc ∑ L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L},
          (counterPathWeight ℓ n L.1 * iidSurpriseProb (16 * n) (counterCount L.1) q -
            counterPathWeight ℓ n L.1 * iidSurpriseProb (16 * n) (counterCount L.1) p)
      ≥ ∑ L : {L : Fin (n + 1) → Fin ℓ // IsValidCounterPath ℓ n L},
          if 1 ≤ counterCount L.1 then
            counterPathWeight ℓ n L.1 * ((9 / 10 : ℝ) * (p - q)) else 0 :=
        Finset.sum_le_sum fun L _ ↦ hterm_ge L
    _ = (∑ L ∈ S_pos, counterPathWeight ℓ n L.1) * ((9 / 10 : ℝ) * (p - q)) := by
        rw [← Finset.sum_filter, ← Finset.sum_mul]
    _ ≥ (1 / 2 : ℝ) * ((9 / 10 : ℝ) * (p - q)) := by
        exact mul_le_mul_of_nonneg_right hsum_pos (by linarith)
    _ = (9 / 20 : ℝ) * (p - q) := by ring

end ProbabilityBoundAndSeparation

end Papers.arxiv_2609_19529
