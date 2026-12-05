module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_11139.Basic
public import Papers.arxiv_2606_11139.CanonicalVectors

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2606_11139.ClassicalTowns
import Papers.arxiv_2606_11139.LowerBounds

/-!
# Asymptotic Upper Bounds for α-Towns

This module formalizes Section 4 (`\label{sec:upper}`) of Dong, Ouyang, and Wei
(`odd_even_town.tex`), establishing the sharp asymptotic
upper bounds for `Papers.arxiv_2606_11139.townMax` when `0 < canonicalLevel α`:

1. **Replacement Lemma (`Papers.arxiv_2606_11139.replacement_lemma`)**: adding any lower-level
   vector `β` (`canonicalLevel β < canonicalLevel α`) preserves asymptotic upper bounds of order
   `n ^ (1 / canonicalLevel α)` via the Partition--Sum Lemma
   (`Papers.arxiv_2606_11139.min_townMax_le_townMax_add`) and the lower bounds at level
   `canonicalLevel β`.
2. **Case 1 special case (`Papers.arxiv_2606_11139.choose_card_le_of_special_one_zero`,
   `Papers.arxiv_2606_11139.eventually_townMax_le_of_special_one_zero`)**: the `t`-wise intersection
   oddtown reduction of Wei, Zhang, and Ge yielding `ℱ.card.choose t ≤ n` when `α_{t - 1} = 1`
   and `α_t = ... = α_{2t - 1} = 0`.
3. **General Case 1 (`Papers.arxiv_2606_11139.townMax_upper_bound_grade_one`)**: reduction of
   arbitrary grade-`1` vectors to the special case via
   `Papers.arxiv_2606_11139.span_canonicalVec_top_even`, ruling out a nonzero top coefficient
   against `Papers.arxiv_2606_11139.townMax_lower_bound`.
4. **Case 2 (`Papers.arxiv_2606_11139.townMax_upper_bound_grade_two`)**: shifting to `(0, 0, 1)`
   on the first three coordinates, analyzing the left-shift reductions on `F₀` and `F₀ᶜ` for both
   `k = 2 * t + 1` and `2 * t + 2 ≤ k`, and applying grade-`1` bounds on the smaller side.
5. **Unified upper bound (`Papers.arxiv_2606_11139.townMax_upper_bound`)** and non-vacuity
   witnesses on `Fin 3`.

## Main declarations

- `Papers.arxiv_2606_11139.replacement_lemma`
- `Papers.arxiv_2606_11139.choose_card_le_of_special_one_zero`
- `Papers.arxiv_2606_11139.eventually_townMax_le_of_special_one_zero`
- `Papers.arxiv_2606_11139.townMax_upper_bound_grade_one`
- `Papers.arxiv_2606_11139.townMax_upper_bound_grade_two`
- `Papers.arxiv_2606_11139.townMax_upper_bound`
- `Papers.arxiv_2606_11139.townMax_upper_bound_grade_one_witness`
- `Papers.arxiv_2606_11139.townMax_upper_bound_grade_two_witness`

## Source correspondence

From `odd_even_town.tex` (`lines 523–685`):

- Replacement Lemma (`\label{lem:replacement}`, `lines 539–563`):
  `Papers.arxiv_2606_11139.replacement_lemma`.
- Case 1 (`\label{thm:main_upper}`, `lines 586–624`):
  `Papers.arxiv_2606_11139.choose_card_le_of_special_one_zero`,
  `Papers.arxiv_2606_11139.eventually_townMax_le_of_special_one_zero`,
  `Papers.arxiv_2606_11139.townMax_upper_bound_grade_one`.
- Case 2 (`\label{thm:main_upper}`, `lines 626–683`):
  `Papers.arxiv_2606_11139.townMax_upper_bound_grade_two`.
- Main upper-bound theorem (`\label{thm:main_upper}`, `lines 527–535`):
  `Papers.arxiv_2606_11139.townMax_upper_bound`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2606_11139

/-! ### Private Helpers -/

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact absurd rfl hx; rfl]

private lemma zmod_two_add_eq_iff (a b c : ZMod 2) : a + b = c ↔ a = c + b := by
  rw [← eq_sub_iff_add_eq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

private lemma pow_four_le_two_pow_of_sixteen_le {u : ℕ} (hu : 16 ≤ u) : u ^ 4 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 16 * m ^ 3 ≤ m ^ 4 := by
      calc 16 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
        _ = m ^ 4 := by ring
    have h2 : m ^ 2 ≤ m ^ 3 := by
      calc m ^ 2 = 1 * m ^ 2 := (one_mul _).symm
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = m ^ 3 := by ring
    have hstep : 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ m ^ 4 := by nlinarith
    calc (m + 1) ^ 4 = m ^ 4 + (4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) := by ring
      _ ≤ 2 * m ^ 4 := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma tendsto_natFloor_rpow_atTop {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ γ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (b : ℝ)))
  exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩

private lemma exists_subset_image_eq {α β : Type*} [DecidableEq β] (f : α → β)
    {s : Finset α} {t : Finset β} (ht : t ⊆ s.image f) : ∃ u ⊆ s, u.image f = t := by
  classical
  refine ⟨s.filter (fun a ↦ f a ∈ t), Finset.filter_subset _ _, ?_⟩
  ext b; simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨a, ⟨_, hfa⟩, heq⟩ ↦ heq ▸ hfa, fun hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hb); exact ⟨a, ⟨ha, hb⟩, rfl⟩

private lemma sum_fin_prefix_eq {M : Type*} [AddCommMonoid M] {d k : ℕ} (hdk : d ≤ k)
    (f : Fin k → M) (hf : ∀ p : Fin k, d ≤ p.1 → f p = 0) :
    ∑ p : Fin k, f p = ∑ p : Fin d, f ⟨p.1, lt_of_lt_of_le p.2 hdk⟩ := by
  have hbij : (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 < d), f p) =
      ∑ p : Fin d, f ⟨p.1, lt_of_lt_of_le p.2 hdk⟩ :=
    Finset.sum_bij (fun p hp ↦ ⟨p.1, (Finset.mem_filter.mp hp).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun q _ ↦ ⟨⟨q.1, lt_of_lt_of_le q.2 hdk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [← hbij]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦
    hf p (not_lt.mp fun hlt ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))).symm

/-! ### 1. Replacement Lemma (`\label{lem:replacement}`) -/

section ReplacementLemma

private lemma eventually_add_floor_rpow_le {t : ℕ} (ht : 1 ≤ t) {c ε : ℝ} (hce : 0 ≤ c + ε / 2)
    (hε : 0 < ε) :
    let γ : ℝ := (2 * (t : ℝ) - 1) / (2 * (t : ℝ))
    ∀ᶠ n : ℕ in Filter.atTop,
      (c + ε / 2) * ((n + Nat.floor ((n : ℝ) ^ γ) : ℕ) : ℝ) ^ (1 / (t : ℝ)) ≤
        (c + ε) * (n : ℝ) ^ (1 / (t : ℝ)) := by
  intro γ
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let δ : ℝ := (ε / 2) / (c + ε / 2 + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hev_neg := ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (2 * (t : ℝ)))).comp
    tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hδ)
  filter_upwards [hev_neg, Filter.eventually_ge_atTop 1] with n hnegn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let m : ℕ := Nat.floor ((n : ℝ) ^ γ)
  have hdiv_le : (m : ℝ) / (n : ℝ) ≤ δ := calc
    (m : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ γ / (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hn_pos.le γ)) hn_pos.le
    _ = (n : ℝ) ^ γ * (n : ℝ) ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
    _ = (n : ℝ) ^ (-(1 / (2 * (t : ℝ)))) := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp [γ]; field_simp; ring
    _ ≤ δ := hnegn
  have hrpow_le : (1 + (m : ℝ) / (n : ℝ)) ^ (1 / (t : ℝ)) ≤ 1 + (m : ℝ) / (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
      (div_le_one_of_le₀ (Nat.one_le_cast.mpr ht) htpos.le)).trans_eq (Real.rpow_one _)
  have hfactor : (c + ε / 2) * (1 + (m : ℝ) / (n : ℝ)) ^ (1 / (t : ℝ)) ≤ c + ε := by
    have hmul : (c + ε / 2) * ((m : ℝ) / (n : ℝ)) ≤ ε / 2 :=
      ((mul_le_mul_of_nonneg_left hdiv_le hce).trans
        (mul_le_mul_of_nonneg_right (by linarith : c + ε / 2 ≤ c + ε / 2 + 1) hδ.le)).trans_eq
        (by dsimp [δ]; rw [mul_div_cancel₀ _ (by linarith)])
    exact (mul_le_mul_of_nonneg_left hrpow_le hce).trans (by linarith)
  calc (c + ε / 2) * ((n + m : ℕ) : ℝ) ^ (1 / (t : ℝ))
      = ((c + ε / 2) * (1 + (m : ℝ) / (n : ℝ)) ^ (1 / (t : ℝ))) * (n : ℝ) ^ (1 / (t : ℝ)) := by
        rw [show ((n + m : ℕ) : ℝ) = (n : ℝ) * (1 + (m : ℝ) / (n : ℝ)) by push_cast; field_simp,
          Real.mul_rpow hn_pos.le (by positivity)]; ring
    _ ≤ (c + ε) * (n : ℝ) ^ (1 / (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hn_pos.le _)

private lemma eventually_townMax_beta_gt_level_zero {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {β : Fin k → ZMod 2} (hβ : canonicalLevel β = 0) (C : ℝ) :
    let γ : ℝ := (2 * (t : ℝ) - 1) / (2 * (t : ℝ))
    ∀ᶠ n : ℕ in Filter.atTop,
      C * (n : ℝ) ^ (1 / (t : ℝ)) < (townMax β (Nat.floor ((n : ℝ) ^ γ)) : ℝ) := by
  intro γ
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hγ_ge : (1 / 2 : ℝ) ≤ γ := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    dsimp [γ]; rw [le_div_iff₀ (by positivity)]; linarith
  filter_upwards [Filter.eventually_ge_atTop (max 2500 (Nat.ceil (81 * max C 1) + 1))] with n hn
  have hn2500 : 2500 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hC_lt : 81 * C < (n : ℝ) := by
    have h1 : 81 * max C 1 + 1 ≤ (n : ℝ) :=
      (by push_cast; linarith [Nat.le_ceil (81 * max C 1)] :
        81 * max C 1 + 1 ≤ ((Nat.ceil (81 * max C 1) + 1 : ℕ) : ℝ)).trans
        (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    linarith [le_max_left C 1]
  let m : ℕ := Nat.floor ((n : ℝ) ^ γ)
  have hsqrt_le_rpow : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ γ :=
    (Real.sqrt_eq_rpow _).symm ▸ Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) hγ_ge
  have hsqrt50 : (50 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 50 ^ 2 ≤ n))
  have hm_gt : Real.sqrt (n : ℝ) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ γ); change (n : ℝ) ^ γ < (m : ℝ) + 1 at this; linarith
  have hm49 : 49 ≤ m := by exact_mod_cast (by linarith : (49 : ℝ) ≤ (m : ℝ))
  let u : ℕ := (m - 1) / 2
  have hu_real : Real.sqrt (n : ℝ) / 3 ≤ (u : ℝ) := by
    have hmu : (m : ℝ) ≤ 2 * (u : ℝ) + 2 := by
      exact_mod_cast (show m ≤ 2 * u + 2 by dsimp [u]; omega)
    linarith
  have hpow2_le_townMax : 2 ^ u ≤ townMax β m := by
    rcases (canonicalLevel_eq_zero_iff β).mp hβ with rfl | rfl
    · rw [townMax_zero_eq_two_pow_half hk m]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [u]; omega)
    · rw [show (fun _ : Fin k ↦ (1 : ZMod 2)) = truncVec k (canonicalVec 0) by ext i; simp]
      exact le_townMax_canonicalVec_zero (by omega)
  have hpow4_le : (n : ℝ) ^ 2 / 81 ≤ (2 ^ u : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hu_real 4
    have h2 : (u : ℝ) ^ 4 ≤ (2 ^ u : ℝ) := by
      exact_mod_cast pow_four_le_two_pow_of_sixteen_le (by dsimp [u]; omega)
    rw [div_pow, show (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg n)] at h1; norm_num at h1; linarith
  have hrpow_le_n : (n : ℝ) ^ (1 / (t : ℝ)) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
      (div_le_one_of_le₀ (Nat.one_le_cast.mpr ht) htpos.le)).trans_eq (Real.rpow_one _)
  have hC_lt_pow : C * (n : ℝ) ^ (1 / (t : ℝ)) < (n : ℝ) ^ 2 / 81 :=
    (mul_lt_mul_of_pos_right (by linarith : C < (n : ℝ) / 81)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).trans_le
      ((mul_le_mul_of_nonneg_left hrpow_le_n (by positivity)).trans_eq (by ring))
  have htown : (2 ^ u : ℝ) ≤ (townMax β m : ℝ) := by exact_mod_cast hpow2_le_townMax
  linarith

private lemma eventually_townMax_beta_gt_pos {k t : ℕ} {β : Fin k → ZMod 2}
    (hs : 0 < canonicalLevel β) (hst : canonicalLevel β < t) (C : ℝ) :
    let γ : ℝ := (2 * (t : ℝ) - 1) / (2 * (t : ℝ))
    ∀ᶠ n : ℕ in Filter.atTop,
      C * (n : ℝ) ^ (1 / (t : ℝ)) < (townMax β (Nat.floor ((n : ℝ) ^ γ)) : ℝ) := by
  intro γ; let s : ℕ := canonicalLevel β
  have ht : 2 ≤ t := by omega
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
    dsimp [γ]; exact div_pos (by linarith) (by positivity)
  have hlb := (tendsto_natFloor_rpow_atTop hγ_pos).eventually
    (townMax_lower_bound hs (ε := 1 / 2) (by norm_num))
  let Cβ : ℝ := (if canonicalGrade β = 1 then (s ! : ℝ) else (s ! : ℝ) / 2) ^ (1 / (s : ℝ))
  have hCβ_pos : 0 < Cβ := by
    have hsf : (0 : ℝ) < (s ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    dsimp [Cβ]; split_ifs <;> positivity
  let K : ℝ := (1 / 2 : ℝ) * Cβ * (1 / 2 : ℝ) ^ (1 / (s : ℝ))
  have hK_pos : 0 < K := by positivity
  have hexp_pos : 0 < γ / (s : ℝ) - 1 / (t : ℝ) := by
    have hle : 2 * (s : ℝ) + 2 ≤ 2 * (t : ℝ) := by exact_mod_cast (by omega : 2 * s + 2 ≤ 2 * t)
    rw [show γ / (s : ℝ) - 1 / (t : ℝ) = (2 * (t : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (t : ℝ) * (s : ℝ))
      by dsimp [γ]; field_simp]
    exact div_pos (by linarith) (by positivity)
  have hpow_gt := ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_gt_atTop (C / K))
  have hrpow_ge2 := ((tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlb, hpow_gt, hrpow_ge2, Filter.eventually_ge_atTop 1] with
      n hlb_n hpow_n hr_n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let m : ℕ := Nat.floor ((n : ℝ) ^ γ)
  have hm_ge : (1 / 2 : ℝ) * (n : ℝ) ^ γ ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ γ)
    change (n : ℝ) ^ γ < (m : ℝ) + 1 at hlt; dsimp at hr_n; linarith
  have hm_rpow :
      (1 / 2 : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (γ / (s : ℝ)) ≤ (m : ℝ) ^ (1 / (s : ℝ)) := by
    rw [show γ / (s : ℝ) = γ * (1 / (s : ℝ)) by ring, Real.rpow_mul hn_pos.le,
      ← Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le γ)]
    exact Real.rpow_le_rpow (by positivity) hm_ge (by positivity)
  have hC_lt_K : C * (n : ℝ) ^ (1 / (t : ℝ)) < K * (n : ℝ) ^ (γ / (s : ℝ)) := by
    have h1 : C < K * (n : ℝ) ^ (γ / (s : ℝ) - 1 / (t : ℝ)) := by
      dsimp only [Function.comp_apply] at hpow_n
      rwa [div_lt_iff₀ hK_pos, mul_comm] at hpow_n
    exact (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos _)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel])
  have hK_le_lb :
      K * (n : ℝ) ^ (γ / (s : ℝ)) ≤ (1 - 1 / 2) * Cβ * (m : ℝ) ^ (1 / (s : ℝ)) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; dsimp [K]
    rw [mul_assoc ((1 / 2 : ℝ) * Cβ)]; exact mul_le_mul_of_nonneg_left hm_rpow (by positivity)
  exact hC_lt_K.trans_le (hK_le_lb.trans hlb_n)

/-- Replacement Lemma (`\label{lem:replacement}`): if `canonicalLevel β < canonicalLevel α` and
`townMax (α + β) n ≤ (c + o(1)) * n ^ (1 / canonicalLevel α)`, then the same asymptotic upper
bound holds for `townMax α n`. -/
theorem replacement_lemma {k : ℕ} {α β : Fin k → ZMod 2}
    (hlev : canonicalLevel β < canonicalLevel α) {c : ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (townMax (α + β) n : ℝ) ≤ (c + ε) * (n : ℝ) ^ (1 / (canonicalLevel α : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α n : ℝ) ≤ (c + ε) * (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) := by
  intro ε hε; let t : ℕ := canonicalLevel α
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlev)
  have hk : 2 ≤ k := by have := two_mul_canonicalLevel_le α; omega
  have hce : 0 ≤ c + ε / 2 := by
    obtain ⟨N, hN, hN1⟩ := ((hsum (ε / 2) (by linarith)).and (Filter.eventually_ge_atTop 1)).exists
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hN)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _)
  let m : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ ((2 * (t : ℝ) - 1) / (2 * (t : ℝ))))
  have hsum_ev := (Filter.tendsto_atTop_atTop.mpr (fun b ↦
    ⟨b, fun n hn ↦ hn.trans (Nat.le_add_right n (m n))⟩)).eventually (hsum (ε / 2) (by linarith))
  have hbeta_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (c + ε) * (n : ℝ) ^ (1 / (t : ℝ)) < (townMax β (m n) : ℝ) := by
    rcases Nat.eq_zero_or_pos (canonicalLevel β) with hβ0 | hβpos
    · exact eventually_townMax_beta_gt_level_zero hk ht hβ0 (c + ε)
    · exact eventually_townMax_beta_gt_pos hβpos hlev (c + ε)
  filter_upwards [hsum_ev, eventually_add_floor_rpow_le ht hce hε, hbeta_ev] with
      n hsum_n hscale_n hbeta_n
  have hps : (min (townMax α n) (townMax β (m n)) : ℝ) ≤ (townMax (α + β) (n + m n) : ℝ) := by
    exact_mod_cast min_townMax_le_townMax_add α β n (m n)
  by_contra hgt; rw [not_le] at hgt
  exact not_le_of_gt (lt_min hgt hbeta_n) (hps.trans (hsum_n.trans hscale_n))

end ReplacementLemma

/-! ### 2. Case 1 Special Case (`α_{t - 1} = 1`, `α_t = ... = α_{2t - 1} = 0`) -/

section Case1Special

private lemma inf'_union_finset {U : Type*} [DecidableEq U] {s₁ s₂ : Finset (Finset U)}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) :
    (s₁ ∪ s₂).inf' (hs₁.mono Finset.subset_union_left) id = s₁.inf' hs₁ id ∩ s₂.inf' hs₂ id := by
  ext x; simp only [Finset.mem_inf', Finset.mem_union, Finset.mem_inter, id_eq]
  exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun B hB ↦ h B (Or.inr hB)⟩,
    fun ⟨h1, h2⟩ A hA ↦ hA.elim (h1 A) (h2 A)⟩

private lemma nat_pow_sub_le_descFactorial {m t r : ℕ} (ht : 1 ≤ t) (hr : r ≤ t) (htm : t ≤ m) :
    (m - (t - 1)) ^ r ≤ m.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.descFactorial_succ, mul_comm (m - r)]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

/-- Case 1 special case (`\label{thm:main_upper}`): if `1 ≤ t`, `2 * t ≤ k`, `α (t - 1) = 1`,
and `α j = 0` for `t ≤ j < 2 * t`, then every `α`-town `ℱ` on `Fin n` satisfies
`ℱ.card.choose t ≤ n`. -/
theorem choose_card_le_of_special_one_zero {k t : ℕ} (ht : 1 ≤ t) (htk : 2 * t ≤ k)
    {α : Fin k → ZMod 2} (h1 : α ⟨t - 1, by omega⟩ = 1)
    (h0 : ∀ j : Fin k, t ≤ j.1 → j.1 < 2 * t → α j = 0)
    {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : IsAlphaTown α ℱ) :
    ℱ.card.choose t ≤ n := by
  classical
  let interSet : Finset (Finset (Fin n)) → Finset (Fin n) :=
    fun T ↦ if hT : T.Nonempty then T.inf' hT id else ∅
  let powT : Finset (Finset (Finset (Fin n))) := ℱ.powersetCard t
  have hTne : ∀ T ∈ powT, T.Nonempty := fun T hT ↦
    Finset.card_pos.mp ((Finset.mem_powersetCard.mp hT).2 ▸ ht)
  have hinter_eq : ∀ {T : Finset (Finset (Fin n))} (hT : T.Nonempty),
      interSet T = T.inf' hT id := fun hT ↦ dite_eq_left hT
  have hinjOn : Set.InjOn interSet (powT : Set (Finset (Finset (Fin n)))) := by
    intro T₁ hT₁ T₂ hT₂ hEq; by_contra hne
    have hT₁p := Finset.mem_powersetCard.mp hT₁
    have hT₂p := Finset.mem_powersetCard.mp hT₂
    obtain ⟨F, hFT₂, hFT₁⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let S : Finset (Finset (Fin n)) := insert F T₁
    have hSne : S.Nonempty := Finset.insert_nonempty F T₁
    have hinfEq : S.inf' hSne id = T₂.inf' (hTne T₂ hT₂) id := by
      rw [Finset.inf'_insert (hTne T₁ hT₁), id_eq, ← hinter_eq (hTne T₁ hT₁), hEq,
        hinter_eq (hTne T₂ hT₂)]
      exact Finset.inter_eq_right.mpr (Finset.inf'_le id hFT₂)
    have hparS := hℱ ⟨t, by omega⟩ S hSne (Finset.insert_subset_iff.mpr ⟨hT₂p.1 hFT₂, hT₁p.1⟩)
      (by rw [Finset.card_insert_of_notMem hFT₁, hT₁p.2])
    have hparT₂ := hℱ ⟨t - 1, by omega⟩ T₂ (hTne T₂ hT₂) hT₂p.1 (by simp only; omega)
    rw [hinfEq, hparT₂, h1, h0 ⟨t, by omega⟩ (by simp only; omega) (by simp only; omega)] at hparS
    exact one_ne_zero hparS
  let 𝒢 : Finset (Finset (Fin n)) := powT.image interSet
  have hodd : ∀ G ∈ 𝒢, (G.card : ZMod 2) = 1 := by
    intro G hG; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hG; rw [hinter_eq (hTne T hT)]
    have hpar := hℱ ⟨t - 1, by omega⟩ T (hTne T hT) (Finset.mem_powersetCard.mp hT).1
      (by simp only; rw [(Finset.mem_powersetCard.mp hT).2]; omega)
    rwa [h1] at hpar
  have heven : (𝒢 : Set (Finset (Fin n))).Pairwise fun G₁ G₂ ↦ ((G₁ ∩ G₂).card : ZMod 2) = 0 := by
    intro G₁ hG₁ G₂ hG₂ hGne
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hG₁
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hG₂
    have hTne_set : T₁ ≠ T₂ := fun h ↦ hGne (congrArg interSet h)
    have hT₁p := Finset.mem_powersetCard.mp hT₁
    have hT₂p := Finset.mem_powersetCard.mp hT₂
    let S : Finset (Finset (Fin n)) := T₁ ∪ T₂
    have hSne : S.Nonempty := (hTne T₁ hT₁).mono Finset.subset_union_left
    have hS_lt : t < S.card := by
      by_contra hle; have hle' : S.card ≤ t := not_lt.mp hle
      exact hTne_set ((Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (by rw [hT₁p.2]; exact hle')).trans
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right
          (by rw [hT₂p.2]; exact hle')).symm)
    have hS_le : S.card ≤ 2 * t := (Finset.card_union_le T₁ T₂).trans (by omega)
    rw [hinter_eq (hTne T₁ hT₁), hinter_eq (hTne T₂ hT₂),
      ← inf'_union_finset (hTne T₁ hT₁) (hTne T₂ hT₂)]
    have hpar := hℱ ⟨S.card - 1, by omega⟩ S hSne (Finset.union_subset hT₁p.1 hT₂p.1)
      (by simp only; omega)
    rwa [h0 ⟨S.card - 1, by omega⟩ (by simp only; omega) (by simp only; omega)] at hpar
  have hcard_le := card_le_of_isOddtown hodd heven
  rw [Finset.card_image_of_injOn hinjOn, Finset.card_powersetCard] at hcard_le
  simpa using hcard_le

/-- Asymptotic form of the Case 1 special case: if `1 ≤ t`, `2 * t ≤ k`, `α (t - 1) = 1`,
and `α j = 0` for `t ≤ j < 2 * t`, then for every `ε > 0`, eventually
`townMax α n ≤ (1 + ε) * (t ! : ℝ) ^ (1 / t) * n ^ (1 / t)`. -/
theorem eventually_townMax_le_of_special_one_zero {k t : ℕ} (ht : 1 ≤ t) (htk : 2 * t ≤ k)
    {α : Fin k → ZMod 2} (h1 : α ⟨t - 1, by omega⟩ = 1)
    (h0 : ∀ j : Fin k, t ≤ j.1 → j.1 < 2 * t → α j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α n : ℝ) ≤ (1 + ε) * ((t ! : ℝ) ^ (1 / (t : ℝ))) * (n : ℝ) ^ (1 / (t : ℝ)) := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hfact_pos : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have htend := (tendsto_rpow_atTop (by positivity : 0 < 1 / (t : ℝ))).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually
    (Filter.eventually_ge_atTop (((t - 1 : ℕ) : ℝ) / (ε * (t ! : ℝ) ^ (1 / (t : ℝ)))))] with n hn
  obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_isAlphaTown_card_eq_townMax α n
  have hchoose : (townMax α n).choose t ≤ n :=
    hℱcard ▸ choose_card_le_of_special_one_zero ht htk h1 h0 hℱ
  let X : ℝ := (t ! : ℝ) ^ (1 / (t : ℝ)) * (n : ℝ) ^ (1 / (t : ℝ))
  have hm_le_X : (townMax α n : ℝ) ≤ X + ((t - 1 : ℕ) : ℝ) := by
    by_cases hmt : townMax α n < t
    · have hle : (townMax α n : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ t - 1)
      linarith [show 0 ≤ X by positivity]
    · have htm : t ≤ townMax α n := not_lt.mp hmt
      have hreal : ((townMax α n - (t - 1) : ℕ) : ℝ) ^ (t : ℕ) ≤ (t ! : ℝ) * (n : ℝ) := by
        exact_mod_cast (nat_pow_sub_le_descFactorial ht le_rfl htm).trans
          ((Nat.descFactorial_eq_factorial_mul_choose _ _).symm ▸ Nat.mul_le_mul_left _ hchoose)
      have hrpow : ((townMax α n - (t - 1) : ℕ) : ℝ) ≤
          ((t ! : ℝ) * (n : ℝ)) ^ (1 / (t : ℝ)) := by
        rw [show ((townMax α n - (t - 1) : ℕ) : ℝ) =
            (((townMax α n - (t - 1) : ℕ) : ℝ) ^ (t : ℕ)) ^ (1 / (t : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            mul_one_div_cancel htpos.ne', Real.rpow_one]]
        exact Real.rpow_le_rpow (by positivity) hreal (by positivity)
      rw [Nat.cast_sub (by omega), Real.mul_rpow hfact_pos.le (Nat.cast_nonneg n)] at hrpow
      linarith
  have hrem : ((t - 1 : ℕ) : ℝ) ≤ ε * X := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε * (t ! : ℝ) ^ (1 / (t : ℝ)))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; simpa [X, mul_assoc] using hmul
  calc (townMax α n : ℝ) ≤ X + ε * X := by linarith
    _ = (1 + ε) * ((t ! : ℝ) ^ (1 / (t : ℝ))) * (n : ℝ) ^ (1 / (t : ℝ)) := by dsimp [X]; ring

end Case1Special

/-! ### 3. General Case 1 (`canonicalGrade α = 1`) -/

section Case1General

private lemma canonicalCoeff_truncVec_eq_zero_of_ne {k : ℕ} (p q : Fin k) (hpq : p ≠ q) :
    canonicalCoeff (truncVec k (canonicalVec p.1)) q = 0 := by
  rw [canonicalCoeff_canonicalVec, ite_eq_right hpq]

private lemma sum_prefix_canonicalLevel_lt {k d : ℕ} (hd : d ≤ k)
    (c : Fin d → ZMod 2) {t : ℕ} (hdt : d ≤ 2 * t - 1) (ht : 1 ≤ t) :
    canonicalLevel (∑ p : Fin d, c p • truncVec k (canonicalVec p.1)) < t := by
  refine Nat.lt_of_le_of_lt ((canonicalLevel_le_iff_two_mul_add_one_le _ (t - 1)).mpr fun q hq ↦ ?_)
    (by omega)
  rw [canonicalCoeff_sum]; refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hpq : (⟨p.1, lt_of_lt_of_le p.2 hd⟩ : Fin k) ≠ q := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  rw [canonicalCoeff_smul, show canonicalVec p.1 = canonicalVec (⟨p.1, lt_of_lt_of_le p.2 hd⟩ :
      Fin k).1 from rfl, canonicalCoeff_truncVec_eq_zero_of_ne _ q hpq, mul_zero]

private lemma exists_unique_top_grade_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 1) :
    ∃ p₀ : Fin k, canonicalCoeff α p₀ = 1 ∧ (p₀.1 + 1) / 2 = canonicalLevel α ∧
      ∀ p : Fin k, canonicalCoeff α p ≠ 0 → p ≠ p₀ → p.1 < 2 * canonicalLevel α - 1 := by
  let S : Finset (Fin k) := Finset.univ.filter fun p ↦ canonicalCoeff α p ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : canonicalLevel α = 0 := by
      rw [canonicalLevel_def]; change S.sup (fun p ↦ (p.1 + 1) / 2) = 0
      rw [hempty, Finset.sup_empty]; rfl
    omega
  obtain ⟨p₀, hp₀S, hp₀max⟩ := S.exists_mem_eq_sup' hS (fun p ↦ (p.1 + 1) / 2)
  have hp₀_eq : (p₀.1 + 1) / 2 = canonicalLevel α := by
    rw [canonicalLevel_def]; change _ = S.sup (fun p ↦ (p.1 + 1) / 2)
    rw [← Finset.sup'_eq_sup hS]; exact hp₀max.symm
  have hp₀_one : canonicalCoeff α p₀ = 1 :=
    zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hp₀S).2
  refine ⟨p₀, hp₀_one, hp₀_eq, fun p hp hne ↦ ?_⟩
  have hp_le : p.1 ≤ 2 * canonicalLevel α := by
    by_contra hgt
    exact hp ((canonicalLevel_le_iff_two_mul_add_one_le α (canonicalLevel α)).mp
      le_rfl p (by omega))
  by_contra hge; have hp_one : canonicalCoeff α p = 1 := zmod_two_eq_one_of_ne_zero hp
  have hg2 : canonicalGrade α = 2 := by
    rw [canonicalGrade_eq_two_iff]
    rcases show p.1 = 2 * canonicalLevel α - 1 ∨ p.1 = 2 * canonicalLevel α by omega with
        h1 | h1 <;>
      rcases show p₀.1 = 2 * canonicalLevel α - 1 ∨ p₀.1 = 2 * canonicalLevel α by omega with
        h2 | h2
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
    · exact ⟨ht, h2 ▸ p₀.2, by convert hp_one using 2; exact Fin.ext h1.symm,
        by convert hp₀_one using 2; exact Fin.ext h2.symm⟩
    · exact ⟨ht, h1 ▸ p.2, by convert hp₀_one using 2; exact Fin.ext h2.symm,
        by convert hp_one using 2; exact Fin.ext h1.symm⟩
    · exact absurd (Fin.ext (h1.trans h2.symm)) hne
  omega

private lemma trunc_alpha_eq_prefix_add_top_grade_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 1) :
    let t := canonicalLevel α
    let htk : 2 * t ≤ k := two_mul_canonicalLevel_le α
    ∃ p₀ : Fin k, (p₀.1 = 2 * t - 1 ∨ p₀.1 = 2 * t) ∧
      (fun j : Fin (2 * t) ↦ α (Fin.castLE htk j)) =
        (∑ p : Fin (2 * t - 1), canonicalCoeff α ⟨p.1, by omega⟩ •
          truncVec (2 * t) (canonicalVec p.1)) + truncVec (2 * t) (canonicalVec p₀.1) := by
  intro t htk; obtain ⟨p₀, hp₀_one, hp₀_lev, hp_lt⟩ := exists_unique_top_grade_one ht hg
  refine ⟨p₀, by dsimp [t] at *; omega, ?_⟩
  let g : Fin k → Fin (2 * t) → ZMod 2 := fun p j ↦
    if p = p₀ then 0 else (canonicalCoeff α p • truncVec k (canonicalVec p.1)) (Fin.castLE htk j)
  have hsum_g : ∑ p : Fin k, g p =
      ∑ p : Fin (2 * t - 1), canonicalCoeff α ⟨p.1, by omega⟩ •
        truncVec (2 * t) (canonicalVec p.1) := by
    rw [sum_fin_prefix_eq (by omega : 2 * t - 1 ≤ k) g fun p hp ↦ ?_]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpne : (⟨p.1, by omega⟩ : Fin k) ≠ p₀ := fun h ↦ by
        have := congrArg (Fin.val : Fin k → ℕ) h; dsimp at this; omega
      ext j; simp [g, hpne, truncVec_apply]
    · by_cases hpp : p = p₀
      · ext j; simp [g, hpp]
      · by_cases hc : canonicalCoeff α p = 0
        · ext j; simp [g, hpp, hc]
        · exact absurd (hp_lt p hc hpp) (not_lt.mpr hp)
  ext j; have hα := congrFun (sum_canonicalCoeff_smul_canonicalVec α) (Fin.castLE htk j)
  rw [Finset.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)] at hα
  have hsum_erase : (∑ p ∈ Finset.univ.erase p₀,
        (canonicalCoeff α p • truncVec k (canonicalVec p.1)) (Fin.castLE htk j)) =
      (∑ p : Fin k, g p) j := by
    rw [Finset.sum_apply, ← Finset.add_sum_erase Finset.univ (fun p ↦ g p j) (Finset.mem_univ p₀),
      show g p₀ j = 0 by simp [g], zero_add]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [g, (Finset.mem_erase.mp hp).1]
  rw [Pi.add_apply, ← hsum_g, ← hsum_erase, ← hα, hp₀_one, one_smul, truncVec_apply,
    truncVec_apply, Fin.val_castLE, add_comm]

private lemma special_one_zero_not_lower_level {t : ℕ} (ht : 1 ≤ t) {v₀ : Fin (2 * t) → ZMod 2}
    (hv1 : v₀ ⟨t - 1, by omega⟩ = 1)
    (hv0 : ∀ j : Fin (2 * t), t ≤ j.1 → j.1 < 2 * t → v₀ j = 0)
    (hlev : canonicalLevel v₀ ≤ t - 1) : False := by
  rcases Nat.eq_zero_or_pos (canonicalLevel v₀) with hs0 | hspos
  · rcases (canonicalLevel_eq_zero_iff v₀).mp hs0 with rfl | rfl
    · simp at hv1
    · have hzero := hv0 ⟨t, by omega⟩ le_rfl (by omega); simp at hzero
  · let s : ℕ := canonicalLevel v₀
    have hlt : s < t := Nat.lt_of_le_of_lt hlev (by omega)
    have hlb := townMax_lower_bound hspos (ε := 1 / 2) (by norm_num)
    have hub := eventually_townMax_le_of_special_one_zero ht le_rfl hv1 hv0 (ε := 1) one_pos
    let C₁ : ℝ := (1 / 2 : ℝ) *
      (if canonicalGrade v₀ = 1 then (s ! : ℝ) else (s ! : ℝ) / 2) ^ (1 / (s : ℝ))
    let C₂ : ℝ := (1 + 1 : ℝ) * (t ! : ℝ) ^ (1 / (t : ℝ))
    have hC₁ : 0 < C₁ := by
      have hsf : (0 : ℝ) < (s ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
      dsimp [C₁]; split_ifs <;> positivity
    have hexp : 0 < 1 / (s : ℝ) - 1 / (t : ℝ) := by
      rw [sub_pos, one_div_lt_one_div (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hspos)]
      exact_mod_cast hlt
    have hpow := ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (C₂ / C₁))
    obtain ⟨n, hlb_n, hub_n, hpow_n, hn1⟩ :=
      (hlb.and (hub.and (hpow.and (Filter.eventually_ge_atTop 1)))).exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hC₂_lt : C₂ < C₁ * (n : ℝ) ^ (1 / (s : ℝ) - 1 / (t : ℝ)) := by
      dsimp only [Function.comp_apply] at hpow_n
      rwa [div_lt_iff₀ hC₁, mul_comm] at hpow_n
    have hcontra : C₂ * (n : ℝ) ^ (1 / (t : ℝ)) < C₁ * (n : ℝ) ^ (1 / (s : ℝ)) :=
      (mul_lt_mul_of_pos_right hC₂_lt (Real.rpow_pos_of_pos hn_pos _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel])
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hlb_n
    have hlb_n' : C₁ * (n : ℝ) ^ (1 / (s : ℝ)) ≤ (townMax v₀ n : ℝ) := by simpa [C₁, s] using hlb_n
    have hub_n' : (townMax v₀ n : ℝ) ≤ C₂ * (n : ℝ) ^ (1 / (t : ℝ)) := by simpa [C₂] using hub_n
    linarith

/-- General Case 1 (`\label{thm:main_upper}`): if `0 < canonicalLevel α` and
`canonicalGrade α = 1`, then for every `ε > 0`, eventually
`townMax α n ≤ (1 + ε) * (canonicalLevel α)! ^ (1 / canonicalLevel α) *
n ^ (1 / canonicalLevel α)`. -/
theorem townMax_upper_bound_grade_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α n : ℝ) ≤
        (1 + ε) * ((canonicalLevel α)! : ℝ) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) := by
  let t : ℕ := canonicalLevel α; have ht1 : 1 ≤ t := ht
  have htk : 2 * t ≤ k := two_mul_canonicalLevel_le α
  obtain ⟨p₀, hp₀x, hα_trunc⟩ := trunc_alpha_eq_prefix_add_top_grade_one ht hg
  let x : ℕ := p₀.1; let v₀ : Fin (2 * t) → ZMod 2 := fun j ↦ if j.1 < t then 1 else 0
  have hv1 : v₀ ⟨t - 1, by omega⟩ = 1 := by simp [v₀, show t - 1 < t by omega]
  have hv0 : ∀ j : Fin (2 * t), t ≤ j.1 → j.1 < 2 * t → v₀ j = 0 := fun j hj _ ↦ by
    simp [v₀, not_lt.mpr hj]
  let B : Module.Basis (Fin (2 * t)) (ZMod 2) (Fin (2 * t) → ZMod 2) :=
    Module.Basis.mk (linearIndependent_canonicalVec_top_even t ht1 hp₀x)
      (span_canonicalVec_top_even t ht1 hp₀x).ge
  let lam : Fin (2 * t) → ZMod 2 := B.repr ((fun j : Fin (2 * t) ↦ α (Fin.castLE htk j)) + v₀)
  have hlam_sum : ∑ p : Fin (2 * t), lam p •
      (if p.1 + 1 = 2 * t then truncVec (2 * t) (canonicalVec x)
        else truncVec (2 * t) (canonicalVec p.1)) =
      (fun j : Fin (2 * t) ↦ α (Fin.castLE htk j)) + v₀ := by
    simpa [B, lam] using B.sum_repr ((fun j : Fin (2 * t) ↦ α (Fin.castLE htk j)) + v₀)
  let last : Fin (2 * t) := ⟨2 * t - 1, by omega⟩
  have hlam_split : ∑ p : Fin (2 * t), lam p •
      (if p.1 + 1 = 2 * t then truncVec (2 * t) (canonicalVec x)
        else truncVec (2 * t) (canonicalVec p.1)) =
      (∑ p : Fin (2 * t - 1), lam ⟨p.1, by omega⟩ • truncVec (2 * t) (canonicalVec p.1)) +
        lam last • truncVec (2 * t) (canonicalVec x) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
      ite_eq_left (by dsimp [last]; omega), add_comm]
    refine congrArg₂ (· + ·)
      (Finset.sum_bij (fun p _ ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.sub_le _ 1)⟩)
        (fun p _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
          have hval := congrArg (Fin.val : Fin (2 * t) → ℕ) h
          have hp2 := p.2; dsimp [last] at hval; omega, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun p hp ↦ ⟨⟨p.1, by
          have hne := (Finset.mem_erase.mp hp).1; have hp2 := p.2
          by_contra hge; exact hne (Fin.ext (by dsimp [last]; omega))⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun p _ ↦ by have hp2 := p.2; rw [ite_eq_right (by dsimp only; omega)])).symm rfl
  have hlam_last : lam last = 0 := by
    by_contra hne; have hlast1 : lam last = 1 := zmod_two_eq_one_of_ne_zero hne
    let Csum := ∑ p : Fin (2 * t - 1),
      canonicalCoeff α ⟨p.1, by omega⟩ • truncVec (2 * t) (canonicalVec p.1)
    let Lsum := ∑ p : Fin (2 * t - 1), lam ⟨p.1, by omega⟩ • truncVec (2 * t) (canonicalVec p.1)
    have hL : Lsum + truncVec (2 * t) (canonicalVec x) =
        (Csum + truncVec (2 * t) (canonicalVec x)) + v₀ := by
      have heq : Lsum + truncVec (2 * t) (canonicalVec x) =
          (fun j : Fin (2 * t) ↦ α (Fin.castLE htk j)) + v₀ := by
        rw [← hlam_sum, hlam_split, hlast1, one_smul]
      rwa [hα_trunc] at heq
    have hLC : Lsum = Csum + v₀ := add_right_cancel
      (hL.trans (by rw [add_assoc, add_comm (truncVec (2 * t) (canonicalVec x)) v₀, ← add_assoc]))
    have hv₀_eq : v₀ = ∑ p : Fin (2 * t - 1),
        (canonicalCoeff α ⟨p.1, by omega⟩ + lam ⟨p.1, by omega⟩) •
          truncVec (2 * t) (canonicalVec p.1) := by
      have h1 : Csum + Lsum = v₀ := by
        ext j; rw [hLC]; simp only [Pi.add_apply]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [← h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [add_smul]
    have hv₀_lev : canonicalLevel v₀ ≤ t - 1 := by
      have hlt' := sum_prefix_canonicalLevel_lt (k := 2 * t) (by omega)
        (fun p : Fin (2 * t - 1) ↦ canonicalCoeff α ⟨p.1, by omega⟩ + lam ⟨p.1, by omega⟩)
        le_rfl ht1
      rw [← hv₀_eq] at hlt'; omega
    exact special_one_zero_not_lower_level ht1 hv1 hv0 hv₀_lev
  let β : Fin k → ZMod 2 :=
    ∑ p : Fin (2 * t - 1), lam ⟨p.1, by omega⟩ • truncVec k (canonicalVec p.1)
  have hβ_lev : canonicalLevel β < canonicalLevel α :=
    sum_prefix_canonicalLevel_lt (by omega) (fun p ↦ lam ⟨p.1, by omega⟩) le_rfl ht1
  have hsum_trunc : (fun j : Fin (2 * t) ↦ (α + β) (Fin.castLE htk j)) = v₀ := by
    have hβ_trunc : (fun j : Fin (2 * t) ↦ β (Fin.castLE htk j)) =
        (fun j : Fin (2 * t) ↦ α (Fin.castLE htk j)) + v₀ := by
      rw [← hlam_sum, hlam_split, hlam_last, zero_smul, add_zero]
      ext j; simp [β, truncVec_apply]
    ext j; have hj := congrFun hβ_trunc j; simp only [Pi.add_apply] at hj ⊢
    rw [hj, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let c : ℝ := (t ! : ℝ) ^ (1 / (t : ℝ))
  have hc : 0 < c := by
    have hsf : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    dsimp [c]; positivity
  have hbound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      (townMax (α + β) n : ℝ) ≤ (c + ε') * (n : ℝ) ^ (1 / (t : ℝ)) := fun ε' hε' ↦ by
    filter_upwards [eventually_townMax_le_of_special_one_zero ht1 le_rfl hv1 hv0
      (div_pos hε' hc)] with n hn
    have htrunc_le : (townMax (α + β) n : ℝ) ≤ (townMax v₀ n : ℝ) := by
      exact_mod_cast (hsum_trunc ▸ townMax_le_of_truncate htk (α + β) n)
    exact htrunc_le.trans (hn.trans_eq (by rw [show (1 + ε' / c) * c = c + ε' by field_simp]))
  filter_upwards [replacement_lemma hβ_lev hbound (ε * c) (mul_pos hε hc)] with n hn
  rwa [show c + ε * c = (1 + ε) * c by ring] at hn

end Case1General

/-! ### 4. Case 2 (`canonicalGrade α = 2`) -/

section Case2

private lemma exists_shift_zero_zero_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 2) :
    ∃ (hk : 3 ≤ k) (β : Fin k → ZMod 2), canonicalLevel β < canonicalLevel α ∧
      (α + β) ⟨0, by omega⟩ = 0 ∧ (α + β) ⟨1, by omega⟩ = 0 ∧ (α + β) ⟨2, by omega⟩ = 1 := by
  let t : ℕ := canonicalLevel α
  obtain ⟨_, hlt, hc1, hc2⟩ := (canonicalGrade_eq_two_iff α).mp hg
  have hk : 3 ≤ k := by omega
  refine ⟨hk, ?_⟩
  by_cases ht1 : t = 1
  · let c₀ : ZMod 2 := canonicalCoeff α ⟨0, by omega⟩
    refine ⟨c₀ • truncVec k (canonicalVec 0), ?_, ?_⟩
    · have hlev0 : canonicalLevel (c₀ • truncVec k (canonicalVec 0)) ≤ 0 :=
        (canonicalLevel_le_iff_two_mul_add_one_le _ 0).mpr fun q hq ↦ by
          have hne : (⟨0, by omega⟩ : Fin k) ≠ q := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [canonicalCoeff_smul, canonicalCoeff_truncVec_eq_zero_of_ne _ q hne, mul_zero]
      have : canonicalLevel (c₀ • truncVec k (canonicalVec 0)) = 0 := Nat.eq_zero_of_le_zero hlev0
      omega
    · have hα : α = c₀ • truncVec k (canonicalVec 0) +
          truncVec k (canonicalVec 1) + truncVec k (canonicalVec 2) := by
        nth_rw 1 [← sum_canonicalCoeff_smul_canonicalVec α]
        rw [sum_fin_prefix_eq hk _ fun q hq ↦ by
          simp [(canonicalLevel_le_iff_two_mul_add_one_le α 1).mp (by dsimp [t] at ht1; omega)
            q (by omega)]]
        have hp1 : canonicalCoeff α ⟨1, by omega⟩ = 1 := by
          convert hc1 using 2; ext; dsimp; omega
        have hp2 : canonicalCoeff α ⟨2, by omega⟩ = 1 := by
          convert hc2 using 2; ext; dsimp; omega
        rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hp1, hp2, one_smul, c₀]
      have hsum : α + c₀ • truncVec k (canonicalVec 0) =
          truncVec k (canonicalVec 1) + truncVec k (canonicalVec 2) := by
        rw [hα]; ext i; simp only [Pi.add_apply]
        rw [show (c₀ • truncVec k (canonicalVec 0)) i + (truncVec k (canonicalVec 1)) i +
            (truncVec k (canonicalVec 2)) i + (c₀ • truncVec k (canonicalVec 0)) i =
            ((c₀ • truncVec k (canonicalVec 0)) i + (c₀ • truncVec k (canonicalVec 0)) i) +
              ((truncVec k (canonicalVec 1)) i + (truncVec k (canonicalVec 2)) i) by abel,
          CharTwo.add_self_eq_zero, zero_add]
      rw [hsum]
      refine ⟨?_, ?_, ?_⟩ <;>
        · rw [Pi.add_apply, truncVec_apply, truncVec_apply]; dsimp only; decide
  · have ht2 : 2 ≤ t := by omega
    let v₃ : Fin 3 → ZMod 2 := (fun i ↦ α (Fin.castLE hk i)) + ![0, 0, 1]
    let β : Fin k → ZMod 2 := ∑ p : Fin 3, canonicalCoeff v₃ p • truncVec k (canonicalVec p.1)
    have hβ_lev : canonicalLevel β ≤ 1 := (canonicalLevel_le_iff_two_mul_add_one_le β 1).mpr
      fun q hq ↦ by
        rw [canonicalCoeff_sum]; refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : (⟨p.1, by omega⟩ : Fin k) ≠ q := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [canonicalCoeff_smul, show canonicalVec p.1 = canonicalVec (⟨p.1, by omega⟩ : Fin k).1
          from rfl, canonicalCoeff_truncVec_eq_zero_of_ne _ q hne, mul_zero]
    have hβ_trunc : ∀ i : Fin 3, β (Fin.castLE hk i) = v₃ i := fun i ↦ by
      simpa [β, truncVec_apply] using congrFun (sum_canonicalCoeff_smul_canonicalVec v₃) i
    refine ⟨β, lt_of_le_of_lt hβ_lev ht2, ?_, ?_, ?_⟩
    · change α (Fin.castLE hk 0) + β (Fin.castLE hk 0) = 0; rw [hβ_trunc 0]
      simp only [v₃, Pi.add_apply]
      rw [show (![0, 0, 1] : Fin 3 → ZMod 2) 0 = 0 from rfl, add_zero, CharTwo.add_self_eq_zero]
    · change α (Fin.castLE hk 1) + β (Fin.castLE hk 1) = 0; rw [hβ_trunc 1]
      simp only [v₃, Pi.add_apply]
      rw [show (![0, 0, 1] : Fin 3 → ZMod 2) 1 = 0 from rfl, add_zero, CharTwo.add_self_eq_zero]
    · change α (Fin.castLE hk 2) + β (Fin.castLE hk 2) = 1; rw [hβ_trunc 2]
      simp only [v₃, Pi.add_apply]
      rw [show (![0, 0, 1] : Fin 3 → ZMod 2) 2 = 1 from rfl, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]

private lemma truncVec_shiftSeq_mem_span {k₁ d : ℕ} (L : Submodule (ZMod 2) (Fin k₁ → ZMod 2))
    (hL : ∀ q : ℕ, q < d → truncVec k₁ (canonicalVec q) ∈ L) {p : ℕ} (hp : p < d) :
    truncVec k₁ (shiftSeq (canonicalVec p)) ∈ L := by
  have hmem := shiftSeq_canonicalVec_mem_span_succ p
  have hmap : ∀ v ∈ Submodule.span (ZMod 2) (Set.image canonicalVec (Finset.range (p + 1))),
      truncVec k₁ v ∈ L := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx; rw [Finset.mem_coe, Finset.mem_range] at hq
      exact hL q (by omega)
    | zero => rw [truncVec_zero]; exact L.zero_mem
    | add _ _ _ _ ih1 ih2 => rw [truncVec_add]; exact L.add_mem ih1 ih2
    | smul c _ _ ih => rw [truncVec_smul]; exact L.smul_mem c ih
  exact hmap _ hmem

private lemma alpha_eq_prefix_add_top_two_of_grade_two {k₁ : ℕ} {α' : Fin (k₁ + 1) → ZMod 2}
    (ht : 0 < canonicalLevel α') (hg : canonicalGrade α' = 2) :
    let t := canonicalLevel α'
    have hlt : 2 * t < k₁ + 1 := ((canonicalGrade_eq_two_iff α').mp hg).2.1
    let α_low : Fin (k₁ + 1) → ZMod 2 := ∑ p : Fin (2 * t - 1),
      canonicalCoeff α' ⟨p.1, by omega⟩ • truncVec (k₁ + 1) (canonicalVec p.1)
    α' = α_low + truncVec (k₁ + 1) (canonicalVec (2 * t - 1)) +
      truncVec (k₁ + 1) (canonicalVec (2 * t)) := by
  intro t hlt α_low; obtain ⟨_, _, hc1, hc2⟩ := (canonicalGrade_eq_two_iff α').mp hg
  nth_rw 1 [← sum_canonicalCoeff_smul_canonicalVec α']
  rw [sum_fin_prefix_eq (by omega : 2 * t + 1 ≤ k₁ + 1) _ fun q hq ↦ by
    rw [(canonicalLevel_le_iff_two_mul_add_one_le α' t).mp le_rfl q hq, zero_smul]]
  have hsplit : ∀ f : Fin (2 * t + 1) → Fin (k₁ + 1) → ZMod 2,
      (∑ p : Fin (2 * t + 1), f p) =
        (∑ p : Fin (2 * t - 1), f ⟨p.1, by omega⟩) + f ⟨2 * t - 1, by omega⟩ +
          f ⟨2 * t, by omega⟩ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr (by omega : (2 * t - 1) + 1 + 1 = 2 * t + 1)) f,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg f (Fin.ext rfl)))
      (congrArg f (Fin.ext (by simp)))
    exact Finset.sum_congr rfl fun p _ ↦ congrArg f (Fin.ext rfl)
  rw [hsplit]
  have hp1 : canonicalCoeff α' ⟨2 * t - 1, by omega⟩ = 1 := hc1
  have hp2 : canonicalCoeff α' ⟨2 * t, by omega⟩ = 1 := hc2
  simp only [hp1, hp2, one_smul]; rfl

private lemma canonicalCoeff_two_mul_of_eq {k₁ t : ℕ} (ht : 1 ≤ t) (hk : k₁ = 2 * t) :
    canonicalCoeff (truncVec k₁ (canonicalVec (2 * t))) ⟨2 * t - 1, by omega⟩ = 1 := by
  subst hk; exact canonicalBasis_repr_canonicalVec_two_mul t ht

private lemma level_grade_one_of_top_span {k₁ t : ℕ} (ht : 1 ≤ t) (hk₁ : 2 * t ≤ k₁)
    (L : Submodule (ZMod 2) (Fin k₁ → ZMod 2))
    (hcoeff_L : ∀ w ∈ L, ∀ r : Fin k₁, 2 * t - 1 ≤ r.1 → canonicalCoeff w r = 0)
    {v w : Fin k₁ → ZMod 2} (hw : w ∈ L) {q : ℕ} (hq_ge : 2 * t - 1 ≤ q) (hq_le : q ≤ 2 * t)
    (hv : v = w + truncVec k₁ (canonicalVec q)) :
    canonicalLevel v = t ∧ canonicalGrade v = 1 := by
  rcases Nat.eq_or_lt_of_le hk₁ with hk_eq | hk_lt
  · have hle : canonicalLevel v ≤ t := by have := two_mul_canonicalLevel_le v; omega
    have hc_last : canonicalCoeff v ⟨2 * t - 1, by omega⟩ = 1 := by
      rw [hv, canonicalCoeff_add, hcoeff_L w hw _ (by dsimp only; omega), zero_add]
      rcases show q = 2 * t - 1 ∨ q = 2 * t by omega with rfl | rfl
      · rw [show truncVec k₁ (canonicalVec (2 * t - 1)) =
          truncVec k₁ (canonicalVec (⟨2 * t - 1, by omega⟩ : Fin k₁).1) from rfl,
          canonicalCoeff_canonicalVec, ite_eq_left rfl]
      · exact canonicalCoeff_two_mul_of_eq ht hk_eq.symm
    have hmem : (⟨2 * t - 1, by omega⟩ : Fin k₁) ∈
        Finset.univ.filter (fun p : Fin k₁ ↦ canonicalCoeff v p ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc_last]; decide⟩
    have hsup := Finset.le_sup (f := fun p : Fin k₁ ↦ (p.1 + 1) / 2) hmem
    rw [← canonicalLevel_def v] at hsup
    have hge : t ≤ canonicalLevel v := by simpa [show (2 * t - 1 + 1) / 2 = t by omega] using hsup
    exact ⟨le_antisymm hle hge, (canonicalGrade_eq_one_iff v).mpr ⟨by omega, fun h ↦ by omega⟩⟩
  · let q₀ : Fin k₁ := ⟨q, by omega⟩
    let p₁ : Fin k₁ := ⟨2 * t - 1, by omega⟩
    let p₂ : Fin k₁ := ⟨2 * t, hk_lt⟩
    have hle : canonicalLevel v ≤ t :=
      (canonicalLevel_le_iff_two_mul_add_one_le v t).mpr fun r hr ↦ by
        rw [hv, canonicalCoeff_add, hcoeff_L w hw r (by omega), zero_add,
          canonicalCoeff_truncVec_eq_zero_of_ne q₀ r (fun h ↦ by
            have := congrArg Fin.val h; dsimp [q₀] at this; omega)]
    have hc_q₀ : canonicalCoeff v q₀ = 1 := by
      rw [hv, canonicalCoeff_add, hcoeff_L w hw q₀ hq_ge, zero_add,
        show truncVec k₁ (canonicalVec q) = truncVec k₁ (canonicalVec q₀.1) from rfl,
        canonicalCoeff_canonicalVec, ite_eq_left rfl]
    have hmem : q₀ ∈ Finset.univ.filter (fun p : Fin k₁ ↦ canonicalCoeff v p ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, by rw [hc_q₀]; decide⟩
    have hsup := Finset.le_sup (f := fun p : Fin k₁ ↦ (p.1 + 1) / 2) hmem
    rw [← canonicalLevel_def v] at hsup
    have heq : canonicalLevel v = t :=
      le_antisymm hle ((show t = (q₀.1 + 1) / 2 by dsimp [q₀]; omega).symm ▸ hsup)
    refine ⟨heq, (canonicalGrade_eq_one_iff v).mpr ⟨by omega, fun hlt_v ↦ ?_⟩⟩
    rcases show q₀ = p₁ ∨ q₀ = p₂ by
      rcases show q = 2 * t - 1 ∨ q = 2 * t by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h) with hq1 | hq2
    · right
      have hcp : canonicalCoeff v p₂ = 0 := by
        rw [hv, canonicalCoeff_add, hcoeff_L w hw p₂ (by dsimp [p₂]; omega), zero_add]
        exact canonicalCoeff_truncVec_eq_zero_of_ne q₀ p₂
          (by rw [hq1]; intro h; have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega)
      convert hcp using 2; ext; simp [heq, p₂]
    · left
      have hcp : canonicalCoeff v p₁ = 0 := by
        rw [hv, canonicalCoeff_add, hcoeff_L w hw p₁ (by dsimp [p₁]; omega), zero_add]
        exact canonicalCoeff_truncVec_eq_zero_of_ne q₀ p₁
          (by rw [hq2]; intro h; have := congrArg Fin.val h; dsimp [p₁, p₂] at this; omega)
      convert hcp using 2; ext; simp [heq, p₁]

private lemma shiftVec_level_grade_of_grade_two {k₁ : ℕ} {α' : Fin (k₁ + 1) → ZMod 2}
    (ht : 0 < canonicalLevel α') (hg : canonicalGrade α' = 2) :
    (canonicalLevel (shiftVec α') = canonicalLevel α' ∧ canonicalGrade (shiftVec α') = 1) ∧
      (canonicalLevel ((fun i : Fin k₁ ↦ α' i.castSucc) + shiftVec α') = canonicalLevel α' ∧
        canonicalGrade ((fun i : Fin k₁ ↦ α' i.castSucc) + shiftVec α') = 1) := by
  let t : ℕ := canonicalLevel α'
  have hlt : 2 * t < k₁ + 1 := ((canonicalGrade_eq_two_iff α').mp hg).2.1
  let L : Submodule (ZMod 2) (Fin k₁ → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun q : Fin (2 * t - 1) ↦ truncVec k₁ (canonicalVec q.1))
  have hgenL : ∀ q : ℕ, q < 2 * t - 1 → truncVec k₁ (canonicalVec q) ∈ L := fun q hq ↦
    Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩
  have hcoeff_L : ∀ w ∈ L, ∀ r : Fin k₁, 2 * t - 1 ≤ r.1 → canonicalCoeff w r = 0 := by
    intro w hw; induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨q, rfl⟩ := hx; intro r hr
      exact canonicalCoeff_truncVec_eq_zero_of_ne ⟨q.1, by omega⟩ r (fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega)
    | zero => intro r _; exact canonicalCoeff_zero r
    | add _ _ _ _ ih1 ih2 => intro r hr; rw [canonicalCoeff_add, ih1 r hr, ih2 r hr, zero_add]
    | smul c _ _ ih => intro r hr; rw [canonicalCoeff_smul, ih r hr, mul_zero]
  let α_low : Fin (k₁ + 1) → ZMod 2 := ∑ p : Fin (2 * t - 1),
    canonicalCoeff α' ⟨p.1, by omega⟩ • truncVec (k₁ + 1) (canonicalVec p.1)
  have hα'_eq := alpha_eq_prefix_add_top_two_of_grade_two ht hg
  change α' = α_low + truncVec (k₁ + 1) (canonicalVec (2 * t - 1)) +
    truncVec (k₁ + 1) (canonicalVec (2 * t)) at hα'_eq
  have hshift_low : shiftVec α_low ∈ L := by
    dsimp [α_low]; rw [shiftVec_sum]
    exact L.sum_mem fun p _ ↦ by
      rw [shiftVec_smul, shiftVec_truncVec]
      exact L.smul_mem _ (truncVec_shiftSeq_mem_span L hgenL p.2)
  have hshift_p1 : shiftVec (truncVec (k₁ + 1) (canonicalVec (2 * t - 1))) ∈ L := by
    rw [shiftVec_truncVec, show 2 * t - 1 = 2 * (t - 1) + 1 by omega,
      shiftSeq_canonicalVec_two_mul_add_one, truncVec_sum]
    exact L.sum_mem fun l hl ↦ hgenL (2 * l + 1) (by rw [Finset.mem_range] at hl; omega)
  let w₂ : Fin k₁ → ZMod 2 := ∑ l ∈ Finset.range t, truncVec k₁ (canonicalVec (2 * l))
  have hw₂ : w₂ ∈ L := L.sum_mem fun l hl ↦ hgenL (2 * l) (by rw [Finset.mem_range] at hl; omega)
  have hshift_p2 : shiftVec (truncVec (k₁ + 1) (canonicalVec (2 * t))) =
      w₂ + truncVec k₁ (canonicalVec (2 * t)) := by
    rw [shiftVec_truncVec, shiftSeq_canonicalVec_two_mul, Finset.sum_range_succ, truncVec_add,
      truncVec_sum]
  let w₁ : Fin k₁ → ZMod 2 :=
    shiftVec α_low + shiftVec (truncVec (k₁ + 1) (canonicalVec (2 * t - 1))) + w₂
  have hw₁ : w₁ ∈ L := L.add_mem (L.add_mem hshift_low hshift_p1) hw₂
  have hshift_α' : shiftVec α' = w₁ + truncVec k₁ (canonicalVec (2 * t)) := by
    rw [hα'_eq, shiftVec_add, shiftVec_add, hshift_p2]; dsimp [w₁]; abel
  let w₀ : Fin k₁ → ZMod 2 :=
    ∑ p : Fin (2 * t - 1), canonicalCoeff α' ⟨p.1, by omega⟩ • truncVec k₁ (canonicalVec p.1)
  have hw₀ : w₀ ∈ L := L.sum_mem fun p _ ↦ L.smul_mem _ (hgenL p.1 p.2)
  have hcast_α' : (fun i : Fin k₁ ↦ α' i.castSucc) =
      w₀ + truncVec k₁ (canonicalVec (2 * t - 1)) + truncVec k₁ (canonicalVec (2 * t)) := by
    ext i; have hi := congrFun hα'_eq i.castSucc
    have hlow : α_low i.castSucc = w₀ i := by simp [α_low, w₀, truncVec_apply]
    simp only [Pi.add_apply] at hi ⊢; rw [hi, hlow]; simp [truncVec_apply]
  have hsum_α' : (fun i : Fin k₁ ↦ α' i.castSucc) + shiftVec α' =
      (w₀ + w₁) + truncVec k₁ (canonicalVec (2 * t - 1)) := by
    rw [hcast_α', hshift_α']; ext i; simp only [Pi.add_apply]
    rw [show w₀ i + truncVec k₁ (canonicalVec (2 * t - 1)) i +
          truncVec k₁ (canonicalVec (2 * t)) i + (w₁ i + truncVec k₁ (canonicalVec (2 * t)) i) =
        (w₀ i + w₁ i + truncVec k₁ (canonicalVec (2 * t - 1)) i) +
          (truncVec k₁ (canonicalVec (2 * t)) i + truncVec k₁ (canonicalVec (2 * t)) i) by abel,
      CharTwo.add_self_eq_zero, add_zero]
  exact ⟨level_grade_one_of_top_span ht (by omega) L hcoeff_L hw₁ (by omega) le_rfl hshift_α',
    level_grade_one_of_top_span ht (by omega) L hcoeff_L (L.add_mem hw₀ hw₁) le_rfl (by omega)
      hsum_α'⟩

private lemma card_subtype_eq_card_inter {n : ℕ} (A F₀ : Finset (Fin n)) :
    (A.subtype (· ∈ F₀)).card = (F₀ ∩ A).card :=
  Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_inter.mpr ⟨x.2, Finset.mem_subtype.mp hx⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_inter.mp hx).1⟩,
      Finset.mem_subtype.mpr (Finset.mem_inter.mp hx).2, rfl⟩)

private lemma card_subtype_compl_add_inter {n : ℕ} (A F₀ : Finset (Fin n)) :
    (A.subtype (· ∉ F₀)).card + (F₀ ∩ A).card = A.card := by
  have h1 : (A.subtype (· ∉ F₀)).card = (A \ F₀).card :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_sdiff.mp hx).1, rfl⟩)
  rw [h1, Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter A F₀

private lemma inf'_subtype_eq {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {u : Finset (Finset (Fin n))} (hu : u.Nonempty) :
    (u.image (fun F : Finset (Fin n) ↦ F.subtype P)).inf' (hu.image _) id =
      (u.inf' hu id).subtype P := by
  ext x; simp only [Finset.mem_inf', Finset.mem_image, id_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.mem_subtype]

private lemma card_inter_pair_eq_zero {k₁ n : ℕ} (hk₁ : 2 ≤ k₁) {α' : Fin (k₁ + 1) → ZMod 2}
    (h1 : α' ⟨1, by omega⟩ = 0) {𝒢 : Finset (Finset (Fin n))} (h𝒢 : IsAlphaTown α' 𝒢)
    {A B : Finset (Fin n)} (hA : A ∈ 𝒢) (hB : B ∈ 𝒢) (hne : A ≠ B) :
    ((A ∩ B).card : ZMod 2) = 0 := by
  let s : Finset (Finset (Fin n)) := {A, B}; have hsne : s.Nonempty := Finset.insert_nonempty A {B}
  have hpar := h𝒢 ⟨1, by omega⟩ s hsne
    (Finset.insert_subset_iff.mpr ⟨hA, Finset.singleton_subset_iff.mpr hB⟩) (Finset.card_pair hne)
  have hinf : s.inf' hsne id = A ∩ B := by
    rw [Finset.inf'_insert (Finset.singleton_nonempty B), Finset.inf'_singleton]; rfl
  rwa [hinf, h1] at hpar

private lemma card_inter_triple_eq_one {k₁ n : ℕ} (hk₁ : 2 ≤ k₁) {α' : Fin (k₁ + 1) → ZMod 2}
    (h2 : α' ⟨2, by omega⟩ = 1) {𝒢 : Finset (Finset (Fin n))} (h𝒢 : IsAlphaTown α' 𝒢)
    {F₀ F₁ F₂ : Finset (Fin n)} (hF₀ : F₀ ∈ 𝒢) (hF₁ : F₁ ∈ 𝒢) (hF₂ : F₂ ∈ 𝒢)
    (hne01 : F₀ ≠ F₁) (hne02 : F₀ ≠ F₂) (hne12 : F₁ ≠ F₂) :
    ((F₀ ∩ (F₁ ∩ F₂)).card : ZMod 2) = 1 := by
  let s : Finset (Finset (Fin n)) := {F₀, F₁, F₂}
  have hsne : s.Nonempty := Finset.insert_nonempty F₀ {F₁, F₂}
  have hscard : s.card = (⟨2, by omega⟩ : Fin (k₁ + 1)).1 + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hpar := h𝒢 ⟨2, by omega⟩ s hsne (Finset.insert_subset_iff.mpr
    ⟨hF₀, Finset.insert_subset_iff.mpr ⟨hF₁, Finset.singleton_subset_iff.mpr hF₂⟩⟩) hscard
  have hinf : s.inf' hsne id = F₀ ∩ (F₁ ∩ F₂) := by
    rw [Finset.inf'_insert (Finset.insert_nonempty F₁ {F₂}),
      Finset.inf'_insert (Finset.singleton_nonempty F₂), Finset.inf'_singleton]; rfl
  rwa [hinf, h2] at hpar

private lemma card_le_shift_left_of_zero_zero_one {k₁ n : ℕ} (hk₁ : 2 ≤ k₁)
    {α' : Fin (k₁ + 1) → ZMod 2} (h1 : α' ⟨1, by omega⟩ = 0) (h2 : α' ⟨2, by omega⟩ = 1)
    {𝒢 : Finset (Finset (Fin n))} (h𝒢 : IsAlphaTown α' 𝒢) {F₀ : Finset (Fin n)} (hF₀ : F₀ ∈ 𝒢) :
    𝒢.card - 1 ≤ townMax (shiftVec α') F₀.card := by
  classical
  let ℱ := 𝒢.erase F₀; let U₁ := {x : Fin n // x ∈ F₀}
  let proj₁ : Finset (Fin n) → Finset U₁ := fun F ↦ F.subtype (· ∈ F₀)
  have hinj₁ : Set.InjOn proj₁ (ℱ : Set (Finset (Fin n))) := by
    intro F₁ hF₁ F₂ hF₂ hEq; by_contra hne
    have hF₁G := Finset.erase_subset F₀ 𝒢 hF₁; have hF₂G := Finset.erase_subset F₀ 𝒢 hF₂
    have hinter : F₀ ∩ F₁ = F₀ ∩ F₂ := by
      ext x; simp only [Finset.mem_inter]
      refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun ⟨hx0, hx2⟩ ↦ ?_⟩
      · have hmem : (⟨x, hx0⟩ : U₁) ∈ proj₁ F₂ := by rw [← hEq]; exact Finset.mem_subtype.mpr hx1
        exact ⟨hx0, Finset.mem_subtype.mp hmem⟩
      · have hmem : (⟨x, hx0⟩ : U₁) ∈ proj₁ F₁ := by rw [hEq]; exact Finset.mem_subtype.mpr hx2
        exact ⟨hx0, Finset.mem_subtype.mp hmem⟩
    have heq_inter : F₀ ∩ (F₁ ∩ F₂) = F₀ ∩ F₁ := by
      calc F₀ ∩ (F₁ ∩ F₂) = (F₀ ∩ F₁) ∩ (F₀ ∩ F₂) := by ext x; simp [and_left_comm]
        _ = F₀ ∩ F₁ := by rw [← hinter, Finset.inter_self]
    have h1' := card_inter_pair_eq_zero hk₁ h1 h𝒢 hF₀ hF₁G
      (fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm)
    have h2' := card_inter_triple_eq_one hk₁ h2 h𝒢 hF₀ hF₁G hF₂G
      (fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm)
      (fun h ↦ (Finset.mem_erase.mp hF₂).1 h.symm) hne
    rw [heq_inter, h1'] at h2'; exact zero_ne_one h2'
  have h𝒢₁_town : IsAlphaTown (shiftVec α') (ℱ.image proj₁) := by
    rw [isAlphaTown_iff]; intro i s hs hsSub hscard
    obtain ⟨u, huSub, rfl⟩ := exists_subset_image_eq proj₁ hsSub
    have hu : u.Nonempty := Finset.image_nonempty.mp hs
    have hucard : u.card = i.1 + 1 := by
      rwa [Finset.card_image_of_injOn (hinj₁.mono huSub)] at hscard
    have hinf_eq : ((insert F₀ u).inf' (Finset.insert_nonempty F₀ u) id).card =
        ((u.image proj₁).inf' hs id).card := by
      rw [inf'_subtype_eq hu, card_subtype_eq_card_inter, Finset.inf'_insert hu, id_eq]
    rw [← hinf_eq]
    exact h𝒢 i.succ (insert F₀ u) (Finset.insert_nonempty F₀ u)
      (Finset.insert_subset_iff.mpr ⟨hF₀, huSub.trans (Finset.erase_subset F₀ 𝒢)⟩)
      (by rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase F₀ 𝒢 (huSub h)),
        hucard, Fin.val_succ])
  have hle := h𝒢₁_town.card_le_townMax_fintype
  rwa [Finset.card_image_of_injOn hinj₁, Finset.card_erase_of_mem hF₀, Fintype.card_coe] at hle

private lemma card_le_shift_right_of_zero_zero_one {k₁ n : ℕ} (hk₁ : 2 ≤ k₁)
    {α' : Fin (k₁ + 1) → ZMod 2}
    (h0 : α' ⟨0, by omega⟩ = 0) (h1 : α' ⟨1, by omega⟩ = 0) (h2 : α' ⟨2, by omega⟩ = 1)
    {𝒢 : Finset (Finset (Fin n))} (h𝒢 : IsAlphaTown α' 𝒢) {F₀ : Finset (Fin n)} (hF₀ : F₀ ∈ 𝒢) :
    𝒢.card - 1 ≤ townMax ((fun i : Fin k₁ ↦ α' i.castSucc) + shiftVec α') (n - F₀.card) := by
  classical
  let ℱ := 𝒢.erase F₀; let U₂ := {x : Fin n // x ∉ F₀}
  let proj₂ : Finset (Fin n) → Finset U₂ := fun F ↦ F.subtype (· ∉ F₀)
  have hinj₂ : Set.InjOn proj₂ (ℱ : Set (Finset (Fin n))) := by
    intro F₁ hF₁ F₂ hF₂ hEq; by_contra hne
    have hF₁G := Finset.erase_subset F₀ 𝒢 hF₁; have hF₂G := Finset.erase_subset F₀ 𝒢 hF₂
    have hinter_sdiff : (F₁ ∩ F₂).subtype (· ∉ F₀) = proj₂ F₁ := by
      ext ⟨x, hx⟩; simp only [Finset.mem_subtype, Finset.mem_inter, proj₂]
      refine ⟨fun ⟨h1', _⟩ ↦ h1', fun h1' ↦ ?_⟩
      have hmem : (⟨x, hx⟩ : U₂) ∈ proj₂ F₂ := by rw [← hEq]; exact Finset.mem_subtype.mpr h1'
      exact ⟨h1', Finset.mem_subtype.mp hmem⟩
    have hF₁_par : (F₁.card : ZMod 2) = 0 := by
      have hpar := h𝒢 ⟨0, by omega⟩ {F₁} (Finset.singleton_nonempty F₁)
        (Finset.singleton_subset_iff.mpr hF₁G) (Finset.card_singleton F₁)
      simpa using hpar.trans h0
    have hF₁₂_par := card_inter_pair_eq_zero hk₁ h1 h𝒢 hF₁G hF₂G hne
    have h01 := card_inter_pair_eq_zero hk₁ h1 h𝒢 hF₀ hF₁G
      (fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm)
    have h012 := card_inter_triple_eq_one hk₁ h2 h𝒢 hF₀ hF₁G hF₂G
      (fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm)
      (fun h ↦ (Finset.mem_erase.mp hF₂).1 h.symm) hne
    have hsum1 : ((proj₂ F₁).card : ZMod 2) + ((F₀ ∩ F₁).card : ZMod 2) = (F₁.card : ZMod 2) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) (card_subtype_compl_add_inter F₁ F₀)
    rw [h01, add_zero, hF₁_par] at hsum1
    have hsum2 : (((F₁ ∩ F₂).subtype (· ∉ F₀)).card : ZMod 2) +
          ((F₀ ∩ (F₁ ∩ F₂)).card : ZMod 2) = ((F₁ ∩ F₂).card : ZMod 2) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) (card_subtype_compl_add_inter (F₁ ∩ F₂) F₀)
    rw [hinter_sdiff, hsum1, zero_add, h012, hF₁₂_par] at hsum2; exact one_ne_zero hsum2
  have h𝒢₂_town : IsAlphaTown ((fun i : Fin k₁ ↦ α' i.castSucc) + shiftVec α') (ℱ.image proj₂) := by
    rw [isAlphaTown_iff]; intro i s hs hsSub hscard
    obtain ⟨u, huSub, rfl⟩ := exists_subset_image_eq proj₂ hsSub
    have hu : u.Nonempty := Finset.image_nonempty.mp hs
    have hucard : u.card = i.1 + 1 := by
      rwa [Finset.card_image_of_injOn (hinj₂.mono huSub)] at hscard
    let I : Finset (Fin n) := u.inf' hu id
    have hsum_nat := congrArg (Nat.cast : ℕ → ZMod 2) (card_subtype_compl_add_inter I F₀)
    rw [Nat.cast_add, ← inf'_subtype_eq hu,
      ← show (insert F₀ u).inf' (Finset.insert_nonempty F₀ u) id = F₀ ∩ I by
        rw [Finset.inf'_insert hu]; rfl] at hsum_nat
    rw [h𝒢 i.castSucc u hu (huSub.trans (Finset.erase_subset F₀ 𝒢)) hucard,
      h𝒢 i.succ (insert F₀ u) (Finset.insert_nonempty F₀ u)
        (Finset.insert_subset_iff.mpr ⟨hF₀, huSub.trans (Finset.erase_subset F₀ 𝒢)⟩)
        (by rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase F₀ 𝒢 (huSub h)),
          hucard, Fin.val_succ]), zmod_two_add_eq_iff] at hsum_nat
    simpa [Pi.add_apply, shiftVec_apply] using hsum_nat
  have hle := h𝒢₂_town.card_le_townMax_fintype
  have hcardU₂ : Fintype.card U₂ = n - F₀.card := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun x : Fin n ↦ x ∉ F₀) = F₀ᶜ by ext x; simp,
      Finset.card_compl, Fintype.card_fin]
  rwa [Finset.card_image_of_injOn hinj₂, Finset.card_erase_of_mem hF₀, hcardU₂] at hle

private lemma townMax_upper_bound_grade_two_succ {k₁ : ℕ} {α : Fin (k₁ + 1) → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α n : ℝ) ≤
        (1 + ε) * (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) := by
  let t : ℕ := canonicalLevel α
  obtain ⟨hk, β, hβ_lev, h0, h1, h2⟩ := exists_shift_zero_zero_one ht hg
  let α' : Fin (k₁ + 1) → ZMod 2 := α + β
  have hα'_lev : canonicalLevel α' = t := canonicalLevel_add_eq_of_lt hβ_lev
  have hα'_grade : canonicalGrade α' = 2 := by
    obtain ⟨_, hlt, hc1, hc2⟩ := (canonicalGrade_eq_two_iff α).mp hg
    rw [canonicalGrade_eq_two_iff]; refine ⟨by omega, by rwa [hα'_lev], ?_, ?_⟩
    · have hβ1 : canonicalCoeff β ⟨2 * t - 1, by omega⟩ = 0 :=
        (canonicalLevel_le_iff β (canonicalLevel β)).mp le_rfl _ (by dsimp only; omega)
      convert (by rw [canonicalCoeff_add, hc1, hβ1, add_zero] :
        canonicalCoeff α' ⟨2 * t - 1, by omega⟩ = 1) using 2; ext; simp [hα'_lev]
    · have hβ2 : canonicalCoeff β ⟨2 * t, hlt⟩ = 0 :=
        (canonicalLevel_le_iff β (canonicalLevel β)).mp le_rfl _ (by dsimp only; omega)
      convert (by rw [canonicalCoeff_add, hc2, hβ2, add_zero] :
        canonicalCoeff α' ⟨2 * t, hlt⟩ = 1) using 2; ext; simp [hα'_lev]
  let β₁ : Fin k₁ → ZMod 2 := shiftVec α'
  let β₂ : Fin k₁ → ZMod 2 := (fun i : Fin k₁ ↦ α' i.castSucc) + shiftVec α'
  have hsh := shiftVec_level_grade_of_grade_two (hα'_lev.symm ▸ ht) hα'_grade
  have hβ₁_lev : canonicalLevel β₁ = t := hsh.1.1.trans hα'_lev
  have hβ₂_lev : canonicalLevel β₂ = t := hsh.2.1.trans hα'_lev
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let C : ℝ := (((t ! : ℝ) / 2) ^ (1 / (t : ℝ)))
  have hC_pos : 0 < C := by
    have hsf : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    dsimp [C]; positivity
  have hbound_α' : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α' n : ℝ) ≤ (C + ε') * (n : ℝ) ^ (1 / (t : ℝ)) := fun ε' hε' ↦ by
    let δ : ℝ := ε' / C; have hδ : 0 < δ := div_pos hε' hC_pos
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (townMax_upper_bound_grade_one (α := β₁) (by omega) hsh.1.2 (ε := δ / 2) (by linarith))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (townMax_upper_bound_grade_one (α := β₂) (by omega) hsh.2.2 (ε := δ / 2) (by linarith))
    let N₀ : ℕ := max N₁ N₂
    have htend := (tendsto_rpow_atTop (by positivity : 0 < 1 / (t : ℝ))).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually
        (Filter.eventually_ge_atTop (((2 ^ N₀ + 1 : ℕ) : ℝ) / (C + ε'))),
      htend.eventually (Filter.eventually_ge_atTop (1 / ((δ / 2) * C)))] with n hn_small hn_one
    obtain ⟨𝒢, h𝒢, h𝒢card⟩ := exists_isAlphaTown_card_eq_townMax α' n
    rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨F₀, hF₀⟩
    · rw [← h𝒢card, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · have hside1 := card_le_shift_left_of_zero_zero_one (by omega) h1 h2 h𝒢 hF₀
      have hside2 := card_le_shift_right_of_zero_zero_one (by omega) h0 h1 h2 h𝒢 hF₀
      rw [h𝒢card] at hside1 hside2
      let m₁ : ℕ := F₀.card; let m₂ : ℕ := n - F₀.card
      have hm_le : F₀.card ≤ n := by simpa using Finset.card_le_univ F₀
      by_cases hm_small : min m₁ m₂ < N₀
      · have h2pow : townMax α' n - 1 ≤ 2 ^ N₀ := by
          rcases min_lt_iff.mp hm_small with hm1 | hm2
          · exact hside1.trans
              ((townMax_le_two_pow β₁ m₁).trans (Nat.pow_le_pow_right (by omega) hm1.le))
          · exact hside2.trans
              ((townMax_le_two_pow β₂ m₂).trans (Nat.pow_le_pow_right (by omega) hm2.le))
        have hmul := mul_le_mul_of_nonneg_left hn_small (by positivity : 0 ≤ C + ε')
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        exact (Nat.cast_le.mpr (by omega : townMax α' n ≤ 2 ^ N₀ + 1)).trans hmul
      · have hm_ge : N₀ ≤ min m₁ m₂ := not_lt.mp hm_small
        have hm_half : (min m₁ m₂ : ℝ) ≤ (n : ℝ) / 2 := by
          have : (2 : ℝ) * (min m₁ m₂ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : 2 * min m₁ m₂ ≤ n)
          linarith
        have hstep : ∀ (βs : Fin k₁ → ZMod 2) (ms Ns : ℕ),
            (∀ b, Ns ≤ b → (townMax βs b : ℝ) ≤
              (1 + δ / 2) * (t ! : ℝ) ^ (1 / (t : ℝ)) * (b : ℝ) ^ (1 / (t : ℝ))) →
            townMax α' n - 1 ≤ townMax βs ms → Ns ≤ ms → (ms : ℝ) ≤ (n : ℝ) / 2 →
            (townMax α' n - 1 : ℝ) ≤ (1 + δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) := by
          intro βs ms Ns hNs hside hNm hhalf
          have hcast : (townMax α' n - 1 : ℝ) ≤ ((townMax α' n - 1 : ℕ) : ℝ) := by
            rcases Nat.eq_zero_or_pos (townMax α' n) with hz | hp
            · simp [hz]
            · rw [Nat.cast_sub hp, Nat.cast_one]
          have hpow_C : (t ! : ℝ) ^ (1 / (t : ℝ)) * ((n : ℝ) / 2) ^ (1 / (t : ℝ)) =
              C * (n : ℝ) ^ (1 / (t : ℝ)) := by
            rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
              show (t ! : ℝ) * ((n : ℝ) / 2) = ((t ! : ℝ) / 2) * (n : ℝ) by ring,
              Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
          calc (townMax α' n - 1 : ℝ) ≤ (townMax βs ms : ℝ) := hcast.trans (Nat.cast_le.mpr hside)
            _ ≤ (1 + δ / 2) * (t ! : ℝ) ^ (1 / (t : ℝ)) * (ms : ℝ) ^ (1 / (t : ℝ)) := hNs ms hNm
            _ ≤ (1 + δ / 2) * (t ! : ℝ) ^ (1 / (t : ℝ)) * ((n : ℝ) / 2) ^ (1 / (t : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg ms) hhalf (by positivity)) (by positivity)
            _ = (1 + δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) := by rw [mul_assoc, hpow_C, mul_assoc]
        have hpred_le : (townMax α' n - 1 : ℝ) ≤ (1 + δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) := by
          rcases le_total m₁ m₂ with hm12 | hm21
          · exact hstep β₁ m₁ N₁ (fun b hb ↦ by
              have h := hN₁ b hb; rw [hβ₁_lev] at h; exact h) hside1
              ((le_max_left N₁ N₂).trans (hm_ge.trans (min_le_left _ _)))
              ((min_eq_left (Nat.cast_le (α := ℝ).mpr hm12)) ▸ hm_half)
          · exact hstep β₂ m₂ N₂ (fun b hb ↦ by
              have h := hN₂ b hb; rw [hβ₂_lev] at h; exact h) hside2
              ((le_max_right N₁ N₂).trans (hm_ge.trans (min_le_right _ _)))
              ((min_eq_right (Nat.cast_le (α := ℝ).mpr hm21)) ▸ hm_half)
        have h1_le : 1 ≤ (δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hn_one (by positivity : 0 ≤ (δ / 2) * C)
          rw [mul_div_cancel₀ _ (by positivity)] at hmul; simpa [mul_assoc] using hmul
        have htot : (1 + δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) +
            (δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) = (C + ε') * (n : ℝ) ^ (1 / (t : ℝ)) := by
          rw [show (1 + δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) +
            (δ / 2) * C * (n : ℝ) ^ (1 / (t : ℝ)) = (1 + δ) * C * (n : ℝ) ^ (1 / (t : ℝ)) by ring,
            show (1 + δ) * C = C + ε' by dsimp [δ]; field_simp]
        linarith
  filter_upwards [replacement_lemma hβ_lev hbound_α' (ε * C) (mul_pos hε hC_pos)] with n hn
  rwa [show C + ε * C = (1 + ε) * C by ring] at hn

/-- Case 2 (`\label{thm:main_upper}`): if `0 < canonicalLevel α` and `canonicalGrade α = 2`,
then for every `ε > 0`, eventually
`townMax α n ≤ (1 + ε) * ((canonicalLevel α)! / 2) ^ (1 / canonicalLevel α) *
n ^ (1 / canonicalLevel α)`. -/
theorem townMax_upper_bound_grade_two {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α n : ℝ) ≤
        (1 + ε) * (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) := by
  have hk0 : k ≠ 0 := by have := two_mul_canonicalLevel_le α; omega
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  exact townMax_upper_bound_grade_two_succ ht hg hε

end Case2

/-! ### 5. Unified Upper-Bound Theorem (`\label{thm:main_upper}`) and Witnesses -/

section MainUpper

/-- Unified asymptotic upper bound (`\label{thm:main_upper}`): for every `α : Fin k → ZMod 2`
with positive canonical level `t = canonicalLevel α`, and every `ε > 0`, eventually in `n` we
have `townMax α n ≤ (1 + ε) * c ^ (1 / t) * n ^ (1 / t)`, where `c = t!` if
`canonicalGrade α = 1` and `c = t! / 2` if `canonicalGrade α = 2`. -/
theorem townMax_upper_bound {k : ℕ} {α : Fin k → ZMod 2} (ht : 0 < canonicalLevel α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax α n : ℝ) ≤
        (1 + ε) *
          (if canonicalGrade α = 1 then ((canonicalLevel α)! : ℝ)
            else ((canonicalLevel α)! : ℝ) / 2) ^
            (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)) := by
  rcases canonicalGrade_eq_one_or_two_of_pos ht with hg1 | hg2
  · simpa [hg1] using townMax_upper_bound_grade_one ht hg1 hε
  · simpa [hg2] using townMax_upper_bound_grade_two ht hg2 hε

end MainUpper

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `townMax_upper_bound` at grade `1`: for
`α = (![1, 0, 0] : Fin 3 → ZMod 2)`, `canonicalLevel α = 1` and `canonicalGrade α = 1`, giving
`∀ᶠ n, townMax α n ≤ (1 + ε) * n`. -/
theorem townMax_upper_bound_grade_one_witness {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax (![1, 0, 0] : Fin 3 → ZMod 2) n : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  have htab := canonicalTable_finThree.2.2.1
  filter_upwards [townMax_upper_bound (α := (![1, 0, 0] : Fin 3 → ZMod 2))
    (by omega) hε] with n hn
  simpa [htab.2.1, htab.2.2] using hn

/-- Non-vacuity witness for `townMax_upper_bound` at grade `2`: for
`α = (![0, 0, 1] : Fin 3 → ZMod 2)`, `canonicalLevel α = 1` and `canonicalGrade α = 2`, giving
`∀ᶠ n, townMax α n ≤ (1 + ε) * (1 / 2) * n`. -/
theorem townMax_upper_bound_grade_two_witness {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (townMax (![0, 0, 1] : Fin 3 → ZMod 2) n : ℝ) ≤ (1 + ε) * (1 / 2 : ℝ) * (n : ℝ) := by
  have hsharp := canonicalLevel_trunc_sharp
  dsimp only at hsharp
  filter_upwards [townMax_upper_bound (α := (![0, 0, 1] : Fin 3 → ZMod 2))
    (by omega) hε] with n hn
  simpa [hsharp.1, hsharp.2.1] using hn

end Witnesses

end Papers.arxiv_2606_11139

end
