module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_02298.Defs
public import Papers.arxiv_2605_02298.InflationLimit

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Real

/-!
# Iterated Permutation Inflation Approximation Bounds, Claim 5.3, Theorem 1.3(3), and Remark 5.4

This module formalizes Claim 5.3, Theorem 1.3(3), the $\alpha = 1$ logarithmic-factor-free remark,
and Remark 5.4 of Balázs Maga, *"On the approximation of permutons"*, `arXiv:2605.02298v1`, under
standard Lean axioms:

1. **Rescaled permuton, one-step inflation, and tail series rectangle bounds**:
   - `rectDist_le_four_div_of_mem_permFamily` bounds the rectangular distance between any two
     permutons in `PermFamily π` (`π ∈ Sym(M)`) by `4 / M`, yielding `permApproxError_id_le`
     (`D_n(Permuton.id) ≤ 4 / n`).
   - `rectDist_empiricalPermuton_permInflation_le` proves
     `d_□(π̂, π[τ, …, τ]̂) ≤ 4 * d_□(λ, τ̂) / M` for `π ∈ Sym(M)` and `τ ∈ Sym(n)`.
   - `rectDist_iteratedInflation_limit_le` passes from weak convergence `π̂_K → μ_f` to closed
     rectangles via Portmanteau (`μ(∂R) = 0` from uniform marginals) and telescopes summable
     one-step bounds into `d_□(μ_f, π̂_k) ≤ ∑' m, d_□(π̂_{k+m}, π̂_{k+m+1})`.
2. **Halton permutation regularization and Claim 5.3 (`claim_fast_growth_well_approximable`)**:
   - `exists_perm_rectDist_unitSquareMeasure_le` constructs for every `n ≥ 2` a permutation
     `τ ∈ Sym(n)` with `d_□(λ, τ̂) ≤ C₀ * log n / n` from `halton_starDist_le` via two-step
     monotone coordinate regularization.
   - `claim_fast_growth_well_approximable` proves that under two-sided superexponential grid
     growth `β' * N_k ≤ N_{k+1} ^ α ≤ β * N_k` (`0 < α < 1`), the iterated inflation limit `μ_f`
     satisfies `d_□(μ_f, π̂_k) ≤ C * log N_k / N_k ^ (1 / α)` for all `k ≥ 1`.
3. **Theorem 1.3(3) (`regular_not_approximable_part3`) and Remark 5.4
   (`exists_bijection_permApproxError_lt_seq`)**:
   - `regular_not_approximable_part3` proves sharpness of the pointwise `α`-Hölder obstruction up
     to a logarithmic factor for every `0 < α ≤ 1` on a dense set of Hausdorff dimension `1`.
   - `exists_bijection_permApproxError_lt_seq` constructs an almost-everywhere defined
     measure-preserving bijection whose subsequence approximation error `D_{N_k}(μ_f)` decays
     strictly faster than any prescribed positive sequence `ε_k > 0`.

## Main declarations

* `Papers.«arxiv-2605.02298».rectDist_le_four_div_of_mem_permFamily`,
  `Papers.«arxiv-2605.02298».permApproxError_id_le`,
  `Papers.«arxiv-2605.02298».rectDist_empiricalPermuton_permInflation_le`,
  `Papers.«arxiv-2605.02298».rectDist_iteratedInflation_limit_le`.
* `Papers.«arxiv-2605.02298».exists_perm_rectDist_unitSquareMeasure_le`,
  `Papers.«arxiv-2605.02298».claim_fast_growth_well_approximable`.
* `Papers.«arxiv-2605.02298».regular_not_approximable_part3`,
  `Papers.«arxiv-2605.02298».exists_bijection_permApproxError_lt_seq`.

## Source correspondence

* Section 1.1, Theorem 1.3(3) (`\label{thm:regular_not_approximable}`) and post-theorem `α = 1`
  remark: `regular_not_approximable_part3`, `permApproxError_id_le`.
* Section 5, Claim 5.3 (`\label{claim:fast_growth_well_approximable}`):
  `rectDist_empiricalPermuton_permInflation_le`, `rectDist_iteratedInflation_limit_le`,
  `claim_fast_growth_well_approximable`.
* Section 5, Remark 5.4: `exists_bijection_permApproxError_lt_seq`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Rescaled Permuton, One-Step Inflation, and Tail Series Bounds -/

private lemma finset_sum_measure_apply_approx {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma measureReal_inter_unitSquare (ν : Permuton) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    ν.toMeasure.real A = ν.toMeasure.real (A ∩ unitSquare) := by
  have hnull0 : ν.toMeasure (A \ unitSquare) = 0 :=
    measure_mono_null (fun _ hp ↦ hp.2) ν.isPermuton.measure_compl_Icc_prod_Icc
  have hnull : ν.toMeasure.real (A \ unitSquare) = 0 := by
    rw [measureReal_def, hnull0, ENNReal.toReal_zero]
  have hdisj : Disjoint (A ∩ unitSquare) (A \ unitSquare) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
  conv_lhs => rw [← Set.inter_union_sdiff A unitSquare]
  rw [measureReal_union hdisj (hA.diff measurableSet_unitSquare), hnull, add_zero]

private lemma rescaledPermMeasure_real_rect {M : ℕ} [NeZero M]
    (π : Equiv.Perm (Fin M)) (ν : Fin M → Permuton) (a b c d : ℝ) :
    (rescaledPermMeasure π ν).real (Set.Icc a b ×ˢ Set.Icc c d) =
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        (ν i).toMeasure.real
          (Set.Icc (max ((M : ℝ) * a - (i : ℝ)) 0) (min ((M : ℝ) * b - (i : ℝ)) 1) ×ˢ
            Set.Icc (max ((M : ℝ) * c - ((π i : ℕ) : ℝ)) 0)
              (min ((M : ℝ) * d - ((π i : ℕ) : ℝ)) 1)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  let R := Set.Icc a b ×ˢ Set.Icc c d
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  rw [measureReal_def, rescaledPermMeasure_def, finset_sum_measure_apply_approx]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      (ENNReal.ofReal (M : ℝ)⁻¹ •
        (ν i).toMeasure.map (fun p : ℝ × ℝ ↦
          (((i : ℝ) + p.1) / (M : ℝ), (((π i : ℕ) : ℝ) + p.2) / (M : ℝ)))) R ≠ ⊤ := fun i _ ↦ by
    rw [smul_apply, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Measure.map_apply (by fun_prop) hR_meas]
    exact measure_ne_top _ _
  rw [ENNReal.toReal_sum hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (((i : ℝ) + p.1) / (M : ℝ), (((π i : ℕ) : ℝ) + p.2) / (M : ℝ))
  have hf_meas : Measurable f := by fun_prop
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Measure.map_apply hf_meas hR_meas, ← measureReal_def,
    measureReal_inter_unitSquare (ν i) (hR_meas.preimage hf_meas)]
  congr 2
  have hpre : f ⁻¹' R =
      Set.Icc ((M : ℝ) * a - (i : ℝ)) ((M : ℝ) * b - (i : ℝ)) ×ˢ
        Set.Icc ((M : ℝ) * c - ((π i : ℕ) : ℝ)) ((M : ℝ) * d - ((π i : ℕ) : ℝ)) := by
    ext ⟨u, v⟩
    simp only [f, R, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, le_div_iff₀ hM_pos,
      div_le_iff₀ hM_pos]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  rw [hpre, unitSquare_def, Set.prod_inter_prod, Set.Icc_inter_Icc, Set.Icc_inter_Icc]

private lemma interval_dic_of_not_straddle {L U z : ℝ}
    (hL : ¬ (z < L ∧ L < z + 1)) (hU : ¬ (z < U ∧ U < z + 1))
    (hle : max (L - z) 0 ≤ min (U - z) 1) :
    max (L - z) 0 = min (U - z) 1 ∨ (max (L - z) 0 = 0 ∧ min (U - z) 1 = 1) := by
  have hLz1 : L - z ≤ 1 := (le_max_left _ _).trans (hle.trans (min_le_right _ _))
  have hUz0 : 0 ≤ U - z := (le_max_right _ _).trans (hle.trans (min_le_left _ _))
  have hub : min (U - z) 1 ≤ 1 := min_le_right _ _
  rcases eq_or_lt_of_le (by linarith : L ≤ z + 1) with hLeq | hLlt
  · left
    have h1 : max (L - z) 0 = 1 := by rw [show L - z = 1 by linarith, max_eq_left zero_le_one]
    linarith
  · have hLle : L ≤ z := not_lt.mp fun hgt ↦ hL ⟨hgt, hLlt⟩
    have h0 : max (L - z) 0 = 0 := max_eq_right (by linarith)
    rcases eq_or_lt_of_le (by linarith : z ≤ U) with hUeq | hUgt
    · left
      have hU0 : min (U - z) 1 = 0 := by rw [show U - z = 0 by linarith, min_eq_left zero_le_one]
      linarith
    · right
      have hUge : z + 1 ≤ U := not_lt.mp fun hlt ↦ hU ⟨hUgt, hlt⟩
      exact ⟨h0, min_eq_right (by linarith)⟩

private lemma rectDist_rescaledPermMeasure_le {M : ℕ} [NeZero M]
    (π : Equiv.Perm (Fin M)) (ν₁ ν₂ : Fin M → Permuton) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i : Fin M, rectDist (ν₁ i).toMeasure (ν₂ i).toMeasure ≤ D) :
    rectDist (rescaledPermMeasure π ν₁) (rescaledPermMeasure π ν₂) ≤ 4 * D / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hmax⟩ :=
    exists_rect_eq_rectDist (rescaledPermuton π ν₁) (rescaledPermuton π ν₂)
  rw [toMeasure_rescaledPermuton, toMeasure_rescaledPermuton] at hmax
  rw [← hmax, rescaledPermMeasure_real_rect, rescaledPermMeasure_real_rect, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.mpr hM_pos), ← Finset.sum_sub_distrib]
  have hcard_inj : ∀ (g : Fin M → ℕ) (_ : Injective g) (z : ℝ),
      (Finset.univ.filter fun i : Fin M ↦ (g i : ℝ) < z ∧ z < (g i : ℝ) + 1).card ≤ 1 :=
    fun g hg z ↦ Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hn1 : g i₁ < g i₂ + 1 := by exact_mod_cast (by linarith : (g i₁ : ℝ) < (g i₂ : ℝ) + 1)
      have hn2 : g i₂ < g i₁ + 1 := by exact_mod_cast (by linarith : (g i₂ : ℝ) < (g i₁ : ℝ) + 1)
      exact hg (by omega)
  let strad (g : Fin M → ℕ) (z : ℝ) : Finset (Fin M) :=
    Finset.univ.filter fun i ↦ (g i : ℝ) < z ∧ z < (g i : ℝ) + 1
  let E : Finset (Fin M) := (strad Fin.val ((M : ℝ) * a) ∪ strad Fin.val ((M : ℝ) * b)) ∪
    (strad (fun i ↦ (π i).1) ((M : ℝ) * c) ∪ strad (fun i ↦ (π i).1) ((M : ℝ) * d))
  have hpi_inj : Injective (fun i : Fin M ↦ (π i).1) := Fin.val_injective.comp π.injective
  have hE_card : E.card ≤ 4 := by
    have h1 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcard_inj Fin.val Fin.val_injective ((M : ℝ) * a))
        (hcard_inj Fin.val Fin.val_injective ((M : ℝ) * b)))
    have h2 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hcard_inj _ hpi_inj ((M : ℝ) * c)) (hcard_inj _ hpi_inj ((M : ℝ) * d)))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  let ai : Fin M → ℝ := fun i ↦ max ((M : ℝ) * a - (i : ℝ)) 0
  let bi : Fin M → ℝ := fun i ↦ min ((M : ℝ) * b - (i : ℝ)) 1
  let ci : Fin M → ℝ := fun i ↦ max ((M : ℝ) * c - ((π i : ℕ) : ℝ)) 0
  let di : Fin M → ℝ := fun i ↦ min ((M : ℝ) * d - ((π i : ℕ) : ℝ)) 1
  let Ri : Fin M → Set (ℝ × ℝ) := fun i ↦ Set.Icc (ai i) (bi i) ×ˢ Set.Icc (ci i) (di i)
  have hemp_of_invalid : ∀ i : Fin M, ¬ (ai i ≤ bi i ∧ ci i ≤ di i) → Ri i = ∅ := fun i hnv ↦ by
    rw [not_and_or, not_le, not_le] at hnv
    rcases hnv with hgt | hgt
    · dsimp [Ri]; rw [Set.Icc_eq_empty_of_lt hgt, Set.empty_prod]
    · dsimp [Ri]; rw [Set.Icc_eq_empty_of_lt hgt, Set.prod_empty]
  have hzero_off : ∀ i ∈ (Finset.univ : Finset (Fin M)), i ∉ E →
      (ν₁ i).toMeasure.real (Ri i) - (ν₂ i).toMeasure.real (Ri i) = 0 := by
    intro i _ hiE
    simp only [E, strad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at hiE
    rcases hiE with ⟨⟨hna, hnb⟩, ⟨hnc, hnd⟩⟩
    by_cases hvalid : ai i ≤ bi i ∧ ci i ≤ di i
    · rcases hvalid with ⟨hab_i, hcd_i⟩
      have hai_01 : ai i ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hab_i.trans (min_le_right _ _)⟩
      have hbi_01 : bi i ∈ Set.Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hab_i, min_le_right _ _⟩
      have hci_01 : ci i ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hcd_i.trans (min_le_right _ _)⟩
      have hdi_01 : di i ∈ Set.Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hcd_i, min_le_right _ _⟩
      have hdic_x : ai i = bi i ∨ (ai i = 0 ∧ bi i = 1) :=
        interval_dic_of_not_straddle hna hnb hab_i
      have hdic_y : ci i = di i ∨ (ci i = 0 ∧ di i = 1) :=
        interval_dic_of_not_straddle hnc hnd hcd_i
      rcases hdic_x with hx_eq | ⟨hai0, hbi1⟩
      · have h0 : ∀ ρ : Permuton, ρ.toMeasure.real (Ri i) = 0 := fun ρ ↦
          le_antisymm ((by
            dsimp [Ri]; rw [← hx_eq]
            exact (measureReal_mono (Set.prod_mono Subset.rfl
              (Set.Icc_subset_Icc hci_01.1 hdi_01.2))).trans_eq
              ((ρ.isPermuton.measureReal_Icc_prod_Icc_fst hai_01.1 le_rfl hai_01.2).trans
                (sub_self _)))) measureReal_nonneg
        rw [h0 (ν₁ i), h0 (ν₂ i), sub_self]
      · rcases hdic_y with hy_eq | ⟨hci0, hdi1⟩
        · have h0 : ∀ ρ : Permuton, ρ.toMeasure.real (Ri i) = 0 := fun ρ ↦
            le_antisymm ((by
              dsimp [Ri]; rw [← hy_eq]
              exact (measureReal_mono (Set.prod_mono
                (Set.Icc_subset_Icc hai_01.1 hbi_01.2) Subset.rfl)).trans_eq
                ((ρ.isPermuton.measureReal_Icc_prod_Icc_snd hci_01.1 le_rfl hci_01.2).trans
                  (sub_self _)))) measureReal_nonneg
          rw [h0 (ν₁ i), h0 (ν₂ i), sub_self]
        · have h1 : ∀ ρ : Permuton, ρ.toMeasure.real (Ri i) = 1 := fun ρ ↦ by
            dsimp [Ri]; rw [hai0, hbi1, hci0, hdi1,
              ρ.isPermuton.measureReal_Icc_prod_Icc_fst le_rfl zero_le_one le_rfl, sub_zero]
          rw [h1 (ν₁ i), h1 (ν₂ i), sub_self]
    · rw [hemp_of_invalid i hvalid, measureReal_empty, measureReal_empty, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ E) hzero_off]
  have hterm_le : ∀ i ∈ E,
      |(ν₁ i).toMeasure.real (Ri i) - (ν₂ i).toMeasure.real (Ri i)| ≤ D := fun i _ ↦ by
    by_cases hvalid : ai i ≤ bi i ∧ ci i ≤ di i
    · rcases hvalid with ⟨hab_i, hcd_i⟩
      exact (abs_measureReal_rect_sub_le_rectDist (ν₁ i).toMeasure (ν₂ i).toMeasure
        ⟨le_max_right _ _, hab_i.trans (min_le_right _ _)⟩
        ⟨(le_max_right _ _).trans hab_i, min_le_right _ _⟩
        ⟨le_max_right _ _, hcd_i.trans (min_le_right _ _)⟩
        ⟨(le_max_right _ _).trans hcd_i, min_le_right _ _⟩ hab_i hcd_i).trans (hD i)
    · rw [hemp_of_invalid i hvalid, measureReal_empty, measureReal_empty, sub_self, abs_zero]
      exact hD0
  have hsum_le :
      |∑ i ∈ E, ((ν₁ i).toMeasure.real (Ri i) - (ν₂ i).toMeasure.real (Ri i))| ≤ 4 * D := by
    calc |∑ i ∈ E, ((ν₁ i).toMeasure.real (Ri i) - (ν₂ i).toMeasure.real (Ri i))|
        ≤ ∑ i ∈ E, |(ν₁ i).toMeasure.real (Ri i) - (ν₂ i).toMeasure.real (Ri i)| :=
          Finset.abs_sum_le_sum_abs _ E
      _ ≤ ∑ _i ∈ E, D := Finset.sum_le_sum hterm_le
      _ = (E.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hE_card) hD0
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Any two permutons in `PermFamily π` (`π ∈ Sym(M)`) have rectangular distance at most `4 / M`. -/
theorem rectDist_le_four_div_of_mem_permFamily {M : ℕ} [NeZero M] {π : Equiv.Perm (Fin M)}
    {μ₁ μ₂ : Permuton} (hμ₁ : μ₁ ∈ PermFamily π) (hμ₂ : μ₂ ∈ PermFamily π) :
    rectDist μ₁.toMeasure μ₂.toMeasure ≤ 4 / (M : ℝ) := by
  obtain ⟨ν₁, hν₁⟩ := hμ₁
  obtain ⟨ν₂, hν₂⟩ := hμ₂
  rw [hν₁, hν₂, show (4 : ℝ) / (M : ℝ) = 4 * 1 / (M : ℝ) by ring]
  exact rectDist_rescaledPermMeasure_le π ν₁ ν₂ zero_le_one fun _ ↦ rectDist_le_one _ _

/-- **Identity permuton approximation bound (post-Theorem 1.3 remark)**:
for every `n ≥ 1`, `D_n(Permuton.id) ≤ 4 / n` without a logarithmic factor. -/
theorem permApproxError_id_le (n : ℕ) [NeZero n] :
    permApproxError n Permuton.id ≤ 4 / (n : ℝ) :=
  (permApproxError_le Permuton.id (Equiv.refl (Fin n))).trans
    (rectDist_le_four_div_of_mem_permFamily (id_mem_permFamily_refl n)
      (empiricalPermuton_mem_permFamily (Equiv.refl (Fin n))))

private lemma toMeasure_empiricalPermuton_eq_rescaled_indep {M : ℕ} [NeZero M]
    (π : Equiv.Perm (Fin M)) :
    (empiricalPermuton π).toMeasure = rescaledPermMeasure π (fun _ ↦ Permuton.indep) := by
  have _ : NeZero (M * 1) := ⟨Nat.mul_ne_zero (NeZero.ne M) one_ne_zero⟩
  have hinf := congrArg Permuton.toMeasure
    (empiricalPermuton_permInflation π (1 : Equiv.Perm (Fin 1)))
  rw [toMeasure_rescaledPermuton, empiricalPermuton_one] at hinf
  rw [← hinf, toMeasure_empiricalPermuton, toMeasure_empiricalPermuton,
    empiricalPermutonMeasure_def, empiricalPermutonMeasure_def]
  let e : Fin M ≃ Fin (M * 1) :=
    (Equiv.prodUnique (Fin M) (Fin 1)).symm.trans finProdFinEquiv
  rw [← e.sum_comp]
  have hM1 : ((M * 1 : ℕ) : ℝ) = (M : ℝ) := by simp
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_eq : e i = finProdFinEquiv (i, (0 : Fin 1)) := rfl
  have hpi_eq : permInflation π (1 : Equiv.Perm (Fin 1)) (e i) =
      finProdFinEquiv (π i, (0 : Fin 1)) := by
    rw [he_eq, permInflation_apply_finProdFinEquiv]; rfl
  have hcell : empiricalCell (M * 1) (e i) (permInflation π (1 : Equiv.Perm (Fin 1)) (e i)) =
      empiricalCell M i (π i) := by
    rw [hpi_eq, he_eq, empiricalCell_def, empiricalCell_def]
    have hval : ∀ u : Fin M, ((finProdFinEquiv (u, (0 : Fin 1)) : Fin (M * 1)) : ℝ) = (u : ℝ) :=
      fun u ↦ by change (((0 : Fin 1).1 + 1 * u.1 : ℕ) : ℝ) = (u : ℝ); simp
    rw [hval i, hval (π i), hM1]
  rw [hcell, hM1]

/-- **One-step uniform inflation rectangle distance bound (Claim 5.3 step bound)**:
for `π ∈ Sym(M)` and `τ ∈ Sym(n)` (`M, n ≥ 1`),
`d_□(π̂, π[τ, …, τ]̂) ≤ 4 * d_□(λ, τ̂) / M`. -/
theorem rectDist_empiricalPermuton_permInflation_le {M n : ℕ} [NeZero M] [NeZero n]
    (π : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin n)) :
    let _ : NeZero (M * n) := ⟨Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne n)⟩
    rectDist (empiricalPermuton π).toMeasure (empiricalPermuton (permInflation π τ)).toMeasure ≤
      4 * rectDist unitSquareMeasure (empiricalPermuton τ).toMeasure / (M : ℝ) := by
  intro _
  rw [toMeasure_empiricalPermuton_eq_rescaled_indep π,
    empiricalPermuton_permInflation π τ, toMeasure_rescaledPermuton]
  refine rectDist_rescaledPermMeasure_le π _ _ (rectDist_nonneg _ _) fun _ ↦ ?_
  rw [← unitSquareMeasure_eq_indep]

private lemma permuton_null_frontier_rect (μ : Permuton) (a b c d : ℝ) :
    μ.toMeasure (frontier (Set.Icc a b ×ˢ Set.Icc c d)) = 0 := by
  have hfr_Icc : ∀ u v : ℝ, frontier (Set.Icc u v) ⊆ ({u} ∪ {v}) := fun u v x hx ↦ by
    have hx_cl : x ∈ Set.Icc u v := by have h := hx.1; rwa [isClosed_Icc.closure_eq] at h
    have hx_not_int : x ∉ Set.Ioo u v :=
      fun h ↦ hx.2 (interior_maximal Set.Ioo_subset_Icc_self isOpen_Ioo h)
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_not_int
    exact hx_not_int.imp (fun hle ↦ le_antisymm hle hx_cl.1) (fun hge ↦ le_antisymm hx_cl.2 hge)
  have hsub : frontier (Set.Icc a b ×ˢ Set.Icc c d) ⊆
      ((Prod.fst ⁻¹' ({a} ∪ {b})) ∪ (Prod.snd ⁻¹' ({c} ∪ {d}))) := by
    rw [frontier_prod_eq]
    rintro ⟨x, y⟩ (⟨_, hy⟩ | ⟨hx, _⟩)
    · exact Or.inr (hfr_Icc c d hy)
    · exact Or.inl (hfr_Icc a b hx)
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  have hfst_pair : μ.toMeasure (Prod.fst ⁻¹' ({a} ∪ {b})) = 0 := by
    have h := Measure.map_apply measurable_fst
      ((measurableSet_singleton a).union (measurableSet_singleton b)) (μ := μ.toMeasure)
    change μ.toMeasure.fst ({a} ∪ {b}) = μ.toMeasure (Prod.fst ⁻¹' ({a} ∪ {b})) at h
    rw [← h, measure_union_null_iff]
    exact ⟨measure_singleton a, measure_singleton b⟩
  have hsnd_pair : μ.toMeasure (Prod.snd ⁻¹' ({c} ∪ {d})) = 0 := by
    have h := Measure.map_apply measurable_snd
      ((measurableSet_singleton c).union (measurableSet_singleton d)) (μ := μ.toMeasure)
    change μ.toMeasure.snd ({c} ∪ {d}) = μ.toMeasure (Prod.snd ⁻¹' ({c} ∪ {d})) at h
    rw [← h, measure_union_null_iff]
    exact ⟨measure_singleton c, measure_singleton d⟩
  exact ⟨hfst_pair, hsnd_pair⟩

private lemma tendsto_permuton_measureReal_rect {ι : Type*} {L : Filter ι}
    {μs : ι → Permuton} {μ : Permuton} (hlim : Tendsto μs L (𝓝 μ)) (a b c d : ℝ) :
    Tendsto (fun i ↦ (μs i).toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d)) L
      (𝓝 (μ.toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d))) := by
  let R := Set.Icc a b ×ˢ Set.Icc c d
  have hprob : Tendsto (fun i ↦ (μs i).toProbMeasure) L (𝓝 μ.toProbMeasure) :=
    (Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ).comp hlim
  have hfr : (μ.toProbMeasure : Measure (ℝ × ℝ)) (frontier R) = 0 := by
    rw [Permuton.toMeasure_toProbMeasure]
    exact permuton_null_frontier_rect μ a b c d
  have hmeas_tend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprob hfr
  simp only [Permuton.toMeasure_toProbMeasure] at hmeas_tend
  have htoReal : Tendsto (fun i ↦ ((μs i).toMeasure R).toReal) L (𝓝 (μ.toMeasure R).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ.toMeasure R)).tendsto.comp hmeas_tend
  simpa only [measureReal_def] using htoReal

private def iterStepPermuton (ns : ℕ → ℕ) (hns : ∀ k, 1 ≤ ns k)
    (τ : ∀ m : ℕ, Equiv.Perm (Fin (ns m))) (m : ℕ) : Permuton :=
  @empiricalPermuton (gridMeshProd ns m) (neZero_gridMeshProd hns m) (iteratedInflation ns τ m)

private lemma rectDist_iteratedInflation_limit_le_tsum {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ m : ℕ, Equiv.Perm (Fin (ns m))) (k : ℕ)
    {d : ℕ → ℝ} (hd_sum : Summable d)
    (hd : ∀ m : ℕ,
      rectDist (iterStepPermuton ns (one_le_ns_of_strictMono hns_mono hns0) τ (k + m)).toMeasure
        (iterStepPermuton ns (one_le_ns_of_strictMono hns_mono hns0) τ (k + m + 1)).toMeasure ≤
        d m) :
    let hns := one_le_ns_of_strictMono hns_mono hns0
    let hmp := measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
    rectDist (Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp).toMeasure
        (iterStepPermuton ns hns τ k).toMeasure ≤
      ∑' m : ℕ, d m := by
  let hns := one_le_ns_of_strictMono hns_mono hns0
  let hmp := measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
  let μ_f := Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp
  let μs : ℕ → Permuton := iterStepPermuton ns hns τ
  obtain ⟨a, ha, b, hb, c, hc, d', hd', hab, hcd, hmax⟩ := exists_rect_eq_rectDist μ_f (μs k)
  change rectDist μ_f.toMeasure (μs k).toMeasure ≤ ∑' m : ℕ, d m
  rw [← hmax]
  let R := Set.Icc a b ×ˢ Set.Icc c d'
  have htele : ∀ K : ℕ,
      |(μs (k + K)).toMeasure.real R - (μs k).toMeasure.real R| ≤
        ∑ m ∈ Finset.range K, d m := by
    intro K
    induction K with
    | zero => simp [R]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc k K 1]
      have hstep : |(μs (k + K + 1)).toMeasure.real R - (μs (k + K)).toMeasure.real R| ≤ d K := by
        rw [abs_sub_comm]
        exact (abs_measureReal_rect_sub_le_rectDist _ _ ha hb hc hd' hab hcd).trans (hd K)
      have htri := abs_add_le
        ((μs (k + K)).toMeasure.real R - (μs k).toMeasure.real R)
        ((μs (k + K + 1)).toMeasure.real R - (μs (k + K)).toMeasure.real R)
      have hadd : ((μs (k + K)).toMeasure.real R - (μs k).toMeasure.real R) +
          ((μs (k + K + 1)).toMeasure.real R - (μs (k + K)).toMeasure.real R) =
          (μs (k + K + 1)).toMeasure.real R - (μs k).toMeasure.real R := by ring
      rw [hadd] at htri
      linarith only [htri, ih, hstep]
  have hshift : Tendsto (fun K : ℕ ↦ k + K) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab' ↦ Nat.add_le_add_left hab' k)
      fun b' ↦ ⟨b', Nat.le_add_left b' k⟩
  have hweak : Tendsto (fun K : ℕ ↦ μs (k + K)) atTop (𝓝 μ_f) :=
    (tendsto_empiricalPermuton_iteratedInflation hns_mono hns0 τ).comp hshift
  have hrect_lim : Tendsto (fun K : ℕ ↦
      |(μs (k + K)).toMeasure.real R - (μs k).toMeasure.real R|) atTop
      (𝓝 |μ_f.toMeasure.real R - (μs k).toMeasure.real R|) :=
    ((tendsto_permuton_measureReal_rect hweak a b c d').sub_const _).abs
  exact le_of_tendsto_of_tendsto hrect_lim hd_sum.hasSum.tendsto_sum_nat
    (Eventually.of_forall htele)

/-- **Tail series rectangle distance bound for iterated permutation inflations**:
for `StrictMono ns`, `2 ≤ ns 0`, and any inflation sequence `τ`, if the one-step rectangular
distances from level `k` onward are summable, then `d_□(μ_f, π̂_k)` is bounded by their series sum.
-/
theorem rectDist_iteratedInflation_limit_le {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    (τ : ∀ m : ℕ, Equiv.Perm (Fin (ns m))) (k : ℕ)
    (hsum : Summable fun m : ℕ ↦
      let hns := one_le_ns_of_strictMono hns_mono hns0
      let _ : NeZero (gridMeshProd ns (k + m)) := neZero_gridMeshProd hns (k + m)
      let _ : NeZero (gridMeshProd ns (k + m + 1)) := neZero_gridMeshProd hns (k + m + 1)
      rectDist (empiricalPermuton (iteratedInflation ns τ (k + m))).toMeasure
        (empiricalPermuton (iteratedInflation ns τ (k + m + 1))).toMeasure) :
    let hns := one_le_ns_of_strictMono hns_mono hns0
    let hmp := measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
    let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
    rectDist (Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp).toMeasure
        (empiricalPermuton (iteratedInflation ns τ k)).toMeasure ≤
      ∑' m : ℕ,
        let _ : NeZero (gridMeshProd ns (k + m)) := neZero_gridMeshProd hns (k + m)
        let _ : NeZero (gridMeshProd ns (k + m + 1)) := neZero_gridMeshProd hns (k + m + 1)
        rectDist (empiricalPermuton (iteratedInflation ns τ (k + m))).toMeasure
          (empiricalPermuton (iteratedInflation ns τ (k + m + 1))).toMeasure :=
  rectDist_iteratedInflation_limit_le_tsum hns_mono hns0 τ k hsum fun _ ↦ le_rfl

/-! ### 2. Halton Permutation Regularization and Claim 5.3 -/

private lemma card_filter_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] [DecidablePred fun a ↦ p (e a)] :
    (Finset.univ.filter fun a ↦ p (e a)).card = (Finset.univ.filter p).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)

private lemma card_filter_and_sub_le_of_imp {n : ℕ} (A B Q : Fin n → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred Q]
    (himp : ∀ i : Fin n, A i → B i) :
    |((Finset.univ.filter fun i ↦ A i ∧ Q i).card : ℝ) -
        ((Finset.univ.filter fun i ↦ B i ∧ Q i).card : ℝ)| ≤
      |((Finset.univ.filter A).card : ℝ) - ((Finset.univ.filter B).card : ℝ)| := by
  let sA := Finset.univ.filter A
  let sB := Finset.univ.filter B
  let sAQ := Finset.univ.filter fun i ↦ A i ∧ Q i
  let sBQ := Finset.univ.filter fun i ↦ B i ∧ Q i
  have hsub1 : sA ⊆ sB := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, himp i (Finset.mem_filter.mp hi).2⟩
  have hsub2 : sAQ ⊆ sBQ := fun i hi ↦ by
    obtain ⟨_, hAi, hQi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, himp i hAi, hQi⟩
  have hsdiff_sub : sBQ \ sAQ ⊆ sB \ sA := fun i hi ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ i, hi.1.2.1⟩, fun ⟨_, hAi⟩ ↦ hi.2 ⟨Finset.mem_univ i, hAi, hi.1.2.2⟩⟩
  have hcard_le : (sBQ \ sAQ).card ≤ (sB \ sA).card := Finset.card_le_card hsdiff_sub
  have heq1 := Finset.card_sdiff_add_card_eq_card hsub2
  have heq2 := Finset.card_sdiff_add_card_eq_card hsub1
  have hr1 : (sAQ.card : ℝ) ≤ (sBQ.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub2
  have hr2 : (sA.card : ℝ) ≤ (sB.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub1
  have hr_diff : (sBQ.card : ℝ) - (sAQ.card : ℝ) ≤ (sB.card : ℝ) - (sA.card : ℝ) := by
    have : sBQ.card - sAQ.card ≤ sB.card - sA.card := by omega
    rw [← Nat.cast_sub (Finset.card_le_card hsub2), ← Nat.cast_sub (Finset.card_le_card hsub1)]
    exact_mod_cast this
  rw [abs_sub_comm (sAQ.card : ℝ), abs_sub_comm (sA.card : ℝ),
    abs_of_nonneg (sub_nonneg.mpr hr1), abs_of_nonneg (sub_nonneg.mpr hr2)]
  exact hr_diff

private lemma abs_card_filter_and_sub_le_of_downward {n : ℕ} (A B Q : Fin n → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred Q]
    (hA : ∀ ⦃i j : Fin n⦄, i ≤ j → A j → A i)
    (hB : ∀ ⦃i j : Fin n⦄, i ≤ j → B j → B i) :
    |((Finset.univ.filter fun i ↦ A i ∧ Q i).card : ℝ) -
        ((Finset.univ.filter fun i ↦ B i ∧ Q i).card : ℝ)| ≤
      |((Finset.univ.filter A).card : ℝ) - ((Finset.univ.filter B).card : ℝ)| := by
  by_cases himp : ∀ i : Fin n, A i → B i
  · exact card_filter_and_sub_le_of_imp A B Q himp
  · push Not at himp
    obtain ⟨i₀, hAi₀, hnBi₀⟩ := himp
    have himp' : ∀ j : Fin n, B j → A j := fun j hBj ↦
      (le_total j i₀).elim (fun hle ↦ hA hle hAi₀) (fun hge ↦ (hnBi₀ (hB hge hBj)).elim)
    rw [abs_sub_comm, abs_sub_comm ((Finset.univ.filter A).card : ℝ)]
    exact card_filter_and_sub_le_of_imp B A Q himp'

private lemma card_grid_le_sub_mul_abs {n : ℕ} [NeZero n] {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |(((Finset.univ.filter fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ z).card : ℝ) / (n : ℝ)) -
        z| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let m : ℕ := ⌊(n : ℝ) * z⌋₊
  have hm_le_n : m ≤ n := Nat.floor_le_of_le (by nlinarith [hz.2, hn_pos] : (n : ℝ) * z ≤ (n : ℝ))
  have hfilter_eq : (Finset.univ.filter fun j : Fin n ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ z) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 < m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_le_iff₀ hn_pos, mul_comm z]
    constructor
    · intro h
      have hle : j.1 + 1 ≤ m := Nat.le_floor (by push_cast; exact h)
      omega
    · intro hlt
      have hcast : ((j.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hlt : j.1 + 1 ≤ m)
      have hfl : (m : ℝ) ≤ (n : ℝ) * z := Nat.floor_le (mul_nonneg hn_pos.le hz.1)
      push_cast at hcast; linarith
  have hcard_m : (Finset.univ.filter fun j : Fin n ↦ j.1 < m).card = m := by
    let emb : Fin m ↪ Fin n := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.isLt hm_le_n⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have himg : Finset.univ.map emb = Finset.univ.filter (fun j : Fin n ↦ j.1 < m) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩⟩
    rw [← himg, Finset.card_map, Finset.card_fin]
  rw [hfilter_eq, hcard_m]
  have hfl_le : (m : ℝ) ≤ (n : ℝ) * z := Nat.floor_le (mul_nonneg hn_pos.le hz.1)
  have hlt_fl : (n : ℝ) * z < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff : |(m : ℝ) - (n : ℝ) * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : (m : ℝ) / (n : ℝ) - z = ((m : ℝ) - (n : ℝ) * z) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hdiff hn_pos.le

private lemma unitSquareMeasure_real_Icc_zero {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    unitSquareMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y) = x * y := by
  have h01 : ∀ {w : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 →
      (unitUniformMeasure (Set.Icc 0 w)).toReal = w := fun {w} hw ↦ by
    rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hw.2), Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hw.1]
  rw [measureReal_def, unitSquareMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
    h01 hx, h01 hy]

private lemma starDist_le_of_forall_Icc {μ ν : Measure (ℝ × ℝ)} {B : ℝ}
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |μ.real (Set.Icc 0 x ×ˢ Set.Icc 0 y) - ν.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)| ≤ B) :
    starDist μ ν ≤ B := by
  rw [starDist_def]
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hbound x hx y hy

private lemma starDist_permPointMeasure_inducedPerm_le {n : ℕ} [NeZero n]
    {P : Fin n → ℝ × ℝ} (hP : ∀ i, P i ∈ unitSquare) :
    starDist (permPointMeasure (inducedPermOfPoints P)) unitSquareMeasure ≤
      4 * starDist (pointConfigMeasure P) unitSquareMeasure + 3 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let P_h : Fin n → ℝ × ℝ := fun j ↦ (((j : ℝ) + 1) / (n : ℝ), (P (xOrderPerm P j)).2)
  have hPh_mem : ∀ j : Fin n, P_h j ∈ unitSquare := fun j ↦ by
    have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    exact ⟨⟨div_nonneg (by positivity) hn_pos.le, (div_le_one hn_pos).mpr hj_le⟩,
      (hP (xOrderPerm P j)).2⟩
  have hstep1 : starDist (pointConfigMeasure P_h) (pointConfigMeasure P) ≤
      starDist (pointConfigMeasure P) unitSquareMeasure + 1 / (n : ℝ) := by
    refine starDist_le_of_forall_Icc fun x hx y _ ↦ ?_
    let R := Set.Icc 0 x ×ˢ Set.Icc 0 y
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    rw [pointConfigMeasure_real_apply P_h hR_meas, pointConfigMeasure_real_apply P hR_meas]
    let A : Fin n → Prop := fun j ↦ (P (xOrderPerm P j)).1 ≤ x
    let B : Fin n → Prop := fun j ↦ ((j : ℝ) + 1) / (n : ℝ) ≤ x
    let Q : Fin n → Prop := fun j ↦ (P (xOrderPerm P j)).2 ≤ y
    have hP_card : (Finset.univ.filter fun i : Fin n ↦ P i ∈ R).card =
        (Finset.univ.filter fun j : Fin n ↦ A j ∧ Q j).card := by
      rw [← card_filter_comp_perm (xOrderPerm P) (fun i ↦ P i ∈ R)]
      refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      have hp := hP (xOrderPerm P j)
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hp.1.1, h1⟩, ⟨hp.2.1, h2⟩⟩⟩
    have hPh_card : (Finset.univ.filter fun j : Fin n ↦ P_h j ∈ R).card =
        (Finset.univ.filter fun j : Fin n ↦ B j ∧ Q j).card := by
      refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      have hp := hPh_mem j
      exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hp.1.1, h1⟩, ⟨hp.2.1, h2⟩⟩⟩
    rw [hPh_card, hP_card, ← sub_div, abs_div, abs_of_pos hn_pos, abs_sub_comm]
    have hdownA : ∀ ⦃i j : Fin n⦄, i ≤ j → A j → A i :=
      fun _ _ hij hAj ↦ (monotone_fst_comp_xOrderPerm P hij).trans hAj
    have hdownB : ∀ ⦃i j : Fin n⦄, i ≤ j → B j → B i := fun i j hij hBj ↦ by
      have hij_r : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans hBj
    have habs_le := div_le_div_of_nonneg_right
      (abs_card_filter_and_sub_le_of_downward A B Q hdownA hdownB) hn_pos.le
    have hA_full : ((Finset.univ.filter A).card : ℝ) / (n : ℝ) =
        (pointConfigMeasure P).real (Set.Icc 0 x ×ˢ Set.Icc 0 1) := by
      rw [pointConfigMeasure_real_apply P (measurableSet_Icc.prod measurableSet_Icc)]
      congr 2
      rw [← card_filter_comp_perm (xOrderPerm P) (fun i ↦ P i ∈ Set.Icc 0 x ×ˢ Set.Icc 0 1)]
      refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
      have hp := hP (xOrderPerm P j)
      exact ⟨fun h ↦ ⟨⟨hp.1.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩
    have hA_x : |(((Finset.univ.filter A).card : ℝ) / (n : ℝ)) - x| ≤
        starDist (pointConfigMeasure P) unitSquareMeasure := by
      have h := abs_measureReal_Icc_zero_sub_le_starDist (pointConfigMeasure P) unitSquareMeasure
        hx ⟨zero_le_one, le_rfl⟩
      rwa [unitSquareMeasure_real_Icc_zero hx ⟨zero_le_one, le_rfl⟩, mul_one, ← hA_full] at h
    have hB_x := card_grid_le_sub_mul_abs (n := n) hx
    have htri := abs_add_le
      ((((Finset.univ.filter A).card : ℝ) / (n : ℝ)) - x)
      (x - (((Finset.univ.filter B).card : ℝ) / (n : ℝ)))
    rw [sub_add_sub_cancel, ← sub_div, abs_div, abs_of_pos hn_pos, abs_sub_comm x] at htri
    exact habs_le.trans (htri.trans (add_le_add hA_x hB_x))
  have hPh_star : starDist (pointConfigMeasure P_h) unitSquareMeasure ≤
      2 * starDist (pointConfigMeasure P) unitSquareMeasure + 1 / (n : ℝ) := by
    have htri := starDist_triangle (pointConfigMeasure P_h) (pointConfigMeasure P)
      unitSquareMeasure
    linarith only [htri, hstep1]
  let σ : Equiv.Perm (Fin n) := yOrderPerm (P ∘ xOrderPerm P)
  have hstep2 : starDist (permPointMeasure (inducedPermOfPoints P)) (pointConfigMeasure P_h) ≤
      starDist (pointConfigMeasure P_h) unitSquareMeasure + 1 / (n : ℝ) := by
    refine starDist_le_of_forall_Icc fun x _ y hy ↦ ?_
    let R := Set.Icc 0 x ×ˢ Set.Icc 0 y
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    rw [permPointMeasure_def, pointConfigMeasure_real_apply _ hR_meas,
      pointConfigMeasure_real_apply P_h hR_meas]
    let A' : Fin n → Prop := fun k ↦ (P (xOrderPerm P (σ k))).2 ≤ y
    let B' : Fin n → Prop := fun k ↦ ((k : ℝ) + 1) / (n : ℝ) ≤ y
    let Q' : Fin n → Prop := fun k ↦ (((σ k : ℕ) : ℝ) + 1) / (n : ℝ) ≤ x
    have hPh_card : (Finset.univ.filter fun j : Fin n ↦ P_h j ∈ R).card =
        (Finset.univ.filter fun k : Fin n ↦ A' k ∧ Q' k).card := by
      rw [← card_filter_comp_perm σ (fun j ↦ P_h j ∈ R)]
      refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
      have hp := hPh_mem (σ k)
      exact ⟨fun h ↦ ⟨h.2.2, h.1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hp.1.1, h2⟩, ⟨hp.2.1, h1⟩⟩⟩
    have hperm_card :
        (Finset.univ.filter fun j : Fin n ↦ permPointConfig (inducedPermOfPoints P) j ∈ R).card =
          (Finset.univ.filter fun k : Fin n ↦ B' k ∧ Q' k).card := by
      rw [← card_filter_comp_perm σ (fun j ↦ permPointConfig (inducedPermOfPoints P) j ∈ R)]
      refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
      have hp := permPointConfig_mem_unitSquare (inducedPermOfPoints P) (σ k)
      have hπσ : inducedPermOfPoints P (σ k) = k := by
        rw [inducedPermOfPoints_def]; exact σ.symm_apply_apply k
      change (((((σ k : ℕ) : ℝ) + 1) / (n : ℝ) ∈ Set.Icc 0 x) ∧
        ((((inducedPermOfPoints P (σ k) : ℕ) : ℝ) + 1) / (n : ℝ) ∈ Set.Icc 0 y)) ↔ B' k ∧ Q' k
      have hp1 : 0 ≤ (((σ k : ℕ) : ℝ) + 1) / (n : ℝ) := hp.1.1
      have hp2 : 0 ≤ (((k : ℕ) : ℝ) + 1) / (n : ℝ) := by positivity
      rw [hπσ]
      exact ⟨fun h ↦ ⟨h.2.2, h.1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hp1, h2⟩, ⟨hp2, h1⟩⟩⟩
    rw [hperm_card, hPh_card, ← sub_div, abs_div, abs_of_pos hn_pos, abs_sub_comm]
    have hdownA' : ∀ ⦃i j : Fin n⦄, i ≤ j → A' j → A' i :=
      fun _ _ hij hAj ↦ (monotone_snd_comp_yOrderPerm (P ∘ xOrderPerm P) hij).trans hAj
    have hdownB' : ∀ ⦃i j : Fin n⦄, i ≤ j → B' j → B' i := fun i j hij hBj ↦ by
      have hij_r : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans hBj
    have habs_le := div_le_div_of_nonneg_right
      (abs_card_filter_and_sub_le_of_downward A' B' Q' hdownA' hdownB') hn_pos.le
    have hA'_full : ((Finset.univ.filter A').card : ℝ) / (n : ℝ) =
        (pointConfigMeasure P_h).real (Set.Icc 0 1 ×ˢ Set.Icc 0 y) := by
      rw [pointConfigMeasure_real_apply P_h (measurableSet_Icc.prod measurableSet_Icc)]
      congr 2
      rw [← card_filter_comp_perm σ (fun j ↦ P_h j ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 y)]
      refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ ?_)
      have hp := hPh_mem (σ k)
      exact ⟨fun h ↦ ⟨hp.1, ⟨hp.2.1, h⟩⟩, fun h ↦ h.2.2⟩
    have hA'_y : |(((Finset.univ.filter A').card : ℝ) / (n : ℝ)) - y| ≤
        starDist (pointConfigMeasure P_h) unitSquareMeasure := by
      have h := abs_measureReal_Icc_zero_sub_le_starDist (pointConfigMeasure P_h) unitSquareMeasure
        ⟨zero_le_one, le_rfl⟩ hy
      rwa [unitSquareMeasure_real_Icc_zero ⟨zero_le_one, le_rfl⟩ hy, one_mul, ← hA'_full] at h
    have hB'_y := card_grid_le_sub_mul_abs (n := n) hy
    have htri := abs_add_le
      ((((Finset.univ.filter A').card : ℝ) / (n : ℝ)) - y)
      (y - (((Finset.univ.filter B').card : ℝ) / (n : ℝ)))
    rw [sub_add_sub_cancel, ← sub_div, abs_div, abs_of_pos hn_pos, abs_sub_comm y] at htri
    exact habs_le.trans (htri.trans (add_le_add hA'_y hB'_y))
  have htri_final := starDist_triangle (permPointMeasure (inducedPermOfPoints P))
    (pointConfigMeasure P_h) unitSquareMeasure
  have h13 : (1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
  linarith only [htri_final, hstep2, hPh_star, h13]

private lemma starDist_permPointMeasure_empiricalPermuton_le {n : ℕ} [NeZero n]
    (τ : Equiv.Perm (Fin n)) :
    starDist (permPointMeasure τ) (empiricalPermuton τ).toMeasure ≤ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine starDist_le_of_forall_Icc fun x _ y _ ↦ ?_
  let R := Set.Icc 0 x ×ˢ Set.Icc 0 y
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  rw [permPointMeasure_def, pointConfigMeasure_real_apply _ hR_meas,
    toMeasure_empiricalPermuton_eq_rescaled_indep τ, rescaledPermMeasure_real_rect]
  let ind : Fin n → ℝ := fun i ↦
    if (i : ℝ) + 1 ≤ (n : ℝ) * x ∧ ((τ i : ℕ) : ℝ) + 1 ≤ (n : ℝ) * y then 1 else 0
  have hcard_eq : ((Finset.univ.filter fun i : Fin n ↦ permPointConfig τ i ∈ R).card : ℝ) =
      ∑ i : Fin n, ind i := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : permPointConfig τ i ∈ R ↔
        (i : ℝ) + 1 ≤ (n : ℝ) * x ∧ ((τ i : ℕ) : ℝ) + 1 ≤ (n : ℝ) * y := by
      simp only [R, permPointConfig_def, Set.mem_prod, Set.mem_Icc, div_le_iff₀ hn_pos]
      have h1 : 0 ≤ ((i : ℝ) + 1) / (n : ℝ) := by positivity
      have h2 : 0 ≤ (((τ i : ℕ) : ℝ) + 1) / (n : ℝ) := by positivity
      exact ⟨fun ⟨⟨_, hx'⟩, ⟨_, hy'⟩⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hx', hy'⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩⟩
    dsimp [ind]
    by_cases hmem : permPointConfig τ i ∈ R
    · have hmem' := hiff.mp hmem
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, Nat.cast_one,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hmem' hnot]
    · have hmem' : ¬ ((i : ℝ) + 1 ≤ (n : ℝ) * x ∧ ((τ i : ℕ) : ℝ) + 1 ≤ (n : ℝ) * y) :=
        fun h ↦ hmem (hiff.mpr h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, Nat.cast_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmem']
  let cont : Fin n → ℝ := fun i ↦
    Permuton.indep.toMeasure.real
      (Set.Icc (max ((n : ℝ) * 0 - (i : ℝ)) 0) (min ((n : ℝ) * x - (i : ℝ)) 1) ×ˢ
        Set.Icc (max ((n : ℝ) * 0 - ((τ i : ℕ) : ℝ)) 0)
          (min ((n : ℝ) * y - ((τ i : ℕ) : ℝ)) 1))
  rw [hcard_eq, div_eq_inv_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    ← Finset.sum_sub_distrib]
  let Ex : Finset (Fin n) := Finset.univ.filter fun i ↦
    (i : ℝ) < (n : ℝ) * x ∧ (n : ℝ) * x < (i : ℝ) + 1
  let Ey : Finset (Fin n) := Finset.univ.filter fun i ↦
    ((τ i : ℕ) : ℝ) < (n : ℝ) * y ∧ (n : ℝ) * y < ((τ i : ℕ) : ℝ) + 1
  have hEx : Ex.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hn1 : i₁.1 < i₂.1 + 1 := by exact_mod_cast (by linarith : (i₁ : ℝ) < (i₂ : ℝ) + 1)
    have hn2 : i₂.1 < i₁.1 + 1 := by exact_mod_cast (by linarith : (i₂ : ℝ) < (i₁ : ℝ) + 1)
    exact Fin.ext (by omega)
  have hEy : Ey.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hn1 : (τ i₁).1 < (τ i₂).1 + 1 := by
      exact_mod_cast (by linarith : ((τ i₁ : ℕ) : ℝ) < ((τ i₂ : ℕ) : ℝ) + 1)
    have hn2 : (τ i₂).1 < (τ i₁).1 + 1 := by
      exact_mod_cast (by linarith : ((τ i₂ : ℕ) : ℝ) < ((τ i₁ : ℕ) : ℝ) + 1)
    exact τ.injective (Fin.ext (by omega))
  have hzero_off : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ Ex ∪ Ey → ind i - cont i = 0 := by
    intro i _ hnot
    rw [Finset.mem_union, not_or] at hnot
    have hnx : ¬ ((i : ℝ) < (n : ℝ) * x ∧ (n : ℝ) * x < (i : ℝ) + 1) :=
      fun h ↦ hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hny : ¬ (((τ i : ℕ) : ℝ) < (n : ℝ) * y ∧ (n : ℝ) * y < ((τ i : ℕ) : ℝ) + 1) :=
      fun h ↦ hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hmax1 : max ((n : ℝ) * 0 - (i : ℝ)) 0 = 0 := max_eq_right (by simp)
    have hmax2 : max ((n : ℝ) * 0 - ((τ i : ℕ) : ℝ)) 0 = 0 := max_eq_right (by simp)
    rcases le_or_gt ((n : ℝ) * x) (i : ℝ) with hle_x | hgt_x
    · have hind0 : ind i = 0 := by
        dsimp [ind]; exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ by linarith
      have hcont0 : cont i = 0 := by
        dsimp [cont]; rw [hmax1, hmax2]
        rcases lt_or_eq_of_le (by linarith : (n : ℝ) * x - (i : ℝ) ≤ 0) with hneg | hzero
        · rw [min_eq_left (hneg.le.trans zero_le_one), Set.Icc_eq_empty_of_lt hneg,
            Set.empty_prod, measureReal_empty]
        · rw [hzero, min_eq_left zero_le_one]
          refine le_antisymm ?_ measureReal_nonneg
          calc Permuton.indep.toMeasure.real
                (Set.Icc 0 0 ×ˢ Set.Icc 0 (min ((n : ℝ) * y - ((τ i : ℕ) : ℝ)) 1))
              ≤ Permuton.indep.toMeasure.real (Set.Icc 0 0 ×ˢ Set.Icc 0 1) := by
                by_cases hvy : 0 ≤ min ((n : ℝ) * y - ((τ i : ℕ) : ℝ)) 1
                · exact measureReal_mono (Set.prod_mono Subset.rfl
                    (Set.Icc_subset_Icc le_rfl (min_le_right _ _)))
                · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hvy), Set.prod_empty, measureReal_empty]
                  exact measureReal_nonneg
            _ = 0 - 0 := Permuton.indep.isPermuton.measureReal_Icc_prod_Icc_fst
                le_rfl le_rfl zero_le_one
            _ = 0 := sub_self 0
      rw [hind0, hcont0, sub_self]
    · have hx_ge1 : (i : ℝ) + 1 ≤ (n : ℝ) * x := not_lt.mp fun hlt ↦ hnx ⟨hgt_x, hlt⟩
      rcases le_or_gt ((n : ℝ) * y) ((τ i : ℕ) : ℝ) with hle_y | hgt_y
      · have hind0 : ind i = 0 := by
          dsimp [ind]; exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ by linarith
        have hcont0 : cont i = 0 := by
          dsimp [cont]; rw [hmax1, hmax2]
          rcases lt_or_eq_of_le (by linarith : (n : ℝ) * y - ((τ i : ℕ) : ℝ) ≤ 0) with hneg | hzero
          · rw [min_eq_left (hneg.le.trans zero_le_one), Set.Icc_eq_empty_of_lt hneg,
              Set.prod_empty, measureReal_empty]
          · rw [hzero, min_eq_left zero_le_one]
            refine le_antisymm ?_ measureReal_nonneg
            calc Permuton.indep.toMeasure.real
                  (Set.Icc 0 (min ((n : ℝ) * x - (i : ℝ)) 1) ×ˢ Set.Icc 0 0)
                ≤ Permuton.indep.toMeasure.real (Set.Icc 0 1 ×ˢ Set.Icc 0 0) :=
                  measureReal_mono (Set.prod_mono
                    (Set.Icc_subset_Icc le_rfl (min_le_right _ _)) Subset.rfl)
              _ = 0 - 0 := Permuton.indep.isPermuton.measureReal_Icc_prod_Icc_snd
                  le_rfl le_rfl zero_le_one
              _ = 0 := sub_self 0
        rw [hind0, hcont0, sub_self]
      · have hy_ge1 : ((τ i : ℕ) : ℝ) + 1 ≤ (n : ℝ) * y := not_lt.mp fun hlt ↦ hny ⟨hgt_y, hlt⟩
        have hind1 : ind i = 1 := by
          dsimp [ind]; exact ite_eq_left_iff.mpr fun hnot' ↦ (hnot' ⟨hx_ge1, hy_ge1⟩).elim
        have hcont1 : cont i = 1 := by
          dsimp [cont]
          rw [hmax1, hmax2, min_eq_right (by linarith), min_eq_right (by linarith),
            Permuton.indep.isPermuton.measureReal_Icc_prod_Icc_fst le_rfl zero_le_one le_rfl,
            sub_zero]
        rw [hind1, hcont1, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ (Ex ∪ Ey)) hzero_off]
  have hterm_le1 : ∀ i ∈ Ex ∪ Ey, |ind i - cont i| ≤ 1 := fun i _ ↦ by
    have hi_mem : ind i ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [ind]; split_ifs <;> constructor <;> norm_num
    have hc_mem : cont i ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    exact abs_le.mpr ⟨by linarith [hi_mem.1, hc_mem.2], by linarith [hi_mem.2, hc_mem.1]⟩
  have hsum_le2 : |∑ i ∈ Ex ∪ Ey, (ind i - cont i)| ≤ 2 := by
    calc |∑ i ∈ Ex ∪ Ey, (ind i - cont i)|
        ≤ ∑ i ∈ Ex ∪ Ey, |ind i - cont i| := Finset.abs_sum_le_sum_abs _ (Ex ∪ Ey)
      _ ≤ ∑ _i ∈ Ex ∪ Ey, (1 : ℝ) := Finset.sum_le_sum hterm_le1
      _ = ((Ex ∪ Ey).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Ex.card + Ey.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_union_le Ex Ey
      _ ≤ 2 := by exact_mod_cast Nat.add_le_add hEx hEy
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le2 (by positivity)

/-- **Halton permutation upper bound**:
there exists `C₀ > 0` such that for every `n ≥ 2`, there exists `τ ∈ Sym(n)` with
`d_□(λ, τ̂) ≤ C₀ * log n / n`. -/
theorem exists_perm_rectDist_unitSquareMeasure_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∃ τ : Equiv.Perm (Fin n),
        rectDist unitSquareMeasure (empiricalPermuton τ).toMeasure ≤
          C₀ * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C_H, hCH_pos, hhalton⟩ := halton_starDist_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₀ : ℝ := 4 * (4 * C_H + 5 / Real.log 2)
  refine ⟨C₀, by positivity, fun n _ hn2 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨P, hP_mem, hP_star⟩ := hhalton n hn2
  let τ : Equiv.Perm (Fin n) := inducedPermOfPoints P
  refine ⟨τ, ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have h1 := starDist_permPointMeasure_inducedPerm_le hP_mem
  have h2 := starDist_permPointMeasure_empiricalPermuton_le τ
  have hstar_tau : starDist unitSquareMeasure (empiricalPermuton τ).toMeasure ≤
      (4 * C_H + 5 / Real.log 2) * Real.log (n : ℝ) / (n : ℝ) := by
    have htri : starDist unitSquareMeasure (empiricalPermuton τ).toMeasure ≤
        starDist (permPointMeasure τ) unitSquareMeasure +
          starDist (permPointMeasure τ) (empiricalPermuton τ).toMeasure := by
      calc starDist unitSquareMeasure (empiricalPermuton τ).toMeasure
          ≤ starDist unitSquareMeasure (permPointMeasure τ) +
              starDist (permPointMeasure τ) (empiricalPermuton τ).toMeasure :=
            starDist_triangle _ _ _
        _ = starDist (permPointMeasure τ) unitSquareMeasure +
              starDist (permPointMeasure τ) (empiricalPermuton τ).toMeasure := by
            rw [starDist_comm unitSquareMeasure]
    have h5 : (5 : ℝ) ≤ (5 / Real.log 2) * Real.log (n : ℝ) := by
      calc (5 : ℝ) = (5 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ 5 hlog2_pos.ne').symm
        _ ≤ (5 / Real.log 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hsum : 4 * (C_H * Real.log (n : ℝ) / (n : ℝ)) + 3 / (n : ℝ) + 2 / (n : ℝ) ≤
        (4 * C_H + 5 / Real.log 2) * Real.log (n : ℝ) / (n : ℝ) := by
      have hrew : 4 * (C_H * Real.log (n : ℝ) / (n : ℝ)) + 3 / (n : ℝ) + 2 / (n : ℝ) =
          (4 * C_H * Real.log (n : ℝ) + 5) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith only [h5]) hn_pos.le
    have h4P : 4 * starDist (pointConfigMeasure P) unitSquareMeasure ≤
        4 * (C_H * Real.log (n : ℝ) / (n : ℝ)) := by linarith only [hP_star]
    linarith only [htri, h1, h2, h4P, hsum]
  calc rectDist unitSquareMeasure (empiricalPermuton τ).toMeasure
      ≤ 4 * starDist unitSquareMeasure (empiricalPermuton τ).toMeasure :=
        rectDist_le_four_mul_starDist _ _
    _ ≤ 4 * ((4 * C_H + 5 / Real.log 2) * Real.log (n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hstar_tau (by norm_num)
    _ = C₀ * Real.log (n : ℝ) / (n : ℝ) := by dsimp [C₀]; ring

private lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma gridMeshProd_add_ge_two_pow_mul {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0) (m j : ℕ) :
    2 ^ j * gridMeshProd ns m ≤ gridMeshProd ns (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hns_ge2 : 2 ≤ ns (m + j) := hns0.trans (hns_mono.monotone (Nat.zero_le _))
    rw [← Nat.add_assoc, gridMeshProd_succ, pow_succ, mul_assoc]
    calc 2 ^ j * (2 * gridMeshProd ns m)
        = 2 * (2 ^ j * gridMeshProd ns m) := by ring
      _ ≤ 2 * gridMeshProd ns (m + j) := Nat.mul_le_mul_left 2 ih
      _ ≤ gridMeshProd ns (m + j) * ns (m + j) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ hns_ge2

/-- **Claim 5.3 (`\label{claim:fast_growth_well_approximable}`)**:
if `StrictMono ns`, `2 ≤ ns 0`, `0 < α < 1`, `β', β > 0`,
`β' * N_k ≤ N_{k+1} ^ α ≤ β * N_k` for all `k`, and `τ_k ∈ Sym(ns k)` satisfies
`d_□(λ, τ̂_k) ≤ C₀ * log (ns k) / (ns k)` for all `k`, then the iterated inflation limit `μ_f`
satisfies `d_□(μ_f, π̂_k) ≤ C * log N_k / N_k ^ (1 / α)` for all `k ≥ 1`. -/
theorem claim_fast_growth_well_approximable {ns : ℕ → ℕ}
    (hns_mono : StrictMono ns) (hns0 : 2 ≤ ns 0)
    {α β' β C₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ' : 0 < β') (hβ : 0 < β) (hC₀ : 0 < C₀)
    (hgrowth : ∀ k : ℕ,
      β' * (gridMeshProd ns k : ℝ) ≤ (gridMeshProd ns (k + 1) : ℝ) ^ α ∧
        (gridMeshProd ns (k + 1) : ℝ) ^ α ≤ β * (gridMeshProd ns k : ℝ))
    (τ : ∀ k : ℕ, Equiv.Perm (Fin (ns k)))
    (hτ : ∀ k : ℕ,
      let _ : NeZero (ns k) :=
        ⟨(lt_of_lt_of_le (by norm_num : 0 < 2)
          (hns0.trans (hns_mono.monotone (Nat.zero_le k)))).ne'⟩
      rectDist unitSquareMeasure (empiricalPermuton (τ k)).toMeasure ≤
        C₀ * Real.log (ns k : ℝ) / (ns k : ℝ)) :
    let hns := one_le_ns_of_strictMono hns_mono hns0
    let hmp := measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      let _ : NeZero (gridMeshProd ns k) := neZero_gridMeshProd hns k
      rectDist (Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp).toMeasure
          (empiricalPermuton (iteratedInflation ns τ k)).toMeasure ≤
        C * Real.log (gridMeshProd ns k : ℝ) / (gridMeshProd ns k : ℝ) ^ (1 / α) := by
  let hns := one_le_ns_of_strictMono hns_mono hns0
  let hmp := measurePreserving_iteratedInflationLimitFun hns_mono hns0 τ
  have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα0
  have h1_sub_α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hβ'_pow_pos : 0 < (β') ^ (1 / α) := Real.rpow_pos_of_pos hβ' _
  have hβ_pow_pos : 0 < β ^ (1 / α) := Real.rpow_pos_of_pos hβ _
  let K₀ : ℝ := |Real.log (β ^ (1 / α))| / Real.log 2 + 1 / α
  let C_head : ℝ := 4 * C₀ * K₀ / (β') ^ (1 / α)
  let C_tail : ℝ := 8 * C₀ / ((1 - α) * β' * (β') ^ (1 / α) * Real.log 2)
  let C : ℝ := C_head + C_tail
  have hC_pos : 0 < C := by
    have hK₀_pos : 0 < K₀ := add_pos_of_nonneg_of_pos (by positivity) h1α_pos
    dsimp [C, C_head, C_tail]; positivity
  have hstep_bound : ∀ m : ℕ,
      rectDist (iterStepPermuton ns hns τ m).toMeasure
          (iterStepPermuton ns hns τ (m + 1)).toMeasure ≤
        4 * C₀ * Real.log (ns m : ℝ) / (gridMeshProd ns (m + 1) : ℝ) := fun m ↦ by
    let _ : NeZero (gridMeshProd ns m) := neZero_gridMeshProd hns m
    let _ : NeZero (ns m) :=
      ⟨(lt_of_lt_of_le (by norm_num : 0 < 2)
        (hns0.trans (hns_mono.monotone (Nat.zero_le m)))).ne'⟩
    let _ : NeZero (gridMeshProd ns (m + 1)) := neZero_gridMeshProd hns (m + 1)
    have hNm_pos : (0 : ℝ) < (gridMeshProd ns m : ℝ) := Nat.cast_pos.mpr (gridMeshProd_pos hns m)
    have hns_pos : (0 : ℝ) < (ns m : ℝ) := Nat.cast_pos.mpr (hns m)
    have h1 := rectDist_empiricalPermuton_permInflation_le (iteratedInflation ns τ m) (τ m)
    have h2 := hτ m
    calc rectDist (iterStepPermuton ns hns τ m).toMeasure
            (iterStepPermuton ns hns τ (m + 1)).toMeasure
        ≤ 4 * rectDist unitSquareMeasure (empiricalPermuton (τ m)).toMeasure /
            (gridMeshProd ns m : ℝ) := h1
      _ ≤ 4 * (C₀ * Real.log (ns m : ℝ) / (ns m : ℝ)) / (gridMeshProd ns m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hNm_pos.le
      _ = 4 * C₀ * Real.log (ns m : ℝ) / (gridMeshProd ns (m + 1) : ℝ) := by
          rw [gridMeshProd_succ, Nat.cast_mul]; field_simp [hNm_pos.ne', hns_pos.ne']
  have hlower_pow : ∀ m : ℕ,
      (β') ^ (1 / α) * (gridMeshProd ns m : ℝ) ^ (1 / α) ≤ (gridMeshProd ns (m + 1) : ℝ) :=
    fun m ↦ by
      have hNm_nn : 0 ≤ (gridMeshProd ns m : ℝ) := Nat.cast_nonneg _
      have hNm1_nn : 0 ≤ (gridMeshProd ns (m + 1) : ℝ) := Nat.cast_nonneg _
      have h := Real.rpow_le_rpow (mul_nonneg hβ'.le hNm_nn) (hgrowth m).1 h1α_pos.le
      rwa [Real.mul_rpow hβ'.le hNm_nn, ← Real.rpow_mul hNm1_nn,
        mul_one_div_cancel hα0.ne', Real.rpow_one] at h
  have hupper_pow : ∀ m : ℕ,
      (gridMeshProd ns (m + 1) : ℝ) ≤ β ^ (1 / α) * (gridMeshProd ns m : ℝ) ^ (1 / α) :=
    fun m ↦ by
      have hNm_nn : 0 ≤ (gridMeshProd ns m : ℝ) := Nat.cast_nonneg _
      have hNm1_nn : 0 ≤ (gridMeshProd ns (m + 1) : ℝ) := Nat.cast_nonneg _
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hNm1_nn _) (hgrowth m).2 h1α_pos.le
      rwa [Real.mul_rpow hβ.le hNm_nn, ← Real.rpow_mul hNm1_nn,
        mul_one_div_cancel hα0.ne', Real.rpow_one] at h
  refine ⟨C, hC_pos, fun k hk1 ↦ ?_⟩
  intro _
  have hNk_ge2 : 2 ≤ gridMeshProd ns k := by
    calc 2 ≤ ns 0 := hns0
      _ = gridMeshProd ns 1 := (gridMeshProd_one ns).symm
      _ ≤ gridMeshProd ns k := gridMeshProd_mono hns hk1
  have hNk_pos : (0 : ℝ) < (gridMeshProd ns k : ℝ) := by positivity
  have hNk_pow_pos : 0 < (gridMeshProd ns k : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hNk_pos _
  have hlog_Nk_ge : Real.log 2 ≤ Real.log (gridMeshProd ns k : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hNk_ge2)
  let b0 : ℝ := C_head * Real.log (gridMeshProd ns k : ℝ) / (gridMeshProd ns k : ℝ) ^ (1 / α)
  let A_k : ℝ := 4 * C₀ / ((1 - α) * β' * (β') ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α))
  let maj : ℕ → ℝ := Nat.rec (motive := fun _ ↦ ℝ) b0 (fun j _ ↦ A_k * (1 / 2 : ℝ) ^ j)
  have hd0 : rectDist (iterStepPermuton ns hns τ (k + 0)).toMeasure
      (iterStepPermuton ns hns τ (k + 0 + 1)).toMeasure ≤ maj 0 := by
    change rectDist (iterStepPermuton ns hns τ (k + 0)).toMeasure
      (iterStepPermuton ns hns τ (k + 0 + 1)).toMeasure ≤ b0
    rw [Nat.add_zero]
    have hns_le_Nk1 : (ns k : ℝ) ≤ (gridMeshProd ns (k + 1) : ℝ) := by
      rw [gridMeshProd_succ, Nat.cast_mul]
      have h1 : (1 : ℝ) ≤ (gridMeshProd ns k : ℝ) :=
        by exact_mod_cast (gridMeshProd_pos hns k : 1 ≤ gridMeshProd ns k)
      have h2 : (0 : ℝ) ≤ (ns k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hns_pos : (0 : ℝ) < (ns k : ℝ) := Nat.cast_pos.mpr (hns k)
    have hlog_ns : Real.log (ns k : ℝ) ≤ K₀ * Real.log (gridMeshProd ns k : ℝ) := by
      have h1 : Real.log (ns k : ℝ) ≤
          Real.log (β ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α)) :=
        Real.log_le_log hns_pos (hns_le_Nk1.trans (hupper_pow k))
      rw [Real.log_mul hβ_pow_pos.ne' hNk_pow_pos.ne', Real.log_rpow hNk_pos] at h1
      have h2 : Real.log (β ^ (1 / α)) ≤
          (|Real.log (β ^ (1 / α))| / Real.log 2) * Real.log (gridMeshProd ns k : ℝ) := by
        calc Real.log (β ^ (1 / α)) ≤ |Real.log (β ^ (1 / α))| := le_abs_self _
          _ = (|Real.log (β ^ (1 / α))| / Real.log 2) * Real.log 2 :=
              (div_mul_cancel₀ _ hlog2_pos.ne').symm
          _ ≤ (|Real.log (β ^ (1 / α))| / Real.log 2) * Real.log (gridMeshProd ns k : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_Nk_ge (by positivity)
      dsimp [K₀]; linarith
    have hNk1_ge := hlower_pow k
    calc rectDist (iterStepPermuton ns hns τ k).toMeasure
            (iterStepPermuton ns hns τ (k + 1)).toMeasure
        ≤ 4 * C₀ * Real.log (ns k : ℝ) / (gridMeshProd ns (k + 1) : ℝ) := hstep_bound k
      _ ≤ 4 * C₀ * (K₀ * Real.log (gridMeshProd ns k : ℝ)) /
            ((β') ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α)) := by
          have hnum := mul_le_mul_of_nonneg_left hlog_ns (by positivity : 0 ≤ 4 * C₀)
          have hnn : 0 ≤ 4 * C₀ * Real.log (ns k : ℝ) := by
            have : 0 ≤ Real.log (ns k : ℝ) := Real.log_nonneg (by exact_mod_cast hns k)
            positivity
          exact (div_le_div_of_nonneg_left hnn (mul_pos hβ'_pow_pos hNk_pow_pos) hNk1_ge).trans
            (div_le_div_of_nonneg_right hnum (by positivity))
      _ = b0 := by dsimp [b0, C_head]; field_simp [hβ'_pow_pos.ne', hNk_pow_pos.ne']
  have hdj : ∀ j : ℕ,
      rectDist (iterStepPermuton ns hns τ (k + (j + 1))).toMeasure
        (iterStepPermuton ns hns τ (k + (j + 1) + 1)).toMeasure ≤ maj (j + 1) := fun j ↦ by
    change _ ≤ A_k * (1 / 2 : ℝ) ^ j
    let m := k + (j + 1)
    have hNm1_pos : (0 : ℝ) < (gridMeshProd ns (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (gridMeshProd_pos hns (m + 1))
    have hns_le_Nm1 : (ns m : ℝ) ≤ (gridMeshProd ns (m + 1) : ℝ) := by
      rw [gridMeshProd_succ, Nat.cast_mul]
      have h1 : (1 : ℝ) ≤ (gridMeshProd ns m : ℝ) :=
        by exact_mod_cast (gridMeshProd_pos hns m : 1 ≤ gridMeshProd ns m)
      have h2 : (0 : ℝ) ≤ (ns m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hns_pos : (0 : ℝ) < (ns m : ℝ) := Nat.cast_pos.mpr (hns m)
    have hlog_le : Real.log (ns m : ℝ) ≤
        (gridMeshProd ns (m + 1) : ℝ) ^ (1 - α) / (1 - α) :=
      (Real.log_le_log hns_pos hns_le_Nm1).trans (log_le_rpow_div hNm1_pos h1_sub_α)
    have hrpow_split : (gridMeshProd ns (m + 1) : ℝ) =
        (gridMeshProd ns (m + 1) : ℝ) ^ (1 - α) * (gridMeshProd ns (m + 1) : ℝ) ^ α := by
      rw [← Real.rpow_add hNm1_pos, sub_add_cancel, Real.rpow_one]
    have hratio : Real.log (ns m : ℝ) / (gridMeshProd ns (m + 1) : ℝ) ≤
        1 / ((1 - α) * (gridMeshProd ns (m + 1) : ℝ) ^ α) := by
      have hpow_pos : 0 < (gridMeshProd ns (m + 1) : ℝ) ^ (1 - α) :=
        Real.rpow_pos_of_pos hNm1_pos _
      calc Real.log (ns m : ℝ) / (gridMeshProd ns (m + 1) : ℝ)
          ≤ ((gridMeshProd ns (m + 1) : ℝ) ^ (1 - α) / (1 - α)) /
              ((gridMeshProd ns (m + 1) : ℝ) ^ (1 - α) * (gridMeshProd ns (m + 1) : ℝ) ^ α) := by
              rw [← hrpow_split]
              exact div_le_div_of_nonneg_right hlog_le hNm1_pos.le
        _ = 1 / ((1 - α) * (gridMeshProd ns (m + 1) : ℝ) ^ α) := by
              field_simp [h1_sub_α.ne', hpow_pos.ne']
    have hNm1_alpha_ge :
        β' * (2 : ℝ) ^ j * (β') ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α) ≤
          (gridMeshProd ns (m + 1) : ℝ) ^ α := by
      have h2j : (2 : ℝ) ^ j * (gridMeshProd ns (k + 1) : ℝ) ≤ (gridMeshProd ns m : ℝ) := by
        have hm' : m = (k + 1) + j := by omega
        rw [hm']
        exact_mod_cast gridMeshProd_add_ge_two_pow_mul hns_mono hns0 (k + 1) j
      calc β' * (2 : ℝ) ^ j * (β') ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α)
          = β' * ((2 : ℝ) ^ j * ((β') ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α))) := by ring
        _ ≤ β' * ((2 : ℝ) ^ j * (gridMeshProd ns (k + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hlower_pow k) (by positivity)) hβ'.le
        _ ≤ β' * (gridMeshProd ns m : ℝ) := mul_le_mul_of_nonneg_left h2j hβ'.le
        _ ≤ (gridMeshProd ns (m + 1) : ℝ) ^ α := (hgrowth m).1
    calc rectDist (iterStepPermuton ns hns τ m).toMeasure
            (iterStepPermuton ns hns τ (m + 1)).toMeasure
        ≤ 4 * C₀ * (Real.log (ns m : ℝ) / (gridMeshProd ns (m + 1) : ℝ)) := by
            simpa only [mul_div_assoc] using hstep_bound m
      _ ≤ 4 * C₀ * (1 / ((1 - α) * (gridMeshProd ns (m + 1) : ℝ) ^ α)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ 4 * C₀ * (1 / ((1 - α) *
            (β' * (2 : ℝ) ^ j * (β') ^ (1 / α) * (gridMeshProd ns k : ℝ) ^ (1 / α)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left hNm1_alpha_ge h1_sub_α.le)
      _ = A_k * (1 / 2 : ℝ) ^ j := by
            dsimp [A_k]; rw [one_div_pow]
            field_simp [h1_sub_α.ne', hβ'.ne', hβ'_pow_pos.ne', hNk_pow_pos.ne']
  have hmaj_all : ∀ m : ℕ,
      rectDist (iterStepPermuton ns hns τ (k + m)).toMeasure
        (iterStepPermuton ns hns τ (k + m + 1)).toMeasure ≤ maj m := fun m ↦ by
    cases m with
    | zero => exact hd0
    | succ j => exact hdj j
  have hmaj_shift : Summable (fun j : ℕ ↦ maj (j + 1)) :=
    summable_geometric_two.mul_left A_k
  have hmaj_sum : Summable maj := (summable_nat_add_iff 1).mp hmaj_shift
  have hlimit := rectDist_iteratedInflation_limit_le_tsum hns_mono hns0 τ k hmaj_sum hmaj_all
  have htsum_maj : (∑' m : ℕ, maj m) = b0 + 2 * A_k := by
    rw [hmaj_sum.tsum_eq_zero_add]
    change b0 + (∑' j : ℕ, A_k * (1 / 2 : ℝ) ^ j) = b0 + 2 * A_k
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have h2Ak_le : 2 * A_k ≤
      C_tail * Real.log (gridMeshProd ns k : ℝ) / (gridMeshProd ns k : ℝ) ^ (1 / α) := by
    have hlog_ratio : 1 ≤ Real.log (gridMeshProd ns k : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog_Nk_ge
    calc 2 * A_k
        = (2 * A_k) * 1 := (mul_one _).symm
      _ ≤ (2 * A_k) * (Real.log (gridMeshProd ns k : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_ratio (by dsimp [A_k]; positivity)
      _ = C_tail * Real.log (gridMeshProd ns k : ℝ) / (gridMeshProd ns k : ℝ) ^ (1 / α) := by
          dsimp [A_k, C_tail]
          field_simp [h1_sub_α.ne', hβ'.ne', hβ'_pow_pos.ne', hNk_pow_pos.ne', hlog2_pos.ne']
          ring
  calc rectDist (Permuton.ofMeasurePreserving (iteratedInflationLimitFun ns hns τ) hmp).toMeasure
          (empiricalPermuton (iteratedInflation ns τ k)).toMeasure
      ≤ ∑' m : ℕ, maj m := hlimit
    _ = b0 + 2 * A_k := htsum_maj
    _ ≤ b0 + C_tail * Real.log (gridMeshProd ns k : ℝ) / (gridMeshProd ns k : ℝ) ^ (1 / α) :=
        add_le_add le_rfl h2Ak_le
    _ = C * Real.log (gridMeshProd ns k : ℝ) / (gridMeshProd ns k : ℝ) ^ (1 / α) := by
        dsimp [b0, C]; ring

/-! ### 3. Theorem 1.3(3) and Remark 5.4 -/

/-- **Theorem 1.3(3) (`\label{thm:regular_not_approximable}`, part 3)**:
for every `0 < α ≤ 1`, there exist an almost-everywhere defined measure-preserving bijection
`f : ℝ → ℝ` and a strictly increasing sequence `Ns : ℕ → ℕ` (`∀ k, 2 ≤ Ns k`) such that `f` is
pointwise `α`-Hölder on a dense subset of `[0, 1]` of Hausdorff dimension `1`, while
`D_{Ns k}(μ_f) = O(log (Ns k) / (Ns k) ^ (1 / α))`. -/
theorem regular_not_approximable_part3 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f) (Ns : ℕ → ℕ)
      (_ : StrictMono Ns) (hNs2 : ∀ k : ℕ, 2 ≤ Ns k),
      closure {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f α x} = Set.Icc (0 : ℝ) 1 ∧
      dimH {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f α x} = 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving) ≤
          C * Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / α)) ∧
      ((fun k : ℕ ↦
          @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
            (Permuton.ofMeasurePreserving f hf.measurePreserving)) =O[atTop]
        (fun k : ℕ ↦ Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / α))) := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
  · -- Case `α = 1`: witnessed directly by `f = id` and `Ns k = k + 2`.
    let f : ℝ → ℝ := _root_.id
    have hf : IsAEMeasurePreservingBijection f := isAEMeasurePreservingBijection_id
    let Ns : ℕ → ℕ := fun k ↦ k + 2
    have hNs_mono : StrictMono Ns := fun a b hab ↦ Nat.add_lt_add_right hab 2
    have hNs2 : ∀ k : ℕ, 2 ≤ Ns k := fun k ↦ Nat.le_add_left 2 k
    have hset_eq : {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f 1 x} = Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
      exact fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp [f, Real.rpow_one]⟩
    have hcl : closure {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f 1 x} =
        Set.Icc (0 : ℝ) 1 := by rw [hset_eq, isClosed_Icc.closure_eq]
    have hdim : dimH {x ∈ Set.Icc (0 : ℝ) 1 | IsPointwiseHolderAt f 1 x} = 1 := by
      rw [hset_eq]
      refine le_antisymm (Dynamics.dimH_le_one _) ?_
      have hsub : (⋃ k₀ : ℕ, fractalGridSet Ns k₀ (1 / 4 : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.iUnion_subset fun k₀ ↦ fractalGridSet_subset_Icc Ns k₀ (1 / 4 : ℝ)
      rw [← dimH_iUnion_fractalGridSet_eq_one hNs_mono (by dsimp [Ns]; omega)
        (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
      exact dimH_mono hsub
    have hμ_id : Permuton.ofMeasurePreserving f hf.measurePreserving = Permuton.id :=
      Permuton.ext (by rw [Permuton.toMeasure_ofMeasurePreserving, graphMeasure_def,
        Permuton.id_def]; rfl)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let C : ℝ := 4 / Real.log 2
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hbound : ∀ k : ℕ,
        @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving) ≤
          C * Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / (1 : ℝ)) := fun k ↦ by
      have _ : NeZero (Ns k) := ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
      have hNk_pos : (0 : ℝ) < (Ns k : ℝ) := by have := hNs2 k; positivity
      have hlog_ge : Real.log 2 ≤ Real.log (Ns k : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast hNs2 k)
      have h4 : (4 : ℝ) ≤ C * Real.log (Ns k : ℝ) := by
        calc (4 : ℝ) = C * Real.log 2 := (div_mul_cancel₀ 4 hlog2_pos.ne').symm
          _ ≤ C * Real.log (Ns k : ℝ) := mul_le_mul_of_nonneg_left hlog_ge hC_pos.le
      rw [hμ_id, div_one, Real.rpow_one]
      exact (permApproxError_id_le (Ns k)).trans (div_le_div_of_nonneg_right h4 hNk_pos.le)
    have hbigO : (fun k : ℕ ↦
        @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving)) =O[atTop]
        (fun k : ℕ ↦ Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / (1 : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)
      have _ : NeZero (Ns k) := ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
      have hlog_nn : 0 ≤ Real.log (Ns k : ℝ) :=
        Real.log_nonneg (le_trans one_le_two (by exact_mod_cast hNs2 k))
      rw [Real.norm_of_nonneg (permApproxError_nonneg (Ns k) _),
        Real.norm_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        ← mul_div_assoc]
      exact hbound k
    exact ⟨f, hf, Ns, hNs_mono, hNs2, hcl, hdim, ⟨C, hC_pos, hbound⟩, hbigO⟩
  · -- Case `0 < α < 1`: construct `ns k = ⌊B * N_k ^ γ⌋₊` with `γ = 1 / α - 1 > 0`.
    let γ : ℝ := 1 / α - 1
    have hγ_pos : 0 < γ := sub_pos.mpr (one_lt_one_div hα0 hα_lt1)
    have h2γ_sub : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ_pos)
    let B : ℝ := max 4 (1 / ((2 : ℝ) ^ γ - 1) + 1)
    have hB_ge4 : 4 ≤ B := le_max_left _ _
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hB_ge4
    have hB_gap : 1 ≤ B * ((2 : ℝ) ^ γ - 1) := by
      have h1 : 1 / ((2 : ℝ) ^ γ - 1) + 1 ≤ B := le_max_right _ _
      calc (1 : ℝ) ≤ 1 + ((2 : ℝ) ^ γ - 1) := by linarith
        _ = (1 / ((2 : ℝ) ^ γ - 1) + 1) * ((2 : ℝ) ^ γ - 1) := by field_simp [h2γ_sub.ne']
        _ ≤ B * ((2 : ℝ) ^ γ - 1) := mul_le_mul_of_nonneg_right h1 h2γ_sub.le
    obtain ⟨ns, hns_eq⟩ : ∃ ns : ℕ → ℕ, ∀ k : ℕ, ns k = ⌊B * (gridMeshProd ns k : ℝ) ^ γ⌋₊ := by
      let step : ℕ → ℕ := fun M ↦ ⌊B * (M : ℝ) ^ γ⌋₊
      let Mseq : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 1 (fun _ prev ↦ prev * step prev)
      refine ⟨fun k ↦ step (Mseq k), fun k ↦ ?_⟩
      have hM : gridMeshProd (fun j ↦ step (Mseq j)) k = Mseq k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [gridMeshProd_succ, ih]
      dsimp [step]; rw [hM]
    have hM_and_ns : ∀ k : ℕ, 1 ≤ gridMeshProd ns k ∧ 4 ≤ ns k := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨by simp [gridMeshProd_zero], ?_⟩
        rw [hns_eq 0, gridMeshProd_zero, Nat.cast_one, Real.one_rpow, mul_one]
        exact Nat.le_floor (by push_cast; exact hB_ge4)
      | succ k ih =>
        have hM1 : 1 ≤ gridMeshProd ns (k + 1) := by
          rw [gridMeshProd_succ]
          exact Nat.mul_le_mul ih.1 (le_trans (by norm_num : 1 ≤ 4) ih.2)
        refine ⟨hM1, ?_⟩
        rw [hns_eq (k + 1)]
        have hpow_ge1 : (1 : ℝ) ≤ (gridMeshProd ns (k + 1) : ℝ) ^ γ :=
          Real.one_le_rpow (Nat.one_le_cast.mpr hM1) hγ_pos.le
        exact Nat.le_floor (by push_cast; nlinarith [hB_ge4, hpow_ge1])
    have hns_ge4 : ∀ k : ℕ, 4 ≤ ns k := fun k ↦ (hM_and_ns k).2
    have hns0 : 2 ≤ ns 0 := le_trans (by norm_num : 2 ≤ 4) (hns_ge4 0)
    have hns1 : ∀ k : ℕ, 1 ≤ ns k := fun k ↦ le_trans (by norm_num : 1 ≤ 4) (hns_ge4 k)
    have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦ by
      have hM_pow1 : (1 : ℝ) ≤ (gridMeshProd ns k : ℝ) ^ γ :=
        Real.one_le_rpow (Nat.one_le_cast.mpr (gridMeshProd_pos hns1 k)) hγ_pos.le
      have hN1_ge : 2 * (gridMeshProd ns k : ℝ) ≤ (gridMeshProd ns (k + 1) : ℝ) := by
        rw [gridMeshProd_succ, Nat.cast_mul]
        have : (4 : ℝ) ≤ (ns k : ℝ) := by exact_mod_cast hns_ge4 k
        nlinarith
      have hpow_2M : (2 : ℝ) ^ γ * (gridMeshProd ns k : ℝ) ^ γ ≤
          (gridMeshProd ns (k + 1) : ℝ) ^ γ := by
        rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hN1_ge hγ_pos.le
      have hfl_le : (ns k : ℝ) ≤ B * (gridMeshProd ns k : ℝ) ^ γ := by
        rw [hns_eq k]; exact Nat.floor_le (by positivity)
      have hstep_le : ((ns k + 1 : ℕ) : ℝ) ≤ B * (gridMeshProd ns (k + 1) : ℝ) ^ γ := by
        push_cast
        have hgap_mul : 1 ≤ (B * ((2 : ℝ) ^ γ - 1)) * (gridMeshProd ns k : ℝ) ^ γ := by
          nlinarith [hB_gap, hM_pow1]
        calc (ns k : ℝ) + 1
            ≤ B * (gridMeshProd ns k : ℝ) ^ γ +
                (B * ((2 : ℝ) ^ γ - 1)) * (gridMeshProd ns k : ℝ) ^ γ := add_le_add hfl_le hgap_mul
          _ = B * ((2 : ℝ) ^ γ * (gridMeshProd ns k : ℝ) ^ γ) := by ring
          _ ≤ B * (gridMeshProd ns (k + 1) : ℝ) ^ γ := mul_le_mul_of_nonneg_left hpow_2M hB_pos.le
      rw [hns_eq (k + 1)]
      exact Nat.le_floor hstep_le
    let β' : ℝ := (B / 2) ^ α
    let β : ℝ := B ^ α
    have hβ'_pos : 0 < β' := Real.rpow_pos_of_pos (by positivity) _
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hB_pos _
    have hgrowth : ∀ k : ℕ,
        β' * (gridMeshProd ns k : ℝ) ≤ (gridMeshProd ns (k + 1) : ℝ) ^ α ∧
          (gridMeshProd ns (k + 1) : ℝ) ^ α ≤ β * (gridMeshProd ns k : ℝ) := fun k ↦ by
      let M : ℝ := (gridMeshProd ns k : ℝ)
      have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (gridMeshProd_pos hns1 k)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      have hM_pow1 : (1 : ℝ) ≤ M ^ γ := Real.one_le_rpow hM_ge1 hγ_pos.le
      have hns_upper : (ns k : ℝ) ≤ B * M ^ γ := by
        rw [hns_eq k]; exact Nat.floor_le (by positivity)
      have hns_lower : (B / 2) * M ^ γ ≤ (ns k : ℝ) := by
        have hlt := Nat.lt_floor_add_one (B * M ^ γ)
        rw [← hns_eq k] at hlt
        linarith [show (B / 2) * M ^ γ + 1 ≤ B * M ^ γ by nlinarith [hB_ge4, hM_pow1]]
      have hprod_pow : M * M ^ γ = M ^ (1 / α) := by
        rw [← Real.rpow_one_add' hM_pos.le (by linarith : 1 + γ ≠ 0),
          show 1 + γ = 1 / α by dsimp [γ]; ring]
      have hN1_eq : (gridMeshProd ns (k + 1) : ℝ) = M * (ns k : ℝ) := by
        rw [gridMeshProd_succ, Nat.cast_mul]
      have hN1_low : (B / 2) * M ^ (1 / α) ≤ (gridMeshProd ns (k + 1) : ℝ) := by
        rw [hN1_eq, ← hprod_pow]
        exact (by ring : (B / 2) * (M * M ^ γ) = M * ((B / 2) * M ^ γ)).trans_le
          (mul_le_mul_of_nonneg_left hns_lower hM_pos.le)
      have hN1_high : (gridMeshProd ns (k + 1) : ℝ) ≤ B * M ^ (1 / α) := by
        rw [hN1_eq, ← hprod_pow]
        exact (mul_le_mul_of_nonneg_left hns_upper hM_pos.le).trans_eq (by ring)
      have hpow_cancel : (M ^ (1 / α)) ^ α = M := by
        rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
      refine ⟨?_, ?_⟩
      · have h := Real.rpow_le_rpow (by positivity) hN1_low hα0.le
        rwa [Real.mul_rpow (by positivity) (by positivity), hpow_cancel] at h
      · have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hN1_high hα0.le
        rwa [Real.mul_rpow hB_pos.le (by positivity), hpow_cancel] at h
    obtain ⟨C₀, hC₀_pos, hhalton_perm⟩ := exists_perm_rectDist_unitSquareMeasure_le
    have hns_ge2 : ∀ k : ℕ, 2 ≤ ns k := fun k ↦ hns0.trans (hns_mono.monotone (Nat.zero_le k))
    have hnez_ns : ∀ k : ℕ, NeZero (ns k) :=
      fun k ↦ ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hns_ge2 k)).ne'⟩
    choose τ hτ using fun k : ℕ ↦ @hhalton_perm (ns k) (hnez_ns k) (hns_ge2 k)
    have hf : IsAEMeasurePreservingBijection
        (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ) :=
      isAEMeasurePreservingBijection_iteratedInflationLimitFun hns_mono hns0 τ
    obtain ⟨hcl, hdim⟩ := exists_dense_dimH_one_holder_iteratedInflation
      hns_mono hns0 τ hα0 hβ_pos fun k ↦ (hgrowth k).2
    obtain ⟨C, hC_pos, hfast⟩ := claim_fast_growth_well_approximable
      hns_mono hns0 hα0 hα_lt1 hβ'_pos hβ_pos hC₀_pos hgrowth τ hτ
    let Ns : ℕ → ℕ := fun k ↦ gridMeshProd ns (k + 1)
    have hNs_mono : StrictMono Ns := strictMono_nat_of_lt_succ fun k ↦ by
      change gridMeshProd ns (k + 1) < gridMeshProd ns ((k + 1) + 1)
      rw [gridMeshProd_succ]
      exact lt_mul_of_one_lt_right (gridMeshProd_pos hns1 (k + 1))
        (lt_of_lt_of_le (by norm_num : 1 < 4) (hns_ge4 (k + 1)))
    have hNs2 : ∀ k : ℕ, 2 ≤ Ns k := fun k ↦
      hns0.trans ((gridMeshProd_one ns).symm.trans_le
        (gridMeshProd_mono hns1 (Nat.succ_le_succ (Nat.zero_le k))))
    have hbound : ∀ k : ℕ,
        @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
          (Permuton.ofMeasurePreserving
            (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ)
            hf.measurePreserving) ≤
          C * Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / α) := fun k ↦ by
      have _ : NeZero (Ns k) := neZero_gridMeshProd (one_le_ns_of_strictMono hns_mono hns0) (k + 1)
      exact (permApproxError_le _ (iteratedInflation ns τ (k + 1))).trans
        (hfast (k + 1) (Nat.succ_pos k))
    have hbigO : (fun k : ℕ ↦
        @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
          (Permuton.ofMeasurePreserving
            (iteratedInflationLimitFun ns (one_le_ns_of_strictMono hns_mono hns0) τ)
            hf.measurePreserving)) =O[atTop]
        (fun k : ℕ ↦ Real.log (Ns k : ℝ) / (Ns k : ℝ) ^ (1 / α)) := by
      refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)
      have _ : NeZero (Ns k) := ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
      have hlog_nn : 0 ≤ Real.log (Ns k : ℝ) :=
        Real.log_nonneg (le_trans one_le_two (by exact_mod_cast hNs2 k))
      rw [Real.norm_of_nonneg (permApproxError_nonneg (Ns k) _),
        Real.norm_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        ← mul_div_assoc]
      exact hbound k
    exact ⟨_, hf, Ns, hNs_mono, hNs2, hcl, hdim, ⟨C, hC_pos, hbound⟩, hbigO⟩

/-- **Remark 5.4 (`arXiv:2605.02298v1`, Section 5): Arbitrarily fast subsequence decay**:
for any positive sequence `ε : ℕ → ℝ` (`∀ k, 0 < ε k`), there exist an almost-everywhere defined
measure-preserving bijection `f : ℝ → ℝ` and a strictly increasing sequence `Ns : ℕ → ℕ`
(`∀ k, 2 ≤ Ns k`) such that `D_{Ns k}(μ_f) < ε k` for every `k : ℕ`. -/
theorem exists_bijection_permApproxError_lt_seq {ε : ℕ → ℝ} (hε : ∀ k : ℕ, 0 < ε k) :
    ∃ (f : ℝ → ℝ) (hf : IsAEMeasurePreservingBijection f) (Ns : ℕ → ℕ)
      (_ : StrictMono Ns) (hNs2 : ∀ k : ℕ, 2 ≤ Ns k),
      ∀ k : ℕ,
        @permApproxError (Ns k) ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hNs2 k)).ne'⟩
          (Permuton.ofMeasurePreserving f hf.measurePreserving) < ε k := by
  obtain ⟨C₀, hC₀_pos, hhalton_perm⟩ := exists_perm_rectDist_unitSquareMeasure_le
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℕ → ℝ,
      (∀ m : ℕ, 0 < η m) ∧ (∀ {k m : ℕ}, k ≤ m → η m ≤ ε k / (2 : ℝ) ^ (m + 2)) := by
    refine ⟨fun m ↦ ((Finset.range (m + 1)).image ε).min' (by simp) / (2 : ℝ) ^ (m + 2),
      fun m ↦ ?_, fun {k m} hkm ↦ ?_⟩
    · refine div_pos ((Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_) (by positivity)
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hε j
    · exact div_le_div_of_nonneg_right
        (Finset.min'_le _ _
          (Finset.mem_image_of_mem ε (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))))
        (by positivity)
  obtain ⟨ns, hns_zero, hns_succ⟩ : ∃ ns : ℕ → ℕ,
      ns 0 = max 2 (⌈(8 * C₀ / η 0) ^ 2⌉₊ + 1) ∧
      ∀ m : ℕ, ns (m + 1) = max (ns m + 1) (⌈(8 * C₀ / η (m + 1)) ^ 2⌉₊ + 1) :=
    ⟨Nat.rec (motive := fun _ ↦ ℕ) (max 2 (⌈(8 * C₀ / η 0) ^ 2⌉₊ + 1))
      (fun m prev ↦ max (prev + 1) (⌈(8 * C₀ / η (m + 1)) ^ 2⌉₊ + 1)), rfl, fun _ ↦ rfl⟩
  have hns0 : 2 ≤ ns 0 := by rw [hns_zero]; exact le_max_left _ _
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hns_succ m]
    exact lt_of_lt_of_le (Nat.lt_succ_self (ns m)) (le_max_left _ _)
  have hns_ge2 : ∀ m : ℕ, 2 ≤ ns m := fun m ↦ hns0.trans (hns_mono.monotone (Nat.zero_le m))
  have hns_gt_ceil : ∀ m : ℕ, ⌈(8 * C₀ / η m) ^ 2⌉₊ < ns m := fun m ↦ by
    cases m with
    | zero => rw [hns_zero]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    | succ m' => rw [hns_succ m']; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hnez_ns : ∀ m : ℕ, NeZero (ns m) :=
    fun m ↦ ⟨(lt_of_lt_of_le (by norm_num : 0 < 2) (hns_ge2 m)).ne'⟩
  choose τ hτ using fun m : ℕ ↦ @hhalton_perm (ns m) (hnez_ns m) (hns_ge2 m)
  let hns1 := one_le_ns_of_strictMono hns_mono hns0
  have hf : IsAEMeasurePreservingBijection (iteratedInflationLimitFun ns hns1 τ) :=
    isAEMeasurePreservingBijection_iteratedInflationLimitFun hns_mono hns0 τ
  have hstep_le_η : ∀ m : ℕ,
      rectDist (iterStepPermuton ns hns1 τ m).toMeasure
        (iterStepPermuton ns hns1 τ (m + 1)).toMeasure ≤ η m := fun m ↦ by
    have _ : NeZero (gridMeshProd ns m) := neZero_gridMeshProd hns1 m
    have _ : NeZero (ns m) := hnez_ns m
    have _ : NeZero (gridMeshProd ns (m + 1)) := neZero_gridMeshProd hns1 (m + 1)
    have hNm_ge1 : (1 : ℝ) ≤ (gridMeshProd ns m : ℝ) :=
      Nat.one_le_cast.mpr (gridMeshProd_pos hns1 m)
    have hns_pos : (0 : ℝ) < (ns m : ℝ) := by have := hns_ge2 m; positivity
    have hsqrt_pos : 0 < Real.sqrt (ns m : ℝ) := Real.sqrt_pos.mpr hns_pos
    have hlog_le_sqrt : Real.log (ns m : ℝ) ≤ 2 * Real.sqrt (ns m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log (ns m : ℝ) = 2 * Real.log (Real.sqrt (ns m : ℝ)) := by
        rw [Real.log_sqrt hns_pos.le]; ring
      linarith
    have hsq_lt : (8 * C₀ / η m) ^ 2 < (ns m : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hns_gt_ceil m)
    have hsqrt_gt : 8 * C₀ / η m ≤ Real.sqrt (ns m : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg (by positivity) (hη_pos m).le)]
      exact Real.sqrt_le_sqrt hsq_lt.le
    have hdiv_sqrt : 8 * C₀ / Real.sqrt (ns m : ℝ) ≤ η m := by
      rw [div_le_iff₀ hsqrt_pos]
      linarith [(div_le_iff₀ (hη_pos m)).mp hsqrt_gt]
    calc rectDist (iterStepPermuton ns hns1 τ m).toMeasure
            (iterStepPermuton ns hns1 τ (m + 1)).toMeasure
        ≤ 4 * rectDist unitSquareMeasure (empiricalPermuton (τ m)).toMeasure /
            (gridMeshProd ns m : ℝ) :=
          rectDist_empiricalPermuton_permInflation_le (iteratedInflation ns τ m) (τ m)
      _ ≤ 4 * rectDist unitSquareMeasure (empiricalPermuton (τ m)).toMeasure / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (rectDist_nonneg _ _))
            zero_lt_one hNm_ge1
      _ = 4 * rectDist unitSquareMeasure (empiricalPermuton (τ m)).toMeasure := div_one _
      _ ≤ 4 * (C₀ * Real.log (ns m : ℝ) / (ns m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hτ m) (by norm_num)
      _ ≤ 4 * (C₀ * (2 * Real.sqrt (ns m : ℝ)) / (ns m : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le_sqrt hC₀_pos.le) hns_pos.le) (by norm_num)
      _ = 8 * C₀ / Real.sqrt (ns m : ℝ) := by
          field_simp [hns_pos.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hns_pos.le]; ring
      _ ≤ η m := hdiv_sqrt
  let Ns : ℕ → ℕ := fun k ↦ gridMeshProd ns (k + 1)
  have hNs_mono : StrictMono Ns := strictMono_nat_of_lt_succ fun k ↦ by
    change gridMeshProd ns (k + 1) < gridMeshProd ns ((k + 1) + 1)
    rw [gridMeshProd_succ]
    exact lt_mul_of_one_lt_right (gridMeshProd_pos hns1 (k + 1))
      (lt_of_lt_of_le (by norm_num : 1 < 2) (hns_ge2 (k + 1)))
  have hNs2 : ∀ k : ℕ, 2 ≤ Ns k := fun k ↦
    hns0.trans ((gridMeshProd_one ns).symm.trans_le
      (gridMeshProd_mono hns1 (Nat.succ_le_succ (Nat.zero_le k))))
  refine ⟨_, hf, Ns, hNs_mono, hNs2, fun k ↦ ?_⟩
  have _ : NeZero (Ns k) := neZero_gridMeshProd hns1 (k + 1)
  let c_k : ℝ := ε k / (2 : ℝ) ^ (k + 3)
  let maj : ℕ → ℝ := fun i ↦ c_k * (1 / 2 : ℝ) ^ i
  have hmaj_le : ∀ i : ℕ,
      rectDist (iterStepPermuton ns hns1 τ ((k + 1) + i)).toMeasure
        (iterStepPermuton ns hns1 τ ((k + 1) + i + 1)).toMeasure ≤ maj i := fun i ↦ by
    calc rectDist (iterStepPermuton ns hns1 τ ((k + 1) + i)).toMeasure
            (iterStepPermuton ns hns1 τ ((k + 1) + i + 1)).toMeasure
        ≤ η ((k + 1) + i) := hstep_le_η ((k + 1) + i)
      _ ≤ ε k / (2 : ℝ) ^ (((k + 1) + i) + 2) := hη_le (by omega)
      _ = maj i := by
          dsimp [maj, c_k]
          rw [show ((k + 1) + i) + 2 = (k + 3) + i by omega, pow_add, one_div_pow,
            ← div_div, div_eq_mul_one_div]
  have hmaj_sum : Summable maj := summable_geometric_two.mul_left c_k
  have hlim := rectDist_iteratedInflation_limit_le_tsum hns_mono hns0 τ (k + 1) hmaj_sum hmaj_le
  have htsum : (∑' i : ℕ, maj i) = ε k / (2 : ℝ) ^ (k + 2) := by
    dsimp [maj, c_k]
    rw [tsum_mul_left, tsum_geometric_two, pow_succ (2 : ℝ) (k + 2)]; field_simp
  have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left 2 k))
  have hstrict_lt : ε k / (2 : ℝ) ^ (k + 2) < ε k := by
    have hεk := hε k
    linarith [div_le_div_of_nonneg_left hεk.le (by norm_num : (0 : ℝ) < 4) hpow_ge4]
  exact ((permApproxError_le _ (iteratedInflation ns τ (k + 1))).trans
    (hlim.trans_eq htsum)).trans_lt hstrict_lt

end Papers.arxiv_2605_02298
