module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.GiniMeanDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_05621.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Table 1 Normalized Scale-Invariant Inequality Indices

Formalization of all 11 normalized scale-invariant inequality index (NSII) generators listed in
Table 1 of Vila and Quintino (`arXiv:2610.05621`): generator definitions,
verification of `IsNSIIGenerator`, exact sharp normalizing constants `nsiiConst`, and simplified
population index formulas `nsii`.

## Main declarations

1. Gini coefficient (`giniKernel`, $C_g = 1$).
2. $m$th Gini index (`mthGiniKernel`, $C_g = 1$).
3. Extended $m$th Gini index (`extMthGiniKernel`, $C_g = (m - k + 1)^{-1}$).
4. Linear order-statistic inequality index (`linearOSKernel`, $C_g = 1$).
5. Smoothed CV index (`scvKernel`, $C_g = 1$).
6. Power index (`powerKernel`, $C_g = \max\{1, 2^{1-p}\}$).
7. Shannon entropy index (`shannonKernel`, $C_g = \log 2$).
8. Product index (`productKernel`, $C_g = 1/4$).
9. Symmetric subcase index (`symmSubcaseKernel`,
   $C_g = \theta^\theta \beta^\beta / (\theta + \beta)^{\theta + \beta}$).
10. Maximum index (`maxKernel`, $C_g = 1$).
11. Minimum index (`minKernel`, $C_g = 1/2$).

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`, Table
`\label{NPRI-index}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open MeasureTheory Set TauCeti

/-! ### Private Helpers -/

private lemma meas_fin2 (i : Fin 2) : Measurable (fun x : Fin 2 → ℝ ↦ x i) :=
  measurable_pi_apply i

private lemma fin2_perm_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  match h0 : σ 0, h1 : σ 1 with
  | 0, 0 | 1, 1 => exact absurd (h0.trans h1.symm) hne
  | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
  | 1, 0 => exact Or.inr ⟨rfl, rfl⟩

private lemma symm_fin2_of_swap {g : (Fin 2 → ℝ) → ℝ}
    (hswap : ∀ x : Fin 2 → ℝ, x ∈ posOrthant 2 → g ![x 1, x 0] = g x) :
    ∀ (σ : Equiv.Perm (Fin 2)) ⦃x : Fin 2 → ℝ⦄, x ∈ posOrthant 2 → g (x ∘ σ) = g x := by
  intro σ x hx
  rcases fin2_perm_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [show x ∘ σ = x by ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1]]
  · rw [show x ∘ σ = ![x 1, x 0] by ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1],
      hswap x hx]

private lemma isNSIIGenerator_and_const {m : ℕ} (hm : 1 ≤ m) {g : (Fin m → ℝ) → ℝ} {C : ℝ}
    (hmeas : Measurable g) (hnn : ∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → 0 ≤ g x)
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (x ∘ σ) = g x)
    (hhom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (c • x) = c * g x)
    (hC : 0 < C) (hub : ∀ x ∈ posOrthant m, g x ≤ C * ∑ i : Fin m, x i)
    (hlb : ∀ ε : ℝ, 0 < ε → ∃ x ∈ posOrthant m, (C - ε) * ∑ i : Fin m, x i ≤ g x) :
    IsNSIIGenerator m g ∧ nsiiConst g = C := by
  have hb := nsiiConst_eq_of_bounds hm hub hlb
  exact ⟨⟨hmeas, hnn, hsymm, hhom, hb.1, hb.2 ▸ hC⟩, hb.2⟩

private lemma isNSIIGenerator_and_const_fin2 {g : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (hmeas : Measurable g) (hnn : ∀ ⦃x : Fin 2 → ℝ⦄, x ∈ posOrthant 2 → 0 ≤ g x)
    (hswap : ∀ x : Fin 2 → ℝ, x ∈ posOrthant 2 → g ![x 1, x 0] = g x)
    (hhom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin 2 → ℝ⦄, x ∈ posOrthant 2 → g (c • x) = c * g x)
    (hC : 0 < C) (hub : ∀ x ∈ posOrthant 2, g x ≤ C * ∑ i : Fin 2, x i)
    (hlb : ∀ ε : ℝ, 0 < ε → ∃ x ∈ posOrthant 2, (C - ε) * ∑ i : Fin 2, x i ≤ g x) :
    IsNSIIGenerator 2 g ∧ nsiiConst g = C :=
  isNSIIGenerator_and_const (by omega) hmeas hnn (symm_fin2_of_swap hswap) hhom hC hub hlb

private lemma lb_of_attained_ones {g : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (h1 : C * 2 ≤ g (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ posOrthant 2, (C - ε) * ∑ i : Fin 2, x i ≤ g x :=
  fun ε hε ↦ ⟨fun _ ↦ 1, mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one, by
    rw [Fin.sum_univ_two]; nlinarith⟩

private lemma orderStatistic_of_monotone {m : ℕ} {x : Fin m → ℝ} (hx : Monotone x)
    (k : Fin m) : orderStatistic k x = x k := by
  rw [orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x)
    (show Monotone (x ∘ ⇑(1 : Equiv.Perm (Fin m))) from hx)) k

private lemma orderStatistic_smul_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c) (k : Fin m)
    (x : Fin m → ℝ) : orderStatistic k (c • x) = c * orderStatistic k x := by
  change orderStatistic k ((c * ·) ∘ x) = c * orderStatistic k x
  exact orderStatistic_comp_of_monotone (c * ·) (monotone_mul_left_of_nonneg hc.le) k x

private lemma integrable_orderStatistic_pi {m : ℕ} (k : Fin m) {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hint : Integrable id μX) :
    Integrable (orderStatistic k : (Fin m → ℝ) → ℝ) (Measure.pi fun _ : Fin m ↦ μX) := by
  have hsum : Integrable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, ‖x i‖)
      (Measure.pi fun _ : Fin m ↦ μX) :=
    integrable_finsetSum _ fun i _ ↦
      ((measurePreserving_eval (fun _ : Fin m ↦ μX) i).integrable_comp_of_integrable hint).norm
  refine hsum.mono' (measurable_orderStatistic k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [orderStatistic_def]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i)) (Finset.mem_univ (Tuple.sort x k))

private lemma card_filter_lt_fin (m r : ℕ) (hr : r ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r).card = r := by
  trans (Finset.univ : Finset (Fin r)).card
  · symm; refine Finset.card_bij (fun a _ ↦ ⟨a.1, by omega⟩) (fun a _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  · simp

private lemma orderStatistic_diff_bounds {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m) :
    IsNSIIGenerator m (fun x : Fin m → ℝ ↦
      orderStatistic ⟨k - 1, by omega⟩ x - orderStatistic ⟨j - 1, by omega⟩ x) ∧
      nsiiConst (fun x : Fin m → ℝ ↦
        orderStatistic ⟨k - 1, by omega⟩ x - orderStatistic ⟨j - 1, by omega⟩ x) =
        1 / ((m - k + 1 : ℕ) : ℝ) := by
  let k' : Fin m := ⟨k - 1, by omega⟩; let j' : Fin m := ⟨j - 1, by omega⟩
  have hD_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard1 : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k - 1).card = k - 1 :=
    card_filter_lt_fin m (k - 1) (by omega)
  have hcard2 : (Finset.univ.filter fun i : Fin m ↦ ¬ ((i : ℕ) < k - 1)).card = m - k + 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ (i : ℕ) < k - 1)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at htot; omega
  refine isNSIIGenerator_and_const (by omega)
    ((measurable_orderStatistic k').sub (measurable_orderStatistic j'))
    (fun x _ ↦ by
      rw [orderStatistic_def, orderStatistic_def]
      exact sub_nonneg.mpr (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))))
    (fun σ x _ ↦ by rw [orderStatistic_comp_perm, orderStatistic_comp_perm])
    (fun c hc x _ ↦ by rw [orderStatistic_smul_of_pos hc, orderStatistic_smul_of_pos hc]; ring)
    (div_pos one_pos hD_pos) ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx
    let s := Finset.univ.filter fun i : Fin m ↦ ¬ ((i : ℕ) < k - 1)
    have hsum_le : ((m - k + 1 : ℕ) : ℝ) * orderStatistic k' x ≤ ∑ i : Fin m, x i := calc
      ((m - k + 1 : ℕ) : ℝ) * orderStatistic k' x
        = ∑ _i ∈ s, orderStatistic k' x := by rw [Finset.sum_const, nsmul_eq_mul, hcard2]
      _ ≤ ∑ i ∈ s, x (Tuple.sort x i) := Finset.sum_le_sum fun i hi ↦ by
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [orderStatistic_def]; exact Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))
      _ ≤ ∑ i : Fin m, x (Tuple.sort x i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ (hx _).le
      _ = ∑ i : Fin m, x i := Fintype.sum_equiv (Tuple.sort x) _ _ fun _ ↦ rfl
    have hj_pos : 0 < orderStatistic j' x := by rw [orderStatistic_def]; exact hx _
    have hk_le : orderStatistic k' x ≤ (1 / ((m - k + 1 : ℕ) : ℝ)) * ∑ i : Fin m, x i := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hD_pos]; linarith
    linarith
  · intro ε hε
    set D : ℝ := ((m - k + 1 : ℕ) : ℝ); set δ : ℝ := min (1 / 2) (ε * D ^ 2 / (m : ℝ))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (div_pos (mul_pos hε (sq_pos_of_pos hD_pos)) hm_pos)
    have hδ_le_eps : (m : ℝ) * δ ≤ ε * D ^ 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos.le).trans_eq
        (mul_div_cancel₀ _ hm_pos.ne')
    let x : Fin m → ℝ := fun i ↦ if (i : ℕ) < k - 1 then δ else 1
    have hx_mono : Monotone x := fun a b hab ↦ by
      dsimp only [x]; split_ifs with ha hb hb <;> try exact le_rfl
      · exact (min_le_left _ _).trans (by norm_num)
      · exact absurd (lt_of_le_of_lt (Fin.mk_le_mk.mp hab) hb) ha
    have hgx : orderStatistic k' x - orderStatistic j' x = 1 - δ := by
      rw [orderStatistic_of_monotone hx_mono k', orderStatistic_of_monotone hx_mono j']
      simp [x, show ¬ ((k' : ℕ) < k - 1) from by dsimp [k']; omega,
        show (j' : ℕ) < k - 1 from by dsimp [j']; omega]
    have hsum_x : ∑ i : Fin m, x i = ((k - 1 : ℕ) : ℝ) * δ + D := by
      simp only [x, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard1, hcard2, mul_one]; rfl
    have hm_mul : (m : ℝ) * δ = ((k - 1 : ℕ) : ℝ) * δ + D * δ := by
      have hm_split : ((k - 1 : ℕ) : ℝ) + D = (m : ℝ) := by
        dsimp [D]; exact_mod_cast (by omega : (k - 1) + (m - k + 1) = m)
      linear_combination -δ * hm_split
    refine ⟨x, mem_posOrthant_iff.mpr fun i ↦ by dsimp only [x]; split_ifs <;> linarith, ?_⟩
    rw [hgx, hsum_x]; refine le_of_mul_le_mul_left ?_ hD_pos
    have hmul : D * ((1 / D - ε) * (((k - 1 : ℕ) : ℝ) * δ + D)) =
        ((k - 1 : ℕ) : ℝ) * δ + D - ε * D * ((k - 1 : ℕ) : ℝ) * δ - ε * D ^ 2 := by
      field_simp [hD_pos.ne']; ring
    have hnonneg : 0 ≤ ε * D * ((k - 1 : ℕ) : ℝ) * δ := by positivity
    linarith

/-! ### 1. Gini Coefficient ($m = 2$) -/

/-- Gini coefficient kernel $g(x_1, x_2) = |x_1 - x_2|$. -/
def giniKernel (x : Fin 2 → ℝ) : ℝ := |x 0 - x 1|

/-- Defining formula for `giniKernel`. -/
theorem giniKernel_def : giniKernel = fun x : Fin 2 → ℝ ↦ |x 0 - x 1| := by rfl

@[simp]
theorem giniKernel_apply (x : Fin 2 → ℝ) : giniKernel x = |x 0 - x 1| := by rfl

private lemma giniKernel_spec : IsNSIIGenerator 2 giniKernel ∧ nsiiConst giniKernel = 1 := by
  refine isNSIIGenerator_and_const_fin2
    (continuous_abs.measurable.comp ((meas_fin2 0).sub (meas_fin2 1)))
    (fun _ _ ↦ abs_nonneg _) (fun x _ ↦ abs_sub_comm (x 1) (x 0))
    (fun c hc _ _ ↦ by
      simp only [giniKernel_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc])
    one_pos ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx; rw [giniKernel_apply, Fin.sum_univ_two, one_mul]
    exact (abs_sub (x 0) (x 1)).trans_eq (by rw [abs_of_pos (hx 0), abs_of_pos (hx 1)])
  · intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else δ
    refine ⟨x, mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> simp [x, hδ_pos], ?_⟩
    rw [giniKernel_apply, Fin.sum_univ_two, show x 0 = 1 by simp [x],
      show x 1 = δ by simp [x], abs_of_nonneg (by linarith [min_le_left (1 / 2) (ε / 2)])]
    nlinarith [min_le_right (1 / 2) (ε / 2)]

/-- `giniKernel` is an NSII generator of order $2$. -/
theorem isNSIIGenerator_giniKernel : IsNSIIGenerator 2 giniKernel := giniKernel_spec.1

/-- Exact sharp normalizing constant $C_g = 1$ for the Gini coefficient. -/
theorem nsiiConst_giniKernel : nsiiConst giniKernel = 1 := giniKernel_spec.2

/-- Simplified NSII formula for the Gini coefficient (Table 1, row 1). -/
theorem nsii_giniKernel_eq (μX : Measure ℝ) :
    nsii giniKernel μX =
      (∫ x : Fin 2 → ℝ, |x 0 - x 1| ∂Measure.pi fun _ ↦ μX) / (2 * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_giniKernel]; simp only [Nat.cast_ofNat, mul_one, giniKernel_def]

/-- For any probability measure `μX` on `ℝ`, the NSII of `giniKernel` coincides with the standard
Gini index `ProbabilityTheory.giniIndex μX`. -/
theorem nsii_giniKernel_eq_giniIndex {μX : Measure ℝ} [IsProbabilityMeasure μX] :
    nsii giniKernel μX = ProbabilityTheory.giniIndex μX := by
  have hpi : (∫ x : Fin 2 → ℝ, |x 0 - x 1| ∂Measure.pi fun _ ↦ μX) =
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μX.prod μX) :=
    (measurePreserving_finTwoArrow μX).integral_comp' (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
  rw [nsii_giniKernel_eq, hpi, ProbabilityTheory.integral_abs_sub_prod_self,
    ProbabilityTheory.giniIndex_def]

/-! ### 2. The $m$th Gini Index ($m \ge 2$) -/

/-- The $m$th Gini index kernel $g(x_1, \ldots, x_m) = x_{m:m} - x_{1:m}$ ($m \ge 2$). -/
noncomputable def mthGiniKernel {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) : ℝ :=
  orderStatistic ⟨m - 1, by omega⟩ x - orderStatistic ⟨0, by omega⟩ x

/-- Defining formula for `mthGiniKernel`. -/
theorem mthGiniKernel_def {m : ℕ} (hm : 2 ≤ m) :
    mthGiniKernel hm = fun x : Fin m → ℝ ↦
      orderStatistic ⟨m - 1, by omega⟩ x - orderStatistic ⟨0, by omega⟩ x := by rfl

@[simp]
theorem mthGiniKernel_apply {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    mthGiniKernel hm x = orderStatistic ⟨m - 1, by omega⟩ x - orderStatistic ⟨0, by omega⟩ x := by
  rfl

/-- `mthGiniKernel hm` is an NSII generator of order $m$ for $m \ge 2$. -/
theorem isNSIIGenerator_mthGiniKernel {m : ℕ} (hm : 2 ≤ m) :
    IsNSIIGenerator m (mthGiniKernel hm) :=
  (orderStatistic_diff_bounds (j := 1) (k := m) le_rfl hm le_rfl).1

/-- Exact sharp normalizing constant $C_g = 1$ for the $m$th Gini index. -/
theorem nsiiConst_mthGiniKernel {m : ℕ} (hm : 2 ≤ m) : nsiiConst (mthGiniKernel hm) = 1 := by
  have h := (orderStatistic_diff_bounds (j := 1) (k := m) le_rfl hm le_rfl).2
  simpa [mthGiniKernel_def, show m - m + 1 = 1 by omega] using h

/-- Simplified NSII formula for the $m$th Gini index (Table 1, row 2). -/
theorem nsii_mthGiniKernel_eq {m : ℕ} (hm : 2 ≤ m) (μX : Measure ℝ) :
    nsii (mthGiniKernel hm) μX =
      (∫ x : Fin m → ℝ, orderStatistic ⟨m - 1, by omega⟩ x - orderStatistic ⟨0, by omega⟩ x
        ∂Measure.pi fun _ ↦ μX) / ((m : ℝ) * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_mthGiniKernel hm, mul_one, mthGiniKernel_def]

/-! ### 3. Extended $m$th Gini Index ($1 \le j < k \le m$) -/

/-- Extended $m$th Gini index kernel $g(x_1, \ldots, x_m) = x_{k:m} - x_{j:m}$
for $1 \le j < k \le m$. -/
noncomputable def extMthGiniKernel {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m)
    (x : Fin m → ℝ) : ℝ :=
  orderStatistic ⟨k - 1, by omega⟩ x - orderStatistic ⟨j - 1, by omega⟩ x

/-- Defining formula for `extMthGiniKernel`. -/
theorem extMthGiniKernel_def {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m) :
    extMthGiniKernel hj hjk hkm = fun x : Fin m → ℝ ↦
      orderStatistic ⟨k - 1, by omega⟩ x - orderStatistic ⟨j - 1, by omega⟩ x := by rfl

@[simp]
theorem extMthGiniKernel_apply {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m)
    (x : Fin m → ℝ) :
    extMthGiniKernel hj hjk hkm x =
      orderStatistic ⟨k - 1, by omega⟩ x - orderStatistic ⟨j - 1, by omega⟩ x := by rfl

/-- `extMthGiniKernel hj hjk hkm` is an NSII generator of order $m$. -/
theorem isNSIIGenerator_extMthGiniKernel {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m) :
    IsNSIIGenerator m (extMthGiniKernel hj hjk hkm) :=
  (orderStatistic_diff_bounds hj hjk hkm).1

/-- Exact sharp normalizing constant $C_g = (m - k + 1)^{-1}$ for the extended $m$th Gini
index. -/
theorem nsiiConst_extMthGiniKernel {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m) :
    nsiiConst (extMthGiniKernel hj hjk hkm) = 1 / ((m - k + 1 : ℕ) : ℝ) :=
  (orderStatistic_diff_bounds hj hjk hkm).2

/-- Simplified NSII formula for the extended $m$th Gini index (Table 1, row 3). -/
theorem nsii_extMthGiniKernel_eq {m j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkm : k ≤ m)
    (μX : Measure ℝ) :
    nsii (extMthGiniKernel hj hjk hkm) μX =
      (((m - k + 1 : ℕ) : ℝ) * ∫ x : Fin m → ℝ,
        orderStatistic ⟨k - 1, by omega⟩ x - orderStatistic ⟨j - 1, by omega⟩ x
        ∂Measure.pi fun _ ↦ μX) / ((m : ℝ) * ∫ t, t ∂μX) := by
  have hD : ((m - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nsii_def, nsiiConst_extMthGiniKernel hj hjk hkm, extMthGiniKernel_def]; field_simp [hD]

/-! ### 4. Linear Order-Statistic (OS) Inequality Index ($m \ge 2$) -/

/-- Linear order-statistic inequality kernel
$g(x_1, \ldots, x_m) = \sum_{k=1}^m a_k x_{k:m}$. -/
noncomputable def linearOSKernel {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, a k * orderStatistic k x

/-- Defining formula for `linearOSKernel`. -/
theorem linearOSKernel_def {m : ℕ} (a : Fin m → ℝ) :
    linearOSKernel a = fun x : Fin m → ℝ ↦ ∑ k : Fin m, a k * orderStatistic k x := by rfl

@[simp]
theorem linearOSKernel_apply {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℝ) :
    linearOSKernel a x = ∑ k : Fin m, a k * orderStatistic k x := by rfl

private lemma linearOSKernel_spec {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_sum : ∑ k : Fin m, a k = 0) (ha_mono : Monotone a)
    (ha_last : a ⟨m - 1, by omega⟩ = 1) :
    IsNSIIGenerator m (linearOSKernel a) ∧ nsiiConst (linearOSKernel a) = 1 := by
  refine isNSIIGenerator_and_const (by omega)
    (Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_orderStatistic k).const_mul (a k))
    (fun x _ ↦ by
      rw [linearOSKernel_apply]
      have hu_mono : Monotone fun k ↦ orderStatistic k x := fun _ _ hij ↦ by
        dsimp only; rw [orderStatistic_def, orderStatistic_def]; exact Tuple.monotone_sort x hij
      have hcheb := (ha_mono.monovary hu_mono).sum_mul_sum_le_card_mul_sum
      rw [ha_sum, zero_mul, Fintype.card_fin] at hcheb
      exact nonneg_of_mul_nonneg_right (by simpa only [nsmul_eq_mul] using hcheb)
        (Nat.cast_pos.mpr (by omega)))
    (fun σ x _ ↦ by simp only [linearOSKernel_apply, orderStatistic_comp_perm])
    (fun c hc x _ ↦ by
      simp only [linearOSKernel_apply, orderStatistic_smul_of_pos hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring)
    one_pos ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx; rw [linearOSKernel_apply, one_mul]
    calc ∑ k : Fin m, a k * orderStatistic k x
        ≤ ∑ k : Fin m, 1 * orderStatistic k x := Finset.sum_le_sum fun k _ ↦ by
            rw [orderStatistic_def]
            exact mul_le_mul_of_nonneg_right
              (ha_last ▸ ha_mono (Fin.mk_le_mk.mpr (by omega))) (hx (Tuple.sort x k)).le
      _ = ∑ k : Fin m, x (Tuple.sort x k) := by simp [orderStatistic_def]
      _ = ∑ i : Fin m, x i := Fintype.sum_equiv (Tuple.sort x) _ _ fun _ ↦ rfl
  · intro ε hε
    set δ : ℝ := min (1 / 2) (ε / (m : ℝ))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hm_pos)
    have hmδ : (m : ℝ) * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos.le).trans_eq
        (mul_div_cancel₀ _ hm_pos.ne')
    let last : Fin m := ⟨m - 1, by omega⟩
    let x : Fin m → ℝ := fun i ↦ if i = last then 1 else δ
    have hx_mono : Monotone x := fun i₁ i₂ hi ↦ by
      dsimp only [x]; split_ifs with h1 h2 h2 <;> try exact le_rfl
      · exfalso; apply h2; ext
        have h1' : (i₁ : ℕ) = m - 1 := congrArg Fin.val h1
        have h12 := Fin.mk_le_mk.mp hi; omega
      · linarith [min_le_left (1 / 2) (ε / (m : ℝ))]
    have hgx : linearOSKernel a x = 1 - δ := by
      trans ∑ k : Fin m, (a k * δ + if k = last then a k * (1 - δ) else 0)
      · rw [linearOSKernel_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [orderStatistic_of_monotone hx_mono k]; dsimp only [x]; split_ifs <;> ring
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
        simp only [ha_sum, zero_mul, Finset.mem_univ, ↓reduceIte, zero_add]
        rw [show last = ⟨m - 1, by omega⟩ from rfl, ha_last, one_mul]
    have hsum_x : ∑ i : Fin m, x i = 1 + ((m : ℝ) - 1) * δ := by
      trans ∑ i : Fin m, (δ + if i = last then 1 - δ else 0)
      · exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x]; split_ifs <;> ring
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq']
        simp; ring
    refine ⟨x, mem_posOrthant_iff.mpr fun i ↦ by dsimp only [x]; split_ifs <;> linarith, ?_⟩
    rw [hgx, hsum_x]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))
    nlinarith [mul_nonneg (mul_nonneg hε.le hm1) hδ_pos.le]

/-- `linearOSKernel a` is an NSII generator of order $m$ for $m \ge 2$ when $a$ is monotone
with $\sum a_k = 0$ and $a_m = 1$. -/
theorem isNSIIGenerator_linearOSKernel {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_sum : ∑ k : Fin m, a k = 0) (ha_mono : Monotone a)
    (ha_last : a ⟨m - 1, by omega⟩ = 1) :
    IsNSIIGenerator m (linearOSKernel a) :=
  (linearOSKernel_spec hm ha_sum ha_mono ha_last).1

/-- Exact sharp normalizing constant $C_g = 1$ for the linear order-statistic inequality index. -/
theorem nsiiConst_linearOSKernel {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_sum : ∑ k : Fin m, a k = 0) (ha_mono : Monotone a)
    (ha_last : a ⟨m - 1, by omega⟩ = 1) :
    nsiiConst (linearOSKernel a) = 1 :=
  (linearOSKernel_spec hm ha_sum ha_mono ha_last).2

/-- Simplified NSII formula for the linear order-statistic inequality index (Table 1, row 4). -/
theorem nsii_linearOSKernel_eq {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha_sum : ∑ k : Fin m, a k = 0) (ha_mono : Monotone a)
    (ha_last : a ⟨m - 1, by omega⟩ = 1) {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hint : Integrable id μX) :
    nsii (linearOSKernel a) μX =
      (∑ k : Fin m, a k * ∫ x : Fin m → ℝ, orderStatistic k x ∂Measure.pi fun _ ↦ μX) /
        ((m : ℝ) * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_linearOSKernel hm ha_sum ha_mono ha_last, mul_one, linearOSKernel_def]
  congr 1
  rw [integral_finsetSum _ fun k _ ↦ (integrable_orderStatistic_pi k hint).const_mul (a k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (a k) _

/-- Non-vacuity witness for the linear order-statistic inequality index with $m = 3$ and
weights $a = (-2/3, -1/3, 1)$ (Table 1, row 4). -/
theorem exists_linearOSKernel_witness :
    ∃ (m : ℕ) (hm : 2 ≤ m) (a : Fin m → ℝ),
      (∑ k : Fin m, a k = 0) ∧ Monotone a ∧ a ⟨m - 1, by omega⟩ = 1 ∧
        IsNSIIGenerator m (linearOSKernel a) ∧ nsiiConst (linearOSKernel a) = 1 := by
  let a : Fin 3 → ℝ := ![-2 / 3, -1 / 3, 1]
  have ha_sum : ∑ k : Fin 3, a k = 0 := by simp [a, Fin.sum_univ_three]; norm_num
  have ha_mono : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [a]
  have ha_last : a ⟨3 - 1, by omega⟩ = 1 := by simp [a]
  exact ⟨3, by omega, a, ha_sum, ha_mono, ha_last,
    isNSIIGenerator_linearOSKernel (by omega) ha_sum ha_mono ha_last,
    nsiiConst_linearOSKernel (by omega) ha_sum ha_mono ha_last⟩

/-! ### 5. Smoothed CV Index ($m = 2$) -/

/-- Smoothed CV (SCV) index kernel $g(x_1, x_2) = (x_1 - x_2)^2 / (x_1 + x_2)$. -/
noncomputable def scvKernel (x : Fin 2 → ℝ) : ℝ := (x 0 - x 1) ^ 2 / (x 0 + x 1)

/-- Defining formula for `scvKernel`. -/
theorem scvKernel_def : scvKernel = fun x : Fin 2 → ℝ ↦ (x 0 - x 1) ^ 2 / (x 0 + x 1) := by rfl

@[simp]
theorem scvKernel_apply (x : Fin 2 → ℝ) : scvKernel x = (x 0 - x 1) ^ 2 / (x 0 + x 1) := by rfl

private lemma scvKernel_spec : IsNSIIGenerator 2 scvKernel ∧ nsiiConst scvKernel = 1 := by
  refine isNSIIGenerator_and_const_fin2
    ((((meas_fin2 0).sub (meas_fin2 1)).pow_const 2).div ((meas_fin2 0).add (meas_fin2 1)))
    (fun x hx ↦ by
      rw [mem_posOrthant_iff] at hx; exact div_nonneg (sq_nonneg _) (add_pos (hx 0) (hx 1)).le)
    (fun x _ ↦ by
      rw [scvKernel_apply, scvKernel_apply]
      change (x 1 - x 0) ^ 2 / (x 1 + x 0) = (x 0 - x 1) ^ 2 / (x 0 + x 1); ring)
    (fun c hc x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      have hs : x 0 + x 1 ≠ 0 := (add_pos (hx 0) (hx 1)).ne'
      simp only [scvKernel_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne', hs])
    one_pos ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx
    rw [scvKernel_apply, Fin.sum_univ_two, one_mul, div_le_iff₀ (add_pos (hx 0) (hx 1))]
    nlinarith [(hx 0).le, (hx 1).le]
  · intro ε hε
    let δ : ℝ := ε / 4; have hδ_pos : 0 < δ := by positivity
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else δ
    refine ⟨x, mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> simp [x, hδ_pos], ?_⟩
    rw [scvKernel_apply, Fin.sum_univ_two, show x 0 = 1 by simp [x],
      show x 1 = δ by simp [x], le_div_iff₀ (by linarith)]
    nlinarith [(by nlinarith : (1 : ℝ) ≤ (1 + δ) ^ 2), (by dsimp [δ]; ring : 4 * δ = ε)]

/-- `scvKernel` is an NSII generator of order $2$. -/
theorem isNSIIGenerator_scvKernel : IsNSIIGenerator 2 scvKernel := scvKernel_spec.1

/-- Exact sharp normalizing constant $C_g = 1$ for the smoothed CV index. -/
theorem nsiiConst_scvKernel : nsiiConst scvKernel = 1 := scvKernel_spec.2

/-- Simplified NSII formula for the smoothed CV index (Table 1, row 5). -/
theorem nsii_scvKernel_eq (μX : Measure ℝ) :
    nsii scvKernel μX =
      (∫ x : Fin 2 → ℝ, (x 0 - x 1) ^ 2 / (x 0 + x 1) ∂Measure.pi fun _ ↦ μX) /
        (2 * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_scvKernel]; simp only [Nat.cast_ofNat, mul_one, scvKernel_def]

/-! ### 6. Power Index ($m = 2$, $p > 0$) -/

/-- Power index kernel $g(x_1, x_2) = x_1^p (x_1 + x_2)^{1-p} + x_2^p (x_1 + x_2)^{1-p}$. -/
noncomputable def powerKernel (p : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ p * (x 0 + x 1) ^ (1 - p) + x 1 ^ p * (x 0 + x 1) ^ (1 - p)

/-- Defining formula for `powerKernel`. -/
theorem powerKernel_def (p : ℝ) :
    powerKernel p = fun x : Fin 2 → ℝ ↦
      x 0 ^ p * (x 0 + x 1) ^ (1 - p) + x 1 ^ p * (x 0 + x 1) ^ (1 - p) := by rfl

@[simp]
theorem powerKernel_apply (p : ℝ) (x : Fin 2 → ℝ) :
    powerKernel p x = x 0 ^ p * (x 0 + x 1) ^ (1 - p) + x 1 ^ p * (x 0 + x 1) ^ (1 - p) := by rfl

private lemma powerKernel_spec {p : ℝ} (hp : 0 < p) :
    IsNSIIGenerator 2 (powerKernel p) ∧
      nsiiConst (powerKernel p) = max 1 ((2 : ℝ) ^ (1 - p)) := by
  refine isNSIIGenerator_and_const_fin2
    ((((meas_fin2 0).pow_const p).mul (((meas_fin2 0).add (meas_fin2 1)).pow_const (1 - p))).add
      (((meas_fin2 1).pow_const p).mul (((meas_fin2 0).add (meas_fin2 1)).pow_const (1 - p))))
    (fun x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      have hs : 0 ≤ (x 0 + x 1) ^ (1 - p) := Real.rpow_nonneg (add_pos (hx 0) (hx 1)).le _
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (hx 0).le _) hs)
        (mul_nonneg (Real.rpow_nonneg (hx 1).le _) hs))
    (fun x _ ↦ by
      rw [powerKernel_apply, powerKernel_apply]; dsimp; rw [add_comm (x 1), add_comm])
    (fun c hc x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      have hc_prod : c ^ p * c ^ (1 - p) = c := by
        rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
      simp only [powerKernel_apply, Pi.smul_apply, smul_eq_mul, ← mul_add c (x 0) (x 1),
        Real.mul_rpow hc.le (hx 0).le, Real.mul_rpow hc.le (hx 1).le,
        Real.mul_rpow hc.le (add_pos (hx 0) (hx 1)).le]
      rw [show c ^ p * x 0 ^ p * (c ^ (1 - p) * (x 0 + x 1) ^ (1 - p)) +
            c ^ p * x 1 ^ p * (c ^ (1 - p) * (x 0 + x 1) ^ (1 - p)) =
          (c ^ p * c ^ (1 - p)) * powerKernel p x by rw [powerKernel_apply]; ring,
        hc_prod, powerKernel_apply])
    (lt_max_of_lt_left one_pos) ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx; rw [powerKernel_apply, Fin.sum_univ_two]
    set s : ℝ := x 0 + x 1
    have hs : 0 < s := add_pos (hx 0) (hx 1)
    have hsp : s ^ p * s ^ (1 - p) = s := by
      rw [← Real.rpow_add hs, add_sub_cancel, Real.rpow_one]
    rcases le_total 1 p with hp1 | hp1
    · calc x 0 ^ p * s ^ (1 - p) + x 1 ^ p * s ^ (1 - p)
          = (x 0 ^ p + x 1 ^ p) * s ^ (1 - p) := by ring
        _ ≤ s ^ p * s ^ (1 - p) := mul_le_mul_of_nonneg_right
            (Real.add_rpow_le_rpow_add (hx 0).le (hx 1).le hp1) (Real.rpow_nonneg hs.le _)
        _ = 1 * s := by rw [hsp, one_mul]
        _ ≤ max 1 ((2 : ℝ) ^ (1 - p)) * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
    · have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun i : Fin 2 ↦ x i ^ p) (fun _ _ ↦ by norm_num)
        (by norm_num [Fin.sum_univ_two]) (fun i _ ↦ Real.rpow_nonneg (hx i).le p)
        ((one_le_div hp).mpr hp1)
      have hpow (i : Fin 2) : (x i ^ p) ^ (1 / p) = x i := by
        rw [← Real.rpow_mul (hx i).le, mul_one_div_cancel hp.ne', Real.rpow_one]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hpow 0, hpow 1] at hj
      have hmn : 0 ≤ (1 / 2 : ℝ) * x 0 ^ p + (1 / 2 : ℝ) * x 1 ^ p :=
        add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (hx 0).le p))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (hx 1).le p))
      have hjp := Real.rpow_le_rpow (Real.rpow_nonneg hmn _) hj hp.le
      rw [← Real.rpow_mul hmn, one_div_mul_cancel hp.ne', Real.rpow_one] at hjp
      have hhs : ((1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1) ^ p = (2 : ℝ) ^ (-p) * s ^ p := by
        rw [show (1 / 2 : ℝ) * x 0 + (1 / 2 : ℝ) * x 1 = (2 : ℝ)⁻¹ * s by dsimp [s]; ring,
          Real.mul_rpow (by norm_num) hs.le, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      have h2p : (2 : ℝ) * (2 : ℝ) ^ (-p) = (2 : ℝ) ^ (1 - p) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos, sub_eq_add_neg]
      have hsum_rpow : x 0 ^ p + x 1 ^ p ≤ (2 : ℝ) ^ (1 - p) * s ^ p := by
        have h2 := mul_le_mul_of_nonneg_left (hjp.trans_eq hhs) zero_le_two
        rw [← mul_assoc, h2p] at h2; linarith
      calc x 0 ^ p * s ^ (1 - p) + x 1 ^ p * s ^ (1 - p)
          = (x 0 ^ p + x 1 ^ p) * s ^ (1 - p) := by ring
        _ ≤ (2 : ℝ) ^ (1 - p) * s ^ p * s ^ (1 - p) :=
            mul_le_mul_of_nonneg_right hsum_rpow (Real.rpow_nonneg hs.le _)
        _ = (2 : ℝ) ^ (1 - p) * s := by rw [mul_assoc, hsp]
        _ ≤ max 1 ((2 : ℝ) ^ (1 - p)) * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
  · intro ε hε
    rcases le_total p 1 with hp1 | hp1
    · rw [max_eq_right (Real.one_le_rpow one_le_two (sub_nonneg.mpr hp1))]
      refine lb_of_attained_ones (by
        rw [powerKernel_apply]; simp only [Real.one_rpow, one_mul, one_add_one_eq_two]; linarith)
        ε hε
    · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.mpr hp1))]
      by_cases hε1 : 1 ≤ ε
      · refine ⟨fun _ ↦ 1, mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one, ?_⟩
        rw [powerKernel_apply, Fin.sum_univ_two]
        simp only [Real.one_rpow, one_mul, one_add_one_eq_two]
        have hpos : 0 ≤ (2 : ℝ) ^ (1 - p) + (2 : ℝ) ^ (1 - p) := by positivity
        nlinarith
      · push Not at hε1
        have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
        have hgt1 : 1 < (1 - ε) ^ (-(1 / p)) := by
          simpa using Real.rpow_lt_rpow_of_exponent_gt h1ε_pos (sub_lt_self 1 hε)
            (neg_lt_zero.mpr (one_div_pos.mpr hp))
        let δ : ℝ := (1 - ε) ^ (-(1 / p)) - 1
        have hδ_pos : 0 < δ := sub_pos.mpr hgt1
        let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else δ
        refine ⟨x, mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> simp [x, hδ_pos], ?_⟩
        rw [powerKernel_apply, Fin.sum_univ_two, show x 0 = 1 by simp [x],
          show x 1 = δ by simp [x], Real.one_rpow, one_mul]
        have hneg : (1 + δ) ^ (-p) = 1 - ε := by
          rw [show 1 + δ = (1 - ε) ^ (-(1 / p)) by dsimp [δ]; ring, ← Real.rpow_mul h1ε_pos.le,
            show -(1 / p) * -p = 1 by field_simp [hp.ne'], Real.rpow_one]
        have hterm1 : (1 + δ) ^ (1 - p) = (1 - ε) * (1 + δ) := by
          rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_one, hneg, mul_comm]
        have hterm2 : 0 ≤ δ ^ p * (1 + δ) ^ (1 - p) := by positivity
        linarith

/-- `powerKernel p` is an NSII generator of order $2$ for every $p > 0$. -/
theorem isNSIIGenerator_powerKernel {p : ℝ} (hp : 0 < p) : IsNSIIGenerator 2 (powerKernel p) :=
  (powerKernel_spec hp).1

/-- Exact sharp normalizing constant $C_g = \max\{1, 2^{1-p}\}$ for the power index. -/
theorem nsiiConst_powerKernel {p : ℝ} (hp : 0 < p) :
    nsiiConst (powerKernel p) = max 1 ((2 : ℝ) ^ (1 - p)) := (powerKernel_spec hp).2

/-- Simplified NSII formula for the power index (Table 1, row 6). -/
theorem nsii_powerKernel_eq {p : ℝ} (hp : 0 < p) (μX : Measure ℝ) :
    nsii (powerKernel p) μX =
      (∫ x : Fin 2 → ℝ, powerKernel p x ∂Measure.pi fun _ ↦ μX) /
        (2 * max 1 ((2 : ℝ) ^ (1 - p)) * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_powerKernel hp]; norm_num

/-! ### 7. Shannon Entropy Index ($m = 2$) -/

/-- Shannon entropy index kernel
$g(x_1, x_2) = -x_1 \log(x_1 / (x_1 + x_2)) - x_2 \log(x_2 / (x_1 + x_2))$. -/
noncomputable def shannonKernel (x : Fin 2 → ℝ) : ℝ :=
  -(x 0 * Real.log (x 0 / (x 0 + x 1))) - x 1 * Real.log (x 1 / (x 0 + x 1))

/-- Defining formula for `shannonKernel`. -/
theorem shannonKernel_def :
    shannonKernel = fun x : Fin 2 → ℝ ↦
      -(x 0 * Real.log (x 0 / (x 0 + x 1))) - x 1 * Real.log (x 1 / (x 0 + x 1)) := by rfl

@[simp]
theorem shannonKernel_apply (x : Fin 2 → ℝ) :
    shannonKernel x =
      -(x 0 * Real.log (x 0 / (x 0 + x 1))) - x 1 * Real.log (x 1 / (x 0 + x 1)) := by rfl

private lemma shannonKernel_spec :
    IsNSIIGenerator 2 shannonKernel ∧ nsiiConst shannonKernel = Real.log 2 := by
  refine isNSIIGenerator_and_const_fin2
    ((((meas_fin2 0).mul (Real.measurable_log.comp
      ((meas_fin2 0).div ((meas_fin2 0).add (meas_fin2 1))))).neg).sub
      ((meas_fin2 1).mul (Real.measurable_log.comp
        ((meas_fin2 1).div ((meas_fin2 0).add (meas_fin2 1))))))
    (fun x hx ↦ by
      rw [mem_posOrthant_iff] at hx; rw [shannonKernel_apply]
      have hs : 0 < x 0 + x 1 := add_pos (hx 0) (hx 1)
      have ht0 := mul_nonpos_of_nonneg_of_nonpos (hx 0).le
        (Real.log_nonpos (div_pos (hx 0) hs).le ((div_le_one hs).mpr (by linarith [hx 1])))
      have ht1 := mul_nonpos_of_nonneg_of_nonpos (hx 1).le
        (Real.log_nonpos (div_pos (hx 1) hs).le ((div_le_one hs).mpr (by linarith [hx 0])))
      linarith)
    (fun x _ ↦ by
      rw [shannonKernel_apply, shannonKernel_apply]; dsimp; rw [add_comm (x 1)]; ring)
    (fun c hc x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      have hs : x 0 + x 1 ≠ 0 := (add_pos (hx 0) (hx 1)).ne'
      simp only [shannonKernel_apply, Pi.smul_apply, smul_eq_mul]
      rw [show c * x 0 / (c * x 0 + c * x 1) = x 0 / (x 0 + x 1) by field_simp [hc.ne', hs],
        show c * x 1 / (c * x 0 + c * x 1) = x 1 / (x 0 + x 1) by field_simp [hc.ne', hs]]
      ring)
    (Real.log_pos one_lt_two) ?_
    (lb_of_attained_ones (by
      rw [shannonKernel_apply]; simp only [one_add_one_eq_two, one_mul, one_div, Real.log_inv]
      linarith))
  intro x hx; rw [mem_posOrthant_iff] at hx; rw [shannonKernel_apply, Fin.sum_univ_two]
  set s : ℝ := x 0 + x 1; have hs : 0 < s := add_pos (hx 0) (hx 1)
  set t : ℝ := x 0 / s; set u : ℝ := x 1 / s
  have ht_pos : 0 < t := div_pos (hx 0) hs; have hu_pos : 0 < u := div_pos (hx 1) hs
  have htu : t + u = 1 := by dsimp [t, u, s]; rw [← add_div, div_self hs.ne']
  have hm_bd (z : ℝ) (hz : 0 < z) : z * (-Real.log 2 - Real.log z) ≤ 1 / 2 - z := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 2 * z))) hz.le
    rw [Real.log_inv, Real.log_mul two_ne_zero hz.ne'] at h
    have hr : z * ((2 * z)⁻¹ - 1) = 1 / 2 - z := by field_simp [hz.ne']
    linarith
  have hunit : -t * Real.log t - u * Real.log u ≤ Real.log 2 := by
    have hsum := add_le_add (hm_bd t ht_pos) (hm_bd u hu_pos)
    rw [show t * (-Real.log 2 - Real.log t) + u * (-Real.log 2 - Real.log u) =
      -(t + u) * Real.log 2 - t * Real.log t - u * Real.log u by ring, htu] at hsum; linarith
  have hs_mul := mul_le_mul_of_nonneg_left hunit hs.le
  have hrw : s * (-t * Real.log t - u * Real.log u) = -(x 0 * Real.log t) - x 1 * Real.log u := by
    rw [show s * (-t * Real.log t - u * Real.log u) =
        -((s * t) * Real.log t) - (s * u) * Real.log u by ring,
      mul_div_cancel₀ (x 0) hs.ne', mul_div_cancel₀ (x 1) hs.ne']
  linarith

/-- `shannonKernel` is an NSII generator of order $2$. -/
theorem isNSIIGenerator_shannonKernel : IsNSIIGenerator 2 shannonKernel := shannonKernel_spec.1

/-- Exact sharp normalizing constant $C_g = \log 2$ for the Shannon entropy index. -/
theorem nsiiConst_shannonKernel : nsiiConst shannonKernel = Real.log 2 := shannonKernel_spec.2

/-- Simplified NSII formula for the Shannon entropy index (Table 1, row 7). -/
theorem nsii_shannonKernel_eq (μX : Measure ℝ) :
    nsii shannonKernel μX =
      (∫ x : Fin 2 → ℝ, shannonKernel x ∂Measure.pi fun _ ↦ μX) /
        (2 * Real.log 2 * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_shannonKernel]; norm_num

/-! ### 8. Product Index ($m = 2$) -/

/-- Product index kernel $g(x_1, x_2) = x_1 x_2 / (x_1 + x_2)$. -/
noncomputable def productKernel (x : Fin 2 → ℝ) : ℝ := x 0 * x 1 / (x 0 + x 1)

/-- Defining formula for `productKernel`. -/
theorem productKernel_def :
    productKernel = fun x : Fin 2 → ℝ ↦ x 0 * x 1 / (x 0 + x 1) := by rfl

@[simp]
theorem productKernel_apply (x : Fin 2 → ℝ) : productKernel x = x 0 * x 1 / (x 0 + x 1) := by rfl

private lemma productKernel_spec :
    IsNSIIGenerator 2 productKernel ∧ nsiiConst productKernel = 1 / 4 := by
  refine isNSIIGenerator_and_const_fin2
    (((meas_fin2 0).mul (meas_fin2 1)).div ((meas_fin2 0).add (meas_fin2 1)))
    (fun x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      exact div_nonneg (mul_nonneg (hx 0).le (hx 1).le) (add_pos (hx 0) (hx 1)).le)
    (fun x _ ↦ by rw [productKernel_apply, productKernel_apply]; dsimp; ring)
    (fun c hc x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      have hs : x 0 + x 1 ≠ 0 := (add_pos (hx 0) (hx 1)).ne'
      simp only [productKernel_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne', hs])
    (by norm_num) ?_ (lb_of_attained_ones (by rw [productKernel_apply]; norm_num))
  intro x hx; rw [mem_posOrthant_iff] at hx
  rw [productKernel_apply, Fin.sum_univ_two, div_le_iff₀ (add_pos (hx 0) (hx 1))]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- `productKernel` is an NSII generator of order $2$. -/
theorem isNSIIGenerator_productKernel : IsNSIIGenerator 2 productKernel := productKernel_spec.1

/-- Exact sharp normalizing constant $C_g = 1 / 4$ for the product index. -/
theorem nsiiConst_productKernel : nsiiConst productKernel = 1 / 4 := productKernel_spec.2

/-- Simplified NSII formula for the product index (Table 1, row 8). -/
theorem nsii_productKernel_eq (μX : Measure ℝ) :
    nsii productKernel μX =
      (2 * ∫ x : Fin 2 → ℝ, x 0 * x 1 / (x 0 + x 1) ∂Measure.pi fun _ ↦ μX) /
        ∫ t, t ∂μX := by
  rw [nsii_def, nsiiConst_productKernel, productKernel_def]; field_simp; ring

/-! ### 9. Symmetric Subcase Index ($m = 2$, $\theta = \beta > 0$) -/

/-- Symmetric subcase index kernel
$g(x_1, x_2) = x_1^\theta x_2^\beta / (x_1 + x_2)^{\theta + \beta - 1}$. -/
noncomputable def symmSubcaseKernel (θ β : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ θ * x 1 ^ β / (x 0 + x 1) ^ (θ + β - 1)

/-- Defining formula for `symmSubcaseKernel`. -/
theorem symmSubcaseKernel_def (θ β : ℝ) :
    symmSubcaseKernel θ β = fun x : Fin 2 → ℝ ↦
      x 0 ^ θ * x 1 ^ β / (x 0 + x 1) ^ (θ + β - 1) := by rfl

@[simp]
theorem symmSubcaseKernel_apply (θ β : ℝ) (x : Fin 2 → ℝ) :
    symmSubcaseKernel θ β x = x 0 ^ θ * x 1 ^ β / (x 0 + x 1) ^ (θ + β - 1) := by rfl

private lemma symmSubcase_const_eq {θ : ℝ} (hθ : 0 < θ) :
    θ ^ θ * θ ^ θ / (θ + θ) ^ (θ + θ) = ((2 : ℝ) ^ (θ + θ))⁻¹ := by
  have hθpow : 0 < θ ^ θ := Real.rpow_pos_of_pos hθ θ
  have h2pow : 0 < (2 : ℝ) ^ (θ + θ) := Real.rpow_pos_of_pos two_pos (θ + θ)
  have hden : (θ + θ) ^ (θ + θ) = (2 : ℝ) ^ (θ + θ) * (θ ^ θ * θ ^ θ) := by
    conv_lhs => arg 1; rw [← two_mul θ]
    rw [Real.rpow_add (by linarith), Real.mul_rpow zero_le_two hθ.le,
      show 2 ^ θ * θ ^ θ * (2 ^ θ * θ ^ θ) = (2 ^ θ * 2 ^ θ) * (θ ^ θ * θ ^ θ) by ring,
      ← Real.rpow_add two_pos]
  rw [hden]; field_simp [hθpow.ne', h2pow.ne']

private lemma symmSubcaseKernel_spec {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (heq : θ = β) :
    IsNSIIGenerator 2 (symmSubcaseKernel θ β) ∧
      nsiiConst (symmSubcaseKernel θ β) = θ ^ θ * β ^ β / (θ + β) ^ (θ + β) := by
  subst heq
  have hC := symmSubcase_const_eq hθ
  refine isNSIIGenerator_and_const_fin2
    ((((meas_fin2 0).pow_const θ).mul ((meas_fin2 1).pow_const θ)).div
      (((meas_fin2 0).add (meas_fin2 1)).pow_const (θ + θ - 1)))
    (fun x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hx 0).le _) (Real.rpow_nonneg (hx 1).le _))
        (Real.rpow_nonneg (add_pos (hx 0) (hx 1)).le _))
    (fun x _ ↦ by
      rw [symmSubcaseKernel_apply, symmSubcaseKernel_apply]; dsimp
      rw [mul_comm (x 1 ^ θ), add_comm (x 1)])
    (fun c hc x hx ↦ by
      rw [mem_posOrthant_iff] at hx
      have hspow : (x 0 + x 1) ^ (θ + θ - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (add_pos (hx 0) (hx 1)) _).ne'
      have hcpow : c ^ (θ + θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      have hc_ratio : c ^ θ * c ^ θ / c ^ (θ + θ - 1) = c := by
        rw [← Real.rpow_add hc, ← Real.rpow_sub hc, show θ + θ - (θ + θ - 1) = 1 by ring,
          Real.rpow_one]
      simp only [symmSubcaseKernel_apply, Pi.smul_apply, smul_eq_mul, ← mul_add c (x 0) (x 1),
        Real.mul_rpow hc.le (hx 0).le, Real.mul_rpow hc.le (hx 1).le,
        Real.mul_rpow hc.le (add_pos (hx 0) (hx 1)).le]
      rw [show c ^ θ * x 0 ^ θ * (c ^ θ * x 1 ^ θ) /
          (c ^ (θ + θ - 1) * (x 0 + x 1) ^ (θ + θ - 1)) =
          (c ^ θ * c ^ θ / c ^ (θ + θ - 1)) * (x 0 ^ θ * x 1 ^ θ / (x 0 + x 1) ^ (θ + θ - 1))
          by field_simp [hspow, hcpow], hc_ratio])
    (div_pos (mul_pos (Real.rpow_pos_of_pos hθ _) (Real.rpow_pos_of_pos hθ _))
      (Real.rpow_pos_of_pos (add_pos hθ hθ) _)) ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx; rw [symmSubcaseKernel_apply, Fin.sum_univ_two, hC]
    set s : ℝ := x 0 + x 1; have hs : 0 < s := add_pos (hx 0) (hx 1)
    have hs2_pow : (s ^ 2) ^ θ = s ^ (θ + θ) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; congr 1; ring
    have hmul_pow : (s ^ (θ + θ - 1)) * s = s ^ (θ + θ) := by
      conv_rhs => rw [show θ + θ = (θ + θ - 1) + 1 by ring]
      exact (Real.rpow_add_one hs.ne' (θ + θ - 1)).symm
    have hratio : (x 0 ^ θ * x 1 ^ θ / s ^ (θ + θ - 1)) / s = (x 0 * x 1 / s ^ 2) ^ θ := by
      rw [div_div, hmul_pow, ← Real.mul_rpow (hx 0).le (hx 1).le, ← hs2_pow,
        ← Real.div_rpow (mul_nonneg (hx 0).le (hx 1).le) (sq_nonneg s)]
    have hle14 : x 0 * x 1 / s ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hs) (by norm_num)]; nlinarith [sq_nonneg (x 0 - x 1)]
    have h14_eq : (1 / 4 : ℝ) ^ θ = ((2 : ℝ) ^ (θ + θ))⁻¹ := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
        show (-2 : ℝ) * θ = -(θ + θ) by ring, Real.rpow_neg two_pos.le]
    rw [← div_le_iff₀ hs]
    exact hratio.le.trans ((Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (hx 0).le (hx 1).le) (sq_nonneg s)) hle14 hθ.le).trans_eq h14_eq)
  · refine lb_of_attained_ones ?_
    rw [symmSubcaseKernel_apply, hC]; simp only [Real.one_rpow, one_mul, one_add_one_eq_two]
    have h2split : (2 : ℝ) ^ (θ + θ) = (2 : ℝ) ^ (θ + θ - 1) * 2 := by
      conv_lhs => rw [show θ + θ = (θ + θ - 1) + 1 by ring]
      exact Real.rpow_add_one two_ne_zero (θ + θ - 1)
    rw [h2split, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one, one_div]

/-- `symmSubcaseKernel θ β` is an NSII generator of order $2$ for $\theta = \beta > 0$. -/
theorem isNSIIGenerator_symmSubcaseKernel {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (heq : θ = β) :
    IsNSIIGenerator 2 (symmSubcaseKernel θ β) := (symmSubcaseKernel_spec hθ hβ heq).1

/-- Exact sharp normalizing constant
$C_g = \theta^\theta \beta^\beta / (\theta+\beta)^{\theta+\beta}$
for the symmetric subcase index. -/
theorem nsiiConst_symmSubcaseKernel {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (heq : θ = β) :
    nsiiConst (symmSubcaseKernel θ β) = θ ^ θ * β ^ β / (θ + β) ^ (θ + β) :=
  (symmSubcaseKernel_spec hθ hβ heq).2

/-- Simplified NSII formula for the symmetric subcase index (Table 1, row 9). -/
theorem nsii_symmSubcaseKernel_eq {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (heq : θ = β)
    (μX : Measure ℝ) :
    nsii (symmSubcaseKernel θ β) μX =
      ((θ + β) ^ (θ + β) *
        ∫ x : Fin 2 → ℝ, symmSubcaseKernel θ β x ∂Measure.pi fun _ ↦ μX) /
        (2 * θ ^ θ * β ^ β * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_symmSubcaseKernel hθ hβ heq]; norm_num
  field_simp [(Real.rpow_pos_of_pos hθ _).ne', (Real.rpow_pos_of_pos hβ _).ne',
    (Real.rpow_pos_of_pos (add_pos hθ hβ) _).ne']

/-! ### 10. Maximum Index ($m = 2$) -/

/-- Maximum index kernel $g(x_1, x_2) = \max\{x_1, x_2\}$. -/
def maxKernel (x : Fin 2 → ℝ) : ℝ := max (x 0) (x 1)

/-- Defining formula for `maxKernel`. -/
theorem maxKernel_def : maxKernel = fun x : Fin 2 → ℝ ↦ max (x 0) (x 1) := by rfl

@[simp]
theorem maxKernel_apply (x : Fin 2 → ℝ) : maxKernel x = max (x 0) (x 1) := by rfl

private lemma maxKernel_spec : IsNSIIGenerator 2 maxKernel ∧ nsiiConst maxKernel = 1 := by
  refine isNSIIGenerator_and_const_fin2 ((meas_fin2 0).max (meas_fin2 1))
    (fun x hx ↦ by rw [mem_posOrthant_iff] at hx; exact le_max_of_le_left (hx 0).le)
    (fun x _ ↦ max_comm (x 1) (x 0))
    (fun c hc x _ ↦ by
      simp only [maxKernel_apply, Pi.smul_apply, smul_eq_mul]
      exact (mul_max_of_nonneg (x 0) (x 1) hc.le).symm)
    one_pos ?_ ?_
  · intro x hx; rw [mem_posOrthant_iff] at hx; rw [maxKernel_apply, Fin.sum_univ_two, one_mul]
    exact max_le (by linarith [hx 1]) (by linarith [hx 0])
  · intro ε hε
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else ε
    refine ⟨x, mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> simp [x, hε], ?_⟩
    rw [maxKernel_apply, Fin.sum_univ_two, show x 0 = 1 by simp [x], show x 1 = ε by simp [x]]
    exact (by nlinarith [sq_nonneg ε] : (1 - ε) * (1 + ε) ≤ 1).trans (le_max_left 1 ε)

/-- `maxKernel` is an NSII generator of order $2$. -/
theorem isNSIIGenerator_maxKernel : IsNSIIGenerator 2 maxKernel := maxKernel_spec.1

/-- Exact sharp normalizing constant $C_g = 1$ for the maximum index. -/
theorem nsiiConst_maxKernel : nsiiConst maxKernel = 1 := maxKernel_spec.2

/-- Simplified NSII formula for the maximum index (Table 1, row 10). -/
theorem nsii_maxKernel_eq (μX : Measure ℝ) :
    nsii maxKernel μX =
      (∫ x : Fin 2 → ℝ, max (x 0) (x 1) ∂Measure.pi fun _ ↦ μX) / (2 * ∫ t, t ∂μX) := by
  rw [nsii_def, nsiiConst_maxKernel]; simp only [Nat.cast_ofNat, mul_one, maxKernel_def]

/-! ### 11. Minimum Index ($m = 2$) -/

/-- Minimum index kernel $g(x_1, x_2) = \min\{x_1, x_2\}$. -/
def minKernel (x : Fin 2 → ℝ) : ℝ := min (x 0) (x 1)

/-- Defining formula for `minKernel`. -/
theorem minKernel_def : minKernel = fun x : Fin 2 → ℝ ↦ min (x 0) (x 1) := by rfl

@[simp]
theorem minKernel_apply (x : Fin 2 → ℝ) : minKernel x = min (x 0) (x 1) := by rfl

private lemma minKernel_spec : IsNSIIGenerator 2 minKernel ∧ nsiiConst minKernel = 1 / 2 := by
  refine isNSIIGenerator_and_const_fin2 ((meas_fin2 0).min (meas_fin2 1))
    (fun x hx ↦ by rw [mem_posOrthant_iff] at hx; exact le_min (hx 0).le (hx 1).le)
    (fun x _ ↦ min_comm (x 1) (x 0))
    (fun c hc x _ ↦ by
      simp only [minKernel_apply, Pi.smul_apply, smul_eq_mul]
      exact (mul_min_of_nonneg (x 0) (x 1) hc.le).symm)
    (by norm_num) ?_ (lb_of_attained_ones (by rw [minKernel_apply, min_self]; norm_num))
  intro x _; rw [minKernel_apply, Fin.sum_univ_two]
  linarith [min_le_left (x 0) (x 1), min_le_right (x 0) (x 1)]

/-- `minKernel` is an NSII generator of order $2$. -/
theorem isNSIIGenerator_minKernel : IsNSIIGenerator 2 minKernel := minKernel_spec.1

/-- Exact sharp normalizing constant $C_g = 1 / 2$ for the minimum index. -/
theorem nsiiConst_minKernel : nsiiConst minKernel = 1 / 2 := minKernel_spec.2

/-- Simplified NSII formula for the minimum index (Table 1, row 11). -/
theorem nsii_minKernel_eq (μX : Measure ℝ) :
    nsii minKernel μX =
      (∫ x : Fin 2 → ℝ, min (x 0) (x 1) ∂Measure.pi fun _ ↦ μX) / ∫ t, t ∂μX := by
  rw [nsii_def, nsiiConst_minKernel, minKernel_def]; norm_num

end Papers.arxiv_2610_05621
