/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.GapBounds
public import Papers.arxiv_2610_36207.WTTripleTransforms

/-!
# Main WT-Triple Diameter and Inverse Puiseux Cardinality Bounds

Main diameter lower bound and inverse Puiseux interval-cardinality upper bound for $\gamma$-Golomb
rulers derived from WT-triples under standard Lean axioms, together with the three expected-value
convolution and $L^2$ bounds used in the main Cauchy--Schwarz--Bunyakovsky argument.

## Main declarations

* `Papers.arxiv_2610_36207.expected_sq_realConv_fatIndicator_le`: upper bound
  `∑ i, p i * ∫ x, (fatIndicator B s * ~w i)(x)^2 ≤ γ * s + (#B - γ) * β'` on the expected squared
  $L^2$ norm of the fattened-indicator window convolution.
* `Papers.arxiv_2610_36207.expected_sq_table_le_addDiam`: upper bound
  `∑ i, p i * ∫ x, t i x ^ 2 ≤ (addDiam A + 1) * (#A)^(-3/2) + α'` on the expected squared $L^2$
  norm of the stretched table ensemble at scale `σ' = (addDiam A + 1) / (#A)^(3/2)`.
* `Papers.arxiv_2610_36207.card_le_expected_inner_realConv`: lower bound
  `#B ≤ ∑ i, p i * ∫ x, (fatIndicator B s * ~w i)(x) * t i x` on the expected inner product.
* `Papers.arxiv_2610_36207.addDiam_ge_of_isWTTriple'`,
  `Papers.arxiv_2610_36207.addDiam_ge_of_isWTTriple`: explicit WT-triple lower bound on the
  additive diameter of a $\gamma$-Golomb ruler.
* `Papers.arxiv_2610_36207.addDiam_ge_puiseux_of_isWTTriple`: Puiseux expansion diameter lower
  bound when `α * β ≤ 1`.
* `Papers.arxiv_2610_36207.card_le_inverse_puiseux_of_isWTTriple`: inverse Puiseux cardinality
  upper bound `#A ≤ √(γ N) + √(α β) (γ N)^(1/4) + α β / 2 + C N^(-1/4)` for $\gamma$-Golomb rulers
  in `[1, N]`.
* `Papers.arxiv_2610_36207.card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple`,
  `Papers.arxiv_2610_36207.card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple`: sharp optimal-scaling
  cardinality-diameter inequalities `#A ≤ √(γ (addDiam A + 1)) + √(α β (#A - γ))` and
  `#A ≤ √(γ N) + √(α β (#A - γ))`.

## Source correspondence

Corresponds to Theorem 2.1 and its proof in Section 3 (including
Claim 1 and Claims 2--3 on lines 688--698) of
`main.tex` (`arXiv:2610.36207`). Line 462's parenthetical remark
`N ≥ diam(A) - 1` for `A ⊆ [1, N]` holds trivially whenever nonempty `A ⊆ [1, N]` (indeed
`addDiam A + 1 ≤ N`, which the proof of Eq. (3) uses).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Set Finset
open scoped Finset

section MainTheorem

/-- Expected squared $L^2$ norm bound for the convolution of a fattened indicator `fatIndicator B s`
of a nonempty `γ`-Golomb ruler `B` (`γ < #B`, `s > 0`) against the reversed window atoms of a
WT-triple witness:
`∑ i, p i * ∫ x, Real.realConv (fatIndicator B s) (tilde (w i)) x ^ 2 ≤ γ * s + (#B - γ) * β'`. -/
theorem expected_sq_realConv_fatIndicator_le {γ : ℕ} {B : Finset ℤ} (hB_ne : B.Nonempty)
    (hk : γ < #B) (hB_G : IsAddGolomb γ (B : Set ℤ)) {s : ℝ} (hs : 0 < s)
    {υ' α' β' σ' : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ' α' β' σ' p w t) :
    ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator B s) (tilde (w i)) x ^ 2 ≤
      (γ : ℝ) * s + ((#B : ℝ) - (γ : ℝ)) * β' := by
  rcases (isWTTripleWitness_def _ _ _ _ _ _ _).mp hw with
    ⟨_, _, _, _, _, _, _, hw_all, _, _, _, hww_nn, _⟩
  let f : ℝ → ℝ := fatIndicator B s
  have hf_int : Integrable f := integrable_fatIndicator B s
  have hf2 : Integrable (fun x ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int ⟨s, abs_fatIndicator_le B hs⟩
  let FF : ℝ → ℝ := Real.realConv f (tilde f)
  let WW : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x
  have hFF_int : Integrable FF := Real.integrable_realConv hf_int (integrable_tilde hf_int)
  have hFF_bdd : ∃ C, ∀ x, |FF x| ≤ C :=
    ⟨∫ y : ℝ, f y ^ 2, abs_realConv_tilde_le hf_int.aestronglyMeasurable hf2⟩
  have hww_int (i : Fin K) : Integrable (Real.realConv (w i) (tilde (w i))) :=
    Real.integrable_realConv (hw.integrable_w i) (integrable_tilde (hw.integrable_w i))
  have hprod_int (i : Fin K) :
      Integrable (fun x : ℝ ↦ p i * (FF x * Real.realConv (w i) (tilde (w i)) x)) :=
    (integrable_mul_of_integrable_of_bdd (hww_int i) hFF_int.aestronglyMeasurable hFF_bdd
      |>.congr (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul (p i)
  have hsum_eq :
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 =
        ∫ x : ℝ, FF x * WW x := by
    have hsq_eq (i : Fin K) :
        p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 =
          ∫ x : ℝ, p i * (FF x * Real.realConv (w i) (tilde (w i)) x) := by
      rw [integral_realConv_tilde_sq_eq_of_sq_integrable hf_int hf2 (hw.integrable_w i)
        (hw_all i).2.1, integral_const_mul]
    simp_rw [hsq_eq]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hprod_int i]
    congr 1; ext x; dsimp only [WW]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hWW_int : Integrable WW :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hww_int i).const_mul (p i)
  have hFF_WW_int : Integrable (fun x : ℝ ↦ FF x * WW x) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hprod_int i).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [WW]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring)
  have htent_int : Integrable (fun x : ℝ ↦ tent (s * x)) :=
    integrable_tent.comp_mul_left' hs.ne'
  have htent_meas : AEStronglyMeasurable (fun x : ℝ ↦ tent (s * x)) volume :=
    (continuous_tent.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have htent_bdd : ∃ C, ∀ x, |tent (s * x)| ≤ C :=
    ⟨1, fun x ↦ by rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _⟩
  have hmid_int : Integrable (fun x : ℝ ↦
      ((γ : ℝ) * s + ((#B : ℝ) - (γ : ℝ)) * s * tent (s * x)) * WW x) := by
    have heq : (fun x : ℝ ↦
        ((γ : ℝ) * s + ((#B : ℝ) - (γ : ℝ)) * s * tent (s * x)) * WW x) =
        fun x ↦ ((γ : ℝ) * s) * WW x +
          ((#B : ℝ) - (γ : ℝ)) * s * (tent (s * x) * WW x) := by ext x; ring
    rw [heq]; exact (hWW_int.const_mul _).add (((integrable_mul_of_integrable_of_bdd hWW_int
      htent_meas htent_bdd).congr
      (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _)
  have hrhs_int : Integrable (fun x : ℝ ↦
      ((γ : ℝ) * s) * WW x + ((#B : ℝ) - (γ : ℝ)) * s * β' * tent (s * x)) :=
    (hWW_int.const_mul _).add (htent_int.const_mul _)
  have hkg : (0 : ℝ) ≤ (#B : ℝ) - (γ : ℝ) := by
    have : (γ : ℝ) < (#B : ℝ) := by exact_mod_cast hk
    linarith
  calc ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2
      = ∫ x : ℝ, FF x * WW x := hsum_eq
    _ ≤ ∫ x : ℝ, ((γ : ℝ) * s + ((#B : ℝ) - (γ : ℝ)) * s * tent (s * x)) * WW x :=
          integral_mono hFF_WW_int hmid_int fun x ↦ mul_le_mul_of_nonneg_right
            (realConv_fatIndicator_tilde_le hB_ne hB_G hs x) (hww_nn x)
    _ ≤ ∫ x : ℝ, ((γ : ℝ) * s) * WW x + ((#B : ℝ) - (γ : ℝ)) * s * β' * tent (s * x) := by
          refine integral_mono hmid_int hrhs_int fun x ↦ ?_
          have hcoef : 0 ≤ ((#B : ℝ) - (γ : ℝ)) * s * tent (s * x) :=
            mul_nonneg (mul_nonneg hkg hs.le) (tent_nonneg _)
          linarith [mul_le_mul_of_nonneg_left (hw.expected_realConv_w_tilde_w_le x) hcoef]
    _ = ((γ : ℝ) * s) * (∫ x : ℝ, WW x) +
          ((#B : ℝ) - (γ : ℝ)) * s * β' * ∫ x : ℝ, tent (s * x) := by
          rw [integral_add (hWW_int.const_mul _) (htent_int.const_mul _),
            integral_const_mul, integral_const_mul]
    _ = (γ : ℝ) * s + ((#B : ℝ) - (γ : ℝ)) * β' := by
          rw [hw.integral_expected_realConv_w_tilde_w, integral_tent_mul hs]
          field_simp [hs.ne']

/-- Expected squared $L^2$ norm bound for the table atoms of a WT-triple witness at table scale
`σ' = (addDiam A + 1) / (#A)^(3/2)` (`0 < #A`):
`∑ i, p i * ∫ x, t i x ^ 2 ≤ (addDiam A + 1) * (#A)^(-3/2) + α'`. -/
theorem expected_sq_table_le_addDiam {A : Finset ℤ} (hA : 0 < #A)
    {υ' α' β' σ' : ℝ} (hσ' : σ' = ((addDiam A : ℝ) + 1) / (#A : ℝ) ^ (3 / 2 : ℝ))
    {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ' α' β' σ' p w t) :
    ∑ i : Fin K, p i * ∫ x : ℝ, t i x ^ 2 ≤
      ((addDiam A : ℝ) + 1) * (#A : ℝ) ^ (-(3 / 2 : ℝ)) + α' := by
  have hk_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA
  calc ∑ i : Fin K, p i * ∫ x : ℝ, t i x ^ 2
      ≤ σ' + α' := hw.sum_t_sq_le
    _ = ((addDiam A : ℝ) + 1) * (#A : ℝ) ^ (-(3 / 2 : ℝ)) + α' := by
          rw [hσ', Real.rpow_neg hk_pos.le, div_eq_mul_inv]

/-- Expected inner-product lower bound for `fatIndicator B s` (`B ⊆ [0, D]`, `s > 0`) against a
WT-triple witness at table scale `σ' = (D + 1) / s`:
`#B ≤ ∑ i, p i * ∫ x, Real.realConv (fatIndicator B s) (tilde (w i)) x * t i x`. -/
theorem card_le_expected_inner_realConv {B : Finset ℤ} {D : ℕ}
    (hB_Icc : ∀ b ∈ B, 0 ≤ b ∧ b ≤ (D : ℤ)) {s : ℝ} (hs : 0 < s)
    {υ' α' β' σ' : ℝ} (hσ' : σ' = ((D : ℝ) + 1) / s)
    {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ' α' β' σ' p w t) :
    (#B : ℝ) ≤ ∑ i : Fin K, p i *
        ∫ x : ℝ, Real.realConv (fatIndicator B s) (tilde (w i)) x * t i x := by
  rcases (isWTTripleWitness_def _ _ _ _ _ _ _).mp hw with
    ⟨_, _, _, _, _, _, _, hw_all, ht_all, _, _, _, _⟩
  let f : ℝ → ℝ := fatIndicator B s
  have hf_int : Integrable f := integrable_fatIndicator B s
  have hf2 : Integrable (fun x ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int ⟨s, abs_fatIndicator_le B hs⟩
  have hwt_int (i : Fin K) : Integrable (Real.realConv (w i) (t i)) :=
    Real.integrable_realConv (hw.integrable_w i) (hw.integrable_t i)
  have hwt_bdd (i : Fin K) : ∃ C, ∀ y, |Real.realConv (w i) (t i) y| ≤ C :=
    ⟨√(∫ z : ℝ, w i z ^ 2) * √(∫ z : ℝ, t i z ^ 2),
      abs_realConv_le_sqrt (hw_all i).1 (ht_all i).1 (hw_all i).2.1 (ht_all i).2.1⟩
  have hterm_int (i : Fin K) :
      Integrable (fun y : ℝ ↦ p i * (f y * Real.realConv (w i) (t i) y)) :=
    (integrable_mul_of_integrable_of_bdd hf_int (hwt_int i).aestronglyMeasurable
      (hwt_bdd i)).const_mul (p i)
  let WT : ℝ → ℝ := fun y ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) y
  have hf_WT_int : Integrable (fun y : ℝ ↦ f y * WT y) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).congr
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [WT]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsum_eq :
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x =
        ∫ y : ℝ, f y * WT y := by
    have hadj (i : Fin K) :
        p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x =
          ∫ y : ℝ, p i * (f y * Real.realConv (w i) (t i) y) := by
      rw [integral_realConv_tilde_mul_of_sq_integrable hf_int.aestronglyMeasurable
        (hw_all i).1 hf2 (hw_all i).2.1 (hw.integrable_t i), integral_const_mul]
      simp_rw [Real.realConv_comm (t i) (w i)]
    simp_rw [hadj]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    congr 1; ext y; dsimp only [WT]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmono : ∀ y : ℝ, f y ≤ f y * WT y := fun y ↦ by
    by_cases hy : y ∈ Set.Ico 0 σ'
    · exact le_mul_of_one_le_right (fatIndicator_nonneg B hs y)
        (hw.one_le_expected_realConv_w_t_Icc ⟨hy.1, hy.2.le⟩)
    · have hzero : f y = 0 := by
        refine fatIndicator_eq_zero_of_notMem_Ico hs (L := 0) (U := (D : ℤ) + 1) ?_ ?_
        · intro b hb; obtain ⟨hb0, hbD⟩ := hB_Icc b hb; exact ⟨hb0, by omega⟩
        · simpa [hσ'] using hy
      simp [hzero]
  calc (#B : ℝ)
      = ∫ y : ℝ, f y := (integral_fatIndicator B hs).symm
    _ ≤ ∫ y : ℝ, f y * WT y := integral_mono hf_int hf_WT_int hmono
    _ = ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x := hsum_eq.symm

/-- Explicit WT-triple diameter lower bound in square-root form: for any `γ`-Golomb ruler `A` with
`1 ≤ γ`, `γ + 1 ≤ #A`, and `4 * (1 + υ * √(β / α))^2 ≤ #A` where `(υ, α, β)` is a WT-triple,
`(#A)^2 / γ * (1 / (1 + (#A - γ) * √(α * β) / (#A * √#A)) - √(α * β) / √#A) - 1 ≤ addDiam A`. -/
theorem addDiam_ge_of_isWTTriple' {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : γ + 1 ≤ #A) {υ α β : ℝ}
    (hWT : IsWTTriple υ α β) (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ)) :
    (#A : ℝ) ^ 2 / (γ : ℝ) *
        (1 / (1 + ((#A : ℝ) - (γ : ℝ)) * Real.sqrt (α * β) /
          ((#A : ℝ) * Real.sqrt (#A : ℝ))) -
          Real.sqrt (α * β) / Real.sqrt (#A : ℝ)) - 1 ≤ (addDiam A : ℝ) := by
  have hυ := hWT.pos_upsilon; have hα := hWT.pos_alpha; have hβ := hWT.pos_beta
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hk_gt : γ < #A := by omega
  have hk_pos_nat : 0 < #A := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp hk_pos_nat
  obtain ⟨B, hB_ne, hB_card, hB_diam, _, _, hB_Icc, hB_G_all⟩ := exists_min_zero_translate hA_ne
  set k : ℝ := (#A : ℝ); set g : ℝ := (γ : ℝ); set r : ℝ := Real.sqrt k; set s : ℝ := k * r
  have hk_real_pos : 0 < k := by dsimp [k]; exact_mod_cast hk_pos_nat
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_real_pos
  have hs_pos : 0 < s := mul_pos hk_real_pos hr_pos
  have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_real_pos.le
  have hkr_pow : k ^ (3 / 2 : ℝ) = s := by
    rw [rpow_three_halves hk_real_pos.le, pow_succ', Real.sq_sqrt hk_real_pos.le, mul_comm]
  let τ : ℝ := g * Real.sqrt (α / β)
  have hτ_pos : 0 < τ := mul_pos hγ_pos (Real.sqrt_pos.mpr (div_pos hα hβ))
  have hWT' : IsWTTriple (υ / τ) (α / τ) (β * τ) := hWT.rescale hτ_pos
  let c : ℝ := Real.sqrt (α * β)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have hα'_eq : α / τ = c / g := by
    dsimp [τ, c]; rw [Real.sqrt_div hα.le β, Real.sqrt_mul hα.le β]
    field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr hα).ne', (Real.sqrt_pos.mpr hβ).ne']
    nlinarith [Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
  have hβ'_eq : β * τ = g * c := by
    dsimp [τ, c]; rw [Real.sqrt_div hα.le β, Real.sqrt_mul hα.le β]
    field_simp [(Real.sqrt_pos.mpr hβ).ne']; nlinarith [Real.sq_sqrt hβ.le]
  have hυ'_eq : υ / τ = υ * Real.sqrt (β / α) / g := by
    have hmul1 : Real.sqrt (α / β) * Real.sqrt (β / α) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hα.le hβ.le),
        show (α / β) * (β / α) = 1 by field_simp [hα.ne', hβ.ne'], Real.sqrt_one]
    dsimp [τ]; field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr (div_pos hα hβ)).ne']; rw [hmul1]
  set σ' : ℝ := ((addDiam A : ℝ) + 1) / s
  have hσ'_ge : 2 * (υ / τ) ≤ σ' := by
    have hnonneg : 0 ≤ 1 + υ * Real.sqrt (β / α) := by positivity
    have hsqrt_k0 : 2 * (1 + υ * Real.sqrt (β / α)) ≤ r := by
      nlinarith [show (2 * (1 + υ * Real.sqrt (β / α))) ^ 2 ≤ r ^ 2 by rw [hr_sq]; linarith]
    have het := addDiam_gt_erdosTuran hγ hk_gt hG; rw [hkr_pow] at het
    have hid : ((k ^ 2 - 2 * s) / g) / s = (r - 2) / g := by
      dsimp [s]; rw [← hr_sq]; field_simp [hγ_pos.ne', hr_pos.ne']
    have h1 : (r - 2) / g < ((addDiam A : ℝ) + 1) / s :=
      (hid ▸ div_lt_div_of_pos_right het hs_pos).trans
        (div_lt_div_of_pos_right (by linarith) hs_pos)
    have h2 : 2 * (υ / τ) ≤ (r - 2) / g := by
      rw [hυ'_eq, show 2 * (υ * Real.sqrt (β / α) / g) = (2 * (υ * Real.sqrt (β / α))) / g by ring]
      exact div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    exact h2.trans h1.le
  obtain ⟨K, p, w, t, hw⟩ := hWT'.exists_witness_of_two_mul_le hσ'_ge
  rcases (isWTTripleWitness_def _ _ _ _ _ _ _).mp hw with
    ⟨_, _, _, _, _, hp_nn, _, hw_all, ht_all, _, _, _, _⟩
  have ht_sq_le : ∑ i : Fin K, p i * ∫ x : ℝ, t i x ^ 2 ≤ σ' + α / τ := by
    have ht_claim := expected_sq_table_le_addDiam hk_pos_nat (by rw [hkr_pow]) hw
    rwa [Real.rpow_neg hk_real_pos.le, hkr_pow, ← div_eq_mul_inv] at ht_claim
  let f : ℝ → ℝ := fatIndicator B s
  have hf_int : Integrable f := integrable_fatIndicator B s
  have hf2 : Integrable (fun x ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int ⟨s, abs_fatIndicator_le B hs_pos⟩
  have hfw_int (i : Fin K) : Integrable (Real.realConv f (tilde (w i))) :=
    Real.integrable_realConv hf_int (integrable_tilde (hw.integrable_w i))
  have hfw2 (i : Fin K) : Integrable (fun x ↦ Real.realConv f (tilde (w i)) x ^ 2) :=
    integrable_sq_of_integrable_of_bdd (hfw_int i)
      ⟨√(∫ y : ℝ, f y ^ 2) * √(∫ y : ℝ, w i y ^ 2),
        abs_realConv_tilde_le_sqrt hf_int.aestronglyMeasurable (hw_all i).1 hf2 (hw_all i).2.1⟩
  have hcs_i (i : Fin K) :
      ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x ≤
        √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * √(∫ x : ℝ, t i x ^ 2) := by
    rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (sq_integral_mul_le (hfw_int i).aestronglyMeasurable
      (ht_all i).1 (hfw2 i) (ht_all i).2.1)
  have hL2_ub : ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 ≤
      g * s + (k - g) * (β * τ) := by
    simpa [k, g, hB_card] using expected_sq_realConv_fatIndicator_le hB_ne
      (hB_card.symm ▸ hk_gt) (hB_G_all γ hG) hs_pos hw
  have hinner_lb :
      k ≤ ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x := by
    simpa [k, hB_card] using card_le_expected_inner_realConv hB_Icc hs_pos
      (by rw [hB_diam] : σ' = ((addDiam B : ℝ) + 1) / s) hw
  have hcs_sum := sq_sum_mul_mul_le Finset.univ
    (a := fun i ↦ √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2))
    (b := fun i ↦ √(∫ x : ℝ, t i x ^ 2)) (fun i _ ↦ hp_nn i)
  simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs_sum
  have hsum_le : k ≤ ∑ i : Fin K, p i *
      √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * √(∫ x : ℝ, t i x ^ 2) :=
    hinner_lb.trans (Finset.sum_le_sum fun i _ ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcs_i i) (hp_nn i))
  have hprod_ineq : k ^ 2 ≤ (g * s + (k - g) * (β * τ)) * (σ' + α / τ) :=
    ((pow_le_pow_left₀ hk_real_pos.le hsum_le 2).trans hcs_sum).trans
      (mul_le_mul hL2_ub ht_sq_le
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (integral_nonneg fun _ ↦ sq_nonneg _))
        (le_trans (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hp_nn i) (integral_nonneg fun _ ↦ sq_nonneg _)) hL2_ub))
  rw [hα'_eq, hβ'_eq] at hprod_ineq
  have hkg_nn : 0 ≤ k - g := by
    have : g < k := by dsimp [g, k]; exact_mod_cast hk_gt
    linarith
  have hden_pos : 0 < g * s + (k - g) * (g * c) := by positivity
  have hstep1 : k ^ 2 / (g * s + (k - g) * (g * c)) - c / g ≤ σ' := by
    have hdiv : k ^ 2 / (g * s + (k - g) * (g * c)) ≤ σ' + c / g :=
      (div_le_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hprod_ineq)
    linarith
  have hstep2 : s * (k ^ 2 / (g * s + (k - g) * (g * c)) - c / g) - 1 ≤ (addDiam A : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 hs_pos.le
    rw [mul_div_cancel₀ _ hs_pos.ne'] at hmul; linarith
  have hden2_pos : 0 < 1 + (k - g) * c / s := by positivity
  have hid : s * (k ^ 2 / (g * s + (k - g) * (g * c)) - c / g) - 1 =
      k ^ 2 / g * (1 / (1 + (k - g) * c / s) - c / r) - 1 := by
    dsimp [s]; rw [← hr_sq]
    field_simp [hγ_pos.ne', hr_pos.ne', hden_pos.ne', hden2_pos.ne']
  rw [hid] at hstep2
  simpa [k, g, r, s, c] using hstep2

/-- Explicit WT-triple diameter lower bound: for any `γ`-Golomb ruler `A` with `1 ≤ γ`,
`γ + 1 ≤ #A`, and `4 * (1 + υ * √(β / α))^2 ≤ #A` where `(υ, α, β)` is a WT-triple,
`(#A)^2 / γ * (1 / (1 + (#A - γ) * (#A)^(-3/2) * √(α * β)) - √(α * β) / (#A)^(1/2)) - 1 ≤
  addDiam A`. -/
theorem addDiam_ge_of_isWTTriple {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : γ + 1 ≤ #A) {υ α β : ℝ}
    (hWT : IsWTTriple υ α β) (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ)) :
    (#A : ℝ) ^ 2 / (γ : ℝ) *
        (1 / (1 + ((#A : ℝ) - (γ : ℝ)) * (#A : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (α * β)) -
          Real.sqrt (α * β) / (#A : ℝ) ^ (1 / 2 : ℝ)) - 1 ≤ (addDiam A : ℝ) := by
  have hk_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hrpow1 : (#A : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (#A : ℝ) := (Real.sqrt_eq_rpow (#A : ℝ)).symm
  have hrpow3 : (#A : ℝ) ^ (-(3 / 2 : ℝ)) = ((#A : ℝ) * Real.sqrt (#A : ℝ))⁻¹ := by
    rw [Real.rpow_neg hk_pos.le, rpow_three_halves hk_pos.le, pow_succ',
      Real.sq_sqrt hk_pos.le, mul_comm]
  have hbase := addDiam_ge_of_isWTTriple' hγ hG hk hWT hk0
  rwa [hrpow1, hrpow3, show ((#A : ℝ) - (γ : ℝ)) * ((#A : ℝ) * Real.sqrt (#A : ℝ))⁻¹ *
    Real.sqrt (α * β) = ((#A : ℝ) - (γ : ℝ)) * Real.sqrt (α * β) /
      ((#A : ℝ) * Real.sqrt (#A : ℝ)) by ring]

/-- Puiseux diameter lower bound for `γ`-Golomb rulers: under `1 ≤ γ`, `γ + 1 ≤ #A`, a WT-triple
`(υ, α, β)` with `4 * (1 + υ * √(β / α))^2 ≤ #A`, and `α * β ≤ 1`,
`(#A^2 - 2 * √(α * β) * #A^(3/2) + α * β * #A + √(α * β) * (γ - α * β) * √#A +
  α * β * (α * β - 2 * γ) - γ) / γ ≤ addDiam A`. -/
theorem addDiam_ge_puiseux_of_isWTTriple {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : γ + 1 ≤ #A) {υ α β : ℝ}
    (hWT : IsWTTriple υ α β) (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ))
    (hαβ : α * β ≤ 1) :
    ((#A : ℝ) ^ 2 - 2 * Real.sqrt (α * β) * (#A : ℝ) ^ (3 / 2 : ℝ) + (α * β) * (#A : ℝ) +
      Real.sqrt (α * β) * ((γ : ℝ) - α * β) * Real.sqrt (#A : ℝ) +
      α * β * (α * β - 2 * (γ : ℝ)) - (γ : ℝ)) / (γ : ℝ) ≤ (addDiam A : ℝ) := by
  have hbase := addDiam_ge_of_isWTTriple' hγ hG hk hWT hk0
  have hαβ_pos : 0 < α * β := mul_pos hWT.pos_alpha hWT.pos_beta
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hγ_ge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hk_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hkg_ge1 : (γ : ℝ) + 1 ≤ (#A : ℝ) := by exact_mod_cast hk
  set k : ℝ := (#A : ℝ); set r : ℝ := Real.sqrt k; set g : ℝ := (γ : ℝ)
  set c : ℝ := Real.sqrt (α * β)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hαβ_pos
  have hc_sq : c ^ 2 = α * β := Real.sq_sqrt hαβ_pos.le
  have hk_eq : k = r ^ 2 := (Real.sq_sqrt hk_pos.le).symm
  have hkr : k ^ (3 / 2 : ℝ) = r ^ 3 := rpow_three_halves hk_pos.le
  let E : ℝ := c * g * (c ^ 2 - 2 * g) + g * (g - c ^ 2) * r + c * (3 * g - c ^ 2) * k
  have hE_nn : 0 ≤ E := by
    have hg_sub : 0 ≤ g - c ^ 2 := by rw [hc_sq]; linarith
    have ht1 : 0 ≤ g * (g - c ^ 2) * r := mul_nonneg (mul_nonneg hγ_pos.le hg_sub) hr_pos.le
    have ht2 : 0 ≤ (3 * g - c ^ 2) * k - g * (2 * g - c ^ 2) := by
      have hlin := mul_le_mul_of_nonneg_left hkg_ge1 (by rw [hc_sq]; linarith : 0 ≤ 3 * g - c ^ 2)
      have hpos : 0 ≤ g ^ 2 + 3 * g - c ^ 2 := by rw [hc_sq]; nlinarith
      linarith
    rw [show E = g * (g - c ^ 2) * r + c * ((3 * g - c ^ 2) * k - g * (2 * g - c ^ 2)) by
      dsimp [E]; ring]
    exact add_nonneg ht1 (mul_nonneg hc_pos.le ht2)
  have hkg_r : 0 ≤ r ^ 2 - g := by rw [← hk_eq]; linarith
  have hD_pos : 0 < r ^ 3 + c * (r ^ 2 - g) :=
    add_pos_of_pos_of_nonneg (pow_pos hr_pos 3) (mul_nonneg hc_pos.le hkg_r)
  have h1_eq : 1 + (r ^ 2 - g) * c / (r ^ 2 * r) = (r ^ 3 + c * (r ^ 2 - g)) / r ^ 3 := by
    field_simp [hr_pos.ne']
  have hid : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) - 1 =
      (r ^ 4 - 2 * c * r ^ 3 + c ^ 2 * r ^ 2 + c * (g - c ^ 2) * r +
        c ^ 2 * (c ^ 2 - 2 * g) - g) / g +
        (c ^ 2 / g) * E / (r ^ 3 + c * (r ^ 2 - g)) := by
    dsimp [E]; rw [hk_eq, h1_eq, one_div_div]
    field_simp [hγ_pos.ne', hr_pos.ne', hD_pos.ne']; ring
  have hrem_nn : 0 ≤ (c ^ 2 / g) * E / (r ^ 3 + c * (r ^ 2 - g)) :=
    div_nonneg (mul_nonneg (div_nonneg (sq_nonneg c) hγ_pos.le) hE_nn) hD_pos.le
  rw [hk_eq, show (r ^ 2) ^ 2 = r ^ 4 by ring] at hbase
  rw [hkr, ← hc_sq]
  change (k ^ 2 - 2 * c * r ^ 3 + c ^ 2 * k + c * (g - c ^ 2) * r +
    c ^ 2 * (c ^ 2 - 2 * g) - g) / g ≤ (addDiam A : ℝ)
  rw [hk_eq, show (r ^ 2) ^ 2 = r ^ 4 by ring]; linarith

private lemma sqrt_add_le_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + b / (2 * Real.sqrt a) := by
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha.le]
  have hid : 2 * Real.sqrt a * (b / (2 * Real.sqrt a)) = b := by field_simp [hsq_pos.ne']
  linarith [sq_nonneg (b / (2 * Real.sqrt a))]

private lemma inverse_puiseux_core (k r g c u B : ℝ) (hr_sq : r ^ 2 = k)
    (hr_ge1 : 1 ≤ r) (hr_ge_2c : 2 * c ≤ r) (hr_ge_B : 8 * B + 1 ≤ r)
    (hg_pos : 0 < g) (hc_pos : 0 < c) (hu_ge1 : 1 ≤ u) (hB_pos : 0 < B)
    (hB_eq : B = c ^ 3 + c * g + c ^ 2 * g + c ^ 3 * g) (hkg_nn : 0 ≤ r ^ 2 - g)
    (h_lb : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ u ^ 4 / g) :
    k ≤ u ^ 2 + c * u + c ^ 2 / 2 + (B + c ^ 3 / 8) / u + (c * B / 2) / u ^ 2 := by
  have hr_pos : 0 < r := by linarith
  have hu_pos : 0 < u := by linarith
  have hD_ge : r ^ 3 ≤ r ^ 3 + c * (r ^ 2 - g) := by
    linarith [mul_nonneg hc_pos.le hkg_nn]
  have hD_pos : 0 < r ^ 3 + c * (r ^ 2 - g) := lt_of_lt_of_le (pow_pos hr_pos 3) hD_ge
  have h1_eq : 1 + (r ^ 2 - g) * c / (r ^ 2 * r) = (r ^ 3 + c * (r ^ 2 - g)) / r ^ 3 := by
    field_simp [hr_pos.ne']
  have hr_ub_ineq : r ^ 4 * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ u ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left h_lb hg_pos.le
    calc r ^ 4 * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r)
        = g * (r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r)) := by
            field_simp [hg_pos.ne']
      _ ≤ g * (u ^ 4 / g) := hmul
      _ = u ^ 4 := by field_simp [hg_pos.ne']
  have hid_main :
      r ^ 4 * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) - (r ^ 2 - c * r) ^ 2 =
        (c * (g - c ^ 2) * r ^ 4 - c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2) /
          (r ^ 3 + c * (r ^ 2 - g)) := by
    rw [h1_eq, one_div_div]; field_simp [hr_pos.ne', hD_pos.ne']; ring
  have hrem_bd :
      -(B * r) ≤ (c * (g - c ^ 2) * r ^ 4 - c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2) /
        (r ^ 3 + c * (r ^ 2 - g)) := by
    have h0cg : 0 ≤ c * g * r ^ 4 := by positivity
    have h0c3 : 0 ≤ c ^ 3 * r ^ 4 := by positivity
    have h0c3g : 0 ≤ c ^ 3 * g * r ^ 2 := by positivity
    have h1 : -(c * (g - c ^ 2) * r ^ 4 - c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2) ≤
        (c ^ 3 + c * g) * r ^ 4 + c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2 := by linarith
    have hr4 : r ^ 4 ≤ r * (r ^ 3 + c * (r ^ 2 - g)) := by
      calc r ^ 4 = r * r ^ 3 := by ring
        _ ≤ r * (r ^ 3 + c * (r ^ 2 - g)) := mul_le_mul_of_nonneg_left hD_ge hr_pos.le
    have hr3 : r ^ 3 ≤ r * (r ^ 3 + c * (r ^ 2 - g)) := by
      calc r ^ 3 = 1 * r ^ 3 := (one_mul _).symm
        _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_right hr_ge1 (pow_pos hr_pos 3).le
        _ ≤ r * (r ^ 3 + c * (r ^ 2 - g)) := mul_le_mul_of_nonneg_left hD_ge hr_pos.le
    have hr2 : r ^ 2 ≤ r * (r ^ 3 + c * (r ^ 2 - g)) := by
      calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right hr_ge1 (sq_nonneg r)
        _ ≤ r * (r ^ 3 + c * (r ^ 2 - g)) := by rw [show r * r ^ 2 = r ^ 3 by ring]; exact hr3
    have h2 : (c ^ 3 + c * g) * r ^ 4 + c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2 ≤
        B * r * (r ^ 3 + c * (r ^ 2 - g)) := by
      have ht1 := mul_le_mul_of_nonneg_left hr4 (by positivity : 0 ≤ c ^ 3 + c * g)
      have ht2 := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ c ^ 2 * g)
      have ht3 := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ c ^ 3 * g)
      rw [hB_eq]; linarith
    have hdiv := (div_le_iff₀ hD_pos).mpr h2
    have hdiv1 := div_le_div_of_nonneg_right h1 hD_pos.le
    linarith [show -((c * (g - c ^ 2) * r ^ 4 - c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2) /
        (r ^ 3 + c * (r ^ 2 - g))) =
      (-(c * (g - c ^ 2) * r ^ 4 - c ^ 2 * g * r ^ 3 + c ^ 3 * g * r ^ 2)) /
        (r ^ 3 + c * (r ^ 2 - g)) by ring]
  have hsq_bound : (r ^ 2 - c * r) ^ 2 ≤ u ^ 4 + B * r := by linarith
  have hr_le_2u : r ≤ 2 * u := by
    have hhalf : r ^ 2 / 2 ≤ r ^ 2 - c * r := by nlinarith
    have hsq_half : (r ^ 2 / 2) ^ 2 ≤ (r ^ 2 - c * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hr4_le : r ^ 4 ≤ 4 * u ^ 4 + 4 * B * r := by linarith
    have hr2_1 : 1 ≤ r ^ 2 := by rw [← one_pow 2]; exact pow_le_pow_left₀ zero_le_one hr_ge1 2
    have hr2_4 : r ^ 2 ≤ r ^ 4 := by
      calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hr2_1 (sq_nonneg r)
        _ = r ^ 4 := by ring
    have hBr_le : 4 * B * r ≤ r ^ 4 / 2 := by nlinarith
    have hr4_8 : r ^ 4 < (2 * u) ^ 4 := by have : 0 < u ^ 4 := pow_pos hu_pos 4; linarith
    by_contra! hgt
    linarith [pow_le_pow_left₀ (by positivity) hgt.le 4]
  have hsq_u : (r ^ 2 - c * r) ^ 2 ≤ u ^ 4 + 2 * B * u := by
    linarith [mul_le_mul_of_nonneg_left hr_le_2u hB_pos.le]
  have hsqrt_1 : r ^ 2 - c * r ≤ u ^ 2 + B / u := by
    have hle := Real.le_sqrt_of_sq_le hsq_u
    have hs1 := sqrt_add_le_add_div (pow_pos hu_pos 4) (by positivity : 0 ≤ 2 * B * u)
    have h4 : Real.sqrt (u ^ 4) = u ^ 2 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg u)]
    rw [h4] at hs1
    have hdiv : 2 * B * u / (2 * u ^ 2) = B / u := by field_simp [hu_pos.ne']
    linarith
  have hr_half_le : r - c / 2 ≤ Real.sqrt (u ^ 2 + c ^ 2 / 4 + B / u) :=
    Real.le_sqrt_of_sq_le (by linarith [show (r - c / 2) ^ 2 = r ^ 2 - c * r + c ^ 2 / 4 by ring])
  have hsqrt_Y : Real.sqrt (u ^ 2 + c ^ 2 / 4 + B / u) ≤ u + (c ^ 2 / 4 + B / u) / (2 * u) := by
    have hs2 := sqrt_add_le_add_div (pow_pos hu_pos 2) (by positivity : 0 ≤ c ^ 2 / 4 + B / u)
    rw [Real.sqrt_sq hu_pos.le] at hs2; simpa [add_assoc] using hs2
  have hk_le_Y : k ≤ (u ^ 2 + c ^ 2 / 4 + B / u) +
      c * Real.sqrt (u ^ 2 + c ^ 2 / 4 + B / u) + c ^ 2 / 4 := by
    rw [← hr_sq, show r ^ 2 = (r - c / 2) ^ 2 + c * (r - c / 2) + c ^ 2 / 4 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hr_half_le hc_pos.le]
  have hmul_c := mul_le_mul_of_nonneg_left hsqrt_Y hc_pos.le
  have hexp : u ^ 2 + c ^ 2 / 4 + B / u + c * (u + (c ^ 2 / 4 + B / u) / (2 * u)) + c ^ 2 / 4 =
      u ^ 2 + c * u + c ^ 2 / 2 + (B + c ^ 3 / 8) / u + (c * B / 2) / u ^ 2 := by
    field_simp [hu_pos.ne']; ring
  linarith

/-- Inverse Puiseux cardinality upper bound: for every `γ ≥ 1` and WT-triple `(υ, α, β)`, there
exists an explicit constant `C` such that every `γ`-Golomb ruler `A ⊆ [1, N]` (`N ≥ 1`) satisfies
`#A ≤ √(γ * N) + √(α * β) * (γ * N)^(1/4) + α * β / 2 + C * N^(-1/4)`. -/
theorem card_le_inverse_puiseux_of_isWTTriple (γ : ℕ) (hγ : 1 ≤ γ)
    {υ α β : ℝ} (hWT : IsWTTriple υ α β) :
    ∃ C : ℝ, ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℤ),
      A ⊆ Finset.Icc (1 : ℤ) (N : ℤ) → IsAddGolomb γ (A : Set ℤ) →
      (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
        Real.sqrt (α * β) * ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ) +
        α * β / 2 + C * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hαβ_pos : 0 < α * β := mul_pos hWT.pos_alpha hWT.pos_beta
  let g : ℝ := (γ : ℝ); let c : ℝ := Real.sqrt (α * β)
  have hg_ge1 : 1 ≤ g := by dsimp [g]; exact_mod_cast hγ
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hαβ_pos
  have hc_sq : c ^ 2 = α * β := Real.sq_sqrt hαβ_pos.le
  let B : ℝ := c ^ 3 + c * g + c ^ 2 * g + c ^ 3 * g
  have hB_pos : 0 < B := by positivity
  let K₀ : ℝ := max (2 * c) (8 * B + 1)
  have hK₀_ge1 : 1 ≤ K₀ := le_max_of_le_right (by linarith)
  let k₀_real : ℝ := 4 * (1 + υ * Real.sqrt (β / α)) ^ 2
  let M₀ : ℕ := max (γ + 1) (max (Nat.ceil k₀_real + 1) (Nat.ceil (K₀ ^ 2) + 1))
  have hM₀_ge1 : 1 ≤ M₀ := le_trans (by omega : 1 ≤ γ + 1) (le_max_left _ _)
  let C_small : ℝ := (M₀ : ℝ) ^ 2
  let C_large : ℝ := B + c ^ 3 / 8 + c * B / 2
  refine ⟨max C_small C_large, fun N hN A hA hG ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hgN_ge1 : 1 ≤ g * (N : ℝ) := by nlinarith
  have hgN_pos : 0 < g * (N : ℝ) := by linarith
  let u : ℝ := (g * (N : ℝ)) ^ (1 / 4 : ℝ)
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow hgN_ge1 (by norm_num)
  have hu_pos : 0 < u := by linarith
  have hu_sq : u ^ 2 = Real.sqrt (g * (N : ℝ)) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hgN_pos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hu_pow4 : u ^ 4 = g * (N : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hgN_pos.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hN_inv4_pos : 0 < (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  rcases lt_or_ge #A M₀ with hk_lt | hk_ge
  · have hk_le_M₀ : (#A : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hk_lt.le
    have hM₀_ge1_real : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
    have hM₀_le : (M₀ : ℝ) ≤ Real.sqrt (g * (N : ℝ)) +
        max C_small C_large * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rcases le_or_gt (N : ℝ) ((M₀ : ℝ) ^ 4) with hN_le | hN_gt
      · have hNr : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (M₀ : ℝ) := by
          have hpow := Real.rpow_le_rpow hN_pos.le hN_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (M₀ : ℝ)),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
        have hinv : (M₀ : ℝ) ≤ C_small * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
          dsimp [C_small]; rw [sq]; exact mul_le_mul_of_nonneg_left hNr (by positivity)
        have hmul_max := mul_le_mul_of_nonneg_right (le_max_left C_small C_large) hN_inv4_pos.le
        linarith [Real.sqrt_nonneg (g * (N : ℝ))]
      · have hM_sq1 : 1 ≤ (M₀ : ℝ) ^ 2 := by nlinarith
        have hM_sq : (M₀ : ℝ) ^ 2 ≤ (M₀ : ℝ) ^ 4 := by
          rw [show (M₀ : ℝ) ^ 4 = (M₀ : ℝ) ^ 2 * (M₀ : ℝ) ^ 2 by ring]; nlinarith
        have hM_sqrt : (M₀ : ℝ) ≤ Real.sqrt (g * (N : ℝ)) :=
          Real.le_sqrt_of_sq_le (hM_sq.trans (by nlinarith))
        have hrem_nn : 0 ≤ max C_small C_large * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
          mul_nonneg ((by positivity : 0 ≤ C_small).trans (le_max_left _ _)) hN_inv4_pos.le
        linarith
    have hgoal : (#A : ℝ) ≤ u ^ 2 + c * u + c ^ 2 / 2 +
        max C_small C_large * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hmid_nn : 0 ≤ c * u + c ^ 2 / 2 := by positivity
      linarith [hu_sq ▸ hM₀_le]
    simpa only [hu_sq, hc_sq] using hgoal
  · have hγk : γ + 1 ≤ #A := le_trans (le_max_left _ _) hk_ge
    have hk0_real : k₀_real ≤ (#A : ℝ) := (Nat.le_ceil k₀_real).trans (by
      exact_mod_cast (by have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge
                         omega : Nat.ceil k₀_real ≤ #A))
    have hK₀_sq : K₀ ^ 2 ≤ (#A : ℝ) := (Nat.le_ceil (K₀ ^ 2)).trans (by
      exact_mod_cast (by have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_ge
                         omega : Nat.ceil (K₀ ^ 2) ≤ #A))
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hdiam_le : (addDiam A : ℝ) + 1 ≤ (N : ℝ) := by
      have hmin : (1 : ℤ) ≤ A.min' hA_ne := (Finset.mem_Icc.mp (hA (A.min'_mem hA_ne))).1
      have hmax : A.max' hA_ne ≤ (N : ℤ) := (Finset.mem_Icc.mp (hA (A.max'_mem hA_ne))).2
      exact_mod_cast (by rw [coe_addDiam hA_ne]; omega : (addDiam A : ℤ) + 1 ≤ (N : ℤ))
    have hWT_lb := addDiam_ge_of_isWTTriple' hγ hG hγk hWT hk0_real
    set k : ℝ := (#A : ℝ); set r : ℝ := Real.sqrt k
    have hk_pos : 0 < k := by dsimp [k]; exact_mod_cast (by omega : 0 < #A)
    have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_pos.le
    have hr_ge_K₀ : K₀ ≤ r := Real.le_sqrt_of_sq_le hK₀_sq
    have hr_ge1 : 1 ≤ r := hK₀_ge1.trans hr_ge_K₀
    have hkg_nn : 0 ≤ r ^ 2 - g := by
      have : (γ : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : γ ≤ #A)
      rw [hr_sq]; dsimp [g, k]; linarith
    have h_lb : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ u ^ 4 / g := by
      rw [← hr_sq] at hWT_lb
      have h1 : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ (N : ℝ) := by
        rw [show (r ^ 2) ^ 2 = r ^ 4 by ring] at hWT_lb; linarith
      rwa [hu_pow4, mul_div_cancel_left₀ _ (by linarith : g ≠ 0)]
    have hcore := inverse_puiseux_core k r g c u B hr_sq hr_ge1 ((le_max_left _ _).trans hr_ge_K₀)
      ((le_max_right _ _).trans hr_ge_K₀) (by linarith) hc_pos hu_ge1 hB_pos rfl hkg_nn h_lb
    have hinv_u : 1 / u ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
        (Real.rpow_le_rpow hN_pos.le (by nlinarith) (by norm_num))
    have hinv_u2 : 1 / u ^ 2 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
      (by rw [div_le_div_iff₀ (pow_pos hu_pos 2) hu_pos, one_mul, one_mul]; nlinarith :
        1 / u ^ 2 ≤ 1 / u).trans hinv_u
    have hB_term : (B + c ^ 3 / 8) / u + (c * B / 2) / u ^ 2 ≤
        C_large * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have ht1 := mul_le_mul_of_nonneg_left hinv_u (by positivity : 0 ≤ B + c ^ 3 / 8)
      have ht2 := mul_le_mul_of_nonneg_left hinv_u2 (by positivity : 0 ≤ c * B / 2)
      rw [← div_eq_mul_one_div] at ht1 ht2; dsimp [C_large]; linarith
    have hmax_term := mul_le_mul_of_nonneg_right (le_max_right C_small C_large) hN_inv4_pos.le
    have hgoal : k ≤ u ^ 2 + c * u + c ^ 2 / 2 +
        max C_small C_large * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
    simpa only [hu_sq, hc_sq] using hgoal

/-- Sharp optimal-scaling WT-triple cardinality-diameter inequality: for any `γ ≥ 1`, any
`γ`-Golomb ruler `A : Finset ℤ` with `γ + 1 ≤ #A`, and any WT-triple `(υ, α, β)` satisfying
`4 * (1 + υ * √(β / α))^2 ≤ #A`,
`(#A : ℝ) ≤ √(γ * (addDiam A + 1)) + √(α * β * (#A - γ))`. -/
theorem card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : γ + 1 ≤ #A) {υ α β : ℝ}
    (hWT : IsWTTriple υ α β) (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ)) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * ((addDiam A : ℝ) + 1)) +
      Real.sqrt (α * β * ((#A : ℝ) - (γ : ℝ))) := by
  have hυ := hWT.pos_upsilon; have hα := hWT.pos_alpha; have hβ := hWT.pos_beta
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hk_gt : γ < #A := by omega
  have hk_pos_nat : 0 < #A := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp hk_pos_nat
  obtain ⟨B, hB_ne, hB_card, hB_diam, _, _, hB_Icc, hB_G_all⟩ := exists_min_zero_translate hA_ne
  set k : ℝ := (#A : ℝ); set g : ℝ := (γ : ℝ); set D1 : ℝ := (addDiam A : ℝ) + 1
  have hk_real_pos : 0 < k := by dsimp [k]; exact_mod_cast hk_pos_nat
  have hkg_pos : 0 < k - g := by
    have : g < k := by dsimp [g, k]; exact_mod_cast hk_gt
    linarith
  have hD1_pos : 0 < D1 := by
    have : (0 : ℝ) ≤ (addDiam A : ℝ) := Nat.cast_nonneg _
    dsimp [D1]; linarith
  have hR_pos : 0 < (k - g) * β * D1 := mul_pos (mul_pos hkg_pos hβ) hD1_pos
  set R : ℝ := (k - g) * β * D1
  let τ : ℝ := Real.sqrt (g * α / R)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (div_pos (mul_pos hγ_pos hα) hR_pos)
  have hτ_sq : τ ^ 2 = g * α / R := Real.sq_sqrt (div_pos (mul_pos hγ_pos hα) hR_pos).le
  have h2υ_le : 2 * υ ≤ τ * D1 := by
    set r : ℝ := Real.sqrt k
    have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_real_pos.le
    set z : ℝ := υ * Real.sqrt (β / α)
    have hz_pos : 0 < z := mul_pos hυ (Real.sqrt_pos.mpr (div_pos hβ hα))
    have hz_sq : z ^ 2 = υ ^ 2 * (β / α) := by
      dsimp [z]; rw [mul_pow, Real.sq_sqrt (div_pos hβ hα).le]
    have h2z_le : 2 * (1 + z) ≤ r := by
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have h0 : 0 ≤ 2 * (1 + z) := by linarith
      have hsq : (2 * (1 + z)) ^ 2 ≤ r ^ 2 := by
        rw [hr_sq]; linarith [show (2 * (1 + z)) ^ 2 = 4 * (1 + z) ^ 2 by ring]
      nlinarith
    have h1z_le : 1 + 2 * z ≤ r - 1 := by linarith
    have h4z2_lt : 4 * z ^ 2 < k - 2 * r := by
      have hsq : (1 + 2 * z) ^ 2 ≤ (r - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h1z_le 2
      have hlin : 1 + 4 * z + 4 * z ^ 2 ≤ k - 2 * r + 1 := by
        linarith [show (1 + 2 * z) ^ 2 = 1 + 4 * z + 4 * z ^ 2 by ring,
          show (r - 1) ^ 2 = r ^ 2 - 2 * r + 1 by ring, hr_sq]
      linarith
    have het := addDiam_gt_erdosTuran hγ hk_gt hG
    have hkr_pow : k ^ (3 / 2 : ℝ) = k * r := by
      rw [rpow_three_halves hk_real_pos.le, pow_succ', hr_sq, mul_comm]
    have het' : (k ^ 2 - 2 * k * r) / g < D1 := by
      rw [hkr_pow] at het
      change (k ^ 2 - 2 * (k * r)) / g < (addDiam A : ℝ) at het
      dsimp [D1]; linarith [show (k ^ 2 - 2 * k * r) / g = (k ^ 2 - 2 * (k * r)) / g by ring]
    have hkg_lt_k : k - g < k := by linarith
    have h4z2_bound : 4 * z ^ 2 * (k - g) / g < D1 := by
      have h1 : 4 * z ^ 2 * (k - g) ≤ 4 * z ^ 2 * k :=
        mul_le_mul_of_nonneg_left hkg_lt_k.le (by positivity)
      have h2 : 4 * z ^ 2 * k < k ^ 2 - 2 * k * r := by
        have := mul_lt_mul_of_pos_right h4z2_lt hk_real_pos
        linarith [show (k - 2 * r) * k = k ^ 2 - 2 * k * r by ring]
      exact (div_lt_div_iff_of_pos_right hγ_pos).mpr (h1.trans_lt h2) |>.trans het'
    have h4υ_le : (2 * υ) ^ 2 ≤ (τ * D1) ^ 2 := by
      have hτD_sq : (τ * D1) ^ 2 = g * α * D1 / ((k - g) * β) := by
        rw [mul_pow, hτ_sq]; dsimp [R]; field_simp [hkg_pos.ne', hβ.ne', hD1_pos.ne']
      have h4υ_eq : (2 * υ) ^ 2 = 4 * z ^ 2 * (α / β) := by
        rw [hz_sq]; field_simp [hα.ne', hβ.ne']; ring
      rw [hτD_sq, h4υ_eq, le_div_iff₀ (mul_pos hkg_pos hβ)]
      have hmul2 := mul_lt_mul_of_pos_right h4z2_bound (mul_pos hγ_pos hα)
      have hL2 : 4 * z ^ 2 * (k - g) / g * (g * α) = 4 * z ^ 2 * (α / β) * ((k - g) * β) := by
        field_simp [hγ_pos.ne', hα.ne', hβ.ne']
      linarith
    have h2υ_nn : 0 ≤ 2 * υ := by positivity
    have hτD_nn : 0 ≤ τ * D1 := by positivity
    nlinarith
  have hWT' : IsWTTriple (υ / τ) (α / τ) (β * τ) := hWT.rescale hτ_pos
  have hσ'_ge : 2 * (υ / τ) ≤ D1 := by
    rw [mul_div_assoc', div_le_iff₀ hτ_pos]; linarith [h2υ_le]
  obtain ⟨K, p, w, t, hw⟩ := hWT'.exists_witness_of_two_mul_le hσ'_ge
  rcases (isWTTripleWitness_def _ _ _ _ _ _ _).mp hw with
    ⟨_, _, _, _, _, hp_nn, _, hw_all, ht_all, _, _, _, _⟩
  have ht_sq_le : ∑ i : Fin K, p i * ∫ x : ℝ, t i x ^ 2 ≤ D1 + α / τ := hw.sum_t_sq_le
  let f : ℝ → ℝ := fatIndicator B 1
  have hf_int : Integrable f := integrable_fatIndicator B 1
  have hf2 : Integrable (fun x ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int ⟨1, abs_fatIndicator_le B zero_lt_one⟩
  have hfw_int (i : Fin K) : Integrable (Real.realConv f (tilde (w i))) :=
    Real.integrable_realConv hf_int (integrable_tilde (hw.integrable_w i))
  have hfw2 (i : Fin K) : Integrable (fun x ↦ Real.realConv f (tilde (w i)) x ^ 2) :=
    integrable_sq_of_integrable_of_bdd (hfw_int i)
      ⟨√(∫ y : ℝ, f y ^ 2) * √(∫ y : ℝ, w i y ^ 2),
        abs_realConv_tilde_le_sqrt hf_int.aestronglyMeasurable (hw_all i).1 hf2 (hw_all i).2.1⟩
  have hcs_i (i : Fin K) :
      ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x ≤
        √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * √(∫ x : ℝ, t i x ^ 2) := by
    rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (sq_integral_mul_le (hfw_int i).aestronglyMeasurable
      (ht_all i).1 (hfw2 i) (ht_all i).2.1)
  have hL2_ub : ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 ≤
      g * 1 + (k - g) * (β * τ) := by
    simpa [k, g, hB_card] using expected_sq_realConv_fatIndicator_le hB_ne
      (hB_card.symm ▸ hk_gt) (hB_G_all γ hG) zero_lt_one hw
  have hinner_lb :
      k ≤ ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x := by
    simpa [k, hB_card] using card_le_expected_inner_realConv hB_Icc zero_lt_one
      (by rw [hB_diam, div_one] : D1 = ((addDiam B : ℝ) + 1) / 1) hw
  have hcs_sum := sq_sum_mul_mul_le Finset.univ
    (a := fun i ↦ √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2))
    (b := fun i ↦ √(∫ x : ℝ, t i x ^ 2)) (fun i _ ↦ hp_nn i)
  simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs_sum
  have hsum_le : k ≤ ∑ i : Fin K, p i *
      √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * √(∫ x : ℝ, t i x ^ 2) :=
    hinner_lb.trans (Finset.sum_le_sum fun i _ ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcs_i i) (hp_nn i))
  have hprod_ineq : k ^ 2 ≤ (g + (k - g) * (β * τ)) * (D1 + α / τ) := by
    have h := ((pow_le_pow_left₀ hk_real_pos.le hsum_le 2).trans hcs_sum).trans
      (mul_le_mul hL2_ub ht_sq_le
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (integral_nonneg fun _ ↦ sq_nonneg _))
        (le_trans (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hp_nn i) (integral_nonneg fun _ ↦ sq_nonneg _)) hL2_ub))
    simpa only [mul_one] using h
  set P : ℝ := g * D1; set Q : ℝ := α * β * (k - g)
  have hP_nn : 0 ≤ P := mul_nonneg hγ_pos.le hD1_pos.le
  have hQ_nn : 0 ≤ Q := mul_nonneg (mul_nonneg hα.le hβ.le) hkg_pos.le
  have hRτ_sq : (R * τ) ^ 2 = P * Q := by
    rw [mul_pow, hτ_sq]; dsimp [R, P, Q]; field_simp [hR_pos.ne']
  have hRτ_eq : R * τ = Real.sqrt P * Real.sqrt Q := by
    rw [← Real.sqrt_mul hP_nn, ← hRτ_sq, Real.sqrt_sq (mul_nonneg hR_pos.le hτ_pos.le)]
  have hga_div : g * α / τ = R * τ := by
    have hτ2 : g * α = R * τ ^ 2 := by rw [hτ_sq]; field_simp [hR_pos.ne']
    rw [hτ2]; field_simp [hτ_pos.ne']
  have hexp : (g + (k - g) * (β * τ)) * (D1 + α / τ) = (Real.sqrt P + Real.sqrt Q) ^ 2 := by
    have hid : (g + (k - g) * (β * τ)) * (D1 + α / τ) =
        P + Q + (g * α / τ + R * τ) := by
      dsimp [P, Q, R]; field_simp [hτ_pos.ne']; ring
    rw [hid, hga_div, hRτ_eq]
    have hP_sq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP_nn
    have hQ_sq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ_nn
    linarith [show (Real.sqrt P + Real.sqrt Q) ^ 2 =
      Real.sqrt P ^ 2 + Real.sqrt Q ^ 2 + 2 * (Real.sqrt P * Real.sqrt Q) by ring]
  rw [hexp] at hprod_ineq
  have hsum_nn : 0 ≤ Real.sqrt P + Real.sqrt Q :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hk_le : k ≤ Real.sqrt P + Real.sqrt Q := by nlinarith
  simpa only [k, P, Q, g, D1] using hk_le

/-- Sharp optimal-scaling WT-triple interval-cardinality inequality: for any `γ ≥ 1`, any
`γ`-Golomb ruler `A ⊆ Finset.Icc 1 N` with `γ + 1 ≤ #A`, and any WT-triple `(υ, α, β)` satisfying
`4 * (1 + υ * √(β / α))^2 ≤ #A`, `(#A : ℝ) ≤ √(γ * N) + √(α * β * (#A - γ))`. -/
theorem card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple {γ N : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hG : IsAddGolomb γ (A : Set ℤ)) (hk : γ + 1 ≤ #A)
    {υ α β : ℝ} (hWT : IsWTTriple υ α β)
    (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ)) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
      Real.sqrt (α * β * ((#A : ℝ) - (γ : ℝ))) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdiam_le : (addDiam A : ℝ) + 1 ≤ (N : ℝ) := by
    have hmin : (1 : ℤ) ≤ A.min' hA_ne := (Finset.mem_Icc.mp (hA (A.min'_mem hA_ne))).1
    have hmax : A.max' hA_ne ≤ (N : ℤ) := (Finset.mem_Icc.mp (hA (A.max'_mem hA_ne))).2
    exact_mod_cast (by rw [coe_addDiam hA_ne]; omega : (addDiam A : ℤ) + 1 ≤ (N : ℤ))
  have hbase := card_le_sqrt_addDiam_add_sqrt_sub_of_isWTTriple hγ hG hk hWT hk0
  have hsqrt_le : Real.sqrt ((γ : ℝ) * ((addDiam A : ℝ) + 1)) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam_le (Nat.cast_nonneg γ))
  linarith

end MainTheorem

end Papers.arxiv_2610_36207
