module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unate Total Influence Bound and `p`-Biased Friedgut Junta Theorem

This module provides self-contained analytical tools used in Section 5 (`monotonicity/`) and
Appendix C (`appendix/s.ordered.tex`) of arXiv:2604.22742:

* `coordDeriv`, `biasedFourierCoeff_singleton_eq_sqrt_mul_coordDeriv`,
  `biasedFourierCoeff_coordDeriv`, `biasedInfluence_eq_abs_fourier_singleton_of_unate`
* `unate_total_influence_le_sqrt`, `ordered_total_influence_le_sqrt` (**Lemma 5.1** &
  **Lemma 5.7**): `I^{(p)}[f] ≤ √(n / (p * (1 - p)))` for every unate (or monotone) Boolean `f`
* `biased_bonami_beckner_2_4`: elementary `p`-biased `(2, 4, ρ)` hypercontractivity
* `biased_friedgut_junta`: `p`-biased Friedgut Junta Theorem preserving monotonicity via
  deterministic conditional-expectation rounding
-/

public section

open scoped BigOperators
open Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Discrete Coordinate Derivative and Total Influence Bound for Unate Functions -/

/-- Discrete coordinate derivative `D_i f(x) = f(x[i := 1]) - f(x[i := 0])`. -/
@[expose] def coordDeriv {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι)
    (x : ι → Bool) : ℝ :=
  f (Function.update x i true) - f (Function.update x i false)

theorem coordDeriv_update_self {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι)
    (x : ι → Bool) (b : Bool) :
    coordDeriv f i (Function.update x i b) = coordDeriv f i x := by
  simp [coordDeriv]

/-- Nonnegativity of `p`-biased coordinate influence for `p ∈ [0, 1]`. -/
theorem biasedInfluence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) (i : ι) :
    0 ≤ biasedInfluence p f i :=
  influence_nonneg (bernoulliWeight_nonneg hp0 hp1) f i

private theorem biasedChiSingle_true (p : ℝ) :
    biasedChiSingle p true = (1 - p) / Real.sqrt (p * (1 - p)) := by
  simp [biasedChiSingle_eq, bitVal]

private theorem biasedChiSingle_false (p : ℝ) :
    biasedChiSingle p false = -p / Real.sqrt (p * (1 - p)) := by
  simp [biasedChiSingle_eq, bitVal]

private theorem mul_biasedChiSingle_true {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * biasedChiSingle p true = Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedChiSingle_true]
  field_simp [hs.ne']
  rw [Real.sq_sqrt (mul_pos hp0 h1p).le]

private theorem mul_biasedChiSingle_false {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedChiSingle p false = -Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedChiSingle_false]
  field_simp [hs.ne']
  rw [Real.sq_sqrt (mul_pos hp0 h1p).le]

private theorem biasedChiSingle_true_mul_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    biasedChiSingle p true * Real.sqrt (p * (1 - p)) = 1 - p := by
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1))
  rw [biasedChiSingle_true, div_mul_cancel₀ _ hs.ne']

private theorem biasedChiSingle_false_mul_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    biasedChiSingle p false * Real.sqrt (p * (1 - p)) = -p := by
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1))
  rw [biasedChiSingle_false, div_mul_cancel₀ _ hs.ne']

/-- Coordinatewise conditioning identity for `bernoulliAverage`. -/
private theorem bernoulliAverage_update_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (g : (ι → Bool) → ℝ) (i : ι) :
    bernoulliAverage p g =
      bernoulliAverage p (fun x =>
        p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) := by
  simp only [bernoulliAverage]
  have hw (x : ι → Bool) :
      (1 - p) * bernoulliWeight p (Function.update x i true) =
        p * bernoulliWeight p (Function.update x i false) := by
    have hR (b : Bool) :
        ∏ j ∈ Finset.univ.erase i, (if Function.update x i b j = true then p else 1 - p) =
          ∏ j ∈ Finset.univ.erase i, (if x j = true then p else 1 - p) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [bernoulliWeight, bernoulliWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hR, hR]
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; ring
  have hsplit (h : (ι → Bool) → ℝ) :
      2 * ∑ x : ι → Bool, h x =
        ∑ x : ι → Bool, (h (Function.update x i true) + h (Function.update x i false)) := by
    have h1 := sum_update_false_add_update_true i h
    have hcomm : ∑ x : ι → Bool, (h (Function.update x i false) + h (Function.update x i true)) =
        ∑ x : ι → Bool, (h (Function.update x i true) + h (Function.update x i false)) :=
      Finset.sum_congr rfl fun x _ => add_comm _ _
    linarith
  have h1 := hsplit (fun x => bernoulliWeight p x * g x)
  have h2 := hsplit (fun x => bernoulliWeight p x *
    (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)))
  have hpt (x : ι → Bool) :
      bernoulliWeight p (Function.update x i true) * g (Function.update x i true) +
        bernoulliWeight p (Function.update x i false) * g (Function.update x i false) =
      bernoulliWeight p (Function.update x i true) *
          (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) +
        bernoulliWeight p (Function.update x i false) *
          (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) := by
    linear_combination (g (Function.update x i true) - g (Function.update x i false)) * hw x
  have hsum : ∑ x : ι → Bool,
        (bernoulliWeight p (Function.update x i true) * g (Function.update x i true) +
          bernoulliWeight p (Function.update x i false) * g (Function.update x i false)) =
      ∑ x : ι → Bool,
        (bernoulliWeight p (Function.update x i true) *
            (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false)) +
          bernoulliWeight p (Function.update x i false) *
            (p * g (Function.update x i true) + (1 - p) * g (Function.update x i false))) :=
    Finset.sum_congr rfl fun x _ => hpt x
  simp only [Function.update_idem] at h2
  linarith

/-- Expectation identity: `f̂^{(p)}({i}) = √(p(1-p)) * E_{μ_p}[D_i f]`. -/
theorem biasedFourierCoeff_singleton_eq_sqrt_mul_coordDeriv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedFourierCoeff p f {i} =
      Real.sqrt (p * (1 - p)) * bernoulliAverage p (coordDeriv f i) := by
  rw [biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage,
    bernoulliAverage_update_split p _ i]
  simp only [biasedChi_eq_prod, Finset.prod_singleton, Function.update_self]
  have hpt := mul_biasedChiSingle_true hp0 hp1
  have hpf := mul_biasedChiSingle_false hp0 hp1
  simp only [bernoulliAverage, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [coordDeriv]
  linear_combination bernoulliWeight p x * f (Function.update x i true) * hpt +
    bernoulliWeight p x * f (Function.update x i false) * hpf

/-- For any Boolean `f`, `E_{μ_p}[(D_i f)^2] = Inf_i^{(p)}[f]`. -/
theorem bernoulliAverage_coordDeriv_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → Bool) (i : ι) :
    bernoulliAverage p (fun x => coordDeriv (boolReal f) i x ^ 2) =
      biasedInfluence p (boolReal f) i := by
  rw [biasedInfluence_eq_update]; rfl

/-- Fourier coefficients of `D_i f`: for `i ∉ S`, `f̂^{(p)}(insert i S) = √(p(1-p)) (D_i f)^(S)`,
and for `i ∈ S`, `(D_i f)^(S) = 0`. -/
theorem biasedFourierCoeff_coordDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (i : ι) (S : Finset ι) :
    (i ∈ S → biasedFourierCoeff p (coordDeriv f i) S = 0) ∧
    (i ∉ S → biasedFourierCoeff p f (insert i S) =
      Real.sqrt (p * (1 - p)) * biasedFourierCoeff p (coordDeriv f i) S) := by
  have hpt := mul_biasedChiSingle_true hp0 hp1
  have hpf := mul_biasedChiSingle_false hp0 hp1
  constructor
  · intro hi
    rw [biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage,
      bernoulliAverage_update_split p _ i]
    have hchi (x : ι → Bool) (b : Bool) :
        biasedChi p S (Function.update x i b) =
          biasedChiSingle p b * biasedChi p (S.erase i) x := by
      rw [biasedChi_eq_prod, ← Finset.mul_prod_erase _ _ hi, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [coordDeriv_update_self, hchi, bernoulliAverage]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : p * (coordDeriv f i x * (biasedChiSingle p true * biasedChi p (S.erase i) x)) +
        (1 - p) * (coordDeriv f i x * (biasedChiSingle p false * biasedChi p (S.erase i) x)) =
        0 := by
      linear_combination coordDeriv f i x * biasedChi p (S.erase i) x * (hpt + hpf)
    rw [h0, mul_zero]
  · intro hi
    rw [biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage,
      bernoulliAverage_update_split p _ i]
    have hchi (x : ι → Bool) (b : Bool) :
        biasedChi p (insert i S) (Function.update x i b) =
          biasedChiSingle p b * biasedChi p S x := by
      rw [biasedChi_eq_prod, Finset.prod_insert hi, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
    simp only [hchi, biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage, bernoulliAverage,
      Finset.mul_sum, coordDeriv]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p * (f (Function.update x i true) * (biasedChiSingle p true * biasedChi p S x)) +
        (1 - p) * (f (Function.update x i false) * (biasedChiSingle p false * biasedChi p S x)) =
        Real.sqrt (p * (1 - p)) *
          ((f (Function.update x i true) - f (Function.update x i false)) * biasedChi p S x) := by
      linear_combination (f (Function.update x i true) * biasedChi p S x) * hpt +
        (f (Function.update x i false) * biasedChi p S x) * hpf
    rw [h1]; ring

/-- For a unate Boolean function `f`, `Inf_i^{(p)}[f] = |f̂^{(p)}({i})| / √(p(1-p))`. -/
theorem biasedInfluence_eq_abs_fourier_singleton_of_unate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → Bool} (hf : IsUnate f) (i : ι) :
    biasedInfluence p (boolReal f) i =
      |biasedFourierCoeff p (boolReal f) {i}| / Real.sqrt (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedFourierCoeff_singleton_eq_sqrt_mul_coordDeriv hp0 hp1, abs_mul, abs_of_pos hs,
    mul_div_cancel_left₀ _ hs.ne', biasedInfluence_eq_update]
  rcases hf i with hinc | hdec
  · have hnonneg (x : ι → Bool) : 0 ≤ coordDeriv (boolReal f) i x := by
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) := hinc x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolReal_eq_bitVal, bitVal, h0, h1] at hle ⊢
      · norm_num
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
    have hsq_eq (x : ι → Bool) :
        coordDeriv (boolReal f) i x ^ 2 = coordDeriv (boolReal f) i x := by
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) := hinc x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolReal_eq_bitVal, bitVal, h0, h1] at hle ⊢
      · norm_num
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
    have havg_nn : 0 ≤ bernoulliAverage p (coordDeriv (boolReal f) i) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (hnonneg x)
    rw [abs_of_nonneg havg_nn]
    simp only [bernoulliAverage]
    exact Finset.sum_congr rfl fun x _ => by rw [← hsq_eq x]; rfl
  · have hnonpos (x : ι → Bool) : coordDeriv (boolReal f) i x ≤ 0 := by
      have hle : f (Function.update x i true) ≤ f (Function.update x i false) := hdec x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolReal_eq_bitVal, bitVal, h0, h1] at hle ⊢
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
      · norm_num
    have hsq_eq (x : ι → Bool) :
        coordDeriv (boolReal f) i x ^ 2 = -coordDeriv (boolReal f) i x := by
      have hle : f (Function.update x i true) ≤ f (Function.update x i false) := hdec x
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true) <;>
        simp only [coordDeriv, boolReal_eq_bitVal, bitVal, h0, h1] at hle ⊢
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
      · norm_num
    have havg_np : bernoulliAverage p (coordDeriv (boolReal f) i) ≤ 0 :=
      Finset.sum_nonpos fun x _ =>
        mul_nonpos_of_nonneg_of_nonpos (bernoulliWeight_nonneg hp0.le hp1.le x) (hnonpos x)
    rw [abs_of_nonpos havg_np]
    simp only [bernoulliAverage, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_neg, ← hsq_eq x]; rfl

/-- **Lemma 5.7** (`monotonicity/s.unate.tex:258-262`, generalizing **Lemma 5.1**):
for any `p ∈ (0, 1)` and any unate Boolean function `f : {0, 1}^n → {0, 1}`,
`I^{(p)}[f] ≤ √(n / (p * (1 - p)))`. -/
theorem unate_total_influence_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → Bool} (hf : IsUnate f) :
    biasedTotalInfluence p (boolReal f) ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (p * (1 - p))) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  rw [biasedTotalInfluence_eq_sum]
  have hrew : ∑ i : ι, influence (bernoulliWeight p) (boolReal f) i =
      (∑ i : ι, |biasedFourierCoeff p (boolReal f) {i}|) / Real.sqrt (p * (1 - p)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ =>
      biasedInfluence_eq_abs_fourier_singleton_of_unate hp0 hp1 hf i
  rw [hrew, Real.sqrt_div (Nat.cast_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |biasedFourierCoeff p (boolReal f) {i}|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hsum_sq : ∑ i : ι, biasedFourierCoeff p (boolReal f) {i} ^ 2 ≤ 1 := by
    have hsub : ∑ i : ι, biasedFourierCoeff p (boolReal f) {i} ^ 2 ≤
        ∑ S : Finset ι, biasedFourierCoeff p (boolReal f) S ^ 2 := by
      have hinj : ∑ i : ι, biasedFourierCoeff p (boolReal f) {i} ^ 2 =
          ∑ S ∈ Finset.univ.image (fun i : ι => ({i} : Finset ι)),
            biasedFourierCoeff p (boolReal f) S ^ 2 :=
        (Finset.sum_image (f := fun S : Finset ι => biasedFourierCoeff p (boolReal f) S ^ 2)
          (fun _ _ _ _ h => Finset.singleton_injective h)).symm
      rw [hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hpar := biased_parseval hp0 hp1 (boolReal f)
    have hle1 : bernoulliAverage p (fun x => boolReal f x ^ 2) ≤ 1 := by
      calc bernoulliAverage p (fun x => boolReal f x ^ 2)
          ≤ bernoulliAverage p (fun _ => (1 : ℝ)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by dsimp only; rw [boolReal_sq]; simp only [boolReal_eq_bitVal]
                  cases f x <;> norm_num [bitVal])
              (bernoulliWeight_nonneg hp0.le hp1.le x)
        _ = 1 := by
            simp only [bernoulliAverage, mul_one]
            simpa [prodWeight_const] using sum_prodWeight (ι := ι) (fun _ => p)
    linarith
  have hsq : (∑ i : ι, |biasedFourierCoeff p (boolReal f) {i}|) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc (∑ i : ι, |biasedFourierCoeff p (boolReal f) {i}|) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ i : ι, biasedFourierCoeff p (boolReal f) {i} ^ 2 := hcs
      _ ≤ (Fintype.card ι : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) := mul_one _
  calc ∑ i : ι, |biasedFourierCoeff p (boolReal f) {i}|
      = Real.sqrt ((∑ i : ι, |biasedFourierCoeff p (boolReal f) {i}|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
    _ ≤ Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_le_sqrt hsq

/-- **Lemma 5.1** (`monotonicity/s.ordered.tex:79-84`):
for any `p ∈ (0, 1)` and any increasing (monotone) Boolean function `f : {0, 1}^n → {0, 1}`,
`I^{(p)}[f] ≤ √(n / (p * (1 - p)))`. -/
theorem ordered_total_influence_le_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : (ι → Bool) → Bool} (hf : Monotone f) :
    biasedTotalInfluence p (boolReal f) ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (p * (1 - p))) :=
  unate_total_influence_le_sqrt hp0 hp1 hf.isUnate

/-! ### Elementary `p`-Biased `(2, 4, ρ)` Hypercontractivity and Friedgut's Junta Theorem -/

/-- One-bit `p`-biased Bonami–Beckner `(2, 4, ρ)` inequality:
if `ρ^2 ≤ 1 / 8` and `ρ^4 ≤ p * (1 - p) / 16`, then
`E_{b ~ μ_p}[(a + ρ * b₁ * χ_p(b))^4] ≤ (a^2 + b₁^2)^2`. -/
private theorem one_bit_biased_hypercontractivity {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16) (a b₁ : ℝ) :
    p * (a + ρ * b₁ * biasedChiSingle p true) ^ 4 +
      (1 - p) * (a + ρ * b₁ * biasedChiSingle p false) ^ 4 ≤ (a ^ 2 + b₁ ^ 2) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  set s := Real.sqrt (p * (1 - p))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos hp0 h1p)
  have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp0 h1p).le
  have hχt : biasedChiSingle p true = (1 - p) / s := biasedChiSingle_true p
  have hχf : biasedChiSingle p false = -p / s := biasedChiSingle_false p
  set m3 := p * ((1 - p) / s) ^ 3 + (1 - p) * (-p / s) ^ 3
  set m4 := p * ((1 - p) / s) ^ 4 + (1 - p) * (-p / s) ^ 4
  have hexp : p * (a + ρ * b₁ * biasedChiSingle p true) ^ 4 +
      (1 - p) * (a + ρ * b₁ * biasedChiSingle p false) ^ 4 =
      a ^ 4 + 6 * ρ ^ 2 * a ^ 2 * b₁ ^ 2 + 4 * ρ ^ 3 * a * b₁ ^ 3 * m3 +
        ρ ^ 4 * b₁ ^ 4 * m4 := by
    rw [hχt, hχf]
    have hm1 : p * ((1 - p) / s) + (1 - p) * (-p / s) = 0 := by field_simp [hs_pos.ne']; ring
    have hm2 : p * ((1 - p) / s) ^ 2 + (1 - p) * (-p / s) ^ 2 = 1 := by
      field_simp [hs_pos.ne']; rw [hs_sq]; ring
    linear_combination (4 * a ^ 3 * ρ * b₁) * hm1 + (6 * a ^ 2 * ρ ^ 2 * b₁ ^ 2) * hm2
  have hm3_sq : m3 ^ 2 ≤ (p * (1 - p))⁻¹ := by
    have hm3_eq : m3 = (1 - 2 * p) / s := by
      dsimp only [m3]; field_simp [hs_pos.ne']; rw [hs_sq]; ring
    rw [hm3_eq, div_pow, hs_sq, div_eq_mul_inv]
    have h12 : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (inv_nonneg.2 (mul_pos hp0 h1p).le) h12
  have hm4_le : m4 ≤ (p * (1 - p))⁻¹ := by
    have hm4_eq : m4 = ((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)) := by
      dsimp only [m4]; field_simp [hs_pos.ne']; rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; ring
    rw [hm4_eq, div_eq_mul_inv]
    have hcub : (1 - p) ^ 3 + p ^ 3 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (inv_nonneg.2 (mul_pos hp0 h1p).le) hcub
  have hamgm : 4 * ρ ^ 3 * a * b₁ ^ 3 * m3 ≤
      ρ ^ 2 * a ^ 2 * b₁ ^ 2 + 4 * ρ ^ 4 * b₁ ^ 4 * m3 ^ 2 := by
    have hsq : 0 ≤ (a * (ρ * b₁) - 2 * ρ ^ 2 * b₁ ^ 2 * m3) ^ 2 := sq_nonneg _
    linarith
  have hterm3 : 4 * ρ ^ 4 * b₁ ^ 4 * m3 ^ 2 ≤ (1 / 4 : ℝ) * b₁ ^ 4 := by
    have hmul : ρ ^ 4 * m3 ^ 2 ≤ 1 / 16 := by
      calc ρ ^ 4 * m3 ^ 2 ≤ (p * (1 - p) / 16) * (p * (1 - p))⁻¹ :=
            mul_le_mul hρ4 hm3_sq (sq_nonneg _) (by positivity)
        _ = 1 / 16 := by field_simp [(mul_pos hp0 h1p).ne']
    have hb4 : 0 ≤ b₁ ^ 4 := by positivity
    nlinarith
  have hterm4 : ρ ^ 4 * b₁ ^ 4 * m4 ≤ (1 / 16 : ℝ) * b₁ ^ 4 := by
    have hmul : ρ ^ 4 * m4 ≤ 1 / 16 := by
      have hm4_nn : 0 ≤ m4 := by
        dsimp only [m4]; exact add_nonneg (mul_nonneg hp0.le (by positivity))
          (mul_nonneg h1p.le (by positivity))
      calc ρ ^ 4 * m4 ≤ (p * (1 - p) / 16) * (p * (1 - p))⁻¹ :=
            mul_le_mul hρ4 hm4_le hm4_nn (by positivity)
        _ = 1 / 16 := by field_simp [(mul_pos hp0 h1p).ne']
    have hb4 : 0 ≤ b₁ ^ 4 := by positivity
    nlinarith
  have hmid : 7 * ρ ^ 2 * a ^ 2 * b₁ ^ 2 ≤ (7 / 8 : ℝ) * a ^ 2 * b₁ ^ 2 := by
    have hnn : 0 ≤ a ^ 2 * b₁ ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b₁)
    nlinarith
  rw [hexp]
  have ha2b2 : 0 ≤ a ^ 2 * b₁ ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b₁)
  have hb4 : 0 ≤ b₁ ^ 4 := by positivity
  nlinarith

private def finSuccEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

/-- Decompose `biasedNoiseOp p (1 - ρ) g` along the first coordinate of `Fin (n + 1) → Bool`. -/
private theorem biasedNoiseOp_cons_decomp {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (y : Fin n → Bool) :
    let g₀ : (Fin n → Bool) → ℝ := fun z =>
      p * g (Fin.cons true z) + (1 - p) * g (Fin.cons false z)
    let g₁ : (Fin n → Bool) → ℝ := fun z =>
      Real.sqrt (p * (1 - p)) * (g (Fin.cons true z) - g (Fin.cons false z))
    biasedNoiseOp p (1 - ρ) g (Fin.cons b y) =
      biasedNoiseOp p (1 - ρ) g₀ y + ρ * biasedChiSingle p b * biasedNoiseOp p (1 - ρ) g₁ y := by
  intro g₀ g₁
  -- Split the sum over `z : Fin (n + 1) → Bool` into `(c, w) : Bool × (Fin n → Bool)`.
  simp only [biasedNoiseOp_apply]
  rw [← (finSuccEquiv n).sum_comp, Fintype.sum_prod_type]
  have hpair (c : Bool) (w : Fin n → Bool) :
      noisyWeight p (1 - ρ) (Fin.cons b y) ((finSuccEquiv n) (c, w)) =
        (if c = b then ρ + (1 - ρ) * (if c = true then p else 1 - p)
          else (1 - ρ) * (if c = true then p else 1 - p)) *
          noisyWeight p (1 - ρ) y w := by
    simp only [noisyWeight_eq_prod, finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    congr 1
    cases b <;> cases c <;> simp [noisyBitWeight_eq]
  simp_rw [hpair, finSuccEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_bool]
  have hlin (c : Bool) :
      ∑ w : Fin n → Bool,
          ((if c = b then ρ + (1 - ρ) * (if c = true then p else 1 - p)
            else (1 - ρ) * (if c = true then p else 1 - p)) * noisyWeight p (1 - ρ) y w) *
          g (Fin.cons c w) =
        (if c = b then ρ + (1 - ρ) * (if c = true then p else 1 - p)
          else (1 - ρ) * (if c = true then p else 1 - p)) *
          ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g (Fin.cons c w) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlin true, hlin false]
  set St := ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g (Fin.cons true w)
  set Sf := ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g (Fin.cons false w)
  have hg0_eq : ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g₀ w =
      p * St + (1 - p) * Sf := by
    simp only [g₀, mul_add, Finset.sum_add_distrib, St, Sf, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hg1_eq : ∑ w : Fin n → Bool, noisyWeight p (1 - ρ) y w * g₁ w =
      Real.sqrt (p * (1 - p)) * (St - Sf) := by
    simp only [g₁, St, Sf]
    rw [mul_sub (Real.sqrt (p * (1 - p))), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hg0_eq, hg1_eq]
  have hpt := biasedChiSingle_true_mul_sqrt hp0 hp1
  have hpf := biasedChiSingle_false_mul_sqrt hp0 hp1
  cases b
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination -ρ * (St - Sf) * hpf
  · simp only [↓reduceIte, Bool.false_eq_true]
    linear_combination -ρ * (St - Sf) * hpt

/-- **`p`-Biased `(2, 4, ρ)` Bonami–Beckner Hypercontractivity**:
if `ρ^2 ≤ 1 / 8` and `ρ^4 ≤ p * (1 - p) / 16`, then for every `g : (Fin n → Bool) → ℝ`,
`E_{μ_p}[(T_ρ^{(p)} g)^4] ≤ (E_{μ_p}[g^2])^2`. -/
theorem biased_bonami_beckner_2_4 {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16) (g : (Fin n → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p (1 - ρ) g x ^ 4) ≤
      bernoulliAverage p (fun x => g x ^ 2) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  induction n with
  | zero =>
    have hconst : ∀ x : Fin 0 → Bool, biasedNoiseOp p (1 - ρ) g x = g x := fun x => by
      simp [biasedNoiseOp_apply, noisyWeight_eq_prod, Subsingleton.elim _ x]
    have havg (h : (Fin 0 → Bool) → ℝ) : bernoulliAverage p h = h Fin.elim0 := by
      have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x
        exact ⟨fun _ => Finset.mem_singleton.2 (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
      rw [bernoulliAverage, hu, Finset.sum_singleton]; simp [bernoulliWeight]
    simp_rw [hconst, havg]; ring_nf; exact le_rfl
  | succ n ih =>
    let g₀ : (Fin n → Bool) → ℝ := fun z =>
      p * g (Fin.cons true z) + (1 - p) * g (Fin.cons false z)
    let g₁ : (Fin n → Bool) → ℝ := fun z =>
      Real.sqrt (p * (1 - p)) * (g (Fin.cons true z) - g (Fin.cons false z))
    have hsplit_avg (F : (Fin (n + 1) → Bool) → ℝ) :
        bernoulliAverage p F =
          bernoulliAverage p (fun y =>
            p * F (Fin.cons true y) + (1 - p) * F (Fin.cons false y)) := by
      simp only [bernoulliAverage]
      rw [← (finSuccEquiv n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      have hbw (c : Bool) (y : Fin n → Bool) :
          bernoulliWeight p ((finSuccEquiv n) (c, y)) =
            (if c = true then p else 1 - p) * bernoulliWeight p y := by
        simp only [bernoulliWeight, finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
      simp_rw [hbw, finSuccEquiv, Equiv.coe_fn_mk, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp; ring
    have hstep1 : bernoulliAverage p (fun x => biasedNoiseOp p (1 - ρ) g x ^ 4) ≤
        bernoulliAverage p (fun y =>
          (biasedNoiseOp p (1 - ρ) g₀ y ^ 2 + biasedNoiseOp p (1 - ρ) g₁ y ^ 2) ^ 2) := by
      rw [hsplit_avg]
      refine Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hp0.le hp1.le y)
      dsimp only
      have ht := biasedNoiseOp_cons_decomp (ρ := ρ) hp0 hp1 g true y
      have hf := biasedNoiseOp_cons_decomp (ρ := ρ) hp0 hp1 g false y
      dsimp only at ht hf
      rw [ht, hf, mul_right_comm ρ (biasedChiSingle p true),
        mul_right_comm ρ (biasedChiSingle p false)]
      exact one_bit_biased_hypercontractivity hp0 hp1 hρ2 hρ4
        (biasedNoiseOp p (1 - ρ) g₀ y) (biasedNoiseOp p (1 - ρ) g₁ y)
    set A : (Fin n → Bool) → ℝ := fun y => biasedNoiseOp p (1 - ρ) g₀ y ^ 2
    set B : (Fin n → Bool) → ℝ := fun y => biasedNoiseOp p (1 - ρ) g₁ y ^ 2
    have hEA2 : bernoulliAverage p (fun y => A y ^ 2) ≤
        bernoulliAverage p (fun y => g₀ y ^ 2) ^ 2 := by
      have h4 : ∀ y, A y ^ 2 = biasedNoiseOp p (1 - ρ) g₀ y ^ 4 := fun y => by dsimp [A]; ring
      simp_rw [h4]; exact ih g₀
    have hEB2 : bernoulliAverage p (fun y => B y ^ 2) ≤
        bernoulliAverage p (fun y => g₁ y ^ 2) ^ 2 := by
      have h4 : ∀ y, B y ^ 2 = biasedNoiseOp p (1 - ρ) g₁ y ^ 4 := fun y => by dsimp [B]; ring
      simp_rw [h4]; exact ih g₁
    have hcross : bernoulliAverage p (fun y => A y * B y) ≤
        bernoulliAverage p (fun y => g₀ y ^ 2) * bernoulliAverage p (fun y => g₁ y ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
        (fun y => Real.sqrt (bernoulliWeight p y) * A y)
        (fun y => Real.sqrt (bernoulliWeight p y) * B y)
      have hlhs : ∑ y : Fin n → Bool,
          (Real.sqrt (bernoulliWeight p y) * A y) * (Real.sqrt (bernoulliWeight p y) * B y) =
          bernoulliAverage p (fun y => A y * B y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hw := bernoulliWeight_nonneg hp0.le hp1.le y
        calc (Real.sqrt (bernoulliWeight p y) * A y) * (Real.sqrt (bernoulliWeight p y) * B y)
            = (Real.sqrt (bernoulliWeight p y) * Real.sqrt (bernoulliWeight p y)) *
                (A y * B y) := by ring
          _ = bernoulliWeight p y * (A y * B y) := by rw [Real.mul_self_sqrt hw]
      have hrhsA : ∑ y : Fin n → Bool, (Real.sqrt (bernoulliWeight p y) * A y) ^ 2 =
          bernoulliAverage p (fun y => A y ^ 2) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le y)]
      have hrhsB : ∑ y : Fin n → Bool, (Real.sqrt (bernoulliWeight p y) * B y) ^ 2 =
          bernoulliAverage p (fun y => B y ^ 2) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le y)]
      rw [hlhs, hrhsA, hrhsB] at hcs
      have hnnB : 0 ≤ bernoulliAverage p (fun y => B y ^ 2) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le y) (sq_nonneg _)
      have hnn0 : 0 ≤ bernoulliAverage p (fun y => g₀ y ^ 2) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le y) (sq_nonneg _)
      have hnn1 : 0 ≤ bernoulliAverage p (fun y => g₁ y ^ 2) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le y) (sq_nonneg _)
      have hsq_le : bernoulliAverage p (fun y => A y * B y) ^ 2 ≤
          (bernoulliAverage p (fun y => g₀ y ^ 2) *
            bernoulliAverage p (fun y => g₁ y ^ 2)) ^ 2 := by
        rw [mul_pow]
        exact hcs.trans (mul_le_mul hEA2 hEB2 hnnB (sq_nonneg _))
      have hcross_nn : 0 ≤ bernoulliAverage p (fun y => A y * B y) :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le y)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have habs := sq_le_sq.1 hsq_le
      rwa [abs_of_nonneg hcross_nn, abs_of_nonneg (mul_nonneg hnn0 hnn1)] at habs
    have hstep2 : bernoulliAverage p (fun y => (A y + B y) ^ 2) ≤
        (bernoulliAverage p (fun y => g₀ y ^ 2) + bernoulliAverage p (fun y => g₁ y ^ 2)) ^ 2 := by
      have hexp : bernoulliAverage p (fun y => (A y + B y) ^ 2) =
          bernoulliAverage p (fun y => A y ^ 2) + 2 * bernoulliAverage p (fun y => A y * B y) +
            bernoulliAverage p (fun y => B y ^ 2) := by
        simp only [bernoulliAverage, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hexp]; nlinarith
    have hparseval_step :
        bernoulliAverage p (fun y => g₀ y ^ 2) + bernoulliAverage p (fun y => g₁ y ^ 2) =
          bernoulliAverage p (fun x => g x ^ 2) := by
      rw [hsplit_avg]
      simp only [bernoulliAverage, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpt : g₀ y ^ 2 + g₁ y ^ 2 =
          p * g (Fin.cons true y) ^ 2 + (1 - p) * g (Fin.cons false y) ^ 2 := by
        dsimp only [g₀, g₁]
        rw [mul_pow, Real.sq_sqrt (mul_pos hp0 h1p).le]
        ring
      linear_combination bernoulliWeight p y * hpt
    exact hstep1.trans (hstep2.trans_eq (by rw [hparseval_step]))

/-- Elementary duality from `(2, 4, ρ)` hypercontractivity for `{-1, 0, 1}`-valued functions:
if `h x ∈ {-1, 0, 1}` (equivalently `h x ^ 2 = |h x|`), then
`E_{μ_p}[(T_ρ^{(p)} h)^2]^2 ≤ E_{μ_p}[h^2]^3`. -/
private theorem biased_hypercontractivity_sign_sq {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16)
    (h : (Fin n → Bool) → ℝ) (hval : ∀ x, h x ^ 2 = |h x|) :
    bernoulliAverage p (fun x => biasedNoiseOp p (1 - ρ) h x ^ 2) ^ 2 ≤
      bernoulliAverage p (fun x => h x ^ 2) ^ 3 := by
  set u := biasedNoiseOp p (1 - ρ) h
  set v := biasedNoiseOp p (1 - ρ) u
  have hEu2_nn : 0 ≤ bernoulliAverage p (fun x => u x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (sq_nonneg _)
  have hEh2_nn : 0 ≤ bernoulliAverage p (fun x => h x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (sq_nonneg _)
  -- Self-adjointness of `T_ρ^{(p)}` via Plancherel!
  have hself : bernoulliAverage p (fun x => u x ^ 2) = bernoulliAverage p (fun x => h x * v x) := by
    have h1 : biasedInner p u u = ∑ S : Finset (Fin n),
        biasedFourierCoeff p u S * biasedFourierCoeff p u S := biased_plancherel hp0 hp1 u u
    have h2 : biasedInner p h v = ∑ S : Finset (Fin n),
        biasedFourierCoeff p h S * biasedFourierCoeff p v S := biased_plancherel hp0 hp1 h v
    have heq : ∑ S : Finset (Fin n), biasedFourierCoeff p u S * biasedFourierCoeff p u S =
        ∑ S : Finset (Fin n), biasedFourierCoeff p h S * biasedFourierCoeff p v S := by
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [u, v, biasedFourierCoeff_biasedNoiseOp hp0 hp1]; ring
    have hsq : bernoulliAverage p (fun x => u x ^ 2) = biasedInner p u u := by
      simp only [biasedInner_eq_bernoulliAverage, sq]
    rw [hsq, h1, heq, ← h2]; rfl
  -- Two applications of Cauchy–Schwarz using `|h x| = h x ^ 2` (`h x ^ 4 = h x ^ 2`).
  have hcs1 : bernoulliAverage p (fun x => h x * v x) ^ 2 ≤
      bernoulliAverage p (fun x => h x ^ 2) * bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x) * |h x|)
      (fun x => Real.sqrt (bernoulliWeight p x) * |h x| * |v x|)
    have hle1 : |bernoulliAverage p (fun x => h x * v x)| ≤
        ∑ x : Fin n → Bool,
          (Real.sqrt (bernoulliWeight p x) * |h x|) *
            (Real.sqrt (bernoulliWeight p x) * |h x| * |v x|) := by
      calc |bernoulliAverage p (fun x => h x * v x)|
          ≤ ∑ x : Fin n → Bool, |bernoulliWeight p x * (h x * v x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin n → Bool, bernoulliWeight p x * (|h x| * |v x|) := by
            refine Finset.sum_congr rfl fun x _ => by
              rw [abs_mul, abs_mul, abs_of_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)]
        _ = ∑ x : Fin n → Bool,
              (Real.sqrt (bernoulliWeight p x) * |h x|) *
                (Real.sqrt (bernoulliWeight p x) * |h x| * |v x|) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have habs_sq : |h x| * |h x| = |h x| := by rw [← sq, sq_abs, hval x]
            calc bernoulliWeight p x * (|h x| * |v x|)
                = (Real.sqrt (bernoulliWeight p x) * Real.sqrt (bernoulliWeight p x)) *
                    ((|h x| * |h x|) * |v x|) := by
                  rw [Real.mul_self_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x), habs_sq]
              _ = _ := by ring
    have hrhs1 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * |h x|) ^ 2 =
        bernoulliAverage p (fun x => h x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x), sq_abs]
    have hrhs2 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * |h x| * |v x|) ^ 2 =
        bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x),
          sq_abs, sq_abs]; ring
    rw [hrhs1, hrhs2] at hcs
    calc bernoulliAverage p (fun x => h x * v x) ^ 2
        = |bernoulliAverage p (fun x => h x * v x)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := (pow_le_pow_left₀ (abs_nonneg _) hle1 2).trans hcs
  have hcs2 : bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) ^ 2 ≤
      bernoulliAverage p (fun x => h x ^ 2) * bernoulliAverage p (fun x => v x ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x) * h x ^ 2)
      (fun x => Real.sqrt (bernoulliWeight p x) * v x ^ 2)
    have hlhs : ∑ x : Fin n → Bool,
        (Real.sqrt (bernoulliWeight p x) * h x ^ 2) *
          (Real.sqrt (bernoulliWeight p x) * v x ^ 2) =
        bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      calc (Real.sqrt (bernoulliWeight p x) * h x ^ 2) *
            (Real.sqrt (bernoulliWeight p x) * v x ^ 2)
          = (Real.sqrt (bernoulliWeight p x) * Real.sqrt (bernoulliWeight p x)) *
              (h x ^ 2 * v x ^ 2) := by ring
        _ = bernoulliWeight p x * (h x ^ 2 * v x ^ 2) := by
            rw [Real.mul_self_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    have hrhs1 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * h x ^ 2) ^ 2 =
        bernoulliAverage p (fun x => h x ^ 2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
      have h4 : (h x ^ 2) ^ 2 = h x ^ 2 := by
        conv_lhs => rw [hval x]
        exact sq_abs _
      rw [h4]
    have hrhs2 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * v x ^ 2) ^ 2 =
        bernoulliAverage p (fun x => v x ^ 4) := by
      refine Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]; ring
    rwa [hlhs, hrhs1, hrhs2] at hcs
  have hbb := biased_bonami_beckner_2_4 hp0 hp1 hρ2 hρ4 u
  have hpow4 : bernoulliAverage p (fun x => u x ^ 2) ^ 4 ≤
      bernoulliAverage p (fun x => h x ^ 2) ^ 3 * bernoulliAverage p (fun x => u x ^ 2) ^ 2 := by
    conv_lhs => rw [hself]
    have h1 : (bernoulliAverage p (fun x => h x * v x) ^ 2) ^ 2 ≤
        (bernoulliAverage p (fun x => h x ^ 2) *
          bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : (bernoulliAverage p (fun x => h x ^ 2) *
          bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2)) ^ 2 ≤
        bernoulliAverage p (fun x => h x ^ 2) ^ 3 * bernoulliAverage p (fun x => v x ^ 4) := by
      rw [mul_pow]
      calc bernoulliAverage p (fun x => h x ^ 2) ^ 2 *
              bernoulliAverage p (fun x => h x ^ 2 * v x ^ 2) ^ 2
          ≤ bernoulliAverage p (fun x => h x ^ 2) ^ 2 *
              (bernoulliAverage p (fun x => h x ^ 2) * bernoulliAverage p (fun x => v x ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = _ := by ring
    have h3 : bernoulliAverage p (fun x => h x ^ 2) ^ 3 * bernoulliAverage p (fun x => v x ^ 4) ≤
        bernoulliAverage p (fun x => h x ^ 2) ^ 3 *
          bernoulliAverage p (fun x => u x ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hbb (pow_nonneg hEh2_nn 3)
    have h4eq : bernoulliAverage p (fun x => h x * v x) ^ 4 =
        (bernoulliAverage p (fun x => h x * v x) ^ 2) ^ 2 := by ring
    rw [h4eq]; exact h1.trans (h2.trans h3)
  rcases eq_or_lt_of_le hEu2_nn with h0 | hpos
  · rw [← h0, zero_pow two_ne_zero]; exact pow_nonneg hEh2_nn 3
  · have hpos2 : 0 < bernoulliAverage p (fun x => u x ^ 2) ^ 2 := sq_pos_of_pos hpos
    have h4eq : bernoulliAverage p (fun x => u x ^ 2) ^ 4 =
        bernoulliAverage p (fun x => u x ^ 2) ^ 2 * bernoulliAverage p (fun x => u x ^ 2) ^ 2 := by
      ring
    rw [h4eq] at hpow4
    exact le_of_mul_le_mul_right hpow4 hpos2

/-- Per-coordinate low-degree Fourier weight bound from `p`-biased hypercontractivity. -/
private theorem biased_friedgut_per_coord_tail {n k : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (hρ2 : ρ ^ 2 ≤ 1 / 8) (hρ4 : ρ ^ 4 ≤ p * (1 - p) / 16)
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) *
        biasedInfluence p (boolReal f) i * Real.sqrt (biasedInfluence p (boolReal f) i) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hderiv_val (x : Fin n → Bool) :
      coordDeriv (boolReal f) i x ^ 2 = |coordDeriv (boolReal f) i x| := by
    simp only [coordDeriv, boolReal_eq_bitVal]
    cases f (Function.update x i true) <;> cases f (Function.update x i false) <;>
      norm_num [bitVal]
  have hhc := biased_hypercontractivity_sign_sq hp0 hp1 hρ2 hρ4
    (coordDeriv (boolReal f) i) hderiv_val
  rw [bernoulliAverage_coordDeriv_sq] at hhc
  have hpar_D : bernoulliAverage p (fun x =>
        biasedNoiseOp p (1 - ρ) (coordDeriv (boolReal f) i) x ^ 2) =
      (p * (1 - p))⁻¹ * ∑ S with i ∈ S,
        ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
    rw [biased_parseval hp0 hp1]
    have h1 : ∑ T : Finset (Fin n),
          biasedFourierCoeff p (biasedNoiseOp p (1 - ρ) (coordDeriv (boolReal f) i)) T ^ 2 =
        ∑ T with i ∉ T, ρ ^ (2 * T.card) *
          biasedFourierCoeff p (coordDeriv (boolReal f) i) T ^ 2 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun T hT => ?_)
        (fun T _ => ?_)
      · have hiT : i ∈ T := by
          have := (Finset.mem_sdiff.1 hT).2
          simpa [Finset.mem_filter] using this
        rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1,
          (biasedFourierCoeff_coordDeriv hp0 hp1 _ i T).1 hiT, mul_zero, zero_pow two_ne_zero]
      · rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1, mul_pow, sub_sub_cancel, ← pow_mul,
          mul_comm T.card 2]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩
    · intro T₁ h1 T₂ h2 heq
      have hi1 : i ∉ T₁ := (Finset.mem_filter.1 h1).2
      have hi2 : i ∉ T₂ := (Finset.mem_filter.1 h2).2
      have := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
    · intro S hS
      have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
      exact ⟨S.erase i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
        Finset.insert_erase hiS⟩
    · intro T hT
      have hiT : i ∉ T := (Finset.mem_filter.1 hT).2
      rw [Finset.card_insert_of_notMem hiT, Nat.add_sub_cancel,
        (biasedFourierCoeff_coordDeriv hp0 hp1 _ i T).2 hiT, mul_pow,
        Real.sq_sqrt (mul_pos hp0 h1p).le]
      field_simp [(mul_pos hp0 h1p).ne']
  have hinf_nn : 0 ≤ biasedInfluence p (boolReal f) i :=
    biasedInfluence_nonneg hp0.le hp1.le _ i
  have hsqrt_hc : bernoulliAverage p (fun x =>
        biasedNoiseOp p (1 - ρ) (coordDeriv (boolReal f) i) x ^ 2) ≤
      biasedInfluence p (boolReal f) i * Real.sqrt (biasedInfluence p (boolReal f) i) := by
    have hrhs_sq :
        (biasedInfluence p (boolReal f) i * Real.sqrt (biasedInfluence p (boolReal f) i)) ^ 2 =
        biasedInfluence p (boolReal f) i ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hinf_nn]; ring
    have hnn_l : 0 ≤ bernoulliAverage p (fun x =>
        biasedNoiseOp p (1 - ρ) (coordDeriv (boolReal f) i) x ^ 2) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (sq_nonneg _)
    have hnn_r : 0 ≤ biasedInfluence p (boolReal f) i *
        Real.sqrt (biasedInfluence p (boolReal f) i) := by positivity
    have hsq_le : bernoulliAverage p (fun x =>
            biasedNoiseOp p (1 - ρ) (coordDeriv (boolReal f) i) x ^ 2) ^ 2 ≤
          (biasedInfluence p (boolReal f) i *
            Real.sqrt (biasedInfluence p (boolReal f) i)) ^ 2 := by
      rw [hrhs_sq]; exact hhc
    have habs := sq_le_sq.1 hsq_le
    rwa [abs_of_nonneg hnn_l, abs_of_nonneg hnn_r] at habs
  rw [hpar_D] at hsqrt_hc
  have hweighted : ∑ S with i ∈ S,
        ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      p * (1 - p) * biasedInfluence p (boolReal f) i *
        Real.sqrt (biasedInfluence p (boolReal f) i) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_hc (mul_pos hp0 h1p).le
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hp0 h1p).ne', one_mul] at h1
    linarith
  have hstep : ρ ^ (2 * k) *
        ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 ≤
      ∑ S with i ∈ S, ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ S with i ∈ S ∧ S.card ≤ k, ρ ^ (2 * k) * biasedFourierCoeff p (boolReal f) S ^ 2
        ≤ ∑ S with i ∈ S ∧ S.card ≤ k,
            ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
          refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_of_le_one hρ_pos.le hρ_le1 (by
            have := (Finset.mem_filter.1 hS).2.2; omega)
      _ ≤ ∑ S with i ∈ S, ρ ^ (2 * (S.card - 1)) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.1⟩)
            fun _ _ _ => mul_nonneg (pow_nonneg hρ_pos.le _) (sq_nonneg _)
  have hinv : ρ ^ (-(2 * (k : ℤ))) = (ρ ^ (2 * k))⁻¹ := by
    rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hinv]
  have hmul := mul_le_mul_of_nonneg_left (hstep.trans hweighted)
    (inv_nonneg.2 (pow_nonneg hρ_pos.le (2 * k)))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hρ_pos _).ne', one_mul] at hmul
  linarith

/-- **Friedgut's Junta Theorem (`p`-biased, monotonicity-preserving)**
(`monotonicity/s.ordered.tex:189-193`):
for every `B, ν > 0` and `λ ∈ (0, 1/2]`, there exists `M : ℕ` such that for any
`p ∈ [λ, 1 - λ]` and any `f : {0, 1}^n → {0, 1}` with `I^{(p)}[f] ≤ B`, there exist
`J ⊆ Fin n` with `|J| ≤ M` and a `J`-junta `h : {0, 1}^n → {0, 1}` satisfying
`Pr_{x ~ μ_p}[f(x) ≠ h(x)] ≤ ν`, and moreover `Monotone f → Monotone h`. -/
theorem biased_friedgut_junta {B ν lam : ℝ} (hB : 0 < B) (hν : 0 < ν)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    ∃ M : ℕ,
      ∀ {n : ℕ} {p : ℝ}, lam ≤ p → p ≤ 1 - lam →
        ∀ f : (Fin n → Bool) → Bool,
          biasedTotalInfluence p (boolReal f) ≤ B →
          ∃ (J : Finset (Fin n)) (h : (Fin n → Bool) → Bool),
            J.card ≤ M ∧
            (∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → h x = h y) ∧
            (Monotone f → Monotone h) ∧
            bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) ≤ ν := by
  let k : ℕ := max 1 (Nat.ceil (4 * B / ν))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_ge : 4 * B / ν ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  let ρ : ℝ := Real.sqrt (Real.sqrt (lam * (1 - lam) / 16))
  have hlam1p : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hρ_sq : ρ ^ 2 = Real.sqrt (lam * (1 - lam) / 16) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hρ4_eq : ρ ^ 4 = lam * (1 - lam) / 16 := by
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ = Real.sqrt (lam * (1 - lam) / 16) ^ 2 := by rw [hρ_sq]
      _ = lam * (1 - lam) / 16 := Real.sq_sqrt (by positivity)
  have hρ2_le : ρ ^ 2 ≤ 1 / 8 := by
    rw [hρ_sq]
    have hle : lam * (1 - lam) / 16 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
  have hρ_le1 : ρ ≤ 1 := by nlinarith
  let τ : ℝ := ((ν / 16) * ρ ^ (2 * k) / B) ^ 2
  have hτ_pos : 0 < τ := sq_pos_of_pos (by positivity)
  let M : ℕ := Nat.ceil (B / τ)
  refine ⟨M, fun {n p} hp_lo hp_hi f hfB => ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le hlam0 hp_lo
  have hp1 : p < 1 := lt_of_le_of_lt hp_hi (by linarith)
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hρ4_le : ρ ^ 4 ≤ p * (1 - p) / 16 := by linarith
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun i => τ ≤ biasedInfluence p (boolReal f) i
  have hJ_card : J.card ≤ M := by
    have hsum : (J.card : ℝ) * τ ≤ B := by
      calc (J.card : ℝ) * τ
          = ∑ _i ∈ J, τ := by simp
        _ ≤ ∑ i ∈ J, biasedInfluence p (boolReal f) i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
        _ ≤ ∑ i : Fin n, biasedInfluence p (boolReal f) i :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              biasedInfluence_nonneg hp0.le hp1.le _ i
        _ = biasedTotalInfluence p (boolReal f) := rfl
        _ ≤ B := hfB
    have hle : (J.card : ℝ) ≤ B / τ := (le_div_iff₀ hτ_pos).2 hsum
    exact_mod_cast hle.trans (Nat.le_ceil _)
  -- Conditional expectation `g(x) = E_{z ~ μ_p}[f(x_J, z_{Jᶜ})]` rounded at `1/2`.
  let comb (x z : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ J then x i else z i
  let g : (Fin n → Bool) → ℝ := fun x => bernoulliAverage p (fun z => boolReal f (comb x z))
  let h : (Fin n → Bool) → Bool := fun x => decide ((1 / 2 : ℝ) ≤ g x)
  have hg_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → g x = g y := by
    intro x y hxy
    simp only [g, bernoulliAverage]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2; ext i; simp only [comb]; split_ifs with hi
    · exact hxy i hi
    · rfl
  have hh_junta : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → h x = h y := fun x y hxy => by
    simp only [h, hg_junta x y hxy]
  have hh_mono : Monotone f → Monotone h := by
    intro hf_mono x y hxy
    have hg_le : g x ≤ g y := by
      refine Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hp0.le hp1.le z)
      have hcomb_le : comb x z ≤ comb y z := fun i => by
        simp only [comb]; split_ifs with hi
        · exact hxy i
        · exact le_rfl
      have hfle := hf_mono hcomb_le
      cases h1 : f (comb x z) <;> cases h2 : f (comb y z) <;>
        simp only [boolReal_eq_bitVal, bitVal, h1, h2] at hfle ⊢
      · exact le_rfl
      · norm_num
      · exact absurd hfle (by decide)
      · exact le_rfl
    simp only [h]
    by_cases hx : (1 / 2 : ℝ) ≤ g x
    · rw [decide_eq_true hx, decide_eq_true (hx.trans hg_le)]
    · rw [decide_eq_false hx]; exact Bool.false_le _
  -- Fourier expansion of `g`: `g(x) = ∑_{S ⊆ J} f̂^{(p)}(S) χ_S(x)`.
  have hg_fourier (x : Fin n → Bool) :
      g x = ∑ S ∈ J.powerset, biasedFourierCoeff p (boolReal f) S * biasedChi p S x := by
    have hfx (z : Fin n → Bool) :
        boolReal f (comb x z) =
          ∑ S : Finset (Fin n), biasedFourierCoeff p (boolReal f) S * biasedChi p S (comb x z) :=
      eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 (boolReal f) (comb x z)
    simp only [g]
    simp_rw [hfx, bernoulliAverage, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (S : Finset (Fin n)) :
        ∑ z : Fin n → Bool,
            bernoulliWeight p z *
              (biasedFourierCoeff p (boolReal f) S * biasedChi p S (comb x z)) =
          if S ⊆ J then biasedFourierCoeff p (boolReal f) S * biasedChi p S x else 0 := by
      let fac : Fin n → Bool → ℝ := fun i b =>
        if i ∈ S then biasedChiSingle p (if i ∈ J then x i else b) else 1
      have hfac : ∑ z : Fin n → Bool,
            bernoulliWeight p z *
              (biasedFourierCoeff p (boolReal f) S * biasedChi p S (comb x z)) =
          biasedFourierCoeff p (boolReal f) S *
            prodAverage (fun _ : Fin n => p) (fun z => ∏ i : Fin n, fac i (z i)) := by
        simp only [prodAverage_eq_sum, prodWeight_const, biasedChi_eq_prod, Finset.mul_sum, fac,
          comb]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]; ring
      rw [hfac, prodAverage_prod]
      by_cases hSJ : S ⊆ J
      · simp only [hSJ, ↓reduceIte]; congr 1
        rw [biasedChi_eq_prod, ← Finset.prod_subset (Finset.subset_univ S)
          (fun i _ hi => by simp [fac, hi])]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiJ : i ∈ J := hSJ hi
        simp only [fac, hi, ↓reduceIte, hiJ]; ring
      · simp only [hSJ, ↓reduceIte]
        rw [Finset.not_subset] at hSJ
        obtain ⟨i₀, hi0S, hi0J⟩ := hSJ
        have hzero : ∏ i : Fin n, ((1 - p) * fac i false + p * fac i true) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp only [fac, hi0S, ↓reduceIte, hi0J]
          rw [mul_biasedChiSingle_false hp0 hp1, mul_biasedChiSingle_true hp0 hp1]; ring
        rw [hzero, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp [Finset.mem_powerset]
  -- Parseval on `f - g`: `E[(f - g)^2] = ∑_{S ⊈ J} f̂(S)^2`.
  have hL2_eq : bernoulliAverage p (fun x => (boolReal f x - g x) ^ 2) =
      ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (boolReal f) S ^ 2 := by
    have hcoeff (S : Finset (Fin n)) :
        biasedFourierCoeff p (fun x => boolReal f x - g x) S =
          if S ⊆ J then 0 else biasedFourierCoeff p (boolReal f) S := by
      have hg_coeff : biasedFourierCoeff p g S =
          if S ⊆ J then biasedFourierCoeff p (boolReal f) S else 0 := by
        rw [biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage, bernoulliAverage]
        simp_rw [hg_fourier, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∀ T ∈ J.powerset,
            ∑ x : Fin n → Bool,
                bernoulliWeight p x *
                  (biasedFourierCoeff p (boolReal f) T * biasedChi p T x * biasedChi p S x) =
              if T = S then biasedFourierCoeff p (boolReal f) T else 0 := fun T _ => by
          have hpull : ∑ x : Fin n → Bool,
                bernoulliWeight p x *
                  (biasedFourierCoeff p (boolReal f) T * biasedChi p T x * biasedChi p S x) =
              biasedFourierCoeff p (boolReal f) T *
                biasedInner p (biasedChi p T) (biasedChi p S) := by
            simp only [biasedInner_eq_bernoulliAverage, bernoulliAverage, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, biasedInner_biasedChi hp0 hp1]; split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' J.powerset S]
        by_cases hSJ : S ⊆ J <;> simp [hSJ, Finset.mem_powerset]
      have hsub : biasedFourierCoeff p (fun x => boolReal f x - g x) S =
          biasedFourierCoeff p (boolReal f) S - biasedFourierCoeff p g S := by
        simp only [biasedFourierCoeff_eq_inner, biasedInner_eq_bernoulliAverage, bernoulliAverage,
          sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [hsub, hg_coeff]; split_ifs <;> ring
    rw [biased_parseval hp0 hp1]
    have hsq_ite (S : Finset (Fin n)) :
        biasedFourierCoeff p (fun x => boolReal f x - g x) S ^ 2 =
          if ¬ S ⊆ J then biasedFourierCoeff p (boolReal f) S ^ 2 else 0 := by
      rw [hcoeff S]; by_cases hS : S ⊆ J <;> simp [hS]
    simp_rw [hsq_ite, ← Finset.sum_filter]
  -- Bound high-degree tail `|S| > k` by `ν / 16`.
  have htail_hi : ∑ S with k < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 ≤ ν / 16 := by
    have h1 : (k : ℝ) * ∑ S with k < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 ≤
        p * (1 - p) * biasedTotalInfluence p (boolReal f) := by
      rw [biasedTotalInfluence_eq_sum_card_fourierCoeff_sq hp0 hp1, ← mul_assoc,
        mul_inv_cancel₀ (mul_pos hp0 h1p).ne', one_mul, Finset.mul_sum]
      calc ∑ S with k < S.card, (k : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2
          ≤ ∑ S with k < S.card, (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
            refine Finset.sum_le_sum fun S hS =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hS).2.le)
                (sq_nonneg _)
        _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hpp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h2 : (k : ℝ) * ∑ S with k < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 ≤ B / 4 := by
      have hIB : 0 ≤ biasedTotalInfluence p (boolReal f) :=
        Finset.sum_nonneg fun i _ => biasedInfluence_nonneg hp0.le hp1.le _ i
      nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h3 : B / 4 ≤ (k : ℝ) * (ν / 16) := by
      have := (div_le_iff₀ hν).1 hk_ge; nlinarith
    nlinarith
  -- Bound low-degree non-`J` part via hypercontractivity on `D_i f` for `i ∉ J`.
  have htail_lo :
      ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 ≤ ν / 16 := by
    have hcover : ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 ≤
        ∑ i with i ∉ J, ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 := by
      have hrew : ∑ i with i ∉ J,
            ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 =
          ∑ S with S.card ≤ k,
            ((S.filter (· ∉ J)).card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
        calc ∑ i with i ∉ J, ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2
            = ∑ i with i ∉ J, ∑ S with S.card ≤ k,
                if i ∈ S then biasedFourierCoeff p (boolReal f) S ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext S; simp [and_comm]
          _ = ∑ S with S.card ≤ k, ∑ i with i ∉ J,
                if i ∈ S then biasedFourierCoeff p (boolReal f) S ^ 2 else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : ((Finset.univ.filter (· ∉ J)).filter (· ∈ S)) = S.filter (· ∉ J) := by
                ext i; simp [and_comm]
              rw [hfilt]
      rw [hrew]
      calc ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2
          ≤ ∑ S with ¬ S ⊆ J ∧ S.card ≤ k,
              ((S.filter (· ∉ J)).card : ℝ) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hns := (Finset.mem_filter.1 hS).2.1
            rw [Finset.not_subset] at hns
            obtain ⟨i₀, hi0S, hi0J⟩ := hns
            have hge1 : 1 ≤ (S.filter (· ∉ J)).card :=
              Finset.one_le_card.2 ⟨i₀, Finset.mem_filter.2 ⟨hi0S, hi0J⟩⟩
            have hge1R : (1 : ℝ) ≤ ((S.filter (· ∉ J)).card : ℝ) := by exact_mod_cast hge1
            exact le_mul_of_one_le_left (sq_nonneg _) hge1R
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.2⟩)
            fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hsqrt_τ : Real.sqrt τ = (ν / 16) * ρ ^ (2 * k) / B :=
      Real.sqrt_sq (by positivity)
    have hinv_eq : ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * B = ν / 16 := by
      rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        hsqrt_τ]
      field_simp [hB.ne', (pow_pos hρ_pos (2 * k)).ne']
    calc ∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2
        ≤ ∑ i with i ∉ J, ∑ S with i ∈ S ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2 :=
          hcover
      _ ≤ ∑ i with i ∉ J, ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) *
            biasedInfluence p (boolReal f) i * Real.sqrt (biasedInfluence p (boolReal f) i) :=
          Finset.sum_le_sum fun i _ =>
            biased_friedgut_per_coord_tail hp0 hp1 hρ_pos hρ_le1 hρ2_le hρ4_le f i
      _ ≤ ∑ i with i ∉ J,
            ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * biasedInfluence p (boolReal f) i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt : biasedInfluence p (boolReal f) i < τ := by
            have := (Finset.mem_filter.1 hi).2
            simpa [J] using this
          have hsq_le : Real.sqrt (biasedInfluence p (boolReal f) i) ≤ Real.sqrt τ :=
            Real.sqrt_le_sqrt hlt.le
          have hpp_le1 : p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
          have hinf_nn : 0 ≤ biasedInfluence p (boolReal f) i :=
            biasedInfluence_nonneg hp0.le hp1.le _ i
          have hzp_nn : 0 ≤ ρ ^ (-(2 * (k : ℤ))) := zpow_nonneg hρ_pos.le _
          have h1 : ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) * biasedInfluence p (boolReal f) i ≤
              ρ ^ (-(2 * (k : ℤ))) * biasedInfluence p (boolReal f) i := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hinf_nn hpp_le1) hzp_nn
          calc ρ ^ (-(2 * (k : ℤ))) * (p * (1 - p)) * biasedInfluence p (boolReal f) i *
                Real.sqrt (biasedInfluence p (boolReal f) i)
              ≤ ρ ^ (-(2 * (k : ℤ))) * biasedInfluence p (boolReal f) i * Real.sqrt τ :=
                mul_le_mul h1 hsq_le (Real.sqrt_nonneg _) (mul_nonneg hzp_nn hinf_nn)
            _ = ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * biasedInfluence p (boolReal f) i := by ring
      _ = ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ *
            ∑ i with i ∉ J, biasedInfluence p (boolReal f) i := by
          rw [← Finset.mul_sum]
      _ ≤ ρ ^ (-(2 * (k : ℤ))) * Real.sqrt τ * B := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_univ_sum_of_nonneg fun i =>
            biasedInfluence_nonneg hp0.le hp1.le _ i).trans hfB
      _ = ν / 16 := hinv_eq
  -- Combine `htail_lo` and `htail_hi` and round `g` at `1/2`.
  have hL2_le : bernoulliAverage p (fun x => (boolReal f x - g x) ^ 2) ≤ ν / 8 := by
    rw [hL2_eq]
    have hsplit : (Finset.univ.filter fun S : Finset (Fin n) => ¬ S ⊆ J) ⊆
        (Finset.univ.filter fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ k) ∪
          (Finset.univ.filter fun S : Finset (Fin n) => k < S.card) := by
      intro S hS; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      by_cases hkS : S.card ≤ k
      · exact Or.inl ⟨hS, hkS⟩
      · exact Or.inr (not_le.1 hkS)
    have hsum_le : ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (boolReal f) S ^ 2 ≤
        (∑ S with ¬ S ⊆ J ∧ S.card ≤ k, biasedFourierCoeff p (boolReal f) S ^ 2) +
          ∑ S with k < S.card, biasedFourierCoeff p (boolReal f) S ^ 2 := by
      let A := Finset.univ.filter fun S : Finset (Fin n) => ¬ S ⊆ J ∧ S.card ≤ k
      let B' := Finset.univ.filter fun S : Finset (Fin n) => k < S.card
      have h1 : ∑ S with ¬ S ⊆ J, biasedFourierCoeff p (boolReal f) S ^ 2 ≤
          ∑ S ∈ A ∪ B', biasedFourierCoeff p (boolReal f) S ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => sq_nonneg _
      have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B')
        (f := fun S : Finset (Fin n) => biasedFourierCoeff p (boolReal f) S ^ 2)
      have hnn : 0 ≤ ∑ S ∈ A ∩ B', biasedFourierCoeff p (boolReal f) S ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    linarith
  refine ⟨J, h, hJ_card, hh_junta, hh_mono, ?_⟩
  have hround : bernoulliAverage p (fun x => if f x ≠ h x then (1 : ℝ) else 0) ≤
      4 * bernoulliAverage p (fun x => (boolReal f x - g x) ^ 2) := by
    simp only [bernoulliAverage, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := bernoulliWeight_nonneg hp0.le hp1.le x
    by_cases heq : f x = h x
    · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, mul_zero]; positivity
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, mul_one]
      have hsq : (1 / 4 : ℝ) ≤ (boolReal f x - g x) ^ 2 := by
        cases hfx : f x <;> simp only [hfx, h, boolReal_eq_bitVal, bitVal] at heq ⊢
        · have hge : (1 / 2 : ℝ) ≤ g x := by
            by_contra hlt; push Not at hlt
            exact heq (by rw [decide_eq_false (not_le.2 hlt)])
          simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
        · have hlt : g x < (1 / 2 : ℝ) := by
            by_contra hge; push Not at hge
            exact heq (by rw [decide_eq_true hge])
          simp only [↓reduceIte]; nlinarith
      nlinarith
  linarith


end Papers.arxiv_2604_22742
