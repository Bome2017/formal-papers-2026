module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08706.Defs

import CslibFrontier.Foundations.Analysis.LpNorm
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locality-Sensitive Hashing Lower Bound on the Hypercube (`arXiv:2608.08706`, Theorem 2.1)

This module proves **Theorem 2.1** (`mnp_lsh_lower_bound`, Proposition 2.1 of
Motwani–Naor–Panigrahy [MNP06]) unconditionally under standard Lean axioms, using Boolean Fourier
analysis and hypercontractivity from `CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity`
and Hoeffding's inequality from `CslibFrontier.Foundations.Combinatorics.Hoeffding`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Cslib Cslib.BitString

namespace Papers.arxiv_2608_08706

/-- One-step coordinate-flip random walk operator on `{0, 1}^d`. -/
private noncomputable def flipWalkOp {d : ℕ} (f : (Fin d → Bool) → ℝ) (x : Fin d → Bool) : ℝ :=
  (∑ i : Fin d, f (Function.update x i (!x i))) / (d : ℝ)

private lemma flipWalkOp_smul {d : ℕ} (c : ℝ) (f : (Fin d → Bool) → ℝ) :
    flipWalkOp (fun x ↦ c * f x) = fun x ↦ c * flipWalkOp f x := by
  ext x
  simp only [flipWalkOp, ← Finset.mul_sum, mul_div_assoc]

private lemma flipWalkOp_sum {d : ℕ} {α : Type*} (s : Finset α) (f : α → (Fin d → Bool) → ℝ) :
    flipWalkOp (fun x ↦ ∑ a ∈ s, f a x) = fun x ↦ ∑ a ∈ s, flipWalkOp (f a) x := by
  ext x
  simp only [flipWalkOp, Finset.sum_div]
  exact Finset.sum_comm

private lemma flipWalkOp_iter_smul {d : ℕ} (r : ℕ) (c : ℝ) (f : (Fin d → Bool) → ℝ) :
    flipWalkOp^[r] (fun x ↦ c * f x) = fun x ↦ c * flipWalkOp^[r] f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    rw [flipWalkOp_smul, ih]

private lemma flipWalkOp_iter_sum {d : ℕ} {α : Type*} (s : Finset α) (r : ℕ)
    (f : α → (Fin d → Bool) → ℝ) :
    flipWalkOp^[r] (fun x ↦ ∑ a ∈ s, f a x) = fun x ↦ ∑ a ∈ s, flipWalkOp^[r] (f a) x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    rw [flipWalkOp_sum, ih]

private lemma flipWalkOp_iter_pointwise_sum {d : ℕ} {α : Type*} (s : Finset α) (r : ℕ)
    (w : α → ℝ) (f : α → (Fin d → Bool) → ℝ) (x : Fin d → Bool) :
    (flipWalkOp^[r] (fun y ↦ ∑ a ∈ s, w a * f a y)) x =
      ∑ a ∈ s, w a * (flipWalkOp^[r] (f a)) x := by
  have h1 := congrFun (flipWalkOp_iter_sum s r (fun a y ↦ w a * f a y)) x
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact congrFun (flipWalkOp_iter_smul r (w a) (f a)) x

/-- Walsh characters are eigenfunctions of `flipWalkOp` with eigenvalue `1 - 2 * #S / d`. -/
private lemma flipWalkOp_chi {d : ℕ} (hd : 0 < d) (S : Finset (Fin d)) :
    flipWalkOp (chi ℝ S) = fun x ↦ (1 - 2 * (S.card : ℝ) / (d : ℝ)) * chi ℝ S x := by
  ext x
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hterm : ∀ i : Fin d,
      chi ℝ S (Function.update x i (!x i)) = (if i ∈ S then (-1 : ℝ) else 1) * chi ℝ S x := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, neg_one_mul]
      rw [chi_update_of_mem hi, chi_eq_prod_signVal, chi_eq_prod_signVal,
        ← Finset.mul_prod_erase S _ hi]
      cases hxi : x i <;> simp [signVal]
    · simp only [hi, ↓reduceIte, one_mul]
      exact chi_update_of_notMem hi x (!x i)
  simp only [flipWalkOp, hterm, ← Finset.sum_mul]
  have hsum : ∑ i : Fin d, (if i ∈ S then (-1 : ℝ) else 1) = (d : ℝ) - 2 * (S.card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_neg_one]
    have h1 : (Finset.univ.filter (· ∈ S)).card = S.card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : (Finset.univ.filter (· ∉ S)).card = d - S.card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := (· ∈ S))
      rw [h1, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hle : S.card ≤ d := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    rw [h1, h2, Nat.cast_sub hle]
    ring
  rw [hsum]
  field_simp [hd_ne]

private lemma flipWalkOp_iter_chi {d : ℕ} (hd : 0 < d) (r : ℕ) (S : Finset (Fin d)) :
    flipWalkOp^[r] (chi ℝ S) = fun x ↦ (1 - 2 * (S.card : ℝ) / (d : ℝ)) ^ r * chi ℝ S x := by
  induction r with
  | zero => ext x; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, flipWalkOp_smul, flipWalkOp_chi hd]
    ext x
    ring

/-- Spectral diagonalization of `𝔼 x, f x * (flipWalkOp^[r] f) x`. -/
private lemma expect_mul_flipWalkOp_iter {d : ℕ} (hd : 0 < d) (r : ℕ) (f : (Fin d → Bool) → ℝ) :
    𝔼 x : Fin d → Bool, f x * (flipWalkOp^[r] f) x =
      ∑ S : Finset (Fin d), (1 - 2 * (S.card : ℝ) / (d : ℝ)) ^ r * fourierCoeff f S ^ 2 := by
  have hf_eq : f = fun x ↦ ∑ S : Finset (Fin d), fourierCoeff f S * chi ℝ S x := by
    ext x; exact (sum_fourierCoeff_mul_chi f x).symm
  have hiter : flipWalkOp^[r] f =
      fun x ↦ ∑ S : Finset (Fin d),
        ((1 - 2 * (S.card : ℝ) / (d : ℝ)) ^ r * fourierCoeff f S) * chi ℝ S x := by
    conv_lhs => rw [hf_eq]
    rw [flipWalkOp_iter_sum]
    ext x
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [flipWalkOp_iter_smul, flipWalkOp_iter_chi hd]
    ring
  rw [expect_mul_eq_sum_fourierCoeff_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hiter, fourierCoeff_sum_mul_chi]
  ring

/-- Odd-power eigenvalue domination: for odd `r`, `(1 - 2 k / d)^r ≤ exp (-2 r / d)^k`. -/
private lemma eigval_odd_pow_le_exp {d : ℕ} (hd : 0 < d) {r : ℕ} (hr : Odd r) (k : ℕ) :
    (1 - 2 * (k : ℝ) / (d : ℝ)) ^ r ≤ Real.exp (-2 * (r : ℝ) / (d : ℝ)) ^ k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hk : 2 * (k : ℝ) ≤ (d : ℝ)
  · have hnn : 0 ≤ 1 - 2 * (k : ℝ) / (d : ℝ) := by
      have : 2 * (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hk
      linarith
    have hle : 1 - 2 * (k : ℝ) / (d : ℝ) ≤ Real.exp (-(2 * (k : ℝ) / (d : ℝ))) := by
      linarith [Real.add_one_le_exp (-(2 * (k : ℝ) / (d : ℝ)))]
    calc
      (1 - 2 * (k : ℝ) / (d : ℝ)) ^ r
          ≤ Real.exp (-(2 * (k : ℝ) / (d : ℝ))) ^ r := pow_le_pow_left₀ hnn hle r
      _ = Real.exp ((r : ℝ) * (-(2 * (k : ℝ) / (d : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) * (-2 * (r : ℝ) / (d : ℝ))) := by congr 1; ring
      _ = Real.exp (-2 * (r : ℝ) / (d : ℝ)) ^ k := by rw [Real.exp_nat_mul]
  · have hneg : 1 - 2 * (k : ℝ) / (d : ℝ) < 0 := by
      have : 1 < 2 * (k : ℝ) / (d : ℝ) := (one_lt_div hd_pos).mpr (not_le.mp hk)
      linarith
    exact (hr.pow_neg hneg).le.trans (pow_nonneg (Real.exp_nonneg _) k)

/-- For odd `r`, the `r`-step walk quadratic form is bounded by `noiseStability`. -/
private lemma expect_mul_flipWalkOp_iter_le_noiseStability {d : ℕ} (hd : 0 < d) {r : ℕ}
    (hr : Odd r) (f : (Fin d → Bool) → ℝ) :
    𝔼 x : Fin d → Bool, f x * (flipWalkOp^[r] f) x ≤
      noiseStability (Real.exp (-2 * (r : ℝ) / (d : ℝ))) f := by
  rw [expect_mul_flipWalkOp_iter hd r f, noiseStability_eq_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigval_odd_pow_le_exp hd hr S.card) (sq_nonneg _)

/-- Every point reached in `r` single-bit flips lies within Hamming distance `r`. -/
private lemma flipWalkOp_iter_ge_of_hammingDist {d : ℕ} (hd : 0 < d) (r : ℕ) (c : ℝ)
    (g : (Fin d → Bool) → (Fin d → Bool) → ℝ)
    (hg : ∀ x y, hammingDist x y ≤ r → c ≤ g x y) (x : Fin d → Bool) :
    c ≤ (flipWalkOp^[r] (g x)) x := by
  suffices hgen : ∀ k y, hammingDist x y + k ≤ r → c ≤ (flipWalkOp^[k] (g x)) y from
    hgen r x (by simp)
  intro k
  induction k with
  | zero =>
    intro y hy
    simpa using hg x y (by simpa using hy)
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply']
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [flipWalkOp, le_div_iff₀ hd_pos]
    calc
      c * (d : ℝ) = ∑ _i : Fin d, c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin d, (flipWalkOp^[k] (g x)) (Function.update y i (!y i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ih _ ?_
        have hstep : hammingDist y (Function.update y i (!y i)) ≤ 1 := by
          rw [hammingDist]
          calc
            (Finset.univ.filter fun j : Fin d ↦ y j ≠ Function.update y i (!y i) j).card
                ≤ ({i} : Finset (Fin d)).card := by
                  refine Finset.card_le_card fun j hj ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  simp only [Finset.mem_singleton]
                  by_contra hji
                  exact hj (by simp [Function.update_of_ne hji])
            _ = 1 := Finset.card_singleton i
        have htri := hammingDist_triangle x y (Function.update y i (!y i))
        omega

/-- Hölder inequality for probability vectors: if `α_i ≥ 0`, `∑ α_i = 1`, and `0 < θ < 1`, then
`∑ α_i^(1 + θ) ≤ (∑ α_i^2)^θ`. -/
private lemma sum_rpow_one_add_le_sum_sq_rpow {ι : Type*} (s : Finset ι) {α : ι → ℝ}
    (hα : ∀ i ∈ s, 0 ≤ α i) (hsum : ∑ i ∈ s, α i = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∑ i ∈ s, α i ^ (1 + θ) ≤ (∑ i ∈ s, α i ^ 2) ^ θ := by
  have hp : 1 < (1 - θ)⁻¹ := by
    rw [one_lt_inv₀ (by linarith)]
    linarith
  have hconj : ((1 - θ)⁻¹).HolderConjugate θ⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by simp⟩
  have hholder := Real.inner_le_Lp_mul_Lq s (fun i ↦ α i ^ (1 - θ)) (fun i ↦ (α i ^ 2) ^ θ) hconj
  have hlhs : ∑ i ∈ s, α i ^ (1 - θ) * (α i ^ 2) ^ θ = ∑ i ∈ s, α i ^ (1 + θ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnn := hα i hi
    by_cases h0 : α i = 0
    · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
    · have hpos : 0 < α i := lt_of_le_of_ne hnn (Ne.symm h0)
      rw [← Real.rpow_natCast (α i) 2, ← Real.rpow_mul hnn, ← Real.rpow_add hpos]
      congr 1; norm_num; ring
  have hrhs1 : (∑ i ∈ s, |α i ^ (1 - θ)| ^ (1 - θ)⁻¹) ^ (1 / (1 - θ)⁻¹) = 1 := by
    have hinner : ∑ i ∈ s, |α i ^ (1 - θ)| ^ (1 - θ)⁻¹ = ∑ i ∈ s, α i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hα i hi) _), ← Real.rpow_mul (hα i hi),
        mul_inv_cancel₀ (by linarith), Real.rpow_one]
    rw [hinner, hsum, Real.one_rpow]
  have hrhs2 : (∑ i ∈ s, |(α i ^ 2) ^ θ| ^ θ⁻¹) ^ (1 / θ⁻¹) = (∑ i ∈ s, α i ^ 2) ^ θ := by
    have hinner : ∑ i ∈ s, |(α i ^ 2) ^ θ| ^ θ⁻¹ = ∑ i ∈ s, α i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq : 0 ≤ α i ^ 2 := sq_nonneg _
      rw [abs_of_nonneg (Real.rpow_nonneg hsq _), ← Real.rpow_mul hsq,
        mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
    rw [hinner, one_div, inv_inv]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hholder
  exact hholder

/-- Single-partition hypercontractive walk collision bound. -/
private lemma partition_walk_collision_le {d : ℕ} (hd : 0 < d) {r : ℕ} (hr : Odd r)
    (P : Finpartition (Finset.univ : Finset (Fin d → Bool))) :
    let ρ := Real.exp (-2 * (r : ℝ) / (d : ℝ))
    let θ := (1 - ρ) / (1 + ρ)
    ∑ C ∈ P.parts, (𝔼 x : Fin d → Bool,
        ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
          (flipWalkOp^[r] ((C : Set (Fin d → Bool)).indicator 1)) x) ≤
      (∑ C ∈ P.parts, ((C.card : ℝ) / (2 ^ d : ℝ)) ^ 2) ^ θ := by
  intro ρ θ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt1 : ρ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hd_pos)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1θ : 1 + θ = 2 / (1 + ρ) := by
    dsimp only [θ]
    field_simp [show (1 + ρ : ℝ) ≠ 0 by linarith]
    ring
  have hterm : ∀ C ∈ P.parts,
      𝔼 x : Fin d → Bool, ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
          (flipWalkOp^[r] ((C : Set (Fin d → Bool)).indicator 1)) x ≤
        ((C.card : ℝ) / (2 ^ d : ℝ)) ^ (1 + θ) := by
    intro C _
    have h1 := expect_mul_flipWalkOp_iter_le_noiseStability hd hr
      ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ))
    have h2 := noiseStability_le_lpNorm_sq hρ_pos.le hρ_lt1.le
      ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ))
    have h3 : lpNorm (1 + ρ) ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ)) ^ 2 =
        ((C.card : ℝ) / (2 ^ d : ℝ)) ^ (1 + θ) := by
      rw [lpNorm_indicator_one (by linarith : (1 + ρ : ℝ) ≠ 0)]
      have hexp : 𝔼 x : Fin d → Bool,
          (C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x =
          (C.card : ℝ) / (2 ^ d : ℝ) := by
        rw [Finset.expect_univ, NNRat.smul_def, div_eq_inv_mul]
        have hcard : (((Fintype.card (Fin d → Bool) : ℚ≥0)⁻¹ : ℚ≥0) : ℝ) = ((2 ^ d : ℝ))⁻¹ := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [hcard]
        congr 1
        have hsum : ∑ x : Fin d → Bool,
            (C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x =
            ∑ x : Fin d → Bool, if x ∈ C then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ C <;> simp [Set.indicator, hx]
        rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hexp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), h1θ]
      congr 1; ring
    exact (h1.trans h2).trans_eq h3
  have hsum_alpha : ∑ C ∈ P.parts, (C.card : ℝ) / (2 ^ d : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, P.sum_card_parts, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    simp
  exact (Finset.sum_le_sum hterm).trans
    (sum_rpow_one_add_le_sum_sq_rpow P.parts (fun _ _ ↦ by positivity) hsum_alpha hθ_pos hθ_lt1)

/-- Kernel partition of `Fin d → Bool` induced by a hash function `h : (Fin d → Bool) → U`. -/
private noncomputable def kernelPartition {d : ℕ} {U : Type*} (h : (Fin d → Bool) → U) :
    Finpartition (Finset.univ : Finset (Fin d → Bool)) := by
  classical
  let imgs : Finset U := Finset.univ.image h
  let parts : Finset (Finset (Fin d → Bool)) :=
    imgs.image fun u ↦ Finset.univ.filter (fun x ↦ h x = u)
  refine ⟨parts, ?_, ?_, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, -, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, -, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hu₁ : h x = u₁ := (Finset.mem_filter.mp hx₁).2
    have hu₂ : h x = u₂ := (Finset.mem_filter.mp hx₂).2
    exact hne (by rw [← hu₁, ← hu₂])
  · ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
    refine ⟨Finset.univ.filter (fun y ↦ h y = h x), ?_, by simp⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem h (Finset.mem_univ x))
  · intro hbot
    rcases Finset.mem_image.mp hbot with ⟨u, hu, heq⟩
    rcases Finset.mem_image.mp hu with ⟨x, -, rfl⟩
    have hx : x ∈ Finset.univ.filter (fun y ↦ h y = h x) := by simp
    rw [heq] at hx
    exact Finset.notMem_empty x hx

private lemma samePart_kernelPartition_iff {d : ℕ} {U : Type*} (h : (Fin d → Bool) → U)
    (x y : Fin d → Bool) :
    SamePart (kernelPartition h) x y ↔ h x = h y := by
  classical
  rw [samePart_iff]
  constructor
  · rintro ⟨C, hC, hx, hy⟩
    dsimp only [kernelPartition] at hC
    rcases Finset.mem_image.mp hC with ⟨u, -, rfl⟩
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  · intro hxy
    refine ⟨Finset.univ.filter (fun z ↦ h z = h x), ?_, by simp, by simp [hxy]⟩
    dsimp only [kernelPartition]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem h (Finset.mem_univ x))

/-- Hoeffding upper bound on the density of pairs in `{0, 1}^d` at Hamming distance `≤ R`. -/
private lemma density_hammingDist_le_exp {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : R < (d : ℝ) / 2) :
    ((Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
        (hammingDist p.1 p.2 : ℝ) ≤ R).card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) ≤
      Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2) := by
  let S : Finset (Fin d → Bool) :=
    Finset.univ.filter fun z : Fin d → Bool ↦
      ((d : ℝ) / 2 - R) ≤
        ((Finset.univ.filter fun i : Fin d ↦ z i = false).card : ℝ) - (d : ℝ) / 2
  have hcard_pairs :
      (Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
          (hammingDist p.1 p.2 : ℝ) ≤ R).card =
        2 ^ d * S.card := by
    let e : ((Fin d → Bool) × (Fin d → Bool)) ≃ ((Fin d → Bool) × (Fin d → Bool)) :=
      { toFun := fun p ↦ (p.1, fun i ↦ xor (p.1 i) (p.2 i))
        invFun := fun p ↦ (p.1, fun i ↦ xor (p.1 i) (p.2 i))
        left_inv := fun ⟨x, y⟩ ↦
          Prod.ext rfl (funext fun i ↦ by cases hx : x i <;> cases hy : y i <;> simp [hx, hy])
        right_inv := fun ⟨x, y⟩ ↦
          Prod.ext rfl (funext fun i ↦ by cases hx : x i <;> cases hy : y i <;> simp [hx, hy]) }
    have hbij :
        (Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
            (hammingDist p.1 p.2 : ℝ) ≤ R).card =
          ((Finset.univ : Finset (Fin d → Bool)) ×ˢ S).card := by
      refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hcomp :
            (Finset.univ.filter fun i : Fin d ↦ xor (x i) (y i) = false).card +
              hammingDist x y = d := by
          rw [hammingDist]
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin d))) (p := fun i ↦ xor (x i) (y i) = false)
          have heq : (Finset.univ.filter fun i : Fin d ↦ ¬ xor (x i) (y i) = false) =
              Finset.univ.filter fun i : Fin d ↦ x i ≠ y i := by
            ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
          rw [heq, Finset.card_univ, Fintype.card_fin] at hpart
          exact hpart
        have hcast : ((Finset.univ.filter fun i : Fin d ↦ xor (x i) (y i) = false).card : ℝ) +
            (hammingDist x y : ℝ) = (d : ℝ) := by exact_mod_cast hcomp
        change (d : ℝ) / 2 - R ≤
          ((Finset.univ.filter fun i : Fin d ↦ xor (x i) (y i) = false).card : ℝ) - (d : ℝ) / 2
        linarith
      · intro p₁ _ p₂ _ h; exact e.injective h
      · intro ⟨x, z⟩ hxz
        rw [Finset.mem_product] at hxz
        have hz := (Finset.mem_filter.mp hxz.2).2
        refine ⟨(x, fun i ↦ xor (x i) (z i)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcomp :
              (Finset.univ.filter fun i : Fin d ↦ z i = false).card +
                hammingDist x (fun i ↦ xor (x i) (z i)) = d := by
            rw [hammingDist]
            have hpart := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin d))) (p := fun i ↦ z i = false)
            have heq : (Finset.univ.filter fun i : Fin d ↦ ¬ z i = false) =
                Finset.univ.filter fun i : Fin d ↦ x i ≠ xor (x i) (z i) := by
              ext i; cases hx : x i <;> cases hz' : z i <;> simp [hx, hz']
            rw [heq, Finset.card_univ, Fintype.card_fin] at hpart
            exact hpart
          have hcast : ((Finset.univ.filter fun i : Fin d ↦ z i = false).card : ℝ) +
              (hammingDist x (fun i ↦ xor (x i) (z i)) : ℝ) = (d : ℝ) := by exact_mod_cast hcomp
          linarith
        · exact Prod.ext rfl (funext fun i ↦ by cases x i <;> cases z i <;> simp [e])
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hhoeff := card_filter_le_card_filter_sub_half_le (Finset.univ : Finset (Fin d)) false
    (t := (d : ℝ) / 2 - R) (by linarith)
  simp only [Finset.card_univ, Fintype.card_fin] at hhoeff
  have hS_eq : (S.card : ℝ) ≤ (2 ^ d : ℝ) * Real.exp (-(2 * ((d : ℝ) / 2 - R) ^ 2 / (d : ℝ))) := by
    simpa [S] using hhoeff
  rw [hcard_pairs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  rw [mul_div_mul_left _ _ h2pos.ne', div_le_iff₀ h2pos]
  calc
    (S.card : ℝ) ≤ (2 ^ d : ℝ) * Real.exp (-(2 * ((d : ℝ) / 2 - R) ^ 2 / (d : ℝ))) := hS_eq
    _ ≤ (2 ^ d : ℝ) * Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2) := by
      gcongr
      have hsq : 0 ≤ ((d : ℝ) / 2 - R) ^ 2 / (d : ℝ) := by positivity
      linarith [show -(2 * ((d : ℝ) / 2 - R) ^ 2 / (d : ℝ)) =
        -(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2 - ((d : ℝ) / 2 - R) ^ 2 / (d : ℝ) by ring]
    _ = Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2) * (2 ^ d : ℝ) := mul_comm _ _

/-- **Theorem 2.1** (`main.tex:362-372`, Proposition 2.1 in [MNP06]):
If `H` is an `(r, R, p, q)`-sensitive LSH family for `({0, 1}^d, ‖·‖₁)` where `r` is an odd
integer and `R < d / 2`, then
`p ≤ (q + exp (-1/d * (d/2 - R)^2)) ^ ((exp (2r/d) - 1) / (exp (2r/d) + 1))`. -/
theorem mnp_lsh_lower_bound {d : ℕ} {U Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Ω → hammingCubeSet 1 d → U} {r : ℕ} {R p q : ℝ}
    (hH : IsLSHFamily μ H (r : ℝ) R p q) (hr : Odd r) (hR : R < (d : ℝ) / 2) :
    p ≤ (q + Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2)) ^
      ((Real.exp (2 * (r : ℝ) / (d : ℝ)) - 1) / (Real.exp (2 * (r : ℝ) / (d : ℝ)) + 1)) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hexp0 : (Real.exp (2 * (r : ℝ) / (0 : ℕ)) - 1) / (Real.exp (2 * (r : ℝ) / (0 : ℕ)) + 1) =
        0 := by simp
    rw [hexp0, Real.rpow_zero]
    let x₀ : hammingCubeSet 1 0 := hammingCubeEquiv 1 0 (fun i ↦ Fin.elim0 i)
    have hclose : p ≤ μ.real {ω | H ω x₀ = H ω x₀} := hH.close_le (by simp)
    simpa [Measure.real_def] using hclose
  let H' : Ω → (Fin d → Bool) → U := fun ω x ↦ H ω (hammingCubeEquiv 1 d x)
  have hmeas_eq : ∀ x y : Fin d → Bool, MeasurableSet {ω | H' ω x = H' ω y} :=
    fun x y ↦ hH.measurableSet_eq _ _
  have hclose : ∀ x y : Fin d → Bool, hammingDist x y ≤ r →
      p ≤ μ.real {ω | H' ω x = H' ω y} := fun x y hxy ↦
    hH.close_le (by rw [dist_hammingCubeEquiv_one]; exact_mod_cast hxy)
  have hfar : ∀ x y : Fin d → Bool, R < (hammingDist x y : ℝ) →
      μ.real {ω | H' ω x = H' ω y} ≤ q := fun x y hxy ↦
    hH.far_le (by rw [dist_hammingCubeEquiv_one]; exact hxy)
  have : Finite (Finpartition (Finset.univ : Finset (Fin d → Bool))) :=
    finite_finpartition_univ (Fin d → Bool)
  have : Fintype (Finpartition (Finset.univ : Finset (Fin d → Bool))) := Fintype.ofFinite _
  let E : Finpartition (Finset.univ : Finset (Fin d → Bool)) → Set Ω :=
    fun P ↦ {ω | kernelPartition (H' ω) = P}
  have hE_eq : ∀ P, E P = ⋂ x : Fin d → Bool, ⋂ y : Fin d → Bool,
      if SamePart P x y then {ω | H' ω x = H' ω y} else {ω | H' ω x = H' ω y}ᶜ := by
    intro P
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro rfl x y
      by_cases hxy : SamePart (kernelPartition (H' ω)) x y
      · simp only [hxy, ↓reduceIte, Set.mem_ofPred_eq]
        exact (samePart_kernelPartition_iff (H' ω) x y).mp hxy
      · simp only [hxy, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact fun heq ↦ hxy ((samePart_kernelPartition_iff (H' ω) x y).mpr heq)
    · intro h
      refine Finpartition.ext ?_
      ext C
      constructor
      · intro hC
        have hCne : C.Nonempty := (kernelPartition (H' ω)).nonempty_of_mem_parts hC
        obtain ⟨x, hxC⟩ := hCne
        obtain ⟨D, hDP, hxD, -⟩ := samePart_iff.mp (samePart_refl P x)
        suffices hCD : C = D by rwa [hCD]
        ext y
        have hyC : y ∈ C ↔ SamePart (kernelPartition (H' ω)) x y := by
          rw [samePart_iff]
          constructor
          · intro hy; exact ⟨C, hC, hxC, hy⟩
          · rintro ⟨C', hC', hx', hy'⟩
            by_cases hEq : C = C'
            · rwa [hEq]
            · exact ((Finset.disjoint_left.mp
                ((kernelPartition (H' ω)).disjoint hC hC' hEq)) hxC hx').elim
        have hyD : y ∈ D ↔ SamePart P x y := by
          rw [samePart_iff]
          constructor
          · intro hy; exact ⟨D, hDP, hxD, hy⟩
          · rintro ⟨D', hD', hx', hy'⟩
            by_cases hEq : D = D'
            · rwa [hEq]
            · exact ((Finset.disjoint_left.mp (P.disjoint hDP hD' hEq)) hxD hx').elim
        rw [hyC, hyD, samePart_kernelPartition_iff]
        have hxy := h x y
        by_cases hs : SamePart P x y
        · simp only [hs, ↓reduceIte, Set.mem_ofPred_eq] at hxy
          exact ⟨fun _ ↦ hs, fun _ ↦ hxy⟩
        · simp only [hs, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hxy
          exact ⟨fun heq ↦ (hxy heq).elim, fun h' ↦ (hs h').elim⟩
      · intro hC
        have hCne : C.Nonempty := P.nonempty_of_mem_parts hC
        obtain ⟨x, hxC⟩ := hCne
        obtain ⟨D, hD, hxD, -⟩ := samePart_iff.mp (samePart_refl (kernelPartition (H' ω)) x)
        suffices hCD : C = D by rwa [hCD]
        ext y
        have hyC : y ∈ C ↔ SamePart P x y := by
          rw [samePart_iff]
          constructor
          · intro hy; exact ⟨C, hC, hxC, hy⟩
          · rintro ⟨C', hC', hx', hy'⟩
            by_cases hEq : C = C'
            · rwa [hEq]
            · exact ((Finset.disjoint_left.mp (P.disjoint hC hC' hEq)) hxC hx').elim
        have hyD : y ∈ D ↔ SamePart (kernelPartition (H' ω)) x y := by
          rw [samePart_iff]
          constructor
          · intro hy; exact ⟨D, hD, hxD, hy⟩
          · rintro ⟨D', hD', hx', hy'⟩
            by_cases hEq : D = D'
            · rwa [hEq]
            · exact ((Finset.disjoint_left.mp
                ((kernelPartition (H' ω)).disjoint hD hD' hEq)) hxD hx').elim
        rw [hyC, hyD, samePart_kernelPartition_iff]
        have hxy := h x y
        by_cases hs : SamePart P x y
        · simp only [hs, ↓reduceIte, Set.mem_ofPred_eq] at hxy
          exact ⟨fun _ ↦ hxy, fun _ ↦ hs⟩
        · simp only [hs, ↓reduceIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hxy
          exact ⟨fun h' ↦ (hs h').elim, fun heq ↦ (hxy heq).elim⟩
  have hE_meas : ∀ P, MeasurableSet (E P) := fun P ↦ by
    rw [hE_eq P]
    refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_
    by_cases hs : SamePart P x y <;> simp [hs, hmeas_eq x y]
  have hE_disj : Pairwise (fun P₁ P₂ ↦ Disjoint (E P₁) (E P₂)) := by
    intro P₁ P₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  let wP : Finpartition (Finset.univ : Finset (Fin d → Bool)) → ℝ := fun P ↦ μ.real (E P)
  have hwP_nn : ∀ P, 0 ≤ wP P := fun P ↦ measureReal_nonneg
  have hwP_sum : ∑ P, wP P = 1 := by
    have huniv : (⋃ P ∈ (Finset.univ : Finset _), E P) = Set.univ := by
      ext ω; simp [E]
    rw [← measureReal_biUnion_finset (fun P₁ _ P₂ _ h ↦ hE_disj h) (fun P _ ↦ hE_meas P), huniv]
    simp [Measure.real_def]
  have hcoll_eq : ∀ x y : Fin d → Bool,
      μ.real {ω | H' ω x = H' ω y} =
        ∑ P, wP P * ∑ C ∈ P.parts,
          (C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x *
            (C : Set (Fin d → Bool)).indicator 1 y := by
    intro x y
    have hset : {ω | H' ω x = H' ω y} =
        ⋃ P ∈ (Finset.univ.filter fun P ↦ SamePart P x y), E P := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
      constructor
      · intro hxy
        exact ⟨kernelPartition (H' ω), (samePart_kernelPartition_iff (H' ω) x y).mpr hxy, rfl⟩
      · rintro ⟨P, hP, rfl⟩
        exact (samePart_kernelPartition_iff (H' ω) x y).mp hP
    rw [hset, measureReal_biUnion_finset (fun P₁ _ P₂ _ h ↦ hE_disj h) (fun P _ ↦ hE_meas P),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hind : ∑ C ∈ P.parts,
        (C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x *
          (C : Set (Fin d → Bool)).indicator 1 y = if SamePart P x y then 1 else 0 := by
      by_cases hxy : SamePart P x y
      · simp only [hxy, ↓reduceIte]
        obtain ⟨C₀, hC₀, hx₀, hy₀⟩ := samePart_iff.mp hxy
        rw [Finset.sum_eq_single C₀]
        · simp [Set.indicator, hx₀, hy₀]
        · intro C hC hne
          have hnotx : x ∉ C := fun hxC ↦
            Finset.disjoint_left.mp (P.disjoint hC₀ hC hne.symm) hx₀ hxC
          simp [Set.indicator, hnotx]
        · intro h; exact (h hC₀).elim
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun C hC ↦ ?_
        by_cases hx : x ∈ C
        · have hy : y ∉ C := fun hyC ↦ hxy (samePart_iff.mpr ⟨C, hC, hx, hyC⟩)
          simp [Set.indicator, hy]
        · simp [Set.indicator, hx]
    rw [hind]
    split_ifs <;> simp [wP]
  let ρ : ℝ := Real.exp (-2 * (r : ℝ) / (d : ℝ))
  let θ : ℝ := (1 - ρ) / (1 + ρ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt1 : ρ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hd_pos)
  have hθ_eq : θ = (Real.exp (2 * (r : ℝ) / (d : ℝ)) - 1) /
      (Real.exp (2 * (r : ℝ) / (d : ℝ)) + 1) := by
    dsimp only [θ, ρ]
    have hexp_pos : 0 < Real.exp (2 * (r : ℝ) / (d : ℝ)) := Real.exp_pos _
    have hinv : Real.exp (-2 * (r : ℝ) / (d : ℝ)) = (Real.exp (2 * (r : ℝ) / (d : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    field_simp [hexp_pos.ne']
  rw [← hθ_eq]
  have hstep1 : p ≤ ∑ P, wP P * ∑ C ∈ P.parts,
      𝔼 x : Fin d → Bool, ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
        (flipWalkOp^[r] ((C : Set (Fin d → Bool)).indicator 1)) x := by
    have hpt : ∀ x : Fin d → Bool,
        p ≤ (flipWalkOp^[r] (fun y ↦ μ.real {ω | H' ω x = H' ω y})) x :=
      fun x ↦ flipWalkOp_iter_ge_of_hammingDist hd r p
        (fun a b ↦ μ.real {ω | H' ω a = H' ω b}) hclose x
    have havg : p ≤ 𝔼 x : Fin d → Bool,
        (flipWalkOp^[r] (fun y ↦ μ.real {ω | H' ω x = H' ω y})) x := by
      calc
        p = 𝔼 _x : Fin d → Bool, p := by simp
        _ ≤ _ := Finset.expect_le_expect fun x _ ↦ hpt x
    refine havg.trans_eq ?_
    have hexp_rw : ∀ x : Fin d → Bool,
        (flipWalkOp^[r] (fun y ↦ μ.real {ω | H' ω x = H' ω y})) x =
          ∑ P, wP P * ∑ C ∈ P.parts,
            ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
              (flipWalkOp^[r] ((C : Set (Fin d → Bool)).indicator 1)) x := by
      intro x
      have hfun : (fun y ↦ μ.real {ω | H' ω x = H' ω y}) =
          (fun y ↦ ∑ P, wP P * ∑ C ∈ P.parts,
            ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
              ((C : Set (Fin d → Bool)).indicator 1) y) := by
        ext y; exact hcoll_eq x y
      rw [hfun, flipWalkOp_iter_pointwise_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      congr 1
      exact flipWalkOp_iter_pointwise_sum P.parts r _ _ x
    simp_rw [hexp_rw, Finset.expect_sum_comm, ← Finset.mul_expect]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.expect_sum_comm]
  let collSq : Finpartition (Finset.univ : Finset (Fin d → Bool)) → ℝ :=
    fun P ↦ ∑ C ∈ P.parts, ((C.card : ℝ) / (2 ^ d : ℝ)) ^ 2
  have hstep2 : ∑ P, wP P * ∑ C ∈ P.parts,
      𝔼 x : Fin d → Bool, ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
        (flipWalkOp^[r] ((C : Set (Fin d → Bool)).indicator 1)) x ≤
      (∑ P, wP P * collSq P) ^ θ := by
    have h1 : ∑ P, wP P * ∑ C ∈ P.parts,
        𝔼 x : Fin d → Bool, ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
          (flipWalkOp^[r] ((C : Set (Fin d → Bool)).indicator 1)) x ≤
        ∑ P, wP P * (collSq P) ^ θ := by
      refine Finset.sum_le_sum fun P _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (partition_walk_collision_le hd hr P) (hwP_nn P)
    have hθ_nn : 0 ≤ θ := (div_pos (by linarith) (by linarith)).le
    have hθ_le1 : θ ≤ 1 := ((div_lt_one (by linarith)).mpr (by linarith)).le
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ θ) :=
      Real.concaveOn_rpow hθ_nn hθ_le1
    have hjensen := hconc.le_map_sum (t := Finset.univ) (w := wP) (p := collSq)
      (fun P _ ↦ hwP_nn P) hwP_sum (fun P _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp only [smul_eq_mul] at hjensen
    exact h1.trans hjensen
  have hstep3 : ∑ P, wP P * collSq P ≤ q + Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2) := by
    have hident : ∑ P, wP P * collSq P =
        (∑ p : (Fin d → Bool) × (Fin d → Bool), μ.real {ω | H' ω p.1 = H' ω p.2}) /
          ((2 ^ d : ℝ) * (2 ^ d : ℝ)) := by
      have hpair : ∀ P, collSq P =
          (∑ x : Fin d → Bool, ∑ y : Fin d → Bool, ∑ C ∈ P.parts,
            ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
              ((C : Set (Fin d → Bool)).indicator 1) y) /
            ((2 ^ d : ℝ) * (2 ^ d : ℝ)) := by
        intro P
        dsimp only [collSq]
        have hswap :
            ∑ x : Fin d → Bool, ∑ y : Fin d → Bool, ∑ C ∈ P.parts,
              ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
                ((C : Set (Fin d → Bool)).indicator 1) y =
            ∑ C ∈ P.parts, (C.card : ℝ) ^ 2 := by
          calc
            ∑ x : Fin d → Bool, ∑ y : Fin d → Bool, ∑ C ∈ P.parts,
                ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
                  ((C : Set (Fin d → Bool)).indicator 1) y
                = ∑ x : Fin d → Bool, ∑ C ∈ P.parts, ∑ y : Fin d → Bool,
                    ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
                      ((C : Set (Fin d → Bool)).indicator 1) y :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ C ∈ P.parts, ∑ x : Fin d → Bool, ∑ y : Fin d → Bool,
                    ((C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) x) *
                      ((C : Set (Fin d → Bool)).indicator 1) y := Finset.sum_comm
            _ = ∑ C ∈ P.parts, (C.card : ℝ) ^ 2 := by
                  refine Finset.sum_congr rfl fun C _ ↦ ?_
                  have h1 : ∀ z : Fin d → Bool,
                      (C : Set (Fin d → Bool)).indicator (1 : (Fin d → Bool) → ℝ) z =
                        if z ∈ C then (1 : ℝ) else 0 := fun z ↦ by
                    by_cases hz : z ∈ C <;> simp [Set.indicator, hz]
                  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole,
                    Finset.filter_mem_eq_inter, Finset.univ_inter, sq]
        rw [hswap]
        simp_rw [div_pow, ← Finset.sum_div, sq]
      simp_rw [hpair, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [hcoll_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hident]
    have hsplit : ∑ p : (Fin d → Bool) × (Fin d → Bool), μ.real {ω | H' ω p.1 = H' ω p.2} ≤
        q * ((2 ^ d : ℝ) * (2 ^ d : ℝ)) +
          ((Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
            (hammingDist p.1 p.2 : ℝ) ≤ R).card : ℝ) := by
      have hterm : ∀ p : (Fin d → Bool) × (Fin d → Bool),
          μ.real {ω | H' ω p.1 = H' ω p.2} ≤
            q + if (hammingDist p.1 p.2 : ℝ) ≤ R then (1 : ℝ) else 0 := by
        intro p
        by_cases hp : (hammingDist p.1 p.2 : ℝ) ≤ R
        · simp only [hp, ↓reduceIte]
          have hq_nn : 0 ≤ q := by
            have hdist_max :
                R < (hammingDist (fun _ : Fin d ↦ false) (fun _ : Fin d ↦ true) : ℝ) := by
              have hhd : hammingDist (fun _ : Fin d ↦ false) (fun _ : Fin d ↦ true) = d := by
                simp [hammingDist]
              rw [hhd]; linarith
            exact measureReal_nonneg.trans (hfar _ _ hdist_max)
          have hle1 : μ.real {ω | H' ω p.1 = H' ω p.2} ≤ 1 := by
            have hsub := measureReal_mono (μ := μ) (Set.subset_univ {ω | H' ω p.1 = H' ω p.2})
            simpa [Measure.real_def] using hsub
          linarith
        · simp only [hp, ↓reduceIte, add_zero]
          exact hfar p.1 p.2 (not_le.mp hp)
      calc
        ∑ p : (Fin d → Bool) × (Fin d → Bool), μ.real {ω | H' ω p.1 = H' ω p.2}
            ≤ ∑ p : (Fin d → Bool) × (Fin d → Bool),
                (q + if (hammingDist p.1 p.2 : ℝ) ≤ R then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun p _ ↦ hterm p
        _ = q * ((2 ^ d : ℝ) * (2 ^ d : ℝ)) +
              ((Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
                (hammingDist p.1 p.2 : ℝ) ≤ R).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
            push_cast
            ring
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) * (2 ^ d : ℝ) := by positivity
    calc
      (∑ p : (Fin d → Bool) × (Fin d → Bool), μ.real {ω | H' ω p.1 = H' ω p.2}) /
          ((2 ^ d : ℝ) * (2 ^ d : ℝ))
          ≤ (q * ((2 ^ d : ℝ) * (2 ^ d : ℝ)) +
              ((Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
                (hammingDist p.1 p.2 : ℝ) ≤ R).card : ℝ)) /
              ((2 ^ d : ℝ) * (2 ^ d : ℝ)) :=
            div_le_div_of_nonneg_right hsplit h2pos.le
      _ = q + ((Finset.univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) ↦
            (hammingDist p.1 p.2 : ℝ) ≤ R).card : ℝ) / ((2 ^ d : ℝ) * (2 ^ d : ℝ)) := by
            rw [add_div, mul_div_cancel_right₀ _ h2pos.ne']
      _ ≤ q + Real.exp (-(1 / (d : ℝ)) * ((d : ℝ) / 2 - R) ^ 2) := by
            gcongr
            exact density_hammingDist_le_exp hd hR
  have hθ_nn : 0 ≤ θ := (div_pos (by linarith) (by linarith)).le
  have hsum_nn : 0 ≤ ∑ P, wP P * collSq P :=
    Finset.sum_nonneg fun P _ ↦ mul_nonneg (hwP_nn P) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (hstep1.trans hstep2).trans (Real.rpow_le_rpow hsum_nn hstep3 hθ_nn)

end Papers.arxiv_2608_08706
