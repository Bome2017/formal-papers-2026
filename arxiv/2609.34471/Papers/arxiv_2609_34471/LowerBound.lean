module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34471.Defs
public import Papers.arxiv_2609_34471.BinomialTails
public import Papers.arxiv_2609_34471.TalagrandCube
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Pi

/-!
# Lower Bound on Sign-Matrix Discrepancy via Column Replacement

Formalizes the binomial-noise tail bounds, unchanged-column $\ell_1$-concentration, and main
randomized Hadamard column-replacement lower bound of Victor Reis and Zhao Song, *Three Standard
Deviations Suffice While One Does Not* (`arXiv:2609.34471v1`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2609_34471.rademacherNoisePi`, `Papers.arxiv_2609_34471.binomNoiseVec`
- `Papers.arxiv_2609_34471.noise_infNorm_tail_le`,
  `Papers.arxiv_2609_34471.noise_infNorm_tail_le_of_l1_le`,
  `Papers.arxiv_2609_34471.binomNoiseVec_infNorm_tail_le`,
  `Papers.arxiv_2609_34471.binomNoiseVec_infNorm_tail_le_of_l1_le`
- `Papers.arxiv_2609_34471.unchangedCols_l1_tail_lt`
- `Papers.arxiv_2609_34471.prob_matrixDisc_replaceCols_gt`,
  `Papers.arxiv_2609_34471.exists_isPmOne_matrixDisc_gt`,
  `Papers.arxiv_2609_34471.limsup_maxSignDiscRatio_gt`

## Source correspondence
Section 1 (`\label{thm:main}`, lines 114–121), Section 2 (`\label{lem:noise}`, Claim, and proof
of `\label{thm:main}`, lines 198–272), and Appendix B (lines 1094–1149) of
`zhao_victor_spencer_single.tex` (`arXiv:2609.34471v1`).

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Papers.arxiv_2609_34471

/-! ### 1. Finite Rademacher Hypercube Bridges and Signed-Sum Equidistribution -/

private lemma signVecOfBool_injective' {ι : Type*} :
    Function.Injective (Discrepancy.signVecOfBool (α := ι)) := fun _ _ h ↦
  Discrepancy.signVecEquiv.injective (Subtype.ext (by simpa using h))
private lemma measurable_rademacherSum (k : ℕ) : Measurable (rademacherSum k) := by
  rw [rademacherSum_def]; fun_prop
private lemma rademacherPi_singleton_signVecOfBool {ι : Type*} [Fintype ι] (b : ι → Bool) :
    Discrepancy.rademacherPi ι {Discrepancy.signVecOfBool b} =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
  rw [Discrepancy.rademacherPi_def, Measure.pi_singleton]
  have hc : ∀ j : ι, TauCeti.Probability.rademacherMeasure
      {Discrepancy.signVecOfBool b j} = (2 : ℝ≥0∞)⁻¹ := fun j ↦ by
    cases hbj : b j <;>
      simp [Discrepancy.signVecOfBool_apply, hbj, TauCeti.Probability.rademacherMeasure_singleton]
  simp_rw [hc, Finset.prod_const, Finset.card_univ]
private lemma rademacherPi_eq_sum_dirac (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Discrepancy.rademacherPi ι = ∑ b : ι → Bool,
      ((2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι) • Measure.dirac (Discrepancy.signVecOfBool b) := by
  have hae : ∀ᵐ ε ∂(Discrepancy.rademacherPi ι),
      ε ∈ Finset.univ.image (Discrepancy.signVecOfBool (α := ι)) :=
    Discrepancy.ae_isSignVector_rademacherPi.mono fun _ hε ↦ by
      obtain ⟨b, rfl⟩ := Discrepancy.exists_bool_eq_signVecOfBool hε
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  rw [Measure.ae_mem_finset_iff.mp hae,
    Finset.sum_image fun _ _ _ _ h ↦ signVecOfBool_injective' h]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [rademacherPi_singleton_signVecOfBool]
private lemma rademacherPi_apply_eq_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → ℝ)) [DecidablePred (· ∈ A)] :
    Discrepancy.rademacherPi ι A = ((Finset.univ.filter fun b : ι → Bool ↦
      Discrepancy.signVecOfBool b ∈ A).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
  rw [rademacherPi_eq_sum_dirac]; simp only [sum_apply, smul_apply, Measure.dirac_apply,
    Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
private lemma rademacherPi_real_eq_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : (ι → ℝ) → Prop) [DecidablePred P] :
    (Discrepancy.rademacherPi ι).real {ε | P ε} = ((Finset.univ.filter fun b : ι → Bool ↦
      P (Discrepancy.signVecOfBool b)).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [measureReal_def, rademacherPi_apply_eq_card_filter, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    inv_pow, div_eq_mul_inv]; rfl
private noncomputable def flipReindexBoolEquiv {ι : Type*} {k : ℕ} (e : ι ≃ Fin k) (w : ι → ℝ) :
    (ι → Bool) ≃ (Fin k → Bool) where
  toFun b j := if w (e.symm j) = 1 then b (e.symm j) else !(b (e.symm j))
  invFun b' i := if w i = 1 then b' (e i) else !(b' (e i))
  left_inv b := funext fun i ↦ by simp only [Equiv.symm_apply_apply]; split_ifs <;> simp
  right_inv b' := funext fun j ↦ by simp only [Equiv.apply_symm_apply]; split_ifs <;> simp
private lemma rademacherSum_flipReindexBoolEquiv {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι ≃ Fin k) {w : ι → ℝ} (hw : Discrepancy.IsSignVector w) (b : ι → Bool) :
    rademacherSum k (Discrepancy.signVecOfBool (flipReindexBoolEquiv e w b)) =
      ∑ i : ι, Discrepancy.signVecOfBool b i * w i := by
  rw [rademacherSum_apply]
  refine Fintype.sum_equiv e.symm _ (fun i ↦ Discrepancy.signVecOfBool b i * w i) fun j ↦ ?_
  dsimp only [flipReindexBoolEquiv, Equiv.coe_fn_mk]
  rcases hw (e.symm j) with h1 | h1 <;> cases hb : b (e.symm j) <;>
    norm_num [Discrepancy.signVecOfBool_apply, h1, hb]
private lemma rademacherPi_weightedSum_preimage {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι ≃ Fin k) {w : ι → ℝ} (hw : Discrepancy.IsSignVector w) (B : Set ℝ) :
    Discrepancy.rademacherPi ι ((fun u : ι → ℝ ↦ ∑ i : ι, u i * w i) ⁻¹' B) =
      Discrepancy.rademacherPiFin k (rademacherSum k ⁻¹' B) := by
  classical
  change Discrepancy.rademacherPi ι _ = Discrepancy.rademacherPi (Fin k) _
  rw [rademacherPi_apply_eq_card_filter, rademacherPi_apply_eq_card_filter,
    Fintype.card_of_bijective e.bijective, Fintype.card_fin]; congr 2
  refine Finset.card_bij (fun b _ ↦ flipReindexBoolEquiv e w b)
    (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ (flipReindexBoolEquiv e w).injective h)
    (fun b' hb' ↦ ⟨(flipReindexBoolEquiv e w).symm b', ?_,
      (flipReindexBoolEquiv e w).apply_symm_apply b'⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hb ⊢
    rwa [rademacherSum_flipReindexBoolEquiv e hw b]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hb' ⊢
    have hsum := rademacherSum_flipReindexBoolEquiv e hw ((flipReindexBoolEquiv e w).symm b')
    rw [(flipReindexBoolEquiv e w).apply_symm_apply] at hsum; rwa [← hsum]
private lemma rademacherPiFin_real_mul_rademacherSum_eq (k : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (B : Set ℝ) :
    (Discrepancy.rademacherPiFin k).real {ε | s * rademacherSum k ε ∈ B} =
      (Discrepancy.rademacherPiFin k).real {ε | rademacherSum k ε ∈ B} := by
  have heq : {ε : Fin k → ℝ | s * rademacherSum k ε ∈ B} =
      (fun u : Fin k → ℝ ↦ ∑ j : Fin k, u j * s) ⁻¹' B := by
    ext ε; simp only [Set.mem_ofPred_eq, Set.mem_preimage, rademacherSum_apply, Finset.mul_sum]
    simp_rw [mul_comm s]
  rw [measureReal_def, measureReal_def, heq,
    rademacherPi_weightedSum_preimage (Equiv.refl (Fin k)) (fun _ ↦ hs) B]; rfl
private lemma rademacherPi_prod_inter_row_preimage (n : ℕ) {S : Finset (Fin n)}
    (v : S → ℝ) (I : Finset (Fin n)) (B : Fin n → Set ℝ) :
    Discrepancy.rademacherPi (Fin n × S)
      (⋂ i ∈ I, (fun R : Fin n × S → ℝ ↦ ∑ j : S, R (i, j) * v j) ⁻¹' B i) =
      ∏ i ∈ I, Discrepancy.rademacherPi S ((fun u : S → ℝ ↦ ∑ j : S, u j * v j) ⁻¹' B i) := by
  classical
  rw [rademacherPi_apply_eq_card_filter]
  let g : (S → Bool) → ℝ := fun bᵢ ↦ ∑ j : S, Discrepancy.signVecOfBool bᵢ j * v j
  let A : Fin n → Finset (S → Bool) := fun i ↦
    if i ∈ I then Finset.univ.filter (fun bᵢ ↦ g bᵢ ∈ B i) else Finset.univ
  have hcard : (Finset.univ.filter fun b : Fin n × S → Bool ↦ Discrepancy.signVecOfBool b ∈
      ⋂ i ∈ I, (fun R : Fin n × S → ℝ ↦ ∑ j : S, R (i, j) * v j) ⁻¹' B i).card =
      (Fintype.piFinset A).card := by
    refine Finset.card_bij (fun b _ i j ↦ b (i, j)) (fun b hb ↦ ?_)
      (fun b₁ _ b₂ _ h ↦ funext fun ⟨i, j⟩ ↦ congr_fun (congr_fun h i) j)
      (fun c hc ↦ ⟨fun p ↦ c p.1 p.2, ?_, rfl⟩)
    · rw [Fintype.mem_piFinset]; intro i; dsimp only [A]; split_ifs with hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter,
          Set.mem_preimage, g] at hb ⊢
        convert hb i hi using 2 with j; simp [Discrepancy.signVecOfBool_apply]
      · exact Finset.mem_univ _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_preimage]
      intro i hi; have hci := (Fintype.mem_piFinset.mp hc) i
      simp only [A, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, g] at hci
      convert hci using 2 with j; simp [Discrepancy.signVecOfBool_apply]
  have hunit : ((2 ^ Fintype.card S : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ Fintype.card S = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by simp),
      one_pow]
  have hpow : (2 : ℝ≥0∞)⁻¹ ^ Fintype.card (Fin n × S) =
      ∏ _i : Fin n, (2 : ℝ≥0∞)⁻¹ ^ Fintype.card S := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm n, pow_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hcard, Fintype.card_piFinset, hpow, Nat.cast_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_subset (Finset.subset_univ I) fun i _ hi ↦ by
      simp only [A, hi, ↓reduceIte, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hunit]]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [rademacherPi_apply_eq_card_filter]; simp only [A, hi, ↓reduceIte, g, Set.mem_preimage]
private lemma iIndepFun_row_weightedSum (n : ℕ) {S : Finset (Fin n)} (v : S → ℝ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (R : Fin n × S → ℝ) ↦ ∑ j : S, R (i, j) * v j)
      (Discrepancy.rademacherPi (Fin n × S)) :=
  ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun I sets _ ↦
    (rademacherPi_prod_inter_row_preimage n v I sets).trans <| Finset.prod_congr rfl fun i _ ↦ by
      simpa using (rademacherPi_prod_inter_row_preimage n v {i} sets).symm
private lemma identDistrib_row_weightedSum (n : ℕ) {S : Finset (Fin n)} {v : S → ℝ}
    (hv : Discrepancy.IsSignVector v) (i : Fin n) :
    ProbabilityTheory.IdentDistrib (fun R : Fin n × S → ℝ ↦ ∑ j : S, R (i, j) * v j)
      (rademacherSum S.card) (Discrepancy.rademacherPi (Fin n × S))
      (Discrepancy.rademacherPiFin S.card) := by
  have hm1 : Measurable (fun R : Fin n × S → ℝ ↦ ∑ j : S, R (i, j) * v j) := by fun_prop
  have hm2 : Measurable (rademacherSum S.card) := measurable_rademacherSum S.card
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hm1 hB, Measure.map_apply hm2 hB]
  have h1 := rademacherPi_prod_inter_row_preimage n v {i} (fun _ ↦ B)
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at h1
  exact h1.trans (rademacherPi_weightedSum_preimage
    ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))) hv B)

/-- Canonical product measure on `Fin n → Fin k → ℝ` with independent `rademacherPiFin k` rows. -/
noncomputable def rademacherNoisePi (n k : ℕ) : Measure (Fin n → Fin k → ℝ) :=
  Measure.pi fun _ : Fin n ↦ Discrepancy.rademacherPiFin k
/-- Explicit definitional formula for `rademacherNoisePi`. -/
lemma rademacherNoisePi_def (n k : ℕ) :
    rademacherNoisePi n k = Measure.pi fun _ : Fin n ↦ Discrepancy.rademacherPiFin k := by
  unfold rademacherNoisePi; rfl
instance instIsProbabilityMeasureRademacherNoisePi (n k : ℕ) :
    IsProbabilityMeasure (rademacherNoisePi n k) := by rw [rademacherNoisePi_def]; infer_instance
/-- Canonical binomial-noise vector $Y_i(\omega) = S_k(\omega_i)$ on `Fin n → Fin k → ℝ`. -/
def binomNoiseVec (n k : ℕ) (ω : Fin n → Fin k → ℝ) : Fin n → ℝ := fun i ↦ rademacherSum k (ω i)
/-- Explicit function-level definitional formula for `binomNoiseVec`. -/
lemma binomNoiseVec_def (n k : ℕ) :
    binomNoiseVec n k = fun ω i ↦ rademacherSum k (ω i) := by unfold binomNoiseVec; rfl

/-- Pointwise evaluation formula for `binomNoiseVec`. -/
@[simp, grind =] lemma binomNoiseVec_apply (n k : ℕ) (ω : Fin n → Fin k → ℝ) (i : Fin n) :
    binomNoiseVec n k ω i = rademacherSum k (ω i) := by unfold binomNoiseVec; rfl

/-- Coordinates of `binomNoiseVec n k` are mutually independent under `rademacherNoisePi n k`. -/
lemma iIndepFun_binomNoiseVec (n k : ℕ) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ binomNoiseVec n k ω i) (rademacherNoisePi n k) := by
  rw [rademacherNoisePi_def]; simpa only [binomNoiseVec_apply] using
    ProbabilityTheory.iIndepFun_pi fun _ : Fin n ↦ (measurable_rademacherSum k).aemeasurable

/-- Each coordinate of `binomNoiseVec n k` has the law of `rademacherSum k`. -/
lemma identDistrib_binomNoiseVec (n k : ℕ) (i : Fin n) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ binomNoiseVec n k ω i) (rademacherSum k)
      (rademacherNoisePi n k) (Discrepancy.rademacherPiFin k) := by
  rw [rademacherNoisePi_def]
  have hm := measurePreserving_eval (fun _ : Fin n ↦ Discrepancy.rademacherPiFin k) i
  have heq : (fun ω : Fin n → Fin k → ℝ ↦ binomNoiseVec n k ω i) =
      rademacherSum k ∘ Function.eval i := funext fun ω ↦ binomNoiseVec_apply n k ω i
  exact ⟨(heq ▸ (measurable_rademacherSum k).comp hm.measurable).aemeasurable,
    (measurable_rademacherSum k).aemeasurable, by
      rw [heq, ← Measure.map_map (measurable_rademacherSum k) hm.measurable, hm.map_eq]⟩

/-! ### 2. Binomial-Noise $\ell_\infty$ Tail Bounds -/

private lemma sqrt_delta_val : Real.sqrt delta = 1 / 2048 := by
  rw [delta_def, show (2 : ℝ) ^ (-22 : ℤ) = 1 / 2 ^ 22 by norm_num,
    Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos; · norm_num
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
    Real.rpow_one]
private lemma delta_mul_two_pow {m : ℕ} (hm : 22 ≤ m) :
    delta * ((2 ^ m : ℕ) : ℝ) = ((2 ^ (m - 22) : ℕ) : ℝ) := by
  rw [delta_def, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) ^ m = (2 : ℝ) ^ (22 : ℕ) * (2 : ℝ) ^ (m - 22) by
      rw [← pow_add, show 22 + (m - 22) = m by omega]]
  norm_num [← mul_assoc]
private lemma k_even_and_ge_of_delta_mul {n k : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m)
    (hn : 2 ^ 50 ≤ n) (hk : (k : ℝ) = delta * (n : ℝ)) : Even k ∧ 2 ^ 24 ≤ k := by
  obtain ⟨m, rfl⟩ := hn_pow
  have hm : 50 ≤ m := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hn
  have hk_eq : k = 2 ^ (m - 22) :=
    Nat.cast_injective (R := ℝ) (hk.trans (delta_mul_two_pow (by omega)))
  subst hk_eq
  exact ⟨⟨2 ^ (m - 23), by rw [← two_mul, ← pow_succ', show m - 23 + 1 = m - 22 by omega]⟩,
    Nat.pow_le_pow_right (by norm_num) (by omega)⟩
private lemma noise_prod_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n k : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n)
    (hk : (k : ℝ) = delta * (n : ℝ)) {Y : Ω → Fin n → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ Y ω i) μ)
    (hident : ∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω ↦ Y ω i) (rademacherSum k)
      μ (Discrepancy.rademacherPiFin k)) (z : Fin n → ℝ) (I : Finset (Fin n)) :
    μ.real {ω | ‖z + Y ω‖ ≤ (1 + delta) * Real.sqrt n} ≤
      (1 / 2 : ℝ) ^ I.card * Real.exp (∑ i ∈ I, (4 * Real.sqrt delta +
        (1 - z i ^ 2 / (n : ℝ)) / Real.sqrt (2 * Real.pi * delta))) := by
  obtain ⟨hk_even, hk_ge⟩ := k_even_and_ge_of_delta_mul hn_pow hn hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_scale : Real.sqrt (delta / (k : ℝ)) = 1 / Real.sqrt n := by
    rw [show delta / (k : ℝ) = 1 / (n : ℝ) by rw [hk]; field_simp [delta_pos.ne', hn_pos.ne'],
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  let s : Fin n → ℝ := fun i ↦ if 0 ≤ z i then 1 else -1
  have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by dsimp only [s]; split_ifs <;> simp
  have hs_abs : ∀ i, s i * z i = |z i| := fun i ↦ by
    dsimp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let B : Fin n → Set ℝ := fun i ↦ {y : ℝ | |z i| + s i * y ≤ (1 + delta) * Real.sqrt n}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    isClosed_Iic.preimage (by fun_prop : Continuous fun y : ℝ ↦ |z i| + s i * y) |>.measurableSet
  have hsub : {ω | ‖z + Y ω‖ ≤ (1 + delta) * Real.sqrt n} ⊆
      ⋂ i ∈ I, (fun ω ↦ Y ω i) ⁻¹' B i := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, B] at hω ⊢; intro i _
    have hi : |z i + Y ω i| ≤ (1 + delta) * Real.sqrt n := by
      simpa only [Real.norm_eq_abs, Pi.add_apply] using (norm_le_pi_norm (z + Y ω) i).trans hω
    have h2 : s i * (z i + Y ω i) ≤ |z i + Y ω i| := by
      rcases hs_pm i with hs1 | hs1 <;> rw [hs1]
      · simpa using le_abs_self (z i + Y ω i)
      · simpa using neg_le_abs (z i + Y ω i)
    exact ((by rw [mul_add, hs_abs] : |z i| + s i * Y ω i = s i * (z i + Y ω i)) ▸ h2).trans hi
  have hreal_inter : μ.real (⋂ i ∈ I, (fun ω ↦ Y ω i) ⁻¹' B i) =
      ∏ i ∈ I, μ.real ((fun ω ↦ Y ω i) ⁻¹' B i) := by
    rw [measureReal_def, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep
      I fun i _ ↦ hB_meas i, ENNReal.toReal_prod]; rfl
  have hcoord : ∀ i : Fin n, μ.real ((fun ω ↦ Y ω i) ⁻¹' B i) ≤ (1 / 2 : ℝ) * Real.exp
      (4 * Real.sqrt delta + (1 - z i ^ 2 / (n : ℝ)) / Real.sqrt (2 * Real.pi * delta)) :=
    fun i ↦ by
      let C : Set ℝ := {y : ℝ | |z i| + y ≤ (1 + delta) * Real.sqrt n}
      have hC_eq : {ε : Fin k → ℝ | rademacherSum k ε ∈ C} = {ε : Fin k → ℝ |
          |z i| / Real.sqrt n + Real.sqrt ((2 : ℝ) ^ (-22 : ℤ) / (k : ℝ)) * rademacherSum k ε ≤
            1 + (2 : ℝ) ^ (-22 : ℤ)} := by
        ext ε; simp only [Set.mem_ofPred_eq, C, ← delta_def, hsqrt_scale]
        rw [show |z i| / Real.sqrt n + 1 / Real.sqrt n * rademacherSum k ε =
          (|z i| + rademacherSum k ε) / Real.sqrt n by ring, div_le_iff₀ hsqrtn_pos]
      rw [measureReal_def, (hident i).measure_mem_eq (hB_meas i), ← measureReal_def,
        show rademacherSum k ⁻¹' B i = {ε | s i * rademacherSum k ε ∈ C} from rfl,
        rademacherPiFin_real_mul_rademacherSum_eq k (hs_pm i) C, hC_eq]
      exact (rademacherSum_scaled_tail_le hk_even hk_ge
        (div_nonneg (abs_nonneg (z i)) hsqrtn_pos.le)).trans_eq
        (by rw [← delta_def, div_pow, sq_abs, Real.sq_sqrt hn_pos.le])
  refine (measureReal_mono hsub).trans (hreal_inter.trans_le ?_)
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ hcoord i).trans_eq
    (by rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum])

/-- Binomial-noise $\ell_\infty$ tail bound $\mathbb{P}[\|z + Y\|_\infty \le (1 + \delta)\sqrt{n}]
\le 2^{-n} 2^{n/320}$ for powers of two $n \ge 2^{50}$ and $\|z\|_2^2 = (1 - \delta)n^2$. -/
theorem noise_infNorm_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n k : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n)
    (hk : (k : ℝ) = delta * (n : ℝ)) {Y : Ω → Fin n → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ Y ω i) μ)
    (hident : ∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω ↦ Y ω i) (rademacherSum k)
      μ (Discrepancy.rademacherPiFin k))
    {z : Fin n → ℝ} (hz2 : euclidNorm z ^ 2 = (1 - delta) * (n : ℝ) ^ 2) :
    μ.real {ω | ‖z + Y ω‖ ≤ (1 + delta) * Real.sqrt n} ≤
      (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 320) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hprod := noise_prod_bound μ hn_pow hn hk hindep hident z Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  have hsum_z : ∑ i : Fin n, z i ^ 2 = (1 - delta) * (n : ℝ) ^ 2 := by rwa [← euclidNorm_sq]
  have hsum_exp : ∑ i : Fin n, (4 * Real.sqrt delta +
      (1 - z i ^ 2 / (n : ℝ)) / Real.sqrt (2 * Real.pi * delta)) =
      (4 * Real.sqrt delta + delta / Real.sqrt (2 * Real.pi * delta)) * (n : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, hsum_z,
      show (1 - delta) * (n : ℝ) ^ 2 / (n : ℝ) = (1 - delta) * (n : ℝ) by field_simp [hn_pos.ne']]
    ring
  have hcoef : 4 * Real.sqrt delta + delta / Real.sqrt (2 * Real.pi * delta) ≤
      Real.log 2 / 320 := by
    have h2pi_ge : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_d2])
    have hterm : delta / Real.sqrt (2 * Real.pi * delta) =
        Real.sqrt delta / Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity) delta]
      have hsd : 0 < Real.sqrt delta := Real.sqrt_pos.mpr delta_pos
      field_simp [hsd.ne', (show (0 : ℝ) < Real.sqrt (2 * Real.pi) by positivity).ne']
      nlinarith [Real.sq_sqrt delta_pos.le]
    have hdiv_le : Real.sqrt delta / Real.sqrt (2 * Real.pi) ≤ (1 / 2048 : ℝ) / (5 / 2) := by
      rw [sqrt_delta_val]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2pi_ge
    rw [hterm]; rw [sqrt_delta_val] at hdiv_le ⊢; linarith [Real.log_two_gt_d9]
  refine hprod.trans ?_
  rw [show (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) by
      rw [one_div, inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast],
    hsum_exp, show (2 : ℝ) ^ ((n : ℝ) / 320) = Real.exp ((Real.log 2 / 320) * (n : ℝ)) by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef hn_pos.le)) (by positivity)

/-- Sharpened binomial-noise $\ell_\infty$ tail bound $\mathbb{P}[\|z + Y\|_\infty \le
(1 + \delta)\sqrt{n}] \le 2^{-3n}$ under $\|z\|_1 \le 0.99 n^{3/2}$. -/
theorem noise_infNorm_tail_le_of_l1_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n k : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n)
    (hk : (k : ℝ) = delta * (n : ℝ)) {Y : Ω → Fin n → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ Y ω i) μ)
    (hident : ∀ i : Fin n, ProbabilityTheory.IdentDistrib (fun ω ↦ Y ω i) (rademacherSum k)
      μ (Discrepancy.rademacherPiFin k))
    {z : Fin n → ℝ} (hz2 : euclidNorm z ^ 2 = (1 - delta) * (n : ℝ) ^ 2)
    (hz1 : ∑ i : Fin n, |z i| ≤ (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :
    μ.real {ω | ‖z + Y ω‖ ≤ (1 + delta) * Real.sqrt n} ≤ (2 : ℝ) ^ (-3 * (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos : 0 < delta := delta_pos
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Real.sqrt n < |z i|
  have hprod := noise_prod_bound μ hn_pow hn hk hindep hident z I
  have hsum_excess : (n : ℝ) ^ 2 / 200 ≤ ∑ i ∈ I, (z i ^ 2 - (n : ℝ)) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ Real.sqrt n < |z i|) (fun i : Fin n ↦ z i ^ 2 - Real.sqrt n * |z i|)).symm
    have hI_le : ∑ i ∈ I, (z i ^ 2 - Real.sqrt n * |z i|) ≤ ∑ i ∈ I, (z i ^ 2 - (n : ℝ)) :=
      Finset.sum_le_sum fun i hi ↦ by
        linarith [mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.le hsqrtn_pos.le,
          Real.mul_self_sqrt hn_pos.le]
    have hIc_nonpos : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬Real.sqrt n < |z i|),
        (z i ^ 2 - Real.sqrt n * |z i|) ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
      nlinarith [not_lt.mp (Finset.mem_filter.mp hi).2, abs_nonneg (z i),
        show z i ^ 2 = |z i| * |z i| by rw [← sq_abs, sq]]
    have hfull : (n : ℝ) ^ 2 / 200 ≤ ∑ i : Fin n, (z i ^ 2 - Real.sqrt n * |z i|) := by
      rw [Finset.sum_sub_distrib, ← euclidNorm_sq, hz2, ← Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left hz1 hsqrtn_pos.le
      rw [rpow_three_halves_eq_mul_sqrt hn_pos.le] at hmul
      have hdelta : delta ≤ 1 / 200 := by rw [delta_def]; norm_num
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    exact hfull.trans (hsplit.trans_le (by linarith))
  have hexp_le : ∑ i ∈ I, (4 * Real.sqrt delta +
      (1 - z i ^ 2 / (n : ℝ)) / Real.sqrt (2 * Real.pi * delta)) ≤
      (4 * Real.sqrt delta - 1 / (400 * Real.sqrt (2 * delta))) * (n : ℝ) := by
    have hcard_le : (I.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hrewrite : ∑ i ∈ I, (4 * Real.sqrt delta +
        (1 - z i ^ 2 / (n : ℝ)) / Real.sqrt (2 * Real.pi * delta)) =
        4 * Real.sqrt delta * (I.card : ℝ) -
          (∑ i ∈ I, (z i ^ 2 - (n : ℝ))) / ((n : ℝ) * Real.sqrt (2 * Real.pi * delta)) := by
      have hterm : ∀ i : Fin n, 1 - z i ^ 2 / (n : ℝ) = -(z i ^ 2 - (n : ℝ)) / (n : ℝ) :=
        fun i ↦ by field_simp [hn_pos.ne']; ring
      simp_rw [hterm, div_div, neg_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_neg_distrib, ← Finset.sum_div]; ring
    have hdenom : (n : ℝ) * Real.sqrt (2 * Real.pi * delta) ≤
        2 * (n : ℝ) * Real.sqrt (2 * delta) := by
      have hsqrt_pi : Real.sqrt Real.pi ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      have hpi : Real.sqrt (2 * Real.pi * delta) ≤ 2 * Real.sqrt (2 * delta) := by
        rw [show 2 * π * delta = π * (2 * delta) by ring, sqrt_mul pi_pos.le]
        exact mul_le_mul_of_nonneg_right hsqrt_pi (Real.sqrt_nonneg _)
      nlinarith
    have h2d : 0 < 2 * delta := mul_pos (by norm_num) hδ_pos
    have h2pid : 0 < 2 * Real.pi * delta := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ_pos
    have hquot : (n : ℝ) / (400 * Real.sqrt (2 * delta)) ≤
        (∑ i ∈ I, (z i ^ 2 - (n : ℝ))) / ((n : ℝ) * Real.sqrt (2 * Real.pi * delta)) :=
      (by field_simp [hn_pos.ne', (Real.sqrt_pos.mpr h2d).ne']; ring :
        (n : ℝ) / (400 * Real.sqrt (2 * delta)) =
          ((n : ℝ) ^ 2 / 200) / (2 * (n : ℝ) * Real.sqrt (2 * delta))).trans_le <|
        (div_le_div_of_nonneg_left (by positivity)
          (mul_pos hn_pos (Real.sqrt_pos.mpr h2pid)) hdenom).trans
          (div_le_div_of_nonneg_right hsum_excess (by positivity))
    rw [hrewrite, show (4 * Real.sqrt delta - 1 / (400 * Real.sqrt (2 * delta))) * (n : ℝ) =
      4 * Real.sqrt delta * (n : ℝ) - (n : ℝ) / (400 * Real.sqrt (2 * delta)) by ring]
    linarith [mul_le_mul_of_nonneg_left hcard_le (by positivity : 0 ≤ 4 * Real.sqrt delta)]
  have hcoef : 4 * Real.sqrt delta - 1 / (400 * Real.sqrt (2 * delta)) ≤ -3 * Real.log 2 := by
    have hsqrt2_le : Real.sqrt (2 * delta) ≤ (3 / 2 : ℝ) * (1 / 2048) := by
      rw [Real.sqrt_mul (by norm_num), sqrt_delta_val]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (by norm_num)
    have hpos : 0 < 400 * Real.sqrt (2 * delta) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) hδ_pos))
    have hinv_ge : (256 / 75 : ℝ) ≤ 1 / (400 * Real.sqrt (2 * delta)) :=
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hpos
        (mul_le_mul_of_nonneg_left hsqrt2_le (by norm_num))).trans_eq' (by norm_num)
    rw [sqrt_delta_val]; linarith [Real.log_two_lt_d9]
  refine hprod.trans <| (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
    (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le zero_le_one).trans ?_
  rw [one_mul, show (2 : ℝ) ^ (-3 * (n : ℝ)) = Real.exp ((-3 * Real.log 2) * (n : ℝ)) by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef hn_pos.le)
/-- Specialization of `noise_infNorm_tail_le` to `binomNoiseVec n k`. -/
theorem binomNoiseVec_infNorm_tail_le {n k : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m)
    (hn : 2 ^ 50 ≤ n) (hk : (k : ℝ) = delta * (n : ℝ)) {z : Fin n → ℝ}
    (hz2 : euclidNorm z ^ 2 = (1 - delta) * (n : ℝ) ^ 2) :
    (rademacherNoisePi n k).real {ω | ‖z + binomNoiseVec n k ω‖ ≤ (1 + delta) * Real.sqrt n} ≤
      (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 320) :=
  noise_infNorm_tail_le (rademacherNoisePi n k) hn_pow hn hk (iIndepFun_binomNoiseVec n k)
    (identDistrib_binomNoiseVec n k) hz2
/-- Specialization of `noise_infNorm_tail_le_of_l1_le` to `binomNoiseVec n k`. -/
theorem binomNoiseVec_infNorm_tail_le_of_l1_le {n k : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m)
    (hn : 2 ^ 50 ≤ n) (hk : (k : ℝ) = delta * (n : ℝ)) {z : Fin n → ℝ}
    (hz2 : euclidNorm z ^ 2 = (1 - delta) * (n : ℝ) ^ 2)
    (hz1 : ∑ i : Fin n, |z i| ≤ (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :
    (rademacherNoisePi n k).real {ω | ‖z + binomNoiseVec n k ω‖ ≤ (1 + delta) * Real.sqrt n} ≤
      (2 : ℝ) ^ (-3 * (n : ℝ)) :=
  noise_infNorm_tail_le_of_l1_le (rademacherNoisePi n k) hn_pow hn hk
    (iIndepFun_binomNoiseVec n k) (identDistrib_binomNoiseVec n k) hz2 hz1

/-! ### 3. Unchanged-Column $\ell_1$-Norm Concentration via Talagrand's Inequality -/

private lemma sum_coe_eq_sum_univ_of_zero {n : ℕ} (T : Finset (Fin n)) (g : Fin n → ℝ)
    (h0 : ∀ j ∉ T, g j = 0) : (∑ j : T, g j.1) = ∑ j : Fin n, g j :=
  (Finset.sum_bij (fun (j : T) _ ↦ j.1) (fun j _ ↦ j.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).trans
    (Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ h0 j hj)
private lemma hadamard_colSubset_sum_sq {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℝ}
    (hH₀ : H₀.IsHadamard) (T : Finset (Fin n)) (w : T → ℝ) :
    ∑ i : Fin n, (∑ j : T, H₀ i j.1 * w j) ^ 2 = (n : ℝ) * ∑ j : T, w j ^ 2 := by
  let w' : Fin n → ℝ := fun j ↦ if hj : j ∈ T then w ⟨j, hj⟩ else 0
  have hmul : ∀ i : Fin n, ∑ j : T, H₀ i j.1 * w j = H₀.mulVec w' i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, ← sum_coe_eq_sum_univ_of_zero T _ fun j hj ↦ by simp [w', hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w', j.2]
  have hsq : ∑ j : T, w j ^ 2 = ∑ j : Fin n, w' j ^ 2 := by
    rw [← sum_coe_eq_sum_univ_of_zero T _ fun j hj ↦ by simp [w', hj]]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w', j.2]
  simp_rw [hmul, hsq]
  simpa only [dotProduct, sq, Fintype.card_fin] using
    show dotProduct (H₀.mulVec w') (H₀.mulVec w') =
        (Fintype.card (Fin n) : ℝ) * dotProduct w' w' by
      rw [← Matrix.dotProduct_transpose_mulVec, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mulVec_mulVec, hH₀.conjTranspose_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
private lemma sum_abs_le_sqrt_mul_sqrt_sum_sq {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n, v i ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let avg : ℝ := (∑ j : Fin n, |v j|) / (n : ℝ)
  have hnn : 0 ≤ ∑ i : Fin n, (|v i| - avg) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i : Fin n, (|v i| - avg) ^ 2 =
      (∑ i : Fin n, v i ^ 2) - (∑ i : Fin n, |v i|) ^ 2 / (n : ℝ) := by
    have hpt : ∀ i : Fin n, (|v i| - avg) ^ 2 = v i ^ 2 - 2 * avg * |v i| + avg ^ 2 :=
      fun i ↦ by rw [sub_sq, sq_abs]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [avg]; field_simp [hn_pos.ne']; ring
  rw [← Real.sqrt_mul hn_pos.le]; exact Real.le_sqrt_of_sq_le <| by
    rw [mul_comm, ← div_le_iff₀ hn_pos]; linarith
private lemma compl_card_props {n : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n)
    {S : Finset (Fin n)} (hS : (S.card : ℝ) = delta * (n : ℝ)) :
    (Sᶜ.card : ℝ) = (1 - delta) * (n : ℝ) ∧ Even Sᶜ.card ∧ 2 ≤ Sᶜ.card := by
  obtain ⟨m, rfl⟩ := hn_pow
  have hm : 50 ≤ m := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hn
  have hSc : S.card = 2 ^ (m - 22) :=
    Nat.cast_injective (R := ℝ) (hS.trans (delta_mul_two_pow (by omega)))
  have hc : Sᶜ.card + S.card = 2 ^ m := by simp [Fintype.card_fin]
  have hcompl_eq : Sᶜ.card = (2 ^ 22 - 1) * 2 ^ (m - 22) := by
    have h2m : 2 ^ m = 2 ^ 22 * 2 ^ (m - 22) := by
      rw [← pow_add, show 22 + (m - 22) = m by omega]
    rw [Nat.sub_mul, one_mul, ← h2m, ← hSc]; omega
  refine ⟨by have hcr : (Sᶜ.card : ℝ) + S.card = ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hc
             linarith,
    hcompl_eq ▸ ⟨(2 ^ 22 - 1) * 2 ^ (m - 23), by
      rw [show 2 ^ (m - 22) = 2 * 2 ^ (m - 23) by
        rw [← pow_succ', show m - 23 + 1 = m - 22 by omega]]; ring⟩,
    hcompl_eq ▸ le_trans ((show 2 = 2 ^ 1 by norm_num) ▸
      Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_left _ (by norm_num))⟩
private lemma rademacherPi_real_compl_lt {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (c : ℝ) :
    (Discrepancy.rademacherPi ι).real {ε | f ε ≤ c} +
      (Discrepancy.rademacherPi ι).real {ε | c < f ε} = 1 := by
  classical
  rw [rademacherPi_real_eq_card_filter, rademacherPi_real_eq_card_filter, ← add_div]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → Bool)))
    (fun b : ι → Bool ↦ f (Discrepancy.signVecOfBool b) ≤ c)
  simp only [not_le, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at h
  rw [← Nat.cast_add, h, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
private lemma mul_rademacherPiFin_real_lt_le_integral (d : ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ ε, 0 ≤ f ε) (c : ℝ) :
    c * (Discrepancy.rademacherPiFin d).real {ε | c < f ε} ≤
      ∫ ε, f ε ∂(Discrepancy.rademacherPiFin d) := by
  classical
  rw [rademacherPiFin_real_eq_card_filter, integral_rademacherPiFin, smul_eq_mul]
  let F := Finset.univ.filter fun b : Fin d → Bool ↦ c < f (Discrepancy.signVecOfBool b)
  have hsum : (F.card : ℝ) * c ≤ ∑ b : Fin d → Bool, f (Discrepancy.signVecOfBool b) :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : (F.card : ℝ) * c = ∑ _b ∈ F, c).trans_le <|
      (Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2.le).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hf _)
  refine (by ring : c * (F.card / (2 : ℝ) ^ d) = ((2 : ℝ) ^ d)⁻¹ * (F.card * c)).trans_le ?_
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Concentration of the $\ell_1$ norm of an unchanged Hadamard column block:
$\mathbb{P}_\varepsilon[\|H\varepsilon\|_1 > 0.99 n^{3/2}] < 2^{-n/310}$ for powers of two
$n \ge 2^{50}$. -/
theorem unchangedCols_l1_tail_lt {n : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n)
    {H₀ : Matrix (Fin n) (Fin n) ℝ} (hH₀ : H₀.IsHadamard) {S : Finset (Fin n)}
    (hS : (S.card : ℝ) = delta * (n : ℝ)) :
    (Discrepancy.rademacherPi ↥(Sᶜ)).real
      {u | (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) <
        ∑ i : Fin n, |∑ j : ↥(Sᶜ), H₀ i j.1 * u j|} <
      (2 : ℝ) ^ (-(n : ℝ) / 310) := by
  classical
  obtain ⟨hk₁_eq, hk₁_even, hk₁_ge2⟩ := compl_card_props hn_pow hn hS
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ_pos : 0 < delta := delta_pos
  set k₁ : ℕ := Sᶜ.card
  let e : ↥(Sᶜ) ≃ Fin k₁ := (Fintype.equivFin ↥(Sᶜ)).trans (finCongr (Fintype.card_coe Sᶜ))
  let H : Matrix (Fin n) (Fin k₁) ℝ := Matrix.of fun i j ↦ H₀ i (e.symm j).1
  let f : (Fin k₁ → ℝ) → ℝ := fun u ↦ ∑ i : Fin n, |H.mulVec u i|
  have hf_reindex : ∀ b : ↥(Sᶜ) → Bool, f (Discrepancy.signVecOfBool (b ∘ e.symm)) =
      ∑ i : Fin n, |∑ j : ↥(Sᶜ), H₀ i j.1 * Discrepancy.signVecOfBool b j| := fun b ↦
    Finset.sum_congr rfl fun i _ ↦ congrArg abs <| by
      rw [Matrix.mulVec, dotProduct]
      exact Fintype.sum_equiv e.symm _ (fun j ↦ H₀ i j.1 * Discrepancy.signVecOfBool b j)
        fun j ↦ by simp [H, Discrepancy.signVecOfBool_apply]
  have htransport : (Discrepancy.rademacherPi ↥(Sᶜ)).real
      {u | (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) <
        ∑ i : Fin n, |∑ j : ↥(Sᶜ), H₀ i j.1 * u j|} =
      (Discrepancy.rademacherPiFin k₁).real
        {ε | (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) < f ε} := by
    rw [rademacherPi_real_eq_card_filter, rademacherPiFin_real_eq_card_filter,
      Fintype.card_coe Sᶜ]; congr 2
    refine Finset.card_bij (fun b _ ↦ b ∘ e.symm)
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; rwa [hf_reindex])
      (fun b₁ _ b₂ _ h ↦ funext fun j ↦ by simpa using congr_fun h (e j))
      (fun b' hb' ↦ ⟨b' ∘ e, ?_, funext fun _ ↦ by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
    rwa [← hf_reindex (b' ∘ e), show (b' ∘ e) ∘ e.symm = b' from funext fun _ ↦ by simp]
  have hH_pm : H.IsPmOne := fun i j ↦ (Matrix.isHadamard_real_iff_isPmOne.mp hH₀).1 i (e.symm j).1
  have hrow_exp : ∀ i : Fin n, ∫ ε, |H.mulVec ε i| ∂(Discrepancy.rademacherPiFin k₁) =
      ∫ ε, |rademacherSum k₁ ε| ∂(Discrepancy.rademacherPiFin k₁) := fun i ↦ by
    rw [integral_rademacherPiFin, integral_rademacherPiFin, smul_eq_mul, smul_eq_mul]; congr 1
    refine Fintype.sum_equiv (flipReindexBoolEquiv (Equiv.refl (Fin k₁)) (H i)) _ _ fun b ↦ ?_
    rw [rademacherSum_flipReindexBoolEquiv (Equiv.refl (Fin k₁)) (fun j ↦ hH_pm i j) b]
    simp only [Matrix.mulVec, dotProduct, mul_comm (H i _)]
  have hexp_f : ∫ ε, f ε ∂(Discrepancy.rademacherPiFin k₁) ≤
      (4 / 5 : ℝ) * Real.sqrt (1 - delta) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hsum_int : ∫ ε, f ε ∂(Discrepancy.rademacherPiFin k₁) =
        ∑ i : Fin n, ∫ ε, |H.mulVec ε i| ∂(Discrepancy.rademacherPiFin k₁) := by
      simp_rw [integral_rademacherPiFin, smul_eq_mul, f]; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hsum_int, Finset.sum_congr rfl fun i _ ↦ hrow_exp i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (rademacherSum_abs_expectation_le hk₁_even hk₁_ge2)
      hn_pos.le).trans_eq ?_
    rw [show ((k₁ : ℕ) : ℝ) = (1 - delta) * (n : ℝ) from hk₁_eq,
      Real.sqrt_mul (by rw [delta_def]; norm_num), rpow_three_halves_eq_mul_sqrt hn_pos.le]; ring
  let K : Set (Fin k₁ → ℝ) := {u | f u ≤ (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)}
  have hK_conv : Convex ℝ K := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    simp only [K, Set.mem_ofPred_eq, f] at hu₁ hu₂ ⊢
    have hpt : ∀ i : Fin n, |H.mulVec (a • u₁ + b • u₂) i| ≤
        a * |H.mulVec u₁ i| + b * |H.mulVec u₂ i| := fun i ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
      (mul_le_mul_of_nonneg_left hu₂ hb)).trans_eq
      (by linear_combination ((4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) * hab)
  have hPK_ge : delta / 2 ≤ (Discrepancy.rademacherPiFin k₁).real K := by
    set c₀ : ℝ := (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    have hcompl := rademacherPi_real_compl_lt f c₀
    change (Discrepancy.rademacherPiFin k₁).real K +
      (Discrepancy.rademacherPiFin k₁).real {ε | c₀ < f ε} = 1 at hcompl
    have hmarkov := (mul_rademacherPiFin_real_lt_le_integral k₁
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) c₀).trans
      (hexp_f.trans_eq (by dsimp only [c₀]; ring : _ = c₀ * Real.sqrt (1 - delta)))
    have hsqrt_le : Real.sqrt (1 - delta) ≤ 1 - delta / 2 :=
      Real.sqrt_le_iff.mpr ⟨by rw [delta_def]; norm_num, by nlinarith [sq_nonneg delta]⟩
    linarith [le_of_mul_le_mul_left hmarkov hc₀_pos]
  have hPK_pos : 0 < (Discrepancy.rademacherPiFin k₁).real K := by linarith
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hPK_pos
    exact lt_irrefl 0 hPK_pos
  have hH_l2 : ∀ w, ∑ i : Fin n, (H.mulVec w i) ^ 2 = (n : ℝ) * euclidNorm w ^ 2 := by
    intro w; have h1 : ∀ i : Fin n, H.mulVec w i = ∑ j : ↥(Sᶜ), H₀ i j.1 * w (e j) := fun i ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Fintype.sum_equiv e.symm _ (fun j ↦ H₀ i j.1 * w (e j)) fun j ↦ by simp [H]
    simp_rw [h1]; rw [hadamard_colSubset_sum_sq hH₀ Sᶜ (fun j ↦ w (e j)), euclidNorm_sq]
    congr 1; exact Fintype.sum_equiv e _ (fun j ↦ w j ^ 2) fun _ ↦ rfl
  have hlip : ∀ ε : Fin k₁ → ℝ, f ε ≤
      (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) + (n : ℝ) * euclidDistSet ε K := fun ε ↦ by
    have hpt : ∀ u ∈ K, (f ε - (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) / (n : ℝ) ≤
        dist (WithLp.toLp 2 ε) (WithLp.toLp 2 u) := fun u hu ↦ by
      have hsub_l1 : f ε - f u ≤ f (ε - u) := by
        dsimp only [f]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ (abs_sub_abs_le_abs_sub _ _).trans_eq
          (congrArg abs (by simp [Matrix.mulVec_sub]))
      have hcs := sum_abs_le_sqrt_mul_sqrt_sum_sq (by omega : 0 < n) (H.mulVec (ε - u))
      rw [hH_l2 (ε - u), Real.sqrt_mul hn_pos.le, Real.sqrt_sq (euclidNorm_nonneg (ε - u)),
        ← mul_assoc, Real.mul_self_sqrt hn_pos.le] at hcs
      rw [div_le_iff₀ hn_pos, mul_comm _ (n : ℝ), show dist (WithLp.toLp 2 ε) (WithLp.toLp 2 u) =
        euclidNorm (ε - u) by rw [euclidNorm_def, dist_eq_norm]; rfl]
      have hu' : f u ≤ (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := hu; linarith
    have hinf : (f ε - (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) / (n : ℝ) ≤ euclidDistSet ε K := by
      rw [euclidDistSet_def]; exact (Metric.le_infDist (hK_ne.image _)).mpr fun _ ⟨u, hu, hy⟩ ↦
        hy ▸ hpt u hu
    rw [div_le_iff₀ hn_pos] at hinf; linarith
  set t₀ : ℝ := Real.exp ((19 / 100 : ℝ) ^ 2 * (n : ℝ) / 16)
  have ht₀_pos : 0 < t₀ := Real.exp_pos _
  let g : (Fin k₁ → ℝ) → ℝ := fun ε ↦ Real.exp (euclidDistSet ε K ^ 2 / 16)
  have hevent_sub : {ε : Fin k₁ → ℝ | (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) < f ε} ⊆
      {ε : Fin k₁ → ℝ | t₀ ≤ g ε} := fun ε hε ↦ by
    simp only [Set.mem_ofPred_eq, t₀, g] at hε ⊢
    have h := hlip ε; rw [rpow_three_halves_eq_mul_sqrt hn_pos.le] at h hε
    have hdist_gt : (19 / 100 : ℝ) * Real.sqrt n < euclidDistSet ε K := by nlinarith
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
    simpa only [mul_pow, sq_sqrt hn_pos.le] using pow_le_pow_left₀ (by positivity) hdist_gt.le 2
  have hmarkov_exp := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (integrable_rademacherPiFin k₁ g) t₀
  have hinv_le : 1 / (Discrepancy.rademacherPiFin k₁).real K ≤ 2 / delta :=
    (div_le_div_of_nonneg_left (zero_le_one' ℝ) (by positivity) hPK_ge).trans_eq
      (by field_simp [hδ_pos.ne'])
  have hprob_le : (Discrepancy.rademacherPiFin k₁).real
      {ε | (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) < f ε} ≤
      (2 / delta) * Real.exp (-((19 / 100 : ℝ) ^ 2 * (n : ℝ) / 16)) := by
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hevent_sub) ht₀_pos.le).trans
      (hmarkov_exp.trans ((talagrand_euclidDistSet_exp_le k₁ hK_conv hPK_pos).trans hinv_le))
    exact ((le_div_iff₀' ht₀_pos).mpr h1).trans_eq (by simp [t₀, div_eq_mul_inv, Real.exp_neg])
  have hnum_lt : (2 / delta) * Real.exp (-((19 / 100 : ℝ) ^ 2 * (n : ℝ) / 16)) <
      (2 : ℝ) ^ (-(n : ℝ) / 310) := by
    rw [show 2 / delta = Real.exp (23 * Real.log 2) by
        rw [delta_def, show (2 : ℝ) / (2 : ℝ) ^ (-22 : ℤ) = (2 : ℝ) ^ (23 : ℝ) by norm_num,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring,
      ← Real.exp_add, show (2 : ℝ) ^ (-(n : ℝ) / 310) =
        Real.exp (-(Real.log 2 / 310) * (n : ℝ)) by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
    refine Real.exp_lt_exp.mpr ?_
    have hn_big : ((2 ^ 50 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have hgap : (1 / 50000 : ℝ) ≤ (19 / 100 : ℝ) ^ 2 / 16 - log 2 / 310 := by
      linarith [log_two_lt_d9]
    have hmul_n := mul_le_mul hgap hn_big (by positivity) (by linarith)
    push_cast at hmul_n; linarith [Real.log_two_lt_d9]
  rw [htransport]; exact hprob_le.trans_lt hnum_lt
/-! ### 4. Main Column-Replacement Discrepancy Lower Bound -/
private def splitBoolEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ (↥(Sᶜ) → Bool) × (↥S → Bool) where
  toFun b := (fun j ↦ b j.1, fun j ↦ b j.1)
  invFun p j := if hj : j ∈ S then p.2 ⟨j, hj⟩ else p.1 ⟨j, Finset.mem_compl.mpr hj⟩
  left_inv b := funext fun _ ↦ by dsimp only; split_ifs <;> rfl
  right_inv p := Prod.ext
    (funext fun j ↦ by simp [Finset.mem_compl.mp j.2]) (funext fun j ↦ by simp [j.2])
private lemma replaceCols_mulVec_splitBoolEquiv {n : ℕ} (H₀ : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (R : Fin n × S → ℝ) (b₁ : ↥(Sᶜ) → Bool) (b₂ : ↥S → Bool) :
    (replaceCols H₀ S R).mulVec (Discrepancy.signVecOfBool ((splitBoolEquiv S).symm (b₁, b₂))) =
      (fun i : Fin n ↦ ∑ j : ↥(Sᶜ), H₀ i j.1 * Discrepancy.signVecOfBool b₁ j) +
        (fun i : Fin n ↦ ∑ j : ↥S, R (i, j) * Discrepancy.signVecOfBool b₂ j) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [← Finset.sum_compl_add_sum S]; congr 1
  · exact (Finset.sum_bij (fun (j : ↥(Sᶜ)) _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ by simp [splitBoolEquiv, Discrepancy.signVecOfBool_apply,
        Finset.mem_compl.mp j.2]).symm
  · exact (Finset.sum_bij (fun (j : ↥S) _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ by simp [splitBoolEquiv, Discrepancy.signVecOfBool_apply, j.2]).symm
/-- High-probability lower bound $\mathbb{P}[\mathrm{disc}([H \mid R]) > (1 + \delta)\sqrt{n}]
\ge 1 - 2^{-n/20000}$ for Hadamard column replacement on powers of two $n \ge 2^{50}$. -/
theorem prob_matrixDisc_replaceCols_gt {n : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n)
    {H₀ : Matrix (Fin n) (Fin n) ℝ} (hH₀ : H₀.IsHadamard) {S : Finset (Fin n)}
    (hS : (S.card : ℝ) = delta * (n : ℝ)) :
    1 - (2 : ℝ) ^ (-(n : ℝ) / 20000) ≤
      (Discrepancy.rademacherPi (Fin n × S)).real
        {R | (1 + delta) * Real.sqrt n < matrixDisc (replaceCols H₀ S R)} := by
  classical
  obtain ⟨hk₁_eq, _, _⟩ := compl_card_props hn_pow hn hS
  have hδ_pos : 0 < delta := delta_pos
  set μR := Discrepancy.rademacherPi (Fin n × S)
  set c : ℝ := (1 + delta) * Real.sqrt n
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let E : (Fin n → Bool) → Set (Fin n × S → ℝ) := fun b ↦
    {R | ‖(replaceCols H₀ S R).mulVec (Discrepancy.signVecOfBool b)‖ ≤ c}
  have hunion : {R | matrixDisc (replaceCols H₀ S R) ≤ c} ⊆ ⋃ b : Fin n → Bool, E b := by
    intro R hR; obtain ⟨x, hx_sign, hx_le⟩ := (matrixDisc_le_iff hc_nn).mp hR
    obtain ⟨b, rfl⟩ := Discrepancy.exists_bool_eq_signVecOfBool hx_sign
    exact Set.mem_iUnion.mpr ⟨b, (pi_norm_le_iff_of_nonneg hc_nn).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using hx_le i⟩
  have hunion_le : μR.real {R | matrixDisc (replaceCols H₀ S R) ≤ c} ≤
      ∑ b : Fin n → Bool, μR.real (E b) :=
    (measureReal_mono hunion).trans (measureReal_iUnion_fintype_le E)
  let zOf : (↥(Sᶜ) → Bool) → (Fin n → ℝ) := fun b₁ i ↦
    ∑ j : ↥(Sᶜ), H₀ i j.1 * Discrepancy.signVecOfBool b₁ j
  have hz2 : ∀ b₁ : ↥(Sᶜ) → Bool, euclidNorm (zOf b₁) ^ 2 = (1 - delta) * (n : ℝ) ^ 2 := by
    intro b₁; rw [euclidNorm_sq]; dsimp only [zOf]
    rw [hadamard_colSubset_sum_sq hH₀ Sᶜ (Discrepancy.signVecOfBool b₁)]
    simp_rw [(Discrepancy.isSignVector_signVecOfBool b₁).sq_eq_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe Sᶜ, nsmul_eq_mul, mul_one, hk₁_eq]; ring
  have hE_eq : ∀ (b₁ : ↥(Sᶜ) → Bool) (b₂ : ↥S → Bool), E ((splitBoolEquiv S).symm (b₁, b₂)) =
      {R | ‖zOf b₁ + fun i ↦ ∑ j : S, R (i, j) * Discrepancy.signVecOfBool b₂ j‖ ≤ c} :=
    fun b₁ b₂ ↦ Set.ext fun _ ↦ by
      simp only [E, Set.mem_ofPred_eq, replaceCols_mulVec_splitBoolEquiv]; rfl
  have hEb_any : ∀ (b₁ : ↥(Sᶜ) → Bool) (b₂ : ↥S → Bool),
      μR.real (E ((splitBoolEquiv S).symm (b₁, b₂))) ≤
        (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 320) := fun b₁ b₂ ↦ by
    rw [hE_eq]; exact noise_infNorm_tail_le μR hn_pow hn hS (iIndepFun_row_weightedSum n _)
      (identDistrib_row_weightedSum n (Discrepancy.isSignVector_signVecOfBool b₂)) (hz2 b₁)
  have hEb_good : ∀ (b₁ : ↥(Sᶜ) → Bool) (b₂ : ↥S → Bool),
      ∑ i : Fin n, |zOf b₁ i| ≤ (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) →
      μR.real (E ((splitBoolEquiv S).symm (b₁, b₂))) ≤ (2 : ℝ) ^ (-3 * (n : ℝ)) :=
    fun b₁ b₂ hl1 ↦ by
      rw [hE_eq]; exact noise_infNorm_tail_le_of_l1_le μR hn_pow hn hS
        (iIndepFun_row_weightedSum n _)
        (identDistrib_row_weightedSum n (Discrepancy.isSignVector_signVecOfBool b₂)) (hz2 b₁) hl1
  have hsum_split : ∑ b : Fin n → Bool, μR.real (E b) =
      ∑ b₁ : ↥(Sᶜ) → Bool, ∑ b₂ : ↥S → Bool, μR.real (E ((splitBoolEquiv S).symm (b₁, b₂))) :=
    (Fintype.sum_equiv (splitBoolEquiv S) _
      (fun p ↦ μR.real (E ((splitBoolEquiv S).symm p))) fun _ ↦ by simp).trans
      (Fintype.sum_prod_type _)
  let Bad : Finset (↥(Sᶜ) → Bool) := Finset.univ.filter fun b₁ : ↥(Sᶜ) → Bool ↦
    (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) < ∑ i : Fin n, |zOf b₁ i|
  let Good : Finset (↥(Sᶜ) → Bool) := Finset.univ.filter fun b₁ : ↥(Sᶜ) → Bool ↦
    ¬((99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) < ∑ i : Fin n, |zOf b₁ i|)
  have hBad_card : (Bad.card : ℝ) < (2 : ℝ) ^ Sᶜ.card * (2 : ℝ) ^ (-(n : ℝ) / 310) := by
    have hclaim := unchangedCols_l1_tail_lt hn_pow hn hH₀ hS
    rw [rademacherPi_real_eq_card_filter, Fintype.card_coe Sᶜ, div_lt_iff₀ (by positivity)]
      at hclaim; simpa only [Bad, zOf, mul_comm ((2 : ℝ) ^ Sᶜ.card)] using hclaim
  have h2pow_prod : (2 : ℝ) ^ Sᶜ.card * (2 : ℝ) ^ S.card = (2 : ℝ) ^ n := by
    rw [← pow_add]; congr 1; simp [Fintype.card_fin]
  have hGood_sum : ∑ b₁ ∈ Good, ∑ b₂ : ↥S → Bool,
      μR.real (E ((splitBoolEquiv S).symm (b₁, b₂))) ≤ (2 : ℝ) ^ (-2 * (n : ℝ)) := by
    have hGood_card : (Good.card : ℝ) ≤ (2 : ℝ) ^ Sᶜ.card := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe Sᶜ])
    calc ∑ b₁ ∈ Good, ∑ b₂ : ↥S → Bool, μR.real (E ((splitBoolEquiv S).symm (b₁, b₂)))
        ≤ ∑ _b₁ ∈ Good, ∑ _b₂ : ↥S → Bool, (2 : ℝ) ^ (-3 * (n : ℝ)) :=
          Finset.sum_le_sum fun b₁ hb₁ ↦ Finset.sum_le_sum fun b₂ _ ↦
            hEb_good b₁ b₂ (not_lt.mp (Finset.mem_filter.mp hb₁).2)
      _ = (Good.card : ℝ) * ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (-3 * (n : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ Sᶜ.card * (2 : ℝ) ^ S.card) * (2 : ℝ) ^ (-3 * (n : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_right hGood_card
            (by positivity : 0 ≤ (2 : ℝ) ^ S.card * (2 : ℝ) ^ (-3 * (n : ℝ)))]
      _ = (2 : ℝ) ^ (-2 * (n : ℝ)) := by
          rw [h2pow_prod, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  have hBad_sum : ∑ b₁ ∈ Bad, ∑ b₂ : ↥S → Bool,
      μR.real (E ((splitBoolEquiv S).symm (b₁, b₂))) <
      (2 : ℝ) ^ (-(n : ℝ) / 310 + (n : ℝ) / 320) := by
    calc ∑ b₁ ∈ Bad, ∑ b₂ : ↥S → Bool, μR.real (E ((splitBoolEquiv S).symm (b₁, b₂)))
        ≤ ∑ _b₁ ∈ Bad, ∑ _b₂ : ↥S → Bool,
            ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 320)) :=
          Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦ hEb_any b₁ b₂
      _ = (Bad.card : ℝ) * ((2 : ℝ) ^ S.card *
            ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 320))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ < ((2 : ℝ) ^ Sᶜ.card * (2 : ℝ) ^ (-(n : ℝ) / 310)) *
            ((2 : ℝ) ^ S.card * ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 320))) :=
          mul_lt_mul_of_pos_right hBad_card (by positivity)
      _ = ((2 : ℝ) ^ Sᶜ.card * (2 : ℝ) ^ S.card) * (2 : ℝ) ^ (-(n : ℝ)) *
            ((2 : ℝ) ^ (-(n : ℝ) / 310) * (2 : ℝ) ^ ((n : ℝ) / 320)) := by ring
      _ = (2 : ℝ) ^ (-(n : ℝ) / 310 + (n : ℝ) / 320) := by
          rw [h2pow_prod, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hcomb_lt : (2 : ℝ) ^ (-2 * (n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ) / 310 + (n : ℝ) / 320) <
      (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
    have hn_big : ((2 ^ 50 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have hterm1 : (2 : ℝ) ^ (-2 * (n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / 9920) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast at hn_big; linarith)
    have hdouble : 2 * (2 : ℝ) ^ (-(n : ℝ) / 9920) = (2 : ℝ) ^ (1 - (n : ℝ) / 9920) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 9920) = (2 : ℝ) ^ (1 : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) / 9920) by rw [Real.rpow_one], ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [show -(n : ℝ) / 310 + (n : ℝ) / 320 = -(n : ℝ) / 9920 by ring]
    exact (by linarith : _ ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) / 9920)).trans_lt <| hdouble.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast at hn_big; linarith))
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun b₁ : ↥(Sᶜ) → Bool ↦ (99 / 100 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) < ∑ i : Fin n, |zOf b₁ i|)
    (fun b₁ : ↥(Sᶜ) → Bool ↦ ∑ b₂ : ↥S → Bool,
      μR.real (E ((splitBoolEquiv S).symm (b₁, b₂))))).symm
  change ∑ b₁ : ↥(Sᶜ) → Bool, _ = (∑ b₁ ∈ Bad, _) + (∑ b₁ ∈ Good, _) at hpart
  have hbad_prob_lt : μR.real {R | matrixDisc (replaceCols H₀ S R) ≤ c} <
      (2 : ℝ) ^ (-(n : ℝ) / 20000) :=
    (hunion_le.trans_eq (hsum_split.trans hpart)).trans_lt (by linarith)
  linarith [rademacherPi_real_compl_lt (fun R ↦ matrixDisc (replaceCols H₀ S R)) c]

/-- Existence of a sign array $R \in \{-1, 1\}^{n \times S}$ such that $[H \mid R]$ is a
$\pm 1$-matrix with discrepancy exceeding $(1 + \delta)\sqrt{n}$. -/
theorem exists_signVec_replaceCols_matrixDisc_gt {n : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m)
    (hn : 2 ^ 50 ≤ n) {H₀ : Matrix (Fin n) (Fin n) ℝ} (hH₀ : H₀.IsHadamard)
    {S : Finset (Fin n)} (hS : (S.card : ℝ) = delta * (n : ℝ)) :
    ∃ R : Fin n × S → ℝ, Discrepancy.IsSignVector R ∧ (replaceCols H₀ S R).IsPmOne ∧
      (1 + delta) * Real.sqrt n < matrixDisc (replaceCols H₀ S R) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hprob := prob_matrixDisc_replaceCols_gt hn_pow hn hH₀ hS
  have hlt1 : (2 : ℝ) ^ (-(n : ℝ) / 20000) < 1 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (div_neg_of_neg_of_pos (neg_neg_of_pos hn_pos) (by norm_num))).trans_eq (Real.rpow_zero 2)
  have hpos : 0 < (Discrepancy.rademacherPi (Fin n × S)).real
      {R | (1 + delta) * Real.sqrt n < matrixDisc (replaceCols H₀ S R)} := by linarith
  rw [rademacherPi_real_eq_card_filter] at hpos
  obtain ⟨b, hb⟩ := Finset.card_pos.mp <| by
    by_contra! h; rw [Nat.le_zero.mp h, Nat.cast_zero, zero_div] at hpos; exact lt_irrefl 0 hpos
  exact ⟨Discrepancy.signVecOfBool b, Discrepancy.isSignVector_signVecOfBool b,
    isPmOne_replaceCols (Matrix.isHadamard_real_iff_isPmOne.mp hH₀).1
      (Discrepancy.isSignVector_signVecOfBool b), (Finset.mem_filter.mp hb).2⟩

/-- For every power of two $n \ge 2^{50}$, there exists an $n \times n$ sign matrix
$A \in \{-1, 1\}^{n \times n}$ whose discrepancy exceeds $(1 + \delta)\sqrt{n}$. -/
theorem exists_isPmOne_matrixDisc_gt {n : ℕ} (hn_pow : ∃ m : ℕ, n = 2 ^ m) (hn : 2 ^ 50 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsPmOne ∧ (1 + delta) * Real.sqrt n < matrixDisc A := by
  classical
  obtain ⟨m, rfl⟩ := hn_pow
  have hm : 50 ≤ m := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hn
  obtain ⟨S, hS_mem⟩ := Finset.powersetCard_nonempty.mpr
    (show 2 ^ (m - 22) ≤ (Finset.univ : Finset (Fin (2 ^ m))).card by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hS_card : (S.card : ℝ) = delta * ((2 ^ m : ℕ) : ℝ) := by
    rw [(Finset.mem_powersetCard.mp hS_mem).2, delta_mul_two_pow (by omega)]
  obtain ⟨R, -, hpm, hdisc⟩ := exists_signVec_replaceCols_matrixDisc_gt ⟨m, rfl⟩ hn
    (Matrix.isHadamard_sylvesterMatrix m) hS_card
  exact ⟨replaceCols (Matrix.sylvesterMatrix m) S R, hpm, hdisc⟩

/-- For every $m \ge 50$, the extremal sign-matrix discrepancy ratio satisfies
$1 + \delta < D_{2^m}^\pm$. -/
theorem one_add_delta_lt_maxSignDiscRatio_two_pow {m : ℕ} (hm : 50 ≤ m) :
    1 + delta < maxSignDiscRatio (2 ^ m) := by
  obtain ⟨A, hA_pm, hA_disc⟩ :=
    exists_isPmOne_matrixDisc_gt ⟨m, rfl⟩ (Nat.pow_le_pow_right (by norm_num) hm)
  exact ((lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hA_disc).trans_le
    (div_sqrt_le_maxSignDiscRatio hA_pm)
/-- `maxSignDiscRatio` is bounded above along `Filter.atTop` by $6$. -/
lemma isBoundedUnder_maxSignDiscRatio :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop maxSignDiscRatio :=
  ⟨6, Filter.eventually_map.mpr (Filter.Eventually.of_forall maxSignDiscRatio_le_six)⟩
/-- `maxSignDiscRatio` is cobounded below along `Filter.atTop` (witnessed by $0$). -/
lemma isCoboundedUnder_maxSignDiscRatio :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop maxSignDiscRatio :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall maxSignDiscRatio_nonneg)
/-- Asymptotic lower bound $1 + \delta \le \limsup_{n \to \infty} D_n^\pm$. -/
theorem one_add_delta_le_limsup_maxSignDiscRatio :
    1 + delta ≤ Filter.limsup maxSignDiscRatio Filter.atTop := by
  refine Filter.le_limsup_of_frequently_le ?_ isBoundedUnder_maxSignDiscRatio
  rw [Filter.frequently_atTop]; exact fun N ↦ ⟨2 ^ max 50 N,
    (le_max_right 50 N).trans (Nat.lt_two_pow_self (n := max 50 N)).le,
    (one_add_delta_lt_maxSignDiscRatio_two_pow (le_max_left 50 N)).le⟩
/-- Resolution of Bandeira's conjecture: $\limsup_{n \to \infty} D_n^\pm > 1.0000002$. -/
theorem limsup_maxSignDiscRatio_gt :
    (1.0000002 : ℝ) < Filter.limsup maxSignDiscRatio Filter.atTop := by
  have hgt : (1.0000002 : ℝ) < 1 + delta := by rw [delta_def]; norm_num
  exact hgt.trans_le one_add_delta_le_limsup_maxSignDiscRatio

end Papers.arxiv_2609_34471
