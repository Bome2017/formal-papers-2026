module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09936.Defs
public import Papers.arxiv_2602_09936.Algorithms
public import Papers.arxiv_2602_09936.LloydFailure
public import Papers.arxiv_2602_09936.HartiganAvoidance
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems, Algorithmic Consequences, and Canonical GMM Witnesses

Formalizes the rigorous finite-sample and asymptotic counterparts of the informal main theorem
(`\label{thm:informal_no_spurious_fixed_points}`) and its algorithmic and random-class
consequences (`main.tex:190-228, 588, 955-958`) from `arXiv:2602.09936v1`, together with explicit
canonical Gaussian mixture probability spaces and joint non-vacuity witnesses.

## Main declarations

- **Lloyd finite-sample & asymptotic high-noise theorems**:
  `lloydTypicalSigma_two_sq_lt_nat`, `lloydTypicalRho_two_le_one_sub_inv_sq`,
  `lloydTypicalRho_two_le_one_sub_inv_sq_of_two_mul`,
  `lloyd_high_noise_prob_not_all_fixed_le`,
  `lloyd_high_noise_prob_not_all_fixed_le_of_two_mul`,
  `lloyd_high_noise_tendsto_one`.
- **Hartigan finite-sample & asymptotic high-noise theorems**:
  `hartiganUniformRho_tau_one_le_of_lt_sq`,
  `hartigan_high_noise_prob_exists_incorrect_fixed_le`,
  `hartigan_high_noise_tendsto_zero`.
- **Algorithmic & random-class consequences**:
  `lloydVoronoiAssign`, `lloydIterate_eq_of_isLloydFixedPoint`,
  `lloyd_approxBalanced_stagnates_prob_ge`, `lloyd_centroidInit_stagnates_prob_ge`,
  `hartigan_all_fixedPoints_correct_prob_ge`,
  `hartigan_exists_incorrect_fixedPoint_prob_le_random`.
- **Canonical GMM probability spaces & joint witnesses**:
  `gmmSpace`, `gmmMeasure`, `gmmMuStar`, `gmmXi`, `isProbabilityMeasure_gmmMeasure`,
  `isTwoClusterGMM_canonical`, `nonemptyBipartitionMeasure`,
  `randomGmmSpace`, `randomGmmMeasure`, `randomGmmZStar`, `randomGmmMuStar`, `randomGmmXi`,
  `isRandomClassTwoClusterGMM_canonical`, `exists_joint_lloyd_and_hartigan_witness`,
  `exists_joint_high_probability_witness`, `exists_randomClass_gmm_witness`.

## Source correspondence (`main.tex`)

- `\label{thm:informal_no_spurious_fixed_points}` (`main.tex:195-218`):
  `lloyd_high_noise_prob_not_all_fixed_le`, `lloyd_high_noise_tendsto_one`,
  `hartigan_high_noise_prob_exists_incorrect_fixed_le`, `hartigan_high_noise_tendsto_zero`.
- Stagnation under partition and centroid initialization (`main.tex:221-222, 588, 955-958`):
  `lloydVoronoiAssign`, `lloydIterate_eq_of_isLloydFixedPoint`,
  `lloyd_approxBalanced_stagnates_prob_ge`, `lloyd_centroidInit_stagnates_prob_ge`.
- Absence of incorrect Hartigan fixed points (`main.tex:225`):
  `hartigan_all_fixedPoints_correct_prob_ge`.
- Random-class extension of `\label{cor:all_partitions:not_fixed:bound:main}`:
  `hartigan_exists_incorrect_fixedPoint_prob_le_random`.

## Formalization notes

- The informal overview (`\label{thm:informal_no_spurious_fixed_points}`, `main.tex:205-216`)
  omits the `n⁻¹` and `R^\star` factors present in the full fixed-point bound
  (`\label{cor:all_partitions:not_fixed:bound:main}`, `main.tex:655-670`), writing
  `(1 - 1 / (4 * σ^4))^(d/4)` and `d ≳ n * σ^4` where the rigorous statement gives
  `(1 - (4 * (R^\star)^2 / (n * (3 + σ^2)))^2)^(d/4)` and requires
  `d / (n^3 * (3 + σ^2)^2) → ∞` (for `R^\star ≥ r₀ > 0`). Both `hartigan_high_noise_tendsto_zero`
  and `hartigan_high_noise_prob_exists_incorrect_fixed_le` state the exact rigorous bounds.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Papers.arxiv_2602_09936

/-! ### Private Helpers -/

private lemma one_sub_measureReal_le_compl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Set Ω) :
    1 - P.real A ≤ P.real Aᶜ := by
  have huniv : P.real (A ∪ Aᶜ) = 1 := by
    rw [Set.union_compl_self, Measure.real, measure_univ, ENNReal.toReal_one]
  have hle : P.real (A ∪ Aᶜ) ≤ P.real A + P.real Aᶜ := measureReal_union_le A Aᶜ
  linarith

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Set Ω) :
    1 - P.real Aᶜ ≤ P.real A := by
  linarith [one_sub_measureReal_le_compl (P := P) A]

private lemma one_sub_rpow_le_exp {u t : ℝ} (hu : u ≤ 1) (ht : 0 ≤ t) :
    (1 - u) ^ t ≤ Real.exp (-u * t) := by
  have hexp : 1 - u ≤ Real.exp (-u) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u)
  calc (1 - u) ^ t
      ≤ (Real.exp (-u)) ^ t := Real.rpow_le_rpow (sub_nonneg.mpr hu) hexp ht
    _ = Real.exp (-u * t) := by rw [← Real.exp_mul]

private lemma sumElim_prod_iIndepFun {Ω Ω' ι κ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {Y : ι → Ω → E} {Z : κ → Ω' → E}
    (hY : iIndepFun Y P) (hZ : iIndepFun Z Q) :
    iIndepFun (Sum.elim (fun i (z : Ω × Ω') ↦ Y i z.1) (fun j (z : Ω × Ω') ↦ Z j z.2))
      (P.prod Q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ := S.preimage Sum.inr Sum.inr_injective.injOn
  let W : ι ⊕ κ → Ω × Ω' → E := Sum.elim (fun i z ↦ Y i z.1) (fun j z ↦ Z j z.2)
  have hinter : (⋂ k ∈ S, W k ⁻¹' sets k) =
      (⋂ i ∈ S₁, Y i ⁻¹' sets (Sum.inl i)) ×ˢ (⋂ j ∈ S₂, Z j ⁻¹' sets (Sum.inr j)) := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_iInter, Set.mem_prod, S₁, S₂, Finset.mem_preimage, Set.mem_preimage, W]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩,
      fun ⟨h1, h2⟩ k hk ↦ match k with
        | Sum.inl i => h1 i hk
        | Sum.inr j => h2 j hk⟩
  have hY_mul := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY S₁
    (sets := fun i ↦ sets (Sum.inl i)) (fun i hi ↦ hsets (Sum.inl i) (Finset.mem_preimage.mp hi))
  have hZ_mul := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ S₂
    (sets := fun j ↦ sets (Sum.inr j)) (fun j hj ↦ hsets (Sum.inr j) (Finset.mem_preimage.mp hj))
  have hmarg₁ : ∀ i : ι, (P.prod Q) (W (Sum.inl i) ⁻¹' sets (Sum.inl i)) =
      P (Y i ⁻¹' sets (Sum.inl i)) := fun i ↦ by
    rw [show W (Sum.inl i) ⁻¹' sets (Sum.inl i) = (Y i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ by
        ext ⟨ω, ω'⟩; simp [W], Measure.prod_prod, measure_univ, mul_one]
  have hmarg₂ : ∀ j : κ, (P.prod Q) (W (Sum.inr j) ⁻¹' sets (Sum.inr j)) =
      Q (Z j ⁻¹' sets (Sum.inr j)) := fun j ↦ by
    rw [show W (Sum.inr j) ⁻¹' sets (Sum.inr j) = Set.univ ×ˢ (Z j ⁻¹' sets (Sum.inr j)) by
        ext ⟨ω, ω'⟩; simp [W], Measure.prod_prod, measure_univ, one_mul]
  have hS_union : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      S₂.map ⟨Sum.inr, Sum.inr_injective⟩ :=
    Finset.ext fun x ↦ by rcases x with i | j <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨j, _, h⟩
    cases h
  calc (P.prod Q) (⋂ k ∈ S, W k ⁻¹' sets k)
      = P (⋂ i ∈ S₁, Y i ⁻¹' sets (Sum.inl i)) *
          Q (⋂ j ∈ S₂, Z j ⁻¹' sets (Sum.inr j)) := by rw [hinter, Measure.prod_prod]
    _ = (∏ i ∈ S₁, P (Y i ⁻¹' sets (Sum.inl i))) *
          (∏ j ∈ S₂, Q (Z j ⁻¹' sets (Sum.inr j))) := by rw [hY_mul, hZ_mul]
    _ = (∏ i ∈ S₁, (P.prod Q) (W (Sum.inl i) ⁻¹' sets (Sum.inl i))) *
          (∏ j ∈ S₂, (P.prod Q) (W (Sum.inr j) ⁻¹' sets (Sum.inr j))) := by
        congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ (hmarg₁ i).symm
        · exact Finset.prod_congr rfl fun j _ ↦ (hmarg₂ j).symm
    _ = (∏ x ∈ S₁.map ⟨Sum.inl, Sum.inl_injective⟩, (P.prod Q) (W x ⁻¹' sets x)) *
          (∏ x ∈ S₂.map ⟨Sum.inr, Sum.inr_injective⟩, (P.prod Q) (W x ⁻¹' sets x)) := by
        rw [Finset.prod_map, Finset.prod_map]; rfl
    _ = ∏ k ∈ S, (P.prod Q) (W k ⁻¹' sets k) := by
        rw [← Finset.prod_union hdisj, ← hS_union]

private lemma iIndepFun_snd_prod {Ω Ω' ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : ∀ i, Ω' → β i}
    (hf : iIndepFun f Q) :
    iIndepFun (fun i (z : Ω × Ω') ↦ f i z.2) (P.prod Q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hQ := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf S hsets
  have hinter : (⋂ i ∈ S, (fun z : Ω × Ω' ↦ f i z.2) ⁻¹' sets i) =
      Set.univ ×ˢ (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ⟨a, b⟩; simp
  have hmarg : ∀ i, (P.prod Q) ((fun z : Ω × Ω' ↦ f i z.2) ⁻¹' sets i) = Q (f i ⁻¹' sets i) :=
    fun i ↦ by
      rw [show ((fun z : Ω × Ω' ↦ f i z.2) ⁻¹' sets i) = Set.univ ×ˢ (f i ⁻¹' sets i) by
          ext ⟨a, b⟩; simp, Measure.prod_prod, measure_univ, one_mul]
  rw [hinter, Measure.prod_prod, measure_univ, one_mul, hQ]
  exact Finset.prod_congr rfl fun i _ ↦ (hmarg i).symm

/-! ### Lloyd High-Noise Finite-Sample and Asymptotic Theorems -/

/-- For $n \ge 2$, the uniform $q = 2$ noise threshold at $\beta = 1$ satisfies
$\sigma_{\mathrm{typ}}(n, 2, 1)^2 < n$. -/
lemma lloydTypicalSigma_two_sq_lt_nat {n : ℕ} (hn : 2 ≤ n) :
    (lloydTypicalSigma n 2 1) ^ 2 < (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_ge : (1 : ℝ) ≤ Real.sqrt n := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  rw [lloydTypicalSigma_sq hn1 zero_le_two 1, one_pow, one_mul, div_lt_iff₀ (by positivity)]
  have hr2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  nlinarith

private lemma lloydTypicalRho_two_sub_one_eq {n : ℕ} (hn : 6 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    let M : ℝ := ((n : ℝ) + 2 * Real.sqrt n) / 2
    1 - lloydTypicalRho n 2 σ =
      ((M * σ ^ 2 - (M - 1) ^ 2) / (M ^ 2 * σ ^ 2 + (M - 1) ^ 2)) ^ 2 := by
  intro M
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_gt2 : 2 < Real.sqrt n := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ < Real.sqrt n := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hM_gt : 3 < M := by dsimp [M]; linarith
  have hs_gt2 : 2 < Real.sqrt n * 2 + (n : ℝ) := by linarith
  let t1 : ℝ := lloydTypicalSigma n 2 1
  have ht1_pos : 0 < t1 := lloydTypicalSigma_pos (by omega) one_lt_two zero_lt_one
  let β : ℝ := σ / t1
  have hσ_eq : σ = lloydTypicalSigma n 2 β := by
    rw [show lloydTypicalSigma n 2 β = β * t1 by simp only [t1, lloydTypicalSigma_def]; ring]
    exact (div_mul_cancel₀ σ ht1_pos.ne').symm
  have hden_pos : 0 < β ^ 2 * M + 1 := by positivity
  have h_one := hσ_eq ▸ one_sub_lloydTypicalRho_sigma (by linarith) hs_gt2.ne' hden_pos.ne'
  have ht1_sq : t1 ^ 2 = (M - 1) ^ 2 / M := by
    dsimp [t1, M]
    rw [lloydTypicalSigma_sq (by omega) zero_le_two 1, one_pow, one_mul,
      show Real.sqrt n * 2 + (n : ℝ) = 2 * (((n : ℝ) + 2 * Real.sqrt n) / 2) by ring]
    have hM0 : ((n : ℝ) + 2 * Real.sqrt n) / 2 ≠ 0 := by linarith
    field_simp
  have hβ2 : β ^ 2 = M * σ ^ 2 / (M - 1) ^ 2 := by
    dsimp [β]; rw [div_pow, ht1_sq]
    have hM1 : M - 1 ≠ 0 := by linarith
    have hM0 : M ≠ 0 := by linarith
    field_simp
  rw [h_one, show ((n : ℝ) + 2 * Real.sqrt n) / 2 = M from rfl, hβ2]
  congr 1
  have hM1 : M - 1 ≠ 0 := by linarith
  field_simp

private lemma lloydRatio_mono {M x₁ x₂ : ℝ} (hM : 1 < M) (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    (M * x₁ - (M - 1) ^ 2) / (M ^ 2 * x₁ + (M - 1) ^ 2) ≤
      (M * x₂ - (M - 1) ^ 2) / (M ^ 2 * x₂ + (M - 1) ^ 2) := by
  have hM1 : 0 < M - 1 := sub_pos.mpr hM
  have hM0 : 0 < M := lt_trans zero_lt_one hM
  have hx₂ : 0 ≤ x₂ := hx₁.trans hx
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : 0 ≤ M * (M + 1) * (M - 1) ^ 2 * (x₂ - x₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hx)
  nlinarith

/-- For $n \ge 6$ and $\sigma^2 > n$, the uniform $q = 2$ Lloyd decay base satisfies
$\rho_2(n, \sigma) \le 1 - 1 / (25 n^2)$. -/
lemma lloydTypicalRho_two_le_one_sub_inv_sq {n : ℕ} (hn : 6 ≤ n) {σ : ℝ}
    (hσ : (n : ℝ) < σ ^ 2) :
    lloydTypicalRho n 2 σ ≤ 1 - 1 / (25 * (n : ℝ) ^ 2) := by
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hr_gt2 : 2 < Real.sqrt n := by
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ < Real.sqrt n := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  let M : ℝ := ((n : ℝ) + 2 * Real.sqrt n) / 2
  have hM_gt3 : 3 < M := by dsimp [M]; linarith
  have hM_lt_n : M < (n : ℝ) := by dsimp [M]; nlinarith
  have hnum_at_n : (n : ℝ) ^ 2 / 4 < M * (n : ℝ) - (M - 1) ^ 2 := by
    have : M * (n : ℝ) - (M - 1) ^ 2 = (n : ℝ) ^ 2 / 4 + 2 * Real.sqrt n - 1 := by
      dsimp [M]; nlinarith
    linarith
  have hden_at_n : M ^ 2 * (n : ℝ) + (M - 1) ^ 2 < (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by
    have hM2 : M ^ 2 < (n : ℝ) ^ 2 := sq_lt_sq₀ (by linarith) (by linarith) |>.mpr hM_lt_n
    have hM1_2 : (M - 1) ^ 2 < (n : ℝ) ^ 2 :=
      sq_lt_sq₀ (by linarith) (by linarith) |>.mpr (by linarith)
    nlinarith
  have hfrac_gt : 1 / (5 * (n : ℝ)) <
      (M * (n : ℝ) - (M - 1) ^ 2) / (M ^ 2 * (n : ℝ) + (M - 1) ^ 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    have h54 : (n : ℝ) ^ 3 + (n : ℝ) ^ 2 < 5 * (n : ℝ) * ((n : ℝ) ^ 2 / 4) := by nlinarith
    nlinarith
  have hgt : 1 / (5 * (n : ℝ)) <
      (M * σ ^ 2 - (M - 1) ^ 2) / (M ^ 2 * σ ^ 2 + (M - 1) ^ 2) :=
    hfrac_gt.trans_le (lloydRatio_mono (by linarith) (by linarith : (0 : ℝ) ≤ n) hσ.le)
  have hsq : (1 / (5 * (n : ℝ))) ^ 2 <
      ((M * σ ^ 2 - (M - 1) ^ 2) / (M ^ 2 * σ ^ 2 + (M - 1) ^ 2)) ^ 2 :=
    sq_lt_sq₀ (by positivity) (le_trans (by positivity) hgt.le) |>.mpr hgt
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ; linarith
  have h_one := lloydTypicalRho_two_sub_one_eq hn (abs_pos.mpr hσ_ne)
  have hrho_eq : lloydTypicalRho n 2 |σ| = lloydTypicalRho n 2 σ := by
    simp only [lloydTypicalRho_def, sq_abs]
  rw [hrho_eq, show (|σ| : ℝ) ^ 2 = σ ^ 2 from sq_abs σ] at h_one
  have h1m : 1 / (25 * (n : ℝ) ^ 2) < 1 - lloydTypicalRho n 2 σ := by
    rw [h_one]
    calc 1 / (25 * (n : ℝ) ^ 2) = (1 / (5 * (n : ℝ))) ^ 2 := by ring
      _ < _ := hsq
  linarith

/-- For $n \ge 36$ and $\sigma^2 \ge 2 n$, the uniform $q = 2$ Lloyd decay base satisfies
$\rho_2(n, \sigma) \le 1 - 1 / n^2$. -/
lemma lloydTypicalRho_two_le_one_sub_inv_sq_of_two_mul {n : ℕ} (hn : 36 ≤ n) {σ : ℝ}
    (hσ : 2 * (n : ℝ) ≤ σ ^ 2) :
    lloydTypicalRho n 2 σ ≤ 1 - 1 / (n : ℝ) ^ 2 := by
  have hn36 : (36 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hr_ge6 : 6 ≤ Real.sqrt n := by
    calc (6 : ℝ) = Real.sqrt 36 := by
          rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn36
  let M : ℝ := ((n : ℝ) + 2 * Real.sqrt n) / 2
  have hM_gt3 : 3 < M := by dsimp [M]; linarith
  have hid : (n : ℝ) * (M * (2 * (n : ℝ)) - (M - 1) ^ 2) -
      (M ^ 2 * (2 * (n : ℝ)) + (M - 1) ^ 2) =
      (n : ℝ) ^ 2 * ((Real.sqrt n - 2) ^ 2 - 13) / 4 +
        (n : ℝ) * (Real.sqrt n - 1) + (2 * Real.sqrt n - 1) := by
    dsimp [M]; nlinarith
  have hpos_diff : 0 < (n : ℝ) * (M * (2 * (n : ℝ)) - (M - 1) ^ 2) -
      (M ^ 2 * (2 * (n : ℝ)) + (M - 1) ^ 2) := by
    rw [hid]
    have hquad : 0 < (Real.sqrt n - 2) ^ 2 - 13 := by nlinarith
    have h1 : 0 < (n : ℝ) ^ 2 * ((Real.sqrt n - 2) ^ 2 - 13) / 4 := by positivity
    have h2 : 0 < (n : ℝ) * (Real.sqrt n - 1) := by nlinarith
    linarith
  have hfrac_gt : 1 / (n : ℝ) <
      (M * (2 * (n : ℝ)) - (M - 1) ^ 2) / (M ^ 2 * (2 * (n : ℝ)) + (M - 1) ^ 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
  have hgt : 1 / (n : ℝ) <
      (M * σ ^ 2 - (M - 1) ^ 2) / (M ^ 2 * σ ^ 2 + (M - 1) ^ 2) :=
    hfrac_gt.trans_le (lloydRatio_mono (by linarith) (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ)) hσ)
  have hsq : (1 / (n : ℝ)) ^ 2 <
      ((M * σ ^ 2 - (M - 1) ^ 2) / (M ^ 2 * σ ^ 2 + (M - 1) ^ 2)) ^ 2 :=
    sq_lt_sq₀ (by positivity) (le_trans (by positivity) hgt.le) |>.mpr hgt
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ; linarith
  have h_one := lloydTypicalRho_two_sub_one_eq (by omega : 6 ≤ n) (abs_pos.mpr hσ_ne)
  have hrho_eq : lloydTypicalRho n 2 |σ| = lloydTypicalRho n 2 σ := by
    simp only [lloydTypicalRho_def, sq_abs]
  rw [hrho_eq, show (|σ| : ℝ) ^ 2 = σ ^ 2 from sq_abs σ] at h_one
  have h1m : 1 / (n : ℝ) ^ 2 < 1 - lloydTypicalRho n 2 σ := by
    rw [h_one]
    calc 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) ^ 2 := by ring
      _ < _ := hsq
  linarith

private lemma lloyd_high_noise_prob_not_all_fixed_le_aux {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {σ r : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hn : 2 ≤ n)
    (hsq_lt : (lloydTypicalSigma n 2 1) ^ 2 < σ ^ 2) (hrho_le : lloydTypicalRho n 2 σ ≤ r) :
    1 - P.real {ω | ∀ z : Fin n → Fin 2, IsApproxBalanced n 2 z →
        IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (2 ^ n : ℝ) * (n : ℝ) * r ^ ((d : ℝ) / 4) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have ht1_pos : 0 < lloydTypicalSigma n 2 1 :=
    lloydTypicalSigma_pos (by omega) one_lt_two zero_lt_one
  have hσ_pos : 0 < σ := lt_of_le_of_ne h.sigma_nonneg (fun h0 ↦ by
    have : (lloydTypicalSigma n 2 1) ^ 2 < 0 := by simpa [← h0] using hsq_lt
    linarith [sq_nonneg (lloydTypicalSigma n 2 1)])
  let β : ℝ := σ / lloydTypicalSigma n 2 1
  have hβ_gt : 1 < β := by
    rw [show β = σ / lloydTypicalSigma n 2 1 from rfl, one_lt_div ht1_pos]
    exact (sq_lt_sq₀ ht1_pos.le hσ_pos.le).mp hsq_lt
  have hσ_eq : σ = lloydTypicalSigma n 2 β := by
    rw [show lloydTypicalSigma n 2 β = β * lloydTypicalSigma n 2 1 by
      simp only [lloydTypicalSigma_def]; ring]
    exact (div_mul_cancel₀ σ ht1_pos.ne').symm
  let A : Set Ω := {ω | ∀ z : Fin n → Fin 2, IsApproxBalanced n 2 z →
    IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)}
  have hcompl : Aᶜ = {ω | ∃ z : Fin n → Fin 2, IsApproxBalanced n 2 z ∧
      ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} := by
    ext ω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop]
  have h2 := lloyd_exists_not_fixed_approxBalanced_prob_le h one_lt_two hβ_gt hσ_eq
  rw [← hcompl] at h2
  have hrpow := Real.rpow_le_rpow (lloydTypicalRho_nonneg (by omega) one_le_two σ)
    hrho_le (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)
  exact (one_sub_measureReal_le_compl (P := P) A).trans
    (h2.trans (mul_le_mul_of_nonneg_left hrpow (by positivity)))

/-- Rigorous finite-sample high-noise fixed-point bound
(`\label{thm:informal_no_spurious_fixed_points}`) for Lloyd's algorithm: for $n \ge 6$, $\tau = 1$,
and $\sigma^2 > n$, the probability that there exists a $2$-approximately balanced bipartition
failing to be a Lloyd fixed point satisfies
$1 - \mathbb{P}(\mathcal{F}_{\mathrm{Lloyd}}) \le 2^n n (1 - 1 / (25 n^2))^{d/4}$. -/
theorem lloyd_high_noise_prob_not_all_fixed_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hn : 6 ≤ n) (hσ : (n : ℝ) < σ ^ 2) :
    1 - P.real {ω | ∀ z : Fin n → Fin 2, IsApproxBalanced n 2 z →
        IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (2 ^ n : ℝ) * (n : ℝ) * (1 - 1 / (25 * (n : ℝ) ^ 2)) ^ ((d : ℝ) / 4) :=
  lloyd_high_noise_prob_not_all_fixed_le_aux h (by omega)
    ((lloydTypicalSigma_two_sq_lt_nat (by omega)).trans hσ)
    (lloydTypicalRho_two_le_one_sub_inv_sq hn hσ)

/-- Sharp `1 - 1 / n^2` high-noise fixed-point bound for Lloyd's algorithm when $n \ge 36$,
$\tau = 1$, and $\sigma^2 \ge 2 n$. -/
theorem lloyd_high_noise_prob_not_all_fixed_le_of_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hn : 36 ≤ n) (hσ : 2 * (n : ℝ) ≤ σ ^ 2) :
    1 - P.real {ω | ∀ z : Fin n → Fin 2, IsApproxBalanced n 2 z →
        IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (2 ^ n : ℝ) * (n : ℝ) * (1 - 1 / (n : ℝ) ^ 2) ^ ((d : ℝ) / 4) :=
  lloyd_high_noise_prob_not_all_fixed_le_aux h (by omega)
    (by have h1 := lloydTypicalSigma_two_sq_lt_nat (n := n) (by omega); linarith)
    (lloydTypicalRho_two_le_one_sub_inv_sq_of_two_mul hn hσ)

/-- Asymptotic high-noise fixed-point convergence (`\label{thm:informal_no_spurious_fixed_points}`)
for Lloyd's algorithm: along any sequence with $n_k \ge 6$, $\tau = 1$, $\sigma_k^2 > n_k$, and
$d_k / n_k^3 \to \infty$, the
probability that every $2$-approximately balanced partition is a Lloyd fixed point converges to
$1$. -/
theorem lloyd_high_noise_tendsto_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {σ : ℕ → ℝ}
    {μStar : ∀ k, Fin 2 → Ω k → EuclideanSpace ℝ (Fin (d k))}
    {ξ : ∀ k, Fin (n k) → Ω k → EuclideanSpace ℝ (Fin (d k))}
    {zStar : ∀ k, Fin (n k) → Fin 2}
    (h : ∀ k, IsTwoClusterGMM (P k) (μStar k) (ξ k) (zStar k) 1 (σ k))
    (hn : ∀ k, 6 ≤ n k) (hσ : ∀ k, (n k : ℝ) < (σ k) ^ 2)
    (hd : Tendsto (fun k ↦ (d k : ℝ) / (n k : ℝ) ^ 3) atTop atTop) :
    Tendsto (fun k ↦ (P k).real {ω | ∀ z : Fin (n k) → Fin 2, IsApproxBalanced (n k) 2 z →
        IsLloydFixedPoint z (fun i ↦ gmmSample (μStar k) (ξ k) (zStar k) i ω)})
      atTop (𝓝 1) := by
  let p : ℕ → ℝ := fun k ↦ (P k).real {ω | ∀ z : Fin (n k) → Fin 2, IsApproxBalanced (n k) 2 z →
    IsLloydFixedPoint z (fun i ↦ gmmSample (μStar k) (ξ k) (zStar k) i ω)}
  let b : ℕ → ℝ := fun k ↦ Real.exp (Real.log 2 + 1 - (d k : ℝ) / (100 * (n k : ℝ) ^ 3))
  have hdiv : Tendsto (fun k ↦ (d k : ℝ) / (100 * (n k : ℝ) ^ 3)) atTop atTop := by
    have heq : (fun k ↦ (d k : ℝ) / (100 * (n k : ℝ) ^ 3)) =
        fun k ↦ ((d k : ℝ) / (n k : ℝ) ^ 3) / 100 := by ext k; ring
    rw [heq]
    exact hd.atTop_div_const (by norm_num : (0 : ℝ) < 100)
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ Real.log 2 + 1 - (d k : ℝ) / (100 * (n k : ℝ) ^ 3))
        atTop atBot := by
      rw [tendsto_atBot]
      intro B
      filter_upwards [hdiv.eventually (eventually_ge_atTop (Real.log 2 + 1 - B))] with k hk
      linarith
    exact Real.tendsto_exp_atBot.comp hsub
  have hlower : ∀ᶠ k in atTop, 1 - b k ≤ p k := by
    filter_upwards [hdiv.eventually (eventually_ge_atTop (Real.log 2 + 1))] with k hk
    have hnk : (6 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn k
    have h_prob := lloyd_high_noise_prob_not_all_fixed_le (h k) (hn k) (hσ k)
    have hu_le : 1 / (25 * (n k : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hrpow := one_sub_rpow_le_exp hu_le (by positivity : (0 : ℝ) ≤ (d k : ℝ) / 4)
    have h2n : (2 ^ n k : ℝ) = Real.exp ((n k : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
    have hn_exp : (n k : ℝ) ≤ Real.exp (n k : ℝ) := by linarith [Real.add_one_le_exp (n k : ℝ)]
    have hexp_mul :
        (2 ^ n k : ℝ) * (n k : ℝ) * (1 - 1 / (25 * (n k : ℝ) ^ 2)) ^ ((d k : ℝ) / 4) ≤
          Real.exp ((n k : ℝ) * (Real.log 2 + 1 - (d k : ℝ) / (100 * (n k : ℝ) ^ 3))) := by
      calc (2 ^ n k : ℝ) * (n k : ℝ) * (1 - 1 / (25 * (n k : ℝ) ^ 2)) ^ ((d k : ℝ) / 4)
          ≤ Real.exp ((n k : ℝ) * Real.log 2) * Real.exp (n k : ℝ) *
              Real.exp (-(1 / (25 * (n k : ℝ) ^ 2)) * ((d k : ℝ) / 4)) := by
            rw [← h2n]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hn_exp (by positivity))
              hrpow (by positivity) (by positivity)
        _ = Real.exp ((n k : ℝ) * (Real.log 2 + 1 - (d k : ℝ) / (100 * (n k : ℝ) ^ 3))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    have hexp_b : Real.exp ((n k : ℝ) * (Real.log 2 + 1 - (d k : ℝ) / (100 * (n k : ℝ) ^ 3))) ≤
        b k := by dsimp [b]; rw [Real.exp_le_exp]; nlinarith
    linarith [h_prob.trans (hexp_mul.trans hexp_b)]
  have hupper : ∀ᶠ k in atTop, p k ≤ 1 := Eventually.of_forall fun k ↦ by
    have _ : IsProbabilityMeasure (P k) := (h k).isProbabilityMeasure
    exact measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hb_tend) tendsto_const_nhds hlower hupper

/-! ### Hartigan High-Noise Finite-Sample and Asymptotic Theorems -/

/-- Simplified high-noise upper bound on `hartiganUniformRho` for $\tau = 1$, $n \ge 4$, and
$\sigma^2 > n$: $0 \le \rho_h \le 1 - (2 (R^\star)^2 / (n \sigma^2))^2$. -/
lemma hartiganUniformRho_tau_one_le_of_lt_sq {n : ℕ} (hn : 4 ≤ n) {σ Rstar : ℝ}
    (hσ : (n : ℝ) < σ ^ 2) (hR0 : 0 ≤ Rstar) (hRhalf : Rstar ≤ 1 / 2) :
    0 ≤ hartiganUniformRho 1 σ Rstar n ∧
      hartiganUniformRho 1 σ Rstar n ≤ 1 - (2 * Rstar ^ 2 / ((n : ℝ) * σ ^ 2)) ^ 2 := by
  refine ⟨hartiganUniformRho_nonneg hn hR0 hRhalf, ?_⟩
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hσ2_pos : 0 < σ ^ 2 := by linarith
  have hle : 2 * Rstar ^ 2 / ((n : ℝ) * σ ^ 2) ≤
      4 * 1 ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * 1 ^ 2 + σ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : 4 * (1 : ℝ) ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ * ((n : ℝ) * σ ^ 2) =
        4 * Rstar ^ 2 * σ ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      calc 4 * (1 : ℝ) ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ * ((n : ℝ) * σ ^ 2)
          = 4 * Rstar ^ 2 * σ ^ 2 * ((n : ℝ)⁻¹ * (n : ℝ)) := by ring
        _ = 4 * Rstar ^ 2 * σ ^ 2 := by rw [inv_mul_cancel₀ hn0, mul_one]
    rw [hid]; nlinarith [sq_nonneg Rstar]
  have hsq := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hle
  rw [hartiganUniformRho_def]; linarith

/-- Rigorous finite-sample high-noise fixed-point bound
(`\label{thm:informal_no_spurious_fixed_points}`) for Hartigan's algorithm: for $\tau = 1$,
$n \ge 4$, and $\sigma^2 > n$, the probability that there exists a nonempty incorrect bipartition
that is a Hartigan fixed point is at most $2^n (1 - (2 (R^\star)^2 / (n \sigma^2))^2)^{d/4}$. -/
theorem hartigan_high_noise_prob_exists_incorrect_fixed_le {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hn : 4 ≤ n) (hσ : (n : ℝ) < σ ^ 2) :
    P.real {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z zStar ∧
        IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (2 ^ n : ℝ) * (1 - (2 * (minClassProportion zStar) ^ 2 / ((n : ℝ) * σ ^ 2)) ^ 2) ^
        ((d : ℝ) / 4) := by
  obtain ⟨hrho0, hrho_le⟩ := hartiganUniformRho_tau_one_le_of_lt_sq hn hσ
    (minClassProportion_pos h.nonempty_zStar).le (minClassProportion_le_half (by omega) zStar)
  have hrpow := Real.rpow_le_rpow hrho0 hrho_le (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)
  exact (hartigan_exists_incorrect_fixedPoint_prob_le h hn).trans
    (mul_le_mul_of_nonneg_left hrpow (by positivity))

/-- Asymptotic high-noise fixed-point convergence (`\label{thm:informal_no_spurious_fixed_points}`)
for Hartigan's algorithm: along any sequence with $n_k \ge 4$, balance
$R^\star(z^\star_k) \ge r_0 > 0$, and $d_k / (n_k^3 (3 + \sigma_k^2)^2) \to \infty$, the
probability that there exists a nonempty incorrect Hartigan fixed point converges to $0$.

Note: the informal overview (`\label{thm:informal_no_spurious_fixed_points}`) omitted the
$n^{-1}$ and $R^\star$ factors present in the rigorous fixed-point bound
`hartigan_exists_incorrect_fixedPoint_prob_le` (`\label{cor:all_partitions:not_fixed:bound:main}`),
so the rigorous asymptotic condition requires $d_k / (n_k^3 (3 + \sigma_k^2)^2) \to \infty$ rather
than $d \gtrsim n \sigma^4$. -/
theorem hartigan_high_noise_tendsto_zero {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {n d : ℕ → ℕ} {σ : ℕ → ℝ}
    {μStar : ∀ k, Fin 2 → Ω k → EuclideanSpace ℝ (Fin (d k))}
    {ξ : ∀ k, Fin (n k) → Ω k → EuclideanSpace ℝ (Fin (d k))}
    {zStar : ∀ k, Fin (n k) → Fin 2}
    (h : ∀ k, IsTwoClusterGMM (P k) (μStar k) (ξ k) (zStar k) 1 (σ k))
    (hn : ∀ k, 4 ≤ n k) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hR : ∀ k, r₀ ≤ minClassProportion (zStar k))
    (hd : Tendsto (fun k ↦ (d k : ℝ) / ((n k : ℝ) ^ 3 * (3 + (σ k) ^ 2) ^ 2)) atTop atTop) :
    Tendsto (fun k ↦ (P k).real {ω | ∃ z : Fin (n k) → Fin 2,
        IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z (zStar k) ∧
          IsHartiganFixedPoint z (fun i ↦ gmmSample (μStar k) (ξ k) (zStar k) i ω)})
      atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun k ↦ (P k).real {ω | ∃ z : Fin (n k) → Fin 2,
    IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z (zStar k) ∧
      IsHartiganFixedPoint z (fun i ↦ gmmSample (μStar k) (ξ k) (zStar k) i ω)}
  let c : ℝ := 4 * r₀ ^ 4
  have hc_pos : 0 < c := by positivity
  have hmul := hd.const_mul_atTop hc_pos
  let b : ℕ → ℝ := fun k ↦
    Real.exp (Real.log 2 - c * ((d k : ℝ) / ((n k : ℝ) ^ 3 * (3 + (σ k) ^ 2) ^ 2)))
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ Real.log 2 - c * ((d k : ℝ) /
        ((n k : ℝ) ^ 3 * (3 + (σ k) ^ 2) ^ 2))) atTop atBot := by
      rw [tendsto_atBot]
      intro B
      filter_upwards [hmul.eventually (eventually_ge_atTop (Real.log 2 - B))] with k hk
      linarith
    exact Real.tendsto_exp_atBot.comp hsub
  have hr₀_half : r₀ ≤ 1 / 2 :=
    (hR 0).trans (minClassProportion_le_half (by have := hn 0; omega) (zStar 0))
  have hupper : ∀ᶠ k in atTop, p k ≤ b k := by
    filter_upwards [hmul.eventually (eventually_ge_atTop (Real.log 2))] with k hk
    have hnk : (4 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn k
    have hn_pos : (0 : ℝ) < (n k : ℝ) := by linarith
    have hRhalf : minClassProportion (zStar k) ≤ 1 / 2 :=
      minClassProportion_le_half (by have := hn k; omega) (zStar k)
    have hmain := hartigan_exists_incorrect_fixedPoint_prob_le (h k) (hn k)
    have hrho0 : 0 ≤ hartiganUniformRho 1 (σ k) (minClassProportion (zStar k)) (n k) :=
      hartiganUniformRho_nonneg (hn k) (minClassProportion_pos (h k).nonempty_zStar).le hRhalf
    let u : ℝ := (4 * r₀ ^ 2 / ((n k : ℝ) * (3 + (σ k) ^ 2))) ^ 2
    have hrho_le : hartiganUniformRho 1 (σ k) (minClassProportion (zStar k)) (n k) ≤ 1 - u := by
      have hratio : 4 * r₀ ^ 2 / ((n k : ℝ) * (3 + (σ k) ^ 2)) ≤
          4 * 1 ^ 2 * (minClassProportion (zStar k)) ^ 2 * (n k : ℝ)⁻¹ /
            (3 * 1 ^ 2 + (σ k) ^ 2) := by
        have hr_sq : r₀ ^ 2 ≤ (minClassProportion (zStar k)) ^ 2 :=
          sq_le_sq₀ hr₀.le (by linarith [hR k]) |>.mpr (hR k)
        rw [show 4 * r₀ ^ 2 / ((n k : ℝ) * (3 + (σ k) ^ 2)) =
            4 * 1 ^ 2 * r₀ ^ 2 * (n k : ℝ)⁻¹ / (3 * 1 ^ 2 + (σ k) ^ 2) by field_simp]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_sq (by positivity))
            (by positivity)) (by positivity)
      have hsq := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hratio
      rw [hartiganUniformRho_def]; linarith
    have hu_le : u ≤ 1 := by
      have hnum : 4 * r₀ ^ 2 ≤ 1 := by nlinarith
      have hden : 1 ≤ (n k : ℝ) * (3 + (σ k) ^ 2) := by nlinarith [sq_nonneg (σ k)]
      have hq : 4 * r₀ ^ 2 / ((n k : ℝ) * (3 + (σ k) ^ 2)) ≤ 1 :=
        (div_le_one (by linarith)).mpr (hnum.trans hden)
      dsimp [u]; nlinarith [show 0 ≤ 4 * r₀ ^ 2 / ((n k : ℝ) * (3 + (σ k) ^ 2)) by positivity]
    have hrpow1 := Real.rpow_le_rpow hrho0 hrho_le (by positivity : (0 : ℝ) ≤ (d k : ℝ) / 4)
    have hrpow2 := one_sub_rpow_le_exp hu_le (by positivity : (0 : ℝ) ≤ (d k : ℝ) / 4)
    have h2n : (2 ^ n k : ℝ) = Real.exp ((n k : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
    have hexp_mul : (2 ^ n k : ℝ) * (1 - u) ^ ((d k : ℝ) / 4) ≤
        Real.exp ((n k : ℝ) *
          (Real.log 2 - c * ((d k : ℝ) / ((n k : ℝ) ^ 3 * (3 + (σ k) ^ 2) ^ 2)))) := by
      calc (2 ^ n k : ℝ) * (1 - u) ^ ((d k : ℝ) / 4)
          ≤ Real.exp ((n k : ℝ) * Real.log 2) * Real.exp (-u * ((d k : ℝ) / 4)) := by
            rw [← h2n]; exact mul_le_mul_of_nonneg_left hrpow2 (by positivity)
        _ = Real.exp ((n k : ℝ) *
              (Real.log 2 - c * ((d k : ℝ) / ((n k : ℝ) ^ 3 * (3 + (σ k) ^ 2) ^ 2)))) := by
            rw [← Real.exp_add]; congr 1; dsimp [u, c]
            have h3σ : 3 + (σ k) ^ 2 ≠ 0 := by positivity
            field_simp [hn_pos.ne', h3σ]; ring
    have hexp_b : Real.exp ((n k : ℝ) *
        (Real.log 2 - c * ((d k : ℝ) / ((n k : ℝ) ^ 3 * (3 + (σ k) ^ 2) ^ 2)))) ≤ b k := by
      dsimp [b]; rw [Real.exp_le_exp]; nlinarith
    exact hmain.trans ((mul_le_mul_of_nonneg_left hrpow1 (by positivity)).trans
      (hexp_mul.trans hexp_b))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hupper

/-! ### Algorithmic Consequences and Random-Class Bound (`main.tex:221-225, 588, 955-958`) -/

/-- First Voronoi partition induced by initial cluster centers
`μ : Fin 2 → EuclideanSpace ℝ (Fin d)` on dataset `x` (keeping label `0` on ties). -/
def lloydVoronoiAssign {n d : ℕ} (μ : Fin 2 → EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → Fin 2 :=
  fun i ↦ if ‖x i - μ 1‖ ^ 2 < ‖x i - μ 0‖ ^ 2 then 1 else 0

lemma lloydVoronoiAssign_def {n d : ℕ} (μ : Fin 2 → EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    lloydVoronoiAssign μ x = fun i ↦ if ‖x i - μ 1‖ ^ 2 < ‖x i - μ 0‖ ^ 2 then 1 else 0 := by rfl

@[simp, grind =]
lemma lloydVoronoiAssign_apply {n d : ℕ} (μ : Fin 2 → EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    lloydVoronoiAssign μ x i = if ‖x i - μ 1‖ ^ 2 < ‖x i - μ 0‖ ^ 2 then 1 else 0 := by rfl

/-- A fixed point of Lloyd's update remains stationary across all iterations. -/
theorem lloydIterate_eq_of_isLloydFixedPoint {n d : ℕ} {z : Fin n → Fin 2}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hz : IsLloydFixedPoint z x) :
    ∀ t : ℕ, lloydIterate z x t = z := by
  intro t
  induction t with
  | zero => exact lloydIterate_zero z x
  | succ k ih =>
    rw [lloydIterate_succ, ih]
    exact (isLloydFixedPoint_iff_lloydStep_eq z x).mp hz

/-- If a data-dependent assignment rule `z₀` (such as an initial partition or first Voronoi step)
produces a $q$-approximately balanced partition, then on the high-probability event of
`lloyd_exists_not_fixed_approxBalanced_prob_le` (`\label{cor:maindiff:typical:all0}`) all Lloyd
iterates starting from `z₀` stagnate immediately (`main.tex:221-222, 588, 955-958`). -/
theorem lloyd_approxBalanced_stagnates_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {q β σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hq : 1 < q) (hβ : 1 < β)
    (hσ_eq : σ = lloydTypicalSigma n q β)
    (z₀ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin 2)) :
    1 - (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) ≤
      P.real {ω |
        IsApproxBalanced n q (z₀ (fun k ↦ gmmSample μStar ξ zStar k ω)) →
          ∀ t : ℕ, lloydIterate (z₀ (fun k ↦ gmmSample μStar ξ zStar k ω))
            (fun k ↦ gmmSample μStar ξ zStar k ω) t =
            z₀ (fun k ↦ gmmSample μStar ξ zStar k ω)} := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let A : Set Ω := {ω | ∀ z : Fin n → Fin 2, IsApproxBalanced n q z →
    IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)}
  have hcompl : Aᶜ = {ω | ∃ z : Fin n → Fin 2, IsApproxBalanced n q z ∧
      ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} := by
    ext ω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop]
  have hcor := lloyd_exists_not_fixed_approxBalanced_prob_le h hq hβ hσ_eq
  rw [← hcompl] at hcor
  have hA_ge :
      1 - (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) ≤ P.real A := by
    linarith [one_sub_measureReal_compl_le (P := P) A]
  have hsub : A ⊆ {ω | IsApproxBalanced n q (z₀ (fun k ↦ gmmSample μStar ξ zStar k ω)) →
      ∀ t : ℕ, lloydIterate (z₀ (fun k ↦ gmmSample μStar ξ zStar k ω))
        (fun k ↦ gmmSample μStar ξ zStar k ω) t =
        z₀ (fun k ↦ gmmSample μStar ξ zStar k ω)} :=
    fun _ hω hbal ↦ lloydIterate_eq_of_isLloydFixedPoint (hω _ hbal)
  exact hA_ge.trans (measureReal_mono hsub (measure_ne_top P _))

/-- Stagnation under centroid initialization (`main.tex:588, 955-958`): if the first Voronoi
assignment `lloydVoronoiAssign (μ x) x` induced by initial centers `μ x` is $q$-approximately
balanced, then with probability at least `1 - 2^n * n * lloydTypicalRho^(d/4)` it is already a
fixed point and Lloyd's iterates never change it. -/
theorem lloyd_centroidInit_stagnates_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {q β σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hq : 1 < q) (hβ : 1 < β)
    (hσ_eq : σ = lloydTypicalSigma n q β)
    (μ : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    1 - (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) ≤
      P.real {ω |
        IsApproxBalanced n q
            (lloydVoronoiAssign (μ (fun k ↦ gmmSample μStar ξ zStar k ω))
              (fun k ↦ gmmSample μStar ξ zStar k ω)) →
          ∀ t : ℕ, lloydIterate
              (lloydVoronoiAssign (μ (fun k ↦ gmmSample μStar ξ zStar k ω))
                (fun k ↦ gmmSample μStar ξ zStar k ω))
              (fun k ↦ gmmSample μStar ξ zStar k ω) t =
            lloydVoronoiAssign (μ (fun k ↦ gmmSample μStar ξ zStar k ω))
              (fun k ↦ gmmSample μStar ξ zStar k ω)} :=
  lloyd_approxBalanced_stagnates_prob_ge h hq hβ hσ_eq (fun x ↦ lloydVoronoiAssign (μ x) x)

/-- High-probability correctness of every Hartigan fixed point (`main.tex:225`): for $n \ge 4$,
with probability at least `1 - 2^n * hartiganUniformRho^(d/4)`, every nonempty Hartigan fixed
point coincides with the ground-truth bipartition up to permutation. -/
theorem hartigan_all_fixedPoints_correct_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) (hn : 4 ≤ n) :
    1 - (2 ^ n : ℝ) * (hartiganUniformRho τ σ (minClassProportion zStar) n) ^ ((d : ℝ) / 4) ≤
      P.real {ω | ∀ z : Fin n → Fin 2, IsNonemptyBipartition z →
        IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω) →
          IsCorrectBipartition z zStar} := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let A : Set Ω := {ω | ∀ z : Fin n → Fin 2, IsNonemptyBipartition z →
    IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω) →
      IsCorrectBipartition z zStar}
  have hcompl : Aᶜ = {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧
      ¬ IsCorrectBipartition z zStar ∧
      IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} := by
    ext ω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop]; tauto
  have hcor := hartigan_exists_incorrect_fixedPoint_prob_le h hn
  rw [← hcompl] at hcor
  linarith [one_sub_measureReal_compl_le (P := P) A]

/-- Random-assignment form of `hartigan_exists_incorrect_fixedPoint_prob_le`
(`\label{cor:all_partitions:not_fixed:bound:main}`): when ground-truth labels `zStar` are random,
independent of `(μStar, ξ)`, and almost surely satisfy
`IsNonemptyBipartition (zStar ω)` and `r₀ ≤ minClassProportion (zStar ω)`, the probability that
there exists a nonempty incorrect Hartigan fixed point is at most
`2^n * (hartiganUniformRho τ σ r₀ n)^(d/4)`. -/
theorem hartigan_exists_incorrect_fixedPoint_prob_le_random {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Ω → (Fin n → Fin 2)} {τ σ r₀ : ℝ}
    (h : IsRandomClassTwoClusterGMM P μStar ξ zStar τ σ) (hn : 4 ≤ n)
    (hzMeas : AEMeasurable zStar P) (hr₀ : 0 ≤ r₀)
    (hR : ∀ᵐ ω ∂P, r₀ ≤ minClassProportion (zStar ω)) :
    P.real {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧
        ¬ IsCorrectBipartition z (zStar ω) ∧
        IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)} ≤
      (2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4) := by
  have hdef := h
  rw [isRandomClassTwoClusterGMM_def] at hdef
  obtain ⟨_, _, hiInd, hInd, _, _, hae_ne⟩ := hdef
  have _ : IsProbabilityMeasure P := hiInd.isProbabilityMeasure
  classical
  have hr₀_half : r₀ ≤ 1 / 2 := by
    have _ : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, hω⟩ := hR.exists
    exact hω.trans (minClassProportion_le_half (by omega) (zStar ω))
  let B : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun z₀ ↦ IsNonemptyBipartition z₀ ∧ r₀ ≤ minClassProportion z₀
  let Y : Ω → (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (fun k ↦ μStar k ω, fun i ↦ ξ i ω)
  let U : (Fin n → Fin 2) →
      Set ((Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    fun z₀ ↦ {p | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z z₀ ∧
      IsHartiganFixedPoint z (fun k ↦ p.1 (z₀ k) + p.2 k)}
  let E : Set Ω := {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧
    ¬ IsCorrectBipartition z (zStar ω) ∧
    IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)}
  have hU_meas : ∀ z₀, MeasurableSet (U z₀) := fun z₀ ↦ by
    let Qz : Finset (Fin n → Fin 2) :=
      Finset.univ.filter fun z ↦ IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z z₀
    have hU_eq : U z₀ = ⋃ z ∈ Qz, ⋂ i : Fin n,
        {p : (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          1 < (cluster z (z i)).card →
            hartiganWeightedDistSq (fun k ↦ p.1 (z₀ k) + p.2 k) z i (z i) ≤
              hartiganWeightedDistSq (fun k ↦ p.1 (z₀ k) + p.2 k) z i (otherLabel (z i))} := by
      ext p
      simp only [U, Qz, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop, isHartiganFixedPoint_iff, and_assoc]
    rw [hU_eq]
    refine MeasurableSet.biUnion (Finset.countable_toSet Qz) fun z hzQ ↦
      MeasurableSet.iInter fun i ↦ ?_
    have hz_ne : IsNonemptyBipartition z := (Finset.mem_filter.mp hzQ).2.1
    by_cases hcard : 1 < (cluster z (z i)).card
    · simp only [hcard, true_implies, hartiganWeightedDistSq_self, hartiganWeightedDistSq_other]
      have hne1 : (cluster z (z i)).Nonempty := hz_ne.nonempty _
      have hne2 : (cluster z (otherLabel (z i))).Nonempty := hz_ne.nonempty _
      have hf1 : Measurable fun
          p : (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (((cluster z (z i)).card : ℝ) / ((cluster z (z i)).card - 1)) *
            ‖(p.1 (z₀ i) + p.2 i) -
              clusterCentroid z (fun k ↦ p.1 (z₀ k) + p.2 k) (z i)‖ ^ 2 := by
        simp_rw [clusterCentroid_eq_inv_smul_sum hne1]; fun_prop
      have hf2 : Measurable fun
          p : (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (((cluster z (otherLabel (z i))).card : ℝ) /
              ((cluster z (otherLabel (z i))).card + 1)) *
            ‖(p.1 (z₀ i) + p.2 i) -
              clusterCentroid z (fun k ↦ p.1 (z₀ k) + p.2 k) (otherLabel (z i))‖ ^ 2 := by
        simp_rw [clusterCentroid_eq_inv_smul_sum hne2]; fun_prop
      exact measurableSet_le hf1 hf2
    · simp [hcard]
  have hE_ae : E ≤ᵐ[P] ⋃ z₀ ∈ B, (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) := by
    filter_upwards [hae_ne, hR] with ω hz₀ hωR hωE
    rw [Set.mem_iUnion₂]
    refine ⟨zStar ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀, hωR⟩, rfl, ?_⟩
    dsimp only [E, U, Y] at hωE ⊢
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, gmmSample_apply] using hωE
  have hmono : P.real E ≤ P.real (⋃ z₀ ∈ B, (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀)) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hE_ae)
  have hunion : P.real (⋃ z₀ ∈ B, (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀)) ≤
      ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) :=
    measureReal_biUnion_finset_le B fun z₀ ↦ zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀
  have hfactor : ∀ z₀ ∈ B,
      P.real (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) = P.real (zStar ⁻¹' {z₀}) * P.real (Y ⁻¹' U z₀) := by
    intro z₀ _
    have hind := hInd.measure_inter_preimage_eq_mul {z₀} (U z₀)
      (measurableSet_singleton z₀) (hU_meas z₀)
    rw [Measure.real, Measure.real, Measure.real, hind, ENNReal.toReal_mul]
  have hbound : ∀ z₀ ∈ B,
      P.real (Y ⁻¹' U z₀) ≤ (2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4) := by
    intro z₀ hz₀
    have hz₀_mem := (Finset.mem_filter.mp hz₀).2
    have hpre : Y ⁻¹' U z₀ = {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧
        ¬ IsCorrectBipartition z z₀ ∧
        IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ z₀ k ω)} := by
      ext ω; simp [U, Y, gmmSample_apply]
    rw [hpre]
    have hfix := hartigan_exists_incorrect_fixedPoint_prob_le (h.to_fixed hz₀_mem.1) hn
    have hrho_nn := hartiganUniformRho_nonneg (τ := τ) (σ := σ) hn
      (minClassProportion_pos hz₀_mem.1).le (minClassProportion_le_half (by omega) z₀)
    have hrho_le : hartiganUniformRho τ σ (minClassProportion z₀) n ≤
        hartiganUniformRho τ σ r₀ n := by
      have hsq : r₀ ^ 2 ≤ (minClassProportion z₀) ^ 2 :=
        sq_le_sq₀ hr₀ (minClassProportion_pos hz₀_mem.1).le |>.mpr hz₀_mem.2
      have hdiv : 4 * τ ^ 2 * r₀ ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) ≤
          4 * τ ^ 2 * (minClassProportion z₀) ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
            (by positivity)) (by positivity)
      have hsq2 := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hdiv
      rw [hartiganUniformRho_def, hartiganUniformRho_def]; linarith
    have hrpow := Real.rpow_le_rpow hrho_nn hrho_le (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)
    exact hfix.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hzStar_sum : ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀}) ≤ 1 := by
    let zStar' := hzMeas.mk zStar
    have hae : ∀ z₀, P.real (zStar ⁻¹' {z₀}) = P.real (zStar' ⁻¹' {z₀}) := fun z₀ ↦
      measureReal_congr (hzMeas.ae_eq_mk.mono fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hω, zStar'])
    simp_rw [hae]
    have hdisj : (B : Set (Fin n → Fin 2)).PairwiseDisjoint
        fun z₀ ↦ zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2)) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_iff]
      rintro ω ⟨ha, hb⟩
      exact hab (ha.symm.trans hb)
    have hbi := measure_biUnion_finset (μ := P) hdisj
      fun z₀ _ ↦ (measurableSet_singleton z₀).preimage hzMeas.measurable_mk
    rw [show ∑ z₀ ∈ B, P.real (zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) =
        P.real (⋃ z₀ ∈ B, zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) by
      simp only [Measure.real]; rw [hbi, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]]
    exact measureReal_le_one
  have hrhs_nn : 0 ≤ (2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4) := by
    have := Real.rpow_nonneg (hartiganUniformRho_nonneg (τ := τ) (σ := σ) hn hr₀ hr₀_half)
      ((d : ℝ) / 4)
    positivity
  calc P.real E
      ≤ ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) := hmono.trans hunion
    _ = ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀}) * P.real (Y ⁻¹' U z₀) :=
        Finset.sum_congr rfl hfactor
    _ ≤ ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀}) *
          ((2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4)) :=
        Finset.sum_le_sum fun z₀ hz₀ ↦
          mul_le_mul_of_nonneg_left (hbound z₀ hz₀) measureReal_nonneg
    _ = (∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀})) *
          ((2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4)) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hzStar_sum hrhs_nn
    _ = (2 ^ n : ℝ) * (hartiganUniformRho τ σ r₀ n) ^ ((d : ℝ) / 4) := one_mul _

/-! ### Canonical Fixed-Class and Random-Class GMM Probability Spaces -/

/-- Canonical sample space
`(Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))` for the two-cluster
isotropic Gaussian mixture model (`model:gmm2`). -/
abbrev gmmSpace (d n : ℕ) : Type :=
  (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))

/-- Canonical product Gaussian probability measure for `(μStar, ξ)` with independent isotropic
`multivariateGaussian 0 (τ^2 • 1)` cluster means and `multivariateGaussian 0 (σ^2 • 1)` noise
vectors. -/
def gmmMeasure (d n : ℕ) (τ σ : ℝ) : Measure (gmmSpace d n) :=
  (Measure.pi fun _ : Fin 2 ↦
      multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
    (Measure.pi fun _ : Fin n ↦
      multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))

lemma gmmMeasure_def (d n : ℕ) (τ σ : ℝ) :
    gmmMeasure d n τ σ =
      (Measure.pi fun _ : Fin 2 ↦
          multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
        (Measure.pi fun _ : Fin n ↦
          multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by rfl

/-- Canonical cluster-center projection `μStar k ω = ω.1 k` on `gmmSpace d n`. -/
def gmmMuStar {d n : ℕ} (k : Fin 2) (ω : gmmSpace d n) : EuclideanSpace ℝ (Fin d) :=
  ω.1 k

lemma gmmMuStar_def {d n : ℕ} (k : Fin 2) :
    gmmMuStar (d := d) (n := n) k = fun ω ↦ ω.1 k := by rfl

@[simp, grind =]
lemma gmmMuStar_apply {d n : ℕ} (k : Fin 2) (ω : gmmSpace d n) :
    gmmMuStar k ω = ω.1 k := by rfl

/-- Canonical sample-noise projection `ξ i ω = ω.2 i` on `gmmSpace d n`. -/
def gmmXi {d n : ℕ} (i : Fin n) (ω : gmmSpace d n) : EuclideanSpace ℝ (Fin d) :=
  ω.2 i

lemma gmmXi_def {d n : ℕ} (i : Fin n) :
    gmmXi (d := d) (n := n) i = fun ω ↦ ω.2 i := by rfl

@[simp, grind =]
lemma gmmXi_apply {d n : ℕ} (i : Fin n) (ω : gmmSpace d n) :
    gmmXi i ω = ω.2 i := by rfl

/-- `gmmMeasure d n τ σ` is a probability measure for all `d, n, τ, σ`. -/
theorem isProbabilityMeasure_gmmMeasure (d n : ℕ) (τ σ : ℝ) :
    IsProbabilityMeasure (gmmMeasure d n τ σ) := by
  rw [gmmMeasure_def]; infer_instance

/-- Probability measure instance for `gmmMeasure d n τ σ`. -/
instance instIsProbabilityMeasureGmmMeasure (d n : ℕ) (τ σ : ℝ) :
    IsProbabilityMeasure (gmmMeasure d n τ σ) :=
  isProbabilityMeasure_gmmMeasure d n τ σ

/-- The canonical product Gaussian space `(gmmSpace d n, gmmMeasure d n τ σ, gmmMuStar, gmmXi)`
satisfies `IsTwoClusterGMM` for every nonempty bipartition `zStar` and `τ > 0, σ ≥ 0`. -/
theorem isTwoClusterGMM_canonical {d n : ℕ} {zStar : Fin n → Fin 2}
    (hzStar : IsNonemptyBipartition zStar) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ) :
    IsTwoClusterGMM (gmmMeasure d n τ σ) gmmMuStar gmmXi zStar τ σ := by
  let P₁ : Measure (Fin 2 → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin 2 ↦ multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  let P₂ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  have _ : IsProbabilityMeasure P₁ := inferInstance
  have _ : IsProbabilityMeasure P₂ := inferInstance
  have hind := sumElim_prod_iIndepFun
    (iIndepFun_pi
      (μ := fun _ : Fin 2 ↦ multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable)
    (iIndepFun_pi
      (μ := fun _ : Fin n ↦ multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (X := fun _ y ↦ y) fun _ ↦ measurable_id.aemeasurable)
  have hlaw₁ : ∀ k : Fin 2,
      HasLaw (gmmMuStar k) (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (gmmMeasure d n τ σ) := fun k ↦ by
    refine ⟨(measurable_pi_apply k).comp measurable_fst |>.aemeasurable, ?_⟩
    rw [gmmMeasure_def,
      show gmmMuStar (d := d) (n := n) k = (fun f ↦ f k) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply k) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact (measurePreserving_eval
      (fun _ : Fin 2 ↦ multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) k).map_eq
  have hlaw₂ : ∀ i : Fin n,
      HasLaw (gmmXi i) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (gmmMeasure d n τ σ) := fun i ↦ by
    refine ⟨(measurable_pi_apply i).comp measurable_snd |>.aemeasurable, ?_⟩
    rw [gmmMeasure_def,
      show gmmXi (d := d) (n := n) i = (fun f ↦ f i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact (measurePreserving_eval
      (fun _ : Fin n ↦ multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) i).map_eq
  rw [isTwoClusterGMM_def]
  exact ⟨hτ, hσ, hind, hlaw₁, hlaw₂, hzStar⟩

/-- Uniform probability measure on all nonempty bipartitions `{z : Fin n → Fin 2 |
IsNonemptyBipartition z}`. -/
def nonemptyBipartitionMeasure (n : ℕ) : Measure (Fin n → Fin 2) :=
  uniformOn {z : Fin n → Fin 2 | IsNonemptyBipartition z}

lemma nonemptyBipartitionMeasure_def (n : ℕ) :
    nonemptyBipartitionMeasure n = uniformOn {z : Fin n → Fin 2 | IsNonemptyBipartition z} := by
  rfl

private lemma nonemptyBipartitions_nonempty {n : ℕ} (hn : 2 ≤ n) :
    ({z : Fin n → Fin 2 | IsNonemptyBipartition z}).Nonempty := by
  let z₀ : Fin n → Fin 2 := fun i ↦ if i.val = 0 then 0 else 1
  refine ⟨z₀, ?_⟩
  rw [Set.mem_ofPred_eq, isNonemptyBipartition_iff]
  exact ⟨⟨⟨0, by omega⟩, by simp [z₀, mem_cluster_iff]⟩,
    ⟨⟨1, by omega⟩, by simp [z₀, mem_cluster_iff]⟩⟩

/-- `nonemptyBipartitionMeasure n` is a probability measure whenever `2 ≤ n`. -/
theorem isProbabilityMeasure_nonemptyBipartitionMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (nonemptyBipartitionMeasure n) := by
  rw [nonemptyBipartitionMeasure_def]
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) (nonemptyBipartitions_nonempty hn)

/-- Canonical sample space `(Fin n → Fin 2) × gmmSpace d n` for the random-class two-cluster
Gaussian mixture model (`IsRandomClassTwoClusterGMM`). -/
abbrev randomGmmSpace (d n : ℕ) : Type :=
  (Fin n → Fin 2) × gmmSpace d n

/-- Canonical product measure pairing uniform nonempty bipartitions with `gmmMeasure d n τ σ`. -/
def randomGmmMeasure (d n : ℕ) (τ σ : ℝ) : Measure (randomGmmSpace d n) :=
  (nonemptyBipartitionMeasure n).prod (gmmMeasure d n τ σ)

lemma randomGmmMeasure_def (d n : ℕ) (τ σ : ℝ) :
    randomGmmMeasure d n τ σ = (nonemptyBipartitionMeasure n).prod (gmmMeasure d n τ σ) := by rfl

/-- `randomGmmMeasure d n τ σ` is a probability measure whenever `2 ≤ n`. -/
theorem isProbabilityMeasure_randomGmmMeasure (d : ℕ) {n : ℕ} (hn : 2 ≤ n) (τ σ : ℝ) :
    IsProbabilityMeasure (randomGmmMeasure d n τ σ) := by
  have _ : IsProbabilityMeasure (nonemptyBipartitionMeasure n) :=
    isProbabilityMeasure_nonemptyBipartitionMeasure hn
  rw [randomGmmMeasure_def]; infer_instance

/-- Canonical random ground-truth assignment `zStar ω = ω.1` on `randomGmmSpace d n`. -/
def randomGmmZStar {d n : ℕ} (ω : randomGmmSpace d n) : Fin n → Fin 2 :=
  ω.1

lemma randomGmmZStar_def {d n : ℕ} :
    (randomGmmZStar : randomGmmSpace d n → Fin n → Fin 2) = Prod.fst := by rfl

@[simp, grind =]
lemma randomGmmZStar_apply {d n : ℕ} (ω : randomGmmSpace d n) :
    randomGmmZStar ω = ω.1 := by rfl

/-- Canonical cluster-center projection `μStar k ω = gmmMuStar k ω.2` on `randomGmmSpace d n`. -/
def randomGmmMuStar {d n : ℕ} (k : Fin 2) (ω : randomGmmSpace d n) :
    EuclideanSpace ℝ (Fin d) :=
  gmmMuStar k ω.2

lemma randomGmmMuStar_def {d n : ℕ} (k : Fin 2) :
    randomGmmMuStar (d := d) (n := n) k = fun ω ↦ gmmMuStar k ω.2 := by rfl

@[simp, grind =]
lemma randomGmmMuStar_apply {d n : ℕ} (k : Fin 2) (ω : randomGmmSpace d n) :
    randomGmmMuStar k ω = ω.2.1 k := by rfl

/-- Canonical sample-noise projection `ξ i ω = gmmXi i ω.2` on `randomGmmSpace d n`. -/
def randomGmmXi {d n : ℕ} (i : Fin n) (ω : randomGmmSpace d n) :
    EuclideanSpace ℝ (Fin d) :=
  gmmXi i ω.2

lemma randomGmmXi_def {d n : ℕ} (i : Fin n) :
    randomGmmXi (d := d) (n := n) i = fun ω ↦ gmmXi i ω.2 := by rfl

@[simp, grind =]
lemma randomGmmXi_apply {d n : ℕ} (i : Fin n) (ω : randomGmmSpace d n) :
    randomGmmXi i ω = ω.2.2 i := by rfl

/-- The canonical random-class GMM space `(randomGmmSpace d n, randomGmmMeasure d n τ σ)`
satisfies `IsRandomClassTwoClusterGMM` for all `2 ≤ n`, `0 < τ`, and `0 ≤ σ`. -/
theorem isRandomClassTwoClusterGMM_canonical {d n : ℕ} (hn : 2 ≤ n) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 ≤ σ) :
    IsRandomClassTwoClusterGMM (randomGmmMeasure d n τ σ)
      randomGmmMuStar randomGmmXi randomGmmZStar τ σ := by
  have _ : IsProbabilityMeasure (nonemptyBipartitionMeasure n) :=
    isProbabilityMeasure_nonemptyBipartitionMeasure hn
  have _ : IsProbabilityMeasure (randomGmmMeasure d n τ σ) :=
    isProbabilityMeasure_randomGmmMeasure d hn τ σ
  obtain ⟨z₀, hz₀⟩ := nonemptyBipartitions_nonempty hn
  have hcan := isTwoClusterGMM_canonical (d := d) hz₀ hτ hσ
  have hind : iIndepFun (Sum.elim (randomGmmMuStar (d := d) (n := n))
      (randomGmmXi (d := d) (n := n))) (randomGmmMeasure d n τ σ) := by
    have heq : Sum.elim (randomGmmMuStar (d := d) (n := n)) (randomGmmXi (d := d) (n := n)) =
        fun idx (ω : randomGmmSpace d n) ↦
          Sum.elim (gmmMuStar (d := d) (n := n)) (gmmXi (d := d) (n := n)) idx ω.2 := by
      ext idx ω; rcases idx with k | i <;> rfl
    rw [heq, randomGmmMeasure_def]
    exact iIndepFun_snd_prod hcan.iIndepFun
  have hindep_z : IndepFun (randomGmmZStar (d := d) (n := n))
      (fun ω ↦ (fun k ↦ randomGmmMuStar k ω, fun i ↦ randomGmmXi i ω))
      (randomGmmMeasure d n τ σ) := by
    rw [randomGmmMeasure_def]
    exact indepFun_prod measurable_id measurable_id
  have hlaw₁ : ∀ k : Fin 2,
      HasLaw (randomGmmMuStar k)
        (multivariateGaussian 0 (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (randomGmmMeasure d n τ σ) := fun k ↦ by
    refine ⟨(measurable_pi_apply k).comp (measurable_fst.comp measurable_snd) |>.aemeasurable, ?_⟩
    rw [randomGmmMeasure_def,
      show randomGmmMuStar (d := d) (n := n) k = gmmMuStar k ∘ Prod.snd from rfl,
      ← Measure.map_map (by rw [gmmMuStar_def]; fun_prop) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, (hcan.hasLaw_mu k).map_eq]
  have hlaw₂ : ∀ i : Fin n,
      HasLaw (randomGmmXi i)
        (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (randomGmmMeasure d n τ σ) := fun i ↦ by
    refine ⟨(measurable_pi_apply i).comp (measurable_snd.comp measurable_snd) |>.aemeasurable, ?_⟩
    rw [randomGmmMeasure_def,
      show randomGmmXi (d := d) (n := n) i = gmmXi i ∘ Prod.snd from rfl,
      ← Measure.map_map (by rw [gmmXi_def]; fun_prop) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, (hcan.hasLaw_xi i).map_eq]
  have hae : ∀ᵐ ω ∂randomGmmMeasure d n τ σ, IsNonemptyBipartition (randomGmmZStar ω) := by
    rw [ae_iff, randomGmmMeasure_def]
    have hpre : {ω : randomGmmSpace d n | ¬ IsNonemptyBipartition (randomGmmZStar ω)} =
        {z : Fin n → Fin 2 | ¬ IsNonemptyBipartition z} ×ˢ Set.univ := by
      ext ⟨z, y⟩; simp
    have hnull : (nonemptyBipartitionMeasure n) {z : Fin n → Fin 2 | ¬ IsNonemptyBipartition z} =
        0 := by
      rw [nonemptyBipartitionMeasure_def, uniformOn_eq_zero_iff (Set.toFinite _)]
      exact Set.inter_compl_self _
    rw [hpre, Measure.prod_prod, hnull, zero_mul]
  rw [isRandomClassTwoClusterGMM_def]
  exact ⟨hτ, hσ, hind, hindep_z, hlaw₁, hlaw₂, hae⟩

/-! ### Joint Non-Vacuity Witnesses -/

private lemma beta_four_six_prop :
    let β : ℝ := 4 / lloydTypicalSigma 6 2 1
    1 < β ∧ (4 : ℝ) = lloydTypicalSigma 6 2 β := by
  have ht1_pos : 0 < lloydTypicalSigma 6 2 1 :=
    lloydTypicalSigma_pos (by decide) one_lt_two zero_lt_one
  let β : ℝ := 4 / lloydTypicalSigma 6 2 1
  have hβ_gt : 1 < β := by
    have hsq : (lloydTypicalSigma 6 2 1) ^ 2 < (4 : ℝ) ^ 2 := by
      have h1 := lloydTypicalSigma_two_sq_lt_nat (n := 6) (by decide)
      norm_num at h1 ⊢; linarith
    have hlt := (sq_lt_sq₀ ht1_pos.le (by norm_num)).mp hsq
    dsimp [β]; rwa [one_lt_div ht1_pos]
  have hσ_eq : (4 : ℝ) = lloydTypicalSigma 6 2 β := by
    rw [show lloydTypicalSigma 6 2 β = β * lloydTypicalSigma 6 2 1 by
      simp only [lloydTypicalSigma_def]; ring]
    exact (div_mul_cancel₀ (4 : ℝ) ht1_pos.ne').symm
  exact ⟨hβ_gt, hσ_eq⟩

/-- Joint non-vacuity witness instantiating `IsTwoClusterGMM`, `IsApproxBalanced 6 2`,
`¬ IsCorrectBipartition`, `lloydSigmaThreshold < σ`, `lloydTypicalRho < 1`,
`hartiganUniformRho < 1`, and the four main bounds (`lloyd_approxBalanced_single_sample_prob_le`,
`lloyd_exists_not_fixed_approxBalanced_prob_le`, `hartigan_fixedPoint_prob_le_of_not_correct`,
and `hartigan_exists_incorrect_fixedPoint_prob_le`) simultaneously on the nontrivial canonical GMM
space `(gmmSpace 4 6, gmmMeasure 4 6 1 4)`. -/
theorem exists_joint_lloyd_and_hartigan_witness :
    ∃ (P : Measure (gmmSpace 4 6)) (_ : IsProbabilityMeasure P)
      (μStar : Fin 2 → gmmSpace 4 6 → EuclideanSpace ℝ (Fin 4))
      (ξ : Fin 6 → gmmSpace 4 6 → EuclideanSpace ℝ (Fin 4))
      (zStar z : Fin 6 → Fin 2) (β : ℝ),
      IsTwoClusterGMM P μStar ξ zStar 1 4 ∧
      IsNonemptyBipartition z ∧
      IsApproxBalanced 6 2 z ∧
      ¬ IsCorrectBipartition z zStar ∧
      1 < β ∧
      (4 : ℝ) = lloydTypicalSigma 6 2 β ∧
      (∀ i : Fin 6, lloydSigmaThreshold 1 (cluster z (z i)).card
        (cluster z (otherLabel (z i))).card < 4) ∧
      lloydTypicalRho 6 2 4 < 1 ∧
      hartiganUniformRho 1 4 (minClassProportion zStar) 6 < 1 ∧
      (∀ i : Fin 6,
        P.real {ω | ‖gmmSample μStar ξ zStar i ω -
            clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2 <
          ‖gmmSample μStar ξ zStar i ω -
            clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2} ≤
          (lloydTypicalRho 6 2 4) ^ ((4 : ℝ) / 4)) ∧
      P.real {ω | ∃ z' : Fin 6 → Fin 2, IsApproxBalanced 6 2 z' ∧
          ¬ IsLloydFixedPoint z' (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
        (2 ^ 6 : ℝ) * (6 : ℝ) * (lloydTypicalRho 6 2 4) ^ ((4 : ℝ) / 4) ∧
      P.real {ω | IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
        (hartiganUniformRho 1 4 (minClassProportion zStar) 6) ^ ((4 : ℝ) / 4) ∧
      P.real {ω | ∃ z' : Fin 6 → Fin 2, IsNonemptyBipartition z' ∧
          ¬ IsCorrectBipartition z' zStar ∧
          IsHartiganFixedPoint z' (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
        (2 ^ 6 : ℝ) * (hartiganUniformRho 1 4 (minClassProportion zStar) 6) ^ ((4 : ℝ) / 4) := by
  let zStar : Fin 6 → Fin 2 := fun i ↦ if i.val < 3 then 0 else 1
  let z : Fin 6 → Fin 2 := fun i ↦ if i.val = 0 ∨ i.val = 1 ∨ i.val = 4 then 0 else 1
  have hzStar_ne : IsNonemptyBipartition zStar := by
    rw [isNonemptyBipartition_iff]
    exact ⟨⟨0, by simp [zStar, mem_cluster_iff]⟩, ⟨3, by simp [zStar, mem_cluster_iff]⟩⟩
  have hz_ne : IsNonemptyBipartition z := by
    rw [isNonemptyBipartition_iff]
    exact ⟨⟨0, by simp [z, mem_cluster_iff]⟩, ⟨2, by simp [z, mem_cluster_iff]⟩⟩
  have hcl0 : cluster z 0 = {0, 1, 4} := by
    ext i; fin_cases i <;> simp [z, mem_cluster_iff]
  have hcl1 : cluster z 1 = {2, 3, 5} := by
    ext i; fin_cases i <;> simp [z, mem_cluster_iff]
  have hz_card : ∀ k : Fin 2, (cluster z k).card = 3 := fun k ↦ by
    fin_cases k <;> simp [hcl0, hcl1]
  have hz_bal : IsApproxBalanced 6 2 z := by
    rw [isApproxBalanced_iff]
    intro k
    rw [hz_card k]; norm_num
  have hnc : ¬ IsCorrectBipartition z zStar := by
    rw [isCorrectBipartition_iff_forall]
    rintro (h | h)
    · have h2 := h 2; simp [z, zStar] at h2
    · have h0 := h 0; simp [z, zStar] at h0
  have hGMM := isTwoClusterGMM_canonical (d := 4) hzStar_ne zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨hβ_gt, hσ_eq⟩ := beta_four_six_prop
  have hthr : ∀ i : Fin 6, lloydSigmaThreshold 1 (cluster z (z i)).card
      (cluster z (otherLabel (z i))).card < 4 := fun i ↦ by
    rw [hz_card (z i), hz_card (otherLabel (z i))]
    have hsq : (lloydSigmaThreshold 1 3 3) ^ 2 < (4 : ℝ) ^ 2 := by
      rw [lloydSigmaThreshold_sq 1 (by decide) (by decide)]; norm_num
    exact (sq_lt_sq₀ (lloydSigmaThreshold_nonneg zero_le_one (by decide) 3) (by norm_num)).mp hsq
  refine ⟨gmmMeasure 4 6 1 4, isProbabilityMeasure_gmmMeasure 4 6 1 4,
    gmmMuStar, gmmXi, zStar, z, _, hGMM, hz_ne, hz_bal, hnc, hβ_gt, hσ_eq, hthr,
    hσ_eq ▸ lloydTypicalRho_lt_one (by decide) one_lt_two hβ_gt,
    hartiganUniformRho_lt_one (by decide) zero_lt_one (minClassProportion_pos hzStar_ne),
    fun i ↦ lloyd_approxBalanced_single_sample_prob_le hGMM hz_bal one_lt_two hβ_gt hσ_eq i,
    lloyd_exists_not_fixed_approxBalanced_prob_le hGMM one_lt_two hβ_gt hσ_eq,
    hartigan_fixedPoint_prob_le_of_not_correct hGMM (by decide) hz_ne hnc,
    hartigan_exists_incorrect_fixedPoint_prob_le hGMM (by decide)⟩

/-- High-dimensional joint non-vacuity witness: there exists a dimension `d ≥ 4` such that on
the canonical space `(gmmSpace d 6, gmmMeasure d 6 1 4)`, simultaneously with probability
`> 1 / 2` every $2$-approximately balanced partition is a Lloyd fixed point AND with probability
`> 1 / 2` every nonempty Hartigan fixed point is correct. -/
theorem exists_joint_high_probability_witness :
    ∃ (d : ℕ) (zStar : Fin 6 → Fin 2),
      4 ≤ d ∧
      IsNonemptyBipartition zStar ∧
      IsTwoClusterGMM (gmmMeasure d 6 1 4) gmmMuStar gmmXi zStar 1 4 ∧
      (1 / 2 : ℝ) < (gmmMeasure d 6 1 4).real {ω | ∀ z : Fin 6 → Fin 2, IsApproxBalanced 6 2 z →
        IsLloydFixedPoint z (fun k ↦ gmmSample gmmMuStar gmmXi zStar k ω)} ∧
      (1 / 2 : ℝ) < (gmmMeasure d 6 1 4).real {ω | ∀ z : Fin 6 → Fin 2,
        IsNonemptyBipartition z →
        IsHartiganFixedPoint z (fun k ↦ gmmSample gmmMuStar gmmXi zStar k ω) →
          IsCorrectBipartition z zStar} := by
  let zStar : Fin 6 → Fin 2 := fun i ↦ if i.val < 3 then 0 else 1
  have hzStar_ne : IsNonemptyBipartition zStar := by
    rw [isNonemptyBipartition_iff]
    exact ⟨⟨0, by simp [zStar, mem_cluster_iff]⟩, ⟨3, by simp [zStar, mem_cluster_iff]⟩⟩
  have hGMM : ∀ k : ℕ, IsTwoClusterGMM (gmmMeasure k 6 1 4) gmmMuStar gmmXi zStar 1 4 :=
    fun _ ↦ isTwoClusterGMM_canonical hzStar_ne zero_lt_one (by norm_num)
  have ht_lloyd := lloyd_high_noise_tendsto_one (n := fun _ ↦ 6) (d := id) (σ := fun _ ↦ 4) hGMM
    (fun _ ↦ by decide) (fun _ ↦ by norm_num)
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6 ^ 3))
  have ht_hart := hartigan_high_noise_tendsto_zero (n := fun _ ↦ 6) (d := id) (σ := fun _ ↦ 4)
    hGMM (fun _ ↦ by decide) (minClassProportion_pos hzStar_ne) (fun _ ↦ le_rfl)
    (tendsto_natCast_atTop_atTop.atTop_div_const
      (by positivity : (0 : ℝ) < 6 ^ 3 * (3 + 4 ^ 2) ^ 2))
  obtain ⟨d, hd4, hdl, hdh⟩ := (eventually_ge_atTop 4 |>.and
    ((ht_lloyd.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (ht_hart.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  let A : Set (gmmSpace d 6) := {ω | ∀ z : Fin 6 → Fin 2, IsNonemptyBipartition z →
    IsHartiganFixedPoint z (fun i ↦ gmmSample gmmMuStar gmmXi zStar i ω) →
      IsCorrectBipartition z zStar}
  have hcompl : Aᶜ = {ω | ∃ z : Fin 6 → Fin 2, IsNonemptyBipartition z ∧
      ¬ IsCorrectBipartition z zStar ∧
      IsHartiganFixedPoint z (fun i ↦ gmmSample gmmMuStar gmmXi zStar i ω)} := by
    ext ω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop]; tauto
  have hhart_good : (1 / 2 : ℝ) < (gmmMeasure d 6 1 4).real A := by
    have h1 := one_sub_measureReal_compl_le (P := gmmMeasure d 6 1 4) A
    rw [hcompl] at h1; linarith
  exact ⟨d, zStar, hd4, hzStar_ne, hGMM d, hdl, hhart_good⟩

/-- Joint non-vacuity witness for the random-class model on
`(randomGmmSpace 4 6, randomGmmMeasure 4 6 1 4)`, instantiating both
`lloyd_exists_not_fixed_approxBalanced_prob_le_random` and
`hartigan_exists_incorrect_fixedPoint_prob_le_random` with `r₀ = 1 / 6`. -/
theorem exists_randomClass_gmm_witness :
    ∃ (P : Measure (randomGmmSpace 4 6)) (_ : IsProbabilityMeasure P)
      (μStar : Fin 2 → randomGmmSpace 4 6 → EuclideanSpace ℝ (Fin 4))
      (ξ : Fin 6 → randomGmmSpace 4 6 → EuclideanSpace ℝ (Fin 4))
      (zStar : randomGmmSpace 4 6 → Fin 6 → Fin 2) (β : ℝ),
      IsRandomClassTwoClusterGMM P μStar ξ zStar 1 4 ∧
      1 < β ∧
      (4 : ℝ) = lloydTypicalSigma 6 2 β ∧
      P.real {ω | ∃ z : Fin 6 → Fin 2, IsApproxBalanced 6 2 z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)} ≤
        (2 ^ 6 : ℝ) * (6 : ℝ) * (lloydTypicalRho 6 2 4) ^ ((4 : ℝ) / 4) ∧
      P.real {ω | ∃ z : Fin 6 → Fin 2, IsNonemptyBipartition z ∧
          ¬ IsCorrectBipartition z (zStar ω) ∧
          IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)} ≤
        (2 ^ 6 : ℝ) * (hartiganUniformRho 1 4 (1 / 6) 6) ^ ((4 : ℝ) / 4) := by
  have hrc := isRandomClassTwoClusterGMM_canonical (d := 4) (n := 6) (by decide) zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 4)
  have _ : IsProbabilityMeasure (randomGmmMeasure 4 6 1 4) :=
    isProbabilityMeasure_randomGmmMeasure 4 (by decide) 1 4
  have hzMeas : AEMeasurable (randomGmmZStar (d := 4) (n := 6)) (randomGmmMeasure 4 6 1 4) :=
    measurable_fst.aemeasurable
  obtain ⟨hβ_gt, hσ_eq⟩ := beta_four_six_prop
  have hae_ne : ∀ᵐ ω ∂randomGmmMeasure 4 6 1 4, IsNonemptyBipartition (randomGmmZStar ω) := by
    rw [isRandomClassTwoClusterGMM_def] at hrc; exact hrc.2.2.2.2.2.2
  have hR_ae : ∀ᵐ ω ∂randomGmmMeasure 4 6 1 4,
      (1 / 6 : ℝ) ≤ minClassProportion (randomGmmZStar ω) := by
    filter_upwards [hae_ne] with ω hω
    have hle : ∀ l : Fin 2, (1 / 6 : ℝ) ≤ classProportion (randomGmmZStar ω) l := fun l ↦ by
      rw [classProportion_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hω.card_pos l) (by norm_num)
    rw [minClassProportion_def]
    exact le_min (hle 0) (hle 1)
  exact ⟨randomGmmMeasure 4 6 1 4, inferInstance, randomGmmMuStar, randomGmmXi, randomGmmZStar,
    _, hrc, hβ_gt, hσ_eq,
    lloyd_exists_not_fixed_approxBalanced_prob_le_random hrc hzMeas one_lt_two hβ_gt hσ_eq,
    hartigan_exists_incorrect_fixedPoint_prob_le_random hrc (by decide) hzMeas (by norm_num)
      hR_ae⟩

end Papers.arxiv_2602_09936

end
