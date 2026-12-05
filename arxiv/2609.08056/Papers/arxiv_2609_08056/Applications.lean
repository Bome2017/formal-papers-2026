module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_08056.CentralWindow
public import Papers.arxiv_2609_08056.EnergyEstimate
import PaperLib.Analysis.Fourier.ChangSpectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Applications: Uniform Ternary Representation, Binary Full Support, Central Window, and Chang

Formalizes Sections 3 and 4 (`uniform-rep.tex`, `full-supp.tex`), Theorems 1 and 2, central-window
corollaries, and Section 1.2 Chang inequality on `t Λ` (`intro.tex`) for `arXiv:2609.08056v1`,
proved under standard Lean axioms.

## Main declarations

* `repCount_three_unitDilate_sub_main`, `l3_norm_le_l2_l4`,
  `norm_repCount_three_unitDilate_sub_le_l3`, `norm_repCount_three_unitDilate_sub_le_moments`,
  `uniform_repCount_three_unitDilate`, `uniform_repCount_three_unitDilate_tendsto`,
  `mixedFourthMoment`, `mixedFourthMoment_def`, `mixedFourthMoment_nonneg`,
  `mixedFourthMoment_upper`, `sum_repCount_two_unitDilate`, `sum_repCount_sq_two_unitDilate`,
  `card_repSupport_mul_sum_sq_ge`, `card_repSupport_two_unitDilate_lower`,
  `card_sdiff_repSupport_two_unitDilate_upper`, `card_repSupport_two_unitDilate_tendsto`.
* `addEnergy_centralWindow_asymp`, `uniform_repCount_three_unitDilate_centralWindow`,
  `repCount_three_unitDilate_pos_centralWindow`,
  `card_sdiff_repSupport_two_unitDilate_centralWindow`, `mul_norm_sliceFourier_sq_le_chang`,
  `norm_sliceFourier_le_chang`, `norm_sliceFourier_le_centralWindow_chang`,
  `nonvacuity_hammingSlice_five_two`.

## Source correspondence

* `intro.tex` (`\label{thm:uniform-rep}`, `\label{thm:full-supp}`,
  lines 161--178, 203--211); `uniform-rep.tex` (1--42); `full-supp.tex` (1--76).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

/-! ### 1. Section 3 (`uniform-rep.tex`) & Theorem 1 (`\label{thm:uniform-rep}`) -/

/-- Exact Fourier remainder identity for 3-fold representation counts of unit dilates
(`uniform-rep.tex`, lines 6--19). -/
theorem repCount_three_unitDilate_sub_main {n : ℕ} (hn : 1 ≤ n) (w : Fin 3 → ℕ)
    (a : Fin 3 → (ResidueRing n)ˣ) (x : ResidueRing n) :
    ((repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) -
      (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ) : ℂ) =
      (modulus n : ℂ) ^ 2 * ∑ t ∈ nonzeroResidues n,
        (∏ j : Fin 3, sliceFourier n (w j) ((a j : ResidueRing n) * t)) * addCharN (x * t) := by
  let A : Fin 3 → Finset (ResidueRing n) := fun j ↦ unitDilate (a j) (hammingSlice n (w j))
  have hrep := repCount_eq_fourier_sum hn (by omega : 1 ≤ 3) A x
  simp_rw [show ∀ t : ResidueRing n, (∏ j : Fin 3, setFourier (A j) t) =
    ∏ j : Fin 3, sliceFourier n (w j) ((a j : ResidueRing n) * t) from fun _ ↦
      Finset.prod_congr rfl fun j _ ↦ by
        simp only [A, setFourier_unitDilate hn, ← sliceFourier_apply]] at hrep
  rw [show (3 - 1 : ℕ) = 2 by rfl, sum_residueUniv_eq_add_sum_nonzeroResidues hn] at hrep
  simp_rw [mul_zero, addCharN_zero, mul_one, sliceFourier_zero hn, sliceDensity_def,
    setDensity_def] at hrep
  have hmain : (modulus n : ℂ) ^ 2 *
      (∏ j : Fin 3, (((hammingSlice n (w j)).card : ℂ) / (modulus n : ℂ))) =
      (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℂ)) / (modulus n : ℂ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp [Nat.cast_ne_zero.mpr (modulus_ne_zero hn)]
  rw [mul_add] at hrep; push_cast at hrep ⊢; rw [hrep, hmain, add_sub_cancel_left]

/-- `ℓ^3 ≤ ℓ^2^{1/3} * ℓ^4^{2/3}` interpolation inequality (`uniform-rep.tex`, line 31). -/
theorem l3_norm_le_l2_l4 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 3) ^ (1 / 3 : ℝ) ≤
      (∑ i ∈ s, f i ^ 2) ^ (1 / 6 : ℝ) * (∑ i ∈ s, f i ^ 4) ^ (1 / 6 : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f (fun i ↦ f i ^ 2)
  rw [show ∑ i ∈ s, f i * f i ^ 2 = ∑ i ∈ s, f i ^ 3 from Finset.sum_congr rfl fun _ _ ↦ by ring,
    show ∑ i ∈ s, (f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 4 from Finset.sum_congr rfl fun _ _ ↦ by ring]
    at hcs
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hcs (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦
    pow_nonneg (hf i hi) 3), show (2 : ℕ) * (1 / 6 : ℝ) = 1 / 3 by norm_num, Real.mul_rpow
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun i hi ↦
      pow_nonneg (hf i hi) 4)] at hrpow

private lemma sum_prod_fin3_le_l3 {ι : Type*} (s : Finset ι) (f : Fin 3 → ι → ℝ)
    (hf : ∀ j i, i ∈ s → 0 ≤ f j i) :
    ∑ i ∈ s, (∏ j : Fin 3, f j i) ≤ ∏ j : Fin 3, (∑ i ∈ s, f j i ^ 3) ^ (1 / 3 : ℝ) := by
  let S : Fin 3 → ℝ := fun j ↦ (∑ i ∈ s, f j i ^ 3) ^ (1 / 3 : ℝ)
  have hS_nn : ∀ j, 0 ≤ S j := fun j ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ pow_nonneg (hf j i hi) 3) _
  by_cases hzero : ∃ j₀ : Fin 3, S j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hfi0 : ∀ i ∈ s, f j₀ i = 0 := fun i hi ↦ eq_zero_of_pow_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ pow_nonneg (hf j₀ k hk) 3).mp
        (by simpa [S, Real.rpow_eq_zero (Finset.sum_nonneg fun i hi ↦
          pow_nonneg (hf j₀ i hi) 3)] using hj₀) i hi)
    rw [Finset.sum_eq_zero fun i hi ↦ Finset.prod_eq_zero (Finset.mem_univ j₀) (hfi0 i hi)]
    exact Finset.prod_nonneg fun j _ ↦ hS_nn j
  · push Not at hzero
    have hS_pos : ∀ j, 0 < S j := fun j ↦ lt_of_le_of_ne (hS_nn j) (Ne.symm (hzero j))
    have hS_cube : ∀ j, S j ^ 3 = ∑ i ∈ s, f j i ^ 3 := fun j ↦ by
      dsimp [S]; rw [← Real.rpow_natCast, ← Real.rpow_mul
        (Finset.sum_nonneg fun i hi ↦ pow_nonneg (hf j i hi) 3)]; norm_num
    refine (div_le_one (Finset.prod_pos fun j _ ↦ hS_pos j)).mp ?_
    calc (∑ i ∈ s, ∏ j : Fin 3, f j i) / ∏ j : Fin 3, S j
        = ∑ i ∈ s, (f 0 i / S 0) * (f 1 i / S 1) * (f 2 i / S 2) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Fin.prod_univ_three]; ring
      _ ≤ ∑ i ∈ s, ((f 0 i / S 0) ^ 3 + (f 1 i / S 1) ^ 3 + (f 2 i / S 2) ^ 3) / 3 :=
          Finset.sum_le_sum fun i hi ↦ by
            have hnn : 0 ≤ f 0 i / S 0 + f 1 i / S 1 + f 2 i / S 2 :=
              add_nonneg (add_nonneg (div_nonneg (hf 0 i hi) (hS_nn 0))
                (div_nonneg (hf 1 i hi) (hS_nn 1))) (div_nonneg (hf 2 i hi) (hS_nn 2))
            linarith [mul_nonneg hnn (show 0 ≤ (f 0 i / S 0 - f 1 i / S 1) ^ 2 +
              (f 1 i / S 1 - f 2 i / S 2) ^ 2 + (f 2 i / S 2 - f 0 i / S 0) ^ 2 by positivity)]
      _ = 1 := by
          simp only [div_pow, Finset.sum_add_distrib, ← Finset.sum_div]
          simp_rw [← hS_cube, div_self (pow_ne_zero 3 (hS_pos _).ne')]; norm_num

/-- Three-factor Hölder bound on the ternary representation remainder (`uniform-rep.tex`,
lines 24--27). -/
theorem norm_repCount_three_unitDilate_sub_le_l3 {n : ℕ} (hn : 1 ≤ n) (w : Fin 3 → ℕ)
    (a : Fin 3 → (ResidueRing n)ˣ) (x : ResidueRing n) :
    |(repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) -
      (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ)| ≤
      (modulus n : ℝ) ^ 2 * ∏ j : Fin 3,
        (∑ t ∈ nonzeroResidues n,
          ‖sliceFourier n (w j) ((a j : ResidueRing n) * t)‖ ^ 3) ^ (1 / 3 : ℝ) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    repCount_three_unitDilate_sub_main hn w a x, norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  simp_rw [norm_mul, norm_addCharN hn, mul_one, norm_prod]
  exact sum_prod_fin3_le_l3 (nonzeroResidues n) _ fun _ _ _ ↦ norm_nonneg _

/-- Combined `ℓ^2`/`ℓ^4` moment bound on the ternary representation remainder (`uniform-rep.tex`,
lines 29--35). -/
theorem norm_repCount_three_unitDilate_sub_le_moments {n : ℕ} (hn : 1 ≤ n) (w : Fin 3 → ℕ)
    (a : Fin 3 → (ResidueRing n)ˣ) (x : ResidueRing n) :
    |(repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) -
      (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ)| ≤
      (modulus n : ℝ) ^ 2 * ∏ j : Fin 3,
        (∑ t ∈ nonzeroResidues n, ‖sliceFourier n (w j) t‖ ^ 2) ^ (1 / 6 : ℝ) *
        (∑ t ∈ nonzeroResidues n, ‖sliceFourier n (w j) t‖ ^ 4) ^ (1 / 6 : ℝ) := by
  refine (norm_repCount_three_unitDilate_sub_le_l3 hn w a x).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_) (by positivity))
  rw [sum_nonzeroResidues_unitMul hn (a j) (fun t ↦ ‖sliceFourier n (w j) t‖ ^ 3)]
  exact l3_norm_le_l2_l4 _ _ fun _ _ ↦ norm_nonneg _

private lemma sum_nonzeroResidues_norm_sliceFourier_sq_le {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 2 ≤
      ((hammingSlice n w).card : ℝ) / (modulus n : ℝ) :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (nonzeroResidues_def n ▸ Finset.erase_subset 0 (residueUniv n))
    fun _ _ _ ↦ by positivity).trans_eq
    (by simp_rw [sliceFourier_apply]; rw [sum_norm_setFourier_sq hn, setDensity_def])

/-- **Theorem 1, uniform error bound (`\label{thm:uniform-rep}`, `intro.tex:65--72`)**:
`|r_{a_0 S_{w_0} + a_1 S_{w_1} + a_2 S_{w_2}}(x) - ∏ |S_{w_j}| / N|` is
`≪ (N / n)^{3/2} (∏ |S_{w_j}|)^{1/6}`. -/
theorem uniform_repCount_three_unitDilate :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ w : Fin 3 → ℕ, (∀ j, w j ∈ weightRange n) →
      ∀ a : Fin 3 → (ResidueRing n)ˣ, ∀ x : ResidueRing n,
        |(repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) -
          (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ)| ≤
          C * ((modulus n : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) *
            (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) ^ (1 / 6 : ℝ) := by
  obtain ⟨C₄, hC₄, hfour⟩ := nonzero_fourth_moment_upper
  refine ⟨C₄ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hC₄ _, fun n hn w hw a x ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1 : ∏ j : Fin 3, (∑ t ∈ nonzeroResidues n, ‖sliceFourier n (w j) t‖ ^ 2) ^ (1 / 6 : ℝ) *
        (∑ t ∈ nonzeroResidues n, ‖sliceFourier n (w j) t‖ ^ 4) ^ (1 / 6 : ℝ) ≤
      (∏ j : Fin 3, (((hammingSlice n (w j)).card : ℝ) / (modulus n : ℝ)) ^ (1 / 6 : ℝ)) *
        ((C₄ * (n : ℝ) ^ (-3 : ℝ)) ^ (1 / 6 : ℝ)) ^ 3 :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (sum_nonzeroResidues_norm_sliceFourier_sq_le hn1 (w j)) (by norm_num))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hfour n hn (w j) (hw j)) (by norm_num)) (by positivity) (by positivity)).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hP_nn : ∀ j : Fin 3, 0 ≤ ((hammingSlice n (w j)).card : ℝ) := fun _ ↦ by positivity
  have hprod_simp :
      ∏ j : Fin 3, (((hammingSlice n (w j)).card : ℝ) / (modulus n : ℝ)) ^ (1 / 6 : ℝ) =
        (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) ^ (1 / 6 : ℝ) *
          (modulus n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    simp only [Fin.prod_univ_three, Real.div_rpow (hP_nn _) hN_pos.le]
    rw [Real.mul_rpow (mul_nonneg (hP_nn 0) (hP_nn 1)) (hP_nn 2), Real.mul_rpow (hP_nn 0) (hP_nn 1),
      ← show ((modulus n : ℝ) ^ (1 / 6 : ℝ))⁻¹ ^ 3 = (modulus n : ℝ) ^ (-(1 / 2 : ℝ)) by
        rw [← Real.rpow_neg hN_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num]
    ring
  have hrhs : (modulus n : ℝ) ^ 2 * ((modulus n : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((C₄ * (n : ℝ) ^ (-3 : ℝ)) ^ (1 / 6 : ℝ)) ^ 3) =
      C₄ ^ (1 / 2 : ℝ) * ((modulus n : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (1 / 6 : ℝ) * (3 : ℕ) = (1 / 2 : ℝ) by norm_num, Real.mul_rpow hC₄.le (by positivity),
      ← Real.rpow_mul hn_pos.le, Real.div_rpow hN_pos.le hn_pos.le,
      div_eq_mul_inv ((modulus n : ℝ) ^ _), ← Real.rpow_neg hn_pos.le (3 / 2),
      ← mul_assoc ((modulus n : ℝ) ^ 2), ← Real.rpow_natCast (modulus n : ℝ) 2,
      ← Real.rpow_add hN_pos]
    norm_num; ring
  exact (norm_repCount_three_unitDilate_sub_le_moments hn1 w a x).trans
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by
      rw [hprod_simp]; linear_combination (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) ^
        (1 / 6 : ℝ) * hrhs))

/-- **Theorem 1, asymptotic uniformity and positivity (`\label{thm:uniform-rep}`,
`intro.tex:73--81`)**. -/
theorem uniform_repCount_three_unitDilate_tendsto (w : ℕ → Fin 3 → ℕ)
    (hw : ∀ n ≥ 3, ∀ j, w n j ∈ weightRange n)
    (a : ∀ n, Fin 3 → (ResidueRing n)ˣ)
    (hgrow : Filter.Tendsto
      (fun n ↦ (∏ j : Fin 3, ((hammingSlice n (w n j)).card : ℝ)) /
        ((modulus n : ℝ) * (n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 3)
      Filter.atTop Filter.atTop) :
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : ResidueRing n,
      |(repCount (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j))) x : ℝ) /
        ((∏ j : Fin 3, ((hammingSlice n (w n j)).card : ℝ)) / (modulus n : ℝ)) - 1| ≤ ε) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : ResidueRing n,
      0 < repCount (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j))) x) := by
  obtain ⟨C, hC, hunif⟩ := uniform_repCount_three_unitDilate
  have hrel : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : ResidueRing n,
      |(repCount (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j))) x : ℝ) /
        ((∏ j : Fin 3, ((hammingSlice n (w n j)).card : ℝ)) / (modulus n : ℝ)) - 1| ≤ ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp hgrow) ((C / ε) ^ (6 / 5 : ℝ)))
    refine ⟨max 3 N₁, fun n hn x ↦ ?_⟩
    have hn3 : 3 ≤ n := (le_max_left 3 N₁).trans hn
    have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let P : ℝ := ∏ j : Fin 3, ((hammingSlice n (w n j)).card : ℝ)
    let M : ℝ := P / (modulus n : ℝ)
    let G : ℝ := P / ((modulus n : ℝ) * (n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 3
    have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦
      Nat.cast_pos.mpr (hammingSlice_nonempty (hw n hn3 j)).card_pos
    have hM_pos : 0 < M := div_pos hP_pos hN_pos
    have hLr : ((modulus n : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) * P ^ (1 / 6 : ℝ) / M =
        G ^ (-(5 / 6 : ℝ)) := by
      have hG_mul : G = P * (modulus n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (9 / 5 : ℝ) := by
        dsimp [G]; rw [mul_pow, div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (modulus n : ℝ) 3,
          ← Real.rpow_neg hN_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_neg (by positivity)]; norm_num; ring
      rw [hG_mul, Real.mul_rpow (mul_nonneg hP_pos.le (Real.rpow_nonneg hN_pos.le _))
        (Real.rpow_nonneg hn_pos.le _), Real.mul_rpow hP_pos.le (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hn_pos.le]
      dsimp only [M]; rw [Real.div_rpow hN_pos.le hn_pos.le, div_eq_mul_inv ((modulus n : ℝ) ^ _),
        ← Real.rpow_neg hn_pos.le (3 / 2), div_div_eq_mul_div, div_eq_mul_inv _ P]; norm_num
      rw [← show (modulus n : ℝ) ^ (3 / 2 : ℝ) * (modulus n : ℝ) = (modulus n : ℝ) ^ (5 / 2 : ℝ) by
          rw [← Real.rpow_add_one hN_pos.ne']; norm_num,
        ← show P ^ (1 / 6 : ℝ) * P⁻¹ = P ^ (-(5 / 6 : ℝ)) by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hP_pos]; norm_num]; ring
    have hrpow_le : G ^ (-(5 / 6 : ℝ)) ≤ ε / C := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hC hε) _)
        (hN₁ n ((le_max_right 3 N₁).trans hn)) (by norm_num : -(5 / 6 : ℝ) ≤ 0)
      rw [← Real.rpow_mul (div_pos hC hε).le] at h1; simpa [Real.rpow_neg_one, inv_div] using h1
    let r : ℝ := (repCount (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j))) x : ℝ)
    rw [show r / M - 1 = (r - M) / M by field_simp [hM_pos.ne'], abs_div, abs_of_pos hM_pos]
    exact (div_le_div_of_nonneg_right (hunif n hn3 (w n) (hw n hn3) (a n) x) hM_pos.le).trans
      (((mul_le_mul_of_nonneg_left hrpow_le hC.le).trans_eq'
        (by rw [← hLr]; ring)).trans_eq (mul_div_cancel₀ ε hC.ne'))
  obtain ⟨N₀, hN₀⟩ := hrel (1 / 2) (by norm_num)
  refine ⟨hrel, max 3 N₀, fun n hn x ↦ ?_⟩
  have hM_pos : 0 < (∏ j : Fin 3, ((hammingSlice n (w n j)).card : ℝ)) / (modulus n : ℝ) :=
    div_pos (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hammingSlice_nonempty
      (hw n ((le_max_left 3 N₀).trans hn) j)).card_pos) (modulus_cast_pos (by omega))
  exact_mod_cast (div_pos_iff_of_pos_right hM_pos).mp (by
    linarith [(abs_le.mp (hN₀ n ((le_max_right 3 N₀).trans hn) x)).1] : 0 <
      (repCount (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j))) x : ℝ) /
        ((∏ j : Fin 3, ((hammingSlice n (w n j)).card : ℝ)) / (modulus n : ℝ)))

/-! ### 2. Section 4 (`full-supp.tex`) & Theorem 2 (`\label{thm:full-supp}`) -/

/-- The mixed fourth Fourier moment `D = ∑_{t ≠ 0} ‖Ŝ_{w₀}(a₀ t)‖^2 ‖Ŝ_{w₁}(a₁ t)‖^2`
(`full-supp.tex`, line 6). -/
noncomputable def mixedFourthMoment {n : ℕ} (w : Fin 2 → ℕ)
    (a : Fin 2 → (ResidueRing n)ˣ) : ℝ :=
  ∑ t ∈ nonzeroResidues n,
    ‖sliceFourier n (w 0) ((a 0 : ResidueRing n) * t)‖ ^ 2 *
      ‖sliceFourier n (w 1) ((a 1 : ResidueRing n) * t)‖ ^ 2

theorem mixedFourthMoment_def {n : ℕ} (w : Fin 2 → ℕ) (a : Fin 2 → (ResidueRing n)ˣ) :
    mixedFourthMoment w a = ∑ t ∈ nonzeroResidues n,
      ‖sliceFourier n (w 0) ((a 0 : ResidueRing n) * t)‖ ^ 2 *
        ‖sliceFourier n (w 1) ((a 1 : ResidueRing n) * t)‖ ^ 2 := by rfl

/-- Nonnegativity `0 ≤ mixedFourthMoment w a`. -/
theorem mixedFourthMoment_nonneg {n : ℕ} (w : Fin 2 → ℕ) (a : Fin 2 → (ResidueRing n)ˣ) :
    0 ≤ mixedFourthMoment w a :=
  mixedFourthMoment_def w a ▸ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Upper bound `D ≪ n^{-3}` (`\label{eq:D-upper-bd}`, `full-supp.tex`, lines 10--22). -/
theorem mixedFourthMoment_upper :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ w : Fin 2 → ℕ, (∀ j, w j ∈ weightRange n) →
      ∀ a : Fin 2 → (ResidueRing n)ˣ, mixedFourthMoment w a ≤ C * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨C, hC, hfour⟩ := nonzero_fourth_moment_upper
  refine ⟨C, hC, fun n hn w hw a ↦ ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (nonzeroResidues n)
    (fun t ↦ ‖sliceFourier n (w 0) ((a 0 : ResidueRing n) * t)‖ ^ 2)
    (fun t ↦ ‖sliceFourier n (w 1) ((a 1 : ResidueRing n) * t)‖ ^ 2)
  have hpow4 : ∀ j : Fin 2,
      ∑ t ∈ nonzeroResidues n, (‖sliceFourier n (w j) ((a j : ResidueRing n) * t)‖ ^ 2) ^ 2 ≤
        C * (n : ℝ) ^ (-3 : ℝ) := fun j ↦ by
    simp_rw [show ∀ z : ℝ, (z ^ 2) ^ 2 = z ^ 4 from fun _ ↦ by ring]
    rw [sum_nonzeroResidues_unitMul (by omega) (a j) (fun t ↦ ‖sliceFourier n (w j) t‖ ^ 4)]
    exact hfour n hn (w j) (hw j)
  rw [← mixedFourthMoment_def] at hcs
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hcs.trans ((mul_le_mul (hpow4 0)
    (hpow4 1) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)))

/-- Total mass `∑_{x ∈ R} r(x) = N^2 δ_{w₀} δ_{w₁}` (`\label{eq:rx-sum}`, `full-supp.tex`,
line 49). -/
theorem sum_repCount_two_unitDilate {n : ℕ} (hn : 1 ≤ n) (w : Fin 2 → ℕ)
    (a : Fin 2 → (ResidueRing n)ˣ) :
    ∑ x ∈ residueUniv n,
      (repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) =
      (modulus n : ℝ) ^ 2 * sliceDensity n (w 0) * sliceDensity n (w 1) := by
  have hsum := congrArg (Nat.cast (R := ℝ))
    (sum_repCount hn (fun j : Fin 2 ↦ unitDilate (a j) (hammingSlice n (w j))))
  rw [Nat.cast_sum, Nat.cast_prod, Fin.prod_univ_two, card_unitDilate, card_unitDilate] at hsum
  rw [hsum, sliceDensity_def, sliceDensity_def, setDensity_def, setDensity_def]
  field_simp [(modulus_cast_pos hn).ne']

/-- Second-moment Fourier identity `∑_{x ∈ R} r(x)^2 = N^3 (δ_{w₀}^2 δ_{w₁}^2 + D)`
(`full-supp.tex`, lines 33--37). -/
theorem sum_repCount_sq_two_unitDilate {n : ℕ} (hn : 1 ≤ n) (w : Fin 2 → ℕ)
    (a : Fin 2 → (ResidueRing n)ˣ) :
    ∑ x ∈ residueUniv n,
      (repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) ^ 2 =
      (modulus n : ℝ) ^ 3 * ((sliceDensity n (w 0)) ^ 2 * (sliceDensity n (w 1)) ^ 2 +
        mixedFourthMoment w a) := by
  apply Complex.ofReal_injective
  let A : Fin 2 → Finset (ResidueRing n) := fun j ↦ unitDilate (a j) (hammingSlice n (w j))
  let F : ResidueRing n → ℂ := fun t ↦
    sliceFourier n (w 0) ((a 0 : ResidueRing n) * t) *
      sliceFourier n (w 1) ((a 1 : ResidueRing n) * t)
  have hstar : ∀ x : ResidueRing n, ((repCount A x : ℝ) ^ 2 : ℂ) =
      (modulus n : ℂ) ^ 2 * ∑ t ∈ residueUniv n, ∑ u ∈ residueUniv n,
        F t * star (F u) * addCharN (x * (t - u)) := fun x ↦ by
    have hrep : (repCount A x : ℂ) =
        (modulus n : ℂ) * ∑ t ∈ residueUniv n, F t * addCharN (x * t) := by
      simpa only [Nat.reduceSub, pow_one, Fin.prod_univ_two, A, F, setFourier_unitDilate hn,
        ← sliceFourier_apply] using repCount_eq_fourier_sum hn (by omega : 1 ≤ 2) A x
    rw [show ((repCount A x : ℝ) ^ 2 : ℂ) = (repCount A x : ℂ) * star (repCount A x : ℂ) by
      simp [sq], hrep]
    conv_lhs => rhs; rw [star_mul', star_natCast, star_sum]
    simp_rw [star_mul', ← addCharN_neg hn]; rw [mul_mul_mul_comm, ← sq, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_mul_mul_comm, ← addCharN_add hn, show x * t + -(x * u) = x * (t - u) by ring]
  have hsum_x : (∑ x ∈ residueUniv n, ((repCount A x : ℝ) ^ 2 : ℂ)) =
      (modulus n : ℂ) ^ 3 * ∑ t ∈ residueUniv n, F t * star (F t) := by
    simp_rw [hstar, ← Finset.mul_sum]; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext t; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_addCharN_mul hn]
    have hinner : ∀ t ∈ residueUniv n,
        (∑ u ∈ residueUniv n, F t * star (F u) * if t - u = 0 then (modulus n : ℂ) else 0) =
          F t * star (F t) * (modulus n : ℂ) := fun t ht ↦ by
      simp_rw [show ∀ u, (F t * star (F u) * if t - u = 0 then (modulus n : ℂ) else 0) =
        if u = t then F t * star (F t) * (modulus n : ℂ) else 0 from fun u ↦ by
          split_ifs <;> simp_all [sub_eq_zero]]
      simp only [Finset.sum_ite_eq', ht, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]; ring
  have hFnorm : ∀ t : ResidueRing n, F t * star (F t) =
      ((‖sliceFourier n (w 0) ((a 0 : ResidueRing n) * t)‖ ^ 2 *
        ‖sliceFourier n (w 1) ((a 1 : ResidueRing n) * t)‖ ^ 2 : ℝ) : ℂ) := fun t ↦ by
    let f0 := sliceFourier n (w 0) ((a 0 : ResidueRing n) * t)
    let f1 := sliceFourier n (w 1) ((a 1 : ResidueRing n) * t)
    have h1 : F t * star (F t) = (star f0 * f0) * (star f1 * f1) := by
      dsimp only [F, f0, f1]; rw [star_mul']; ring
    rw [h1]; simp only [Complex.star_def, Complex.conj_mul', f0, f1]; push_cast; rfl
  change ((∑ x ∈ residueUniv n, (repCount A x : ℝ) ^ 2 : ℝ) : ℂ) = _
  rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_pow] at hsum_x ⊢
  rw [hsum_x]; simp_rw [hFnorm, sum_residueUniv_eq_add_sum_nonzeroResidues hn, mul_zero,
    sliceFourier_zero hn, Complex.norm_real]
  have hd_nn : ∀ j : Fin 2, 0 ≤ sliceDensity n (w j) := fun j ↦ by
    rw [sliceDensity_def, setDensity_def]; positivity
  simp only [Real.norm_of_nonneg (hd_nn _), mixedFourthMoment_def]; push_cast; rfl

/-- Cauchy--Schwarz lower bound on `|S| * ∑ r(x)^2` (`\label{eq:rx-upper-bound-cauchy}`,
`full-supp.tex`, lines 41--45). -/
theorem card_repSupport_mul_sum_sq_ge {n : ℕ} (hn : 1 ≤ n) (w : Fin 2 → ℕ)
    (a : Fin 2 → (ResidueRing n)ˣ) :
    ((modulus n : ℝ) ^ 2 * sliceDensity n (w 0) * sliceDensity n (w 1)) ^ 2 ≤
      ((repSupport (fun j ↦ unitDilate (a j) (hammingSlice n (w j)))).card : ℝ) *
        ((modulus n : ℝ) ^ 3 * ((sliceDensity n (w 0)) ^ 2 * (sliceDensity n (w 1)) ^ 2 +
          mixedFourthMoment w a)) := by
  let A : Fin 2 → Finset (ResidueRing n) := fun j ↦ unitDilate (a j) (hammingSlice n (w j))
  have hsub : repSupport A ⊆ residueUniv n := by rw [repSupport_def]; exact Finset.filter_subset _ _
  have hsum_eq : ∑ x ∈ residueUniv n, (repCount A x : ℝ) = ∑ x ∈ repSupport A, (repCount A x : ℝ) :=
    (Finset.sum_subset hsub fun x _ hnx ↦ by
      rw [Nat.eq_zero_of_not_pos fun hp ↦ hnx ((mem_repSupport_iff hn).mpr hp), Nat.cast_zero]).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (repSupport A)
    (fun _ ↦ (1 : ℝ)) (fun x ↦ (repCount A x : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← hsum_eq, sum_repCount_two_unitDilate hn w a] at hcs
  have hsq_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x ↦ (repCount A x : ℝ) ^ 2)
    fun _ _ _ ↦ by positivity).trans_eq (sum_repCount_sq_two_unitDilate hn w a)
  exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))

/-- Lower bound on binary representation support (`\label{eq:lower-bound-cardinality}`,
`full-supp.tex`, lines 54--57). -/
theorem card_repSupport_two_unitDilate_lower {n : ℕ} (hn : 1 ≤ n) (w : Fin 2 → ℕ)
    (hw : ∀ j, w j ∈ weightRange n) (a : Fin 2 → (ResidueRing n)ˣ) :
    (modulus n : ℝ) * ((sliceDensity n (w 0)) ^ 2 * (sliceDensity n (w 1)) ^ 2) /
      ((sliceDensity n (w 0)) ^ 2 * (sliceDensity n (w 1)) ^ 2 + mixedFourthMoment w a) ≤
      ((repSupport (fun j ↦ unitDilate (a j) (hammingSlice n (w j)))).card : ℝ) := by
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn
  have hd_pos : ∀ j : Fin 2, 0 < sliceDensity n (w j) := fun j ↦ by
    rw [sliceDensity_def, setDensity_def]
    exact div_pos (Nat.cast_pos.mpr (hammingSlice_nonempty (hw j)).card_pos) hN_pos
  have hden_pos :
      0 < (sliceDensity n (w 0)) ^ 2 * (sliceDensity n (w 1)) ^ 2 + mixedFourthMoment w a :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (hd_pos 0)) (sq_pos_of_pos (hd_pos 1)))
      (mixedFourthMoment_nonneg w a)
  rw [div_le_iff₀ hden_pos]
  exact le_of_mul_le_mul_left
    (((card_repSupport_mul_sum_sq_ge hn w a).trans_eq' (by ring)).trans_eq (by ring))
    (pow_pos hN_pos 3)

/-- **Theorem 2, complement upper bound (`\label{thm:full-supp}`, `intro.tex:88--93`)**:
`|R \ supp(a₀ S_{w₀} + a₁ S_{w₁})| ≪ N * min(1, N^4 n^{-3} / (|S_{w₀}|^2 |S_{w₁}|^2))`. -/
theorem card_sdiff_repSupport_two_unitDilate_upper :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ w : Fin 2 → ℕ, (∀ j, w j ∈ weightRange n) →
      ∀ a : Fin 2 → (ResidueRing n)ˣ,
        ((residueUniv n \ repSupport (fun j ↦ unitDilate (a j) (hammingSlice n (w j)))).card :
          ℝ) ≤ C * (modulus n : ℝ) * min 1 ((modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-3 : ℝ) /
            (((hammingSlice n (w 0)).card : ℝ) ^ 2 * ((hammingSlice n (w 1)).card : ℝ) ^ 2)) := by
  obtain ⟨C₀, hC₀, hD⟩ := mixedFourthMoment_upper
  refine ⟨max 1 C₀, by positivity, fun n hn w hw a ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn1
  let S := repSupport (fun j ↦ unitDilate (a j) (hammingSlice n (w j)))
  have hsub : S ⊆ residueUniv n := by dsimp [S]; rw [repSupport_def]; exact Finset.filter_subset _ _
  have hsdiff : ((residueUniv n \ S).card : ℝ) = (modulus n : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      card_residueUniv hn1]
  have h1 : ((residueUniv n \ S).card : ℝ) ≤ max 1 C₀ * (modulus n : ℝ) * 1 :=
    ((show ((residueUniv n \ S).card : ℝ) ≤ (modulus n : ℝ) by
      rw [hsdiff]; linarith [Nat.cast_nonneg (α := ℝ) S.card]).trans
      (le_mul_of_one_le_left hN_pos.le (le_max_left 1 C₀))).trans_eq (mul_one _).symm
  let U : ℝ := (sliceDensity n (w 0)) ^ 2 * (sliceDensity n (w 1)) ^ 2
  have hd_pos : ∀ j : Fin 2, 0 < sliceDensity n (w j) := fun j ↦ by
    rw [sliceDensity_def, setDensity_def]
    exact div_pos (Nat.cast_pos.mpr (hammingSlice_nonempty (hw j)).card_pos) hN_pos
  have hU_pos : 0 < U := mul_pos (sq_pos_of_pos (hd_pos 0)) (sq_pos_of_pos (hd_pos 1))
  have hD_nn := mixedFourthMoment_nonneg w a
  have hU_eq : U = (((hammingSlice n (w 0)).card : ℝ) ^ 2 *
      ((hammingSlice n (w 1)).card : ℝ) ^ 2) / (modulus n : ℝ) ^ 4 := by
    dsimp [U]; rw [sliceDensity_def, sliceDensity_def, setDensity_def, setDensity_def]; ring
  have hdiff_le : (modulus n : ℝ) - (S.card : ℝ) ≤
      (modulus n : ℝ) * (mixedFourthMoment w a / U) := by
    have hlow := card_repSupport_two_unitDilate_lower hn1 w hw a
    have hid : (modulus n : ℝ) - (modulus n : ℝ) * U / (U + mixedFourthMoment w a) =
        (modulus n : ℝ) * (mixedFourthMoment w a / (U + mixedFourthMoment w a)) := by
      field_simp [(add_pos_of_pos_of_nonneg hU_pos hD_nn).ne']; ring
    exact (by linarith : (modulus n : ℝ) - (S.card : ℝ) ≤
        (modulus n : ℝ) - (modulus n : ℝ) * U / (U + mixedFourthMoment w a)).trans
      (hid ▸ mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hD_nn hU_pos (by linarith))
        hN_pos.le)
  have h2 : ((residueUniv n \ S).card : ℝ) ≤ max 1 C₀ * (modulus n : ℝ) *
      ((modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-3 : ℝ) /
        (((hammingSlice n (w 0)).card : ℝ) ^ 2 * ((hammingSlice n (w 1)).card : ℝ) ^ 2)) := by
    calc ((residueUniv n \ S).card : ℝ) = (modulus n : ℝ) - (S.card : ℝ) := hsdiff
      _ ≤ (modulus n : ℝ) * (mixedFourthMoment w a / U) := hdiff_le
      _ ≤ (modulus n : ℝ) * (max 1 C₀ * (n : ℝ) ^ (-3 : ℝ) / U) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ((hD n hn w hw a).trans (mul_le_mul_of_nonneg_right
            (le_max_right 1 C₀) (by positivity))) hU_pos.le) hN_pos.le
      _ = _ := by rw [hU_eq]; field_simp [hN_pos.ne']
  rw [mul_min_of_nonneg _ _ (by positivity)]; exact le_min h1 h2

/-- **Theorem 2, asymptotic full support (`\label{thm:full-supp}`, `intro.tex:94--101`)**. -/
theorem card_repSupport_two_unitDilate_tendsto (w : ℕ → Fin 2 → ℕ)
    (hw : ∀ n ≥ 3, ∀ j, w n j ∈ weightRange n) (a : ∀ n, Fin 2 → (ResidueRing n)ˣ)
    (hgrow : Filter.Tendsto
      (fun n ↦ ((hammingSlice n (w n 0)).card : ℝ) * ((hammingSlice n (w n 1)).card : ℝ) /
        ((modulus n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ ((repSupport (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j)))).card : ℝ) /
        (modulus n : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, hup⟩ := card_sdiff_repSupport_two_unitDilate_upper
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp hgrow) (max 1 (Real.sqrt (2 * C / ε))))
  refine ⟨max 3 N₁, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left 3 N₁).trans hn
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let S := repSupport (fun j ↦ unitDilate (a n j) (hammingSlice n (w n j)))
  have hsub : S ⊆ residueUniv n := by dsimp [S]; rw [repSupport_def]; exact Finset.filter_subset _ _
  have hcompl :
      1 - (S.card : ℝ) / (modulus n : ℝ) = ((residueUniv n \ S).card : ℝ) / (modulus n : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      card_residueUniv (by omega)]; field_simp [hN_pos.ne']
  let G : ℝ := ((hammingSlice n (w n 0)).card : ℝ) * ((hammingSlice n (w n 1)).card : ℝ) /
    ((modulus n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2
  have hG_ge := hN₁ n ((le_max_right 3 N₁).trans hn)
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG_ge
  have hG_sq : (modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-3 : ℝ) /
      (((hammingSlice n (w n 0)).card : ℝ) ^ 2 * ((hammingSlice n (w n 1)).card : ℝ) ^ 2) =
      (G ^ 2)⁻¹ := by
    have hden : (((modulus n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) ^ 2 =
        (modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-3 : ℝ) := by
      rw [← pow_mul, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      norm_num
    dsimp [G]; rw [div_pow, inv_div, hden, mul_pow]
  have hdiff_le : 1 - (S.card : ℝ) / (modulus n : ℝ) ≤ C * (G ^ 2)⁻¹ := by
    rw [hcompl, div_le_iff₀ hN_pos]
    exact ((hup n hn3 (w n) (hw n hn3) (a n)).trans (mul_le_mul_of_nonneg_left
      (min_le_right _ _) (by positivity))).trans_eq (by rw [mul_assoc, hG_sq]; ring)
  have hCG : C * (G ^ 2)⁻¹ ≤ ε / 2 := by
    have h2C : 2 * C / ε ≤ G ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hG_ge) 2)
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hG_pos 2)]
    linarith [mul_le_mul_of_nonneg_left h2C (by positivity : 0 ≤ ε / 2),
      show (ε / 2) * (2 * C / ε) = C by field_simp [hε.ne']]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by rw [hcompl]; positivity)]; linarith

/-! ### 3. Central-Window Corollaries (`intro.tex`, lines 161--178) -/

/-- Central-window additive-energy asymptotic (`intro.tex`, lines 163--166):
`0 ≤ E(S_w) - |S_w|^4 / N ≤ C' n^{-1} (|S_w|^4 / N)`. -/
theorem addEnergy_centralWindow_asymp (C : ℝ) :
    ∃ C' > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n →
      0 ≤ (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
          ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) ∧
        (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
          ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) ≤
          C' * (n : ℝ) ^ (-1 : ℝ) * (((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ)) := by
  obtain ⟨C₀, hC₀, hup⟩ := excess_addEnergy_upper
  obtain ⟨c₁, hc₁, _, _, hcard⟩ := card_hammingSlice_centralWindow_asymp C
  refine ⟨C₀ / c₁ ^ 4, by positivity, fun n hn w hw hwin ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
  obtain ⟨hnn, habs⟩ := hup n hn w hw
  rw [← card_hammingSlice hw] at hnn habs; rw [abs_of_nonneg hnn] at habs
  have hpow4 := pow_le_pow_left₀ (by positivity) (hcard n hn w hw hwin).1 4
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
    show -(1 / 2 : ℝ) * (4 : ℕ) = -2 by norm_num] at hpow4
  have hdivN : c₁ ^ 4 * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-2 : ℝ) ≤
      ((hammingSlice n w).card : ℝ) ^ 4 / (modulus n : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith)
  refine ⟨hnn, habs.trans ((mul_le_mul_of_nonneg_left hdivN (by positivity)).trans_eq' ?_)⟩
  rw [show (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-2 : ℝ) by
    rw [← Real.rpow_add hn_pos]; norm_num]; field_simp [hc₁.ne']

/-- Central-window uniform ternary representation error (`intro.tex`, lines 169--172):
`|r_{a₀ S_{w₀} + a₁ S_{w₁} + a₂ S_{w₂}}(x) - ∏ |S_{w_j}| / N| ≤ C' n^{-1/4} (∏ |S_{w_j}| / N)`. -/
theorem uniform_repCount_three_unitDilate_centralWindow (C : ℝ) :
    ∃ C' > 0, ∀ n : ℕ, 3 ≤ n → ∀ w : Fin 3 → ℕ,
      (∀ j, w j ∈ weightRange n ∧ |(w j : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) →
      ∀ a : Fin 3 → (ResidueRing n)ˣ, ∀ x : ResidueRing n,
        |(repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ) -
          (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ)| ≤
          C' * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ)) := by
  obtain ⟨C₀, hC₀, hunif⟩ := uniform_repCount_three_unitDilate
  obtain ⟨c₁, hc₁, _, _, hcard⟩ := card_hammingSlice_centralWindow_asymp C
  refine ⟨C₀ * c₁ ^ (-(5 / 2 : ℝ)), by positivity, fun n hn w hw a x ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : ℝ := ∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)
  have hP_pos : 0 < P :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hammingSlice_nonempty (hw j).1).card_pos
  have hlb : (c₁ * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ P :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      (hcard n hn (w j) (hw j).1 (hw j).2).1).trans_eq' (by simp [Finset.prod_const])
  have hP56 : c₁ ^ (5 / 2 : ℝ) * (modulus n : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      P ^ (5 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hlb (by norm_num : (0 : ℝ) ≤ 5 / 6)
    rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (3 : ℕ) * (5 / 6 : ℝ) = 5 / 2 by norm_num, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hc₁.le hN_pos.le, ← Real.rpow_mul hn_pos.le,
      show -(1 / 2 : ℝ) * (5 / 2 : ℝ) = -(5 / 4 : ℝ) by norm_num] at h
  have hkey : ((modulus n : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) * P ^ (1 / 6 : ℝ) ≤
      c₁ ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (P / (modulus n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hP56
      (show 0 ≤ c₁ ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * P ^ (1 / 6 : ℝ) by positivity)
    have hc : c₁ ^ (-(5 / 2 : ℝ)) * c₁ ^ (5 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hc₁]; norm_num
    have hn' : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ)) =
        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hN' : (modulus n : ℝ) ^ (3 / 2 : ℝ) * (modulus n : ℝ) =
        (modulus n : ℝ) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add_one hN_pos.ne']; norm_num
    have hL : c₁ ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * P ^ (1 / 6 : ℝ) *
        (c₁ ^ (5 / 2 : ℝ) * (modulus n : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))) =
        ((modulus n : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) * P ^ (1 / 6 : ℝ) * (modulus n : ℝ) := by
      rw [Real.div_rpow hN_pos.le hn_pos.le, div_eq_mul_inv ((modulus n : ℝ) ^ _),
        ← Real.rpow_neg hn_pos.le (3 / 2)]
      calc _ = (c₁ ^ (-(5 / 2 : ℝ)) * c₁ ^ (5 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) *
              (n : ℝ) ^ (-(5 / 4 : ℝ))) * (modulus n : ℝ) ^ (5 / 2 : ℝ) * P ^ (1 / 6 : ℝ) := by ring
        _ = _ := by rw [hc, hn', ← hN']; ring
    have hR : c₁ ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * P ^ (1 / 6 : ℝ) * P ^ (5 / 6 : ℝ) =
        c₁ ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * P := by
      rw [mul_assoc _ (P ^ (1 / 6 : ℝ)), ← Real.rpow_add hP_pos]; norm_num
    rw [mul_div_assoc', le_div_iff₀ hN_pos]; linarith
  exact (hunif n hn w (fun j ↦ (hw j).1) a x).trans (by
    rw [mul_assoc C₀]
    exact (mul_le_mul_of_nonneg_left hkey hC₀.le).trans_eq (by dsimp [P]; ring))

/-- Central-window universal positivity for 3-fold unit dilates (`intro.tex`, line 177). -/
theorem repCount_three_unitDilate_pos_centralWindow (C : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ w : Fin 3 → ℕ,
      (∀ j, w j ∈ weightRange n ∧ |(w j : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) →
      ∀ a : Fin 3 → (ResidueRing n)ˣ, ∀ x : ResidueRing n,
        0 < repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x := by
  obtain ⟨C', hC', hbound⟩ := uniform_repCount_three_unitDilate_centralWindow C
  refine ⟨max 3 (Nat.ceil ((2 * C') ^ 4) + 1), fun n hn w hw a x ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < (∏ j : Fin 3, ((hammingSlice n (w j)).card : ℝ)) / (modulus n : ℝ) :=
    div_pos (Finset.prod_pos fun j _ ↦
      Nat.cast_pos.mpr (hammingSlice_nonempty (hw j).1).card_pos) (modulus_cast_pos (by omega))
  have hn_gt : (2 * C') ^ 4 < (n : ℝ) := (Nat.le_ceil _).trans_lt
    (by exact_mod_cast Nat.lt_of_succ_le ((le_max_right 3 _).trans hn))
  have hC'_lt : C' * (n : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 2 := by
    have hr := Real.rpow_lt_rpow (by positivity) hn_gt (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
      show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    have hm := mul_lt_mul_of_pos_right hr (Real.rpow_pos_of_pos hn_pos (-(1 / 4 : ℝ)))
    rw [← Real.rpow_add hn_pos] at hm; norm_num at hm; linarith
  exact_mod_cast (by linarith [(abs_le.mp (hbound n hn3 w hw a x)).1,
    mul_lt_mul_of_pos_right hC'_lt hM_pos] :
    (0 : ℝ) < (repCount (fun j ↦ unitDilate (a j) (hammingSlice n (w j))) x : ℝ))

/-- Central-window complement upper bound for two unit dilates (`intro.tex`, lines 173--175):
`|R \ supp(a₀ S_{w₀} + a₁ S_{w₁})| ≤ C' * (N / n)`. -/
theorem card_sdiff_repSupport_two_unitDilate_centralWindow (C : ℝ) :
    ∃ C' > 0, ∀ n : ℕ, 3 ≤ n → ∀ w : Fin 2 → ℕ,
      (∀ j, w j ∈ weightRange n ∧ |(w j : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) →
      ∀ a : Fin 2 → (ResidueRing n)ˣ,
        ((residueUniv n \ repSupport (fun j ↦ unitDilate (a j) (hammingSlice n (w j)))).card : ℝ) ≤
          C' * ((modulus n : ℝ) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀, hup⟩ := card_sdiff_repSupport_two_unitDilate_upper
  obtain ⟨c₁, hc₁, _, _, hcard⟩ := card_hammingSlice_centralWindow_asymp C
  refine ⟨C₀ / c₁ ^ 4, by positivity, fun n hn w hw a ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos (by omega)
  have hsq : ∀ j : Fin 2, c₁ ^ 2 * (modulus n : ℝ) ^ 2 * (n : ℝ) ^ (-1 : ℝ) ≤
      ((hammingSlice n (w j)).card : ℝ) ^ 2 := fun j ↦ by
    have h := pow_le_pow_left₀ (by positivity) (hcard n hn (w j) (hw j).1 (hw j).2).1 2
    rwa [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num] at h
  have hprod_lb : c₁ ^ 4 * (modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-2 : ℝ) ≤
      ((hammingSlice n (w 0)).card : ℝ) ^ 2 * ((hammingSlice n (w 1)).card : ℝ) ^ 2 :=
    (by rw [← show (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (-2 : ℝ) by
      rw [← Real.rpow_add hn_pos]; norm_num]; ring_nf :
      c₁ ^ 4 * (modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-2 : ℝ) = _).trans_le
      (mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity))
  have hdiv_le : (modulus n : ℝ) ^ 4 * (n : ℝ) ^ (-3 : ℝ) /
      (((hammingSlice n (w 0)).card : ℝ) ^ 2 * ((hammingSlice n (w 1)).card : ℝ) ^ 2) ≤
      (c₁ ^ 4)⁻¹ * (n : ℝ)⁻¹ := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_lb).trans_eq ?_
    rw [← show (n : ℝ) ^ (-3 : ℝ) / (n : ℝ) ^ (-2 : ℝ) = (n : ℝ)⁻¹ by
      rw [← Real.rpow_sub hn_pos, show (-3 : ℝ) - (-2 : ℝ) = (-1 : ℝ) by norm_num,
        Real.rpow_neg_one]]
    field_simp [hc₁.ne', (pow_pos hN_pos 4).ne']
  exact ((hup n hn w (fun j ↦ (hw j).1) a).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))).trans
    ((mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring))

/-! ### 4. Section 1.2 Chang's Inequality on `t Λ` (`intro.tex`, lines 203--211) -/

private lemma sliceFourier_mul_two_pow_local {n w : ℕ} (hw : w ∈ weightRange n)
    (t : ResidueRing n) (j : ℕ) :
    sliceFourier n w (t * (2 : ResidueRing n) ^ j) = sliceFourier n w t := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', show t * (2 * (2 : ResidueRing n) ^ j) =
      2 * (t * (2 : ResidueRing n) ^ j) by ring, sliceFourier_mul_two hw, ih]

private lemma norm_sliceFourier_eq_norm_charSum_div {n : ℕ} (w : ℕ) (hn : 1 ≤ n)
    (s : ResidueRing n) : let _inst : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
    ‖sliceFourier n w s‖ =
      ‖(ZMod.stdAddChar.mulShift s).charSum (hammingSlice n w)‖ / (modulus n : ℝ) := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hsum : ∑ x ∈ hammingSlice n w, addCharN (-(x * s)) =
      star ((ZMod.stdAddChar.mulShift s).charSum (hammingSlice n w)) := by
    rw [AddChar.charSum_def, star_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [addCharN_neg hn, AddChar.mulShift_apply, mul_comm s x]
    exact congrArg star (by rw [addCharN_def, ZMod.stdAddChar_apply, ZMod.toCircle_apply])
  rw [sliceFourier_apply, setFourier_eq_sum hn, hsum, norm_mul, norm_inv, Complex.norm_natCast,
    norm_star, ← div_eq_inv_mul]

private lemma addDissociated_image_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (hφ : Function.Injective φ) {S : Set G} (hS : AddDissociated S) :
    AddDissociated (φ '' S) := by
  classical
  intro t ht u hu hsum
  have hpre : ∀ v : Finset H, (v : Set H) ⊆ φ '' S →
      ∃ v₀ : Finset G, (v₀ : Set G) ⊆ S ∧ v = v₀.image φ := fun v hv ↦
    ⟨v.preimage φ (fun _ _ _ _ h ↦ hφ h), fun _ hx ↦
      let ⟨_, hx', heq⟩ := hv (Finset.mem_preimage.mp hx); hφ heq ▸ hx', Finset.ext fun y ↦
      ⟨fun hy ↦ let ⟨x, _, hxy⟩ := hv hy; Finset.mem_image.mpr ⟨x, Finset.mem_preimage.mpr
        (hxy ▸ hy), hxy⟩, fun hy ↦ let ⟨_, hx, hxy⟩ := Finset.mem_image.mp hy
        hxy ▸ Finset.mem_preimage.mp hx⟩⟩
  obtain ⟨t₀, ht₀, rfl⟩ := hpre t ht; obtain ⟨u₀, hu₀, rfl⟩ := hpre u hu; dsimp only at hsum
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ h), Finset.sum_image (fun _ _ _ _ h ↦ hφ h),
    ← map_sum, ← map_sum] at hsum; rw [hS ht₀ hu₀ (hφ hsum)]

private lemma unit_mul_two_pow_injOn_pred {n : ℕ} (hn : 2 ≤ n) (t : (ResidueRing n)ˣ) :
    Set.InjOn (fun j : ℕ ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j)
      (Finset.range (n - 1)) := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero (by omega)⟩
  have hlt : ∀ j ∈ Finset.range (n - 1), 2 ^ j < modulus n := fun j hj ↦ by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < 2) (Finset.mem_range.mp hj : j + 1 ≤ n - 1)
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    rw [pow_succ'] at h1; rw [modulus_def]; have := Nat.one_le_pow j 2 (by omega); omega
  intro j hj k hk hjk
  have hv := congrArg ZMod.val (show ((2 ^ j : ℕ) : ResidueRing n) =
    ((2 ^ k : ℕ) : ResidueRing n) by simpa using (Units.mul_right_inj t).mp hjk)
  rw [ZMod.val_natCast_of_lt (hlt j hj), ZMod.val_natCast_of_lt (hlt k hk)] at hv
  exact Nat.pow_right_injective (by omega) hv

/-- Chang's inequality on `t Λ` (`intro.tex`, line 205):
`(n - 1) * ‖Ŝ_w(t)‖^2 ≤ 2 * δ_w^2 * log(1 / δ_w)` for `w ∈ W` and `t ∈ Rˣ`. -/
theorem mul_norm_sliceFourier_sq_le_chang {n w : ℕ} (hw : w ∈ weightRange n)
    (t : (ResidueRing n)ˣ) :
    ((n - 1 : ℕ) : ℝ) * ‖sliceFourier n w (t : ResidueRing n)‖ ^ 2 ≤
      2 * (sliceDensity n w) ^ 2 * Real.log (1 / sliceDensity n w) := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn1
  have hne : (hammingSlice n w).Nonempty := hammingSlice_nonempty hw
  have hd_pos : 0 < sliceDensity n w := by
    rw [sliceDensity_def, setDensity_def]; exact div_pos (Nat.cast_pos.mpr hne.card_pos) hN_pos
  have hlog_nn : 0 ≤ Real.log (1 / sliceDensity n w) := by
    refine Real.log_nonneg ((one_le_div hd_pos).mpr ?_)
    rw [sliceDensity_def, setDensity_def, div_le_one hN_pos]
    exact_mod_cast (Finset.card_le_card fun _ _ ↦ mem_residueUniv hn1 _).trans_eq
      (card_residueUniv hn1)
  by_cases htriv : n = 1 ∨ ‖sliceFourier n w (t : ResidueRing n)‖ = 0
  · rw [show ((n - 1 : ℕ) : ℝ) * ‖sliceFourier n w (t : ResidueRing n)‖ ^ 2 = 0 by
      rcases htriv with rfl | h0 <;> [norm_num; (rw [h0]; norm_num)]]; positivity
  · push Not at htriv
    have hn2 : 2 ≤ n := by omega
    have hnorm_pos : 0 < ‖sliceFourier n w (t : ResidueRing n)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm htriv.2)
    have : NeZero (modulus n) := ⟨modulus_ne_zero hn1⟩
    let φ : ResidueRing n →+ AddChar (ResidueRing n) ℂ :=
      ⟨⟨fun r ↦ ZMod.stdAddChar.mulShift r, AddChar.mulShift_zero _⟩,
        fun r s ↦ (AddChar.mulShift_mul _ r s).symm⟩
    have hφ_inj : Function.Injective φ :=
      AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar (modulus n))
    let Λ_base :=
      (Finset.range (n - 1)).image fun j ↦ (t : ResidueRing n) * (2 : ResidueRing n) ^ j
    let Λ := Λ_base.image φ
    have hΛ_diss : AddDissociated (Λ : Set (AddChar (ResidueRing n) ℂ)) := by
      rw [Finset.coe_image]
      exact addDissociated_image_of_injective φ hφ_inj (addDissociated_unit_mul_twoPowRange hn1 t)
    let α : ℝ := ‖sliceFourier n w (t : ResidueRing n)‖ / sliceDensity n w
    have hΛ_sub : Λ ⊆ AddChar.largeSpectrum (hammingSlice n w) α := fun ψ hψ ↦ by
      rcases Finset.mem_image.mp hψ with ⟨_, hs, rfl⟩
      rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
      have hnorm_eq := norm_sliceFourier_eq_norm_charSum_div w hn1
        ((t : ResidueRing n) * (2 : ResidueRing n) ^ j)
      rw [sliceFourier_mul_two_pow_local hw] at hnorm_eq
      rw [AddChar.mem_largeSpectrum_iff, show α * ((hammingSlice n w).card : ℝ) =
        ‖sliceFourier n w (t : ResidueRing n)‖ * (modulus n : ℝ) by
        dsimp [α]; rw [sliceDensity_def, setDensity_def]; field_simp [hN_pos.ne']]
      exact ((congrArg (· * (modulus n : ℝ)) hnorm_eq).trans (div_mul_cancel₀ _ hN_pos.ne')).le
    have hchang := AddChar.card_le_of_subset_largeSpectrum_of_addDissociated hne
      (div_pos hnorm_pos hd_pos) hΛ_sub hΛ_diss
    rw [Finset.card_image_of_injective _ hφ_inj,
      Finset.card_image_of_injOn (unit_mul_two_pow_injOn_pred hn2 t), Finset.card_range,
      ZMod.card (modulus n), show (modulus n : ℝ) / ((hammingSlice n w).card : ℝ) =
        1 / sliceDensity n w by rw [sliceDensity_def, setDensity_def, one_div, inv_div]] at hchang
    exact (mul_le_mul_of_nonneg_right hchang (sq_nonneg _)).trans_eq
      (by field_simp [hnorm_pos.ne', hd_pos.ne'])

/-- Pointwise Chang bound (`intro.tex`, lines 207--208):
`‖Ŝ_w(t)‖ ≤ δ_w * √(2 * log(1 / δ_w) / (n - 1))` for `2 ≤ n`, `w ∈ W`, `t ∈ Rˣ`. -/
theorem norm_sliceFourier_le_chang {n w : ℕ} (hn : 2 ≤ n) (hw : w ∈ weightRange n)
    (t : (ResidueRing n)ˣ) :
    ‖sliceFourier n w (t : ResidueRing n)‖ ≤
      sliceDensity n w * Real.sqrt (2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ)) := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_nn : 0 ≤ sliceDensity n w := by rw [sliceDensity_def, setDensity_def]; positivity
  have h1 : ‖sliceFourier n w (t : ResidueRing n)‖ ^ 2 ≤
      2 * (sliceDensity n w) ^ 2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ) :=
    (le_div_iff₀ hn1_pos).mpr (by linarith [mul_norm_sliceFourier_sq_le_chang hw t])
  have hsqrt := Real.sqrt_le_sqrt (h1.trans_eq (by ring :
    2 * (sliceDensity n w) ^ 2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ) =
      (sliceDensity n w) ^ 2 * (2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ))))
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_nn] at hsqrt

/-- Central-window Chang bound (`intro.tex`, line 211):
`‖Ŝ_w(t)‖ ≤ c * n^{-1} * √(log n)` for `n ≥ 3`, `|w - n / 2| ≤ C √n`, `t ∈ Rˣ`. -/
theorem norm_sliceFourier_le_centralWindow_chang (C : ℝ) :
    ∃ c > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      |(w : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n →
      ∀ t : (ResidueRing n)ˣ, ‖sliceFourier n w (t : ResidueRing n)‖ ≤
        c * (n : ℝ) ^ (-1 : ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hdens⟩ := sliceDensity_centralWindow_asymp C
  let K : ℝ := max 0 (Real.log c₁⁻¹) + 1 / 2
  refine ⟨c₂ * Real.sqrt (4 * K), by positivity, fun n hn w hw hwin t ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdens_lb := (hdens n hn w hw hwin).1
  have hdens_pos : 0 < sliceDensity n w := lt_of_lt_of_le (by positivity) hdens_lb
  have hlog_le : Real.log (1 / sliceDensity n w) ≤ K * Real.log (n : ℝ) := by
    have hinv : 1 / sliceDensity n w ≤ c₁⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_div, inv_le_iff_one_le_mul₀ hdens_pos]
      calc (1 : ℝ) = (c₁⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ)) * (c₁ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [mul_mul_mul_comm, inv_mul_cancel₀ hc₁.ne', ← Real.rpow_add hn_pos]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hdens_lb (by positivity)
    have h1 := Real.log_le_log (one_div_pos.mpr hdens_pos) hinv
    rw [Real.log_mul (inv_ne_zero hc₁.ne') (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos] at h1
    have hlog_ge : 1 ≤ Real.log (n : ℝ) := (Real.log_exp 1).symm ▸
      Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by exact_mod_cast hn))
    have h2 := (le_max_right 0 (Real.log c₁⁻¹)).trans
      (le_mul_of_one_le_right (le_max_left 0 _) hlog_ge)
    dsimp [K]; linarith
  have hsub_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hdiv_le : 2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ) ≤
      4 * K * Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ) :=
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      (by positivity) hsub_ge).trans_eq (by rw [Real.rpow_neg_one]; ring)
  have hsqrt_le : Real.sqrt (2 * Real.log (1 / sliceDensity n w) / ((n - 1 : ℕ) : ℝ)) ≤
      Real.sqrt (4 * K) * Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (Real.sqrt_le_sqrt hdiv_le).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((n : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num)
  exact (norm_sliceFourier_le_chang (by omega) hw t).trans ((mul_le_mul (hdens n hn w hw hwin).2
    hsqrt_le (Real.sqrt_nonneg _) (by positivity)).trans_eq (by
      rw [← show (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (-1 : ℝ) by
        rw [← Real.rpow_add hn_pos]; norm_num]; ring))

/-! ### 5. Joint Non-Vacuity Witnesses (`n = 5`, `w = 2`) -/

private lemma nat_cast_mem_hammingSlice_five_two (m : ℕ) (hm : m < 31) (hp : m.popcount = 2) :
    (m : ResidueRing 5) ∈ hammingSlice 5 2 := by
  rw [mem_hammingSlice_iff (by omega), hammingWeight_def]
  have hmod : modulus 5 = 31 := by rw [modulus_def]; norm_num
  have : NeZero (modulus 5) := ⟨modulus_ne_zero (by omega)⟩
  rw [ZMod.val_natCast_of_lt (hmod ▸ hm), hp]

/-- Joint non-vacuity witness at `n = 5`, `w = 2`: verifies non-degeneracy of the central
Hamming slice `S_2 ⊂ ℤ/31ℤ`, positive 3-fold representation count of `0`, and positive 2-fold
representation count of `13` (establishing `13 ∈ repSupport`). -/
theorem nonvacuity_hammingSlice_five_two :
    3 ≤ (5 : ℕ) ∧ 2 ∈ weightRange 5 ∧ |(2 : ℝ) - (5 : ℝ) / 2| ≤ 1 * Real.sqrt 5 ∧
    (hammingSlice 5 2).card = 10 ∧ 0 < (hammingSlice 5 2).card ∧
    (hammingSlice 5 2).card < modulus 5 ∧
    0 < repCount (fun _ : Fin 3 ↦ unitDilate (twoUnit (by omega : 1 ≤ 5)) (hammingSlice 5 2)) 0 ∧
    0 < repCount (fun _ : Fin 2 ↦ unitDilate (1 : (ResidueRing 5)ˣ) (hammingSlice 5 2)) 13 ∧
    (13 : ResidueRing 5) ∈
      repSupport (fun _ : Fin 2 ↦ unitDilate (1 : (ResidueRing 5)ˣ) (hammingSlice 5 2)) := by
  have hw : 2 ∈ weightRange 5 := by simp
  have hmod : modulus 5 = 31 := by rw [modulus_def]; norm_num
  have hs3 : (3 : ResidueRing 5) ∈ hammingSlice 5 2 := nat_cast_mem_hammingSlice_five_two 3
    (by norm_num) (by rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, Nat.popcount_two_mul_add_one]; simp)
  have hs10 : (10 : ResidueRing 5) ∈ hammingSlice 5 2 := nat_cast_mem_hammingSlice_five_two 10
    (by norm_num) (by rw [show (10 : ℕ) = 2 * (2 * (2 * 1) + 1) by rfl, Nat.popcount_two_mul,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul, Nat.popcount_one])
  have hs18 : (18 : ResidueRing 5) ∈ hammingSlice 5 2 := nat_cast_mem_hammingSlice_five_two 18
    (by norm_num) (by rw [show (18 : ℕ) = 2 * (2 * (2 * (2 * 1)) + 1) by rfl, Nat.popcount_two_mul,
      Nat.popcount_two_mul_add_one, Nat.popcount_two_mul, Nat.popcount_two_mul, Nat.popcount_one])
  have hwin : |(2 : ℝ) - (5 : ℝ) / 2| ≤ 1 * Real.sqrt 5 := by
    have : (1 : ℝ) ≤ Real.sqrt 5 := by simp [Real.le_sqrt]
    rw [one_mul, abs_le]; constructor <;> linarith
  have h3fold : 0 < repCount
      (fun _ : Fin 3 ↦ unitDilate (twoUnit (by omega : 1 ≤ 5)) (hammingSlice 5 2)) 0 := by
    rw [repCount_apply, Finset.card_pos]
    refine ⟨![(3 : ResidueRing 5), 10, 18], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
    · intro i; rw [unitDilate_two_hammingSlice hw]; fin_cases i <;> assumption
    · rw [Fin.sum_univ_three]; change (3 : ResidueRing 5) + 10 + 18 = 0
      exact (by norm_num : (3 : ResidueRing 5) + 10 + 18 = ((31 : ℕ) : ResidueRing 5)).trans
        ((congrArg (Nat.cast (R := ResidueRing 5)) hmod.symm).trans (ZMod.natCast_self _))
  have h2fold : 0 < repCount
      (fun _ : Fin 2 ↦ unitDilate (1 : (ResidueRing 5)ˣ) (hammingSlice 5 2)) 13 := by
    rw [repCount_apply, Finset.card_pos]
    refine ⟨![(3 : ResidueRing 5), 10], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
    · intro i; refine mem_unitDilate_iff.mpr ?_
      fin_cases i <;> [exact ⟨3, hs3, by simp⟩; exact ⟨10, hs10, by simp⟩]
    · rw [Fin.sum_univ_two]; norm_num
  have hcard : (hammingSlice 5 2).card = 10 := by rw [card_hammingSlice hw]; decide
  exact ⟨by omega, hw, hwin, hcard, by omega, by omega, h3fold, h2fold,
    (mem_repSupport_iff (by omega)).mpr h2fold⟩

end Papers.arxiv_2609_08056
