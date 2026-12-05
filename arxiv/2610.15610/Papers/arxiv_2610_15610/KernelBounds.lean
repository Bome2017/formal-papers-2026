module

public import Papers.arxiv_2610_15610.Defs

import PaperLib.Analysis.SpecialFunctions.HermiteAsymptotics.Muckenhoupt
import PaperLib.Analysis.SpecialFunctions.HermiteAsymptotics.ZeroValues
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Pointwise, Power-Kernel, and Block Hermite Function Bounds

This module formalizes the analytic kernel and block estimates for the $L^2(\mathbb{R})$-normalized
Hermite functions `TauCeti.hermiteFunction` (`h_k`), providing the uniform turning-point envelope,
asymptotics of the power kernels `K_{N,q}`, the dyadic block estimate, finite Hölder helpers, and
comparison sums for the standard maximum-bound scheme.

## Main declarations

* **Pointwise bounds and sup-norm asymptotics**:
  `Papers.arxiv_2610_15610.hermiteFunction_supNorm`,
  `Papers.arxiv_2610_15610.hermiteFunction_supNorm_def`,
  `Papers.arxiv_2610_15610.bddAbove_abs_hermiteFunction`,
  `Papers.arxiv_2610_15610.abs_hermiteFunction_le_supNorm`,
  `Papers.arxiv_2610_15610.hermiteFunction_supNorm_pos`,
  `Papers.arxiv_2610_15610.hermiteFunction_supNorm_asymp`,
  `Papers.arxiv_2610_15610.pointwise_hermite_estimates`.
* **Power kernel `K_{N,q}` and sharp asymptotics**:
  `Papers.arxiv_2610_15610.powerKernel`, `Papers.arxiv_2610_15610.powerKernel_def`,
  `Papers.arxiv_2610_15610.bddAbove_sum_rpow_hermiteFunction`,
  `Papers.arxiv_2610_15610.powerKernel_nonneg`,
  `Papers.arxiv_2610_15610.sum_rpow_hermiteFunction_le_powerKernel`,
  `Papers.arxiv_2610_15610.sum_rpow_hermiteFunction_at_zero_le_powerKernel`,
  `Papers.arxiv_2610_15610.powerKernel_mono`, `Papers.arxiv_2610_15610.powerKernel_asymp_sum`,
  `Papers.arxiv_2610_15610.powerKernel_asymp_gt_four`,
  `Papers.arxiv_2610_15610.powerKernel_asymp_eq_four`,
  `Papers.arxiv_2610_15610.powerKernel_asymp_lt_four`,
  `Papers.arxiv_2610_15610.powerKernel_asymp_cases`.
* **Block Hermite norm, finite sequence `ℓ^s` norm, and dyadic block estimate**:
  `Papers.arxiv_2610_15610.blockHermiteNorm`, `Papers.arxiv_2610_15610.blockHermiteNorm_def`,
  `Papers.arxiv_2610_15610.blockHermiteNorm_one`,
  `Papers.arxiv_2610_15610.blockHermiteNorm_of_one_lt`,
  `Papers.arxiv_2610_15610.blockHermiteNorm_nonneg`,
  `Papers.arxiv_2610_15610.blockHermiteNorm_mono`,
  `Papers.arxiv_2610_15610.finsetSeqLpNorm`,
  `Papers.arxiv_2610_15610.finsetSeqLpNorm_def`,
  `Papers.arxiv_2610_15610.finsetSeqLpNorm_top`,
  `Papers.arxiv_2610_15610.finsetSeqLpNorm_ne_top`,
  `Papers.arxiv_2610_15610.finsetSeqLpNorm_nonneg`,
  `Papers.arxiv_2610_15610.finsetSeqLpNorm_le_weightedWienerNorm`,
  `Papers.arxiv_2610_15610.finset_sum_abs_mul_hermiteFunction_le`,
  `Papers.arxiv_2610_15610.block_hermite_estimate`,
  `Papers.arxiv_2610_15610.subblock_hermite_estimate`.
* **Standard-scheme comparison sums**:
  `Papers.arxiv_2610_15610.sum_hermiteFunction_supNorm_asymp`,
  `Papers.arxiv_2610_15610.sum_block_hermiteFunction_supNorm_asymp`.

## Source correspondence

* `HerMin_20261011_en.tex` (`arXiv:2610.15610v1`):
  - Section 4.1, Lemma 4.1: `hermiteFunction_supNorm`,
    `hermiteFunction_supNorm_asymp`, `pointwise_hermite_estimates`.
  - Section 4.1, Theorem 4.2: `powerKernel`, `powerKernel_asymp_sum`,
    `powerKernel_asymp_gt_four`, `powerKernel_asymp_eq_four`, `powerKernel_asymp_lt_four`,
    `powerKernel_asymp_cases`.
  - Section 4.1, Lemma 4.3: `blockHermiteNorm`, `finsetSeqLpNorm`,
    `finset_sum_abs_mul_hermiteFunction_le`, `block_hermite_estimate`, `subblock_hermite_estimate`.
  - Section 4.2, Remark 4.8: `sum_hermiteFunction_supNorm_asymp`,
    `sum_block_hermiteFunction_supNorm_asymp`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_15610

/-! ### 1. Pointwise bounds and uniform sup-norms -/

/-- The uniform supremum norm `‖h_k‖_∞ = ⨆ x : ℝ, |h_k(x)|` of the `k`-th Hermite function. -/
def hermiteFunction_supNorm (k : ℕ) : ℝ :=
  ⨆ x : ℝ, |TauCeti.hermiteFunction k x|

/-- Definitional formula for `hermiteFunction_supNorm`. -/
theorem hermiteFunction_supNorm_def (k : ℕ) :
    hermiteFunction_supNorm k = ⨆ x : ℝ, |TauCeti.hermiteFunction k x| := rfl

/-- Boundedness above of `x ↦ |h_k(x)|` on `ℝ`. -/
theorem bddAbove_abs_hermiteFunction (k : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦ |TauCeti.hermiteFunction k x|) := by
  obtain ⟨_, _, h⟩ := Real.exists_ciSup_abs_hermiteFunction_ge
  exact (h k).1

/-- Pointwise bound `|h_k(x)| ≤ ‖h_k‖_∞`. -/
theorem abs_hermiteFunction_le_supNorm (k : ℕ) (x : ℝ) :
    |TauCeti.hermiteFunction k x| ≤ hermiteFunction_supNorm k := by
  rw [hermiteFunction_supNorm_def]
  exact le_ciSup (bddAbove_abs_hermiteFunction k) x

/-- Strict positivity `0 < ‖h_k‖_∞` of the supremum norm of every Hermite function. -/
theorem hermiteFunction_supNorm_pos (k : ℕ) : 0 < hermiteFunction_supNorm k := by
  obtain ⟨c, hc, h⟩ := Real.exists_ciSup_abs_hermiteFunction_ge
  rw [hermiteFunction_supNorm_def]
  have hpos : 0 < c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by positivity
  exact hpos.trans_le (h k).2

/-- Combined pointwise turning-point envelope, uniform `(k + 1)^{-1/12}` upper bound, and
matching supremum lower bound for `TauCeti.hermiteFunction`. -/
theorem pointwise_hermite_estimates :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      (∀ x : ℝ, ∀ k : ℕ,
        |TauCeti.hermiteFunction k x| ≤
          C * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) ∧
        |TauCeti.hermiteFunction k x| ≤ C * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ))) ∧
      (∀ k : ℕ,
        BddAbove (Set.range fun x : ℝ ↦ |TauCeti.hermiteFunction k x|) ∧
        c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ ⨆ x : ℝ, |TauCeti.hermiteFunction k x|) := by
  obtain ⟨C₁, hC₁, htp⟩ := Real.exists_abs_hermiteFunction_le_turningPoint
  obtain ⟨C₂, hC₂, hpow⟩ := Real.exists_abs_hermiteFunction_le_pow
  obtain ⟨c, hc, hlow⟩ := Real.exists_ciSup_abs_hermiteFunction_ge
  let C : ℝ := max C₁ (max C₂ c)
  have hcC : c ≤ C := (le_max_right C₂ c).trans (le_max_right C₁ _)
  refine ⟨c, C, hc, hcC, fun x k ↦ ⟨?_, ?_⟩, hlow⟩
  · refine (htp k x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · refine (hpow k x).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (by positivity) _)

/-- Exact asymptotic order `‖h_k‖_∞ ≍ (k + 1)^{-1/12}` of the Hermite function sup-norms. -/
theorem hermiteFunction_supNorm_asymp :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ k : ℕ,
      c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ hermiteFunction_supNorm k ∧
        hermiteFunction_supNorm k ≤ C * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
  obtain ⟨c, C, hc, hcC, hup, hlow⟩ := pointwise_hermite_estimates
  refine ⟨c, C, hc, hcC, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [hermiteFunction_supNorm_def]
    exact (hlow k).2
  · rw [hermiteFunction_supNorm_def]
    exact ciSup_le fun x ↦ (hup x k).2

/-! ### 2. Power kernel `K_{N,q}` and sharp asymptotics -/

/-- The Hermite power kernel `K_{N,q} = ⨆ x : ℝ, ∑ k = 0..N, |h_k(x)|^q`. -/
def powerKernel (N : ℕ) (q : ℝ) : ℝ :=
  ⨆ x : ℝ, ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q

/-- Definitional formula for `powerKernel`. -/
theorem powerKernel_def (N : ℕ) (q : ℝ) :
    powerKernel N q =
      ⨆ x : ℝ, ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q := rfl

/-- Boundedness above of `x ↦ ∑ k ∈ range (N + 1), |h_k(x)|^q` on `ℝ` for `0 ≤ q`. -/
theorem bddAbove_sum_rpow_hermiteFunction (N : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    BddAbove (Set.range fun x : ℝ ↦
      ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q) := by
  refine ⟨∑ k ∈ Finset.range (N + 1), hermiteFunction_supNorm k ^ q, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_hermiteFunction_le_supNorm k x) hq

/-- Nonnegativity of `powerKernel N q` for all `N : ℕ` and `q : ℝ`. -/
theorem powerKernel_nonneg (N : ℕ) (q : ℝ) : 0 ≤ powerKernel N q := by
  rw [powerKernel_def]
  exact Real.iSup_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- Pointwise bound `∑ k ≤ N, |h_k(x)|^q ≤ K_{N,q}` for `0 ≤ q`. -/
theorem sum_rpow_hermiteFunction_le_powerKernel (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q ≤ powerKernel N q := by
  rw [powerKernel_def]
  exact le_ciSup (bddAbove_sum_rpow_hermiteFunction N hq) x

/-- Origin lower bound `∑ k ≤ N, |h_k(0)|^q ≤ K_{N,q}` for `0 ≤ q`. -/
theorem sum_rpow_hermiteFunction_at_zero_le_powerKernel (N : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k 0| ^ q ≤ powerKernel N q :=
  sum_rpow_hermiteFunction_le_powerKernel N hq 0

/-- Monotonicity of `powerKernel N q` in `N` for `0 ≤ q`. -/
theorem powerKernel_mono {M N : ℕ} (hMN : M ≤ N) {q : ℝ} (hq : 0 ≤ q) :
    powerKernel M q ≤ powerKernel N q := by
  rw [powerKernel_def]
  refine ciSup_le fun x ↦ ?_
  calc
    ∑ k ∈ Finset.range (M + 1), |TauCeti.hermiteFunction k x| ^ q
      ≤ ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hMN 1))
          fun k _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    _ ≤ powerKernel N q := sum_rpow_hermiteFunction_le_powerKernel N hq x

private lemma Ico_succ_right_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma sum_range_add_one_eq_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), f (i + 1) = ∑ j ∈ Finset.Icc 1 (N + 1), f j := by
  rw [← Ico_succ_right_eq_Icc, ← Finset.sum_Ico_add' f 0 (N + 1) 1, Nat.Ico_zero_eq_range]

private lemma sum_Icc_two_mul_eq_sum_range (M : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 (2 * M), f j = ∑ r ∈ Finset.range M, (f (2 * r + 1) + f (2 * r + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (2 * (M + 1)) =
        insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : 2 * M + 1 ∉ Finset.Icc 1 (2 * M) := by simp
    have hmem2 : 2 * M + 2 ∉ insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by simp
    rw [hIcc, Finset.sum_insert hmem2, Finset.sum_insert hmem1, ih, Finset.sum_range_succ]
    ring

private lemma sum_Icc_rpow_le_two_mul_sum_range (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-p) ≤
      2 * ∑ r ∈ Finset.range (N / 2 + 1), ((r : ℝ) + 1) ^ (-p) := by
  have hsub : Finset.Icc 1 (N + 1) ⊆ Finset.Icc 1 (2 * (N / 2 + 1)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  have hle1 : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-p) ≤
      ∑ j ∈ Finset.Icc 1 (2 * (N / 2 + 1)), (j : ℝ) ^ (-p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [sum_Icc_two_mul_eq_sum_range] at hle1
  have hle2 : ∑ r ∈ Finset.range (N / 2 + 1),
        (((2 * r + 1 : ℕ) : ℝ) ^ (-p) + ((2 * r + 2 : ℕ) : ℝ) ^ (-p)) ≤
      ∑ r ∈ Finset.range (N / 2 + 1), (2 * ((r : ℝ) + 1) ^ (-p)) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h1 : ((2 * r + 1 : ℕ) : ℝ) ^ (-p) ≤ ((r : ℝ) + 1) ^ (-p) := by
      refine Real.rpow_le_rpow_of_nonpos hr1 ?_ (neg_nonpos.mpr hp)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have h2 : ((2 * r + 2 : ℕ) : ℝ) ^ (-p) ≤ ((r : ℝ) + 1) ^ (-p) := by
      refine Real.rpow_le_rpow_of_nonpos hr1 ?_ (neg_nonpos.mpr hp)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    linarith
  rw [← Finset.mul_sum] at hle2
  exact hle1.trans hle2

/-- Sum equivalence `K_{N,q} ≍ ∑_{j=1}^{N+1} j^{-q/4}` for all `1 ≤ q`. -/
theorem powerKernel_asymp_sum {q : ℝ} (hq : 1 ≤ q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ,
      c * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) ≤ powerKernel N q ∧
        powerKernel N q ≤ C * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  obtain ⟨_, C₀, _, _, hpt, _⟩ := pointwise_hermite_estimates
  have hC₀ : 0 < C₀ := by
    have h0 := (hpt 0 0).2
    have hpos : 0 < C₀ * ((0 : ℕ) + 1 : ℝ) ^ (-(1 / 12 : ℝ)) := by
      linarith [Real.hermiteFunction_zero_abs_pos, h0]
    simpa using hpos
  let c : ℝ := Real.pi ^ (-q / 2) / 2
  let C : ℝ := max (C₀ ^ q) c
  have hc_pos : 0 < c := by positivity
  refine ⟨c, C, hc_pos, le_max_right _ _, fun N ↦ ⟨?_, ?_⟩⟩
  · have h_even : ∑ r ∈ Finset.range (N / 2 + 1), |TauCeti.hermiteFunction (2 * r) 0| ^ q ≤
        ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k 0| ^ q := by
      have himg : (Finset.range (N / 2 + 1)).image (fun r ↦ 2 * r) ⊆ Finset.range (N + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
        simp only [Finset.mem_range] at hr ⊢
        omega
      have hinj : Set.InjOn (fun r : ℕ ↦ 2 * r) ↑(Finset.range (N / 2 + 1)) := by
        intro r₁ _ r₂ _ h
        dsimp only at h
        omega
      calc
        ∑ r ∈ Finset.range (N / 2 + 1), |TauCeti.hermiteFunction (2 * r) 0| ^ q
          = ∑ k ∈ (Finset.range (N / 2 + 1)).image (fun r ↦ 2 * r),
              |TauCeti.hermiteFunction k 0| ^ q :=
              (Finset.sum_image (f := fun k : ℕ ↦ |TauCeti.hermiteFunction k 0| ^ q) hinj).symm
        _ ≤ ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k 0| ^ q :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun k _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    have h_wallis :
        Real.pi ^ (-q / 2) * ∑ r ∈ Finset.range (N / 2 + 1), ((r : ℝ) + 1) ^ (-q / 4) ≤
          ∑ r ∈ Finset.range (N / 2 + 1), |TauCeti.hermiteFunction (2 * r) 0| ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h1 := Real.le_abs_hermiteFunction_two_mul_zero r
      have hr_pos : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
      have h2 : ((r : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ ((r : ℝ) + 1 / 2) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hr_pos (by linarith) (by norm_num)
      have h3 : Real.pi ^ (-(1 / 2 : ℝ)) * ((r : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤
          |TauCeti.hermiteFunction (2 * r) 0| :=
        (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg Real.pi_pos.le _)).trans h1
      have hpow := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg (by positivity) _)) h3 hq0
      rw [Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul (by positivity)] at hpow
      have he1 : -(1 / 2 : ℝ) * q = -q / 2 := by ring
      have he2 : -(1 / 4 : ℝ) * q = -q / 4 := by ring
      rwa [he1, he2] at hpow
    have hIcc := sum_Icc_rpow_le_two_mul_sum_range N (p := q / 4) (by positivity)
    have hneg : -(q / 4) = -q / 4 := by ring
    simp_rw [hneg] at hIcc
    calc
      c * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4)
        = (Real.pi ^ (-q / 2) / 2) * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := rfl
      _ ≤ (Real.pi ^ (-q / 2) / 2) *
            (2 * ∑ r ∈ Finset.range (N / 2 + 1), ((r : ℝ) + 1) ^ (-q / 4)) :=
          mul_le_mul_of_nonneg_left hIcc (by positivity)
      _ = Real.pi ^ (-q / 2) * ∑ r ∈ Finset.range (N / 2 + 1), ((r : ℝ) + 1) ^ (-q / 4) := by ring
      _ ≤ ∑ r ∈ Finset.range (N / 2 + 1), |TauCeti.hermiteFunction (2 * r) 0| ^ q := h_wallis
      _ ≤ ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k 0| ^ q := h_even
      _ ≤ powerKernel N q := sum_rpow_hermiteFunction_at_zero_le_powerKernel N hq0
  · rw [powerKernel_def]
    refine ciSup_le fun x ↦ ?_
    have h_term : ∀ k : ℕ, |TauCeti.hermiteFunction k x| ^ q ≤
        C₀ ^ q * (1 + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-q / 4) := fun k ↦ by
      have hk_lam : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
      have hA_pos : (0 : ℝ) < 1 + |x ^ 2 - (2 * (k : ℝ) + 1)| := by positivity
      have hbase : ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^
            (-(1 / 4 : ℝ)) ≤
          (1 + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hA_pos (by linarith) (by norm_num)
      have hle : |TauCeti.hermiteFunction k x| ≤
          C₀ * (1 + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) :=
        (hpt x k).1.trans (mul_le_mul_of_nonneg_left hbase hC₀.le)
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hq0
      rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hA_pos.le _),
        ← Real.rpow_mul hA_pos.le, show -(1 / 4 : ℝ) * q = -q / 4 by ring] at hpow
      exact hpow
    have hsum1 : ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q ≤
        C₀ ^ q * ∑ k ∈ Finset.range (N + 1), (1 + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-q / 4) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ h_term k
    have hrearr := Finset.sum_rpow_add_abs_sq_sub_odd_le (Finset.range (N + 1)) x (A := 1)
      one_pos (q := q / 4) (by positivity)
    rw [Finset.card_range] at hrearr
    have hrew : ∑ j ∈ Finset.range (N + 1), (1 + (j : ℝ)) ^ (-(q / 4)) =
        ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := by
      have hfun : (fun i : ℕ ↦ (1 + (i : ℝ)) ^ (-(q / 4))) =
          fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ)) ^ (-q / 4) := by
        ext i; push_cast; ring_nf
      rw [hfun]
      exact sum_range_add_one_eq_sum_Icc N fun j ↦ (j : ℝ) ^ (-q / 4)
    rw [hrew] at hrearr
    calc
      ∑ k ∈ Finset.range (N + 1), |TauCeti.hermiteFunction k x| ^ q
        ≤ C₀ ^ q * ∑ k ∈ Finset.range (N + 1),
            (1 + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(q / 4)) := by
          simpa only [show -(q / 4) = -q / 4 by ring] using hsum1
      _ ≤ C₀ ^ q * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) :=
          mul_le_mul_of_nonneg_left hrearr (by positivity)
      _ ≤ C * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma antitoneOn_rpow_neg {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ici 1) := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (neg_nonpos.mpr hp)

private lemma sum_Icc_rpow_le_one_add_integral (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-p) ≤
      1 + ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-p) := by
  have hIcc : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : 1 ∉ Finset.Icc 2 (N + 1) := by simp
  rw [hIcc, Finset.sum_insert hmem, Nat.cast_one, Real.one_rpow]
  have hIco : ∑ j ∈ Finset.Icc 2 (N + 1), (j : ℝ) ^ (-p) =
      ∑ i ∈ Finset.Ico 1 (N + 1), ((i + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [← Ico_succ_right_eq_Icc,
      ← Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ) ^ (-p)) 1 (N + 1) 1]
  rw [hIco]
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p))
      (Set.Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) := by
    refine (antitoneOn_rpow_neg hp).mono ?_
    rw [Nat.cast_one]
    exact Set.Icc_subset_Ici_self
  have hint := hanti.sum_le_integral_Ico (Nat.le_add_left 1 N)
  rw [Nat.cast_one] at hint
  linarith

private lemma integral_le_sum_Icc_rpow (N : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ x in ((1 : ℕ) : ℝ)..((N + 2 : ℕ) : ℝ), x ^ (-p) ≤
      ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-p) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p))
      (Set.Icc ((1 : ℕ) : ℝ) ((N + 2 : ℕ) : ℝ)) := by
    refine (antitoneOn_rpow_neg hp).mono ?_
    rw [Nat.cast_one]
    exact Set.Icc_subset_Ici_self
  have hint := hanti.integral_le_sum_Ico (by omega : 1 ≤ N + 2)
  rwa [Ico_succ_right_eq_Icc] at hint

private lemma zero_notMem_uIcc_one_nat (M : ℕ) (hM : 1 ≤ M) :
    (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (M : ℝ) := by
  have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [Set.uIcc_of_le h1M]
  intro h
  linarith [h.1]

/-- Power-kernel bound `K_{N,q} ≍ 1` for `q > 4`. -/
theorem powerKernel_asymp_gt_four {q : ℝ} (hq : 4 < q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ, c ≤ powerKernel N q ∧ powerKernel N q ≤ C := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hsum⟩ := powerKernel_asymp_sum (by linarith : 1 ≤ q)
  have hq4 : 0 < q / 4 - 1 := by linarith
  let K : ℝ := 1 + (q / 4 - 1)⁻¹
  have hK : 1 ≤ K := by dsimp [K]; linarith [inv_pos.mpr hq4]
  have hc₀C₀K : c₀ ≤ C₀ * K := by nlinarith
  refine ⟨c₀, C₀ * K, hc₀, hc₀C₀K, fun N ↦ ⟨?_, ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := by
      have hmem : 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 N⟩
      have hterm := Finset.single_le_sum (f := fun j : ℕ ↦ (j : ℝ) ^ (-q / 4))
        (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hmem
      simpa using hterm
    calc
      c₀ = c₀ * 1 := (mul_one c₀).symm
      _ ≤ c₀ * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) :=
          mul_le_mul_of_nonneg_left h1 hc₀.le
      _ ≤ powerKernel N q := (hsum N).1
  · have hint_bd : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) ≤ K := by
      have hle := sum_Icc_rpow_le_one_add_integral N (p := q / 4) (by linarith)
      rw [Nat.cast_one] at hle
      have hne : -q / 4 ≠ -1 := by linarith
      have hint : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-q / 4) =
          (((N + 1 : ℕ) : ℝ) ^ (-q / 4 + 1) - 1 ^ (-q / 4 + 1)) / (-q / 4 + 1) :=
        integral_rpow (Or.inr ⟨hne, zero_notMem_uIcc_one_nat (N + 1) (by omega)⟩)
      rw [Real.one_rpow] at hint
      have hint_le : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-q / 4) ≤ (q / 4 - 1)⁻¹ := by
        rw [hint]
        have heq : ((((N + 1 : ℕ) : ℝ) ^ (-q / 4 + 1) - 1) / (-q / 4 + 1)) =
            (1 - ((N + 1 : ℕ) : ℝ) ^ (-q / 4 + 1)) / (q / 4 - 1) := by
          have : -q / 4 + 1 = -(q / 4 - 1) := by ring
          rw [this, div_neg]; ring
        rw [heq, inv_eq_one_div]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (N + 1)) (-q / 4 + 1)]) hq4.le
      calc
        ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4)
          = ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(q / 4)) := by simp [neg_div]
        _ ≤ 1 + ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-(q / 4)) := hle
        _ = 1 + ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-q / 4) := by simp [neg_div]
        _ ≤ 1 + (q / 4 - 1)⁻¹ := by linarith
    exact (hsum N).2.trans (mul_le_mul_of_nonneg_left hint_bd (hc₀.le.trans hc₀C₀))

/-- Power-kernel bound `K_{N,4} ≍ log (2 + N)` at the critical exponent `q = 4`. -/
theorem powerKernel_asymp_eq_four :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ,
      c * Real.log (2 + (N : ℝ)) ≤ powerKernel N 4 ∧
        powerKernel N 4 ≤ C * Real.log (2 + (N : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hsum⟩ := powerKernel_asymp_sum (q := 4) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := (Real.log 2)⁻¹ + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [inv_pos.mpr hlog2]
  have hc₀C₀K : c₀ ≤ C₀ * K := by nlinarith
  refine ⟨c₀, C₀ * K, hc₀, hc₀C₀K, fun N ↦ ⟨?_, ?_⟩⟩
  · have hint_low := integral_le_sum_Icc_rpow N (p := 1) zero_le_one
    rw [Nat.cast_one] at hint_low
    have hint_eq : ∫ x in (1 : ℝ)..((N + 2 : ℕ) : ℝ), x ^ (-1 : ℝ) = Real.log (2 + (N : ℝ)) := by
      have hcongr : ∫ x in (1 : ℝ)..((N + 2 : ℕ) : ℝ), x ^ (-1 : ℝ) =
          ∫ x in (1 : ℝ)..((N + 2 : ℕ) : ℝ), x⁻¹ :=
        intervalIntegral.integral_congr fun x _ ↦ Real.rpow_neg_one x
      rw [hcongr, integral_inv (zero_notMem_uIcc_one_nat (N + 2) (by omega)), div_one]
      push_cast; ring_nf
    have hpow_eq : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(4 : ℝ) / 4) =
        ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ by norm_num
    calc
      c₀ * Real.log (2 + (N : ℝ))
        = c₀ * ∫ x in (1 : ℝ)..((N + 2 : ℕ) : ℝ), x ^ (-1 : ℝ) := by rw [hint_eq]
      _ ≤ c₀ * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left hint_low hc₀.le
      _ = c₀ * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(4 : ℝ) / 4) := by rw [hpow_eq]
      _ ≤ powerKernel N 4 := (hsum N).1
  · have hle := sum_Icc_rpow_le_one_add_integral N (p := 1) zero_le_one
    rw [Nat.cast_one] at hle
    have hint_eq : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-1 : ℝ) = Real.log ((N : ℝ) + 1) := by
      have hcongr : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-1 : ℝ) =
          ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x⁻¹ :=
        intervalIntegral.integral_congr fun x _ ↦ Real.rpow_neg_one x
      rw [hcongr, integral_inv (zero_notMem_uIcc_one_nat (N + 1) (by omega)), div_one]
      push_cast; rfl
    have hlog_le : Real.log ((N : ℝ) + 1) ≤ Real.log (2 + (N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2_le : Real.log 2 ≤ Real.log (2 + (N : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) := by
      calc
        1 = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
        _ ≤ (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2_le (inv_pos.mpr hlog2).le
    have hsum_le : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(4 : ℝ) / 4) ≤
        K * Real.log (2 + (N : ℝ)) := by
      have hpow_eq : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(4 : ℝ) / 4) =
          ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ by norm_num
      rw [hpow_eq]
      calc
        ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-1 : ℝ)
          ≤ 1 + Real.log ((N : ℝ) + 1) := by linarith [hle, hint_eq]
        _ ≤ (Real.log 2)⁻¹ * Real.log (2 + (N : ℝ)) + Real.log (2 + (N : ℝ)) :=
            add_le_add h1_le hlog_le
        _ = K * Real.log (2 + (N : ℝ)) := by dsimp [K]; ring
    calc
      powerKernel N 4
        ≤ C₀ * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(4 : ℝ) / 4) := (hsum N).2
      _ ≤ C₀ * (K * Real.log (2 + (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (hc₀.le.trans hc₀C₀)
      _ = (C₀ * K) * Real.log (2 + (N : ℝ)) := by ring

/-- Power-kernel bound `K_{N,q} ≍ (N + 1)^{1 - q / 4}` for `1 ≤ q < 4`. -/
theorem powerKernel_asymp_lt_four {q : ℝ} (hq1 : 1 ≤ q) (hq4 : q < 4) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ,
      c * ((N : ℝ) + 1) ^ (1 - q / 4) ≤ powerKernel N q ∧
        powerKernel N q ≤ C * ((N : ℝ) + 1) ^ (1 - q / 4) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hsum⟩ := powerKernel_asymp_sum hq1
  have hα : 0 < 1 - q / 4 := by linarith
  have htwo_lt : (2 : ℝ) ^ (-(1 - q / 4)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hα)
  let c₁ : ℝ := min 1 ((1 - (2 : ℝ) ^ (-(1 - q / 4))) / (1 - q / 4))
  let K : ℝ := (1 - q / 4)⁻¹
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (div_pos (sub_pos.mpr htwo_lt) hα)
  have hc₁_le_one : c₁ ≤ 1 := min_le_left _ _
  have hK : 1 ≤ K := (one_le_inv₀ hα).mpr (by linarith)
  refine ⟨c₀ * c₁, C₀ * K, mul_pos hc₀ hc₁_pos,
    mul_le_mul hc₀C₀ (hc₁_le_one.trans hK) hc₁_pos.le (hc₀.le.trans hc₀C₀), fun N ↦ ⟨?_, ?_⟩⟩
  · have h_low : c₁ * ((N : ℝ) + 1) ^ (1 - q / 4) ≤
        ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one,
          Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
        exact hc₁_le_one
      · have hint_low := integral_le_sum_Icc_rpow N (p := q / 4) (by linarith)
        rw [Nat.cast_one] at hint_low
        have hne : -q / 4 ≠ -1 := by linarith
        have hint_eq : ∫ x in (1 : ℝ)..((N + 2 : ℕ) : ℝ), x ^ (-q / 4) =
            (((N + 2 : ℕ) : ℝ) ^ (1 - q / 4) - 1) / (1 - q / 4) := by
          rw [integral_rpow
            (Or.inr ⟨hne, zero_notMem_uIcc_one_nat (N + 2) (by omega)⟩), Real.one_rpow]
          ring_nf
        have hN2 : ((N : ℝ) + 1) ^ (1 - q / 4) ≤ ((N + 2 : ℕ) : ℝ) ^ (1 - q / 4) := by
          refine Real.rpow_le_rpow (by positivity) ?_ hα.le
          push_cast; linarith
        have h2N : (2 : ℝ) ≤ (N : ℝ) + 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 - q / 4)) * ((N : ℝ) + 1) ^ (1 - q / 4) := by
          have hpow := Real.rpow_le_rpow (by norm_num) h2N hα.le
          have hinv : (2 : ℝ) ^ (-(1 - q / 4)) * (2 : ℝ) ^ (1 - q / 4) = 1 := by
            rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
          calc
            1 = (2 : ℝ) ^ (-(1 - q / 4)) * (2 : ℝ) ^ (1 - q / 4) := hinv.symm
            _ ≤ (2 : ℝ) ^ (-(1 - q / 4)) * ((N : ℝ) + 1) ^ (1 - q / 4) :=
                mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two _)
        have hfrac : (1 - (2 : ℝ) ^ (-(1 - q / 4))) / (1 - q / 4) * ((N : ℝ) + 1) ^ (1 - q / 4) ≤
            (((N + 2 : ℕ) : ℝ) ^ (1 - q / 4) - 1) / (1 - q / 4) := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hα.le
          linarith [show (1 - (2 : ℝ) ^ (-(1 - q / 4))) * ((N : ℝ) + 1) ^ (1 - q / 4) ≤
            ((N : ℝ) + 1) ^ (1 - q / 4) - 1 by linarith]
        calc
          c₁ * ((N : ℝ) + 1) ^ (1 - q / 4)
            ≤ (1 - (2 : ℝ) ^ (-(1 - q / 4))) / (1 - q / 4) * ((N : ℝ) + 1) ^ (1 - q / 4) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (((N + 2 : ℕ) : ℝ) ^ (1 - q / 4) - 1) / (1 - q / 4) := hfrac
          _ = ∫ x in (1 : ℝ)..((N + 2 : ℕ) : ℝ), x ^ (-q / 4) := hint_eq.symm
          _ ≤ ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := by
              simpa [neg_div] using hint_low
    calc
      (c₀ * c₁) * ((N : ℝ) + 1) ^ (1 - q / 4)
        = c₀ * (c₁ * ((N : ℝ) + 1) ^ (1 - q / 4)) := by ring
      _ ≤ c₀ * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) :=
          mul_le_mul_of_nonneg_left h_low hc₀.le
      _ ≤ powerKernel N q := (hsum N).1
  · have hle := sum_Icc_rpow_le_one_add_integral N (p := q / 4) (by linarith)
    rw [Nat.cast_one] at hle
    have hne : -q / 4 ≠ -1 := by linarith
    have hint_eq : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-q / 4) =
        (((N : ℝ) + 1) ^ (1 - q / 4) - 1) / (1 - q / 4) := by
      rw [integral_rpow
        (Or.inr ⟨hne, zero_notMem_uIcc_one_nat (N + 1) (by omega)⟩), Real.one_rpow]
      push_cast; ring_nf
    push_cast at hle
    have hsum_le : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) ≤
        K * ((N : ℝ) + 1) ^ (1 - q / 4) := by
      have h1_le : 1 ≤ K := hK
      calc
        ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4)
          = ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-(q / 4)) := by simp [neg_div]
        _ ≤ 1 + ∫ x in (1 : ℝ)..((N : ℝ) + 1), x ^ (-(q / 4)) := hle
        _ = 1 + ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-q / 4) := by
            push_cast; simp [neg_div]
        _ = 1 + (((N : ℝ) + 1) ^ (1 - q / 4) - 1) / (1 - q / 4) := by rw [hint_eq]
        _ = K * ((N : ℝ) + 1) ^ (1 - q / 4) + (1 - K) := by dsimp [K]; ring
        _ ≤ K * ((N : ℝ) + 1) ^ (1 - q / 4) := by linarith
    calc
      powerKernel N q
        ≤ C₀ * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 4) := (hsum N).2
      _ ≤ C₀ * (K * ((N : ℝ) + 1) ^ (1 - q / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (hc₀.le.trans hc₀C₀)
      _ = (C₀ * K) * ((N : ℝ) + 1) ^ (1 - q / 4) := by ring

/-- Unified piecewise asymptotics of the power kernel `K_{N,q}` for all `1 ≤ q`. -/
theorem powerKernel_asymp_cases {q : ℝ} (hq : 1 ≤ q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ,
      (4 < q → c ≤ powerKernel N q ∧ powerKernel N q ≤ C) ∧
      (q = 4 → c * Real.log (2 + (N : ℝ)) ≤ powerKernel N q ∧
        powerKernel N q ≤ C * Real.log (2 + (N : ℝ))) ∧
      (q < 4 → c * ((N : ℝ) + 1) ^ (1 - q / 4) ≤ powerKernel N q ∧
        powerKernel N q ≤ C * ((N : ℝ) + 1) ^ (1 - q / 4)) := by
  rcases lt_trichotomy q 4 with hq4 | rfl | hq4
  · obtain ⟨c, C, hc, hcC, h⟩ := powerKernel_asymp_lt_four hq hq4
    exact ⟨c, C, hc, hcC, fun N ↦ ⟨fun hgt ↦ absurd hgt (not_lt_of_ge hq4.le),
      fun heq ↦ absurd heq hq4.ne, fun _ ↦ h N⟩⟩
  · obtain ⟨c, C, hc, hcC, h⟩ := powerKernel_asymp_eq_four
    exact ⟨c, C, hc, hcC, fun N ↦ ⟨fun hgt ↦ absurd hgt (lt_irrefl 4),
      fun _ ↦ h N, fun hlt ↦ absurd hlt (lt_irrefl 4)⟩⟩
  · obtain ⟨c, C, hc, hcC, h⟩ := powerKernel_asymp_gt_four hq4
    exact ⟨c, C, hc, hcC, fun N ↦ ⟨fun _ ↦ h N,
      fun heq ↦ absurd heq hq4.ne', fun hlt ↦ absurd hlt (not_lt_of_ge hq4.le)⟩⟩

/-! ### 3. Block Hermite norm, finite Hölder inequality, and dyadic block estimate -/

/-- The `ℓ^{s'}` block norm of the Hermite functions `(h_k(x))_{k ∈ S}` for `1 ≤ s ≤ ∞`:
`sup_{k ∈ S} |h_k(x)|` when `s = 1`, and `(∑ k ∈ S, |h_k(x)|^{s'})^{1/s'}` for `s > 1`. -/
def blockHermiteNorm (s : ℝ≥0∞) (S : Finset ℕ) (x : ℝ) : ℝ :=
  by classical
    exact if s = 1 then ((S.sup fun k ↦ ‖TauCeti.hermiteFunction k x‖₊ : ℝ≥0) : ℝ)
    else (∑ k ∈ S, |TauCeti.hermiteFunction k x| ^ (ENNReal.conjExponent s).toReal) ^
      (1 / (ENNReal.conjExponent s).toReal)

/-- Definitional formula for `blockHermiteNorm`. -/
theorem blockHermiteNorm_def (s : ℝ≥0∞) (S : Finset ℕ) (x : ℝ) :
    blockHermiteNorm s S x =
      by classical
        exact if s = 1 then ((S.sup fun k ↦ ‖TauCeti.hermiteFunction k x‖₊ : ℝ≥0) : ℝ)
        else (∑ k ∈ S, |TauCeti.hermiteFunction k x| ^ (ENNReal.conjExponent s).toReal) ^
          (1 / (ENNReal.conjExponent s).toReal) := rfl

/-- Evaluation of `blockHermiteNorm` at `s = 1`. -/
@[simp]
theorem blockHermiteNorm_one (S : Finset ℕ) (x : ℝ) :
    blockHermiteNorm 1 S x = ((S.sup fun k ↦ ‖TauCeti.hermiteFunction k x‖₊ : ℝ≥0) : ℝ) := by
  classical rw [blockHermiteNorm_def, ite_eq_left rfl]

/-- Evaluation of `blockHermiteNorm` for `1 < s`. -/
theorem blockHermiteNorm_of_one_lt {s : ℝ≥0∞} (hs : 1 < s) (S : Finset ℕ) (x : ℝ) :
    blockHermiteNorm s S x =
      (∑ k ∈ S, |TauCeti.hermiteFunction k x| ^ (ENNReal.conjExponent s).toReal) ^
        (1 / (ENNReal.conjExponent s).toReal) := by
  classical rw [blockHermiteNorm_def, ite_eq_right]; exact fun h ↦ (hs.ne' h).elim

/-- Nonnegativity of `blockHermiteNorm`. -/
theorem blockHermiteNorm_nonneg (s : ℝ≥0∞) (S : Finset ℕ) (x : ℝ) :
    0 ≤ blockHermiteNorm s S x := by
  classical
  rw [blockHermiteNorm_def]
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact Real.rpow_nonneg
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Monotonicity of `blockHermiteNorm s S x` with respect to set inclusion `S₁ ⊆ S₂`. -/
theorem blockHermiteNorm_mono {s : ℝ≥0∞} {S₁ S₂ : Finset ℕ} (hS : S₁ ⊆ S₂) {x : ℝ} :
    blockHermiteNorm s S₁ x ≤ blockHermiteNorm s S₂ x := by
  classical
  rw [blockHermiteNorm_def, blockHermiteNorm_def]
  split_ifs
  · exact NNReal.coe_le_coe.mpr (Finset.sup_mono hS)
  · set q : ℝ := (ENNReal.conjExponent s).toReal
    rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    · have hq_pos : 0 < q := lt_of_le_of_ne ENNReal.toReal_nonneg hq.symm
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) q) ?_
        (one_div_nonneg.mpr hq_pos.le)
      exact Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- Finite-block `ℓ^s` norm of a sequence `c : ℕ → ℝ` over `S : Finset ℕ`. -/
def finsetSeqLpNorm (s : ℝ≥0∞) (S : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  by classical
    exact if s = ⊤ then ((S.sup fun k ↦ ‖c k‖₊ : ℝ≥0) : ℝ)
    else (∑ k ∈ S, |c k| ^ s.toReal) ^ (1 / s.toReal)

/-- Definitional formula for `finsetSeqLpNorm`. -/
theorem finsetSeqLpNorm_def (s : ℝ≥0∞) (S : Finset ℕ) (c : ℕ → ℝ) :
    finsetSeqLpNorm s S c =
      by classical
        exact if s = ⊤ then ((S.sup fun k ↦ ‖c k‖₊ : ℝ≥0) : ℝ)
        else (∑ k ∈ S, |c k| ^ s.toReal) ^ (1 / s.toReal) := rfl

/-- Evaluation of `finsetSeqLpNorm` at `s = ⊤`. -/
@[simp]
theorem finsetSeqLpNorm_top (S : Finset ℕ) (c : ℕ → ℝ) :
    finsetSeqLpNorm ⊤ S c = ((S.sup fun k ↦ ‖c k‖₊ : ℝ≥0) : ℝ) := by
  classical rw [finsetSeqLpNorm_def, ite_eq_left rfl]

/-- Evaluation of `finsetSeqLpNorm` for `s ≠ ⊤`. -/
theorem finsetSeqLpNorm_ne_top {s : ℝ≥0∞} (hs : s ≠ ⊤) (S : Finset ℕ) (c : ℕ → ℝ) :
    finsetSeqLpNorm s S c = (∑ k ∈ S, |c k| ^ s.toReal) ^ (1 / s.toReal) := by
  classical rw [finsetSeqLpNorm_def, ite_eq_right]; exact fun h ↦ (hs h).elim

/-- Nonnegativity of `finsetSeqLpNorm`. -/
theorem finsetSeqLpNorm_nonneg (s : ℝ≥0∞) (S : Finset ℕ) (c : ℕ → ℝ) :
    0 ≤ finsetSeqLpNorm s S c := by
  classical
  rw [finsetSeqLpNorm_def]
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

private lemma abs_hermiteCoeff_le_weightedWienerNorm_div {μ : ℝ} (hμ : 0 ≤ μ) {M : ℕ}
    (hM : 1 ≤ M) {k : ℕ} (hk : M ≤ k) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    |hermiteCoeff f k| ≤ (M : ℝ) ^ (-μ) * (polyWeight μ k * |hermiteCoeff f k|) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM_eq : (M : ℝ) ^ μ = polyWeight μ M := (polyWeight_eq_of_pos μ hM).symm
  have hw_le : (M : ℝ) ^ μ ≤ polyWeight μ k := hM_eq ▸ polyWeight_mono hμ hk
  have hmul : (M : ℝ) ^ (-μ) * (M : ℝ) ^ μ = 1 := by
    rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
  have hprod : 1 ≤ (M : ℝ) ^ (-μ) * polyWeight μ k := by
    calc
      1 = (M : ℝ) ^ (-μ) * (M : ℝ) ^ μ := hmul.symm
      _ ≤ (M : ℝ) ^ (-μ) * polyWeight μ k :=
          mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg hM_pos.le _)
  calc
    |hermiteCoeff f k|
      = 1 * |hermiteCoeff f k| := (one_mul _).symm
    _ ≤ ((M : ℝ) ^ (-μ) * polyWeight μ k) * |hermiteCoeff f k| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    _ = (M : ℝ) ^ (-μ) * (polyWeight μ k * |hermiteCoeff f k|) := mul_assoc _ _ _

/-- Tail block bound for Fourier--Hermite coefficients in terms of `weightedWienerNorm`:
if `1 ≤ s`, `0 ≤ μ`, `1 ≤ M`, and `∀ k ∈ S, M ≤ k`, then
`finsetSeqLpNorm s S (hermiteCoeff f) ≤ M^{-μ} * ‖f‖_{s,μ}`. -/
theorem finsetSeqLpNorm_le_weightedWienerNorm {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ : 0 ≤ μ)
    {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ} (hS : ∀ k ∈ S, M ≤ k)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f) :
    finsetSeqLpNorm s S (hermiteCoeff f) ≤ (M : ℝ) ^ (-μ) * weightedWienerNorm s μ f := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) ^ (-μ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrhs_nn : 0 ≤ (M : ℝ) ^ (-μ) * weightedWienerNorm s μ f :=
    mul_nonneg hM_nn (weightedWienerNorm_nonneg s μ f)
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · rw [finsetSeqLpNorm_top, ← Real.coe_toNNReal _ hrhs_nn, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro k hk
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hrhs_nn]
    change |hermiteCoeff f k| ≤ (M : ℝ) ^ (-μ) * weightedWienerNorm ⊤ μ f
    calc
      |hermiteCoeff f k|
        ≤ (M : ℝ) ^ (-μ) * (polyWeight μ k * |hermiteCoeff f k|) :=
          abs_hermiteCoeff_le_weightedWienerNorm_div hμ hM (hS k hk) f
      _ ≤ (M : ℝ) ^ (-μ) * weightedWienerNorm ⊤ μ f :=
          mul_le_mul_of_nonneg_left
            (norm_mul_hermiteCoeff_le_weightedWienerNorm ENNReal.top_ne_zero hf k) hM_nn
  · have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
    rw [finsetSeqLpNorm_ne_top hs_top]
    have hsum : ∑ k ∈ S, |hermiteCoeff f k| ^ s.toReal ≤
        ((M : ℝ) ^ (-μ)) ^ s.toReal *
          ∑' k : ℕ, (polyWeight μ k * |hermiteCoeff f k|) ^ s.toReal := by
      calc
        ∑ k ∈ S, |hermiteCoeff f k| ^ s.toReal
          ≤ ∑ k ∈ S, ((M : ℝ) ^ (-μ) * (polyWeight μ k * |hermiteCoeff f k|)) ^ s.toReal := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              exact Real.rpow_le_rpow (abs_nonneg _)
                (abs_hermiteCoeff_le_weightedWienerNorm_div hμ hM (hS k hk) f) hs_pos.le
        _ = ((M : ℝ) ^ (-μ)) ^ s.toReal *
              ∑ k ∈ S, (polyWeight μ k * |hermiteCoeff f k|) ^ s.toReal := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              exact Real.mul_rpow hM_nn (mul_nonneg (polyWeight_pos μ k).le (abs_nonneg _))
        _ ≤ ((M : ℝ) ^ (-μ)) ^ s.toReal *
              ∑' k : ℕ, (polyWeight μ k * |hermiteCoeff f k|) ^ s.toReal := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM_nn _)
              exact ((memWeightedWienerSpace_iff_summable hs_pos).mp hf).sum_le_tsum S
                fun k _ ↦ Real.rpow_nonneg (mul_nonneg (polyWeight_pos μ k).le (abs_nonneg _)) _
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum
      (one_div_nonneg.mpr hs_pos.le)
    have htsum_nn : 0 ≤ ∑' k : ℕ, (polyWeight μ k * |hermiteCoeff f k|) ^ s.toReal :=
      tsum_nonneg fun k ↦ Real.rpow_nonneg (mul_nonneg (polyWeight_pos μ k).le (abs_nonneg _)) _
    rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) htsum_nn, ← Real.rpow_mul hM_nn,
      mul_one_div_cancel hs_pos.ne', Real.rpow_one,
      ← weightedWienerNorm_eq_tsum_rpow hs_pos hf] at hpow
    exact hpow

/-- Finite Hölder inequality for Hermite expansions: for `1 ≤ s`,
`∑ k ∈ S, |c k * h_k(x)| ≤ finsetSeqLpNorm s S c * blockHermiteNorm s S x`. -/
theorem finset_sum_abs_mul_hermiteFunction_le {s : ℝ≥0∞} (hs : 1 ≤ s) (S : Finset ℕ)
    (c : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ S, |c k * TauCeti.hermiteFunction k x| ≤
      finsetSeqLpNorm s S c * blockHermiteNorm s S x := by
  simp_rw [abs_mul]
  rcases eq_or_lt_of_le hs with rfl | hs_gt
  · rw [finsetSeqLpNorm_ne_top ENNReal.one_ne_top, blockHermiteNorm_one, ENNReal.toReal_one,
      div_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : ‖TauCeti.hermiteFunction k x‖₊ ≤
        S.sup (fun j ↦ ‖TauCeti.hermiteFunction j x‖₊) :=
      Finset.le_sup (f := fun j ↦ ‖TauCeti.hermiteFunction j x‖₊) hk
    simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle
  · rcases eq_or_ne s ⊤ with rfl | hs_top
    · have hq1 : ENNReal.conjExponent ⊤ = 1 :=
        ENNReal.HolderConjugate.top_one.conjExponent_eq
      rw [finsetSeqLpNorm_top, blockHermiteNorm_of_one_lt hs_gt, hq1, ENNReal.toReal_one, div_one,
        Real.rpow_one, Finset.mul_sum]
      simp_rw [Real.rpow_one]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hle : ‖c k‖₊ ≤ S.sup (fun j ↦ ‖c j‖₊) :=
        Finset.le_sup (f := fun j ↦ ‖c j‖₊) hk
      simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle
    · rw [finsetSeqLpNorm_ne_top hs_top, blockHermiteNorm_of_one_lt hs_gt]
      have hconj_enn : s.HolderConjugate (ENNReal.conjExponent s) :=
        ENNReal.HolderConjugate.conjExponent hs
      have hs_toReal : 1 < s.toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hs_top).mpr hs_gt
      have hconj : s.toReal.HolderConjugate (ENNReal.conjExponent s).toReal :=
        hconj_enn.toReal hs_toReal
      exact Real.inner_le_Lp_mul_Lq_of_nonneg S hconj (fun k _ ↦ abs_nonneg (c k))
        fun k _ ↦ abs_nonneg (TauCeti.hermiteFunction k x)

private lemma conjExponent_ne_top_of_one_lt {s : ℝ≥0∞} (hs : 1 < s) :
    ENNReal.conjExponent s ≠ ⊤ := by
  rw [ENNReal.conjExponent]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hs).ne'⟩

private lemma sum_range_shift_le_rpow_add_integral (A : ℝ) (hA : 1 ≤ A) (M : ℕ) (hM : 1 ≤ M)
    {p : ℝ} (hp : 0 ≤ p) :
    ∑ j ∈ Finset.range M, (A + (j : ℝ)) ^ (-p) ≤
      A ^ (-p) + ∫ x in A..(A + (M : ℝ)), x ^ (-p) := by
  have hM1 : M = M - 1 + 1 := (Nat.sub_add_cancel hM).symm
  have hsplit : ∑ j ∈ Finset.range M, (A + (j : ℝ)) ^ (-p) =
      (∑ j ∈ Finset.range (M - 1), (A + ((j + 1 : ℕ) : ℝ)) ^ (-p)) + A ^ (-p) := by
    conv_lhs => rw [hM1, Finset.sum_range_succ']
    simp
  rw [hsplit]
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Icc A (A + ((M - 1 : ℕ) : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by linarith) hx.1) hxy (neg_nonpos.mpr hp)
  have hint1 := hanti.sum_le_integral (a := M - 1)
  have hcast : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
  have hint_pos : 0 ≤ ∫ x in (A + ((M - 1 : ℕ) : ℝ))..(A + (M : ℝ)), x ^ (-p) :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
      Real.rpow_nonneg (by linarith [hx.1]) _
  have hint_add : (∫ x in A..(A + ((M - 1 : ℕ) : ℝ)), x ^ (-p)) +
      (∫ x in (A + ((M - 1 : ℕ) : ℝ))..(A + (M : ℝ)), x ^ (-p)) =
      ∫ x in A..(A + (M : ℝ)), x ^ (-p) := by
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (by linarith [hx.1]))
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (by linarith [hx.1]))
  linarith

private lemma zero_notMem_uIcc_shift (A : ℝ) (hA : 0 < A) {M : ℕ} :
    (0 : ℝ) ∉ Set.uIcc A (A + (M : ℝ)) := by
  rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M])]
  intro h
  linarith [h.1]

private lemma block_hermite_sum_rpow_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hpt : ∀ x : ℝ, ∀ k : ℕ,
      |TauCeti.hermiteFunction k x| ≤
        C₀ * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)))
    {q : ℝ} (hq_pos : 0 < q) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q ≤
      C₀ ^ q * (((M : ℝ) ^ (1 / 3 : ℝ)) ^ (-q / 4) +
        ∫ t in ((M : ℝ) ^ (1 / 3 : ℝ))..(((M : ℝ) ^ (1 / 3 : ℝ)) + (M : ℝ)), t ^ (-q / 4)) := by
  let A : ℝ := (M : ℝ) ^ (1 / 3 : ℝ)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow hM_ge1 (by norm_num)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hterm : ∀ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q ≤
      C₀ ^ q * (A + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-q / 4) := fun k hk ↦ by
    have hk_ge : M ≤ k := (Finset.mem_Ico.mp hk).1
    have hM_le : (M : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ 2 * k + 1)
    have hA_le : A ≤ (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
    have hbase : ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^
          (-(1 / 4 : ℝ)) ≤
        (A + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hle : |TauCeti.hermiteFunction k x| ≤
        C₀ * (A + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) :=
      (hpt x k).trans (mul_le_mul_of_nonneg_left hbase hC₀.le)
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hq_pos.le
    rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), show -(1 / 4 : ℝ) * q = -q / 4 by ring] at hpow
    exact hpow
  have hsum1 : ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q ≤
      C₀ ^ q * ∑ k ∈ Finset.Ico M (2 * M), (A + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-q / 4) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hrearr := Finset.sum_rpow_add_abs_sq_sub_odd_le (Finset.Ico M (2 * M)) x hA_pos
    (q := q / 4) (by positivity)
  rw [Nat.card_Ico, show 2 * M - M = M by omega] at hrearr
  have hint := sum_range_shift_le_rpow_add_integral A hA_ge1 M hM (p := q / 4) (by positivity)
  have hneg : -(q / 4) = -q / 4 := by ring
  simp_rw [hneg] at hrearr hint
  exact hsum1.trans (mul_le_mul_of_nonneg_left (hrearr.trans hint) (by positivity))

private lemma block_hermite_estimate_one {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hpow : ∀ x : ℝ, ∀ k : ℕ,
      |TauCeti.hermiteFunction k x| ≤ C₀ * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ))) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ x : ℝ,
      blockHermiteNorm 1 (Finset.Ico M (2 * M)) x ≤ C * (M : ℝ) ^ barAExp 1 * logFactor 1 M := by
  have h1_lt_43 : (1 : ℝ≥0∞) < 4 / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num
  have hbar : barAExp 1 = -(1 / 12 : ℝ) := by
    rw [barAExp_eq_bExp zero_lt_one h1_lt_43.le, bExp_def]
    norm_num
  refine ⟨C₀, hC₀, fun {M} hM x ↦ ?_⟩
  have hlog : logFactor 1 M = 1 := logFactor_of_ne h1_lt_43.ne M
  rw [blockHermiteNorm_one, hbar, hlog, mul_one]
  have hbd_nn : 0 ≤ C₀ * (M : ℝ) ^ (-(1 / 12 : ℝ)) :=
    mul_nonneg hC₀.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← Real.coe_toNNReal _ hbd_nn, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro k hk
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hbd_nn]
  change |TauCeti.hermiteFunction k x| ≤ C₀ * (M : ℝ) ^ (-(1 / 12 : ℝ))
  have hkM : (M : ℝ) ≤ (k : ℝ) + 1 := by
    have hk_ge : M ≤ k := (Finset.mem_Ico.mp hk).1
    exact_mod_cast (by omega : M ≤ k + 1)
  have hrpow : ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 12 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hM) hkM (by norm_num)
  exact (hpow x k).trans (mul_le_mul_of_nonneg_left hrpow hC₀.le)

private lemma block_hermite_estimate_lt {s : ℝ≥0∞} (hs1 : 1 < s) (hs43 : s < 4 / 3)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hpt : ∀ x : ℝ, ∀ k : ℕ,
      |TauCeti.hermiteFunction k x| ≤
        C₀ * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ))) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ x : ℝ,
      blockHermiteNorm s (Finset.Ico M (2 * M)) x ≤ C * (M : ℝ) ^ barAExp s * logFactor s M := by
  have hconj_enn := ENNReal.HolderConjugate.conjExponent hs1.le
  let q : ℝ := (ENNReal.conjExponent s).toReal
  have hq_pos : 0 < q :=
    ENNReal.toReal_pos hconj_enn.symm.ne_zero (conjExponent_ne_top_of_one_lt hs1)
  have hqa : q * aExp s = 1 - q / 4 := toReal_conjExponent_mul_aExp hs1
  have hqb : q * bExp s = (4 - q) / 12 := toReal_conjExponent_mul_bExp hs1
  have ha_neg : aExp s < 0 := aExp_neg (zero_lt_one.trans hs1) hs43
  have hq4 : 4 < q := by nlinarith
  have hq4_pos : 0 < q / 4 - 1 := by linarith
  let K : ℝ := 1 + (q / 4 - 1)⁻¹
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀ * K ^ (1 / q), mul_pos hC₀ (Real.rpow_pos_of_pos hK_pos _), fun {M} hM x ↦ ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by positivity
  let A : ℝ := (M : ℝ) ^ (1 / 3 : ℝ)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hM_pos _
  have hne : -q / 4 ≠ -1 := by linarith
  have hint_eq : ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) =
      (A ^ (1 - q / 4) - (A + (M : ℝ)) ^ (1 - q / 4)) / (q / 4 - 1) := by
    rw [integral_rpow (Or.inr ⟨hne, zero_notMem_uIcc_shift A hA_pos⟩)]
    have heq : -q / 4 + 1 = -(q / 4 - 1) := by ring
    rw [heq, div_neg]
    ring_nf
  have hint_le : ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) ≤ (q / 4 - 1)⁻¹ * A ^ (1 - q / 4) := by
    rw [hint_eq, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ A + (M : ℝ)) (1 - q / 4)]) hq4_pos.le
  have hA1 : A ^ (-q / 4) = (M : ℝ) ^ (-q / 12) := by
    dsimp [A]; rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
  have hA2 : A ^ (1 - q / 4) = (M : ℝ) ^ ((4 - q) / 12) := by
    dsimp [A]; rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
  have hA1_le : A ^ (-q / 4) ≤ (M : ℝ) ^ ((4 - q) / 12) := by
    rw [hA1]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  have hsum_le : ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q ≤
      C₀ ^ q * K * (M : ℝ) ^ ((4 - q) / 12) := by
    calc
      ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q
        ≤ C₀ ^ q * (A ^ (-q / 4) + ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4)) :=
          block_hermite_sum_rpow_le hC₀ hpt hq_pos hM x
      _ ≤ C₀ ^ q * ((M : ℝ) ^ ((4 - q) / 12) + (q / 4 - 1)⁻¹ * (M : ℝ) ^ ((4 - q) / 12)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hA1_le ?_) (by positivity)
          rwa [hA2] at hint_le
      _ = C₀ ^ q * K * (M : ℝ) ^ ((4 - q) / 12) := by dsimp [K]; ring
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
    (one_div_nonneg.mpr hq_pos.le)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
    Real.mul_rpow (by positivity) hK_pos.le,
    ← Real.rpow_mul hC₀.le, ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq_pos.ne',
    Real.rpow_one] at hpow
  have hexp_eq : (4 - q) / 12 * (1 / q) = barAExp s := by
    rw [barAExp_eq_bExp (zero_lt_one.trans hs1) hs43.le, ← hqb]
    field_simp [hq_pos.ne']
  rw [blockHermiteNorm_of_one_lt hs1, logFactor_of_ne hs43.ne M, mul_one]
  change (∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q) ^ (1 / q) ≤
    C₀ * K ^ (1 / q) * (M : ℝ) ^ barAExp s
  rwa [← hexp_eq]

private lemma block_hermite_estimate_four_thirds {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hpt : ∀ x : ℝ, ∀ k : ℕ,
      |TauCeti.hermiteFunction k x| ≤
        C₀ * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ))) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ x : ℝ,
      blockHermiteNorm (4 / 3 : ℝ≥0∞) (Finset.Ico M (2 * M)) x ≤
        C * (M : ℝ) ^ barAExp (4 / 3 : ℝ≥0∞) * logFactor (4 / 3 : ℝ≥0∞) M := by
  have hs1 : (1 : ℝ≥0∞) < 4 / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num
  have hconj_enn := ENNReal.HolderConjugate.conjExponent hs1.le
  let q : ℝ := (ENNReal.conjExponent (4 / 3 : ℝ≥0∞)).toReal
  have hq_pos : 0 < q :=
    ENNReal.toReal_pos hconj_enn.symm.ne_zero (conjExponent_ne_top_of_one_lt hs1)
  have hqa : q * aExp (4 / 3 : ℝ≥0∞) = 1 - q / 4 := toReal_conjExponent_mul_aExp hs1
  have hq4 : q = 4 := by
    have ha0 : aExp (4 / 3 : ℝ≥0∞) = 0 := aExp_four_thirds
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := (Real.log 2)⁻¹ + 2
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀ * K ^ (1 / 4 : ℝ), mul_pos hC₀ (Real.rpow_pos_of_pos hK_pos _), fun {M} hM x ↦ ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let A : ℝ := (M : ℝ) ^ (1 / 3 : ℝ)
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow hM_ge1 (by norm_num)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hA_le_M : A ≤ (M : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hint_eq : ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) = Real.log ((A + (M : ℝ)) / A) := by
    have hcongr : ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) = ∫ t in A..(A + (M : ℝ)), t⁻¹ :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [hq4, show -(4 : ℝ) / 4 = -1 by norm_num]; exact Real.rpow_neg_one t
    rw [hcongr, integral_inv (zero_notMem_uIcc_shift A hA_pos)]
  have hlog_bd : Real.log ((A + (M : ℝ)) / A) ≤ 2 * Real.log (2 + (M : ℝ)) := by
    have harg1 : (A + (M : ℝ)) / A ≤ A + (M : ℝ) := div_le_self (by positivity) hA_ge1
    have harg2 : A + (M : ℝ) ≤ (2 + (M : ℝ)) ^ 2 := by nlinarith [hA_le_M, hM_ge1]
    calc
      Real.log ((A + (M : ℝ)) / A)
        ≤ Real.log ((2 + (M : ℝ)) ^ 2) :=
          Real.log_le_log (div_pos (by positivity) hA_pos) (harg1.trans harg2)
      _ = 2 * Real.log (2 + (M : ℝ)) := by rw [Real.log_pow]; norm_num
  have hlog2_le : Real.log 2 ≤ Real.log (2 + (M : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hA_inv : A ^ (-q / 4) ≤ (Real.log 2)⁻¹ * Real.log (2 + (M : ℝ)) := by
    have hA_le1 : A ^ (-q / 4) ≤ 1 := by
      rw [hq4, show -(4 : ℝ) / 4 = -1 by norm_num, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hA_ge1
    calc
      A ^ (-q / 4) ≤ 1 := hA_le1
      _ = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ (Real.log 2)⁻¹ * Real.log (2 + (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2_le (inv_pos.mpr hlog2).le
  have hsum_le : ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q ≤
      C₀ ^ (4 : ℝ) * K * Real.log (2 + (M : ℝ)) := by
    have h1 : A ^ (-q / 4) + ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) ≤
        K * Real.log (2 + (M : ℝ)) := by
      rw [hint_eq]
      calc
        A ^ (-q / 4) + Real.log ((A + (M : ℝ)) / A)
          ≤ (Real.log 2)⁻¹ * Real.log (2 + (M : ℝ)) + 2 * Real.log (2 + (M : ℝ)) :=
            add_le_add hA_inv hlog_bd
        _ = K * Real.log (2 + (M : ℝ)) := by dsimp [K]; ring
    calc
      ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q
        ≤ C₀ ^ q * (A ^ (-q / 4) + ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4)) :=
          block_hermite_sum_rpow_le hC₀ hpt hq_pos hM x
      _ ≤ C₀ ^ q * (K * Real.log (2 + (M : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C₀ ^ (4 : ℝ) * K * Real.log (2 + (M : ℝ)) := by rw [hq4]; ring
  have hlog_nn : 0 ≤ Real.log (2 + (M : ℝ)) := (Real.log_pos (by linarith)).le
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by positivity) hlog_nn, Real.mul_rpow (by positivity) hK_pos.le,
    ← Real.rpow_mul hC₀.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  rw [blockHermiteNorm_of_one_lt hs1, barAExp_four_thirds, Real.rpow_zero, mul_one,
    logFactor_four_thirds]
  simpa only [q, hq4] using hpow

private lemma block_hermite_estimate_gt {s : ℝ≥0∞} (hs43 : (4 / 3 : ℝ≥0∞) < s)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hpt : ∀ x : ℝ, ∀ k : ℕ,
      |TauCeti.hermiteFunction k x| ≤
        C₀ * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ))) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ x : ℝ,
      blockHermiteNorm s (Finset.Ico M (2 * M)) x ≤ C * (M : ℝ) ^ barAExp s * logFactor s M := by
  have h1_lt_43 : (1 : ℝ≥0∞) < 4 / 3 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    norm_num
  have hs1 : 1 < s := h1_lt_43.trans hs43
  have hconj_enn := ENNReal.HolderConjugate.conjExponent hs1.le
  let q : ℝ := (ENNReal.conjExponent s).toReal
  have hq_pos : 0 < q :=
    ENNReal.toReal_pos hconj_enn.symm.ne_zero (conjExponent_ne_top_of_one_lt hs1)
  have hqa : q * aExp s = 1 - q / 4 := toReal_conjExponent_mul_aExp hs1
  have ha_pos : 0 < aExp s := aExp_pos hs43
  have h1q4 : 0 < 1 - q / 4 := by nlinarith
  let K : ℝ := 1 + (2 : ℝ) ^ (1 - q / 4) / (1 - q / 4)
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀ * K ^ (1 / q), mul_pos hC₀ (Real.rpow_pos_of_pos hK_pos _), fun {M} hM x ↦ ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by positivity
  let A : ℝ := (M : ℝ) ^ (1 / 3 : ℝ)
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow hM_ge1 (by norm_num)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hA_le_M : A ≤ (M : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hne : -q / 4 ≠ -1 := by linarith
  have hint_eq : ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) =
      ((A + (M : ℝ)) ^ (1 - q / 4) - A ^ (1 - q / 4)) / (1 - q / 4) := by
    rw [integral_rpow (Or.inr ⟨hne, zero_notMem_uIcc_shift A hA_pos⟩)]
    ring_nf
  have hint_le : ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4) ≤
      (2 : ℝ) ^ (1 - q / 4) / (1 - q / 4) * (M : ℝ) ^ (1 - q / 4) := by
    rw [hint_eq, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h1q4.le
    have hAM : (A + (M : ℝ)) ^ (1 - q / 4) ≤ (2 * (M : ℝ)) ^ (1 - q / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith) h1q4.le
    rw [Real.mul_rpow zero_le_two hM_pos.le] at hAM
    linarith [Real.rpow_nonneg hA_pos.le (1 - q / 4)]
  have hA1_le : A ^ (-q / 4) ≤ (M : ℝ) ^ (1 - q / 4) := by
    have h1 : A ^ (-q / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA_ge1 (by linarith)
    have h2 : 1 ≤ (M : ℝ) ^ (1 - q / 4) := Real.one_le_rpow hM_ge1 h1q4.le
    exact h1.trans h2
  have hsum_le : ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q ≤
      C₀ ^ q * K * (M : ℝ) ^ (1 - q / 4) := by
    calc
      ∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q
        ≤ C₀ ^ q * (A ^ (-q / 4) + ∫ t in A..(A + (M : ℝ)), t ^ (-q / 4)) :=
          block_hermite_sum_rpow_le hC₀ hpt hq_pos hM x
      _ ≤ C₀ ^ q * ((M : ℝ) ^ (1 - q / 4) +
            (2 : ℝ) ^ (1 - q / 4) / (1 - q / 4) * (M : ℝ) ^ (1 - q / 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add hA1_le hint_le) (by positivity)
      _ = C₀ ^ q * K * (M : ℝ) ^ (1 - q / 4) := by dsimp [K]; ring
  have hpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
    (one_div_nonneg.mpr hq_pos.le)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
    Real.mul_rpow (by positivity) hK_pos.le,
    ← Real.rpow_mul hC₀.le, ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq_pos.ne',
    Real.rpow_one] at hpow
  have hexp_eq : (1 - q / 4) * (1 / q) = barAExp s := by
    rw [barAExp_eq_aExp hs43.le, ← hqa]
    field_simp [hq_pos.ne']
  rw [blockHermiteNorm_of_one_lt hs1, logFactor_of_ne hs43.ne' M, mul_one]
  change (∑ k ∈ Finset.Ico M (2 * M), |TauCeti.hermiteFunction k x| ^ q) ^ (1 / q) ≤
    C₀ * K ^ (1 / q) * (M : ℝ) ^ barAExp s
  rwa [← hexp_eq]

/-- **Block estimate (Lemma 4.3)**: for `1 ≤ s ≤ ∞`, `M ≥ 1`, and `x ∈ ℝ`,
`blockHermiteNorm s (Finset.Ico M (2 * M)) x ≤ C * M ^ barAExp s * logFactor s M`. -/
theorem block_hermite_estimate {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ x : ℝ,
      blockHermiteNorm s (Finset.Ico M (2 * M)) x ≤ C * (M : ℝ) ^ barAExp s * logFactor s M := by
  obtain ⟨_, C₀, _, _, hpt, _⟩ := pointwise_hermite_estimates
  have hC₀ : 0 < C₀ := by
    have h0 := (hpt 0 0).2
    have hpos : 0 < C₀ * ((0 : ℕ) + 1 : ℝ) ^ (-(1 / 12 : ℝ)) := by
      linarith [Real.hermiteFunction_zero_abs_pos, h0]
    simpa using hpos
  rcases eq_or_lt_of_le hs with rfl | hs_gt
  · exact block_hermite_estimate_one hC₀ fun x k ↦ (hpt x k).2
  · rcases lt_trichotomy s (4 / 3 : ℝ≥0∞) with hs_lt | rfl | hs_gt43
    · exact block_hermite_estimate_lt hs_gt hs_lt hC₀ fun x k ↦ (hpt x k).1
    · exact block_hermite_estimate_four_thirds hC₀ fun x k ↦ (hpt x k).1
    · exact block_hermite_estimate_gt hs_gt43 hC₀ fun x k ↦ (hpt x k).1

/-- Subblock estimate for any `S ⊆ Finset.Ico M (2 * M)` when `1 ≤ s ≤ ∞` and `M ≥ 1`. -/
theorem subblock_hermite_estimate {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ {S : Finset ℕ}, S ⊆ Finset.Ico M (2 * M) → ∀ x : ℝ,
      blockHermiteNorm s S x ≤ C * (M : ℝ) ^ barAExp s * logFactor s M := by
  obtain ⟨C, hC, hblk⟩ := block_hermite_estimate hs
  exact ⟨C, hC, fun {M} hM {S} hS x ↦ (blockHermiteNorm_mono hS).trans (hblk hM x)⟩

/-! ### 4. Standard-scheme comparison sums (Remark 4.8) -/

/-- Standard-scheme comparison sum `∑_{k=0}^N ‖h_k‖_∞^q ≍ ∑_{j=1}^{N+1} j^{-q/12}` for `1 ≤ q`. -/
theorem sum_hermiteFunction_supNorm_asymp {q : ℝ} (hq : 1 ≤ q) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ,
      c * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 12) ≤
        (∑ k ∈ Finset.range (N + 1), hermiteFunction_supNorm k ^ q) ∧
        (∑ k ∈ Finset.range (N + 1), hermiteFunction_supNorm k ^ q) ≤
          C * ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 12) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hasymp⟩ := hermiteFunction_supNorm_asymp
  have hsum_rew : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-q / 12) =
      ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ^ (-q / 12) := fun N ↦ by
    have hfun : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-q / 12)) =
        fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)) ^ (-q / 12) := by
      ext k; push_cast; rfl
    rw [hfun]
    exact sum_range_add_one_eq_sum_Icc N fun j ↦ (j : ℝ) ^ (-q / 12)
  refine ⟨c₀ ^ q, C₀ ^ q, Real.rpow_pos_of_pos hc₀ q,
    Real.rpow_le_rpow hc₀.le hc₀C₀ hq0, fun N ↦ ⟨?_, ?_⟩⟩
  · rw [← hsum_rew N, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow := Real.rpow_le_rpow (mul_nonneg hc₀.le (Real.rpow_nonneg hk_pos.le _))
      (hasymp k).1 hq0
    rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le, show -(1 / 12 : ℝ) * q = -q / 12 by ring] at hpow
    exact hpow
  · rw [← hsum_rew N, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow := Real.rpow_le_rpow (hermiteFunction_supNorm_pos k).le (hasymp k).2 hq0
    rw [Real.mul_rpow (hc₀.le.trans hc₀C₀) (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le, show -(1 / 12 : ℝ) * q = -q / 12 by ring] at hpow
    exact hpow

/-- Block sum of Hermite sup-norms `∑_{k ∈ Ω} ‖h_k‖_∞ ≍ N^{11/12}` for `Ω ⊆ [N, 3N]` of size `N`.
-/
theorem sum_block_hermiteFunction_supNorm_asymp :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∀ Ω ⊆ Finset.Icc N (3 * N), Ω.card = N →
        c * (N : ℝ) ^ (11 / 12 : ℝ) ≤ (∑ k ∈ Ω, hermiteFunction_supNorm k) ∧
          (∑ k ∈ Ω, hermiteFunction_supNorm k) ≤ C * (N : ℝ) ^ (11 / 12 : ℝ) := by
  obtain ⟨c₀, C₀, hc₀, hc₀C₀, hasymp⟩ := hermiteFunction_supNorm_asymp
  let c : ℝ := c₀ * (4 : ℝ) ^ (-(1 / 12 : ℝ))
  have h4_le1 : (4 : ℝ) ^ (-(1 / 12 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcC : c ≤ C₀ := by
    calc
      c = c₀ * (4 : ℝ) ^ (-(1 / 12 : ℝ)) := rfl
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left h4_le1 hc₀.le
      _ = c₀ := mul_one c₀
      _ ≤ C₀ := hc₀C₀
  refine ⟨c, C₀, hc_pos, hcC, fun {N} hN Ω hΩ hcard ↦ ⟨?_, ?_⟩⟩
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hpow_mul : (N : ℝ) * (N : ℝ) ^ (-(1 / 12 : ℝ)) = (N : ℝ) ^ (11 / 12 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      norm_num
    calc
      c * (N : ℝ) ^ (11 / 12 : ℝ)
        = (N : ℝ) * (c * (N : ℝ) ^ (-(1 / 12 : ℝ))) := by rw [← hpow_mul]; ring
      _ = ∑ _k ∈ Ω, (c * (N : ℝ) ^ (-(1 / 12 : ℝ))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Ω, hermiteFunction_supNorm k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ 3 * N := (Finset.mem_Icc.mp (hΩ hk)).2
          have hk4 : (k : ℝ) + 1 ≤ 4 * (N : ℝ) := by
            have : k + 1 ≤ 4 * N := by omega
            exact_mod_cast this
          have hlow_rpow : (4 : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ (-(1 / 12 : ℝ)) ≤
              ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
            rw [← Real.mul_rpow (by norm_num) hN_pos.le]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hk4 (by norm_num)
          calc
            c * (N : ℝ) ^ (-(1 / 12 : ℝ))
              = c₀ * ((4 : ℝ) ^ (-(1 / 12 : ℝ)) * (N : ℝ) ^ (-(1 / 12 : ℝ))) := by
                dsimp [c]; ring
            _ ≤ c₀ * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlow_rpow hc₀.le
            _ ≤ hermiteFunction_supNorm k := (hasymp k).1
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hpow_mul : (N : ℝ) * (N : ℝ) ^ (-(1 / 12 : ℝ)) = (N : ℝ) ^ (11 / 12 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      norm_num
    calc
      ∑ k ∈ Ω, hermiteFunction_supNorm k
        ≤ ∑ _k ∈ Ω, (C₀ * (N : ℝ) ^ (-(1 / 12 : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_ge : N ≤ k := (Finset.mem_Icc.mp (hΩ hk)).1
          have hkN : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ k + 1)
          have hrpow : ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 12 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hN_pos hkN (by norm_num)
          exact (hasymp k).2.trans (mul_le_mul_of_nonneg_left hrpow (hc₀.le.trans hc₀C₀))
      _ = (N : ℝ) * (C₀ * (N : ℝ) ^ (-(1 / 12 : ℝ))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = C₀ * (N : ℝ) ^ (11 / 12 : ℝ) := by rw [← hpow_mul]; ring

end Papers.arxiv_2610_15610

end
