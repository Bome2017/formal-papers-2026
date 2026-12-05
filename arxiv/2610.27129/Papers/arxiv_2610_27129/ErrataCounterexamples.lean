module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27129.BranchingOperator
public import Papers.arxiv_2610_27129.DimensionMonotonicity
public import Papers.arxiv_2610_27129.GreenFunction
public import Papers.arxiv_2610_27129.NestedWalk
public import Papers.arxiv_2610_27129.StandardLaplacian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.PSeries

/-!
# Counterexamples to Source Discrepancies and Heavy-Tail Lattice Walk Witnesses

Constructs genuine intended-domain `IsLatticeRateMatrix` counterexamples for the three source
discrepancies recorded in `README.md#formalization-notes`, together with infinite-variance
and one-dimensional heavy-tail lattice walk witnesses:

1. `dyadicNestedWalk`: a finite-variance nested lattice-consistent walk with coordinate weights
   `a_d(±e_k) = 2^{-(k+1)}` and holding rate `a_d(0) = -2(1 - 2^{-d})`, proving `β_c(d) < 4` for
   every `d ≥ 1` so that `G_λ(d, 0) = β⁻¹` has a unique positive solution in every dimension
   `d ≥ 1` whenever `β ≥ 4` (no finite cutoff dimension `d(β)`).
2. `erratum2_not_increasingNestedConsistent_and_hasHeavyTail`: proof that increasing nested
   lattice consistency (`IsIncreasingNestedConsistent`) is incompatible with regular heavy-tail
   decay (`HasHeavyTail`) across adjacent dimensions `d` and `d + 1` whenever `α₁ < α₂ + 1`
   (in particular for any fixed exponent `α₁ = α₂`), together with `axisHeavyTailWalk`
   (`a_d(m e_k) = |m|^{-(1+α)}`) as a genuine infinite-variance nested lattice-consistent witness.
3. `heavyTailWalk1D`: the one-dimensional power-law walk `a_1(k) = |k|^{-(1+α)}` for
   `α ∈ (0, 2)`, proving `IsLatticeRateMatrix`, `HasHeavyTail` with constant `H ≡ 1`, transience
   `G_0(1, 0) < ∞` and `β_c > 0` at `α = 1 / 2 ∈ (0, 1)` (yielding `β > 0` with no positive
   solution to `G_λ(1, 0) = β⁻¹`), and recurrence at `α = 3 / 2 ∈ [1, 2)`.

## Main declarations

- `Papers.arxiv_2610_27129.dyadicNestedWalk`,
  `Papers.arxiv_2610_27129.criticalIntensity_dyadicNestedWalk_lt_four`,
  `Papers.arxiv_2610_27129.erratum1_dyadicNestedWalk_all_dim_solution`,
  `Papers.arxiv_2610_27129.erratum1_no_finite_cutoff_dyadicNestedWalk`: finite-variance
  nested counterexample with uniformly bounded critical intensities.
- `Papers.arxiv_2610_27129.erratum2_not_increasingNestedConsistent_and_hasHeavyTail`,
  `Papers.arxiv_2610_27129.axisHeavyTailWalk`,
  `Papers.arxiv_2610_27129.isLatticeRateMatrix_axisHeavyTailWalk`,
  `Papers.arxiv_2610_27129.hasInfiniteJumpVariance_axisHeavyTailWalk`,
  `Papers.arxiv_2610_27129.isNestedConsistent_axisHeavyTailWalk`: incompatibility of
  increasing nested consistency with regular heavy tails, and an axis-supported
  infinite-variance nested walk.
- `Papers.arxiv_2610_27129.heavyTailWalk1D`,
  `Papers.arxiv_2610_27129.hasHeavyTail_heavyTailWalk1D`,
  `Papers.arxiv_2610_27129.greenFunctionAtZero_heavyTailWalk1D_half_lt_top`,
  `Papers.arxiv_2610_27129.criticalIntensity_heavyTailWalk1D_half_pos`,
  `Papers.arxiv_2610_27129.erratum3_corollary_C2_counterexample`,
  `Papers.arxiv_2610_27129.heavyTailWalk1D_three_halves_all_beta`: transient (`α = 1 / 2`)
  and recurrent (`α = 3 / 2`) one-dimensional heavy-tail witnesses.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129`):
  - Theorem `\label{T:6}`: counterexample `dyadicNestedWalk` without a decay condition on
    `G_0(d, 0)` (Erratum 1).
  - Equations `\eqref{eq:multidim2}` and `\eqref{HT}`: joint incompatibility proved in
    `erratum2_not_increasingNestedConsistent_and_hasHeavyTail` (Erratum 2), with
    `axisHeavyTailWalk` witnessing infinite-variance nested walks.
  - Corollary `\label{C:2}`: counterexample on `[0, 1)` at `α = 1 / 2` in
    `erratum3_corollary_C2_counterexample` (Erratum 3), and recurrent witness at `α = 3 / 2`.

## Formalization Notes

Formalizes compiling counterexamples on genuine lattice rate matrices for all three source
discrepancies recorded in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27129

open Filter Set
open scoped Topology ENNReal BigOperators Real

/-! ### Dyadic Nested Walk Counterexample for Unconditioned Finite Cutoffs -/

section DyadicNestedWalk

private lemma sum_inv_two_pow_succ (d : ℕ) :
    ∑ k : Fin d, (2 : ℝ)⁻¹ ^ (k.1 + 1) = 1 - (2 : ℝ)⁻¹ ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

/-- The `d`-dimensional dyadic nested nearest-neighbor walk on `ℤ ^ d` with coordinate jump
rates `a_d(±e_k) = 2^{-(k+1)}` and holding rate `a_d(0) = -2 (1 - 2^{-d})`. -/
def dyadicNestedWalk (d : ℕ) : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
  nearestNeighborRate (fun k : Fin d ↦ (2 : ℝ)⁻¹ ^ (k.1 + 1))

/-- Explicit coordinate formula for `dyadicNestedWalk`. -/
theorem dyadicNestedWalk_def (d : ℕ) (x y : Fin d → ℤ) :
    dyadicNestedWalk d x y =
      (if y - x = 0 then -(2 * (1 - (2 : ℝ)⁻¹ ^ d)) else 0) +
        ∑ k : Fin d,
          ((if y - x = Pi.single k 1 then (2 : ℝ)⁻¹ ^ (k.1 + 1) else 0) +
            (if y - x = -Pi.single k 1 then (2 : ℝ)⁻¹ ^ (k.1 + 1) else 0)) := by
  rw [dyadicNestedWalk, nearestNeighborRate_def, sum_inv_two_pow_succ]

/-- Diagonal holding rate `a_d(0) = -2 (1 - 2^{-d})` of the dyadic nested walk. -/
theorem reducedRate_dyadicNestedWalk_zero (d : ℕ) :
    reducedRate (dyadicNestedWalk d) 0 = -(2 * (1 - (2 : ℝ)⁻¹ ^ d)) := by
  rw [dyadicNestedWalk, reducedRate_nearestNeighborRate_zero, sum_inv_two_pow_succ]

/-- The dyadic nested walk satisfies all lattice rate matrix axioms for `d ≥ 1`. -/
theorem isLatticeRateMatrix_dyadicNestedWalk {d : ℕ} (hd : 1 ≤ d) :
    IsLatticeRateMatrix (dyadicNestedWalk d) :=
  isLatticeRateMatrix_nearestNeighborRate hd fun _ ↦ by positivity

/-- The dyadic nested walk has finite jump variance in every dimension `d`. -/
theorem hasFiniteJumpVariance_dyadicNestedWalk (d : ℕ) :
    HasFiniteJumpVariance (dyadicNestedWalk d) :=
  hasFiniteJumpVariance_nearestNeighborRate _

/-- The family of dyadic nested walks is nested lattice-consistent across all dimensions. -/
theorem isNestedConsistent_dyadicNestedWalk :
    IsNestedConsistent dyadicNestedWalk :=
  isNestedConsistent_nearestNeighborRate
    (w := fun _ k ↦ (2 : ℝ)⁻¹ ^ (k.1 + 1)) fun _ _ ↦ rfl

/-- The critical intensity of `dyadicNestedWalk d` is strictly bounded above by `4` uniformly
in the dimension `d ≥ 1`. -/
theorem criticalIntensity_dyadicNestedWalk_lt_four {d : ℕ} (hd : 1 ≤ d) :
    criticalIntensity (dyadicNestedWalk d) < 4 := by
  have hle := criticalIntensity_le_two_mul_abs (isLatticeRateMatrix_dyadicNestedWalk hd)
  rw [reducedRate_dyadicNestedWalk_zero] at hle
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have habs : |-(2 * (1 - (2 : ℝ)⁻¹ ^ d))| = 2 * (1 - (2 : ℝ)⁻¹ ^ d) := by
    rw [abs_neg, abs_of_nonneg (by linarith)]
  rw [habs] at hle
  linarith

/-- For every branching intensity `β ≥ 4` and every dimension `d ≥ 1`, the Green's function
equation `G_λ(d, 0) = β⁻¹` for `dyadicNestedWalk d` admits a unique positive solution. -/
theorem erratum1_dyadicNestedWalk_all_dim_solution {β : ℝ} (hβ : 4 ≤ β)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃! lam : ℝ, 0 < lam ∧ greenFunctionZero (dyadicNestedWalk d) lam = β⁻¹ :=
  (existsUnique_greenFunctionZero_eq_inv_iff (isLatticeRateMatrix_dyadicNestedWalk hd)
    (by linarith)).mpr (lt_of_lt_of_le (criticalIntensity_dyadicNestedWalk_lt_four hd) hβ)

/-- For every `β ≥ 4`, there is no finite cutoff dimension `d_β` above which the supercriticality
equation `G_λ(d, 0) = β⁻¹` fails to admit a positive solution for `dyadicNestedWalk`. -/
theorem erratum1_no_finite_cutoff_dyadicNestedWalk {β : ℝ} (hβ : 4 ≤ β) :
    ¬ ∃ dβ : ℕ, 1 ≤ dβ ∧
      ∀ d > dβ, ¬ ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero (dyadicNestedWalk d) lam = β⁻¹ := by
  rintro ⟨dβ, _, hno⟩
  exact hno (dβ + 1) (Nat.lt_succ_self dβ)
    (erratum1_dyadicNestedWalk_all_dim_solution hβ (dβ + 1) (by omega)).exists

end DyadicNestedWalk

/-! ### Incompatibility of Nested Consistency with Regular Heavy Tails & Axis Heavy-Tail Walk -/

section HeavyTailIncompatibility

private lemma pi_single_ne_zero' {d : ℕ} (k : Fin d) {m : ℤ} (hm : m ≠ 0) :
    (Pi.single k m : Fin d → ℤ) ≠ 0 := by
  intro h
  exact hm (by simpa using congrFun h k)

/-- Increasing nested lattice consistency is incompatible with regular heavy-tail asymptotics
across adjacent dimensions `d` and `d + 1` whenever `α₁ < α₂ + 1` (in particular for any fixed
tail exponent `α₁ = α₂`). -/
theorem erratum2_not_increasingNestedConsistent_and_hasHeavyTail
    {d : ℕ} (hd : 1 ≤ d)
    {A : (k : ℕ) → (Fin k → ℤ) → (Fin k → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A)
    {α₁ α₂ : ℝ}
    {H₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    {H₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hHT1 : HasHeavyTail (A d) α₁ H₁)
    (hHT2 : HasHeavyTail (A (d + 1)) α₂ H₂)
    (hα : α₁ < α₂ + 1) : False := by
  let i₀ : Fin d := ⟨0, hd⟩
  let x : ℕ → (Fin d → ℤ) := fun n ↦ Pi.single i₀ (n + 1 : ℤ)
  let y : ℕ → (Fin (d + 1) → ℤ) := fun n ↦ Fin.snoc (α := fun _ ↦ ℤ) (x n) 0
  have hx_ne : ∀ n : ℕ, x n ≠ 0 := fun n ↦ pi_single_ne_zero' i₀ (by omega)
  have hy_ne : ∀ n : ℕ, y n ≠ 0 := fun n h ↦
    hx_ne n (funext fun i ↦ by simpa [y] using congrFun h i.castSucc)
  have hx_inj : Function.Injective x := fun m n h ↦ by
    have := congrFun h i₀; simp [x] at this; omega
  have hy_inj : Function.Injective y := fun m n h ↦ by
    have := congrFun h i₀.castSucc; simp [y, x] at this; omega
  have hx_norm : ∀ n : ℕ, ‖latticeEuclidean (x n)‖ = ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hsq : ‖latticeEuclidean (x n)‖ ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [latticeEuclidean_norm_sq, Finset.sum_eq_single i₀]
      · simp [x]
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    nlinarith [norm_nonneg (latticeEuclidean (x n)), Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hy_norm : ∀ n : ℕ, ‖latticeEuclidean (y n)‖ = ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hsq : ‖latticeEuclidean (y n)‖ ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [latticeEuclidean_norm_sq, Fin.sum_univ_castSucc]
      simp only [y, Fin.snoc_last, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Fin.snoc_castSucc]
      rw [Finset.sum_eq_single i₀]
      · simp [x]
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    nlinarith [norm_nonneg (latticeEuclidean (y n)), Nat.cast_nonneg (α := ℝ) (n + 1)]
  let u₁ := latticeUnitSphere (x 0) (hx_ne 0)
  let u₂ := latticeUnitSphere (y 0) (hy_ne 0)
  have hu₁ : ∀ n : ℕ, latticeUnitSphere (x n) (hx_ne n) = u₁ := fun n ↦ by
    apply Subtype.ext
    ext i
    change ‖latticeEuclidean (x n)‖⁻¹ * (x n i : ℝ) = ‖latticeEuclidean (x 0)‖⁻¹ * (x 0 i : ℝ)
    rw [hx_norm n, hx_norm 0]
    by_cases hi : i = i₀
    · subst hi
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [x, Pi.single_eq_same, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one, zero_add, inv_one, one_mul, Nat.cast_zero]
      exact inv_mul_cancel₀ hpos
    · simp [x, hi]
  have hu₂ : ∀ n : ℕ, latticeUnitSphere (y n) (hy_ne n) = u₂ := fun n ↦ by
    apply Subtype.ext
    ext j
    change ‖latticeEuclidean (y n)‖⁻¹ * (y n j : ℝ) = ‖latticeEuclidean (y 0)‖⁻¹ * (y 0 j : ℝ)
    rw [hy_norm n, hy_norm 0]
    refine Fin.lastCases (by simp [y]) (fun i ↦ ?_) j
    by_cases hi : i = i₀
    · subst hi
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [y, x, Fin.snoc_castSucc, Pi.single_eq_same, Int.cast_add, Int.cast_natCast,
        Int.cast_one, Nat.cast_add, Nat.cast_one, zero_add, inv_one, one_mul, Nat.cast_zero]
      exact inv_mul_cancel₀ hpos
    · simp [y, x, hi]
  have hc₁_pos : 0 < H₁ u₁ := hHT1.2.2.1 u₁
  have hc₂_pos : 0 < H₂ u₂ := hHT2.2.2.1 u₂
  have hlim1 :
      Tendsto (fun n : ℕ ↦
        reducedRate (A d) (x n) * ((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α₁) / H₁ u₁)
        atTop (nhds 1) := by
    have hcomp := hHT1.2.2.2.2.comp (Nat.cofinite_eq_atTop ▸ hx_inj.tendsto_cofinite)
    exact hcomp.congr fun n ↦ by simp [hx_ne n, hx_norm n, hu₁ n]
  have hlim2 :
      Tendsto (fun n : ℕ ↦
        reducedRate (A (d + 1)) (y n) * ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) / H₂ u₂)
        atTop (nhds 1) := by
    have hcomp := hHT2.2.2.2.2.comp (Nat.cofinite_eq_atTop ▸ hy_inj.tendsto_cofinite)
    exact hcomp.congr fun n ↦ by simp [hy_ne n, hy_norm n, hu₂ n]
  have hev1 := hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev2 := hlim2.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hgrow : Tendsto
      (fun n : ℕ ↦ (H₁ u₁ / 2) * ((n + 1 : ℕ) : ℝ) ^ (α₂ + 1 - α₁)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hc₁_pos)
      ((tendsto_rpow_atTop (sub_pos.mpr hα)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hev3 := hgrow.eventually_gt_atTop (2 * H₂ u₂)
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((hev1.and hev2).and hev3).exists
  have hr_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1' : H₁ u₁ / 2 < reducedRate (A d) (x n) * ((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α₁) := by
    linarith [(lt_div_iff₀ hc₁_pos).mp h1]
  have h2' :
      reducedRate (A (d + 1)) (y n) * ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) < 2 * H₂ u₂ :=
    (div_lt_iff₀ hc₂_pos).mp h2
  have hpow_mul :
      ((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α₁) * ((n + 1 : ℕ) : ℝ) ^ (α₂ + 1 - α₁) =
        ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) := by
    rw [← Real.rpow_add hr_pos]; congr 1; push_cast; ring
  have hstep1 :
      (H₁ u₁ / 2) * ((n + 1 : ℕ) : ℝ) ^ (α₂ + 1 - α₁) <
        reducedRate (A d) (x n) * ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) := by
    calc
      (H₁ u₁ / 2) * ((n + 1 : ℕ) : ℝ) ^ (α₂ + 1 - α₁) <
          (reducedRate (A d) (x n) * ((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) + α₁)) *
            ((n + 1 : ℕ) : ℝ) ^ (α₂ + 1 - α₁) :=
        mul_lt_mul_of_pos_right h1' (Real.rpow_pos_of_pos hr_pos _)
      _ = reducedRate (A d) (x n) * ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) := by
        rw [mul_assoc, hpow_mul]
  have hstep2 :
      reducedRate (A d) (x n) * ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) ≤
        reducedRate (A (d + 1)) (y n) * ((n + 1 : ℕ) : ℝ) ^ (((d + 1 : ℕ) : ℝ) + α₂) :=
    mul_le_mul_of_nonneg_right (hinc d hd (x n) (hx_ne n)) (Real.rpow_nonneg hr_pos.le _)
  linarith

/-- The `d`-dimensional axis-supported heavy-tail lattice walk with jump rate `|m|^{-(1+α)}`
along each coordinate axis `m e_k` (`m ≠ 0`) and diagonal holding rate
`-2 d ∑_{m=1}^∞ m^{-(1+α)}`. -/
def axisHeavyTailWalk (α : ℝ) (d : ℕ) (x y : Fin d → ℤ) : ℝ :=
  if y - x = 0 then
    -(d : ℝ) * (2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)))
  else
    ∑ k : Fin d,
      if (∀ j : Fin d, j ≠ k → (y - x) j = 0) ∧ (y - x) k ≠ 0 then
        ((|(y - x) k| : ℤ) : ℝ) ^ (-(1 + α))
      else 0

/-- Definitional unfolding of `axisHeavyTailWalk`. -/
theorem axisHeavyTailWalk_def (α : ℝ) (d : ℕ) (x y : Fin d → ℤ) :
    axisHeavyTailWalk α d x y =
      if y - x = 0 then
        -(d : ℝ) * (2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)))
      else
        ∑ k : Fin d,
          if (∀ j : Fin d, j ≠ k → (y - x) j = 0) ∧ (y - x) k ≠ 0 then
            ((|(y - x) k| : ℤ) : ℝ) ^ (-(1 + α))
          else 0 := by
  rfl

private lemma axisHeavyTailWalk_zero_single_eq (α : ℝ) {d : ℕ} (k : Fin d) {m : ℤ} (hm : m ≠ 0) :
    axisHeavyTailWalk α d 0 (Pi.single k m) = ((|m| : ℤ) : ℝ) ^ (-(1 + α)) := by
  have hne : (Pi.single k m : Fin d → ℤ) ≠ 0 := pi_single_ne_zero' k hm
  rw [axisHeavyTailWalk_def, sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rw [Finset.sum_eq_single k]
  · have hcond : (∀ j : Fin d, j ≠ k → (Pi.single k m : Fin d → ℤ) j = 0) ∧
        (Pi.single k m : Fin d → ℤ) k ≠ 0 :=
      ⟨fun j hj ↦ by simp [hj], by simpa using hm⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    simp
  · intro j _ hjk
    refine ite_eq_right_iff.mpr fun h ↦ absurd (by simp [hjk]) h.2
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma summable_succ_rpow_neg_one_add {α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))) :=
  (Real.summable_nat_rpow.mpr (show -(1 + α) < -1 by linarith)).comp_injective Nat.succ_injective

private lemma tsum_succ_rpow_neg_one_add_pos {α : ℝ} (hα : 0 < α) :
    0 < ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
  have hle : ((0 + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) :=
    (summable_succ_rpow_neg_one_add hα).le_tsum 0 fun m _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-(1 + α)) = 1 := by simp
  linarith

private lemma hasSum_axisRay {α : ℝ} (hα : 0 < α) {d : ℕ} (k : Fin d) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    HasSum (fun z : Fin d → ℤ ↦
      if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < s * z k then
        ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))) := by
  let emb : ℕ → (Fin d → ℤ) := fun m ↦ Pi.single k (s * (m + 1 : ℤ))
  have hemb_inj : Function.Injective emb := fun m n h ↦ by
    have h0 := congrFun h k
    simp only [emb, Pi.single_eq_same] at h0
    rcases hs with rfl | rfl <;> omega
  have hsupp : ∀ z : Fin d → ℤ, z ∉ Set.range emb →
      (if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < s * z k then
        ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0) = 0 := fun z hz ↦ by
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hz
    refine ⟨(s * z k - 1).toNat, ?_⟩
    ext j
    by_cases hjk : j = k
    · subst hjk
      simp only [emb, Pi.single_eq_same]
      rcases hs with rfl | rfl <;> omega
    · simp [emb, hjk, h.1 j hjk]
  refine (hemb_inj.hasSum_iff hsupp).mp ?_
  have hcomp :
      ((fun z : Fin d → ℤ ↦
        if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < s * z k then
          ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0) ∘ emb) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
    funext m
    dsimp only [Function.comp_def]
    have hcond : (∀ j : Fin d, j ≠ k → emb m j = 0) ∧ 0 < s * emb m k := by
      refine ⟨fun j hj ↦ by simp [emb, hj], ?_⟩
      simp only [emb, Pi.single_eq_same]
      rcases hs with rfl | rfl <;> omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have habs : ((|emb m k| : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      simp only [emb, Pi.single_eq_same]
      have h1 : |s * ((m : ℤ) + 1)| = ((m + 1 : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (m : ℤ) + 1)]
        rcases hs with rfl | rfl <;> simp
      exact_mod_cast h1
    rw [habs]
  rw [hcomp]
  exact (summable_succ_rpow_neg_one_add hα).hasSum

private lemma hasSum_axisHeavyTailWalk_zero {α : ℝ} (hα : 0 < α) (d : ℕ) :
    HasSum (fun z : Fin d → ℤ ↦ axisHeavyTailWalk α d 0 z) 0 := by
  let S : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))
  have hdecomp :
      (fun z : Fin d → ℤ ↦ axisHeavyTailWalk α d 0 z) =
      fun z : Fin d → ℤ ↦
        (if z = 0 then -(d : ℝ) * (2 * S) else 0) +
          ∑ k : Fin d,
            ((if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < (1 : ℤ) * z k then
                ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0) +
              (if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < (-1 : ℤ) * z k then
                ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0)) := by
    funext z
    rw [axisHeavyTailWalk_def, sub_zero]
    by_cases hz : z = 0
    · subst hz
      simp [S]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, ite_eq_right_iff.mpr fun h ↦ absurd h hz,
        zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases haxis : ∀ j : Fin d, j ≠ k → z j = 0
      · rcases lt_trichotomy (z k) 0 with hneg | hzero | hpos
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨haxis, hneg.ne⟩ h,
            ite_eq_right_iff.mpr fun h ↦ by linarith [h.2], zero_add,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨haxis, by linarith⟩ h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd hzero h.2,
            ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
            ite_eq_right_iff.mpr fun h ↦ by linarith [h.2], add_zero]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨haxis, hpos.ne'⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨haxis, by linarith⟩ h,
            ite_eq_right_iff.mpr fun h ↦ by linarith [h.2], add_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 haxis,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 haxis,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 haxis, add_zero]
  rw [hdecomp]
  have h0 : HasSum (fun z : Fin d → ℤ ↦ if z = 0 then -(d : ℝ) * (2 * S) else 0)
      (-(d : ℝ) * (2 * S)) :=
    hasSum_ite_eq 0 (-(d : ℝ) * (2 * S))
  have hsum_axes :
      HasSum (fun z : Fin d → ℤ ↦ ∑ k : Fin d,
        ((if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < (1 : ℤ) * z k then
            ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0) +
          (if (∀ j : Fin d, j ≠ k → z j = 0) ∧ 0 < (-1 : ℤ) * z k then
            ((|z k| : ℤ) : ℝ) ^ (-(1 + α)) else 0)))
        (∑ _k : Fin d, (S + S)) :=
    hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun k _ ↦
      (hasSum_axisRay hα k 1 (Or.inl rfl)).add (hasSum_axisRay hα k (-1) (Or.inr rfl))
  have htot := h0.add hsum_axes
  have hval : -(d : ℝ) * (2 * S) + ∑ _k : Fin d, (S + S) = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hval] at htot
  exact htot

/-- The axis-supported heavy-tail walk satisfies all lattice rate matrix axioms for `d ≥ 1` and
`α ∈ (0, 2)`. -/
theorem isLatticeRateMatrix_axisHeavyTailWalk {α : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hα : α ∈ Set.Ioo 0 2) :
    IsLatticeRateMatrix (axisHeavyTailWalk α d) where
  offDiag_nonneg x y hxy := by
    have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    rw [axisHeavyTailWalk_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · exact Real.rpow_nonneg (by exact_mod_cast abs_nonneg ((y - x) k)) _
    · exact le_rfl
  diag_neg x := by
    simp only [axisHeavyTailWalk_def, sub_self, ↓reduceIte]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    nlinarith [tsum_succ_rpow_neg_one_add_pos hα.1]
  row_summable x := by
    have heq : (fun y : Fin d → ℤ ↦ axisHeavyTailWalk α d x y) =
        (fun z : Fin d → ℤ ↦ axisHeavyTailWalk α d 0 z) ∘ (Equiv.subRight x) :=
      funext fun y ↦ by simp [axisHeavyTailWalk_def]
    rw [heq]
    exact ((Equiv.subRight x).hasSum_iff.mpr (hasSum_axisHeavyTailWalk_zero hα.1 d)).summable
  row_sum_zero x := by
    have heq : (fun y : Fin d → ℤ ↦ axisHeavyTailWalk α d x y) =
        (fun z : Fin d → ℤ ↦ axisHeavyTailWalk α d 0 z) ∘ (Equiv.subRight x) :=
      funext fun y ↦ by simp [axisHeavyTailWalk_def]
    rw [heq]
    exact ((Equiv.subRight x).hasSum_iff.mpr (hasSum_axisHeavyTailWalk_zero hα.1 d)).tsum_eq
  symm x y := by
    rw [axisHeavyTailWalk_def, axisHeavyTailWalk_def]
    by_cases h1 : y - x = 0
    · have h2 : x - y = 0 := sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    · have h2 : x - y ≠ 0 := fun h ↦ h1 (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcond : ((∀ j : Fin d, j ≠ k → (y - x) j = 0) ∧ (y - x) k ≠ 0) ↔
          ((∀ j : Fin d, j ≠ k → (x - y) j = 0) ∧ (x - y) k ≠ 0) := by
        constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨fun j hj ↦ ?_, ?_⟩
        · have := ha j hj; simp only [Pi.sub_apply] at this ⊢; omega
        · simp only [Pi.sub_apply] at hb ⊢; omega
        · have := ha j hj; simp only [Pi.sub_apply] at this ⊢; omega
        · simp only [Pi.sub_apply] at hb ⊢; omega
      have habs : |(y - x) k| = |(x - y) k| := by simp only [Pi.sub_apply]; rw [abs_sub_comm]
      simp only [hcond, habs]
  irreducible x y :=
    isReachableRate_of_unit_steps
      (fun u v ↦ by simp [axisHeavyTailWalk_def])
      (fun k ↦ by
        have hpos : 0 < axisHeavyTailWalk α d 0 (Pi.single k 1) := by
          rw [axisHeavyTailWalk_zero_single_eq α k one_ne_zero]; simp
        have hneg : 0 < axisHeavyTailWalk α d 0 (-Pi.single k 1) := by
          rw [← Pi.single_neg, axisHeavyTailWalk_zero_single_eq α k (by decide : (-1 : ℤ) ≠ 0)]
          simp
        exact ⟨hpos, hneg⟩)
      x y
  homogeneous x y := by simp [axisHeavyTailWalk_def]

/-- The axis-supported heavy-tail walk has infinite jump variance for `d ≥ 1` and `α ∈ (0, 2)`. -/
theorem hasInfiniteJumpVariance_axisHeavyTailWalk {α : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hα : α ∈ Set.Ioo 0 2) :
    HasInfiniteJumpVariance (axisHeavyTailWalk α d) := by
  intro hsum
  let i₀ : Fin d := ⟨0, hd⟩
  let emb : ℕ → (Fin d → ℤ) := fun m ↦ Pi.single i₀ (m + 1 : ℤ)
  have hemb_inj : Function.Injective emb := fun m n h ↦ by
    have := congrFun h i₀; simp [emb] at this; omega
  have hcomp : Summable (fun m : ℕ ↦
      (∑ i : Fin d, (emb m i : ℝ) ^ 2) * reducedRate (axisHeavyTailWalk α d) (emb m)) :=
    hsum.comp_injective hemb_inj
  have heval :
      (fun m : ℕ ↦
        (∑ i : Fin d, (emb m i : ℝ) ^ 2) * reducedRate (axisHeavyTailWalk α d) (emb m)) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - α) := by
    funext m
    have hsq : ∑ i : Fin d, (emb m i : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [emb]
      · intro i _ hi; simp [emb, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hrate : reducedRate (axisHeavyTailWalk α d) (emb m) =
        ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
      rw [reducedRate_def, axisHeavyTailWalk_zero_single_eq α i₀ (by omega)]
      have habs : ((|(m + 1 : ℤ)| : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        rw [abs_of_pos (by omega : (0 : ℤ) < (m : ℤ) + 1)]; norm_cast
      rw [habs]
    rw [hsq, hrate]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_add hm_pos]
    congr 1; norm_num; ring
  rw [heval] at hcomp
  have hshift : Summable (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) 1).mp hcomp
  linarith [Real.summable_nat_rpow.mp hshift, hα.2]

/-- The family of axis-supported heavy-tail walks is nested lattice-consistent across dimensions
for every parameter `α : ℝ`. -/
theorem isNestedConsistent_axisHeavyTailWalk (α : ℝ) :
    IsNestedConsistent (axisHeavyTailWalk α) := by
  intro d _ x hx
  have hsnoc_ne : (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) ≠ 0 := fun h ↦
    hx (funext fun i ↦ by simpa using congrFun h i.castSucc)
  rw [reducedRate_def, reducedRate_def, axisHeavyTailWalk_def, axisHeavyTailWalk_def,
    sub_zero, sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hsnoc_ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx, Fin.sum_univ_castSucc]
  have hlast : (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) (Fin.last d) = 0 := by simp
  rw [hlast]
  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have haxis_iff :
      (∀ j : Fin (d + 1), j ≠ i.castSucc →
          (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) j = 0) ↔
        (∀ j : Fin d, j ≠ i → x j = 0) := by
    constructor
    · intro h j hj
      exact by simpa using h j.castSucc fun hc ↦ hj (Fin.castSucc_injective d hc)
    · intro h j
      refine Fin.lastCases (fun _ ↦ by simp) (fun j' hj ↦ ?_) j
      exact by simpa using h j' fun hc ↦ hj (by rw [hc])
  simp only [haxis_iff, Fin.snoc_castSucc]

end HeavyTailIncompatibility

/-! ### One-Dimensional Heavy-Tail Walk and Transience at `α = 1 / 2` -/

section HeavyTailWalk1D

/-- One-dimensional symmetric power-law random walk `a_1(k) = |k|^{-(1+α)}` for `k ≠ 0` on `ℤ`. -/
def heavyTailWalk1D (α : ℝ) : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ :=
  axisHeavyTailWalk α 1

/-- Definitional unfolding of `heavyTailWalk1D`. -/
theorem heavyTailWalk1D_def (α : ℝ) :
    heavyTailWalk1D α = axisHeavyTailWalk α 1 := by
  rfl

/-- The one-dimensional power-law walk satisfies the lattice rate matrix axioms for
`α ∈ (0, 2)`. -/
theorem isLatticeRateMatrix_heavyTailWalk1D {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    IsLatticeRateMatrix (heavyTailWalk1D α) := by
  rw [heavyTailWalk1D_def]
  exact isLatticeRateMatrix_axisHeavyTailWalk le_rfl hα

/-- The one-dimensional power-law walk satisfies the regular heavy-tail condition with exponent `α`
and constant angular profile `H ≡ 1`. -/
theorem hasHeavyTail_heavyTailWalk1D {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    HasHeavyTail (heavyTailWalk1D α) α (fun _ ↦ 1) := by
  refine ⟨hα, continuous_const, fun _ ↦ zero_lt_one, fun _ ↦ rfl, ?_⟩
  have hcompl : ({(0 : Fin 1 → ℤ)}ᶜ : Set (Fin 1 → ℤ)) ∈ Filter.cofinite :=
    Filter.mem_cofinite.mpr (by simp)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hcompl] with x hx
  have hx_ne : x ≠ 0 := hx
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx_ne (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
  have hx_single : x = Pi.single 0 (x 0) :=
    funext fun i ↦ by rw [Fin.eq_zero i]; simp
  have habs_pos : (0 : ℝ) < ((|x 0| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hx0
  have hnorm : ‖latticeEuclidean x‖ = ((|x 0| : ℤ) : ℝ) := by
    have hsq : ‖latticeEuclidean x‖ ^ 2 = ((|x 0| : ℤ) : ℝ) ^ 2 := by
      rw [latticeEuclidean_norm_sq, Fin.sum_univ_one]
      have hcast : ((|x 0| : ℤ) : ℝ) = |(x 0 : ℝ)| := by exact_mod_cast (rfl : |x 0| = |x 0|)
      rw [hcast, sq_abs]
    nlinarith [norm_nonneg (latticeEuclidean x), habs_pos]
  have hrate : reducedRate (heavyTailWalk1D α) x = ((|x 0| : ℤ) : ℝ) ^ (-(1 + α)) := by
    rw [reducedRate_def, heavyTailWalk1D_def]
    conv_lhs => rw [hx_single]
    exact axisHeavyTailWalk_zero_single_eq α 0 hx0
  simp only [hx_ne, ↓reduceDIte, hrate, hnorm, div_one, Nat.cast_one]
  rw [← Real.rpow_add habs_pos]
  have hexp : -(1 + α) + (1 + α) = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- For `α = 1 / 2 ∈ (0, 1)`, the one-dimensional heavy-tail walk is transient: its return
Green's function at zero `G_0(1, 0)` is finite. -/
theorem greenFunctionAtZero_heavyTailWalk1D_half_lt_top :
    greenFunctionAtZero (heavyTailWalk1D (1 / 2)) < ⊤ := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 2 := by norm_num
  exact greenFunctionAtZero_lt_top_of_hasHeavyTail
    (isLatticeRateMatrix_heavyTailWalk1D hα) (hasHeavyTail_heavyTailWalk1D hα)
    (Or.inl ⟨rfl, by norm_num⟩)

/-- For `α = 1 / 2`, the one-dimensional heavy-tail walk has strictly positive critical
intensity `β_c > 0`. -/
theorem criticalIntensity_heavyTailWalk1D_half_pos :
    0 < criticalIntensity (heavyTailWalk1D (1 / 2)) := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 2 := by norm_num
  exact criticalIntensity_pos_of_hasHeavyTail
    (isLatticeRateMatrix_heavyTailWalk1D hα) (hasHeavyTail_heavyTailWalk1D hα)
    (Or.inl ⟨rfl, by norm_num⟩)

/-- For `α = 1 / 2 ∈ (0, 1)`, there exists a strictly positive source intensity `β > 0` for which
the Green's function equation `G_λ(1, 0) = β⁻¹` of `heavyTailWalk1D (1 / 2)` has no positive
solution `λ > 0`. -/
theorem erratum3_corollary_C2_counterexample :
    ∃ β > 0, ¬ ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero (heavyTailWalk1D (1 / 2)) lam = β⁻¹ := by
  have hA := isLatticeRateMatrix_heavyTailWalk1D (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 2)
  have hcrit_pos := criticalIntensity_heavyTailWalk1D_half_pos
  refine ⟨criticalIntensity (heavyTailWalk1D (1 / 2)) / 2, half_pos hcrit_pos, ?_⟩
  rintro ⟨lam, hlam, hG⟩
  have hgt : (criticalIntensity (heavyTailWalk1D (1 / 2)) / 2)⁻¹ <
      greenFunctionZero (heavyTailWalk1D (1 / 2)) (lam / 2) := by
    rw [← hG]
    exact greenFunctionZero_strictAntiOn hA (half_pos hlam) hlam (half_lt_self hlam)
  have hlt := (criticalIntensity_lt_iff_exists_greenFunctionZero_gt hA (half_pos hcrit_pos)).mpr
    ⟨lam / 2, half_pos hlam, hgt⟩
  linarith

/-- Intended-domain witness of the recurrent heavy-tail regime: for `α = 3 / 2 ∈ [1, 2)`,
`heavyTailWalk1D (3 / 2)` admits a unique positive solution to `G_λ(1, 0) = β⁻¹` for every
`β > 0`. -/
theorem heavyTailWalk1D_three_halves_all_beta {β : ℝ} (hβ : 0 < β) :
    ∃! lam : ℝ, 0 < lam ∧ greenFunctionZero (heavyTailWalk1D (3 / 2)) lam = β⁻¹ :=
  corollary_C2_recurrent rfl
    (isLatticeRateMatrix_heavyTailWalk1D (by norm_num))
    (hasHeavyTail_heavyTailWalk1D (by norm_num)) (by norm_num) hβ

end HeavyTailWalk1D

end Papers.arxiv_2610_27129
