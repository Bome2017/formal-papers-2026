module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2610_04873.CarlemanOperators
public import Papers.arxiv_2610_04873.Problem

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Formal Power Series Bridge and Lifted Riccati Reformulation (Theorem 1)

This module develops the formal power series bridge for Carleman-lifted operators and proves
Theorem 1 (`\ref{HJBreformulation.theorem}`) from Section 3 and Appendix A.1 of
`arXiv:2610.04873v1` (`2026-10-04`): under the linear gradient ansatz
$\mathbf{D} V_\Psi = 2\mathbf{P} \Psi$, the lifted HJB equation reduces identically as a formal
power series—and pointwise under absolute summability—to the infinite-dimensional Riccati-type
quadratic form in the Toeplitz matrix $\mathbf{\Pi} = \mathrm{Toep}(\pi_2(\mathbf{P}),
\pi_3(\mathbf{P}), \dots)$. It also proves the $(1, 1)$ entry reduction to the scalar algebraic
Riccati equation and constructs an explicit polynomial counterexample showing that anti-diagonal
vanishing does not imply entrywise vanishing.

## Main declarations

* `Papers.«arxiv-2610.04873».vecSeries`, `Papers.«arxiv-2610.04873».toeplitzSeries`,
  `Papers.«arxiv-2610.04873».quadSeries`: formal generating series for vectors, Toeplitz symbols,
  and quadratic forms along $\Psi(X)$.
* `Papers.«arxiv-2610.04873».ptAMul`, `Papers.«arxiv-2610.04873».ptBMul`,
  `Papers.«arxiv-2610.04873».ptB0Mul`, `Papers.«arxiv-2610.04873».piAbarMul`,
  `Papers.«arxiv-2610.04873».liftedControlVec`, `Papers.«arxiv-2610.04873».ptControlSeries`:
  matrix products and lifted feedback vector $\mathbf{\Pi}\mathbf{g}$.
* `Papers.«arxiv-2610.04873».liftedRiccatiMatrix`,
  `Papers.«arxiv-2610.04873».liftedRiccatiQuadEq`,
  `Papers.«arxiv-2610.04873».liftedRiccatiSeries`, `Papers.«arxiv-2610.04873».liftedHJBSeries`,
  `Papers.«arxiv-2610.04873».liftedHJBFeedbackSeries`: lifted Riccati and HJB formal series.
* `Papers.«arxiv-2610.04873».thm_HJBreformulation_series`,
  `Papers.«arxiv-2610.04873».thm_HJBreformulation_iff`,
  `Papers.«arxiv-2610.04873».thm_HJBreformulation_pointwise`: Theorem 1 (formal, biconditional,
  and pointwise convergent forms).
* `Papers.«arxiv-2610.04873».liftedRiccatiMatrix_zero_zero`,
  `Papers.«arxiv-2610.04873».not_entrywise_zero_of_liftedRiccatiQuadEq`: `(1, 1)` scalar Riccati
  entry reduction and non-entrywise-vanishing witness.

## Source correspondence

* `root.tex`, Section 3 (`\label{HJBCarleman.section}`) and
  Appendix A.1 (`\label{app:proofThm1}`):
  - `\eqref{Pic.identity}` and Theorem `\ref{HJBreformulation.theorem}`:
    `vecSeries_carlemanPi_mul`, `quadSeries_ptAMul`,
    `ptControlSeries_eq_vecSeries_liftedControlVec`, `thm_HJBreformulation_series`,
    `thm_HJBreformulation_iff`, `thm_HJBreformulation_pointwise`.
  - Post-Theorem-1 observations (Section 3): `liftedRiccatiMatrix_zero_zero`,
    `not_entrywise_zero_of_liftedRiccatiQuadEq`.

## Formalization notes

None.
-/

public section

open Filter SequenceSpace Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_04873

section FormalBridge

/-- Generating power series `Ψ(X)ᵀ v = ∑_{i=0}^∞ v_i X^{i+1}` of an infinite vector `v`. -/
noncomputable def vecSeries (v : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.X * PowerSeries.mk v

theorem vecSeries_def (v : ℕ → ℝ) : vecSeries v = PowerSeries.X * PowerSeries.mk v :=
  (rfl)

/-- Toeplitz symbol series `∑_{k=0}^∞ π_k X^k`. -/
noncomputable def toeplitzSeries (π : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk π

theorem toeplitzSeries_def (π : ℕ → ℝ) : toeplitzSeries π = PowerSeries.mk π :=
  (rfl)

/-- Quadratic form series `Ψ(X)ᵀ M Ψ(X) = ∑_{n=0}^∞ π_{n+2}(M) X^{n+2}`. -/
noncomputable def quadSeries (M : ℕ → ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.X ^ 2 * PowerSeries.mk (piCoeff M)

theorem quadSeries_def (M : ℕ → ℕ → ℝ) :
    quadSeries M = PowerSeries.X ^ 2 * PowerSeries.mk (piCoeff M) :=
  (rfl)

@[simp]
theorem coeff_zero_vecSeries (v : ℕ → ℝ) : PowerSeries.coeff 0 (vecSeries v) = 0 := by
  simp [vecSeries_def]

@[simp]
theorem coeff_succ_vecSeries (v : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (vecSeries v) = v n := by
  simp [vecSeries_def]

@[simp]
theorem coeff_add_two_quadSeries (M : ℕ → ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 2) (quadSeries M) = piCoeff M n := by
  rw [quadSeries_def, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]

@[simp]
theorem quadSeries_eq_zero_iff (M : ℕ → ℕ → ℝ) :
    quadSeries M = 0 ↔ ∀ n : ℕ, piCoeff M n = 0 := by
  rw [quadSeries_def, ← mul_zero (PowerSeries.X ^ 2), PowerSeries.X_pow_mul_inj,
    PowerSeries.ext_iff]
  simp

/-- Toeplitz multiplication identity:
`Ψ(X)ᵀ Π c = X * (∑_{k=0}^∞ π_k X^k) * (∑_{k=0}^∞ c_k X^k)`. -/
theorem vecSeries_carlemanPi_mul (π c : ℕ → ℝ) :
    vecSeries (matrixTransform (carlemanPi π) c) =
      PowerSeries.X * toeplitzSeries π * PowerSeries.mk c := by
  rw [vecSeries_def, mul_assoc, ← pow_one PowerSeries.X, PowerSeries.X_pow_mul_inj]
  ext n
  rw [PowerSeries.coeff_mk, matrixTransform_carlemanPi_eq_sum_range, PowerSeries.coeff_mul,
    toeplitzSeries_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (PowerSeries.mk π) * PowerSeries.coeff j (PowerSeries.mk c))]
  simp only [PowerSeries.coeff_mk]

/-- Matrix product `Pᵀ A`, whose inner sum is finite because `A` is upper-triangular. -/
noncomputable def ptAMul (P : ℕ → ℕ → ℝ) (f : ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), P k i * carlemanA f k j

theorem ptAMul_def (P : ℕ → ℕ → ℝ) (f : ℝ → ℝ) (i j : ℕ) :
    ptAMul P f i j = ∑ k ∈ Finset.range (j + 1), P k i * carlemanA f k j :=
  (rfl)

/-- Matrix product `Pᵀ B`, whose inner sum is finite because `B` is upper Hessenberg. -/
noncomputable def ptBMul (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 2), P k i * carlemanB g k j

theorem ptBMul_def (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (i j : ℕ) :
    ptBMul P g i j = ∑ k ∈ Finset.range (j + 2), P k i * carlemanB g k j :=
  (rfl)

/-- Matrix-vector product `Pᵀ b₀`. -/
noncomputable def ptB0Mul (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  P 0 i * taylorCoeff g 0

theorem ptB0Mul_def (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (i : ℕ) :
    ptB0Mul P g i = P 0 i * taylorCoeff g 0 :=
  (rfl)

/-- Matrix product `Π Ā`. -/
noncomputable def piAbarMul (π : ℕ → ℝ) (f : ℝ → ℝ) (i j : ℕ) : ℝ :=
  if j = 0 then matrixTransform (carlemanPi π) (carlemanF f) i else 0

theorem piAbarMul_def (π : ℕ → ℝ) (f : ℝ → ℝ) (i j : ℕ) :
    piAbarMul π f i j =
      if j = 0 then matrixTransform (carlemanPi π) (carlemanF f) i else 0 :=
  (rfl)

theorem piAbarMul_eq_matrixMul (π : ℕ → ℝ) (f : ℝ → ℝ) (i j : ℕ) :
    piAbarMul π f i j =
      ∑ k ∈ Finset.range (i + 1), carlemanPi π i k * carlemanAbar f k j := by
  by_cases hj : j = 0
  · subst hj
    simp only [piAbarMul_def, ↓reduceIte, carlemanAbar_def]
    rw [(isLowerTriangularMatrix_carlemanPi π).matrixTransform_apply]
  · simp [piAbarMul_def, carlemanAbar_def, hj]

/-- Lifted feedback vector `Π g`. -/
noncomputable def liftedControlVec (π : ℕ → ℝ) (g : ℝ → ℝ) : ℕ → ℝ :=
  matrixTransform (carlemanPi π) (carlemanG g)

theorem liftedControlVec_def (π : ℕ → ℝ) (g : ℝ → ℝ) :
    liftedControlVec π g = matrixTransform (carlemanPi π) (carlemanG g) :=
  (rfl)

/-- Formal power series of `Ψ(X)ᵀ Pᵀ (B Ψ(X) + b₀)`. -/
noncomputable def ptControlSeries (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) : PowerSeries ℝ :=
  vecSeries (ptB0Mul P g) + quadSeries (ptBMul P g)

theorem ptControlSeries_def (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) :
    ptControlSeries P g = vecSeries (ptB0Mul P g) + quadSeries (ptBMul P g) :=
  (rfl)

/-- Linear lifting identity `Ψᵀ Pᵀ A Ψ = Ψᵀ Π Ā Ψ` formally as power series. -/
theorem quadSeries_ptAMul (P : ℕ → ℕ → ℝ) (f : ℝ → ℝ) :
    quadSeries (ptAMul P f) = quadSeries (piAbarMul (piCoeff P) f) ∧
      quadSeries (ptAMul P f) =
        PowerSeries.X ^ 2 * toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanF f) := by
  have hpiAbar : ∀ n : ℕ, piCoeff (piAbarMul (piCoeff P) f) n =
      matrixTransform (carlemanPi (piCoeff P)) (carlemanF f) n := fun n ↦ by
    rw [piCoeff_def, Finset.sum_eq_single n]
    · simp [piAbarMul_def]
    · intro i hi hne
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      have hne0 : n - i ≠ 0 := by omega
      simp [piAbarMul_def, hne0]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim
  have hrhs : quadSeries (piAbarMul (piCoeff P) f) =
      PowerSeries.X ^ 2 * toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanF f) := by
    have hv := congrArg (PowerSeries.X * ·)
      (vecSeries_carlemanPi_mul (piCoeff P) (carlemanF f))
    have hq : quadSeries (piAbarMul (piCoeff P) f) =
        PowerSeries.X *
          vecSeries (matrixTransform (carlemanPi (piCoeff P)) (carlemanF f)) := by
      rw [quadSeries_def, vecSeries_def, ← mul_assoc, ← sq, PowerSeries.X_pow_mul_inj]
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hpiAbar]
    rw [hq, hv]
    ring
  have hpt : quadSeries (ptAMul P f) =
      PowerSeries.X ^ 2 * toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanF f) := by
    rw [quadSeries_def, mul_assoc, PowerSeries.X_pow_mul_inj (k := 2)]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, toeplitzSeries_def,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun s t ↦ PowerSeries.coeff s (PowerSeries.mk (piCoeff P)) *
          PowerSeries.coeff t (PowerSeries.mk (carlemanF f)))]
    simp only [PowerSeries.coeff_mk, piCoeff_def, ptAMul_def]
    calc ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - i + 1),
            P k i * carlemanA f k (n - i)
        = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - i + 1),
            P k i * carlemanF f (n - i - k) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≤ n - _ := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          rw [carlemanA_apply_le _ hki, carlemanF_def]
      _ = ∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - i + 1),
            P (n - i - s) i * carlemanF f s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_bij (fun k _ ↦ n - i - k) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega)
          · intro k₁ hk₁ k₂ hk₂ h
            have h1 := Finset.mem_range.1 hk₁
            have h2 := Finset.mem_range.1 hk₂
            omega
          · intro s hs
            have hsi : s ≤ n - i := Nat.le_of_lt_succ (Finset.mem_range.1 hs)
            exact ⟨n - i - s, Finset.mem_range.2 (by omega), by omega⟩
          · intro k hk
            have hki : k ≤ n - i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
            rw [Nat.sub_sub_self hki]
      _ = ∑ i ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            if s ≤ n - i then P (n - i - s) i * carlemanF f s else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ s ∈ Finset.range (n + 1),
            (∑ i ∈ Finset.range (n - s + 1), P (n - s - i) i) * carlemanF f s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsn : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hs)
          rw [Finset.sum_mul, ← Finset.sum_filter]
          have hinter : Finset.filter (fun i ↦ s ≤ n - i) (Finset.range (n + 1)) =
              Finset.range (n - s + 1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hinter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have his : i ≤ n - s := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          rw [show n - i - s = n - s - i by omega]
      _ = ∑ s ∈ Finset.range (n + 1), piCoeff P (n - s) * carlemanF f s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have htr := piCoeff_transpose P (n - s)
          rw [← htr, piCoeff_def]
      _ = ∑ s ∈ Finset.range (n + 1), piCoeff P s * carlemanF f (n - s) := by
          refine Finset.sum_bij (fun s _ ↦ n - s) ?_ ?_ ?_ ?_
          · intro s hs; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hs; omega)
          · intro s₁ hs₁ s₂ hs₂ h
            have h1 := Finset.mem_range.1 hs₁
            have h2 := Finset.mem_range.1 hs₂
            omega
          · intro k hk
            have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
            exact ⟨n - k, Finset.mem_range.2 (by omega), by omega⟩
          · intro s hs
            have hsn : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hs)
            rw [Nat.sub_sub_self hsn]
      _ = ∑ s ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (s + 1), P i (s - i)) *
            carlemanF f (n - s) := by
          simp_rw [piCoeff_def]
  exact ⟨hpt.trans hrhs.symm, hpt⟩

/-- Control lifting identity `Ψᵀ Pᵀ (B Ψ + b₀) = Ψᵀ Π g` formally as power series. -/
theorem ptControlSeries_eq_vecSeries_liftedControlVec (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) :
    ptControlSeries P g = vecSeries (liftedControlVec (piCoeff P) g) := by
  rw [ptControlSeries_def, liftedControlVec_def, vecSeries_carlemanPi_mul]
  ext m
  rcases m with _ | n
  · simp [vecSeries_def, quadSeries_def]
  · simp only [map_add, coeff_succ_vecSeries, ptB0Mul_def]
    rw [show PowerSeries.X * toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanG g) =
        PowerSeries.X * (toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanG g)) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, toeplitzSeries_def,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun s u ↦ PowerSeries.coeff s (PowerSeries.mk (piCoeff P)) *
          PowerSeries.coeff u (PowerSeries.mk (carlemanG g)))]
    simp only [PowerSeries.coeff_mk, carlemanG_def]
    have hrefl : ∑ u ∈ Finset.range (n + 1), piCoeff P u * taylorCoeff g (n - u) =
        ∑ u ∈ Finset.range (n + 1), piCoeff P (n - u) * taylorCoeff g u := by
      refine Finset.sum_bij (fun u _ ↦ n - u) ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hu; omega)
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := Finset.mem_range.1 hu₁
        have h2 := Finset.mem_range.1 hu₂
        omega
      · intro k hk
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        exact ⟨n - k, Finset.mem_range.2 (by omega), by omega⟩
      · intro u hu
        have hun : u ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hu)
        rw [Nat.sub_sub_self hun]
    rw [hrefl]
    rcases n with _ | k
    · simp [quadSeries_def, PowerSeries.coeff_X_pow_mul', piCoeff_def]
    · rw [coeff_add_two_quadSeries, piCoeff_def]
      simp only [ptBMul_def]
      have hterm1 : ∑ r ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - r + 2),
            P j r * carlemanB g j (k - r) =
          ∑ r ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (k - r + 2),
            P (k - r + 1 - u) r * taylorCoeff g u := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        refine Finset.sum_bij (fun j _ ↦ k - r + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := Finset.mem_range.1 hj₁
          have h2 := Finset.mem_range.1 hj₂
          omega
        · intro u hu
          have hur : u ≤ k - r + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hu)
          exact ⟨k - r + 1 - u, Finset.mem_range.2 (by omega), by omega⟩
        · intro j hj
          have hji : j ≤ k - r + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
          rw [carlemanB_apply_le _ hji, Nat.sub_sub_self hji]
      rw [hterm1]
      have hswap : ∑ r ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (k - r + 2),
            P (k - r + 1 - u) r * taylorCoeff g u =
          ∑ r ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (k + 2),
            if u ≤ k - r + 1 then P (k - r + 1 - u) r * taylorCoeff g u else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hswap, Finset.sum_comm]
      have hrhs : ∑ u ∈ Finset.range (k + 2), piCoeff P (k + 1 - u) * taylorCoeff g u =
          P 0 (k + 1) * taylorCoeff g 0 + ∑ u ∈ Finset.range (k + 2),
            ∑ r ∈ Finset.range (k + 1),
              if u ≤ k - r + 1 then P (k - r + 1 - u) r * taylorCoeff g u else 0 := by
        rw [Finset.sum_range_succ' (fun u ↦ piCoeff P (k + 1 - u) * taylorCoeff g u) (k + 1),
          Finset.sum_range_succ'
            (fun u ↦ ∑ r ∈ Finset.range (k + 1),
              if u ≤ k - r + 1 then P (k - r + 1 - u) r * taylorCoeff g u else 0) (k + 1)]
        have h0eq : piCoeff P (k + 1 - 0) * taylorCoeff g 0 =
            P 0 (k + 1) * taylorCoeff g 0 +
              ∑ r ∈ Finset.range (k + 1),
                if 0 ≤ k - r + 1 then P (k - r + 1 - 0) r * taylorCoeff g 0 else 0 := by
          simp only [Nat.sub_zero, zero_le, ↓reduceIte, piCoeff_def, ← Finset.sum_mul]
          have hsum_eq : ∑ i ∈ Finset.range (k + 2), P i (k + 1 - i) =
              ∑ i ∈ Finset.range (k + 2), P (k + 1 - i) i := by
            refine Finset.sum_bij (fun i _ ↦ k + 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega)
            · intro i₁ hi₁ i₂ hi₂ h
              have h1 := Finset.mem_range.1 hi₁
              have h2 := Finset.mem_range.1 hi₂
              omega
            · intro j hj
              have hjk : j ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
              exact ⟨k + 1 - j, Finset.mem_range.2 (by omega), by omega⟩
            · intro i hi
              have hik : i ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
              rw [Nat.sub_sub_self hik]
          rw [hsum_eq, Finset.sum_range_succ, Nat.sub_self, add_mul,
            add_comm _ (P 0 (k + 1) * taylorCoeff g 0)]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
          congr 1; omega
        have hsucc_eq : ∑ u ∈ Finset.range (k + 1),
              piCoeff P (k + 1 - (u + 1)) * taylorCoeff g (u + 1) =
            ∑ u ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
              if u + 1 ≤ k - r + 1 then P (k - r + 1 - (u + 1)) r * taylorCoeff g (u + 1)
              else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huk : u ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hu)
          rw [show k + 1 - (u + 1) = k - u by omega, ← Finset.sum_filter]
          have hinter : Finset.filter (fun r ↦ u + 1 ≤ k - r + 1) (Finset.range (k + 1)) =
              Finset.range (k - u + 1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hinter, ← Finset.sum_mul]
          congr 1
          rw [← piCoeff_transpose, piCoeff_def]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hru : r ≤ k - u := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
          congr 1; omega
        rw [h0eq, hsucc_eq]
        ring
      exact hrhs.symm

/-- The lifted Riccati matrix `M Ā + Āᵀ Mᵀ + Q - (1/r) M g gᵀ Mᵀ`. -/
noncomputable def liftedRiccatiMatrix (f g q : ℝ → ℝ) (r : ℝ)
    (M : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if j = 0 then matrixTransform M (carlemanF f) i else 0) +
  (if i = 0 then matrixTransform M (carlemanF f) j else 0) +
  carlemanQ q i j -
  r⁻¹ * matrixTransform M (carlemanG g) i * matrixTransform M (carlemanG g) j

theorem liftedRiccatiMatrix_def (f g q : ℝ → ℝ) (r : ℝ) (M : ℕ → ℕ → ℝ) (i j : ℕ) :
    liftedRiccatiMatrix f g q r M i j =
      (if j = 0 then matrixTransform M (carlemanF f) i else 0) +
      (if i = 0 then matrixTransform M (carlemanF f) j else 0) +
      carlemanQ q i j -
      r⁻¹ * matrixTransform M (carlemanG g) i * matrixTransform M (carlemanG g) j :=
  (rfl)

/-- Predicate that all anti-diagonal sums of `liftedRiccatiMatrix f g q r (carlemanPi π)`
vanish, i.e., `Ψᵀ (Π Ā + Āᵀ Πᵀ + Q - (1/r) Π g gᵀ Πᵀ) Ψ = 0`. -/
def liftedRiccatiQuadEq (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) n = 0

theorem liftedRiccatiQuadEq_iff (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) :
    liftedRiccatiQuadEq f g q r π ↔
      ∀ n : ℕ, piCoeff (liftedRiccatiMatrix f g q r (carlemanPi π)) n = 0 :=
  Iff.rfl

/-- Reduced formal power series of the lifted Riccati equation after dividing by `X^2`:
`2 * toeplitzSeries π * mk (carlemanF f) + mk (fun k ↦ q_{k+2}) - r⁻¹ * (toeplitzSeries π * g)^2`.
-/
noncomputable def liftedRiccatiSeries (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) :
    PowerSeries ℝ :=
  2 * (toeplitzSeries π * PowerSeries.mk (carlemanF f)) +
    PowerSeries.mk (fun k ↦ taylorCoeff q (k + 2)) -
    PowerSeries.C r⁻¹ * (toeplitzSeries π * PowerSeries.mk (carlemanG g)) ^ 2

theorem liftedRiccatiSeries_def (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) :
    liftedRiccatiSeries f g q r π =
      2 * (toeplitzSeries π * PowerSeries.mk (carlemanF f)) +
        PowerSeries.mk (fun k ↦ taylorCoeff q (k + 2)) -
        PowerSeries.C r⁻¹ * (toeplitzSeries π * PowerSeries.mk (carlemanG g)) ^ 2 :=
  (rfl)

/-- Formal quadratic lifted HJB series in `P` under `D V_Ψ = 2 P Ψ`. -/
noncomputable def liftedHJBSeries (P : ℕ → ℕ → ℝ) (f g q : ℝ → ℝ) (r : ℝ) : PowerSeries ℝ :=
  2 * quadSeries (ptAMul P f) + quadSeries (carlemanQ q) -
    PowerSeries.C r⁻¹ * (ptControlSeries P g) ^ 2

theorem liftedHJBSeries_def (P : ℕ → ℕ → ℝ) (f g q : ℝ → ℝ) (r : ℝ) :
    liftedHJBSeries P f g q r =
      2 * quadSeries (ptAMul P f) + quadSeries (carlemanQ q) -
        PowerSeries.C r⁻¹ * (ptControlSeries P g) ^ 2 :=
  (rfl)

/-- Formal optimal feedback series in `P`: `-r⁻¹ Ψᵀ Pᵀ (B Ψ + b₀)`. -/
noncomputable def liftedHJBFeedbackSeries (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (r : ℝ) :
    PowerSeries ℝ :=
  -PowerSeries.C r⁻¹ * ptControlSeries P g

theorem liftedHJBFeedbackSeries_def (P : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (r : ℝ) :
    liftedHJBFeedbackSeries P g r = -PowerSeries.C r⁻¹ * ptControlSeries P g :=
  (rfl)

theorem quadSeries_liftedRiccatiMatrix (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) :
    quadSeries (liftedRiccatiMatrix f g q r (carlemanPi π)) =
      PowerSeries.X ^ 2 * liftedRiccatiSeries f g q r π := by
  rw [quadSeries_def, liftedRiccatiSeries_def, PowerSeries.X_pow_mul_inj (k := 2)]
  ext n
  rw [PowerSeries.coeff_mk, piCoeff_def]
  simp only [liftedRiccatiMatrix_def, map_sub, map_add]
  have h1 : (∑ i ∈ Finset.range (n + 1),
      if n - i = 0 then matrixTransform (carlemanPi π) (carlemanF f) i else 0) =
      matrixTransform (carlemanPi π) (carlemanF f) n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro i hi hne
      have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      have hne0 : n - i ≠ 0 := by omega
      simp [hne0]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim
  have h2 : (∑ i ∈ Finset.range (n + 1),
      if i = 0 then matrixTransform (carlemanPi π) (carlemanF f) (n - i) else 0) =
      matrixTransform (carlemanPi π) (carlemanF f) n := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hne; simp [hne]
    · intro h0; exact (h0 (Finset.mem_range.2 (Nat.succ_pos n))).elim
  have h3 : (∑ i ∈ Finset.range (n + 1), carlemanQ q i (n - i)) = taylorCoeff q (n + 2) := by
    rw [← piCoeff_def, piCoeff_carlemanQ]
  have hlin : matrixTransform (carlemanPi π) (carlemanF f) n =
      PowerSeries.coeff n (toeplitzSeries π * PowerSeries.mk (carlemanF f)) := by
    rw [← coeff_succ_vecSeries (matrixTransform (carlemanPi π) (carlemanF f)) n,
      vecSeries_carlemanPi_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]
  have hquad :
      (∑ i ∈ Finset.range (n + 1),
          r⁻¹ * matrixTransform (carlemanPi π) (carlemanG g) i *
            matrixTransform (carlemanPi π) (carlemanG g) (n - i)) =
        PowerSeries.coeff n
          (PowerSeries.C r⁻¹ * (toeplitzSeries π * PowerSeries.mk (carlemanG g)) ^ 2) := by
    have hmul : ∀ i : ℕ,
        matrixTransform (carlemanPi π) (carlemanG g) i =
          PowerSeries.coeff i (toeplitzSeries π * PowerSeries.mk (carlemanG g)) := fun i ↦ by
      rw [← coeff_succ_vecSeries (matrixTransform (carlemanPi π) (carlemanG g)) i,
        vecSeries_carlemanPi_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]
    simp_rw [mul_assoc r⁻¹, hmul, ← Finset.mul_sum]
    rw [PowerSeries.coeff_C_mul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (toeplitzSeries π * PowerSeries.mk (carlemanG g)) *
          PowerSeries.coeff j (toeplitzSeries π * PowerSeries.mk (carlemanG g)))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_mk]
  rw [h1, h2, h3, hquad, ← hlin]
  ring

theorem liftedRiccatiQuadEq_iff_series (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) :
    liftedRiccatiQuadEq f g q r π ↔ liftedRiccatiSeries f g q r π = 0 := by
  rw [liftedRiccatiQuadEq_iff, ← quadSeries_eq_zero_iff, quadSeries_liftedRiccatiMatrix,
    ← mul_zero (PowerSeries.X ^ 2), PowerSeries.X_pow_mul_inj, mul_zero]

/-- **Formal power series reformulation of the lifted HJB equation**: for every `P : ℕ → ℕ → ℝ`,
the lifted HJB series under `D V_Ψ = 2 P Ψ` coincides identically as a formal power series with
the Toeplitz Riccati-type equation in `Π = carlemanPi (piCoeff P)`, and the lifted feedback equals
`-r⁻¹ Ψᵀ Π g`. -/
theorem thm_HJBreformulation_series (P : ℕ → ℕ → ℝ) (f g q : ℝ → ℝ) (r : ℝ) :
    liftedHJBSeries P f g q r =
        quadSeries (liftedRiccatiMatrix f g q r (carlemanPi (piCoeff P))) ∧
      liftedHJBFeedbackSeries P g r =
        -PowerSeries.C r⁻¹ * vecSeries (liftedControlVec (piCoeff P) g) := by
  refine ⟨?_, ?_⟩
  · rw [liftedHJBSeries_def, (quadSeries_ptAMul P f).2,
      ptControlSeries_eq_vecSeries_liftedControlVec, liftedControlVec_def,
      vecSeries_carlemanPi_mul, quadSeries_liftedRiccatiMatrix, liftedRiccatiSeries_def]
    have hQ : quadSeries (carlemanQ q) =
        PowerSeries.X ^ 2 * PowerSeries.mk (fun k ↦ taylorCoeff q (k + 2)) := by
      rw [quadSeries_def]
      congr 1
      ext n
      simp [piCoeff_carlemanQ]
    rw [hQ]
    have hX : (PowerSeries.X * toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanG g)) ^ 2 =
        PowerSeries.X ^ 2 *
          (toeplitzSeries (piCoeff P) * PowerSeries.mk (carlemanG g)) ^ 2 := by ring
    rw [hX]
    ring
  · rw [liftedHJBFeedbackSeries_def, ptControlSeries_eq_vecSeries_liftedControlVec]

/-- **Biconditional lifted Riccati reformulation**: `liftedHJBSeries P f g q r = 0` holds iff
`piCoeff P` solves `liftedRiccatiQuadEq f g q r (piCoeff P)` (equivalently
`liftedRiccatiSeries = 0`). -/
theorem thm_HJBreformulation_iff (P : ℕ → ℕ → ℝ) (f g q : ℝ → ℝ) (r : ℝ) :
    (liftedHJBSeries P f g q r = 0 ↔ liftedRiccatiQuadEq f g q r (piCoeff P)) ∧
      (liftedRiccatiQuadEq f g q r (piCoeff P) ↔
        liftedRiccatiSeries f g q r (piCoeff P) = 0) := by
  have hs := (thm_HJBreformulation_series P f g q r).1
  refine ⟨?_, liftedRiccatiQuadEq_iff_series f g q r (piCoeff P)⟩
  rw [hs, quadSeries_eq_zero_iff, liftedRiccatiQuadEq_iff]

/-- **Pointwise lifted Riccati convergence**: whenever `f, g, q` admit convergent power series at
`x` and `P` is doubly absolutely summable at `x`, both the lifted quadratic HJB form in `P` and
the lifted Riccati quadratic form in `Π = carlemanPi (piCoeff P)` converge to the same scalar
value, and the lifted control equals `-r⁻¹ ∑_i (Π g)_i x^{i+1}`. -/
theorem thm_HJBreformulation_pointwise {P : ℕ → ℕ → ℝ} {f g q : ℝ → ℝ} {r x : ℝ}
    {pf pg pq : FormalMultilinearSeries ℝ ℝ ℝ} {Rf Rg Rq : ℝ≥0∞}
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hpf : HasFPowerSeriesOnBall f pf 0 Rf) (hpg : HasFPowerSeriesOnBall g pg 0 Rg)
    (hpq : HasFPowerSeriesOnBall q pq 0 Rq) (hxf : ‖x‖ₑ < Rf) (hxg : ‖x‖ₑ < Rg)
    (hxq : ‖x‖ₑ < Rq)
    (hpP : Summable fun ij : ℕ × ℕ ↦ ‖P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 2)‖)
    (hπ : Summable fun k : ℕ ↦ ‖piCoeff P k * x ^ (k + 1)‖) :
    (2 * (∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
        matrixTransform (carlemanA f) (carlemanState x) ij.1) +
      (∑' ij : ℕ × ℕ,
        carlemanQ q ij.1 ij.2 * carlemanState x ij.1 * carlemanState x ij.2) -
      r⁻¹ * (∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
        (matrixTransform (carlemanB g) (carlemanState x) ij.1 + carlemanB0 g ij.1)) ^ 2 =
      2 * (∑' i : ℕ,
          matrixTransform (carlemanPi (piCoeff P)) (carlemanF f) i * x ^ (i + 2)) +
        q x -
        r⁻¹ * (∑' i : ℕ, liftedControlVec (piCoeff P) g i * x ^ (i + 1)) ^ 2) ∧
    (-(r⁻¹ * (∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
        (matrixTransform (carlemanB g) (carlemanState x) ij.1 + carlemanB0 g ij.1))) =
      -(r⁻¹ * ∑' i : ℕ, liftedControlVec (piCoeff P) g i * x ^ (i + 1))) := by
  have hQ_sum := (hasSum_carlemanQ_quad hq0 hq1 hpq hxq).2
  have hpi_sum : ∑' ij : ℕ × ℕ, P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 2) =
      ∑' k : ℕ, piCoeff P k * x ^ (k + 2) := by
    rw [summable_prod_of_summable_norm hpP]
    refine tsum_congr fun k ↦ ?_
    have hm : ∀ i ∈ Finset.range (k + 1), P i (k - i) * x ^ (i + (k - i) + 2) =
        P i (k - i) * x ^ (k + 2) := fun i hi ↦ by
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      congr 2; omega
    rw [Finset.sum_congr rfl hm, ← Finset.sum_mul, ← piCoeff_def]
  have hA_term : ∀ ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
      matrixTransform (carlemanA f) (carlemanState x) ij.1 =
      f x * (P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 1)) := fun ij ↦ by
    have hs := hasSum_carlemanA_mul_carlemanState hf0 hpf hxf ij.1
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs.summable, hs.tsum_eq,
      carlemanState_def, pow_add]
    ring
  have hB_term : ∀ ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
      (matrixTransform (carlemanB g) (carlemanState x) ij.1 + carlemanB0 g ij.1) =
      g x * (P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 1)) := fun ij ↦ by
    have hs := hasSum_carlemanB_mul_carlemanState hpg hxg ij.1
    rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hs.summable, hs.tsum_eq,
      sub_add_cancel, carlemanState_def, pow_add]
    ring
  have hPi_f :
      ∑' i : ℕ, matrixTransform (carlemanPi (piCoeff P)) (carlemanF f) i * x ^ (i + 2) =
        f x * ∑' k : ℕ, piCoeff P k * x ^ (k + 1) := by
    have hf_sum : Summable fun k : ℕ ↦ ‖taylorCoeff f (k + 1) * x ^ (k + 1)‖ :=
      (summable_nat_add_iff 1).2 (summable_norm_taylorCoeff hpf hxf)
    have hf_val : ∑' k : ℕ, taylorCoeff f (k + 1) * x ^ (k + 1) = f x := by
      have hs := hasFPowerSeriesOnBall_hasSum_taylorCoeff hpf hxf
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, taylorCoeff_zero, hf0, zero_mul,
        sub_zero] at hs
      exact hs.tsum_eq
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hπ hf_sum
    rw [hf_val, mul_comm] at hprod
    rw [hprod]
    refine tsum_congr fun i ↦ ?_
    rw [matrixTransform_carlemanPi_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    simp only [carlemanF_def]
    rw [show x ^ (i + 2) = x ^ (k + 1) * x ^ (i - k + 1) by rw [← pow_add]; congr 1; omega]
    ring
  have hPi_g : ∑' i : ℕ, liftedControlVec (piCoeff P) g i * x ^ (i + 1) =
      g x * ∑' k : ℕ, piCoeff P k * x ^ (k + 1) := by
    have hg_sum := summable_norm_taylorCoeff hpg hxg
    have hg_val := (hasFPowerSeriesOnBall_hasSum_taylorCoeff hpg hxg).tsum_eq
    have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hπ hg_sum
    rw [hg_val, mul_comm] at hprod
    rw [hprod]
    refine tsum_congr fun i ↦ ?_
    rw [liftedControlVec_def, matrixTransform_carlemanPi_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    simp only [carlemanG_def]
    rw [show x ^ (i + 1) = x ^ (k + 1) * x ^ (i - k) by rw [← pow_add]; congr 1; omega]
    ring
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [carlemanState_zero, hq0]
  · have hP1 : ∑' ij : ℕ × ℕ, P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 1) =
        ∑' k : ℕ, piCoeff P k * x ^ (k + 1) := by
      have h1 : ∀ ij : ℕ × ℕ, P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 1) =
          x⁻¹ * (P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 2)) := fun ij ↦ by
        rw [show ij.1 + ij.2 + 2 = (ij.1 + ij.2 + 1) + 1 by omega, pow_succ]
        calc P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 1)
            = x⁻¹ * x * (P ij.1 ij.2 * x ^ (ij.1 + ij.2 + 1)) := by
                rw [inv_mul_cancel₀ hx0, one_mul]
          _ = x⁻¹ * (P ij.1 ij.2 * (x ^ (ij.1 + ij.2 + 1) * x)) := by ring
      have h2 : ∀ k : ℕ, piCoeff P k * x ^ (k + 1) = x⁻¹ * (piCoeff P k * x ^ (k + 2)) :=
          fun k ↦ by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
        calc piCoeff P k * x ^ (k + 1)
            = x⁻¹ * x * (piCoeff P k * x ^ (k + 1)) := by
                rw [inv_mul_cancel₀ hx0, one_mul]
          _ = x⁻¹ * (piCoeff P k * (x ^ (k + 1) * x)) := by ring
      simp_rw [h1, h2, tsum_mul_left, hpi_sum]
    have hPA : (∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
          matrixTransform (carlemanA f) (carlemanState x) ij.1) =
        f x * ∑' k : ℕ, piCoeff P k * x ^ (k + 1) := by
      simp_rw [hA_term, tsum_mul_left, hP1]
    have hPB : (∑' ij : ℕ × ℕ, P ij.1 ij.2 * carlemanState x ij.2 *
          (matrixTransform (carlemanB g) (carlemanState x) ij.1 + carlemanB0 g ij.1)) =
        g x * ∑' k : ℕ, piCoeff P k * x ^ (k + 1) := by
      simp_rw [hB_term, tsum_mul_left, hP1]
    rw [hPA, hQ_sum, hPB, hPi_f, hPi_g]
    exact ⟨rfl, rfl⟩

/-- The `(0, 0)` (source `(1, 1)`) entry of `liftedRiccatiMatrix f g q r (carlemanPi π)`
reduces to the scalar algebraic Riccati residual evaluated at `v = 2 * π 0`. -/
theorem liftedRiccatiMatrix_zero_zero (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ) :
    liftedRiccatiMatrix f g q r (carlemanPi π) 0 0 =
        scalarRiccatiResidual f g q r (2 * π 0) ∧
      liftedRiccatiMatrix f g q r (carlemanPi π) 0 0 =
        2 * taylorCoeff f 1 * π 0 + taylorCoeff q 2 -
          r⁻¹ * taylorCoeff g 0 ^ 2 * π 0 ^ 2 := by
  have hF0 : matrixTransform (carlemanPi π) (carlemanF f) 0 = π 0 * taylorCoeff f 1 := by
    rw [matrixTransform_carlemanPi_eq_sum_range, Finset.sum_range_one, Nat.sub_zero,
      carlemanF_def, zero_add]
  have hG0 : matrixTransform (carlemanPi π) (carlemanG g) 0 = π 0 * taylorCoeff g 0 := by
    rw [matrixTransform_carlemanPi_eq_sum_range, Finset.sum_range_one, Nat.sub_zero,
      carlemanG_def]
  have hval : liftedRiccatiMatrix f g q r (carlemanPi π) 0 0 =
      2 * taylorCoeff f 1 * π 0 + taylorCoeff q 2 -
        r⁻¹ * taylorCoeff g 0 ^ 2 * π 0 ^ 2 := by
    rw [liftedRiccatiMatrix_def]
    simp only [↓reduceIte, hF0, hG0, carlemanQ_diag, mul_zero, zero_add]
    ring
  refine ⟨?_, hval⟩
  rw [hval, scalarRiccatiResidual_def]
  have h4 : taylorCoeff g 0 ^ 2 / (4 * r) * (2 * π 0) ^ 2 =
      r⁻¹ * taylorCoeff g 0 ^ 2 * π 0 ^ 2 := by
    calc
      taylorCoeff g 0 ^ 2 / (4 * r) * (2 * π 0) ^ 2
          = ((4 : ℝ)⁻¹ * 4) * (r⁻¹ * taylorCoeff g 0 ^ 2 * π 0 ^ 2) := by
              rw [div_eq_mul_inv, mul_inv]
              ring
      _ = r⁻¹ * taylorCoeff g 0 ^ 2 * π 0 ^ 2 := by norm_num
  rw [h4]
  ring

/-- Vanishing of every anti-diagonal sum of `liftedRiccatiMatrix f g q r (carlemanPi π)` does not
imply entrywise vanishing of the matrix, even under all standing assumptions on `(f, g, q, r)`
with positive diagonal entry `π 0 > 0`. -/
theorem not_entrywise_zero_of_liftedRiccatiQuadEq :
    ∃ (f g q : ℝ → ℝ) (r : ℝ) (π : ℕ → ℝ),
      0 < r ∧ f 0 = 0 ∧ q 0 = 0 ∧ deriv q 0 = 0 ∧
      0 < taylorCoeff q 2 ∧ taylorCoeff g 0 ≠ 0 ∧ (∀ x, 0 ≤ q x) ∧
      AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ AnalyticAt ℝ q 0 ∧ 0 < π 0 ∧
      liftedRiccatiQuadEq f g q r π ∧
      ∃ i j : ℕ, liftedRiccatiMatrix f g q r (carlemanPi π) i j ≠ 0 := by
  let f : ℝ → ℝ := fun x ↦ x - x ^ 3
  let g : ℝ → ℝ := fun _ ↦ 1
  let q : ℝ → ℝ := fun x ↦ 3 * x ^ 2 + 10 * x ^ 4 + 3 * x ^ 6
  let π : ℕ → ℝ := fun k ↦ if k = 0 then 3 else if k = 2 then 1 else 0
  have hid_an : AnalyticAt ℝ (id : ℝ → ℝ) 0 := analyticAt_id
  have hf_eq : f = (id : ℝ → ℝ) + (fun _ ↦ (-1 : ℝ)) * (id : ℝ → ℝ) ^ 3 := by
    ext x; dsimp [f]; ring
  have hq_eq : q = ((fun _ ↦ (3 : ℝ)) * (id : ℝ → ℝ) ^ 2 +
      (fun _ ↦ (10 : ℝ)) * (id : ℝ → ℝ) ^ 4) + (fun _ ↦ (3 : ℝ)) * (id : ℝ → ℝ) ^ 6 := by
    ext x; dsimp [q]
  have hf_an : AnalyticAt ℝ f 0 := by
    rw [hf_eq]
    exact hid_an.add (analyticAt_const.mul (hid_an.pow 3))
  have hg_an : AnalyticAt ℝ g 0 := analyticAt_const
  have hq_an : AnalyticAt ℝ q 0 := by
    rw [hq_eq]
    exact ((analyticAt_const.mul (hid_an.pow 2)).add
      (analyticAt_const.mul (hid_an.pow 4))).add (analyticAt_const.mul (hid_an.pow 6))
  have hid_ts : TauCeti.taylorSeries (id : ℝ → ℝ) 0 = PowerSeries.X := by
    have hsub : (id : ℝ → ℝ) = fun z : ℝ ↦ z - 0 := by ext z; simp
    rw [hsub, TauCeti.taylorSeries_sub_const]
  have hf_ts : TauCeti.taylorSeries f 0 = PowerSeries.X - PowerSeries.X ^ 3 := by
    rw [hf_eq, TauCeti.taylorSeries_add hid_an (analyticAt_const.mul (hid_an.pow 3)),
      TauCeti.taylorSeries_mul analyticAt_const (hid_an.pow 3),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hid_an 3, hid_ts]
    simp [sub_eq_add_neg]
  have hg_ts : TauCeti.taylorSeries g 0 = 1 := by
    simp [g]
  have hq_ts : TauCeti.taylorSeries q 0 =
      PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.C 10 * PowerSeries.X ^ 4 +
        PowerSeries.C 3 * PowerSeries.X ^ 6 := by
    rw [hq_eq,
      TauCeti.taylorSeries_add
        ((analyticAt_const.mul (hid_an.pow 2)).add (analyticAt_const.mul (hid_an.pow 4)))
        (analyticAt_const.mul (hid_an.pow 6)),
      TauCeti.taylorSeries_add (analyticAt_const.mul (hid_an.pow 2))
        (analyticAt_const.mul (hid_an.pow 4)),
      TauCeti.taylorSeries_mul analyticAt_const (hid_an.pow 2),
      TauCeti.taylorSeries_mul analyticAt_const (hid_an.pow 4),
      TauCeti.taylorSeries_mul analyticAt_const (hid_an.pow 6),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hid_an 2, TauCeti.taylorSeries_pow hid_an 4,
      TauCeti.taylorSeries_pow hid_an 6, hid_ts]
  have hπ_ts : toeplitzSeries π = PowerSeries.C 3 + PowerSeries.X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n <;> simp [toeplitzSeries_def, π, PowerSeries.coeff_X_pow]
  have hF_ts : PowerSeries.mk (carlemanF f) = 1 - PowerSeries.X ^ 2 := by
    ext n
    rw [PowerSeries.coeff_mk, carlemanF_def, taylorCoeff_def, hf_ts]
    rcases n with _ | _ | _ | n <;> simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  have hG_ts : PowerSeries.mk (carlemanG g) = 1 := by
    ext n
    simp [carlemanG_def, taylorCoeff_def, hg_ts]
  have hQ_ts : PowerSeries.mk (fun k ↦ taylorCoeff q (k + 2)) =
      PowerSeries.C 3 + PowerSeries.C 10 * PowerSeries.X ^ 2 +
        PowerSeries.C 3 * PowerSeries.X ^ 4 := by
    ext n
    rw [PowerSeries.coeff_mk, taylorCoeff_def, hq_ts]
    rcases n with _ | _ | _ | _ | _ | n <;> simp [PowerSeries.coeff_X_pow]
  have hser0 : liftedRiccatiSeries f g q 1 π = 0 := by
    rw [liftedRiccatiSeries_def, hπ_ts, hF_ts, hG_ts, hQ_ts, inv_one, map_one]
    simp only [map_ofNat]
    ring
  have hquad : liftedRiccatiQuadEq f g q 1 π :=
    (liftedRiccatiQuadEq_iff_series f g q 1 π).2 hser0
  have hq0 : q 0 = 0 := by norm_num [q]
  have hq1 : deriv q 0 = 0 := by
    rw [← taylorCoeff_one, taylorCoeff_def, hq_ts]
    simp [PowerSeries.coeff_X_pow]
  have hq2 : 0 < taylorCoeff q 2 := by
    rw [taylorCoeff_def, hq_ts]
    norm_num [PowerSeries.coeff_X_pow]
  have hg0 : taylorCoeff g 0 ≠ 0 := by
    rw [taylorCoeff_def, hg_ts]
    norm_num
  have hG1 : matrixTransform (carlemanPi π) (carlemanG g) 1 = 0 := by
    rw [matrixTransform_carlemanPi_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [carlemanG_def, taylorCoeff_def, hg_ts, π]
    norm_num
  have hq4 : carlemanQ q 1 1 = 10 := by
    rw [carlemanQ_diag, taylorCoeff_def, hq_ts]
    norm_num [PowerSeries.coeff_X_pow]
  have h11 : liftedRiccatiMatrix f g q 1 (carlemanPi π) 1 1 ≠ 0 := by
    rw [liftedRiccatiMatrix_def]
    simp only [Nat.one_ne_zero, ↓reduceIte, hG1, hq4]
    norm_num
  refine ⟨f, g, q, 1, π, one_pos, by norm_num [f], hq0, hq1, hq2, hg0,
    fun x ↦ by dsimp [q]; positivity, hf_an, hg_an, hq_an, by norm_num [π],
    hquad, 1, 1, h11⟩

end FormalBridge

end Papers.arxiv_2610_04873
