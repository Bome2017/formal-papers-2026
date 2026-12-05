module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxin Liu, Jianxi Mao, "Preservation of
   log-concavity under Hadamard products", arXiv:2609.11589, https://arxiv.org/abs/2609.11589.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.11589/README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import Papers.arxiv_2609_11589.BernsteinKernel
public import Papers.arxiv_2609_11589.WPolynomial

import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Preservation of Log-Concavity Under Hadamard Products and Ehrhart Applications

This module completes the formalization of Liu and Mao's paper *Preservation of log-concavity
under Hadamard products* (`arXiv:2609.11589`), proving the main Hadamard-product preservation
theorem for $\mathcal{W}$-polynomials, extending it to finite products, verifying the sharpness
counterexample without the internal-zero-free hypothesis, and establishing the Ehrhart-theory
corollary for Cartesian products of lattice polytopes.

## Main declarations

* `Papers.«arxiv-2609.11589».hasLogConcaveCoeffs_WPoly_mul`: if $\mathcal{W}(p)$ and
  $\mathcal{W}(q)$ are LC-NIZ, then $\mathcal{W}(p q)$ is LC-NIZ.
* `Papers.«arxiv-2609.11589».hasLogConcaveCoeffs_WPoly_prod`: finite-product preservation of
  the LC-NIZ property for $\mathcal{W}(\prod_i p_i)$.
* `Papers.«arxiv-2609.11589».remark_sharpness_no_internal_zeros`: explicit example showing that
  internal zero-freeness cannot be dropped.
* `Papers.«arxiv-2609.11589».hasLogConcaveCoeffs_hStarPoly_prodPolytope`,
  `Papers.«arxiv-2609.11589».hasLogConcaveCoeffs_hStarPoly_piPolytope`: binary and arbitrary
  finite Cartesian products of lattice polytopes preserve the LC-NIZ property of
  $h^*$-polynomials.

## Source correspondence

* `PLC_Hadamard.tex`:
  - `\label{thm:main}` -> `hasLogConcaveCoeffs_WPoly_mul`, `hasLogConcaveCoeffs_WPoly_prod`
  - Remark in Section 4 (internal-zero sharpness example) -> `remark_sharpness_no_internal_zeros`
  - `\label{cor:cartesian-products}` -> `hasLogConcaveCoeffs_hStarPoly_prodPolytope`,
    `hasLogConcaveCoeffs_hStarPoly_piPolytope`
-/

@[expose] public section

open scoped Matrix Pointwise Polynomial

namespace Papers.arxiv_2609_11589

/-! ### 1. Main theorem: preservation of LC-NIZ under Hadamard products -/

private lemma reversed_slice_isLCNIZFin {n m d : ℕ} {w : Fin (m + 1) → ℝ}
    (hw : IsLCNIZFin w) (s : Fin (d + 1)) :
    IsLCNIZFin (fun j : Fin (n + 1) ↦ zeroExtendFin w ((s.1 : ℤ) - (j.1 : ℤ))) := by
  refine ⟨fun j ↦ zeroExtendFin_nonneg hw.1 _, fun i j k hij hjk hi hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hi' : (s.1 : ℤ) - (k.1 : ℤ) ≤ (s.1 : ℤ) - (j.1 : ℤ) := by
      have : k.1 ≥ j.1 := hjk; omega
    have hj' : (s.1 : ℤ) - (j.1 : ℤ) ≤ (s.1 : ℤ) - (i.1 : ℤ) := by
      have : j.1 ≥ i.1 := hij; omega
    exact hw.2.1.zeroExtendFin hi' hj' hk hi
  · have hminor := hw.2.2.zeroExtendFin_mul_le hw.1 hw.2.1
      (show (s.1 : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ (s.1 : ℤ) - ((k + 1 : ℕ) : ℤ) from le_rfl)
    rw [show (s.1 : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = (s.1 : ℤ) - ((k + 2 : ℕ) : ℤ) by omega,
      show (s.1 : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 = (s.1 : ℤ) - (k : ℤ) by omega, mul_comm, ← sq]
      at hminor
    exact hminor

private lemma diag_support_no_internal_zeros {d₁ d₂ : ℕ}
    {a : Fin (d₁ + 1) → ℝ} {b : Fin (d₂ + 1) → ℝ}
    (ha : IsLCNIZFin a) (hb : IsLCNIZFin b) :
    HasNoInternalZerosFin (fun k : Fin (d₁ + d₂ + 1) ↦
      (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a * HMatrix d₁ d₂ *
        (toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b)ᵀ) k k) := by
  intro k₁ k₂ k₃ hk12 hk23 hk1 hk3
  have hk12' : k₁.1 ≤ k₂.1 := hk12
  have hk23' : k₂.1 ≤ k₃.1 := hk23
  have hsum_pos : ∀ k : Fin (d₁ + d₂ + 1),
      0 < (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a * HMatrix d₁ d₂ *
        (toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b)ᵀ) k k ↔
      ∃ (i : Fin (d₂ + 1)) (j : Fin (d₁ + 1)),
        0 < zeroExtendFin a ((k.1 : ℤ) - (i.1 : ℤ)) ∧
          0 < zeroExtendFin b ((k.1 : ℤ) - (j.1 : ℤ)) := by
    intro k
    rw [toeplitzMat_mul_HMatrix_mul_transpose_apply]
    constructor
    · intro hpos
      by_contra hnot
      push Not at hnot
      have hle : ∑ i : Fin (d₂ + 1), ∑ j : Fin (d₁ + 1),
          HMatrix d₁ d₂ i j * zeroExtendFin a ((k.1 : ℤ) - (i.1 : ℤ)) *
            zeroExtendFin b ((k.1 : ℤ) - (j.1 : ℤ)) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
        have hH := (HMatrix_pos d₁ d₂ i j).le
        have ha0 := zeroExtendFin_nonneg ha.1 ((k.1 : ℤ) - (i.1 : ℤ))
        have hb0 := zeroExtendFin_nonneg hb.1 ((k.1 : ℤ) - (j.1 : ℤ))
        rcases eq_or_lt_of_le ha0 with haeq | hapos
        · rw [← haeq, mul_zero, zero_mul]
        · have hble := hnot i j hapos
          have hbeq : zeroExtendFin b ((k.1 : ℤ) - (j.1 : ℤ)) = 0 := le_antisymm hble hb0
          rw [hbeq, mul_zero]
      exact (not_lt.mpr hle) hpos
    · rintro ⟨i₀, j₀, hai₀, hbj₀⟩
      let f : Fin (d₂ + 1) → Fin (d₁ + 1) → ℝ := fun i j ↦
        HMatrix d₁ d₂ i j * zeroExtendFin a ((k.1 : ℤ) - (i.1 : ℤ)) *
          zeroExtendFin b ((k.1 : ℤ) - (j.1 : ℤ))
      have hf0 : ∀ i j, 0 ≤ f i j := fun i j ↦
        mul_nonneg (mul_nonneg (HMatrix_pos d₁ d₂ i j).le (zeroExtendFin_nonneg ha.1 _))
          (zeroExtendFin_nonneg hb.1 _)
      have hterm : 0 < f i₀ j₀ := mul_pos (mul_pos (HMatrix_pos d₁ d₂ i₀ j₀) hai₀) hbj₀
      have hinner : f i₀ j₀ ≤ ∑ j : Fin (d₁ + 1), f i₀ j :=
        Finset.single_le_sum (fun j _ ↦ hf0 i₀ j) (Finset.mem_univ j₀)
      have houter : (∑ j : Fin (d₁ + 1), f i₀ j) ≤ ∑ i : Fin (d₂ + 1), ∑ j : Fin (d₁ + 1), f i j :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf0 i j) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le hterm (hinner.trans houter)
  obtain ⟨i₁, j₁, ha1, hb1⟩ := (hsum_pos k₁).mp hk1
  obtain ⟨i₃, j₃, ha3, hb3⟩ := (hsum_pos k₃).mp hk3
  have hex_i : ∃ i₂ : Fin (d₂ + 1), 0 < zeroExtendFin a ((k₂.1 : ℤ) - (i₂.1 : ℤ)) := by
    let x₁ : ℤ := (k₁.1 : ℤ) - (i₁.1 : ℤ)
    let x₃ : ℤ := (k₃.1 : ℤ) - (i₃.1 : ℤ)
    rcases le_total x₁ x₃ with hx | hx
    · let y : ℤ := max x₁ ((k₂.1 : ℤ) - (d₂ : ℤ))
      have hy_lo : (k₂.1 : ℤ) - (d₂ : ℤ) ≤ y := le_max_right _ _
      have hy_hi : y ≤ (k₂.1 : ℤ) := max_le (by dsimp [x₁]; omega) (by omega)
      have hi₂_lt : ((k₂.1 : ℤ) - y).natAbs < d₂ + 1 := by omega
      refine ⟨⟨((k₂.1 : ℤ) - y).natAbs, hi₂_lt⟩, ?_⟩
      have heq : (k₂.1 : ℤ) - ((((k₂.1 : ℤ) - y).natAbs : ℕ) : ℤ) = y := by omega
      rw [heq]
      exact ha.2.1.zeroExtendFin (le_max_left _ _)
        (max_le hx (by dsimp [x₃]; have := i₃.isLt; omega)) ha1 ha3
    · have hi₂_lt : ((k₂.1 : ℤ) - x₁).natAbs < d₂ + 1 := by
        have := i₁.isLt; have := i₃.isLt; dsimp [x₁, x₃] at hx ⊢; omega
      refine ⟨⟨((k₂.1 : ℤ) - x₁).natAbs, hi₂_lt⟩, ?_⟩
      have heq : (k₂.1 : ℤ) - ((((k₂.1 : ℤ) - x₁).natAbs : ℕ) : ℤ) = x₁ := by
        dsimp [x₁] at hx ⊢; omega
      change 0 < zeroExtendFin a ((k₂.1 : ℤ) - ((((k₂.1 : ℤ) - x₁).natAbs : ℕ) : ℤ))
      rw [heq]
      exact ha1
  have hex_j : ∃ j₂ : Fin (d₁ + 1), 0 < zeroExtendFin b ((k₂.1 : ℤ) - (j₂.1 : ℤ)) := by
    let y₁ : ℤ := (k₁.1 : ℤ) - (j₁.1 : ℤ)
    let y₃ : ℤ := (k₃.1 : ℤ) - (j₃.1 : ℤ)
    rcases le_total y₁ y₃ with hy | hy
    · let y : ℤ := max y₁ ((k₂.1 : ℤ) - (d₁ : ℤ))
      have hy_lo : (k₂.1 : ℤ) - (d₁ : ℤ) ≤ y := le_max_right _ _
      have hy_hi : y ≤ (k₂.1 : ℤ) := max_le (by dsimp [y₁]; omega) (by omega)
      have hj₂_lt : ((k₂.1 : ℤ) - y).natAbs < d₁ + 1 := by omega
      refine ⟨⟨((k₂.1 : ℤ) - y).natAbs, hj₂_lt⟩, ?_⟩
      have heq : (k₂.1 : ℤ) - ((((k₂.1 : ℤ) - y).natAbs : ℕ) : ℤ) = y := by omega
      rw [heq]
      exact hb.2.1.zeroExtendFin (le_max_left _ _)
        (max_le hy (by dsimp [y₃]; have := j₃.isLt; omega)) hb1 hb3
    · have hj₂_lt : ((k₂.1 : ℤ) - y₁).natAbs < d₁ + 1 := by
        have := j₁.isLt; have := j₃.isLt; dsimp [y₁, y₃] at hy ⊢; omega
      refine ⟨⟨((k₂.1 : ℤ) - y₁).natAbs, hj₂_lt⟩, ?_⟩
      have heq : (k₂.1 : ℤ) - ((((k₂.1 : ℤ) - y₁).natAbs : ℕ) : ℤ) = y₁ := by
        dsimp [y₁] at hy ⊢; omega
      change 0 < zeroExtendFin b ((k₂.1 : ℤ) - ((((k₂.1 : ℤ) - y₁).natAbs : ℕ) : ℤ))
      rw [heq]
      exact hb1
  rcases hex_i with ⟨i₂, hi₂⟩
  rcases hex_j with ⟨j₂, hj₂⟩
  exact (hsum_pos k₂).mpr ⟨i₂, j₂, hi₂, hj₂⟩

private lemma hasLogConcaveCoeffsAt_zero :
    (0 : ℝ[X]).HasLogConcaveCoeffsAt 0 := by
  rw [hasLogConcaveCoeffsAt_iff_isLCNIZFin]
  refine ⟨Polynomial.degree_zero_le, fun _ ↦ le_rfl, ?_, isLogConcaveFin_of_le_two (by decide) _⟩
  intro i _ _ _ _ hi _
  simp at hi

private lemma hasLogConcaveCoeffsAt_one :
    (1 : ℝ[X]).HasLogConcaveCoeffsAt 0 := by
  rw [hasLogConcaveCoeffsAt_iff_isLCNIZFin]
  refine ⟨Polynomial.degree_one_le, fun i ↦ ?_, fun i j k _ _ hi _ ↦ by
      fin_cases i; fin_cases j; fin_cases k; exact hi,
    isLogConcaveFin_of_le_two (by decide) _⟩
  fin_cases i; simp

/-- Hadamard product identity for $\mathcal{W}(p q)$: multiplying $(1 - X)^{\deg p + \deg q + 1}$
by the Hadamard product $\sum_{n \ge 0} p(n) q(n) X^n$ recovers $\mathcal{W}(p q)$. -/
theorem WPoly_mul_hadamard_identity {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (p.natDegree + q.natDegree + 1) *
        PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ) * q.eval (n : ℝ)) =
      (WPoly (p * q) : PowerSeries ℝ) := by
  have hfun : (fun n : ℕ ↦ p.eval (n : ℝ) * q.eval (n : ℝ)) =
      fun n : ℕ ↦ (p * q).eval (n : ℝ) := by
    ext n; rw [Polynomial.eval_mul]
  rw [hfun, ← Polynomial.natDegree_mul hp hq]
  exact one_sub_X_pow_mul_mk_eval_eq_WPoly (p * q)

private lemma C_col_isLogConcaveFin {d₁ d₂ : ℕ} {a : Fin (d₁ + 1) → ℝ} {b : Fin (d₂ + 1) → ℝ}
    (ha : IsLCNIZFin a) (hb : IsLCNIZFin b) (s : Fin (d₁ + d₂ + 1)) :
    IsLogConcaveFin (fun r ↦
      (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a * HMatrix d₁ d₂ *
        (toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b)ᵀ) r s) := by
  let Ta := toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a
  let H := HMatrix d₁ d₂
  let β : Fin (d₁ + 1) → ℝ := fun j ↦ zeroExtendFin b ((s.1 : ℤ) - (j.1 : ℤ))
  have hcol_eq : (fun r ↦
      (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a * HMatrix d₁ d₂ *
        (toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b)ᵀ) r s) =
      Ta *ᵥ (H *ᵥ β) := by
    ext r
    rw [toeplitzMat_mul_HMatrix_mul_transpose_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ j : Fin (d₁ + 1), HMatrix d₁ d₂ i j * zeroExtendFin a ((r.1 : ℤ) - (i.1 : ℤ)) *
        zeroExtendFin b ((s.1 : ℤ) - (j.1 : ℤ))) = Ta r i * (H *ᵥ β) i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Ta, H, β]
    rw [toeplitzMat_apply]
    ring
  rw [hcol_eq]
  have hHb : IsLCNIZFin (H *ᵥ β) :=
    HMatrix_mulVec_isLCNIZFin (d₁ := d₁) (d₂ := d₂) (w := β)
      (reversed_slice_isLCNIZFin (n := d₁) hb s)
  exact (toeplitzMat_mulVec_isLCNIZFin ha hHb).2.2

private lemma C_row_isLogConcaveFin {d₁ d₂ : ℕ} {a : Fin (d₁ + 1) → ℝ} {b : Fin (d₂ + 1) → ℝ}
    (ha : IsLCNIZFin a) (hb : IsLCNIZFin b) (r : Fin (d₁ + d₂ + 1)) :
    IsLogConcaveFin (fun s ↦
      (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a * HMatrix d₁ d₂ *
        (toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b)ᵀ) r s) := by
  let Tb := toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b
  let H := HMatrix d₁ d₂
  let α : Fin (d₂ + 1) → ℝ := fun i ↦ zeroExtendFin a ((r.1 : ℤ) - (i.1 : ℤ))
  have hrow_eq : (fun s ↦
      (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a * HMatrix d₁ d₂ *
        (toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b)ᵀ) r s) =
      Tb *ᵥ (Hᵀ *ᵥ α) := by
    ext s
    rw [toeplitzMat_mul_HMatrix_mul_transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (∑ i : Fin (d₂ + 1), HMatrix d₁ d₂ i j * zeroExtendFin a ((r.1 : ℤ) - (i.1 : ℤ)) *
        zeroExtendFin b ((s.1 : ℤ) - (j.1 : ℤ))) = Tb s j * (Hᵀ *ᵥ α) j
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Tb, H, α]
    rw [toeplitzMat_apply, Matrix.transpose_apply]
    ring
  rw [hrow_eq]
  have hHa : IsLCNIZFin (Hᵀ *ᵥ α) :=
    HMatrix_transpose_mulVec_isLCNIZFin (d₁ := d₁) (d₂ := d₂) (w := α)
      (reversed_slice_isLCNIZFin (n := d₂) ha r)
  have hTb : IsLogConcaveFin
      (toeplitzMat (d₂ + d₁ + 1) (d₁ + 1) b *ᵥ (Hᵀ *ᵥ α)) :=
    (toeplitzMat_mulVec_isLCNIZFin hb hHa).2.2
  have hcast : ∀ s : Fin (d₁ + d₂ + 1),
      (Tb *ᵥ (Hᵀ *ᵥ α)) s =
        (toeplitzMat (d₂ + d₁ + 1) (d₁ + 1) b *ᵥ (Hᵀ *ᵥ α))
          (Fin.cast (by omega) s) := fun s ↦ by
    simp only [Matrix.mulVec, dotProduct, Tb, H, toeplitzMat_apply, Fin.val_cast]
  intro k hk
  have hstep := hTb k (by omega)
  rw [hcast ⟨k, by omega⟩, hcast ⟨k + 2, hk⟩, hcast ⟨k + 1, by omega⟩]
  simpa only [Fin.cast_mk] using hstep

/-- Main theorem: if $\mathcal{W}(p)$ and $\mathcal{W}(q)$ are log-concave with no internal zeros
(LC-NIZ), then $\mathcal{W}(p q)$ is LC-NIZ. -/
theorem hasLogConcaveCoeffs_WPoly_mul {p q : ℝ[X]}
    (hp : (WPoly p).HasLogConcaveCoeffsAt (WPoly p).natDegree)
    (hq : (WPoly q).HasLogConcaveCoeffsAt (WPoly q).natDegree) :
    (WPoly (p * q)).HasLogConcaveCoeffsAt (WPoly (p * q)).natDegree := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [zero_mul, WPoly_zero, Polynomial.natDegree_zero]
    exact hasLogConcaveCoeffsAt_zero
  by_cases hq0 : q = 0
  · subst hq0
    rw [mul_zero, WPoly_zero, Polynomial.natDegree_zero]
    exact hasLogConcaveCoeffsAt_zero
  have hp' : (WPoly p).HasLogConcaveCoeffsAt p.natDegree :=
    (hasLogConcaveCoeffsAt_iff_of_natDegree_le (natDegree_WPoly_le p)).mpr hp
  have hq' : (WPoly q).HasLogConcaveCoeffsAt q.natDegree :=
    (hasLogConcaveCoeffsAt_iff_of_natDegree_le (natDegree_WPoly_le q)).mpr hq
  have ha : IsLCNIZFin (fun r : Fin (p.natDegree + 1) ↦ (WPoly p).coeff r.1) :=
    (hasLogConcaveCoeffsAt_iff_isLCNIZFin.mp hp').2
  have hb : IsLCNIZFin (fun s : Fin (q.natDegree + 1) ↦ (WPoly q).coeff s.1) :=
    (hasLogConcaveCoeffsAt_iff_isLCNIZFin.mp hq').2
  let d₁ := p.natDegree
  let d₂ := q.natDegree
  let a : Fin (d₁ + 1) → ℝ := fun r ↦ (WPoly p).coeff r.1
  let b : Fin (d₂ + 1) → ℝ := fun s ↦ (WPoly q).coeff s.1
  let Ta := toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a
  let Tb := toeplitzMat (d₁ + d₂ + 1) (d₁ + 1) b
  let H := HMatrix d₁ d₂
  let C : Matrix (Fin (d₁ + d₂ + 1)) (Fin (d₁ + d₂ + 1)) ℝ := Ta * H * Tbᵀ
  have hC_rr2 : C.IsSignRegularOfOrderWith 2 rr2Sign := by
    have hTa_tp2 : Ta.IsTotallyNonnegOfOrder 2 := ha.toeplitzMat_isTotallyNonnegOfOrder_two _ _
    have hTb_tp2 : Tb.IsTotallyNonnegOfOrder 2 := hb.toeplitzMat_isTotallyNonnegOfOrder_two _ _
    have hTbT_tp2 : Tbᵀ.IsTotallyNonnegOfOrder 2 := by
      rw [← Matrix.isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder] at hTb_tp2 ⊢
      exact hTb_tp2.transpose
    have hTH_rr2 : (Ta * H).IsSignRegularOfOrderWith 2 rr2Sign :=
      isTotallyNonnegOfOrder_two_mul_rr2 hTa_tp2 (HMatrix_isSignRegularOfOrderWith_two d₁ d₂)
    exact rr2_mul_isTotallyNonnegOfOrder_two hTH_rr2 hTbT_tp2
  have hdiag : IsLCNIZFin (fun k ↦ C k k) :=
    diagonal_isLCNIZFin_of_rr2 hC_rr2 (C_row_isLogConcaveFin ha hb)
      (C_col_isLogConcaveFin ha hb) (diag_support_no_internal_zeros ha hb)
  have hdiag_eq : (fun k : Fin (d₁ + d₂ + 1) ↦ (WPoly (p * q)).coeff k.1) = fun k ↦ C k k := by
    ext k
    exact coeff_WPoly_mul_eq_diag_toeplitz_HMatrix hp0 hq0 k
  have hW_deg : (WPoly (p * q)).HasLogConcaveCoeffsAt (d₁ + d₂) := by
    rw [hasLogConcaveCoeffsAt_iff_isLCNIZFin]
    refine ⟨(degree_WPoly_le (p * q)).trans
      (WithBot.coe_le_coe.mpr (Polynomial.natDegree_mul hp0 hq0).le), ?_⟩
    rwa [hdiag_eq]
  have hW_nat : (WPoly (p * q)).natDegree ≤ d₁ + d₂ :=
    (natDegree_WPoly_le (p * q)).trans (Polynomial.natDegree_mul hp0 hq0).le
  exact (hasLogConcaveCoeffsAt_iff_of_natDegree_le hW_nat).mp hW_deg

/-- Finite-product preservation of the LC-NIZ property under `WPoly`: if `WPoly (f a)` is LC-NIZ
for every `a ∈ s`, then `WPoly (∏ a ∈ s, f a)` is LC-NIZ. -/
theorem hasLogConcaveCoeffs_WPoly_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ a ∈ s, (WPoly (f a)).HasLogConcaveCoeffsAt (WPoly (f a)).natDegree) :
    (WPoly (∏ a ∈ s, f a)).HasLogConcaveCoeffsAt (WPoly (∏ a ∈ s, f a)).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : WPoly 1 = 1 := by
      have hpre : Polynomial.preHilbertPoly ℝ 0 0 = 1 := by
        ext x; simp [Polynomial.preHilbertPoly]
      conv_lhs => rw [← hpre]
      rw [WPoly_preHilbertPoly 0 0 le_rfl, pow_zero]
    rw [h1, Polynomial.natDegree_one]
    exact hasLogConcaveCoeffsAt_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasLogConcaveCoeffs_WPoly_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### 2. Sharpness counterexample without internal zero-freeness -/

/-- Explicit sharpness example: for $p(t) = \binom{t + 3}{3} + \binom{t}{3}$ and $q(t) = t$,
we have $\mathcal{W}(p)(x) = 1 + x^3$ and $\mathcal{W}(q)(x) = x$ (both log-concave, with
$\mathcal{W}(p)$ having internal zeros), whereas $\mathcal{W}(p q)(x) = 4 x + 3 x^3 + x^4$ fails to
be log-concave. -/
theorem remark_sharpness_no_internal_zeros :
    let p : ℝ[X] := Polynomial.preHilbertPoly ℝ 3 0 + Polynomial.preHilbertPoly ℝ 3 3
    let q : ℝ[X] := Polynomial.X
    WPoly p = 1 + Polynomial.X ^ 3 ∧
      WPoly q = Polynomial.X ∧
      IsLogConcaveFin (fun i : Fin 4 ↦ (WPoly p).coeff i.1) ∧
      ¬ HasNoInternalZerosFin (fun i : Fin 4 ↦ (WPoly p).coeff i.1) ∧
      (WPoly q).HasLogConcaveCoeffsAt (WPoly q).natDegree ∧
      WPoly (p * q) = 4 • Polynomial.X + 3 • Polynomial.X ^ 3 + Polynomial.X ^ 4 ∧
      ¬ (WPoly (p * q)).HasLogConcaveCoeffsAt (WPoly (p * q)).natDegree := by
  let p : ℝ[X] := Polynomial.preHilbertPoly ℝ 3 0 + Polynomial.preHilbertPoly ℝ 3 3
  let q : ℝ[X] := Polynomial.X
  have hp_deg : p.natDegree = 3 := by
    have h0 : (Polynomial.preHilbertPoly ℝ 3 0).natDegree = 3 :=
      Polynomial.natDegree_preHilbertPoly ℝ 3 0
    have h3 : (Polynomial.preHilbertPoly ℝ 3 3).natDegree = 3 :=
      Polynomial.natDegree_preHilbertPoly ℝ 3 3
    have hle : p.natDegree ≤ 3 :=
      Polynomial.natDegree_add_le_of_degree_le h0.le h3.le
    have hlead : p.coeff 3 ≠ 0 := by
      have hc0 : (Polynomial.preHilbertPoly ℝ 3 0).coeff 3 = (6 : ℝ)⁻¹ := by
        simpa [Nat.factorial] using Polynomial.coeff_preHilbertPoly_self ℝ 3 0
      have hc3 : (Polynomial.preHilbertPoly ℝ 3 3).coeff 3 = (6 : ℝ)⁻¹ := by
        simpa [Nat.factorial] using Polynomial.coeff_preHilbertPoly_self ℝ 3 3
      dsimp only [p]; rw [Polynomial.coeff_add, hc0, hc3]; norm_num
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlead)
  have hWp : WPoly p = 1 + Polynomial.X ^ 3 := by
    rw [WPoly_def, hp_deg]
    dsimp only [p]
    rw [WPolyAt_add, WPolyAt_preHilbertPoly 3 0 (by omega),
      WPolyAt_preHilbertPoly 3 3 (by omega), pow_zero]
  have hWq : WPoly q = Polynomial.X := by
    have hq_eq : q = Polynomial.preHilbertPoly ℝ 1 1 := by
      ext k
      simp [q, Polynomial.preHilbertPoly]
    rw [hq_eq, WPoly_preHilbertPoly 1 1 le_rfl, pow_one]
  have hq_deg : q.natDegree = 1 := Polynomial.natDegree_X
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
  have hq_ne : q ≠ 0 := Polynomial.X_ne_zero
  have hWpq : WPoly (p * q) = 4 • Polynomial.X + 3 • Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    ext k
    by_cases hk : k ≤ 4
    · have hc := coeff_WPoly_mul_eq_sum hp_ne hq_ne
        (show k ≤ p.natDegree + q.natDegree by omega)
      rw [hp_deg, hq_deg, hWp, hWq] at hc
      rw [hc]
      interval_cases k <;>
        simp [Finset.sum_range_succ, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · have hgt : (WPoly (p * q)).natDegree < k := by
        have h1 : (WPoly (p * q)).natDegree ≤ (p * q).natDegree := natDegree_WPoly_le (p * q)
        have h2 : (p * q).natDegree ≤ 4 := by
          rw [Polynomial.natDegree_mul hp_ne hq_ne, hp_deg, hq_deg]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      symm
      simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      split_ifs <;> first | omega | norm_num
  refine ⟨hWp, hWq, ?_, ?_, ?_, hWpq, ?_⟩
  · intro k hk
    have hk' : k < 2 := by omega
    rw [hWp]
    interval_cases k <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  · intro hnoz
    have h0 : 0 < (WPoly p).coeff 0 := by rw [hWp]; simp
    have h3 : 0 < (WPoly p).coeff 3 := by
      rw [hWp, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      norm_num
    have h1 := hnoz (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (k := ⟨3, by decide⟩)
      (by decide) (by decide) h0 h3
    dsimp only at h1
    rw [hWp, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at h1
    norm_num at h1
  · rw [hWq, Polynomial.natDegree_X, hasLogConcaveCoeffsAt_iff_isLCNIZFin]
    refine ⟨Polynomial.degree_X_le, fun i ↦ ?_, fun i j k hij hjk hi hk ↦ ?_,
      isLogConcaveFin_of_le_two le_rfl _⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals first | exact hi | exact hk | exact absurd hij (by decide) |
        exact absurd hjk (by decide)
  · intro hlc
    have hdeg_Wpq : (WPoly (p * q)).natDegree = 4 := by
      rw [hWpq]
      have h4 : (4 • Polynomial.X + 3 • Polynomial.X ^ 3 + Polynomial.X ^ 4 : ℝ[X]).coeff 4 = 1 :=
        by simp [Polynomial.coeff_X]
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [h4]; exact one_ne_zero))
      refine Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega)))
          ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_X_pow_le 3 |>.trans
            (by omega))))
        (Polynomial.natDegree_X_pow_le 4)
    rw [hdeg_Wpq] at hlc
    have hstep := (hasLogConcaveCoeffsAt_iff_isLCNIZFin.mp hlc).2.2.2 1 (by decide)
    rw [hWpq] at hstep
    simp [Polynomial.coeff_X] at hstep
    norm_num at hstep

/-! ### 3. Ehrhart-theory corollary for Cartesian products of lattice polytopes -/

private lemma ehrhartPoly_natDegree_eq_affineDim {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty) {p : ℝ[X]}
    (hpdeg : p.natDegree ≤ LatticePolytope.affineDim (LatticePolytope.latticePolytope S))
    (hpeval : ∀ q : ℕ, (LatticePolytope.ehrCount (LatticePolytope.latticePolytope S) q : ℝ) =
      p.eval (q : ℝ)) :
    p.natDegree = LatticePolytope.affineDim (LatticePolytope.latticePolytope S) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Tset, hTS, hspanT, hAffT⟩ :=
    exists_affineIndependent ℝ (ι → ℝ) (LatticePolytope.intCast '' (S : Set (ι → ℤ)))
  let T : Finset (ι → ℤ) := S.filter fun z ↦ LatticePolytope.intCast z ∈ Tset
  have hT_sub : T ⊆ S := Finset.filter_subset _ S
  have hT_img : LatticePolytope.intCast '' (T : Set (ι → ℤ)) = Tset := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, T]
    constructor
    · rintro ⟨z, ⟨_, hzx⟩, rfl⟩; exact hzx
    · intro hx
      obtain ⟨z, hzS, rfl⟩ := hTS hx
      exact ⟨z, ⟨hzS, hx⟩, rfl⟩
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    have hTe_img : Tset = ∅ := by rw [← hT_img, hTe, Finset.coe_empty, Set.image_empty]
    rcases hS with ⟨z₀, hz₀⟩
    have hz₀_mem : LatticePolytope.intCast z₀ ∈
        affineSpan ℝ (LatticePolytope.intCast '' (S : Set (ι → ℤ))) :=
      subset_affineSpan ℝ _ ⟨z₀, hz₀, rfl⟩
    rw [← hspanT, hTe_img] at hz₀_mem
    have hbot : affineSpan ℝ (∅ : Set (ι → ℝ)) = ⊥ := (affineSpan_eq_bot ℝ).mpr rfl
    rw [hbot] at hz₀_mem
    exact hz₀_mem
  have hT_aff : AffineIndependent ℝ (fun v : T ↦ LatticePolytope.intCast v.1) := by
    have hinj : Function.Injective (fun v : T ↦ LatticePolytope.intCast v.1) :=
      fun u v huv ↦ Subtype.ext (LatticePolytope.intCast_injective huv)
    rw [← affineIndepOn_id_range_iff hinj]
    have hrange : Set.range (fun v : T ↦ LatticePolytope.intCast v.1) = Tset := by
      rw [← hT_img]; ext; simp
    rw [hrange]
    exact hAffT
  have hdim_eq : LatticePolytope.affineDim (LatticePolytope.latticePolytope T) =
      LatticePolytope.affineDim (LatticePolytope.latticePolytope S) := by
    rw [LatticePolytope.affineDim_def, LatticePolytope.affineDim_def,
      LatticePolytope.vectorSpan_latticePolytope, LatticePolytope.vectorSpan_latticePolytope,
      ← direction_affineSpan, ← direction_affineSpan, hT_img, hspanT]
  set d := LatticePolytope.affineDim (LatticePolytope.latticePolytope S)
  have hT_hstar_pos :
      0 < (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope T)).eval 1 := by
    rw [LatticePolytope.hStarPoly_latticePolytope_of_affineIndependent hT_ne hT_aff,
      Polynomial.eval_finsetSum]
    refine Finset.sum_pos' (fun _ _ ↦ by simp) ?_
    refine ⟨0, (LatticePolytope.finite_halfOpenParallelepiped T).mem_toFinset.mpr
      (LatticePolytope.zero_mem_halfOpenParallelepiped T), by simp⟩
  have hT_lim := LatticePolytope.tendsto_ehrCount_div_pow_eval_one_hStarPoly
    (LatticePolytope.hasEhrhartRationalSeries_of_affineIndependent hT_ne hT_aff)
  rw [hdim_eq] at hT_lim
  have hS_lim := LatticePolytope.tendsto_ehrCount_div_pow_eval_one_hStarPoly
    (LatticePolytope.hasEhrhartRationalSeries_latticePolytope hS)
  have hT_le_S : (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope T)).eval 1 /
      (d.factorial : ℝ) ≤
      (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope S)).eval 1 /
        (d.factorial : ℝ) := by
    refine le_of_tendsto_of_tendsto hT_lim hS_lim (Filter.Eventually.of_forall fun q ↦ ?_)
    have hlat_mono : LatticePolytope.latticeSet (LatticePolytope.latticePolytope T) q ⊆
        LatticePolytope.latticeSet (LatticePolytope.latticePolytope S) q :=
      fun z hz ↦ Set.smul_set_mono (LatticePolytope.latticePolytope_mono hT_sub) hz
    have hncard_le : LatticePolytope.ehrCount (LatticePolytope.latticePolytope T) q ≤
        LatticePolytope.ehrCount (LatticePolytope.latticePolytope S) q :=
      Set.ncard_le_ncard hlat_mono
        (LatticePolytope.finite_latticeSet_of_isBounded
          (LatticePolytope.isBounded_latticePolytope S) q)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hncard_le) (by positivity)
  have hp_lim : Filter.Tendsto (fun q : ℕ ↦ p.eval (q : ℝ) / (q : ℝ) ^ d)
      Filter.atTop (nhds (p.coeff d)) := by
    have hpoly_eq : ∀ q : ℕ, p.eval (q : ℝ) = ∑ j ∈ Finset.range (d + 1), p.coeff j * (q : ℝ) ^ j :=
      fun q ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpdeg) (q : ℝ)
    have hterm : Filter.Tendsto (fun q : ℕ ↦ ∑ j ∈ Finset.range (d + 1),
        (p.coeff j * ((q : ℝ) ^ j / (q : ℝ) ^ d))) Filter.atTop
        (nhds (∑ j ∈ Finset.range (d + 1), if j = d then p.coeff d else 0)) := by
      refine tendsto_finsetSum (Finset.range (d + 1)) fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hjd with rfl | hj_lt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        refine (tendsto_const_nhds (x := p.coeff d)).congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with q hq
        have hq0 : (q : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hq.ne')
        rw [div_self hq0, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_lt.ne]
        have hdiv : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ j / (q : ℝ) ^ d)
            Filter.atTop (nhds 0) := by
          have hsub : Filter.Tendsto (fun q : ℕ ↦ ((q : ℝ) ^ (d - j))⁻¹)
              Filter.atTop (nhds 0) :=
            ((Filter.tendsto_pow_atTop (by omega : d - j ≠ 0)).comp
              tendsto_natCast_atTop_atTop).inv_tendsto_atTop
          refine hsub.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 0] with q hq
          have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          have hd_eq : d = j + (d - j) := by omega
          conv_rhs => rw [hd_eq, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero j hq0), one_div]
        simpa using (tendsto_const_nhds (x := p.coeff j)).mul hdiv
    have hsum_eq : (∑ j ∈ Finset.range (d + 1), if j = d then p.coeff d else 0) = p.coeff d := by
      simp [Finset.mem_range.mpr (Nat.lt_succ_self d)]
    rw [hsum_eq] at hterm
    refine hterm.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with q _
    rw [hpoly_eq q, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hS_lim_p : Filter.Tendsto (fun q : ℕ ↦ p.eval (q : ℝ) / (q : ℝ) ^ d) Filter.atTop
      (nhds ((LatticePolytope.hStarPoly (LatticePolytope.latticePolytope S)).eval 1 /
        (d.factorial : ℝ))) :=
    hS_lim.congr fun q ↦ by rw [hpeval q]
  have hcoeff_eq : p.coeff d =
      (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope S)).eval 1 /
        (d.factorial : ℝ) :=
    tendsto_nhds_unique hp_lim hS_lim_p
  have hcoeff_pos : 0 < p.coeff d := by
    rw [hcoeff_eq]
    exact lt_of_lt_of_le (div_pos hT_hstar_pos (by positivity)) hT_le_S
  exact le_antisymm hpdeg (Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne')

private lemma isLatticePolytope_nonempty_hStarPoly_eq_WPoly {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} (hP : LatticePolytope.IsLatticePolytope P) (hPne : P.Nonempty) :
    ∃ p : ℝ[X], p.natDegree = LatticePolytope.affineDim P ∧
      (∀ q : ℕ, (LatticePolytope.ehrCount P q : ℝ) = p.eval (q : ℝ)) ∧
      LatticePolytope.hStarPoly P = WPoly p := by
  rcases hP with ⟨S, rfl⟩
  rw [← LatticePolytope.latticePolytope_def] at hPne ⊢
  have hS : S.Nonempty := LatticePolytope.latticePolytope_nonempty_iff.mp hPne
  obtain ⟨p, hpdeg, hpeval⟩ := LatticePolytope.exists_ehrhartPoly_latticePolytope hS
  have hp_eq := ehrhartPoly_natDegree_eq_affineDim hS hpdeg hpeval
  refine ⟨p, hp_eq, hpeval, ?_⟩
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (p.natDegree + 1) *
      PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) =
      (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope S) : PowerSeries ℝ) := by
    have hehr : PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) =
        LatticePolytope.ehrhartSeries (LatticePolytope.latticePolytope S) := by
      ext q; rw [PowerSeries.coeff_mk, LatticePolytope.coeff_ehrhartSeries, hpeval q]
    rw [hehr, hp_eq]
    exact LatticePolytope.hasEhrhartRationalSeries_iff.mp
      (LatticePolytope.hasEhrhartRationalSeries_latticePolytope hS)
  have hw_deg : (LatticePolytope.hStarPoly (LatticePolytope.latticePolytope S)).natDegree ≤
      p.natDegree :=
    (LatticePolytope.natDegree_hStarPoly_le (LatticePolytope.latticePolytope S)).trans hp_eq.symm.le
  exact WPoly_unique hw_deg hser

private lemma hStarPoly_empty_hasLogConcaveCoeffs {ι : Type*} :
    (LatticePolytope.hStarPoly (∅ : Set (ι → ℝ))).HasLogConcaveCoeffsAt
      (LatticePolytope.hStarPoly (∅ : Set (ι → ℝ))).natDegree := by
  have hehr0 : LatticePolytope.ehrhartSeries (∅ : Set (ι → ℝ)) = 0 := by
    ext q
    rw [LatticePolytope.coeff_ehrhartSeries, map_zero, LatticePolytope.ehrCount_def,
      LatticePolytope.latticeSet_def, Set.smul_set_empty]
    simp
  have hh0 : LatticePolytope.hStarPoly (∅ : Set (ι → ℝ)) = 0 := by
    ext j
    by_cases hj : j ≤ LatticePolytope.affineDim (∅ : Set (ι → ℝ))
    · rw [LatticePolytope.hStarPoly_def, LatticePolytope.coeff_hStarPolyAt_of_le _ _ hj,
        hehr0, mul_zero, map_zero, Polynomial.coeff_zero]
    · rw [LatticePolytope.hStarPoly_def,
        LatticePolytope.coeff_hStarPolyAt_of_gt _ _ (Nat.lt_of_not_ge hj), Polynomial.coeff_zero]
  rw [hh0, Polynomial.natDegree_zero]
  exact hasLogConcaveCoeffsAt_zero

private lemma latticePolytope_prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hQ : LatticePolytope.IsLatticePolytope Q) :
    LatticePolytope.IsLatticePolytope (LatticePolytope.prodPolytope P Q) := by
  classical
  rcases hP with ⟨S, rfl⟩
  rcases hQ with ⟨T, rfl⟩
  refine ⟨(S ×ˢ T).image (fun uv ↦ Sum.elim uv.1 uv.2), ?_⟩
  rw [LatticePolytope.prodPolytope_convexHull]
  congr 1
  ext x
  simp only [LatticePolytope.mem_prodPolytope, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, hxu⟩, ⟨v, hv, hxv⟩⟩
    refine ⟨Sum.elim u v, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, funext fun t ↦ ?_⟩
    cases t with
    | inl i => exact congrFun hxu i
    | inr j => exact congrFun hxv j
  · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact ⟨⟨u, hu, funext fun _ ↦ rfl⟩, ⟨v, hv, funext fun _ ↦ rfl⟩⟩

private lemma hasEhrhartRationalSeries_of_isLatticePolytope {ι : Type*} [Finite ι]
    {P : Set (ι → ℝ)} (hP : LatticePolytope.IsLatticePolytope P) (hPne : P.Nonempty) :
    LatticePolytope.HasEhrhartRationalSeries P := by
  rcases hP with ⟨S, rfl⟩
  rw [← LatticePolytope.latticePolytope_def] at hPne ⊢
  exact LatticePolytope.hasEhrhartRationalSeries_latticePolytope
    (LatticePolytope.latticePolytope_nonempty_iff.mp hPne)

/-- Binary Ehrhart corollary: if $P \subseteq \mathbb{R}^\iota$ and
$Q \subseteq \mathbb{R}^\kappa$ are lattice polytopes whose $h^*$-polynomials $h^*(P)$ and
$h^*(Q)$ are LC-NIZ, then $h^*(P \times Q)$ is also LC-NIZ. -/
theorem hasLogConcaveCoeffs_hStarPoly_prodPolytope {ι κ : Type*} [Finite ι] [Finite κ]
    {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : LatticePolytope.IsLatticePolytope P) (hQ : LatticePolytope.IsLatticePolytope Q)
    (hPlc :
      (LatticePolytope.hStarPoly P).HasLogConcaveCoeffsAt (LatticePolytope.hStarPoly P).natDegree)
    (hQlc :
      (LatticePolytope.hStarPoly Q).HasLogConcaveCoeffsAt (LatticePolytope.hStarPoly Q).natDegree) :
    (LatticePolytope.hStarPoly (LatticePolytope.prodPolytope P Q)).HasLogConcaveCoeffsAt
      (LatticePolytope.hStarPoly (LatticePolytope.prodPolytope P Q)).natDegree := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · have hemp : LatticePolytope.prodPolytope (∅ : Set (ι → ℝ)) Q = ∅ := by
      ext x; simp
    rw [hemp]
    exact hStarPoly_empty_hasLogConcaveCoeffs
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · have hemp : LatticePolytope.prodPolytope P (∅ : Set (κ → ℝ)) = ∅ := by
      ext x; simp
    rw [hemp]
    exact hStarPoly_empty_hasLogConcaveCoeffs
  obtain ⟨p, hpdeg, hpeval, hhp⟩ := isLatticePolytope_nonempty_hStarPoly_eq_WPoly hP hPne
  obtain ⟨q, hqdeg, hqeval, hhq⟩ := isLatticePolytope_nonempty_hStarPoly_eq_WPoly hQ hQne
  rw [hhp] at hPlc
  rw [hhq] at hQlc
  have hmain := hasLogConcaveCoeffs_WPoly_mul hPlc hQlc
  have hprod_dim : LatticePolytope.affineDim (LatticePolytope.prodPolytope P Q) =
      (p * q).natDegree := by
    have hp_ne : p ≠ 0 := fun h ↦ by
      have h0 := hpeval 0
      rw [LatticePolytope.ehrCount_zero hPne, h, Polynomial.eval_zero] at h0
      norm_num at h0
    have hq_ne : q ≠ 0 := fun h ↦ by
      have h0 := hqeval 0
      rw [LatticePolytope.ehrCount_zero hQne, h, Polynomial.eval_zero] at h0
      norm_num at h0
    rw [LatticePolytope.affineDim_prodPolytope hPne hQne, ← hpdeg, ← hqdeg,
      Polynomial.natDegree_mul hp_ne hq_ne]
  have hrat_prod :
      LatticePolytope.HasEhrhartRationalSeries (LatticePolytope.prodPolytope P Q) :=
    (hasEhrhartRationalSeries_of_isLatticePolytope hP hPne).prodPolytope hPne hQne
      hP.isBounded hQ.isBounded (hasEhrhartRationalSeries_of_isLatticePolytope hQ hQne)
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ ((p * q).natDegree + 1) *
      PowerSeries.mk (fun n : ℕ ↦ (p * q).eval (n : ℝ)) =
      (LatticePolytope.hStarPoly (LatticePolytope.prodPolytope P Q) : PowerSeries ℝ) := by
    have hehr : PowerSeries.mk (fun n : ℕ ↦ (p * q).eval (n : ℝ)) =
        LatticePolytope.ehrhartSeries (LatticePolytope.prodPolytope P Q) := by
      ext n
      rw [PowerSeries.coeff_mk, LatticePolytope.coeff_ehrhartSeries,
        LatticePolytope.ehrCount_prodPolytope hP.isBounded hQ.isBounded, Nat.cast_mul,
        hpeval n, hqeval n, Polynomial.eval_mul]
    rw [hehr, ← hprod_dim]
    exact LatticePolytope.hasEhrhartRationalSeries_iff.mp hrat_prod
  have hdeg_le : (LatticePolytope.hStarPoly (LatticePolytope.prodPolytope P Q)).natDegree ≤
      (p * q).natDegree :=
    (LatticePolytope.natDegree_hStarPoly_le _).trans hprod_dim.le
  have hW_eq : LatticePolytope.hStarPoly (LatticePolytope.prodPolytope P Q) = WPoly (p * q) :=
    WPoly_unique hdeg_le hser
  rw [hW_eq]
  exact hmain

private def piInsertEquiv {α : Type*} [DecidableEq α] (ι : α → Type*) {a : α} {s : Finset α}
    (ha : a ∉ s) :
    ι a ⊕ (Σ x : s, ι x.1) ≃ Σ x : ↑(insert a s), ι x.1 where
  toFun u :=
    match u with
    | Sum.inl i => ⟨⟨a, Finset.mem_insert_self a s⟩, i⟩
    | Sum.inr ⟨x, i⟩ => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, i⟩
  invFun p :=
    if hxa : p.1.1 = a then Sum.inl (hxa ▸ p.2)
    else Sum.inr ⟨⟨p.1.1, (Finset.mem_insert.mp p.1.2).resolve_left hxa⟩, p.2⟩
  left_inv u := by
    cases u with
    | inl i => simp
    | inr xi =>
      rcases xi with ⟨⟨x, hx⟩, i⟩
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp [hxa]
  right_inv p := by
    rcases p with ⟨⟨x, hx⟩, i⟩
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]

private lemma piPolytope_insert {α : Type*} [DecidableEq α] {ι : α → Type*}
    (P : ∀ a, Set (ι a → ℝ)) {a : α} {s : Finset α} (ha : a ∉ s) :
    LatticePolytope.piPolytope (fun x : ↑(insert a s) ↦ P x.1) =
      LatticePolytope.reindexPolytope (piInsertEquiv ι ha)
        (LatticePolytope.prodPolytope (P a) (LatticePolytope.piPolytope (fun x : s ↦ P x.1))) := by
  ext y
  rw [LatticePolytope.mem_piPolytope, LatticePolytope.mem_reindexPolytope,
    LatticePolytope.mem_prodPolytope]
  constructor
  · intro hy
    refine ⟨?_, fun x ↦ ?_⟩
    · exact hy ⟨a, Finset.mem_insert_self a s⟩
    · exact hy ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  · rintro ⟨hya, hys⟩ ⟨x, hx⟩
    by_cases hxa : x = a
    · subst hxa
      exact hya
    · have hxs : x ∈ s := (Finset.mem_insert.mp hx).resolve_left hxa
      exact hys ⟨x, hxs⟩

private lemma hStarPoly_reindexPolytope {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    LatticePolytope.hStarPoly (LatticePolytope.reindexPolytope e P) =
      LatticePolytope.hStarPoly P := by
  rw [LatticePolytope.hStarPoly_def, LatticePolytope.hStarPoly_def,
    LatticePolytope.affineDim_reindexPolytope]
  ext j
  by_cases hj : j ≤ LatticePolytope.affineDim P
  · rw [LatticePolytope.coeff_hStarPolyAt_of_le _ _ hj,
      LatticePolytope.coeff_hStarPolyAt_of_le _ _ hj]
    have hehr : LatticePolytope.ehrhartSeries (LatticePolytope.reindexPolytope e P) =
        LatticePolytope.ehrhartSeries P := by
      ext q
      rw [LatticePolytope.coeff_ehrhartSeries, LatticePolytope.coeff_ehrhartSeries,
        LatticePolytope.ehrCount_reindexPolytope]
    rw [hehr]
  · rw [LatticePolytope.coeff_hStarPolyAt_of_gt _ _ (Nat.lt_of_not_ge hj),
      LatticePolytope.coeff_hStarPolyAt_of_gt _ _ (Nat.lt_of_not_ge hj)]

private lemma isUnimodularAffineEquiv_funCongrLeft {ι κ : Type*} (e : ι ≃ κ) :
    LatticePolytope.IsUnimodularAffineEquiv
      ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv) := by
  refine ⟨fun z ↦ ⟨z ∘ e.symm, funext fun k ↦ ?_⟩, fun w ↦ ⟨w ∘ e, funext fun i ↦ ?_⟩⟩
  · simp [LatticePolytope.intCast_apply]
  · change (LinearEquiv.funCongrLeft ℝ ℝ e.symm).symm (LatticePolytope.intCast w) i =
      LatticePolytope.intCast (w ∘ e) i
    simp [LatticePolytope.intCast_apply]

private lemma isLatticePolytope_piPolytope_sub {α : Type*} {ι : α → Type*}
    {P : ∀ a, Set (ι a → ℝ)} (hP : ∀ a, LatticePolytope.IsLatticePolytope (P a))
    (s : Finset α) :
    LatticePolytope.IsLatticePolytope (LatticePolytope.piPolytope (fun x : s ↦ P x.1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : LatticePolytope.piPolytope (fun x : (∅ : Finset α) ↦ P x.1) =
        convexHull ℝ (LatticePolytope.intCast ''
          (({0} : Finset ((Σ x : (∅ : Finset α), ι x.1) → ℤ)) :
            Set ((Σ x : (∅ : Finset α), ι x.1) → ℤ))) := by
      ext y
      have hsub_y : y = 0 := funext fun ⟨x, _⟩ ↦ False.elim (Finset.notMem_empty _ x.2)
      subst hsub_y
      have hmem0 : (0 : (Σ x : (∅ : Finset α), ι x.1) → ℝ) ∈
          convexHull ℝ (LatticePolytope.intCast ''
            (({0} : Finset ((Σ x : (∅ : Finset α), ι x.1) → ℤ)) :
              Set ((Σ x : (∅ : Finset α), ι x.1) → ℤ))) :=
        subset_convexHull ℝ _ ⟨0, by simp, LatticePolytope.intCast_zero⟩
      rw [Finset.coe_singleton] at hmem0
      rw [LatticePolytope.mem_piPolytope, Finset.coe_singleton]
      exact ⟨fun _ ↦ hmem0, fun _ x ↦ False.elim (Finset.notMem_empty _ x.2)⟩
    exact ⟨{0}, hemp⟩
  | insert a s ha ih =>
    rw [piPolytope_insert P ha]
    let e := piInsertEquiv ι ha
    have himg : LatticePolytope.reindexPolytope e
        (LatticePolytope.prodPolytope (P a) (LatticePolytope.piPolytope (fun x : s ↦ P x.1))) =
        ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv) ''
          LatticePolytope.prodPolytope (P a)
            (LatticePolytope.piPolytope (fun x : s ↦ P x.1)) := by
      ext y
      refine ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun k ↦ by simp⟩, fun ⟨_, hx, h⟩ ↦ ?_⟩
      rw [LatticePolytope.mem_reindexPolytope]
      simpa [← h, Function.comp_def] using hx
    rw [himg]
    exact (latticePolytope_prodPolytope (hP a) ih).image_affineEquiv
      (isUnimodularAffineEquiv_funCongrLeft e)

/-- Arbitrary finite-product Ehrhart corollary: if $\{P_a\}_{a \in \alpha}$ is a
finite family of lattice polytopes such that each $h^*(P_a)$ is LC-NIZ, then the $h^*$-polynomial
of the Cartesian product $\prod_{a \in \alpha} P_a$ is also LC-NIZ. -/
theorem hasLogConcaveCoeffs_hStarPoly_piPolytope {α : Type*} [Finite α]
    {ι : α → Type*} [∀ a, Finite (ι a)] {P : ∀ a, Set (ι a → ℝ)}
    (hP : ∀ a, LatticePolytope.IsLatticePolytope (P a))
    (hPlc : ∀ a, (LatticePolytope.hStarPoly (P a)).HasLogConcaveCoeffsAt
      (LatticePolytope.hStarPoly (P a)).natDegree) :
    (LatticePolytope.hStarPoly (LatticePolytope.piPolytope P)).HasLogConcaveCoeffsAt
      (LatticePolytope.hStarPoly (LatticePolytope.piPolytope P)).natDegree := by
  classical
  have := Fintype.ofFinite α
  have hsub : ∀ s : Finset α,
      (LatticePolytope.hStarPoly
        (LatticePolytope.piPolytope (fun x : s ↦ P x.1))).HasLogConcaveCoeffsAt
        (LatticePolytope.hStarPoly
          (LatticePolytope.piPolytope (fun x : s ↦ P x.1))).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hemp_dim : LatticePolytope.affineDim
          (LatticePolytope.piPolytope (fun x : (∅ : Finset α) ↦ P x.1)) = 0 := by
        rw [LatticePolytope.affineDim_def]
        have : Subsingleton ((Σ x : (∅ : Finset α), ι x.1) → ℝ) :=
          ⟨fun f g ↦ funext fun ⟨x, _⟩ ↦ False.elim (Finset.notMem_empty _ x.2)⟩
        exact Module.finrank_eq_zero_of_subsingleton ℝ _
      have hehr0 : LatticePolytope.ehrhartSeries
          (LatticePolytope.piPolytope (fun x : (∅ : Finset α) ↦ P x.1)) =
          PowerSeries.mk (fun _ ↦ 1) := by
        ext q
        rw [LatticePolytope.coeff_ehrhartSeries, PowerSeries.coeff_mk,
          LatticePolytope.ehrCount_def, LatticePolytope.latticeSet_def]
        have hsing : {z : (Σ x : (∅ : Finset α), ι x.1) → ℤ |
            (fun i ↦ (z i : ℝ)) ∈ (q : ℝ) •
              LatticePolytope.piPolytope (fun x : (∅ : Finset α) ↦ P x.1)} = {0} := by
          ext z
          have hz0 : z = 0 := funext fun ⟨x, _⟩ ↦ False.elim (Finset.notMem_empty _ x.2)
          subst hz0
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
          refine ⟨0, fun x ↦ False.elim (Finset.notMem_empty _ x.2),
            funext fun ⟨x, _⟩ ↦ False.elim (Finset.notMem_empty _ x.2)⟩
        rw [hsing, Set.ncard_singleton, Nat.cast_one]
      have hh1 : LatticePolytope.hStarPoly
          (LatticePolytope.piPolytope (fun x : (∅ : Finset α) ↦ P x.1)) = 1 := by
        have hh1' : ((1 - PowerSeries.X : PowerSeries ℝ) ^ (0 + 1) *
            LatticePolytope.ehrhartSeries
              (LatticePolytope.piPolytope (fun x : (∅ : Finset α) ↦ P x.1))) =
            ((1 : ℝ[X]) : PowerSeries ℝ) := by
          rw [zero_add, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ 1, hehr0,
            show PowerSeries.mk (fun _ ↦ (1 : ℝ)) = (PowerSeries.invOneSubPow ℝ 1).val from by
              rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext; simp]
          simp
        exact LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries hemp_dim
          (by simp) hh1'
      rw [hh1, Polynomial.natDegree_one]
      exact hasLogConcaveCoeffsAt_one
    | insert a s ha ih =>
      rw [piPolytope_insert P ha, hStarPoly_reindexPolytope]
      exact hasLogConcaveCoeffs_hStarPoly_prodPolytope (hP a)
        (isLatticePolytope_piPolytope_sub hP s) (hPlc a) ih
  let e : (Σ x : (Finset.univ : Finset α), ι x.1) ≃ Σ a : α, ι a :=
    { toFun := fun ⟨⟨a, _⟩, i⟩ ↦ ⟨a, i⟩
      invFun := fun ⟨a, i⟩ ↦ ⟨⟨a, Finset.mem_univ a⟩, i⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq : LatticePolytope.piPolytope P =
      LatticePolytope.reindexPolytope e
        (LatticePolytope.piPolytope (fun x : (Finset.univ : Finset α) ↦ P x.1)) := by
    ext y
    rw [LatticePolytope.mem_piPolytope, LatticePolytope.mem_reindexPolytope,
      LatticePolytope.mem_piPolytope]
    exact ⟨fun hy x ↦ by simpa [e] using hy x.1,
      fun hy a ↦ by simpa [e] using hy ⟨a, Finset.mem_univ a⟩⟩
  rw [heq, hStarPoly_reindexPolytope]
  exact hsub Finset.univ

end Papers.arxiv_2609_11589

