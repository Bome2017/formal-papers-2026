module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Valorani, "The Algebra of Units: From
   Buckingham's Pi-grec Theorem to Latent-Variable Learning", arXiv:2606.16737 (v1),
   https://arxiv.org/abs/2606.16737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2606_16737.Basic
public import Papers.arxiv_2606_16737.IntegerLattice
public import Papers.arxiv_2606_16737.SVDRecovery
public import Papers.arxiv_2606_16737.Turbomachinery
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-!
# Compiled-Source Statement Discrepancies and Repaired Counterexamples

This module records formalization notes and concrete intended-domain counterexamples for four
statement discrepancies in `arXiv:2606.16737v1` (`paper_archiv.tex`),
evaluated on the paper's turbomachinery carrier (`turboAlphaReal`, `perfMap`, `turboRealization`)
under standard Lean axioms:

1. **Affine manifold claim in log-space (`thm:manifold`)**: dimensional homogeneity alone leaves
   the gauge component in `gaugeSubspace turboAlphaReal` unconstrained. Both a 2-row base-unit
   rescaling of a single valid operating point (`erratum_manifold_gauge_rescaled_counterexample`),
   a 2-row dataset at fixed repeating variables $(N, D) = (10, 1)$ across two valid operating
   points (`erratum_manifold_fixed_scales_counterexample`), and a 4-row dataset at fixed
   $(N, D) = (10, 1)$ whose projections span all of `piSubspace turboAlphaReal`
   (`erratum_manifold_full_pi_span_counterexample`) produce log-data rows that do not lie in any
   translate of `piSubspace turboAlphaReal`. The sharp necessary and sufficient condition is
   constant gauge coordinate $\alpha^T y_i = c$ (`rows_mem_affineSubspace_piSubspace_iff`).
2. **Idealised PCA subspace recovery (`cor:pca`)**: full $\Pi$-group span and isotropic gauge
   sampling do not suffice without (a) spectral dominance of physical variance over gauge variance
   (`erratum_pca_large_isotropic_gauge_counterexample`) and (b) zero cross-covariance
   $Y_{\ker}^T Y_{\mathrm{col}} = 0$ (`erratum_pca_correlated_counterexample`). Both hypotheses are
   explicit in `pca_recovers_piSubspace` and `pca_recovers_piSubspace_isotropic`.
3. **Within-cluster deviation formula (`ssec:datagen`)**: on
   $[10^{0.5}, 10^3] \times [10^{-1.5}, 10^{0.5}]$, subtracting the cluster mean yields zero-sum
   within-cluster deviations, whereas the uncentered expression $\alpha (\log D_j, -\log N_j)^T$
   has nonzero cluster mean (`erratum_datagen_uncentered_counterexample`). The centered
   factorization is formalized in `withinClusterDev_turboRealization`.
4. **Rationality of the synthetic performance map (`ssec:reconstruction`)**: because the operating
   half-width $w(\mathrm{Ma}) = 0.18 - 0.06\,\mathrm{Ma}$ appears squared in the denominator,
   `perfMap` is a rational function with a double pole at $\mathrm{Ma} = 3$ and agrees with no
   bivariate polynomial on $[0.07, 0.43] \times [0.20, 0.65]$ (`erratum_perfMap_not_polynomial`).
   Clearing the denominator $w(\mathrm{Ma})^2$ yields the exact total-degree-4 polynomial
   `perfMapClearedPoly` (`totalDegree_perfMapClearedPoly`, `mapWidth_sq_mul_perfMap_eq_poly4`).
-/

public section

namespace Papers.arxiv_2606_16737

open scoped RealInnerProductSpace Matrix

section PrivateHelpers

private lemma mul_toEuclideanLin {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (x : EuclideanSpace ℝ (Fin c)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma norm_sq_toEuclideanLin_eq_inner {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, mul_toEuclideanLin, inner_toEuclideanLin_eq_inner_transpose]

private lemma one_toEuclideanLin {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) :
    (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma perfMap_pos_25_20 : 0 < perfMap (25 / 100) (20 / 100) := by
  rw [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
  norm_num

private lemma perfMap_pos_30_20 : 0 < perfMap (30 / 100) (20 / 100) := by
  rw [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
  norm_num

private lemma perfMap_pos_24_20 : 0 < perfMap (24 / 100) (20 / 100) := by
  rw [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
  norm_num

private lemma perfMap_pos_27_20 : 0 < perfMap (27 / 100) (20 / 100) := by
  rw [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
  norm_num

private lemma perfMap_pos_24_40 : 0 < perfMap (24 / 100) (40 / 100) := by
  rw [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
  norm_num

end PrivateHelpers

section ManifoldErrata

/-- Two-row turbomachinery physical dataset realizing the single operating point
$(\varphi, \mathrm{Ma}) = (0.25, 0.20)$ on `perfMap` at repeating scales $(N_1, D_1) = (10, 1)$
and $(N_2, D_2) = (100, 1)$. -/
noncomputable def manifoldGaugeRescaledX : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun i ↦
    turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
      ((![10, 100] : Fin 2 → ℝ) i) 1

theorem manifoldGaugeRescaledX_def :
    manifoldGaugeRescaledX = Matrix.of fun i ↦
      turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
        ((![10, 100] : Fin 2 → ℝ) i) 1 := by rfl

@[simp]
theorem manifoldGaugeRescaledX_apply (i : Fin 2) (j : Fin 5) :
    manifoldGaugeRescaledX i j =
      turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
        ((![10, 100] : Fin 2 → ℝ) i) 1 j := by rfl

/-- Counterexample to the unguarded log-space affine-manifold statement under gauge rescaling:
two positive turbomachinery realizations at the same dimensionless operating point obey `perfMap`
and share every dimensionless monomial value in `piSubspace turboAlphaReal`, yet their log-space
rows do not lie in any affine subspace with direction `piSubspace turboAlphaReal`. -/
theorem erratum_manifold_gauge_rescaled_counterexample :
    (∀ i : Fin 2, IsPosVec (manifoldGaugeRescaledX i)) ∧
      (∀ i : Fin 2,
        monomial (fun j ↦ (aPsi j : ℝ)) (manifoldGaugeRescaledX i) =
          perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldGaugeRescaledX i))
            (monomial (fun j ↦ (aMa j : ℝ)) (manifoldGaugeRescaledX i))) ∧
      (∀ a ∈ piSubspace turboAlphaReal,
        monomial a.ofLp (manifoldGaugeRescaledX 0) =
          monomial a.ofLp (manifoldGaugeRescaledX 1)) ∧
      ¬ ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 5)),
          S.direction = piSubspace turboAlphaReal ∧
          ∀ i : Fin 2, rowVec (logDataMatrix manifoldGaugeRescaledX) i ∈ S := by
  have hψ : 0 < perfMap (25 / 100) (20 / 100) := perfMap_pos_25_20
  have hN : ∀ i : Fin 2, 0 < (![10, 100] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hpos : ∀ i : Fin 2, IsPosVec (manifoldGaugeRescaledX i) := fun i ↦ by
    change IsPosVec (turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
      ((![10, 100] : Fin 2 → ℝ) i) 1)
    exact isPosVec_turboRealization (by norm_num) hψ (by norm_num) (hN i) (by norm_num)
  have hmap : ∀ i : Fin 2,
      monomial (fun j ↦ (aPsi j : ℝ)) (manifoldGaugeRescaledX i) =
        perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldGaugeRescaledX i))
          (monomial (fun j ↦ (aMa j : ℝ)) (manifoldGaugeRescaledX i)) := by
    intro i
    have hm := monomials_turboRealization (φ := 25 / 100) (ψ := perfMap (25 / 100) (20 / 100))
      (Ma := 20 / 100) (N := (![10, 100] : Fin 2 → ℝ) i) (D := 1)
      (by norm_num) hψ (by norm_num) (hN i) (by norm_num)
    change monomial (fun j ↦ (aPsi j : ℝ)) (turboRealization _ _ _ _ _) =
      perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (turboRealization _ _ _ _ _))
        (monomial (fun j ↦ (aMa j : ℝ)) (turboRealization _ _ _ _ _))
    rw [hm.1, hm.2.1, hm.2.2]
  have hsub_gauge :
      logVec (manifoldGaugeRescaledX 0) - logVec (manifoldGaugeRescaledX 1) ∈
        gaugeSubspace turboAlphaReal := by
    have h0 := logVec_turboRealization (φ := 25 / 100) (ψ := perfMap (25 / 100) (20 / 100))
      (Ma := 20 / 100) (N := 10) (D := 1) (by norm_num) hψ (by norm_num) (by norm_num)
      (by norm_num)
    have h1 := logVec_turboRealization (φ := 25 / 100) (ψ := perfMap (25 / 100) (20 / 100))
      (Ma := 20 / 100) (N := 100) (D := 1) (by norm_num) hψ (by norm_num) (by norm_num)
      (by norm_num)
    rw [mem_gaugeSubspace_iff]
    refine ⟨WithLp.toLp 2 ![Real.log 1, -Real.log 10] -
      WithLp.toLp 2 ![Real.log 1, -Real.log 100], ?_⟩
    rw [map_sub]
    change _ = logVec (turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
        10 1) -
      logVec (turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100) 100 1)
    rw [h0, h1]
    abel
  have hsame_pi : ∀ a ∈ piSubspace turboAlphaReal,
      monomial a.ofLp (manifoldGaugeRescaledX 0) =
        monomial a.ofLp (manifoldGaugeRescaledX 1) := by
    intro a ha
    have hin := (forall_inner_pi_eq_iff_sub_mem_gaugeSubspace turboAlphaReal _ _).mpr hsub_gauge
      a ha
    rw [← exp_inner_logVec_eq_monomial a (hpos 0), ← exp_inner_logVec_eq_monomial a (hpos 1), hin]
  refine ⟨hpos, hmap, hsame_pi, ?_⟩
  intro hex
  obtain ⟨c, hc⟩ := (rows_mem_affineSubspace_piSubspace_iff turboAlphaReal
    (logDataMatrix manifoldGaugeRescaledX)).mp hex
  have hrow_eq : ∀ i : Fin 2,
      rowVec (logDataMatrix manifoldGaugeRescaledX) i = logVec (manifoldGaugeRescaledX i) := by
    intro i; ext j; simp [rowVec_apply, logDataMatrix_apply, logVec_apply]
  have hker : logVec (manifoldGaugeRescaledX 0) - logVec (manifoldGaugeRescaledX 1) ∈
      piSubspace turboAlphaReal := by
    rw [mem_piSubspace_iff, map_sub, ← hrow_eq 0, ← hrow_eq 1, hc 0, hc 1, sub_self]
  rw [piSubspace_eq_orthogonal_gaugeSubspace] at hker
  have horth0 : ⟪logVec (manifoldGaugeRescaledX 0) - logVec (manifoldGaugeRescaledX 1),
      logVec (manifoldGaugeRescaledX 0) - logVec (manifoldGaugeRescaledX 1)⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hker _ hsub_gauge
  have hdiff0 : logVec (manifoldGaugeRescaledX 0) - logVec (manifoldGaugeRescaledX 1) = 0 :=
    inner_self_eq_zero.mp horth0
  have hcoord2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) hdiff0
  simp only [PiLp.sub_apply, PiLp.zero_apply, logVec_apply, manifoldGaugeRescaledX_apply,
    turboRealization_apply] at hcoord2
  change Real.log 10 - Real.log 100 = 0 at hcoord2
  have hlt : Real.log 10 < Real.log 100 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Two-row turbomachinery physical dataset holding the repeating scales fixed at $(N, D) = (10, 1)$
across two distinct valid operating points $(\varphi_1, \mathrm{Ma}_1) = (0.25, 0.20)$ and
$(\varphi_2, \mathrm{Ma}_2) = (0.30, 0.20)$ on `perfMap`. -/
noncomputable def manifoldFixedScalesX : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun i ↦
    let φ := (![25 / 100, 30 / 100] : Fin 2 → ℝ) i
    turboRealization φ (perfMap φ (20 / 100)) (20 / 100) 10 1

theorem manifoldFixedScalesX_def :
    manifoldFixedScalesX = Matrix.of fun i ↦
      let φ := (![25 / 100, 30 / 100] : Fin 2 → ℝ) i
      turboRealization φ (perfMap φ (20 / 100)) (20 / 100) 10 1 := by rfl

@[simp]
theorem manifoldFixedScalesX_apply (i : Fin 2) (j : Fin 5) :
    manifoldFixedScalesX i j =
      turboRealization ((![25 / 100, 30 / 100] : Fin 2 → ℝ) i)
        (perfMap ((![25 / 100, 30 / 100] : Fin 2 → ℝ) i) (20 / 100)) (20 / 100) 10 1 j := by rfl

/-- Counterexample showing that even holding repeating scales $(N, D) = (10, 1)$ constant across
distinct operating points obeying `perfMap` does not confine the log-data rows to any translate of
`piSubspace turboAlphaReal`. -/
theorem erratum_manifold_fixed_scales_counterexample :
    (∀ i : Fin 2, IsPosVec (manifoldFixedScalesX i)) ∧
      (∀ i : Fin 2,
        monomial (fun j ↦ (aPsi j : ℝ)) (manifoldFixedScalesX i) =
          perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFixedScalesX i))
            (monomial (fun j ↦ (aMa j : ℝ)) (manifoldFixedScalesX i))) ∧
      ¬ ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 5)),
          S.direction = piSubspace turboAlphaReal ∧
          ∀ i : Fin 2, rowVec (logDataMatrix manifoldFixedScalesX) i ∈ S := by
  have hφ_pos : ∀ i : Fin 2, 0 < (![25 / 100, 30 / 100] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hψ_pos : ∀ i : Fin 2, 0 < perfMap ((![25 / 100, 30 / 100] : Fin 2 → ℝ) i) (20 / 100) := by
    intro i; fin_cases i
    · exact perfMap_pos_25_20
    · exact perfMap_pos_30_20
  have hpos : ∀ i : Fin 2, IsPosVec (manifoldFixedScalesX i) := fun i ↦ by
    change IsPosVec (turboRealization _ _ _ 10 1)
    exact isPosVec_turboRealization (hφ_pos i) (hψ_pos i) (by norm_num) (by norm_num) (by norm_num)
  have hmap : ∀ i : Fin 2,
      monomial (fun j ↦ (aPsi j : ℝ)) (manifoldFixedScalesX i) =
        perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFixedScalesX i))
          (monomial (fun j ↦ (aMa j : ℝ)) (manifoldFixedScalesX i)) := by
    intro i
    have hm := monomials_turboRealization (hφ_pos i) (hψ_pos i) (Ma := 20 / 100) (N := 10) (D := 1)
      (by norm_num) (by norm_num) (by norm_num)
    change monomial (fun j ↦ (aPsi j : ℝ)) (turboRealization _ _ _ 10 1) =
      perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (turboRealization _ _ _ 10 1))
        (monomial (fun j ↦ (aMa j : ℝ)) (turboRealization _ _ _ 10 1))
    rw [hm.1, hm.2.1, hm.2.2]
  refine ⟨hpos, hmap, ?_⟩
  intro hex
  obtain ⟨c, hc⟩ := (rows_mem_affineSubspace_piSubspace_iff turboAlphaReal
    (logDataMatrix manifoldFixedScalesX)).mp hex
  let Y := logDataMatrix manifoldFixedScalesX
  have hdiff : turboAlphaRealᵀ.toEuclideanLin (rowVec Y 1 - rowVec Y 0) = 0 := by
    rw [map_sub, hc 1, hc 0, sub_self]
  have hd2 : (rowVec Y 1 - rowVec Y 0) 2 = 0 := by
    simp [Y, rowVec_apply, logDataMatrix_apply, manifoldFixedScalesX_apply, turboRealization_apply]
  have hd3 : (rowVec Y 1 - rowVec Y 0) 3 = 0 := by
    simp [Y, rowVec_apply, logDataMatrix_apply, manifoldFixedScalesX_apply, turboRealization_apply]
  have hd4 : (rowVec Y 1 - rowVec Y 0) 4 = 0 := by
    simp [Y, rowVec_apply, logDataMatrix_apply, manifoldFixedScalesX_apply, turboRealization_apply]
  have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hdiff
  have heq1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hdiff
  simp only [toEuclideanLin_apply_coord, Matrix.transpose_apply, Fin.sum_univ_five,
    turboAlphaReal_apply, hd2, hd3, hd4, mul_zero, add_zero, PiLp.zero_apply] at heq0 heq1
  change 3 * (rowVec Y 1 - rowVec Y 0) 0 + 2 * (rowVec Y 1 - rowVec Y 0) 1 = 0 at heq0
  change -1 * (rowVec Y 1 - rowVec Y 0) 0 + -2 * (rowVec Y 1 - rowVec Y 0) 1 = 0 at heq1
  have hd0 : (rowVec Y 1 - rowVec Y 0) 0 = 0 := by linarith
  simp only [Y, PiLp.sub_apply, rowVec_apply, logDataMatrix_apply, manifoldFixedScalesX_apply,
    turboRealization_apply] at hd0
  change Real.log (30 / 100 * 10 * 1 ^ 3) - Real.log (25 / 100 * 10 * 1 ^ 3) = 0 at hd0
  have hlt : Real.log (25 / 100 * 10 * 1 ^ 3) < Real.log (30 / 100 * 10 * 1 ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Four-row turbomachinery physical dataset at fixed $(N, D) = (10, 1)$ across four operating
points inside $[0.07, 0.43] \times [0.20, 0.65]$ whose $\Pi$-group log-projections affinely span
all three dimensions of `piSubspace turboAlphaReal`. -/
noncomputable def manifoldFullSpanX : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i ↦
    let φ := (![24 / 100, 30 / 100, 27 / 100, 24 / 100] : Fin 4 → ℝ) i
    let Ma := (![20 / 100, 20 / 100, 20 / 100, 40 / 100] : Fin 4 → ℝ) i
    turboRealization φ (perfMap φ Ma) Ma 10 1

theorem manifoldFullSpanX_def :
    manifoldFullSpanX = Matrix.of fun i ↦
      let φ := (![24 / 100, 30 / 100, 27 / 100, 24 / 100] : Fin 4 → ℝ) i
      let Ma := (![20 / 100, 20 / 100, 20 / 100, 40 / 100] : Fin 4 → ℝ) i
      turboRealization φ (perfMap φ Ma) Ma 10 1 := by rfl

@[simp]
theorem manifoldFullSpanX_apply (i : Fin 4) (j : Fin 5) :
    manifoldFullSpanX i j =
      let φ := (![24 / 100, 30 / 100, 27 / 100, 24 / 100] : Fin 4 → ℝ) i
      let Ma := (![20 / 100, 20 / 100, 20 / 100, 40 / 100] : Fin 4 → ℝ) i
      turboRealization φ (perfMap φ Ma) Ma 10 1 j := by rfl

/-- Counterexample satisfying every hypothesis of the log-space manifold statement, including full
three-dimensional span of the projected $\Pi$-group displacements in `piSubspace turboAlphaReal`:
all four experiments are positive, lie in $[0.07, 0.43] \times [0.20, 0.65]$, and obey `perfMap`,
yet their log-space rows do not lie in any translate of `piSubspace turboAlphaReal`. -/
theorem erratum_manifold_full_pi_span_counterexample :
    let Y := logDataMatrix manifoldFullSpanX
    (∀ i : Fin 4, IsPosVec (manifoldFullSpanX i)) ∧
      (∀ i : Fin 4,
        monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFullSpanX i) ∈
          Set.Icc (7 / 100 : ℝ) (43 / 100) ∧
        monomial (fun j ↦ (aMa j : ℝ)) (manifoldFullSpanX i) ∈
          Set.Icc (20 / 100 : ℝ) (65 / 100)) ∧
      (∀ i : Fin 4,
        monomial (fun j ↦ (aPsi j : ℝ)) (manifoldFullSpanX i) =
          perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFullSpanX i))
            (monomial (fun j ↦ (aMa j : ℝ)) (manifoldFullSpanX i))) ∧
      Submodule.span ℝ (Set.range fun i : Fin 4 ↦
          (piSubspace turboAlphaReal).starProjection (rowVec Y i - rowVec Y 0)) =
        piSubspace turboAlphaReal ∧
      ¬ ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 5)),
          S.direction = piSubspace turboAlphaReal ∧
          ∀ i : Fin 4, rowVec Y i ∈ S := by
  intro Y
  let φv : Fin 4 → ℝ := ![24 / 100, 30 / 100, 27 / 100, 24 / 100]
  let Mav : Fin 4 → ℝ := ![20 / 100, 20 / 100, 20 / 100, 40 / 100]
  have hφ_pos : ∀ i : Fin 4, 0 < φv i := fun i ↦ by fin_cases i <;> norm_num [φv]
  have hMa_pos : ∀ i : Fin 4, 0 < Mav i := fun i ↦ by fin_cases i <;> norm_num [Mav]
  have hψ_pos : ∀ i : Fin 4, 0 < perfMap (φv i) (Mav i) := by
    intro i; fin_cases i
    · exact perfMap_pos_24_20
    · exact perfMap_pos_30_20
    · exact perfMap_pos_27_20
    · exact perfMap_pos_24_40
  have hpos : ∀ i : Fin 4, IsPosVec (manifoldFullSpanX i) := fun i ↦ by
    change IsPosVec (turboRealization (φv i) (perfMap (φv i) (Mav i)) (Mav i) 10 1)
    exact isPosVec_turboRealization (hφ_pos i) (hψ_pos i) (hMa_pos i) (by norm_num) (by norm_num)
  have hmon : ∀ i : Fin 4,
      monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFullSpanX i) = φv i ∧
        monomial (fun j ↦ (aPsi j : ℝ)) (manifoldFullSpanX i) = perfMap (φv i) (Mav i) ∧
        monomial (fun j ↦ (aMa j : ℝ)) (manifoldFullSpanX i) = Mav i := fun i ↦
    monomials_turboRealization (hφ_pos i) (hψ_pos i) (hMa_pos i) (by norm_num) (by norm_num)
  have hdom : ∀ i : Fin 4,
      monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFullSpanX i) ∈ Set.Icc (7 / 100 : ℝ) (43 / 100) ∧
      monomial (fun j ↦ (aMa j : ℝ)) (manifoldFullSpanX i) ∈ Set.Icc (20 / 100 : ℝ) (65 / 100) := by
    intro i
    rw [(hmon i).1, (hmon i).2.2]
    fin_cases i <;> constructor <;> constructor <;> norm_num [φv, Mav]
  have hmap : ∀ i : Fin 4,
      monomial (fun j ↦ (aPsi j : ℝ)) (manifoldFullSpanX i) =
        perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldFullSpanX i))
          (monomial (fun j ↦ (aMa j : ℝ)) (manifoldFullSpanX i)) := by
    intro i
    rw [(hmon i).1, (hmon i).2.1, (hmon i).2.2]
  have hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦
      (piSubspace turboAlphaReal).starProjection (rowVec Y i - rowVec Y 0)) =
        piSubspace turboAlphaReal := by
    let p : Fin 4 → EuclideanSpace ℝ (Fin 5) := fun i ↦
      (piSubspace turboAlphaReal).starProjection (rowVec Y i - rowVec Y 0)
    let b : Fin 3 → EuclideanSpace ℝ (Fin 5) := ![p 1, p 2, p 3]
    have hrow_log : ∀ i : Fin 4, rowVec Y i = logVec (manifoldFullSpanX i) := by
      intro i; ext j; simp [Y, rowVec_apply, logDataMatrix_apply, logVec_apply]
    have haPhi_pi : intVecToEuclidean aPhi ∈ piSubspace turboAlphaReal := by
      rw [turboAlphaReal_def, ← mem_integerLattice_iff_mem_piSubspace]
      exact aPhi_mem_integerLattice
    have haPsi_pi : intVecToEuclidean aPsi ∈ piSubspace turboAlphaReal := by
      rw [turboAlphaReal_def, ← mem_integerLattice_iff_mem_piSubspace]
      exact aPsi_mem_integerLattice
    have haMa_pi : intVecToEuclidean aMa ∈ piSubspace turboAlphaReal := by
      rw [turboAlphaReal_def, ← mem_integerLattice_iff_mem_piSubspace]
      exact aMa_mem_integerLattice
    have hof_phi : (intVecToEuclidean aPhi).ofLp = fun j ↦ (aPhi j : ℝ) :=
      funext (intVecToEuclidean_apply aPhi)
    have hof_psi : (intVecToEuclidean aPsi).ofLp = fun j ↦ (aPsi j : ℝ) :=
      funext (intVecToEuclidean_apply aPsi)
    have hof_ma : (intVecToEuclidean aMa).ofLp = fun j ↦ (aMa j : ℝ) :=
      funext (intVecToEuclidean_apply aMa)
    have hinner_phi : ∀ i : Fin 4,
        ⟪intVecToEuclidean aPhi, p i⟫ = Real.log (φv i) - Real.log (φv 0) := by
      intro i
      rw [← inner_pi_eq_inner_starProjection turboAlphaReal haPhi_pi, inner_sub_right,
        hrow_log i, hrow_log 0, ← log_monomial_eq_inner _ (hpos i),
        ← log_monomial_eq_inner _ (hpos 0), hof_phi, (hmon i).1, (hmon 0).1]
    have hinner_psi : ∀ i : Fin 4,
        ⟪intVecToEuclidean aPsi, p i⟫ =
          Real.log (perfMap (φv i) (Mav i)) - Real.log (perfMap (φv 0) (Mav 0)) := by
      intro i
      rw [← inner_pi_eq_inner_starProjection turboAlphaReal haPsi_pi, inner_sub_right,
        hrow_log i, hrow_log 0, ← log_monomial_eq_inner _ (hpos i),
        ← log_monomial_eq_inner _ (hpos 0), hof_psi, (hmon i).2.1, (hmon 0).2.1]
    have hinner_ma : ∀ i : Fin 4,
        ⟪intVecToEuclidean aMa, p i⟫ = Real.log (Mav i) - Real.log (Mav 0) := by
      intro i
      rw [← inner_pi_eq_inner_starProjection turboAlphaReal haMa_pi, inner_sub_right,
        hrow_log i, hrow_log 0, ← log_monomial_eq_inner _ (hpos i),
        ← log_monomial_eq_inner _ (hpos 0), hof_ma, (hmon i).2.2, (hmon 0).2.2]
    have hpsi_10 : perfMap (φv 1) (Mav 1) = perfMap (φv 0) (Mav 0) := by
      simp only [φv, Mav, perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
      norm_num
    have hpsi_20_gt : perfMap (φv 0) (Mav 0) < perfMap (φv 2) (Mav 2) := by
      simp only [φv, Mav, perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
      norm_num
    have hb0 : b 0 = p 1 := rfl
    have hb1 : b 1 = p 2 := rfl
    have hb2 : b 2 = p 3 := rfl
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hma_eq := congrArg (fun x ↦ ⟪intVecToEuclidean aMa, x⟫) hc
      simp only [Fin.sum_univ_three, hb0, hb1, hb2, inner_add_right, inner_smul_right,
        inner_zero_right, hinner_ma] at hma_eq
      have hma1 : Real.log (Mav 1) - Real.log (Mav 0) = 0 := sub_self _
      have hma2 : Real.log (Mav 2) - Real.log (Mav 0) = 0 := sub_self _
      have hma3 : 0 < Real.log (Mav 3) - Real.log (Mav 0) :=
        sub_pos.mpr (Real.log_lt_log (by norm_num [Mav]) (by norm_num [Mav]))
      rw [hma1, hma2] at hma_eq
      have hc2 : c 2 = 0 := by nlinarith
      have hpsi_eq := congrArg (fun x ↦ ⟪intVecToEuclidean aPsi, x⟫) hc
      simp only [Fin.sum_univ_three, hb0, hb1, hb2, inner_add_right, inner_smul_right,
        inner_zero_right, hinner_psi, hc2, zero_mul, add_zero] at hpsi_eq
      have hpsi1 : Real.log (perfMap (φv 1) (Mav 1)) - Real.log (perfMap (φv 0) (Mav 0)) = 0 := by
        rw [hpsi_10, sub_self]
      have hpsi2 : 0 < Real.log (perfMap (φv 2) (Mav 2)) - Real.log (perfMap (φv 0) (Mav 0)) :=
        sub_pos.mpr (Real.log_lt_log perfMap_pos_24_20 hpsi_20_gt)
      rw [hpsi1] at hpsi_eq
      have hc1 : c 1 = 0 := by nlinarith
      have hphi_eq := congrArg (fun x ↦ ⟪intVecToEuclidean aPhi, x⟫) hc
      simp only [Fin.sum_univ_three, hb0, hb1, hb2, inner_add_right, inner_smul_right,
        inner_zero_right, hinner_phi, hc1, hc2, zero_mul, add_zero] at hphi_eq
      have hphi1 : 0 < Real.log (φv 1) - Real.log (φv 0) :=
        sub_pos.mpr (Real.log_lt_log (by norm_num [φv]) (by norm_num [φv]))
      have hc0 : c 0 = 0 := by nlinarith
      intro k
      fin_cases k
      · exact hc0
      · exact hc1
      · exact hc2
    have hle_top : Submodule.span ℝ (Set.range p) ≤ piSubspace turboAlphaReal := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.starProjection_apply_mem _ _
    have hb_le : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ (Set.range p) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k <;> exact Submodule.subset_span ⟨_, rfl⟩
    refine Submodule.eq_of_le_of_finrank_eq hle_top ?_
    apply le_antisymm (Submodule.finrank_mono hle_top)
    rw [finrank_piSubspace_turbo]
    have hfr_b : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [← hfr_b]
    exact Submodule.finrank_mono hb_le
  refine ⟨hpos, hdom, hmap, hspan, ?_⟩
  intro hex
  obtain ⟨c, hc⟩ := (rows_mem_affineSubspace_piSubspace_iff turboAlphaReal Y).mp hex
  have hdiff : turboAlphaRealᵀ.toEuclideanLin (rowVec Y 1 - rowVec Y 0) = 0 := by
    rw [map_sub, hc 1, hc 0, sub_self]
  have hd1 : (rowVec Y 1 - rowVec Y 0) 1 = 0 := by
    simp only [Y, PiLp.sub_apply, rowVec_apply, logDataMatrix_apply, manifoldFullSpanX_apply,
      turboRealization_apply]
    have hpsi_eq : perfMap (30 / 100) (20 / 100) = perfMap (24 / 100) (20 / 100) := by
      simp only [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]; norm_num
    change Real.log (perfMap (30 / 100) (20 / 100) * 10 ^ 2 * 1 ^ 2) -
      Real.log (perfMap (24 / 100) (20 / 100) * 10 ^ 2 * 1 ^ 2) = 0
    rw [hpsi_eq, sub_self]
  have hd2 : (rowVec Y 1 - rowVec Y 0) 2 = 0 := by
    simp [Y, rowVec_apply, logDataMatrix_apply, manifoldFullSpanX_apply, turboRealization_apply]
  have hd3 : (rowVec Y 1 - rowVec Y 0) 3 = 0 := by
    simp [Y, rowVec_apply, logDataMatrix_apply, manifoldFullSpanX_apply, turboRealization_apply]
  have hd4 : (rowVec Y 1 - rowVec Y 0) 4 = 0 := by
    simp [Y, rowVec_apply, logDataMatrix_apply, manifoldFullSpanX_apply, turboRealization_apply]
  have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hdiff
  simp only [toEuclideanLin_apply_coord, Matrix.transpose_apply, Fin.sum_univ_five,
    turboAlphaReal_apply, hd1, hd2, hd3, hd4, mul_zero, add_zero, PiLp.zero_apply] at heq0
  change 3 * (rowVec Y 1 - rowVec Y 0) 0 = 0 at heq0
  have hd0 : (rowVec Y 1 - rowVec Y 0) 0 = 0 := by linarith
  simp only [Y, PiLp.sub_apply, rowVec_apply, logDataMatrix_apply, manifoldFullSpanX_apply,
    turboRealization_apply] at hd0
  change Real.log (30 / 100 * 10 * 1 ^ 3) - Real.log (24 / 100 * 10 * 1 ^ 3) = 0 at hd0
  have hlt : Real.log (24 / 100 * 10 * 1 ^ 3) < Real.log (30 / 100 * 10 * 1 ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end ManifoldErrata

section PCAErrata

private lemma turbo_orthonormal_bases :
    ∃ (V_ker : Matrix (Fin 5) (Fin 3) ℝ) (V_col : Matrix (Fin 5) (Fin 2) ℝ),
      V_kerᵀ * V_ker = 1 ∧
        V_colᵀ * V_col = 1 ∧
        V_colᵀ * V_ker = 0 ∧
        V_kerᵀ * V_col = 0 ∧
        LinearMap.range V_ker.toEuclideanLin = piSubspace turboAlphaReal ∧
        LinearMap.range V_col.toEuclideanLin = gaugeSubspace turboAlphaReal := by
  have hrank1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have htop : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      exact fun x ↦ ⟨x, one_toEuclideanLin x⟩
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  let D₀ := Matrix.canonicalFullSVD (turboAlphaRealᵀ : Matrix (Fin 2) (Fin 5) ℝ)
  have hD₀ : D₀.IsFullSVD turboAlphaRealᵀ := Matrix.isFullSVD_canonicalFullSVD turboAlphaRealᵀ
  rcases (Matrix.FullSVD.isFullSVD_iff D₀ turboAlphaRealᵀ).mp hD₀ with ⟨_, hV₀, _, _, _⟩
  have hrec := (withinClusterSVD_exact_recovery turboAlphaReal rank_turboAlphaReal
    (1 : Matrix (Fin 2) (Fin 2) ℝ) hrank1 turboAlphaRealᵀ (Matrix.one_mul _).symm).2.2.2 D₀ hD₀
  obtain ⟨_, _, _, _, hVcol_orth, hVcol_range, hVker_orth, hVker_range, _⟩ := hrec
  let V_col := rightSingularBlockFirst D₀ 2 (by decide)
  let V_ker := rightSingularBlockLast D₀ 2 (by decide)
  have horth_ck : V_colᵀ * V_ker = 0 := rightSingularBlockFirst_transpose_mul_last D₀ hV₀ 2
    (by decide)
  have horth_kc : V_kerᵀ * V_col = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose horth_ck
  exact ⟨V_ker, V_col, Matrix.isOrthonormalCols_iff.mp hVker_orth,
    Matrix.isOrthonormalCols_iff.mp hVcol_orth, horth_ck, horth_kc, hVker_range, hVcol_range⟩

private lemma not_range_first_eq_piSubspace_of_witness {m : ℕ} (hm : 0 < min m 5)
    {Y Y_ker Y_col : Matrix (Fin m) (Fin 5) ℝ}
    (hdecomp : Y = Y_ker + Y_col)
    (hcol_zero_on_pi : ∀ v ∈ piSubspace turboAlphaReal, Y_col.toEuclideanLin v = 0)
    {c_ker : ℝ}
    (hker_norm : ∀ v ∈ piSubspace turboAlphaReal, ‖Y_ker.toEuclideanLin v‖ ^ 2 = c_ker * ‖v‖ ^ 2)
    {z : EuclideanSpace ℝ (Fin 5)}
    (hz_gt : c_ker * ‖z‖ ^ 2 < ‖Y.toEuclideanLin z‖ ^ 2)
    (D : Matrix.FullSVD m 5) (hD : D.IsFullSVD Y) :
    LinearMap.range (rightSingularBlockFirst D 3 (by decide)).toEuclideanLin ≠
      piSubspace turboAlphaReal := by
  intro hrange
  rcases (Matrix.FullSVD.isFullSVD_iff D Y).mp hD with ⟨_, hV, _, _, _⟩
  let d₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun j ↦ D.V j 0)
  have hd₀_mem : d₀ ∈ piSubspace turboAlphaReal := by
    rw [← hrange]
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    ext j
    simp [d₀, toEuclideanLin_apply_coord, rightSingularBlockFirst_apply]
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 5) ℝ).mp hV
  have hd₀_norm : ‖d₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have h00 := congrFun (congrFun hVtV 0) 0
    simpa only [d₀, RCLike.inner_apply, conj_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply_eq] using h00
  have hgram0 : (Yᵀ * Y).toEuclideanLin d₀ = (fullSingularValue D 0 ^ 2) • d₀ := by
    ext j
    have hmv := congrFun (transpose_mul_self_mulVec_col_V_full hD 0) j
    simpa only [d₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hmv
  have hYd₀_sq : ‖Y.toEuclideanLin d₀‖ ^ 2 = fullSingularValue D 0 ^ 2 := by
    rw [norm_sq_toEuclideanLin_eq_inner, hgram0, inner_smul_right, real_inner_self_eq_norm_sq,
      hd₀_norm, mul_one]
  have hYd₀_ker : Y.toEuclideanLin d₀ = Y_ker.toEuclideanLin d₀ := by
    rw [hdecomp, map_add Matrix.toEuclideanLin, LinearMap.add_apply, hcol_zero_on_pi d₀ hd₀_mem,
      add_zero]
  have hsig_sq : fullSingularValue D 0 ^ 2 = c_ker := by
    rw [← hYd₀_sq, hYd₀_ker, hker_norm d₀ hd₀_mem, hd₀_norm, mul_one]
  have hsig_op : fullSingularValue D 0 = ‖Y.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [fullSingularValue_apply]
    split_ifs with h0
    · have hthin := hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0
      rwa [Matrix.FullSVD.toThin_s] at hthin
    · exact absurd hm h0
  have hle_norm : ‖Y.toEuclideanLin z‖ ≤ fullSingularValue D 0 * ‖z‖ := by
    rw [hsig_op]
    exact ContinuousLinearMap.le_opNorm Y.toEuclideanLin.toContinuousLinearMap z
  have hle_sq : ‖Y.toEuclideanLin z‖ ^ 2 ≤ c_ker * ‖z‖ ^ 2 := by
    have hsq : ‖Y.toEuclideanLin z‖ ^ 2 ≤ (fullSingularValue D 0 * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
    rwa [mul_pow, hsig_sq] at hsq
  linarith

private def largeGaugeCKer : Matrix (Fin 10) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => (![1, 0, 0] : Fin 3 → ℝ) j
    | ⟨1, _⟩ => (![-1, 0, 0] : Fin 3 → ℝ) j
    | ⟨2, _⟩ => (![0, 1, 0] : Fin 3 → ℝ) j
    | ⟨3, _⟩ => (![0, -1, 0] : Fin 3 → ℝ) j
    | ⟨4, _⟩ => (![0, 0, 1] : Fin 3 → ℝ) j
    | ⟨5, _⟩ => (![0, 0, -1] : Fin 3 → ℝ) j
    | ⟨6, _⟩ => 0
    | ⟨7, _⟩ => 0
    | ⟨8, _⟩ => 0
    | ⟨9, _⟩ => 0

private def largeGaugeCCol : Matrix (Fin 10) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
    | ⟨6, _⟩ => (![2, 0] : Fin 2 → ℝ) j
    | ⟨7, _⟩ => (![-2, 0] : Fin 2 → ℝ) j
    | ⟨8, _⟩ => (![0, 2] : Fin 2 → ℝ) j
    | ⟨9, _⟩ => (![0, -2] : Fin 2 → ℝ) j

/-- Counterexample to the unguarded PCA subspace-recovery statement when isotropic gauge variance
exceeds physical variance: there exists a positive $10 \times 5$ dataset `X` whose centered
log-data matrix `Y = logDataMatrix X` has orthogonal physical/gauge covariance
(`Y_kerᵀ * Y_col = 0`), spans all of `piSubspace turboAlphaReal`, and samples
`gaugeSubspace turboAlphaReal` isotropically, yet for every full SVD `D` of `Y`, the first three
right singular vectors fail to span `piSubspace turboAlphaReal`. -/
theorem erratum_pca_large_isotropic_gauge_counterexample :
    ∃ (X Y Y_ker Y_col : Matrix (Fin 10) (Fin 5) ℝ),
      (∀ i : Fin 10, IsPosVec (X i)) ∧
        Y = logDataMatrix X ∧
        centerRows Y = Y ∧
        Y = Y_ker + Y_col ∧
        (∀ i : Fin 10, rowVec Y_ker i ∈ piSubspace turboAlphaReal) ∧
        (∀ i : Fin 10, rowVec Y_col i ∈ gaugeSubspace turboAlphaReal) ∧
        Y_kerᵀ * Y_col = 0 ∧
        LinearMap.range Y_kerᵀ.toEuclideanLin = piSubspace turboAlphaReal ∧
        (∀ v ∈ piSubspace turboAlphaReal, ‖Y_ker.toEuclideanLin v‖ ^ 2 = 2 * ‖v‖ ^ 2) ∧
        (∀ w ∈ gaugeSubspace turboAlphaReal, ‖Y_col.toEuclideanLin w‖ ^ 2 = 8 * ‖w‖ ^ 2) ∧
        ∀ D : Matrix.FullSVD 10 5, D.IsFullSVD Y →
          LinearMap.range (rightSingularBlockFirst D 3 (by decide)).toEuclideanLin ≠
            piSubspace turboAlphaReal := by
  obtain ⟨V_ker, V_col, hVker_orth, hVcol_orth, horth_ck, horth_kc, hVker_range, hVcol_range⟩ :=
    turbo_orthonormal_bases
  let C_ker := largeGaugeCKer
  let C_col := largeGaugeCCol
  let Y_ker : Matrix (Fin 10) (Fin 5) ℝ := C_ker * V_kerᵀ
  let Y_col : Matrix (Fin 10) (Fin 5) ℝ := C_col * V_colᵀ
  let Y : Matrix (Fin 10) (Fin 5) ℝ := Y_ker + Y_col
  let X : Matrix (Fin 10) (Fin 5) ℝ := Matrix.of fun i j ↦ Real.exp (Y i j)
  have hCker_sum : ∀ a : Fin 3, ∑ i : Fin 10, C_ker i a = 0 := by
    intro a; fin_cases a <;> simp [C_ker, largeGaugeCKer, Fin.sum_univ_succ]
  have hCcol_sum : ∀ b : Fin 2, ∑ i : Fin 10, C_col i b = 0 := by
    intro b; fin_cases b <;> simp [C_col, largeGaugeCCol, Fin.sum_univ_succ]
  have hCker_gram : C_kerᵀ * C_ker = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [C_ker, largeGaugeCKer, Matrix.mul_apply, Function.swap, Fin.sum_univ_succ] <;> norm_num
  have hCcol_gram : C_colᵀ * C_col = (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [C_col, largeGaugeCCol, Matrix.mul_apply, Function.swap, Fin.sum_univ_succ] <;> norm_num
  have hC_cross : C_kerᵀ * C_col = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [C_ker, C_col, largeGaugeCKer, largeGaugeCCol, Matrix.mul_apply, Function.swap,
        Fin.sum_univ_succ]
  have hX_pos : ∀ i : Fin 10, IsPosVec (X i) := fun i ↦ (isPosVec_iff _).mpr fun j ↦
    Real.exp_pos (Y i j)
  have hY_log : Y = logDataMatrix X := by
    ext i j; simp [X, logDataMatrix_apply, Real.log_exp]
  have hcenter : centerRows Y = Y := by
    ext i j
    rw [centerRows_apply]
    have hsum : ∑ r : Fin 10, Y r j = 0 := by
      simp only [Y, Y_ker, Y_col, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_add_distrib]
      have hs1 : ∑ r : Fin 10, ∑ a : Fin 3, C_ker r a * V_ker j a = 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hCker_sum, zero_mul, Finset.sum_const_zero]
      have hs2 : ∑ r : Fin 10, ∑ b : Fin 2, C_col r b * V_col j b = 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hCcol_sum, zero_mul, Finset.sum_const_zero]
      rw [hs1, hs2, add_zero]
    rw [hsum, mul_zero, sub_zero]
  have hker_rows : ∀ i : Fin 10, rowVec Y_ker i ∈ piSubspace turboAlphaReal := by
    intro i
    rw [← hVker_range]
    refine ⟨rowVec C_ker i, ?_⟩
    ext j
    simp only [Y_ker, toEuclideanLin_apply_coord, rowVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  have hcol_rows : ∀ i : Fin 10, rowVec Y_col i ∈ gaugeSubspace turboAlphaReal := by
    intro i
    rw [← hVcol_range]
    refine ⟨rowVec C_col i, ?_⟩
    ext j
    simp only [Y_col, toEuclideanLin_apply_coord, rowVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  have horth : Y_kerᵀ * Y_col = 0 := by
    calc Y_kerᵀ * Y_col = (V_ker * C_kerᵀ) * (C_col * V_colᵀ) := by
          simp [Y_ker, Y_col, Matrix.transpose_mul]
      _ = V_ker * (C_kerᵀ * C_col) * V_colᵀ := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hC_cross, Matrix.mul_zero, Matrix.zero_mul]
  have hYker_t : Y_kerᵀ = V_ker * C_kerᵀ := by
    simp [Y_ker, Matrix.transpose_mul]
  have hrange_ker : LinearMap.range Y_kerᵀ.toEuclideanLin = piSubspace turboAlphaReal := by
    rw [← hVker_range, hYker_t]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨C_kerᵀ.toEuclideanLin x, (mul_toEuclideanLin V_ker C_kerᵀ x).symm⟩
    · rintro _ ⟨a, rfl⟩
      refine ⟨(2 : ℝ)⁻¹ • C_ker.toEuclideanLin a, ?_⟩
      rw [map_smul, mul_toEuclideanLin, ← mul_toEuclideanLin C_kerᵀ C_ker a, hCker_gram,
        map_smul, LinearMap.smul_apply, one_toEuclideanLin, map_smul, smul_smul]
      norm_num
  have hker_norm : ∀ v ∈ piSubspace turboAlphaReal, ‖Y_ker.toEuclideanLin v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    intro v hv
    rw [← hVker_range] at hv
    rcases hv with ⟨a, rfl⟩
    have hva : V_kerᵀ.toEuclideanLin (V_ker.toEuclideanLin a) = a := by
      rw [← mul_toEuclideanLin, hVker_orth, one_toEuclideanLin]
    have hnorm_v : ‖V_ker.toEuclideanLin a‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_eq_inner, hVker_orth, one_toEuclideanLin,
        real_inner_self_eq_norm_sq]
    rw [show Y_ker.toEuclideanLin (V_ker.toEuclideanLin a) = C_ker.toEuclideanLin a by
      rw [mul_toEuclideanLin, hva]]
    rw [norm_sq_toEuclideanLin_eq_inner, hCker_gram, map_smul, LinearMap.smul_apply,
      inner_smul_right, one_toEuclideanLin, real_inner_self_eq_norm_sq, hnorm_v]
  have hcol_norm :
      ∀ w ∈ gaugeSubspace turboAlphaReal, ‖Y_col.toEuclideanLin w‖ ^ 2 = 8 * ‖w‖ ^ 2 := by
    intro w hw
    rw [← hVcol_range] at hw
    rcases hw with ⟨b, rfl⟩
    have hwb : V_colᵀ.toEuclideanLin (V_col.toEuclideanLin b) = b := by
      rw [← mul_toEuclideanLin, hVcol_orth, one_toEuclideanLin]
    have hnorm_w : ‖V_col.toEuclideanLin b‖ ^ 2 = ‖b‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_eq_inner, hVcol_orth, one_toEuclideanLin,
        real_inner_self_eq_norm_sq]
    rw [show Y_col.toEuclideanLin (V_col.toEuclideanLin b) = C_col.toEuclideanLin b by
      rw [mul_toEuclideanLin, hwb]]
    rw [norm_sq_toEuclideanLin_eq_inner, hCcol_gram, map_smul, LinearMap.smul_apply,
      inner_smul_right, one_toEuclideanLin, real_inner_self_eq_norm_sq, hnorm_w]
  have hcol_zero_pi : ∀ v ∈ piSubspace turboAlphaReal, Y_col.toEuclideanLin v = 0 := by
    intro v hv
    rw [← hVker_range] at hv
    rcases hv with ⟨a, rfl⟩
    rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_colᵀ V_ker a, horth_ck,
      map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, map_zero]
  refine ⟨X, Y, Y_ker, Y_col, hX_pos, hY_log, hcenter, rfl, hker_rows, hcol_rows, horth,
    hrange_ker, hker_norm, hcol_norm, fun D hD ↦ ?_⟩
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₀ : EuclideanSpace ℝ (Fin 5) := V_col.toEuclideanLin b₀
  have hu₀_mem : u₀ ∈ gaugeSubspace turboAlphaReal := by
    rw [← hVcol_range]; exact ⟨_, rfl⟩
  have hker_u₀ : Y_ker.toEuclideanLin u₀ = 0 := by
    rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_kerᵀ V_col _, horth_kc,
      map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, map_zero]
  have hu₀_norm : ‖u₀‖ ^ 2 = 1 := by
    rw [norm_sq_toEuclideanLin_eq_inner, hVcol_orth, one_toEuclideanLin, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [b₀]
  have hYu₀ : ‖Y.toEuclideanLin u₀‖ ^ 2 = 8 := by
    rw [show Y.toEuclideanLin u₀ = Y_col.toEuclideanLin u₀ by
      rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, hker_u₀, zero_add]]
    rw [hcol_norm u₀ hu₀_mem, hu₀_norm, mul_one]
  exact not_range_first_eq_piSubspace_of_witness (by decide) rfl hcol_zero_pi hker_norm
    (z := u₀) (by rw [hu₀_norm, hYu₀]; norm_num) D hD

private def corrCKer : Matrix (Fin 8) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => (![3, 0, 0] : Fin 3 → ℝ) j
    | ⟨1, _⟩ => (![-3, 0, 0] : Fin 3 → ℝ) j
    | ⟨2, _⟩ => (![0, 3, 0] : Fin 3 → ℝ) j
    | ⟨3, _⟩ => (![0, -3, 0] : Fin 3 → ℝ) j
    | ⟨4, _⟩ => (![0, 0, 3] : Fin 3 → ℝ) j
    | ⟨5, _⟩ => (![0, 0, -3] : Fin 3 → ℝ) j
    | ⟨6, _⟩ => 0
    | ⟨7, _⟩ => 0

private def corrCCol : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => (![1, 0] : Fin 2 → ℝ) j
    | ⟨1, _⟩ => (![-1, 0] : Fin 2 → ℝ) j
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
    | ⟨6, _⟩ => (![0, 1] : Fin 2 → ℝ) j
    | ⟨7, _⟩ => (![0, -1] : Fin 2 → ℝ) j

/-- Counterexample to the unguarded PCA subspace-recovery statement when physical and gauge
variations are correlated (`Y_kerᵀ * Y_col ≠ 0`): even when physical variance strictly dominates
isotropic gauge variance across all of `piSubspace turboAlphaReal`, nonzero cross-covariance tilts
the leading right singular vector out of `piSubspace turboAlphaReal` for every full SVD of `Y`. -/
theorem erratum_pca_correlated_counterexample :
    ∃ (X Y Y_ker Y_col : Matrix (Fin 8) (Fin 5) ℝ),
      (∀ i : Fin 8, IsPosVec (X i)) ∧
        Y = logDataMatrix X ∧
        centerRows Y = Y ∧
        Y = Y_ker + Y_col ∧
        (∀ i : Fin 8, rowVec Y_ker i ∈ piSubspace turboAlphaReal) ∧
        (∀ i : Fin 8, rowVec Y_col i ∈ gaugeSubspace turboAlphaReal) ∧
        Y_kerᵀ * Y_col ≠ 0 ∧
        LinearMap.range Y_kerᵀ.toEuclideanLin = piSubspace turboAlphaReal ∧
        (∀ v ∈ piSubspace turboAlphaReal, ‖Y_ker.toEuclideanLin v‖ ^ 2 = 18 * ‖v‖ ^ 2) ∧
        (∀ w ∈ gaugeSubspace turboAlphaReal, ‖Y_col.toEuclideanLin w‖ ^ 2 = 2 * ‖w‖ ^ 2) ∧
        (∀ v ∈ piSubspace turboAlphaReal, v ≠ 0 →
          2 * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2) ∧
        ∀ D : Matrix.FullSVD 8 5, D.IsFullSVD Y →
          LinearMap.range (rightSingularBlockFirst D 3 (by decide)).toEuclideanLin ≠
            piSubspace turboAlphaReal := by
  obtain ⟨V_ker, V_col, hVker_orth, hVcol_orth, horth_ck, horth_kc, hVker_range, hVcol_range⟩ :=
    turbo_orthonormal_bases
  let C_ker := corrCKer
  let C_col := corrCCol
  let Y_ker : Matrix (Fin 8) (Fin 5) ℝ := C_ker * V_kerᵀ
  let Y_col : Matrix (Fin 8) (Fin 5) ℝ := C_col * V_colᵀ
  let Y : Matrix (Fin 8) (Fin 5) ℝ := Y_ker + Y_col
  let X : Matrix (Fin 8) (Fin 5) ℝ := Matrix.of fun i j ↦ Real.exp (Y i j)
  have hCker_sum : ∀ a : Fin 3, ∑ i : Fin 8, C_ker i a = 0 := by
    intro a; fin_cases a <;> simp [C_ker, corrCKer, Fin.sum_univ_eight]
  have hCcol_sum : ∀ b : Fin 2, ∑ i : Fin 8, C_col i b = 0 := by
    intro b; fin_cases b <;> simp [C_col, corrCCol, Fin.sum_univ_eight]
  have hCker_gram : C_kerᵀ * C_ker = (18 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [C_ker, corrCKer, Matrix.mul_apply, Function.swap, Fin.sum_univ_eight] <;> norm_num
  have hCcol_gram : C_colᵀ * C_col = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [C_col, corrCCol, Matrix.mul_apply, Function.swap, Fin.sum_univ_eight] <;> norm_num
  have hX_pos : ∀ i : Fin 8, IsPosVec (X i) := fun i ↦ (isPosVec_iff _).mpr fun j ↦
    Real.exp_pos (Y i j)
  have hY_log : Y = logDataMatrix X := by
    ext i j; simp [X, logDataMatrix_apply, Real.log_exp]
  have hcenter : centerRows Y = Y := by
    ext i j
    rw [centerRows_apply]
    have hsum : ∑ r : Fin 8, Y r j = 0 := by
      simp only [Y, Y_ker, Y_col, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_add_distrib]
      have hs1 : ∑ r : Fin 8, ∑ a : Fin 3, C_ker r a * V_ker j a = 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hCker_sum, zero_mul, Finset.sum_const_zero]
      have hs2 : ∑ r : Fin 8, ∑ b : Fin 2, C_col r b * V_col j b = 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hCcol_sum, zero_mul, Finset.sum_const_zero]
      rw [hs1, hs2, add_zero]
    rw [hsum, mul_zero, sub_zero]
  have hker_rows : ∀ i : Fin 8, rowVec Y_ker i ∈ piSubspace turboAlphaReal := by
    intro i
    rw [← hVker_range]
    refine ⟨rowVec C_ker i, ?_⟩
    ext j
    simp only [Y_ker, toEuclideanLin_apply_coord, rowVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  have hcol_rows : ∀ i : Fin 8, rowVec Y_col i ∈ gaugeSubspace turboAlphaReal := by
    intro i
    rw [← hVcol_range]
    refine ⟨rowVec C_col i, ?_⟩
    ext j
    simp only [Y_col, toEuclideanLin_apply_coord, rowVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  have hcross_ne : Y_kerᵀ * Y_col ≠ 0 := by
    intro hzero
    have hprod : V_kerᵀ * (Y_kerᵀ * Y_col) * V_col = C_kerᵀ * C_col := by
      calc V_kerᵀ * (Y_kerᵀ * Y_col) * V_col
          = (V_kerᵀ * V_ker) * (C_kerᵀ * C_col) * (V_colᵀ * V_col) := by
              simp [Y_ker, Y_col, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = C_kerᵀ * C_col := by rw [hVker_orth, hVcol_orth, Matrix.one_mul, Matrix.mul_one]
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at hprod
    have h00 := congrFun (congrFun hprod.symm 0) 0
    simp [C_ker, C_col, corrCKer, corrCCol, Matrix.mul_apply, Function.swap,
      Fin.sum_univ_eight] at h00
  have hYker_t : Y_kerᵀ = V_ker * C_kerᵀ := by
    simp [Y_ker, Matrix.transpose_mul]
  have hrange_ker : LinearMap.range Y_kerᵀ.toEuclideanLin = piSubspace turboAlphaReal := by
    rw [← hVker_range, hYker_t]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨C_kerᵀ.toEuclideanLin x, (mul_toEuclideanLin V_ker C_kerᵀ x).symm⟩
    · rintro _ ⟨a, rfl⟩
      refine ⟨(18 : ℝ)⁻¹ • C_ker.toEuclideanLin a, ?_⟩
      rw [map_smul, mul_toEuclideanLin, ← mul_toEuclideanLin C_kerᵀ C_ker a, hCker_gram,
        map_smul, LinearMap.smul_apply, one_toEuclideanLin, map_smul, smul_smul]
      norm_num
  have hker_norm :
      ∀ v ∈ piSubspace turboAlphaReal, ‖Y_ker.toEuclideanLin v‖ ^ 2 = 18 * ‖v‖ ^ 2 := by
    intro v hv
    rw [← hVker_range] at hv
    rcases hv with ⟨a, rfl⟩
    have hva : V_kerᵀ.toEuclideanLin (V_ker.toEuclideanLin a) = a := by
      rw [← mul_toEuclideanLin, hVker_orth, one_toEuclideanLin]
    have hnorm_v : ‖V_ker.toEuclideanLin a‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_eq_inner, hVker_orth, one_toEuclideanLin,
        real_inner_self_eq_norm_sq]
    rw [show Y_ker.toEuclideanLin (V_ker.toEuclideanLin a) = C_ker.toEuclideanLin a by
      rw [mul_toEuclideanLin, hva]]
    rw [norm_sq_toEuclideanLin_eq_inner, hCker_gram, map_smul, LinearMap.smul_apply,
      inner_smul_right, one_toEuclideanLin, real_inner_self_eq_norm_sq, hnorm_v]
  have hcol_norm :
      ∀ w ∈ gaugeSubspace turboAlphaReal, ‖Y_col.toEuclideanLin w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
    intro w hw
    rw [← hVcol_range] at hw
    rcases hw with ⟨b, rfl⟩
    have hwb : V_colᵀ.toEuclideanLin (V_col.toEuclideanLin b) = b := by
      rw [← mul_toEuclideanLin, hVcol_orth, one_toEuclideanLin]
    have hnorm_w : ‖V_col.toEuclideanLin b‖ ^ 2 = ‖b‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_eq_inner, hVcol_orth, one_toEuclideanLin,
        real_inner_self_eq_norm_sq]
    rw [show Y_col.toEuclideanLin (V_col.toEuclideanLin b) = C_col.toEuclideanLin b by
      rw [mul_toEuclideanLin, hwb]]
    rw [norm_sq_toEuclideanLin_eq_inner, hCcol_gram, map_smul, LinearMap.smul_apply,
      inner_smul_right, one_toEuclideanLin, real_inner_self_eq_norm_sq, hnorm_w]
  have hdom : ∀ v ∈ piSubspace turboAlphaReal, v ≠ 0 →
      2 * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2 := by
    intro v hv hv_ne
    rw [hker_norm v hv]
    have hpos_v : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    linarith
  have hcol_zero_pi : ∀ v ∈ piSubspace turboAlphaReal, Y_col.toEuclideanLin v = 0 := by
    intro v hv
    rw [← hVker_range] at hv
    rcases hv with ⟨a, rfl⟩
    rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_colᵀ V_ker a, horth_ck,
      map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, map_zero]
  refine ⟨X, Y, Y_ker, Y_col, hX_pos, hY_log, hcenter, rfl, hker_rows, hcol_rows, hcross_ne,
    hrange_ker, hker_norm, hcol_norm, hdom, fun D hD ↦ ?_⟩
  let a₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 0]
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₀ : EuclideanSpace ℝ (Fin 5) := V_ker.toEuclideanLin a₀
  let g₀ : EuclideanSpace ℝ (Fin 5) := V_col.toEuclideanLin b₀
  let z : EuclideanSpace ℝ (Fin 5) := p₀ + g₀
  have hperp_pg : ⟪p₀, g₀⟫ = 0 := by
    dsimp only [p₀, g₀]
    rw [inner_toEuclideanLin_eq_inner_transpose, ← mul_toEuclideanLin, horth_kc,
      map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, inner_zero_right]
  have hp₀_norm : ‖p₀‖ ^ 2 = 9 := by
    rw [norm_sq_toEuclideanLin_eq_inner, hVker_orth, one_toEuclideanLin, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp [a₀]
    norm_num
  have hg₀_norm : ‖g₀‖ ^ 2 = 1 := by
    rw [norm_sq_toEuclideanLin_eq_inner, hVcol_orth, one_toEuclideanLin, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [b₀]
  have hz_norm : ‖z‖ ^ 2 = 10 := by
    rw [show z = p₀ + g₀ from rfl, norm_add_sq_real, hp₀_norm, hg₀_norm, hperp_pg]
    norm_num
  have hYz : Y.toEuclideanLin z = C_ker.toEuclideanLin a₀ + C_col.toEuclideanLin b₀ := by
    have hker_p : Y_ker.toEuclideanLin p₀ = C_ker.toEuclideanLin a₀ := by
      rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_kerᵀ V_ker a₀, hVker_orth, one_toEuclideanLin]
    have hker_g : Y_ker.toEuclideanLin g₀ = 0 := by
      rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_kerᵀ V_col b₀, horth_kc,
        map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, map_zero]
    have hcol_p : Y_col.toEuclideanLin p₀ = 0 := by
      rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_colᵀ V_ker a₀, horth_ck,
        map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, map_zero]
    have hcol_g : Y_col.toEuclideanLin g₀ = C_col.toEuclideanLin b₀ := by
      rw [mul_toEuclideanLin, ← mul_toEuclideanLin V_colᵀ V_col b₀, hVcol_orth, one_toEuclideanLin]
    rw [show z = p₀ + g₀ from rfl, map_add Matrix.toEuclideanLin, LinearMap.add_apply, map_add,
      map_add, hker_p, hker_g, hcol_p, hcol_g, add_zero, zero_add]
  have hYz_norm : ‖Y.toEuclideanLin z‖ ^ 2 = 200 := by
    rw [hYz, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_eight]
    simp [C_ker, C_col, corrCKer, corrCCol, a₀, b₀]
    norm_num
  exact not_range_first_eq_piSubspace_of_witness (by decide) rfl hcol_zero_pi hker_norm
    (z := z) (by rw [hz_norm, hYz_norm]; norm_num) D hD

end PCAErrata

section DataGenErratum

/-- Counterexample to the uncentered within-cluster deviation formula on the turbomachinery
gauge-variation domain $[10^{0.5}, 10^3] \times [10^{-1.5}, 10^{0.5}]$: for the two-point single
cluster `manifoldGaugeRescaledX` at $(\varphi, \mathrm{Ma}) = (0.25, 0.20)$ with scales
$(N_1, D_1) = (10, 1)$ and $(N_2, D_2) = (100, 1)$, subtracting the cluster mean makes the first
within-cluster deviation strictly distinct from $\alpha (\log 1, -\log 10)^T$. -/
theorem erratum_datagen_uncentered_counterexample :
    (∀ i : Fin 2,
      (![10, 100] : Fin 2 → ℝ) i ∈ Set.Icc ((10 : ℝ) ^ (1 / 2 : ℝ)) ((10 : ℝ) ^ (3 : ℝ)) ∧
        (1 : ℝ) ∈ Set.Icc ((10 : ℝ) ^ (-3 / 2 : ℝ)) ((10 : ℝ) ^ (1 / 2 : ℝ))) ∧
      (∀ i : Fin 2, IsPosVec (manifoldGaugeRescaledX i)) ∧
      (∀ i : Fin 2,
        monomial (fun j ↦ (aPsi j : ℝ)) (manifoldGaugeRescaledX i) =
          perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (manifoldGaugeRescaledX i))
            (monomial (fun j ↦ (aMa j : ℝ)) (manifoldGaugeRescaledX i))) ∧
      rowVec (withinClusterDev (logDataMatrix manifoldGaugeRescaledX) (fun _ : Fin 2 ↦ ())) 0 ≠
        turboAlphaReal.toEuclideanLin (WithLp.toLp 2 ![Real.log 1, -Real.log 10]) := by
  have h10_gt : (1 : ℝ) < 10 := by norm_num
  have hD_mem : (1 : ℝ) ∈ Set.Icc ((10 : ℝ) ^ (-3 / 2 : ℝ)) ((10 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [show (1 : ℝ) = (10 : ℝ) ^ (0 : ℝ) by simp]
    exact ⟨Real.rpow_le_rpow_of_exponent_le h10_gt.le (by norm_num),
      Real.rpow_le_rpow_of_exponent_le h10_gt.le (by norm_num)⟩
  have hN_mem : ∀ i : Fin 2,
      (![10, 100] : Fin 2 → ℝ) i ∈ Set.Icc ((10 : ℝ) ^ (1 / 2 : ℝ)) ((10 : ℝ) ^ (3 : ℝ)) := by
    intro i
    fin_cases i
    · refine ⟨?_, ?_⟩
      · calc (10 : ℝ) ^ (1 / 2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h10_gt.le (by norm_num)
          _ = 10 := Real.rpow_one 10
      · calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
          _ ≤ (10 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h10_gt.le (by norm_num)
    · refine ⟨?_, ?_⟩
      · calc (10 : ℝ) ^ (1 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h10_gt.le (by norm_num)
          _ = 100 := by norm_num
      · calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (10 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h10_gt.le (by norm_num)
  obtain ⟨hpos, hmap, _, _⟩ := erratum_manifold_gauge_rescaled_counterexample
  refine ⟨fun i ↦ ⟨hN_mem i, hD_mem⟩, hpos, hmap, ?_⟩
  intro heq
  have hcoord2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) heq
  simp only [rowVec_apply, withinClusterDev_apply, clusterMean_apply, clusterSize_apply,
    Finset.filter_true, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
    logDataMatrix_apply, manifoldGaugeRescaledX_apply, turboRealization_apply,
    toEuclideanLin_apply_coord, turboAlphaReal_apply] at hcoord2
  change Real.log 10 - (2 : ℝ)⁻¹ * (Real.log 10 + Real.log 100) =
    0 * Real.log 1 + -1 * -Real.log 10 at hcoord2
  have hlog100 : Real.log 100 = 2 * Real.log 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog100] at hcoord2
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos h10_gt
  linarith

end DataGenErratum

section ReconstructionErratum

/-- No bivariate real polynomial agrees with the synthetic compressor performance map `perfMap`
across the operating rectangle $[0.07, 0.43] \times [0.20, 0.65]$. -/
theorem erratum_perfMap_not_polynomial :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
      ∀ φ ∈ Set.Icc (7 / 100 : ℝ) (43 / 100),
      ∀ Ma ∈ Set.Icc (20 / 100 : ℝ) (65 / 100),
        MvPolynomial.eval ![φ, Ma] P = perfMap φ Ma := by
  rintro ⟨P, hP⟩
  let toUni : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (25 / 100), Polynomial.X]
  let p : Polynomial ℝ := toUni P
  have hp_eval : ∀ x : ℝ, Polynomial.eval x p = MvPolynomial.eval ![25 / 100, x] P := by
    intro x
    have hhom : (Polynomial.evalRingHom x).comp toUni = MvPolynomial.eval ![25 / 100, x] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [toUni]
      · intro i; fin_cases i <;> simp [toUni]
    exact RingHom.congr_fun hhom P
  let wPoly : Polynomial ℝ := Polynomial.C (18 / 100) - Polynomial.C (6 / 100) * Polynomial.X
  let psiPeakPoly : Polynomial ℝ :=
    Polynomial.C (55 / 100) * (1 - Polynomial.C (1 / 2) * Polynomial.X ^ 2)
  let phiOptPoly : Polynomial ℝ :=
    Polynomial.C (25 / 100) + Polynomial.C (1 / 10) * Polynomial.X
  let numPoly : Polynomial ℝ :=
    psiPeakPoly * (wPoly ^ 2 - (Polynomial.C (25 / 100) - phiOptPoly) ^ 2)
  have hφ_mem : (25 / 100 : ℝ) ∈ Set.Icc (7 / 100 : ℝ) (43 / 100) := by
    constructor <;> norm_num
  have hsub : Set.Icc (20 / 100 : ℝ) (65 / 100) ⊆
      {x : ℝ | Polynomial.eval x (wPoly ^ 2 * p) = Polynomial.eval x numPoly} := by
    intro x hx
    have hw_ne : mapWidth x ≠ 0 := (mapWidth_pos_on_domain hx).ne'
    have hPx : Polynomial.eval x p = perfMap (25 / 100) x :=
      (hp_eval x).trans (hP (25 / 100) hφ_mem x hx)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, wPoly,
      numPoly, psiPeakPoly, phiOptPoly, hPx]
    rw [perfMap_def, psiPeak_def, phiOpt_def]
    have hw_eq : (18 / 100 - 6 / 100 * x : ℝ) = mapWidth x := (mapWidth_def x).symm
    rw [hw_eq]
    field_simp [hw_ne]
  have hinf : ({x : ℝ | Polynomial.eval x (wPoly ^ 2 * p) = Polynomial.eval x numPoly}).Infinite :=
    (Set.Icc_infinite (by norm_num : (20 / 100 : ℝ) < 65 / 100)).mono hsub
  have hpoly_eq : wPoly ^ 2 * p = numPoly :=
    Polynomial.eq_of_infinite_eval_eq (wPoly ^ 2 * p) numPoly hinf
  have heval3 := congrArg (Polynomial.eval 3) hpoly_eq
  simp only [wPoly, numPoly, psiPeakPoly, phiOptPoly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at heval3
  norm_num at heval3

/-- Bivariate real polynomial in $(\varphi, \mathrm{Ma})$ obtained by clearing the squared
denominator $w(\mathrm{Ma})^2$ of `perfMap`. -/
noncomputable def perfMapClearedPoly : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.C (55 / 100) * (1 - MvPolynomial.C (1 / 2) * MvPolynomial.X 1 ^ 2)) *
    ((MvPolynomial.C (18 / 100) - MvPolynomial.C (6 / 100) * MvPolynomial.X 1) ^ 2 -
      (MvPolynomial.X 0 -
        (MvPolynomial.C (25 / 100) + MvPolynomial.C (1 / 10) * MvPolynomial.X 1)) ^ 2)

theorem perfMapClearedPoly_def :
    perfMapClearedPoly =
      (MvPolynomial.C (55 / 100) * (1 - MvPolynomial.C (1 / 2) * MvPolynomial.X 1 ^ 2)) *
        ((MvPolynomial.C (18 / 100) - MvPolynomial.C (6 / 100) * MvPolynomial.X 1) ^ 2 -
          (MvPolynomial.X 0 -
            (MvPolynomial.C (25 / 100) + MvPolynomial.C (1 / 10) * MvPolynomial.X 1)) ^ 2) := by
  rfl

@[simp]
theorem eval_perfMapClearedPoly (v : Fin 2 → ℝ) :
    MvPolynomial.eval v perfMapClearedPoly =
      psiPeak (v 1) * (mapWidth (v 1) ^ 2 - (v 0 - phiOpt (v 1)) ^ 2) := by
  rw [perfMapClearedPoly_def, psiPeak_def, mapWidth_def, phiOpt_def]
  simp

private lemma natDegree_eval2_zero_X_le_totalDegree (Q : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C (![0, Polynomial.X] : Fin 2 → Polynomial ℝ) Q).natDegree ≤
      Q.totalDegree := by
  let ev : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (![0, Polynomial.X] : Fin 2 → Polynomial ℝ)
  change (ev Q).natDegree ≤ Q.totalDegree
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le Q.support _ fun m hm ↦ ?_
  have hmon : ev (MvPolynomial.monomial m (Q.coeff m)) =
      Polynomial.C (Q.coeff m) *
        (0 : Polynomial ℝ) ^ (m 0) * Polynomial.X ^ (m 1) := by
    have hv0 : (![0, Polynomial.X] : Fin 2 → Polynomial ℝ) 0 = 0 := rfl
    have hv1 : (![0, Polynomial.X] : Fin 2 → Polynomial ℝ) 1 = Polynomial.X := rfl
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, hv0, hv1, mul_assoc]
  have hdeg_le : (ev (MvPolynomial.monomial m (Q.coeff m))).natDegree ≤ m 1 := by
    rw [hmon, mul_assoc]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    by_cases hm0 : m 0 = 0
    · simp [hm0]
    · simp [zero_pow hm0]
  have hm1_le : m 1 ≤ m.sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  exact hdeg_le.trans (hm1_le.trans (MvPolynomial.le_totalDegree hm))

/-- The cleared-denominator polynomial `perfMapClearedPoly` has exact total degree `4`. -/
theorem totalDegree_perfMapClearedPoly : perfMapClearedPoly.totalDegree = 4 := by
  apply le_antisymm
  · rw [perfMapClearedPoly_def]
    have hd_X0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 :=
      MvPolynomial.totalDegree_X 0
    have hd_X1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 :=
      MvPolynomial.totalDegree_X 1
    have hf1 : (MvPolynomial.C (55 / 100 : ℝ) *
        (1 - MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (1 : Fin 2) ^ 2)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
    have hw1 : (MvPolynomial.C (18 / 100 : ℝ) -
        MvPolynomial.C (6 / 100 : ℝ) * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, hd_X1]
    have hphi1 : (MvPolynomial.X (0 : Fin 2) -
        (MvPolynomial.C (25 / 100 : ℝ) +
          MvPolynomial.C (1 / 10 : ℝ) * MvPolynomial.X (1 : Fin 2))).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (le_of_eq hd_X0) ?_)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, hd_X1]
    have hf2 : (((MvPolynomial.C (18 / 100 : ℝ) -
          MvPolynomial.C (6 / 100 : ℝ) * MvPolynomial.X (1 : Fin 2)) ^ 2 -
        (MvPolynomial.X (0 : Fin 2) -
          (MvPolynomial.C (25 / 100 : ℝ) +
            MvPolynomial.C (1 / 10 : ℝ) * MvPolynomial.X (1 : Fin 2))) ^ 2)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hf1 hf2)
  · let q : Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C (![0, Polynomial.X] : Fin 2 → Polynomial ℝ)
        perfMapClearedPoly
    have hq_le : q.natDegree ≤ perfMapClearedPoly.totalDegree :=
      natDegree_eval2_zero_X_le_totalDegree perfMapClearedPoly
    have hq_expand : q =
        Polynomial.C (-3311 / 200000) + Polynomial.C (-1969 / 50000) * Polynomial.X +
          Polynomial.C (1903 / 400000) * Polynomial.X ^ 2 +
          Polynomial.C (1969 / 100000) * Polynomial.X ^ 3 +
          Polynomial.C (11 / 6250) * Polynomial.X ^ 4 := by
      apply Polynomial.funext
      intro x
      have hv0 : (![0, Polynomial.X] : Fin 2 → Polynomial ℝ) 0 = 0 := rfl
      have hv1 : (![0, Polynomial.X] : Fin 2 → Polynomial ℝ) 1 = Polynomial.X := rfl
      simp only [q, perfMapClearedPoly_def, map_mul, map_sub, map_add, map_pow, map_one,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', hv0, hv1, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
      ring
    have hcoeff4 : q.coeff 4 ≠ 0 := by
      rw [hq_expand]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    exact (Polynomial.le_natDegree_of_ne_zero hcoeff4).trans hq_le

/-- Repaired polynomial identity for the synthetic performance map: `perfMapClearedPoly` has total
degree `4`, and away from the pole $\mathrm{Ma} = 3$ where $w(\mathrm{Ma}) = 0$, clearing the
squared half-width yields $w(\mathrm{Ma})^2 \psi(\varphi, \mathrm{Ma}) =
P(\varphi, \mathrm{Ma})$. -/
theorem mapWidth_sq_mul_perfMap_eq_poly4 :
    perfMapClearedPoly.totalDegree = 4 ∧
      ∀ φ Ma : ℝ, Ma ≠ 3 →
        mapWidth Ma ^ 2 * perfMap φ Ma = MvPolynomial.eval ![φ, Ma] perfMapClearedPoly := by
  refine ⟨totalDegree_perfMapClearedPoly, fun φ Ma hMa ↦ ?_⟩
  have hw_ne : mapWidth Ma ≠ 0 := by
    rw [mapWidth_def]
    intro h0
    apply hMa
    linarith
  rw [eval_perfMapClearedPoly, perfMap_def]
  change mapWidth Ma ^ 2 * (psiPeak Ma * (1 - ((φ - phiOpt Ma) / mapWidth Ma) ^ 2)) =
    psiPeak Ma * (mapWidth Ma ^ 2 - (φ - phiOpt Ma) ^ 2)
  field_simp [hw_ne]

end ReconstructionErratum

end Papers.arxiv_2606_16737

end
