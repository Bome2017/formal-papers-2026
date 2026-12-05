module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik,
   "A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
   Trees", arXiv:2610.10107 (v1), https://arxiv.org/abs/2610.10107. Original paper copyright (c)
   2026 Metrose Metsidik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_10107.Charpoly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Reduction, Boundary Root Equations, and Coincidences for Dendrimer and Bethe Trees

This module formalizes Section 4 and Section 6 of `arXiv:2610.10107v1`:
1. Chebyshev boundary equations for `lapTreeRecPoly` and `aAlphaTreeRecPoly`, trigonometric and
   hyperbolic equivalences, positivity for `1 ≤ x`, `x = -1` threshold, and $L / L^+$ end factor.
2. Exact root multiplicities and Chebyshev eigenvalue characterizations for $L / L^+$ on
   `dendrimerTree n k` and `betheTree n k`, plus simplicity of all roots of `betheLapEndFactor`.
3. Adjacency cosine spectra, `betheTree n 2 ≃g pathGraph (n + 1)`, `0`-eigenvalue coincidence,
   general `f 1 k ^ 2 = f k k ^ 2` Chebyshev reduction, and the `k = 2` ABC exception.

## Main declarations

- **Proposition 4.1 (`SimpleGraph`)**: `isRoot_lapTreeRecPoly_iff`,
  `chebyshevU_boundary_cos_eq_zero_iff`, `chebyshevU_boundary_neg_cosh_eq_zero_iff`,
  `chebyshevU_boundary_pos_of_one_lt`, `chebyshevU_boundary_eval_one_pos`,
  `chebyshevU_boundary_eval_neg_one_eq_zero_iff`, `eval_lapTreeRecPoly_sub_eq_chebyshevU`,
  `isRoot_lapTreeRecPoly_sub_iff`, `eval_aAlphaTreeRecPoly_eq_chebyshevU`,
  `isRoot_aAlphaTreeRecPoly_iff`.
- **Dendrimer $L / L^+$ (`SimpleGraph`)**:
  `rootMultiplicity_charpoly_signlessLapMatrix_dendrimerTree`,
  `rootMultiplicity_charpoly_lapMatrix_dendrimerTree`,
  `isRoot_charpoly_signlessLapMatrix_dendrimerTree_iff`,
  `isRoot_charpoly_signlessLapMatrix_dendrimerTree_two_iff`,
  `isRoot_charpoly_lapMatrix_dendrimerTree_iff`, `isRoot_charpoly_lapMatrix_dendrimerTree_two_iff`.
- **Bethe $L / L^+$ (`SimpleGraph`)**: `betheLapEndFactor`, `betheLapEndFactor_def`,
  `betheLapEndFactor_ne_zero`, `eval_betheLapEndFactor`, `isRoot_betheLapEndFactor_iff`,
  `betheLapEndFactor_cos_root_pos`, `rootMultiplicity_betheLapEndFactor_zero`,
  `rootMultiplicity_betheLapEndFactor_cos`, `nodup_roots_betheLapEndFactor`,
  `rootMultiplicity_charpoly_signlessLapMatrix_betheTree`,
  `rootMultiplicity_charpoly_lapMatrix_betheTree`,
  `isRoot_charpoly_signlessLapMatrix_betheTree_iff`,
  `isRoot_charpoly_signlessLapMatrix_betheTree_two_iff`,
  `isRoot_charpoly_lapMatrix_betheTree_iff`, `isRoot_charpoly_lapMatrix_betheTree_two_iff`.
- **Section 6 (`SimpleGraph`)**: `eval_adjTreeRecPoly_eq_chebyshevU`, `isRoot_adjTreeRecPoly_iff`,
  `rootMultiplicity_adjTreeRecPoly_cos`, `eval_adjTreeRecPoly_sub_eq_chebyshevU`,
  `isRoot_charpoly_adjMatrix_betheTree_iff_of_three_le`, `betheVertex_two_eq_replicate`,
  `betheTreeTwoIsoPathGraph`, `betheTreeTwoIsoPathGraph_apply`,
  `betheTreeTwoIsoPathGraph_symm_apply`, `isRoot_charpoly_adjMatrix_betheTree_two_iff`,
  `isRoot_charpoly_adjMatrix_pathGraph_iff`, `isRoot_adjTreeRecPoly_zero_even`,
  `one_lt_rootMultiplicity_zero_charpoly_adjMatrix_betheTree`,
  `eval_treeRecPoly_eq_chebyshevU_of_sq_eq`, `isRoot_treeRecPoly_iff_chebyshevU_of_sq_eq`,
  `abcWeight_sq_eq_iff_two`, `abcWeight_two_sq`, `abcWeight_self_sq_lt_one_sq_of_three_le`,
  `common_isRoot_treeRecPoly_cos_iff`, `common_isRoot_adjTreeRecPoly_iff`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:cheb-roots}`, `\label{prop:cheb-roots}`, `\label{cor:D-L+}`,
`\label{cor:B-L+}`) and Section 6 (`\label{rmk:few-eigen}`) of `arXiv:2610.10107v1`:
- `\label{prop:cheb-roots}`: `SimpleGraph.isRoot_lapTreeRecPoly_iff`,
  `SimpleGraph.chebyshevU_boundary_*`, `SimpleGraph.eval_lapTreeRecPoly_sub_eq_chebyshevU`,
  `SimpleGraph.isRoot_lapTreeRecPoly_sub_iff`, `SimpleGraph.eval_aAlphaTreeRecPoly_eq_chebyshevU`,
  `SimpleGraph.isRoot_aAlphaTreeRecPoly_iff`.
- `\label{cor:D-L+}`: `SimpleGraph.rootMultiplicity_charpoly_*_dendrimerTree`,
  `SimpleGraph.isRoot_charpoly_*_dendrimerTree*`.
- `\label{cor:B-L+}`: `SimpleGraph.betheLapEndFactor*`, `SimpleGraph.eval_betheLapEndFactor`,
  `SimpleGraph.isRoot_betheLapEndFactor_iff`, `SimpleGraph.rootMultiplicity_betheLapEndFactor_*`,
  `SimpleGraph.nodup_roots_betheLapEndFactor`, `SimpleGraph.rootMultiplicity_charpoly_*_betheTree`,
  `SimpleGraph.isRoot_charpoly_*_betheTree*`.
- Section 6 & `\label{rmk:few-eigen}`: `SimpleGraph.eval_adjTreeRecPoly*`,
  `SimpleGraph.isRoot_adjTreeRecPoly*`, `SimpleGraph.rootMultiplicity_adjTreeRecPoly_cos`,
  `SimpleGraph.isRoot_charpoly_adjMatrix_*`, `SimpleGraph.betheVertex_two_eq_replicate`,
  `SimpleGraph.betheTreeTwoIsoPathGraph*`,
  `SimpleGraph.one_lt_rootMultiplicity_zero_charpoly_adjMatrix_betheTree`,
  `SimpleGraph.eval_treeRecPoly_eq_chebyshevU_of_sq_eq`,
  `SimpleGraph.isRoot_treeRecPoly_iff_chebyshevU_of_sq_eq`, `SimpleGraph.abcWeight_*`,
  `SimpleGraph.common_isRoot_*`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_10107

open _root_.SimpleGraph

namespace SimpleGraph

/-! ### Private Helpers -/

section Helpers

private lemma eval_treeRecPoly_eq_chebyshevU_of_sq (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k n : ℕ)
    (s lam : ℝ) (hf : f 1 k ^ 2 = f k k ^ 2) (hs_ne : s ≠ 0)
    (hs_sq : s ^ 2 = f k k ^ 2 * ((k : ℝ) - 1)) :
    let x := (lam - g k) / (2 * s)
    let δ := (g k - g 1) / s
    (treeRecPoly f g k n).eval lam = s ^ (n + 1) *
      ((Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval x +
        δ * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x) := by
  intro x δ
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [eval_treeRecPoly_zero, zero_add, pow_one, Nat.cast_zero, zero_add,
      Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    dsimp only [x, δ]; field_simp [hs_ne]; ring
  | one =>
    rw [eval_treeRecPoly_one, hf, ← hs_sq, show (1 : ℕ) + 1 = 2 by rfl, Nat.cast_one,
      show (1 : ℤ) + 1 = 2 by rfl, Polynomial.Chebyshev.U_two, Polynomial.Chebyshev.U_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    dsimp only [x, δ]; field_simp [hs_ne]; ring
  | more m ih0 ih1 =>
    rw [eval_treeRecPoly_add_two, ← hs_sq, ih1, ih0]
    have hrec1 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ ((m : ℤ) + 1))
    have hrec0 := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hrec1 hrec0
    rw [show ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 2 by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, hrec1, hrec0,
      ← show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 1 by push_cast; ring,
      ← show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring,
      show lam - g k = 2 * s * x by dsimp only [x]; field_simp [hs_ne]]
    ring

private lemma rootMultiplicity_pow {p : ℝ[X]} (hp : p ≠ 0) (m : ℕ) (x : ℝ) :
    (p ^ m).rootMultiplicity x = m * p.rootMultiplicity x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hp) hp), ih]; ring

private lemma rootMultiplicity_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (x : ℝ) :
    (∏ i ∈ s, f i).rootMultiplicity x = ∑ i ∈ s, (f i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr hfs)), ih hfs]

private lemma lapTreeRecPoly_sub_ne_zero (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    lapTreeRecPoly k n - lapTreeRecPoly k (n - 2) ≠ 0 := fun h ↦ by
  have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
  rw [lapTreeRecPoly_def, lapTreeRecPoly_def, natDegree_treeRecPoly, natDegree_treeRecPoly] at hdeg
  omega

private lemma one_le_eval_U_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ∀ m : ℕ, 1 ≤ (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x ∧
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x ≤
        (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval x
  | 0 => by simp [Polynomial.Chebyshev.U_one]; linarith
  | m + 1 => by
    have ih := one_le_eval_U_of_one_le hx m
    have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hrec
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, hrec,
      ← show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
    nlinarith [ih.1, ih.2]

private lemma eval_U_eq_zero_iff_cos (n : ℕ) (y : ℝ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y = 0 ↔
      ∃ ℓ : Fin n, y = Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  have hmem : (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y = 0 ↔
      y ∈ (Polynomial.Chebyshev.U ℝ (n : ℤ)).roots := by
    rw [Polynomial.mem_roots (Polynomial.Chebyshev.U_ne_zero ℝ (n : ℤ) (by omega)),
      Polynomial.IsRoot.def]
  rw [hmem, Polynomial.Chebyshev.roots_U_real, Finset.mem_val, Finset.mem_image]
  exact ⟨fun ⟨ℓ, hℓ, hy⟩ ↦ ⟨⟨ℓ, Finset.mem_range.mp hℓ⟩, hy.symm⟩,
    fun ⟨ℓ, hy⟩ ↦ ⟨ℓ.1, Finset.mem_range.mpr ℓ.2, hy.symm⟩⟩

end Helpers

/-! ### Section 4: Chebyshev Boundary Equations and Reductions (`\label{prop:cheb-roots}`) -/

section ChebyshevRootsProp

/-- For `2 ≤ k`, `lam` is a root of `lapTreeRecPoly k j` iff
`U_{j+1}(x_L) + √(k - 1) * U_j(x_L) = 0`, where `x_L = (lam - k) / (2 * √(k - 1))`. -/
theorem isRoot_lapTreeRecPoly_iff {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (lam : ℝ) :
    (lapTreeRecPoly k j).IsRoot lam ↔
      (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval
          ((lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1))) +
        Real.sqrt ((k : ℝ) - 1) *
          (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval
            ((lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1))) = 0 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Polynomial.IsRoot.def, eval_lapTreeRecPoly_eq_chebyshevU hk j lam, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos (by linarith) _).ne']

/-- For `0 < θ < π`, `U_{j+1}(cos θ) + s * U_j(cos θ) = 0` iff
`sin (((j : ℝ) + 2) * θ) + s * sin (((j : ℝ) + 1) * θ) = 0`. -/
theorem chebyshevU_boundary_cos_eq_zero_iff {θ s : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi)
    (j : ℕ) :
    (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (Real.cos θ) +
        s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) = 0 ↔
      Real.sin (((j : ℝ) + 2) * θ) + s * Real.sin (((j : ℝ) + 1) * θ) = 0 := by
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have hU1 : (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((j : ℝ) + 2) * θ) := by
    have h := Polynomial.Chebyshev.U_real_cos θ (j + 1 : ℤ)
    push_cast at h; convert h using 2; ring
  have hU0 : (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((j : ℝ) + 1) * θ) := by
    have h := Polynomial.Chebyshev.U_real_cos θ (j : ℤ); push_cast at h; exact h
  rw [← mul_eq_zero_iff_right hsin_ne, add_mul, mul_assoc, hU1, hU0]

/-- For `0 < t`, `U_{j+1}(-cosh t) + s * U_j(-cosh t) = 0` iff
`s * sinh (((j : ℝ) + 1) * t) = sinh (((j : ℝ) + 2) * t)`. -/
theorem chebyshevU_boundary_neg_cosh_eq_zero_iff {t s : ℝ} (ht : 0 < t) (j : ℕ) :
    (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (-Real.cosh t) +
        s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (-Real.cosh t) = 0 ↔
      s * Real.sinh (((j : ℝ) + 1) * t) = Real.sinh (((j : ℝ) + 2) * t) := by
  have hsinh_ne : Real.sinh t ≠ 0 := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -t < t by linarith)]
  have hneg1 := Polynomial.Chebyshev.U_eval_neg (R := ℝ) (j + 1) (Real.cosh t)
  push_cast at hneg1; rw [Int.negOnePow_succ, Units.val_neg, Int.cast_neg] at hneg1
  have hneg0 := Polynomial.Chebyshev.U_eval_neg (R := ℝ) j (Real.cosh t)
  have hcosh1 : (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (Real.cosh t) * Real.sinh t =
      Real.sinh (((j : ℝ) + 2) * t) := by
    have h := Polynomial.Chebyshev.U_real_cosh t (j + 1 : ℤ)
    push_cast at h; convert h using 2; ring
  have hcosh0 : (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cosh t) * Real.sinh t =
      Real.sinh (((j : ℝ) + 1) * t) := by
    have h := Polynomial.Chebyshev.U_real_cosh t (j : ℤ); push_cast at h; exact h
  have hmul :
      ((Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (-Real.cosh t) +
          s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (-Real.cosh t)) * Real.sinh t =
        ((j : ℤ).negOnePow : ℝ) *
          (s * Real.sinh (((j : ℝ) + 1) * t) - Real.sinh (((j : ℝ) + 2) * t)) := by
    rw [hneg1, hneg0]
    linear_combination -((j : ℤ).negOnePow : ℝ) * hcosh1 + s * ((j : ℤ).negOnePow : ℝ) * hcosh0
  have hsgn_ne : ((j : ℤ).negOnePow : ℝ) ≠ 0 := by exact_mod_cast (j : ℤ).negOnePow.ne_zero
  rw [← mul_eq_zero_iff_right hsinh_ne, hmul, mul_eq_zero, or_iff_right hsgn_ne, sub_eq_zero]

/-- For `1 < x` and `0 ≤ s`, `0 < U_{j+1}(x) + s * U_j(x)`, so no solution exists with
`1 < x`. -/
theorem chebyshevU_boundary_pos_of_one_lt {x s : ℝ} (hx : 1 < x) (hs : 0 ≤ s) (j : ℕ) :
    0 < (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval x +
      s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x := by
  have hU0 := (one_le_eval_U_of_one_le hx.le j).1
  have hU1 := (one_le_eval_U_of_one_le hx.le (j + 1)).1
  push_cast at hU1
  linarith [mul_nonneg hs (by linarith : 0 ≤ (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x)]

/-- At `x = 1` with `0 ≤ s`, `0 < U_{j+1}(1) + s * U_j(1)`. -/
theorem chebyshevU_boundary_eval_one_pos {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    0 < (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval 1 +
      s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval 1 := by
  rw [Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_one]; push_cast; positivity

/-- At `x = -1`, `U_{j+1}(-1) + s * U_j(-1) = 0` iff `s = ((j : ℝ) + 2) / ((j : ℝ) + 1)`. -/
theorem chebyshevU_boundary_eval_neg_one_eq_zero_iff (s : ℝ) (j : ℕ) :
    (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (-1) +
        s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (-1) = 0 ↔
      s = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
  rw [Polynomial.Chebyshev.U_eval_neg_one, Polynomial.Chebyshev.U_eval_neg_one,
    Int.negOnePow_succ, Units.val_neg, Int.cast_neg]
  have hsgn_ne : ((j : ℤ).negOnePow : ℝ) ≠ 0 := by exact_mod_cast (j : ℤ).negOnePow.ne_zero
  have hfac : (-((j : ℤ).negOnePow : ℝ)) * ((j + 1 : ℤ) + 1 : ℝ) +
      s * (((j : ℤ).negOnePow : ℝ) * ((j : ℤ) + 1 : ℝ)) =
        ((j : ℤ).negOnePow : ℝ) * (s * ((j : ℝ) + 1) - ((j : ℝ) + 2)) := by push_cast; ring
  rw [hfac, mul_eq_zero, or_iff_right hsgn_ne, sub_eq_zero, eq_div_iff (by positivity)]

/-- Chebyshev-II reduction of `lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)` (`2 ≤ n`, `2 ≤ k`).
-/
theorem eval_lapTreeRecPoly_sub_eq_chebyshevU {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let xL := (lam - (k : ℝ)) / (2 * s)
    (lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)).eval lam =
      ((k : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * lam *
        (s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL -
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL) := by
  intro s xL
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < (k : ℝ) - 1 := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt hr_pos.le
  have hlam : lam = s ^ 2 + 1 + 2 * s * xL := by
    dsimp only [xL]; rw [hs_sq]; field_simp [hs_pos.ne']; ring
  have hpow : ((k : ℝ) - 1) ^ (((n : ℝ) + 1) / 2) =
      ((k : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) * s ^ 2 := by
    rw [show ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add hr_pos,
      Real.rpow_one, hs_sq]
  have hpow2 : ((k : ℝ) - 1) ^ ((((n - 2 : ℕ) : ℝ) + 1) / 2) =
      ((k : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]; congr 1; ring
  have hrec1 := congrArg (Polynomial.eval xL) (Polynomial.Chebyshev.U_add_one ℝ (n : ℤ))
  have hrec2 := congrArg (Polynomial.eval xL) (Polynomial.Chebyshev.U_sub_two ℝ (n : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hrec1 hrec2
  rw [Polynomial.eval_sub, eval_lapTreeRecPoly_eq_chebyshevU hk n lam,
    eval_lapTreeRecPoly_eq_chebyshevU hk (n - 2) lam, hpow, hpow2,
    show ((n - 2 : ℕ) + 1 : ℤ) = (n : ℤ) - 1 by omega,
    show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega, hrec1, hrec2]
  conv_rhs => rw [hlam]
  ring

/-- Root characterization of `lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)` (`2 ≤ n`, `2 ≤ k`). -/
theorem isRoot_lapTreeRecPoly_sub_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let xL := (lam - (k : ℝ)) / (2 * s)
    (lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)).IsRoot lam ↔
      lam = 0 ∨
        s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL =
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL := by
  intro s xL
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Polynomial.IsRoot.def, eval_lapTreeRecPoly_sub_eq_chebyshevU hn hk lam, mul_assoc,
    mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos (by linarith) _).ne', mul_eq_zero, sub_eq_zero]

/-- Chebyshev-II reduction for `aAlphaTreeRecPoly α k j` when `α ≠ 1` and `2 ≤ k`. -/
theorem eval_aAlphaTreeRecPoly_eq_chebyshevU {α : ℝ} (hα : α ≠ 1) {k : ℕ} (hk : 2 ≤ k)
    (j : ℕ) (lam : ℝ) :
    let β := 1 - α
    let sα := β * Real.sqrt ((k : ℝ) - 1)
    let xα := (lam - α * (k : ℝ)) / (2 * sα)
    let δα := α * Real.sqrt ((k : ℝ) - 1) / β
    (aAlphaTreeRecPoly α k j).eval lam = sα ^ (j + 1) *
      ((Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval xα +
        δα * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval xα) := by
  intro β sα xα δα
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < (k : ℝ) - 1 := by linarith
  have hβ_ne : β ≠ 0 := sub_ne_zero.mpr hα.symm
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hr_pos
  have hev := eval_treeRecPoly_eq_chebyshevU_of_sq (fun _ _ ↦ 1 - α) (fun d ↦ α * d) k j sα lam
    rfl (mul_ne_zero hβ_ne hsqrt_pos.ne')
    (by dsimp only [sα, β]; rw [mul_pow, Real.sq_sqrt hr_pos.le])
  have hδ_eq : (α * (k : ℝ) - α * 1) / sα = δα := by
    dsimp only [sα, δα, β]; field_simp [hβ_ne, hsqrt_pos.ne']; rw [Real.sq_sqrt hr_pos.le]
  dsimp only at hev; rw [aAlphaTreeRecPoly_def, hev, hδ_eq]

/-- For `α ≠ 1` and `2 ≤ k`, `lam` is a root of `aAlphaTreeRecPoly α k j` iff
`U_{j+1}(x_\alpha) + δ_\alpha * U_j(x_\alpha) = 0`. -/
theorem isRoot_aAlphaTreeRecPoly_iff {α : ℝ} (hα : α ≠ 1) {k : ℕ} (hk : 2 ≤ k)
    (j : ℕ) (lam : ℝ) :
    let β := 1 - α
    let sα := β * Real.sqrt ((k : ℝ) - 1)
    let xα := (lam - α * (k : ℝ)) / (2 * sα)
    let δα := α * Real.sqrt ((k : ℝ) - 1) / β
    (aAlphaTreeRecPoly α k j).IsRoot lam ↔
      (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval xα +
        δα * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval xα = 0 := by
  intro β sα xα δα
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsα_ne : sα ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hα.symm) (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [Polynomial.IsRoot.def, eval_aAlphaTreeRecPoly_eq_chebyshevU hα hk j lam, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hsα_ne)]

end ChebyshevRootsProp

/-! ### Section 4: Dendrimer $L / L^+$ Spectrum and Multiplicities (`\label{cor:D-L+}`) -/

section DendrimerLapSpectrum

/-- Multiplicity of `lam` as a root of `((dendrimerTree n k).signlessLapMatrix ℝ).charpoly`
(`2 ≤ n`, `2 ≤ k`). -/
theorem rootMultiplicity_charpoly_signlessLapMatrix_dendrimerTree {n k : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    (((dendrimerTree n k).signlessLapMatrix ℝ).charpoly).rootMultiplicity lam =
      (lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)).rootMultiplicity lam +
        (k - 1) * (lapTreeRecPoly k (n - 1)).rootMultiplicity lam +
        ∑ j ∈ Finset.range (n - 1),
          (k * (k - 1) ^ (n - j - 2) * (k - 2)) * (lapTreeRecPoly k j).rootMultiplicity lam := by
  have hrec_ne : ∀ m, lapTreeRecPoly k m ≠ 0 := fun m ↦ by
    rw [lapTreeRecPoly_def]; exact treeRecPoly_ne_zero _ _ k m
  have hpow_ne := pow_ne_zero (k - 1) (hrec_ne (n - 1))
  have hprod_ne : ∏ j ∈ Finset.range (n - 1),
      lapTreeRecPoly k j ^ (k * (k - 1) ^ (n - j - 2) * (k - 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hrec_ne j)
  rw [charpoly_signlessLapMatrix_dendrimerTree hn hk,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (lapTreeRecPoly_sub_ne_zero k hn)
      hpow_ne) hprod_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (lapTreeRecPoly_sub_ne_zero k hn) hpow_ne),
    rootMultiplicity_pow (hrec_ne (n - 1)),
    rootMultiplicity_prod _ _ fun j _ ↦ pow_ne_zero _ (hrec_ne j)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ rootMultiplicity_pow (hrec_ne j) _ lam

/-- Multiplicity of `lam` as a root of `((dendrimerTree n k).lapMatrix ℝ).charpoly`
(`2 ≤ n`, `2 ≤ k`). -/
theorem rootMultiplicity_charpoly_lapMatrix_dendrimerTree {n k : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    (((dendrimerTree n k).lapMatrix ℝ).charpoly).rootMultiplicity lam =
      (lapTreeRecPoly k n - lapTreeRecPoly k (n - 2)).rootMultiplicity lam +
        (k - 1) * (lapTreeRecPoly k (n - 1)).rootMultiplicity lam +
        ∑ j ∈ Finset.range (n - 1),
          (k * (k - 1) ^ (n - j - 2) * (k - 2)) * (lapTreeRecPoly k j).rootMultiplicity lam := by
  rw [charpoly_lapMatrix_dendrimerTree_eq_signlessLapMatrix hn hk]
  exact rootMultiplicity_charpoly_signlessLapMatrix_dendrimerTree hn hk lam

/-- Eigenvalue characterization of `(dendrimerTree n k).signlessLapMatrix ℝ` (`2 ≤ n`, `3 ≤ k`).
-/
theorem isRoot_charpoly_signlessLapMatrix_dendrimerTree_iff {n k : ℕ}
    (hn : 2 ≤ n) (hk : 3 ≤ k) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let xL := (lam - (k : ℝ)) / (2 * s)
    (((dendrimerTree n k).signlessLapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL =
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL ∨
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL +
          s * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL = 0 ∨
        ∃ j < n - 1,
          (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval xL +
            s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval xL = 0 := by
  intro s xL
  have hk2 : 2 ≤ k := by omega
  have h1 : k - 1 ≠ 0 := by omega
  have hexp_ne : ∀ j, k * (k - 1) ^ (n - j - 2) * (k - 2) ≠ 0 := fun j ↦
    mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ h1)) (by omega)
  rw [charpoly_signlessLapMatrix_dendrimerTree hn hk2, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
  simp only [mul_eq_zero, pow_eq_zero_iff h1, Finset.prod_eq_zero_iff, Finset.mem_range,
    Polynomial.eval_pow]
  have hsub := isRoot_lapTreeRecPoly_sub_iff hn hk2 lam
  have hpred := isRoot_lapTreeRecPoly_iff hk2 (n - 1) lam
  dsimp only [Polynomial.IsRoot] at hsub hpred
  rw [show ((n - 1 : ℕ) + 1 : ℤ) = (n : ℤ) by omega,
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hpred
  rw [hsub, hpred]
  refine ⟨?_, ?_⟩
  · rintro (((h0 | hU) | hp) | ⟨j, hj, hpow⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hU)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr
        ⟨j, hj, (isRoot_lapTreeRecPoly_iff hk2 j lam).mp ((pow_eq_zero_iff (hexp_ne j)).mp hpow)⟩))
  · rintro (h0 | hU | hp | ⟨j, hj, hj_eq⟩)
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr hU))
    · exact Or.inl (Or.inr hp)
    · exact Or.inr ⟨j, hj, by rw [(isRoot_lapTreeRecPoly_iff hk2 j lam).mpr hj_eq,
        zero_pow (hexp_ne j)]⟩

/-- Eigenvalue characterization of `(dendrimerTree n 2).signlessLapMatrix ℝ` (`2 ≤ n`). -/
theorem isRoot_charpoly_signlessLapMatrix_dendrimerTree_two_iff {n : ℕ}
    (hn : 2 ≤ n) (lam : ℝ) :
    let xL := (lam - 2) / 2
    (((dendrimerTree n 2).signlessLapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL =
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL ∨
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL +
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL = 0 := by
  intro xL
  rw [charpoly_signlessLapMatrix_dendrimerTree hn (le_refl 2), Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_mul, show (2 - 1 : ℕ) = 1 by decide, pow_one]
  simp only [Nat.sub_self, mul_zero, pow_zero, Finset.prod_const_one, Polynomial.eval_one,
    mul_one, mul_eq_zero]
  have hs : Real.sqrt ((2 : ℕ) - 1 : ℝ) = 1 := by norm_num
  have hsub := isRoot_lapTreeRecPoly_sub_iff hn (le_refl 2) (k := 2) lam
  have hpred := isRoot_lapTreeRecPoly_iff (le_refl 2) (k := 2) (n - 1) lam
  dsimp only [Polynomial.IsRoot] at hsub hpred
  rw [hs, Nat.cast_ofNat, mul_one, one_mul] at hsub hpred
  rw [show ((n - 1 : ℕ) + 1 : ℤ) = (n : ℤ) by omega,
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hpred
  rw [hsub, hpred, or_assoc]

/-- Eigenvalue characterization of `(dendrimerTree n k).lapMatrix ℝ` (`2 ≤ n`, `3 ≤ k`). -/
theorem isRoot_charpoly_lapMatrix_dendrimerTree_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let xL := (lam - (k : ℝ)) / (2 * s)
    (((dendrimerTree n k).lapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL =
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL ∨
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL +
          s * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL = 0 ∨
        ∃ j < n - 1,
          (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval xL +
            s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval xL = 0 := by
  rw [charpoly_lapMatrix_dendrimerTree_eq_signlessLapMatrix hn (by omega)]
  exact isRoot_charpoly_signlessLapMatrix_dendrimerTree_iff hn hk lam

/-- Eigenvalue characterization of `(dendrimerTree n 2).lapMatrix ℝ` (`2 ≤ n`). -/
theorem isRoot_charpoly_lapMatrix_dendrimerTree_two_iff {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    let xL := (lam - 2) / 2
    (((dendrimerTree n 2).lapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL =
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL ∨
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL +
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval xL = 0 := by
  rw [charpoly_lapMatrix_dendrimerTree_eq_signlessLapMatrix hn (le_refl 2)]
  exact isRoot_charpoly_signlessLapMatrix_dendrimerTree_two_iff hn lam

end DendrimerLapSpectrum

/-! ### Section 4: Bethe $L / L^+$ End Factor, Simplicity, and Spectrum (`\label{cor:B-L+}`) -/

section BetheLapSpectrum

/-- The Bethe-tree $L / L^+$ end factor
`H_{B,L} = (X - C (k - 1)) * P_{L,n-1} - C (k - 1) * P_{L,n-2}`. -/
noncomputable def betheLapEndFactor (k n : ℕ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * lapTreeRecPoly k (n - 1) -
    Polynomial.C ((k : ℝ) - 1) * lapTreeRecPoly k (n - 2)

theorem betheLapEndFactor_def (k n : ℕ) :
    betheLapEndFactor k n =
      (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * lapTreeRecPoly k (n - 1) -
        Polynomial.C ((k : ℝ) - 1) * lapTreeRecPoly k (n - 2) := rfl

/-- Nonvanishing of `betheLapEndFactor k n` for `2 ≤ n`. -/
theorem betheLapEndFactor_ne_zero {n k : ℕ} (hn : 2 ≤ n) : betheLapEndFactor k n ≠ 0 := by
  rw [betheLapEndFactor_def, lapTreeRecPoly_def, lapTreeRecPoly_def]
  have hm1 := Polynomial.monic_X_sub_C ((k : ℝ) - 1)
  have hm2 := monic_treeRecPoly (fun _ _ ↦ 1) id k (n - 1)
  have hdeg1 : ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
      treeRecPoly (fun _ _ ↦ 1) id k (n - 1)).natDegree = n + 1 := by
    rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C, natDegree_treeRecPoly]; omega
  have hnd : (Polynomial.C ((k : ℝ) - 1) *
      treeRecPoly (fun _ _ ↦ 1) id k (n - 2)).natDegree < n + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_mul_le
      (by rw [Polynomial.natDegree_C, zero_add, natDegree_treeRecPoly]; omega)
  exact ((hm1.mul hm2).sub_of_left (by
    rw [Polynomial.degree_eq_natDegree (hm1.mul hm2).ne_zero, hdeg1]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hnd))).ne_zero

private lemma betheLapEndFactor_eq_chebyshevU {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let lin := (Polynomial.X - Polynomial.C (k : ℝ)) * Polynomial.C (1 / (2 * s))
    betheLapEndFactor k n =
      Polynomial.C (s ^ n) * (Polynomial.X * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) := by
  intro s lin
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs_sq : s ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hsum : betheLapEndFactor k n = lapTreeRecPoly k n + lapTreeRecPoly k (n - 1) := by
    have hrec : lapTreeRecPoly k n = (Polynomial.X - Polynomial.C (k : ℝ)) *
        lapTreeRecPoly k (n - 1) - Polynomial.C ((k : ℝ) - 1) * lapTreeRecPoly k (n - 2) := by
      rw [lapTreeRecPoly_def, lapTreeRecPoly_def, lapTreeRecPoly_def]
      conv_lhs => rw [show n = (n - 2) + 2 by omega]
      rw [treeRecPoly_add_two, show n - 2 + 1 = n - 1 by omega]
      simp only [id_eq, one_pow, one_mul]
    rw [betheLapEndFactor_def, hrec, show Polynomial.X - Polynomial.C ((k : ℝ) - 1) =
      (Polynomial.X - Polynomial.C (k : ℝ)) + 1 by rw [Polynomial.C_sub, Polynomial.C_1]; ring]
    ring
  have hkey : Polynomial.C s * ((2 : ℝ[X]) * lin) = Polynomial.X - Polynomial.C (k : ℝ) := by
    dsimp only [lin]
    rw [show (2 : ℝ[X]) = Polynomial.C 2 by rw [Polynomial.C_ofNat],
      ← mul_assoc (Polynomial.C s), ← Polynomial.C_mul, mul_comm (Polynomial.C (s * 2)),
      mul_assoc, ← Polynomial.C_mul, show 1 / (2 * s) * (s * 2) = 1 by field_simp [hs_ne],
      map_one, mul_one]
  have hUsum : (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).comp lin +
      (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).comp lin =
        2 * lin * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin := by
    have h := congrArg (fun P : ℝ[X] ↦ P.comp lin) (Polynomial.Chebyshev.U_add_one ℝ (n : ℤ))
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
      Polynomial.X_comp] at h
    rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, h]; ring
  have hcs2 : Polynomial.C s * Polynomial.C s + 1 = Polynomial.C (k : ℝ) := by
    rw [← Polynomial.C_mul, ← sq, hs_sq, ← Polynomial.C_1, ← Polynomial.C_add, sub_add_cancel]
  rw [hsum, lapTreeRecPoly_eq_chebyshevU hk n, lapTreeRecPoly_eq_chebyshevU hk (n - 1)]
  change Polynomial.C (s ^ (n + 1)) *
      ((Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).comp lin +
        Polynomial.C s * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) +
    Polynomial.C (s ^ ((n - 1) + 1)) *
      ((Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) + 1 : ℤ)).comp lin +
        Polynomial.C s * (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).comp lin) = _
  rw [pow_succ, Polynomial.C_mul, show ((n - 1 : ℕ) + 1 : ℤ) = (n : ℤ) by omega,
    show (n - 1 : ℕ) + 1 = n by omega]
  calc
    _ = Polynomial.C (s ^ n) * (Polynomial.C s * ((Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).comp lin +
          (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).comp lin) +
        (Polynomial.C s * Polynomial.C s + 1) * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) := by
          ring
    _ = Polynomial.C (s ^ n) * ((Polynomial.C s * (2 * lin) + Polynomial.C (k : ℝ)) *
          (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) := by rw [hUsum, hcs2]; ring
    _ = Polynomial.C (s ^ n) * (Polynomial.X * (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp lin) := by
          rw [hkey, sub_add_cancel]

/-- Pointwise Chebyshev-II identity for `betheLapEndFactor k n` (`2 ≤ n`, `2 ≤ k`). -/
theorem eval_betheLapEndFactor {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let xL := (lam - (k : ℝ)) / (2 * s)
    (betheLapEndFactor k n).eval lam =
      ((k : ℝ) - 1) ^ ((n : ℝ) / 2) * lam * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval xL := by
  intro s xL
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nn : 0 ≤ (k : ℝ) - 1 := by linarith
  have hpoly := congrArg (Polynomial.eval lam) (betheLapEndFactor_eq_chebyshevU hn hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_sub] at hpoly
  have hpow : s ^ n = ((k : ℝ) - 1) ^ ((n : ℝ) / 2) := by
    dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) n,
      ← Real.rpow_mul hr_nn]; congr 1; ring
  rw [hpoly, hpow, (div_eq_mul_one_div (lam - (k : ℝ)) (2 * s)).symm, mul_assoc]

/-- Exact root characterization of `betheLapEndFactor k n` (`2 ≤ n`, `2 ≤ k`): its roots are `0`
and `k + 2 * √(k - 1) * cos ((ℓ + 1) * π / (n + 1))` for `ℓ : Fin n`. -/
theorem isRoot_betheLapEndFactor_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    (betheLapEndFactor k n).IsRoot lam ↔
      lam = 0 ∨
        ∃ ℓ : Fin n,
          lam = (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
            Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < (k : ℝ) - 1 := by linarith
  have hs_ne : Real.sqrt ((k : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  rw [Polynomial.IsRoot.def, eval_betheLapEndFactor hn hk lam, mul_assoc, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hr_pos _).ne', mul_eq_zero, eval_U_eq_zero_iff_cos n]
  refine or_congr Iff.rfl (exists_congr fun ℓ ↦ ?_)
  exact ⟨fun h ↦ by field_simp [hs_ne] at h; linarith, fun h ↦ by subst h; field_simp [hs_ne]; ring⟩

/-- Every cosine root `k + 2 * √(k - 1) * cos ((ℓ + 1) * π / (n + 1))` (`ℓ : Fin n`, `2 ≤ k`)
is strictly positive, hence distinct from `0`. -/
theorem betheLapEndFactor_cos_root_pos {n k : ℕ} (hk : 2 ≤ k) (ℓ : Fin n) :
    0 < (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
      Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < (k : ℝ) - 1 := by linarith
  let s := Real.sqrt ((k : ℝ) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hℓ_lt : (ℓ.1 : ℝ) + 1 < (n : ℝ) + 1 := by
    have : (ℓ.1 : ℝ) < (n : ℝ) := by exact_mod_cast ℓ.2
    linarith
  have hθ_lt_pi : ((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right hℓ_lt Real.pi_pos]
  have hcos_gt : -1 < Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl hθ_lt_pi
  have hk_ge : 2 * s ≤ (k : ℝ) := by
    have : (k : ℝ) - 2 * s = (s - 1) ^ 2 := by linear_combination -(Real.sq_sqrt hr_pos.le)
    linarith [sq_nonneg (s - 1)]
  nlinarith

private lemma rootMultiplicity_betheLapEndFactor_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    (betheLapEndFactor k n).rootMultiplicity lam =
      (if lam = 0 then 1 else 0) +
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).rootMultiplicity ((lam - (k : ℝ)) / (2 * s)) := by
  intro s
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hlin : (Polynomial.X - Polynomial.C (k : ℝ)) * Polynomial.C (1 / (2 * s)) =
      Polynomial.C (1 / (2 * s)) * Polynomial.X + Polynomial.C (-(k : ℝ) / (2 * s)) := by
    rw [sub_mul, mul_comm Polynomial.X, ← Polynomial.C_mul, sub_eq_add_neg, ← Polynomial.C_neg]
    congr 2; ring
  have hpoly := betheLapEndFactor_eq_chebyshevU hn hk
  dsimp only at hpoly
  have hcomp_ne : (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp
      (Polynomial.C (1 / (2 * s)) * Polynomial.X + Polynomial.C (-(k : ℝ) / (2 * s))) ≠ 0 := by
    intro hz; refine absurd ?_ (betheLapEndFactor_ne_zero (k := k) hn)
    rw [hpoly, hlin, hz, mul_zero, mul_zero]
  rw [hpoly, hlin, Polynomial.rootMultiplicity_C_mul (pow_ne_zero n hs_pos.ne'),
    Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hcomp_ne),
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ lam
      (isUnit_iff_ne_zero.mpr (by positivity))]
  have hX : (Polynomial.X : ℝ[X]).rootMultiplicity lam = if lam = 0 then 1 else 0 := by
    simpa [Polynomial.C_0, sub_zero] using
      Polynomial.rootMultiplicity_X_sub_C (x := lam) (y := (0 : ℝ))
  rw [hX, show 1 / (2 * s) * lam + -(k : ℝ) / (2 * s) = (lam - (k : ℝ)) / (2 * s) by ring]

/-- Zero is a simple root of `betheLapEndFactor k n` for `2 ≤ n` and `2 ≤ k`. -/
theorem rootMultiplicity_betheLapEndFactor_zero {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (betheLapEndFactor k n).rootMultiplicity 0 = 1 := by
  rw [rootMultiplicity_betheLapEndFactor_eq hn hk 0]
  simp only [↓reduceIte, zero_sub]
  have hnot : ¬ (Polynomial.Chebyshev.U ℝ (n : ℤ)).IsRoot
      (-(k : ℝ) / (2 * Real.sqrt ((k : ℝ) - 1))) := fun hroot ↦ by
    obtain ⟨ℓ, hcos⟩ := (eval_U_eq_zero_iff_cos n _).mp hroot.eq_zero
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hs_pos : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hzero : (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
        Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) = 0 := by
      rw [← hcos]; field_simp [hs_pos.ne']; ring
    linarith [betheLapEndFactor_cos_root_pos hk ℓ]
  rw [Polynomial.rootMultiplicity_eq_zero hnot, add_zero]

/-- Every cosine root `k + 2 * √(k - 1) * cos ((ℓ + 1) * π / (n + 1))` (`ℓ : Fin n`) is a
simple root of `betheLapEndFactor k n` for `2 ≤ n` and `2 ≤ k`. -/
theorem rootMultiplicity_betheLapEndFactor_cos {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (ℓ : Fin n) :
    (betheLapEndFactor k n).rootMultiplicity
      ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
        Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) = 1 := by
  let lam := (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
    Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have harg : (lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1)) =
      Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
    dsimp only [lam]; field_simp [hs_pos.ne']; ring
  change (betheLapEndFactor k n).rootMultiplicity lam = 1
  rw [rootMultiplicity_betheLapEndFactor_eq hn hk lam,
    ite_eq_right_iff.mpr fun h ↦ absurd h (betheLapEndFactor_cos_root_pos hk ℓ).ne',
    zero_add, harg, Polynomial.Chebyshev.rootMultiplicity_U_real ℓ.2]

/-- All `n + 1` real roots of `betheLapEndFactor k n` (`2 ≤ n`, `2 ≤ k`) are simple (`Nodup`). -/
theorem nodup_roots_betheLapEndFactor {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (betheLapEndFactor k n).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro lam; rw [Polynomial.count_roots]
  by_cases hroot : (betheLapEndFactor k n).IsRoot lam
  · rcases (isRoot_betheLapEndFactor_iff hn hk lam).mp hroot with rfl | ⟨ℓ, rfl⟩
    · rw [rootMultiplicity_betheLapEndFactor_zero hn hk]
    · rw [rootMultiplicity_betheLapEndFactor_cos hn hk ℓ]
  · rw [Polynomial.rootMultiplicity_eq_zero hroot]; exact Nat.zero_le 1

/-- Multiplicity of `lam` as a root of `((betheTree n k).signlessLapMatrix ℝ).charpoly`
(`2 ≤ n`, `2 ≤ k`). -/
theorem rootMultiplicity_charpoly_signlessLapMatrix_betheTree {n k : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    (((betheTree n k).signlessLapMatrix ℝ).charpoly).rootMultiplicity lam =
      (betheLapEndFactor k n).rootMultiplicity lam +
        ∑ j ∈ Finset.range n,
          ((k - 1) ^ (n - j - 1) * (k - 2)) * (lapTreeRecPoly k j).rootMultiplicity lam := by
  have hrec_ne : ∀ m, lapTreeRecPoly k m ≠ 0 := fun m ↦ by
    rw [lapTreeRecPoly_def]; exact treeRecPoly_ne_zero _ _ k m
  have hprod_ne : ∏ j ∈ Finset.range n,
      lapTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hrec_ne j)
  rw [charpoly_signlessLapMatrix_betheTree hn hk, ← betheLapEndFactor_def,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (betheLapEndFactor_ne_zero hn) hprod_ne),
    rootMultiplicity_prod _ _ fun j _ ↦ pow_ne_zero _ (hrec_ne j)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ rootMultiplicity_pow (hrec_ne j) _ lam

/-- Multiplicity of `lam` as a root of `((betheTree n k).lapMatrix ℝ).charpoly`
(`2 ≤ n`, `2 ≤ k`). -/
theorem rootMultiplicity_charpoly_lapMatrix_betheTree {n k : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    (((betheTree n k).lapMatrix ℝ).charpoly).rootMultiplicity lam =
      (betheLapEndFactor k n).rootMultiplicity lam +
        ∑ j ∈ Finset.range n,
          ((k - 1) ^ (n - j - 1) * (k - 2)) * (lapTreeRecPoly k j).rootMultiplicity lam := by
  rw [charpoly_lapMatrix_betheTree_eq_signlessLapMatrix hn hk]
  exact rootMultiplicity_charpoly_signlessLapMatrix_betheTree hn hk lam

/-- Eigenvalue characterization of `(betheTree n k).signlessLapMatrix ℝ` (`2 ≤ n`, `3 ≤ k`). -/
theorem isRoot_charpoly_signlessLapMatrix_betheTree_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (lam : ℝ) :
    (((betheTree n k).signlessLapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        (∃ ℓ : Fin n,
          lam = (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
            Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) ∨
        ∃ j < n,
          (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval
              ((lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1))) +
            Real.sqrt ((k : ℝ) - 1) *
              (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval
                ((lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1))) = 0 := by
  have hk2 : 2 ≤ k := by omega
  have hexp_ne : ∀ j, (k - 1) ^ (n - j - 1) * (k - 2) ≠ 0 := fun j ↦
    mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  rw [charpoly_signlessLapMatrix_betheTree hn hk2, ← betheLapEndFactor_def,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod]
  simp only [mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_range, Polynomial.eval_pow]
  have hend := isRoot_betheLapEndFactor_iff hn hk2 lam
  dsimp only [Polynomial.IsRoot] at hend
  rw [hend, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨j, hj, hpow⟩ ↦
    ⟨j, hj, (isRoot_lapTreeRecPoly_iff hk2 j lam).mp ((pow_eq_zero_iff (hexp_ne j)).mp hpow)⟩,
    fun ⟨j, hj, hj_eq⟩ ↦ ⟨j, hj, by
      rw [(isRoot_lapTreeRecPoly_iff hk2 j lam).mpr hj_eq, zero_pow (hexp_ne j)]⟩⟩)

/-- Eigenvalue characterization of `(betheTree n 2).signlessLapMatrix ℝ` (`2 ≤ n`). -/
theorem isRoot_charpoly_signlessLapMatrix_betheTree_two_iff {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    (((betheTree n 2).signlessLapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        ∃ ℓ : Fin n,
          lam = 2 + 2 * Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rw [charpoly_signlessLapMatrix_betheTree hn (le_refl 2), ← betheLapEndFactor_def]
  simp only [Nat.sub_self, mul_zero, pow_zero, Finset.prod_const_one, mul_one]
  have hs : Real.sqrt ((2 : ℕ) - 1 : ℝ) = 1 := by norm_num
  have h := isRoot_betheLapEndFactor_iff hn (le_refl 2) (k := 2) lam
  rw [hs, Nat.cast_ofNat, mul_one] at h; exact h

/-- Eigenvalue characterization of `(betheTree n k).lapMatrix ℝ` (`2 ≤ n`, `3 ≤ k`). -/
theorem isRoot_charpoly_lapMatrix_betheTree_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (lam : ℝ) :
    (((betheTree n k).lapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        (∃ ℓ : Fin n,
          lam = (k : ℝ) + 2 * Real.sqrt ((k : ℝ) - 1) *
            Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) ∨
        ∃ j < n,
          (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval
              ((lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1))) +
            Real.sqrt ((k : ℝ) - 1) *
              (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval
                ((lam - (k : ℝ)) / (2 * Real.sqrt ((k : ℝ) - 1))) = 0 := by
  rw [charpoly_lapMatrix_betheTree_eq_signlessLapMatrix hn (by omega)]
  exact isRoot_charpoly_signlessLapMatrix_betheTree_iff hn hk lam

/-- Eigenvalue characterization of `(betheTree n 2).lapMatrix ℝ` (`2 ≤ n`). -/
theorem isRoot_charpoly_lapMatrix_betheTree_two_iff {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    (((betheTree n 2).lapMatrix ℝ).charpoly).IsRoot lam ↔
      lam = 0 ∨
        ∃ ℓ : Fin n,
          lam = 2 + 2 * Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rw [charpoly_lapMatrix_betheTree_eq_signlessLapMatrix hn (le_refl 2)]
  exact isRoot_charpoly_signlessLapMatrix_betheTree_two_iff hn lam

end BetheLapSpectrum

/-! ### Section 6.1: Adjacency Matrix Chebyshev Reduction, Path Isomorphism, and Coincidence -/

section AdjacencyReduction

private lemma adjTreeRecPoly_eq_chebyshevU {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    adjTreeRecPoly k j =
      Polynomial.C (s ^ (j + 1)) *
        (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).comp
          (Polynomial.C (1 / (2 * s)) * Polynomial.X + Polynomial.C 0) := by
  intro s
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < adjWeight (k : ℝ) (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by
    rw [adjWeight_self, one_pow, one_mul]; linarith
  have h := treeRecPoly_eq_chebyshevU adjWeight 0 k j (by simp [adjWeight_def]) hr
  dsimp only at h
  have hs_eq : Real.sqrt (adjWeight (k : ℝ) (k : ℝ) ^ 2 * ((k : ℝ) - 1)) = s := by
    dsimp only [s]; rw [adjWeight_self, one_pow, one_mul]
  rw [adjTreeRecPoly_def, h, hs_eq]
  simp only [Pi.zero_apply, sub_zero, zero_div, Polynomial.C_0, zero_mul, add_zero, mul_comm]

/-- Chebyshev-II reduction for `adjTreeRecPoly k j` (`2 ≤ k`). -/
theorem eval_adjTreeRecPoly_eq_chebyshevU {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    (adjTreeRecPoly k j).eval lam =
      s ^ (j + 1) * (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval (lam / (2 * s)) := by
  intro s
  have h := congrArg (Polynomial.eval lam) (adjTreeRecPoly_eq_chebyshevU hk j)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, add_zero] at h
  rw [h, show 1 / (2 * s) * lam = lam / (2 * s) by ring]

/-- Exact cosine root characterization of `adjTreeRecPoly k j` (`2 ≤ k`). -/
theorem isRoot_adjTreeRecPoly_iff {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (lam : ℝ) :
    (adjTreeRecPoly k j).IsRoot lam ↔
      ∃ ℓ : Fin (j + 1),
        lam = 2 * Real.sqrt ((k : ℝ) - 1) *
          Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((j : ℝ) + 2)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_ne : Real.sqrt ((k : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [Polynomial.IsRoot.def, eval_adjTreeRecPoly_eq_chebyshevU hk j lam, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hs_ne), show (j + 1 : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
    eval_U_eq_zero_iff_cos (j + 1)]
  refine exists_congr fun ℓ ↦ ?_
  rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  exact ⟨fun h ↦ by field_simp [hs_ne] at h; linarith, fun h ↦ by subst h; field_simp [hs_ne]⟩

/-- Every cosine root `2 * √(k - 1) * cos ((ℓ + 1) * π / (j + 2))` (`ℓ : Fin (j + 1)`) is a
simple root of `adjTreeRecPoly k j` for `2 ≤ k`. -/
theorem rootMultiplicity_adjTreeRecPoly_cos {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (ℓ : Fin (j + 1)) :
    (adjTreeRecPoly k j).rootMultiplicity
      (2 * Real.sqrt ((k : ℝ) - 1) *
        Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((j : ℝ) + 2))) = 1 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let s := Real.sqrt ((k : ℝ) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let lam := 2 * s * Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((j : ℝ) + 2))
  have hpoly := adjTreeRecPoly_eq_chebyshevU hk j
  dsimp only at hpoly
  change (adjTreeRecPoly k j).rootMultiplicity lam = 1
  rw [hpoly, show (j + 1 : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
    Polynomial.rootMultiplicity_C_mul (pow_ne_zero _ hs_ne),
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ lam
      (isUnit_iff_ne_zero.mpr (by positivity))]
  have harg : 1 / (2 * s) * lam + 0 =
      Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / (((j + 1 : ℕ) : ℝ) + 1)) := by
    dsimp only [lam]
    have hdiv : 1 / (2 * s) * (2 * s * Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((j : ℝ) + 2))) + 0 =
        Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((j : ℝ) + 2)) := by field_simp [hs_ne]; ring
    rw [hdiv]; congr 2; push_cast; ring
  rw [harg]; exact Polynomial.Chebyshev.rootMultiplicity_U_real ℓ.2

/-- Chebyshev-II form of `adjTreeRecPoly k n - adjTreeRecPoly k (n - 2)` (`2 ≤ n`, `2 ≤ k`). -/
theorem eval_adjTreeRecPoly_sub_eq_chebyshevU {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    (adjTreeRecPoly k n - adjTreeRecPoly k (n - 2)).eval lam =
      s ^ (n - 1) *
        (((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (lam / (2 * s)) -
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (lam / (2 * s))) := by
  intro s
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow1 : s ^ (n + 1) = s ^ (n - 1) * ((k : ℝ) - 1) := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ (k : ℝ) - 1), ← pow_add,
      show (n - 1) + 2 = n + 1 by omega]
  rw [Polynomial.eval_sub, eval_adjTreeRecPoly_eq_chebyshevU hk n lam,
    eval_adjTreeRecPoly_eq_chebyshevU hk (n - 2) lam, hpow1, show n - 2 + 1 = n - 1 by omega,
    show ((n - 2 : ℕ) + 1 : ℤ) = (n : ℤ) - 1 by omega]
  ring

/-- Eigenvalue characterization of `(betheTree n k).adjMatrix ℝ` for `2 ≤ n` and `3 ≤ k`. -/
theorem isRoot_charpoly_adjMatrix_betheTree_iff_of_three_le {n k : ℕ}
    (hn : 2 ≤ n) (hk : 3 ≤ k) (lam : ℝ) :
    (((betheTree n k).adjMatrix ℝ).charpoly).IsRoot lam ↔
      ∃ (m : Fin (n + 1)) (ℓ : Fin (m.1 + 1)),
        lam = 2 * Real.sqrt ((k : ℝ) - 1) *
          Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((m.1 : ℝ) + 2)) := by
  have hk2 : 2 ≤ k := by omega
  have hexp_ne : ∀ j, (k - 1) ^ (n - j - 1) * (k - 2) ≠ 0 := fun j ↦
    mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  rw [charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_prod]
  simp only [mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_range, Polynomial.eval_pow]
  constructor
  · rintro (hn_root | ⟨j, hj, hpow⟩)
    · obtain ⟨ℓ, hℓ⟩ := (isRoot_adjTreeRecPoly_iff hk2 n lam).mp hn_root
      exact ⟨⟨n, Nat.lt_succ_self n⟩, ℓ, hℓ⟩
    · obtain ⟨ℓ, hℓ⟩ :=
        (isRoot_adjTreeRecPoly_iff hk2 j lam).mp ((pow_eq_zero_iff (hexp_ne j)).mp hpow)
      exact ⟨⟨j, Nat.lt_succ_of_lt hj⟩, ℓ, hℓ⟩
  · rintro ⟨m, ℓ, hlam⟩
    have hm_root := (isRoot_adjTreeRecPoly_iff hk2 m.1 lam).mpr ⟨ℓ, hlam⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp m.2) with hj | heq
    · exact Or.inr ⟨m.1, hj, by rw [hm_root, zero_pow (hexp_ne m.1)]⟩
    · exact Or.inl (heq ▸ hm_root)

/-- Every vertex of the binary-branching Bethe tree `betheTree n 2` is a `0`-list of length
equal to its depth. -/
theorem betheVertex_two_eq_replicate (n : ℕ) (v : BetheVertex n 2) :
    v.1 = List.replicate v.1.length 0 := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hlt := v.2 i hi; rw [betheBranching_def] at hlt
  have hval : v.1[i] = 0 := by split_ifs at hlt <;> omega
  simp [hval]

/-- Graph isomorphism `betheTree n 2 ≃g pathGraph (n + 1)` identifying each vertex of the
binary-branching Bethe tree `B_{n,2}` with its depth `Fin (n + 1)`. -/
def betheTreeTwoIsoPathGraph (n : ℕ) : betheTree n 2 ≃g pathGraph (n + 1) where
  toFun v := ⟨v.1.length, Nat.lt_succ_of_le (BetheVertex.length_le n 2 v)⟩
  invFun m := ⟨List.replicate m.1 0, fun i hi ↦ by
    rw [List.length_replicate] at hi; rw [List.getElem_replicate, betheBranching_def]
    split_ifs with h <;> omega⟩
  left_inv v := Subtype.ext (betheVertex_two_eq_replicate n v).symm
  right_inv m := Fin.ext (by simp)
  map_rel_iff' {u v} := by
    rw [pathGraph_adj, betheTree_def, sphericallySymmetricTree_adj]
    constructor
    · rintro (h | h)
      · change u.1.length + 1 = v.1.length at h
        have hlen := BetheVertex.length_le n 2 v
        have hk : 0 < betheBranching n 2 u.1.length := by
          rw [betheBranching_def]; simp [show u.1.length < n by omega]
        exact Or.inl ⟨0, hk, Subtype.ext (by
          rw [SphericallySymmetricVertex.snoc_val, betheVertex_two_eq_replicate n v,
            betheVertex_two_eq_replicate n u, ← h, List.replicate_succ'])⟩
      · change v.1.length + 1 = u.1.length at h
        have hlen := BetheVertex.length_le n 2 u
        have hk : 0 < betheBranching n 2 v.1.length := by
          rw [betheBranching_def]; simp [show v.1.length < n by omega]
        exact Or.inr ⟨0, hk, Subtype.ext (by
          rw [SphericallySymmetricVertex.snoc_val, betheVertex_two_eq_replicate n u,
            betheVertex_two_eq_replicate n v, ← h, List.replicate_succ'])⟩
    · rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp

@[simp]
theorem betheTreeTwoIsoPathGraph_apply (n : ℕ) (v : BetheVertex n 2) :
    (betheTreeTwoIsoPathGraph n v).1 = v.1.length := rfl

@[simp]
theorem betheTreeTwoIsoPathGraph_symm_apply (n : ℕ) (m : Fin (n + 1)) :
    ((betheTreeTwoIsoPathGraph n).symm m).1 = List.replicate m.1 0 := rfl

/-- Eigenvalue characterization of `(betheTree n 2).adjMatrix ℝ` (`2 ≤ n`). -/
theorem isRoot_charpoly_adjMatrix_betheTree_two_iff {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    (((betheTree n 2).adjMatrix ℝ).charpoly).IsRoot lam ↔
      ∃ ℓ : Fin (n + 1),
        lam = 2 * Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 2)) := by
  rw [charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn (le_refl 2)]
  simp only [Nat.sub_self, mul_zero, pow_zero, Finset.prod_const_one, mul_one]
  have hs : Real.sqrt ((2 : ℕ) - 1 : ℝ) = 1 := by norm_num
  have h := isRoot_adjTreeRecPoly_iff (le_refl 2) (k := 2) n lam
  rw [hs, mul_one] at h; exact h

/-- Eigenvalue characterization of `(pathGraph (n + 1)).adjMatrix ℝ` (`2 ≤ n`). -/
theorem isRoot_charpoly_adjMatrix_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    (((pathGraph (n + 1)).adjMatrix ℝ).charpoly).IsRoot lam ↔
      ∃ ℓ : Fin (n + 1),
        lam = 2 * Real.cos (((ℓ.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 2)) := by
  have hchar : ((pathGraph (n + 1)).adjMatrix ℝ).charpoly =
      ((betheTree n 2).adjMatrix ℝ).charpoly := by
    rw [← weightedAdjDegMatrix_adjMatrix, ← weightedAdjDegMatrix_adjMatrix]
    exact (Iso.charpoly_weightedAdjDegMatrix_eq (betheTreeTwoIsoPathGraph n) adjWeight 0).symm
  rw [hchar]; exact isRoot_charpoly_adjMatrix_betheTree_two_iff hn lam

/-- Zero is a root of `adjTreeRecPoly k (2 * m)` for every `k, m : ℕ`. -/
theorem isRoot_adjTreeRecPoly_zero_even (k m : ℕ) : (adjTreeRecPoly k (2 * m)).IsRoot 0 := by
  rw [Polynomial.IsRoot.def, adjTreeRecPoly_def]
  induction m with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) = (2 * m) + 2 by omega, eval_treeRecPoly_add_two, ih]; simp

/-- Eigenvalue coincidence witness at `0`: in `betheTree n k` (`2 ≤ n`, `3 ≤ k`), both
`adjTreeRecPoly k 0` and `adjTreeRecPoly k 2` vanish at `0`, so `0` has multiplicity strictly
greater than `1` in `((betheTree n k).adjMatrix ℝ).charpoly`. -/
theorem one_lt_rootMultiplicity_zero_charpoly_adjMatrix_betheTree {n k : ℕ}
    (hn : 2 ≤ n) (hk : 3 ≤ k) :
    1 < (((betheTree n k).adjMatrix ℝ).charpoly).rootMultiplicity 0 := by
  have hk2 : 2 ≤ k := by omega
  have hrec_ne : ∀ m, adjTreeRecPoly k m ≠ 0 := fun m ↦ by
    rw [adjTreeRecPoly_def]; exact treeRecPoly_ne_zero _ _ k m
  have hprod_ne : ∏ j ∈ Finset.range n,
      adjTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hrec_ne j)
  have hmult : (((betheTree n k).adjMatrix ℝ).charpoly).rootMultiplicity 0 =
      (adjTreeRecPoly k n).rootMultiplicity 0 +
        ∑ j ∈ Finset.range n,
          ((k - 1) ^ (n - j - 1) * (k - 2)) * (adjTreeRecPoly k j).rootMultiplicity 0 := by
    rw [charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hrec_ne n) hprod_ne),
      rootMultiplicity_prod _ _ fun j _ ↦ pow_ne_zero _ (hrec_ne j)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ rootMultiplicity_pow (hrec_ne j) _ 0
  have h0_pos : 1 ≤ (adjTreeRecPoly k 0).rootMultiplicity 0 :=
    (Polynomial.rootMultiplicity_pos (hrec_ne 0)).mpr (isRoot_adjTreeRecPoly_zero_even k 0)
  have hle := Finset.single_le_sum
    (f := fun j ↦ (k - 1) ^ (n - j - 1) * (k - 2) * (adjTreeRecPoly k j).rootMultiplicity 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < n))
  have h0 : (k - 1) ^ (n - 1) * (k - 2) ≤
      (k - 1) ^ (n - 0 - 1) * (k - 2) * (adjTreeRecPoly k 0).rootMultiplicity 0 := by
    simpa using Nat.le_mul_of_pos_right ((k - 1) ^ (n - 1) * (k - 2)) h0_pos
  have hp1 : 2 ≤ (k - 1) ^ (n - 1) :=
    calc 2 ≤ k - 1 := by omega
      _ = (k - 1) ^ 1 := (pow_one _).symm
      _ ≤ (k - 1) ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcoeff_ge : 2 ≤ (k - 1) ^ (n - 1) * (k - 2) := by nlinarith [show 1 ≤ k - 2 by omega]
  rw [hmult]; omega

end AdjacencyReduction

/-! ### Section 6.2 & Remark `\label{rmk:few-eigen}`: General `c = d` Reduction and ABC `k = 2` -/

section GeneralReduction

/-- General Chebyshev-II reduction for `treeRecPoly f g k j` when `2 ≤ k`, `f 1 k ^ 2 = f k k ^ 2`,
and `f k k ≠ 0`. -/
theorem eval_treeRecPoly_eq_chebyshevU_of_sq_eq (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) {k : ℕ}
    (hk : 2 ≤ k) (hf : f 1 k ^ 2 = f k k ^ 2) (hfk : f k k ≠ 0) (j : ℕ) (lam : ℝ) :
    let r := f k k ^ 2 * ((k : ℝ) - 1)
    let s := Real.sqrt r
    let x := (lam - g k) / (2 * s)
    let δ := (g k - g 1) / s
    (treeRecPoly f g k j).eval lam = s ^ (j + 1) *
      ((Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval x +
        δ * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x) := by
  intro r s x δ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < r := mul_pos (sq_pos_of_ne_zero hfk) (by linarith)
  have hpoly := congrArg (Polynomial.eval lam) (treeRecPoly_eq_chebyshevU f g k j hf hr)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X] at hpoly
  dsimp only [r, s, x, δ] at hpoly ⊢
  rwa [(div_eq_mul_one_div (lam - g k) (2 * s)).symm] at hpoly

/-- General Chebyshev-II boundary root equivalence for `treeRecPoly f g k j` when `2 ≤ k`,
`f 1 k ^ 2 = f k k ^ 2`, and `f k k ≠ 0`. -/
theorem isRoot_treeRecPoly_iff_chebyshevU_of_sq_eq (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) {k : ℕ}
    (hk : 2 ≤ k) (hf : f 1 k ^ 2 = f k k ^ 2) (hfk : f k k ≠ 0) (j : ℕ) (lam : ℝ) :
    let r := f k k ^ 2 * ((k : ℝ) - 1)
    let s := Real.sqrt r
    let x := (lam - g k) / (2 * s)
    let δ := (g k - g 1) / s
    (treeRecPoly f g k j).IsRoot lam ↔
      (Polynomial.Chebyshev.U ℝ (j + 1 : ℤ)).eval x +
        δ * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x = 0 := by
  intro r s x δ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero hfk) (by linarith))).ne'
  rw [Polynomial.IsRoot.def, eval_treeRecPoly_eq_chebyshevU_of_sq_eq f g hk hf hfk j lam,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hs_ne)]

private lemma abcWeight_one_sq_sub_self_sq {k : ℕ} (hk : 2 ≤ k) :
    abcWeight 1 (k : ℝ) ^ 2 - abcWeight (k : ℝ) (k : ℝ) ^ 2 =
      ((k : ℝ) - 1) * ((k : ℝ) - 2) / (k : ℝ) ^ 2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  rw [abcWeight_one_sq (by omega), abcWeight_self_sq (by omega)]; field_simp [hk_ne]

/-- For `2 ≤ k`, `abcWeight 1 k ^ 2 = abcWeight k k ^ 2` iff `k = 2`. -/
theorem abcWeight_sq_eq_iff_two {k : ℕ} (hk : 2 ≤ k) :
    abcWeight 1 (k : ℝ) ^ 2 = abcWeight (k : ℝ) (k : ℝ) ^ 2 ↔ k = 2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  rw [← sub_eq_zero, abcWeight_one_sq_sub_self_sq hk, div_eq_zero_iff, mul_eq_zero]
  simp only [h1, false_or, hk2_ne, or_false, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- At `k = 2`, both ABC squared edge weights equal `1 / 2`. -/
theorem abcWeight_two_sq :
    abcWeight 1 2 ^ 2 = 1 / 2 ∧ abcWeight 2 2 ^ 2 = 1 / 2 := by
  constructor
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, abcWeight_one_sq (by omega)]; norm_num
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, abcWeight_self_sq (by omega)]; norm_num

/-- For `3 ≤ k`, `abcWeight k k ^ 2 < abcWeight 1 k ^ 2`, so the `c = d` reduction fails. -/
theorem abcWeight_self_sq_lt_one_sq_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    abcWeight (k : ℝ) (k : ℝ) ^ 2 < abcWeight 1 (k : ℝ) ^ 2 := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - 1 := by linarith
  have h2 : 0 < (k : ℝ) - 2 := by linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hpos : 0 < ((k : ℝ) - 1) * ((k : ℝ) - 2) / (k : ℝ) ^ 2 := by positivity
  rw [← abcWeight_one_sq_sub_self_sq (by omega)] at hpos; linarith

/-- In the nondegenerate cosine regime `x = cos θ` (`0 < θ < π`) with `f 1 k ^ 2 = f k k ^ 2`
and `f k k ≠ 0`, two factors `treeRecPoly f g k j₁` and `treeRecPoly f g k j₂` share a root at
`lam = g k + 2 * s * cos θ` iff their trigonometric boundary equations share `θ`. -/
theorem common_isRoot_treeRecPoly_cos_iff (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) {k : ℕ}
    (hk : 2 ≤ k) (hf : f 1 k ^ 2 = f k k ^ 2) (hfk : f k k ≠ 0) {θ : ℝ}
    (h0 : 0 < θ) (hpi : θ < Real.pi) (j₁ j₂ : ℕ) :
    let s := Real.sqrt (f k k ^ 2 * ((k : ℝ) - 1))
    let δ := (g k - g 1) / s
    let lam := g k + 2 * s * Real.cos θ
    ((treeRecPoly f g k j₁).IsRoot lam ∧ (treeRecPoly f g k j₂).IsRoot lam) ↔
      (Real.sin (((j₁ : ℝ) + 2) * θ) + δ * Real.sin (((j₁ : ℝ) + 1) * θ) = 0 ∧
        Real.sin (((j₂ : ℝ) + 2) * θ) + δ * Real.sin (((j₂ : ℝ) + 1) * θ) = 0) := by
  intro s δ lam
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero hfk) (by linarith))
  have hx : (lam - g k) / (2 * s) = Real.cos θ := by
    dsimp only [lam]; field_simp [hs_pos.ne']; ring
  have h1 := isRoot_treeRecPoly_iff_chebyshevU_of_sq_eq f g hk hf hfk j₁ lam
  have h2 := isRoot_treeRecPoly_iff_chebyshevU_of_sq_eq f g hk hf hfk j₂ lam
  dsimp only at h1 h2
  rw [h1, h2, hx, chebyshevU_boundary_cos_eq_zero_iff h0 hpi j₁,
    chebyshevU_boundary_cos_eq_zero_iff h0 hpi j₂]

/-- For the adjacency matrix (`2 ≤ k`), two factors `adjTreeRecPoly k j₁` and `adjTreeRecPoly k j₂`
share a root `lam` iff `U_{j₁+1}` and `U_{j₂+1}` share the root `lam / (2 * √(k - 1))`. -/
theorem common_isRoot_adjTreeRecPoly_iff {k : ℕ} (hk : 2 ≤ k) (j₁ j₂ : ℕ) (lam : ℝ) :
    ((adjTreeRecPoly k j₁).IsRoot lam ∧ (adjTreeRecPoly k j₂).IsRoot lam) ↔
      ((Polynomial.Chebyshev.U ℝ (j₁ + 1 : ℤ)).IsRoot (lam / (2 * Real.sqrt ((k : ℝ) - 1))) ∧
        (Polynomial.Chebyshev.U ℝ (j₂ + 1 : ℤ)).IsRoot (lam / (2 * Real.sqrt ((k : ℝ) - 1)))) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_ne : Real.sqrt ((k : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [Polynomial.IsRoot.def, eval_adjTreeRecPoly_eq_chebyshevU hk, mul_eq_zero,
    pow_ne_zero _ hs_ne, false_or]

end GeneralReduction

end SimpleGraph

end Papers.arxiv_2610_10107
