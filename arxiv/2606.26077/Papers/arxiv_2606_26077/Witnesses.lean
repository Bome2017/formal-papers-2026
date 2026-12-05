module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien
   Nguyen, Bicheng Ying, Shiqian Ma, "Toward a Systematic Understanding and Interactive Search
   of Lyapunov-Style Proofs in Optimization", arXiv:2606.26077,
   https://arxiv.org/abs/2606.26077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26077.BregmanComposite
public import Papers.arxiv_2606_26077.NewProximalMonotone
public import Papers.arxiv_2606_26077.ProximalMonotone
public import Papers.arxiv_2606_26077.SmoothConvexAndMinimax
public import Papers.arxiv_2606_26077.Theory
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Intended-Domain Witnesses and Source Discrepancies Proofs

Non-degenerate intended-domain inhabitation witnesses under standard Lean axioms across the main
results of `arXiv:2606.26077` (`Theory`, `ProximalMonotone`, `NewProximalMonotone`,
`SmoothConvexAndMinimax`, `BregmanComposite`), together with compiling counterexamples and sharp
repairs for two compiled-TeX discrepancies:

1. **Theory & Figure 1 (`figures/lyapunov_conversion_workflow.tex:96`)**: Jointly inhabits
   `IsAdmissibleLyapunov` and `proposition_linearAlgebraOfLyapunov` on the concrete `N = 3`
   APPM/OHM PEP matrix tower, disproves the Figure 1 Step 3 membership `x_{k+1} ∈ R(V_k)` at
   `k = 1`, and proves the sharp range-basis repair `{g_{k+1}, y₀ - x_{k+1}}` matching
   `sections/3_theory.tex:158`.
2. **Proposition 4 proof display (`sections/4_existing_lyapunov_analyses.tex:320`)**: Disproves
   the displayed `γ^{-2N}` simplification of `V_{N-1}` on the genuine OC-Halpern trajectory of
   `A(x) = (1 / 2) x` at `μ = 1 / 2`, `N = 3`, `y₀ = 1` (where `V₂ = 0` while the displayed
   formula evaluates to `7 / 576`), and proves the repaired `γ^{-N}` expansion for all `μ > 0`.
3. **Proximal monotone & contractive fixed-point witnesses**: Non-symmetric 2D operator
   `A_μ(u₀, u₁) = (μ u₀ - u₁, μ u₁ + u₀)` and rotations on `EuclideanSpace ℝ (Fin 2)` jointly
   instantiating `ohm_rate`, `dualOhm_rate`, `ocHalpern_rate`, `ppm_rate`, `dualOcHalpern_rate`,
   `ohmFixedPoint_rate`, `dualOhmFixedPoint_rate`, `ocHalpernFixedPoint_rate`, and
   `dualOcHalpernFixedPoint_rate`.
4. **Smooth convex & minimax witnesses**: Anisotropic 2D quadratic `f(z) = z₀² / 2 + z₁² / 4` on
   `EuclideanSpace ℝ (Fin 2)` instantiating `ogm2_convergence`, `ogm1_convergence`,
   `ogmG_convergence`, `ogmGOrig_convergence`, and `gd_convergence`; bilinear saddle
   `ϕ(u, v) = u v` on `WithLp 2 (ℝ × ℝ)` instantiating `feg_convergence`,
   `dualFeg_convergence`, `feg_minimax_convergence`, and `dualFeg_minimax_convergence`.
5. **Bregman composite, BPPM tightness & Theory benchmarks**: 2D composite `BPGM` witness
   (`bpgm_nondegenerate_witness_dim2`), 2D `BPPM` tightness witness
   (`bppm_tightness_witness_dim2`), and scalar/matrix/saddle `Theory` benchmarks.

## Formalization Notes

See `README.md#formalization-notes` for details of the two source items formalized in
Sections 1 and 2 (`figures/lyapunov_conversion_workflow.tex:96` and
`sections/4_existing_lyapunov_analyses.tex:320`).
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace NNReal
open MonotoneOperator
open PaperLib PaperLib.Optimization.FirstOrder
open TauCeti (subdifferential)
open VariationalAnalysis (InGamma0 IsLegendre IsSupercoercive)

namespace Papers.arxiv_2606_26077

/-! ### Section 1: APPM/OHM `N = 3` Admissibility Witness & Figure 1 Erratum -/

section TheoryAndFigure1

/-- PEP residual basis vector `g_j` in `Fin 5 → ℝ` (`j = 1, 2, 3`, else `0`). -/
def appm3GVec (j : ℕ) : Fin 5 → ℝ :=
  if j = 1 then Pi.single 2 1 else if j = 2 then Pi.single 3 1 else
    if j = 3 then Pi.single 4 1 else 0

/-- PEP iterate vector `y_k` for APPM/OHM (`N = 3`) in `Fin 5 → ℝ`. -/
noncomputable def appm3YVec : ℕ → (Fin 5 → ℝ)
  | 0 => Pi.single 0 1
  | k + 1 =>
    let yk := appm3YVec k
    let Tyk := yk - (2 : ℝ) • appm3GVec (k + 1)
    (1 / ((k : ℝ) + 2)) • Pi.single 0 1 + (((k : ℝ) + 1) / ((k : ℝ) + 2)) • Tyk

/-- PEP proximal iterate vector `x_k` for APPM/OHM (`N = 3`) in `Fin 5 → ℝ`. -/
noncomputable def appm3XVec : ℕ → (Fin 5 → ℝ)
  | 0 => Pi.single 0 1
  | k + 1 => appm3YVec k - appm3GVec (k + 1)

/-- PEP partial-sum matrix `V_k` for APPM/OHM (`N = 3`) built with `lyapunovMat` and
`monotoneMat 0`. -/
noncomputable def appm3VMat (k : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  lyapunovMat (Finset.Icc 1 k) (∅ : Finset Unit)
    (fun j ↦ (2 * (j : ℝ) * ((j : ℝ) + 1)) / 9)
    (fun j ↦ monotoneMat 0 (appm3XVec j) (appm3XVec (j + 1)) (appm3GVec j) (appm3GVec (j + 1)))
    (fun _ ↦ 0) (fun _ ↦ 0)

/-- Local PEP candidate basis vectors `T` from Step 3 of `sections/3_theory.tex`. -/
noncomputable def appm3LocalT : Set (Fin 5 → ℝ) :=
  {Pi.single 0 1, Pi.single 1 1} ∪ Set.range appm3YVec ∪ Set.range appm3XVec ∪
    Set.range appm3GVec

private lemma appm3GVec_one : appm3GVec 1 = Pi.single 2 1 := rfl
private lemma appm3GVec_two : appm3GVec 2 = Pi.single 3 1 := rfl
private lemma appm3GVec_three : appm3GVec 3 = Pi.single 4 1 := rfl
private lemma appm3YVec_zero : appm3YVec 0 = Pi.single 0 1 := rfl
private lemma appm3YVec_one : appm3YVec 1 = Pi.single 0 1 - Pi.single 2 1 := by
  ext i
  rw [appm3YVec, appm3YVec_zero]
  simp only [Nat.cast_zero, zero_add, appm3GVec_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring
private lemma appm3YVec_two :
    appm3YVec 2 = Pi.single 0 1 - (2 / 3 : ℝ) • Pi.single 2 1 - (4 / 3 : ℝ) • Pi.single 3 1 := by
  ext i
  rw [appm3YVec, appm3YVec_one]
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl, appm3GVec_two, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num; ring
private lemma appm3XVec_one : appm3XVec 1 = Pi.single 0 1 - Pi.single 2 1 := rfl
private lemma appm3XVec_two : appm3XVec 2 = Pi.single 0 1 - Pi.single 2 1 - Pi.single 3 1 := by
  rw [appm3XVec, appm3YVec_one, appm3GVec_two]
private lemma appm3XVec_three :
    appm3XVec 3 = Pi.single 0 1 - (2 / 3 : ℝ) • Pi.single 2 1 - (4 / 3 : ℝ) • Pi.single 3 1 -
      Pi.single 4 1 := by
  rw [appm3XVec, appm3YVec_two, show (2 : ℕ) + 1 = 3 from rfl, appm3GVec_three]

private lemma monotoneMat_zero_apply {m : ℕ} (x₁ x₂ g₁ g₂ : Fin m → ℝ) (i j : Fin m) :
    monotoneMat 0 x₁ x₂ g₁ g₂ i j =
      (1 / 2 : ℝ) * ((g₁ i - g₂ i) * (x₁ j - x₂ j) + (g₁ j - g₂ j) * (x₁ i - x₂ i)) := by
  simp only [monotoneMat_zero, symMatrix_apply, Matrix.vecMulVec_apply, Pi.sub_apply]

private lemma mul_colMatrix_fin2 (v : Fin 2 → (Fin 5 → ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 5) :
    (colMatrix v * A * (colMatrix v)ᵀ) i j =
      A 0 0 * (v 0 i * v 0 j) + A 0 1 * (v 0 i * v 1 j) +
      A 1 0 * (v 1 i * v 0 j) + A 1 1 * (v 1 i * v 1 j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colMatrix_apply, Fin.sum_univ_two]
  ring

private lemma appm3VMat_eq_col_decomp (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    let v : Fin 2 → (Fin 5 → ℝ) := ![appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)]
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![2 * ((k : ℝ) + 1) ^ 2 / 9, -(((k : ℝ) + 1) / 9)],
        ![-(((k : ℝ) + 1) / 9), 0]]
    appm3VMat k = colMatrix v * A * (colMatrix v)ᵀ := by
  intro v A
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · ext i j
    have hL : appm3VMat 1 i j = -((4 / 9 : ℝ) *
        monotoneMat 0 (appm3XVec 1) (appm3XVec 2) (appm3GVec 1) (appm3GVec 2) i j) := by
      rw [appm3VMat, lyapunovMat_def]
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, hIcc1,
        Finset.sum_singleton, Finset.sum_empty, Nat.cast_one]
      norm_num
    rw [hL, monotoneMat_zero_apply, mul_colMatrix_fin2]
    simp only [v, A, show (1 : ℕ) + 1 = 2 from rfl, appm3YVec_zero, appm3XVec_one, appm3XVec_two,
      appm3GVec_one, appm3GVec_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.sub_apply]
    norm_num; ring
  · ext i j
    have hL : appm3VMat 2 i j = -((4 / 9 : ℝ) *
        monotoneMat 0 (appm3XVec 1) (appm3XVec 2) (appm3GVec 1) (appm3GVec 2) i j +
        (4 / 3 : ℝ) *
          monotoneMat 0 (appm3XVec 2) (appm3XVec 3) (appm3GVec 2) (appm3GVec 3) i j) := by
      rw [appm3VMat, lyapunovMat_def]
      simp only [Matrix.sub_apply, Matrix.neg_apply, hIcc2,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
        Finset.sum_empty, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    rw [hL, monotoneMat_zero_apply, monotoneMat_zero_apply, mul_colMatrix_fin2]
    simp only [v, A, show (2 : ℕ) + 1 = 3 from rfl, appm3YVec_zero, appm3XVec_one, appm3XVec_two,
      appm3XVec_three, appm3GVec_one, appm3GVec_two, appm3GVec_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    norm_num; ring

private lemma appm3_basis_indep_and_span (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    let v : Fin 2 → (Fin 5 → ℝ) := ![appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)]
    LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = LinearMap.range (appm3VMat k).mulVecLin := by
  intro v
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![2 * ((k : ℝ) + 1) ^ 2 / 9, -(((k : ℝ) + 1) / 9)],
      ![-(((k : ℝ) + 1) / 9), 0]]
  have hdec : appm3VMat k = colMatrix v * A * (colMatrix v)ᵀ := appm3VMat_eq_col_decomp k hk1 hk2
  have hv_ind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · have h2 : (c 0 • v 0 + c 1 • v 1) 2 = 0 := by
        have := congr_fun hc 2; simpa [Fin.sum_univ_two] using this
      have h3 : (c 0 • v 0 + c 1 • v 1) 3 = 0 := by
        have := congr_fun hc 3; simpa [Fin.sum_univ_two] using this
      simp only [v, show (1 : ℕ) + 1 = 2 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        appm3GVec_two, appm3YVec_zero, appm3XVec_two, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        Pi.single_apply, smul_eq_mul, Fin.isValue] at h2 h3
      norm_num at h2 h3
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro p; fin_cases p
      · exact hc0
      · exact hc1
    · have h3 : (c 0 • v 0 + c 1 • v 1) 3 = 0 := by
        have := congr_fun hc 3; simpa [Fin.sum_univ_two] using this
      have h4 : (c 0 • v 0 + c 1 • v 1) 4 = 0 := by
        have := congr_fun hc 4; simpa [Fin.sum_univ_two] using this
      simp only [v, show (2 : ℕ) + 1 = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
        appm3GVec_three, appm3YVec_zero, appm3XVec_three, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        Pi.single_apply, smul_eq_mul, Fin.isValue] at h3 h4
      norm_num at h3 h4
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro p; fin_cases p
      · exact hc0
      · exact hc1
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith [sq_pos_of_pos hk_pos]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdetA)
  have hB_unit : IsUnit ((colMatrix v)ᵀ * colMatrix v) := isUnit_transpose_colMatrix_mul_self hv_ind
  refine ⟨hv_ind, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩
    let B := colMatrix v
    obtain ⟨Ainv, hAinv⟩ := hA_unit
    obtain ⟨Binv, hBinv⟩ := hB_unit
    let u : Fin 5 → ℝ := B *ᵥ (Binv.inv *ᵥ (Ainv.inv *ᵥ Pi.single p 1))
    refine ⟨u, ?_⟩
    change (appm3VMat k) *ᵥ u = v p
    have hBB : Bᵀ *ᵥ (B *ᵥ (Binv.inv *ᵥ (Ainv.inv *ᵥ Pi.single p 1))) =
        Ainv.inv *ᵥ Pi.single p 1 := by
      rw [Matrix.mulVec_mulVec, ← hBinv, Matrix.mulVec_mulVec, Binv.val_inv, one_mulVec]
    have hAA : A *ᵥ (Ainv.inv *ᵥ Pi.single p 1) = Pi.single p 1 := by
      rw [Matrix.mulVec_mulVec, ← hAinv, Ainv.val_inv, one_mulVec]
    rw [hdec]
    calc (colMatrix v * A * (colMatrix v)ᵀ) *ᵥ u
        = B *ᵥ (A *ᵥ (Bᵀ *ᵥ (B *ᵥ (Binv.inv *ᵥ (Ainv.inv *ᵥ Pi.single p 1))))) := by
          simp only [B, u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = B *ᵥ (A *ᵥ (Ainv.inv *ᵥ Pi.single p 1)) := by rw [hBB]
      _ = B *ᵥ Pi.single p 1 := by rw [hAA]
      _ = v p := colMatrix_mulVec v (Pi.single p 1) |>.trans (by simp)
  · rintro _ ⟨w, rfl⟩
    change (appm3VMat k) *ᵥ w ∈ Submodule.span ℝ (Set.range v)
    rw [hdec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← range_mulVecLin_colMatrix v]
    exact ⟨(A * (colMatrix v)ᵀ) *ᵥ w, rfl⟩

private lemma exists_rank_basis_of_eq {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hr : M.rank = r) {v : Fin r → (Fin n → ℝ)} {T : Set (Fin n → ℝ)}
    (hvT : ∀ p, v p ∈ T) (hi : LinearIndependent ℝ v)
    (hs : Submodule.span ℝ (Set.range v) = LinearMap.range M.mulVecLin) :
    ∃ w : Fin M.rank → (Fin n → ℝ),
      (∀ p, w p ∈ T) ∧ LinearIndependent ℝ w ∧
      Submodule.span ℝ (Set.range w) = LinearMap.range M.mulVecLin := by
  let e : Fin M.rank ≃ Fin r :=
    ⟨Fin.cast hr, Fin.cast hr.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨v ∘ e, fun p ↦ hvT (e p), hi.comp e e.injective, ?_⟩
  rwa [Set.range_comp, e.range_eq_univ, Set.image_univ]

/-- Joint intended-domain witness verifying `IsAdmissibleLyapunov` and
`proposition_linearAlgebraOfLyapunov` on the concrete `N = 3` APPM/OHM partial-sum tower. -/
theorem appm3_isAdmissibleLyapunov :
    let I_all : Finset (ℕ × ℕ) := {(1, 2), (2, 3), (3, 0)}
    let J_all : Finset Unit := {()}
    let I : ℕ → Finset (ℕ × ℕ) := fun k ↦
      if k = 0 then ∅ else if k = 1 then {(1, 2)} else {(1, 2), (2, 3)}
    let J : ℕ → Finset Unit := fun _ ↦ ∅
    IsAdmissibleLyapunov 3 2 I_all J_all I J appm3VMat (fun _ ↦ appm3LocalT) ∧
    ∀ k ∈ ({1, 2} : Set ℕ), ∀ (P : Fin 5 → EuclideanSpace ℝ (Fin 2)),
      let v : Fin 2 → (Fin 5 → ℝ) := ![appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)]
      2 = (appm3VMat k).rank ∧
      (Matrix.gram ℝ P * appm3VMat k).trace = ∑ p : Fin 2, ∑ q : Fin 2,
        lyapunovCoeffMatrix (appm3VMat k) v p q * ⟪evalCols P (v p), evalCols P (v q)⟫_ℝ := by
  intro I_all J_all I J
  have h12 : ∀ k ∈ ({1, 2} : Set ℕ),
      (appm3VMat k).rank = 2 ∧
      (let v : Fin 2 → (Fin 5 → ℝ) := ![appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)]
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = LinearMap.range (appm3VMat k).mulVecLin) := by
    intro k hk
    have hbc : 1 ≤ k ∧ k ≤ 2 := by rcases hk with rfl | rfl <;> omega
    obtain ⟨hi, hs⟩ := appm3_basis_indep_and_span k hbc.1 hbc.2
    have hr : (appm3VMat k).rank = 2 := by
      rw [Matrix.rank, ← hs, finrank_span_eq_card hi, Fintype.card_fin]
    exact ⟨hr, hi, hs⟩
  refine ⟨⟨⟨by omega, fun k hk1 hk2 ↦ ?_⟩, ?_, ?_⟩, fun k hk P ↦ ?_⟩
  · obtain rfl : k = 1 := by omega
    exact (h12 1 (by simp)).1
  · refine ⟨by omega, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> refine ⟨?_, Subset.rfl⟩ <;> simp [I]
    · simp [I, I_all]
    · simp [J]
    · dsimp [I, I_all]; decide
    · simp [J, J_all]
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have hV0 : appm3VMat 0 = 0 := by rw [appm3VMat, lyapunovMat_def]; simp
      have hr0 : (appm3VMat 0).rank = 0 := by simp [hV0]
      refine exists_rank_basis_of_eq hr0 (v := Fin.elim0) (fun p ↦ Fin.elim0 p)
        linearIndependent_empty_type ?_
      rw [Set.range_eq_empty, Submodule.span_empty, hV0]; ext x; simp
    · obtain ⟨hr1, hi1, hs1⟩ := h12 1 (by simp)
      refine exists_rank_basis_of_eq hr1
        (v := ![appm3GVec 2, appm3YVec 0 - appm3XVec 2]) (fun p ↦ ?_) hi1 hs1
      fin_cases p
      · exact Or.inl (Or.inr ⟨2, rfl⟩)
      · exact Or.inr ⟨appm3YVec 0, Or.inl (Or.inl (Or.inr ⟨0, rfl⟩)),
          appm3XVec 2, Or.inl (Or.inr ⟨2, rfl⟩), rfl⟩
    · obtain ⟨hr2, hi2, hs2⟩ := h12 2 (by simp)
      refine exists_rank_basis_of_eq hr2
        (v := ![appm3GVec 3, appm3YVec 0 - appm3XVec 3]) (fun p ↦ ?_) hi2 hs2
      fin_cases p
      · exact Or.inl (Or.inr ⟨3, rfl⟩)
      · exact Or.inr ⟨appm3YVec 0, Or.inl (Or.inl (Or.inr ⟨0, rfl⟩)),
          appm3XVec 3, Or.inl (Or.inr ⟨3, rfl⟩), rfl⟩
  · obtain ⟨_, hi, hs⟩ := h12 k hk
    have hVsymm : (appm3VMat k).IsSymm := isSymm_lyapunovMat _ _ _ _
      (fun j _ ↦ isSymm_monotoneMat 0 _ _ _ _) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    have hprop := proposition_linearAlgebraOfLyapunov P hVsymm hi hs
    exact ⟨hprop.1, hprop.2.2.2⟩

/-- Counterexample to Step 3 of Figure 1 (`figures/lyapunov_conversion_workflow.tex:96`):
for APPM/OHM (`N = 3`, `k = 1`), `x₂ ∉ R(V₁)` because every vector in `R(V₁)` has zero first
coordinate while `(x₂)₀ = 1`. -/
theorem figure1_step3_disproof :
    appm3XVec 2 ∉ LinearMap.range (appm3VMat 1).mulVecLin := by
  intro ⟨w, hw⟩
  have h0 : (appm3VMat 1 *ᵥ w) 0 = (appm3XVec 2) 0 := congr_fun hw 0
  have hL : (appm3VMat 1 *ᵥ w) 0 = 0 := by
    rw [appm3VMat_eq_col_decomp 1 le_rfl (by decide), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    simp only [colMatrix_apply, show (1 : ℕ) + 1 = 2 from rfl, appm3GVec_two, appm3YVec_zero,
      appm3XVec_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.single_apply,
      Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hR : (appm3XVec 2) 0 = 1 := by simp [appm3XVec_two]
  linarith

/-- Sharp repair of Step 3 of Figure 1 (`figures/lyapunov_conversion_workflow.tex:96`) matching
`sections/3_theory.tex:158`: for `k ∈ {1, 2}`, both `g_{k+1}` and `y₀ - x_{k+1}` lie in
`R(V_k)` and span `R(V_k)` as a 2-element basis. -/
theorem figure1_step3_repair {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    appm3GVec (k + 1) ∈ LinearMap.range (appm3VMat k).mulVecLin ∧
    appm3YVec 0 - appm3XVec (k + 1) ∈ LinearMap.range (appm3VMat k).mulVecLin ∧
    LinearIndependent ℝ ![appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)] ∧
    Submodule.span ℝ {appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)} =
      LinearMap.range (appm3VMat k).mulVecLin := by
  obtain ⟨hi, hs⟩ := appm3_basis_indep_and_span k hk1 hk2
  have hrange : Set.range ![appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)] =
      {appm3GVec (k + 1), appm3YVec 0 - appm3XVec (k + 1)} := by
    ext x; simp; tauto
  rw [hrange] at hs
  refine ⟨?_, ?_, hi, hs⟩ <;> rw [← hs]
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end TheoryAndFigure1

/-! ### Section 2: Proposition 4 Proof-Display Erratum -/

section Prop4Erratum

/-- Displayed `γ^{-2N}` expression in `sections/4_existing_lyapunov_analyses.tex:320`. -/
noncomputable def ocHalpernLastDisplayTypo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (γ : ℝ) (N : ℕ) (g u : H) : ℝ :=
  (1 + 1 / γ ^ N) * ‖g‖ ^ 2 -
    (2 * (1 - γ) / (γ ^ (2 * N) * (1 - γ ^ N))) * ⟪g, u⟫_ℝ +
    ((1 - γ) ^ 2 / (γ ^ (2 * N) * (1 - γ ^ N))) * ‖u‖ ^ 2

/-- Corrected `γ^{-N}` expansion matching line 319 of `sections/4_existing_lyapunov_analyses.tex`
for `γ > 1`. -/
noncomputable def ocHalpernLastDisplayRepaired {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (γ : ℝ) (N : ℕ) (g u : H) : ℝ :=
  (1 + 1 / γ ^ N) * ‖g‖ ^ 2 -
    (2 * (1 - γ) / (γ ^ N * (1 - γ ^ N))) * ⟪g, u⟫_ℝ +
    ((1 - γ) ^ 2 / (γ ^ N * (1 - γ ^ N))) * ‖u‖ ^ 2

/-- Disproof of the intermediate display in `sections/4_existing_lyapunov_analyses.tex:320`
evaluated directly on the genuine OC-Halpern trajectory of the maximally `(1 / 2)`-strongly
monotone operator `A(x) = (1 / 2) x` on `ℝ` (`N = 3`, `μ = 1 / 2`, `γ = 2`, `y₀ = 1`). -/
theorem ocHalpern_line320_disproof :
    let A : ℝ → Set ℝ := ofFun fun x ↦ (1 / 2 : ℝ) * x
    IsMaximalMonotone A ∧ IsSetStronglyMonotone (1 / 2) A ∧ (0 : ℝ) ∈ zeroSet A ∧
    ocHalpernLyapunov A (1 / 2) 3 1 2 = 0 ∧
    ocHalpernLastDisplayTypo 2 3 (ocHalpernRes A (1 / 2) 1 3)
      (1 - ocHalpernX A (1 / 2) 1 3) = 7 / 576 ∧
    ocHalpernLyapunov A (1 / 2) 3 1 2 ≠
      ocHalpernLastDisplayTypo 2 3 (ocHalpernRes A (1 / 2) 1 3)
        (1 - ocHalpernX A (1 / 2) 1 3) := by
  intro A
  have hmax : IsMaximalMonotone A := isMaximalMonotone_ofFun_of_continuous
    (fun x y ↦ by simp only [Real.inner_apply]; nlinarith [sq_nonneg (x - y)])
    (continuous_const.mul continuous_id)
  have hstrong : IsSetStronglyMonotone (1 / 2) A := by
    rw [isSetStronglyMonotone_ofFun_iff]; intro x y
    simp only [Real.inner_apply, Real.norm_eq_abs, sq_abs]; linarith
  have hres : ∀ y : ℝ, resolvent A 1 y = (2 / 3 : ℝ) * y := fun y ↦ by
    symm; rw [hmax.eq_resolvent_iff_mem zero_lt_one, inv_one, one_smul]
    change y - (2 / 3 : ℝ) * y = (1 / 2 : ℝ) * ((2 / 3 : ℝ) * y); ring
  have hocT : ∀ y : ℝ, cayleyOp A (1 / 2) y = (1 / 2 : ℝ) * y := fun y ↦ by
    rw [cayleyOp_apply, hres]; simp only [smul_eq_mul]; norm_num; ring
  have hphi1 : ocPhi (1 / 2) 1 = 5 := by rw [ocPhi_succ, ocPhi_zero]; norm_num
  have hphi2 : ocPhi (1 / 2) 2 = 21 := by rw [ocPhi_succ, hphi1]; norm_num
  have hgam3 : ocGamma (1 / 2) 3 = 7 := by
    rw [ocGamma_succ, ocGamma_succ, ocGamma_succ, ocGamma_zero]; norm_num
  have hy1 : ocHalpernIter A (1 / 2) 1 1 = 3 / 5 := by
    rw [ocHalpernIter_succ, ocHalpernIter_zero, hocT, hphi1]; norm_num
  have hy2 : ocHalpernIter A (1 / 2) 1 2 = 1 / 3 := by
    rw [ocHalpernIter_succ, hy1, hocT, hphi2]; norm_num
  have hx3 : ocHalpernX A (1 / 2) 1 3 = 2 / 9 := by
    rw [ocHalpernX_succ, hy2, hres]; norm_num
  have hg3 : ocHalpernRes A (1 / 2) 1 3 = 1 / 9 := by
    rw [ocHalpernRes_succ, hy2, hx3]; norm_num
  have hV2 : ocHalpernLyapunov A (1 / 2) 3 1 2 = 0 := by
    rw [ocHalpernLyapunov_last_eq A (by norm_num) (by norm_num) 1, hg3, hx3, hgam3]
    simp only [Real.inner_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  have htyp : ocHalpernLastDisplayTypo 2 3 (ocHalpernRes A (1 / 2) 1 3)
      (1 - ocHalpernX A (1 / 2) 1 3) = 7 / 576 := by
    simp only [ocHalpernLastDisplayTypo, hg3, hx3, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨hmax, hstrong, by simp [A], hV2, htyp, ?_⟩
  rw [hV2, htyp]; norm_num

/-- Sharp repair of the intermediate display in `sections/4_existing_lyapunov_analyses.tex:320`
for all `μ > 0` (`γ = 1 + 2 * μ > 1`) and horizons `N ≥ 1`. -/
theorem ocHalpern_line320_repaired {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) {μ : ℝ} (hμ : 0 < μ) {N : ℕ} (hN : 1 ≤ N) (y₀ : H) :
    ocHalpernLyapunov A μ N y₀ (N - 1) =
      ocHalpernLastDisplayRepaired (1 + 2 * μ) N
        (ocHalpernRes A μ y₀ N) (y₀ - ocHalpernX A μ y₀ N) := by
  set γ : ℝ := 1 + 2 * μ; set Γ : ℝ := ocGamma μ N
  have hγ : 1 < γ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hpow_gt : 1 < γ ^ N := one_lt_pow₀ hγ (by omega)
  have h1γ : 1 - γ ≠ 0 := by linarith
  have h1γN : 1 - γ ^ N ≠ 0 := by linarith
  have hΓ : Γ = (1 - γ ^ N) / (1 - γ) := by
    have h2 := two_mul_ocGamma μ N
    have h3 : 2 * μ = γ - 1 := by dsimp [γ]; ring
    rw [h3, show 1 + (γ - 1) = γ by ring] at h2
    exact eq_div_of_mul_eq h1γ (by dsimp [Γ]; linarith)
  rw [ocHalpernLyapunov_last_eq A hμ.le hN y₀, ocHalpernLastDisplayRepaired]
  change (1 + 1 / γ ^ N) * ‖ocHalpernRes A μ y₀ N‖ ^ 2 -
      (2 / (Γ * γ ^ N)) * ⟪ocHalpernRes A μ y₀ N, y₀ - ocHalpernX A μ y₀ N⟫_ℝ -
      (2 * μ / (Γ * γ ^ N)) * ‖y₀ - ocHalpernX A μ y₀ N‖ ^ 2 = _
  rw [hΓ, show 2 * μ = -(1 - γ) by dsimp [γ]; ring]
  field_simp; ring

end Prop4Erratum

/-! ### Section 3: Non-Degenerate 2D Witnesses for `ProximalMonotone` and `NewProximalMonotone` -/

section ProximalMonotoneWitnesses

/-- Non-symmetric 2D `μ`-strongly monotone linear operator
`A_μ(u₀, u₁) = (μ u₀ - u₁, μ u₁ + u₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rotA (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ * x 0 - x 1, μ * x 1 + x 0]

/-- Nonexpansive 90-degree rotation `T(u₀, u₁) = (-u₁, u₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rotT (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]

private lemma isMaximalMonotone_rotA {μ : ℝ} (hμ : 0 ≤ μ) :
    IsMaximalMonotone (ofFun (rotA μ)) := by
  refine isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_) ?_
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      PiLp.sub_apply, rotA, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  · have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    have heq : rotA μ = fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        match i with | 0 => μ * z 0 - z 1 | 1 => μ * z 1 + z 0) := by
      ext z i; fin_cases i <;> rfl
    rw [heq]
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_const.mul hc0).sub hc1
    · exact (continuous_const.mul hc1).add hc0

private lemma isSetStronglyMonotone_rotA (μ : ℝ) :
    IsSetStronglyMonotone μ (ofFun (rotA μ)) := by
  rw [isSetStronglyMonotone_ofFun_iff]; intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, star_trivial, PiLp.sub_apply, rotA, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact le_of_eq (by ring)

private lemma lipschitzWith_rotT : LipschitzWith 1 rotT := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, rotT,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf; rfl

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`N = 3`,
`y₀ = (3, -2)`, `x⋆ = 0`) simultaneously instantiating `appmIter_eq_ohm`, `ohm_rate`,
`dualOhm_rate`, `ocHalpern_rate` (`μ = 1 / 2`), `ppm_rate`, `dualOcHalpern_rate` (`μ = 1 / 2`),
`ohmFixedPoint_rate`, `dualOhmFixedPoint_rate`, `ocHalpernFixedPoint_rate`, and
`dualOcHalpernFixedPoint_rate`. -/
theorem proximalMonotone_witness_dim2 :
    let A₀ : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun (rotA 0)
    let A₁ : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun (rotA (1 / 2))
    let T₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • rotT z
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -2]
    y₀ ≠ 0 ∧ ohmX A₀ y₀ 1 ≠ y₀ ∧
    rotA 0 (EuclideanSpace.single 0 1) ≠ rotA 0 (EuclideanSpace.single 1 1) ∧
    (appmIter A₀ y₀ 3).1 = ohmX A₀ y₀ 3 ∧
    ‖ohmRes A₀ y₀ 3‖ ^ 2 ≤ (1 / (3 : ℝ) ^ 2) * ‖y₀ - 0‖ ^ 2 ∧
    ‖dualOhmRes A₀ 3 y₀ 3‖ ^ 2 ≤ (1 / (3 : ℝ) ^ 2) * ‖y₀ - 0‖ ^ 2 ∧
    ‖ocHalpernRes A₁ (1 / 2) y₀ 3‖ ^ 2 ≤ (1 / (ocGamma (1 / 2) 3) ^ 2) * ‖y₀ - 0‖ ^ 2 ∧
    ‖ppmRes A₀ y₀ 4‖ ^ 2 ≤ (1 / (4 : ℝ)) * ((3 : ℝ) / 4) ^ 3 * ‖y₀ - 0‖ ^ 2 ∧
    ‖dualOcHalpernRes A₁ (1 / 2) 3 y₀ 3‖ ^ 2 ≤ (1 / (ocGamma (1 / 2) 3) ^ 2) * ‖y₀ - 0‖ ^ 2 ∧
    ‖ohmFixedPointIter rotT y₀ 2 - rotT (ohmFixedPointIter rotT y₀ 2)‖ ^ 2 ≤
      (4 / (3 : ℝ) ^ 2) * ‖y₀ - 0‖ ^ 2 ∧
    ‖dualOhmFixedPointIter rotT 3 y₀ 2 - rotT (dualOhmFixedPointIter rotT 3 y₀ 2)‖ ^ 2 ≤
      (4 / (3 : ℝ) ^ 2) * ‖y₀ - 0‖ ^ 2 ∧
    ‖ocHalpernFixedPointIter T₁ (1 / 2) y₀ 2 -
        T₁ (ocHalpernFixedPointIter T₁ (1 / 2) y₀ 2)‖ ^ 2 ≤
      ((1 + 1 / (1 + 2 * (1 / 2 : ℝ))) / ocGamma (1 / 2) 3) ^ 2 * ‖y₀ - 0‖ ^ 2 ∧
    ‖dualOcHalpernFixedPointIter T₁ (1 / 2) 3 y₀ 2 -
        T₁ (dualOcHalpernFixedPointIter T₁ (1 / 2) 3 y₀ 2)‖ ^ 2 ≤
      ((1 + 1 / (1 + 2 * (1 / 2 : ℝ))) / ocGamma (1 / 2) 3) ^ 2 * ‖y₀ - 0‖ ^ 2 := by
  intro A₀ A₁ T₁ y₀
  have hmax0 : IsMaximalMonotone A₀ := isMaximalMonotone_rotA (μ := 0) le_rfl
  have hmax1 : IsMaximalMonotone A₁ := isMaximalMonotone_rotA (μ := 1 / 2) (by norm_num)
  have hstr1 : IsSetStronglyMonotone (1 / 2) A₁ := isSetStronglyMonotone_rotA (1 / 2)
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet A₀ := by
    simp only [A₀, mem_zeroSet_iff, mem_ofFun_iff]; ext i; fin_cases i <;> simp [rotA]
  have hz1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet A₁ := by
    simp only [A₁, mem_zeroSet_iff, mem_ofFun_iff]; ext i; fin_cases i <;> simp [rotA]
  have hfixT : Function.IsFixedPt rotT 0 := by ext i; fin_cases i <;> simp [rotT]
  have hfixT1 : Function.IsFixedPt T₁ 0 := by simp [Function.IsFixedPt, T₁, hfixT.eq]
  have hcontrT1 : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖T₁ x - T₁ y‖ ≤ (1 / (1 + 2 * (1 / 2 : ℝ))) * ‖x - y‖ := fun x y ↦ by
    have hlip := lipschitzWith_rotT.norm_sub_le x y
    simp only [NNReal.coe_one, one_mul] at hlip
    rw [show T₁ x - T₁ y = (1 / 2 : ℝ) • (rotT x - rotT y) by simp [T₁, smul_sub],
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 : ℝ) / (1 + 2 * (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hlip (by norm_num)
  have hppm : ‖ppmRes A₀ y₀ 4‖ ^ 2 ≤ (1 / (4 : ℝ)) * ((3 : ℝ) / 4) ^ 3 * ‖y₀ - 0‖ ^ 2 := by
    convert ppm_rate hmax0 (N := 3) (by norm_num) hz0 (x₀ := y₀) using 2
    norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, (appmIter_eq_ohm A₀ y₀ 3).1,
    ohm_rate hmax0 (by norm_num) hz0, dualOhm_rate hmax0 (by norm_num) hz0,
    ocHalpern_rate hmax1 (by norm_num) hstr1 (by norm_num) hz1,
    hppm,
    dualOcHalpern_rate hmax1 (by norm_num) hstr1 (by norm_num) hz1,
    ohmFixedPoint_rate lipschitzWith_rotT (N := 3) (by norm_num) (y₀ := y₀) hfixT,
    dualOhmFixedPoint_rate lipschitzWith_rotT (N := 3) (by norm_num) (y₀ := y₀) hfixT,
    ocHalpernFixedPoint_rate (by norm_num) hcontrT1 (N := 3) (by norm_num) (y₀ := y₀) hfixT1,
    dualOcHalpernFixedPoint_rate (by norm_num) hcontrT1 (N := 3) (by norm_num) (y₀ := y₀) hfixT1⟩
  · have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [y₀] at this
  · have hmem : ohmRes A₀ y₀ 1 ∈ A₀ (ohmX A₀ y₀ 1) := ohmRes_mem hmax0 y₀ (by norm_num)
    have hres0 : ohmRes A₀ y₀ 1 = 0 := by rw [ohmRes_succ, ohmIter_zero, h, sub_self]
    rw [hres0, h] at hmem
    have h0 : (rotA 0 y₀) 0 = 0 := by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hmem.symm; simpa using this
    simp [rotA, y₀] at h0
  · have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [rotA] at this

end ProximalMonotoneWitnesses

/-! ### Section 4: Non-Degenerate 2D Witnesses for `SmoothConvexAndMinimax` -/

section SmoothConvexAndMinimaxWitnesses

/-- Anisotropic 2D smooth convex quadratic `f(z) = z₀² / 2 + z₁² / 4` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def anisoQuad (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 4 : ℝ) * (z 1) ^ 2

/-- Gradient field `g(z) = (z₀, z₁ / 2)` of `anisoQuad`. -/
noncomputable def anisoGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0, (1 / 2 : ℝ) * z 1]

private lemma hasGradientAt_anisoQuad (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisoQuad (anisoGrad z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)
  have hd : HasFDerivAt anisoQuad
      ((1 / 2 : ℝ) • (z 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          z 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (1 / 4 : ℝ) • (z 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
          z 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z :=
    ((HasFDerivAt.const_mul (HasFDerivAt.mul hp0 hp0) (1 / 2 : ℝ)).add
      (HasFDerivAt.const_mul (HasFDerivAt.mul hp1 hp1) (1 / 4 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by
          simp only [anisoQuad, EuclideanSpace.coe_proj, Pi.add_apply, Pi.mul_apply]; ring)
  refine hd.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial, anisoGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  ring

private lemma convexOn_anisoQuad : ConvexOn ℝ univ anisoQuad := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [anisoQuad, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have h1 : a = 1 - b := by linarith
  have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0),
      show a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 = a * b * (x 0 - y 0) ^ 2 by
        subst h1; ring]
  have h2 : (a * x 1 + b * y 1) ^ 2 ≤ a * (x 1) ^ 2 + b * (y 1) ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1),
      show a * (x 1) ^ 2 + b * (y 1) ^ 2 - (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 - y 1) ^ 2 by
        subst h1; ring]
  linarith

private lemma lipschitz_anisoGrad (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖anisoGrad x - anisoGrad y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, anisoGrad,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 1 - y 1)]

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`L = 1`, `N = 3`,
`x₀ = (3, -2)`, `x⋆ = 0`) simultaneously instantiating `ogm2_convergence`, `ogm1_convergence`,
`ogmG_convergence`, `ogmGOrig_convergence`, and `gd_convergence`. -/
theorem smoothConvex_witness_dim2 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -2]
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    anisoGrad x₀ ≠ (1 : ℝ) • x₀ ∧
    anisoQuad (ogm2X anisoGrad 1 3 x₀ 3) - anisoQuad 0 ≤
      (1 / (2 * (ogmTheta 3 3) ^ 2)) * ‖x₀ - 0‖ ^ 2 ∧
    anisoQuad (ogm1X anisoGrad 1 3 x₀ y₀ 3) - anisoQuad 0 ≤
      (1 / (2 * (ogmTheta 3 3) ^ 2)) * ‖x₀ - 0‖ ^ 2 ∧
    ‖anisoGrad (ogmGX anisoGrad 1 3 x₀ 3)‖ ^ 2 ≤
      (2 * 1 / (ogmGPsi 3 0) ^ 2) * (anisoQuad x₀ - anisoQuad 0) ∧
    ‖anisoGrad (ogmGOrigX anisoGrad 1 3 x₀ 3)‖ ^ 2 ≤
      (2 * 1 / (ogmGPsi 3 0) ^ 2) * (anisoQuad x₀ - anisoQuad 0) ∧
    anisoQuad (gdIter anisoGrad 1 x₀ 3) - anisoQuad 0 ≤
      (1 / (4 * (3 : ℝ) + 2)) * ‖x₀ - 0‖ ^ 2 := by
  intro x₀ y₀
  have hmin : IsMinOn anisoQuad univ 0 := fun z _ ↦ by
    change anisoQuad 0 ≤ anisoQuad z
    rw [show anisoQuad 0 = 0 by simp [anisoQuad], anisoQuad]
    positivity
  refine ⟨fun h ↦ ?_,
    ogm2_convergence one_pos convexOn_anisoQuad hasGradientAt_anisoQuad lipschitz_anisoGrad
      (by norm_num) x₀ 0 hmin,
    ogm1_convergence one_pos convexOn_anisoQuad hasGradientAt_anisoQuad lipschitz_anisoGrad
      (by norm_num) x₀ y₀ 0 hmin,
    ogmG_convergence one_pos convexOn_anisoQuad hasGradientAt_anisoQuad lipschitz_anisoGrad
      (by norm_num) x₀ 0 hmin,
    ogmGOrig_convergence one_pos convexOn_anisoQuad hasGradientAt_anisoQuad lipschitz_anisoGrad
      (by norm_num) x₀ 0 hmin,
    gd_convergence one_pos convexOn_anisoQuad hasGradientAt_anisoQuad lipschitz_anisoGrad
      3 x₀ 0 hmin⟩
  have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  simp [anisoGrad, x₀] at this

/-- Joint intended-domain non-vacuity witness on `WithLp 2 (ℝ × ℝ)` (`ϕ(u, v) = u v`, `L = 1`,
`x₀ = (3, -2)`, `x⋆ = 0`) simultaneously instantiating `feg_convergence` (`N = 2`),
`dualFeg_convergence` (`N = 2`), `feg_minimax_convergence` (`N = 3`), and
`dualFeg_minimax_convergence` (`N = 3`). -/
theorem minimax_witness_dim2 :
    let ϕ : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.fst * x.snd
    let gu : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.snd
    let gv : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.fst
    let A : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) := saddleGradOp gu gv
    let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (3, -2)
    x₀ ≠ 0 ∧ A x₀ ≠ 0 ∧ fegIter A 1 x₀ 1 ≠ x₀ ∧ dualFegIter A 1 3 x₀ 1 ≠ x₀ ∧
    IsSaddlePoint ϕ 0 ∧
    ‖A (fegIter A 1 x₀ 2)‖ ^ 2 ≤ (4 * (1 : ℝ) ^ 2 / (2 : ℝ) ^ 2) * ‖x₀ - 0‖ ^ 2 ∧
    ‖A (dualFegIter A 1 2 x₀ 2)‖ ^ 2 ≤ (4 * (1 : ℝ) ^ 2 / (2 : ℝ) ^ 2) * ‖x₀ - 0‖ ^ 2 ∧
    ‖A (fegIter A 1 x₀ 3)‖ ^ 2 ≤ (4 * (1 : ℝ) ^ 2 / (3 : ℝ) ^ 2) * ‖x₀ - 0‖ ^ 2 ∧
    ‖A (dualFegIter A 1 3 x₀ 3)‖ ^ 2 ≤ (4 * (1 : ℝ) ^ 2 / (3 : ℝ) ^ 2) * ‖x₀ - 0‖ ^ 2 := by
  intro ϕ gu gv A x₀
  have hgrad : ∀ x : WithLp 2 (ℝ × ℝ), HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (WithLp.fstL 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h2 := (WithLp.sndL 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have hmul := h1.mul h2; change HasFDerivAt ϕ _ x at hmul; convert hmul using 1
    rw [ContinuousLinearMap.ext_iff]; intro w
    simp [WithLp.prod_inner_apply, smul_eq_mul, gu, gv]; ring
  have hconv : ∀ v : ℝ, ConvexOn ℝ univ (fun u : ℝ ↦ ϕ (WithLp.toLp 2 (u, v))) := fun v ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by dsimp [ϕ]; linarith⟩
  have hconc : ∀ u : ℝ, ConcaveOn ℝ univ (fun v : ℝ ↦ ϕ (WithLp.toLp 2 (u, v))) := fun u ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by dsimp [ϕ]; linarith⟩
  have hA1 : ∀ z : WithLp 2 (ℝ × ℝ), (A z).fst = z.snd := fun _ ↦ rfl
  have hA2 : ∀ z : WithLp 2 (ℝ × ℝ), (A z).snd = -z.fst := fun _ ↦ rfl
  have hgradLip : ∀ x y : WithLp 2 (ℝ × ℝ),
      ‖WithLp.toLp 2 (gu x, gv x) - WithLp.toLp 2 (gu y, gv y)‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, gu, gv]; linarith
  have hLip : ∀ x y : WithLp 2 (ℝ × ℝ), ‖A x - A y‖ ≤ 1 * ‖x - y‖ :=
    saddleGradOp_lipschitz_of_grad_lipschitz gu gv hgradLip
  have hsad : IsSaddlePoint ϕ 0 := fun u _ v _ ↦ by simp [ϕ]
  have hmono : IsMonotoneOperator A := saddleGradOp_isMonotoneOperator hgrad hconv hconc
  have hA0 : A 0 = 0 :=
    (isSaddlePoint_iff_saddleGradOp_eq_zero (hgrad 0) (hconv _) (hconc _)).mp hsad
  have hAx0 : A x₀ ≠ 0 := fun h ↦ by
    have := congr_arg WithLp.fst h; simp only [hA1, WithLp.zero_fst, x₀, WithLp.toLp_snd] at this
    norm_num at this
  refine ⟨fun h ↦ ?_, hAx0, fun h ↦ ?_, fun h ↦ ?_, hsad,
    feg_convergence hmono one_pos hLip (by norm_num) x₀ 0 hA0,
    dualFeg_convergence hmono one_pos hLip (by norm_num) x₀ 0 hA0,
    feg_minimax_convergence hgrad hconv hconc one_pos hgradLip (by norm_num) x₀ 0 hsad,
    dualFeg_minimax_convergence hgrad hconv hconc one_pos hgradLip (by norm_num) x₀ 0 hsad⟩
  · have := congr_arg WithLp.fst h; simp [x₀] at this
  · have h1 : fegIter A 1 x₀ 1 = x₀ - A x₀ := by
      rw [fegIter_succ, fegHalf_zero]; change x₀ + _ • (x₀ - x₀) - _ = _; simp
    rw [h1, sub_eq_self] at h; exact hAx0 h
  · have h2 := congr_arg WithLp.snd h
    have h0 : dualFegIter A 1 3 x₀ 0 = x₀ := rfl
    have hh0 : dualFegHalf A 1 3 x₀ 0 = x₀ - A x₀ := by
      change x₀ - (1 / (1 : ℝ)) • (0 : WithLp 2 (ℝ × ℝ)) - (1 / (1 : ℝ)) • A x₀ = x₀ - A x₀
      simp
    rw [dualFegIter_succ, hh0, h0] at h2
    simp only [Nat.cast_zero, sub_zero, div_one, WithLp.sub_snd, WithLp.smul_snd,
      smul_eq_mul, hA2, WithLp.sub_fst, hA1, x₀, WithLp.toLp_fst, WithLp.toLp_snd] at h2
    norm_num at h2

end SmoothConvexAndMinimaxWitnesses

/-! ### Section 5: Non-Degenerate 2D Witnesses for `BregmanComposite` -/

section BregmanCompositeWitnesses

/-- Positive 2D composite `BPGM` witness on `EuclideanSpace ℝ (Fin 2)` with quadratic kernel
$h(z) = \frac{1}{2}\|z\|^2$, smooth $f(z) = \frac{1}{4}\|z\|^2$, nonsmooth penalty
$g(z) = |z_0| + \frac{1}{2} z_1^2$, $L = 1$, $N = 2$, and iterates
$x_0 = (4, 0)$, $x_1 = (1, 0)$, $x_2 = (0, 0)$. -/
theorem bpgm_nondegenerate_witness_dim2 :
    let h : EuclideanSpace ℝ (Fin 2) → EReal := VariationalAnalysis.halfNormSq
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (((1 / 4 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (tightG 2 (by norm_num) z : EReal)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then EuclideanSpace.single 0 4 else if k = 1 then EuclideanSpace.single 0 1 else 0
    x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧
    (∀ k < 2, bpgmLyapunov h g f 1 2 x 0 (k + 1) ≤ bpgmLyapunov h g f 1 2 x 0 k) ∧
    ((f (x 2)).toReal + (g (x 2)).toReal) - ((f 0).toReal + (g 0).toReal) ≤
      (1 / (2 : ℝ)) * Optimization.erealBregmanDiv h 0 (x 0) := by
  intro h f g x
  have hh := VariationalAnalysis.inGamma0_halfNormSq (E := EuclideanSpace ℝ (Fin 2))
  have hleg := VariationalAnalysis.isLegendre_halfNormSq (H := EuclideanSpace ℝ (Fin 2))
  have hg := inGamma0_tightG 2 (by norm_num)
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun w ↦ (f w).toReal) ((1 / 2 : ℝ) • z) z := fun z ↦ by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ (f w).toReal) = fun w ↦ (1 / 4 : ℝ) * ‖w‖ ^ 2
      by ext w; dsimp only [f]; rw [EReal.toReal_coe]]
    convert TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) (1 / 2) 0 z
      using 1; ext w; simp only [add_zero]; ring
  have hh_grad : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt (fun w ↦ (h w).toReal) z z :=
    fun z ↦ by convert TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 1 0 z
      using 1 <;> simp [h, VariationalAnalysis.toReal_halfNormSq]
  have hf_conv : ConvexOn ℝ {z : EuclideanSpace ℝ (Fin 2) | f z ≠ ⊤} (fun z ↦ (f z).toReal) := by
    rw [eq_univ_of_forall (s := {z : EuclideanSpace ℝ (Fin 2) | f z ≠ ⊤})
      fun _ ↦ EReal.coe_ne_top _]
    exact strongConvexOn_zero.mp (((strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hf_grad z) (m := 1 / 2)).mpr fun z _ w _ ↦ by
        rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]).mono (by norm_num))
  have hC : interior {z : EuclideanSpace ℝ (Fin 2) | h z ≠ ⊤} = univ := by
    rw [eq_univ_of_forall (s := {z : EuclideanSpace ℝ (Fin 2) | h z ≠ ⊤})
      VariationalAnalysis.halfNormSq_ne_top, interior_univ]
  have hr_conv : ConvexOn ℝ (interior {z : EuclideanSpace ℝ (Fin 2) | h z ≠ ⊤})
      (fun z ↦ (h z).toReal - (1 / 1 : ℝ) * (f z).toReal) := by
    rw [hC, show (fun z : EuclideanSpace ℝ (Fin 2) ↦ (h z).toReal - (1 / 1 : ℝ) * (f z).toReal) =
        fun z ↦ (f z).toReal by
      ext z; simp only [h, f, EReal.toReal_coe, VariationalAnalysis.toReal_halfNormSq]; ring]
    exact hf_conv.subset (fun _ _ ↦ EReal.coe_ne_top _) convex_univ
  have hG2 : ∀ z : EuclideanSpace ℝ (Fin 2),
      tightG 2 (by norm_num) z = |z 0| + (1 / 2 : ℝ) * (z 1) ^ 2 := fun z ↦ by
    rw [tightG_def, show Finset.univ.erase (⟨0, by norm_num⟩ : Fin 2) = {1} by decide,
      Finset.sum_singleton]; rfl
  have hopt : ∀ k < 2, x (k + 1) ∈ interior {z : EuclideanSpace ℝ (Fin 2) | h z ≠ ⊤} ∧
      -(gradient (fun z ↦ (f z).toReal) (x k) + (1 : ℝ) •
          (gradient (fun z ↦ (h z).toReal) (x (k + 1)) -
            gradient (fun z ↦ (h z).toReal) (x k))) ∈
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g (x (k + 1)) := by
    intro k hk; refine ⟨by rw [hC]; exact mem_univ _, ?_⟩
    interval_cases k
    · rw [show -(gradient (fun z ↦ (f z).toReal) (x 0) + (1 : ℝ) • (gradient (fun z ↦ (h z).toReal)
          (x 1) - gradient (fun z ↦ (h z).toReal) (x 0))) = EuclideanSpace.single 0 1 by
        rw [(hf_grad (x 0)).gradient, (hh_grad (x 1)).gradient, (hh_grad (x 0)).gradient]
        ext j; fin_cases j <;> simp [x, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
          PiLp.smul_apply]; norm_num, TauCeti.mem_subdifferential_iff]
      refine ⟨hg.ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
      rw [show x (0 + 1) = EuclideanSpace.single 0 1 by simp [x]]
      simp only [g, hG2, PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, abs_one,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, innerₗ_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial]
      simp only [PiLp.sub_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte]
      linarith [le_abs_self (z 0), sq_nonneg (z 1)]
    · rw [show -(gradient (fun z ↦ (f z).toReal) (x 1) + (1 : ℝ) • (gradient (fun z ↦ (h z).toReal)
          (x 2) - gradient (fun z ↦ (h z).toReal) (x 1))) = EuclideanSpace.single 0 (1 / 2) by
        rw [(hf_grad (x 1)).gradient, (hh_grad (x 2)).gradient, (hh_grad (x 1)).gradient]
        ext j; fin_cases j <;> simp [x, PiLp.neg_apply, PiLp.smul_apply]; norm_num,
        TauCeti.mem_subdifferential_iff]
      refine ⟨hg.ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
      rw [show x (1 + 1) = 0 by simp [x]]
      simp only [g, hG2, PiLp.zero_apply, abs_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        add_zero, EReal.coe_zero, zero_add, sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
      rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial]
      linarith [le_abs_self (z 0), neg_le_abs (z 0), sq_nonneg (z 1)]
  have hres := bpgm_lyapunov_of_optimality hh hleg hg (fun _ ↦ EReal.coe_ne_bot _) hf_conv
    (by rw [hC]; exact fun z _ ↦ EReal.coe_ne_top _) (fun z _ ↦ (hf_grad z).differentiableAt)
    (by norm_num : (0 : ℝ) < 1) hr_conv (by norm_num : 1 ≤ 2) x 0 (by rw [hC]; exact mem_univ _)
    hopt (EReal.coe_ne_top _) (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_, hres.1, hres.2.2.2.2⟩ <;>
    [have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hne;
     have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hne] <;> simp [x] at this

/-- Non-vacuity witness for 2D `BPPM` tightness ($\varepsilon = 1/2, N = 2, L = 1, d = 2$). -/
theorem bppm_tightness_witness_dim2 :
    ∃ (g h : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ x_star : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      InGamma0 (fun z ↦ (g z : EReal)) ∧ IsLegendre (fun z ↦ (h z : EReal)) ∧
      IsSupercoercive (fun z ↦ (h z : EReal)) ∧
      (IsMinOn g univ x_star ∧ ∀ y, IsMinOn g univ y → y = x_star) ∧ x 0 = x₀ ∧
      (∀ k < 2, IsMinOn (fun z ↦ g z + 1 * bregmanDivergence h z (x k)) univ (x (k + 1)) ∧
        ∀ y, IsMinOn (fun z ↦ g z + 1 * bregmanDivergence h z (x k)) univ y → y = x (k + 1)) ∧
      0 < bregmanDivergence h x_star x₀ ∧
      (1 / 2 : ℝ) * (1 / (2 : ℝ)) * bregmanDivergence h x_star x₀ ≤ g (x 2) - g x_star ∧
      g (x 2) - g x_star ≤ (1 / (2 : ℝ)) * bregmanDivergence h x_star x₀ := by
  obtain ⟨g, h, x₀, x_star, x, hg, _, _, _, hleg, hsup, _, hmin_star, hx0, hstep, hd_pos, hlo,
    hhi⟩ := bppm_tightness (ε := 1 / 2) (L := 1) (N := 2) (d := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨g, h, x₀, x_star, x, hg, hleg, hsup, hmin_star, hx0, hstep, hd_pos,
    by norm_num at hlo ⊢; exact hlo, by norm_num at hhi ⊢; exact hhi⟩

end BregmanCompositeWitnesses

/-! ### Section 6: `Theory` Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Tightness of Nesterov's cocoercivity inequality on $f(x) = \frac{L}{2} x^2$. -/
theorem nesterov_quadratic_benchmark {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    (L / 2) * y ^ 2 - (L / 2) * x ^ 2 + ⟪L * y, x - y⟫_ℝ +
      (1 / (2 * L)) * ‖L * x - L * y‖ ^ 2 = 0 := by
  have hL0 := hL.ne'; simp only [Real.inner_apply, Real.norm_eq_abs, sq_abs]; field_simp; ring

/-- Strict $(1 + 2\mu)^{-1}$-contractivity of `cayleyOp` on $A(x) = \mu x$ ($\mu > 0$). -/
theorem cayleyOp_strongMono_benchmark {μ : ℝ} (hμ : 0 < μ) :
    ContractingWith ⟨(1 + 2 * μ)⁻¹, inv_nonneg.mpr (by linarith)⟩
      (cayleyOp (MonotoneOperator.ofFun fun x : ℝ ↦ μ * x) μ) := by
  have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun fun x : ℝ ↦ μ * x) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
      (fun x y ↦ by simp only [Real.inner_apply]; nlinarith [sq_nonneg (x - y)])
      (continuous_const.mul continuous_id)
  have hstr : MonotoneOperator.IsSetStronglyMonotone μ
      (MonotoneOperator.ofFun fun x : ℝ ↦ μ * x) := by
    rw [MonotoneOperator.isSetStronglyMonotone_ofFun_iff]
    intro x y; simp only [Real.inner_apply, Real.norm_eq_abs, sq_abs]; linarith
  exact contractingWith_cayleyOp hmax hμ hstr

/-- Schur-complement basis completion benchmark for both negative (`c = -1`) and positive (`c = 4`)
pivots on `Matrix.gram ℝ P`. -/
theorem schur_completion_benchmark (P : Fin 3 → ℝ) (v : Fin 2 → (Fin 3 → ℝ)) (w : Fin 3 → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    let wNeg := completedBasisVec v w u (-1)
    let wPos := completedBasisVec v w u 4
    (Matrix.gram ℝ P * (colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w)) * augmentedSymMat B u (-1) *
      (colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w)))ᵀ)).trace =
        (∑ i : Fin 2, ∑ j : Fin 2,
          (B i j + u i * u j) * ⟪evalCols P (v i), evalCols P (v j)⟫_ℝ) -
        ‖evalCols P wNeg‖ ^ 2 ∧
    (Matrix.gram ℝ P * (colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w)) * augmentedSymMat B u 4 *
      (colMatrixSum (Sum.elim v (fun (_ : Unit) ↦ w)))ᵀ)).trace =
        (∑ i : Fin 2, ∑ j : Fin 2,
          (B i j - (1 / 4 : ℝ) * (u i * u j)) * ⟪evalCols P (v i), evalCols P (v j)⟫_ℝ) +
        ‖evalCols P wPos‖ ^ 2 := by
  have h1 := schur_basis_completion_quad_eq P v w B u (c := -1) (by norm_num)
  have h2 := schur_basis_completion_quad_eq P v w B u (c := 4) (by norm_num)
  have hs1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have hs2 : Real.sign (4 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
  constructor
  · have hq := h1.1.trans h1.2
    simp only [hs1, show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, sub_neg_eq_add, neg_one_mul] at hq
    simpa [sub_eq_add_neg] using hq
  · have hq := h2.1.trans h2.2; simp only [hs2, one_mul] at hq; exact hq

/-- Bilinear saddle benchmark verifying monotonicity, `1`-Lipschitzness, and saddle-point zero
characterization of `saddleGradOp` on $\phi(u, v) = u v$. -/
theorem bilinear_saddle_benchmark :
    let ϕ : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.fst * x.snd
    let gu : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.snd
    let gv : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ x.fst
    IsMonotoneOperator (saddleGradOp gu gv) ∧ LipschitzWith 1 (saddleGradOp gu gv) ∧
      (∀ x_star : WithLp 2 (ℝ × ℝ), IsSaddlePoint ϕ x_star ↔ saddleGradOp gu gv x_star = 0) ∧
      IsSaddlePoint ϕ 0 := by
  intro ϕ gu gv
  have hgrad : ∀ x : WithLp 2 (ℝ × ℝ), HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (WithLp.fstL 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h2 := (WithLp.sndL 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)
    have hmul := h1.mul h2; change HasFDerivAt ϕ _ x at hmul; convert hmul using 1
    rw [ContinuousLinearMap.ext_iff]; intro w
    simp [WithLp.prod_inner_apply, smul_eq_mul, gu, gv]; ring
  have hconv : ∀ v : ℝ, ConvexOn ℝ univ (fun u : ℝ ↦ ϕ (WithLp.toLp 2 (u, v))) := fun v ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by dsimp [ϕ]; linarith⟩
  have hconc : ∀ u : ℝ, ConcaveOn ℝ univ (fun v : ℝ ↦ ϕ (WithLp.toLp 2 (u, v))) := fun u ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by dsimp [ϕ]; linarith⟩
  refine ⟨saddleGradOp_isMonotoneOperator hgrad hconv hconc, ?_, ?_, fun u _ v _ ↦ by simp [ϕ]⟩
  · rw [lipschitzWith_saddleGradOp_iff, lipschitzWith_iff_dist_le_mul]
    intro x y; simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, gu, gv]; linarith
  · intro x_star; exact isSaddlePoint_iff_saddleGradOp_eq_zero (hgrad x_star) (hconv _) (hconc _)

end BenchmarkWitnesses

end Papers.arxiv_2606_26077
