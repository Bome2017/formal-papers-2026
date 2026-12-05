module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolu Wang, Jiang Hu, Hoi-To Wai,
   "Incremental Aggregation on the Grassmannian for Asynchronous Eigenspace Computation",
   arXiv:2608.04406, https://arxiv.org/abs/2608.04406. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04406.IterationComplexity
public import Papers.arxiv_2608_04406.LocalConvergence

import PaperLib.Analysis.Matrix.VanLoanGsvd
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Shift-Invariance and Non-Vacuous Joint Witnesses for GRASSIA

Formalization of the spectral shift-invariance discussion in Section 3.4 (`A_i ↦ A_i + c_i I`)
and non-vacuous joint witnesses for `grassia-arxiv.tex`
(`arXiv:2608.04406`).

## Main declarations

* `orderedEigenvalue_add_smul_one`, `eigengap_add_smul_one`, `spectralSpread_add_smul_one`,
  `avgSpectralSpread_add_smul_one`, `totalObj_sub_optObjValue_add_smul_one`,
  `isMin_totalObj_add_smul_one_iff`: invariance of eigengap `δ`, spectral spreads `ν`, `ν_i`,
  `ν_avg`, objective gap `F(W) - F*`, and global minimizers under component shifts
  `A_i ↦ A_i + c_i I`.
* `grassia_trajectory_shift_invariant`: invariance of `W^t`, `G^t`, and cached gradients `G_i^t`
  under arbitrary component shifts `A_i ↦ A_i + c_i I`.
* `grassia_nonvacuous_witness_fin2_fin1`: concrete stationary joint witness (`d = 2, k = 1, n = 1`).
* `grassia_async_nonstationary_witness_fin2_fin2`: concrete heterogeneous asynchronous
  non-stationary joint witness (`d = 2, k = 1, n = 2, τ = 1, traj.W 0 ≠ W*, traj.W 1 ≠ traj.W 0`).

## Source correspondence

Corresponds to `grassia-arxiv.tex`, Section 3.4.

## Formalization Notes

None.
-/

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_04406

public section

/-! ### 4. Shift-Invariance and Non-Vacuous Joint Witnesses -/

section ShiftInvarianceAndWitness

private lemma isHermitian_add_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (c : ℝ) :
    (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_one]
  exact congrArg (· + c • (1 : Matrix (Fin d) (Fin d) ℝ)) hA

private lemma eigenvalues₀_eq_of_eq {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (h12 : M₁ = M₂)
    (j : Fin (Fintype.card (Fin d))) : hM₁.eigenvalues₀ j = hM₂.eigenvalues₀ j := by
  subst h12; rfl

private lemma scalar_smul_one_eigenvalues₀ {d : ℕ} (hd : 0 < d) (c : ℝ)
    (hc : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian)
    (i : Fin (Fintype.card (Fin d))) : hc.eigenvalues₀ i = c := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdiag_eq : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ : Fin d ↦ c) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hc_diag : (Matrix.diagonal (fun _ : Fin d ↦ c)).IsHermitian :=
    Matrix.isHermitian_diagonal _
  have h0_le : hc_diag.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ ≤ c :=
    Matrix.eigenvalues₀_zero_diagonal_le (d := fun _ : Fin d ↦ c) (C := c) (fun _ ↦ le_rfl)
  have h_le_last : c ≤ hc_diag.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, by
      rw [Fintype.card_fin]; omega⟩ :=
    Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin d ↦ c) (c := c) (fun _ ↦ le_rfl)
  have heq_0 : hc.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ =
      hc_diag.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ :=
    eigenvalues₀_eq_of_eq hc hc_diag hdiag_eq _
  have heq_last : hc.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, by
        rw [Fintype.card_fin]; omega⟩ =
      hc_diag.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, by
        rw [Fintype.card_fin]; omega⟩ :=
    eigenvalues₀_eq_of_eq hc hc_diag hdiag_eq _
  have h1 : hc.eigenvalues₀ i ≤ hc.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ :=
    hc.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h2 : hc.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hc.eigenvalues₀ i :=
    hc.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.2))
  linarith

/-- Shifting a symmetric matrix by `c I` shifts every ordered eigenvalue by `c`:
`λ_i(A + c I) = λ_i(A) + c`. -/
theorem orderedEigenvalue_add_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (c : ℝ)
    (hAc : (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian) (i : Fin d) :
    orderedEigenvalue hAc i = orderedEigenvalue hA i + c := by
  have hd : 0 < d := i.pos
  let C : Matrix (Fin d) (Fin d) ℝ := c • (1 : Matrix (Fin d) (Fin d) ℝ)
  let Cneg : Matrix (Fin d) (Fin d) ℝ := (-c) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hC : C.IsHermitian := by simp [C]
  have hCneg : Cneg.IsHermitian := by simp [Cneg]
  have hC_eig := scalar_smul_one_eigenvalues₀ hd c hC ⟨0, by rw [Fintype.card_fin]; exact hd⟩
  have hCneg_eig :=
    scalar_smul_one_eigenvalues₀ hd (-c) hCneg ⟨0, by rw [Fintype.card_fin]; exact hd⟩
  let idx : Fin (Fintype.card (Fin d)) := ⟨i.1, by rw [Fintype.card_fin]; exact i.2⟩
  let zidx : Fin (Fintype.card (Fin d)) := ⟨0, by rw [Fintype.card_fin]; exact hd⟩
  have hup := hA.eigenvalues₀_add_le hC (i := idx) (j := zidx) (k := idx) (by simp [zidx])
  have hdn := hAc.eigenvalues₀_add_le hCneg (i := idx) (j := zidx) (k := idx) (by simp [zidx])
  have hA_eq : (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) + Cneg = A := by
    dsimp only [Cneg]; rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  have heig_up : (hA.add hC).eigenvalues₀ idx = hAc.eigenvalues₀ idx :=
    eigenvalues₀_eq_of_eq (hA.add hC) hAc rfl idx
  have heig_dn : (hAc.add hCneg).eigenvalues₀ idx = hA.eigenvalues₀ idx :=
    eigenvalues₀_eq_of_eq (hAc.add hCneg) hA hA_eq idx
  rw [orderedEigenvalue_def, orderedEigenvalue_def]
  change hAc.eigenvalues₀ idx = hA.eigenvalues₀ idx + c
  rw [heig_up, hC_eig] at hup
  rw [heig_dn, hCneg_eig] at hdn
  linarith

/-- Shifting `A` by `c I` preserves the target eigengap `δ = λ_k - λ_{k+1}`. -/
theorem eigengap_add_smul_one {d : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (c : ℝ)
    (hAc : (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian) :
    eigengap k hk1 hkd hAc = eigengap k hk1 hkd hA := by
  rw [eigengap_eq_sub_orderedEigenvalue, eigengap_eq_sub_orderedEigenvalue,
    orderedEigenvalue_add_smul_one hA c hAc, orderedEigenvalue_add_smul_one hA c hAc]
  ring

/-- Shifting `B` by `c I` preserves the spectral spread `ν(B) = λ_1(B) - λ_d(B)`. -/
theorem spectralSpread_add_smul_one {d : ℕ} (hd : 0 < d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsHermitian) (c : ℝ)
    (hBc : (B + c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian) :
    spectralSpread hd hBc = spectralSpread hd hB := by
  rw [spectralSpread_eq_sub_orderedEigenvalue, spectralSpread_eq_sub_orderedEigenvalue,
    orderedEigenvalue_add_smul_one hB c hBc, orderedEigenvalue_add_smul_one hB c hBc]
  ring

/-- Componentwise shifts `A_i ↦ A_i + c_i I` preserve `avgSpectralSpread`. -/
theorem avgSpectralSpread_add_smul_one {d n : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian) (c : Fin n → ℝ)
    (hA_shift : ∀ i : Fin n, (A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian) :
    avgSpectralSpread hd hA_shift = avgSpectralSpread hd hA_comp := by
  rw [avgSpectralSpread_def, avgSpectralSpread_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ spectralSpread_add_smul_one hd (hA_comp i) (c i) (hA_shift i)

/-- Averaging `A_i + c_i I` shifts `avgMatrix A_comp` by `c_avg I`. -/
theorem avgMatrix_add_smul_one {d n : ℕ} (A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (c : Fin n → ℝ) :
    avgMatrix (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      avgMatrix A_comp + (((n : ℝ)⁻¹) * ∑ i : Fin n, c i) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [avgMatrix_def, avgMatrix_def, Finset.sum_add_distrib, smul_add, ← Finset.sum_smul,
    smul_smul]

/-- Shifting components `A_i ↦ A_i + c_i I` leaves the objective gap `F(W) - F*` invariant for
every `W ∈ St(d, k)`. -/
theorem totalObj_sub_optObjValue_add_smul_one {d k n : ℕ} (hkd : k ≤ d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian) (c : Fin n → ℝ)
    (hA_shift : (avgMatrix (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ))).IsHermitian)
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    totalObj (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)) W -
        optObjValue k hkd hA_shift =
      totalObj A_comp W - optObjValue k hkd hA := by
  let c_avg : ℝ := ((n : ℝ)⁻¹) * ∑ i : Fin n, c i
  have havg_eq : avgMatrix (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      avgMatrix A_comp + c_avg • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    avgMatrix_add_smul_one A_comp c
  have hAc : (avgMatrix A_comp + c_avg • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    havg_eq ▸ hA_shift
  have hobj : totalObj (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)) W =
      totalObj A_comp W - (k : ℝ) * c_avg := by
    rw [totalObj_def, totalObj_def, havg_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Matrix.isOrthonormalCols_iff.mp hW, Matrix.trace_one, Fintype.card_fin]
    ring
  have hopt : optObjValue k hkd hA_shift = optObjValue k hkd hA - (k : ℝ) * c_avg := by
    rw [optObjValue_eq_neg_sum_orderedEigenvalue, optObjValue_eq_neg_sum_orderedEigenvalue]
    have hsum : ∑ i : Fin k, orderedEigenvalue hA_shift ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ =
        ∑ i : Fin k, (orderedEigenvalue hA ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩ + c_avg) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig := orderedEigenvalue_add_smul_one hA c_avg hAc
        ⟨i.1, Nat.lt_of_lt_of_le i.2 hkd⟩
      simpa only [havg_eq] using heig
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hobj, hopt]; ring

/-- Componentwise shifts `A_i ↦ A_i + c_i I` preserve the set of global minimizers on `St(d, k)`. -/
theorem isMin_totalObj_add_smul_one_iff {d k n : ℕ} (hkd : k ≤ d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : (avgMatrix A_comp).IsHermitian) (c : Fin n → ℝ)
    (hA_shift : (avgMatrix (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ))).IsHermitian)
    {W_star : Matrix (Fin d) (Fin k) ℝ}
    (hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    totalObj (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)) W_star =
        optObjValue k hkd hA_shift ↔
      totalObj A_comp W_star = optObjValue k hkd hA := by
  have hgap := totalObj_sub_optObjValue_add_smul_one hkd hA c hA_shift hW_star
  constructor <;> intro h <;> linarith

/-- **Trajectory invariance under componentwise spectral shifts `A_i ↦ A_i + c_i I`**
(Section 3.4): for `0 < η < 1 / ν_avg`, two GRASSIA trajectories driven by `A_comp` and
`fun i ↦ A_comp i + c i • 1` with the same initial point `W^0` and stalenesses `τ_i(t)` produce
identical iterates `W^t`, aggregated directions `G^t`, and cached gradients `G_i^t` for all
`t ≥ 0`. -/
theorem grassia_trajectory_shift_invariant {d k n τ : ℕ} (hd : 0 < d)
    {A_comp : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_comp : ∀ i : Fin n, (A_comp i).IsHermitian)
    (c : Fin n → ℝ) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1 / avgSpectralSpread hd hA_comp)
    (traj₁ : GrassiaTrajectory d k n A_comp η τ)
    (traj₂ : GrassiaTrajectory d k n (fun i ↦ A_comp i + c i • (1 : Matrix (Fin d) (Fin d) ℝ)) η τ)
    (hinit : traj₁.W 0 = traj₂.W 0)
    (hstal : ∀ (t : ℕ) (i : Fin n), traj₁.staleness t i = traj₂.staleness t i) :
    (∀ t : ℕ, traj₁.W t = traj₂.W t) ∧
    (∀ t : ℕ, traj₁.G t = traj₂.G t) ∧
    (∀ (t : ℕ) (i : Fin n), traj₁.cacheG t i = traj₂.cacheG t i) := by
  have hW_mem : ∀ m : ℕ, traj₁.W m ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) :=
    traj₁.mem_stiefelMatrixSet hd hA_comp hη_pos hη_lt
  have hW_eq : ∀ t : ℕ, traj₁.W t = traj₂.W t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => exact hinit
      | succ t =>
        have hWt : traj₁.W t = traj₂.W t := ih t (Nat.lt_succ_self t)
        have hGt : traj₁.G t = traj₂.G t := by
          rw [traj₁.agg_eq t, traj₂.agg_eq t]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [traj₁.cache_eq t i, traj₂.cache_eq t i, hstal t i]
          have hst_le : t - traj₂.staleness t i < t + 1 :=
            Nat.lt_succ_of_le (Nat.sub_le t _)
          rw [← ih (t - traj₂.staleness t i) hst_le]
          exact (compRiemGrad_add_smul_one (A_comp i) (c i)
            (hW_mem (t - traj₂.staleness t i))).symm
        rw [traj₁.step_W t, traj₂.step_W t, hWt, hGt]
  have hcache_eq : ∀ (t : ℕ) (i : Fin n), traj₁.cacheG t i = traj₂.cacheG t i := by
    intro t i
    rw [traj₁.cache_eq t i, traj₂.cache_eq t i, hstal t i, ← hW_eq (t - traj₂.staleness t i)]
    exact (compRiemGrad_add_smul_one (A_comp i) (c i)
      (hW_mem (t - traj₂.staleness t i))).symm
  have hG_eq : ∀ t : ℕ, traj₁.G t = traj₂.G t := fun t ↦ by
    rw [traj₁.agg_eq t, traj₂.agg_eq t]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hcache_eq t i
  exact ⟨hW_eq, hG_eq, hcache_eq⟩

/-- **Non-vacuous joint witness (`d = 2`, `k = 1`, `n = 1`, `τ = 0`)**:
verifies that all standing and local hypotheses of `lyapunov_basin_invariance`,
`broad_basin_linear_convergence`, and `sharper_local_linear_convergence` (`1 ≤ k < d`, `δ > 0`,
`W* ∈ St(d, k)` with `F(W*) = F*`, `0 < η ≤ η_loc`, `dist_Gr(W^0, W*) ≤ ζ`, `F(W^0) - F* ≤ 4 δ / 9`)
are jointly satisfied by a concrete non-degenerate synchronous trajectory starting at the leading
eigenvector `W^0 = W*` of `A_0 = diag(2, 0)`. -/
theorem grassia_nonvacuous_witness_fin2_fin1 :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let A_comp : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A₀
    ∃ (W_star : Matrix (Fin 2) (Fin 1) ℝ)
      (hA_comp : ∀ i : Fin 1, (A_comp i).IsHermitian)
      (η : ℝ)
      (traj : GrassiaTrajectory 2 1 1 A_comp η 0),
      0 < eigengap 1 (le_refl 1) (by omega : 1 < 2) (isHermitian_avgMatrix hA_comp) ∧
      W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      totalObj A_comp W_star =
        optObjValue 1 (by omega : 1 ≤ 2) (isHermitian_avgMatrix hA_comp) ∧
      0 < η ∧
      η ≤ etaLoc (spectralSpread (by omega : 0 < 2) (isHermitian_avgMatrix hA_comp))
        (avgSpectralSpread (by omega : 0 < 2) hA_comp)
        (eigengap 1 (le_refl 1) (by omega : 1 < 2) (isHermitian_avgMatrix hA_comp)) 1 0 ∧
      traj.W 0 = W_star ∧
      Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ Real.pi / (3 * Real.sqrt 2) ∧
      totalObj A_comp (traj.W 0) -
        optObjValue 1 (by omega : 1 ≤ 2) (isHermitian_avgMatrix hA_comp) ≤
        4 * eigengap 1 (le_refl 1) (by omega : 1 < 2) (isHermitian_avgMatrix hA_comp) / 9 := by
  intro A₀ A_comp
  have hA₀ : A₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  have hA_comp : ∀ i : Fin 1, (A_comp i).IsHermitian := fun _ ↦ hA₀
  let hA := isHermitian_avgMatrix hA_comp
  have havg_eq : avgMatrix A_comp = A₀ := by
    rw [avgMatrix_def]
    simp [A_comp]
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hA
  let W_star : Matrix (Fin 2) (Fin 1) ℝ := leadingEigenspaceBasis 1 (by omega : 1 ≤ 2) U
  have hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) :=
    leadingEigenspaceBasis_mem_stiefelMatrixSet (by omega : 1 ≤ 2)
      ((isOrderedEigenbasis_iff _ _ _).mp hU).1
  have hmin : totalObj A_comp W_star = optObjValue 1 (by omega : 1 ≤ 2) hA :=
    totalObj_leadingEigenspaceBasis (by omega : 1 ≤ 2) hU
  rcases (isOrderedEigenbasis_iff _ _ _).mp hU with ⟨hUtU, _, hA_eq⟩
  let eig₀ : ℝ := orderedEigenvalue hA ⟨0, by omega⟩
  let eig₁ : ℝ := orderedEigenvalue hA ⟨1, by omega⟩
  have htr1 : eig₀ + eig₁ = 2 := by
    have htr_lhs : (avgMatrix A_comp).trace = 2 := by
      rw [havg_eq, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    have htr_rhs : (avgMatrix A_comp).trace = eig₀ + eig₁ := by
      conv_lhs => rw [hA_eq]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_two]
      rfl
    linarith
  have htr2 : eig₀ ^ 2 + eig₁ ^ 2 = 4 := by
    have hsq_lhs : (avgMatrix A_comp * avgMatrix A_comp).trace = 4 := by
      rw [havg_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    have hsq_rhs : (avgMatrix A_comp * avgMatrix A_comp).trace = eig₀ ^ 2 + eig₁ ^ 2 := by
      have hmul :
          avgMatrix A_comp * avgMatrix A_comp =
            U * Matrix.diagonal (fun i : Fin 2 ↦ orderedEigenvalue hA i ^ 2) * Uᵀ := by
        conv_lhs => rw [hA_eq]
        calc
          (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ) *
            (U * Matrix.diagonal (orderedEigenvalue hA) * Uᵀ)
              = U * (Matrix.diagonal (orderedEigenvalue hA) * (Uᵀ * U) *
                  Matrix.diagonal (orderedEigenvalue hA)) * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (orderedEigenvalue hA) *
                  Matrix.diagonal (orderedEigenvalue hA)) * Uᵀ := by
                rw [hUtU, Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i : Fin 2 ↦ orderedEigenvalue hA i ^ 2) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i j; simp [sq]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_two]
      rfl
    linarith
  have hanti : eig₁ ≤ eig₀ := orderedEigenvalue_antitone hA (show (0 : Fin 2) ≤ 1 by omega)
  have heig0 : eig₀ = 2 := by nlinarith
  have heig1 : eig₁ = 0 := by nlinarith
  have hδ_eq : eigengap 1 (le_refl 1) (by omega : 1 < 2) hA = 2 := by
    rw [eigengap_eq_sub_orderedEigenvalue]
    change eig₀ - eig₁ = 2
    rw [heig0, heig1]; norm_num
  have hδ : 0 < eigengap 1 (le_refl 1) (by omega : 1 < 2) hA := by rw [hδ_eq]; norm_num
  have hν_eq : spectralSpread (by omega : 0 < 2) hA = 2 := by
    rw [spectralSpread_eq_sub_orderedEigenvalue]
    change eig₀ - eig₁ = 2
    rw [heig0, heig1]; norm_num
  have hν_avg_eq : avgSpectralSpread (by omega : 0 < 2) hA_comp = 2 := by
    rw [avgSpectralSpread_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, inv_one,
      one_mul]
    have h0 : spectralSpread (by omega : 0 < 2) (hA_comp 0) =
        spectralSpread (by omega : 0 < 2) hA := by
      have heqA : A_comp 0 = avgMatrix A_comp := havg_eq.symm
      simp only [heqA]
    rw [h0, hν_eq]
  let η := etaLoc (spectralSpread (by omega : 0 < 2) hA)
    (avgSpectralSpread (by omega : 0 < 2) hA_comp)
    (eigengap 1 (le_refl 1) (by omega : 1 < 2) hA) 1 0
  have hη_pos : 0 < η := by
    dsimp only [η]
    rw [etaLoc_def, etaZero_def, hν_eq, hν_avg_eq, hδ_eq]
    have hcpo : 0 < cPo 1 := (two_le_cPo 1).trans_lt' zero_lt_two
    positivity
  obtain ⟨traj, htraj0⟩ := exists_synchronous_grassiaTrajectory A_comp η hW_star
  refine ⟨W_star, hA_comp, η, traj, hδ, hW_star, hmin, hη_pos, le_rfl, htraj0, ?_, ?_⟩
  · rw [htraj0, Matrix.grassmannGeodesicDist_self_of_mem_stiefelMatrixSet hW_star]
    positivity
  · rw [htraj0, hmin, sub_self]
    positivity

private lemma orderedEigenvalue_diag2 {a : ℝ} (ha : 0 ≤ a)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM_eq : M = Matrix.diagonal ![a, 0])
    (hM : M.IsHermitian) :
    orderedEigenvalue hM 0 = a ∧ orderedEigenvalue hM 1 = 0 := by
  obtain ⟨U, hU⟩ := exists_isOrderedEigenbasis hM
  rcases (isOrderedEigenbasis_iff _ _ _).mp hU with ⟨hUtU, _, hM_diag⟩
  let eig₀ : ℝ := orderedEigenvalue hM ⟨0, by omega⟩
  let eig₁ : ℝ := orderedEigenvalue hM ⟨1, by omega⟩
  have htr1 : eig₀ + eig₁ = a := by
    have htr_lhs : M.trace = a := by
      rw [hM_eq, Matrix.trace_diagonal, Fin.sum_univ_two]; simp
    have htr_rhs : M.trace = eig₀ + eig₁ := by
      conv_lhs => rw [hM_diag]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_two]
      rfl
    linarith
  have htr2 : eig₀ ^ 2 + eig₁ ^ 2 = a ^ 2 := by
    have hsq_lhs : (M * M).trace = a ^ 2 := by
      rw [hM_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp [sq]
    have hsq_rhs : (M * M).trace = eig₀ ^ 2 + eig₁ ^ 2 := by
      have hmul :
          M * M = U * Matrix.diagonal (fun i : Fin 2 ↦ orderedEigenvalue hM i ^ 2) * Uᵀ := by
        conv_lhs => rw [hM_diag]
        calc
          (U * Matrix.diagonal (orderedEigenvalue hM) * Uᵀ) *
            (U * Matrix.diagonal (orderedEigenvalue hM) * Uᵀ)
              = U * (Matrix.diagonal (orderedEigenvalue hM) * (Uᵀ * U) *
                  Matrix.diagonal (orderedEigenvalue hM)) * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (orderedEigenvalue hM) *
                  Matrix.diagonal (orderedEigenvalue hM)) * Uᵀ := by
                rw [hUtU, Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i : Fin 2 ↦ orderedEigenvalue hM i ^ 2) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i j; simp [sq]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_two]
      rfl
    linarith
  have hanti : eig₁ ≤ eig₀ := orderedEigenvalue_antitone hM (show (0 : Fin 2) ≤ 1 by omega)
  have hdiff_sq : (eig₀ - eig₁) ^ 2 = a ^ 2 := by nlinarith
  have hdiff : eig₀ - eig₁ = a := (sq_eq_sq₀ (by linarith) ha).mp hdiff_sq
  exact ⟨by change eig₀ = a; linarith, by change eig₁ = 0; linarith⟩

private noncomputable def asyncFin2W (A_comp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ)
    (W₀ : Matrix (Fin 2) (Fin 1) ℝ) (stal : ℕ → Fin 2 → ℕ) :
    ℕ → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => W₀
  | t + 1 => Matrix.stiefelPolarFactor
      (asyncFin2W A_comp η W₀ stal t - η • (((2 : ℝ)⁻¹) • ∑ i : Fin 2,
        compRiemGrad (A_comp i) (asyncFin2W A_comp η W₀ stal (t - stal t i))))
termination_by t => t
decreasing_by all_goals omega

/-- **Non-vacuous asynchronous non-stationary joint witness
(`d = 2`, `k = 1`, `n = 2`, `τ = 1`)**:
constructs an explicit heterogeneous finite-sum problem `A_comp 0 = diag(6, 0)`,
`A_comp 1 = diag(2, 0)` (with average `diag(4, 0)`, `δ = ν = ν_avg = 4`), an alternating
asynchronous refresh schedule (`S_{t+1} = {0}` or `{1}`, `τ = 1`), and a non-optimal initial
point `W^0` at angle `π / 6` from `W*` satisfying EVERY standing and local hypothesis of
`lyapunov_basin_invariance`, `broad_basin_linear_convergence`, `concrete_stepsize_convergence`, and
`sharper_local_linear_convergence`, while exhibiting `traj.W 0 ≠ W*`, `traj.W 1 ≠ traj.W 0`,
`traj.staleness 1 1 = 1`, and `traj.refreshed 1 = {0}`. -/
theorem grassia_async_nonstationary_witness_fin2_fin2 :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6, 0]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let A_comp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then A₀ else A₁
    ∃ (W_star : Matrix (Fin 2) (Fin 1) ℝ)
      (hA_comp : ∀ i : Fin 2, (A_comp i).IsHermitian)
      (η : ℝ)
      (traj : GrassiaTrajectory 2 1 2 A_comp η 1),
      let hA := isHermitian_avgMatrix hA_comp
      let δ := eigengap 1 (le_refl 1) (by omega : 1 < 2) hA
      let ν := spectralSpread (by omega : 0 < 2) hA
      let ν_avg := avgSpectralSpread (by omega : 0 < 2) hA_comp
      A_comp 0 ≠ A_comp 1 ∧
      0 < δ ∧
      W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      totalObj A_comp W_star = optObjValue 1 (by omega : 1 ≤ 2) hA ∧
      0 < η ∧
      η ≤ etaZero ν ν_avg 1 ∧
      η ≤ 1 / (4 * ν_avg * cPo 1 * Real.sqrt 1) ∧
      η ≤ 1 / (24 * ν_avg * ((1 : ℕ) + 1)) ∧
      η ≤ 1 / (4 * δ * Real.cos (Real.pi / 3) ^ 2 * ((1 : ℕ) + 1)) ∧
      η ≤ etaLoc ν ν_avg δ 1 1 ∧
      AdmissibleEtaComp ν ν_avg δ 1 1 (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) η ∧
      Matrix.grassmannGeodesicDist (traj.W 0) W_star ≤ Real.pi / (3 * Real.sqrt 2) ∧
      totalObj A_comp (traj.W 0) - optObjValue 1 (by omega : 1 ≤ 2) hA ≤ 4 * δ / 9 ∧
      traj.W 0 ≠ W_star ∧
      traj.W 1 ≠ traj.W 0 ∧
      traj.staleness 1 1 = 1 ∧
      traj.refreshed 1 = ({0} : Finset (Fin 2)) := by
  intro A₀ A₁ A_comp
  have hA₀ : A₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  have hA₁ : A₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  have hA_comp : ∀ i : Fin 2, (A_comp i).IsHermitian := fun i ↦ by
    fin_cases i
    · exact hA₀
    · exact hA₁
  have hA_ne : A_comp 0 ≠ A_comp 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A_comp, A₀, A₁] at h00
  let hA := isHermitian_avgMatrix hA_comp
  have havg_eq : avgMatrix A_comp = Matrix.diagonal ![4, 0] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [avgMatrix_def, A_comp, A₀, A₁, Fin.sum_univ_two]; norm_num
  have havg_eig := orderedEigenvalue_diag2 (by norm_num : (0 : ℝ) ≤ 4) havg_eq hA
  have h0_eig := orderedEigenvalue_diag2 (by norm_num : (0 : ℝ) ≤ 6)
    (show A_comp 0 = Matrix.diagonal ![6, 0] from rfl) (hA_comp 0)
  have h1_eig := orderedEigenvalue_diag2 (by norm_num : (0 : ℝ) ≤ 2)
    (show A_comp 1 = Matrix.diagonal ![2, 0] from rfl) (hA_comp 1)
  have hδ_eq : eigengap 1 (le_refl 1) (by omega : 1 < 2) hA = 4 := by
    rw [eigengap_eq_sub_orderedEigenvalue]
    change orderedEigenvalue hA 0 - orderedEigenvalue hA 1 = 4
    rw [havg_eig.1, havg_eig.2]; norm_num
  have hδ : 0 < eigengap 1 (le_refl 1) (by omega : 1 < 2) hA := by rw [hδ_eq]; norm_num
  have hν_eq : spectralSpread (by omega : 0 < 2) hA = 4 := by
    rw [spectralSpread_eq_sub_orderedEigenvalue]
    change orderedEigenvalue hA 0 - orderedEigenvalue hA 1 = 4
    rw [havg_eig.1, havg_eig.2]; norm_num
  have hν0_eq : spectralSpread (by omega : 0 < 2) (hA_comp 0) = 6 := by
    rw [spectralSpread_eq_sub_orderedEigenvalue]
    change orderedEigenvalue (hA_comp 0) 0 - orderedEigenvalue (hA_comp 0) 1 = 6
    rw [h0_eig.1, h0_eig.2]; norm_num
  have hν1_eq : spectralSpread (by omega : 0 < 2) (hA_comp 1) = 2 := by
    rw [spectralSpread_eq_sub_orderedEigenvalue]
    change orderedEigenvalue (hA_comp 1) 0 - orderedEigenvalue (hA_comp 1) 1 = 2
    rw [h1_eig.1, h1_eig.2]; norm_num
  have hν_avg_eq : avgSpectralSpread (by omega : 0 < 2) hA_comp = 4 := by
    rw [avgSpectralSpread_def, Fin.sum_univ_two, hν0_eq, hν1_eq]; norm_num
  have hopt_val : optObjValue 1 (by omega : 1 ≤ 2) hA = -4 := by
    rw [optObjValue_eq_neg_sum_orderedEigenvalue, Fin.sum_univ_one]
    exact congrArg Neg.neg havg_eig.1
  let W_star : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hW_star : W_star ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [W_star, Matrix.mul_apply, Fin.sum_univ_two]
  have hmin : totalObj A_comp W_star = optObjValue 1 (by omega : 1 ≤ 2) hA := by
    rw [hopt_val, totalObj_def, havg_eq, Matrix.trace]
    simp [W_star, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![Real.sqrt 3 / 2], ![1 / 2]]
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hW₀ : W₀ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    suffices Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + 2⁻¹ * 2⁻¹ = 1 by
      simpa [W₀, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have hW₀_ne : W₀ ≠ W_star := by
    intro h
    have h10 := congrFun (congrFun h 1) 0
    simp [W₀, W_star] at h10
  have hdist0 : Matrix.grassmannGeodesicDist W₀ W_star ≤ Real.pi / (3 * Real.sqrt 2) := by
    have hsv0 : (W₀ᵀ * W_star).singularValue 0 = Real.sqrt 3 / 2 := by
      have hprod : W₀ᵀ * W_star = Matrix.diagonal (fun _ : Fin 1 ↦ Real.sqrt 3 / 2) := by
        ext i j; fin_cases i; fin_cases j
        simp [W₀, W_star, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hprod]
      simpa using Matrix.singularValue_diagonal_of_antitone
        (fun _ ↦ by positivity : ∀ _ : Fin 1, 0 ≤ Real.sqrt 3 / 2)
        (fun _ _ _ ↦ le_rfl) ⟨0, Nat.one_pos⟩
    have hang : Matrix.principalAngle W₀ W_star 0 = Real.pi / 6 := by
      rw [Matrix.principalAngle_def, hsv0, ← Real.cos_pi_div_six]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hdist_eq : Matrix.grassmannGeodesicDist W₀ W_star = Real.pi / 6 := by
      rw [Matrix.grassmannGeodesicDist_def, Matrix.grassmannGeodesicDistSq_fin, Fin.sum_univ_one]
      change Real.sqrt (Matrix.principalAngle W₀ W_star 0 ^ 2) = Real.pi / 6
      rw [hang, Real.sqrt_sq (by linarith [Real.pi_pos])]
    rw [hdist_eq]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_pos]
  have hgap0 : totalObj A_comp W₀ - optObjValue 1 (by omega : 1 ≤ 2) hA ≤
      4 * eigengap 1 (le_refl 1) (by omega : 1 < 2) hA / 9 := by
    have hobj0 : totalObj A_comp W₀ = -3 := by
      rw [totalObj_def, havg_eq, Matrix.trace]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      suffices Real.sqrt 3 / 2 * 4 * (Real.sqrt 3 / 2) = 3 by
        simpa [W₀, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
      linarith
    rw [hobj0, hopt_val, hδ_eq]
    norm_num
  let δ := eigengap 1 (le_refl 1) (by omega : 1 < 2) hA
  let ν := spectralSpread (by omega : 0 < 2) hA
  let ν_avg := avgSpectralSpread (by omega : 0 < 2) hA_comp
  let η := min (etaLoc ν ν_avg δ 1 1)
    (min (1 / (4 * ν_avg * cPo 1 * Real.sqrt 1))
      (etaCompPos ν ν_avg δ 1 1 (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3)))
  have hcpo : 0 < cPo 1 := (two_le_cPo 1).trans_lt' zero_lt_two
  have hB_pos : 0 < basinB 1 (Real.pi / 3) := by
    rw [basinB_def]; have := Real.pi_pos; positivity
  have hA_bas_pos : 0 < basinA δ (Real.pi / 3) := by
    rw [basinA_def]
    have htan : 0 < Real.tan (Real.pi / 3) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have := Real.pi_pos
    positivity
  have hR_pos : 0 < basinR ν (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) := by
    dsimp only [ν]
    rw [basinR_def, hν_eq]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum : (Real.pi / 3) ^ 2 - (Real.pi / (3 * Real.sqrt 2)) ^ 2 = Real.pi ^ 2 / 18 := by
      calc (Real.pi / 3) ^ 2 - (Real.pi / (3 * Real.sqrt 2)) ^ 2
          = Real.pi ^ 2 / 9 - Real.pi ^ 2 / (9 * Real.sqrt 2 ^ 2) := by ring
        _ = Real.pi ^ 2 / 18 := by rw [hsq2]; ring
    rw [hnum]; positivity
  have hη_pos : 0 < η := by
    dsimp only [η, ν, ν_avg, δ]
    dsimp only [δ] at hA_bas_pos
    dsimp only [ν] at hR_pos
    rw [hδ_eq] at hA_bas_pos
    rw [hν_eq] at hR_pos
    rw [etaLoc_def, etaZero_def, etaCompPos_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      hν_eq, hν_avg_eq, hδ_eq]
    positivity
  have hη_loc : η ≤ etaLoc ν ν_avg δ 1 1 := min_le_left _ _
  have hη_zero : η ≤ etaZero ν ν_avg 1 := hη_loc.trans (by rw [etaLoc_def]; exact min_le_left _ _)
  have hη_cpo : η ≤ 1 / (4 * ν_avg * cPo 1 * Real.sqrt 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hη_tau : η ≤ 1 / (24 * ν_avg * ((1 : ℕ) + 1)) :=
    hη_loc.trans (by rw [etaLoc_def]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hη_pl : η ≤ 1 / (4 * δ * Real.cos (Real.pi / 3) ^ 2 * ((1 : ℕ) + 1)) := by
    have hcos : 4 * δ * Real.cos (Real.pi / 3) ^ 2 * ((1 : ℕ) + 1) = δ * ((1 : ℕ) + 1) := by
      rw [Real.cos_pi_div_three]; ring
    rw [hcos]
    exact hη_loc.trans (by rw [etaLoc_def]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hη_comp : AdmissibleEtaComp ν ν_avg δ 1 1 (Real.pi / (3 * Real.sqrt 2)) (Real.pi / 3) η :=
    Or.inr ((min_le_right _ _).trans (min_le_right _ _))
  let S : ℕ → Finset (Fin 2) := fun t ↦ if t % 2 = 1 then {0} else {1}
  let stal : ℕ → Fin 2 → ℕ :=
    Nat.rec (fun _ ↦ 0) (fun s prev j ↦ if j ∈ S (s + 1) then 0 else prev j + 1)
  have hstal_form : ∀ t : ℕ,
      (t = 0 → stal t 0 = 0 ∧ stal t 1 = 0) ∧
      (0 < t → t % 2 = 1 → stal t 0 = 0 ∧ stal t 1 = 1) ∧
      (0 < t → t % 2 = 0 → stal t 0 = 1 ∧ stal t 1 = 0) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by omega, fun h ↦ by omega⟩
    | succ s ih =>
      refine ⟨fun h ↦ by omega, fun _ hs1 ↦ ?_, fun _ hs0 ↦ ?_⟩
      · have hs_even : s % 2 = 0 := by omega
        have hS1 : S (s + 1) = {0} := by simp [S, hs1]
        have hprev : stal s 1 = 0 := by
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · exact (ih.1 rfl).2
          · exact (ih.2.2 hs_pos hs_even).2
        change (if (0 : Fin 2) ∈ S (s + 1) then 0 else stal s 0 + 1) = 0 ∧
          (if (1 : Fin 2) ∈ S (s + 1) then 0 else stal s 1 + 1) = 1
        simp [hS1, hprev]
      · have hs_pos : 0 < s := by omega
        have hs_odd : s % 2 = 1 := by omega
        have hS1 : S (s + 1) = {1} := by simp [S, hs0]
        have hprev : stal s 0 = 0 := (ih.2.1 hs_pos hs_odd).1
        change (if (0 : Fin 2) ∈ S (s + 1) then 0 else stal s 0 + 1) = 1 ∧
          (if (1 : Fin 2) ∈ S (s + 1) then 0 else stal s 1 + 1) = 0
        simp [hS1, hprev]
  have hstal_time : ∀ (t : ℕ) (i : Fin 2), stal t i ≤ t := fun t i ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · fin_cases i <;> simp [(hstal_form 0).1 rfl]
    · rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1 <;> fin_cases i
      · simp [(hstal_form t).2.2 ht_pos ht0]; omega
      · simp [(hstal_form t).2.2 ht_pos ht0]
      · simp [(hstal_form t).2.1 ht_pos ht1]
      · simp [(hstal_form t).2.1 ht_pos ht1]; omega
  have hstal_tau : ∀ (t : ℕ) (i : Fin 2), stal t i ≤ 1 := fun t i ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · fin_cases i <;> simp [(hstal_form 0).1 rfl]
    · rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1 <;> fin_cases i
      · simp [(hstal_form t).2.2 ht_pos ht0]
      · simp [(hstal_form t).2.2 ht_pos ht0]
      · simp [(hstal_form t).2.1 ht_pos ht1]
      · simp [(hstal_form t).2.1 ht_pos ht1]
  let W_seq := asyncFin2W A_comp η W₀ stal
  have hW0_seq : W_seq 0 = W₀ := by simp [W_seq, asyncFin2W]
  let cache : ℕ → Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun t i ↦
    compRiemGrad (A_comp i) (W_seq (t - stal t i))
  let G_seq : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ ((2 : ℝ)⁻¹) • ∑ i : Fin 2, cache t i
  let traj : GrassiaTrajectory 2 1 2 A_comp η 1 := {
    W := W_seq
    G := G_seq
    cacheG := cache
    staleness := stal
    refreshed := S
    init_mem := hW0_seq.symm ▸ hW₀
    init_cache := fun i ↦ by simp [cache, stal, W_seq, asyncFin2W]
    init_staleness := fun i ↦ rfl
    agg_eq := fun t ↦ by simp [G_seq]
    step_W := fun t ↦ by simp [W_seq, G_seq, cache, asyncFin2W]
    refreshed_nonempty := fun t ↦ by
      dsimp only [S]; split_ifs <;> simp
    staleness_le_time := hstal_time
    staleness_le_tau := hstal_tau
    cache_eq := fun t i ↦ rfl
    staleness_unrefreshed := fun t i hi ↦ by
      change (if i ∈ S (t + 1) then 0 else stal t i + 1) = stal t i + 1
      simp [hi]
  }
  have hW0_eq : traj.W 0 = W₀ := hW0_seq
  have hW1_ne : traj.W 1 ≠ traj.W 0 := by
    have hG0_eq : traj.G 0 = totalRiemGrad A_comp W₀ := by
      rw [traj.agg_eq 0, totalRiemGrad_eq_avg]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [traj.init_cache i, hW0_eq]
    have hG0_norm : Matrix.spectralNorm (traj.G 0) ≤ ν := by
      rw [hG0_eq]; exact totalRiemGrad_spectralNorm_le (by omega) hA hW₀
    have hη_lt_inv : η < 1 / ν_avg := (eta_half_lt_inv hη_pos
      (hη_zero.trans (by rw [etaZero_def]; exact min_le_left _ _))).2
    have hην_lt : η * ν < 1 := by
      have hν_eq_avg : ν = ν_avg := by dsimp only [ν, ν_avg]; rw [hν_eq, hν_avg_eq]
      rw [hν_eq_avg]
      exact (lt_div_iff₀ (by dsimp only [ν_avg]; rw [hν_avg_eq]; norm_num)).mp hη_lt_inv
    have hηG : η * Matrix.spectralNorm (traj.G 0) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hG0_norm hη_pos.le) hην_lt
    obtain ⟨_, _, _, hunit_H, _, _, _, haffine⟩ := polar_step_injective hW₀ hη_pos hηG
    intro h_eq
    have hW1_polar : traj.W 1 = Matrix.stiefelPolarFactor (W₀ - η • traj.G 0) := by
      rw [traj.step_W 0, hW0_eq]
    rw [h_eq, hW0_eq] at hW1_polar
    rw [← hW1_polar, Matrix.isOrthonormalCols_iff.mp hW₀, inv_one, Matrix.mul_one, sub_self]
      at haffine
    have hdet_H : IsUnit (1 - η • (W₀ᵀ * traj.G 0)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit_H
    have hproj0 : -(η • grassmannTangentProj W₀ (traj.G 0)) = 0 := by
      calc
        -(η • grassmannTangentProj W₀ (traj.G 0))
            = (-(η • grassmannTangentProj W₀ (traj.G 0))) *
                ((1 - η • (W₀ᵀ * traj.G 0))⁻¹ * (1 - η • (W₀ᵀ * traj.G 0))) := by
              rw [Matrix.nonsing_inv_mul _ hdet_H, Matrix.mul_one]
        _ = (-(η • grassmannTangentProj W₀ (traj.G 0)) * (1 - η • (W₀ᵀ * traj.G 0))⁻¹) *
              (1 - η • (W₀ᵀ * traj.G 0)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← haffine, Matrix.zero_mul]
    have hhoriz : grassmannTangentProj W₀ (traj.G 0) = traj.G 0 := by
      rw [grassmannTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hG0_eq,
        transpose_mul_totalRiemGrad A_comp hW₀, Matrix.mul_zero, sub_zero]
    rw [hhoriz, hG0_eq] at hproj0
    have hgrad0 : totalRiemGrad A_comp W₀ = 0 := by
      have h0 : η • totalRiemGrad A_comp W₀ = 0 := neg_eq_zero.mp hproj0
      exact (smul_eq_zero.mp h0).resolve_left hη_pos.ne'
    have hentry := congrFun (congrFun hgrad0 1) 0
    simp only [totalRiemGrad_def, havg_eq, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, Matrix.zero_apply, W₀] at hentry
    norm_num at hentry
  have hstal11 : traj.staleness 1 1 = 1 := (hstal_form 1).2.1 Nat.one_pos rfl |>.2
  have href1 : traj.refreshed 1 = ({0} : Finset (Fin 2)) := by
    change S 1 = {0}; simp [S]
  refine ⟨W_star, hA_comp, η, traj, hA_ne, hδ, hW_star, hmin, hη_pos, hη_zero, hη_cpo, hη_tau,
    hη_pl, hη_loc, hη_comp, ?_, ?_, ?_, hW1_ne, hstal11, href1⟩
  · simpa only [hW0_eq] using hdist0
  · simpa only [hW0_eq] using hgap0
  · simpa only [hW0_eq] using hW₀_ne

end ShiftInvarianceAndWitness

end

end Papers.arxiv_2608_04406
