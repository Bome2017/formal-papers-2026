module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2601_10409.UnitaryRecurrence

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# General Unitary Channels, Operator-Norm Equivalence, and Hamiltonian Evolution

This module completes Section II of the Supplemental Material ("Recurrence for dynamics in the
space of unitary channels", `PRL_supplement.tex:35-133`) of Marcin Kotowski and Michał Oszmaniec,
*"Tight bounds on recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`) on canonical
CPTP quantum channels `QuantumChannelSpace d` equipped with the Kitaev–Watrous diamond norm
`channelDiamondNorm`, for arbitrary unitary operators `U, V : Matrix.unitaryGroup (Fin d) ℂ` and
arbitrary Hermitian Hamiltonians `H : Matrix (Fin d) (Fin d) ℂ`, under standard Lean axioms:

1. **Bipartite action & ancilla-stabilized diamond distance**: `ancillaMatrixAct` (`M ⊗ I`),
   `matrixUnitaryDiamondDist`, and `matrixUnitaryPureDiamondDist`.
2. **General-unitary projective operator-norm distance**:
   `matrixUnitaryProjDist U V = ⨅ φ : ℝ, ‖U - e^{iφ} V‖_∞`, attainment on `[0, 2π)`, metric and
   unitary-invariance laws, and diagonal specialization
   `matrixUnitaryProjDist_diagonalUnitaryGroup`.
3. **Unitary diagonalization, variational diamond-norm identity & `eq:equivDISTANCE`**: spectral
   decomposition `exists_unitary_conj_diagonalUnitaryGroup` via
   `LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal`, exact equality of
   `channelDiamondNorm` with `matrixUnitaryDiamondDist` and `matrixUnitaryPureDiamondDist`
   (`channelDiamondNorm_unitary_sub_eq_matrixUnitaryDiamondDist`,
   `channelDiamondNorm_unitary_sub_eq_matrixUnitaryPureDiamondDist`,
   `dist_unitaryChannelOfMatrix_eq`), and two-sided comparison with `matrixUnitaryProjDist`
   (`matrixUnitaryProjDist_le_channelDiamondNorm`,
   `channelDiamondNorm_le_two_mul_matrixUnitaryProjDist`, ).
4. **General Hermitian unitary channel evolution, Lemma S3, Lemma S4 & Theorem S1**:
   `matrixUnitaryEvolve` (`U_t = e^{iHt}`) and `matrixUnitaryChannelFlow` on
   `QuantumChannelSpace d`, `generalUnitaryTorus`, Lemma S3 exit-time bounds
   (`hasFiniteExitTime_matrixUnitaryEvolve`, `exitTime_matrixUnitaryEvolve_le`,
   `exitTime_matrixUnitaryEvolve_lt`), Lemma S4 packing bounds
   (`packingNumber_generalUnitaryTorus_le_ceil`, `packingNumber_generalUnitaryTorus_le`,
   `packingNumber_generalUnitaryTorus_lt`), and general-`H` Theorem S1 (`matrixUnitary_recTime_le`,
   `matrixUnitary_recTime_lt`, `matrixUnitary_recTime_lt_of_eigenvalue_gap`).

## Source correspondence

*  (`PRL_supplement.tex:39-41`): `matrixUnitaryProjDist`,
  `exists_mem_Ico_matrixUnitaryProjDist_eq`
*  (`PRL_supplement.tex:43-45`):
  `channelDiamondNorm_unitary_sub_eq_matrixUnitaryDiamondDist`,
  `channelDiamondNorm_unitary_sub_eq_matrixUnitaryPureDiamondDist`,
  `dist_unitaryChannelOfMatrix_eq`, `matrixUnitaryDiamondDist_eq_matrixUnitaryPureDiamondDist`,
  `matrixUnitaryProjDist_le_channelDiamondNorm`,
  `channelDiamondNorm_le_two_mul_matrixUnitaryProjDist`,
  `matrixUnitaryProjDist_le_matrixUnitaryDiamondDist`,
  `matrixUnitaryDiamondDist_le_two_mul_matrixUnitaryProjDist`
*  (`PRL_supplement.tex:65-89`, Lemma S3):
  `hasFiniteExitTime_matrixUnitaryEvolve`, `exitTime_matrixUnitaryEvolve_le`,
  `exitTime_matrixUnitaryEvolve_lt`
*  (`PRL_supplement.tex:93-133`, Lemma S4): `generalUnitaryTorus`,
  `bddAbove_packingCardSet_generalUnitaryTorus`,
  `packingNumber_generalUnitaryTorus_le_ceil`, `packingNumber_generalUnitaryTorus_le`,
  `packingNumber_generalUnitaryTorus_lt`
*  (`PRL_supplement.tex:50-61`, Theorem S1):
  `matrixUnitary_recTime_le`, `matrixUnitary_recTime_lt`,
  `matrixUnitary_recTime_lt_of_eigenvalue_gap`

## Formalization notes

* All general-unitary evolution, torus packing, exit-time, and recurrence results are formulated
  directly on canonical `QuantumChannelSpace d` (`QuantumInformation.IsQuantumChannel`) equipped
  with the Kitaev–Watrous diamond norm `channelDiamondNorm`.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

/-! ### 1. General-Unitary Bipartite Action and Diamond Distances -/

section GeneralUnitaryDistances

variable {d : ℕ}

private lemma norm_exp_I_ofReal' (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma bddAbove_two_mul_pureTraceDist' {ι : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℂ (Fin m)) :
    BddAbove (Set.range fun x : ι ↦ 2 * pureTraceDist (f x) (g x)) :=
  ⟨2, Set.forall_mem_range.mpr fun x ↦ by linarith [pureTraceDist_le_one (f x) (g x)]⟩

private lemma ciSup_two_mul_pureTraceDist_nonneg' {m : ℕ}
    (f g : PureState m → EuclideanSpace ℂ (Fin m)) :
    0 ≤ ⨆ ψ : PureState m, 2 * pureTraceDist (f ψ) (g ψ) := by
  by_cases hne : Nonempty (PureState m)
  · exact le_ciSup_of_le (bddAbove_two_mul_pureTraceDist' f g) hne.some
      (mul_nonneg (by positivity) (pureTraceDist_nonneg _ _))
  · rw [not_nonempty_iff] at hne; simp

private lemma ciSup_two_mul_pureTraceDist_self' {m : ℕ}
    (f : PureState m → EuclideanSpace ℂ (Fin m)) (hf : ∀ ψ, IsPureStateVec (f ψ)) :
    (⨆ ψ : PureState m, 2 * pureTraceDist (f ψ) (f ψ)) = 0 := by
  by_cases hne : Nonempty (PureState m)
  · refine le_antisymm (ciSup_le fun ψ ↦ ?_) (ciSup_two_mul_pureTraceDist_nonneg' f f)
    rw [pureTraceDist_self (hf ψ), mul_zero]
  · rw [not_nonempty_iff] at hne; simp

private lemma ciSup_two_mul_pureTraceDist_triangle' {m : ℕ}
    (f g h : PureState m → EuclideanSpace ℂ (Fin m))
    (hf : ∀ ψ, IsPureStateVec (f ψ)) (hg : ∀ ψ, IsPureStateVec (g ψ))
    (hh : ∀ ψ, IsPureStateVec (h ψ)) :
    (⨆ ψ : PureState m, 2 * pureTraceDist (f ψ) (h ψ)) ≤
      (⨆ ψ : PureState m, 2 * pureTraceDist (f ψ) (g ψ)) +
        (⨆ ψ : PureState m, 2 * pureTraceDist (g ψ) (h ψ)) := by
  by_cases hne : Nonempty (PureState m)
  · refine ciSup_le fun ψ ↦ ?_
    have htri := pureTraceDist_triangle (hf ψ) (hg ψ) (hh ψ)
    have h1 := le_ciSup (bddAbove_two_mul_pureTraceDist' f g) ψ
    have h2 := le_ciSup (bddAbove_two_mul_pureTraceDist' g h) ψ
    linarith
  · rw [not_nonempty_iff] at hne; simp

/-- Bipartite linear action `(M ⊗ I) |Ψ⟩` of `M : Matrix (Fin d) (Fin d) ℂ` on
`EuclideanSpace ℂ (Fin (d * d))` via `finProdFinEquiv` (`PRL_supplement.tex:37-47`). -/
noncomputable def ancillaMatrixAct (M : Matrix (Fin d) (Fin d) ℂ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) : EuclideanSpace ℂ (Fin (d * d)) :=
  WithLp.toLp 2 fun K ↦
    let p := finProdFinEquiv.symm K
    ∑ l : Fin d, M p.1 l * Ψ (finProdFinEquiv (l, p.2))

theorem ancillaMatrixAct_def (M : Matrix (Fin d) (Fin d) ℂ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) :
    ancillaMatrixAct M Ψ = WithLp.toLp 2 fun K ↦
      let p := finProdFinEquiv.symm K
      ∑ l : Fin d, M p.1 l * Ψ (finProdFinEquiv (l, p.2)) := by rfl

@[simp, grind =]
theorem ancillaMatrixAct_apply (M : Matrix (Fin d) (Fin d) ℂ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) (K : Fin (d * d)) :
    ancillaMatrixAct M Ψ K = ∑ l : Fin d,
      M (finProdFinEquiv.symm K).1 l * Ψ (finProdFinEquiv (l, (finProdFinEquiv.symm K).2)) := by
  rfl

@[simp]
theorem ancillaMatrixAct_one (Ψ : EuclideanSpace ℂ (Fin (d * d))) :
    ancillaMatrixAct (1 : Matrix (Fin d) (Fin d) ℂ) Ψ = Ψ := by
  ext K; simp only [ancillaMatrixAct_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Functoriality `(A * B) ⊗ I = (A ⊗ I) ∘ (B ⊗ I)` of `ancillaMatrixAct`. -/
theorem ancillaMatrixAct_mul (A B : Matrix (Fin d) (Fin d) ℂ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) :
    ancillaMatrixAct (A * B) Ψ = ancillaMatrixAct A (ancillaMatrixAct B Ψ) := by
  ext K; simp only [ancillaMatrixAct_apply, Matrix.mul_apply, Equiv.symm_apply_apply,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma inner_ancillaMatrixAct_left (M : Matrix (Fin d) (Fin d) ℂ)
    (Ψ Φ : EuclideanSpace ℂ (Fin (d * d))) :
    ⟪ancillaMatrixAct M Ψ, Φ⟫_ℂ = ⟪Ψ, ancillaMatrixAct (star M) Φ⟫_ℂ := by
  simp only [PiLp.inner_apply, ancillaMatrixAct_apply, RCLike.inner_apply, ← RCLike.star_def,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]; simp only [Equiv.symm_apply_apply]
  have h1 : (∑ k : Fin d, ∑ j : Fin d,
      Φ (finProdFinEquiv (k, j)) * star (∑ l : Fin d, M k l * Ψ (finProdFinEquiv (l, j)))) =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        Φ (finProdFinEquiv (k, j)) * (star (M k l) * star (Ψ (finProdFinEquiv (l, j)))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [star_mul']
  have h2 : (∑ l : Fin d, ∑ j : Fin d,
      (∑ k : Fin d, star (M k l) * Φ (finProdFinEquiv (k, j))) *
        star (Ψ (finProdFinEquiv (l, j)))) =
      ∑ j : Fin d, ∑ l : Fin d, ∑ k : Fin d,
        Φ (finProdFinEquiv (k, j)) * (star (M k l) * star (Ψ (finProdFinEquiv (l, j)))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

@[simp]
theorem inner_ancillaMatrixAct_unitary (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ψ Φ : EuclideanSpace ℂ (Fin (d * d))) :
    ⟪ancillaMatrixAct U.1 Ψ, ancillaMatrixAct U.1 Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  rw [inner_ancillaMatrixAct_left, ← ancillaMatrixAct_mul, Unitary.coe_star_mul_self,
    ancillaMatrixAct_one]

@[simp]
theorem norm_ancillaMatrixAct_unitary (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) : ‖ancillaMatrixAct U.1 Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (ancillaMatrixAct U.1 Ψ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) Ψ, inner_ancillaMatrixAct_unitary]

theorem isPureStateVec_ancillaMatrixAct_unitary (U : Matrix.unitaryGroup (Fin d) ℂ)
    {Ψ : EuclideanSpace ℂ (Fin (d * d))} (hΨ : IsPureStateVec Ψ) :
    IsPureStateVec (ancillaMatrixAct U.1 Ψ) := by
  simpa [isPureStateVec_iff] using hΨ.norm_eq_one

@[simp]
theorem pureTraceDist_ancillaMatrixAct_unitary (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Ψ Φ : EuclideanSpace ℂ (Fin (d * d))) :
    pureTraceDist (ancillaMatrixAct U.1 Ψ) (ancillaMatrixAct U.1 Φ) = pureTraceDist Ψ Φ := by
  simp [pureTraceDist_def, pureFidelity_def]

@[simp]
theorem ancillaMatrixAct_diagonalUnitaryMatrix (u : Fin d → ℝ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) :
    ancillaMatrixAct (diagonalUnitaryMatrix u) Ψ = ancillaUnitaryPhaseAct u Ψ := by
  ext K; simp only [ancillaMatrixAct_apply, diagonalUnitaryMatrix_def, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Prod.mk.eta,
    Equiv.apply_symm_apply, ancillaUnitaryPhaseAct_apply]

/-- Ancilla-stabilized diamond-norm distance `‖𝐔 - 𝐕‖_⋄` between general unitary operators
`U, V : Matrix.unitaryGroup (Fin d) ℂ` (`PRL_supplement.tex:37-45`). -/
noncomputable def matrixUnitaryDiamondDist (U V : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  ⨆ Ψ : PureState (d * d),
    2 * pureTraceDist (ancillaMatrixAct U.1 Ψ.1) (ancillaMatrixAct V.1 Ψ.1)

theorem matrixUnitaryDiamondDist_def (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist U V = ⨆ Ψ : PureState (d * d),
      2 * pureTraceDist (ancillaMatrixAct U.1 Ψ.1) (ancillaMatrixAct V.1 Ψ.1) := by rfl

theorem matrixUnitaryDiamondDist_nonneg (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ matrixUnitaryDiamondDist U V := by
  rw [matrixUnitaryDiamondDist_def]; exact ciSup_two_mul_pureTraceDist_nonneg' _ _

theorem matrixUnitaryDiamondDist_le (U V : Matrix.unitaryGroup (Fin d) ℂ) (Ψ : PureState (d * d)) :
    2 * pureTraceDist (ancillaMatrixAct U.1 Ψ.1) (ancillaMatrixAct V.1 Ψ.1) ≤
      matrixUnitaryDiamondDist U V := by
  rw [matrixUnitaryDiamondDist_def]
  exact le_ciSup (bddAbove_two_mul_pureTraceDist'
    (fun Φ : PureState (d * d) ↦ ancillaMatrixAct U.1 Φ.1)
    (fun Φ ↦ ancillaMatrixAct V.1 Φ.1)) Ψ

@[simp]
theorem matrixUnitaryDiamondDist_self (U : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist U U = 0 := by
  rw [matrixUnitaryDiamondDist_def]
  exact ciSup_two_mul_pureTraceDist_self' _ fun Ψ ↦ isPureStateVec_ancillaMatrixAct_unitary U Ψ.2

theorem matrixUnitaryDiamondDist_comm (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist U V = matrixUnitaryDiamondDist V U := by
  simp only [matrixUnitaryDiamondDist_def, pureTraceDist_comm]

theorem matrixUnitaryDiamondDist_triangle (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist U W ≤
      matrixUnitaryDiamondDist U V + matrixUnitaryDiamondDist V W := by
  rw [matrixUnitaryDiamondDist_def, matrixUnitaryDiamondDist_def, matrixUnitaryDiamondDist_def]
  exact ciSup_two_mul_pureTraceDist_triangle' _ _ _
    (fun Ψ ↦ isPureStateVec_ancillaMatrixAct_unitary U Ψ.2)
    (fun Ψ ↦ isPureStateVec_ancillaMatrixAct_unitary V Ψ.2)
    (fun Ψ ↦ isPureStateVec_ancillaMatrixAct_unitary W Ψ.2)

@[simp]
theorem matrixUnitaryDiamondDist_mul_left (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist (W * U) (W * V) = matrixUnitaryDiamondDist U V := by
  simp only [matrixUnitaryDiamondDist_def, Submonoid.coe_mul, ancillaMatrixAct_mul,
    pureTraceDist_ancillaMatrixAct_unitary]

@[simp]
theorem matrixUnitaryDiamondDist_mul_right (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist (U * W) (V * W) = matrixUnitaryDiamondDist U V := by
  by_cases hne : Nonempty (PureState (d * d))
  · refine le_antisymm (ciSup_le fun Ψ ↦ ?_) (ciSup_le fun Ψ ↦ ?_)
    · simp only [Submonoid.coe_mul, ancillaMatrixAct_mul]
      exact matrixUnitaryDiamondDist_le U V
        ⟨ancillaMatrixAct W.1 Ψ.1, isPureStateVec_ancillaMatrixAct_unitary W Ψ.2⟩
    · let Φ : PureState (d * d) :=
        ⟨ancillaMatrixAct (star W).1 Ψ.1, isPureStateVec_ancillaMatrixAct_unitary (star W) Ψ.2⟩
      have hm : W.1 * (star W).1 = 1 := by simp [Unitary.coe_star]
      have hΦ : ancillaMatrixAct W.1 Φ.1 = Ψ.1 := by
        change ancillaMatrixAct W.1 (ancillaMatrixAct (star W).1 Ψ.1) = Ψ.1
        rw [← ancillaMatrixAct_mul, hm, ancillaMatrixAct_one]
      simpa only [Submonoid.coe_mul, ancillaMatrixAct_mul, hΦ] using
        matrixUnitaryDiamondDist_le (U * W) (V * W) Φ
  · rw [not_nonempty_iff] at hne; simp [matrixUnitaryDiamondDist_def]

/-- Unitary conjugation invariance of `matrixUnitaryDiamondDist`. -/
theorem matrixUnitaryDiamondDist_conj (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist (W * U * star W) (W * V * star W) =
      matrixUnitaryDiamondDist U V := by
  rw [matrixUnitaryDiamondDist_mul_right, matrixUnitaryDiamondDist_mul_left]

@[simp]
theorem matrixUnitaryDiamondDist_diagonalUnitaryGroup (u v : Fin d → ℝ) :
    matrixUnitaryDiamondDist (diagonalUnitaryGroup u) (diagonalUnitaryGroup v) =
      unitaryDiamondDist u v := by
  simp only [matrixUnitaryDiamondDist_def, diagonalUnitaryGroup_coe,
    ancillaMatrixAct_diagonalUnitaryMatrix, ← ancillaUnitaryDiamondDist_def,
    ancillaUnitaryDiamondDist_eq_unitaryDiamondDist]

/-- Non-ancilla pure-state diamond-norm distance `sup_{‖ψ‖=1} 2 d_tr(U ψ, V ψ)` between general
unitary operators `U, V : Matrix.unitaryGroup (Fin d) ℂ` (`PRL_supplement.tex:43`). -/
noncomputable def matrixUnitaryPureDiamondDist (U V : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  ⨆ ψ : PureState d,
    2 * pureTraceDist (U.1.toEuclideanLin ψ.1) (V.1.toEuclideanLin ψ.1)

theorem matrixUnitaryPureDiamondDist_def (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist U V = ⨆ ψ : PureState d,
      2 * pureTraceDist (U.1.toEuclideanLin ψ.1) (V.1.toEuclideanLin ψ.1) := by rfl

private lemma inner_unitary_toEuclideanLin (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    ⟪U.1.toEuclideanLin ψ, U.1.toEuclideanLin φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hUψ : U.1.toEuclideanLin ψ = (Matrix.UnitaryGroup.toLinearIsometryEquiv U) ψ := by
    simp [Matrix.toLpLin_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have hUφ : U.1.toEuclideanLin φ = (Matrix.UnitaryGroup.toLinearIsometryEquiv U) φ := by
    simp [Matrix.toLpLin_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hUψ, hUφ]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).inner_map_map ψ φ

private lemma norm_unitary_toEuclideanLin (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) : ‖U.1.toEuclideanLin ψ‖ = ‖ψ‖ := by
  have hUψ : U.1.toEuclideanLin ψ = (Matrix.UnitaryGroup.toLinearIsometryEquiv U) ψ := by
    simp [Matrix.toLpLin_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hUψ]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map ψ

private lemma isPureStateVec_unitary_toEuclideanLin (U : Matrix.unitaryGroup (Fin d) ℂ)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    IsPureStateVec (U.1.toEuclideanLin ψ) := by
  simpa [isPureStateVec_iff, norm_unitary_toEuclideanLin] using hψ.norm_eq_one

@[simp]
theorem pureTraceDist_unitary_toEuclideanLin (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist (U.1.toEuclideanLin ψ) (U.1.toEuclideanLin φ) = pureTraceDist ψ φ := by
  simp [pureTraceDist_def, pureFidelity_def, inner_unitary_toEuclideanLin]

theorem matrixUnitaryPureDiamondDist_nonneg (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ matrixUnitaryPureDiamondDist U V := by
  rw [matrixUnitaryPureDiamondDist_def]; exact ciSup_two_mul_pureTraceDist_nonneg' _ _

theorem matrixUnitaryPureDiamondDist_le (U V : Matrix.unitaryGroup (Fin d) ℂ) (ψ : PureState d) :
    2 * pureTraceDist (U.1.toEuclideanLin ψ.1) (V.1.toEuclideanLin ψ.1) ≤
      matrixUnitaryPureDiamondDist U V := by
  rw [matrixUnitaryPureDiamondDist_def]
  exact le_ciSup (bddAbove_two_mul_pureTraceDist'
    (fun φ : PureState d ↦ U.1.toEuclideanLin φ.1)
    (fun φ ↦ V.1.toEuclideanLin φ.1)) ψ

@[simp]
theorem matrixUnitaryPureDiamondDist_self (U : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist U U = 0 := by
  rw [matrixUnitaryPureDiamondDist_def]
  exact ciSup_two_mul_pureTraceDist_self' _ fun ψ ↦ isPureStateVec_unitary_toEuclideanLin U ψ.2

theorem matrixUnitaryPureDiamondDist_comm (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist U V = matrixUnitaryPureDiamondDist V U := by
  simp only [matrixUnitaryPureDiamondDist_def, pureTraceDist_comm]

theorem matrixUnitaryPureDiamondDist_triangle (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist U W ≤
      matrixUnitaryPureDiamondDist U V + matrixUnitaryPureDiamondDist V W := by
  rw [matrixUnitaryPureDiamondDist_def, matrixUnitaryPureDiamondDist_def,
    matrixUnitaryPureDiamondDist_def]
  exact ciSup_two_mul_pureTraceDist_triangle' _ _ _
    (fun ψ ↦ isPureStateVec_unitary_toEuclideanLin U ψ.2)
    (fun ψ ↦ isPureStateVec_unitary_toEuclideanLin V ψ.2)
    (fun ψ ↦ isPureStateVec_unitary_toEuclideanLin W ψ.2)

@[simp]
theorem matrixUnitaryPureDiamondDist_mul_left (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist (W * U) (W * V) = matrixUnitaryPureDiamondDist U V := by
  simp only [matrixUnitaryPureDiamondDist_def, Submonoid.coe_mul, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, pureTraceDist_unitary_toEuclideanLin]

@[simp]
theorem matrixUnitaryPureDiamondDist_mul_right (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist (U * W) (V * W) = matrixUnitaryPureDiamondDist U V := by
  by_cases hne : Nonempty (PureState d)
  · refine le_antisymm (ciSup_le fun ψ ↦ ?_) (ciSup_le fun ψ ↦ ?_)
    · simp only [Submonoid.coe_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      exact matrixUnitaryPureDiamondDist_le U V
        ⟨W.1.toEuclideanLin ψ.1, isPureStateVec_unitary_toEuclideanLin W ψ.2⟩
    · let φ : PureState d :=
        ⟨(star W).1.toEuclideanLin ψ.1, isPureStateVec_unitary_toEuclideanLin (star W) ψ.2⟩
      have hm : W.1 * (star W).1 = 1 := by simp [Unitary.coe_star]
      have hφ : W.1.toEuclideanLin φ.1 = ψ.1 := by
        change W.1.toEuclideanLin ((star W).1.toEuclideanLin ψ.1) = ψ.1
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hm, Matrix.toLpLin_one,
          LinearMap.id_apply]
      simpa only [Submonoid.coe_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hφ] using
        matrixUnitaryPureDiamondDist_le (U * W) (V * W) φ
  · rw [not_nonempty_iff] at hne; simp [matrixUnitaryPureDiamondDist_def]

/-- Unitary conjugation invariance of `matrixUnitaryPureDiamondDist`. -/
theorem matrixUnitaryPureDiamondDist_conj (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryPureDiamondDist (W * U * star W) (W * V * star W) =
      matrixUnitaryPureDiamondDist U V := by
  rw [matrixUnitaryPureDiamondDist_mul_right, matrixUnitaryPureDiamondDist_mul_left]

@[simp]
theorem matrixUnitaryPureDiamondDist_diagonalUnitaryGroup (u v : Fin d → ℝ) :
    matrixUnitaryPureDiamondDist (diagonalUnitaryGroup u) (diagonalUnitaryGroup v) =
      unitaryDiamondDist u v := by
  have hact : ∀ (w : Fin d → ℝ) (ψ : EuclideanSpace ℂ (Fin d)),
      (diagonalUnitaryGroup w).1.toEuclideanLin ψ = unitaryPhaseAct w ψ := fun w ψ ↦ by
    ext k; simp [diagonalUnitaryGroup_coe, diagonalUnitaryMatrix_def, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, unitaryPhaseAct_apply]
  simp only [matrixUnitaryPureDiamondDist_def, unitaryDiamondDist_def, hact]

end GeneralUnitaryDistances

/-! ### 2. Projective Operator-Norm Distance and General-Unitary Equivalence -/

section GeneralUnitaryEquivalence

variable {d : ℕ}

/-- Projective operator-norm distance `d(U, V) = inf_φ ‖U - e^{iφ} V‖_∞` between general unitary
operators `U, V : Matrix.unitaryGroup (Fin d) ℂ` (,
`PRL_supplement.tex:39`). -/
noncomputable def matrixUnitaryProjDist (U V : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  ⨅ φ : ℝ, ‖LinearMap.toContinuousLinearMap
    (U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1).toEuclideanLin‖

theorem matrixUnitaryProjDist_def (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist U V = ⨅ φ : ℝ, ‖LinearMap.toContinuousLinearMap
      (U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1).toEuclideanLin‖ := by rfl

theorem matrixUnitaryProjDist_nonneg (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ matrixUnitaryProjDist U V := by
  rw [matrixUnitaryProjDist_def]; exact le_ciInf fun _ ↦ norm_nonneg _

theorem matrixUnitaryProjDist_le (U V : Matrix.unitaryGroup (Fin d) ℂ) (φ : ℝ) :
    matrixUnitaryProjDist U V ≤ ‖LinearMap.toContinuousLinearMap
      (U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1).toEuclideanLin‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ φ

@[simp]
theorem matrixUnitaryProjDist_self (U : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist U U = 0 := by
  refine le_antisymm ?_ (matrixUnitaryProjDist_nonneg U U)
  have h0 := matrixUnitaryProjDist_le U U 0
  simpa using h0

private lemma opNorm_toEuclideanLin_unitary_mul (A : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖LinearMap.toContinuousLinearMap (A.1 * M).toEuclideanLin‖ =
      ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ := by
  let T₁ := LinearMap.toContinuousLinearMap (A.1 * M).toEuclideanLin
  let T₂ := LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hnorm : ∀ x : EuclideanSpace ℂ (Fin d), ‖T₁ x‖ = ‖T₂ x‖ := fun x ↦ by
    change ‖(A.1 * M).toEuclideanLin x‖ = ‖M.toEuclideanLin x‖
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, norm_unitary_toEuclideanLin]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T₂) fun x ↦ by
      rw [hnorm x]; exact T₂.le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg T₁) fun x ↦ by
      rw [← hnorm x]; exact T₁.le_opNorm x)

private lemma opNorm_toEuclideanLin_mul_unitary (M : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖LinearMap.toContinuousLinearMap (M * B.1).toEuclideanLin‖ =
      ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ := by
  let T₁ := LinearMap.toContinuousLinearMap (M * B.1).toEuclideanLin
  let T₂ := LinearMap.toContinuousLinearMap M.toEuclideanLin
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T₂) fun x ↦ by
      have hx : T₁ x = T₂ (B.1.toEuclideanLin x) := by
        change (M * B.1).toEuclideanLin x = M.toEuclideanLin (B.1.toEuclideanLin x)
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hx]
      calc
        ‖T₂ (B.1.toEuclideanLin x)‖ ≤ ‖T₂‖ * ‖B.1.toEuclideanLin x‖ := T₂.le_opNorm _
        _ = ‖T₂‖ * ‖x‖ := by rw [norm_unitary_toEuclideanLin])
    (ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg T₁) fun x ↦ by
      let y := (star B).1.toEuclideanLin x
      have hy_norm : ‖y‖ = ‖x‖ := norm_unitary_toEuclideanLin (star B) x
      have hm : B.1 * (star B).1 = 1 := by simp [Unitary.coe_star]
      have hT1 : T₁ y = T₂ x := by
        change (M * B.1).toEuclideanLin ((star B).1.toEuclideanLin x) = M.toEuclideanLin x
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_assoc, hm, mul_one]
      rw [← hT1, ← hy_norm]
      exact T₁.le_opNorm y)

@[simp]
theorem matrixUnitaryProjDist_mul_left (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist (W * U) (W * V) = matrixUnitaryProjDist U V := by
  simp only [matrixUnitaryProjDist_def, Submonoid.coe_mul]
  congr 1; ext φ
  rw [← Matrix.mul_smul, ← Matrix.mul_sub, opNorm_toEuclideanLin_unitary_mul]

@[simp]
theorem matrixUnitaryProjDist_mul_right (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist (U * W) (V * W) = matrixUnitaryProjDist U V := by
  simp only [matrixUnitaryProjDist_def, Submonoid.coe_mul]
  congr 1; ext φ
  rw [← Matrix.smul_mul, ← Matrix.sub_mul, opNorm_toEuclideanLin_mul_unitary]

/-- Unitary conjugation invariance of `matrixUnitaryProjDist`. -/
theorem matrixUnitaryProjDist_conj (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist (W * U * star W) (W * V * star W) = matrixUnitaryProjDist U V := by
  rw [matrixUnitaryProjDist_mul_right, matrixUnitaryProjDist_mul_left]

private lemma opNorm_toEuclideanLin_smul (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖LinearMap.toContinuousLinearMap (c • M).toEuclideanLin‖ =
      ‖c‖ * ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ := by
  have hclm : LinearMap.toContinuousLinearMap (c • M).toEuclideanLin =
      c • LinearMap.toContinuousLinearMap M.toEuclideanLin := by
    ext x i; simp [Matrix.toLpLin_apply]
  rw [hclm, norm_smul]

theorem matrixUnitaryProjDist_comm (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist U V = matrixUnitaryProjDist V U := by
  have hstep : ∀ A B : Matrix.unitaryGroup (Fin d) ℂ,
      matrixUnitaryProjDist A B ≤ matrixUnitaryProjDist B A := fun A B ↦ by
    rw [matrixUnitaryProjDist_def, matrixUnitaryProjDist_def]
    refine le_ciInf fun φ ↦ ?_
    have hmat : A.1 - Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • B.1 =
        (-Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))) •
          (B.1 - Complex.exp (Complex.I * (φ : ℂ)) • A.1) := by
      have hexp : Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have h0 : Complex.I * ((-φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
      rw [smul_sub, neg_smul, smul_smul, neg_mul, hexp, neg_smul, one_smul, sub_neg_eq_add]
      abel
    have hneg_norm : ‖-Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))‖ = 1 := by
      rw [norm_neg, norm_exp_I_ofReal']
    refine (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (-φ)).trans_eq ?_
    rw [hmat, opNorm_toEuclideanLin_smul, hneg_norm, one_mul]
  exact le_antisymm (hstep U V) (hstep V U)

theorem matrixUnitaryProjDist_triangle (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist U W ≤ matrixUnitaryProjDist U V + matrixUnitaryProjDist V W := by
  have hbound : ∀ φ₁ φ₂ : ℝ, matrixUnitaryProjDist U W -
      ‖LinearMap.toContinuousLinearMap
        (U.1 - Complex.exp (Complex.I * (φ₁ : ℂ)) • V.1).toEuclideanLin‖ ≤
      ‖LinearMap.toContinuousLinearMap
        (V.1 - Complex.exp (Complex.I * (φ₂ : ℂ)) • W.1).toEuclideanLin‖ := fun φ₁ φ₂ ↦ by
    let T₁ := LinearMap.toContinuousLinearMap
      (U.1 - Complex.exp (Complex.I * (φ₁ : ℂ)) • V.1).toEuclideanLin
    let T₂ := LinearMap.toContinuousLinearMap
      (V.1 - Complex.exp (Complex.I * (φ₂ : ℂ)) • W.1).toEuclideanLin
    let T₃ := LinearMap.toContinuousLinearMap
      (U.1 - Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • W.1).toEuclideanLin
    have hmat : U.1 - Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • W.1 =
        (U.1 - Complex.exp (Complex.I * (φ₁ : ℂ)) • V.1) +
          Complex.exp (Complex.I * (φ₁ : ℂ)) •
            (V.1 - Complex.exp (Complex.I * (φ₂ : ℂ)) • W.1) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, smul_sub, smul_smul]
      abel
    have hT₃ : T₃ = T₁ + Complex.exp (Complex.I * (φ₁ : ℂ)) • T₂ := by
      ext x
      simp only [T₃, T₁, T₂, add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
        hmat, map_add, map_smul]
    have hle : ‖T₃‖ ≤ ‖T₁‖ + ‖T₂‖ := by
      rw [hT₃]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_exp_I_ofReal', one_mul]
    linarith [matrixUnitaryProjDist_le U W (φ₁ + φ₂)]
  have h1 : matrixUnitaryProjDist U W - matrixUnitaryProjDist V W ≤
      matrixUnitaryProjDist U V := by
    rw [matrixUnitaryProjDist_def U V]
    refine le_ciInf fun φ₁ ↦ ?_
    have h2 : matrixUnitaryProjDist U W - ‖LinearMap.toContinuousLinearMap
        (U.1 - Complex.exp (Complex.I * (φ₁ : ℂ)) • V.1).toEuclideanLin‖ ≤
        matrixUnitaryProjDist V W := by
      rw [matrixUnitaryProjDist_def V W]
      exact le_ciInf (hbound φ₁)
    linarith
  linarith

private lemma opNorm_diagonal_toEuclideanLin (μ : Fin d → ℂ) :
    ‖LinearMap.toContinuousLinearMap (Matrix.diagonal μ).toEuclideanLin‖ = ⨆ k : Fin d, ‖μ k‖ := by
  let T := LinearMap.toContinuousLinearMap (Matrix.diagonal μ).toEuclideanLin
  rcases d with _ | n
  · have hT0 : ‖T‖ = 0 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound T le_rfl fun x ↦ ?_) (norm_nonneg _)
      rw [Subsingleton.elim x 0, map_zero, norm_zero, mul_zero]
    have hi0 : (⨆ k : Fin 0, ‖μ k‖) = 0 := by simp
    rw [hT0, hi0]
  · let M : ℝ := ⨆ k : Fin (n + 1), ‖μ k‖
    have hM_nn : 0 ≤ M :=
      le_ciSup_of_le (Finite.bddAbove_range fun j : Fin (n + 1) ↦ ‖μ j‖) 0 (norm_nonneg _)
    have hle : ‖T‖ ≤ M := by
      refine ContinuousLinearMap.opNorm_le_bound T hM_nn fun x ↦ ?_
      have hsq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        change ‖(Matrix.diagonal μ).toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hkx : ((Matrix.diagonal μ).toEuclideanLin x) k = μ k * x k := by
          simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        rw [hkx, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _)
            (le_ciSup (Finite.bddAbove_range fun j : Fin (n + 1) ↦ ‖μ j‖) k) 2)
          (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hM_nn (norm_nonneg x))
    have hge : M ≤ ‖T‖ := by
      refine ciSup_le fun k ↦ ?_
      let e : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single k (1 : ℂ)
      have he_norm : ‖e‖ = 1 := by simp [e]
      have hTe : ‖T e‖ = ‖μ k‖ := by
        have hvec : T e = μ k • e := by
          ext j
          change ((Matrix.diagonal μ).toEuclideanLin e) j = μ k * e j
          simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, e, PiLp.single_apply]
          split_ifs with hj
          · subst hj; ring
          · simp
        rw [hvec, norm_smul, he_norm, mul_one]
      simpa [hTe, he_norm] using T.le_opNorm e
    exact le_antisymm hle hge

@[simp]
theorem matrixUnitaryProjDist_diagonalUnitaryGroup (u v : Fin d → ℝ) :
    matrixUnitaryProjDist (diagonalUnitaryGroup u) (diagonalUnitaryGroup v) =
      unitaryProjDist u v := by
  simp only [matrixUnitaryProjDist_def, unitaryProjDist_def, diagonalUnitaryGroup_coe]
  congr 1; ext φ
  have hdiag : diagonalUnitaryMatrix u - Complex.exp (Complex.I * (φ : ℂ)) •
      diagonalUnitaryMatrix v = Matrix.diagonal fun k ↦
        Complex.exp (Complex.I * (u k : ℂ)) -
          Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonalUnitaryMatrix_def,
        Matrix.diagonal_apply_eq, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    · simp [diagonalUnitaryMatrix_def, hij]
  rw [hdiag, opNorm_diagonal_toEuclideanLin]

/-- Attainment of the minimum over `[0, 2π)` in `matrixUnitaryProjDist`
(, `PRL_supplement.tex:39`). -/
theorem exists_mem_Ico_matrixUnitaryProjDist_eq (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ φ ∈ Set.Ico 0 (2 * Real.pi),
      matrixUnitaryProjDist U V = ‖LinearMap.toContinuousLinearMap
        (U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1).toEuclideanLin‖ := by
  let f : ℝ → ℝ := fun φ ↦ ‖LinearMap.toContinuousLinearMap
    (U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1).toEuclideanLin‖
  have hclm_eq : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      LinearMap.toContinuousLinearMap A.toEuclideanLin = Matrix.toEuclideanCLM (𝕜 := ℂ) A :=
    fun A ↦ by ext x; simp [Matrix.toEuclideanCLM_apply]
  have hf_eq : f = fun φ : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1)‖ := by
    ext φ; simp [f, hclm_eq]
  have hf_cont : Continuous f := by
    rw [hf_eq]
    have hmat : Continuous fun φ : ℝ ↦ U.1 - Complex.exp (Complex.I * (φ : ℂ)) • V.1 := by
      have hexp_c : Continuous fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      refine continuous_const.sub (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact hexp_c.mul continuous_const
    exact (Matrix.continuous_toEuclideanCLM.comp hmat).norm
  have hne : (Set.Icc 0 (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨φ₀, hφ₀_mem, hφ₀_min⟩ := isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn
  have hper : ∀ φ : ℝ, f (φ + 2 * Real.pi) = f φ := fun φ ↦ by
    dsimp only [f]
    have hexp : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hf_all : ∀ φ : ℝ, f φ₀ ≤ f φ := fun φ ↦ by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let ψ : ℝ := 2 * Real.pi * Int.fract (φ / (2 * Real.pi))
    have hψ_mem : ψ ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨mul_nonneg h2pi_pos.le (Int.fract_nonneg _),
        (mul_le_of_le_one_right h2pi_pos.le (Int.fract_lt_one _).le)⟩
    have hψ_exp : Complex.exp (Complex.I * (ψ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
      have hdecomp : φ = (⌊φ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) + ψ := by
        have hfl := Int.floor_add_fract (φ / (2 * Real.pi))
        dsimp only [ψ]
        field_simp [h2pi_pos.ne'] at hfl ⊢
        linarith
      rw [hdecomp, Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * (((⌊φ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          (⌊φ / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
    have hfψ : f ψ = f φ := by dsimp only [f]; rw [hψ_exp]
    exact (hφ₀_min hψ_mem).trans_eq hfψ
  have hmin_eq : matrixUnitaryProjDist U V = f φ₀ :=
    le_antisymm (matrixUnitaryProjDist_le U V φ₀) (le_ciInf hf_all)
  rcases hφ₀_mem.2.lt_or_eq with hlt | heq
  · exact ⟨φ₀, ⟨hφ₀_mem.1, hlt⟩, hmin_eq⟩
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [hmin_eq, heq, ← zero_add (2 * Real.pi), hper 0]

/-- Spectral diagonalization of an arbitrary unitary matrix `W : Matrix.unitaryGroup (Fin d) ℂ`:
there exist a unitary matrix `Q` and eigenphases `θ : Fin d → ℝ` with
`W = Q * diagonalUnitaryGroup θ * star Q`. -/
theorem exists_unitary_conj_diagonalUnitaryGroup (W : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ (Q : Matrix.unitaryGroup (Fin d) ℂ) (θ : Fin d → ℝ),
      W = Q * diagonalUnitaryGroup θ * star Q := by
  have : IsStarNormal W.1 := ⟨by
    change star W.1 * W.1 = W.1 * star W.1
    rw [Unitary.star_mul_self_of_mem W.2, Unitary.mul_star_self_of_mem W.2]⟩
  have hfin : Fintype.card (Fin d) = Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by
    simp
  obtain ⟨b, μ, hb⟩ :=
    LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal W.1.toEuclideanLin hfin
  have hμ_norm : ∀ i : Fin d, ‖μ i‖ = 1 := fun i ↦ by
    have hnorm : ‖W.1.toEuclideanLin (b i)‖ = ‖b i‖ := norm_unitary_toEuclideanLin W (b i)
    rw [hb i, norm_smul, b.orthonormal.1 i, mul_one] at hnorm
    exact hnorm
  let θ : Fin d → ℝ := fun i ↦ Complex.arg (μ i)
  have hexp : ∀ i : Fin d, Complex.exp (Complex.I * (θ i : ℂ)) = μ i := fun i ↦ by
    have hpol := Complex.norm_mul_exp_arg_mul_I (μ i)
    rw [hμ_norm i, Complex.ofReal_one, one_mul, mul_comm] at hpol
    exact hpol
  let Qmat : Matrix (Fin d) (Fin d) ℂ :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis
  have hQmem : Qmat ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let Q : Matrix.unitaryGroup (Fin d) ℂ := ⟨Qmat, hQmem⟩
  have hQ_single : ∀ j : Fin d, Qmat.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) = b j :=
    fun j ↦ by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Qmat, Module.Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
  have hlin_eq : (Qmat * diagonalUnitaryMatrix θ).toEuclideanLin = (W.1 * Qmat).toEuclideanLin := by
    apply (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ext
    intro j
    have hbasis : (EuclideanSpace.basisFun (Fin d) ℂ).toBasis j =
        EuclideanSpace.single j (1 : ℂ) := by
      simp [EuclideanSpace.basisFun_apply]
    rw [hbasis, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, hQ_single j, hb j]
    have hdiag_e : (diagonalUnitaryMatrix θ).toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) =
        μ j • EuclideanSpace.single j (1 : ℂ) := by
      ext i
      simp only [Matrix.toLpLin_apply, diagonalUnitaryMatrix_def, Matrix.mulVec_diagonal,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs with hij
      · simp [hij, hexp]
      · simp
    rw [hdiag_e, map_smul, hQ_single j]
  have hmat_eq : Qmat * diagonalUnitaryMatrix θ = W.1 * Qmat :=
    Matrix.toEuclideanLin.injective hlin_eq
  refine ⟨Q, θ, Subtype.ext ?_⟩
  have hQstar : Qmat * star Qmat = 1 := Unitary.mul_star_self_of_mem hQmem
  calc
    W.1 = W.1 * (Qmat * star Qmat) := by rw [hQstar, mul_one]
    _ = (W.1 * Qmat) * star Qmat := by rw [mul_assoc]
    _ = (Qmat * diagonalUnitaryMatrix θ) * star Qmat := by rw [hmat_eq]
    _ = (Q * diagonalUnitaryGroup θ * star Q).1 := by
      simp only [Submonoid.coe_mul, diagonalUnitaryGroup_coe, Unitary.coe_star]; rfl

private lemma unitaryChannelOfMatrix_mul' (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryChannelOfMatrix (U * V) =
      QuantumChannelSpace.comp (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) :=
  Subtype.ext ((unitaryChannelOfMatrix_mul_coe U V).trans (QuantumChannelSpace.comp_coe _ _).symm)

private lemma dist_unitaryChannelOfMatrix_mul_left' (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    dist (unitaryChannelOfMatrix (W * U)) (unitaryChannelOfMatrix (W * V)) =
      dist (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) := by
  rw [unitaryChannelOfMatrix_mul', unitaryChannelOfMatrix_mul',
    dist_unitaryChannelOfMatrix_comp_left]

private lemma dist_unitaryChannelOfMatrix_mul_right' (U V W : Matrix.unitaryGroup (Fin d) ℂ) :
    dist (unitaryChannelOfMatrix (U * W)) (unitaryChannelOfMatrix (V * W)) =
      dist (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) := by
  rw [unitaryChannelOfMatrix_mul', unitaryChannelOfMatrix_mul',
    dist_unitaryChannelOfMatrix_comp_right]

private lemma dist_unitaryChannelOfMatrix_conj' (W U V : Matrix.unitaryGroup (Fin d) ℂ) :
    dist (unitaryChannelOfMatrix (W * U * star W)) (unitaryChannelOfMatrix (W * V * star W)) =
      dist (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) := by
  rw [dist_unitaryChannelOfMatrix_mul_right', dist_unitaryChannelOfMatrix_mul_left']

private lemma exists_diagonal_equiv_of_unitary_pair (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ θ : Fin d → ℝ,
      matrixUnitaryProjDist U V = unitaryProjDist θ 0 ∧
      matrixUnitaryDiamondDist U V = unitaryDiamondDist θ 0 ∧
      matrixUnitaryPureDiamondDist U V = unitaryDiamondDist θ 0 ∧
      dist (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) = unitaryDiamondDist θ 0 := by
  let W : Matrix.unitaryGroup (Fin d) ℂ := star V * U
  obtain ⟨Q, θ, hW⟩ := exists_unitary_conj_diagonalUnitaryGroup W
  have hV_mul_W : V * W = U := by
    apply Subtype.ext
    simp only [W, Submonoid.coe_mul, Unitary.coe_star]
    rw [← mul_assoc, Unitary.mul_star_self_of_mem V.2, one_mul]
  have hQ1 : Q * diagonalUnitaryGroup (0 : Fin d → ℝ) * star Q = 1 := by
    rw [diagonalUnitaryGroup_zero, mul_one]
    exact Subtype.ext (Unitary.mul_star_self_of_mem Q.2)
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · calc
      matrixUnitaryProjDist U V = matrixUnitaryProjDist (V * W) (V * 1) := by
        rw [hV_mul_W, mul_one]
      _ = matrixUnitaryProjDist W 1 := matrixUnitaryProjDist_mul_left V W 1
      _ = matrixUnitaryProjDist (Q * diagonalUnitaryGroup θ * star Q)
            (Q * diagonalUnitaryGroup 0 * star Q) := by rw [hW, hQ1]
      _ = matrixUnitaryProjDist (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0) :=
          matrixUnitaryProjDist_conj Q (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0)
      _ = unitaryProjDist θ 0 := matrixUnitaryProjDist_diagonalUnitaryGroup θ 0
  · calc
      matrixUnitaryDiamondDist U V = matrixUnitaryDiamondDist (V * W) (V * 1) := by
        rw [hV_mul_W, mul_one]
      _ = matrixUnitaryDiamondDist W 1 := matrixUnitaryDiamondDist_mul_left V W 1
      _ = matrixUnitaryDiamondDist (Q * diagonalUnitaryGroup θ * star Q)
            (Q * diagonalUnitaryGroup 0 * star Q) := by rw [hW, hQ1]
      _ = matrixUnitaryDiamondDist (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0) :=
          matrixUnitaryDiamondDist_conj Q (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0)
      _ = unitaryDiamondDist θ 0 := matrixUnitaryDiamondDist_diagonalUnitaryGroup θ 0
  · calc
      matrixUnitaryPureDiamondDist U V = matrixUnitaryPureDiamondDist (V * W) (V * 1) := by
        rw [hV_mul_W, mul_one]
      _ = matrixUnitaryPureDiamondDist W 1 := matrixUnitaryPureDiamondDist_mul_left V W 1
      _ = matrixUnitaryPureDiamondDist (Q * diagonalUnitaryGroup θ * star Q)
            (Q * diagonalUnitaryGroup 0 * star Q) := by rw [hW, hQ1]
      _ = matrixUnitaryPureDiamondDist (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0) :=
          matrixUnitaryPureDiamondDist_conj Q (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0)
      _ = unitaryDiamondDist θ 0 := matrixUnitaryPureDiamondDist_diagonalUnitaryGroup θ 0
  · calc
      dist (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) =
          dist (unitaryChannelOfMatrix (V * W)) (unitaryChannelOfMatrix (V * 1)) := by
        rw [hV_mul_W, mul_one]
      _ = dist (unitaryChannelOfMatrix W) (unitaryChannelOfMatrix 1) :=
          dist_unitaryChannelOfMatrix_mul_left' V W 1
      _ = dist (unitaryChannelOfMatrix (Q * diagonalUnitaryGroup θ * star Q))
            (unitaryChannelOfMatrix (Q * diagonalUnitaryGroup 0 * star Q)) := by rw [hW, hQ1]
      _ = dist (unitaryChannelOfMatrix (diagonalUnitaryGroup θ))
            (unitaryChannelOfMatrix (diagonalUnitaryGroup 0)) :=
          dist_unitaryChannelOfMatrix_conj' Q (diagonalUnitaryGroup θ) (diagonalUnitaryGroup 0)
      _ = unitaryDiamondDist θ 0 := dist_unitaryChannelOfMatrix_diagonalUnitaryGroup θ 0

/-- Equivalence of ancilla-stabilized and pure-state diamond distances for arbitrary unitary
operators `U, V : Matrix.unitaryGroup (Fin d) ℂ` (,
`PRL_supplement.tex:43`). -/
theorem matrixUnitaryDiamondDist_eq_matrixUnitaryPureDiamondDist
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist U V = matrixUnitaryPureDiamondDist U V := by
  obtain ⟨_, _, hdiam, hpure, _⟩ := exists_diagonal_equiv_of_unitary_pair U V
  rw [hdiam, hpure]

/-- Exact variational equality between the canonical `QuantumChannelSpace d` metric distance of
two arbitrary unitary channels and `matrixUnitaryDiamondDist` (,
`PRL_supplement.tex:43`). -/
theorem dist_unitaryChannelOfMatrix_eq (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    dist (unitaryChannelOfMatrix U) (unitaryChannelOfMatrix V) = matrixUnitaryDiamondDist U V := by
  obtain ⟨_, _, hdiam, _, hdist⟩ := exists_diagonal_equiv_of_unitary_pair U V
  rw [hdist, hdiam]

/-- Exact variational equality between canonical `channelDiamondNorm` of a difference of arbitrary
unitary channels and `matrixUnitaryDiamondDist` (,
`PRL_supplement.tex:43`). -/
theorem channelDiamondNorm_unitary_sub_eq_matrixUnitaryDiamondDist
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    channelDiamondNorm ((unitaryChannelOfMatrix U).1 - (unitaryChannelOfMatrix V).1) =
      matrixUnitaryDiamondDist U V := by
  rw [← QuantumChannelSpace.dist_eq, dist_unitaryChannelOfMatrix_eq]

/-- Exact variational equality between canonical `channelDiamondNorm` of a difference of arbitrary
unitary channels and `matrixUnitaryPureDiamondDist` (,
`PRL_supplement.tex:43`). -/
theorem channelDiamondNorm_unitary_sub_eq_matrixUnitaryPureDiamondDist
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    channelDiamondNorm ((unitaryChannelOfMatrix U).1 - (unitaryChannelOfMatrix V).1) =
      matrixUnitaryPureDiamondDist U V := by
  rw [channelDiamondNorm_unitary_sub_eq_matrixUnitaryDiamondDist,
    matrixUnitaryDiamondDist_eq_matrixUnitaryPureDiamondDist]

/-- Lower comparison bound between projective operator-norm distance and `matrixUnitaryDiamondDist`
for arbitrary unitary operators (, `PRL_supplement.tex:43`):
`matrixUnitaryProjDist U V ≤ matrixUnitaryDiamondDist U V`. -/
theorem matrixUnitaryProjDist_le_matrixUnitaryDiamondDist
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist U V ≤ matrixUnitaryDiamondDist U V := by
  obtain ⟨θ, hproj, hdiam, _, _⟩ := exists_diagonal_equiv_of_unitary_pair U V
  rw [hproj, hdiam]
  exact unitaryProjDist_le_unitaryDiamondDist θ 0

/-- Upper comparison bound between `matrixUnitaryDiamondDist` and projective operator-norm distance
for arbitrary unitary operators (, `PRL_supplement.tex:43`):
`matrixUnitaryDiamondDist U V ≤ 2 * matrixUnitaryProjDist U V`. -/
theorem matrixUnitaryDiamondDist_le_two_mul_matrixUnitaryProjDist
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryDiamondDist U V ≤ 2 * matrixUnitaryProjDist U V := by
  obtain ⟨θ, hproj, hdiam, _, _⟩ := exists_diagonal_equiv_of_unitary_pair U V
  rw [hproj, hdiam]
  exact unitaryDiamondDist_le_two_mul_unitaryProjDist θ 0

/-- Lower comparison bound between projective operator-norm distance and canonical
`channelDiamondNorm` for arbitrary unitary operators (,
`PRL_supplement.tex:43-45`). -/
theorem matrixUnitaryProjDist_le_channelDiamondNorm (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    matrixUnitaryProjDist U V ≤
      channelDiamondNorm ((unitaryChannelOfMatrix U).1 - (unitaryChannelOfMatrix V).1) := by
  rw [channelDiamondNorm_unitary_sub_eq_matrixUnitaryDiamondDist]
  exact matrixUnitaryProjDist_le_matrixUnitaryDiamondDist U V

/-- Upper comparison bound between canonical `channelDiamondNorm` and projective operator-norm
distance for arbitrary unitary operators (,
`PRL_supplement.tex:43-45`). -/
theorem channelDiamondNorm_le_two_mul_matrixUnitaryProjDist (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    channelDiamondNorm ((unitaryChannelOfMatrix U).1 - (unitaryChannelOfMatrix V).1) ≤
      2 * matrixUnitaryProjDist U V := by
  rw [channelDiamondNorm_unitary_sub_eq_matrixUnitaryDiamondDist]
  exact matrixUnitaryDiamondDist_le_two_mul_matrixUnitaryProjDist U V

end GeneralUnitaryEquivalence

/-! ### 3. General Hermitian Hamiltonian Unitary Channel Evolution and Recurrence -/

section GeneralUnitaryChannels

variable {d : ℕ}

/-- Unitary channel time evolution `𝐔_t` (`U_t = e^{iHt} = U₀ diag(e^{i λ_k t}) U₀*`) in
`QuantumChannelSpace d` under an arbitrary Hermitian Hamiltonian `H : Matrix (Fin d) (Fin d) ℂ`
(`PRL_supplement.tex:48`). -/
noncomputable def matrixUnitaryEvolve (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) : QuantumChannelSpace d :=
  unitaryChannelOfMatrix
    (hH.eigenvectorUnitary * diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * t) *
      star hH.eigenvectorUnitary)

theorem matrixUnitaryEvolve_def (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (t : ℝ) :
    matrixUnitaryEvolve H hH t =
      unitaryChannelOfMatrix
        (hH.eigenvectorUnitary * diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * t) *
          star hH.eigenvectorUnitary) := by rfl

@[simp]
theorem matrixUnitaryEvolve_zero (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    matrixUnitaryEvolve H hH 0 = idQuantumChannel d := by
  rw [matrixUnitaryEvolve_def,
    show (fun k : Fin d ↦ hH.eigenvalues k * (0 : ℝ)) = 0 by ext k; simp,
    diagonalUnitaryGroup_zero, mul_one,
    show hH.eigenvectorUnitary * star hH.eigenvectorUnitary = 1 from
      Subtype.ext (Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2),
    unitaryChannelOfMatrix_one]

/-- Group law `𝐔_{s + t} = 𝐔_s ∘ 𝐔_t` in `QuantumChannelSpace d` for
`matrixUnitaryEvolve H hH`. -/
theorem matrixUnitaryEvolve_add (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (s t : ℝ) :
    matrixUnitaryEvolve H hH (s + t) =
      QuantumChannelSpace.comp (matrixUnitaryEvolve H hH s) (matrixUnitaryEvolve H hH t) := by
  rw [matrixUnitaryEvolve_def, matrixUnitaryEvolve_def, matrixUnitaryEvolve_def,
    ← unitaryChannelOfMatrix_mul']
  congr 1
  have hdiag : diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * (s + t)) =
      diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * s) *
        diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * t) := by
    rw [← diagonalUnitaryGroup_add]
    congr 1; ext k; simp [mul_add]
  have hU : star hH.eigenvectorUnitary * hH.eigenvectorUnitary = 1 :=
    Subtype.ext (Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2)
  rw [hdiag]
  calc
    hH.eigenvectorUnitary *
        (diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * s) *
          diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * t)) *
        star hH.eigenvectorUnitary
      = hH.eigenvectorUnitary * diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * s) *
          (star hH.eigenvectorUnitary * hH.eigenvectorUnitary) *
          diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * t) *
          star hH.eigenvectorUnitary := by
        rw [hU, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- Unitary channel time-evolution flow `Φ₀ ↦ 𝐔_t ∘ Φ₀` on `QuantumChannelSpace d` generated by
an arbitrary Hermitian Hamiltonian `H : Matrix (Fin d) (Fin d) ℂ` (`PRL_supplement.tex:48`). -/
noncomputable def matrixUnitaryChannelFlow (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (Φ₀ : QuantumChannelSpace d) : QuantumChannelSpace d :=
  QuantumChannelSpace.comp (matrixUnitaryEvolve H hH t) Φ₀

theorem matrixUnitaryChannelFlow_def (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (Φ₀ : QuantumChannelSpace d) :
    matrixUnitaryChannelFlow H hH t Φ₀ =
      QuantumChannelSpace.comp (matrixUnitaryEvolve H hH t) Φ₀ := by rfl

@[simp, grind =]
theorem matrixUnitaryChannelFlow_coe (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (Φ₀ : QuantumChannelSpace d) :
    (matrixUnitaryChannelFlow H hH t Φ₀).1 =
      (matrixUnitaryEvolve H hH t).1.comp Φ₀.1 :=
  QuantumChannelSpace.comp_coe _ _

@[simp]
theorem matrixUnitaryChannelFlow_zero (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (Φ₀ : QuantumChannelSpace d) :
    matrixUnitaryChannelFlow H hH 0 Φ₀ = Φ₀ := by
  apply Subtype.ext
  rw [matrixUnitaryChannelFlow_coe, matrixUnitaryEvolve_zero, idQuantumChannel_coe,
    LinearMap.id_comp]

theorem matrixUnitaryChannelFlow_add (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (s t : ℝ) (Φ₀ : QuantumChannelSpace d) :
    matrixUnitaryChannelFlow H hH (s + t) Φ₀ =
      matrixUnitaryChannelFlow H hH s (matrixUnitaryChannelFlow H hH t Φ₀) := by
  apply Subtype.ext
  rw [matrixUnitaryChannelFlow_coe, matrixUnitaryEvolve_add, QuantumChannelSpace.comp_coe,
    matrixUnitaryChannelFlow_coe, matrixUnitaryChannelFlow_coe, LinearMap.comp_assoc]

@[simp]
theorem matrixUnitaryChannelFlow_idQuantumChannel (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    matrixUnitaryChannelFlow H hH t (idQuantumChannel d) = matrixUnitaryEvolve H hH t := by
  apply Subtype.ext
  rw [matrixUnitaryChannelFlow_coe, idQuantumChannel_coe, LinearMap.comp_id]

/-- `matrixUnitaryChannelFlow H hH` is an isometric flow on `QuantumChannelSpace d`. -/
theorem isIsometricFlow_matrixUnitaryChannelFlow (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) :
    IsIsometricFlow (matrixUnitaryChannelFlow H hH) where
  map_zero Φ₀ := matrixUnitaryChannelFlow_zero H hH Φ₀
  map_add s t Φ₀ := matrixUnitaryChannelFlow_add H hH s t Φ₀
  isometry t Φ Ψ := dist_unitaryChannelOfMatrix_comp_left
    (hH.eigenvectorUnitary * diagonalUnitaryGroup (fun k ↦ hH.eigenvalues k * t) *
      star hH.eigenvectorUnitary) Φ Ψ

/-- Unitary conjugation invariance of the diamond distance along `matrixUnitaryEvolve H hH`:
`dist (matrixUnitaryEvolve H hH s) (matrixUnitaryEvolve H hH t)` equals the eigenbasis channel
distance (`PRL_supplement.tex:48, 91`). -/
theorem dist_matrixUnitaryEvolve_eq (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (s t : ℝ) :
    dist (matrixUnitaryEvolve H hH s) (matrixUnitaryEvolve H hH t) =
      dist (diagonalChannelFlow hH.eigenvalues s (idQuantumChannel d))
        (diagonalChannelFlow hH.eigenvalues t (idQuantumChannel d)) := by
  rw [matrixUnitaryEvolve_def, matrixUnitaryEvolve_def, dist_unitaryChannelOfMatrix_conj',
    diagonalChannelFlow_idQuantumChannel, diagonalChannelFlow_idQuantumChannel]

theorem continuous_matrixUnitaryEvolve (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    Continuous (matrixUnitaryEvolve H hH) := by
  rw [Metric.continuous_iff]; intro t ε hε
  rcases Metric.continuous_iff.mp
    (continuous_diagonalChannelFlow hH.eigenvalues (idQuantumChannel d)) t ε hε with
    ⟨δ, hδ, hball⟩
  exact ⟨δ, hδ, fun s hs ↦ (dist_matrixUnitaryEvolve_eq H hH s t).trans_lt (hball s hs)⟩

theorem dist_id_matrixUnitaryEvolve_eq (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) :
    dist (idQuantumChannel d) (matrixUnitaryEvolve H hH t) =
      dist (idQuantumChannel d)
        (diagonalChannelFlow hH.eigenvalues t (idQuantumChannel d)) := by
  conv_lhs => rw [← matrixUnitaryEvolve_zero H hH]
  rw [dist_matrixUnitaryEvolve_eq, diagonalChannelFlow_zero]

/-- Maximal torus `𝒰_W ⊆ QuantumChannelSpace d` of unitary channels conjugate via
`W : Matrix.unitaryGroup (Fin d) ℂ` to diagonal unitary channels (`PRL_supplement.tex:91`). -/
noncomputable def generalUnitaryTorus (W : Matrix.unitaryGroup (Fin d) ℂ) :
    Set (QuantumChannelSpace d) :=
  Set.range fun u : Fin d → ℝ ↦
    unitaryChannelOfMatrix (W * diagonalUnitaryGroup u * star W)

theorem generalUnitaryTorus_def (W : Matrix.unitaryGroup (Fin d) ℂ) :
    generalUnitaryTorus W =
      Set.range fun u : Fin d → ℝ ↦
        unitaryChannelOfMatrix (W * diagonalUnitaryGroup u * star W) := by rfl

@[simp, grind =]
theorem mem_generalUnitaryTorus (W : Matrix.unitaryGroup (Fin d) ℂ)
    {Φ : QuantumChannelSpace d} :
    Φ ∈ generalUnitaryTorus W ↔
      ∃ u : Fin d → ℝ, unitaryChannelOfMatrix (W * diagonalUnitaryGroup u * star W) = Φ := by rfl

theorem idQuantumChannel_mem_generalUnitaryTorus (W : Matrix.unitaryGroup (Fin d) ℂ) :
    idQuantumChannel d ∈ generalUnitaryTorus W := by
  refine ⟨0, ?_⟩
  dsimp only
  rw [diagonalUnitaryGroup_zero, mul_one,
    show W * star W = 1 from Subtype.ext (Unitary.mul_star_self_of_mem W.2),
    unitaryChannelOfMatrix_one]

/-- Time evolution `matrixUnitaryEvolve H hH t` stays inside `generalUnitaryTorus` of
`hH.eigenvectorUnitary` (`PRL_supplement.tex:91`). -/
theorem matrixUnitaryEvolve_mem_generalUnitaryTorus (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    matrixUnitaryEvolve H hH t ∈ generalUnitaryTorus hH.eigenvectorUnitary := by
  rw [generalUnitaryTorus_def, matrixUnitaryEvolve_def]
  exact ⟨fun k ↦ hH.eigenvalues k * t, rfl⟩

private noncomputable def generalTorusPhase (W : Matrix.unitaryGroup (Fin d) ℂ)
    (Φ : QuantumChannelSpace d) : Fin d → ℝ :=
  @dite (Fin d → ℝ) (Φ ∈ generalUnitaryTorus W) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma generalTorusPhase_spec (W : Matrix.unitaryGroup (Fin d) ℂ)
    {Φ : QuantumChannelSpace d} (hΦ : Φ ∈ generalUnitaryTorus W) :
    unitaryChannelOfMatrix (W * diagonalUnitaryGroup (generalTorusPhase W Φ) * star W) = Φ := by
  dsimp only [generalTorusPhase]; split_ifs; exact Classical.choose_spec hΦ

private lemma generalUnitaryTorus_dist_lt_of_phaseBinMap_eq (W : Matrix.unitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε : 0 < ε) {Φ₁ Φ₂ : QuantumChannelSpace d}
    (hΦ₁ : Φ₁ ∈ generalUnitaryTorus W) (hΦ₂ : Φ₂ ∈ generalUnitaryTorus W)
    (hbin : phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
        (generalTorusPhase W Φ₁) =
      phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
        (generalTorusPhase W Φ₂)) :
    dist Φ₁ Φ₂ < ε := by
  rw [← generalTorusPhase_spec W hΦ₁, ← generalTorusPhase_spec W hΦ₂,
    dist_unitaryChannelOfMatrix_conj', dist_unitaryChannelOfMatrix_diagonalUnitaryGroup]
  let m : ℕ := ⌈4 * Real.pi / ε⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hEmpty : IsEmpty (PureState 0) := ⟨fun ψ ↦ by
      have h1 := ψ.2.norm_eq_one; rw [Subsingleton.elim ψ.1 0, norm_zero] at h1; linarith⟩
    simpa [unitaryDiamondDist_def] using hε
  · have hproj := unitaryProjDist_lt_of_phaseBinMap_eq hm hd hbin
    have hm_ge : 4 * Real.pi / ε ≤ (m : ℝ) := Nat.le_ceil _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h2pi_le : 2 * Real.pi / (m : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith [(div_le_iff₀ hε).mp hm_ge]
    exact (unitaryDiamondDist_le_two_mul_unitaryProjDist _ _).trans_lt (by linarith)

/-- Packing-set boundedness on `generalUnitaryTorus W` in `QuantumChannelSpace d`
(, `PRL_supplement.tex:93-133`). -/
theorem bddAbove_packingCardSet_generalUnitaryTorus (W : Matrix.unitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    BddAbove (packingCardSet (generalUnitaryTorus W) ε) :=
  bddAbove_packingCardSet_of_partition
    (f := fun Φ : QuantumChannelSpace d ↦
      phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity)) (generalTorusPhase W Φ))
    fun _ hΦ₁ _ hΦ₂ hbin ↦ generalUnitaryTorus_dist_lt_of_phaseBinMap_eq W hε hΦ₁ hΦ₂ hbin

/-- Ceiling packing-number bound on `generalUnitaryTorus W` in `QuantumChannelSpace d`
(, `PRL_supplement.tex:93-133`). -/
theorem packingNumber_generalUnitaryTorus_le_ceil (W : Matrix.unitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    packingNumber (generalUnitaryTorus W) ε ≤ ⌈4 * Real.pi / ε⌉₊ ^ (d - 1) := by
  have hle := packingNumber_le_of_partition (S := generalUnitaryTorus W) (ε := ε)
    (f := fun Φ : QuantumChannelSpace d ↦
      phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity)) (generalTorusPhase W Φ))
    fun _ hΦ₁ _ hΦ₂ hbin ↦ generalUnitaryTorus_dist_lt_of_phaseBinMap_eq W hε hΦ₁ hΦ₂ hbin
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- Packing-number bound on `generalUnitaryTorus W` in `QuantumChannelSpace d`
(, `PRL_supplement.tex:93-133`): for `0 < ε`,
`(packingNumber (generalUnitaryTorus W) ε : ℝ) ≤ (4 * π / ε + 1) ^ (d - 1)`. -/
theorem packingNumber_generalUnitaryTorus_le (W : Matrix.unitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (generalUnitaryTorus W) ε : ℝ) ≤ (4 * Real.pi / ε + 1) ^ (d - 1) := by
  have hnat : (packingNumber (generalUnitaryTorus W) ε : ℝ) ≤
      (⌈4 * Real.pi / ε⌉₊ : ℝ) ^ (d - 1) := by
    exact_mod_cast packingNumber_generalUnitaryTorus_le_ceil W hε
  exact hnat.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (by positivity)).le (d - 1))

/-- Strict packing-number bound on `generalUnitaryTorus W` in `QuantumChannelSpace d` for `2 ≤ d`
and `0 < ε` (, `PRL_supplement.tex:93-133`):
`(packingNumber (generalUnitaryTorus W) ε : ℝ) < (4 * π / ε + 1) ^ (d - 1)`. -/
theorem packingNumber_generalUnitaryTorus_lt (W : Matrix.unitaryGroup (Fin d) ℂ)
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (generalUnitaryTorus W) ε : ℝ) < (4 * Real.pi / ε + 1) ^ (d - 1) := by
  have hnat : (packingNumber (generalUnitaryTorus W) ε : ℝ) ≤
      (⌈4 * Real.pi / ε⌉₊ : ℝ) ^ (d - 1) := by
    exact_mod_cast packingNumber_generalUnitaryTorus_le_ceil W hε
  exact hnat.trans_lt
    (pow_lt_pow_left₀ (Nat.ceil_lt_add_one (by positivity)) (Nat.cast_nonneg _) (by omega))

theorem exitTime_matrixUnitaryEvolve_eq (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ε : ℝ) :
    exitTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε =
      exitTime (fun t ↦ diagonalChannelFlow hH.eigenvalues t (idQuantumChannel d))
        (idQuantumChannel d) ε := by
  simp only [exitTime_def, exitTimeSet_def, dist_id_matrixUnitaryEvolve_eq]

theorem recTime_matrixUnitaryEvolve_eq (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ε : ℝ) :
    recTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε =
      recTime (fun t ↦ diagonalChannelFlow hH.eigenvalues t (idQuantumChannel d))
        (idQuantumChannel d) ε := by
  simp only [recTime_def, recTimeSet_def, exitTime_matrixUnitaryEvolve_eq,
    dist_id_matrixUnitaryEvolve_eq]

/-- Finiteness of exit time on `QuantumChannelSpace d` for a general Hermitian Hamiltonian `H`
(, `PRL_supplement.tex:65-89`). -/
theorem hasFiniteExitTime_matrixUnitaryEvolve {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k_min k_max : Fin d} (hgap : hH.eigenvalues k_min < hH.eigenvalues k_max)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    HasFiniteExitTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε := by
  simpa only [hasFiniteExitTime_iff, exitTimeSet_def, dist_id_matrixUnitaryEvolve_eq] using
    hasFiniteExitTime_diagonalChannelFlow hH.eigenvalues hgap hε hε2

/-- Non-strict exit-time upper bound on `QuantumChannelSpace d` for a general Hermitian
Hamiltonian `H` (, `PRL_supplement.tex:65-89`). -/
theorem exitTime_matrixUnitaryEvolve_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k_min k_max : Fin d} (hgap : hH.eigenvalues k_min < hH.eigenvalues k_max)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    exitTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε ≤
      Real.pi * ε / (hH.eigenvalues k_max - hH.eigenvalues k_min) := by
  rw [exitTime_matrixUnitaryEvolve_eq]
  exact exitTime_diagonalChannelFlow_le hH.eigenvalues hgap hε hε2

/-- Strict exit-time upper bound on `QuantumChannelSpace d` for a general Hermitian Hamiltonian
`H` (, `PRL_supplement.tex:56, 65-89`). -/
theorem exitTime_matrixUnitaryEvolve_lt {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k_min k_max : Fin d} (hgap : hH.eigenvalues k_min < hH.eigenvalues k_max)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    exitTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε <
      Real.pi * ε / (hH.eigenvalues k_max - hH.eigenvalues k_min) := by
  rw [exitTime_matrixUnitaryEvolve_eq]
  exact exitTime_diagonalChannelFlow_lt hH.eigenvalues hgap hε hε2

/-- Non-strict recurrence bound on `QuantumChannelSpace d` for a general Hermitian Hamiltonian `H`
(, `PRL_supplement.tex:50-61`). -/
theorem matrixUnitary_recTime_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) :
    recTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε ≤
      exitTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε *
        (4 * Real.pi / ε + 1) ^ (d - 1) := by
  rw [recTime_matrixUnitaryEvolve_eq, exitTime_matrixUnitaryEvolve_eq]
  exact unitary_recTime_le hH.eigenvalues hε

/-- Strict exit-time recurrence bound on `QuantumChannelSpace d` for a general Hermitian
Hamiltonian `H` (, `PRL_supplement.tex:50-61`). -/
theorem matrixUnitary_recTime_lt {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k_min k_max : Fin d} (hgap : hH.eigenvalues k_min < hH.eigenvalues k_max)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    recTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε <
      exitTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε *
        (4 * Real.pi / ε + 1) ^ (d - 1) := by
  rw [recTime_matrixUnitaryEvolve_eq, exitTime_matrixUnitaryEvolve_eq]
  exact unitary_recTime_lt hH.eigenvalues hgap hε hε2

/-- Strict spectral-gap recurrence bound on `QuantumChannelSpace d` for a general Hermitian
Hamiltonian `H` (, `PRL_supplement.tex:50-61`). -/
theorem matrixUnitary_recTime_lt_of_eigenvalue_gap {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {k_min k_max : Fin d}
    (hgap : hH.eigenvalues k_min < hH.eigenvalues k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    recTime (matrixUnitaryEvolve H hH) (idQuantumChannel d) ε <
      (Real.pi * ε / (hH.eigenvalues k_max - hH.eigenvalues k_min)) *
        (4 * Real.pi / ε + 1) ^ (d - 1) := by
  rw [recTime_matrixUnitaryEvolve_eq]
  exact unitary_recTime_lt_of_eigenvalue_gap hH.eigenvalues hgap hε hε2

end GeneralUnitaryChannels

end Papers.arxiv_2601_10409

end
