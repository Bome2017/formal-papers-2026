module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2601_10409.RandomHamiltonianGeometric

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2601_10409.StateRecurrence

/-!
# Exponential Recurrence-Time Lower Bounds for Random Hamiltonians

This module formalizes the high-probability exponential recurrence-time lower bounds of Marcin
Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time in closed quantum systems"*
(`arXiv:2601.10409v3`, `PRL_main.tex:326-331` and
`PRL_supplement.tex:162-183, 374-415, 440-448, 504-506`), combining the moment concentration and
short-time separation results of `RandomHamiltonianSetup` with the geometric lattice-packing tail
bounds of `RandomHamiltonianGeometric`:

1. **Unitary-eigenbasis spectral Hamiltonians (`PRL_main.tex:326-331`)**:
   `spectralHamiltonian U lam` and `spectralPureState U ψ₀` for any unitary eigenbasis
   `U : Matrix.unitaryGroup (Fin d) ℂ`, together with `evolveVec_spectralHamiltonian`,
   `exitTime_spectralHamiltonian`, and `recTime_spectralHamiltonian`.
2. **Exponential recurrence-time lower bounds (Theorems S2, 3, and S3)**: midpoint time-grid union
   bound combined with Lipschitz trajectory control and short-time separation, yielding
   `thm_lower_bound_random`, `thm_lower_bound_random_prl`, `thm_lower_bound_random_eta`,
   `thm_lower_bound_random_permuted_eta`, unitary-eigenbasis spectral corollaries, concrete
   `uniformCubeMeasure d` specializations, `nonvacuous_thm_lower_bound_random_prl` on
   `uniformCubeMeasure 1200`, and `nonvacuous_thm_lower_bound_random_eta` on
   `uniformCubeMeasure 2000`.

## Main declarations

* `spectralHamiltonian`, `spectralPureState`, `evolveVec_spectralHamiltonian`,
  `exitTime_spectralHamiltonian`, `recTime_spectralHamiltonian`.
* `thm_lower_bound_random`, `thm_lower_bound_random_spectral`, `thm_lower_bound_random_cube`.
* `thm_lower_bound_random_prl`, `thm_lower_bound_random_prl_diagonal`,
  `thm_lower_bound_random_prl_spectral`, `thm_lower_bound_random_prl_cube`.
* `thm_lower_bound_random_permuted_eta`, `thm_lower_bound_random_eta`,
  `thm_lower_bound_random_eta_spectral`, `thm_lower_bound_random_eta_cube`.
* `nonvacuous_thm_lower_bound_random_prl`, `nonvacuous_thm_lower_bound_random_eta`.

## Source correspondence

*  (`PRL_supplement.tex:172-182, 374-415`) ↔
  `thm_lower_bound_random`, `thm_lower_bound_random_spectral`, `thm_lower_bound_random_cube`.
*  (`PRL_main.tex:326-331`) ↔ `thm_lower_bound_random_prl`,
  `thm_lower_bound_random_prl_diagonal`, `thm_lower_bound_random_prl_spectral`,
  `thm_lower_bound_random_prl_cube`.
*  (`PRL_supplement.tex:440-448, 504-506`) ↔
  `thm_lower_bound_random_eta`, `thm_lower_bound_random_permuted_eta`,
  `thm_lower_bound_random_eta_spectral`, `thm_lower_bound_random_eta_cube`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped ENNReal NNReal InnerProductSpace Matrix

section RecurrenceLowerBounds

/-- Hermitian Hamiltonian `U * diagonalHamiltonian lam * star U` with prescribed unitary eigenbasis
`U : Matrix.unitaryGroup (Fin d) ℂ` and real eigenvalues `lam : Fin d → ℝ`. -/
def spectralHamiltonian {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (lam : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (U : Matrix (Fin d) (Fin d) ℂ) * diagonalHamiltonian lam * star (U : Matrix (Fin d) (Fin d) ℂ)

theorem spectralHamiltonian_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (lam : Fin d → ℝ) :
    spectralHamiltonian U lam =
      (U : Matrix (Fin d) (Fin d) ℂ) * diagonalHamiltonian lam *
        star (U : Matrix (Fin d) (Fin d) ℂ) := by rfl

@[simp]
theorem spectralHamiltonian_one {d : ℕ} (lam : Fin d → ℝ) :
    spectralHamiltonian 1 lam = diagonalHamiltonian lam := by simp [spectralHamiltonian_def]

@[simp]
theorem isHermitian_spectralHamiltonian {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (lam : Fin d → ℝ) : (spectralHamiltonian U lam).IsHermitian := by
  rw [Matrix.IsHermitian, spectralHamiltonian_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    (isHermitian_diagonalHamiltonian lam).eq, mul_assoc]

private lemma inner_unitary_toEuclideanLin {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin u,
      (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hadj : LinearMap.adjoint (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin =
      (star (U : Matrix (Fin d) (Fin d) ℂ)).toEuclideanLin := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (U : Matrix (Fin d) (Fin d) ℂ)).symm
  rw [← LinearMap.adjoint_inner_right, hadj, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Unitary.coe_star_mul_self U, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Unitary matrices preserve `IsPureStateVec`. -/
theorem isPureStateVec_unitary_toEuclideanLin {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {v : EuclideanSpace ℂ (Fin d)} (hv : IsPureStateVec v) :
    IsPureStateVec ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin v) := by
  rw [isPureStateVec_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_unitary_toEuclideanLin,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ), hv.norm_eq_one]

/-- Pure state `(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀.1` whose coordinates in the
unitary eigenbasis `U` are given by `ψ₀`. -/
noncomputable def spectralPureState {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ψ₀ : PureState d) : PureState d :=
  ⟨(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀.1,
    isPureStateVec_unitary_toEuclideanLin U ψ₀.2⟩

theorem spectralPureState_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ₀ : PureState d) :
    spectralPureState U ψ₀ =
      ⟨(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀.1,
        isPureStateVec_unitary_toEuclideanLin U ψ₀.2⟩ := by rfl

@[simp]
theorem spectralPureState_coe {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ₀ : PureState d) :
    (spectralPureState U ψ₀).1 = (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀.1 := by rfl

/-- Schrödinger evolution under `spectralHamiltonian U lam` conjugates `eigenEvolveVec lam t` by
`U`. -/
theorem evolveVec_spectralHamiltonian {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (lam : Fin d → ℝ) (t : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    evolveVec (spectralHamiltonian U lam) (isHermitian_spectralHamiltonian U lam) t
        ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀) =
      (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (eigenEvolveVec lam t ψ₀) := by
  let M := spectralHamiltonian U lam
  have hM : M.IsHermitian := isHermitian_spectralHamiltonian U lam
  let Um : Matrix (Fin d) (Fin d) ℂ := U
  let e : Fin d → EuclideanSpace ℂ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  let u : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ Um.toEuclideanLin (e j)
  let w : Fin d → EuclideanSpace ℂ (Fin d) := fun k ↦ fromEigenbasis M hM (e k)
  have he_inner : ∀ (k : Fin d) (v : EuclideanSpace ℂ (Fin d)), ⟪e k, v⟫_ℂ = v k := fun k v ↦ by
    simp [e, EuclideanSpace.inner_single_left]
  have hcoord : ∀ (k : Fin d) (v : EuclideanSpace ℂ (Fin d)),
      (toEigenbasis M hM v) k = ⟪w k, v⟫_ℂ := fun k v ↦ by
    rw [← he_inner k (toEigenbasis M hM v),
      show e k = toEigenbasis M hM (w k) from (toEigenbasis_fromEigenbasis M hM (e k)).symm,
      inner_toEigenbasis]
  have hsymm_eig : (diagonalHamiltonian hM.eigenvalues).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonalHamiltonian hM.eigenvalues)
  have hMu : ∀ j : Fin d, M.toEuclideanLin (u j) = (lam j : ℂ) • u j := fun j ↦ by
    have hmul : M * Um = Um * diagonalHamiltonian lam := by
      dsimp [M, Um]; rw [spectralHamiltonian_def, mul_assoc, Unitary.coe_star_mul_self U, mul_one]
    have hDe : (diagonalHamiltonian lam).toEuclideanLin (e j) = (lam j : ℂ) • e j := by
      ext i; simp [e, diagonalHamiltonian_def, Matrix.toLpLin_apply, PiLp.single_apply, eq_comm]
    calc
      M.toEuclideanLin (u j) = (M * Um).toEuclideanLin (e j) := by
        dsimp [u]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      _ = Um.toEuclideanLin ((diagonalHamiltonian lam).toEuclideanLin (e j)) := by
        rw [hmul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = (lam j : ℂ) • u j := by rw [hDe, LinearMap.map_smul]
  have heig_e : ∀ k : Fin d,
      (diagonalHamiltonian hM.eigenvalues).toEuclideanLin (e k) =
        (hM.eigenvalues k : ℂ) • e k := fun k ↦ by
    ext i; simp [diagonalHamiltonian_def, e, Matrix.toLpLin_apply, PiLp.single_apply, eq_comm]
  have hlam_eq : ∀ j k : Fin d, ⟪w k, u j⟫_ℂ ≠ 0 → hM.eigenvalues k = lam j := fun j k hne ↦ by
    have he1 : ⟪e k, (diagonalHamiltonian hM.eigenvalues).toEuclideanLin
        (toEigenbasis M hM (u j))⟫_ℂ = (hM.eigenvalues k : ℂ) * ⟪w k, u j⟫_ℂ := by
      rw [← hsymm_eig (e k) _, heig_e k, inner_smul_left, Complex.conj_ofReal,
        he_inner k, hcoord k]
    have h1 : (hM.eigenvalues k : ℂ) * ⟪w k, u j⟫_ℂ = ⟪w k, M.toEuclideanLin (u j)⟫_ℂ := by
      rw [← he1, ← toEigenbasis_toEuclideanLin M hM (u j), he_inner k, hcoord k]
    rw [hMu j, inner_smul_right] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hne h1)
  have hexpand : ∀ v : EuclideanSpace ℂ (Fin d),
      Um.toEuclideanLin v = ∑ j : Fin d, v j • u j := fun v ↦ by
    have hv : v = ∑ j : Fin d, v j • e j := by ext i; simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ LinearMap.map_smul _ _ _
  have hto_eq : toEigenbasis M hM (Um.toEuclideanLin (eigenEvolveVec lam t ψ₀)) =
      toEigenbasis M hM (evolveVec M hM t (Um.toEuclideanLin ψ₀)) := by
    rw [toEigenbasis_evolveVec]; ext k
    rw [hcoord k, eigenEvolveVec_apply, hcoord k, hexpand (eigenEvolveVec lam t ψ₀), hexpand ψ₀,
      inner_sum, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, eigenEvolveVec_apply]
    by_cases hne : ⟪w k, u j⟫_ℂ = 0 <;> [simp [hne]; (rw [hlam_eq j k hne]; ring)]
  have hres := congrArg (fromEigenbasis M hM) hto_eq
  rw [fromEigenbasis_toEigenbasis, fromEigenbasis_toEigenbasis] at hres
  exact hres.symm

private lemma pureTraceDist_spectralHamiltonian {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (lam : Fin d → ℝ) (ψ₀ : PureState d) (t : ℝ) :
    pureTraceDist ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀.1)
        (evolveVec (spectralHamiltonian U lam) (isHermitian_spectralHamiltonian U lam) t
          ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ₀.1)) =
      pureTraceDist ψ₀.1 (eigenEvolveVec lam t ψ₀.1) := by
  rw [evolveVec_spectralHamiltonian, pureTraceDist_def, pureTraceDist_def,
    pureFidelity_def, pureFidelity_def, inner_unitary_toEuclideanLin]

/-- Exit time of `spectralHamiltonian U lam` from `spectralPureState U ψ₀` coincides identically
with the eigenbasis exit time from `ψ₀`. -/
@[simp]
theorem exitTime_spectralHamiltonian {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (lam : Fin d → ℝ) (ψ₀ : PureState d) (ε : ℝ) :
    exitTime (fun t ↦ evolvePureState (spectralHamiltonian U lam)
        (isHermitian_spectralHamiltonian U lam) t (spectralPureState U ψ₀))
        (spectralPureState U ψ₀) ε =
      exitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε := by
  rw [exitTime_def, exitTime_def]; congr 1; ext t
  simp [mem_exitTimeSet, pureTraceDist_spectralHamiltonian]

/-- Recurrence time of `spectralHamiltonian U lam` from `spectralPureState U ψ₀` coincides
identically with the eigenbasis recurrence time from `ψ₀`. -/
@[simp]
theorem recTime_spectralHamiltonian {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (lam : Fin d → ℝ) (ψ₀ : PureState d) (ε : ℝ) :
    recTime (fun t ↦ evolvePureState (spectralHamiltonian U lam)
        (isHermitian_spectralHamiltonian U lam) t (spectralPureState U ψ₀))
        (spectralPureState U ψ₀) ε =
      recTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε := by
  rw [recTime_def, recTime_def]; congr 1; ext t
  simp [mem_recTimeSet, exitTime_spectralHamiltonian, pureTraceDist_spectralHamiltonian]

private lemma prob_recTime_gt_of_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (ψ₀ : PureState d) {ε T₀ p_tail : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) (hT₀ : 1 ≤ T₀) (hp_nn : 0 ≤ p_tail)
    (htail : ∀ t : ℝ, Real.sqrt 2 / 9 < t →
      P.real {ω : Ω | pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) t ψ₀.1) < 2 * ε} ≤ p_tail) :
    1 - (T₀ / ε) * p_tail - 5 * Real.exp (-effectiveDimension ψ₀.1 / 400) ≤
      P.real {ω : Ω |
        T₀ < recTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε ∧
        exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε < 6 * ε} := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  let T : ℝ := Real.sqrt 2 / 9
  have h1_lt_s2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_lt_2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hε_lt_T : ε < T := by dsimp [T]; linarith
  have hT_lt_T₀ : T < T₀ := by dsimp [T]; linarith
  let N : ℕ := ⌈(T₀ - T) / ε⌉₊
  have hN_pos : 1 ≤ N := Nat.ceil_pos.mpr (div_pos (by linarith) hε0)
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_le_div : (N : ℝ) ≤ T₀ / ε :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ T₀ - T) hε0.le)).le.trans
      ((div_add_one hε0.ne').le.trans (div_le_div_of_nonneg_right (by linarith) hε0.le))
  let Δ : ℝ := (T₀ - T) / (N : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (by linarith) hN_rpos
  have hΔ_le_ε : Δ ≤ ε := by
    have hmul := (div_le_iff₀ hε0).mp (Nat.le_ceil ((T₀ - T) / ε))
    exact (div_le_iff₀ hN_rpos).mpr (by linarith)
  let tGrid : Fin N → ℝ := fun j ↦ T + ((j : ℝ) + 1 / 2) * Δ
  have htGrid_gt : ∀ j : Fin N, T < tGrid j := fun j ↦ by
    dsimp [tGrid]; linarith [mul_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1 / 2) hΔ_pos]
  let badGrid : Set Ω :=
    ⋃ j : Fin N, {ω : Ω | pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) (tGrid j) ψ₀.1) < 2 * ε}
  have hbadGrid_prob : P.real badGrid ≤ (T₀ / ε) * p_tail :=
    (MeasureTheory.measureReal_iUnion_fintype_le _).trans
      (((Finset.sum_le_sum fun j _ ↦ htail (tGrid j) (htGrid_gt j)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hN_le_div hp_nn))
  have hε_le_s10 : ε ≤ 1 / (9 * Real.sqrt 10) := by
    have hs10_lt : Real.sqrt 10 < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hε_hi.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hcompl_sub : {ω : Ω |
      T₀ < recTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε ∧
      exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε < 6 * ε}ᶜ ⊆
      (goodMomentEvent lam ψ₀)ᶜ ∪ badGrid := fun ω hω ↦ by
    by_cases hgood : ω ∈ goodMomentEvent lam ψ₀
    · right; by_contra hnot_bad
      have hall_grid : ∀ j : Fin N,
          2 * ε ≤ pureTraceDist ψ₀.1 (eigenEvolveVec (lam ω) (tGrid j) ψ₀.1) := fun j ↦ by
        by_contra! hlt; exact hnot_bad (Set.mem_iUnion.mpr ⟨j, hlt⟩)
      have hfin_diag : HasFiniteExitTime (fun t ↦ evolvePureState (diagonalHamiltonian (lam ω))
          (isHermitian_diagonalHamiltonian (lam ω)) t ψ₀) ψ₀ ε := by
        simpa only [evolvePureState_diagonalHamiltonian] using
          (goodMomentEvent.exitTime_gt_of_le_one_div_nine hgood hε0 (by linarith)).1
      rcases exists_state_recurrence_le (diagonalHamiltonian (lam ω))
        (isHermitian_diagonalHamiltonian (lam ω)) ψ₀ hε0 hfin_diag with
        ⟨t_ret, ht_ret_gt, _, ht_ret_dist⟩
      simp only [evolvePureState_diagonalHamiltonian] at ht_ret_gt ht_ret_dist
      obtain ⟨hexit_lt_T, hsep_T⟩ :=
        goodMomentEvent.exitTime_lt_and_separation hgood hε0 hε_le_s10
      have hall_sep : ∀ t ∈ Set.Ioc
          (exitTime (fun s ↦ eigenEvolvePureState (lam ω) s ψ₀) ψ₀ ε) T₀,
          ε < dist ψ₀ (eigenEvolvePureState (lam ω) t ψ₀) := fun t ht ↦ by
        rw [PureState.dist_eq, eigenEvolvePureState_coe]
        by_cases ht_le_T : t ≤ T
        · exact hsep_T t ⟨ht.1, ht_le_T⟩
        · have ht_gt_T : T < t := not_le.mp ht_le_T
          let j_raw : ℕ := ⌊(t - T) / Δ⌋₊
          let j : Fin N := ⟨min j_raw (N - 1), by omega⟩
          have hdist_grid : |t - tGrid j| ≤ Δ / 2 := by
            by_cases hcase : j_raw ≤ N - 1
            · have hj_eq : (j : ℝ) = (j_raw : ℝ) := congrArg Nat.cast (min_eq_left hcase)
              have hlo := mul_le_mul_of_nonneg_right
                (Nat.floor_le (div_nonneg (by linarith : 0 ≤ t - T) hΔ_pos.le)) hΔ_pos.le
              have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t - T) / Δ)) hΔ_pos
              rw [div_mul_cancel₀ _ hΔ_pos.ne'] at hlo hhi
              dsimp [tGrid]; rw [hj_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · have hj_eq : (j : ℝ) = (N : ℝ) - 1 := by
                rw [congrArg Nat.cast (min_eq_right (not_le.mp hcase).le),
                  Nat.cast_sub hN_pos, Nat.cast_one]
              have hN_le_div' : (N : ℝ) ≤ (t - T) / Δ :=
                (Nat.le_floor_iff (div_nonneg (by linarith : 0 ≤ t - T) hΔ_pos.le)).mp (by omega)
              have ht_ge_T₀ : T₀ ≤ t := by
                have hmul := mul_le_mul_of_nonneg_right hN_le_div' hΔ_pos.le
                rw [div_mul_cancel₀ _ hΔ_pos.ne', mul_div_cancel₀ _ hN_rpos.ne'] at hmul; linarith
              dsimp [tGrid]
              rw [le_antisymm ht.2 ht_ge_T₀, hj_eq, show T₀ - (T + ((N : ℝ) - 1 + 1 / 2) * Δ) =
                (T₀ - T - (N : ℝ) * Δ) + Δ / 2 by ring,
                mul_div_cancel₀ (T₀ - T) hN_rpos.ne', sub_self, zero_add,
                abs_of_pos (half_pos hΔ_pos)]
          have hlip := pureTraceDist_evolveVec_sub_le_sqrt_expectation_sq
            (isHermitian_diagonalHamiltonian (lam ω)) ψ₀.2 (tGrid j) t
          rw [evolveVec_diagonalHamiltonian, evolveVec_diagonalHamiltonian] at hlip
          have hsqrt_le1 : Real.sqrt (expectation ψ₀.1 (diagonalHamiltonian (lam ω) ^ 2)) ≤ 1 :=
            Real.sqrt_le_one.mpr (by linarith [(goodMomentEvent.variance_bounds hgood).2.2])
          have hstep_lt : pureTraceDist (eigenEvolveVec (lam ω) (tGrid j) ψ₀.1)
              (eigenEvolveVec (lam ω) t ψ₀.1) < ε := by
            linarith [mul_le_mul hsqrt_le1 (hdist_grid.trans (by linarith : Δ / 2 ≤ ε / 2))
              (abs_nonneg _) zero_le_one]
          have htri := pureTraceDist_triangle ψ₀.2 (isPureStateVec_eigenEvolveVec ψ₀.2)
            (isPureStateVec_eigenEvolveVec ψ₀.2)
            (φ := eigenEvolveVec (lam ω) t ψ₀.1) (χ := eigenEvolveVec (lam ω) (tGrid j) ψ₀.1)
          rw [pureTraceDist_comm (eigenEvolveVec (lam ω) t ψ₀.1)] at htri
          linarith [hall_grid j]
      have hs5_lt_3 : Real.sqrt 5 < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hexit_lt_6 : exitTime (fun t ↦ eigenEvolvePureState (lam ω) t ψ₀) ψ₀ ε < 6 * ε :=
        (goodMomentEvent.exitTime_lt_two_mul_sqrt_five hgood hε0 (by linarith)).trans
          (mul_lt_mul_of_pos_right (by linarith) hε0)
      exact hω ⟨lt_recTime_of_forall_gt (continuous_eigenEvolvePureState (lam ω) ψ₀)
        ⟨t_ret, ht_ret_gt, ht_ret_dist.le⟩ (hexit_lt_T.trans hT_lt_T₀) hall_sep, hexit_lt_6⟩
    · exact Or.inl hgood
  have h1 := one_sub_measureReal_le_of_compl_subset (P := P) hcompl_sub
  have h2 := MeasureTheory.measureReal_union_le (μ := P) (goodMomentEvent lam ψ₀)ᶜ badGrid
  linarith [measureReal_compl_goodMomentEvent_le h ψ₀]

private lemma one_sub_pow_sub_five_exp_le_zero {x : ℝ} (d : ℕ) (hx : x ≤ 400) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-x / 400) ≤ 0 := by
  have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hinv_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_lt
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-x / 400) := Real.exp_le_exp.mpr (by linarith)
  have hpow_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ d := by positivity
  linarith

private lemma mul_eight_div_fifteen_pow_le_three_div_four_pow {c : ℝ} {d : ℕ}
    (hc : c ≤ (45 / 32 : ℝ) ^ d) :
    c * (8 / 15 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ d := by
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [← mul_pow]; congr 1; norm_num

/-- High-probability recurrence and exit-time lower bounds for uniform superpositions
(, `PRL_supplement.tex:172-182, 374-415`): for `1 ≤ d`,
`IsUniformEigenvalues P lam`, and `0 < ε < 1 / 300`, with probability at least
`1 - (3 / 4)^d - 5 exp(-d / 400)` the recurrence and exit times from the uniform superposition
state satisfy `((1 / 300) * (1 / ε)) ^ (d - 2) < t_rec(ε)`, `t_exit(ε) < 6 * ε`, and
`(1 / 6) * t_exit(ε) * ((1 / 300) * (1 / ε)) ^ (d - 1) < t_rec(ε)`. -/
theorem thm_lower_bound_random {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-(d : ℝ) / 400) ≤
      P.real {ω : Ω |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
        exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε} := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  by_cases hd400 : d ≤ 400
  · exact (one_sub_pow_sub_five_exp_le_zero d (by exact_mod_cast hd400)).trans
      MeasureTheory.measureReal_nonneg
  · have hd401 : 401 ≤ d := by omega
    let T₀ : ℝ := (1 / 300 * (1 / ε)) ^ (d - 2)
    have hbase_gt1 : 1 < 1 / 300 * (1 / ε) := by
      rw [show 1 / 300 * (1 / ε) = 1 / (300 * ε) by ring, one_lt_div (by positivity)]
      linarith
    have hT₀_ge : 1 ≤ T₀ := one_le_pow₀ hbase_gt1.le
    let p_tail : ℝ := (80 * (2 * ε)) ^ (d - 1)
    have htail : ∀ t : ℝ, Real.sqrt 2 / 9 < t →
        P.real {ω : Ω |
          pureTraceDist (uniformSuperpositionPureState hd).1
            (eigenEvolveVec (lam ω) t (uniformSuperpositionPureState hd).1) < 2 * ε} ≤
          p_tail := fun t ht ↦ by
      rw [uniformSuperpositionPureState_coe]
      exact prop_geometric_bound hd h ht (by positivity)
    have heng := prob_recTime_gt_of_tail h (uniformSuperpositionPureState hd) hε0 hε_hi hT₀_ge
      (by dsimp [p_tail]; positivity) htail
    rw [uniformSuperpositionPureState_coe, effectiveDimension_uniformSuperpositionVec hd] at heng
    have hprod_le : (T₀ / ε) * p_tail ≤ (3 / 4 : ℝ) ^ d := by
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      have hpow : (1 / 300 * (1 / ε)) ^ (d - 2) * (80 * (2 * ε)) ^ (d - 2) =
          (8 / 15 : ℝ) ^ (d - 2) := by
        rw [← mul_pow]; congr 1; field_simp [hε0.ne']; norm_num
      have hrew : (T₀ / ε) * p_tail = (1125 / 2 : ℝ) * (8 / 15 : ℝ) ^ d := by
        dsimp [T₀, p_tail]
        rw [hd1, pow_succ, show ((1 / 300 * (1 / ε)) ^ (d - 2) / ε) *
            ((80 * (2 * ε)) ^ (d - 2) * (80 * (2 * ε))) =
            160 * ((1 / 300 * (1 / ε)) ^ (d - 2) * (80 * (2 * ε)) ^ (d - 2)) by
          field_simp [hε0.ne']; ring, hpow,
          show (8 / 15 : ℝ) ^ d = (8 / 15 : ℝ) ^ ((d - 2) + 2) by congr 1; omega, pow_add]
        ring
      rw [hrew]
      refine mul_eight_div_fifteen_pow_le_three_div_four_pow ?_
      exact (by norm_num : (1125 / 2 : ℝ) ≤ (45 / 32 : ℝ) ^ 20).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsub : {ω : Ω |
        T₀ < recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε ∧
        exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε < 6 * ε} ⊆
        {ω : Ω |
          T₀ < recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
          exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε < 6 * ε ∧
          (1 / 6) *
            exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
              (uniformSuperpositionPureState hd) ε *
            (1 / 300 * (1 / ε)) ^ (d - 1) <
            recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
              (uniformSuperpositionPureState hd) ε} := fun ω ⟨hrec, hexit⟩ ↦ by
      refine ⟨hrec, hexit, ?_⟩
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      have hT₀_pos : 0 < T₀ := by positivity
      have hpow1 : (1 / 300 * (1 / ε)) ^ (d - 1) = T₀ * (1 / 300 * (1 / ε)) := by
        dsimp [T₀]; rw [hd1, pow_succ]
      have hmul : (1 / 6) *
          exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          ε * (T₀ * (1 / 300 * (1 / ε))) := by
        rw [hpow1]
        exact mul_lt_mul_of_pos_right (by linarith) (mul_pos hT₀_pos (by positivity))
      have hsimp : ε * (T₀ * (1 / 300 * (1 / ε))) = (1 / 300) * T₀ := by
        field_simp [hε0.ne']
      linarith
    have hmono := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top P _)
    linarith

/-- Unitary-eigenbasis version of  for a Hermitian Hamiltonian
family `spectralHamiltonian (U ω) (lam ω)` with arbitrary unitary eigenbasis
`U : Ω → Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem thm_lower_bound_random_spectral {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (U : Ω → Matrix.unitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-(d : ℝ) / 400) ≤
      P.real {ω : Ω |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε ∧
        exitTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε} := by
  simpa only [recTime_spectralHamiltonian, exitTime_spectralHamiltonian] using
    thm_lower_bound_random hd h hε0 hε_hi

/-- Concrete specialization of  to `uniformCubeMeasure d`. -/
theorem thm_lower_bound_random_cube {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-(d : ℝ) / 400) ≤
      (uniformCubeMeasure d).real {ω : Fin d → ℝ |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
        exitTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε} :=
  thm_lower_bound_random hd (isUniformEigenvalues_uniformCubeMeasure d) hε0 hε_hi

private lemma three_div_four_pow_le_exp (d : ℕ) :
    (3 / 4 : ℝ) ^ d ≤ Real.exp (-(d : ℝ) / 400) := by
  calc (3 / 4 : ℝ) ^ d ≤ Real.exp (-1 / 400) ^ d :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 400 : ℝ)]) d
    _ = Real.exp (-(d : ℝ) / 400) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- (, `PRL_main.tex:326-331`): simplified PRL main
lower bound with probability `≥ 1 - 6 * exp (-d / 400)`. -/
theorem thm_lower_bound_random_prl {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - 6 * Real.exp (-(d : ℝ) / 400) ≤
      P.real {ω : Ω |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
        exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ eigenEvolvePureState (lam ω) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε} := by
  linarith [thm_lower_bound_random hd h hε0 hε_hi, three_div_four_pow_le_exp d]

/-- (, `PRL_main.tex:326-331`) stated directly in
terms of matrix Schrödinger evolution `evolvePureState (diagonalHamiltonian (lam ω))`. -/
theorem thm_lower_bound_random_prl_diagonal {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - 6 * Real.exp (-(d : ℝ) / 400) ≤
      P.real {ω : Ω |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ evolvePureState (diagonalHamiltonian (lam ω))
              (isHermitian_diagonalHamiltonian (lam ω)) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
        exitTime (fun t ↦ evolvePureState (diagonalHamiltonian (lam ω))
              (isHermitian_diagonalHamiltonian (lam ω)) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ evolvePureState (diagonalHamiltonian (lam ω))
              (isHermitian_diagonalHamiltonian (lam ω)) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ evolvePureState (diagonalHamiltonian (lam ω))
              (isHermitian_diagonalHamiltonian (lam ω)) t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε} := by
  simpa only [evolvePureState_diagonalHamiltonian] using
    thm_lower_bound_random_prl hd h hε0 hε_hi

/-- Unitary-eigenbasis version of  for a Hermitian Hamiltonian
family `spectralHamiltonian (U ω) (lam ω)` in an arbitrary unitary eigenbasis `U ω`. -/
theorem thm_lower_bound_random_prl_spectral {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (U : Ω → Matrix.unitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - 6 * Real.exp (-(d : ℝ) / 400) ≤
      P.real {ω : Ω |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε ∧
        exitTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (uniformSuperpositionPureState hd)))
            (spectralPureState (U ω) (uniformSuperpositionPureState hd)) ε} := by
  simpa only [recTime_spectralHamiltonian, exitTime_spectralHamiltonian] using
    thm_lower_bound_random_prl hd h hε0 hε_hi

/-- Concrete specialization of  to `uniformCubeMeasure d`. -/
theorem thm_lower_bound_random_prl_cube {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - 6 * Real.exp (-(d : ℝ) / 400) ≤
      (uniformCubeMeasure d).real {ω : Fin d → ℝ |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          recTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε ∧
        exitTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) ε < 6 * ε ∧
        (1 / 6) *
          exitTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          recTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) ε} :=
  thm_lower_bound_random_prl hd (isUniformEigenvalues_uniformCubeMeasure d) hε0 hε_hi

private lemma effectiveDimension_le_dim {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) : effectiveDimension ψ ≤ d := by
  have hsum2 : ∑ k : Fin d, ‖ψ k‖ ^ 2 = 1 := isPureStateVec_iff_sum_norm_sq.mp hψ
  have hpos : 0 < ∑ k : Fin d, ‖ψ k‖ ^ 4 := sum_norm_pow_four_pos_of_isPureStateVec hψ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
    (fun k ↦ ‖ψ k‖ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsum2] at hcs
  simp_rw [show ∀ k : Fin d, (‖ψ k‖ ^ 2) ^ 2 = ‖ψ k‖ ^ 4 from fun k ↦ by ring] at hcs
  rw [effectiveDimension_def]
  exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)

/-- (, `PRL_supplement.tex:440-448, 504-506`) for
`permutedSmallEffDimPureState hd hη0 hη1 σ` (`σ : Equiv.Perm (Fin d)`): for `2 ≤ d`,
`0 ≤ η ≤ 1`, `ε < 1 / 600`, and `√η < ε`, with probability at least
`1 - (3 / 4)^d - 5 exp(-d_eff / 400)`, the recurrence time exceeds
`((1 / 600) * (1 / ε)) ^ (d - 3)`. -/
theorem thm_lower_bound_random_permuted_eta {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (σ : Equiv.Perm (Fin d)) (hε_hi : ε < 1 / 600) (hε_eta : Real.sqrt η < ε) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-effectiveDimension (smallEffDimStateVec d η) / 400) ≤
      P.real {ω : Ω |
        (1 / 600 * (1 / ε)) ^ (d - 3) <
          recTime (fun t ↦ eigenEvolvePureState (lam ω) t
              (permutedSmallEffDimPureState hd hη0 hη1 σ))
            (permutedSmallEffDimPureState hd hη0 hη1 σ) ε} := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  have hε0 : 0 < ε := lt_of_le_of_lt (Real.sqrt_nonneg η) hε_eta
  by_cases hd400 : d ≤ 400
  · have hdeff_le : effectiveDimension (smallEffDimStateVec d η) ≤ 400 :=
      (effectiveDimension_le_dim (isPureStateVec_smallEffDimStateVec hd hη0 hη1)).trans
        (by exact_mod_cast hd400)
    exact (one_sub_pow_sub_five_exp_le_zero d hdeff_le).trans MeasureTheory.measureReal_nonneg
  · have hd401 : 401 ≤ d := by omega
    let T₀ : ℝ := (1 / 600 * (1 / ε)) ^ (d - 3)
    have hbase_gt1 : 1 < 1 / 600 * (1 / ε) := by
      rw [show 1 / 600 * (1 / ε) = 1 / (600 * ε) by ring, one_lt_div (by positivity)]
      linarith
    have hT₀_ge : 1 ≤ T₀ := one_le_pow₀ hbase_gt1.le
    let p_tail : ℝ := (160 * (2 * ε)) ^ (d - 2)
    have htail : ∀ t : ℝ, Real.sqrt 2 / 9 < t →
        P.real {ω : Ω |
          pureTraceDist (permutedSmallEffDimPureState hd hη0 hη1 σ).1
            (eigenEvolveVec (lam ω) t (permutedSmallEffDimPureState hd hη0 hη1 σ).1) <
              2 * ε} ≤ p_tail := fun t ht ↦ by
      rw [permutedSmallEffDimPureState_coe]
      exact prop_permuted_eta_bound hd h hη0 hη1 σ (hε_eta.trans (by linarith)) ht
    have heng := prob_recTime_gt_of_tail h (permutedSmallEffDimPureState hd hη0 hη1 σ)
      hε0 (by linarith : ε < 1 / 300) hT₀_ge (by dsimp [p_tail]; positivity) htail
    rw [permutedSmallEffDimPureState_coe, effectiveDimension_permutedSmallEffDimStateVec] at heng
    have hprod_le : (T₀ / ε) * p_tail ≤ (3 / 4 : ℝ) ^ d := by
      have hd2 : d - 2 = (d - 3) + 1 := by omega
      have hpow : (1 / 600 * (1 / ε)) ^ (d - 3) * (160 * (2 * ε)) ^ (d - 3) =
          (8 / 15 : ℝ) ^ (d - 3) := by
        rw [← mul_pow]; congr 1; field_simp [hε0.ne']; norm_num
      have hrew : (T₀ / ε) * p_tail = (16875 / 8 : ℝ) * (8 / 15 : ℝ) ^ d := by
        dsimp [T₀, p_tail]
        rw [hd2, pow_succ, show ((1 / 600 * (1 / ε)) ^ (d - 3) / ε) *
            ((160 * (2 * ε)) ^ (d - 3) * (160 * (2 * ε))) =
            320 * ((1 / 600 * (1 / ε)) ^ (d - 3) * (160 * (2 * ε)) ^ (d - 3)) by
          field_simp [hε0.ne']; ring, hpow,
          show (8 / 15 : ℝ) ^ d = (8 / 15 : ℝ) ^ ((d - 3) + 3) by congr 1; omega, pow_add]
        ring
      rw [hrew]
      refine mul_eight_div_fifteen_pow_le_three_div_four_pow ?_
      exact (by norm_num : (16875 / 8 : ℝ) ≤ (45 / 32 : ℝ) ^ 24).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hsub : {ω : Ω |
        T₀ < recTime (fun t ↦ eigenEvolvePureState (lam ω) t
            (permutedSmallEffDimPureState hd hη0 hη1 σ))
            (permutedSmallEffDimPureState hd hη0 hη1 σ) ε ∧
        exitTime (fun t ↦ eigenEvolvePureState (lam ω) t
            (permutedSmallEffDimPureState hd hη0 hη1 σ))
            (permutedSmallEffDimPureState hd hη0 hη1 σ) ε < 6 * ε} ⊆
        {ω : Ω |
          (1 / 600 * (1 / ε)) ^ (d - 3) <
            recTime (fun t ↦ eigenEvolvePureState (lam ω) t
                (permutedSmallEffDimPureState hd hη0 hη1 σ))
              (permutedSmallEffDimPureState hd hη0 hη1 σ) ε} := fun _ hω ↦ hω.1
    have hmono := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top P _)
    linarith

/-- (, `PRL_supplement.tex:440-448`): recurrence
lower bound for `smallEffDimPureState hd hη0 hη1`. -/
theorem thm_lower_bound_random_eta {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hε_hi : ε < 1 / 600) (hε_eta : Real.sqrt η < ε) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-effectiveDimension (smallEffDimStateVec d η) / 400) ≤
      P.real {ω : Ω |
        (1 / 600 * (1 / ε)) ^ (d - 3) <
          recTime (fun t ↦ eigenEvolvePureState (lam ω) t (smallEffDimPureState hd hη0 hη1))
            (smallEffDimPureState hd hη0 hη1) ε} := by
  have hrefl : permutedSmallEffDimPureState hd hη0 hη1 (Equiv.refl (Fin d)) =
      smallEffDimPureState hd hη0 hη1 := by
    apply Subtype.ext
    rw [permutedSmallEffDimPureState_coe, smallEffDimPureState_coe,
      permutedSmallEffDimStateVec_refl]
  simpa only [hrefl] using
    thm_lower_bound_random_permuted_eta hd h hη0 hη1 (Equiv.refl (Fin d)) hε_hi hε_eta

/-- Unitary-eigenbasis version of  for a Hermitian Hamiltonian
family `spectralHamiltonian (U ω) (lam ω)` in an arbitrary unitary eigenbasis `U ω`. -/
theorem thm_lower_bound_random_eta_spectral {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) (U : Ω → Matrix.unitaryGroup (Fin d) ℂ)
    {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (σ : Equiv.Perm (Fin d))
    (hε_hi : ε < 1 / 600) (hε_eta : Real.sqrt η < ε) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-effectiveDimension (smallEffDimStateVec d η) / 400) ≤
      P.real {ω : Ω |
        (1 / 600 * (1 / ε)) ^ (d - 3) <
          recTime (fun t ↦ evolvePureState (spectralHamiltonian (U ω) (lam ω))
              (isHermitian_spectralHamiltonian (U ω) (lam ω)) t
              (spectralPureState (U ω) (permutedSmallEffDimPureState hd hη0 hη1 σ)))
            (spectralPureState (U ω) (permutedSmallEffDimPureState hd hη0 hη1 σ)) ε} := by
  simpa only [recTime_spectralHamiltonian] using
    thm_lower_bound_random_permuted_eta hd h hη0 hη1 σ hε_hi hε_eta

/-- Concrete specialization of  to `uniformCubeMeasure d`. -/
theorem thm_lower_bound_random_eta_cube {d : ℕ} (hd : 2 ≤ d) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (σ : Equiv.Perm (Fin d)) (hε_hi : ε < 1 / 600)
    (hε_eta : Real.sqrt η < ε) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-effectiveDimension (smallEffDimStateVec d η) / 400) ≤
      (uniformCubeMeasure d).real {ω : Fin d → ℝ |
        (1 / 600 * (1 / ε)) ^ (d - 3) <
          recTime (fun t ↦ eigenEvolvePureState ω t (permutedSmallEffDimPureState hd hη0 hη1 σ))
            (permutedSmallEffDimPureState hd hη0 hη1 σ) ε} :=
  thm_lower_bound_random_permuted_eta hd (isUniformEigenvalues_uniformCubeMeasure d)
    hη0 hη1 σ hε_hi hε_eta

/-- Joint non-vacuity witness for  and
 on `uniformCubeMeasure 1200` at `ε = 1 / 600`: all hypotheses
hold simultaneously with probability strictly above `1 / 2`. -/
theorem nonvacuous_thm_lower_bound_random_prl :
    let hd : 1 ≤ 1200 := by norm_num
    (1 / 2 : ℝ) <
      (uniformCubeMeasure 1200).real {ω : Fin 1200 → ℝ |
        (2 : ℝ) ^ 1198 <
          recTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) (1 / 600) ∧
        exitTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
          (uniformSuperpositionPureState hd) (1 / 600) < 6 * (1 / 600) ∧
        (1 / 6) *
          exitTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) (1 / 600) *
          (2 : ℝ) ^ 1199 <
          recTime (fun t ↦ eigenEvolvePureState ω t (uniformSuperpositionPureState hd))
            (uniformSuperpositionPureState hd) (1 / 600)} := by
  intro hd
  have hprob := thm_lower_bound_random_prl_cube hd
    (by norm_num : (0 : ℝ) < 1 / 600) (by norm_num : (1 / 600 : ℝ) < 1 / 300)
  rw [show 1 / 300 * (1 / (1 / 600 : ℝ)) = (2 : ℝ) by norm_num,
    show (1200 - 2 : ℕ) = 1198 by norm_num, show (1200 - 1 : ℕ) = 1199 by norm_num,
    show -(1200 : ℕ) / (400 : ℝ) = (-3 : ℝ) by push_cast; norm_num] at hprob
  have he1 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (6.25 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have he3 : (12 : ℝ) < Real.exp 3 := by
    rw [show Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num]
    nlinarith
  have hem3 : Real.exp (-3) < 1 / 12 := by
    rw [Real.exp_neg]; exact (inv_strictAnti₀ (by norm_num) he3).trans_eq (by norm_num)
  linarith

/-- Joint non-vacuity witness for  on `uniformCubeMeasure 2000`
at `η = 1 / 1000000`, `ε = 1 / 700`: all hypotheses hold simultaneously with probability strictly
above `1 / 2`. -/
theorem nonvacuous_thm_lower_bound_random_eta :
    let hd : 2 ≤ 2000 := by norm_num
    let hη0 : (0 : ℝ) ≤ 1 / 1000000 := by norm_num
    let hη1 : (1 / 1000000 : ℝ) ≤ 1 := by norm_num
    (1 / 2 : ℝ) <
      (uniformCubeMeasure 2000).real {ω : Fin 2000 → ℝ |
        (1 / 600 * (1 / (1 / 700 : ℝ))) ^ 1997 <
          recTime (fun t ↦ eigenEvolvePureState ω t
              (permutedSmallEffDimPureState hd hη0 hη1 (Equiv.refl (Fin 2000))))
            (permutedSmallEffDimPureState hd hη0 hη1 (Equiv.refl (Fin 2000))) (1 / 700)} := by
  intro hd hη0 hη1
  have hsqrt_eta : Real.sqrt (1 / 1000000 : ℝ) = 1 / 1000 := by
    rw [show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprob := thm_lower_bound_random_eta_cube hd hη0 hη1 (Equiv.refl (Fin 2000))
    (by norm_num : (1 / 700 : ℝ) < 1 / 600) (by linarith : Real.sqrt (1 / 1000000 : ℝ) < 1 / 700)
  rw [show (2000 - 3 : ℕ) = 1997 by norm_num] at hprob
  have hdeff_gt : (1600 : ℝ) < effectiveDimension (smallEffDimStateVec 2000 (1 / 1000000)) := by
    rw [effectiveDimension_smallEffDimStateVec hd hη0 hη1]
    push_cast; norm_num
  have hexp_lt : Real.exp (-effectiveDimension (smallEffDimStateVec 2000 (1 / 1000000)) / 400) <
      1 / 49 := by
    have hlt : Real.exp (-effectiveDimension (smallEffDimStateVec 2000 (1 / 1000000)) / 400) <
        Real.exp (-4) := Real.exp_lt_exp.mpr (by linarith)
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) < Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith
    have he4 : (49 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 = Real.exp 2 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith
    have hem4 : Real.exp (-4) < 1 / 49 := by
      rw [Real.exp_neg]; exact (inv_strictAnti₀ (by norm_num) he4).trans_eq (by norm_num)
    linarith
  have hpow_lt : (3 / 4 : ℝ) ^ 2000 < 1 / 4 := by
    have h5 : (3 / 4 : ℝ) ^ 5 < 1 / 4 := by norm_num
    have hle : (3 / 4 : ℝ) ^ 2000 ≤ (3 / 4 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 5 ≤ 2000)
    exact hle.trans_lt h5
  have hsum_lt : (3 / 4 : ℝ) ^ 2000 +
      5 * Real.exp (-effectiveDimension (smallEffDimStateVec 2000 (1 / 1000000)) / 400) <
      (1 / 2 : ℝ) :=
    (add_lt_add hpow_lt (mul_lt_mul_of_pos_left hexp_lt (by norm_num))).trans (by norm_num)
  have hlhs_gt : (1 / 2 : ℝ) <
      1 - (3 / 4 : ℝ) ^ 2000 -
        5 * Real.exp (-effectiveDimension (smallEffDimStateVec 2000 (1 / 1000000)) / 400) := by
    rw [sub_sub]
    exact lt_sub_iff_add_lt.mpr
      ((add_lt_add_right hsum_lt (1 / 2 : ℝ)).trans_eq (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1))
  exact hlhs_gt.trans_le hprob

end RecurrenceLowerBounds

end Papers.arxiv_2601_10409

end
