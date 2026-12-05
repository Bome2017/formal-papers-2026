module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Papers.arxiv_2605_01494.OperatorSplitting
public import Papers.arxiv_2605_01494.RankTruncation

/-!
# Density States, Effective-Hamiltonian GKLS Splitting, and Kraus-is-King RK Stages

This module formalizes Section 1 and Section 3 (density states, Born probabilities, pure vs. mixed
states, closed-system Schrödinger equivalence, effective-Hamiltonian GKLS integrating-factor
splitting, dissipative trace contraction, and explicit Runge–Kutta Kraus-is-King stage/step factor
identities and complete positivity) of DelMastro, Appelö, and Cheng, *Completely Positive and Trace
Preserving Schemes with Tensor Train Compression for the Lindblad Equation* (`arXiv:2605.01494v1`),
under standard Lean axioms.

## Main declarations

* Born probabilities, pure vs. mixed density states, and CP trace normalization: `bornProb`,
  `bornProb_nonneg`, `bornProb_le_one`, `IsPureDensityState`, `IsMixedDensityState`,
  `isPureDensityState_or_isMixedDensityState`, `isMixedDensityState_iff_two_le_rank`,
  `pureState_rank_one`, `mixedState_of_rank_two`,
  `isDensityMatrix_traceNormalize_of_isCompletelyPositive`.
* Closed-system Schrödinger equivalence and effective-Hamiltonian GKLS splitting:
  `gklsGenerator_zero_jump`, `effectiveHamiltonian`, `jumpSuperop`,
  `isCompletelyPositive_jumpSuperop`, `gklsGenerator_eq_effective_add_jump`, `schrodingerConj`,
  `isCompletelyPositive_schrodingerConj`, `schrodingerConj_posSemidef`,
  `conjTranspose_schrodingerFlow_of_isHermitian`, `closedSystem_pureState_lindblad_equiv`,
  `trace_schrodingerConj_le`.
* Kraus-is-King low-rank CPTP Runge–Kutta stages and factor-to-density identities:
  `KikStageColIdx`, `KikFinalColIdx`, `kikStageFactors`, `kikFinalFactor`, `kikDensityStage`,
  `kikDensityStep`, `kikDensityStepNormalized`, `kikStageFactors_toDensityMatrix`,
  `kikFinalFactor_toDensityMatrix`, `kikEulerFactor_mul_conjTranspose`,
  `isCompletelyPositive_kikDensityMap`, `kikDensityStepNormalized_isDensityMatrix`,
  `explicitMidpointTableau_nonneg`.

## Source correspondence

* Section 1 (`main.tex`, lines 68–96, Eqs. (1.1)–(1.2)): `bornProb`, `bornProb_nonneg`,
  `bornProb_le_one`,
  `IsPureDensityState`, `IsMixedDensityState`, `pureState_rank_one`, `mixedState_of_rank_two`,
  `isDensityMatrix_traceNormalize_of_isCompletelyPositive`, `gklsGenerator_zero_jump`,
  `closedSystem_pureState_lindblad_equiv`.
* Section 3 (`main.tex`, lines 243–326, Algorithm 3.1 `\label{alg:kraus-is-king}`,
  Eqs. (3.1)–(3.6); Eq. (3.6) in `RankTruncation`):
  `effectiveHamiltonian`, `jumpSuperop`,
  `gklsGenerator_eq_effective_add_jump`, `kikStageFactors`, `kikFinalFactor`, `kikDensityStage`,
  `kikDensityStep`, `kikDensityStepNormalized`, `kikStageFactors_toDensityMatrix`,
  `kikFinalFactor_toDensityMatrix`, `isCompletelyPositive_kikDensityMap`,
  `kikDensityStepNormalized_isDensityMatrix`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder

namespace Papers.arxiv_2605_01494

/-! ### 1. Density Matrices, Born Probabilities, Pure vs. Mixed States, and CP Normalization -/

section DensityMatrices

variable {ι : Type*} [Fintype ι]

/-- Born-rule measurement probability $\mathrm{Prob}(x) = x^\dagger \rho x \in \mathbb{R}$
(`main.tex`, line 70). -/
def bornProb (ρ : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (ρ *ᵥ x)).re

/-- Definitional expansion of `bornProb`. -/
theorem bornProb_def (ρ : Matrix ι ι ℂ) (x : ι → ℂ) :
    bornProb ρ x = (star x ⬝ᵥ (ρ *ᵥ x)).re :=
  rfl

/-- Evaluation formula for `bornProb`. -/
@[simp, grind =]
theorem bornProb_apply (ρ : Matrix ι ι ℂ) (x : ι → ℂ) :
    bornProb ρ x = (star x ⬝ᵥ (ρ *ᵥ x)).re :=
  rfl

/-- Nonnegativity of Born probabilities `0 ≤ x† ρ x` for any positive semidefinite matrix `ρ`. -/
theorem bornProb_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (x : ι → ℂ) :
    0 ≤ bornProb ρ x :=
  (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg x)).1

/-- Born probability upper bound `x† ρ x ≤ 1` for every density matrix `ρ`
(`Matrix.IsDensityMatrix`) and unit vector `‖x‖₂ = 1`. -/
theorem bornProb_le_one {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) {x : ι → ℂ}
    (hx : (∑ i : ι, ‖x i‖ ^ 2) = 1) :
    bornProb ρ x ≤ 1 := by
  classical
  have hspec := hρ.isHermitian.spectral_theorem
  let U : Matrix.unitaryGroup ι ℂ := hρ.isHermitian.eigenvectorUnitary
  let Umat : Matrix ι ι ℂ := U
  let ev : ι → ℝ := hρ.isHermitian.eigenvalues
  have hev_nn : ∀ i : ι, 0 ≤ ev i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  have hU_star : Umatᴴ * Umat = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU_mul : Umat * Umatᴴ = 1 := by
    simpa only [Umat, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hev_sum : (∑ i : ι, ev i) = 1 := by
    have htr : ρ.trace = ∑ i : ι, (ev i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose]
      change (Umatᴴ * Umat * Matrix.diagonal (RCLike.ofReal ∘ ev)).trace = _
      rw [hU_star, Matrix.one_mul, Matrix.trace_diagonal]
      simp [ev]
    have hre := congr_arg Complex.re (hρ.trace.symm.trans htr)
    simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using hre.symm
  let y : ι → ℂ := Umatᴴ *ᵥ x
  have hy_norm : (∑ i : ι, ‖y i‖ ^ 2) = 1 := by
    have hdot : star y ⬝ᵥ y = star x ⬝ᵥ x := by
      calc star y ⬝ᵥ y = star (Umatᴴ *ᵥ x) ⬝ᵥ (Umatᴴ *ᵥ x) := rfl
        _ = (star x ᵥ* Umat) ⬝ᵥ (Umatᴴ *ᵥ x) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star x ⬝ᵥ (Umat *ᵥ (Umatᴴ *ᵥ x)) :=
            (Matrix.dotProduct_mulVec (star x) Umat (Umatᴴ *ᵥ x)).symm
        _ = star x ⬝ᵥ ((Umat * Umatᴴ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ x := by rw [hU_mul, Matrix.one_mulVec]
    have hre : (star y ⬝ᵥ y).re = (star x ⬝ᵥ x).re := congr_arg Complex.re hdot
    have hsum_eq : ∀ z : ι → ℂ, (star z ⬝ᵥ z).re = ∑ i : ι, ‖z i‖ ^ 2 := fun z ↦ by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hsum_eq y, hre, hsum_eq x, hx]
  have hborn_eq : bornProb ρ x = ∑ i : ι, ev i * ‖y i‖ ^ 2 := by
    rw [bornProb_def]
    have hmul : star x ⬝ᵥ (ρ *ᵥ x) = star y ⬝ᵥ (Matrix.diagonal (fun i ↦ (ev i : ℂ)) *ᵥ y) := by
      conv_lhs => rw [hspec]
      rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      change (star x ᵥ* Umat) ⬝ᵥ (Matrix.diagonal (fun i ↦ (ev i : ℂ)) *ᵥ y) = _
      have hstar : star x ᵥ* Umat = star y := by
        rw [← Matrix.conjTranspose_conjTranspose Umat, ← Matrix.star_mulVec]
      rw [hstar]
    rw [hmul, dotProduct]
    simp only [Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show starRingEnd ℂ (y i) * ((ev i : ℂ) * y i) =
        (ev i : ℂ) * (y i * starRingEnd ℂ (y i)) by ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hborn_eq]
  have hy_le : ∀ i : ι, ‖y i‖ ^ 2 ≤ 1 := fun i ↦ by
    have hsingle : ‖y i‖ ^ 2 ≤ ∑ j : ι, ‖y j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖y j‖) (Finset.mem_univ i)
    linarith
  calc ∑ i : ι, ev i * ‖y i‖ ^ 2
      ≤ ∑ i : ι, ev i * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hy_le i) (hev_nn i)
    _ = 1 := by simpa only [mul_one] using hev_sum

/-- A density matrix represents a *pure state* when it has matrix rank `1` (`main.tex`, line 72). -/
def IsPureDensityState (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ρ.rank = 1

/-- Definitional expansion of `IsPureDensityState`. -/
theorem isPureDensityState_def (ρ : Matrix ι ι ℂ) :
    IsPureDensityState ρ = (ρ.IsDensityMatrix ∧ ρ.rank = 1) :=
  rfl

/-- Characterization of `IsPureDensityState`. -/
@[simp, grind =]
theorem isPureDensityState_iff {ρ : Matrix ι ι ℂ} :
    IsPureDensityState ρ ↔ ρ.IsDensityMatrix ∧ ρ.rank = 1 :=
  Iff.rfl

/-- A density matrix represents a *mixed state* when it does not have rank `1`
(`main.tex`, line 72). -/
def IsMixedDensityState (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ρ.rank ≠ 1

/-- Definitional expansion of `IsMixedDensityState`. -/
theorem isMixedDensityState_def (ρ : Matrix ι ι ℂ) :
    IsMixedDensityState ρ = (ρ.IsDensityMatrix ∧ ρ.rank ≠ 1) :=
  rfl

/-- Characterization of `IsMixedDensityState`. -/
@[simp, grind =]
theorem isMixedDensityState_iff {ρ : Matrix ι ι ℂ} :
    IsMixedDensityState ρ ↔ ρ.IsDensityMatrix ∧ ρ.rank ≠ 1 :=
  Iff.rfl

/-- Every density matrix is either a pure state or a mixed state, and never both. -/
theorem isPureDensityState_or_isMixedDensityState {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (IsPureDensityState ρ ∨ IsMixedDensityState ρ) ∧
      ¬ (IsPureDensityState ρ ∧ IsMixedDensityState ρ) := by
  refine ⟨?_, fun ⟨hp, hm⟩ ↦ hm.2 hp.2⟩
  by_cases hr : ρ.rank = 1
  · exact Or.inl ⟨hρ, hr⟩
  · exact Or.inr ⟨hρ, hr⟩

/-- Every density matrix has positive rank `1 ≤ ρ.rank` (since `Tr(ρ) = 1 ≠ 0`). -/
theorem rank_pos_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    1 ≤ ρ.rank := by
  have hne : ρ ≠ 0 := fun h0 ↦ by
    have htr := hρ.trace
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  exact Nat.one_le_iff_ne_zero.mpr fun hr0 ↦ hne (by
    have hspan : Submodule.span ℂ (Set.range ρ.col) = ⊥ := by
      rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hr0
      exact hr0
    ext i j
    have hcol_mem : ρ.col j ∈ (⊥ : Submodule ℂ (ι → ℂ)) := by
      rw [← hspan]; exact Submodule.subset_span (Set.mem_range_self j)
    rw [Submodule.mem_bot] at hcol_mem
    simpa using congr_fun hcol_mem i)

/-- A density matrix is a mixed state if and only if `2 ≤ ρ.rank`. -/
theorem isMixedDensityState_iff_two_le_rank {ρ : Matrix ι ι ℂ} :
    IsMixedDensityState ρ ↔ ρ.IsDensityMatrix ∧ 2 ≤ ρ.rank := by
  rw [isMixedDensityState_iff]
  refine ⟨fun ⟨hρ, hne⟩ ↦ ⟨hρ, ?_⟩, fun ⟨hρ, h2⟩ ↦ ⟨hρ, by omega⟩⟩
  have h1 := rank_pos_of_isDensityMatrix hρ
  omega

/-- A pure outer-product state `ρ = v v†` with `‖v‖₂ = 1` is a rank-1 pure density state. -/
theorem pureState_rank_one {v : ι → ℂ} (hv : (∑ i : ι, ‖v i‖ ^ 2) = 1) :
    IsPureDensityState (Matrix.vecMulVec v (star v)) := by
  let ρ : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)
  have hH : ρ.IsHermitian := by
    ext i j; simp only [ρ, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', star_star]
    ring
  have hpsd : ρ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun w ↦ ?_
    have hdot : star w ⬝ᵥ (ρ *ᵥ w) =
        (∑ i : ι, star (w i) * v i) * star (∑ i : ι, star (w i) * v i) := by
      simp only [dotProduct, Matrix.mulVec, ρ, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
        star_mul', star_star]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, RCLike.star_def, Complex.mul_conj]
    exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  have htr : ρ.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, ρ, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    exact_mod_cast hv
  have hdens : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩
  exact ⟨hdens, le_antisymm (Matrix.rank_vecMulVec_le v (star v))
    (rank_pos_of_isDensityMatrix hdens)⟩

/-- Convex mixture `(1 / 2) • (e₀ e₀† + e₁ e₁†)` on distinct basis vectors gives a rank-2 mixed
density state. -/
theorem mixedState_of_rank_two [DecidableEq ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    let ρ : Matrix ι ι ℂ :=
      (1 / 2 : ℂ) • (Matrix.single i₀ i₀ 1 + Matrix.single i₁ i₁ 1)
    IsMixedDensityState ρ ∧ ρ.rank = 2 := by
  intro ρ
  have hH : ρ.IsHermitian := by
    ext a b
    simp only [ρ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      star_one, RCLike.star_def, map_div₀, map_one, map_ofNat]
  have hmulVec_eq : ∀ w : ι → ℂ,
      ρ *ᵥ w = ((1 / 2 : ℂ) * w i₀) • Pi.single i₀ (1 : ℂ) +
        ((1 / 2 : ℂ) * w i₁) • Pi.single i₁ (1 : ℂ) := fun w ↦ by
    ext k
    simp only [ρ, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk0 : k = i₀ <;> by_cases hk1 : k = i₁
    · exact False.elim (hne (hk0.symm.trans hk1))
    · rw [hk0, Finset.sum_eq_single i₀]
      · simp [hne.symm]
      · intro y _ hy; simp [Ne.symm hy, hne.symm]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    · rw [hk1, Finset.sum_eq_single i₁]
      · simp [hne]
      · intro y _ hy; simp [hne, Ne.symm hy]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    · simp only [Pi.single_apply, hk0, hk1, ↓reduceIte, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hk0, Ne.symm hk1]
  have hpsd : ρ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun w ↦ ?_
    have hdot : star w ⬝ᵥ (ρ *ᵥ w) =
        (1 / 2 : ℂ) * (star (w i₀) * w i₀ + star (w i₁) * w i₁) := by
      rw [hmulVec_eq w, dotProduct]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₁]
      · simp; ring
      · intro x _ hx; simp [hx]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
      · intro x _ hx; simp [hx]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    rw [hdot]
    have hs0 : 0 ≤ star (w i₀) * w i₀ := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    have hs1 : 0 ≤ star (w i₁) * w i₁ := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [Complex.nonneg_iff]; exact ⟨by norm_num, by norm_num⟩
    exact mul_nonneg hhalf (add_nonneg hs0 hs1)
  have htr : ρ.trace = 1 := by
    simp only [ρ, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_single_eq_same, smul_eq_mul]
    norm_num
  have hrk : ρ.rank = 2 := by
    let v₀ : ι → ℂ := Pi.single i₀ 1
    let v₁ : ι → ℂ := Pi.single i₁ 1
    have hrange : LinearMap.range ρ.mulVecLin = Submodule.span ℂ ({v₀, v₁} : Set (ι → ℂ)) := by
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_pair]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨(1 / 2 : ℂ) * w i₀, (1 / 2 : ℂ) * w i₁, hw ▸ (hmulVec_eq w).symm⟩, ?_⟩
      rintro ⟨a, b, rfl⟩
      refine ⟨(2 : ℂ) • (a • v₀ + b • v₁), ?_⟩
      rw [hmulVec_eq]; simp [v₀, v₁, hne, hne.symm]
    have hli : LinearIndepOn ℂ id ({v₀, v₁} : Set (ι → ℂ)) := by
      rw [linearIndepOn_iff]
      intro l hl hsum
      have h0 : l v₀ = 0 := by
        have hv := congr_fun hsum i₀
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
          Finset.sum_eq_single v₀] at hv
        · simpa [v₀] using hv
        · intro x hx hne0
          rcases hl hx with rfl | rfl
          · exact False.elim (hne0 rfl)
          · simp [v₁, hne]
        · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
      have h1 : l v₁ = 0 := by
        have hv := congr_fun hsum i₁
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
          Finset.sum_eq_single v₁] at hv
        · simpa [v₁] using hv
        · intro x hx hne1
          rcases hl hx with rfl | rfl
          · simp [v₀, hne.symm]
          · exact False.elim (hne1 rfl)
        · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
      ext x
      by_cases hx : x ∈ l.support
      · rcases hl hx with rfl | rfl
        · exact h0
        · exact h1
      · exact Finsupp.notMem_support_iff.mp hx
    have hne_vec : v₀ ≠ v₁ := fun h ↦ by
      have hv := congr_fun h i₀; simp [v₀, v₁, hne] at hv
    have hrank_eq : ρ.rank = Module.finrank ℂ (LinearMap.range ρ.mulVecLin) := by
      rw [Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin]
    rw [hrank_eq, hrange, finrank_span_set_eq_card hli]
    simp [Set.toFinset_insert, Set.toFinset_singleton, Finset.card_pair hne_vec]
  have hdens : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩
  exact ⟨⟨hdens, by omega⟩, hrk⟩

/-- Trace normalization of any nonzero output of a completely positive map (`main.tex`, line 95,
Eq. (1.2)): if `𝒢` is completely positive, `ρ ≥ 0`, and `𝒢 ρ ≠ 0`, then `(Tr(𝒢 ρ))⁻¹ • 𝒢 ρ` is
a unit-trace positive semidefinite density matrix (`Matrix.IsDensityMatrix`). -/
theorem isDensityMatrix_traceNormalize_of_isCompletelyPositive
    {𝒢 : Module.End ℂ (Matrix ι ι ℂ)} (h𝒢 : Matrix.IsCompletelyPositive 𝒢)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hne : 𝒢 ρ ≠ 0) :
    (((𝒢 ρ).trace)⁻¹ • 𝒢 ρ).IsDensityMatrix := by
  let σ := 𝒢 ρ
  have hσ : σ.PosSemidef := h𝒢.posSemidef hρ
  have hre_pos : 0 < σ.trace.re := hσ.re_trace_pos_of_ne_zero hne
  have him_zero : σ.trace.im = 0 := (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm
  have htr_real : σ.trace = (σ.trace.re : ℂ) := Complex.ext rfl him_zero
  have htr_ne : σ.trace ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.re h0; rw [Complex.zero_re] at this; linarith
  have hinv_nn : (0 : ℂ) ≤ (σ.trace)⁻¹ := by
    rw [htr_real, ← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hre_pos).le, rfl⟩
  refine Matrix.isDensityMatrix_iff.mpr ⟨hσ.smul hinv_nn, ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

end DensityMatrices

/-! ### 2. Closed-System Reduction and Effective-Hamiltonian GKLS Splitting -/

section EffectiveHamiltonianAlgebra

variable {ι : Type*} [Fintype ι] {P : ℕ}

/-- When all jump operators vanish (`L = 0`), the GKLS generator reduces to the closed-system
von Neumann–Liouville commutator `-i (H ρ - ρ H)` (`main.tex`, lines 78–83, Eq. (1.1)). -/
@[grind =]
theorem gklsGenerator_zero_jump (H : Matrix ι ι ℂ) (P : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix.gklsGenerator H (0 : Fin P → Matrix ι ι ℂ) ρ =
      (-Complex.I) • (H * ρ - ρ * H) := by
  simp [Matrix.gklsGenerator_apply]

/-- Non-Hermitian effective Hamiltonian $H_{\mathrm{eff}} = H + \frac{1}{2i} \sum_j L_j^\dagger L_j$
(`main.tex`, Eq. (3.3) `\label{eqn:H-eff}`). -/
def effectiveHamiltonian (H : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  H + ((1 / (2 * Complex.I) : ℂ)) • ∑ j : Fin P, (L j)ᴴ * L j

/-- Definitional expansion of `effectiveHamiltonian`. -/
theorem effectiveHamiltonian_def (H : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ) :
    effectiveHamiltonian H L = H + ((1 / (2 * Complex.I) : ℂ)) • ∑ j : Fin P, (L j)ᴴ * L j :=
  rfl

/-- Alternative form showing $-i H_{\mathrm{eff}} = -i H - \frac{1}{2} \sum_j L_j^\dagger L_j$. -/
theorem neg_I_smul_effectiveHamiltonian (H : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ) :
    (-Complex.I) • effectiveHamiltonian H L =
      (-Complex.I) • H - (1 / 2 : ℂ) • ∑ j : Fin P, (L j)ᴴ * L j := by
  have hcoef : (-Complex.I) * (1 / (2 * Complex.I) : ℂ) = -(1 / 2 : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
  rw [effectiveHamiltonian_def, smul_add, smul_smul, hcoef, neg_smul, sub_eq_add_neg, neg_smul]

/-- Conjugate-transpose identity $(-i H_{\mathrm{eff}})^\dagger = i H - \frac{1}{2} \sum_j
L_j^\dagger L_j$ when $H$ is Hermitian. -/
theorem conjTranspose_neg_I_smul_effectiveHamiltonian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : Fin P → Matrix ι ι ℂ) :
    ((-Complex.I) • effectiveHamiltonian H L)ᴴ =
      Complex.I • H - (1 / 2 : ℂ) • ∑ j : Fin P, (L j)ᴴ * L j := by
  rw [neg_I_smul_effectiveHamiltonian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, RCLike.star_def, map_neg, Complex.conj_I, neg_neg, hH.eq,
    map_div₀, map_one, map_ofNat, Matrix.conjTranspose_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Pure dissipative jump superoperator $\mathcal{L}_L(\rho) = \sum_{j=0}^{P-1} L_j \rho
L_j^\dagger$. -/
def jumpSuperop (L : Fin P → Matrix ι ι ℂ) : Module.End ℂ (Matrix ι ι ℂ) where
  toFun ρ := ∑ j : Fin P, L j * ρ * (L j)ᴴ
  map_add' ρ₁ ρ₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional expansion of `jumpSuperop`. -/
theorem jumpSuperop_def (L : Fin P → Matrix ι ι ℂ) :
    ⇑(jumpSuperop L) = fun ρ ↦ ∑ j : Fin P, L j * ρ * (L j)ᴴ :=
  rfl

/-- Evaluation of `jumpSuperop`. -/
@[simp, grind =]
theorem jumpSuperop_apply (L : Fin P → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    jumpSuperop L ρ = ∑ j : Fin P, L j * ρ * (L j)ᴴ :=
  rfl

/-- The jump superoperator $\mathcal{L}_L$ is completely positive. -/
theorem isCompletelyPositive_jumpSuperop (L : Fin P → Matrix ι ι ℂ) :
    Matrix.IsCompletelyPositive (jumpSuperop L) :=
  Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose L fun _ ↦ rfl

/-- Integrating-factor GKLS decomposition: for Hermitian $H$ and $H_{\mathrm{eff}} = H +
\frac{1}{2i}\sum_j L_j^\dagger L_j$,
$$\mathcal{L}_{H,L}(\rho) = (-i H_{\mathrm{eff}})\rho + \rho (-i H_{\mathrm{eff}})^\dagger +
\mathcal{L}_L(\rho).$$ -/
theorem gklsGenerator_eq_effective_add_jump {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : Fin P → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix.gklsGenerator H L ρ =
      (-Complex.I) • effectiveHamiltonian H L * ρ +
        ρ * ((-Complex.I) • effectiveHamiltonian H L)ᴴ + jumpSuperop L ρ := by
  rw [Matrix.gklsGenerator_apply, conjTranspose_neg_I_smul_effectiveHamiltonian hH,
    neg_I_smul_effectiveHamiltonian, jumpSuperop_apply, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
    Finset.mul_sum]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    neg_mul, Matrix.mul_assoc]
  have hsum : (-(1 / 2 : ℂ) * ∑ x : Fin P, ((L x)ᴴ * (L x * ρ)) a b) +
      (-(1 / 2 : ℂ) * ∑ x : Fin P, (ρ * ((L x)ᴴ * L x)) a b) +
      ∑ x : Fin P, (L x * (ρ * (L x)ᴴ)) a b =
      ∑ x : Fin P, ((L x * (ρ * (L x)ᴴ)) a b -
        (1 / 2 : ℂ) * (((L x)ᴴ * (L x * ρ)) a b + (ρ * ((L x)ᴴ * L x)) a b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination -hsum

end EffectiveHamiltonianAlgebra

section EffectiveHamiltonianFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ}

/-- Exact Schrödinger/effective-Hamiltonian conjugation superoperator
$\mathcal{U}_t(\rho) = U_t \rho U_t^\dagger$ where $U_t = \exp(-i t H_{\mathrm{eff}})$. -/
def schrodingerConj (t : ℝ) (Heff : Matrix ι ι ℂ) : Module.End ℂ (Matrix ι ι ℂ) :=
  singleKrausMap (schrodingerFlow t Heff)

/-- Definitional expansion of `schrodingerConj`. -/
theorem schrodingerConj_def (t : ℝ) (Heff : Matrix ι ι ℂ) :
    ⇑(schrodingerConj t Heff) = fun ρ ↦ schrodingerFlow t Heff * ρ * (schrodingerFlow t Heff)ᴴ :=
  rfl

/-- Evaluation of `schrodingerConj`. -/
@[simp, grind =]
theorem schrodingerConj_apply (t : ℝ) (Heff ρ : Matrix ι ι ℂ) :
    schrodingerConj t Heff ρ = schrodingerFlow t Heff * ρ * (schrodingerFlow t Heff)ᴴ :=
  rfl

/-- At `t = 0`, `schrodingerConj 0 Heff ρ = ρ`. -/
@[grind =]
theorem schrodingerConj_zero (Heff ρ : Matrix ι ι ℂ) :
    schrodingerConj 0 Heff ρ = ρ := by
  rw [schrodingerConj_apply, schrodingerFlow_zero, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one]

/-- Every effective-Hamiltonian conjugation map $\rho \mapsto U_t \rho U_t^\dagger$ is completely
positive. -/
theorem isCompletelyPositive_schrodingerConj (t : ℝ) (Heff : Matrix ι ι ℂ) :
    Matrix.IsCompletelyPositive (schrodingerConj t Heff) :=
  isCompletelyPositive_singleKrausMap (schrodingerFlow t Heff)

/-- Positive semidefiniteness preservation $\rho \ge 0 \implies U_t \rho U_t^\dagger \ge 0$. -/
theorem schrodingerConj_posSemidef (t : ℝ) (Heff : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (schrodingerConj t Heff ρ).PosSemidef :=
  (isCompletelyPositive_schrodingerConj t Heff).posSemidef hρ

/-- Continuous ℝ-linear isometry `M ↦ Mᴴ` on `Matrix ι ι ℂ` equipped with the Frobenius norm. -/
def conjTransposeCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Mᴴ
      map_add' := fun A B ↦ Matrix.conjTranspose_add A B
      map_smul' := fun r A ↦ by
        change ((r : ℂ) • A)ᴴ = (r : ℂ) • Aᴴ
        rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal] }
    1 (fun M ↦ by
      change ‖Mᴴ‖ ≤ 1 * ‖M‖
      rw [Matrix.frobenius_norm_conjTranspose, one_mul])

@[simp, grind =]
theorem conjTransposeCLM_apply (M : Matrix ι ι ℂ) : conjTransposeCLM M = Mᴴ :=
  rfl

/-- Continuity of `s ↦ schrodingerFlow s Heff` in the Frobenius norm topology. -/
theorem continuous_schrodingerFlow (Heff : Matrix ι ι ℂ) :
    Continuous (fun s : ℝ ↦ schrodingerFlow s Heff) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_schrodingerFlow Heff t).continuousAt

/-- When `H` is Hermitian, `(schrodingerFlow t H)ᴴ = schrodingerFlow (-t) H`. -/
theorem conjTranspose_schrodingerFlow_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) : (schrodingerFlow t H)ᴴ = schrodingerFlow (-t) H := by
  let S : Matrix ι ι ℂ := (-Complex.I * (t : ℂ)) • H
  have hSstar : Sᴴ = (-Complex.I * ((-t : ℝ) : ℂ)) • H := by
    dsimp [S]
    rw [Matrix.conjTranspose_smul, hH.eq, RCLike.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg]
    congr 1; ring
  have hpow : ∀ m : ℕ, (S ^ m)ᴴ = (Sᴴ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.conjTranspose_mul, ih, pow_succ']
  have h1 : HasSum (fun m : ℕ ↦ conjTransposeCLM (((m.factorial : ℂ)⁻¹) • (S ^ m)))
      ((NormedSpace.exp S)ᴴ) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL conjTransposeCLM
  have h2 : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • ((Sᴴ) ^ m))
      (NormedSpace.exp (Sᴴ)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Sᴴ)
  have hterm : ∀ m : ℕ, conjTransposeCLM (((m.factorial : ℂ)⁻¹) • (S ^ m)) =
      ((m.factorial : ℂ)⁻¹) • ((Sᴴ) ^ m) := fun m ↦ by
    change (((m.factorial : ℂ)⁻¹) • (S ^ m))ᴴ = _
    rw [Matrix.conjTranspose_smul, hpow m, RCLike.star_def, map_inv₀, Complex.conj_natCast]
  simp_rw [hterm] at h1
  rw [schrodingerFlow_def, schrodingerFlow_def, ← hSstar]
  exact h1.unique h2

/-- Unitarity `(schrodingerFlow t H)ᴴ * schrodingerFlow t H = 1` for Hermitian `H`. -/
theorem conjTranspose_mul_schrodingerFlow_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) : (schrodingerFlow t H)ᴴ * schrodingerFlow t H = 1 := by
  rw [conjTranspose_schrodingerFlow_of_isHermitian hH t, schrodingerFlow_mul_neg]

/-- Derivative of $t \mapsto \exp(-i t H_{\mathrm{eff}}) \rho \exp(-i t H_{\mathrm{eff}})^\dagger$
for general matrix $H_{\mathrm{eff}}$. -/
theorem hasDerivAt_schrodingerConj (Heff ρ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerConj s Heff ρ)
      ((-Complex.I) • Heff * schrodingerConj t Heff ρ +
        schrodingerConj t Heff ρ * ((-Complex.I) • Heff)ᴴ) t := by
  have hdU : HasDerivAt (fun s : ℝ ↦ schrodingerFlow s Heff)
      ((-Complex.I) • Heff * schrodingerFlow t Heff) t :=
    hasDerivAt_schrodingerFlow Heff t
  have hdUstar : HasDerivAt (fun s : ℝ ↦ (schrodingerFlow s Heff)ᴴ)
      ((-Complex.I) • Heff * schrodingerFlow t Heff)ᴴ t := by
    have hcomp := (conjTransposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t hdU
    exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
  have hd_prod := (hdU.mul_const ρ).mul hdUstar
  refine hd_prod.congr_deriv ?_
  rw [Matrix.conjTranspose_mul]
  change ((-Complex.I) • Heff * schrodingerFlow t Heff) * ρ * (schrodingerFlow t Heff)ᴴ +
      schrodingerFlow t Heff * ρ * ((schrodingerFlow t Heff)ᴴ * ((-Complex.I) • Heff)ᴴ) =
    (-Complex.I) • Heff * (schrodingerFlow t Heff * ρ * (schrodingerFlow t Heff)ᴴ) +
      (schrodingerFlow t Heff * ρ * (schrodingerFlow t Heff)ᴴ) * ((-Complex.I) • Heff)ᴴ
  simp only [Matrix.mul_assoc]

/-- Equivalence of Lindblad and Schrödinger dynamics when all jump operators vanish (`L = 0`) and
the system starts in a pure state (`main.tex`, line 83): for Hermitian `H` and evolved ket
`ψ(t) = exp(-i t H) ψ₀`, the outer product `ρ(t) = ψ(t) ψ(t)†` equals `schrodingerConj t H
(ψ₀ ψ₀†)`, satisfies the Lindblad equation `dρ/dt = ℒ_{H, 0}(ρ(t))`, and remains a rank-1 pure
density state for all `t : ℝ` whenever `‖ψ₀‖₂ = 1`. -/
theorem closedSystem_pureState_lindblad_equiv {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (P : ℕ) (ψ₀ : ι → ℂ) :
    let ψ : ℝ → ι → ℂ := fun t ↦ schrodingerFlow t H *ᵥ ψ₀
    let ρ : ℝ → Matrix ι ι ℂ := fun t ↦ Matrix.vecMulVec (ψ t) (star (ψ t))
    (∀ t : ℝ, ρ t = schrodingerConj t H (Matrix.vecMulVec ψ₀ (star ψ₀))) ∧
      (∀ t : ℝ, HasDerivAt ρ (Matrix.gklsGenerator H (0 : Fin P → Matrix ι ι ℂ) (ρ t)) t) ∧
      (((∑ i : ι, ‖ψ₀ i‖ ^ 2) = 1) → ∀ t : ℝ, IsPureDensityState (ρ t)) := by
  intro ψ ρ
  have houter : ∀ t : ℝ, ρ t = schrodingerConj t H (Matrix.vecMulVec ψ₀ (star ψ₀)) := fun t ↦ by
    ext a b
    simp only [ρ, ψ, schrodingerConj_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨houter, fun t ↦ ?_, fun hnorm t ↦ ?_⟩
  · have hd := (hasDerivAt_schrodingerConj H
      (Matrix.vecMulVec ψ₀ (star ψ₀)) t).congr_of_eventuallyEq (Filter.Eventually.of_forall houter)
    refine hd.congr_deriv ?_
    rw [← houter t, gklsGenerator_zero_jump, Matrix.conjTranspose_smul, hH.eq, RCLike.star_def,
      map_neg, Complex.conj_I, neg_neg, smul_sub, Matrix.smul_mul, Matrix.mul_smul,
      sub_eq_add_neg, ← neg_smul, neg_neg]
  · refine pureState_rank_one ?_
    have hunit : (schrodingerFlow t H)ᴴ * schrodingerFlow t H = 1 :=
      conjTranspose_mul_schrodingerFlow_of_isHermitian hH t
    have hdot : star (ψ t) ⬝ᵥ ψ t = star ψ₀ ⬝ᵥ ψ₀ := by
      calc star (ψ t) ⬝ᵥ ψ t
          = (star ψ₀ ᵥ* (schrodingerFlow t H)ᴴ) ⬝ᵥ (schrodingerFlow t H *ᵥ ψ₀) := by
            rw [Matrix.star_mulVec]
        _ = star ψ₀ ⬝ᵥ ((schrodingerFlow t H)ᴴ *ᵥ (schrodingerFlow t H *ᵥ ψ₀)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star ψ₀ ⬝ᵥ (((schrodingerFlow t H)ᴴ * schrodingerFlow t H) *ᵥ ψ₀) := by
            rw [Matrix.mulVec_mulVec]
        _ = star ψ₀ ⬝ᵥ ψ₀ := by rw [hunit, Matrix.one_mulVec]
    have hsum_eq : ∀ z : ι → ℂ, (star z ⬝ᵥ z).re = ∑ i : ι, ‖z i‖ ^ 2 := fun z ↦ by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hsum_eq (ψ t), congr_arg Complex.re hdot, hsum_eq ψ₀, hnorm]

private lemma continuous_finset_sum_core {α M β : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset β) {f : β → α → M} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self _ _)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Trace derivative of $t \mapsto \exp(-i t H_{\mathrm{eff}}) \rho \exp(-i t
H_{\mathrm{eff}})^\dagger$ equals $-\mathrm{Tr}((\sum_j L_j^\dagger L_j)\, \mathcal{U}_t(\rho))
\le 0$ when $H_{\mathrm{eff}} = H + \frac{1}{2i}\sum_j L_j^\dagger L_j$ with $H$ Hermitian and
$\rho \ge 0$, establishing dissipative trace contraction for $t \ge 0$. -/
theorem trace_schrodingerConj_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : Fin P → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (schrodingerConj t (effectiveHamiltonian H L) ρ).trace.re ≤ ρ.trace.re := by
  let Heff := effectiveHamiltonian H L
  let Q : Matrix ι ι ℂ := ∑ j : Fin P, (L j)ᴴ * L j
  have hQpsd : Q.PosSemidef := by
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun j _ ↦ Matrix.posSemidef_conjTranspose_mul_self (L j)
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M.trace.re
      map_add' := fun A B ↦ by rw [Matrix.trace_add, Complex.add_re]
      map_smul' := fun r A ↦ by
        change ((r : ℂ) • A).trace.re = r * A.trace.re
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      cont := by
        have htr : Continuous fun M : Matrix ι ι ℂ ↦ ∑ i : ι, (M i i).re :=
          continuous_finset_sum_core _ fun i _ ↦
            Complex.continuous_re.comp (continuous_id.matrix_elem i i)
        simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr }
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (schrodingerConj u Heff ρ).trace.re)
      ((-Complex.I) • Heff * schrodingerConj s Heff ρ +
        schrodingerConj s Heff ρ * ((-Complex.I) • Heff)ᴴ).trace.re s := fun s ↦
    trCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_schrodingerConj Heff ρ s)
  have hnonpos : ∀ s : ℝ,
      ((-Complex.I) • Heff * schrodingerConj s Heff ρ +
        schrodingerConj s Heff ρ * ((-Complex.I) • Heff)ᴴ).trace.re ≤ 0 := fun s ↦ by
    let σ := schrodingerConj s Heff ρ
    have hσ : σ.PosSemidef := schrodingerConj_posSemidef s Heff hρ
    have htrace_eq : ((-Complex.I) • Heff * σ + σ * ((-Complex.I) • Heff)ᴴ).trace =
        -(Q * σ).trace := by
      rw [Matrix.trace_add, conjTranspose_neg_I_smul_effectiveHamiltonian hH,
        neg_I_smul_effectiveHamiltonian, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm H σ, Matrix.trace_mul_comm σ Q]
      simp only [smul_eq_mul]
      change (-Complex.I * (σ * H).trace - (1 / 2 : ℂ) * (Q * σ).trace) +
          (Complex.I * (σ * H).trace - (1 / 2 : ℂ) * (Q * σ).trace) = -(Q * σ).trace
      ring
    rw [htrace_eq, Complex.neg_re]
    have hQspec := hQpsd.isHermitian.spectral_theorem
    let U : Matrix.unitaryGroup ι ℂ := hQpsd.isHermitian.eigenvectorUnitary
    let Umat : Matrix ι ι ℂ := U
    let ev : ι → ℝ := hQpsd.isHermitian.eigenvalues
    have hev_nn : ∀ i : ι, 0 ≤ ev i := fun i ↦ hQpsd.eigenvalues_nonneg i
    let σ' : Matrix ι ι ℂ := Umatᴴ * σ * Umat
    have hσ'_nn : ∀ i : ι, 0 ≤ (σ' i i).re := fun i ↦ by
      have hdot := (hσ.conjTranspose_mul_mul_same Umat).dotProduct_mulVec_nonneg (Pi.single i 1)
      have helem : star (Pi.single i (1 : ℂ)) ⬝ᵥ (σ' *ᵥ Pi.single i 1) = σ' i i := by
        simp [σ', Matrix.mulVec_single]
      rw [helem, Complex.nonneg_iff] at hdot
      exact hdot.1
    have htr_eq : (Q * σ).trace = ∑ i : ι, (ev i : ℂ) * σ' i i := by
      conv_lhs => rw [hQspec, Unitary.conjStarAlgAut_apply]
      rw [Matrix.star_eq_conjTranspose]
      change (Umat * Matrix.diagonal (RCLike.ofReal ∘ ev) * Umatᴴ * σ).trace = _
      have hassoc1 : Umat * Matrix.diagonal (RCLike.ofReal ∘ ev) * Umatᴴ * σ =
          Umat * (Matrix.diagonal (RCLike.ofReal ∘ ev) * Umatᴴ * σ) := by
        simp only [Matrix.mul_assoc]
      have hassoc2 : Matrix.diagonal (RCLike.ofReal ∘ ev) * Umatᴴ * σ * Umat =
          Matrix.diagonal (RCLike.ofReal ∘ ev) * σ' := by
        simp only [σ', Matrix.mul_assoc]
      rw [hassoc1, Matrix.trace_mul_comm Umat, hassoc2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply]
      rfl
    have hnn : 0 ≤ (Q * σ).trace.re := by
      rw [htr_eq, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hev_nn i) (hσ'_nn i)
    linarith
  have hanti : Antitone (fun u : ℝ ↦ (schrodingerConj u Heff ρ).trace.re) :=
    antitone_of_deriv_nonpos (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv ▸ hnonpos s)
  simpa only [schrodingerConj_zero] using hanti ht

end EffectiveHamiltonianFlow

/-! ### 3. Kraus-is-King Explicit RK Stages, Factor Identities, and Complete Positivity -/

section KrausIsKingRK

open NumericalAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ}

/-- Column index type of the uncompressed Kraus-is-King stage factor `V^{(m)}` (`Alg. 3.1`,
Eq. (3.5)): stage `0` has `r` columns (`Fin r`), and stage `m + 1` concatenates `Fin r` with
`(j : Fin (m + 1)) × Fin P × KikStageColIdx r P j.1`. -/
inductive KikStageColIdx (r P : ℕ) : ℕ → Type
  | base {m : ℕ} (c : Fin r) : KikStageColIdx r P m
  | jump {m : ℕ} (j : Fin (m + 1)) (p : Fin P) (c : KikStageColIdx r P j.1) :
      KikStageColIdx r P (m + 1)

/-- Canonical equivalence `KikStageColIdx r P 0 ≃ Fin r`. -/
def kikStageColIdxZeroEquiv (r P : ℕ) : KikStageColIdx r P 0 ≃ Fin r where
  toFun
    | .base c => c
  invFun c := .base c
  left_inv
    | .base _ => rfl
  right_inv _ := rfl

/-- Canonical equivalence decomposing `KikStageColIdx r P (m + 1)` into the base columns `Fin r`
and the jump-propagated columns `(j : Fin (m + 1)) × Fin P × KikStageColIdx r P j.1`. -/
def kikStageColIdxSuccEquiv (r P m : ℕ) :
    KikStageColIdx r P (m + 1) ≃
      Fin r ⊕ (Σ j : Fin (m + 1), Fin P × KikStageColIdx r P j.1) where
  toFun
    | .base c => Sum.inl c
    | .jump j p c => Sum.inr ⟨j, (p, c)⟩
  invFun
    | Sum.inl c => .base c
    | Sum.inr ⟨j, (p, c)⟩ => .jump j p c
  left_inv
    | .base _ => rfl
    | .jump _ _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, (_, _)⟩ => rfl

/-- Canonical `DecidableEq` instance on `KikStageColIdx r P m`. -/
def instDecidableEqKikStageColIdxAux (r P : ℕ) :
    (m : ℕ) → DecidableEq (KikStageColIdx r P m)
  | 0 => (kikStageColIdxZeroEquiv r P).decidableEq
  | m + 1 =>
    let _ : ∀ j : Fin (m + 1), DecidableEq (KikStageColIdx r P j.1) :=
      fun j ↦ instDecidableEqKikStageColIdxAux r P j.1
    (kikStageColIdxSuccEquiv r P m).decidableEq
termination_by m => m
decreasing_by exact j.2

/-- Canonical `DecidableEq` instance on `KikStageColIdx r P m`. -/
instance instDecidableEqKikStageColIdx (r P m : ℕ) : DecidableEq (KikStageColIdx r P m) :=
  instDecidableEqKikStageColIdxAux r P m

/-- Canonical `Fintype` instance on `KikStageColIdx r P m`. -/
def instFintypeKikStageColIdxAux (r P : ℕ) :
    (m : ℕ) → Fintype (KikStageColIdx r P m)
  | 0 => Fintype.ofEquiv (Fin r) (kikStageColIdxZeroEquiv r P).symm
  | m + 1 =>
    let _ : ∀ j : Fin (m + 1), Fintype (KikStageColIdx r P j.1) :=
      fun j ↦ instFintypeKikStageColIdxAux r P j.1
    Fintype.ofEquiv (Fin r ⊕ (Σ j : Fin (m + 1), Fin P × KikStageColIdx r P j.1))
      (kikStageColIdxSuccEquiv r P m).symm
termination_by m => m
decreasing_by exact j.2

/-- Canonical `Fintype` instance on `KikStageColIdx r P m`. -/
instance instFintypeKikStageColIdx (r P m : ℕ) : Fintype (KikStageColIdx r P m) :=
  instFintypeKikStageColIdxAux r P m

/-- Column index type of the final uncompressed Kraus-is-King factor matrix `V'` (`Alg. 3.1`,
lines 284–289). -/
abbrev KikFinalColIdx (r P s : ℕ) : Type :=
  Fin r ⊕ (Σ i : Fin s, Fin P × KikStageColIdx r P i.1)

/-- Uncompressed Kraus-is-King stage factor matrices `V^{n, m}` (`Alg. 3.1`, Eq. (3.5),
`main.tex` line 312) for an `s`-stage explicit Runge–Kutta tableau. -/
def kikStageFactors {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) {r : ℕ} (V : Matrix ι (Fin r) ℂ) :
    (m : Fin s) → Matrix ι (KikStageColIdx r P m.1) ℂ
  | ⟨0, hm⟩ =>
    Matrix.of fun row col ↦
      match col with
      | .base c => (schrodingerFlow (T.nodes ⟨0, hm⟩ * h) Heff * V) row c
  | ⟨m + 1, hm⟩ =>
    Matrix.of fun row col ↦
      match col with
      | .base c => (schrodingerFlow (T.nodes ⟨m + 1, hm⟩ * h) Heff * V) row c
      | .jump j p c =>
        let aij := T.matrix ⟨m + 1, hm⟩ ⟨j.1, by omega⟩
        let dt := (T.nodes ⟨m + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h
        let prev := kikStageFactors T Heff L h V ⟨j.1, by omega⟩
        ((Real.sqrt (aij * h) : ℝ) : ℂ) * (schrodingerFlow dt Heff * (L p * prev)) row c
termination_by m => m.1
decreasing_by exact j.2

/-- Final uncompressed Kraus-is-King factor matrix
`V' = [U(h) V, √(b_0 h) U((1 - c_0) h) L V^{n,0}, …, √(b_{s-1} h) U((1 - c_{s-1}) h) L V^{n,s-1}]`
(`Alg. 3.1`, lines 284–289). -/
def kikFinalFactor {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) {r : ℕ} (V : Matrix ι (Fin r) ℂ) :
    Matrix ι (KikFinalColIdx r P s) ℂ :=
  Matrix.of fun row col ↦
    match col with
    | Sum.inl c => (schrodingerFlow h Heff * V) row c
    | Sum.inr ⟨i, (p, c)⟩ =>
      let prev := kikStageFactors T Heff L h V i
      ((Real.sqrt (T.weights i * h) : ℝ) : ℂ) *
        (schrodingerFlow ((1 - T.nodes i) * h) Heff * (L p * prev)) row c

/-- Exact matrix-level Kraus-is-King stage density matrices `ρ^{n, i}` (`main.tex`, Eq. (3.1)),
defined recursively on `i : Fin s` for an `s`-stage explicit Butcher tableau. -/
def kikDensityStage {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) : Fin s → Matrix ι ι ℂ
  | ⟨0, hs⟩ => schrodingerConj (T.nodes ⟨0, hs⟩ * h) Heff ρ
  | ⟨i + 1, hi⟩ =>
    schrodingerConj (T.nodes ⟨i + 1, hi⟩ * h) Heff ρ +
      h • ∑ j : Fin (i + 1),
        (T.matrix ⟨i + 1, hi⟩ ⟨j.1, by omega⟩ : ℂ) •
          schrodingerConj ((T.nodes ⟨i + 1, hi⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff
            (jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩))

/-- Stage-0 evaluation equation for `kikDensityStage`. -/
@[simp, grind =]
theorem kikDensityStage_zero_idx {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) (hs : 0 < s) :
    kikDensityStage T Heff L h ρ ⟨0, hs⟩ = schrodingerConj (T.nodes ⟨0, hs⟩ * h) Heff ρ := by
  rw [kikDensityStage]

/-- Successor-stage recurrence equation for `kikDensityStage`. -/
theorem kikDensityStage_succ_idx {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) {i : ℕ} (hi : i + 1 < s) :
    kikDensityStage T Heff L h ρ ⟨i + 1, hi⟩ =
      schrodingerConj (T.nodes ⟨i + 1, hi⟩ * h) Heff ρ +
        h • ∑ j : Fin (i + 1),
          (T.matrix ⟨i + 1, hi⟩ ⟨j.1, by omega⟩ : ℂ) •
            schrodingerConj ((T.nodes ⟨i + 1, hi⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff
              (jumpSuperop L (kikDensityStage T Heff L h ρ ⟨j.1, by omega⟩)) := by
  rw [kikDensityStage]

/-- Density-matrix form of the Kraus-is-King final step `ρ^{n+1}` (`main.tex`, Eq. (3.2)):
`U(h) ρ U(h)† + h ∑_i b_i U((1 - c_i) h) (ℒ_L ρ^{(n,i)}) U((1 - c_i) h)†`. -/
def kikDensityStep {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  schrodingerConj h Heff ρ +
    h • ∑ i : Fin s, (T.weights i : ℂ) •
      schrodingerConj ((1 - T.nodes i) * h) Heff
        (jumpSuperop L (kikDensityStage T Heff L h ρ i))

/-- Definitional expansion of `kikDensityStep`. -/
theorem kikDensityStep_def {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) :
    kikDensityStep T Heff L h ρ =
      schrodingerConj h Heff ρ +
        h • ∑ i : Fin s, (T.weights i : ℂ) •
          schrodingerConj ((1 - T.nodes i) * h) Heff
            (jumpSuperop L (kikDensityStage T Heff L h ρ i)) :=
  rfl

/-- Normalized trace-1 Kraus-is-King step `ρ^{n+1} / Tr(ρ^{n+1})` (`Alg. 3.1`, line 292). -/
def kikDensityStepNormalized {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let ρ' := kikDensityStep T Heff L h ρ
  (ρ'.trace)⁻¹ • ρ'

/-- Definitional expansion of `kikDensityStepNormalized`. -/
theorem kikDensityStepNormalized_def {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) :
    kikDensityStepNormalized T Heff L h ρ =
      (kikDensityStep T Heff L h ρ).trace⁻¹ • kikDensityStep T Heff L h ρ :=
  rfl

private lemma mul_conjTranspose_Flow_jump_block {κ : Type*} [Fintype κ]
    (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ) (dt α : ℝ) (hα : 0 ≤ α)
    (X : Matrix ι κ ℂ) (a b : ι) :
    (∑ p : Fin P, ∑ c : κ,
        (((Real.sqrt α : ℝ) : ℂ) * (schrodingerFlow dt Heff * (L p * X)) a c) *
          star (((Real.sqrt α : ℝ) : ℂ) * (schrodingerFlow dt Heff * (L p * X)) b c)) =
      ((α : ℂ) • schrodingerConj dt Heff (jumpSuperop L (X * Xᴴ))) a b := by
  have hsqrt : ((Real.sqrt α : ℝ) : ℂ) * star ((Real.sqrt α : ℝ) : ℂ) = (α : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα]
  have hconj_sum : schrodingerConj dt Heff (jumpSuperop L (X * Xᴴ)) =
      ∑ p : Fin P, (schrodingerFlow dt Heff * (L p * X)) *
        (schrodingerFlow dt Heff * (L p * X))ᴴ := by
    rw [schrodingerConj_apply, jumpSuperop_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [star_mul', Matrix.conjTranspose_apply]
  calc (((Real.sqrt α : ℝ) : ℂ) * (schrodingerFlow dt Heff * (L p * X)) a c) *
          (star ((Real.sqrt α : ℝ) : ℂ) * star ((schrodingerFlow dt Heff * (L p * X)) b c))
      = (((Real.sqrt α : ℝ) : ℂ) * star ((Real.sqrt α : ℝ) : ℂ)) *
          ((schrodingerFlow dt Heff * (L p * X)) a c *
            star ((schrodingerFlow dt Heff * (L p * X)) b c)) := by ring
    _ = (α : ℂ) * ((schrodingerFlow dt Heff * (L p * X)) a c *
          star ((schrodingerFlow dt Heff * (L p * X)) b c)) := by rw [hsqrt]

/-- Exact stage factor-to-density identity (`main.tex`, Eqs. (3.1) & (3.5)): for any `s`-stage
Butcher tableau with `0 ≤ a_{ij}` and step size `0 ≤ h`, the outer product `V^{n,m} (V^{n,m})†` of
`kikStageFactors` equals `kikDensityStage` applied to `ρ = V V†`. -/
theorem kikStageFactors_toDensityMatrix {s r : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ i j : Fin s, 0 ≤ T.matrix i j) (V : Matrix ι (Fin r) ℂ) (m : Fin s) :
    kikStageFactors T Heff L h V m * (kikStageFactors T Heff L h V m)ᴴ =
      kikDensityStage T Heff L h (V * Vᴴ) m := by
  obtain ⟨mval, hm⟩ := m
  induction mval using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      ext a b
      rw [Matrix.mul_apply, ← (kikStageColIdxZeroEquiv r P).symm.sum_comp,
        kikDensityStage_zero_idx, schrodingerConj_apply]
      have hU : (schrodingerFlow (T.nodes ⟨0, hm⟩ * h) Heff * V) *
          (schrodingerFlow (T.nodes ⟨0, hm⟩ * h) Heff * V)ᴴ =
          schrodingerFlow (T.nodes ⟨0, hm⟩ * h) Heff * (V * Vᴴ) *
            (schrodingerFlow (T.nodes ⟨0, hm⟩ * h) Heff)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← hU, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, kikStageFactors]
      rfl
    | succ k' =>
      ext a b
      rw [Matrix.mul_apply, ← (kikStageColIdxSuccEquiv r P k').symm.sum_comp,
        Fintype.sum_sum_type]
      have hleft : (∑ c : Fin r,
            kikStageFactors T Heff L h V ⟨k' + 1, hm⟩ a
              ((kikStageColIdxSuccEquiv r P k').symm (Sum.inl c)) *
              (kikStageFactors T Heff L h V ⟨k' + 1, hm⟩)ᴴ
                ((kikStageColIdxSuccEquiv r P k').symm (Sum.inl c)) b) =
          schrodingerConj (T.nodes ⟨k' + 1, hm⟩ * h) Heff (V * Vᴴ) a b := by
        have hU : (schrodingerFlow (T.nodes ⟨k' + 1, hm⟩ * h) Heff * V) *
            (schrodingerFlow (T.nodes ⟨k' + 1, hm⟩ * h) Heff * V)ᴴ =
            schrodingerConj (T.nodes ⟨k' + 1, hm⟩ * h) Heff (V * Vᴴ) := by
          rw [schrodingerConj_apply]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← hU, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Matrix.conjTranspose_apply, kikStageFactors]
        rfl
      have hright : (∑ x : Σ j : Fin (k' + 1), Fin P × KikStageColIdx r P j.1,
            kikStageFactors T Heff L h V ⟨k' + 1, hm⟩ a
              ((kikStageColIdxSuccEquiv r P k').symm (Sum.inr x)) *
              (kikStageFactors T Heff L h V ⟨k' + 1, hm⟩)ᴴ
                ((kikStageColIdxSuccEquiv r P k').symm (Sum.inr x)) b) =
          (h • ∑ j : Fin (k' + 1),
            (T.matrix ⟨k' + 1, hm⟩ ⟨j.1, by omega⟩ : ℂ) •
              schrodingerConj ((T.nodes ⟨k' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff
                (jumpSuperop L (kikDensityStage T Heff L h (V * Vᴴ) ⟨j.1, by omega⟩))) a b := by
        rw [Fintype.sum_sigma]
        simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type]
        have hj_ih := ih j.1 j.2 (by omega)
        have hblock := mul_conjTranspose_Flow_jump_block Heff L
          ((T.nodes ⟨k' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h)
          (T.matrix ⟨k' + 1, hm⟩ ⟨j.1, by omega⟩ * h)
          (mul_nonneg (ha _ _) hh) (kikStageFactors T Heff L h V ⟨j.1, by omega⟩) a b
        rw [hj_ih, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_comm _ (h : ℂ),
          mul_assoc] at hblock
        refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_).trans hblock
        rw [Matrix.conjTranspose_apply, kikStageFactors]
        rfl
      rw [kikDensityStage_succ_idx, Matrix.add_apply, ← hleft, ← hright]

/-- Exact final-step factor-to-density identity (`Alg. 3.1`, Eq. (3.2)): for `0 ≤ h`, `0 ≤ a_{ij}`,
and `0 ≤ b_i`, `(kikFinalFactor T Heff L h V) * (kikFinalFactor T Heff L h V)ᴴ` equals
`kikDensityStep T Heff L h (V * Vᴴ)`. -/
theorem kikFinalFactor_toDensityMatrix {s r : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ i j : Fin s, 0 ≤ T.matrix i j) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    (V : Matrix ι (Fin r) ℂ) :
    kikFinalFactor T Heff L h V * (kikFinalFactor T Heff L h V)ᴴ =
      kikDensityStep T Heff L h (V * Vᴴ) := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hleft : (∑ c : Fin r,
        kikFinalFactor T Heff L h V a (Sum.inl c) *
          (kikFinalFactor T Heff L h V)ᴴ (Sum.inl c) b) =
      schrodingerConj h Heff (V * Vᴴ) a b := by
    have hU : (schrodingerFlow h Heff * V) * (schrodingerFlow h Heff * V)ᴴ =
        schrodingerConj h Heff (V * Vᴴ) := by
      rw [schrodingerConj_apply]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hU, Matrix.mul_apply]
    rfl
  have hright : (∑ i : Fin s, ∑ pc : Fin P × KikStageColIdx r P i.1,
        kikFinalFactor T Heff L h V a (Sum.inr ⟨i, pc⟩) *
          (kikFinalFactor T Heff L h V)ᴴ (Sum.inr ⟨i, pc⟩) b) =
      (h • ∑ i : Fin s, (T.weights i : ℂ) •
        schrodingerConj ((1 - T.nodes i) * h) Heff
          (jumpSuperop L (kikDensityStage T Heff L h (V * Vᴴ) i))) a b := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hstage := kikStageFactors_toDensityMatrix T Heff L hh ha V i
    have hblock := mul_conjTranspose_Flow_jump_block Heff L ((1 - T.nodes i) * h)
      (T.weights i * h) (mul_nonneg (hb i) hh) (kikStageFactors T Heff L h V i) a b
    rw [hstage, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_comm _ (h : ℂ),
      mul_assoc] at hblock
    exact hblock
  rw [kikDensityStep_def, Matrix.add_apply, hleft, hright]

/-- Explicit 1-stage forward Euler factor-to-density identity:
for `V' = [U(h) V, √h L₀ V, …, √h L_{P-1} V]`, `V' (V')† = U(h) (V V†) U(h)† + h ℒ_L(V V†)`. -/
theorem kikEulerFactor_mul_conjTranspose {r : ℕ} (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) {h : ℝ} (hh : 0 ≤ h) (V : Matrix ι (Fin r) ℂ) :
    let U := schrodingerFlow h Heff
    let V' : Matrix ι (Fin r ⊕ (Fin P × Fin r)) ℂ := Matrix.of fun row col ↦
      match col with
      | Sum.inl j => (U * V) row j
      | Sum.inr (p, j) => ((Real.sqrt h : ℝ) : ℂ) * (L p * V) row j
    V' * V'ᴴ = schrodingerConj h Heff (V * Vᴴ) + h • jumpSuperop L (V * Vᴴ) := by
  intro U V'
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hleft : (∑ j : Fin r, V' a (Sum.inl j) * (V'ᴴ) (Sum.inl j) b) =
      schrodingerConj h Heff (V * Vᴴ) a b := by
    have hU : (U * V) * (U * V)ᴴ = schrodingerConj h Heff (V * Vᴴ) := by
      rw [schrodingerConj_apply]; simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hU, Matrix.mul_apply]; rfl
  have hright : (∑ p : Fin P, ∑ j : Fin r, V' a (Sum.inr (p, j)) * (V'ᴴ) (Sum.inr (p, j)) b) =
      (h • jumpSuperop L (V * Vᴴ)) a b := by
    have hblock := mul_conjTranspose_Flow_jump_block Heff L 0 h hh V a b
    simp only [schrodingerFlow_zero, Matrix.one_mul, schrodingerConj_zero,
      Matrix.smul_apply, smul_eq_mul] at hblock
    exact (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl).trans hblock
  rw [hleft, hright, Matrix.add_apply]

/-- `kikDensityStage` packaged as a linear endomorphism on `Matrix ι ι ℂ`. -/
def kikDensityStageMap {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) : Fin s → Module.End ℂ (Matrix ι ι ℂ)
  | ⟨0, hs⟩ => schrodingerConj (T.nodes ⟨0, hs⟩ * h) Heff
  | ⟨i + 1, hi⟩ =>
    schrodingerConj (T.nodes ⟨i + 1, hi⟩ * h) Heff +
      ∑ j : Fin (i + 1),
        (h * T.matrix ⟨i + 1, hi⟩ ⟨j.1, by omega⟩ : ℝ) •
          (schrodingerConj ((T.nodes ⟨i + 1, hi⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff).comp
            ((jumpSuperop L).comp (kikDensityStageMap T Heff L h ⟨j.1, by omega⟩))

private lemma kikDensityStageMap_apply {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (k : Fin s) (ρ : Matrix ι ι ℂ) :
    kikDensityStageMap T Heff L h k ρ = kikDensityStage T Heff L h ρ k := by
  obtain ⟨kval, hk⟩ := k
  induction kval using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [kikDensityStageMap, kikDensityStage_zero_idx]
    | succ m' =>
      rw [kikDensityStageMap, kikDensityStage_succ_idx]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih j.1 j.2 (by omega)]
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

/-- Linear superoperator form of `kikDensityStep`. -/
def kikDensityMap {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) : Module.End ℂ (Matrix ι ι ℂ) :=
  schrodingerConj h Heff +
    ∑ i : Fin s, (h * T.weights i : ℝ) •
      (schrodingerConj ((1 - T.nodes i) * h) Heff).comp
        ((jumpSuperop L).comp (kikDensityStageMap T Heff L h i))

/-- Evaluation of `kikDensityMap` coincides with `kikDensityStep`. -/
theorem kikDensityMap_apply {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) (h : ℝ) (ρ : Matrix ι ι ℂ) :
    kikDensityMap T Heff L h ρ = kikDensityStep T Heff L h ρ := by
  simp only [kikDensityMap, kikDensityStep, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, kikDensityStageMap_apply]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext a b
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]

/-- When $h \ge 0$, $a_{ij} \ge 0$, and $b_i \ge 0$, every intermediate stage map and the full
Kraus-is-King density-matrix update map `kikDensityMap` are completely positive. -/
theorem isCompletelyPositive_kikDensityMap {s : ℕ} (T : ButcherTableau s) (Heff : Matrix ι ι ℂ)
    (L : Fin P → Matrix ι ι ℂ) {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ i j : Fin s, 0 ≤ T.matrix i j) (hb : ∀ i : Fin s, 0 ≤ T.weights i) :
    (∀ k : Fin s, Matrix.IsCompletelyPositive (kikDensityStageMap T Heff L h k)) ∧
      Matrix.IsCompletelyPositive (kikDensityMap T Heff L h) := by
  have hstage : ∀ (kval : ℕ) (hk : kval < s),
      Matrix.IsCompletelyPositive (kikDensityStageMap T Heff L h ⟨kval, hk⟩) := by
    intro kval
    induction kval using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        rw [kikDensityStageMap]
        exact isCompletelyPositive_schrodingerConj (T.nodes ⟨0, hm⟩ * h) Heff
      | succ m' =>
        rw [kikDensityStageMap]
        refine (isCompletelyPositive_schrodingerConj _ Heff).add ?_
        have hterm : ∀ j : Fin (m' + 1),
            Matrix.IsCompletelyPositive
              ((h * T.matrix ⟨m' + 1, hm⟩ ⟨j.1, by omega⟩ : ℝ) •
                (schrodingerConj ((T.nodes ⟨m' + 1, hm⟩ - T.nodes ⟨j.1, by omega⟩) * h) Heff).comp
                  ((jumpSuperop L).comp (kikDensityStageMap T Heff L h ⟨j.1, by omega⟩))) :=
          fun j ↦ ((isCompletelyPositive_schrodingerConj _ Heff).comp
            ((isCompletelyPositive_jumpSuperop L).comp (ih j.1 j.2 (by omega)))).smul
              (mul_nonneg hh (ha _ _))
        exact Finset.sum_induction _ Matrix.IsCompletelyPositive
          (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isCompletelyPositive_zero fun j _ ↦ hterm j
  refine ⟨fun k ↦ hstage k.1 k.2, ?_⟩
  rw [kikDensityMap]
  refine (isCompletelyPositive_schrodingerConj h Heff).add ?_
  exact Finset.sum_induction _ Matrix.IsCompletelyPositive
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isCompletelyPositive_zero fun i _ ↦
      ((isCompletelyPositive_schrodingerConj _ Heff).comp
        ((isCompletelyPositive_jumpSuperop L).comp (hstage i.1 i.2))).smul
          (mul_nonneg hh (hb i))

/-- For any density matrix `ρ` (`Matrix.IsDensityMatrix`) with `h ≥ 0`, `a_{ij} ≥ 0`, `b_i ≥ 0`,
`kikDensityStep T Heff L h ρ` is positive semidefinite and nonzero, so `kikDensityStepNormalized`
produces a valid unit-trace `Matrix.IsDensityMatrix`. -/
theorem kikDensityStepNormalized_isDensityMatrix {s : ℕ} (T : ButcherTableau s)
    (Heff : Matrix ι ι ℂ) (L : Fin P → Matrix ι ι ℂ) {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ i j : Fin s, 0 ≤ T.matrix i j) (hb : ∀ i : Fin s, 0 ≤ T.weights i)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (kikDensityStepNormalized T Heff L h ρ).IsDensityMatrix := by
  have hcp := isCompletelyPositive_kikDensityMap T Heff L hh ha hb
  have hU_psd : (schrodingerConj h Heff ρ).PosSemidef :=
    schrodingerConj_posSemidef h Heff hρ.posSemidef
  have htail_psd : (h • ∑ i : Fin s, (T.weights i : ℂ) •
      schrodingerConj ((1 - T.nodes i) * h) Heff
        (jumpSuperop L (kikDensityStage T Heff L h ρ i))).PosSemidef := by
    have hmap : Matrix.IsCompletelyPositive (∑ i : Fin s, (h * T.weights i : ℝ) •
        (schrodingerConj ((1 - T.nodes i) * h) Heff).comp
          ((jumpSuperop L).comp (kikDensityStageMap T Heff L h i))) :=
      Finset.sum_induction _ Matrix.IsCompletelyPositive (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.isCompletelyPositive_zero fun i _ ↦
          ((isCompletelyPositive_schrodingerConj _ Heff).comp
            ((isCompletelyPositive_jumpSuperop L).comp (hcp.1 i))).smul (mul_nonneg hh (hb i))
    have heq : h • ∑ i : Fin s, (T.weights i : ℂ) •
        schrodingerConj ((1 - T.nodes i) * h) Heff
          (jumpSuperop L (kikDensityStage T Heff L h ρ i)) =
        (∑ i : Fin s, (h * T.weights i : ℝ) •
          (schrodingerConj ((1 - T.nodes i) * h) Heff).comp
            ((jumpSuperop L).comp (kikDensityStageMap T Heff L h i))) ρ := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        kikDensityStageMap_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [heq]; exact hmap.posSemidef hρ.posSemidef
  have hU_ne : schrodingerConj h Heff ρ ≠ 0 := by
    intro h0
    have hinv : schrodingerFlow (-h) Heff * schrodingerFlow h Heff = 1 :=
      schrodingerFlow_mul_neg h Heff
    have hinv_star : (schrodingerFlow h Heff)ᴴ * (schrodingerFlow (-h) Heff)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_one]
    have hρ0 : ρ = 0 := by
      calc ρ = (schrodingerFlow (-h) Heff * schrodingerFlow h Heff) * ρ *
              ((schrodingerFlow h Heff)ᴴ * (schrodingerFlow (-h) Heff)ᴴ) := by
            rw [hinv, hinv_star, Matrix.one_mul, Matrix.mul_one]
        _ = schrodingerFlow (-h) Heff * (schrodingerConj h Heff ρ) *
              (schrodingerFlow (-h) Heff)ᴴ := by
            simp only [schrodingerConj_apply, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have htr0 := hρ.trace
    rw [hρ0, Matrix.trace_zero] at htr0
    exact zero_ne_one htr0
  have hU_tr_pos : 0 < (schrodingerConj h Heff ρ).trace.re :=
    hU_psd.re_trace_pos_of_ne_zero hU_ne
  have htail_tr_nn : 0 ≤ (h • ∑ i : Fin s, (T.weights i : ℂ) •
      schrodingerConj ((1 - T.nodes i) * h) Heff
        (jumpSuperop L (kikDensityStage T Heff L h ρ i))).trace.re :=
    (Complex.nonneg_iff.mp htail_psd.trace_nonneg).1
  have hstep_ne : kikDensityMap T Heff L h ρ ≠ 0 := by
    rw [kikDensityMap_apply]
    intro h0
    have htr := congr_arg (fun M : Matrix ι ι ℂ ↦ M.trace.re) h0
    rw [kikDensityStep_def, Matrix.trace_add, Complex.add_re, Matrix.trace_zero,
      Complex.zero_re] at htr
    linarith
  simpa only [kikDensityStepNormalized_def, ← kikDensityMap_apply] using
    isDensityMatrix_traceNormalize_of_isCompletelyPositive hcp.2 hρ.posSemidef hstep_ne

/-- Nonnegativity of all matrix entries and weights of canonical
`NumericalAnalysis.explicitMidpointTableau` (CP preservation condition). -/
theorem explicitMidpointTableau_nonneg :
    (∀ i j : Fin 2, 0 ≤ NumericalAnalysis.explicitMidpointTableau.matrix i j) ∧
      (∀ i : Fin 2, 0 ≤ NumericalAnalysis.explicitMidpointTableau.weights i) := by
  let T := NumericalAnalysis.explicitMidpointTableau
  have ha00 : T.matrix 0 0 = 0 := NumericalAnalysis.explicitMidpointTableau_isExplicit 0 0 le_rfl
  have ha01 : T.matrix 0 1 = 0 :=
    NumericalAnalysis.explicitMidpointTableau_isExplicit 0 1 (by decide)
  have ha11 : T.matrix 1 1 = 0 := NumericalAnalysis.explicitMidpointTableau_isExplicit 1 1 le_rfl
  have hnc := ButcherTableau.isNodeConsistent_iff.mp
    NumericalAnalysis.explicitMidpointTableau_isNodeConsistent
  have hc0 : T.nodes 0 = 0 := by
    have h := hnc 0; rw [Fin.sum_univ_two, ha00, ha01, add_zero] at h; exact h
  have hc1 : T.nodes 1 = T.matrix 1 0 := by
    have h := hnc 1; rw [Fin.sum_univ_two, ha11, add_zero] at h; exact h
  obtain ⟨hb1, hbc⟩ :=
    ButcherTableau.isOrderTwo_iff.mp NumericalAnalysis.explicitMidpointTableau_isOrderTwo
  have hbsum : T.weights 0 + T.weights 1 = 1 := by
    have h := ButcherTableau.isOrderOne_iff.mp hb1; rwa [Fin.sum_univ_two] at h
  have hbc' : T.weights 1 * T.nodes 1 = 1 / 2 := by
    rw [Fin.sum_univ_two, hc0, mul_zero, zero_add] at hbc; exact hbc
  have hc1_ne : T.nodes 1 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hbc'; norm_num at hbc'
  let f : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hinc := NumericalAnalysis.rkmkExplicitInc_explicitMidpoint_one f 0 1
  rw [ButcherTableau.rkmkExplicitInc_def, Fin.sum_univ_two,
    ButcherTableau.rkmkStagesF_eq_dexpInvTrunc, ButcherTableau.rkmkStagesF_eq_dexpInvTrunc,
    NumericalAnalysis.dexpInvTrunc_one_order, NumericalAnalysis.dexpInvTrunc_one_order,
    NumericalAnalysis.magnus2Gen_apply] at hinc
  have hf0 : f (0 + 1 * T.nodes 0) = 1 := by simp [f, hc0]
  have hf1 : f (0 + 1 * T.nodes 1) = 0 := by simp [f, hc1_ne]
  have hf_mid : f (0 + 1 / 2) = 0 := by simp [f]
  change (1 : ℝ) • (T.weights 0 • f (0 + 1 * T.nodes 0) + T.weights 1 • f (0 + 1 * T.nodes 1)) =
      (1 : ℝ) • f (0 + 1 / 2) at hinc
  rw [hf0, hf1, hf_mid] at hinc
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hinc
  have hb1_val : T.weights 1 = 1 := by linarith
  have ha10 : T.matrix 1 0 = 1 / 2 := by
    have : T.nodes 1 = 1 / 2 := by rw [hb1_val, one_mul] at hbc'; exact hbc'
    exact hc1.symm.trans this
  dsimp only [T] at ha00 ha01 ha10 ha11 hinc hb1_val
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [ha00]
    · rw [ha01]
    · rw [ha10]; norm_num
    · rw [ha11]
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linarith
    · rw [hb1_val]; norm_num

end KrausIsKingRK

end Papers.arxiv_2605_01494

end
