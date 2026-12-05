module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04574.CarriedRecovery
public import Papers.arxiv_2610_04574.GaussianRangeEst
public import Papers.arxiv_2610_04574.MultilevelMatvec
public import Papers.arxiv_2610_04574.OneLevel
public import Papers.arxiv_2610_04574.QueryComplexity

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Resketched Multilevel Recovery and Global Quasi-Optimality

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Algorithm 3 (`resketchedMultilevelRecovery`) and the exact incoming coefficient sketches of
   `\eqref{eq:incoming-matrix-sketches}`, together with unitary completeness and the exact
   levelwise Pythagorean error decomposition.
2. Product Gaussian law (`resketchedSketchMeasure`) and joint Borel measurability.
3. Theorem 4.3 (`resketched_recovery_expected_frobenius_le`,
`\eqref{eq:resketched-error-bound}`): expected
   Frobenius quasi-optimality against `AdaptiveTree.h2Opt`, plus exact forward/adjoint query counts.
4. Corollary 4.4 (`cor_weak_admissibility_recovery`), Remark 4.5
   (`resketched_recovery_expected_frobenius_le_uniform`), Section 5.1 weak vs. strong quadtree
   query bounds (`5 * k + p` vs. `37 * k + p`), and a joint multilevel witness on
   `adaptiveDemoTree`.

## Source correspondence
Corresponds to `main_flat.tex` (`\label{subsec:resketched-recovery}`, Remark 4.5,
Section 5.1).

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
  Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

open NestedBases

/-! ### 1. Algorithm 3 (`alg:resketched-recovery`) and Algebraic Error Identity -/

section ResketchedAlgorithm

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

/-- Forward and adjoint Gaussian test pair at level `ℓ` with `s ℓ` columns. -/
abbrev LevelSketchPair (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    (k : Box → ℕ) (s : ℕ → ℕ) (𝕜 : Type*) (ℓ : ℕ) : Type _ :=
  Matrix (LevelInIdx T PhysIdx k ℓ) (Fin (s ℓ)) 𝕜 ×
    Matrix (LevelInIdx T PhysIdx k ℓ) (Fin (s ℓ)) 𝕜

/-- Family of independent levelwise sketch pairs across active levels `N.ℓ₀ ≤ ℓ ≤ T.L`. -/
abbrev ResketchedSketches (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
    (k : Box → ℕ) (s : ℕ → ℕ) (𝕜 : Type*) : Type _ :=
  ∀ ℓ : Finset.Ico N.ℓ₀ (T.L + 1), LevelSketchPair T PhysIdx k s 𝕜 ℓ.1

/-- Output of resketched multilevel recovery (Algorithm 3). -/
structure ResketchedHierarchyOut (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (𝕜 : Type*) [RCLike 𝕜] where
  /-- Recovered nested bases. -/
  bases : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Recovered stored $\mathcal{H}^2$ coefficient blocks. -/
  coeffs : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜
  /-- Reconstructed physical-coordinate $\mathcal{H}^2$ approximation. -/
  approx : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜

variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] {k : Box → ℕ}
  (hRank : T.IsRankBounded N PhysIdx k) {𝕜 : Type*} [RCLike 𝕜]

/-- Top-down recursion of Algorithm 3 producing recovered bases
and stored $\mathsf{R}$-containing coefficients down through level `m`. -/
def resketchedLevelState {m : ℕ} (hm₀ : N.ℓ₀ ≤ m) (hm : m ≤ T.L + 1) (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) : LevelStepOut T N PhysIdx k 𝕜 :=
  if htop : m = T.L + 1 then
    ⟨defaultNestedBases T PhysIdx k 𝕜,
      zeroStoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜⟩
  else
    have hmL : m ≤ T.L := by omega
    let prev := resketchedLevelState (m := m + 1) (by omega) (by omega) p A sketches
    let ω := sketches ⟨m, Finset.mem_Ico.mpr ⟨hm₀, Nat.lt_succ_of_le hmL⟩⟩
    let Ω_phys := prev.bases.calV_level m * ω.1
    let Ψ_phys := prev.bases.calU_level m * ω.2
    let Y_in := (prev.bases.calU_level m)ᴴ * (A * Ω_phys)
    let Z_in := (prev.bases.calV_level m)ᴴ * (Aᴴ * Ψ_phys)
    applySingleLevelStep hRank hm₀ hmL p prev.bases prev.coeffs Y_in Z_in ω.1 ω.2
termination_by T.L + 1 - m

/-- Algorithm 3: resketched multilevel $\mathcal{H}^2$ recovery
across levels `T.L, ..., N.ℓ₀` followed by exact terminal projection
`C_term = (calUS_level ℓ₀)ᴴ * (A * calVS_level ℓ₀)`. -/
def resketchedMultilevelRecovery (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) : ResketchedHierarchyOut T N PhysIdx k 𝕜 :=
  let fin := resketchedLevelState hRank le_rfl (Nat.le_succ_of_le N.ℓ₀_le) p A sketches
  let C_term := (fin.bases.calUS_level N.ℓ₀)ᴴ * (A * fin.bases.calVS_level N.ℓ₀)
  let C_resk := { fin.coeffs with C_term := C_term }
  ⟨fin.bases, C_resk, fin.bases.assembledH2 N C_resk⟩

@[simp, grind =] theorem resketchedMultilevelRecovery_C_term (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    (resketchedMultilevelRecovery hRank p A sketches).coeffs.C_term =
      (resketchedMultilevelRecovery hRank p A sketches).bases.levelCore N.ℓ₀ A := by
  simp [resketchedMultilevelRecovery, NestedBases.levelCore_def, Matrix.mul_assoc]

@[simp, grind =] theorem resketchedMultilevelRecovery_approx (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    (resketchedMultilevelRecovery hRank p A sketches).approx =
      (resketchedMultilevelRecovery hRank p A sketches).bases.assembledH2 N
        (resketchedMultilevelRecovery hRank p A sketches).coeffs := by rfl

/-- Equation `\eqref{eq:incoming-matrix-sketches}` (forward): mapping the fresh test matrix to
physical space, applying `A`, and mapping back equals `B.incomingCore ℓ A * Ω_in`. -/
theorem resketchedFwdSketch_eq_incomingCore {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    (B : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    {κ : Type*} (Ω_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜) :
    (B.calU_level ℓ)ᴴ * (A * (B.calV_level ℓ * Ω_in)) = B.incomingCore ℓ A * Ω_in := by
  rw [B.incomingCore_def]; simp only [Matrix.mul_assoc]

/-- Equation `\eqref{eq:incoming-matrix-sketches}` (adjoint): mapping the adjoint test matrix to
physical space, applying `Aᴴ`, and mapping back equals `(B.incomingCore ℓ A)ᴴ * Ψ_in`. -/
theorem resketchedAdjSketch_eq_incomingCore {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    (B : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    {κ : Type*} (Ψ_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜) :
    (B.calV_level ℓ)ᴴ * (Aᴴ * (B.calU_level ℓ * Ψ_in)) = (B.incomingCore ℓ A)ᴴ * Ψ_in := by
  rw [B.incomingCore_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Boxwise view of Lines 3–5 of Algorithm 3: block-wise
application `∑ c, A_{b,c} * (calV_c * Ω̂_c)` followed by `(calU_b)ᴴ` reproduces `Ŷ_b`. -/
theorem resketchedFwdSketch_boxBlock {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    (B : NestedBases T PhysIdx k ResIdx 𝕜) (ℓ : ℕ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    {κ : Type*} (Ω_in : Matrix (LevelInIdx T PhysIdx k ℓ) κ 𝕜)
    (b : T.partitionBoxes ℓ) :
    ((B.calU_level ℓ)ᴴ * (A * (B.calV_level ℓ * Ω_in))).submatrix (fun i ↦ ⟨b, i⟩) id =
      (B.calU b.1)ᴴ * ∑ c : T.partitionBoxes ℓ,
        boxSubblock A b.1 c.1 * (B.calV c.1 * Ω_in.submatrix (fun i ↦ ⟨c, i⟩) id) := by
  rw [resketchedFwdSketch_eq_incomingCore, B.incomingCore_def, Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  have hblk (c : T.partitionBoxes ℓ) :
      ((B.calU_level ℓ)ᴴ * A * B.calV_level ℓ).submatrix (fun i ↦ ⟨b, i⟩) (fun r ↦ ⟨c, r⟩) =
        (B.calU b.1)ᴴ * boxSubblock A b.1 c.1 * B.calV c.1 := by
    rw [B.calU_level_def, B.calV_level_def]
    exact levelInner_blockDiagonal'_submatrix (fun τ : T.partitionBoxes ℓ ↦ B.calU τ.1)
      (fun σ : T.partitionBoxes ℓ ↦ B.calV σ.1) A b c
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply, id_eq]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hij := congrArg (fun M ↦ M i r) (hblk c)
  simp only [Matrix.submatrix_apply, Matrix.mul_apply] at hij
  rw [hij]

private lemma resketchedLevelState_top (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    resketchedLevelState hRank (m := T.L + 1) (Nat.le_succ_of_le N.ℓ₀_le) le_rfl p A sketches =
      ⟨defaultNestedBases T PhysIdx k 𝕜,
        zeroStoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜⟩ := by
  rw [resketchedLevelState]; simp

private lemma resketchedLevelState_step {m : ℕ} (hm₀ : N.ℓ₀ ≤ m) (hmL : m ≤ T.L) (p : ℕ)
    {s : ℕ → ℕ} (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    let prev := resketchedLevelState hRank (m := m + 1) (by omega) (by omega) p A sketches
    let ω := sketches ⟨m, Finset.mem_Ico.mpr ⟨hm₀, Nat.lt_succ_of_le hmL⟩⟩
    resketchedLevelState hRank hm₀ (Nat.le_succ_of_le hmL) p A sketches =
      applySingleLevelStep hRank hm₀ hmL p prev.bases prev.coeffs
        (prev.bases.incomingCore m A * ω.1) ((prev.bases.incomingCore m A)ᴴ * ω.2) ω.1 ω.2 := by
  dsimp only
  conv_lhs => rw [resketchedLevelState]
  simp only [show m ≠ T.L + 1 by omega, ↓reduceDIte]
  rw [resketchedFwdSketch_eq_incomingCore, resketchedAdjSketch_eq_incomingCore]

/-- Unitary completeness of all local bases produced at `resketchedLevelState` down to `m`. -/
theorem isUnitaryComplete_resketchedLevelState {m : ℕ} (hm₀ : N.ℓ₀ ≤ m) (hm : m ≤ T.L + 1)
    (p : ℕ) {s : ℕ → ℕ} (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    (resketchedLevelState hRank hm₀ hm p A sketches).bases.IsUnitaryComplete m := by
  induction hd : T.L + 1 - m generalizing m with
  | zero =>
    obtain rfl : m = T.L + 1 := by omega
    rw [resketchedLevelState_top]
    exact isUnitaryComplete_defaultNestedBases_succ_L T PhysIdx k 𝕜
  | succ d ih =>
    have hmL : m ≤ T.L := by omega
    rw [resketchedLevelState_step hRank hm₀ hmL]
    exact isUnitaryComplete_applySingleLevelStep hRank hm₀ hmL p _ _ _ _ _ _
      (ih (m := m + 1) (by omega) (by omega) (by omega))

/-- Unitary completeness of the bases returned by Algorithm 3. -/
theorem isUnitaryComplete_resketchedMultilevelRecovery (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    (resketchedMultilevelRecovery hRank p A sketches).bases.IsUnitaryComplete N.ℓ₀ :=
  isUnitaryComplete_resketchedLevelState hRank le_rfl (Nat.le_succ_of_le N.ℓ₀_le) p A sketches

/-- Causal Markov property: `resketchedLevelState` at level `m` depends only on sketches at levels
`≥ m`. -/
theorem resketchedLevelState_eq_of_agree_ge {m : ℕ} (hm₀ : N.ℓ₀ ≤ m) (hm : m ≤ T.L + 1)
    (p : ℕ) {s : ℕ → ℕ} (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    {sk₁ sk₂ : ResketchedSketches T N PhysIdx k s 𝕜}
    (hEq : ∀ ℓ : Finset.Ico N.ℓ₀ (T.L + 1), m ≤ ℓ.1 → sk₁ ℓ = sk₂ ℓ) :
    resketchedLevelState hRank hm₀ hm p A sk₁ = resketchedLevelState hRank hm₀ hm p A sk₂ := by
  induction hd : T.L + 1 - m generalizing m with
  | zero =>
    obtain rfl : m = T.L + 1 := by omega
    rw [resketchedLevelState_top, resketchedLevelState_top]
  | succ d ih =>
    have hmL : m ≤ T.L := by omega
    have hprev := ih (m := m + 1) (by omega) (by omega) (fun ℓ hℓ ↦ hEq ℓ (by omega)) (by omega)
    have hcur : sk₁ ⟨m, Finset.mem_Ico.mpr ⟨hm₀, Nat.lt_succ_of_le hmL⟩⟩ =
        sk₂ ⟨m, Finset.mem_Ico.mpr ⟨hm₀, Nat.lt_succ_of_le hmL⟩⟩ := hEq _ le_rfl
    rw [resketchedLevelState_step hRank hm₀ hmL, resketchedLevelState_step hRank hm₀ hmL]
    dsimp only; rw [hprev, hcur]

private lemma resketchedLevelState_bases_coeffs_agree {m₁ m₂ : ℕ} (hm₁ : N.ℓ₀ ≤ m₁)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ T.L + 1) (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sk : ResketchedSketches T N PhysIdx k s 𝕜) :
    (∀ ν, m₂ ≤ T.lev ν →
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).bases.U_S ν =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).bases.U_S ν ∧
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).bases.U_R ν =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).bases.U_R ν ∧
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).bases.V_S ν =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).bases.V_S ν ∧
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).bases.V_R ν =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).bases.V_R ν) ∧
    (∀ j, m₂ ≤ j →
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).coeffs.levelSR j =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).coeffs.levelSR j ∧
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).coeffs.levelRS j =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).coeffs.levelRS j ∧
      (resketchedLevelState hRank hm₁ (hm₁₂.trans hm₂) p A sk).coeffs.levelRR j =
        (resketchedLevelState hRank (hm₁.trans hm₁₂) hm₂ p A sk).coeffs.levelRR j) := by
  induction hd : m₂ - m₁ generalizing m₁ with
  | zero =>
    obtain rfl : m₁ = m₂ := by omega
    exact ⟨fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  | succ d ih =>
    have hm₁L : m₁ ≤ T.L := by omega
    obtain ⟨hB, hC⟩ := ih (m₁ := m₁ + 1) (by omega) (by omega) (by omega)
    rw [resketchedLevelState_step hRank hm₁ hm₁L]
    dsimp only
    let prev := resketchedLevelState hRank (m := m₁ + 1) (by omega) (by omega) p A sk
    let ω := sk ⟨m₁, Finset.mem_Ico.mpr ⟨hm₁, Nat.lt_succ_of_le hm₁L⟩⟩
    have hstepB := applySingleLevelStep_agreeAbove hRank hm₁ hm₁L p prev.bases prev.coeffs
      (prev.bases.incomingCore m₁ A * ω.1) ((prev.bases.incomingCore m₁ A)ᴴ * ω.2) ω.1 ω.2
    refine ⟨fun ν hν ↦ ?_, fun j hj ↦ ?_⟩
    · have ha := (agreeAbove_iff.mp hstepB) ν (by omega : m₁ < T.lev ν)
      have hb := hB ν hν
      exact ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.1.trans hb.2.2.1, ha.2.2.2.trans hb.2.2.2⟩
    · have hstepC := StoredH2Coeffs.levelBlocks_eq_of_agreeAtLevel
        (applySingleLevelStep_agreeAtLevel_ne hRank hm₁ hm₁L p prev.bases prev.coeffs
          (prev.bases.incomingCore m₁ A * ω.1) ((prev.bases.incomingCore m₁ A)ᴴ * ω.2)
          ω.1 ω.2 (by omega : j ≠ m₁))
      have hc := hC j hj
      exact ⟨hstepC.1.trans hc.1, hstepC.2.1.trans hc.2.1, hstepC.2.2.trans hc.2.2⟩

private lemma levelRecoveryErr_eq_of_agree_ge
    {B₁ B₂ : NestedBases T PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜}
    {C₁ C₂ : StoredH2Coeffs T N PhysIdx k (CanonicalResIdx T PhysIdx k) 𝕜} {j : ℕ}
    (hB : ∀ ν, j ≤ T.lev ν → B₁.U_S ν = B₂.U_S ν ∧ B₁.U_R ν = B₂.U_R ν ∧
      B₁.V_S ν = B₂.V_S ν ∧ B₁.V_R ν = B₂.V_R ν)
    (hSR : C₁.levelSR j = C₂.levelSR j) (hRS : C₁.levelRS j = C₂.levelRS j)
    (hRR : C₁.levelRR j = C₂.levelRR j)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    B₁.levelRecoveryErr N C₁ A j = B₂.levelRecoveryErr N C₂ A j := by
  have hAg : B₁.AgreeAbove B₂ j := agreeAbove_iff.mpr fun ν hν ↦ hB ν (le_of_lt hν)
  have hU := calU_level_eq_of_agreeAbove hAg le_rfl
  have hV := calV_level_eq_of_agreeAbove hAg le_rfl
  have hUS_eq : B₁.U_S_level j = B₂.U_S_level j := by
    refine congrArg Matrix.blockDiagonal' (funext fun τ ↦ ?_)
    by_cases hm : τ.1 ∈ T.levelBoxes j
    · rw [B₁.boxSurvFactorU_of_mem hm, B₂.boxSurvFactorU_of_mem hm,
        (hB τ.1 (le_of_eq (T.mem_levelBoxes_iff.mp hm).symm)).1]
    · rw [B₁.boxSurvFactorU_of_not_mem hm, B₂.boxSurvFactorU_of_not_mem hm]
  have hUR_eq : B₁.U_R_level j = B₂.U_R_level j := by
    refine congrArg Matrix.blockDiagonal' (funext fun τ ↦ ?_)
    ext i ⟨hm, r⟩
    change (if h : τ.1 ∈ T.levelBoxes j then
        (B₁.U_R τ.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩ =
      (if h : τ.1 ∈ T.levelBoxes j then
        (B₂.U_R τ.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩
    simp [hm, (hB τ.1 (le_of_eq (T.mem_levelBoxes_iff.mp hm).symm)).2.1]
  have hVS_eq : B₁.V_S_level j = B₂.V_S_level j := by
    change B₁.swap.U_S_level j = B₂.swap.U_S_level j
    refine congrArg Matrix.blockDiagonal' (funext fun τ ↦ ?_)
    by_cases hm : τ.1 ∈ T.levelBoxes j
    · rw [B₁.swap.boxSurvFactorU_of_mem hm, B₂.swap.boxSurvFactorU_of_mem hm]
      change (B₁.V_S τ.1).submatrix id (BoxSurvIdx.compressedEquiv hm) =
        (B₂.V_S τ.1).submatrix id (BoxSurvIdx.compressedEquiv hm)
      rw [(hB τ.1 (le_of_eq (T.mem_levelBoxes_iff.mp hm).symm)).2.2.1]
    · rw [B₁.swap.boxSurvFactorU_of_not_mem hm, B₂.swap.boxSurvFactorU_of_not_mem hm]
  have hVR_eq : B₁.V_R_level j = B₂.V_R_level j := by
    change B₁.swap.U_R_level j = B₂.swap.U_R_level j
    refine congrArg Matrix.blockDiagonal' (funext fun τ ↦ ?_)
    ext i ⟨hm, r⟩
    change (if h : τ.1 ∈ T.levelBoxes j then
        (B₁.V_R τ.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩ =
      (if h : τ.1 ∈ T.levelBoxes j then
        (B₂.V_R τ.1).submatrix id (BoxResIdx.compressedEquiv h) else _) i ⟨hm, r⟩
    simp [hm, (hB τ.1 (le_of_eq (T.mem_levelBoxes_iff.mp hm).symm)).2.2.2]
  have hcalUS : B₁.calUS_level j = B₂.calUS_level j := by
    rw [B₁.calUS_level_def, B₂.calUS_level_def, hU, hUS_eq]
  have hcalUR : B₁.calUR_level j = B₂.calUR_level j := by
    rw [B₁.calUR_level_def, B₂.calUR_level_def, hU, hUR_eq]
  have hcalVS : B₁.calVS_level j = B₂.calVS_level j := by
    rw [B₁.calVS_level_def, B₂.calVS_level_def, B₁.swap.calUS_level_def, B₂.swap.calUS_level_def]
    change B₁.calV_level j * B₁.V_S_level j = B₂.calV_level j * B₂.V_S_level j
    rw [hV, hVS_eq]
  have hcalVR : B₁.calVR_level j = B₂.calVR_level j := by
    rw [B₁.calVR_level_def, B₂.calVR_level_def, B₁.swap.calUR_level_def, B₂.swap.calUR_level_def]
    change B₁.calV_level j * B₁.V_R_level j = B₂.calV_level j * B₂.V_R_level j
    rw [hV, hVR_eq]
  obtain ⟨hcalUS', _, hcalVS', _⟩ :=
    calCompleted_level_eq_of_agreeAbove hAg (Nat.lt_succ_self j)
  have hW : ∀ m, B₁.calUS_level m = B₂.calUS_level m → B₁.calVS_level m = B₂.calVS_level m →
      B₁.levelApprox m A = B₂.levelApprox m A := fun m h1 h2 ↦ by
    by_cases hm : m ≤ T.L
    · rw [B₁.levelApprox_of_le hm, B₂.levelApprox_of_le hm, B₁.levelCore_def, B₂.levelCore_def,
        h1, h2]
    · rw [B₁.levelApprox_of_gt (lt_of_not_ge hm), B₂.levelApprox_of_gt (lt_of_not_ge hm)]
  rw [levelRecoveryErr_def, levelRecoveryErr_def, B₁.levelDiff_def, B₂.levelDiff_def,
    hW (j + 1) hcalUS' hcalVS', hW j hcalUS hcalVS,
    recoveredLevelContrib_def, recoveredLevelContrib_def,
    B₁.levelZeroSSMatrix_expand, B₂.levelZeroSSMatrix_expand,
    hSR, hRS, hRR, hcalUS, hcalUR, hcalVS, hcalVR]

/-- Exact levelwise Pythagorean Frobenius error identity for Algorithm 3: since `C_term` is
recovered exactly and levelwise errors are orthogonal across levels, `‖A - Ã‖_F^2` equals the
sum over `ℓ ∈ [ℓ₀, L]` of the one-level completed-approximation errors on the exact incoming core
`incomingCore ℓ A`. -/
theorem frobenius_norm_sq_sub_resketchedMultilevelRecovery (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (sketches : ResketchedSketches T N PhysIdx k s 𝕜) :
    ‖A - (resketchedMultilevelRecovery hRank p A sketches).approx‖ ^ 2 =
      ∑ j : Finset.Ico N.ℓ₀ (T.L + 1),
        have hj₀ : N.ℓ₀ ≤ j.1 := (Finset.mem_Ico.mp j.2).1
        have hjL : j.1 ≤ T.L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp j.2).2
        let B_prev := (resketchedLevelState hRank (m := j.1 + 1) (by omega)
          (by omega : j.1 + 1 ≤ T.L + 1) p A sketches).bases
        let P_j := levelBoxPartition T N PhysIdx k hRank hj₀ hjL
        ‖B_prev.incomingCore j.1 A - P_j.singleLevelCompletedApprox p
          (B_prev.incomingCore j.1 A) (sketches j).1 (sketches j).2‖ ^ 2 := by
  let out := resketchedMultilevelRecovery hRank p A sketches
  have hUnit : out.bases.IsUnitaryComplete N.ℓ₀ :=
    isUnitaryComplete_resketchedMultilevelRecovery hRank p A sketches
  rw [resketchedMultilevelRecovery_approx,
    out.bases.frobenius_norm_sq_sub_assembledH2 N hUnit.isOrthonormal A out.coeffs,
    resketchedMultilevelRecovery_C_term, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  simp_rw [← recoveredLevelContrib_def, ← levelRecoveryErr_def]
  rw [← Finset.sum_coe_sort (Finset.Ico N.ℓ₀ (T.L + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj₀ : N.ℓ₀ ≤ j.1 := (Finset.mem_Ico.mp j.2).1
  have hjL : j.1 ≤ T.L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp j.2).2
  obtain ⟨hB, hC⟩ := resketchedLevelState_bases_coeffs_agree hRank le_rfl hj₀
    (Nat.le_succ_of_le hjL) p A sketches
  have hC' := hC j.1 le_rfl
  have hSR : out.coeffs.levelSR j.1 =
      (resketchedLevelState hRank hj₀ (Nat.le_succ_of_le hjL) p A sketches).coeffs.levelSR j.1 :=
    hC'.1
  have hRS : out.coeffs.levelRS j.1 =
      (resketchedLevelState hRank hj₀ (Nat.le_succ_of_le hjL) p A sketches).coeffs.levelRS j.1 :=
    hC'.2.1
  have hRR : out.coeffs.levelRR j.1 =
      (resketchedLevelState hRank hj₀ (Nat.le_succ_of_le hjL) p A sketches).coeffs.levelRR j.1 :=
    hC'.2.2
  have hBout : out.bases =
      (resketchedLevelState hRank le_rfl (Nat.le_succ_of_le N.ℓ₀_le) p A sketches).bases := rfl
  rw [hBout, levelRecoveryErr_eq_of_agree_ge hB hSR hRS hRR A,
    resketchedLevelState_step hRank hj₀ hjL]
  dsimp only
  have hUnitPrev := isUnitaryComplete_resketchedLevelState hRank
    (m := j.1 + 1) (by omega) (by omega : j.1 + 1 ≤ T.L + 1) p A sketches
  exact congrArg (· ^ 2) (frobenius_norm_applySingleLevelStep_levelRecoveryErr hRank hj₀ hjL p _ _
    (sketches j).1 (sketches j).2 hUnitPrev A)

end ResketchedAlgorithm

/-! ### 2. Product Gaussian Measure and Joint Measurability -/

section MeasureAndMeasurability

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

/-- Independent Gaussian `(Ω_ℓ, Ψ_ℓ)` pair law at level `ℓ`. -/
def levelSketchMeasure (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (s : ℕ → ℕ) (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    Measure (LevelSketchPair T PhysIdx k s 𝕜 ℓ) :=
  (stdGaussianFieldMatrix 𝕜 (LevelInIdx T PhysIdx k ℓ) (Fin (s ℓ))).prod
    (stdGaussianFieldMatrix 𝕜 (LevelInIdx T PhysIdx k ℓ) (Fin (s ℓ)))

instance isProbabilityMeasure_levelSketchMeasure (T : AdaptiveTree Box) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (s : ℕ → ℕ) (𝕜 : Type*) [RCLike 𝕜] (ℓ : ℕ) :
    IsProbabilityMeasure (levelSketchMeasure T PhysIdx k s 𝕜 ℓ) := by
  dsimp only [levelSketchMeasure]; infer_instance

/-- Joint product Gaussian law across active levels `N.ℓ₀ ≤ ℓ ≤ T.L` for Algorithm 3. -/
def resketchedSketchMeasure (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
    [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (s : ℕ → ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Measure (ResketchedSketches T N PhysIdx k s 𝕜) :=
  Measure.pi fun j ↦ levelSketchMeasure T PhysIdx k s 𝕜 j.1

instance isProbabilityMeasure_resketchedSketchMeasure (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ) (s : ℕ → ℕ)
    (𝕜 : Type*) [RCLike 𝕜] :
    IsProbabilityMeasure (resketchedSketchMeasure T N PhysIdx k s 𝕜) := by
  dsimp only [resketchedSketchMeasure]; infer_instance

variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] {k : Box → ℕ}
  {𝕜 : Type*} [RCLike 𝕜]

private lemma m_mul {X m l n : Type*} [MeasurableSpace X] [Fintype l]
    {f : X → Matrix m l 𝕜} {g : X → Matrix l n 𝕜} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x := TauCeti.measurable_matrix_mul.comp (hf.prodMk hg)

private lemma m_conj {X m n : Type*} [MeasurableSpace X]
    {f : X → Matrix m n 𝕜} (hf : Measurable f) : Measurable fun x ↦ (f x)ᴴ :=
  Measurable.of_eval_matrix _ fun i j ↦
    RCLike.continuous_conj.measurable.comp ((Matrix.measurable_apply (i := j) (j := i)).comp hf)

private lemma m_sub {X m n m' n' : Type*} [MeasurableSpace X] {f : X → Matrix m n 𝕜}
    (hf : Measurable f) (r : m' → m) (c : n' → n) : Measurable fun x ↦ (f x).submatrix r c :=
  Measurable.of_eval_matrix _ fun i j ↦ (Matrix.measurable_apply (i := r i) (j := c j)).comp hf

private lemma m_frob_sq {X m n : Type*} [MeasurableSpace X] [Fintype m] [Fintype n]
    {f : X → Matrix m n 𝕜} (hf : Measurable f) : Measurable fun x ↦ ‖f x‖ ^ 2 := by
  rw [show (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : m, ∑ j : n, ‖f x i j‖ ^ 2 from
    funext fun x ↦ frobenius_norm_sq_eq_sum (f x)]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hf).norm.pow_const 2

private lemma m_blockDiagonal' {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    {mf nf : ι → Type*} {F : X → ∀ i, Matrix (mf i) (nf i) 𝕜}
    (hF : ∀ i, Measurable fun x ↦ F x i) :
    Measurable fun x ↦ Matrix.blockDiagonal' (F x) := by
  refine Measurable.of_eval_matrix _ fun ⟨i, r⟩ ⟨j, c⟩ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hsub : (fun x ↦ Matrix.blockDiagonal' (F x) ⟨i, r⟩ ⟨i, c⟩) = fun x ↦ F x i r c :=
      funext fun x ↦ Matrix.blockDiagonal'_apply_eq (F x) i r c
    rw [hsub]
    exact (Matrix.measurable_apply (i := r) (j := c)).comp (hF i)
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij]

private lemma measurable_calU {X : Type*} [MeasurableSpace X] {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    {B : X → NestedBases T PhysIdx k ResIdx 𝕜} (hUS : ∀ τ, Measurable fun x ↦ (B x).U_S τ)
    (τ : Box) : Measurable fun x ↦ (B x).calU τ := by
  induction hd : T.L - T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ d ih =>
    by_cases hL : T.IsLeaf τ
    · simp only [(B _).calU_of_isLeaf hL]; exact measurable_const
    · have hch : ∀ ν : T.children τ, Measurable fun x ↦ (B x).calUS ν.1 := fun ν ↦ by
        have := T.children_lev ν.2; have := T.lev_le ν.1
        rw [show (fun x ↦ (B x).calUS ν.1) = fun x ↦ (B x).calU ν.1 * (B x).U_S ν.1 from
          funext fun x ↦ (B x).calUS_def ν.1]
        exact m_mul (ih (T.L - T.lev ν.1) (by omega) ν.1 rfl) (hUS ν.1)
      rw [show (fun x ↦ (B x).calU τ) = fun x ↦
          (Matrix.blockDiagonal' fun ν : T.children τ ↦ (B x).calUS ν.1).submatrix
            (T.nonleafBoxPhysEquiv PhysIdx hL).symm (inIdxNonleafEquiv T PhysIdx k hL) from
          funext fun x ↦ (B x).calU_of_not_isLeaf hL]
      exact m_sub (m_blockDiagonal' hch) _ _

private lemma measurable_calU_level {X : Type*} [MeasurableSpace X] {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    {B : X → NestedBases T PhysIdx k ResIdx 𝕜} (hUS : ∀ τ, Measurable fun x ↦ (B x).U_S τ)
    (ℓ : ℕ) : Measurable fun x ↦ (B x).calU_level ℓ := by
  rw [show (fun x ↦ (B x).calU_level ℓ) = fun x ↦
      (Matrix.blockDiagonal' fun τ : T.partitionBoxes ℓ ↦ (B x).calU τ.1).submatrix
        (T.levelPhysEquiv PhysIdx ℓ).symm id from funext fun x ↦ (B x).calU_level_def ℓ]
  exact m_sub (m_blockDiagonal' fun τ ↦ measurable_calU hUS τ.1) _ _

private lemma measurable_calUS_level {X : Type*} [MeasurableSpace X] {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    {B : X → NestedBases T PhysIdx k ResIdx 𝕜} (hUS : ∀ τ, Measurable fun x ↦ (B x).U_S τ)
    (ℓ : ℕ) : Measurable fun x ↦ (B x).calUS_level ℓ := by
  have hUS_lvl : Measurable fun x ↦ (B x).U_S_level ℓ := m_blockDiagonal' fun τ ↦ by
    by_cases hm : τ.1 ∈ T.levelBoxes ℓ
    · rw [show (fun x ↦ (B x).boxSurvFactorU ℓ τ.1) = fun x ↦
          ((B x).U_S τ.1).submatrix id (BoxSurvIdx.compressedEquiv hm) from
        funext fun x ↦ (B x).boxSurvFactorU_of_mem hm]
      exact m_sub (hUS τ.1) _ _
    · rw [show (fun x ↦ (B x).boxSurvFactorU ℓ τ.1) = fun _ ↦
          (1 : Matrix (InIdx T PhysIdx k τ.1) (InIdx T PhysIdx k τ.1) 𝕜).submatrix id
            (BoxSurvIdx.uncompressedEquiv hm) from
        funext fun x ↦ (B x).boxSurvFactorU_of_not_mem hm]
      exact measurable_const
  rw [show (fun x ↦ (B x).calUS_level ℓ) = fun x ↦ (B x).calU_level ℓ * (B x).U_S_level ℓ from
    funext fun x ↦ (B x).calUS_level_def ℓ]
  exact m_mul (measurable_calU_level hUS ℓ) hUS_lvl

private lemma measurable_calUR_level {X : Type*} [MeasurableSpace X] {ResIdx : Box → Type*}
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
    {B : X → NestedBases T PhysIdx k ResIdx 𝕜} (hUS : ∀ τ, Measurable fun x ↦ (B x).U_S τ)
    (hUR : ∀ τ, Measurable fun x ↦ (B x).U_R τ) (ℓ : ℕ) :
    Measurable fun x ↦ (B x).calUR_level ℓ := by
  have hUR_lvl : Measurable fun x ↦ (B x).U_R_level ℓ := m_blockDiagonal' fun τ ↦
    Measurable.of_eval_matrix _ fun i ⟨hm, r⟩ ↦ by
      change Measurable fun x ↦
        (if h : τ.1 ∈ T.levelBoxes ℓ then ((B x).U_R τ.1).submatrix id (BoxResIdx.compressedEquiv h)
          else _) i ⟨hm, r⟩
      simp only [hm, ↓reduceDIte, Matrix.submatrix_apply, id_eq, BoxResIdx.compressedEquiv_apply]
      exact (Matrix.measurable_apply (i := i) (j := r)).comp (hUR τ.1)
  rw [show (fun x ↦ (B x).calUR_level ℓ) = fun x ↦ (B x).calU_level ℓ * (B x).U_R_level ℓ from
    funext fun x ↦ (B x).calUR_level_def ℓ]
  exact m_mul (measurable_calU_level hUS ℓ) hUR_lvl

private lemma measurable_resketchedLevelState (hRank : T.IsRankBounded N PhysIdx k)
    {m : ℕ} (hm₀ : N.ℓ₀ ≤ m) (hm : m ≤ T.L + 1) (p : ℕ) {s : ℕ → ℕ}
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    let st := resketchedLevelState hRank hm₀ hm p (s := s) A
    (∀ τ, Measurable fun sk ↦ (st sk).bases.U_S τ) ∧
      (∀ τ, Measurable fun sk ↦ (st sk).bases.U_R τ) ∧
      (∀ τ, Measurable fun sk ↦ (st sk).bases.V_S τ) ∧
      (∀ τ, Measurable fun sk ↦ (st sk).bases.V_R τ) ∧
      (∀ ρ σ, Measurable fun sk ↦ (st sk).coeffs.C_SR ρ σ) ∧
      (∀ ρ σ, Measurable fun sk ↦ (st sk).coeffs.C_RS ρ σ) ∧
      (∀ ρ σ, Measurable fun sk ↦ (st sk).coeffs.C_RR ρ σ) ∧
      (∀ ρ lf, Measurable fun sk ↦ (st sk).coeffs.C_coarse ρ lf) ∧
      (∀ lf σ, Measurable fun sk ↦ (st sk).coeffs.C_fine lf σ) := by
  induction hd : T.L + 1 - m generalizing m with
  | zero =>
    obtain rfl : m = T.L + 1 := by omega
    simp only [resketchedLevelState_top]
    exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const,
      fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const⟩
  | succ d ih =>
    have hmL : m ≤ T.L := by omega
    obtain ⟨hUS, hUR, hVS, hVR, hSR, hRS, hRR, hCo, hFi⟩ :=
      ih (m := m + 1) (by omega) (by omega) (by omega)
    let prev := resketchedLevelState hRank (m := m + 1) (by omega) (by omega) p (s := s) A
    let P_m := levelBoxPartition T N PhysIdx k hRank hm₀ hmL
    let j : Finset.Ico N.ℓ₀ (T.L + 1) := ⟨m, Finset.mem_Ico.mpr ⟨hm₀, Nat.lt_succ_of_le hmL⟩⟩
    have hΩ : Measurable fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦ (sk j).1 :=
      measurable_fst.comp (measurable_pi_apply j)
    have hΨ : Measurable fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦ (sk j).2 :=
      measurable_snd.comp (measurable_pi_apply j)
    have hcalU : Measurable fun sk ↦ (prev sk).bases.calU_level m := measurable_calU_level hUS m
    have hcalV : Measurable fun sk ↦ (prev sk).bases.calV_level m := by
      rw [show (fun sk ↦ (prev sk).bases.calV_level m) = fun sk ↦ (prev sk).bases.swap.calU_level m
        from rfl]
      exact measurable_calU_level hVS m
    have hIn : Measurable fun sk ↦ (prev sk).bases.incomingCore m A := by
      rw [show (fun sk ↦ (prev sk).bases.incomingCore m A) = fun sk ↦
          ((prev sk).bases.calU_level m)ᴴ * A * (prev sk).bases.calV_level m from
        funext fun sk ↦ (prev sk).bases.incomingCore_def m A]
      exact m_mul (m_mul (m_conj hcalU) measurable_const) hcalV
    have hY : Measurable fun sk ↦ (prev sk).bases.incomingCore m A * (sk j).1 := m_mul hIn hΩ
    have hZ : Measurable fun sk ↦ ((prev sk).bases.incomingCore m A)ᴴ * (sk j).2 :=
      m_mul (m_conj hIn) hΨ
    have h_step : ∀ sk, resketchedLevelState hRank hm₀ (Nat.le_succ_of_le hmL) p A sk =
        applySingleLevelStep hRank hm₀ hmL p (prev sk).bases (prev sk).coeffs
          ((prev sk).bases.incomingCore m A * (sk j).1)
          (((prev sk).bases.incomingCore m A)ᴴ * (sk j).2) (sk j).1 (sk j).2 :=
      fun sk ↦ resketchedLevelState_step hRank hm₀ hmL p A sk
    dsimp only
    simp_rw [h_step]
    exact measurable_applySingleLevelStep hRank hm₀ hmL p hUS hUR hVS hVR hSR hRS hRR hCo hFi
      hY hZ hΩ hΨ

/-- Borel measurability of the physical-coordinate matrix recovered by Algorithm 3. -/
theorem measurable_resketchedMultilevelRecovery_approx (hRank : T.IsRankBounded N PhysIdx k)
    (p : ℕ) {s : ℕ → ℕ} (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Measurable fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
      (resketchedMultilevelRecovery hRank p A sk).approx := by
  obtain ⟨hUS, hUR, hVS, hVR, hSR, hRS, hRR, hCo, hFi⟩ :=
    measurable_resketchedLevelState hRank le_rfl (Nat.le_succ_of_le N.ℓ₀_le) p A (s := s)
  let out := resketchedMultilevelRecovery hRank p A (s := s)
  have hcalUS0 : Measurable fun sk ↦ (out sk).bases.calUS_level N.ℓ₀ :=
    measurable_calUS_level hUS N.ℓ₀
  have hcalVS0 : Measurable fun sk ↦ (out sk).bases.calVS_level N.ℓ₀ :=
    measurable_calUS_level hVS N.ℓ₀
  have hCterm : Measurable fun sk ↦ (out sk).coeffs.C_term :=
    m_mul (m_conj hcalUS0) (m_mul measurable_const hcalVS0)
  have hZ : ∀ ℓ, Measurable fun sk ↦ (out sk).bases.levelZeroSSMatrix ℓ
      ((out sk).coeffs.levelSR ℓ) ((out sk).coeffs.levelRS ℓ) ((out sk).coeffs.levelRR ℓ) :=
    fun ℓ ↦ by
      have hmSR : Measurable fun sk ↦ (out sk).coeffs.levelSR ℓ :=
        Measurable.of_eval_matrix _ fun ⟨⟨ρ, hρ⟩, s'⟩ ⟨⟨σ, _⟩, .compressed _ r⟩ ↦ by
          dsimp only [StoredH2Coeffs.levelSR, Matrix.of_apply]
          by_cases hnr : σ ∈ N.near ℓ ρ <;> simp only [hnr, ↓reduceIte]
          · cases s' with
            | compressed _ i => exact (Matrix.measurable_apply).comp (hSR ρ σ)
            | uncompressed hnm idx => exact (Matrix.measurable_apply).comp (hFi _ σ)
          · exact measurable_const
      have hmRS : Measurable fun sk ↦ (out sk).coeffs.levelRS ℓ :=
        Measurable.of_eval_matrix _ fun ⟨⟨ρ, _⟩, .compressed _ r⟩ ⟨⟨σ, hσ⟩, s'⟩ ↦ by
          dsimp only [StoredH2Coeffs.levelRS, Matrix.of_apply]
          by_cases hnr : σ ∈ N.near ℓ ρ <;> simp only [hnr, ↓reduceIte]
          · cases s' with
            | compressed _ j' => exact (Matrix.measurable_apply).comp (hRS ρ σ)
            | uncompressed hnm idx => exact (Matrix.measurable_apply).comp (hCo ρ _)
          · exact measurable_const
      have hmRR : Measurable fun sk ↦ (out sk).coeffs.levelRR ℓ :=
        Measurable.of_eval_matrix _ fun ⟨⟨ρ, _⟩, .compressed _ r₁⟩ ⟨⟨σ, _⟩, .compressed _ r₂⟩ ↦ by
          dsimp only [StoredH2Coeffs.levelRR, Matrix.of_apply]
          by_cases hnr : σ ∈ N.near ℓ ρ <;> simp only [hnr, ↓reduceIte]
          · exact (Matrix.measurable_apply).comp (hRR ρ σ)
          · exact measurable_const
      rw [show (fun sk ↦ (out sk).bases.levelZeroSSMatrix ℓ ((out sk).coeffs.levelSR ℓ)
          ((out sk).coeffs.levelRS ℓ) ((out sk).coeffs.levelRR ℓ)) = fun sk ↦
            (out sk).bases.calUS_level ℓ * (out sk).coeffs.levelSR ℓ *
              ((out sk).bases.calVR_level ℓ)ᴴ +
            (out sk).bases.calUR_level ℓ * (out sk).coeffs.levelRS ℓ *
              ((out sk).bases.calVS_level ℓ)ᴴ +
            (out sk).bases.calUR_level ℓ * (out sk).coeffs.levelRR ℓ *
              ((out sk).bases.calVR_level ℓ)ᴴ from
        funext fun sk ↦ (out sk).bases.levelZeroSSMatrix_expand ℓ _ _ _]
      have hadd {f g : ResketchedSketches T N PhysIdx k s 𝕜 →
          Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜}
          (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ f x + g x :=
        Measurable.of_eval_matrix _ fun i j ↦
          ((Matrix.measurable_apply (i := i) (j := j)).comp hf).add
            ((Matrix.measurable_apply (i := i) (j := j)).comp hg)
      have hcUS := measurable_calUS_level hUS ℓ
      have hcUR := measurable_calUR_level hUS hUR ℓ
      have hcVS : Measurable fun sk ↦ (out sk).bases.calVS_level ℓ :=
        measurable_calUS_level hVS ℓ
      have hcVR : Measurable fun sk ↦ (out sk).bases.calVR_level ℓ :=
        measurable_calUR_level hVS hVR ℓ
      exact hadd (hadd (m_mul (m_mul hcUS hmSR) (m_conj hcVR))
        (m_mul (m_mul hcUR hmRS) (m_conj hcVS))) (m_mul (m_mul hcUR hmRR) (m_conj hcVR))
  rw [show (fun sk ↦ (out sk).approx) = fun sk ↦
      (out sk).bases.calUS_level N.ℓ₀ * (out sk).coeffs.C_term *
        ((out sk).bases.calVS_level N.ℓ₀)ᴴ +
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), (out sk).bases.levelZeroSSMatrix ℓ
        ((out sk).coeffs.levelSR ℓ) ((out sk).coeffs.levelRS ℓ) ((out sk).coeffs.levelRR ℓ) from
    funext fun sk ↦ (out sk).bases.assembledH2_def N (out sk).coeffs]
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have h1 : Measurable fun sk ↦
      ((out sk).bases.calUS_level N.ℓ₀ * (out sk).coeffs.C_term *
        ((out sk).bases.calVS_level N.ℓ₀)ᴴ) i j :=
    (Matrix.measurable_apply (i := i) (j := j)).comp
      (m_mul (m_mul hcalUS0 hCterm) (m_conj hcalVS0))
  have h2 : Measurable fun sk ↦ ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
      ((out sk).bases.levelZeroSSMatrix ℓ ((out sk).coeffs.levelSR ℓ)
        ((out sk).coeffs.levelRS ℓ) ((out sk).coeffs.levelRR ℓ)) i j :=
    Finset.measurable_sum _ fun ℓ _ ↦ (Matrix.measurable_apply (i := i) (j := j)).comp (hZ ℓ)
  simp only [Matrix.add_apply, Matrix.sum_apply]
  exact h1.add h2

/-- Borel measurability of `‖A - Ã‖_F` and `‖A - Ã‖_F ^ 2` for Algorithm 3. -/
theorem measurable_resketched_recovery_frobenius (hRank : T.IsRankBounded N PhysIdx k)
    (p : ℕ) {s : ℕ → ℕ} (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Measurable (fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖) ∧
      Measurable (fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖ ^ 2) := by
  have hsub : Measurable fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
      A - (resketchedMultilevelRecovery hRank p A sk).approx :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_const.sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp
        (measurable_resketchedMultilevelRecovery_approx hRank p A))
  have hsq := m_frob_sq hsub
  refine ⟨?_, hsq⟩
  rw [show (fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
      ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖) =
      fun sk ↦ Real.sqrt (‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖ ^ 2) from
    funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact Real.continuous_sqrt.measurable.comp hsq

end MeasureAndMeasurability

/-! ### 3. Theorem 4.3: Global Quasi-Optimal Resketched Recovery and Query Counts -/

section ResketchedQuasiOptimality

variable {Box : Type*} [Fintype Box] [DecidableEq Box] {T : AdaptiveTree Box} {N : LevelNear T}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma integrable_and_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} {c : ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hc_nn : 0 ≤ c) (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal c) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ c := by
  have hlt : HasFiniteIntegral f ν := by
    change ∫⁻ x, ‖f x‖ₑ ∂ν < ⊤
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint : Integrable f ν := ⟨hf_meas.aestronglyMeasurable, hlt⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hc_nn).mp
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)).trans_le hlint)⟩

private lemma integrable_and_integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf2 : Integrable (fun x ↦ f x ^ 2) ν) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) := by
  have hf_int : Integrable f ν :=
    ((integrable_const (1 : ℝ)).add hf2).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf_nn x)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (f x - 1)])
  refine ⟨hf_int, ?_⟩; set m : ℝ := ∫ x, f x ∂ν; have hm_nn : 0 ≤ m := integral_nonneg hf_nn
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) ν :=
    hf2.sub (hf_int.const_mul (2 * m))
  have hvar_nn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 from funext fun _ ↦
      by ring, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hf2 (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar_nn
  rw [← Real.sqrt_sq hm_nn]; refine Real.sqrt_le_sqrt ?_
  change 0 ≤ (∫ x, f x ^ 2 ∂ν) - 2 * m * m + m ^ 2 at hvar_nn; nlinarith

omit [∀ lf, DecidableEq (PhysIdx lf)] in
private lemma measurePreserving_splitLevelSketch (s : ℕ → ℕ) (j : Finset.Ico N.ℓ₀ (T.L + 1)) :
    let I := Finset.Ico N.ℓ₀ (T.L + 1)
    let patch : (∀ i : {i : I // i ≠ j}, LevelSketchPair T PhysIdx k s 𝕜 i.1.1) ×
        LevelSketchPair T PhysIdx k s 𝕜 j.1 → ResketchedSketches T N PhysIdx k s 𝕜 :=
      fun p i ↦ if h : i = j then h ▸ p.2 else p.1 ⟨i, h⟩
    MeasurePreserving patch
      ((Measure.pi fun i : {i : I // i ≠ j} ↦ levelSketchMeasure T PhysIdx k s 𝕜 i.1.1).prod
        (levelSketchMeasure T PhysIdx k s 𝕜 j.1))
      (resketchedSketchMeasure T N PhysIdx k s 𝕜) := by
  intro I patch
  let α : I → Type _ := fun i ↦ LevelSketchPair T PhysIdx k s 𝕜 i.1
  let e : {i : I // i ≠ j} ⊕ Unit ≃ I :=
    { toFun := fun | .inl x => x.1 | .inr _ => j
      invFun := fun i ↦ if h : i = j then .inr () else .inl ⟨i, h⟩
      left_inv := fun | .inl ⟨x, hx⟩ => by simp [hx] | .inr () => by simp
      right_inv := fun i ↦ by by_cases h : i = j <;> simp [h] }
  let mp₁ := (MeasurePreserving.id (μ := Measure.pi fun i : {i : I // i ≠ j} ↦
      levelSketchMeasure T PhysIdx k s 𝕜 i.1.1)).prod
    (measurePreserving_funUnique (levelSketchMeasure T PhysIdx k s 𝕜 j.1) Unit).symm
  let mp₂ := measurePreserving_sumPiEquivProdPi_symm
    (fun x : {i : I // i ≠ j} ⊕ Unit ↦ levelSketchMeasure T PhysIdx k s 𝕜 (e x).1)
  let mp₃ := measurePreserving_piCongrLeft
    (fun i : I ↦ levelSketchMeasure T PhysIdx k s 𝕜 i.1) e
  refine (mp₃.comp (mp₂.comp mp₁)).congr ?_ (ae_of_all _ fun ⟨sk_r, ω_j⟩ ↦ ?_)
  · rw [measurable_pi_iff]; intro i
    by_cases h : i = j
    · subst h
      rw [show (fun x ↦ patch x i) = fun x ↦ x.2 from funext fun x ↦ dite_eq_left rfl]
      exact measurable_snd
    · rw [show (fun x ↦ patch x i) = fun x ↦ x.1 ⟨i, h⟩ from funext fun x ↦ dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_fst
  · ext1 i
    by_cases h : i = j
    · subst h
      change (Equiv.piCongrLeft α e) ((Equiv.sumPiEquivProdPi (fun b ↦ α (e b))).symm
        (sk_r, (Equiv.funUnique Unit (α i)).symm ω_j)) (e (.inr ())) = patch (sk_r, ω_j) i
      rw [Equiv.piCongrLeft_apply_apply]; simp [patch]
    · change (Equiv.piCongrLeft α e) ((Equiv.sumPiEquivProdPi (fun b ↦ α (e b))).symm
        (sk_r, (Equiv.funUnique Unit (α j)).symm ω_j)) (e (.inl ⟨i, h⟩)) = patch (sk_r, ω_j) i
      rw [Equiv.piCongrLeft_apply_apply]; simp [patch, h]

private lemma integrable_and_integral_levelErrSq_le (hRank : T.IsRankBounded N PhysIdx k)
    (hNest : N.IsNestedNear) {p : ℕ} {s : ℕ → ℕ} (hp : 2 ≤ p)
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (j : Finset.Ico N.ℓ₀ (T.L + 1)) :
    have hj₀ : N.ℓ₀ ≤ j.1 := (Finset.mem_Ico.mp j.2).1
    have hjL : j.1 ≤ T.L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp j.2).2
    let B_prev (sk : ResketchedSketches T N PhysIdx k s 𝕜) :=
      (resketchedLevelState hRank (m := j.1 + 1) (by omega)
        (by omega : j.1 + 1 ≤ T.L + 1) p A sk).bases
    let P_j := levelBoxPartition T N PhysIdx k hRank hj₀ hjL
    let f_j (sk : ResketchedSketches T N PhysIdx k s 𝕜) : ℝ :=
      ‖(B_prev sk).incomingCore j.1 A -
        P_j.singleLevelCompletedApprox p ((B_prev sk).incomingCore j.1 A) (sk j).1 (sk j).2‖ ^ 2
    Integrable f_j (resketchedSketchMeasure T N PhysIdx k s 𝕜) ∧
      ∫ sk, f_j sk ∂(resketchedSketchMeasure T N PhysIdx k s 𝕜) ≤
        2 * (multilevelBeta T N PhysIdx k p) ^ 2 * (T.h2Opt N PhysIdx k A) ^ 2 := by
  intro hj₀ hjL B_prev P_j f_j
  have hf_m : Measurable f_j := by
    obtain ⟨hUS, _, hVS, _, _, _, _, _, _⟩ :=
      measurable_resketchedLevelState hRank (m := j.1 + 1) (by omega) (by omega) p A (s := s)
    have hcalU := measurable_calU_level hUS j.1
    have hcalV : Measurable fun sk ↦ (B_prev sk).calV_level j.1 := by
      change Measurable fun sk ↦ (B_prev sk).swap.calU_level j.1
      exact measurable_calU_level hVS j.1
    have hIn : Measurable fun sk ↦ (B_prev sk).incomingCore j.1 A := by
      rw [show (fun sk ↦ (B_prev sk).incomingCore j.1 A) = fun sk ↦
          ((B_prev sk).calU_level j.1)ᴴ * A * (B_prev sk).calV_level j.1 from
        funext fun sk ↦ (B_prev sk).incomingCore_def j.1 A]
      exact m_mul (m_mul (m_conj hcalU) measurable_const) hcalV
    have hΩ : Measurable fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦ (sk j).1 :=
      measurable_fst.comp (measurable_pi_apply j)
    have hΨ : Measurable fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦ (sk j).2 :=
      measurable_snd.comp (measurable_pi_apply j)
    let g_comp := fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
      P_j.singleLevelCompletedApprox p ((B_prev sk).incomingCore j.1 A) (sk j).1 (sk j).2
    have hY := m_mul hIn hΩ
    have hZ := m_mul (m_conj hIn) hΨ
    obtain ⟨oUS, oUR, oVS, oVR, oSR, oRS, oRR⟩ :=
      P_j.measurable_singleLevelRecovery p hY hZ hΩ hΨ
    have hg_m : Measurable g_comp := by
      let b : ResketchedSketches T N PhysIdx k s 𝕜 → OneLevelBases P_j 𝕜 := fun sk ↦
        (P_j.singleLevelRecovery p ((B_prev sk).incomingCore j.1 A * (sk j).1)
          (((B_prev sk).incomingCore j.1 A)ᴴ * (sk j).2) (sk j).1 (sk j).2).bases
      have hUSg : Measurable fun sk ↦ (b sk).U_S_global :=
        Measurable.of_eval_matrix _ fun ⟨τ, i⟩ ⟨σ, s'⟩ ↦ by
          by_cases h : τ = σ
          · subst h; cases s' with
            | compressed hτ s₀ =>
              simp only [OneLevelBases.U_S_global_def, Matrix.blockDiagonal'_apply_eq,
                OneLevelBases.U_S_box_compressed_apply]
              exact (Matrix.measurable_apply (i := i) (j := s₀)).comp (oUS τ)
            | uncompressed hτ i' =>
              simp only [OneLevelBases.U_S_global_def, Matrix.blockDiagonal'_apply_eq,
                OneLevelBases.U_S_box_uncompressed_apply]
              exact measurable_const
          · simp [OneLevelBases.U_S_global_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]
      have hURg : Measurable fun sk ↦ (b sk).U_R_global :=
        Measurable.of_eval_matrix _ fun ⟨τ, i⟩ ⟨σ, r'⟩ ↦ by
          by_cases h : τ = σ
          · subst h; cases r' with
            | compressed hτ r₀ =>
              simp only [OneLevelBases.U_R_global_def, Matrix.blockDiagonal'_apply_eq,
                OneLevelBases.U_R_box_compressed_apply]
              exact (Matrix.measurable_apply (i := i) (j := r₀)).comp (oUR τ)
          · simp [OneLevelBases.U_R_global_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]
      have hVSg : Measurable fun sk ↦ (b sk).V_S_global :=
        Measurable.of_eval_matrix _ fun ⟨τ, i⟩ ⟨σ, s'⟩ ↦ by
          by_cases h : τ = σ
          · subst h; cases s' with
            | compressed hτ s₀ =>
              simp only [OneLevelBases.V_S_global_def, OneLevelBases.V_S_box_def,
                Matrix.blockDiagonal'_apply_eq, OneLevelBases.U_S_box_compressed_apply,
                OneLevelBases.swap_U_S]
              exact (Matrix.measurable_apply (i := i) (j := s₀)).comp (oVS τ)
            | uncompressed hτ i' =>
              simp only [OneLevelBases.V_S_global_def, OneLevelBases.V_S_box_def,
                Matrix.blockDiagonal'_apply_eq, OneLevelBases.U_S_box_uncompressed_apply]
              exact measurable_const
          · simp [OneLevelBases.V_S_global_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]
      have hVRg : Measurable fun sk ↦ (b sk).V_R_global :=
        Measurable.of_eval_matrix _ fun ⟨τ, i⟩ ⟨σ, r'⟩ ↦ by
          by_cases h : τ = σ
          · subst h; cases r' with
            | compressed hτ r₀ =>
              simp only [OneLevelBases.V_R_global_def, OneLevelBases.V_R_box_def,
                Matrix.blockDiagonal'_apply_eq, OneLevelBases.U_R_box_compressed_apply,
                OneLevelBases.swap_U_R]
              exact (Matrix.measurable_apply (i := i) (j := r₀)).comp (oVR τ)
          · simp [OneLevelBases.V_R_global_def, Matrix.blockDiagonal'_apply_ne _ _ _ h]
      have hCSS : Measurable fun sk ↦ (b sk).C_SS ((B_prev sk).incomingCore j.1 A) := by
        simp_rw [OneLevelBases.C_SS_def]
        exact m_mul (m_mul (m_conj hUSg) hIn) hVSg
      have hadd {g₁ g₂ : ResketchedSketches T N PhysIdx k s 𝕜 → Matrix P_j.TotalIdx P_j.TotalIdx 𝕜}
          (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) : Measurable fun x ↦ g₁ x + g₂ x :=
        Measurable.of_eval_matrix _ fun r c ↦
          ((Matrix.measurable_apply (i := r) (j := c)).comp hg₁).add
            ((Matrix.measurable_apply (i := r) (j := c)).comp hg₂)
      rw [show g_comp = fun sk ↦
          (b sk).U_S_global * (b sk).C_SS ((B_prev sk).incomingCore j.1 A) * ((b sk).V_S_global)ᴴ +
          (b sk).U_S_global * (P_j.singleLevelRecovery p _ _ _ _).M_SR * ((b sk).V_R_global)ᴴ +
          (b sk).U_R_global * (P_j.singleLevelRecovery p _ _ _ _).M_RS * ((b sk).V_S_global)ᴴ +
          (b sk).U_R_global * (P_j.singleLevelRecovery p _ _ _ _).M_RR * ((b sk).V_R_global)ᴴ from
        funext fun sk ↦ by
          dsimp only [g_comp]; rw [P_j.singleLevelCompletedApprox_def]
          exact (b sk).assemble_eq_add _ _ _ _]
      exact hadd (hadd (hadd (m_mul (m_mul hUSg hCSS) (m_conj hVSg))
        (m_mul (m_mul hUSg oSR) (m_conj hVRg))) (m_mul (m_mul hURg oRS) (m_conj hVSg)))
        (m_mul (m_mul hURg oRR) (m_conj hVRg))
    exact m_frob_sq (Measurable.of_eval_matrix _ fun r c ↦
      ((Matrix.measurable_apply (i := r) (j := c)).comp hIn).sub
        ((Matrix.measurable_apply (i := r) (j := c)).comp hg_m))
  have hmp := measurePreserving_splitLevelSketch (T := T) (N := N) (PhysIdx := PhysIdx)
    (k := k) (𝕜 := 𝕜) s j
  let patch : (∀ i : {i : Finset.Ico N.ℓ₀ (T.L + 1) // i ≠ j},
      LevelSketchPair T PhysIdx k s 𝕜 i.1.1) × LevelSketchPair T PhysIdx k s 𝕜 j.1 →
      ResketchedSketches T N PhysIdx k s 𝕜 := fun p i ↦ if h : i = j then h ▸ p.2 else p.1 ⟨i, h⟩
  let φ : _ → ℝ := fun q ↦ f_j (patch q)
  have hφ_m : Measurable φ := hf_m.comp hmp.measurable
  let hbound : ℝ := 2 * (multilevelBeta T N PhysIdx k p) ^ 2 * (T.h2Opt N PhysIdx k A) ^ 2
  have hb_nn : 0 ≤ hbound := by positivity
  refine integrable_and_integral_le_of_lintegral_le hf_m (fun _ ↦ sq_nonneg _) hb_nn ?_
  rw [show ∫⁻ sk, ENNReal.ofReal (f_j sk) ∂(resketchedSketchMeasure T N PhysIdx k s 𝕜) =
        ∫⁻ q, ENNReal.ofReal (φ q)
          ∂((Measure.pi fun i : {i : Finset.Ico N.ℓ₀ (T.L + 1) // i ≠ j} ↦
            levelSketchMeasure T PhysIdx k s 𝕜 i.1.1).prod
            (levelSketchMeasure T PhysIdx k s 𝕜 j.1)) by
      rw [← hmp.map_eq, lintegral_map hf_m.ennreal_ofReal hmp.measurable],
    lintegral_prod _ hφ_m.ennreal_ofReal.aemeasurable]
  have hs_w : P_j.minSampleWidth p ≤ Fintype.card (Fin (s j.1)) := by
    rw [Fintype.card_fin, ← levelMinSampleWidth_eq_minSampleWidth hRank p hj₀ hjL]
    exact hs j.1 j.2
  have hslice (sk_r : ∀ i : {i : Finset.Ico N.ℓ₀ (T.L + 1) // i ≠ j},
      LevelSketchPair T PhysIdx k s 𝕜 i.1.1) :
      ∫⁻ ω_j, ENNReal.ofReal (φ (sk_r, ω_j)) ∂(levelSketchMeasure T PhysIdx k s 𝕜 j.1) ≤
        ENNReal.ofReal hbound := by
    let sk₀ := patch (sk_r, (0, 0))
    let B₀ := B_prev sk₀
    let C₀ := B₀.incomingCore j.1 A
    have hconst : ∀ ω_j, φ (sk_r, ω_j) =
        ‖C₀ - P_j.singleLevelCompletedApprox p C₀ ω_j.1 ω_j.2‖ ^ 2 := fun ω_j ↦ by
      have hAg : resketchedLevelState hRank (m := j.1 + 1) (by omega)
          (by omega : j.1 + 1 ≤ T.L + 1) p A (patch (sk_r, ω_j)) =
          resketchedLevelState hRank (m := j.1 + 1) (by omega)
            (by omega : j.1 + 1 ≤ T.L + 1) p A sk₀ := by
        refine resketchedLevelState_eq_of_agree_ge hRank (by omega) (by omega) p A fun ℓ hℓ ↦ ?_
        have hne : ℓ ≠ j := fun h ↦ by subst h; omega
        simp [patch, sk₀, hne]
      have hB_eq : B_prev (patch (sk_r, ω_j)) = B₀ := congrArg LevelStepOut.bases hAg
      have hω_eq : (patch (sk_r, ω_j)) j = ω_j := dite_eq_left rfl
      dsimp only [φ, f_j]; rw [hB_eq, hω_eq]
    simp_rw [hconst]
    have hint := P_j.integrable_frobenius_norm_sq_sub_singleLevelCompletedApprox C₀ hp hs_w
    dsimp only [levelSketchMeasure]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := P_j.integral_frobenius_norm_sq_sub_singleLevelCompletedApprox_le C₀ hp hs_w
    have h2 : (P_j.maxBeta p) ^ 2 ≤ (multilevelBeta T N PhysIdx k p) ^ 2 :=
      pow_le_pow_left₀ (P_j.maxBeta_nonneg p) (maxBeta_le_multilevelBeta hRank p hj₀ hjL) 2
    have hUnit0 := isUnitaryComplete_resketchedLevelState hRank
      (m := j.1 + 1) (by omega) (by omega : j.1 + 1 ≤ T.L + 1) p A sk₀
    have h3 : (P_j.oneLevelOpt C₀) ^ 2 ≤ (T.h2Opt N PhysIdx k A) ^ 2 :=
      pow_le_pow_left₀ (P_j.oneLevelOpt_nonneg C₀)
        (oneLevelOpt_incomingCore_le_h2Opt B₀ hRank hNest hj₀ hjL hUnit0.isOrthonormal A) 2
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h3 (sq_nonneg _)
      (by positivity))
  exact (lintegral_mono hslice).trans (by dsimp only [hbound]; simp)

/-- Integrability of the squared Frobenius error `‖A - Ã‖_F ^ 2` for Algorithm 3. -/
theorem integrable_resketched_recovery_frobenius_sq (hRank : T.IsRankBounded N PhysIdx k)
    (hNest : N.IsNestedNear) {p : ℕ} {s : ℕ → ℕ} (hp : 2 ≤ p)
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Integrable (fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖ ^ 2)
      (resketchedSketchMeasure T N PhysIdx k s 𝕜) := by
  simp_rw [frobenius_norm_sq_sub_resketchedMultilevelRecovery hRank p A]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_and_integral_levelErrSq_le hRank hNest hp hs A j).1

/-- Expected squared Frobenius recovery bound for Algorithm 3:
`𝔼[‖A - Ã‖_F^2] ≤ 2(L - ℓ₀ + 1) β^2 OPT^2`. -/
theorem resketched_recovery_expected_frobenius_sq_le (hRank : T.IsRankBounded N PhysIdx k)
    (hNest : N.IsNestedNear) {p : ℕ} {s : ℕ → ℕ} (hp : 2 ≤ p)
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ∫ sk : ResketchedSketches T N PhysIdx k s 𝕜,
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖ ^ 2
      ∂(resketchedSketchMeasure T N PhysIdx k s 𝕜) ≤
      2 * ((T.L - N.ℓ₀ + 1 : ℕ) : ℝ) * (multilevelBeta T N PhysIdx k p) ^ 2 *
        (T.h2Opt N PhysIdx k A) ^ 2 := by
  simp_rw [frobenius_norm_sq_sub_resketchedMultilevelRecovery hRank p A]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_and_integral_levelErrSq_le hRank hNest hp hs A j).1]
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (Finset.Ico N.ℓ₀ (T.L + 1))) _
    (2 * (multilevelBeta T N PhysIdx k p) ^ 2 * (T.h2Opt N PhysIdx k A) ^ 2)
    fun j _ ↦ (integrable_and_integral_levelErrSq_le hRank hNest hp hs A j).2
  have hcard : (Finset.univ : Finset (Finset.Ico N.ℓ₀ (T.L + 1))).card = T.L - N.ℓ₀ + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.card_Ico]; have := N.ℓ₀_le; omega
  exact hsum.trans_eq (by rw [hcard, nsmul_eq_mul]; ring)

/-- Integrability of the Frobenius error `‖A - Ã‖_F` for Algorithm 3. -/
theorem integrable_resketched_recovery_frobenius (hRank : T.IsRankBounded N PhysIdx k)
    (hNest : N.IsNestedNear) {p : ℕ} {s : ℕ → ℕ} (hp : 2 ≤ p)
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    Integrable (fun sk : ResketchedSketches T N PhysIdx k s 𝕜 ↦
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖)
      (resketchedSketchMeasure T N PhysIdx k s 𝕜) :=
  (integrable_and_integral_le_sqrt_integral_sq
    (measurable_resketched_recovery_frobenius hRank p A).1 (fun _ ↦ norm_nonneg _)
    (integrable_resketched_recovery_frobenius_sq hRank hNest hp hs A)).1

/-- **Theorem 4.3 (`\label{thm:resketched-quasioptimality}`, `\eqref{eq:resketched-error-bound}`):**
For `p ≥ 2` and `s ℓ ≥ levelMinSampleWidth T N PhysIdx k p ℓ` on `N.ℓ₀ ≤ ℓ ≤ T.L`, resketched
recovery satisfies `𝔼‖A - Ã‖_F ≤ √(2(L - ℓ₀ + 1)) · β · OPT`, with forward queries
`resketchedForwardQueries T N PhysIdx k s` and adjoint queries `resketchedAdjointQueries T N s`. -/
theorem resketched_recovery_expected_frobenius_le (hRank : T.IsRankBounded N PhysIdx k)
    (hNest : N.IsNestedNear) {p : ℕ} {s : ℕ → ℕ} (hp : 2 ≤ p)
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ∫ sk : ResketchedSketches T N PhysIdx k s 𝕜,
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖
      ∂(resketchedSketchMeasure T N PhysIdx k s 𝕜) ≤
      Real.sqrt (2 * ((T.L - N.ℓ₀ + 1 : ℕ) : ℝ)) * multilevelBeta T N PhysIdx k p *
        T.h2Opt N PhysIdx k A := by
  refine (integrable_and_integral_le_sqrt_integral_sq
    (measurable_resketched_recovery_frobenius hRank p A).1 (fun _ ↦ norm_nonneg _)
    (integrable_resketched_recovery_frobenius_sq hRank hNest hp hs A)).2.trans ?_
  refine (Real.sqrt_le_sqrt
    (resketched_recovery_expected_frobenius_sq_le hRank hNest hp hs A)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (multilevelBeta_nonneg T N PhysIdx k p),
    Real.sqrt_sq (T.h2Opt_nonneg N PhysIdx k A)]

/-- Exact-recovery specialization of Theorem 4.3: if `A ∈ T.H2Class N PhysIdx k 𝕜`, then
`T.h2Opt N PhysIdx k A = 0` and hence `𝔼‖A - Ã‖_F = 0`. -/
theorem resketched_recovery_expected_frobenius_eq_zero_of_mem_h2Class
    (hRank : T.IsRankBounded N PhysIdx k) (hNest : N.IsNestedNear) {p : ℕ} {s : ℕ → ℕ}
    (hp : 2 ≤ p)
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    {A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜}
    (hA : A ∈ T.H2Class N PhysIdx k 𝕜) :
    ∫ sk : ResketchedSketches T N PhysIdx k s 𝕜,
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖
      ∂(resketchedSketchMeasure T N PhysIdx k s 𝕜) = 0 := by
  have hopt : T.h2Opt N PhysIdx k A = 0 :=
    le_antisymm (by simpa using T.h2Opt_le_of_mem N PhysIdx k A hA) (T.h2Opt_nonneg N PhysIdx k A)
  have hle := resketched_recovery_expected_frobenius_le hRank hNest hp hs A
  rw [hopt, mul_zero] at hle
  exact le_antisymm hle (integral_nonneg fun _ ↦ norm_nonneg _)

omit [∀ lf, DecidableEq (PhysIdx lf)] in
/-- Exact forward and adjoint operator-application query counts for Algorithm 3 (`A` applied to
`s ℓ` columns at each `ℓ ∈ [N.ℓ₀, T.L]` plus `d_{ℓ₀}` terminal columns; `Aᴴ` applied to `s ℓ`
columns at each `ℓ ∈ [N.ℓ₀, T.L]`). -/
theorem resketched_query_counts (s : ℕ → ℕ) :
    (∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ) + Fintype.card (LevelSurvIdx T PhysIdx k N.ℓ₀) =
        resketchedForwardQueries T N PhysIdx k s ∧
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ = resketchedAdjointQueries T N s :=
  ⟨by rw [resketchedForwardQueries_def, terminalSurvDim_def],
    (resketchedAdjointQueries_def T N s).symm⟩

end ResketchedQuasiOptimality

/-! ### 4. Corollary 4.4, Remark 4.5, and Section 5.1 Quadtree Query Counts -/

section Specializations

variable {Box : Type*} [Fintype Box] [DecidableEq Box] {T : AdaptiveTree Box} {N : LevelNear T}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]

private lemma levelBoxes_one_card_le {b : ℕ}
    (hRoot : (T.levelBoxes 0).card ≤ 1) (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ b) :
    (T.levelBoxes 1).card ≤ b := by
  have hsub : T.levelBoxes 1 ⊆ (T.levelBoxes 0).biUnion T.children := by
    intro τ hτ
    have hlevτ : T.lev τ = 1 := T.mem_levelBoxes_iff.mp hτ
    obtain ⟨ρ, _, hmem, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
    exact Finset.mem_biUnion.mpr ⟨ρ, T.mem_levelBoxes_iff.mpr (by omega), hmem⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ b fun ρ _ ↦ ?_).trans ?_
  · by_cases hL : T.IsLeaf ρ
    · rw [T.isLeaf_iff.mp hL, Finset.card_empty]; exact Nat.zero_le _
    · exact hBranch ρ hL
  · simpa [smul_eq_mul] using Nat.mul_le_mul_right b hRoot

omit [∀ lf, DecidableEq (PhysIdx lf)] in
private lemma partitionBoxes_one_dim_le {k : Box → ℕ} {k_max c_leaf b : ℕ}
    (hRoot : (T.levelBoxes 0).card ≤ 1)
    (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ c_leaf * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ b) (hℓ₀ : N.ℓ₀ = 1) :
    terminalSurvDim T N PhysIdx k ≤ max c_leaf b * k_max := by
  have hN : N.ℓ₀ ≤ T.L := N.ℓ₀_le
  rw [terminalSurvDim_eq_sum]
  by_cases hco : T.partitionBoxes 1 = T.levelBoxes 1
  · have heq : N.ℓ₀ = 1 := hℓ₀
    rw [heq, hco]
    refine (Finset.sum_le_card_nsmul _ _ k_max fun τ hτ ↦ ?_).trans ?_
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hτ).elim]
      exact hk_max 1 (by omega) (by omega) τ hτ
    · simpa [smul_eq_mul] using
        (Nat.mul_le_mul_right k_max (levelBoxes_one_card_le hRoot hBranch)).trans
          (Nat.mul_le_mul_right k_max (le_max_right c_leaf b))
  · have hex : ∃ r, r ∈ T.partitionBoxes 1 \ T.levelBoxes 1 :=
      Finset.nonempty_iff_ne_empty.mpr fun he ↦ hco (Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp he) (T.levelBoxes_subset_partitionBoxes 1))
    obtain ⟨r, hr⟩ := hex
    obtain ⟨hLr, hlt⟩ := T.mem_sdiff_levelBoxes_iff.mp hr
    have hr0 : r ∈ T.levelBoxes 0 := T.mem_levelBoxes_iff.mpr (by omega)
    have h0eq : T.levelBoxes 0 = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr0, fun x hx ↦
      by_contra fun hne ↦ by
        have := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hr0⟩)
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at this; omega⟩
    have h1empty : T.levelBoxes 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
      have hlevτ : T.lev τ = 1 := T.mem_levelBoxes_iff.mp hτ
      obtain ⟨ρ, _, hmem, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
      have hρ0 : ρ ∈ T.levelBoxes 0 := T.mem_levelBoxes_iff.mpr (by omega)
      rw [h0eq, Finset.mem_singleton] at hρ0; subst hρ0
      rw [T.isLeaf_iff.mp hLr] at hmem; simp at hmem
    have hPeq : T.partitionBoxes 1 = {r} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(Finset.mem_sdiff.mp hr).1, fun x hx ↦ by
        rcases T.mem_partitionBoxes_iff.mp hx with hx1 | ⟨_, hxlt⟩
        · have hx1' : x ∈ T.levelBoxes 1 := T.mem_levelBoxes_iff.mpr hx1
          rw [h1empty] at hx1'; simp at hx1'
        · have hx0 : x ∈ T.levelBoxes 0 := T.mem_levelBoxes_iff.mpr (by omega)
          rw [h0eq, Finset.mem_singleton] at hx0; exact hx0⟩
    rw [hℓ₀, hPeq, Finset.sum_singleton,
      ite_eq_right_iff.mpr fun h ↦ by simp [h1empty] at h,
      levelBoxInDim_of_isLeaf T PhysIdx k hLr]
    exact (hLeaf ⟨r, hLr⟩).trans (Nat.mul_le_mul_right k_max (le_max_left c_leaf b))

/-- **Corollary 4.4:** For a single-root binary tree
with `ℓ₀ = 1`, weak admissibility `near_ℓ τ = {τ}`, uniform rank `k`, and leaf dimension at most
`2 * k`, resketched recovery achieves expected Frobenius error
`≤ √(2L) · α_{k, p} √(1 + 2k/(k + p - 1)) · OPT` with at most `L(3k + p) + 2k` forward queries
and `L(3k + p)` adjoint queries. -/
theorem cor_weak_admissibility_recovery {k : ℕ}
    (hRoot : (T.levelBoxes 0).card ≤ 1) (hℓ₀ : N.ℓ₀ = 1)
    (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.partitionBoxes ℓ, N.near ℓ τ = {τ})
    (hRank : T.IsRankBounded N PhysIdx (fun _ ↦ k))
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ 2 * k)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ 2)
    {p : ℕ} (hp : 2 ≤ p) {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    let s := levelMinSampleWidth T N PhysIdx (fun _ ↦ k) p
    ∫ sk : ResketchedSketches T N PhysIdx (fun _ ↦ k) s 𝕜,
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖
      ∂(resketchedSketchMeasure T N PhysIdx (fun _ ↦ k) s 𝕜) ≤
      Real.sqrt (2 * (T.L : ℝ)) *
        (gaussianRangeAlpha k p * Real.sqrt (1 + (2 * (k : ℝ)) / ((k : ℝ) + p - 1))) *
        T.h2Opt N PhysIdx (fun _ ↦ k) A ∧
      resketchedForwardQueries T N PhysIdx (fun _ ↦ k) s ≤ T.L * (3 * k + p) + 2 * k ∧
      resketchedAdjointQueries T N s ≤ T.L * (3 * k + p) := by
  intro s
  have hNest : N.IsNestedNear := by
    intro ℓ τ σ hℓ₁ hℓ₂ hτ hσ
    have hnr := hNear ℓ (by omega) hℓ₂ τ hτ
    rw [hnr] at hσ
    rw [Finset.mem_singleton] at hσ
    rw [hσ]
    have hanc : T.ancestorAt (ℓ - 1) τ ∈ T.partitionBoxes (ℓ - 1) := by
      rcases T.mem_partitionBoxes_iff.mp hτ with hlev | ⟨hL, hlt⟩
      · obtain ⟨ρ, hp, _, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
        rw [T.ancestorAt_of_lt_lev (by omega) hp, T.ancestorAt_of_lev_le (by omega)]
        exact T.mem_partitionBoxes_iff.mpr (Or.inl (by omega))
      · rw [T.ancestorAt_of_lev_le (by omega)]
        rcases eq_or_lt_of_le (by omega : T.lev τ ≤ ℓ - 1) with heq | hlt'
        · exact T.mem_partitionBoxes_iff.mpr (Or.inl heq)
        · exact T.mem_partitionBoxes_iff.mpr (Or.inr ⟨hL, hlt'⟩)
    exact N.self_mem_near (by omega) (by omega) hanc
  have hNear1 : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 1 := by
    intro ℓ h1 h2 τ hτ
    rw [hNear ℓ h1 h2 τ (T.levelBoxes_subset_partitionBoxes ℓ hτ), Finset.card_singleton]
  have hs_le : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ ≤ 3 * k + p := fun ℓ hℓ ↦
    levelMinSampleWidth_le_weak_binary (fun _ _ _ _ _ ↦ le_rfl) hLeaf hBranch hNear1 p
      (Finset.mem_Ico.mp hℓ).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2)
  have hAdj : resketchedAdjointQueries T N s ≤ T.L * (3 * k + p) := by
    refine (resketchedAdjointQueries_le (b := 2) (c_leaf := 2) (ν := 1)
      (k_max := k) (p := p) fun ℓ h1 h2 ↦ ?_).trans_eq ?_
    · exact (hs_le ℓ (Finset.mem_Ico.mpr ⟨h1, Nat.lt_succ_of_le h2⟩)).trans_eq (by simp)
    · have := N.ℓ₀_le; rw [hℓ₀, show T.L - 1 + 1 = T.L by omega]; simp
  have hTerm : terminalSurvDim T N PhysIdx (fun _ ↦ k) ≤ 2 * k := by
    simpa using partitionBoxes_one_dim_le (c_leaf := 2) (b := 2) hRoot
      (fun _ _ _ _ _ ↦ le_rfl) hLeaf hBranch hℓ₀
  have hFwd : resketchedForwardQueries T N PhysIdx (fun _ ↦ k) s ≤ T.L * (3 * k + p) + 2 * k := by
    rw [resketchedForwardQueries_def, ← resketchedAdjointQueries_def]
    exact Nat.add_le_add hAdj hTerm
  have hβ_le : multilevelBeta T N PhysIdx (fun _ ↦ k) p ≤
      gaussianRangeAlpha k p * Real.sqrt (1 + (2 * (k : ℝ)) / ((k : ℝ) + p - 1)) := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hd : 0 < (k : ℝ) + p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hRHS : 0 ≤ gaussianRangeAlpha k p *
        Real.sqrt (1 + (2 * (k : ℝ)) / ((k : ℝ) + p - 1)) :=
      mul_nonneg (gaussianRangeAlpha_nonneg k p) (Real.sqrt_nonneg _)
    rw [multilevelBeta_def]
    refine (Finset.fold_max_le _).mpr ⟨hRHS, fun ℓ hℓ ↦ ?_⟩
    rw [levelBeta_def]
    refine (Finset.fold_max_le _).mpr ⟨hRHS, fun τ hτ ↦ ?_⟩
    have h1 := (Finset.mem_Ico.mp hℓ).1; have h2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2
    have hnd : levelNearDim T N PhysIdx (fun _ ↦ k) ℓ τ ≤ 2 * k := by
      have hn := levelNearDim_le (c_leaf := 2) (b := 2) (fun _ _ _ _ _ ↦ le_rfl) hLeaf hBranch
        hNear1 h1 h2 hτ
      simpa using hn
    rw [oneLevelBetaFactor_def]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl ?_))
      (gaussianRangeAlpha_nonneg k p)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnd) hd.le
  have hmain := resketched_recovery_expected_frobenius_le hRank hNest hp
    (fun _ _ ↦ le_rfl) A
  have hL_eq : (T.L - N.ℓ₀ + 1 : ℕ) = T.L := by have := N.ℓ₀_le; omega
  rw [hL_eq] at hmain
  refine ⟨hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le
    (Real.sqrt_nonneg _)) (T.h2Opt_nonneg N PhysIdx _ A)), hFwd, hAdj⟩

section RemarkAndQuadtree

variable {k : Box → ℕ}

/-- **Remark 4.5 (Uniform bound on `β`):** under `p - 1 = γ * k_max` (`γ > 0`, `p ≥ 2`, `k_max ≥ 1`)
and fixed geometric bounds `c_geom`, the expected Frobenius error factor in Theorem 4.3 depends
on `N` and `k` only through `√(2(L - ℓ₀ + 1))`. -/
theorem resketched_recovery_expected_frobenius_le_uniform
    (hRank : T.IsRankBounded N PhysIdx k) (hNest : N.IsNestedNear)
    {p k_max : ℕ} {c_geom γ : ℝ} (hp : 2 ≤ p) (hk_max1 : 1 ≤ k_max)
    (hk_max : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
    (hc_geom : 1 ≤ c_geom)
    (hn : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), ∀ τ ∈ T.levelBoxes ℓ,
      (levelNearDim T N PhysIdx k ℓ τ : ℝ) ≤ (c_geom - 1) * (k_max : ℝ))
    (hγ : 0 < γ) (hpγ : (p : ℝ) - 1 = γ * (k_max : ℝ))
    {s : ℕ → ℕ}
    (hs : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), levelMinSampleWidth T N PhysIdx k p ℓ ≤ s ℓ)
    {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ∫ sk : ResketchedSketches T N PhysIdx k s 𝕜,
        ‖A - (resketchedMultilevelRecovery hRank p A sk).approx‖
      ∂(resketchedSketchMeasure T N PhysIdx k s 𝕜) ≤
      Real.sqrt (2 * ((T.L - N.ℓ₀ + 1 : ℕ) : ℝ)) *
        (Real.sqrt (1 + (Real.exp 1 * Real.sqrt (1 / γ + 4 / 3) + Real.sqrt (1 / γ)) ^ 2) *
          Real.sqrt (1 + (c_geom - 1) / (1 + γ))) *
        T.h2Opt N PhysIdx k A := by
  refine (resketched_recovery_expected_frobenius_le hRank hNest hp hs A).trans ?_
  have hβ := multilevelBeta_le_uniform_of_sub_one_eq hRank hp hk_max1 hk_max hc_geom hn hγ hpγ
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (Real.sqrt_nonneg _))
    (T.h2Opt_nonneg N PhysIdx k A)

omit [∀ lf, DecidableEq (PhysIdx lf)] in
/-- Section 5.1 quadtree query bounds: weak admissibility gives `5 * k_max + p` and strong
admissibility gives `37 * k_max + p` for levelwise sample widths. -/
theorem quadtree_weak_and_strong_query_bounds {k_max p : ℕ}
    (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ 4 * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ 4) :
    (∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → (∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 1) →
      levelMinSampleWidth T N PhysIdx k p ℓ ≤ 5 * k_max + p) ∧
    (∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → (∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 9) →
      levelMinSampleWidth T N PhysIdx k p ℓ ≤ 37 * k_max + p) := by
  refine ⟨fun ℓ h1 h2 hn ↦ ?_, fun ℓ h1 h2 hn ↦ ?_⟩
  · rw [levelMinSampleWidth_def]
    refine (Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun τ hτ ↦ ?_⟩
    have hsub := N.near_subset_partition h1 h2 (T.levelBoxes_subset_partitionBoxes ℓ hτ)
    have hin : levelNearDim T N PhysIdx k ℓ τ ≤ 1 * 4 * k_max := by
      rw [levelNearDim_def]
      refine (Finset.sum_le_card_nsmul _ _ (4 * k_max) fun σ hσ ↦ ?_).trans ?_
      · simpa using levelBoxInDim_le (c_leaf := 4) (b := 4) hk_max hLeaf hBranch h1 h2 (hsub hσ)
      · simpa [smul_eq_mul] using Nat.mul_le_mul_right (4 * k_max) (hn τ hτ)
    have := hk_max ℓ h1 h2 τ hτ; omega
  · rw [levelMinSampleWidth_def]
    refine (Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun τ hτ ↦ ?_⟩
    have hsub := N.near_subset_partition h1 h2 (T.levelBoxes_subset_partitionBoxes ℓ hτ)
    have hin : levelNearDim T N PhysIdx k ℓ τ ≤ 9 * 4 * k_max := by
      rw [levelNearDim_def]
      refine (Finset.sum_le_card_nsmul _ _ (4 * k_max) fun σ hσ ↦ ?_).trans ?_
      · simpa using levelBoxInDim_le (c_leaf := 4) (b := 4) hk_max hLeaf hBranch h1 h2 (hsub hσ)
      · simpa only [smul_eq_mul] using (Nat.mul_le_mul_right (4 * k_max) (hn τ hτ)).trans_eq
          (by ring)
    have := hk_max ℓ h1 h2 τ hτ; omega

omit [∀ lf, DecidableEq (PhysIdx lf)] in
/-- Section 5.1 carried query count `≤ 5 * k_max + p` on a weak-admissible single-root quadtree
with `ℓ₀ = 1`. -/
theorem carriedQueryCount_le_quadtree_weak (hRoot : (T.levelBoxes 0).card ≤ 1) (hℓ₀ : N.ℓ₀ = 1)
    {k_max p : ℕ} (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ 4 * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ 4)
    (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 1) :
    carriedQueryCount T N PhysIdx k p (levelMinSampleWidth T N PhysIdx k p) ≤ 5 * k_max + p := by
  have hT := partitionBoxes_one_dim_le (c_leaf := 4) (b := 4) hRoot hk_max hLeaf hBranch hℓ₀
  have hW := (quadtree_weak_and_strong_query_bounds (T := T) (N := N) (PhysIdx := PhysIdx)
    (p := p) hk_max hLeaf hBranch).1
  rw [carriedQueryCount_def]
  refine max_le (Nat.add_le_add_right (hT.trans (by simp; omega)) p)
    ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun ℓ hℓ ↦
      hW ℓ (Finset.mem_Ico.mp hℓ).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2)
        (hNear ℓ (Finset.mem_Ico.mp hℓ).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2))⟩)

omit [∀ lf, DecidableEq (PhysIdx lf)] in
/-- Section 5.1 carried query count `≤ 37 * k_max + p` on a strong-admissible single-root quadtree
with `ℓ₀ = 2` and `ℬ₂ = 𝒯₂`. -/
theorem carriedQueryCount_le_quadtree_strong (hRoot : (T.levelBoxes 0).card ≤ 1) (hℓ₀ : N.ℓ₀ = 2)
    (hCoarse : T.partitionBoxes 2 = T.levelBoxes 2) {k_max p : ℕ}
    (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ 4 * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ 4)
    (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 9) :
    carriedQueryCount T N PhysIdx k p (levelMinSampleWidth T N PhysIdx k p) ≤ 37 * k_max + p := by
  have h2_card : (T.levelBoxes 2).card ≤ 16 := by
    have hsub : T.levelBoxes 2 ⊆ (T.levelBoxes 1).biUnion T.children := fun τ hτ ↦ by
      have hlevτ : T.lev τ = 2 := T.mem_levelBoxes_iff.mp hτ
      obtain ⟨ρ, _, hmem, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
      exact Finset.mem_biUnion.mpr ⟨ρ, T.mem_levelBoxes_iff.mpr (by omega), hmem⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 4 fun ρ _ ↦ ?_).trans ?_
    · by_cases hL : T.IsLeaf ρ
      · rw [T.isLeaf_iff.mp hL, Finset.card_empty]; exact Nat.zero_le _
      · exact hBranch ρ hL
    · simpa [smul_eq_mul] using Nat.mul_le_mul_right 4 (levelBoxes_one_card_le hRoot hBranch)
  have hTerm := terminalSurvDim_le_of_coarsest_eq (PhysIdx := PhysIdx) hk_max (hℓ₀ ▸ hCoarse)
  rw [hℓ₀, hCoarse] at hTerm
  have hT : terminalSurvDim T N PhysIdx k ≤ 37 * k_max :=
    hTerm.trans ((Nat.mul_le_mul_right k_max h2_card).trans (by omega))
  have hW := (quadtree_weak_and_strong_query_bounds (T := T) (N := N) (PhysIdx := PhysIdx)
    (p := p) hk_max hLeaf hBranch).2
  rw [carriedQueryCount_def]
  refine max_le (Nat.add_le_add_right hT p) ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun ℓ hℓ ↦
    hW ℓ (Finset.mem_Ico.mp hℓ).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2)
      (hNear ℓ (Finset.mem_Ico.mp hℓ).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hℓ).2))⟩)

end RemarkAndQuadtree
end Specializations

/-! ### 5. Joint Multilevel Non-Vacuity Witness on `adaptiveDemoTree` -/

section JointWitness

private lemma adaptiveDemo_boxInDim (τ : Fin 5) :
    levelBoxInDim adaptiveDemoTree (fun _ ↦ Fin 2) (fun _ ↦ 1) τ = 2 := by
  by_cases hL : adaptiveDemoTree.IsLeaf τ
  · rw [levelBoxInDim_of_isLeaf _ _ _ hL, Fintype.card_fin]
  · rw [levelBoxInDim_of_not_isLeaf _ _ _ hL]
    fin_cases τ
    · have hc : (adaptiveDemoTree.children 0).card = 2 := by decide
      simpa [Finset.sum_const, smul_eq_mul] using hc
    · have hc : (adaptiveDemoTree.children 1).card = 2 := by decide
      simpa [Finset.sum_const, smul_eq_mul] using hc
    · exact (hL (by decide)).elim
    · exact (hL (by decide)).elim
    · exact (hL (by decide)).elim

/-- Admissibility `1 ≤ k τ ≤ |InIdx τ|` for `adaptiveDemoTree` with `PhysIdx = Fin 2`
and `k = 1`. -/
theorem adaptiveDemo_isRankBounded :
    adaptiveDemoTree.IsRankBounded adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) := by
  rw [AdaptiveTree.isRankBounded_iff]
  intro ℓ _ _ τ _
  rw [← levelBoxInDim_def, adaptiveDemo_boxInDim τ]
  decide

/-- Joint non-vacuity check on `adaptiveDemoTree` over `ℂ` (`L = 2`, `ℓ₀ = 1`, `ℬ₂ \ 𝒯₂ = {2}`
nonempty, `p = 2`): verifies all query counts, unitary completeness, Theorem 4.3 expected Frobenius
quasi-optimality, and exact recovery when `A` belongs to the prescribed $\mathcal{H}^2$ class. -/
theorem adaptiveDemo_resketched_joint
    (A : Matrix (adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2))
      (adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2)) ℂ) :
    let s := levelMinSampleWidth adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) 2
    s 1 = 7 ∧ s 2 = 5 ∧ terminalSurvDim adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2)
      (fun _ ↦ 1) = 2 ∧
      resketchedForwardQueries adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) s =
        14 ∧
      resketchedAdjointQueries adaptiveDemoTree adaptiveDemoNear s = 12 ∧
      carriedQueryCount adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) 2 s = 7 ∧
      (∀ sk : ResketchedSketches adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1)
          s ℂ,
        (resketchedMultilevelRecovery adaptiveDemo_isRankBounded 2 A sk).bases.IsUnitaryComplete
          adaptiveDemoNear.ℓ₀) ∧
      ∫ sk : ResketchedSketches adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1)
          s ℂ,
          ‖A - (resketchedMultilevelRecovery adaptiveDemo_isRankBounded 2 A sk).approx‖
        ∂(resketchedSketchMeasure adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2)
          (fun _ ↦ 1) s ℂ) ≤
        Real.sqrt 4 *
          multilevelBeta adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) 2 *
          adaptiveDemoTree.h2Opt adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) A ∧
      (A ∈ adaptiveDemoTree.H2Class adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1) ℂ →
        ∫ sk : ResketchedSketches adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2) (fun _ ↦ 1)
            s ℂ,
            ‖A - (resketchedMultilevelRecovery adaptiveDemo_isRankBounded 2 A sk).approx‖
          ∂(resketchedSketchMeasure adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2)
            (fun _ ↦ 1) s ℂ) = 0) := by
  intro s
  have hs_val : ∀ ℓ, s ℓ =
      ((adaptiveDemoTree.levelBoxes ℓ).fold max 0 fun τ ↦
        (adaptiveDemoNear.near ℓ τ).card * 2 + 1 + 2) := fun ℓ ↦ by
    dsimp only [s]
    rw [levelMinSampleWidth_def]
    congr 1; funext τ; rw [levelNearDim_def]
    simp_rw [adaptiveDemo_boxInDim]
    rw [Finset.sum_const, smul_eq_mul]
  have hs1 : s 1 = 7 := by rw [hs_val 1]; decide
  have hs2 : s 2 = 5 := by rw [hs_val 2]; decide
  have hTerm : terminalSurvDim adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2)
      (fun _ ↦ 1) = 2 := by
    rw [terminalSurvDim_eq_sum]
    simp_rw [adaptiveDemo_boxInDim]
    decide
  have hAdj : resketchedAdjointQueries adaptiveDemoTree adaptiveDemoNear s = 12 := by
    rw [resketchedAdjointQueries_def]
    have hIco : Finset.Ico adaptiveDemoNear.ℓ₀ (adaptiveDemoTree.L + 1) = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by decide), hs1, hs2]
  have hFwd : resketchedForwardQueries adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2)
      (fun _ ↦ 1) s = 14 := by
    rw [resketchedForwardQueries_def, ← resketchedAdjointQueries_def, hAdj, hTerm]
  have hCar : carriedQueryCount adaptiveDemoTree adaptiveDemoNear (fun _ ↦ Fin 2)
      (fun _ ↦ 1) 2 s = 7 := by
    rw [carriedQueryCount_def, hTerm]
    have hIco : Finset.Ico adaptiveDemoNear.ℓ₀ (adaptiveDemoTree.L + 1) = {1, 2} := by decide
    rw [hIco, Finset.fold_insert (by decide), Finset.fold_singleton, hs1, hs2]
    decide
  have hL : (adaptiveDemoTree.L - adaptiveDemoNear.ℓ₀ + 1 : ℕ) = 2 := by decide
  have hmain := resketched_recovery_expected_frobenius_le adaptiveDemo_isRankBounded
    adaptiveDemoNear_isNestedNear (p := 2) (s := s) le_rfl (fun _ _ ↦ le_rfl) A
  rw [hL] at hmain
  refine ⟨hs1, hs2, hTerm, hFwd, hAdj, hCar,
    fun sk ↦ isUnitaryComplete_resketchedMultilevelRecovery adaptiveDemo_isRankBounded 2 A sk,
    hmain.trans_eq (by norm_num),
    fun hA ↦ resketched_recovery_expected_frobenius_eq_zero_of_mem_h2Class
      adaptiveDemo_isRankBounded adaptiveDemoNear_isNestedNear (p := 2) (s := s)
      le_rfl (fun _ _ ↦ le_rfl) hA⟩

end JointWitness

end Papers.arxiv_2610_04574
