module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Convex Safety Filtering via Spectral Selection for Nonconvex Safe
   Sets", arXiv:2610.12324 (v1), https://arxiv.org/abs/2610.12324. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12324.Obstacles
public import Papers.arxiv_2610_12324.SpectralSelection

/-!
# Numerical Simulation Setup, Buffered Obstacles, and Joint Non-Vacuity

Formalizes Section V of Paredes Salazar, Usevitch, and Goel (`arXiv:2610.12324v1`):

1. **Planar discretized double-integrator dynamics** (Section V.A, Eq. (28)): single-axis blocks
   `doubleIntegratorBlockA` and `doubleIntegratorBlockB`, four-state planar matrices
   `doubleIntegratorA` and `doubleIntegratorB`, planar position extraction
   `positionExtractMatrix`, and the simulation constants `simTs`, `simGamma`, `simInitState`,
   `simRefState`, `simPolytopeBuffer`, and `simSpectrahedronBuffer`.
2. **Buffered spectrahedron and pentagon obstacles** (Section V.A): the `3 × 3` symmetric pencil
   matrices `simSpecA0`, `simSpecA1`, `simSpecA2` (`simSpecVector`), the buffered position-lifted
   barrier mappings `simBufferedSpectrahedronBarrier` and `simBufferedPolytopeBarrier` (together
   with explicit regular-pentagon halfspace data `simPentagonCenter`, `simPentagonCircumradius`,
   `simPentagonNormal`, and `simPentagonOffset`), and their matrix concavity
   (`isMatrixConcave_simBufferedSpectrahedronBarrier`,
   `isMatrixConcave_simBufferedPolytopeBarrier`).
3. **Conjunction of disjunctive safe sets and modified full-matrix filter** (Section V.A–B,
   Eq. (30)): convexity of the joint spectral filter admissible set
   (`convex_inter_spectralFilterAdmissibleSet`), forward invariance of the intersection of two
   disjunctive safe sets (`conjunction_disjunctiveSafeSet_forward_invariant`), and inclusion and
   forward invariance of the tangential-motion full-matrix constraint
   `simModifiedFullMatrixAdmissibleSet` (Eq. (30)).
4. **Intended-domain non-vacuity and center-coordinate discrepancy**: initial-state safety and
   joint filter feasibility under the planar double integrator for both spectrahedron centers
   (`simInitState_mem_spectrahedronSafeSet_and_feasible`,
   `simInitState_joint_pentagon_spectrahedron_safe_and_invariant`) and non-equality of the two
   center coordinates appearing in the source text (`simSpecCenter_ne_shiftedCenter`).

## Main declarations

- `doubleIntegratorBlockA`, `doubleIntegratorBlockB`, `doubleIntegratorA`, `doubleIntegratorB`,
  `positionExtractMatrix`, `doubleIntegratorA_mulVec_zero`, `doubleIntegratorB_mulVec_zero`,
  `positionExtractMatrix_mulVec`.
- `simTs`, `simGamma`, `simInitState`, `simRefState`, `simPolytopeBuffer`,
  `simSpectrahedronBuffer`.
- `simSpecA0`, `simSpecA1`, `simSpecA2`, `isSymm_simSpecA0`, `isSymm_simSpecA1`,
  `isSymm_simSpecA2`, `simSpecVector`, `simBufferedSpectrahedronBarrier`,
  `isMatrixConcave_simBufferedSpectrahedronBarrier`.
- `simBufferedPolytopeBarrier`, `isMatrixConcave_simBufferedPolytopeBarrier`,
  `simPentagonCenter`, `simPentagonCircumradius`, `simPentagonNormal`, `simPentagonOffset`.
- `conjunction_disjunctiveSafeSet_forward_invariant`, `convex_inter_spectralFilterAdmissibleSet`,
  `simModifiedFullMatrixAdmissibleSet`,
  `simModifiedFullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`,
  `simModifiedFullMatrix_forward_invariant`.
- `simInitState_mem_spectrahedronSafeSet_and_feasible`,
  `simInitState_joint_pentagon_spectrahedron_safe_and_invariant`,
  `simSpecCenter_ne_shiftedCenter`.

## Source correspondence

- `main.tex`:
  - Section V.A, Eq. (28): `doubleIntegratorBlockA`, `doubleIntegratorBlockB`,
    `doubleIntegratorA`, `doubleIntegratorB`, `positionExtractMatrix`, `simTs`, `simGamma`,
    `simInitState`, `simRefState`, `simPolytopeBuffer`, `simSpectrahedronBuffer`,
    `simBufferedSpectrahedronBarrier`, `simBufferedPolytopeBarrier`,
    `conjunction_disjunctiveSafeSet_forward_invariant`,
    `simInitState_mem_spectrahedronSafeSet_and_feasible`
  - Section V.B, Eq. (30): `simModifiedFullMatrixAdmissibleSet`,
    `convex_simModifiedFullMatrixAdmissibleSet`,
    `simModifiedFullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet`,
    `simModifiedFullMatrix_forward_invariant`

## Formalization notes

In `arXiv:2610.12324v1` (`main.tex`, lines 703 and 710), the prose
specifies the spectrahedron center as `[4, 6]^\top` m (matching the trajectory plot), whereas the
displayed matrix pencil writes `A_0 + (p_1 - 3.5) A_1 + (p_2 - 3.5) A_2 \succeq 0` with coordinate
shift `[3.5, 3.5]^\top` (`simSpecCenter_ne_shiftedCenter`). We parameterize
`simBufferedSpectrahedronBarrier` by `center : Fin 2 → ℝ` and verify initial-state safety and joint
filter feasibility for both `![7 / 2, 7 / 2]` and `![4, 6]`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12324

open Matrix
open scoped MatrixOrder

/-! ### 1. Discretized Planar Double-Integrator Dynamics (Section V.A, Eq. (28)) -/

section DoubleIntegrator

/-- Single-axis discretized double-integrator state transition block
`A_\mathrm{d} = [[1, T_\mathrm{s}], [0, 1]]` (Section V.A, Eq. (28)). -/
def doubleIntegratorBlockA (Ts : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, Ts], ![0, 1]]

/-- Definitional characterization of `doubleIntegratorBlockA`. -/
theorem doubleIntegratorBlockA_def (Ts : ℝ) :
    doubleIntegratorBlockA Ts = Matrix.of ![![1, Ts], ![0, 1]] := rfl

/-- Single-axis discretized double-integrator input block
`B_\mathrm{d} = [[T_\mathrm{s}^2 / 2], [T_\mathrm{s}]]` (Section V.A, Eq. (28)). -/
noncomputable def doubleIntegratorBlockB (Ts : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![Ts ^ 2 / 2], ![Ts]]

/-- Definitional characterization of `doubleIntegratorBlockB`. -/
theorem doubleIntegratorBlockB_def (Ts : ℝ) :
    doubleIntegratorBlockB Ts = Matrix.of ![![Ts ^ 2 / 2], ![Ts]] := rfl

/-- Planar four-state discretized double-integrator state matrix
`A = \mathrm{diag}(A_\mathrm{d}, A_\mathrm{d})` (Section V.A, Eq. (28)). -/
def doubleIntegratorA (Ts : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, Ts, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, Ts], ![0, 0, 0, 1]]

/-- Definitional characterization of `doubleIntegratorA`. -/
theorem doubleIntegratorA_def (Ts : ℝ) :
    doubleIntegratorA Ts =
      Matrix.of ![![1, Ts, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, Ts], ![0, 0, 0, 1]] := rfl

/-- Planar four-state discretized double-integrator input matrix
`B = \mathrm{diag}(B_\mathrm{d}, B_\mathrm{d})` (Section V.A, Eq. (28)). -/
noncomputable def doubleIntegratorB (Ts : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![Ts ^ 2 / 2, 0], ![Ts, 0], ![0, Ts ^ 2 / 2], ![0, Ts]]

/-- Definitional characterization of `doubleIntegratorB`. -/
theorem doubleIntegratorB_def (Ts : ℝ) :
    doubleIntegratorB Ts =
      Matrix.of ![![Ts ^ 2 / 2, 0], ![Ts, 0], ![0, Ts ^ 2 / 2], ![0, Ts]] := rfl

/-- Planar position extraction matrix `C_\mathrm{pos} = [[1, 0, 0, 0], [0, 0, 1, 0]]` mapping
`[p_\mathrm{h}, v_\mathrm{h}, p_\mathrm{v}, v_\mathrm{v}]^\top` to
`[p_\mathrm{h}, p_\mathrm{v}]^\top` (Section V.A). -/
def positionExtractMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]

/-- Definitional characterization of `positionExtractMatrix`. -/
theorem positionExtractMatrix_def :
    positionExtractMatrix = Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]] := rfl

/-- Action of `doubleIntegratorA Ts` on `[p_\mathrm{h}, v_\mathrm{h}, p_\mathrm{v}, v_\mathrm{v}]`
(Eq. (28)). -/
theorem doubleIntegratorA_mulVec (Ts : ℝ) (x : Fin 4 → ℝ) :
    doubleIntegratorA Ts *ᵥ x = ![x 0 + Ts * x 1, x 1, x 2 + Ts * x 3, x 3] := by
  ext i
  fin_cases i <;> simp [doubleIntegratorA, mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `doubleIntegratorB Ts` on an acceleration command `u : Fin 2 → ℝ` (Eq. (28)). -/
theorem doubleIntegratorB_mulVec (Ts : ℝ) (u : Fin 2 → ℝ) :
    doubleIntegratorB Ts *ᵥ u = ![Ts ^ 2 / 2 * u 0, Ts * u 0, Ts ^ 2 / 2 * u 1, Ts * u 1] := by
  ext i
  fin_cases i <;> simp [doubleIntegratorB, mulVec, dotProduct, Fin.sum_univ_two]

/-- Zero-state fixed-point identity `doubleIntegratorA Ts *ᵥ 0 = 0` (Eq. (28)). -/
theorem doubleIntegratorA_mulVec_zero (Ts : ℝ) :
    doubleIntegratorA Ts *ᵥ 0 = 0 :=
  mulVec_zero (doubleIntegratorA Ts)

/-- Zero-input identity `doubleIntegratorB Ts *ᵥ 0 = 0` (Eq. (28)). -/
theorem doubleIntegratorB_mulVec_zero (Ts : ℝ) :
    doubleIntegratorB Ts *ᵥ 0 = 0 :=
  mulVec_zero (doubleIntegratorB Ts)

/-- `positionExtractMatrix` extracts the horizontal and vertical position coordinates `(x 0, x 2)`
(Section V.A). -/
@[simp, grind =]
theorem positionExtractMatrix_mulVec (x : Fin 4 → ℝ) :
    positionExtractMatrix *ᵥ x = ![x 0, x 2] := by
  ext i
  fin_cases i <;> simp [positionExtractMatrix, mulVec, dotProduct, Fin.sum_univ_four]

/-- Sampling period `T_\mathrm{s} = 0.01` s (Section V.A). -/
noncomputable def simTs : ℝ := 1 / 100

/-- Spectral decay rate parameter `\gamma = 0.2` (Section V.B). -/
noncomputable def simGamma : ℝ := 1 / 5

/-- Initial planar double-integrator state `x_0 = 0` (Section V.A). -/
def simInitState : Fin 4 → ℝ := 0

/-- Constant reference state `r_k \equiv [8, 0, 8, 0]^\top` (Section V.A). -/
def simRefState : Fin 4 → ℝ := ![8, 0, 8, 0]

/-- Pentagon obstacle buffer `\epsilon_\mathrm{P} = 0.2` (Section V.A). -/
noncomputable def simPolytopeBuffer : ℝ := 1 / 5

/-- Spectrahedron obstacle scaling buffer `\epsilon_\mathrm{Sp} = 0.2` (Section V.A). -/
noncomputable def simSpectrahedronBuffer : ℝ := 1 / 5

end DoubleIntegrator

/-! ### 2. Buffered Spectrahedron and Pentagon Obstacles (Section V.A) -/

section SimulationObstacles

/-- Constant matrix `A_0 = 2 I_3` of the simulation spectrahedron pencil (Section V.A). -/
def simSpecA0 : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • 1

/-- First directional matrix `A_1` of the simulation spectrahedron pencil with entries `4 / 5 = 0.8`
on the first super- and sub-diagonals (Section V.A). -/
noncomputable def simSpecA1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 4 / 5, 0], ![4 / 5, 0, 4 / 5], ![0, 4 / 5, 0]]

/-- Second directional matrix `A_2` of the simulation spectrahedron pencil with entries
`8 / 5 = 1.6` and `12 / 5 = 2.4` (Section V.A). -/
noncomputable def simSpecA2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 8 / 5], ![0, 0, 12 / 5], ![8 / 5, 12 / 5, 0]]

/-- Symmetry of `simSpecA0` (Section V.A). -/
theorem isSymm_simSpecA0 : simSpecA0.IsSymm :=
  isSymm_one.smul 2

/-- Symmetry of `simSpecA1` (Section V.A). -/
theorem isSymm_simSpecA1 : simSpecA1.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simSpecA1]

/-- Symmetry of `simSpecA2` (Section V.A). -/
theorem isSymm_simSpecA2 : simSpecA2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [simSpecA2]

/-- Two-component directional matrix family `(A_1, A_2)` of the simulation spectrahedron
(Section V.A). -/
noncomputable def simSpecVector (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![simSpecA1, simSpecA2] i

/-- Each matrix in `simSpecVector` is symmetric. -/
theorem isSymm_simSpecVector (i : Fin 2) : (simSpecVector i).IsSymm := by
  fin_cases i
  · exact isSymm_simSpecA1
  · exact isSymm_simSpecA2

/-- Buffered spectrahedron barrier matrix lifted to the four-dimensional double-integrator state
space via `x ↦ H_\mathrm{Sp}((1 - \epsilon_\mathrm{Sp})(C_\mathrm{pos} x - p_\mathrm{Sp}))`
(Section V.A). -/
noncomputable def simBufferedSpectrahedronBarrier (center : Fin 2 → ℝ) (epsSp : ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  spectrahedronBarrierMatrix simSpecA0 simSpecVector
    ((1 - epsSp) • (positionExtractMatrix *ᵥ x - center))

/-- Definitional characterization of `simBufferedSpectrahedronBarrier`. -/
theorem simBufferedSpectrahedronBarrier_def (center : Fin 2 → ℝ) (epsSp : ℝ) (x : Fin 4 → ℝ) :
    simBufferedSpectrahedronBarrier center epsSp x =
      spectrahedronBarrierMatrix simSpecA0 simSpecVector
        ((1 - epsSp) • (positionExtractMatrix *ᵥ x - center)) := rfl

/-- **Matrix concavity of `simBufferedSpectrahedronBarrier`** (Section V.A): since
`spectrahedronBarrierMatrix` is matrix concave and `x ↦ (1 - epsSp) • (C_\mathrm{pos} x - center)`
is affine, the lifted buffered spectrahedron barrier is matrix concave. -/
theorem isMatrixConcave_simBufferedSpectrahedronBarrier (center : Fin 2 → ℝ) (epsSp : ℝ) :
    IsMatrixConcave (simBufferedSpectrahedronBarrier center epsSp) := by
  have hfn : simBufferedSpectrahedronBarrier center epsSp =
      fun u ↦ spectrahedronBarrierMatrix simSpecA0 simSpecVector
        (((1 - epsSp) • positionExtractMatrix.mulVecLin) u + -((1 - epsSp) • center)) := by
    ext u i j
    have harg :
        (1 - epsSp) • (positionExtractMatrix *ᵥ u - center) =
          ((1 - epsSp) • positionExtractMatrix.mulVecLin) u + -((1 - epsSp) • center) := by
      rw [LinearMap.smul_apply, mulVecLin_apply, smul_sub, sub_eq_add_neg]
    rw [simBufferedSpectrahedronBarrier_def, harg]
  rw [hfn]
  exact (isMatrixConcave_spectrahedronBarrierMatrix isSymm_simSpecA0
    isSymm_simSpecVector).comp_affine
      ((1 - epsSp) • positionExtractMatrix.mulVecLin) (-((1 - epsSp) • center))

/-- Buffered five-facet polytope (pentagon) barrier matrix lifted to `Fin 4 → ℝ` via
`x ↦ H_\mathrm{P}(C_\mathrm{pos} x)` with buffered offsets `b_i + \epsilon_\mathrm{P}`
(Section V.A). -/
def simBufferedPolytopeBarrier (a : Fin 5 → (Fin 2 → ℝ)) (b : Fin 5 → ℝ) (epsP : ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  polytopeBarrierMatrix a (fun i ↦ b i + epsP) (positionExtractMatrix *ᵥ x)

/-- Definitional characterization of `simBufferedPolytopeBarrier`. -/
theorem simBufferedPolytopeBarrier_def (a : Fin 5 → (Fin 2 → ℝ)) (b : Fin 5 → ℝ) (epsP : ℝ)
    (x : Fin 4 → ℝ) :
    simBufferedPolytopeBarrier a b epsP x =
      polytopeBarrierMatrix a (fun i ↦ b i + epsP) (positionExtractMatrix *ᵥ x) := rfl

/-- **Matrix concavity of `simBufferedPolytopeBarrier`** (Section V.A): precomposing
`polytopeBarrierMatrix` with the linear position map `positionExtractMatrix` preserves matrix
concavity. -/
theorem isMatrixConcave_simBufferedPolytopeBarrier (a : Fin 5 → (Fin 2 → ℝ)) (b : Fin 5 → ℝ)
    (epsP : ℝ) :
    IsMatrixConcave (simBufferedPolytopeBarrier a b epsP) := by
  have hfn : simBufferedPolytopeBarrier a b epsP =
      fun u ↦ polytopeBarrierMatrix a (fun i ↦ b i + epsP)
        (positionExtractMatrix.mulVecLin u + 0) := by
    ext u i j
    simp [simBufferedPolytopeBarrier]
  rw [hfn]
  exact (isMatrixConcave_polytopeBarrierMatrix a (fun i ↦ b i + epsP)).comp_affine
    positionExtractMatrix.mulVecLin 0

/-- Center `[3.5, 2.5]^\top` m of the regular pentagon obstacle (Section V.A). -/
noncomputable def simPentagonCenter : Fin 2 → ℝ := ![7 / 2, 5 / 2]

/-- Circumradius `2` m of the regular pentagon obstacle (Section V.A). -/
def simPentagonCircumradius : ℝ := 2

/-- Outward unit normal `a_i` of the `i`-th facet of a regular pentagon with orientation angle
`θ₀ : ℝ` (Section V.A). -/
noncomputable def simPentagonNormal (θ₀ : ℝ) (i : Fin 5) : Fin 2 → ℝ :=
  ![Real.cos (θ₀ + 2 * Real.pi * (i.1 : ℝ) / 5), Real.sin (θ₀ + 2 * Real.pi * (i.1 : ℝ) / 5)]

/-- Halfspace offset `b_i = a_i^\top c_\mathrm{P} + R \cos(\pi / 5)` of a regular pentagon with
center `simPentagonCenter` and circumradius `simPentagonCircumradius` (apothem `R \cos(\pi / 5)`)
(Section V.A). -/
noncomputable def simPentagonOffset (θ₀ : ℝ) (i : Fin 5) : ℝ :=
  simPentagonNormal θ₀ i ⬝ᵥ simPentagonCenter +
    simPentagonCircumradius * Real.cos (Real.pi / 5)

/-- Each regular-pentagon facet normal `simPentagonNormal θ₀ i` has unit Euclidean norm. -/
theorem simPentagonNormal_dotProduct_self (θ₀ : ℝ) (i : Fin 5) :
    simPentagonNormal θ₀ i ⬝ᵥ simPentagonNormal θ₀ i = 1 := by
  simp only [simPentagonNormal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linarith [Real.cos_sq_add_sin_sq (θ₀ + 2 * Real.pi * (i.1 : ℝ) / 5)]

end SimulationObstacles

/-! ### 3. Conjunction of Disjunctive Safe Sets and Modified Full-Matrix Filter -/

section ConjunctionAndModifiedFilter

/-- **Convexity of the joint spectral safety filter admissible set** (Section V.A):
when `H₁` and `H₂` are matrix concave, imposing one spectral filter constraint per obstacle yields
a convex admissible control set at every state `x`. -/
theorem convex_inter_spectralFilterAdmissibleSet {n m p₁ p₂ : Type*}
    [Fintype m] [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {H₁ : (n → ℝ) → Matrix p₁ p₁ ℝ} (hH₁ : IsMatrixConcave H₁) (j₁ : Fin (Fintype.card p₁))
    {H₂ : (n → ℝ) → Matrix p₂ p₂ ℝ} (hH₂ : IsMatrixConcave H₂) (j₂ : Fin (Fintype.card p₂))
    (γ₁ γ₂ : ℝ) (x : n → ℝ) :
    Convex ℝ (spectralFilterAdmissibleSet f g H₁ hH₁.isSymm j₁ γ₁ x ∩
      spectralFilterAdmissibleSet f g H₂ hH₂.isSymm j₂ γ₂ x) :=
  (convex_spectralFilterAdmissibleSet f g hH₁ j₁ γ₁ x).inter
    (convex_spectralFilterAdmissibleSet f g hH₂ j₂ γ₂ x)

/-- **Forward invariance of a conjunction of two disjunctive safe sets** (Section V.A): if `u_k`
satisfies the spectral safety filter constraint for both `H₁` (with `γ₁ ≤ 1`) and `H₂` (with
`γ₂ ≤ 1`) at every step `k ≥ 0`, then any trajectory starting in
`\mathcal{S}_1^{(j_1)} ∩ \mathcal{S}_2^{(j_2)}` stays in the intersection for all `k : ℕ`. -/
theorem conjunction_disjunctiveSafeSet_forward_invariant {n m p₁ p₂ : Type*}
    [Fintype m] [Fintype p₁] [DecidableEq p₁] [Fintype p₂] [DecidableEq p₂]
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H₁ : (n → ℝ) → Matrix p₁ p₁ ℝ} {hH₁ : ∀ x, (H₁ x).IsSymm} {j₁ : Fin (Fintype.card p₁)}
    {H₂ : (n → ℝ) → Matrix p₂ p₂ ℝ} {hH₂ : ∀ x, (H₂ x).IsSymm} {j₂ : Fin (Fintype.card p₂)}
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≤ 1) (hγ₂ : γ₂ ≤ 1)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu₁ : ∀ k, u k ∈ spectralFilterAdmissibleSet f g H₁ hH₁ j₁ γ₁ (x k))
    (hu₂ : ∀ k, u k ∈ spectralFilterAdmissibleSet f g H₂ hH₂ j₂ γ₂ (x k))
    (hx0 : x 0 ∈ disjunctiveSafeSet H₁ hH₁ j₁ ∩ disjunctiveSafeSet H₂ hH₂ j₂) :
    ∀ k, x k ∈ disjunctiveSafeSet H₁ hH₁ j₁ ∩ disjunctiveSafeSet H₂ hH₂ j₂ :=
  fun k ↦ ⟨spectralFilter_forward_invariant hγ₁ hstep hu₁ hx0.1 k,
    spectralFilter_forward_invariant hγ₂ hstep hu₂ hx0.2 k⟩

/-- Modified full-matrix admissible control set with tangential boundary relaxation parameter
`c_\mathrm{perp}` (Section V.B, Eq. (30)):
`(1 + c_\mathrm{perp}) H(x) - (\gamma + c_\mathrm{perp}) \lambda_j(H(x)) I_p ≤ H(f(x) + g(x) u)`. -/
noncomputable def simModifiedFullMatrixAdmissibleSet {n m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    (γ cPerp : ℝ) (x : n → ℝ) : Set (m → ℝ) :=
  {u : m → ℝ |
    (1 + cPerp) • H x -
        ((γ + cPerp) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j) • (1 : Matrix p p ℝ) ≤
      H (f x + g x *ᵥ u)}

/-- Definitional characterization of `simModifiedFullMatrixAdmissibleSet`. -/
theorem simModifiedFullMatrixAdmissibleSet_def {n m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    (γ cPerp : ℝ) (x : n → ℝ) :
    simModifiedFullMatrixAdmissibleSet f g H hH j γ cPerp x =
      {u : m → ℝ |
        (1 + cPerp) • H x -
            ((γ + cPerp) * (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j) •
              (1 : Matrix p p ℝ) ≤
          H (f x + g x *ᵥ u)} := rfl

/-- **Convexity of `simModifiedFullMatrixAdmissibleSet`** (Section V.B, Eq. (30)): when `H` is
matrix concave, the modified full-matrix LMI constraint is convex in `u`. -/
theorem convex_simModifiedFullMatrixAdmissibleSet {n m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    {H : (n → ℝ) → Matrix p p ℝ} (hH : IsMatrixConcave H) (j : Fin (Fintype.card p))
    (γ cPerp : ℝ) (x : n → ℝ) :
    Convex ℝ (simModifiedFullMatrixAdmissibleSet f g H hH.isSymm j γ cPerp x) := by
  have hstep : IsMatrixConcave (fun u : m → ℝ ↦ H (f x + g x *ᵥ u)) := by
    simpa only [mulVecLin_apply, add_comm (f x)] using hH.comp_affine (g x).mulVecLin (f x)
  exact hstep.convex_superlevel
    ((1 + cPerp) • H x -
      ((γ + cPerp) * (isHermitian_iff_isSymm.mpr (hH.isSymm x)).eigenvaluesInc j) •
        (1 : Matrix p p ℝ))

/-- **Inclusion of the modified full-matrix filter in the spectral filter** (Section V.B,
Eq. (30)): whenever `0 ≤ γ + cPerp` (in particular for `0 < γ` and `0 < cPerp`), compressing the
modified full-matrix inequality by `Y(x)` yields the spectral safety filter constraint (Eq. (21)).
-/
theorem simModifiedFullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet {n m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    (f : (n → ℝ) → (n → ℝ)) (g : (n → ℝ) → Matrix n m ℝ)
    (H : (n → ℝ) → Matrix p p ℝ) (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    {γ cPerp : ℝ} (hγc : 0 ≤ γ + cPerp) (x : n → ℝ) :
    simModifiedFullMatrixAdmissibleSet f g H hH j γ cPerp x ⊆
      spectralFilterAdmissibleSet f g H hH j γ x := by
  intro u hu
  rw [mem_spectralFilterAdmissibleSet_iff]
  let Y := selectedEigenvectors H hH j x
  let eigJ := (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc j
  have hY : Yᵀ * Y = 1 := isOrthonormalCols_iff.mp
    (isOrthonormalCols_selectedEigenvectors H hH j x)
  have hcomp :
      Yᵀ * ((1 + cPerp) • H x - ((γ + cPerp) * eigJ) • (1 : Matrix p p ℝ)) * Y ≤
        Yᵀ * H (f x + g x *ᵥ u) * Y := by
    rw [Matrix.le_iff]
    have hpsd := Matrix.le_iff.mp hu
    have hdiff :
        Yᵀ * H (f x + g x *ᵥ u) * Y -
            Yᵀ * ((1 + cPerp) • H x - ((γ + cPerp) * eigJ) • (1 : Matrix p p ℝ)) * Y =
          Yᴴ * (H (f x + g x *ᵥ u) -
            ((1 + cPerp) • H x - ((γ + cPerp) * eigJ) • (1 : Matrix p p ℝ))) * Y := by
      rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hdiff]
    exact hpsd.conjTranspose_mul_mul_same Y
  have hlhs :
      (1 - γ) • selectedEigenvalueDiag H hH j x ≤
        Yᵀ * ((1 + cPerp) • H x - ((γ + cPerp) * eigJ) • (1 : Matrix p p ℝ)) * Y := by
    have hexpand :
        Yᵀ * ((1 + cPerp) • H x - ((γ + cPerp) * eigJ) • (1 : Matrix p p ℝ)) * Y =
          (1 + cPerp) • selectedEigenvalueDiag H hH j x -
            ((γ + cPerp) * eigJ) • (1 : Matrix (Fin (Fintype.card p - j.1))
              (Fin (Fintype.card p - j.1)) ℝ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hY]
      rfl
    rw [hexpand, selectedEigenvalueDiag_eq_diagonal, Matrix.le_iff]
    have hdiag :
        (1 + cPerp) • Matrix.diagonal (fun k : Fin (Fintype.card p - j.1) ↦
            (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + k.1, by omega⟩) -
          ((γ + cPerp) * eigJ) • (1 : Matrix (Fin (Fintype.card p - j.1))
            (Fin (Fintype.card p - j.1)) ℝ) -
          (1 - γ) • Matrix.diagonal (fun k : Fin (Fintype.card p - j.1) ↦
            (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + k.1, by omega⟩) =
        Matrix.diagonal (fun k : Fin (Fintype.card p - j.1) ↦
          (γ + cPerp) *
            ((isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + k.1, by omega⟩ - eigJ)) := by
      ext k₁ k₂
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul]
        ring
      · simp [Matrix.diagonal_apply_ne _ hk, Matrix.one_apply_ne hk]
    rw [hdiag, posSemidef_diagonal_iff]
    intro k
    have hmono : eigJ ≤
        (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc ⟨j.1 + k.1, by omega⟩ :=
      (isHermitian_iff_isSymm.mpr (hH x)).eigenvaluesInc_mono (Nat.le_add_right j.1 k.1)
    exact mul_nonneg hγc (sub_nonneg.mpr hmono)
  exact hlhs.trans hcomp

/-- **Forward invariance under the modified full-matrix safety filter** (Section V.B, Eq. (30)):
if `γ ≤ 1` and `0 ≤ γ + cPerp`, every trajectory choosing inputs in
`simModifiedFullMatrixAdmissibleSet` preserves `disjunctiveSafeSet H hH j`. -/
theorem simModifiedFullMatrix_forward_invariant {n m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    {f : (n → ℝ) → (n → ℝ)} {g : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → Matrix p p ℝ} {hH : ∀ x, (H x).IsSymm}
    {j : Fin (Fintype.card p)} {γ cPerp : ℝ} (hγ1 : γ ≤ 1) (hγc : 0 ≤ γ + cPerp)
    {x : ℕ → (n → ℝ)} {u : ℕ → (m → ℝ)}
    (hstep : ∀ k, x (k + 1) = controlAffineStep f g (x k) (u k))
    (hu : ∀ k, u k ∈ simModifiedFullMatrixAdmissibleSet f g H hH j γ cPerp (x k))
    (hx0 : x 0 ∈ disjunctiveSafeSet H hH j) :
    ∀ k, x k ∈ disjunctiveSafeSet H hH j :=
  spectralFilter_forward_invariant hγ1 hstep
    (fun k ↦ simModifiedFullMatrixAdmissibleSet_subset_spectralFilterAdmissibleSet
      f g H hH j hγc (x k) (hu k))
    hx0

end ConjunctionAndModifiedFilter

/-! ### 4. Intended-Domain Non-Vacuity Witnesses and Center Discrepancy -/

section NonVacuityWitnesses

/-- The spectrahedron center `[4, 6]^\top` stated in Section V.A prose differs from the coordinate
shift `[3.5, 3.5]^\top` in the displayed spectrahedron pencil (Section V.A). -/
theorem simSpecCenter_ne_shiftedCenter :
    (![(4 : ℝ), 6] : Fin 2 → ℝ) ≠ ![7 / 2, 7 / 2] := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

private lemma zero_mem_spectralFilterAdmissibleSet_of_equilibrium {n m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq p]
    {f : (n → ℝ) → (n → ℝ)} (hf0 : f 0 = 0) (g : (n → ℝ) → Matrix n m ℝ)
    {H : (n → ℝ) → Matrix p p ℝ} (hH : ∀ x, (H x).IsSymm) (j : Fin (Fintype.card p))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hx0 : (0 : n → ℝ) ∈ disjunctiveSafeSet H hH j) :
    (0 : m → ℝ) ∈ spectralFilterAdmissibleSet f g H hH j γ 0 := by
  rw [mem_spectralFilterAdmissibleSet_iff, hf0, mulVec_zero, add_zero]
  change (1 - γ) • selectedEigenvalueDiag H hH j 0 ≤ selectedEigenvalueDiag H hH j 0
  have hΛ : (selectedEigenvalueDiag H hH j 0).PosSemidef := by
    simpa only [Matrix.le_iff, sub_zero] using (nonneg_selectedEigenvalueDiag_iff hH j 0).mpr hx0
  rw [Matrix.le_iff]
  have hsub :
      selectedEigenvalueDiag H hH j 0 - (1 - γ) • selectedEigenvalueDiag H hH j 0 =
        γ • selectedEigenvalueDiag H hH j 0 := by
    calc selectedEigenvalueDiag H hH j 0 - (1 - γ) • selectedEigenvalueDiag H hH j 0
        = (1 : ℝ) • selectedEigenvalueDiag H hH j 0 -
            (1 - γ) • selectedEigenvalueDiag H hH j 0 := by rw [one_smul]
      _ = (1 - (1 - γ)) • selectedEigenvalueDiag H hH j 0 := (sub_smul 1 (1 - γ) _).symm
      _ = γ • selectedEigenvalueDiag H hH j 0 := by ring_nf
  rw [hsub]
  exact hΛ.smul hγ0

private lemma mem_simSpectrahedronSafeSet_of_unit_witness {center : Fin 2 → ℝ} {epsSp : ℝ}
    {x : Fin 4 → ℝ} {v : Fin 3 → ℝ} (hv_unit : v ⬝ᵥ v = 1)
    (hv_quad : 0 ≤ v ⬝ᵥ simBufferedSpectrahedronBarrier center epsSp x *ᵥ v) :
    x ∈ disjunctiveSafeSet (simBufferedSpectrahedronBarrier center epsSp)
      (isMatrixConcave_simBufferedSpectrahedronBarrier center epsSp).isSymm ⟨2, by decide⟩ := by
  let y : Fin 2 → ℝ := (1 - epsSp) • (positionExtractMatrix *ᵥ x - center)
  have hunion := spectrahedronSafeSet_eq_iUnion isSymm_simSpecA0 isSymm_simSpecVector
    (show 0 < Fintype.card (Fin 3) by decide)
  have hy : y ∈ ⋃ w ∈ {w : Fin 3 → ℝ | w ⬝ᵥ w = 1},
      {z | 0 ≤ w ⬝ᵥ spectrahedronBarrierMatrix simSpecA0 simSpecVector z *ᵥ w} :=
    Set.mem_iUnion₂.mpr ⟨v, hv_unit, hv_quad⟩
  rw [← hunion] at hy
  exact hy

/-- Initial-state safety for the buffered spectrahedron centered at `![7 / 2, 7 / 2]` with buffer
`simSpectrahedronBuffer = 1 / 5` (Section V.A). -/
theorem simInitState_mem_spectrahedronSafeSet_shiftedCenter :
    simInitState ∈ disjunctiveSafeSet
      (simBufferedSpectrahedronBarrier ![7 / 2, 7 / 2] simSpectrahedronBuffer)
      (isMatrixConcave_simBufferedSpectrahedronBarrier
        ![7 / 2, 7 / 2] simSpectrahedronBuffer).isSymm
      ⟨2, by decide⟩ := by
  refine mem_simSpectrahedronSafeSet_of_unit_witness (v := ![0, 3 / 5, 4 / 5]) ?_ ?_
  · norm_num [dotProduct, Fin.sum_univ_three]
  · rw [simBufferedSpectrahedronBarrier_def, spectrahedronBarrierMatrix_def,
      spectrahedronMatrix_def]
    norm_num [simInitState, simSpectrahedronBuffer, simSpecA0, simSpecA1, simSpecA2,
      simSpecVector, positionExtractMatrix_mulVec, mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two]

/-- Initial-state safety for the buffered spectrahedron centered at `![4, 6]` with buffer
`simSpectrahedronBuffer = 1 / 5` (Section V.A). -/
theorem simInitState_mem_spectrahedronSafeSet_center :
    simInitState ∈ disjunctiveSafeSet
      (simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer)
      (isMatrixConcave_simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer).isSymm
      ⟨2, by decide⟩ := by
  refine mem_simSpectrahedronSafeSet_of_unit_witness (v := ![0, 3 / 5, 4 / 5]) ?_ ?_
  · norm_num [dotProduct, Fin.sum_univ_three]
  · rw [simBufferedSpectrahedronBarrier_def, spectrahedronBarrierMatrix_def,
      spectrahedronMatrix_def]
    norm_num [simInitState, simSpectrahedronBuffer, simSpecA0, simSpecA1, simSpecA2,
      simSpecVector, positionExtractMatrix_mulVec, mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two]

/-- Exact characterization of initial-state safety `simInitState = 0` for any buffered five-facet
polytope obstacle (Section V.A): `0` lies in the buffered polytope safe set if and only if at least
one buffered offset satisfies `b i + epsP ≤ 0`. -/
theorem simInitState_mem_polytopeSafeSet_iff (a : Fin 5 → (Fin 2 → ℝ)) (b : Fin 5 → ℝ)
    (epsP : ℝ) :
    simInitState ∈ disjunctiveSafeSet (simBufferedPolytopeBarrier a b epsP)
      (isMatrixConcave_simBufferedPolytopeBarrier a b epsP).isSymm ⟨4, by decide⟩ ↔
      ∃ i : Fin 5, b i + epsP ≤ 0 := by
  have hunion := polytopeSafeSet_eq_iUnion a (fun i ↦ b i + epsP)
    (show 0 < Fintype.card (Fin 5) by decide)
  have hmem := Set.ext_iff.mp hunion (positionExtractMatrix *ᵥ simInitState)
  have hp0 : positionExtractMatrix *ᵥ simInitState = 0 := by
    simp [simInitState]
  change (positionExtractMatrix *ᵥ simInitState) ∈
    {z | 0 ≤ (isHermitian_iff_isSymm.mpr
        ((isMatrixConcave_polytopeBarrierMatrix a (fun i ↦ b i + epsP)).isSymm z)).eigenvaluesInc
        ⟨Fintype.card (Fin 5) - 1, _⟩} ↔ _
  rw [hmem, hp0]
  simp [Set.mem_iUnion]

/-- **Initial-state safety and joint spectral filter feasibility** (Section V.A):
at `simInitState = 0` under `(doubleIntegratorA simTs, doubleIntegratorB simTs)` with
`simGamma = 1 / 5` and `simSpectrahedronBuffer = 1 / 5`, `simInitState` belongs to the buffered
spectrahedron safe set for both `center = ![7 / 2, 7 / 2]` and `center = ![4, 6]`, belongs to the
buffered polytope safe set whenever `∃ i, b i + epsP ≤ 0` (e.g. `b i = -1`, `epsP = 1 / 5`), and
admits `u = 0` as a jointly feasible control input satisfying both spectral filter constraints
simultaneously. -/
theorem simInitState_mem_spectrahedronSafeSet_and_feasible
    (a : Fin 5 → (Fin 2 → ℝ)) (b : Fin 5 → ℝ) (epsP : ℝ)
    (hb : ∃ i : Fin 5, b i + epsP ≤ 0) :
    simInitState ∈ disjunctiveSafeSet
        (simBufferedSpectrahedronBarrier ![7 / 2, 7 / 2] simSpectrahedronBuffer)
        (isMatrixConcave_simBufferedSpectrahedronBarrier
          ![7 / 2, 7 / 2] simSpectrahedronBuffer).isSymm ⟨2, by decide⟩ ∧
      simInitState ∈ disjunctiveSafeSet
        (simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer)
        (isMatrixConcave_simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer).isSymm
        ⟨2, by decide⟩ ∧
      simInitState ∈ disjunctiveSafeSet (simBufferedPolytopeBarrier a b epsP)
        (isMatrixConcave_simBufferedPolytopeBarrier a b epsP).isSymm ⟨4, by decide⟩ ∧
      (0 : Fin 2 → ℝ) ∈
        spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs)
          (simBufferedSpectrahedronBarrier ![7 / 2, 7 / 2] simSpectrahedronBuffer)
          (isMatrixConcave_simBufferedSpectrahedronBarrier
            ![7 / 2, 7 / 2] simSpectrahedronBuffer).isSymm ⟨2, by decide⟩ simGamma simInitState ∩
        spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs)
          (simBufferedPolytopeBarrier a b epsP)
          (isMatrixConcave_simBufferedPolytopeBarrier a b epsP).isSymm
          ⟨4, by decide⟩ simGamma simInitState ∧
      (0 : Fin 2 → ℝ) ∈
        spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs)
          (simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer)
          (isMatrixConcave_simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer).isSymm
          ⟨2, by decide⟩ simGamma simInitState ∩
        spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs)
          (simBufferedPolytopeBarrier a b epsP)
          (isMatrixConcave_simBufferedPolytopeBarrier a b epsP).isSymm
          ⟨4, by decide⟩ simGamma simInitState := by
  have hxSp1 := simInitState_mem_spectrahedronSafeSet_shiftedCenter
  have hxSp2 := simInitState_mem_spectrahedronSafeSet_center
  have hxP := (simInitState_mem_polytopeSafeSet_iff a b epsP).mpr hb
  have hf0 : (doubleIntegratorA simTs).mulVec 0 = 0 := doubleIntegratorA_mulVec_zero simTs
  have hγ0 : 0 ≤ simGamma := by norm_num [simGamma]
  have huSp1 : (0 : Fin 2 → ℝ) ∈
      spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
        (fun _ ↦ doubleIntegratorB simTs)
        (simBufferedSpectrahedronBarrier ![7 / 2, 7 / 2] simSpectrahedronBuffer)
        (isMatrixConcave_simBufferedSpectrahedronBarrier
          ![7 / 2, 7 / 2] simSpectrahedronBuffer).isSymm ⟨2, by decide⟩ simGamma simInitState :=
    zero_mem_spectralFilterAdmissibleSet_of_equilibrium hf0 _ _ _ hγ0 hxSp1
  have huSp2 : (0 : Fin 2 → ℝ) ∈
      spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
        (fun _ ↦ doubleIntegratorB simTs)
        (simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer)
        (isMatrixConcave_simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer).isSymm
        ⟨2, by decide⟩ simGamma simInitState :=
    zero_mem_spectralFilterAdmissibleSet_of_equilibrium hf0 _ _ _ hγ0 hxSp2
  have huP : (0 : Fin 2 → ℝ) ∈
      spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
        (fun _ ↦ doubleIntegratorB simTs)
        (simBufferedPolytopeBarrier a b epsP)
        (isMatrixConcave_simBufferedPolytopeBarrier a b epsP).isSymm
        ⟨4, by decide⟩ simGamma simInitState :=
    zero_mem_spectralFilterAdmissibleSet_of_equilibrium hf0 _ _ _ hγ0 hxP
  exact ⟨hxSp1, hxSp2, hxP, ⟨huSp1, huP⟩, ⟨huSp2, huP⟩⟩

/-- Concrete verification that the regular pentagon of center `[3.5, 2.5]^\top` m and circumradius
`2` m (`θ₀ = 0`) satisfies `∃ i : Fin 5, simPentagonOffset 0 i + simPolytopeBuffer ≤ 0`
(Section V.A). -/
theorem exists_simPentagonOffset_add_buffer_nonpos :
    ∃ i : Fin 5, simPentagonOffset 0 i + simPolytopeBuffer ≤ 0 := by
  refine ⟨⟨3, by decide⟩, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_anti : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / 5) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hcos_lb : (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 5) := by
    rwa [Real.cos_pi_div_three] at hcos_anti
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hang : (0 : ℝ) + 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = Real.pi / 5 + Real.pi := by
    push_cast
    ring
  simp only [simPentagonOffset, simPentagonNormal, simPentagonCenter, simPentagonCircumradius,
    simPolytopeBuffer, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hang, Real.cos_add_pi, Real.sin_add_pi]
  linarith

/-- **Unconditional joint closed-loop non-vacuity witness** (Section V.A): for the
concrete regular pentagon centered at `[3.5, 2.5]^\top` with circumradius `2` and buffer `0.2` and
the concrete `3 × 3` spectrahedron with buffer `0.2` (for both `[3.5, 3.5]^\top` and `[4, 6]^\top`),
there exist trajectories of the planar discretized double integrator (`T_\mathrm{s} = 0.01`,
`\gamma = 0.2`) starting at `simInitState = 0` that satisfy both spectral safety filter constraints
at every step `k` and remain in the intersection `\mathcal{S}_\mathrm{P} ∩ \mathcal{S}_\mathrm{Sp}`
for all `k : ℕ`. -/
theorem simInitState_joint_pentagon_spectrahedron_safe_and_invariant :
    ∃ (x : ℕ → (Fin 4 → ℝ)) (u : ℕ → (Fin 2 → ℝ)),
      x 0 = simInitState ∧
      (∀ k, x (k + 1) = controlAffineStep (doubleIntegratorA simTs).mulVec
        (fun _ ↦ doubleIntegratorB simTs) (x k) (u k)) ∧
      (∀ k, u k ∈
        spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs)
          (simBufferedPolytopeBarrier (simPentagonNormal 0) (simPentagonOffset 0)
            simPolytopeBuffer)
          (isMatrixConcave_simBufferedPolytopeBarrier (simPentagonNormal 0)
            (simPentagonOffset 0) simPolytopeBuffer).isSymm ⟨4, by decide⟩ simGamma (x k)) ∧
      (∀ k, u k ∈
        spectralFilterAdmissibleSet (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs)
          (simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer)
          (isMatrixConcave_simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer).isSymm
          ⟨2, by decide⟩ simGamma (x k)) ∧
      (∀ k, x k ∈
        disjunctiveSafeSet
          (simBufferedPolytopeBarrier (simPentagonNormal 0) (simPentagonOffset 0)
            simPolytopeBuffer)
          (isMatrixConcave_simBufferedPolytopeBarrier (simPentagonNormal 0)
            (simPentagonOffset 0) simPolytopeBuffer).isSymm ⟨4, by decide⟩ ∩
        disjunctiveSafeSet
          (simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer)
          (isMatrixConcave_simBufferedSpectrahedronBarrier ![4, 6] simSpectrahedronBuffer).isSymm
          ⟨2, by decide⟩) := by
  obtain ⟨_, hxSp2, hxP, _, ⟨huSp2, huP⟩⟩ :=
    simInitState_mem_spectrahedronSafeSet_and_feasible (simPentagonNormal 0) (simPentagonOffset 0)
      simPolytopeBuffer exists_simPentagonOffset_add_buffer_nonpos
  refine ⟨fun _ ↦ simInitState, fun _ ↦ 0, rfl, fun _ ↦ ?_, fun _ ↦ huP, fun _ ↦ huSp2, ?_⟩
  · simp [controlAffineStep_def, simInitState]
  · have hstep : ∀ k, (fun _ : ℕ ↦ simInitState) (k + 1) =
        controlAffineStep (doubleIntegratorA simTs).mulVec
          (fun _ ↦ doubleIntegratorB simTs) simInitState 0 := by
      intro _
      simp [controlAffineStep_def, simInitState]
    have hγ1 : simGamma ≤ 1 := by norm_num [simGamma]
    exact conjunction_disjunctiveSafeSet_forward_invariant hγ1 hγ1 hstep (fun _ ↦ huP)
      (fun _ ↦ huSp2) ⟨hxP, hxSp2⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_12324
