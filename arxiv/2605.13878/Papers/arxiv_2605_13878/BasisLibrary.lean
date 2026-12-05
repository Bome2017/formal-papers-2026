module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, Wei
   Chen, "Revealing dynamics of non-autonomous complex systems from data", arXiv:2605.13878
   (v1), https://arxiv.org/abs/2605.13878. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2605_13878.DrivingReparam
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sub-Basis Monomial Libraries, Reparameterizations, and Feature Matrices

Sub-basis monomial libraries of total degree at most `k`, degree-preserving affine polynomial
reparameterizations, and sampled feature matrices $\Theta_{\bm{\Phi}}$ and $\Theta_\nu$ from
Chengzuo Zhuge, Zheng Jiang, Zhefan Xu, and Wei Chen, *"Revealing dynamics of non-autonomous complex
systems from data"* (`arXiv:2605.13878v1`), Section "Construction of basis functions for
non-autonomous dynamics" (`3paper.tex:165-173`) and Section "Equivalence theorem for basis
functions" (`3paper.tex:193-224`, Equations (4)--(8)).

## Main definitions and results

* `Papers.«arxiv-2605.13878».MultiParamMonom`, `SingleParamMonom`: exponent multi-indices of total
  degree at most `k` for `(g_1, ..., g_z, Φ_1, ..., Φ_n)` and `(g_1, ..., g_z, ν)`.
* `Papers.«arxiv-2605.13878».card_multiParamMonom`, `card_singleParamMonom`: exact stars-and-bars
  cardinalities $\binom{z + n + k}{k}$ and $\binom{z + 1 + k}{k}$.
* `Papers.«arxiv-2605.13878».multiParamBasisFn`, `singleParamBasisFn`, `multiParamTrajFn`,
  `singleParamTrajFn`: monomial basis functions and trajectory evaluations.
* `Papers.«arxiv-2605.13878».forwardPolyHom`, `backwardPolyHom`, `forwardCoeffMatrix`,
  `backwardCoeffMatrix`: degree-preserving affine polynomial substitutions and coefficient
  transition matrices.
* `Papers.«arxiv-2605.13878».multiParamFeatureMatrix`, `singleParamFeatureMatrix`: sampled
  feature matrices $\Theta_{\bm{\Phi}}$ and $\Theta_\nu$ and factorizations
  $\Theta_{\bm{\Phi}} = \Theta_\nu M^\top$ and $\Theta_\nu = \Theta_{\bm{\Phi}} N^\top$.
-/

public section

namespace Papers.arxiv_2605_13878

open scoped Matrix

/-! ### Monomial index types and cardinalities -/

/-- Exponent multi-indices of total degree at most `k` for the multi-parameter sub-basis
`{g_1(x), ..., g_z(x), Φ_1, ..., Φ_n}`. -/
abbrev MultiParamMonom (z n k : ℕ) :=
  {α : Fin (z + n) →₀ ℕ // α.degree ≤ k}

/-- Exponent multi-indices of total degree at most `k` for the single-driving-variable sub-basis
`{g_1(x), ..., g_z(x), ν}`. -/
abbrev SingleParamMonom (z k : ℕ) :=
  {β : Fin (z + 1) →₀ ℕ // β.degree ≤ k}

/-- Finite enumeration of bounded-degree multi-indices `{s : Fin m →₀ ℕ // s.degree ≤ k}` via
`MvPolynomial.PrincipalLattice m k`. -/
noncomputable instance instFintypeBoundedFinsupp (m k : ℕ) :
    Fintype {s : Fin m →₀ ℕ // s.degree ≤ k} :=
  Fintype.ofEquiv (MvPolynomial.PrincipalLattice m k)
    (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun s => by
      rw [Finsupp.degree_eq_sum]
      rfl).symm

/-- Number of monomial basis functions constructed from `{g_1, ..., g_z, Φ_1, ..., Φ_n}` up to
total degree `k`: $P = \binom{z + n + k}{k}$. -/
theorem card_multiParamMonom (z n k : ℕ) :
    Fintype.card (MultiParamMonom z n k) = (z + n + k).choose k :=
  (Fintype.card_congr
    (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun s => by
      rw [Finsupp.degree_eq_sum]
      rfl)).trans (MvPolynomial.card_principalLattice (z + n) k)

/-- Number of monomial basis functions constructed from `{g_1, ..., g_z, ν}` up to total
degree `k`: $Q = \binom{z + 1 + k}{k}$. -/
theorem card_singleParamMonom (z k : ℕ) :
    Fintype.card (SingleParamMonom z k) = (z + 1 + k).choose k :=
  (Fintype.card_congr
    (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun s => by
      rw [Finsupp.degree_eq_sum]
      rfl)).trans (MvPolynomial.card_principalLattice (z + 1) k)

/-! ### Sub-basis monomial functions and trajectory evaluations -/

/-- Monomial basis function $\psi_\alpha(\bm{x}, \bm{\Phi})$ of total degree at most `k`
constructed from the sub-basis `{g_1(x), ..., g_z(x), Φ_1, ..., Φ_n}` (`3paper.tex:166-173`). -/
noncomputable def multiParamBasisFn {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (α : MultiParamMonom z n k) (x : Fin d → ℝ) (Φ : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval (Fin.append (fun r => g r x) Φ) (MvPolynomial.monomial α.1 1)

theorem multiParamBasisFn_def {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (α : MultiParamMonom z n k) (x : Fin d → ℝ) (Φ : Fin n → ℝ) :
    multiParamBasisFn g α x Φ =
      MvPolynomial.eval (Fin.append (fun r => g r x) Φ) (MvPolynomial.monomial α.1 1) := by
  unfold multiParamBasisFn
  rfl

@[simp]
theorem multiParamBasisFn_apply {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (α : MultiParamMonom z n k) (x : Fin d → ℝ) (Φ : Fin n → ℝ) :
    multiParamBasisFn g α x Φ =
      MvPolynomial.eval (Fin.append (fun r => g r x) Φ) (MvPolynomial.monomial α.1 1) :=
  multiParamBasisFn_def g α x Φ

/-- Monomial basis function $\psi_\beta(\bm{x}, \nu)$ of total degree at most `k` constructed
from the sub-basis `{g_1(x), ..., g_z(x), ν}` (`3paper.tex:166-173`). -/
noncomputable def singleParamBasisFn {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (β : SingleParamMonom z k) (x : Fin d → ℝ) (ν : ℝ) : ℝ :=
  MvPolynomial.eval (Fin.append (fun r => g r x) ![ν]) (MvPolynomial.monomial β.1 1)

theorem singleParamBasisFn_def {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (β : SingleParamMonom z k) (x : Fin d → ℝ) (ν : ℝ) :
    singleParamBasisFn g β x ν =
      MvPolynomial.eval (Fin.append (fun r => g r x) ![ν]) (MvPolynomial.monomial β.1 1) := by
  unfold singleParamBasisFn
  rfl

@[simp]
theorem singleParamBasisFn_apply {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (β : SingleParamMonom z k) (x : Fin d → ℝ) (ν : ℝ) :
    singleParamBasisFn g β x ν =
      MvPolynomial.eval (Fin.append (fun r => g r x) ![ν]) (MvPolynomial.monomial β.1 1) :=
  singleParamBasisFn_def g β x ν

/-- Multi-parameter basis function evaluated along the step-parameterized trajectory
`(x, Φ₁ + S • ΔΦ)` indexed by `p = (x, S) : (Fin d → ℝ) × ℝ`. -/
noncomputable def multiParamTrajFn {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (Φ₁ ΔΦ : Fin n → ℝ) (α : MultiParamMonom z n k) (p : (Fin d → ℝ) × ℝ) : ℝ :=
  multiParamBasisFn g α p.1 (fun j => Φ₁ j + p.2 * ΔΦ j)

theorem multiParamTrajFn_def {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (Φ₁ ΔΦ : Fin n → ℝ) (α : MultiParamMonom z n k) (p : (Fin d → ℝ) × ℝ) :
    multiParamTrajFn g Φ₁ ΔΦ α p =
      multiParamBasisFn g α p.1 (fun j => Φ₁ j + p.2 * ΔΦ j) := by
  unfold multiParamTrajFn
  rfl

@[simp]
theorem multiParamTrajFn_apply {d z n k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (Φ₁ ΔΦ : Fin n → ℝ) (α : MultiParamMonom z n k) (p : (Fin d → ℝ) × ℝ) :
    multiParamTrajFn g Φ₁ ΔΦ α p =
      multiParamBasisFn g α p.1 (fun j => Φ₁ j + p.2 * ΔΦ j) :=
  multiParamTrajFn_def g Φ₁ ΔΦ α p

/-- Single-driving-variable basis function evaluated along the step-parameterized trajectory
`(x, ν₁ + S * Δν)` indexed by `p = (x, S) : (Fin d → ℝ) × ℝ`. -/
noncomputable def singleParamTrajFn {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (ν₁ Δν : ℝ) (β : SingleParamMonom z k) (p : (Fin d → ℝ) × ℝ) : ℝ :=
  singleParamBasisFn g β p.1 (ν₁ + p.2 * Δν)

theorem singleParamTrajFn_def {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (ν₁ Δν : ℝ) (β : SingleParamMonom z k) (p : (Fin d → ℝ) × ℝ) :
    singleParamTrajFn g ν₁ Δν β p = singleParamBasisFn g β p.1 (ν₁ + p.2 * Δν) := by
  unfold singleParamTrajFn
  rfl

@[simp]
theorem singleParamTrajFn_apply {d z k : ℕ} (g : Fin z → (Fin d → ℝ) → ℝ)
    (ν₁ Δν : ℝ) (β : SingleParamMonom z k) (p : (Fin d → ℝ) × ℝ) :
    singleParamTrajFn g ν₁ Δν β p = singleParamBasisFn g β p.1 (ν₁ + p.2 * Δν) :=
  singleParamTrajFn_def g ν₁ Δν β p

/-! ### Degree-preserving affine polynomial substitutions and transition matrices -/

/-- Affine substitution `ℝ`-algebra homomorphism replacing each forcing variable `Φ_j` by
`(ΔΦ_j / Δν) * (ν - ν₁) + Φ_{j,1}` while keeping the `z` state-function variables fixed
(`3paper.tex:194-198`). -/
noncomputable def forwardPolyHom {z n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) :
    MvPolynomial (Fin (z + n)) ℝ →ₐ[ℝ] MvPolynomial (Fin (z + 1)) ℝ :=
  MvPolynomial.aeval
    (Fin.addCases (fun r : Fin z => MvPolynomial.X (Fin.castAdd 1 r))
      (fun j : Fin n =>
        MvPolynomial.C (ΔΦ j / Δν) * (MvPolynomial.X (Fin.natAdd z 0) - MvPolynomial.C ν₁) +
          MvPolynomial.C (Φ₁ j)))

theorem forwardPolyHom_def {z n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) :
    forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν =
      MvPolynomial.aeval
        (Fin.addCases (fun r : Fin z => MvPolynomial.X (Fin.castAdd 1 r))
          (fun j : Fin n =>
            MvPolynomial.C (ΔΦ j / Δν) *
                (MvPolynomial.X (Fin.natAdd z 0) - MvPolynomial.C ν₁) +
              MvPolynomial.C (Φ₁ j))) := by
  unfold forwardPolyHom
  rfl

/-- Inverse affine substitution `ℝ`-algebra homomorphism replacing `ν` by
`(Δν / ΔΦ_{j₀}) * (Φ_{j₀} - Φ_{j₀,1}) + ν₁` while keeping the `z` state-function variables
fixed (`3paper.tex:202-207`). -/
noncomputable def backwardPolyHom {z n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) (j₀ : Fin n) :
    MvPolynomial (Fin (z + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (z + n)) ℝ :=
  MvPolynomial.aeval
    (Fin.addCases (fun r : Fin z => MvPolynomial.X (Fin.castAdd n r))
      (fun _ : Fin 1 =>
        MvPolynomial.C (Δν / ΔΦ j₀) * (MvPolynomial.X (Fin.natAdd z j₀) - MvPolynomial.C (Φ₁ j₀)) +
          MvPolynomial.C ν₁))

theorem backwardPolyHom_def {z n : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) (j₀ : Fin n) :
    backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ =
      MvPolynomial.aeval
        (Fin.addCases (fun r : Fin z => MvPolynomial.X (Fin.castAdd n r))
          (fun _ : Fin 1 =>
            MvPolynomial.C (Δν / ΔΦ j₀) *
                (MvPolynomial.X (Fin.natAdd z j₀) - MvPolynomial.C (Φ₁ j₀)) +
              MvPolynomial.C ν₁)) := by
  unfold backwardPolyHom
  rfl

private theorem totalDegree_affine_le_one {m : ℕ} (a b c : ℝ) (i : Fin m) :
    (MvPolynomial.C a * (MvPolynomial.X i - MvPolynomial.C b) + MvPolynomial.C c).totalDegree ≤
      1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hc : (MvPolynomial.C a : MvPolynomial (Fin m) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C a
    have hsub : (MvPolynomial.X i - MvPolynomial.C b : MvPolynomial (Fin m) ℝ).totalDegree ≤ 1 := by
      have h1 : (MvPolynomial.X i : MvPolynomial (Fin m) ℝ).totalDegree = 1 :=
        MvPolynomial.totalDegree_X i
      have h2 : (-MvPolynomial.C b : MvPolynomial (Fin m) ℝ).totalDegree = 0 := by
        rw [← map_neg]
        exact MvPolynomial.totalDegree_C (-b)
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    omega
  · simp

/-- `forwardPolyHom` maps polynomials of total degree at most `k` into polynomials of total
degree at most `k`. -/
theorem forwardPolyHom_mem_restrictTotalDegree {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ)
    (ν₁ Δν : ℝ) {p : MvPolynomial (Fin (z + n)) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin (z + n)) ℝ k) :
    forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν p ∈ MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k := by
  rw [forwardPolyHom_def]
  refine MvPolynomial.aeval_mem_restrictTotalDegree (fun i => ?_) hp
  induction i using Fin.addCases with
  | left r =>
    simp only [Fin.addCases_left, MvPolynomial.totalDegree_X, le_refl]
  | right j =>
    simp only [Fin.addCases_right]
    exact totalDegree_affine_le_one _ _ _ _

/-- `backwardPolyHom` maps polynomials of total degree at most `k` into polynomials of total
degree at most `k`. -/
theorem backwardPolyHom_mem_restrictTotalDegree {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ)
    (ν₁ Δν : ℝ) (j₀ : Fin n) {p : MvPolynomial (Fin (z + 1)) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k) :
    backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ p ∈
      MvPolynomial.restrictTotalDegree (Fin (z + n)) ℝ k := by
  rw [backwardPolyHom_def]
  refine MvPolynomial.aeval_mem_restrictTotalDegree (fun i => ?_) hp
  induction i using Fin.addCases with
  | left r =>
    simp only [Fin.addCases_left, MvPolynomial.totalDegree_X, le_refl]
  | right _ =>
    simp only [Fin.addCases_right]
    exact totalDegree_affine_le_one _ _ _ _

/-- Coefficient transition matrix `M` expressing each multi-parameter monomial basis element
$\psi_\alpha(\bm{x}, \bm{\Phi})$ in the single-driving-variable monomial basis
$\{\psi_\beta(\bm{x}, \nu)\}$ (`3paper.tex:197-198`). -/
noncomputable def forwardCoeffMatrix {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) :
    Matrix (MultiParamMonom z n k) (SingleParamMonom z k) ℝ :=
  Matrix.of fun α β =>
    (MvPolynomial.basisRestrictTotalDegree (Fin (z + 1)) ℝ k).repr
      ⟨forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν (MvPolynomial.monomial α.1 1),
        forwardPolyHom_mem_restrictTotalDegree Φ₁ ΔΦ ν₁ Δν
          (MvPolynomial.monomial_mem_restrictTotalDegree α.2 1)⟩
      β

theorem forwardCoeffMatrix_def {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) :
    forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν =
      Matrix.of fun α β =>
        (MvPolynomial.basisRestrictTotalDegree (Fin (z + 1)) ℝ k).repr
          ⟨forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν (MvPolynomial.monomial α.1 1),
            forwardPolyHom_mem_restrictTotalDegree Φ₁ ΔΦ ν₁ Δν
              (MvPolynomial.monomial_mem_restrictTotalDegree α.2 1)⟩
          β := by
  unfold forwardCoeffMatrix
  rfl

@[simp]
theorem forwardCoeffMatrix_apply {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ)
    (α : MultiParamMonom z n k) (β : SingleParamMonom z k) :
    forwardCoeffMatrix Φ₁ ΔΦ ν₁ Δν α β =
      (forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν (MvPolynomial.monomial α.1 1)).coeff β.1 := by
  rw [forwardCoeffMatrix_def, Matrix.of_apply, MvPolynomial.basisRestrictTotalDegree_repr_apply]

/-- Inverse coefficient transition matrix `N` expressing each single-driving-variable monomial
basis element $\psi_\beta(\bm{x}, \nu)$ in the multi-parameter monomial basis
$\{\psi_\alpha(\bm{x}, \bm{\Phi})\}$ when $\Delta\Phi_{j_0} \neq 0$ (`3paper.tex:202-207`). -/
noncomputable def backwardCoeffMatrix {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) (j₀ : Fin n) :
    Matrix (SingleParamMonom z k) (MultiParamMonom z n k) ℝ :=
  Matrix.of fun β α =>
    (MvPolynomial.basisRestrictTotalDegree (Fin (z + n)) ℝ k).repr
      ⟨backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ (MvPolynomial.monomial β.1 1),
        backwardPolyHom_mem_restrictTotalDegree Φ₁ ΔΦ ν₁ Δν j₀
          (MvPolynomial.monomial_mem_restrictTotalDegree β.2 1)⟩
      α

theorem backwardCoeffMatrix_def {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) (j₀ : Fin n) :
    backwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν j₀ =
      Matrix.of fun β α =>
        (MvPolynomial.basisRestrictTotalDegree (Fin (z + n)) ℝ k).repr
          ⟨backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ (MvPolynomial.monomial β.1 1),
            backwardPolyHom_mem_restrictTotalDegree Φ₁ ΔΦ ν₁ Δν j₀
              (MvPolynomial.monomial_mem_restrictTotalDegree β.2 1)⟩
          α := by
  unfold backwardCoeffMatrix
  rfl

@[simp]
theorem backwardCoeffMatrix_apply {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ) (j₀ : Fin n)
    (β : SingleParamMonom z k) (α : MultiParamMonom z n k) :
    backwardCoeffMatrix Φ₁ ΔΦ ν₁ Δν j₀ β α =
      (backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ (MvPolynomial.monomial β.1 1)).coeff α.1 := by
  rw [backwardCoeffMatrix_def, Matrix.of_apply, MvPolynomial.basisRestrictTotalDegree_repr_apply]

private theorem forwardPolyHom_monomial_eq_sum {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ)
    (α : MultiParamMonom z n k) :
    forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν (MvPolynomial.monomial α.1 1) =
      ∑ β : SingleParamMonom z k,
        forwardCoeffMatrix Φ₁ ΔΦ ν₁ Δν α β • MvPolynomial.monomial β.1 1 := by
  let b := MvPolynomial.basisRestrictTotalDegree (Fin (z + 1)) ℝ k
  let q : MvPolynomial.restrictTotalDegree (Fin (z + 1)) ℝ k :=
    ⟨forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν (MvPolynomial.monomial α.1 1),
      forwardPolyHom_mem_restrictTotalDegree Φ₁ ΔΦ ν₁ Δν
        (MvPolynomial.monomial_mem_restrictTotalDegree α.2 1)⟩
  have hsum := congrArg Subtype.val (b.sum_repr q)
  simpa [q, b, forwardCoeffMatrix_def] using hsum.symm

private theorem backwardPolyHom_monomial_eq_sum {z n k : ℕ} (Φ₁ ΔΦ : Fin n → ℝ) (ν₁ Δν : ℝ)
    (j₀ : Fin n) (β : SingleParamMonom z k) :
    backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ (MvPolynomial.monomial β.1 1) =
      ∑ α : MultiParamMonom z n k,
        backwardCoeffMatrix Φ₁ ΔΦ ν₁ Δν j₀ β α • MvPolynomial.monomial α.1 1 := by
  let b := MvPolynomial.basisRestrictTotalDegree (Fin (z + n)) ℝ k
  let q : MvPolynomial.restrictTotalDegree (Fin (z + n)) ℝ k :=
    ⟨backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ (MvPolynomial.monomial β.1 1),
      backwardPolyHom_mem_restrictTotalDegree Φ₁ ΔΦ ν₁ Δν j₀
        (MvPolynomial.monomial_mem_restrictTotalDegree β.2 1)⟩
  have hsum := congrArg Subtype.val (b.sum_repr q)
  simpa [q, b, backwardCoeffMatrix_def] using hsum.symm

/-- Linear expansion of each multi-parameter trajectory basis function in terms of the
single-driving-variable trajectory basis functions when `Δν ≠ 0` (`3paper.tex:197-198`). -/
theorem multiParamTrajFn_eq_sum_singleParamTrajFn {d z n k : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (Φ₁ ΔΦ : Fin n → ℝ) {ν₁ Δν : ℝ} (hΔν : Δν ≠ 0)
    (α : MultiParamMonom z n k) (p : (Fin d → ℝ) × ℝ) :
    multiParamTrajFn g Φ₁ ΔΦ α p =
      ∑ β : SingleParamMonom z k,
        forwardCoeffMatrix Φ₁ ΔΦ ν₁ Δν α β * singleParamTrajFn g ν₁ Δν β p := by
  let y : Fin (z + 1) → ℝ := Fin.append (fun r => g r p.1) ![ν₁ + p.2 * Δν]
  have heval :
      MvPolynomial.eval y (forwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν (MvPolynomial.monomial α.1 1)) =
        multiParamTrajFn g Φ₁ ΔΦ α p := by
    rw [forwardPolyHom_def, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂, multiParamTrajFn_apply,
      multiParamBasisFn_apply]
    have hring : (MvPolynomial.eval y).comp (algebraMap ℝ (MvPolynomial (Fin (z + 1)) ℝ)) =
        RingHom.id ℝ := by
      ext r
      simp
    rw [hring]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left r =>
      simp [y]
    | right j =>
      simp only [Fin.addCases_right, map_add, map_mul, MvPolynomial.eval_C, map_sub,
        MvPolynomial.eval_X, y, Fin.append_right, Matrix.cons_val_zero]
      rw [← affineReparam_apply, ← forcingCoord_eq_affineReparam_auxCoord hΔν p.2]
  rw [← heval, forwardPolyHom_monomial_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [y]

/-- Linear expansion of each single-driving-variable trajectory basis function in terms of the
multi-parameter trajectory basis functions when `ΔΦ j₀ ≠ 0` (`3paper.tex:202-207`). -/
theorem singleParamTrajFn_eq_sum_multiParamTrajFn {d z n k : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) {Φ₁ ΔΦ : Fin n → ℝ} (ν₁ Δν : ℝ) {j₀ : Fin n}
    (hΔφ : ΔΦ j₀ ≠ 0) (β : SingleParamMonom z k) (p : (Fin d → ℝ) × ℝ) :
    singleParamTrajFn g ν₁ Δν β p =
      ∑ α : MultiParamMonom z n k,
        backwardCoeffMatrix Φ₁ ΔΦ ν₁ Δν j₀ β α * multiParamTrajFn g Φ₁ ΔΦ α p := by
  let y : Fin (z + n) → ℝ := Fin.append (fun r => g r p.1) (fun j => Φ₁ j + p.2 * ΔΦ j)
  have heval :
      MvPolynomial.eval y
          (backwardPolyHom (z := z) Φ₁ ΔΦ ν₁ Δν j₀ (MvPolynomial.monomial β.1 1)) =
        singleParamTrajFn g ν₁ Δν β p := by
    rw [backwardPolyHom_def, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂,
      singleParamTrajFn_apply, singleParamBasisFn_apply]
    have hring : (MvPolynomial.eval y).comp (algebraMap ℝ (MvPolynomial (Fin (z + n)) ℝ)) =
        RingHom.id ℝ := by
      ext r
      simp
    rw [hring]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left r =>
      simp [y]
    | right r =>
      fin_cases r
      simp only [Fin.addCases_right, map_add, map_mul, MvPolynomial.eval_C, map_sub,
        MvPolynomial.eval_X, y, Fin.append_right]
      rw [← affineReparam_apply, ← auxCoord_eq_affineReparam_forcingCoord hΔφ p.2]
      simp
  rw [← heval, backwardPolyHom_monomial_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [y]

/-! ### Feature matrices and column-space factorizations (Equation (8)) -/

/-- Multi-parameter feature matrix $\Theta_{\bm{\Phi}} \in \mathbb{R}^{T \times P}$ whose
`(m, α)` entry evaluates $\psi_\alpha(\bm{x}_m, \bm{\Phi}_m)$ (`3paper.tex:219-224`). -/
noncomputable def multiParamFeatureMatrix {T d z n : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    (s : Fin (T - 1) → ℝ) (k : ℕ) :
    Matrix (Fin T) (MultiParamMonom z n k) ℝ :=
  Matrix.of fun m α => multiParamBasisFn g α (X m) (forcingTrajectory Φ₁ ΔΦ s m)

theorem multiParamFeatureMatrix_def {T d z n : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    (s : Fin (T - 1) → ℝ) (k : ℕ) :
    multiParamFeatureMatrix g X Φ₁ ΔΦ s k =
      Matrix.of fun m α => multiParamBasisFn g α (X m) (forcingTrajectory Φ₁ ΔΦ s m) := by
  unfold multiParamFeatureMatrix
  rfl

@[simp]
theorem multiParamFeatureMatrix_apply {T d z n : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    (s : Fin (T - 1) → ℝ) (k : ℕ) (m : Fin T) (α : MultiParamMonom z n k) :
    multiParamFeatureMatrix g X Φ₁ ΔΦ s k m α =
      multiParamBasisFn g α (X m) (forcingTrajectory Φ₁ ΔΦ s m) := by
  rw [multiParamFeatureMatrix_def, Matrix.of_apply]

/-- Single-driving-variable feature matrix $\Theta_\nu \in \mathbb{R}^{T \times Q}$ whose
`(m, β)` entry evaluates $\psi_\beta(\bm{x}_m, \nu_m)$ (`3paper.tex:219-224`). -/
noncomputable def singleParamFeatureMatrix {T d z : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (ν₁ Δν : ℝ)
    (s : Fin (T - 1) → ℝ) (k : ℕ) :
    Matrix (Fin T) (SingleParamMonom z k) ℝ :=
  Matrix.of fun m β => singleParamBasisFn g β (X m) (auxDrivingTrajectory ν₁ Δν s m)

theorem singleParamFeatureMatrix_def {T d z : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (ν₁ Δν : ℝ)
    (s : Fin (T - 1) → ℝ) (k : ℕ) :
    singleParamFeatureMatrix g X ν₁ Δν s k =
      Matrix.of fun m β => singleParamBasisFn g β (X m) (auxDrivingTrajectory ν₁ Δν s m) := by
  unfold singleParamFeatureMatrix
  rfl

@[simp]
theorem singleParamFeatureMatrix_apply {T d z : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (ν₁ Δν : ℝ)
    (s : Fin (T - 1) → ℝ) (k : ℕ) (m : Fin T) (β : SingleParamMonom z k) :
    singleParamFeatureMatrix g X ν₁ Δν s k m β =
      singleParamBasisFn g β (X m) (auxDrivingTrajectory ν₁ Δν s m) := by
  rw [singleParamFeatureMatrix_def, Matrix.of_apply]

/-- Matrix factorization $\Theta_{\bm{\Phi}} = \Theta_\nu \cdot M^\top$ when `Δν ≠ 0`. -/
theorem multiParamFeatureMatrix_eq_mul_transpose {T d z n : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) (Φ₁ ΔΦ : Fin n → ℝ)
    {ν₁ Δν : ℝ} (hΔν : Δν ≠ 0) (s : Fin (T - 1) → ℝ) (k : ℕ) :
    multiParamFeatureMatrix g X Φ₁ ΔΦ s k =
      singleParamFeatureMatrix g X ν₁ Δν s k *
        (forwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν)ᵀ := by
  ext m α
  rw [multiParamFeatureMatrix_apply, Matrix.mul_apply]
  have h1 :
      multiParamBasisFn g α (X m) (forcingTrajectory Φ₁ ΔΦ s m) =
        multiParamTrajFn g Φ₁ ΔΦ α (X m, cumSignSum s m) := by
    rw [multiParamTrajFn_apply]
    congr 1
    funext j
    exact forcingTrajectory_def Φ₁ ΔΦ s m j
  rw [h1, multiParamTrajFn_eq_sum_singleParamTrajFn g Φ₁ ΔΦ hΔν α (X m, cumSignSum s m)]
  exact Finset.sum_congr rfl fun β _ => by
    simp only [Matrix.transpose_apply, singleParamFeatureMatrix_apply, singleParamTrajFn_apply,
      auxDrivingTrajectory_def]
    ring

/-- Reverse matrix factorization $\Theta_\nu = \Theta_{\bm{\Phi}} \cdot N^\top$ when
`ΔΦ j₀ ≠ 0`. -/
theorem singleParamFeatureMatrix_eq_mul_transpose {T d z n : ℕ}
    (g : Fin z → (Fin d → ℝ) → ℝ) (X : Fin T → Fin d → ℝ) {Φ₁ ΔΦ : Fin n → ℝ}
    (ν₁ Δν : ℝ) {j₀ : Fin n} (hΔφ : ΔΦ j₀ ≠ 0) (s : Fin (T - 1) → ℝ) (k : ℕ) :
    singleParamFeatureMatrix g X ν₁ Δν s k =
      multiParamFeatureMatrix g X Φ₁ ΔΦ s k *
        (backwardCoeffMatrix (z := z) (n := n) (k := k) Φ₁ ΔΦ ν₁ Δν j₀)ᵀ := by
  ext m β
  rw [singleParamFeatureMatrix_apply, Matrix.mul_apply]
  have h1 :
      singleParamBasisFn g β (X m) (auxDrivingTrajectory ν₁ Δν s m) =
        singleParamTrajFn g ν₁ Δν β (X m, cumSignSum s m) := by
    simp [singleParamTrajFn_apply, auxDrivingTrajectory_def]
  rw [h1, singleParamTrajFn_eq_sum_multiParamTrajFn g ν₁ Δν hΔφ β (X m, cumSignSum s m)]
  exact Finset.sum_congr rfl fun α _ => by
    simp only [Matrix.transpose_apply, multiParamFeatureMatrix_apply, multiParamTrajFn_apply]
    have htraj : forcingTrajectory Φ₁ ΔΦ s m = fun j => Φ₁ j + cumSignSum s m * ΔΦ j := by
      funext j
      exact forcingTrajectory_def Φ₁ ΔΦ s m j
    rw [htraj]
    ring

end Papers.arxiv_2605_13878
