module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39401.BlockOperators
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Decreasing Shape-Invariant Hierarchies and Generalized Jaynes–Cummings Hamiltonians

Abstract theory of decreasing shape-invariant Hamiltonian hierarchies, their bound-state ladders,
generalized Jaynes–Cummings (gJC) matrix Hamiltonians, exact two-level unitary dynamics, SUSY
partner intertwining, and anti-gJC Hamiltonians.

## Main declarations

* `Papers.arxiv_2610_39401.shiftZ`: cast-free integer shift indexing `j + n`.
* `Papers.arxiv_2610_39401.DecreasingHierarchy`, `Papers.arxiv_2610_39401.intertwine_Bp`,
  `Papers.arxiv_2610_39401.intertwine_Bm`: decreasing double factorization and intertwining.
* `Papers.arxiv_2610_39401.decEigenstate`, `Papers.arxiv_2610_39401.H_decEigenstate`,
  `Papers.arxiv_2610_39401.Bp_decEigenstate`, `Papers.arxiv_2610_39401.Bm_decEigenstate`,
  `Papers.arxiv_2610_39401.norm_decEigenstate`,
  `Papers.arxiv_2610_39401.inner_decEigenstate_eq_zero`: ladder eigenstates, norms, and
  orthogonality.
* `Papers.arxiv_2610_39401.decGJCHam`, `Papers.arxiv_2610_39401.decExcitationNum`,
  `Papers.arxiv_2610_39401.commute_decExcitationNum_decGJCHam`,
  `Papers.arxiv_2610_39401.decGJCHam_twoStateMap`,
  `Papers.arxiv_2610_39401.decDressedEnergy`, `Papers.arxiv_2610_39401.decDressedState`,
  `Papers.arxiv_2610_39401.decGJCHam_decDressedState`,
  `Papers.arxiv_2610_39401.decGJCHam_groundState`: gJC symmetry, dressed spectrum, and
  two-state unitary evolution bridges (`hasDerivAt_decTwoStateLp`,
  `decTwoStateMap_eq_dressed_superposition`, `decTwoStateLp_atomicInversion`).
* `Papers.arxiv_2610_39401.decPartnerDetuning`, `Papers.arxiv_2610_39401.decIntertwineK`,
  `Papers.arxiv_2610_39401.decMatrixBp`, `Papers.arxiv_2610_39401.decMatrixBm`,
  `Papers.arxiv_2610_39401.decGJCHam_comp_decMatrixBp`,
  `Papers.arxiv_2610_39401.decMatrixBm_comp_decGJCHam`,
  `Papers.arxiv_2610_39401.decPartnerHam`,
  `Papers.arxiv_2610_39401.decDressedEnergy_partner_eq`: Option 1 matrix intertwining and
  partner hierarchy existence analysis.
* `Papers.arxiv_2610_39401.decAntiGJCHam`, `Papers.arxiv_2610_39401.decAntiExcitationNum`,
  `Papers.arxiv_2610_39401.decDiagIntertwinerM`,
  `Papers.arxiv_2610_39401.decDiagIntertwinerP`,
  `Papers.arxiv_2610_39401.decDiagIntertwinerP_comp_decDiagIntertwinerM`,
  `Papers.arxiv_2610_39401.decDiagIntertwinerM_comp_decDiagIntertwinerP`,
  `Papers.arxiv_2610_39401.decAntiDressedState`,
  `Papers.arxiv_2610_39401.decAntiGJCHam_decAntiDressedState`,
  `Papers.arxiv_2610_39401.decAntiGJCHam_groundState`: Option 2 anti-gJC intertwining and
  spectrum.

## Source correspondence

- Compiled source `26_JC_PT_29octubre_arxiv.tex` (`arXiv:2610.39401v1`), §3 & §3.1
  (`lines 606–883`):
  - Double factorization `\ref{Hd}` (`line 610`) and scalar intertwining `\ref{inttd}`
    (`lines 613–617`);
  - Ladder eigenstates `\ref{Hed}`, `\ref{bp}`, `\ref{bm}`, `\ref{eipsi}` (`lines 620–635`);
  - Decreasing gJC Hamiltonian `\ref{Hm3d}` (`line 640`), excitation symmetry `\ref{Nell}`
    (`line 665`), sector reduction `\ref{vn1h}` (`line 676`), dressed energies `\ref{epmd}`
    (`line 689`), dressed eigenstates `\ref{Psipm1d}` (`line 693`), and ground state
    `\ref{Psipm10d}` (`line 700`);
  - Option 1 matrix intertwining `\ref{mintd}`, `\ref{ihpt+}`, `\ref{bdha}`, `\ref{free5g}`
    (`lines 735–809`);
  - Option 2 anti-gJC intertwining, symmetries `\ref{free7h}`, and spectrum `\ref{hantis}`
    (`lines 813–879`).

## Formalization Notes

None.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2610_39401

/-! ### 1. Integer Ladder Shifts, Decreasing Hierarchy, and Scalar Intertwining -/

/-- Cast-free integer ladder shift `j + n` defined by structural recursion on `n : ℕ`. -/
@[expose, reducible] def shiftZ (j : ℤ) : ℕ → ℤ
  | 0 => j
  | n + 1 => shiftZ j n + 1

/-- Definitional formula for `shiftZ`. -/
theorem shiftZ_def (j : ℤ) : shiftZ j = fun n : ℕ ↦ j + (n : ℤ) := by
  ext n
  induction n with
  | zero => simp [shiftZ]
  | succ n ih =>
      calc
        shiftZ j (n + 1) = shiftZ j n + 1 := rfl
        _ = j + (n : ℤ) + 1 := by rw [ih]
        _ = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Base case `shiftZ j 0 = j`. -/
theorem shiftZ_zero (j : ℤ) : shiftZ j 0 = j := rfl

/-- Step equation `shiftZ j (n + 1) = shiftZ j n + 1`. -/
theorem shiftZ_succ (j : ℤ) (n : ℕ) : shiftZ j (n + 1) = shiftZ j n + 1 := rfl

/-- Closed form `shiftZ j n = j + (n : ℤ)`. -/
theorem shiftZ_eq (j : ℤ) (n : ℕ) : shiftZ j n = j + (n : ℤ) :=
  congrFun (shiftZ_def j) n

/-- Shifted index identity `shiftZ (j + 1) n = shiftZ j (n + 1)`. -/
theorem shiftZ_add_one (j : ℤ) (n : ℕ) : shiftZ (j + 1) n = shiftZ j (n + 1) := by
  rw [shiftZ_eq, shiftZ_eq]
  push_cast
  ring

/-- A decreasing shape-invariant hierarchy of linear Hamiltonians `H j` on a family of complex
vector spaces `V j` with ladder operators `Bp j : V j → V (j + 1)` (representing `B_{j+1}^+`)
and `Bm j : V (j + 1) → V j` (representing `B_{j+1}^-`), factorization parameters `lam : ℤ → ℝ`,
and double factorization `H (j + 1) = B_{j+1}^+ B_{j+1}^- - λ_{j+1}` and
`H j = B_{j+1}^- B_{j+1}^+ - λ_{j+1}`. -/
structure DecreasingHierarchy (V : ℤ → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] where
  /-- Scalar Hamiltonians indexed by `j : ℤ`. -/
  H : (j : ℤ) → V j →ₗ[ℂ] V j
  /-- Raising factorization operators `B_{j+1}^+ : V j →ₗ[ℂ] V (j + 1)`. -/
  Bp : (j : ℤ) → V j →ₗ[ℂ] V (j + 1)
  /-- Lowering factorization operators `B_{j+1}^- : V (j + 1) →ₗ[ℂ] V j`. -/
  Bm : (j : ℤ) → V (j + 1) →ₗ[ℂ] V j
  /-- Real factorization parameters `λ j`. -/
  lam : ℤ → ℝ
  /-- Right factorization `H (j + 1) = Bp j ∘ₗ Bm j - (lam (j + 1) : ℂ) • id`. -/
  factor_right : ∀ j, H (j + 1) = Bp j ∘ₗ Bm j - (lam (j + 1) : ℂ) • LinearMap.id
  /-- Left factorization `H j = Bm j ∘ₗ Bp j - (lam (j + 1) : ℂ) • id`. -/
  factor_left : ∀ j, H j = Bm j ∘ₗ Bp j - (lam (j + 1) : ℂ) • LinearMap.id

section HierarchyTheory

variable {V : ℤ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

/-- Product `Bp j ∘ₗ Bm j = H (j + 1) + λ_{j+1} • id`. -/
theorem Bp_comp_Bm (h : DecreasingHierarchy V) (j : ℤ) :
    h.Bp j ∘ₗ h.Bm j = h.H (j + 1) + (h.lam (j + 1) : ℂ) • LinearMap.id :=
  eq_add_of_sub_eq (h.factor_right j).symm

/-- Product `Bm j ∘ₗ Bp j = H j + λ_{j+1} • id`. -/
theorem Bm_comp_Bp (h : DecreasingHierarchy V) (j : ℤ) :
    h.Bm j ∘ₗ h.Bp j = h.H j + (h.lam (j + 1) : ℂ) • LinearMap.id :=
  eq_add_of_sub_eq (h.factor_left j).symm

/-- Scalar intertwining relation `H (j + 1) ∘ₗ Bp j = Bp j ∘ₗ H j`. -/
theorem intertwine_Bp (h : DecreasingHierarchy V) (j : ℤ) :
    h.H (j + 1) ∘ₗ h.Bp j = h.Bp j ∘ₗ h.H j := by
  rw [h.factor_right j, h.factor_left j]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.id_comp, LinearMap.comp_id, LinearMap.comp_assoc]

/-- Scalar intertwining relation `Bm j ∘ₗ H (j + 1) = H j ∘ₗ Bm j`. -/
theorem intertwine_Bm (h : DecreasingHierarchy V) (j : ℤ) :
    h.Bm j ∘ₗ h.H (j + 1) = h.H j ∘ₗ h.Bm j := by
  rw [h.factor_right j, h.factor_left j]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.id_comp, LinearMap.comp_id, LinearMap.comp_assoc]

/-! ### 2. Ladder Bound States and Algebraic Action -/

/-- Ladder eigenstate starting from the ground state `ψ₀ j` at level `j` and ascending `n` steps
to `V (shiftZ j n)`, normalized by `√(λ_{j+m+1} - λ_j)` at each step when positive. -/
noncomputable def decEigenstate (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k) (j : ℤ) :
    (n : ℕ) → V (shiftZ j n)
  | 0 => ψ₀ j
  | n + 1 =>
    if 0 < h.lam (shiftZ j n + 1) - h.lam j then
      ((Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j))⁻¹ : ℂ) •
        h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)
    else 0

/-- Defining recurrence for `decEigenstate`. -/
theorem decEigenstate_def (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k) (j : ℤ) (n : ℕ) :
    decEigenstate h ψ₀ j n = match n with
      | 0 => ψ₀ j
      | m + 1 =>
        if 0 < h.lam (shiftZ j m + 1) - h.lam j then
          ((Real.sqrt (h.lam (shiftZ j m + 1) - h.lam j))⁻¹ : ℂ) •
            h.Bp (shiftZ j m) (decEigenstate h ψ₀ j m)
        else 0 := by
  cases n
  · exact decEigenstate.eq_1 h ψ₀ j
  · exact decEigenstate.eq_2 h ψ₀ j _

@[simp]
theorem decEigenstate_zero (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k) (j : ℤ) :
    decEigenstate h ψ₀ j 0 = ψ₀ j :=
  decEigenstate.eq_1 h ψ₀ j

@[simp]
theorem decEigenstate_succ (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k) (j : ℤ) (n : ℕ) :
    decEigenstate h ψ₀ j (n + 1) =
      if 0 < h.lam (shiftZ j n + 1) - h.lam j then
        ((Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j))⁻¹ : ℂ) •
          h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)
      else 0 :=
  decEigenstate.eq_2 h ψ₀ j n

/-- Step formula for `decEigenstate` under positive spectral gap `0 < λ_{j+n+1} - λ_j`. -/
theorem decEigenstate_succ_of_pos (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) :
    decEigenstate h ψ₀ j (n + 1) =
      ((Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j))⁻¹ : ℂ) •
        h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n) := by
  rw [decEigenstate_succ]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hpos hnot

/-- Annihilation `B_{j+1}^- ψ₀(j+1) = 0` implies the ground-state eigenvalue
`H (j + 1) (ψ₀ (j + 1)) = -λ_{j+1} • ψ₀ (j + 1)`. -/
theorem H_ground_of_Bm_ann (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ}
    (hann : h.Bm j (ψ₀ (j + 1)) = 0) :
    h.H (j + 1) (ψ₀ (j + 1)) = -(h.lam (j + 1) : ℂ) • ψ₀ (j + 1) := by
  rw [h.factor_right j]
  simp [hann, neg_smul]

/-- Eigenvalue equation `H (shiftZ j n) (decEigenstate h ψ₀ j n) = -λ_j • decEigenstate`. -/
theorem H_decEigenstate (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j) (n : ℕ) :
    h.H (shiftZ j n) (decEigenstate h ψ₀ j n) = -(h.lam j : ℂ) • decEigenstate h ψ₀ j n := by
  induction n with
  | zero => exact hground
  | succ n ih =>
      rw [decEigenstate_succ]
      split_ifs with hpos
      · have hint := LinearMap.congr_fun (intertwine_Bp h (shiftZ j n))
          (decEigenstate h ψ₀ j n)
        simp only [LinearMap.comp_apply] at hint
        rw [map_smul, hint, ih, map_smul, smul_comm]
      · rw [map_zero, smul_zero]

/-- Raising operator action `Bp (shiftZ j n)` on `decEigenstate h ψ₀ j n`. -/
theorem Bp_decEigenstate (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) :
    h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n) =
      (Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℂ) •
        decEigenstate h ψ₀ j (n + 1) := by
  rw [decEigenstate_succ_of_pos h ψ₀ hpos, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one,
    one_smul]

/-- Lowering operator action `Bm (shiftZ j n)` on `decEigenstate h ψ₀ j (n + 1)`. -/
theorem Bm_decEigenstate (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) :
    h.Bm (shiftZ j n) (decEigenstate h ψ₀ j (n + 1)) =
      (Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℂ) • decEigenstate h ψ₀ j n := by
  let S : ℝ := Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
  have hSpos : 0 < S := Real.sqrt_pos.mpr hpos
  have hSsq : S ^ 2 = h.lam (shiftZ j n + 1) - h.lam j := Real.sq_sqrt hpos.le
  have hBmBp : h.Bm (shiftZ j n) (h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)) =
      ((S ^ 2 : ℝ) : ℂ) • decEigenstate h ψ₀ j n := by
    have hcomp := LinearMap.congr_fun (Bm_comp_Bp h (shiftZ j n)) (decEigenstate h ψ₀ j n)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hcomp
    rw [hcomp, H_decEigenstate h hground n, ← add_smul, hSsq]
    congr 1
    push_cast
    ring
  rw [decEigenstate_succ_of_pos h ψ₀ hpos, map_smul, hBmBp, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 1
  exact congrArg Complex.ofReal (by change S⁻¹ * S ^ 2 = S; field_simp [hSpos.ne'])

private lemma H_cast_apply (h : DecreasingHierarchy V) {k₁ k₂ : ℤ} (heq : k₁ = k₂)
    (u : V k₁) : h.H k₂ (heq ▸ u) = heq ▸ h.H k₁ u := by
  subst heq; rfl

private lemma smul_cast_apply {k₁ k₂ : ℤ} (heq : k₁ = k₂) (c : ℂ) (u : V k₁) :
    heq ▸ (c • u) = c • (heq ▸ u) := by
  subst heq; rfl

/-! ### 3. Decreasing gJC Hamiltonian, Excitation Symmetry, and Dressed Spectrum -/

/-- The decreasing generalized Jaynes–Cummings Hamiltonian `ℋ_{j+1}(δ, β)` acting on
`V j × V (j + 1)`. -/
def decGJCHam (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.H j + (δ : ℂ) • LinearMap.id) ((β : ℂ) • h.Bm j)
    ((β : ℂ) • h.Bp j) (h.H (j + 1) - (δ : ℂ) • LinearMap.id)

/-- Defining equality for `decGJCHam`. -/
theorem decGJCHam_def (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decGJCHam h j δ β =
      blockOp (h.H j + (δ : ℂ) • LinearMap.id) ((β : ℂ) • h.Bm j)
        ((β : ℂ) • h.Bp j) (h.H (j + 1) - (δ : ℂ) • LinearMap.id) := by
  exact decGJCHam.eq_1 h j δ β

@[simp]
theorem decGJCHam_apply (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V j) (v : V (j + 1)) :
    decGJCHam h j δ β (u, v) =
      (h.H j u + (δ : ℂ) • u + (β : ℂ) • h.Bm j v,
       (β : ℂ) • h.Bp j u + (h.H (j + 1) v - (δ : ℂ) • v)) := by
  rw [decGJCHam_def, blockOp_apply]; rfl

/-- The diagonal excitation-number symmetry operator `𝒩_{j+1} = diag(H j, H (j + 1))`. -/
def decExcitationNum (h : DecreasingHierarchy V) (j : ℤ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.H j) 0 0 (h.H (j + 1))

/-- Defining equality for `decExcitationNum`. -/
theorem decExcitationNum_def (h : DecreasingHierarchy V) (j : ℤ) :
    decExcitationNum h j = blockOp (h.H j) 0 0 (h.H (j + 1)) := by
  exact decExcitationNum.eq_1 h j

@[simp]
theorem decExcitationNum_apply (h : DecreasingHierarchy V) (j : ℤ)
    (u : V j) (v : V (j + 1)) :
    decExcitationNum h j (u, v) = (h.H j u, h.H (j + 1) v) := by
  rw [decExcitationNum_def, blockOp_apply]; simp

/-- Commutativity `[𝒩_{j+1}, ℋ_{j+1}] = 0` between the excitation-number operator and the
decreasing gJC Hamiltonian. -/
theorem commute_decExcitationNum_decGJCHam (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decExcitationNum h j ∘ₗ decGJCHam h j δ β =
      decGJCHam h j δ β ∘ₗ decExcitationNum h j := by
  rw [decExcitationNum_def, decGJCHam_def, blockOp_comp, blockOp_comp]
  refine blockOp_ext ?_ ?_ ?_ ?_
  · simp [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp, intertwine_Bm]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp, intertwine_Bp]
  · simp [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp]

/-- Action of `decGJCHam h (shiftZ j n) δ β` on the two-state excitation subspace spanned by
`(decEigenstate h ψ₀ j n, decEigenstate h ψ₀ j (n + 1))`. -/
theorem decGJCHam_twoStateMap_apply (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β : ℝ) (c : Fin 2 → ℂ) :
    decGJCHam h (shiftZ j n) δ β
        (twoStateMap (decEigenstate h ψ₀ j n) (decEigenstate h ψ₀ j (n + 1)) c) =
      twoStateMap (decEigenstate h ψ₀ j n) (decEigenstate h ψ₀ j (n + 1))
        (twoStateMatrix (-h.lam j) δ
          (β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)) *ᵥ c) := by
  have hu := H_decEigenstate h hground n
  have hv := H_decEigenstate h hground (n + 1)
  have hBp := Bp_decEigenstate h ψ₀ hpos
  have hBm := Bm_decEigenstate h hground hpos
  rw [twoStateMap_apply, twoStateMap_apply, decGJCHam_apply]
  simp only [map_smul, hu, hv, hBp, hBm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    twoStateMatrix_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  apply Prod.ext <;>
    · simp only [smul_smul]
      push_cast
      module

/-- Linear-map intertwining of `decGJCHam` on the two-state excitation subspace via
`twoStateMap` and `twoStateMatrix`. -/
theorem decGJCHam_twoStateMap (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β : ℝ) :
    decGJCHam h (shiftZ j n) δ β ∘ₗ
        twoStateMap (decEigenstate h ψ₀ j n) (decEigenstate h ψ₀ j (n + 1)) =
      twoStateMap (decEigenstate h ψ₀ j n) (decEigenstate h ψ₀ j (n + 1)) ∘ₗ
        (twoStateMatrix (-h.lam j) δ
          (β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j))).mulVecLin := by
  apply LinearMap.ext
  intro c
  exact decGJCHam_twoStateMap_apply h hground hpos δ β c

/-- Dressed energy eigenvalue `-λ_{k_ground} + sgn * √(δ² + β² (λ_ℓ - λ_{k_ground}))`. -/
noncomputable def decDressedEnergy (h : DecreasingHierarchy V) (ℓ k_ground : ℤ)
    (δ β sgn : ℝ) : ℝ :=
  -h.lam k_ground + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam k_ground))

/-- Defining equality for `decDressedEnergy`. -/
theorem decDressedEnergy_def (h : DecreasingHierarchy V) (ℓ k_ground : ℤ) (δ β sgn : ℝ) :
    decDressedEnergy h ℓ k_ground δ β sgn =
      -h.lam k_ground + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam k_ground)) := by
  exact decDressedEnergy.eq_1 h ℓ k_ground δ β sgn

/-- Dressed eigenstate `((δ + sgn R) • ψ_{j+n}^n, β √(λ_{j+n+1} - λ_j) • ψ_{j+n+1}^{n+1})`
of `decGJCHam h (shiftZ j n) δ β`. -/
noncomputable def decDressedState (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) : V (shiftZ j n) × V (shiftZ j n + 1) :=
  let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
  let S := Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
  (((δ + sgn * R : ℝ) : ℂ) • decEigenstate h ψ₀ j n,
    ((β * S : ℝ) : ℂ) • decEigenstate h ψ₀ j (n + 1))

/-- Defining equality for `decDressedState`. -/
theorem decDressedState_def (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) :
    decDressedState h ψ₀ j n δ β sgn =
      (((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j)) : ℝ) : ℂ) •
          decEigenstate h ψ₀ j n,
        ((β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℝ) : ℂ) •
          decEigenstate h ψ₀ j (n + 1)) := by
  exact decDressedState.eq_1 h ψ₀ j n δ β sgn

@[simp]
theorem decDressedState_fst (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) :
    (decDressedState h ψ₀ j n δ β sgn).1 =
      ((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j)) : ℝ) : ℂ) •
        decEigenstate h ψ₀ j n := by
  rw [decDressedState_def]

@[simp]
theorem decDressedState_snd (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) :
    (decDressedState h ψ₀ j n δ β sgn).2 =
      ((β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℝ) : ℂ) •
        decEigenstate h ψ₀ j (n + 1) := by
  rw [decDressedState_def]

/-- Eigenvalue equation for the dressed state `decDressedState` under `decGJCHam`. -/
theorem decGJCHam_decDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    decGJCHam h (shiftZ j n) δ β (decDressedState h ψ₀ j n δ β sgn) =
      (decDressedEnergy h (shiftZ j n + 1) j δ β sgn : ℂ) •
        decDressedState h ψ₀ j n δ β sgn := by
  let R : ℝ := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
  let S : ℝ := Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
  have hSsq : S ^ 2 = h.lam (shiftZ j n + 1) - h.lam j := Real.sq_sqrt hpos.le
  have hRnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j) := by positivity
  have hRsq : R ^ 2 = δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j) :=
    Real.sq_sqrt hRnonneg
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let c : Fin 2 → ℂ := ![((δ + sgn * R : ℝ) : ℂ), ((β * S : ℝ) : ℂ)]
  have hvec : decDressedState h ψ₀ j n δ β sgn =
      twoStateMap (decEigenstate h ψ₀ j n) (decEigenstate h ψ₀ j (n + 1)) c := by
    rw [decDressedState_def, twoStateMap_apply]
    rfl
  rw [hvec, decGJCHam_twoStateMap_apply h hground hpos δ β c, decDressedEnergy_def, ← map_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp only [c, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, twoStateMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  · have hid : (-h.lam j + δ) * (δ + sgn * R) + β * S * (β * S) =
        (-h.lam j + sgn * R) * (δ + sgn * R) := by
      have h1 : β * S * (β * S) = β ^ 2 * S ^ 2 := by ring
      rw [h1, hSsq]
      linear_combination -hRsq - R ^ 2 * hsgn2
    exact_mod_cast hid
  · have hid : β * S * (δ + sgn * R) + (-h.lam j - δ) * (β * S) =
        (-h.lam j + sgn * R) * (β * S) := by ring
    exact_mod_cast hid

/-- The dressed state `decDressedState` is an eigenvector of `decExcitationNum` with
eigenvalue `-h.lam j`. -/
theorem decExcitationNum_decDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k}
    {j : ℤ} {n : ℕ} (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j) (δ β sgn : ℝ) :
    decExcitationNum h (shiftZ j n) (decDressedState h ψ₀ j n δ β sgn) =
      ((-h.lam j : ℝ) : ℂ) • decDressedState h ψ₀ j n δ β sgn := by
  rw [decDressedState_def, decExcitationNum_apply, map_smul, map_smul,
    H_decEigenstate h hground n, H_decEigenstate h hground (n + 1)]
  rw [Prod.smul_mk]
  apply Prod.ext
  · simp only [smul_smul]; congr 1; push_cast; ring
  · simp only [smul_smul]; congr 1; push_cast; ring

/-- Ground state `(0, ψ₀ (j + 1))` of `decGJCHam h j δ β` with eigenvalue `-λ_{j+1} - δ`. -/
theorem decGJCHam_groundState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ}
    (hann : h.Bm j (ψ₀ (j + 1)) = 0) (δ β : ℝ) :
    decGJCHam h j δ β (0, ψ₀ (j + 1)) =
      ((-h.lam (j + 1) - δ : ℝ) : ℂ) • (0, ψ₀ (j + 1)) := by
  have hg := H_ground_of_Bm_ann h hann
  rw [decGJCHam_apply, map_zero, smul_zero, zero_add, hann, smul_zero, add_zero, map_zero,
    smul_zero, zero_add, hg, Prod.smul_mk]
  apply Prod.ext
  · simp
  · push_cast; module

/-- Ground state `(0, ψ₀ (j + 1))` is an eigenvector of `decExcitationNum h j` with eigenvalue
`-λ_{j+1}`. -/
theorem decExcitationNum_groundState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ}
    (hann : h.Bm j (ψ₀ (j + 1)) = 0) :
    decExcitationNum h j (0, ψ₀ (j + 1)) =
      ((-h.lam (j + 1) : ℝ) : ℂ) • (0, ψ₀ (j + 1)) := by
  rw [decExcitationNum_apply, map_zero, H_ground_of_Bm_ann h hann]
  apply Prod.ext <;> simp

/-! ### 4. Option 1: Matrix Intertwining and Partner Hierarchy -/

/-- Partner detuning `δ_{ℓ+k} = √(δ² + β² (λ_ℓ - λ_{ℓ+k}))` for the `k`-th SUSY partner. -/
noncomputable def decPartnerDetuning (h : DecreasingHierarchy V) (ℓ : ℤ) (δ β : ℝ)
    (k : ℤ) : ℝ :=
  Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)))

/-- Defining equality for `decPartnerDetuning`. -/
theorem decPartnerDetuning_def (h : DecreasingHierarchy V) (ℓ : ℤ) (δ β : ℝ) (k : ℤ) :
    decPartnerDetuning h ℓ δ β k =
      Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k))) := by
  exact decPartnerDetuning.eq_1 h ℓ δ β k

/-- At `k = 0`, `decPartnerDetuning` equals `|δ|`. -/
@[simp]
theorem decPartnerDetuning_zero (h : DecreasingHierarchy V) (ℓ : ℤ) (δ β : ℝ) :
    decPartnerDetuning h ℓ δ β 0 = |δ| := by
  simp [decPartnerDetuning_def, Real.sqrt_sq_eq_abs]

/-- At `k = 0` and `0 ≤ δ`, `decPartnerDetuning` recovers `δ`. -/
theorem decPartnerDetuning_zero_of_nonneg (h : DecreasingHierarchy V) (ℓ : ℤ) {δ : ℝ}
    (hδ : 0 ≤ δ) (β : ℝ) : decPartnerDetuning h ℓ δ β 0 = δ := by
  rw [decPartnerDetuning_zero, abs_of_nonneg hδ]

/-- Squared partner detuning identity when the radicand is nonnegative. -/
theorem decPartnerDetuning_sq (h : DecreasingHierarchy V) (ℓ : ℤ) (δ β : ℝ) (k : ℤ)
    (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k))) :
    decPartnerDetuning h ℓ δ β k ^ 2 = δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)) := by
  rw [decPartnerDetuning_def, Real.sq_sqrt hnonneg]

/-- Cocycle addition law for `decPartnerDetuning`. -/
theorem decPartnerDetuning_add (h : DecreasingHierarchy V) (ℓ : ℤ) (δ β : ℝ) (k₁ k₂ : ℤ)
    (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k₁))) :
    decPartnerDetuning h (ℓ + k₁) (decPartnerDetuning h ℓ δ β k₁) β k₂ =
      decPartnerDetuning h ℓ δ β (k₁ + k₂) := by
  rw [decPartnerDetuning_def, decPartnerDetuning_sq h ℓ δ β k₁ hnonneg, decPartnerDetuning_def,
    add_assoc ℓ k₁ k₂]
  congr 1
  ring

/-- Off-diagonal coupling constant `K_{j+2} = (δ_{j+2} - δ) / β` in the matrix intertwiner. -/
noncomputable def decIntertwineK (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) : ℝ :=
  (decPartnerDetuning h (j + 1) δ β 1 - δ) / β

/-- Defining equality for `decIntertwineK`. -/
theorem decIntertwineK_def (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decIntertwineK h j δ β = (decPartnerDetuning h (j + 1) δ β 1 - δ) / β := by
  exact decIntertwineK.eq_1 h j δ β

/-- Raising matrix intertwiner `ℬ_{j+2}^+ : V j × V (j + 1) →ₗ[ℂ] V (j + 1) × V (j + 2)`. -/
noncomputable def decMatrixBp (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V (j + 1) × V (j + 1 + 1)) :=
  blockOp (h.Bp j) ((decIntertwineK h j δ β : ℂ) • LinearMap.id) 0 (h.Bp (j + 1))

/-- Defining equality for `decMatrixBp`. -/
theorem decMatrixBp_def (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decMatrixBp h j δ β =
      blockOp (h.Bp j) ((decIntertwineK h j δ β : ℂ) • LinearMap.id) 0 (h.Bp (j + 1)) := by
  exact decMatrixBp.eq_1 h j δ β

@[simp]
theorem decMatrixBp_apply (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V j) (v : V (j + 1)) :
    decMatrixBp h j δ β (u, v) =
      (h.Bp j u + (decIntertwineK h j δ β : ℂ) • v, h.Bp (j + 1) v) := by
  rw [decMatrixBp_def, blockOp_apply]; simp

/-- Lowering matrix intertwiner `ℬ_{j+2}^- : V (j + 1) × V (j + 2) →ₗ[ℂ] V j × V (j + 1)`. -/
noncomputable def decMatrixBm (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V (j + 1) × V (j + 1 + 1)) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.Bm j) 0 ((decIntertwineK h j δ β : ℂ) • LinearMap.id) (h.Bm (j + 1))

/-- Defining equality for `decMatrixBm`. -/
theorem decMatrixBm_def (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decMatrixBm h j δ β =
      blockOp (h.Bm j) 0 ((decIntertwineK h j δ β : ℂ) • LinearMap.id) (h.Bm (j + 1)) := by
  exact decMatrixBm.eq_1 h j δ β

@[simp]
theorem decMatrixBm_apply (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V (j + 1)) (v : V (j + 1 + 1)) :
    decMatrixBm h j δ β (u, v) =
      (h.Bm j u, (decIntertwineK h j δ β : ℂ) • u + h.Bm (j + 1) v) := by
  rw [decMatrixBm_def, blockOp_apply]; simp

private lemma partner_K_identities (h : DecreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 2))) :
    let δ' := decPartnerDetuning h (j + 1) δ β 1
    let K := decIntertwineK h j δ β
    δ + β * K = δ' ∧
      K * δ' + β * h.lam (j + 2) = β * h.lam (j + 1) - K * δ := by
  intro δ' K
  have hnonneg' : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 1 + 1)) := by
    rwa [show j + 1 + 1 = j + 2 by ring]
  have hsq : δ' ^ 2 = δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 2)) := by
    dsimp [δ']
    rw [decPartnerDetuning_sq h (j + 1) δ β 1 hnonneg', show j + 1 + 1 = j + 2 by ring]
  have hK : K = (δ' - δ) / β := decIntertwineK_def h j δ β
  refine ⟨?_, ?_⟩
  · rw [hK]; field_simp [hβ]; ring
  · rw [hK]; field_simp [hβ]; linear_combination hsq

/-- Matrix intertwining `ℋ_{j+2}(δ', β) ∘ₗ ℬ_{j+2}^+ = ℬ_{j+2}^+ ∘ₗ ℋ_{j+1}(δ, β)`. -/
theorem decGJCHam_comp_decMatrixBp (h : DecreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 2))) :
    decGJCHam h (j + 1) (decPartnerDetuning h (j + 1) δ β 1) β ∘ₗ decMatrixBp h j δ β =
      decMatrixBp h j δ β ∘ₗ decGJCHam h j δ β := by
  obtain ⟨hδ, htop⟩ := partner_K_identities h j hβ hnonneg
  rw [decGJCHam_def, decGJCHam_def, decMatrixBp_def, blockOp_comp, blockOp_comp]
  set δ' := decPartnerDetuning h (j + 1) δ β 1
  set K := decIntertwineK h j δ β
  have hδc : (δ' : ℂ) = (δ : ℂ) + (β : ℂ) * (K : ℂ) := by exact_mod_cast hδ.symm
  have hc : (K : ℂ) * (δ' : ℂ) + (β : ℂ) * (h.lam (j + 1 + 1) : ℂ) =
      (β : ℂ) * (h.lam (j + 1) : ℂ) - (K : ℂ) * (δ : ℂ) := by
    rw [show j + 1 + 1 = j + 2 by ring]
    exact_mod_cast htop
  refine blockOp_ext ?_ ?_ ?_ ?_
  · apply LinearMap.ext; intro u
    have hi := LinearMap.congr_fun (intertwine_Bp h j) u
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, map_zero, add_zero, LinearMap.zero_apply,
      smul_smul] at hi ⊢
    rw [hi, hδc]
    module
  · apply LinearMap.ext; intro v
    have hL := LinearMap.congr_fun (Bm_comp_Bp h (j + 1)) v
    have hR := LinearMap.congr_fun (Bp_comp_Bm h j) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hL hR ⊢
    rw [hL, hR]
    simp only [smul_add, smul_sub, smul_smul]
    have hsum : ((K : ℂ) * (δ' : ℂ)) • v + ((β : ℂ) * (h.lam (j + 1 + 1) : ℂ)) • v =
        ((β : ℂ) * (h.lam (j + 1) : ℂ)) • v - ((K : ℂ) * (δ : ℂ)) • v := by
      rw [← add_smul, hc, sub_smul]
    calc
      (K : ℂ) • h.H (j + 1) v + ((K : ℂ) * (δ' : ℂ)) • v +
          ((β : ℂ) • h.H (j + 1) v + ((β : ℂ) * (h.lam (j + 1 + 1) : ℂ)) • v)
        = ((K : ℂ) • h.H (j + 1) v + (β : ℂ) • h.H (j + 1) v) +
            (((K : ℂ) * (δ' : ℂ)) • v + ((β : ℂ) * (h.lam (j + 1 + 1) : ℂ)) • v) := by abel
      _ = ((K : ℂ) • h.H (j + 1) v + (β : ℂ) • h.H (j + 1) v) +
            (((β : ℂ) * (h.lam (j + 1) : ℂ)) • v - ((K : ℂ) * (δ : ℂ)) • v) := by rw [hsum]
      _ = (β : ℂ) • h.H (j + 1) v + ((β : ℂ) * (h.lam (j + 1) : ℂ)) • v +
            ((K : ℂ) • h.H (j + 1) v - ((K : ℂ) * (δ : ℂ)) • v) := by abel
  · simp [LinearMap.comp_smul, LinearMap.smul_comp]
  · apply LinearMap.ext; intro v
    have hi := LinearMap.congr_fun (intertwine_Bp h (j + 1)) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, smul_zero, zero_add,
      LinearMap.zero_apply, smul_smul] at hi ⊢
    rw [hi, hδc]
    module

/-- Matrix intertwining `ℬ_{j+2}^- ∘ₗ ℋ_{j+2}(δ', β) = ℋ_{j+1}(δ, β) ∘ₗ ℬ_{j+2}^-`. -/
theorem decMatrixBm_comp_decGJCHam (h : DecreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 2))) :
    decMatrixBm h j δ β ∘ₗ decGJCHam h (j + 1) (decPartnerDetuning h (j + 1) δ β 1) β =
      decGJCHam h j δ β ∘ₗ decMatrixBm h j δ β := by
  obtain ⟨hδ, htop⟩ := partner_K_identities h j hβ hnonneg
  rw [decGJCHam_def, decGJCHam_def, decMatrixBm_def, blockOp_comp, blockOp_comp]
  set δ' := decPartnerDetuning h (j + 1) δ β 1
  set K := decIntertwineK h j δ β
  have hδc : (δ' : ℂ) = (δ : ℂ) + (β : ℂ) * (K : ℂ) := by exact_mod_cast hδ.symm
  have hc : (K : ℂ) * (δ' : ℂ) + (β : ℂ) * (h.lam (j + 1 + 1) : ℂ) =
      (β : ℂ) * (h.lam (j + 1) : ℂ) - (K : ℂ) * (δ : ℂ) := by
    rw [show j + 1 + 1 = j + 2 by ring]
    exact_mod_cast htop
  refine blockOp_ext ?_ ?_ ?_ ?_
  · apply LinearMap.ext; intro u
    have hi := LinearMap.congr_fun (intertwine_Bm h j) u
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, smul_zero, add_zero, LinearMap.zero_apply,
      smul_smul] at hi ⊢
    rw [hi, hδc]
    module
  · simp [LinearMap.comp_smul, LinearMap.smul_comp]
  · apply LinearMap.ext; intro u
    have hL := LinearMap.congr_fun (Bm_comp_Bp h (j + 1)) u
    have hR := LinearMap.congr_fun (Bp_comp_Bm h j) u
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hL hR ⊢
    rw [hL, hR]
    simp only [smul_add, smul_sub, smul_smul]
    have hsum : ((K : ℂ) * (δ' : ℂ)) • u + ((β : ℂ) * (h.lam (j + 1 + 1) : ℂ)) • u =
        ((β : ℂ) * (h.lam (j + 1) : ℂ)) • u - ((K : ℂ) * (δ : ℂ)) • u := by
      rw [← add_smul, hc, sub_smul]
    calc
      (K : ℂ) • h.H (j + 1) u + ((K : ℂ) * (δ' : ℂ)) • u +
          ((β : ℂ) • h.H (j + 1) u + ((β : ℂ) * (h.lam (j + 1 + 1) : ℂ)) • u)
        = ((K : ℂ) • h.H (j + 1) u + (β : ℂ) • h.H (j + 1) u) +
            (((K : ℂ) * (δ' : ℂ)) • u + ((β : ℂ) * (h.lam (j + 1 + 1) : ℂ)) • u) := by abel
      _ = ((K : ℂ) • h.H (j + 1) u + (β : ℂ) • h.H (j + 1) u) +
            (((β : ℂ) * (h.lam (j + 1) : ℂ)) • u - ((K : ℂ) * (δ : ℂ)) • u) := by rw [hsum]
      _ = (β : ℂ) • h.H (j + 1) u + ((β : ℂ) * (h.lam (j + 1) : ℂ)) • u +
            ((K : ℂ) • h.H (j + 1) u - ((K : ℂ) * (δ : ℂ)) • u) := by abel
  · apply LinearMap.ext; intro v
    have hi := LinearMap.congr_fun (intertwine_Bm h (j + 1)) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, map_zero, zero_add,
      LinearMap.zero_apply, smul_smul] at hi ⊢
    rw [hi, hδc]
    module

/-- The `k`-th SUSY partner Hamiltonian `ℋ̃_{j+1}^{(k)} = ℋ_{j+k+1}(δ_{j+k+1}, β)`. -/
noncomputable def decPartnerHam (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (k : ℤ) : (V (j + k) × V (j + k + 1)) →ₗ[ℂ] (V (j + k) × V (j + k + 1)) :=
  decGJCHam h (j + k) (decPartnerDetuning h (j + 1) δ β k) β

/-- Defining equality for `decPartnerHam`. -/
theorem decPartnerHam_def (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℤ) :
    decPartnerHam h j δ β k =
      decGJCHam h (j + k) (decPartnerDetuning h (j + 1) δ β k) β := by
  exact decPartnerHam.eq_1 h j δ β k

@[simp]
theorem decPartnerHam_apply (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℤ)
    (u : V (j + k)) (v : V (j + k + 1)) :
    decPartnerHam h j δ β k (u, v) =
      decGJCHam h (j + k) (decPartnerDetuning h (j + 1) δ β k) β (u, v) := by
  rw [decPartnerHam_def]

/-- First-partner dressed energy identity: replacing `(j + 1, δ)` by `(j + k + 1, δ_{j+k+1})`
leaves the dressed energy formula invariant whenever the partner detuning radicand is
nonnegative. -/
theorem decDressedEnergy_partner_eq (h : DecreasingHierarchy V) (j m : ℤ) (δ β sgn : ℝ)
    (k : ℤ) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + k + 1))) :
    decDressedEnergy h (j + k + 1) m (decPartnerDetuning h (j + 1) δ β k) β sgn =
      decDressedEnergy h (j + 1) m δ β sgn := by
  have hnonneg' : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 1 + k)) := by
    rwa [show j + 1 + k = j + k + 1 by ring]
  rw [decDressedEnergy_def, decDressedEnergy_def,
    decPartnerDetuning_sq h (j + 1) δ β k hnonneg', show j + 1 + k = j + k + 1 by ring]
  congr 3
  ring

/-- Isospectral transfer along `decMatrixBp`: every eigenvector of `decGJCHam h j δ β` maps to
an eigenvector of the `1`-partner `decPartnerHam h j δ β 1` with the same eigenvalue. -/
theorem decPartnerHam_isospectral_Bp (h : DecreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 2)))
    {x : V j × V (j + 1)} {E : ℂ} (hx : decGJCHam h j δ β x = E • x) :
    decPartnerHam h j δ β 1 (decMatrixBp h j δ β x) = E • decMatrixBp h j δ β x := by
  rw [decPartnerHam_def]
  have hc := LinearMap.congr_fun (decGJCHam_comp_decMatrixBp h j hβ hnonneg) x
  simp only [LinearMap.comp_apply] at hc
  rw [hc, hx, map_smul]

/-- Isospectral transfer along `decMatrixBm`: every eigenvector of `decPartnerHam h j δ β 1`
maps back to an eigenvector of `decGJCHam h j δ β` with the same eigenvalue. -/
theorem decPartnerHam_isospectral_Bm (h : DecreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + 2)))
    {y : V (j + 1) × V (j + 1 + 1)} {E : ℂ}
    (hy : decPartnerHam h j δ β 1 y = E • y) :
    decGJCHam h j δ β (decMatrixBm h j δ β y) = E • decMatrixBm h j δ β y := by
  rw [decPartnerHam_def] at hy
  have hc := LinearMap.congr_fun (decMatrixBm_comp_decGJCHam h j hβ hnonneg) y
  simp only [LinearMap.comp_apply] at hc
  rw [← hc, hy, map_smul]

/-- Dressed eigenstate of the `k`-partner Hamiltonian at level `shiftZ m n' = j + k`, matching
the dressed energy `decDressedEnergy h (j + 1) m δ β sgn` of the initial hierarchy. -/
theorem decPartnerHam_decDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ l, V l}
    {j m k : ℤ} {n' : ℕ} {δ β : ℝ} (hshift : shiftZ m n' = j + k)
    (hground : h.H m (ψ₀ m) = -(h.lam m : ℂ) • ψ₀ m)
    (hpos : 0 < h.lam (shiftZ m n' + 1) - h.lam m)
    (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam (j + k + 1)))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    decGJCHam h (shiftZ m n') (decPartnerDetuning h (j + 1) δ β k) β
        (decDressedState h ψ₀ m n' (decPartnerDetuning h (j + 1) δ β k) β sgn) =
      (decDressedEnergy h (j + 1) m δ β sgn : ℂ) •
        decDressedState h ψ₀ m n' (decPartnerDetuning h (j + 1) δ β k) β sgn := by
  rw [decGJCHam_decDressedState h hground hpos _ β sgn hsgn]
  congr 2
  rw [hshift]
  exact decDressedEnergy_partner_eq h j m δ β sgn k hnonneg

/-- At `k = 0`, the partner dressed energy coincides with the original dressed energy for all
`δ : ℝ` (including negative `δ`). -/
theorem decPartnerDetuning_zero_dressedEnergy (h : DecreasingHierarchy V) (j m : ℤ)
    (δ β sgn : ℝ) :
    decDressedEnergy h (j + 1) m (decPartnerDetuning h (j + 1) δ β 0) β sgn =
      decDressedEnergy h (j + 1) m δ β sgn := by
  rw [decDressedEnergy_def, decDressedEnergy_def, decPartnerDetuning_zero, sq_abs]

/-- Radicand nonnegativity equivalence for `decPartnerDetuning`. -/
theorem decPartnerDetuning_radicand_nonneg_iff (h : DecreasingHierarchy V) (ℓ : ℤ)
    (δ β : ℝ) (k : ℤ) :
    0 ≤ δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)) ↔
      β ^ 2 * (h.lam (ℓ + k) - h.lam ℓ) ≤ δ ^ 2 := by
  constructor <;> intro hk <;> linarith

/-- In the resonant case `δ = 0` with `β ≠ 0`, whenever `h.lam ℓ < h.lam (ℓ + k)` (as holds
for `k > 0` in a strictly increasing `λ` sequence), no real partner detuning satisfies the
defining square relation. -/
theorem decPartnerDetuning_resonant_impossible (h : DecreasingHierarchy V) (ℓ k : ℤ) {β : ℝ}
    (hβ : β ≠ 0) (hinc : h.lam ℓ < h.lam (ℓ + k)) :
    (0 : ℝ) ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)) < 0 ∧
      ¬ ∃ d : ℝ, d ^ 2 = (0 : ℝ) ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)) := by
  have hneg : (0 : ℝ) ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)) < 0 := by
    have hb : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    have hl : h.lam ℓ - h.lam (ℓ + k) < 0 := sub_neg.mpr hinc
    nlinarith
  exact ⟨hneg, fun ⟨d, hd⟩ ↦ by linarith [sq_nonneg d]⟩

/-- For negative partners `k < 0`, whenever `h.lam (ℓ + k) ≤ h.lam ℓ`, the partner detuning
radicand is nonnegative for all `δ, β : ℝ`. -/
theorem decPartnerDetuning_nonneg_of_lam_le (h : DecreasingHierarchy V) (ℓ k : ℤ)
    (δ β : ℝ) (hle : h.lam (ℓ + k) ≤ h.lam ℓ) :
    0 ≤ δ ^ 2 + β ^ 2 * (h.lam ℓ - h.lam (ℓ + k)) := by
  have hdiff : 0 ≤ h.lam ℓ - h.lam (ℓ + k) := sub_nonneg.mpr hle
  positivity

/-- The index set `{k : ℤ | k < 0 ∧ 0 < ℓ + k - 1}` of lower partners remaining above threshold
equals the finite open interval `Set.Ioo (1 - ℓ) 0`. -/
theorem decNegativePartners_eq_Ioo (ℓ : ℤ) :
    {k : ℤ | k < 0 ∧ 0 < ℓ + k - 1} = Set.Ioo (1 - ℓ) 0 := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  omega

/-- Finiteness of the admissible negative partner indices `{k : ℤ | k < 0 ∧ 0 < ℓ + k - 1}`. -/
theorem decNegativePartners_finite (ℓ : ℤ) :
    {k : ℤ | k < 0 ∧ 0 < ℓ + k - 1}.Finite := by
  rw [decNegativePartners_eq_Ioo]
  exact Set.finite_Ioo (1 - ℓ) 0

/-! ### 5. Option 2: Decreasing Anti-gJC Hamiltonians and Diagonal Intertwiners -/

/-- The decreasing anti-gJC Hamiltonian `ℋ_{j+1}^{\mathrm{a}}(δ, β)` acting on
`V (j + 1) × V j`, obtained by swapping the diagonal Hamiltonians and ladder operators
`B_{j+1}^±`. -/
def decAntiGJCHam (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.H (j + 1) + (δ : ℂ) • LinearMap.id) ((β : ℂ) • h.Bp j)
    ((β : ℂ) • h.Bm j) (h.H j - (δ : ℂ) • LinearMap.id)

/-- Defining equality for `decAntiGJCHam`. -/
theorem decAntiGJCHam_def (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decAntiGJCHam h j δ β =
      blockOp (h.H (j + 1) + (δ : ℂ) • LinearMap.id) ((β : ℂ) • h.Bp j)
        ((β : ℂ) • h.Bm j) (h.H j - (δ : ℂ) • LinearMap.id) := by
  exact decAntiGJCHam.eq_1 h j δ β

@[simp]
theorem decAntiGJCHam_apply (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V (j + 1)) (v : V j) :
    decAntiGJCHam h j δ β (u, v) =
      (h.H (j + 1) u + (δ : ℂ) • u + (β : ℂ) • h.Bp j v,
       (β : ℂ) • h.Bm j u + (h.H j v - (δ : ℂ) • v)) := by
  rw [decAntiGJCHam_def, blockOp_apply]; rfl

/-- The diagonal excitation-number symmetry `𝒩_{j+1}^{\mathrm{a}} = diag(H (j + 1), H j)`
of the decreasing anti-gJC Hamiltonian. -/
def decAntiExcitationNum (h : DecreasingHierarchy V) (j : ℤ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.H (j + 1)) 0 0 (h.H j)

/-- Defining equality for `decAntiExcitationNum`. -/
theorem decAntiExcitationNum_def (h : DecreasingHierarchy V) (j : ℤ) :
    decAntiExcitationNum h j = blockOp (h.H (j + 1)) 0 0 (h.H j) := by
  exact decAntiExcitationNum.eq_1 h j

@[simp]
theorem decAntiExcitationNum_apply (h : DecreasingHierarchy V) (j : ℤ)
    (u : V (j + 1)) (v : V j) :
    decAntiExcitationNum h j (u, v) = (h.H (j + 1) u, h.H j v) := by
  rw [decAntiExcitationNum_def, blockOp_apply]; simp

/-- Commutativity `[𝒩_{j+1}^{\mathrm{a}}, ℋ_{j+1}^{\mathrm{a}}] = 0`. -/
theorem commute_decAntiExcitationNum_decAntiGJCHam (h : DecreasingHierarchy V) (j : ℤ)
    (δ β : ℝ) :
    decAntiExcitationNum h j ∘ₗ decAntiGJCHam h j δ β =
      decAntiGJCHam h j δ β ∘ₗ decAntiExcitationNum h j := by
  rw [decAntiExcitationNum_def, decAntiGJCHam_def, blockOp_comp, blockOp_comp]
  refine blockOp_ext ?_ ?_ ?_ ?_
  · simp [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp, intertwine_Bp]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp, intertwine_Bm]
  · simp [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp]

/-- Diagonal intertwiner `𝒞_{j+1}^- = diag(B_{j+1}^+, B_{j+1}^-)` from `V j × V (j + 1)` to
`V (j + 1) × V j`. -/
def decDiagIntertwinerM (h : DecreasingHierarchy V) (j : ℤ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.Bp j) 0 0 (h.Bm j)

/-- Defining equality for `decDiagIntertwinerM`. -/
theorem decDiagIntertwinerM_def (h : DecreasingHierarchy V) (j : ℤ) :
    decDiagIntertwinerM h j = blockOp (h.Bp j) 0 0 (h.Bm j) := by
  exact decDiagIntertwinerM.eq_1 h j

@[simp]
theorem decDiagIntertwinerM_apply (h : DecreasingHierarchy V) (j : ℤ)
    (u : V j) (v : V (j + 1)) :
    decDiagIntertwinerM h j (u, v) = (h.Bp j u, h.Bm j v) := by
  rw [decDiagIntertwinerM_def, blockOp_apply]; simp

/-- Diagonal intertwiner `𝒞_{j+1}^+ = diag(B_{j+1}^-, B_{j+1}^+)` from `V (j + 1) × V j` to
`V j × V (j + 1)`. -/
def decDiagIntertwinerP (h : DecreasingHierarchy V) (j : ℤ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.Bm j) 0 0 (h.Bp j)

/-- Defining equality for `decDiagIntertwinerP`. -/
theorem decDiagIntertwinerP_def (h : DecreasingHierarchy V) (j : ℤ) :
    decDiagIntertwinerP h j = blockOp (h.Bm j) 0 0 (h.Bp j) := by
  exact decDiagIntertwinerP.eq_1 h j

@[simp]
theorem decDiagIntertwinerP_apply (h : DecreasingHierarchy V) (j : ℤ)
    (u : V (j + 1)) (v : V j) :
    decDiagIntertwinerP h j (u, v) = (h.Bm j u, h.Bp j v) := by
  rw [decDiagIntertwinerP_def, blockOp_apply]; simp

/-- Diagonal intertwining
`𝒞_{j+1}^- ∘ₗ ℋ_{j+1}(δ, β) = ℋ_{j+1}^{\mathrm{a}}(δ, β) ∘ₗ 𝒞_{j+1}^-`. -/
theorem decDiagIntertwinerM_comp_decGJCHam (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decDiagIntertwinerM h j ∘ₗ decGJCHam h j δ β =
      decAntiGJCHam h j δ β ∘ₗ decDiagIntertwinerM h j := by
  rw [decDiagIntertwinerM_def, decGJCHam_def, decAntiGJCHam_def, blockOp_comp, blockOp_comp]
  refine blockOp_ext ?_ ?_ ?_ ?_
  · simp [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      intertwine_Bp]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp]
  · simp [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      intertwine_Bm]

/-- Diagonal intertwining
`ℋ_{j+1}(δ, β) ∘ₗ 𝒞_{j+1}^+ = 𝒞_{j+1}^+ ∘ₗ ℋ_{j+1}^{\mathrm{a}}(δ, β)`. -/
theorem decGJCHam_comp_decDiagIntertwinerP (h : DecreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    decGJCHam h j δ β ∘ₗ decDiagIntertwinerP h j =
      decDiagIntertwinerP h j ∘ₗ decAntiGJCHam h j δ β := by
  rw [decDiagIntertwinerP_def, decGJCHam_def, decAntiGJCHam_def, blockOp_comp, blockOp_comp]
  refine blockOp_ext ?_ ?_ ?_ ?_
  · simp [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      intertwine_Bm]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp]
  · simp [LinearMap.comp_smul, LinearMap.smul_comp]
  · simp [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      intertwine_Bp]

/-- Block product `𝒞_{j+1}^+ ∘ₗ 𝒞_{j+1}^- = diag(B_{j+1}^- B_{j+1}^+, B_{j+1}^+ B_{j+1}^-)`. -/
theorem decDiagIntertwinerP_comp_decDiagIntertwinerM_block (h : DecreasingHierarchy V) (j : ℤ) :
    decDiagIntertwinerP h j ∘ₗ decDiagIntertwinerM h j =
      blockOp (h.Bm j ∘ₗ h.Bp j) 0 0 (h.Bp j ∘ₗ h.Bm j) := by
  rw [decDiagIntertwinerP_def, decDiagIntertwinerM_def, blockOp_comp]
  simp

/-- Block product `𝒞_{j+1}^- ∘ₗ 𝒞_{j+1}^+ = diag(B_{j+1}^+ B_{j+1}^-, B_{j+1}^- B_{j+1}^+)`. -/
theorem decDiagIntertwinerM_comp_decDiagIntertwinerP_block (h : DecreasingHierarchy V) (j : ℤ) :
    decDiagIntertwinerM h j ∘ₗ decDiagIntertwinerP h j =
      blockOp (h.Bp j ∘ₗ h.Bm j) 0 0 (h.Bm j ∘ₗ h.Bp j) := by
  rw [decDiagIntertwinerM_def, decDiagIntertwinerP_def, blockOp_comp]
  simp

/-- Symmetry factorization `𝒞_{j+1}^+ ∘ₗ 𝒞_{j+1}^- = 𝒩_{j+1} + λ_{j+1} • id`. -/
theorem decDiagIntertwinerP_comp_decDiagIntertwinerM (h : DecreasingHierarchy V) (j : ℤ) :
    decDiagIntertwinerP h j ∘ₗ decDiagIntertwinerM h j =
      decExcitationNum h j + (h.lam (j + 1) : ℂ) • LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  apply Prod.ext
  · have hu := LinearMap.congr_fun (Bm_comp_Bp h j) u
    simp only [LinearMap.comp_apply, decDiagIntertwinerP_apply, decDiagIntertwinerM_apply,
      LinearMap.add_apply, decExcitationNum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Prod.fst_add] at hu ⊢
    exact hu
  · have hv := LinearMap.congr_fun (Bp_comp_Bm h j) v
    simp only [LinearMap.comp_apply, decDiagIntertwinerP_apply, decDiagIntertwinerM_apply,
      LinearMap.add_apply, decExcitationNum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Prod.snd_add] at hv ⊢
    exact hv

/-- Symmetry factorization `𝒞_{j+1}^- ∘ₗ 𝒞_{j+1}^+ = 𝒩_{j+1}^{\mathrm{a}} + λ_{j+1} • id`. -/
theorem decDiagIntertwinerM_comp_decDiagIntertwinerP (h : DecreasingHierarchy V) (j : ℤ) :
    decDiagIntertwinerM h j ∘ₗ decDiagIntertwinerP h j =
      decAntiExcitationNum h j + (h.lam (j + 1) : ℂ) • LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  apply Prod.ext
  · have hu := LinearMap.congr_fun (Bp_comp_Bm h j) u
    simp only [LinearMap.comp_apply, decDiagIntertwinerM_apply, decDiagIntertwinerP_apply,
      LinearMap.add_apply, decAntiExcitationNum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Prod.fst_add] at hu ⊢
    exact hu
  · have hv := LinearMap.congr_fun (Bm_comp_Bp h j) v
    simp only [LinearMap.comp_apply, decDiagIntertwinerM_apply, decDiagIntertwinerP_apply,
      LinearMap.add_apply, decAntiExcitationNum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Prod.snd_add] at hv ⊢
    exact hv

/-- Dressed eigenstate `((δ + sgn R) • ψ_{j+n+1}^{n+1}, β √(λ_{j+n+1} - λ_j) • ψ_{j+n}^n)`
of `decAntiGJCHam h (shiftZ j n) δ β`. -/
noncomputable def decAntiDressedState (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) : V (shiftZ j n + 1) × V (shiftZ j n) :=
  let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
  let S := Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
  (((δ + sgn * R : ℝ) : ℂ) • decEigenstate h ψ₀ j (n + 1),
    ((β * S : ℝ) : ℂ) • decEigenstate h ψ₀ j n)

/-- Defining equality for `decAntiDressedState`. -/
theorem decAntiDressedState_def (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) :
    decAntiDressedState h ψ₀ j n δ β sgn =
      (((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j)) : ℝ) : ℂ) •
          decEigenstate h ψ₀ j (n + 1),
        ((β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℝ) : ℂ) •
          decEigenstate h ψ₀ j n) := by
  exact decAntiDressedState.eq_1 h ψ₀ j n δ β sgn

@[simp]
theorem decAntiDressedState_fst (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) :
    (decAntiDressedState h ψ₀ j n δ β sgn).1 =
      ((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j)) : ℝ) : ℂ) •
        decEigenstate h ψ₀ j (n + 1) := by
  rw [decAntiDressedState_def]

@[simp]
theorem decAntiDressedState_snd (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β sgn : ℝ) :
    (decAntiDressedState h ψ₀ j n δ β sgn).2 =
      ((β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℝ) : ℂ) •
        decEigenstate h ψ₀ j n := by
  rw [decAntiDressedState_def]

/-- Action of `decDiagIntertwinerM` on `decDressedState` produces a scalar multiple of
`decAntiDressedState`. -/
theorem decDiagIntertwinerM_decDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k}
    {j : ℤ} {n : ℕ} (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β sgn : ℝ) :
    decDiagIntertwinerM h (shiftZ j n) (decDressedState h ψ₀ j n δ β sgn) =
      (Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℂ) •
        decAntiDressedState h ψ₀ j n δ β sgn := by
  rw [decDressedState_def, decDiagIntertwinerM_apply, map_smul, map_smul,
    Bp_decEigenstate h ψ₀ hpos, Bm_decEigenstate h hground hpos, decAntiDressedState_def,
    Prod.smul_mk]
  apply Prod.ext
  · simp only [smul_smul]; congr 1; ring
  · simp only [smul_smul]; congr 1; ring

/-- Action of `decDiagIntertwinerP` on `decAntiDressedState` produces a scalar multiple of
`decDressedState`. -/
theorem decDiagIntertwinerP_decAntiDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k}
    {j : ℤ} {n : ℕ} (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β sgn : ℝ) :
    decDiagIntertwinerP h (shiftZ j n) (decAntiDressedState h ψ₀ j n δ β sgn) =
      (Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j) : ℂ) •
        decDressedState h ψ₀ j n δ β sgn := by
  rw [decAntiDressedState_def, decDiagIntertwinerP_apply, map_smul, map_smul,
    Bm_decEigenstate h hground hpos, Bp_decEigenstate h ψ₀ hpos, decDressedState_def,
    Prod.smul_mk]
  apply Prod.ext
  · simp only [smul_smul]; congr 1; ring
  · simp only [smul_smul]; congr 1; ring

/-- Eigenvalue equation for the anti-gJC dressed state `decAntiDressedState` under
`decAntiGJCHam`. -/
theorem decAntiGJCHam_decAntiDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k}
    {j : ℤ} {n : ℕ} (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    decAntiGJCHam h (shiftZ j n) δ β (decAntiDressedState h ψ₀ j n δ β sgn) =
      (decDressedEnergy h (shiftZ j n + 1) j δ β sgn : ℂ) •
        decAntiDressedState h ψ₀ j n δ β sgn := by
  let R : ℝ := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
  let S : ℝ := Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
  have hSsqc : (S : ℂ) ^ 2 = (h.lam (shiftZ j n + 1) : ℂ) - (h.lam j : ℂ) := by
    exact_mod_cast Real.sq_sqrt hpos.le
  have hRnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j) := by positivity
  have hRsqc : (R : ℂ) ^ 2 = (δ : ℂ) ^ 2 + (β : ℂ) ^ 2 *
      ((h.lam (shiftZ j n + 1) : ℂ) - (h.lam j : ℂ)) := by
    exact_mod_cast Real.sq_sqrt hRnonneg
  have hsgn2c : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hu := H_decEigenstate h hground n
  have hv := H_decEigenstate h hground (n + 1)
  have hBp := Bp_decEigenstate h ψ₀ hpos
  have hBm := Bm_decEigenstate h hground hpos
  rw [decAntiDressedState_def, decAntiGJCHam_apply, decDressedEnergy_def, Prod.smul_mk]
  simp only [map_smul, hu, hv, hBp, hBm, smul_smul]
  apply Prod.ext
  · simp only [← add_smul]
    congr 1
    push_cast
    linear_combination (β : ℂ) ^ 2 * hSsqc - hRsqc - (R : ℂ) ^ 2 * hsgn2c
  · simp only [← add_smul, ← sub_smul]
    congr 1
    push_cast
    ring

/-- `decAntiDressedState` is an eigenvector of `decAntiExcitationNum` with eigenvalue
`-h.lam j`. -/
theorem decAntiExcitationNum_decAntiDressedState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k}
    {j : ℤ} {n : ℕ} (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j) (δ β sgn : ℝ) :
    decAntiExcitationNum h (shiftZ j n) (decAntiDressedState h ψ₀ j n δ β sgn) =
      ((-h.lam j : ℝ) : ℂ) • decAntiDressedState h ψ₀ j n δ β sgn := by
  rw [decAntiDressedState_def, decAntiExcitationNum_apply, map_smul, map_smul,
    H_decEigenstate h hground (n + 1), H_decEigenstate h hground n, Prod.smul_mk]
  apply Prod.ext
  · simp only [smul_smul]; congr 1; push_cast; ring
  · simp only [smul_smul]; congr 1; push_cast; ring

/-- Ground state `(ψ₀ (j + 1), 0)` of `decAntiGJCHam h j δ β` with eigenvalue `-λ_{j+1} + δ`. -/
theorem decAntiGJCHam_groundState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ}
    (hann : h.Bm j (ψ₀ (j + 1)) = 0) (δ β : ℝ) :
    decAntiGJCHam h j δ β (ψ₀ (j + 1), 0) =
      ((-h.lam (j + 1) + δ : ℝ) : ℂ) • (ψ₀ (j + 1), 0) := by
  have hg := H_ground_of_Bm_ann h hann
  rw [decAntiGJCHam_apply, hg, map_zero, smul_zero, add_zero, hann, smul_zero, zero_add,
    map_zero, smul_zero, sub_self, Prod.smul_mk]
  apply Prod.ext
  · push_cast; module
  · simp

/-- Ground state `(ψ₀ (j + 1), 0)` is an eigenvector of `decAntiExcitationNum h j` with
eigenvalue `-λ_{j+1}`. -/
theorem decAntiExcitationNum_groundState (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ}
    (hann : h.Bm j (ψ₀ (j + 1)) = 0) :
    decAntiExcitationNum h j (ψ₀ (j + 1), 0) =
      ((-h.lam (j + 1) : ℝ) : ℂ) • (ψ₀ (j + 1), 0) := by
  rw [decAntiExcitationNum_apply, H_ground_of_Bm_ann h hann, map_zero]
  apply Prod.ext <;> simp

end HierarchyTheory

/-! ### 6. Hilbert-Space Orthonormality and Unitary Two-State Evolution -/

section InnerProductAndEvolution

variable {V : ℤ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]

/-- Formal self-adjointness of `h.H k` deduced from `⟪Bp k u, v⟫ = ⟪u, Bm k v⟫`. -/
theorem inner_H_eq (h : DecreasingHierarchy V)
    (hadj : ∀ k (u : V k) (v : V (k + 1)), inner ℂ (h.Bp k u) v = inner ℂ u (h.Bm k v))
    (k : ℤ) (u v : V k) :
    inner ℂ (h.H k u) v = inner ℂ u (h.H k v) := by
  have hBmBp : ∀ w : V (k + 1), inner ℂ (h.Bm k w) v = inner ℂ w (h.Bp k v) := by
    intro w
    rw [← inner_conj_symm (h.Bm k w) v, ← hadj k v w, inner_conj_symm]
  rw [h.factor_left k]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hBmBp (h.Bp k u), hadj k u (h.Bp k v)]

/-- Unit normalization of `decEigenstate h ψ₀ j n` when `‖ψ₀ j‖ = 1` and all spectral gaps
up to step `n` are positive. -/
theorem norm_decEigenstate (h : DecreasingHierarchy V)
    (hadj : ∀ k (u : V k) (v : V (k + 1)), inner ℂ (h.Bp k u) v = inner ℂ u (h.Bm k v))
    {ψ₀ : ∀ k, V k} {j : ℤ} (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hnorm : ‖ψ₀ j‖ = 1) (n : ℕ)
    (hpos : ∀ m < n, 0 < h.lam (shiftZ j m + 1) - h.lam j) :
    ‖decEigenstate h ψ₀ j n‖ = 1 := by
  induction n with
  | zero => exact hnorm
  | succ n ih =>
      have hn : 0 < h.lam (shiftZ j n + 1) - h.lam j := hpos n (Nat.lt_succ_self n)
      have hih : ‖decEigenstate h ψ₀ j n‖ = 1 := ih fun m hm ↦ hpos m (Nat.lt_succ_of_lt hm)
      set S : ℝ := Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
      have hSpos : 0 < S := Real.sqrt_pos.mpr hn
      have hSsq : S ^ 2 = h.lam (shiftZ j n + 1) - h.lam j := Real.sq_sqrt hn.le
      have hinner_Bp : inner ℂ (h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n))
          (h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)) = ((S ^ 2 : ℝ) : ℂ) := by
        rw [hadj]
        have hcomp := LinearMap.congr_fun (Bm_comp_Bp h (shiftZ j n)) (decEigenstate h ψ₀ j n)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at hcomp
        rw [hcomp, H_decEigenstate h hground n, ← add_smul, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hih]
        simp only [hSsq]
        push_cast
        ring
      have hnorm_Bp : ‖h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)‖ = S := by
        have hsq : ((‖h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)‖ : ℂ) ^ 2) =
            ((S ^ 2 : ℝ) : ℂ) := by
          simpa [inner_self_eq_norm_sq_to_K] using hinner_Bp
        have hsqR : ‖h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)‖ ^ 2 = S ^ 2 := by
          exact_mod_cast hsq
        nlinarith [norm_nonneg (h.Bp (shiftZ j n) (decEigenstate h ψ₀ j n)), hSpos]
      rw [decEigenstate_succ_of_pos h ψ₀ hn, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hSpos.le), hnorm_Bp, inv_mul_cancel₀ hSpos.ne']

/-- Orthogonality of eigenvectors of `h.H k` with distinct real eigenvalues. -/
theorem inner_eq_zero_of_H_eigen (h : DecreasingHierarchy V)
    (hadj : ∀ k (u : V k) (v : V (k + 1)), inner ℂ (h.Bp k u) v = inner ℂ u (h.Bm k v))
    {k : ℤ} {u v : V k} {μ₁ μ₂ : ℝ}
    (hu : h.H k u = (μ₁ : ℂ) • u) (hv : h.H k v = (μ₂ : ℂ) • v) (hne : μ₁ ≠ μ₂) :
    inner ℂ u v = 0 := by
  have h1 : inner ℂ (h.H k u) v = (μ₁ : ℂ) * inner ℂ u v := by
    rw [hu, inner_smul_left, Complex.conj_ofReal]
  have h2 : inner ℂ u (h.H k v) = (μ₂ : ℂ) * inner ℂ u v := by
    rw [hv, inner_smul_right]
  have heq : ((μ₁ - μ₂ : ℝ) : ℂ) * inner ℂ u v = 0 := by
    have hself := inner_H_eq h hadj k u v
    rw [h1, h2] at hself
    push_cast
    linear_combination hself
  exact (mul_eq_zero.mp heq).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- Orthogonality of ladder eigenstates meeting at the same level `shiftZ j₁ n₁ = shiftZ j₂ n₂`
when their factorization energies differ (`h.lam j₁ ≠ h.lam j₂`). -/
theorem inner_decEigenstate_eq_zero (h : DecreasingHierarchy V)
    (hadj : ∀ k (u : V k) (v : V (k + 1)), inner ℂ (h.Bp k u) v = inner ℂ u (h.Bm k v))
    {ψ₀ : ∀ k, V k} {j₁ j₂ : ℤ} {n₁ n₂ : ℕ} (heq : shiftZ j₁ n₁ = shiftZ j₂ n₂)
    (hlam : h.lam j₁ ≠ h.lam j₂)
    (hg₁ : h.H j₁ (ψ₀ j₁) = -(h.lam j₁ : ℂ) • ψ₀ j₁)
    (hg₂ : h.H j₂ (ψ₀ j₂) = -(h.lam j₂ : ℂ) • ψ₀ j₂) :
    inner ℂ (heq ▸ decEigenstate h ψ₀ j₁ n₁) (decEigenstate h ψ₀ j₂ n₂) = 0 := by
  have hu : h.H (shiftZ j₂ n₂) (heq ▸ decEigenstate h ψ₀ j₁ n₁) =
      ((-h.lam j₁ : ℝ) : ℂ) • (heq ▸ decEigenstate h ψ₀ j₁ n₁) := by
    rw [H_cast_apply h heq, H_decEigenstate h hg₁ n₁, smul_cast_apply heq, Complex.ofReal_neg]
  have hv : h.H (shiftZ j₂ n₂) (decEigenstate h ψ₀ j₂ n₂) =
      ((-h.lam j₂ : ℝ) : ℂ) • decEigenstate h ψ₀ j₂ n₂ := by
    simpa [Complex.ofReal_neg] using H_decEigenstate h hg₂ n₂
  exact inner_eq_zero_of_H_eigen h hadj hu hv (neg_inj.ne.mpr hlam)

/-- Initial condition at `t = 0` for the embedded two-level evolution in `WithLp 2`. -/
theorem decTwoStateLp_eval_zero (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β : ℝ) :
    twoStateLp (decEigenstate h ψ₀ j n) (decEigenstate h ψ₀ j (n + 1))
        (twoStateEvolution (-h.lam j) δ
          (β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)) 0) =
      WithLp.toLp 2 (decEigenstate h ψ₀ j n, (0 : V (shiftZ j n + 1))) := by
  rw [twoStateEvolution_eval_zero, twoStateLp_apply]
  simp [one_smul, zero_smul]

/-- Schrödinger ODE satisfied by `twoStateLp` composed with `twoStateEvolution` under
`decGJCHam h (shiftZ j n) δ β`. -/
theorem hasDerivAt_decTwoStateLp (h : DecreasingHierarchy V) {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j)
    (hpos : 0 < h.lam (shiftZ j n + 1) - h.lam j) (δ β t : ℝ) :
    let u := decEigenstate h ψ₀ j n
    let v := decEigenstate h ψ₀ j (n + 1)
    let off := β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
    let φ : ℝ → WithLp 2 (V (shiftZ j n) × V (shiftZ j n + 1)) :=
      fun s ↦ twoStateLp u v (twoStateEvolution (-h.lam j) δ off s)
    HasDerivAt φ
      ((-I) • WithLp.toLp 2 (decGJCHam h (shiftZ j n) δ β (WithLp.ofLp (φ t)))) t := by
  intro u v off φ
  let L : (Fin 2 → ℂ) →L[ℂ] WithLp 2 (V (shiftZ j n) × V (shiftZ j n + 1)) :=
    (twoStateLp u v).toContinuousLinearMap
  have hderiv : HasDerivAt (fun s ↦ L (twoStateEvolution (-h.lam j) δ off s))
      (L ((-I) • (twoStateMatrix (-h.lam j) δ off *ᵥ
        twoStateEvolution (-h.lam j) δ off t))) t :=
    HasFDerivAt.comp_hasDerivAt t ((L.restrictScalars ℝ).hasFDerivAt)
      (hasDerivAt_twoStateEvolution (-h.lam j) δ off t)
  have hL : (fun s ↦ L (twoStateEvolution (-h.lam j) δ off s)) = φ := rfl
  rw [hL] at hderiv
  refine hderiv.congr_deriv ?_
  apply WithLp.ofLp_injective 2
  dsimp only [L, φ]
  rw [WithLp.ofLp_smul, LinearMap.coe_toContinuousLinearMap', twoStateLp_apply,
    twoStateLp_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← twoStateMap_apply,
    ← twoStateMap_apply, map_smul, decGJCHam_twoStateMap_apply h hground hpos δ β]

/-- Dressed-state superposition formula for `twoStateMap` along `twoStateEvolution`, connecting
the time-dependent state to `decDressedState` and `decDressedEnergy`. -/
theorem decTwoStateMap_eq_dressed_superposition (h : DecreasingHierarchy V) (ψ₀ : ∀ k, V k)
    (j : ℤ) (n : ℕ) (δ β t : ℝ)
    (hpos : 0 < δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
    (hgappos : 0 ≤ h.lam (shiftZ j n + 1) - h.lam j) :
    let u := decEigenstate h ψ₀ j n
    let v := decEigenstate h ψ₀ j (n + 1)
    let off := β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
    let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
    twoStateMap u v (twoStateEvolution (-h.lam j) δ off t) =
      ((1 / (2 * R : ℝ) : ℝ) : ℂ) •
        (Complex.exp (-I * (t : ℂ) *
            (decDressedEnergy h (shiftZ j n + 1) j δ β 1 : ℂ)) •
              decDressedState h ψ₀ j n δ β 1 -
         Complex.exp (-I * (t : ℂ) *
            (decDressedEnergy h (shiftZ j n + 1) j δ β (-1) : ℂ)) •
              decDressedState h ψ₀ j n δ β (-1)) := by
  intro u v off R
  have hoffsq : off ^ 2 = β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j) := by
    dsimp [off]
    rw [mul_pow, Real.sq_sqrt hgappos]
  have hpos' : 0 < δ ^ 2 + off ^ 2 := by rwa [hoffsq]
  have hR' : Real.sqrt (δ ^ 2 + off ^ 2) = R := by simp [R, hoffsq]
  rw [twoStateEvolution_eq_dressed_superposition (-h.lam j) δ off t hpos', hR']
  simp only [map_smul, map_sub]
  congr 1
  apply Prod.ext <;>
    simp [u, v, off, R, decDressedEnergy_def, decDressedState_def] <;>
    ring_nf

/-- Exact two-level atomic inversion `⟪φ(t), σ₃ φ(t)⟫` in `WithLp 2` for a normalized
initial state in the decreasing hierarchy. -/
theorem decTwoStateLp_atomicInversion (h : DecreasingHierarchy V)
    (hadj : ∀ k (u : V k) (v : V (k + 1)), inner ℂ (h.Bp k u) v = inner ℂ u (h.Bm k v))
    {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j) (hnorm : ‖ψ₀ j‖ = 1)
    (hpos : ∀ m ≤ n, 0 < h.lam (shiftZ j m + 1) - h.lam j) (δ β t : ℝ)
    (hcoup : 0 < δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j)) :
    let u := decEigenstate h ψ₀ j n
    let v := decEigenstate h ψ₀ j (n + 1)
    let off := β * Real.sqrt (h.lam (shiftZ j n + 1) - h.lam j)
    let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j))
    inner ℂ (twoStateLp u v (twoStateEvolution (-h.lam j) δ off t))
        (sigma3Lp (V (shiftZ j n)) (V (shiftZ j n + 1))
          (twoStateLp u v (twoStateEvolution (-h.lam j) δ off t))) =
      (((δ ^ 2 + off ^ 2 * Real.cos (2 * R * t)) /
        (δ ^ 2 + β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j)) : ℝ) : ℂ) := by
  intro u v off R
  have hu : ‖u‖ = 1 :=
    norm_decEigenstate h hadj hground hnorm n fun m hm ↦ hpos m hm.le
  have hv : ‖(v : V (shiftZ j n + 1))‖ = 1 :=
    norm_decEigenstate h hadj hground hnorm (n + 1) fun m hm ↦
      hpos m (Nat.le_of_lt_succ hm)
  have hgap : 0 ≤ h.lam (shiftZ j n + 1) - h.lam j := (hpos n le_rfl).le
  have hoffsq : off ^ 2 = β ^ 2 * (h.lam (shiftZ j n + 1) - h.lam j) := by
    dsimp [off]
    rw [mul_pow, Real.sq_sqrt hgap]
  have hpos' : 0 < δ ^ 2 + off ^ 2 := by rwa [hoffsq]
  rw [twoStateLp_evolution_atomicInversion (H₂ := V (shiftZ j n + 1))
    hu hv (-h.lam j) δ off t hpos']
  dsimp only [R]
  rw [hoffsq]

/-- Trivial atomic inversion `1` when `δ = 0` and `β = 0`. -/
theorem decTwoStateLp_atomicInversion_zero (h : DecreasingHierarchy V)
    (hadj : ∀ k (u : V k) (v : V (k + 1)), inner ℂ (h.Bp k u) v = inner ℂ u (h.Bm k v))
    {ψ₀ : ∀ k, V k} {j : ℤ} {n : ℕ}
    (hground : h.H j (ψ₀ j) = -(h.lam j : ℂ) • ψ₀ j) (hnorm : ‖ψ₀ j‖ = 1)
    (hpos : ∀ m ≤ n, 0 < h.lam (shiftZ j m + 1) - h.lam j) (t : ℝ) :
    let u := decEigenstate h ψ₀ j n
    let v := decEigenstate h ψ₀ j (n + 1)
    inner ℂ (twoStateLp u v (twoStateEvolution (-h.lam j) 0 0 t))
        (sigma3Lp (V (shiftZ j n)) (V (shiftZ j n + 1))
          (twoStateLp u v (twoStateEvolution (-h.lam j) 0 0 t))) = (1 : ℂ) := by
  have hu : ‖decEigenstate h ψ₀ j n‖ = 1 :=
    norm_decEigenstate h hadj hground hnorm n fun m hm ↦ hpos m hm.le
  have hv : ‖decEigenstate h ψ₀ j (n + 1)‖ = 1 :=
    norm_decEigenstate h hadj hground hnorm (n + 1) fun m hm ↦
      hpos m (Nat.le_of_lt_succ hm)
  exact twoStateLp_evolution_atomicInversion_zero hu hv (-h.lam j) t

end InnerProductAndEvolution

end Papers.arxiv_2610_39401
