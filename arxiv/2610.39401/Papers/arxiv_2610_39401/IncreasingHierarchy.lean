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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Increasing Shape-Invariant Hierarchies and Generalized Jaynes–Cummings Hamiltonians

Algebraic and Hilbert-space theory of increasing shape-invariant hierarchies `{H_j}`,
generalized Jaynes–Cummings (gJC) matrix Hamiltonians `ℋ_j(δ, β)`, excitation symmetry `𝒩_j`,
invariant excitation sectors `V_n`, dressed spectrum, unitary evolution, and SUSY matrix
intertwining (partner hierarchy and anti-gJC duality) from §2 and §2.1 of `arXiv:2610.39401v1`.

## Main declarations

* `IncreasingHierarchy`, `intertwine_Ap`, `intertwine_Am`: shape-invariant hierarchy and
  intertwining.
* `incEigenstate`, `H_incEigenstate`, `Ap_incEigenstate`, `Am_incEigenstate`,
  `incEigenstate_eq_iterated_Ap`, `norm_incEigenstate`, `orthonormal_incEigenstate`: ladder
  eigenstates.
* `gJCHam`, `excitationNum`, `commute_excitationNum_gJCHam`, `gJCHam_twoStateMap`,
  `dressedEnergy`, `dressedState`, `gJCHam_dressedState`, `gJCHam_groundState`,
  `twoStateMap_fst_eq_dressedState_sub`, `twoStateEvolution_dressed_eq`,
  `hasDerivAt_twoStateLp_evolution`, `twoStateLp_incEigenstate_atomicInversion`: gJC dynamics.
* `incMatrixAp`, `incMatrixAm`, `gJCHam_comp_incMatrixAp`, `incMatrixAm_comp_gJCHam`,
  `incPartnerHam`, `incPartnerHam_isospectral`: Option 1 intertwining and `k`-partner hierarchy.
* `antiGJCHam`, `antiExcitationNum`, `incDiagIntertwinerM`, `incDiagIntertwinerP`,
  `incDiagIntertwinerP_comp_incDiagIntertwinerM`, `incDiagIntertwinerM_comp_incDiagIntertwinerP`,
  `antiDressedState`, `antiGJCHam_antiDressedState`: Option 2 anti-gJC duality and repairs.

## Source correspondence

- `26_JC_PT_29octubre_arxiv.tex` (`arXiv:2610.39401v1`), §2 (`lines 125–237`), §2.1
  (`lines 239–442`), and Fock evolution bridge (`\ref{phys12a}`, `\ref{phys12a2}`, `\ref{wn}`).

## Formalization Notes

- `\ref{free7}` (`lines 389–404`) omits `- λ_ℓ I`: repaired as `𝒞_j^+ ∘ 𝒞_j^- = 𝒩_j - λ_j I`
  (`incDiagIntertwinerP_comp_incDiagIntertwinerM`) and `𝒞_j^- ∘ 𝒞_j^+ = 𝒩_j^a - λ_j I`
  (`incDiagIntertwinerM_comp_incDiagIntertwinerP`).
- `\ref{athsol}` (`lines 411–415`) has a stray `λ` factor and `|β|` instead of `β` in its lower
  component: repaired in `antiDressedState` (`antiGJCHam_antiDressedState`); counterexamples
  live in `WitnessesAndErrata.lean`.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2610_39401

/-! ### 1. Increasing Shape-Invariant Hierarchy and Intertwining -/

/-- Increasing shape-invariant hierarchy of linear Hamiltonians `H j : V j →ₗ[ℂ] V j` with
ladder operators `Ap j : V (j + 1) →ₗ[ℂ] V j`, `Am j : V j →ₗ[ℂ] V (j + 1)`, and `lam : ℤ → ℝ`. -/
structure IncreasingHierarchy (V : ℤ → Type*)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] where
  /-- Scalar Hamiltonian at level `j`. -/
  H : (j : ℤ) → V j →ₗ[ℂ] V j
  /-- Creation-type intertwining operator `A_j^+ : V_{j+1} →ₗ V_j`. -/
  Ap : (j : ℤ) → V (j + 1) →ₗ[ℂ] V j
  /-- Annihilation-type intertwining operator `A_j^- : V_j →ₗ V_{j+1}`. -/
  Am : (j : ℤ) → V j →ₗ[ℂ] V (j + 1)
  /-- Factorization energies `λ_j`. -/
  lam : ℤ → ℝ
  /-- Right factorization `H_j = A_j^+ A_j^- + λ_j I`. -/
  factor_right : ∀ j, H j = Ap j ∘ₗ Am j + (lam j : ℂ) • LinearMap.id
  /-- Left factorization `H_{j+1} = A_j^- A_j^+ + λ_j I`. -/
  factor_left : ∀ j, H (j + 1) = Am j ∘ₗ Ap j + (lam j : ℂ) • LinearMap.id

section Algebraic

variable {V : ℤ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

/-- Right factorization of `H (j + 1)` in terms of `Ap (j + 1)` and `Am (j + 1)`. -/
theorem IncreasingHierarchy.H_succ_eq_Ap_Am (h : IncreasingHierarchy V) (j : ℤ) :
    h.H (j + 1) = h.Ap (j + 1) ∘ₗ h.Am (j + 1) + (h.lam (j + 1) : ℂ) • LinearMap.id :=
  h.factor_right (j + 1)

/-- Double factorization identity for `H (j + 1)`. -/
theorem IncreasingHierarchy.factor_left_eq_factor_right_succ (h : IncreasingHierarchy V) (j : ℤ) :
    h.Ap (j + 1) ∘ₗ h.Am (j + 1) + (h.lam (j + 1) : ℂ) • LinearMap.id =
      h.Am j ∘ₗ h.Ap j + (h.lam j : ℂ) • LinearMap.id :=
  (h.factor_right (j + 1)).symm.trans (h.factor_left j)

/-- Intertwining relation `A_j^+ H_{j+1} = H_j A_j^+`. -/
theorem IncreasingHierarchy.intertwine_Ap (h : IncreasingHierarchy V) (j : ℤ) :
    h.Ap j ∘ₗ h.H (j + 1) = h.H j ∘ₗ h.Ap j := by
  rw [h.factor_left j, h.factor_right j]; ext v; simp [LinearMap.comp_apply, map_add]

/-- Pointwise intertwining relation `A_j^+ (H_{j+1} v) = H_j (A_j^+ v)`. -/
theorem IncreasingHierarchy.intertwine_Ap_apply (h : IncreasingHierarchy V) (j : ℤ)
    (v : V (j + 1)) : h.Ap j (h.H (j + 1) v) = h.H j (h.Ap j v) :=
  LinearMap.congr_fun (h.intertwine_Ap j) v

/-- Intertwining relation `H_{j+1} A_j^- = A_j^- H_j`. -/
theorem IncreasingHierarchy.intertwine_Am (h : IncreasingHierarchy V) (j : ℤ) :
    h.H (j + 1) ∘ₗ h.Am j = h.Am j ∘ₗ h.H j := by
  rw [h.factor_left j, h.factor_right j]; ext u; simp [LinearMap.comp_apply, map_add]

/-- Pointwise intertwining relation `H_{j+1} (A_j^- u) = A_j^- (H_j u)`. -/
theorem IncreasingHierarchy.intertwine_Am_apply (h : IncreasingHierarchy V) (j : ℤ)
    (u : V j) : h.H (j + 1) (h.Am j u) = h.Am j (h.H j u) :=
  LinearMap.congr_fun (h.intertwine_Am j) u

/-! ### 2. Ladder Eigenstates, Action, and Iterated Creation -/

/-- Ladder eigenstates `ψ_j^n` generated from `ψ₀` by normalized creation operators `A^+`
(defaulting to `0` if `h.lam (j + n) - h.lam j ≤ 0`). -/
noncomputable def incEigenstate (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (n : ℕ) : V j :=
  match n with
  | 0 => ψ₀ j
  | n + 1 =>
    if 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j then
      ((Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))⁻¹ : ℂ) •
        h.Ap j (incEigenstate h ψ₀ (j + 1) n)
    else 0
termination_by n

/-- Defining equation for `incEigenstate`. -/
theorem incEigenstate_def (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ) (n : ℕ) :
    incEigenstate h ψ₀ j n = match n with
      | 0 => ψ₀ j
      | n + 1 =>
        if 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j then
          ((Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))⁻¹ : ℂ) •
            h.Ap j (incEigenstate h ψ₀ (j + 1) n)
        else 0 := by
  cases n <;> [exact incEigenstate.eq_1 h ψ₀ j; exact incEigenstate.eq_2 h ψ₀ j _]

/-- Ground eigenstate `incEigenstate h ψ₀ j 0 = ψ₀ j`. -/
@[simp] theorem incEigenstate_zero (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ) :
    incEigenstate h ψ₀ j 0 = ψ₀ j := incEigenstate.eq_1 h ψ₀ j

/-- Recursive step equation for `incEigenstate h ψ₀ j (n + 1)`. -/
theorem incEigenstate_succ (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ) (n : ℕ) :
    incEigenstate h ψ₀ j (n + 1) =
      if 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j then
        ((Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))⁻¹ : ℂ) •
          h.Ap j (incEigenstate h ψ₀ (j + 1) n)
      else 0 := incEigenstate.eq_2 h ψ₀ j n

/-- Recursive step equation for `incEigenstate` when `0 < λ_{j+n+1} - λ_j`. -/
theorem incEigenstate_succ_of_pos (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    {j : ℤ} {n : ℕ} (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) :
    incEigenstate h ψ₀ j (n + 1) =
      ((Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))⁻¹ : ℂ) •
        h.Ap j (incEigenstate h ψ₀ (j + 1) n) := by
  rw [incEigenstate_succ]; exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hpos)

private lemma H_incEigenstate_of (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j} :
    ∀ (n : ℕ) (j : ℤ), (∀ k ≤ n, h.Am (j + (k : ℤ)) (ψ₀ (j + (k : ℤ))) = 0) →
      h.H j (incEigenstate h ψ₀ j n) = (h.lam (j + (n : ℤ)) : ℂ) • incEigenstate h ψ₀ j n
  | 0, j, hann => by
    have h0 : h.Am j (ψ₀ j) = 0 := by
      have h0' := hann 0 le_rfl; rwa [Int.natCast_zero, add_zero] at h0'
    simp only [incEigenstate_zero, Int.natCast_zero, add_zero]
    rw [h.factor_right j]; simp [h0]
  | n + 1, j, hann => by
    rw [incEigenstate_succ]; split_ifs with hp
    · have hann' : ∀ k ≤ n, h.Am ((j + 1) + (k : ℤ)) (ψ₀ ((j + 1) + (k : ℤ))) = 0 := by
        intro k hk
        have hidx : (j + 1) + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hidx]; exact hann (k + 1) (by omega)
      rw [map_smul, ← h.intertwine_Ap_apply, H_incEigenstate_of h n (j + 1) hann', map_smul,
        smul_comm]
      have hidx : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx]
    · simp

/-- Eigenvalue equation `H_j ψ_j^n = λ_{j+n} ψ_j^n` for all `n : ℕ`. -/
theorem H_incEigenstate (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (j : ℤ) (n : ℕ) :
    h.H j (incEigenstate h ψ₀ j n) = (h.lam (j + (n : ℤ)) : ℂ) • incEigenstate h ψ₀ j n :=
  H_incEigenstate_of h n j fun _ _ ↦ hann _

/-- Creation operator action `A_j^+ ψ_{j+1}^n = √(λ_{j+n+1} - λ_j) ψ_j^{n+1}`. -/
theorem Ap_incEigenstate (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) :
    h.Ap j (incEigenstate h ψ₀ (j + 1) n) =
      (Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℂ) •
        incEigenstate h ψ₀ j (n + 1) := by
  rw [incEigenstate_succ_of_pos h ψ₀ hpos, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one, one_smul]

private lemma Am_incEigenstate_of (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j} {j : ℤ} {n : ℕ}
    (hann : ∀ k ≤ n, h.Am ((j + 1) + (k : ℤ)) (ψ₀ ((j + 1) + (k : ℤ))) = 0)
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) :
    h.Am j (incEigenstate h ψ₀ j (n + 1)) =
      (Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℂ) •
        incEigenstate h ψ₀ (j + 1) n := by
  rw [incEigenstate_succ_of_pos h ψ₀ hpos, map_smul]
  have hAmAp : h.Am j (h.Ap j (incEigenstate h ψ₀ (j + 1) n)) =
      ((h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j : ℝ) : ℂ) •
        incEigenstate h ψ₀ (j + 1) n := by
    have hfl := LinearMap.congr_fun (h.factor_left j) (incEigenstate h ψ₀ (j + 1) n)
    rw [H_incEigenstate_of h n (j + 1) hann] at hfl
    have hidx : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx] at hfl
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hfl
    rw [eq_sub_of_add_eq hfl.symm, ← sub_smul, Complex.ofReal_sub]
  rw [hAmAp, smul_smul]
  set d := h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j
  have hsq : (Real.sqrt d)⁻¹ * d = Real.sqrt d := by
    calc (Real.sqrt d)⁻¹ * d
        = (Real.sqrt d)⁻¹ * (Real.sqrt d * Real.sqrt d) := by rw [Real.mul_self_sqrt hpos.le]
      _ = Real.sqrt d := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq]

/-- Annihilation operator action `A_j^- ψ_j^{n+1} = √(λ_{j+n+1} - λ_j) ψ_{j+1}^n`. -/
theorem Am_incEigenstate (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) :
    h.Am j (incEigenstate h ψ₀ j (n + 1)) =
      (Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℂ) •
        incEigenstate h ψ₀ (j + 1) n :=
  Am_incEigenstate_of h (fun _ _ ↦ hann _) hpos

/-- Unnormalized iterated creation action `A_j^+ A_{j+1}^+ ⋯ A_{j+n-1}^+ ψ_{j+n}^0`. -/
def iteratedApState (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ) (n : ℕ) : V j :=
  match n with | 0 => ψ₀ j | n + 1 => h.Ap j (iteratedApState h ψ₀ (j + 1) n)
termination_by n

/-- Defining equation for `iteratedApState`. -/
theorem iteratedApState_def (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ) (n : ℕ) :
    iteratedApState h ψ₀ j n = match n with
      | 0 => ψ₀ j | n + 1 => h.Ap j (iteratedApState h ψ₀ (j + 1) n) := by
  cases n <;> [exact iteratedApState.eq_1 h ψ₀ j; exact iteratedApState.eq_2 h ψ₀ j _]

/-- Base case `iteratedApState h ψ₀ j 0 = ψ₀ j`. -/
@[simp] theorem iteratedApState_zero (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ) :
    iteratedApState h ψ₀ j 0 = ψ₀ j := iteratedApState.eq_1 h ψ₀ j

/-- Step equation `iteratedApState h ψ₀ j (n + 1) = A_j^+ (iteratedApState h ψ₀ (j + 1) n)`. -/
@[simp] theorem iteratedApState_succ (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j) (j : ℤ)
    (n : ℕ) : iteratedApState h ψ₀ j (n + 1) = h.Ap j (iteratedApState h ψ₀ (j + 1) n) :=
  iteratedApState.eq_2 h ψ₀ j n

/-- Explicit proportionality formula for `incEigenstate` via iterated `A^+` operators. -/
theorem incEigenstate_eq_iterated_Ap (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (n : ℕ) (hpos : ∀ k < n, 0 < h.lam (j + (n : ℤ)) - h.lam (j + (k : ℤ))) :
    incEigenstate h ψ₀ j n =
      (((∏ k ∈ Finset.range n,
        Real.sqrt (h.lam (j + (n : ℤ)) - h.lam (j + (k : ℤ))))⁻¹ : ℝ) : ℂ) •
        iteratedApState h ψ₀ j n := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have hpos0 : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j := by
      simpa using hpos 0 (Nat.zero_lt_succ n)
    have hpos_s : ∀ k < n, 0 < h.lam ((j + 1) + (n : ℤ)) - h.lam ((j + 1) + (k : ℤ)) := by
      intro k hk
      have h1 : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (j + 1) + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]; exact hpos (k + 1) (Nat.succ_lt_succ hk)
    rw [incEigenstate_succ_of_pos h ψ₀ hpos0, ih (j + 1) hpos_s, map_smul, smul_smul,
      iteratedApState_succ, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 2; rw [Finset.prod_range_succ', mul_inv, mul_comm]
    simp only [Int.ofNat_zero, add_zero]; congr 2
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1 : j + ((n + 1 : ℕ) : ℤ) = (j + 1) + (n : ℤ) := by push_cast; ring
    have h2 : j + ((k + 1 : ℕ) : ℤ) = (j + 1) + (k : ℤ) := by push_cast; ring
    rw [h1, h2]

end Algebraic

section InnerProduct

variable {V : ℤ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]

private lemma lam_sub_pos_of_mono (h : IncreasingHierarchy V) (j : ℤ) (N : ℕ)
    (hmono : ∀ m₁ m₂, m₁ < m₂ → m₂ < N → h.lam (j + (m₁ : ℤ)) < h.lam (j + (m₂ : ℤ)))
    {a b : ℕ} (hb : 0 < b) (hN : a + b < N) :
    0 < h.lam ((j + (a : ℤ)) + (b : ℤ)) - h.lam (j + (a : ℤ)) := by
  have hidx : (j + (a : ℤ)) + (b : ℤ) = j + ((a + b : ℕ) : ℤ) := by push_cast; ring
  rw [hidx]; exact sub_pos.mpr (hmono a (a + b) (by omega) hN)

private lemma inner_incEigenstate_eq_of (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (j : ℤ) (N : ℕ)
    (hadj : ∀ k, k + 1 < N → ∀ u v, inner ℂ (h.Ap (j + (k : ℤ)) u) v =
      inner ℂ u (h.Am (j + (k : ℤ)) v))
    (hann : ∀ k < N, h.Am (j + (k : ℤ)) (ψ₀ (j + (k : ℤ))) = 0)
    (hnorm0 : ∀ k < N, ‖ψ₀ (j + (k : ℤ))‖ = 1)
    (hmono : ∀ m₁ m₂, m₁ < m₂ → m₂ < N → h.lam (j + (m₁ : ℤ)) < h.lam (j + (m₂ : ℤ)))
    (shift m n : ℕ) (hm : shift + m < N) (hn : shift + n < N) :
    inner ℂ (incEigenstate h ψ₀ (j + (shift : ℤ)) m)
        (incEigenstate h ψ₀ (j + (shift : ℤ)) n) = if m = n then (1 : ℂ) else 0 := by
  induction m generalizing shift n with
  | zero => cases n with
    | zero =>
      simp only [incEigenstate_zero, ↓reduceIte, inner_self_eq_norm_sq_to_K, hnorm0 shift hm]
      norm_num
    | succ n =>
      have hp := lam_sub_pos_of_mono h j N hmono (Nat.zero_lt_succ n) hn
      rw [incEigenstate_zero, incEigenstate_succ_of_pos h ψ₀ hp, inner_smul_right,
        ← inner_conj_symm, hadj shift (by omega), hann shift hm, inner_zero_right]
      simp
  | succ m ih => cases n with
    | zero =>
      have hp := lam_sub_pos_of_mono h j N hmono (Nat.zero_lt_succ m) hm
      rw [incEigenstate_zero, incEigenstate_succ_of_pos h ψ₀ hp, inner_smul_left,
        hadj shift (by omega), hann shift hn, inner_zero_right]
      simp
    | succ n =>
      have hpm := lam_sub_pos_of_mono h j N hmono (Nat.zero_lt_succ m) hm
      have hpn := lam_sub_pos_of_mono h j N hmono (Nat.zero_lt_succ n) hn
      have hann_loc : ∀ k ≤ n, h.Am (((j + (shift : ℤ)) + 1) + (k : ℤ))
          (ψ₀ (((j + (shift : ℤ)) + 1) + (k : ℤ))) = 0 := by
        intro k hk
        have hidx : ((j + (shift : ℤ)) + 1) + (k : ℤ) = j + ((shift + 1 + k : ℕ) : ℤ) := by
          push_cast; ring
        rw [hidx]; exact hann (shift + 1 + k) (by omega)
      have hAm := Am_incEigenstate_of h hann_loc hpn
      rw [incEigenstate_succ_of_pos h ψ₀ hpm, inner_smul_left, ← Complex.ofReal_inv,
        Complex.conj_ofReal, hadj shift (by omega), hAm, inner_smul_right]
      have hidx : (j + (shift : ℤ)) + 1 = j + ((shift + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hidx, ih (shift + 1) n (by omega) (by omega)]
      by_cases hmn : m = n
      · subst hmn
        have hd : (Real.sqrt (h.lam ((j + (shift : ℤ)) + ((m + 1 : ℕ) : ℤ)) -
            h.lam (j + (shift : ℤ))) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpm).ne'
        simp only [↓reduceIte, mul_one, Complex.ofReal_inv, inv_mul_cancel₀ hd]
      · simp [hmn]

/-- Unit norm `‖incEigenstate h ψ₀ j n‖ = 1` under adjunction and strict energy spacing. -/
theorem norm_incEigenstate (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hadj : ∀ j u v, inner ℂ (h.Ap j u) v = inner ℂ u (h.Am j v))
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (hnorm0 : ∀ j, ‖ψ₀ j‖ = 1) {j : ℤ} {n : ℕ}
    (hpos : ∀ k < n, 0 < h.lam (j + (n : ℤ)) - h.lam (j + (k : ℤ))) :
    ‖incEigenstate h ψ₀ j n‖ = 1 := by
  induction n generalizing j with
  | zero => simp [hnorm0 j]
  | succ n ih =>
    have hpos0 : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j := by
      simpa using hpos 0 (Nat.zero_lt_succ n)
    have hpos_s : ∀ k < n, 0 < h.lam ((j + 1) + (n : ℤ)) - h.lam ((j + 1) + (k : ℤ)) := by
      intro k hk
      have h1 : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (j + 1) + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]; exact hpos (k + 1) (Nat.succ_lt_succ hk)
    have hinner : inner ℂ (incEigenstate h ψ₀ j (n + 1)) (incEigenstate h ψ₀ j (n + 1)) = 1 := by
      nth_rw 1 [incEigenstate_succ_of_pos h ψ₀ hpos0]
      rw [inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal, hadj j,
        Am_incEigenstate h hann hpos0, inner_smul_right]
      have hni : inner ℂ (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ (j + 1) n) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ih hpos_s]; norm_num
      have hd : Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos0).ne'
      rw [hni, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hd, Complex.ofReal_one]
    have hsq : ‖incEigenstate h ψ₀ j (n + 1)‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hinner
      rw [inner_self_eq_norm_sq_to_K] at hre; norm_cast at hre
    nlinarith [norm_nonneg (incEigenstate h ψ₀ j (n + 1))]

/-- Localized inner-product orthogonality `⟨ψ_j^m, ψ_j^n⟩ = δ_{mn}` along `j + (k : ℕ)`. -/
theorem inner_incEigenstate_eq_at (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j} (j : ℤ)
    (hadj : ∀ k : ℕ, ∀ u v, inner ℂ (h.Ap (j + (k : ℤ)) u) v =
      inner ℂ u (h.Am (j + (k : ℤ)) v))
    (hann : ∀ k : ℕ, h.Am (j + (k : ℤ)) (ψ₀ (j + (k : ℤ))) = 0)
    (hnorm0 : ∀ k : ℕ, ‖ψ₀ (j + (k : ℤ))‖ = 1)
    (hmono : ∀ m₁ m₂ : ℕ, m₁ < m₂ → h.lam (j + (m₁ : ℤ)) < h.lam (j + (m₂ : ℤ)))
    (m n : ℕ) :
    inner ℂ (incEigenstate h ψ₀ j m) (incEigenstate h ψ₀ j n) =
      if m = n then (1 : ℂ) else 0 := by
  have h0 := inner_incEigenstate_eq_of h j (max m n + 1) (fun k _ ↦ hadj k)
    (fun k _ ↦ hann k) (fun k _ ↦ hnorm0 k) (fun m₁ m₂ hm _ ↦ hmono m₁ m₂ hm)
    0 m n (by omega) (by omega)
  rwa [Int.natCast_zero, add_zero] at h0

/-- Localized `Orthonormal ℂ (incEigenstate h ψ₀ j)` along `j + (k : ℕ)`. -/
theorem orthonormal_incEigenstate_at (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j} (j : ℤ)
    (hadj : ∀ k : ℕ, ∀ u v, inner ℂ (h.Ap (j + (k : ℤ)) u) v =
      inner ℂ u (h.Am (j + (k : ℤ)) v))
    (hann : ∀ k : ℕ, h.Am (j + (k : ℤ)) (ψ₀ (j + (k : ℤ))) = 0)
    (hnorm0 : ∀ k : ℕ, ‖ψ₀ (j + (k : ℤ))‖ = 1)
    (hmono : ∀ m₁ m₂ : ℕ, m₁ < m₂ → h.lam (j + (m₁ : ℤ)) < h.lam (j + (m₂ : ℤ))) :
    Orthonormal ℂ (incEigenstate h ψ₀ j) :=
  orthonormal_iff_ite.mpr (inner_incEigenstate_eq_at h j hadj hann hnorm0 hmono)

/-- Orthonormality `Orthonormal ℂ (incEigenstate h ψ₀ j)` on `ℕ`. -/
theorem orthonormal_incEigenstate (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hadj : ∀ j u v, inner ℂ (h.Ap j u) v = inner ℂ u (h.Am j v))
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (hnorm0 : ∀ j, ‖ψ₀ j‖ = 1) (j : ℤ)
    (hmono : ∀ m₁ m₂ : ℕ, m₁ < m₂ → h.lam (j + (m₁ : ℤ)) < h.lam (j + (m₂ : ℤ))) :
    Orthonormal ℂ (incEigenstate h ψ₀ j) :=
  orthonormal_incEigenstate_at h j (fun k ↦ hadj (j + (k : ℤ)))
    (fun k ↦ hann (j + (k : ℤ))) (fun k ↦ hnorm0 (j + (k : ℤ))) hmono

/-- Finite-prefix orthonormality on `Fin N` when `lam` is strictly increasing up to `N`. -/
theorem orthonormal_incEigenstate_fin (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j} (j : ℤ)
    (N : ℕ)
    (hadj : ∀ k, k + 1 < N → ∀ u v, inner ℂ (h.Ap (j + (k : ℤ)) u) v =
      inner ℂ u (h.Am (j + (k : ℤ)) v))
    (hann : ∀ k < N, h.Am (j + (k : ℤ)) (ψ₀ (j + (k : ℤ))) = 0)
    (hnorm0 : ∀ k < N, ‖ψ₀ (j + (k : ℤ))‖ = 1)
    (hmono : ∀ m₁ m₂, m₁ < m₂ → m₂ < N → h.lam (j + (m₁ : ℤ)) < h.lam (j + (m₂ : ℤ))) :
    Orthonormal ℂ (fun k : Fin N ↦ incEigenstate h ψ₀ j k) := by
  rw [orthonormal_iff_ite]; intro a b
  have hab := inner_incEigenstate_eq_of h j N hadj hann hnorm0 hmono 0 a b
    (by simp [a.isLt]) (by simp [b.isLt])
  rw [Int.natCast_zero, add_zero] at hab; simpa only [Fin.ext_iff] using hab

end InnerProduct

/-! ### 3. Generalized Jaynes–Cummings Hamiltonian, Symmetry, Spectrum, and Evolution -/

section GJC

variable {V : ℤ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]

/-- Generalized Jaynes–Cummings matrix Hamiltonian `ℋ_j(δ, β)` acting on `V (j + 1) × V j`. -/
def gJCHam (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.H (j + 1) + (δ : ℂ) • LinearMap.id)
    ((β : ℂ) • h.Am j) ((β : ℂ) • h.Ap j) (h.H j - (δ : ℂ) • LinearMap.id)

/-- Defining equality for `gJCHam`. -/
theorem gJCHam_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    gJCHam h j δ β =
      blockOp (h.H (j + 1) + (δ : ℂ) • LinearMap.id)
        ((β : ℂ) • h.Am j) ((β : ℂ) • h.Ap j) (h.H j - (δ : ℂ) • LinearMap.id) :=
  gJCHam.eq_1 h j δ β

/-- Componentwise evaluation of `gJCHam`. -/
@[simp] theorem gJCHam_apply (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V (j + 1)) (v : V j) :
    gJCHam h j δ β (u, v) =
      (h.H (j + 1) u + (δ : ℂ) • u + (β : ℂ) • h.Am j v,
        (β : ℂ) • h.Ap j u + (h.H j v - (δ : ℂ) • v)) := by
  rw [gJCHam_def, blockOp_apply]; simp

/-- Excitation number symmetry operator `𝒩_j = diag(H_{j+1}, H_j)`. -/
def excitationNum (h : IncreasingHierarchy V) (j : ℤ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.H (j + 1)) 0 0 (h.H j)

/-- Defining equality for `excitationNum`. -/
theorem excitationNum_def (h : IncreasingHierarchy V) (j : ℤ) :
    excitationNum h j = blockOp (h.H (j + 1)) 0 0 (h.H j) := excitationNum.eq_1 h j

/-- Componentwise evaluation of `excitationNum`. -/
@[simp] theorem excitationNum_apply (h : IncreasingHierarchy V) (j : ℤ)
    (u : V (j + 1)) (v : V j) :
    excitationNum h j (u, v) = (h.H (j + 1) u, h.H j v) := by
  rw [excitationNum_def, blockOp_apply]; simp

/-- Symmetry `[𝒩_j, ℋ_j] = 0`: `excitationNum h j` commutes with `gJCHam h j δ β`. -/
theorem commute_excitationNum_gJCHam (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    excitationNum h j ∘ₗ gJCHam h j δ β = gJCHam h j δ β ∘ₗ excitationNum h j := by
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, excitationNum_apply, gJCHam_apply, map_add, map_sub, map_smul]
  ext <;> simp only [h.intertwine_Am_apply j, h.intertwine_Ap_apply j]

/-- Invariant excitation subspace `V_{n+1}`: `𝒩_j` acts by `λ_{j+n+1}` on `twoStateMap`. -/
theorem excitationNum_twoStateMap (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (j : ℤ) (n : ℕ) (c : Fin 2 → ℂ) :
    excitationNum h j
        (twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1)) c) =
      (h.lam (j + ((n + 1 : ℕ) : ℤ)) : ℂ) •
        twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1)) c := by
  rw [twoStateMap_def, excitationNum_apply, map_smul, map_smul, H_incEigenstate h hann (j + 1) n,
    H_incEigenstate h hann j (n + 1)]
  have hidx : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hidx]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_smul, mul_comm]

/-- Action of `gJCHam h j δ β` on `V_{n+1}` reduces to `twoStateMatrix`. -/
theorem gJCHam_twoStateMap (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β : ℝ) (c : Fin 2 → ℂ) :
    gJCHam h j δ β
        (twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1)) c) =
      twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1))
        (twoStateMatrix (h.lam (j + ((n + 1 : ℕ) : ℤ))) δ
          (β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) *ᵥ c) := by
  have hidx : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [twoStateMap_def, twoStateMap_def, gJCHam_apply]
  simp only [map_smul, H_incEigenstate h hann (j + 1) n, H_incEigenstate h hann j (n + 1),
    hidx, Am_incEigenstate h hann hpos, Ap_incEigenstate h ψ₀ hpos]
  ext
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateMatrix_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, smul_smul, ← add_smul, Complex.ofReal_add, Complex.ofReal_mul]
    congr 1; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateMatrix_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, smul_smul, ← sub_smul, ← add_smul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    congr 1; ring

/-- Linear-map form of `gJCHam_twoStateMap`. -/
theorem gJCHam_comp_twoStateMap (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β : ℝ) :
    gJCHam h j δ β ∘ₗ
        twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1)) =
      twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1)) ∘ₗ
        Matrix.mulVecLin (twoStateMatrix (h.lam (j + ((n + 1 : ℕ) : ℤ))) δ
          (β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))) :=
  LinearMap.ext fun c ↦ gJCHam_twoStateMap h hann hpos δ β c

/-- Dressed eigenenergies `ε_j^{n,±} = λ_{j+n} + sgn * √(δ² + β² (λ_{j+n} - λ_j))`. -/
noncomputable def dressedEnergy (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (n : ℕ) (sgn : ℝ) : ℝ :=
  h.lam (j + (n : ℤ)) + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + (n : ℤ)) - h.lam j))

/-- Defining equality for `dressedEnergy`. -/
theorem dressedEnergy_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    dressedEnergy h j δ β n sgn =
      h.lam (j + (n : ℤ)) + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + (n : ℤ)) - h.lam j)) :=
  dressedEnergy.eq_1 h j δ β n sgn

/-- Dressed eigenstates `Ψ_j^{n,±}` of `gJCHam h j δ β` (`0 ↦ (0, ψ₀ j)`). -/
noncomputable def dressedState (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) : V (j + 1) × V j :=
  match n with
  | 0 => (0, ψ₀ j)
  | n + 1 =>
    let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))
    (((δ + sgn * R : ℝ) : ℂ) • incEigenstate h ψ₀ (j + 1) n,
      ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ) •
        incEigenstate h ψ₀ j (n + 1))

/-- Defining equality for `dressedState`. -/
theorem dressedState_def (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    dressedState h ψ₀ j δ β n sgn = match n with
      | 0 => (0, ψ₀ j)
      | n + 1 =>
        let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))
        (((δ + sgn * R : ℝ) : ℂ) • incEigenstate h ψ₀ (j + 1) n,
          ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ) •
            incEigenstate h ψ₀ j (n + 1)) := by
  cases n <;> [exact dressedState.eq_1 h ψ₀ j δ β sgn; exact dressedState.eq_2 h ψ₀ j δ β sgn _]

/-- Ground case `dressedState h ψ₀ j δ β 0 sgn = (0, ψ₀ j)`. -/
@[simp] theorem dressedState_zero (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β sgn : ℝ) : dressedState h ψ₀ j δ β 0 sgn = (0, ψ₀ j) :=
  dressedState.eq_1 h ψ₀ j δ β sgn

/-- Excited case `dressedState h ψ₀ j δ β (n + 1) sgn`. -/
theorem dressedState_succ (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    dressedState h ψ₀ j δ β (n + 1) sgn =
      (((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) :
          ℝ) : ℂ) • incEigenstate h ψ₀ (j + 1) n,
        ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ) •
          incEigenstate h ψ₀ j (n + 1)) :=
  dressedState.eq_2 h ψ₀ j δ β sgn n

/-- Representation of `dressedState h ψ₀ j δ β (n + 1) sgn` as `twoStateMap`. -/
theorem dressedState_eq_twoStateMap (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    dressedState h ψ₀ j δ β (n + 1) sgn =
      twoStateMap (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1))
        ![((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 *
            (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) : ℝ) : ℂ),
          ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ)] := by
  rw [dressedState_succ, twoStateMap_def]; simp

private lemma twoStateMatrix_mulVec_eigenvec (E δ off sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (hnonneg : 0 ≤ δ ^ 2 + off ^ 2) :
    let R := Real.sqrt (δ ^ 2 + off ^ 2)
    twoStateMatrix E δ off *ᵥ ![((δ + sgn * R : ℝ) : ℂ), (off : ℂ)] =
      ((E + sgn * R : ℝ) : ℂ) • ![((δ + sgn * R : ℝ) : ℂ), (off : ℂ)] := by
  intro R
  have hRsq : R ^ 2 = δ ^ 2 + off ^ 2 := Real.sq_sqrt hnonneg
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateMatrix_apply, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    norm_cast
    calc (E + δ) * (δ + sgn * R) + off * off
        = E * (δ + sgn * R) + δ * sgn * R + sgn ^ 2 * R ^ 2 := by
          rw [hRsq, hsgn_sq, one_mul]; ring
      _ = (E + sgn * R) * (δ + sgn * R) := by ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateMatrix_apply, Fin.isValue,
      ↓reduceIte, Fin.mk_one, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    norm_cast; ring

/-- Dressed-state eigenvalue equation `ℋ_j Ψ_j^{n+1,±} = ε_j^{n+1,±} Ψ_j^{n+1,±}`. -/
theorem gJCHam_dressedState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    gJCHam h j δ β (dressedState h ψ₀ j δ β (n + 1) sgn) =
      (dressedEnergy h j δ β (n + 1) sgn : ℂ) • dressedState h ψ₀ j δ β (n + 1) sgn := by
  have hsq : (β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) ^ 2 =
      β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
  have hnonneg : 0 ≤ δ ^ 2 +
      (β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) ^ 2 := by positivity
  rw [dressedState_eq_twoStateMap, gJCHam_twoStateMap h hann hpos, dressedEnergy_def, ← hsq,
    twoStateMatrix_mulVec_eigenvec _ δ _ sgn hsgn hnonneg, map_smul]

/-- Excitation-number eigenvalue equation `𝒩_j Ψ_j^{n+1,±} = λ_{j+n+1} Ψ_j^{n+1,±}`. -/
theorem excitationNum_dressedState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    excitationNum h j (dressedState h ψ₀ j δ β (n + 1) sgn) =
      (h.lam (j + ((n + 1 : ℕ) : ℤ)) : ℂ) • dressedState h ψ₀ j δ β (n + 1) sgn := by
  rw [dressedState_eq_twoStateMap, excitationNum_twoStateMap h hann]

/-- Ground-state eigenvalue equation `ℋ_j (0, ψ₀ j) = (λ_j - δ) (0, ψ₀ j)`. -/
theorem gJCHam_groundState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    {j : ℤ} (hann : h.Am j (ψ₀ j) = 0) (δ β : ℝ) :
    gJCHam h j δ β (0, ψ₀ j) = ((h.lam j - δ : ℝ) : ℂ) • (0, ψ₀ j) := by
  have hH0 : h.H j (ψ₀ j) = (h.lam j : ℂ) • ψ₀ j := by rw [h.factor_right j]; simp [hann]
  rw [gJCHam_apply, hann, hH0]; ext <;> simp [sub_smul, Complex.ofReal_sub]

/-- Ground-state excitation-number eigenvalue `𝒩_j (0, ψ₀ j) = λ_j (0, ψ₀ j)`. -/
theorem excitationNum_groundState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    {j : ℤ} (hann : h.Am j (ψ₀ j) = 0) :
    excitationNum h j (0, ψ₀ j) = (h.lam j : ℂ) • (0, ψ₀ j) := by
  have hH0 : h.H j (ψ₀ j) = (h.lam j : ℂ) • ψ₀ j := by rw [h.factor_right j]; simp [hann]
  rw [excitationNum_apply, hH0]; ext <;> simp

/-- Fock initial-state decomposition `(ψ_{j+1}^n, 0) = (2 b)⁻¹ • (Ψ_j^{n+1,+} - Ψ_j^{n+1,-})`. -/
theorem twoStateMap_fst_eq_dressedState_sub (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    {j : ℤ} {n : ℕ} (δ β : ℝ)
    (hb : 0 < δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) :
    (incEigenstate h ψ₀ (j + 1) n, (0 : V j)) =
      ((2 * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)))⁻¹ : ℂ) •
        (dressedState h ψ₀ j δ β (n + 1) 1 - dressedState h ψ₀ j δ β (n + 1) (-1)) := by
  set b := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))
  have hbne : b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hcoeff : ((2 * b)⁻¹ : ℂ) * (((δ + 1 * b : ℝ) : ℂ) - ((δ + -1 * b : ℝ) : ℂ)) = 1 := by
    exact_mod_cast (by field_simp [hbne]; ring : (2 * b)⁻¹ * ((δ + 1 * b) - (δ + -1 * b)) = 1)
  rw [dressedState_succ, dressedState_succ]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_sub]
    rw [smul_sub, smul_smul, smul_smul, ← sub_smul, ← mul_sub, hcoeff, one_smul]
  · simp only [Prod.smul_snd, Prod.snd_sub, sub_self, smul_zero]

/-- Exact time-evolved superposition of dressed eigenstates for `twoStateEvolution`. -/
theorem twoStateEvolution_dressed_eq (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    {j : ℤ} {n : ℕ} (δ β t : ℝ) (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)
    (hb : 0 < δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) :
    let u := incEigenstate h ψ₀ (j + 1) n
    let v := incEigenstate h ψ₀ j (n + 1)
    let E := h.lam (j + ((n + 1 : ℕ) : ℤ))
    let off := β * Real.sqrt (E - h.lam j)
    let b := Real.sqrt (δ ^ 2 + β ^ 2 * (E - h.lam j))
    twoStateMap u v (twoStateEvolution E δ off t) =
      ((1 / (2 * b : ℝ) : ℝ) : ℂ) •
        (Complex.exp (-I * (t : ℂ) * (dressedEnergy h j δ β (n + 1) 1 : ℂ)) •
            dressedState h ψ₀ j δ β (n + 1) 1 -
          Complex.exp (-I * (t : ℂ) * (dressedEnergy h j δ β (n + 1) (-1) : ℂ)) •
            dressedState h ψ₀ j δ β (n + 1) (-1)) := by
  intro u v E off b
  have hoff_sq : off ^ 2 = β ^ 2 * (E - h.lam j) := by
    rw [show off = β * Real.sqrt (E - h.lam j) from rfl, mul_pow, Real.sq_sqrt hpos.le]
  have hpos_off : 0 < δ ^ 2 + off ^ 2 := by rw [hoff_sq]; exact hb
  rw [twoStateEvolution_eq_dressed_superposition E δ off t hpos_off, hoff_sq, map_smul, map_sub,
    map_smul, map_smul, dressedState_eq_twoStateMap, dressedState_eq_twoStateMap,
    dressedEnergy_def, dressedEnergy_def]
  simp only [u, v, b, E, off, one_mul, neg_mul, Complex.ofReal_add, Complex.ofReal_neg,
    sub_eq_add_neg]

section Evolution

variable {V : ℤ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]

/-- Lift of `gJCHam h j δ β` to `WithLp 2 (V (j + 1) × V j)`. -/
def gJCHamLp (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    WithLp 2 (V (j + 1) × V j) →ₗ[ℂ] WithLp 2 (V (j + 1) × V j) :=
  (WithLp.linearEquiv 2 ℂ (V (j + 1) × V j)).symm.toLinearMap ∘ₗ
    gJCHam h j δ β ∘ₗ (WithLp.linearEquiv 2 ℂ (V (j + 1) × V j)).toLinearMap

/-- Defining equality for `gJCHamLp`. -/
theorem gJCHamLp_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    gJCHamLp h j δ β =
      (WithLp.linearEquiv 2 ℂ (V (j + 1) × V j)).symm.toLinearMap ∘ₗ
        gJCHam h j δ β ∘ₗ (WithLp.linearEquiv 2 ℂ (V (j + 1) × V j)).toLinearMap :=
  gJCHamLp.eq_1 h j δ β

/-- Evaluation of `gJCHamLp` on `WithLp.toLp 2 (u, v)`. -/
@[simp] theorem gJCHamLp_apply (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V (j + 1)) (v : V j) :
    gJCHamLp h j δ β (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (gJCHam h j δ β (u, v)) := by
  rw [gJCHamLp_def]; rfl

/-- Action of `gJCHamLp` on `twoStateLp` in the excitation sector `V_{n+1}`. -/
theorem gJCHamLp_twoStateLp (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β : ℝ) (c : Fin 2 → ℂ) :
    gJCHamLp h j δ β
        (twoStateLp (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1)) c) =
      twoStateLp (incEigenstate h ψ₀ (j + 1) n) (incEigenstate h ψ₀ j (n + 1))
        (twoStateMatrix (h.lam (j + ((n + 1 : ℕ) : ℤ))) δ
          (β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) *ᵥ c) := by
  rw [twoStateLp_def, twoStateLp_def, gJCHamLp_apply, ← twoStateMap_def, ← twoStateMap_def,
    gJCHam_twoStateMap h hann hpos δ β c]

/-- Schrödinger evolution ODE `∂_t Ψ(t) = -i ℋ_j Ψ(t)` in `WithLp 2 (V (j + 1) × V j)`. -/
theorem hasDerivAt_twoStateLp_evolution (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β t : ℝ) :
    let u := incEigenstate h ψ₀ (j + 1) n
    let v := incEigenstate h ψ₀ j (n + 1)
    let E := h.lam (j + ((n + 1 : ℕ) : ℤ))
    let off := β * Real.sqrt (E - h.lam j)
    HasDerivAt (fun s ↦ twoStateLp u v (twoStateEvolution E δ off s))
      ((-I) • gJCHamLp h j δ β (twoStateLp u v (twoStateEvolution E δ off t))) t := by
  intro u v E off
  let L : (Fin 2 → ℂ) →L[ℝ] WithLp 2 (V (j + 1) × V j) :=
    (twoStateLp u v).toContinuousLinearMap.restrictScalars ℝ
  refine (HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt
    (hasDerivAt_twoStateEvolution E δ off t)).congr_deriv ?_
  change twoStateLp u v ((-I) • (twoStateMatrix E δ off *ᵥ twoStateEvolution E δ off t)) =
    (-I) • gJCHamLp h j δ β (twoStateLp u v (twoStateEvolution E δ off t))
  rw [map_smul, gJCHamLp_twoStateLp h hann hpos δ β]

/-- Initial condition at `t = 0`: `twoStateLp u v (twoStateEvolution E δ off 0) = (u, 0)`. -/
theorem twoStateLp_evolution_eval_zero (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (n : ℕ) (δ β : ℝ) :
    let u := incEigenstate h ψ₀ (j + 1) n
    let v := incEigenstate h ψ₀ j (n + 1)
    let E := h.lam (j + ((n + 1 : ℕ) : ℤ))
    let off := β * Real.sqrt (E - h.lam j)
    twoStateLp u v (twoStateEvolution E δ off 0) = WithLp.toLp 2 (u, (0 : V j)) := by simp

/-- Exact atomic inversion `⟨Ψ(t) | σ₃ | Ψ(t)⟩` starting from `(ψ_{j+1}^n, 0)`
when `0 < δ² + β² (λ_{j+n+1} - λ_j)`. -/
theorem twoStateLp_incEigenstate_atomicInversion (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hadj : ∀ j u v, inner ℂ (h.Ap j u) v = inner ℂ u (h.Am j v))
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (hnorm0 : ∀ j, ‖ψ₀ j‖ = 1) {j : ℤ} {n : ℕ}
    (hpos : ∀ k < n + 1, 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam (j + (k : ℤ)))
    (δ β t : ℝ)
    (hb : 0 < δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) :
    let u := incEigenstate h ψ₀ (j + 1) n
    let v := incEigenstate h ψ₀ j (n + 1)
    let E := h.lam (j + ((n + 1 : ℕ) : ℤ))
    let off := β * Real.sqrt (E - h.lam j)
    let R := Real.sqrt (δ ^ 2 + β ^ 2 * (E - h.lam j))
    inner ℂ (twoStateLp u v (twoStateEvolution E δ off t))
        (sigma3Lp (V (j + 1)) (V j) (twoStateLp u v (twoStateEvolution E δ off t))) =
      (((δ ^ 2 + β ^ 2 * (E - h.lam j) * Real.cos (2 * R * t)) /
        (δ ^ 2 + β ^ 2 * (E - h.lam j)) : ℝ) : ℂ) := by
  intro u v E off R
  have hpos0 : 0 < E - h.lam j := by simpa [E] using hpos 0 (Nat.zero_lt_succ n)
  have hpos_u : ∀ k < n, 0 < h.lam ((j + 1) + (n : ℤ)) - h.lam ((j + 1) + (k : ℤ)) := by
    intro k hk
    have h1 : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (j + 1) + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]; exact hpos (k + 1) (Nat.succ_lt_succ hk)
  have hu := norm_incEigenstate h hadj hann hnorm0 hpos_u
  have hv := norm_incEigenstate h hadj hann hnorm0 hpos
  have hoff_sq : off ^ 2 = β ^ 2 * (E - h.lam j) := by
    rw [show off = β * Real.sqrt (E - h.lam j) from rfl, mul_pow, Real.sq_sqrt hpos0.le]
  have hpos_off : 0 < δ ^ 2 + off ^ 2 := by rw [hoff_sq]; exact hb
  rw [twoStateLp_evolution_atomicInversion hu hv E δ off t hpos_off, hoff_sq]

/-- Degenerate atomic inversion `⟨Ψ(t) | σ₃ | Ψ(t)⟩ = 1` when `δ = 0` and `β = 0`. -/
theorem twoStateLp_incEigenstate_atomicInversion_zero (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hadj : ∀ j u v, inner ℂ (h.Ap j u) v = inner ℂ u (h.Am j v))
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (hnorm0 : ∀ j, ‖ψ₀ j‖ = 1) {j : ℤ} {n : ℕ}
    (hpos : ∀ k < n + 1, 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam (j + (k : ℤ))) (t : ℝ) :
    let u := incEigenstate h ψ₀ (j + 1) n
    let v := incEigenstate h ψ₀ j (n + 1)
    let E := h.lam (j + ((n + 1 : ℕ) : ℤ))
    inner ℂ (twoStateLp u v (twoStateEvolution E 0 0 t))
        (sigma3Lp (V (j + 1)) (V j) (twoStateLp u v (twoStateEvolution E 0 0 t))) = (1 : ℂ) := by
  intro u v E
  have hpos_u : ∀ k < n, 0 < h.lam ((j + 1) + (n : ℤ)) - h.lam ((j + 1) + (k : ℤ)) := by
    intro k hk
    have h1 : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (j + 1) + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]; exact hpos (k + 1) (Nat.succ_lt_succ hk)
  exact twoStateLp_evolution_atomicInversion_zero
    (norm_incEigenstate h hadj hann hnorm0 hpos_u)
    (norm_incEigenstate h hadj hann hnorm0 hpos) E t

end Evolution

/-! ### 4. Subsection 2.1 Option 1: Matrix Intertwining and Partner Hierarchy -/

/-- `k`-partner detuning parameter `δ_{j+k} = √(δ² + β² (λ_{j+k} - λ_j))`. -/
noncomputable def incPartnerDetuning (h : IncreasingHierarchy V) (j : ℤ)
    (δ β : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + k) - h.lam j))

/-- Defining equality for `incPartnerDetuning`. -/
theorem incPartnerDetuning_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℤ) :
    incPartnerDetuning h j δ β k = Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + k) - h.lam j)) :=
  incPartnerDetuning.eq_1 h j δ β k

/-- At `k = 0`, `incPartnerDetuning h j δ β 0 = |δ|`. -/
theorem incPartnerDetuning_zero (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    incPartnerDetuning h j δ β 0 = |δ| := by
  simp [incPartnerDetuning_def, Real.sqrt_sq_eq_abs]

/-- At `k = 0` with `0 ≤ δ`, `incPartnerDetuning h j δ β 0 = δ`. -/
theorem incPartnerDetuning_zero_of_nonneg (h : IncreasingHierarchy V) (j : ℤ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) : incPartnerDetuning h j δ β 0 = δ := by
  rw [incPartnerDetuning_zero, abs_of_nonneg hδ]

/-- Matrix intertwining scalar parameter `K_j = (δ - δ_{j+1}) / β`. -/
noncomputable def incIntertwineK (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) : ℝ :=
  (δ - incPartnerDetuning h j δ β 1) / β

/-- Defining equality for `incIntertwineK`. -/
theorem incIntertwineK_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    incIntertwineK h j δ β = (δ - incPartnerDetuning h j δ β 1) / β :=
  incIntertwineK.eq_1 h j δ β

/-- Option 1 matrix intertwining operator `𝒜_j^+ = [[A_{j+1}^+, K_j], [0, A_j^+]]`. -/
noncomputable def incMatrixAp (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V ((j + 1) + 1) × V (j + 1)) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.Ap (j + 1)) ((incIntertwineK h j δ β : ℂ) • LinearMap.id) 0 (h.Ap j)

/-- Defining equality for `incMatrixAp`. -/
theorem incMatrixAp_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    incMatrixAp h j δ β =
      blockOp (h.Ap (j + 1)) ((incIntertwineK h j δ β : ℂ) • LinearMap.id) 0 (h.Ap j) :=
  incMatrixAp.eq_1 h j δ β

/-- Componentwise evaluation of `incMatrixAp`. -/
@[simp] theorem incMatrixAp_apply (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V ((j + 1) + 1)) (v : V (j + 1)) :
    incMatrixAp h j δ β (u, v) =
      (h.Ap (j + 1) u + (incIntertwineK h j δ β : ℂ) • v, h.Ap j v) := by
  rw [incMatrixAp_def, blockOp_apply]; simp

/-- Option 1 matrix intertwining operator `𝒜_j^- = [[A_{j+1}^-, 0], [K_j, A_j^-]]`. -/
noncomputable def incMatrixAm (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V ((j + 1) + 1) × V (j + 1)) :=
  blockOp (h.Am (j + 1)) 0 ((incIntertwineK h j δ β : ℂ) • LinearMap.id) (h.Am j)

/-- Defining equality for `incMatrixAm`. -/
theorem incMatrixAm_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    incMatrixAm h j δ β =
      blockOp (h.Am (j + 1)) 0 ((incIntertwineK h j δ β : ℂ) • LinearMap.id) (h.Am j) :=
  incMatrixAm.eq_1 h j δ β

/-- Componentwise evaluation of `incMatrixAm`. -/
@[simp] theorem incMatrixAm_apply (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V (j + 1)) (v : V j) :
    incMatrixAm h j δ β (u, v) =
      (h.Am (j + 1) u, (incIntertwineK h j δ β : ℂ) • u + h.Am j v) := by
  rw [incMatrixAm_def, blockOp_apply]; simp

private lemma intertwine_K_mul_add (h : IncreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam j)) :
    (incIntertwineK h j δ β : ℂ) * ((δ : ℂ) + (incPartnerDetuning h j δ β 1 : ℂ)) +
        (β : ℂ) * ((h.lam (j + 1) : ℂ) - (h.lam j : ℂ)) = 0 := by
  rw [incIntertwineK_def, incPartnerDetuning_def]
  have hsq := Real.sq_sqrt hnonneg
  norm_cast; field_simp [hβ]; linear_combination -hsq

private lemma intertwine_beta_mul_K (h : IncreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) :
    (β : ℂ) * (incIntertwineK h j δ β : ℂ) =
      (δ : ℂ) - (incPartnerDetuning h j δ β 1 : ℂ) := by
  rw [incIntertwineK_def]; norm_cast; field_simp [hβ]

private lemma intertwine_block_offdiag (h : IncreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam j))
    (v : V (j + 1)) :
    (incIntertwineK h j δ β : ℂ) • h.H (j + 1) v +
        ((δ : ℂ) * (incIntertwineK h j δ β : ℂ)) • v +
        (β : ℂ) • h.Am j (h.Ap j v) =
      (β : ℂ) • h.Ap (j + 1) (h.Am (j + 1) v) +
        ((incIntertwineK h j δ β : ℂ) • h.H (j + 1) v -
          ((incIntertwineK h j δ β : ℂ) * (incPartnerDetuning h j δ β 1 : ℂ)) • v) := by
  have hK := intertwine_K_mul_add h j hβ hnonneg
  have hfl := LinearMap.congr_fun (h.factor_left_eq_factor_right_succ j) v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hfl
  have hAmAp : h.Am j (h.Ap j v) = h.Ap (j + 1) (h.Am (j + 1) v) +
      ((h.lam (j + 1) : ℂ) - (h.lam j : ℂ)) • v := by
    rw [eq_sub_of_add_eq hfl, sub_smul]; abel
  have hrem : (δ : ℂ) * (incIntertwineK h j δ β : ℂ) +
      (β : ℂ) * ((h.lam (j + 1) : ℂ) - (h.lam j : ℂ)) =
      -((incIntertwineK h j δ β : ℂ) * (incPartnerDetuning h j δ β 1 : ℂ)) := by
    linear_combination hK
  rw [hAmAp, smul_add, smul_smul, add_assoc ((incIntertwineK h j δ β : ℂ) • h.H (j + 1) v),
    add_left_comm (((δ : ℂ) * (incIntertwineK h j δ β : ℂ)) • v), ← add_smul, hrem, neg_smul,
    sub_eq_add_neg]
  abel

/-- Option 1 matrix intertwining `ℋ_j(δ, β) ∘ 𝒜_j^+ = 𝒜_j^+ ∘ ℋ_{j+1}(δ_{j+1}, β)`. -/
theorem gJCHam_comp_incMatrixAp (h : IncreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam j)) :
    gJCHam h j δ β ∘ₗ incMatrixAp h j δ β =
      incMatrixAp h j δ β ∘ₗ gJCHam h (j + 1) (incPartnerDetuning h j δ β 1) β := by
  have hb : (incIntertwineK h j δ β : ℂ) * (β : ℂ) +
      (incPartnerDetuning h j δ β 1 : ℂ) = (δ : ℂ) := by
    linear_combination intertwine_beta_mul_K h j (δ := δ) hβ
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, gJCHam_apply, incMatrixAp_apply, map_add, map_sub, map_smul,
    smul_add, smul_smul, h.intertwine_Ap_apply (j + 1), h.intertwine_Ap_apply j]
  rw [Prod.mk.injEq]; constructor
  · have hob := intertwine_block_offdiag h j hβ hnonneg v
    have hu : (δ : ℂ) • h.Ap (j + 1) u =
        (incPartnerDetuning h j δ β 1 : ℂ) • h.Ap (j + 1) u +
          ((incIntertwineK h j δ β : ℂ) * (β : ℂ)) • h.Ap (j + 1) u := by
      rw [← add_smul, add_comm (incPartnerDetuning h j δ β 1 : ℂ) _, hb]
    calc _ = h.H (j + 1) (h.Ap (j + 1) u) + (δ : ℂ) • h.Ap (j + 1) u +
          ((incIntertwineK h j δ β : ℂ) • h.H (j + 1) v +
            ((δ : ℂ) * (incIntertwineK h j δ β : ℂ)) • v + (β : ℂ) • h.Am j (h.Ap j v)) := by
          abel
      _ = _ := by rw [hu, hob, smul_sub, smul_smul]; abel
  · rw [← hb, add_smul, mul_comm (β : ℂ)]; abel

/-- Option 1 matrix intertwining `𝒜_j^- ∘ ℋ_j(δ, β) = ℋ_{j+1}(δ_{j+1}, β) ∘ 𝒜_j^-`. -/
theorem incMatrixAm_comp_gJCHam (h : IncreasingHierarchy V) (j : ℤ) {δ β : ℝ}
    (hβ : β ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + 1) - h.lam j)) :
    incMatrixAm h j δ β ∘ₗ gJCHam h j δ β =
      gJCHam h (j + 1) (incPartnerDetuning h j δ β 1) β ∘ₗ incMatrixAm h j δ β := by
  have hb : (β : ℂ) * (incIntertwineK h j δ β : ℂ) +
      (incPartnerDetuning h j δ β 1 : ℂ) = (δ : ℂ) := by
    linear_combination intertwine_beta_mul_K h j (δ := δ) hβ
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, gJCHam_apply, incMatrixAm_apply, map_add, map_sub, map_smul,
    smul_add, smul_smul, ← h.intertwine_Am_apply (j + 1), ← h.intertwine_Am_apply j]
  rw [Prod.mk.injEq]; constructor
  · rw [← hb, add_smul]; abel
  · have hv : ((incIntertwineK h j δ β : ℂ) * (β : ℂ)) • h.Am j v - (δ : ℂ) • h.Am j v =
        -((incPartnerDetuning h j δ β 1 : ℂ) • h.Am j v) := by
      rw [← hb, add_smul, mul_comm (β : ℂ)]; abel
    have hob := intertwine_block_offdiag h j hβ hnonneg u
    calc _ = ((incIntertwineK h j δ β : ℂ) • h.H (j + 1) u +
            ((δ : ℂ) * (incIntertwineK h j δ β : ℂ)) • u + (β : ℂ) • h.Am j (h.Ap j u)) +
          (h.H (j + 1) (h.Am j v) +
            (((incIntertwineK h j δ β : ℂ) * (β : ℂ)) • h.Am j v - (δ : ℂ) • h.Am j v)) := by
          rw [mul_comm (incIntertwineK h j δ β : ℂ) (δ : ℂ)]; abel
      _ = _ := by
          rw [hob, hv, mul_comm (incPartnerDetuning h j δ β 1 : ℂ) (incIntertwineK h j δ β : ℂ)]
          abel

/-- The `k`-partner generalized JC Hamiltonian `ℋ̃_j^{(k)} = ℋ_{j+k}(δ_{j+k}, β)`. -/
noncomputable def incPartnerHam (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (k : ℤ) : (V ((j + k) + 1) × V (j + k)) →ₗ[ℂ] (V ((j + k) + 1) × V (j + k)) :=
  gJCHam h (j + k) (incPartnerDetuning h j δ β k) β

/-- Defining equality for `incPartnerHam`. -/
theorem incPartnerHam_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℤ) :
    incPartnerHam h j δ β k = gJCHam h (j + k) (incPartnerDetuning h j δ β k) β :=
  incPartnerHam.eq_1 h j δ β k

/-- Componentwise evaluation of `incPartnerHam`. -/
@[simp] theorem incPartnerHam_apply (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℤ)
    (u : V ((j + k) + 1)) (v : V (j + k)) :
    incPartnerHam h j δ β k (u, v) =
      gJCHam h (j + k) (incPartnerDetuning h j δ β k) β (u, v) := by
  rw [incPartnerHam_def]

/-- At `k = 0` with `0 ≤ δ`, `incPartnerHam h j δ β 0 = gJCHam h (j + 0) δ β`. -/
theorem incPartnerHam_zero (h : IncreasingHierarchy V) (j : ℤ) {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) :
    incPartnerHam h j δ β 0 = gJCHam h (j + 0) δ β := by
  rw [incPartnerHam_def, incPartnerDetuning_zero_of_nonneg h j hδ β]

/-- Additive cocycle consistency `δ_{(j+k₁)+k₂} = δ_{j+(k₁+k₂)}`. -/
theorem incPartnerDetuning_add (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k₁ k₂ : ℤ)
    (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + k₁) - h.lam j)) :
    incPartnerDetuning h (j + k₁) (incPartnerDetuning h j δ β k₁) β k₂ =
      incPartnerDetuning h j δ β (k₁ + k₂) := by
  rw [incPartnerDetuning_def, incPartnerDetuning_def, incPartnerDetuning_def,
    Real.sq_sqrt hnonneg, add_assoc]
  congr 2; ring

/-- Inductive step intertwining from partner `k` to partner `k + 1`. -/
theorem incPartnerHam_step_intertwine (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℤ)
    (hβ : β ≠ 0) (hk : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + k) - h.lam j))
    (hsucc : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + (k + 1)) - h.lam j)) :
    incPartnerHam h j δ β k ∘ₗ
        incMatrixAp h (j + k) (incPartnerDetuning h j δ β k) β =
      incMatrixAp h (j + k) (incPartnerDetuning h j δ β k) β ∘ₗ
        gJCHam h ((j + k) + 1) (incPartnerDetuning h j δ β (k + 1)) β := by
  have hnonneg' : 0 ≤ (incPartnerDetuning h j δ β k) ^ 2 +
      β ^ 2 * (h.lam ((j + k) + 1) - h.lam (j + k)) := by
    rw [incPartnerDetuning_def, Real.sq_sqrt hk]
    simpa [add_assoc, sub_eq_add_neg, mul_add, add_left_comm, add_comm] using hsucc
  rw [incPartnerHam_def, gJCHam_comp_incMatrixAp h (j + k) hβ hnonneg',
    incPartnerDetuning_add h j δ β k 1 hk]

/-- Isospectrality of `k`-partner Hamiltonian: `ε_{j+k}^{n,±}(δ_{j+k}) = ε_j^{k+n,±}(δ)`. -/
theorem incPartnerHam_isospectral (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k n : ℕ)
    (sgn : ℝ) (hnonneg : 0 ≤ δ ^ 2 + β ^ 2 * (h.lam (j + (k : ℤ)) - h.lam j)) :
    dressedEnergy h (j + (k : ℤ)) (incPartnerDetuning h j δ β k) β n sgn =
      dressedEnergy h j δ β (k + n) sgn := by
  rw [dressedEnergy_def, dressedEnergy_def, incPartnerDetuning_def, Real.sq_sqrt hnonneg]
  have hidx : (j + (k : ℤ)) + (n : ℤ) = j + ((k + n : ℕ) : ℤ) := by push_cast; ring
  rw [hidx]; congr 2; ring

/-- Ground-state energy correspondence for the `k`-partner Hamiltonian:
`λ_{j+k} - δ_{j+k} = ε_j^{k,-}`. -/
theorem incPartnerHam_groundEnergy_eq (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) (k : ℕ) :
    h.lam (j + (k : ℤ)) - incPartnerDetuning h j δ β k = dressedEnergy h j δ β k (-1) := by
  rw [incPartnerDetuning_def, dressedEnergy_def]; ring

/-- Special resonant case `δ = 0`, `λ_j = 0`: `δ_{j+k} = |β| √(λ_{j+k})`. -/
theorem incPartnerDetuning_resonant (h : IncreasingHierarchy V) {j : ℤ}
    (hlam : h.lam j = 0) (β : ℝ) (k : ℤ) :
    incPartnerDetuning h j 0 β k = |β| * Real.sqrt (h.lam (j + k)) := by
  rw [incPartnerDetuning_def, hlam]
  simp [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]

/-! ### 5. Subsection 2.1 Option 2: Anti-gJC Intertwining and Repaired Identities -/

/-- Anti-gJC matrix Hamiltonian `ℋ_j^a(δ, β)` acting on `V j × V (j + 1)`. -/
def antiGJCHam (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.H j + (δ : ℂ) • LinearMap.id)
    ((β : ℂ) • h.Ap j) ((β : ℂ) • h.Am j) (h.H (j + 1) - (δ : ℂ) • LinearMap.id)

/-- Defining equality for `antiGJCHam`. -/
theorem antiGJCHam_def (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    antiGJCHam h j δ β =
      blockOp (h.H j + (δ : ℂ) • LinearMap.id)
        ((β : ℂ) • h.Ap j) ((β : ℂ) • h.Am j) (h.H (j + 1) - (δ : ℂ) • LinearMap.id) :=
  antiGJCHam.eq_1 h j δ β

/-- Componentwise evaluation of `antiGJCHam`. -/
@[simp] theorem antiGJCHam_apply (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ)
    (u : V j) (v : V (j + 1)) :
    antiGJCHam h j δ β (u, v) =
      (h.H j u + (δ : ℂ) • u + (β : ℂ) • h.Ap j v,
        (β : ℂ) • h.Am j u + (h.H (j + 1) v - (δ : ℂ) • v)) := by
  rw [antiGJCHam_def, blockOp_apply]; simp

/-- Anti-gJC excitation number symmetry operator `𝒩_j^a = diag(H_j, H_{j+1})`. -/
def antiExcitationNum (h : IncreasingHierarchy V) (j : ℤ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.H j) 0 0 (h.H (j + 1))

/-- Defining equality for `antiExcitationNum`. -/
theorem antiExcitationNum_def (h : IncreasingHierarchy V) (j : ℤ) :
    antiExcitationNum h j = blockOp (h.H j) 0 0 (h.H (j + 1)) := antiExcitationNum.eq_1 h j

/-- Componentwise evaluation of `antiExcitationNum`. -/
@[simp] theorem antiExcitationNum_apply (h : IncreasingHierarchy V) (j : ℤ)
    (u : V j) (v : V (j + 1)) :
    antiExcitationNum h j (u, v) = (h.H j u, h.H (j + 1) v) := by
  rw [antiExcitationNum_def, blockOp_apply]; simp

/-- Symmetry `[𝒩_j^a, ℋ_j^a] = 0`: `antiExcitationNum` commutes with `antiGJCHam`. -/
theorem commute_antiExcitationNum_antiGJCHam (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    antiExcitationNum h j ∘ₗ antiGJCHam h j δ β =
      antiGJCHam h j δ β ∘ₗ antiExcitationNum h j := by
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, antiExcitationNum_apply, antiGJCHam_apply, map_add, map_sub,
    map_smul]
  ext <;> simp only [h.intertwine_Ap_apply j, h.intertwine_Am_apply j]

/-- Option 2 diagonal intertwiner `𝒞_j^- = diag(A_j^+, A_j^-)`
from `V (j + 1) × V j` to `V j × V (j + 1)`. -/
def incDiagIntertwinerM (h : IncreasingHierarchy V) (j : ℤ) :
    (V (j + 1) × V j) →ₗ[ℂ] (V j × V (j + 1)) :=
  blockOp (h.Ap j) 0 0 (h.Am j)

/-- Defining equality for `incDiagIntertwinerM`. -/
theorem incDiagIntertwinerM_def (h : IncreasingHierarchy V) (j : ℤ) :
    incDiagIntertwinerM h j = blockOp (h.Ap j) 0 0 (h.Am j) := incDiagIntertwinerM.eq_1 h j

/-- Componentwise evaluation of `incDiagIntertwinerM`. -/
@[simp] theorem incDiagIntertwinerM_apply (h : IncreasingHierarchy V) (j : ℤ)
    (u : V (j + 1)) (v : V j) :
    incDiagIntertwinerM h j (u, v) = (h.Ap j u, h.Am j v) := by
  rw [incDiagIntertwinerM_def, blockOp_apply]; simp

/-- Option 2 diagonal intertwiner `𝒞_j^+ = diag(A_j^-, A_j^+)`
from `V j × V (j + 1)` to `V (j + 1) × V j`. -/
def incDiagIntertwinerP (h : IncreasingHierarchy V) (j : ℤ) :
    (V j × V (j + 1)) →ₗ[ℂ] (V (j + 1) × V j) :=
  blockOp (h.Am j) 0 0 (h.Ap j)

/-- Defining equality for `incDiagIntertwinerP`. -/
theorem incDiagIntertwinerP_def (h : IncreasingHierarchy V) (j : ℤ) :
    incDiagIntertwinerP h j = blockOp (h.Am j) 0 0 (h.Ap j) := incDiagIntertwinerP.eq_1 h j

/-- Componentwise evaluation of `incDiagIntertwinerP`. -/
@[simp] theorem incDiagIntertwinerP_apply (h : IncreasingHierarchy V) (j : ℤ)
    (u : V j) (v : V (j + 1)) :
    incDiagIntertwinerP h j (u, v) = (h.Am j u, h.Ap j v) := by
  rw [incDiagIntertwinerP_def, blockOp_apply]; simp

/-- Diagonal intertwining `𝒞_j^- ∘ ℋ_j = ℋ_j^a ∘ 𝒞_j^-`. -/
theorem incDiagIntertwinerM_comp_gJCHam (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    incDiagIntertwinerM h j ∘ₗ gJCHam h j δ β =
      antiGJCHam h j δ β ∘ₗ incDiagIntertwinerM h j := by
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, incDiagIntertwinerM_apply, gJCHam_apply, antiGJCHam_apply,
    map_add, map_sub, map_smul]
  ext <;> simp only [h.intertwine_Ap_apply j, h.intertwine_Am_apply j]

/-- Diagonal intertwining `ℋ_j ∘ 𝒞_j^+ = 𝒞_j^+ ∘ ℋ_j^a`. -/
theorem gJCHam_comp_incDiagIntertwinerP (h : IncreasingHierarchy V) (j : ℤ) (δ β : ℝ) :
    gJCHam h j δ β ∘ₗ incDiagIntertwinerP h j =
      incDiagIntertwinerP h j ∘ₗ antiGJCHam h j δ β := by
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, incDiagIntertwinerP_apply, gJCHam_apply, antiGJCHam_apply,
    map_add, map_sub, map_smul]
  ext <;> simp only [h.intertwine_Am_apply j, h.intertwine_Ap_apply j]

/-- Sharp repair of `\ref{free7}`: `𝒞_j^+ ∘ 𝒞_j^- = 𝒩_j - λ_j I`. -/
theorem incDiagIntertwinerP_comp_incDiagIntertwinerM (h : IncreasingHierarchy V) (j : ℤ) :
    incDiagIntertwinerP h j ∘ₗ incDiagIntertwinerM h j =
      excitationNum h j - (h.lam j : ℂ) • LinearMap.id := by
  apply LinearMap.ext; rintro ⟨u, v⟩
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    incDiagIntertwinerM_apply, incDiagIntertwinerP_apply, excitationNum_apply]
  have hl := LinearMap.congr_fun (h.factor_left j) u
  have hr := LinearMap.congr_fun (h.factor_right j) v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hl hr
  ext <;> [exact eq_sub_of_add_eq hl.symm; exact eq_sub_of_add_eq hr.symm]

/-- Sharp repair of `\ref{free7}`: `𝒞_j^- ∘ 𝒞_j^+ = 𝒩_j^a - λ_j I`. -/
theorem incDiagIntertwinerM_comp_incDiagIntertwinerP (h : IncreasingHierarchy V) (j : ℤ) :
    incDiagIntertwinerM h j ∘ₗ incDiagIntertwinerP h j =
      antiExcitationNum h j - (h.lam j : ℂ) • LinearMap.id := by
  apply LinearMap.ext; rintro ⟨u, v⟩
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    incDiagIntertwinerP_apply, incDiagIntertwinerM_apply, antiExcitationNum_apply]
  have hr := LinearMap.congr_fun (h.factor_right j) u
  have hl := LinearMap.congr_fun (h.factor_left j) v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hr hl
  ext <;> [exact eq_sub_of_add_eq hr.symm; exact eq_sub_of_add_eq hl.symm]

/-- Repaired anti-gJC dressed eigenstates `Ψ_j^{a n,±}` (`\ref{athsol}`): removes the stray `λ`
and uses `β` rather than `|β|`. Index `0` gives `(ψ₀ j, 0)`. -/
noncomputable def antiDressedState (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) : V j × V (j + 1) :=
  match n with
  | 0 => (ψ₀ j, 0)
  | n + 1 =>
    let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))
    (((δ + sgn * R : ℝ) : ℂ) • incEigenstate h ψ₀ j (n + 1),
      ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ) •
        incEigenstate h ψ₀ (j + 1) n)

/-- Defining equality for `antiDressedState`. -/
theorem antiDressedState_def (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    antiDressedState h ψ₀ j δ β n sgn = match n with
      | 0 => (ψ₀ j, 0)
      | n + 1 =>
        let R := Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j))
        (((δ + sgn * R : ℝ) : ℂ) • incEigenstate h ψ₀ j (n + 1),
          ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ) •
            incEigenstate h ψ₀ (j + 1) n) := by
  cases n <;>
    [exact antiDressedState.eq_1 h ψ₀ j δ β sgn; exact antiDressedState.eq_2 h ψ₀ j δ β sgn _]

/-- Ground case `antiDressedState h ψ₀ j δ β 0 sgn = (ψ₀ j, 0)`. -/
@[simp] theorem antiDressedState_zero (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β sgn : ℝ) : antiDressedState h ψ₀ j δ β 0 sgn = (ψ₀ j, 0) :=
  antiDressedState.eq_1 h ψ₀ j δ β sgn

/-- Excited case `antiDressedState h ψ₀ j δ β (n + 1) sgn`. -/
theorem antiDressedState_succ (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    antiDressedState h ψ₀ j δ β (n + 1) sgn =
      (((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 * (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) :
          ℝ) : ℂ) • incEigenstate h ψ₀ j (n + 1),
        ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ) •
          incEigenstate h ψ₀ (j + 1) n) :=
  antiDressedState.eq_2 h ψ₀ j δ β sgn n

/-- Representation of `antiDressedState h ψ₀ j δ β (n + 1) sgn` as `twoStateMap`. -/
theorem antiDressedState_eq_twoStateMap (h : IncreasingHierarchy V) (ψ₀ : ∀ j, V j)
    (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    antiDressedState h ψ₀ j δ β (n + 1) sgn =
      twoStateMap (incEigenstate h ψ₀ j (n + 1)) (incEigenstate h ψ₀ (j + 1) n)
        ![((δ + sgn * Real.sqrt (δ ^ 2 + β ^ 2 *
            (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)) : ℝ) : ℂ),
          ((β * Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℝ) : ℂ)] := by
  rw [antiDressedState_succ, twoStateMap_def]; simp

/-- Intertwining action `𝒞_j^- Ψ_j^{n+1,±} = √(λ_{j+n+1} - λ_j) Ψ_j^{a n+1,±}`. -/
theorem incDiagIntertwinerM_dressedState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β sgn : ℝ) :
    incDiagIntertwinerM h j (dressedState h ψ₀ j δ β (n + 1) sgn) =
      (Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) : ℂ) •
        antiDressedState h ψ₀ j δ β (n + 1) sgn := by
  rw [dressedState_succ, antiDressedState_succ, incDiagIntertwinerM_apply, map_smul, map_smul,
    Ap_incEigenstate h ψ₀ hpos, Am_incEigenstate h hann hpos]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_smul, mul_comm]

/-- Repaired anti-gJC dressed-state eigenvalue equation
`ℋ_j^a Ψ_j^{a n+1,±} = ε_j^{n+1,±} Ψ_j^{a n+1,±}`. -/
theorem antiGJCHam_antiDressedState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) {j : ℤ} {n : ℕ}
    (hpos : 0 < h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j) (δ β sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    antiGJCHam h j δ β (antiDressedState h ψ₀ j δ β (n + 1) sgn) =
      (dressedEnergy h j δ β (n + 1) sgn : ℂ) •
        antiDressedState h ψ₀ j δ β (n + 1) sgn := by
  have h1 := congrArg (incDiagIntertwinerM h j) (gJCHam_dressedState h hann hpos δ β sgn hsgn)
  have h2 := LinearMap.congr_fun (incDiagIntertwinerM_comp_gJCHam h j δ β)
    (dressedState h ψ₀ j δ β (n + 1) sgn)
  simp only [LinearMap.comp_apply] at h2
  rw [h2, map_smul, incDiagIntertwinerM_dressedState h hann hpos, map_smul, smul_comm] at h1
  set s := Real.sqrt (h.lam (j + ((n + 1 : ℕ) : ℤ)) - h.lam j)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have h3 := congrArg (fun x ↦ (s : ℂ)⁻¹ • x) h1
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hsc, one_smul, one_smul] at h3
  exact h3

/-- Anti-gJC excitation-number eigenvalue equation on `antiDressedState`. -/
theorem antiExcitationNum_antiDressedState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    (hann : ∀ j, h.Am j (ψ₀ j) = 0) (j : ℤ) (δ β : ℝ) (n : ℕ) (sgn : ℝ) :
    antiExcitationNum h j (antiDressedState h ψ₀ j δ β (n + 1) sgn) =
      (h.lam (j + ((n + 1 : ℕ) : ℤ)) : ℂ) •
        antiDressedState h ψ₀ j δ β (n + 1) sgn := by
  rw [antiDressedState_succ, antiExcitationNum_apply, map_smul, map_smul,
    H_incEigenstate h hann j (n + 1), H_incEigenstate h hann (j + 1) n]
  have hidx : (j + 1) + (n : ℤ) = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hidx]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_smul, mul_comm]

/-- Anti-gJC ground-state eigenvalue equation `ℋ_j^a (ψ₀ j, 0) = (λ_j + δ) (ψ₀ j, 0)`. -/
theorem antiGJCHam_groundState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    {j : ℤ} (hann : h.Am j (ψ₀ j) = 0) (δ β : ℝ) :
    antiGJCHam h j δ β (ψ₀ j, 0) = ((h.lam j + δ : ℝ) : ℂ) • (ψ₀ j, 0) := by
  have hH0 : h.H j (ψ₀ j) = (h.lam j : ℂ) • ψ₀ j := by rw [h.factor_right j]; simp [hann]
  rw [antiGJCHam_apply, hann, hH0]; ext <;> simp [add_smul, Complex.ofReal_add]

/-- Anti-gJC ground-state excitation-number eigenvalue `𝒩_j^a (ψ₀ j, 0) = λ_j (ψ₀ j, 0)`. -/
theorem antiExcitationNum_groundState (h : IncreasingHierarchy V) {ψ₀ : ∀ j, V j}
    {j : ℤ} (hann : h.Am j (ψ₀ j) = 0) :
    antiExcitationNum h j (ψ₀ j, 0) = (h.lam j : ℂ) • (ψ₀ j, 0) := by
  have hH0 : h.H j (ψ₀ j) = (h.lam j : ℂ) • ψ₀ j := by rw [h.factor_right j]; simp [hann]
  rw [antiExcitationNum_apply, hH0]; ext <;> simp

end GJC

end Papers.arxiv_2610_39401
