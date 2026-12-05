module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10072.Model

import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Data.Sym.Basic

/-!
# Symmetric Subspace, Projector Trace Formula, and Haar Tensor Identity

Formalizes permutation tensor operators `P_π`, the orthogonal symmetric-subspace projector
`Π_sym^{(n)}`, the symmetric-subspace dimension `D_n` and trace formula, and the Haar tensor
identity `∫ ρ_φ^{⊗ t} dν(φ) = D_t⁻¹ • Π_sym^{(t)}` for `arXiv:2609.10072v1`
(Subsection `subsec:global_symmetric_power_notation`), under standard Lean axioms.

## Main declarations

- `permTensorMatrix`: permutation tensor operator `P_π` on `(Fin n → ι) → ℂ` and algebraic rules.
- `symProjector`, `symSubspaceDim`, `trace_symProjector`: orthogonal projector `Π_sym^{(n)}`
  onto `Sym^n(ℋ)` with `Tr[Π_sym^{(n)}] = D_n`.
- `integral_nCopyPureState_eq_symProjector`, `integral_nCopyPureState_apply`: Haar tensor identity
  (`eq:global_haar_tensor_identity`).

## Source correspondence

- `main.tex`: Subsection `subsec:global_symmetric_power_notation`
  (L1243-1260 and L1291-1300).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Permutation tensor operators and the symmetric projector -/

section PermTensorOperators

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

/-- Permutation tensor operator `P_π` on `(Fin n → ι) → ℂ` acting by `(P_π ψ)(a) = ψ(a ∘ π)`. -/
def permTensorMatrix (π : Equiv.Perm (Fin n)) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun a b ↦ if a ∘ ⇑π = b then 1 else 0

theorem permTensorMatrix_def (π : Equiv.Perm (Fin n)) :
    permTensorMatrix (ι := ι) π = Matrix.of fun a b ↦ if a ∘ ⇑π = b then 1 else 0 := by rfl

@[simp]
theorem permTensorMatrix_apply (π : Equiv.Perm (Fin n)) (a b : Fin n → ι) :
    permTensorMatrix π a b = if a ∘ ⇑π = b then 1 else 0 := by rfl

@[simp]
theorem permTensorMatrix_one :
    permTensorMatrix (ι := ι) (1 : Equiv.Perm (Fin n)) = 1 := by ext a b; simp [Matrix.one_apply]

@[simp]
theorem permTensorMatrix_conjTranspose (π : Equiv.Perm (Fin n)) :
    (permTensorMatrix (ι := ι) π)ᴴ = permTensorMatrix π⁻¹ := by
  ext a b
  simp only [conjTranspose_apply, permTensorMatrix_apply, apply_ite star, star_one, star_zero]
  have hiff : b ∘ ⇑π = a ↔ a ∘ ⇑π⁻¹ = b :=
    ⟨fun h ↦ by ext i; simpa using (congrFun h (π⁻¹ i)).symm,
     fun h ↦ by ext i; simpa using (congrFun h (π i)).symm⟩
  simp [hiff]

variable [Fintype ι]

@[simp]
theorem permTensorMatrix_mul (π σ : Equiv.Perm (Fin n)) :
    permTensorMatrix (ι := ι) π * permTensorMatrix σ = permTensorMatrix (π * σ) := by
  ext a c; simp only [Matrix.mul_apply, permTensorMatrix_apply]
  rw [Finset.sum_eq_single (a ∘ ⇑π) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
  simp only [↓reduceIte, one_mul, Equiv.Perm.coe_mul]; rfl

theorem permTensorMatrix_mem_unitaryGroup (π : Equiv.Perm (Fin n)) :
    permTensorMatrix (ι := ι) π ∈ Matrix.unitaryGroup (Fin n → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permTensorMatrix_conjTranspose,
    permTensorMatrix_mul, mul_inv_cancel, permTensorMatrix_one]

@[simp]
theorem permTensorMatrix_mulVec (π : Equiv.Perm (Fin n)) (x : (Fin n → ι) → ℂ)
    (a : Fin n → ι) : (permTensorMatrix π *ᵥ x) a = x (a ∘ ⇑π) := by
  simp only [Matrix.mulVec, dotProduct, permTensorMatrix_apply]
  rw [Finset.sum_eq_single (a ∘ ⇑π) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp

theorem mul_permTensorMatrix_apply (A : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (π : Equiv.Perm (Fin n)) (u v : Fin n → ι) :
    (A * permTensorMatrix (ι := ι) π) u v = A u (v ∘ ⇑π⁻¹) := by
  simp only [Matrix.mul_apply, permTensorMatrix_apply]
  rw [Finset.sum_eq_single_of_mem (v ∘ ⇑π⁻¹) (Finset.mem_univ _) (fun y _ hy ↦ by
    have hne : y ∘ ⇑π ≠ v := fun h ↦ hy (by ext k; simpa using congrFun h (π⁻¹ k))
    simp [hne])]
  have hcomp : (v ∘ ⇑π⁻¹) ∘ ⇑π = v := by ext k; simp
  simp only [hcomp, ↓reduceIte, mul_one]

theorem permTensorMatrix_conj_apply (π : Equiv.Perm (Fin n))
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) (u v : Fin n → ι) :
    (permTensorMatrix (ι := ι) π * E * permTensorMatrix (ι := ι) π⁻¹) u v =
      E (u ∘ ⇑π) (v ∘ ⇑π) := by
  rw [mul_permTensorMatrix_apply, inv_inv]
  simp only [Matrix.mul_apply, permTensorMatrix_apply]
  rw [Finset.sum_eq_single (u ∘ ⇑π) (fun y _ hy ↦ by simp [hy.symm]) (by simp)]; simp

theorem permTensorMatrix_mul_piKronecker (π : Equiv.Perm (Fin n)) (A : Matrix ι ι ℂ) :
    permTensorMatrix π * Matrix.piKronecker (fun _ : Fin n ↦ A) =
      Matrix.piKronecker (fun _ : Fin n ↦ A) * permTensorMatrix π := by
  ext a b; simp only [Matrix.mul_apply, permTensorMatrix_apply, Matrix.piKronecker_apply]
  rw [Finset.sum_eq_single (a ∘ ⇑π) (fun y _ hy ↦ by simp [hy.symm]) (by simp),
    Finset.sum_eq_single_of_mem (b ∘ ⇑π⁻¹) (Finset.mem_univ _)]
  · have hcomp : (b ∘ ⇑π⁻¹) ∘ ⇑π = b := by ext i; simp
    simp only [↓reduceIte, one_mul, mul_one, Function.comp_apply, hcomp]
    simpa using Equiv.prod_comp π (fun i ↦ A (a i) (b (π⁻¹ i)))
  · intro y _ hy
    have hne : y ∘ ⇑π ≠ b := fun h ↦ hy (by ext i; simpa using congrFun h (π⁻¹ i))
    simp [hne]

theorem permTensorMatrix_mul_nCopyPureState (π : Equiv.Perm (Fin n)) (φ : ℙ ℂ (ι → ℂ)) :
    permTensorMatrix π * nCopyPureState n φ = nCopyPureState n φ := by
  induction φ using Projectivization.ind with | _ x hx =>
  ext a b; simp only [Matrix.mul_apply, permTensorMatrix_apply, nCopyPureState_apply, pureState_mk,
    TauCeti.rankOneHermitianProjector_apply]
  rw [Finset.sum_eq_single (a ∘ ⇑π) (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
  simp only [↓reduceIte, one_mul, Function.comp_apply, div_eq_mul_inv, Finset.prod_mul_distrib]
  congr 2; exact Equiv.prod_comp π (fun i ↦ x (a i))

theorem nCopyPureState_mul_permTensorMatrix (π : Equiv.Perm (Fin n)) (φ : ℙ ℂ (ι → ℂ)) :
    nCopyPureState n φ * permTensorMatrix π = nCopyPureState n φ := by
  have h := congrArg conjTranspose (permTensorMatrix_mul_nCopyPureState π⁻¹ φ)
  rwa [conjTranspose_mul, permTensorMatrix_conjTranspose, inv_inv,
    (nCopyPureState_isHermitian n φ).eq] at h

end PermTensorOperators

/-- Orthogonal projector `Π_sym^{(n)}` onto `Sym^n(ℋ)` inside `ℋ^{⊗ n}`. -/
def symProjector (n : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ((Nat.factorial n : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permTensorMatrix π

theorem symProjector_def (n : ℕ) (ι : Type*) [DecidableEq ι] :
    symProjector n ι =
      ((Nat.factorial n : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n), permTensorMatrix π := by rfl

theorem symProjector_isHermitian (n : ℕ) (ι : Type*) [DecidableEq ι] :
    (symProjector n ι).IsHermitian := by
  rw [Matrix.IsHermitian, symProjector_def, conjTranspose_smul, conjTranspose_sum,
    show star ((Nat.factorial n : ℂ)⁻¹) = (Nat.factorial n : ℂ)⁻¹ by simp]
  congr 1; simp_rw [permTensorMatrix_conjTranspose]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (permTensorMatrix (ι := ι))

@[simp]
theorem symProjector_mul_self (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    symProjector n ι * symProjector n ι = symProjector n ι := by
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [symProjector_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hrow (π : Equiv.Perm (Fin n)) :
      permTensorMatrix (ι := ι) π * ∑ σ : Equiv.Perm (Fin n), permTensorMatrix σ =
        ∑ τ : Equiv.Perm (Fin n), permTensorMatrix τ := by
    rw [Finset.mul_sum]; simp_rw [permTensorMatrix_mul]
    exact Equiv.sum_comp (Equiv.mulLeft π) (permTensorMatrix (ι := ι))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc, inv_mul_cancel₀ hfac, mul_one]

theorem symProjector_isStarProjection (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsStarProjection (symProjector n ι) := ⟨symProjector_mul_self n ι, symProjector_isHermitian n ι⟩

theorem symProjector_posSemidef (n : ℕ) (ι : Type*) [Finite ι] [DecidableEq ι] :
    (symProjector n ι).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [show symProjector n ι = (symProjector n ι)ᴴ * symProjector n ι by
    rw [(symProjector_isHermitian n ι).eq, symProjector_mul_self]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

section SymProjectorComp

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem permTensorMatrix_mul_symProjector (π : Equiv.Perm (Fin n)) :
    permTensorMatrix (ι := ι) π * symProjector n ι = symProjector n ι := by
  rw [symProjector_def, Matrix.mul_smul, Finset.mul_sum]; simp_rw [permTensorMatrix_mul]
  congr 1; exact Equiv.sum_comp (Equiv.mulLeft π) (permTensorMatrix (ι := ι))

theorem symProjector_mul_permTensorMatrix (π : Equiv.Perm (Fin n)) :
    symProjector n ι * permTensorMatrix (ι := ι) π = symProjector n ι := by
  have h := congrArg conjTranspose (permTensorMatrix_mul_symProjector (ι := ι) π⁻¹)
  rwa [conjTranspose_mul, permTensorMatrix_conjTranspose, inv_inv,
    (symProjector_isHermitian n ι).eq] at h

theorem symProjector_mul_piKronecker (n : ℕ) (A : Matrix ι ι ℂ) :
    symProjector n ι * Matrix.piKronecker (fun _ : Fin n ↦ A) =
      Matrix.piKronecker (fun _ : Fin n ↦ A) * symProjector n ι := by
  simp_rw [symProjector_def, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
    permTensorMatrix_mul_piKronecker]

@[simp]
theorem symProjector_mul_nCopyPureState (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    symProjector n ι * nCopyPureState n φ = nCopyPureState n φ := by
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [symProjector_def, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [permTensorMatrix_mul_nCopyPureState, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfac, one_smul]

@[simp]
theorem nCopyPureState_mul_symProjector (n : ℕ) (φ : ℙ ℂ (ι → ℂ)) :
    nCopyPureState n φ * symProjector n ι = nCopyPureState n φ := by
  have h := congrArg conjTranspose (symProjector_mul_nCopyPureState n φ)
  rwa [conjTranspose_mul, (symProjector_isHermitian n ι).eq,
    (nCopyPureState_isHermitian n φ).eq] at h

end SymProjectorComp

/-- Dimension `D_n = \binom{d + n - 1}{n}` of `Sym^n(ℂ^d)`. -/
def symSubspaceDim (n d : ℕ) : ℕ := (d + n - 1).choose n

theorem symSubspaceDim_def (n d : ℕ) : symSubspaceDim n d = (d + n - 1).choose n := by rfl

theorem symSubspaceDim_eq_choose_pred {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    symSubspaceDim n d = (n + d - 1).choose (d - 1) := by
  rw [symSubspaceDim_def, add_comm d n, ← Nat.choose_symm (by omega : n ≤ n + d - 1)]
  congr 1; omega

theorem symSubspaceDim_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < symSubspaceDim n d := by
  rw [symSubspaceDim_def]; exact Nat.choose_pos (by omega)

theorem symSubspaceDim_ratio (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (symSubspaceDim n d : ℝ) / symSubspaceDim (n + 1) d = (n + 1 : ℝ) / (n + d : ℝ) := by
  have hmul : (n + d) * symSubspaceDim n d = (n + 1) * symSubspaceDim (n + 1) d := by
    rw [symSubspaceDim_def, symSubspaceDim_def, show d + (n + 1) - 1 = (d + n - 1) + 1 by omega,
      show n + d = (d + n - 1) + 1 by omega, Nat.add_one_mul_choose_eq, mul_comm]
  have hcast : ((n + d : ℕ) : ℝ) * symSubspaceDim n d = (n + 1 : ℕ) * symSubspaceDim (n + 1) d :=
    by exact_mod_cast hmul
  have hden1 : (symSubspaceDim (n + 1) d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symSubspaceDim_pos hd (n + 1)).ne'
  have hden2 : (n + d : ℝ) ≠ 0 := by positivity
  field_simp; push_cast at hcast; linarith

private lemma card_stab_eq {t : ℕ} {α : Type*} [DecidableEq α] {a x : Fin t → α}
    (hx : Sym.ofFn x = Sym.ofFn a) :
    Fintype.card {π : Equiv.Perm (Fin t) // x ∘ ⇑π = x} =
      Fintype.card {π : Equiv.Perm (Fin t) // a ∘ ⇑π = a} := by
  obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp hx.symm
  exact Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨σ * π * σ⁻¹, by
        ext i; simpa [Equiv.Perm.mul_apply] using congrFun hπ (σ⁻¹ i)⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨σ⁻¹ * τ * σ, by
        ext i; simpa [Equiv.Perm.mul_apply] using congrFun hτ (σ i)⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext1; simp [mul_assoc]
      right_inv := fun ⟨_, _⟩ ↦ by ext1; simp [mul_assoc] }

private lemma card_perm_comp_eq {t : ℕ} {α : Type*} [DecidableEq α] {a b : Fin t → α}
    (h : Sym.ofFn a = Sym.ofFn b) :
    Fintype.card {π : Equiv.Perm (Fin t) // a ∘ ⇑π = b} =
      Fintype.card {π : Equiv.Perm (Fin t) // a ∘ ⇑π = a} := by
  obtain ⟨π₀, hπ₀⟩ := Sym.ofFn_eq_ofFn_iff.mp h
  exact Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨π * π₀⁻¹, by
        ext i; exact (congrFun hπ (π₀⁻¹ i)).trans (by simpa using (congrFun hπ₀ (π₀⁻¹ i)).symm)⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨τ * π₀, by ext i; exact (congrFun hτ (π₀ i)).trans (congrFun hπ₀ i)⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext1; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext1; simp }

private lemma card_fiber_mul_card_stab {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin t → α) :
    Fintype.card {x : Fin t → α // Sym.ofFn x = Sym.ofFn a} *
        Fintype.card {π : Equiv.Perm (Fin t) // a ∘ ⇑π = a} = Nat.factorial t := by
  have hfib (x : {x : Fin t → α // Sym.ofFn x = Sym.ofFn a}) := card_perm_comp_eq x.2.symm
  have hperm : Fintype.card (Equiv.Perm (Fin t)) =
      ∑ x : {x : Fin t → α // Sym.ofFn x = Sym.ofFn a},
        Fintype.card {π : Equiv.Perm (Fin t) // a ∘ ⇑π = x.1} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun π ↦ ⟨⟨a ∘ ⇑π, Sym.ofFn_comp_perm π a⟩, π, rfl⟩
        invFun := fun p ↦ p.2.1, left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, π, hπ⟩ ↦ by dsimp at hπ; subst hπ; rfl }
  simpa [hfib, Fintype.card_perm, Fintype.card_fin] using hperm.symm

theorem trace_symProjector (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (symProjector n ι).trace = (symSubspaceDim n (Fintype.card ι) : ℂ) := by
  classical
  have hsumN : ∑ π : Equiv.Perm (Fin n), ∑ a : Fin n → ι, (if a ∘ ⇑π = a then 1 else 0) =
      symSubspaceDim n (Fintype.card ι) * Nat.factorial n := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
    rw [← Finset.sum_fiberwise Finset.univ (Sym.ofFn : (Fin n → ι) → Sym ι n)]
    have hfib (s : Sym ι n) :
        (∑ a ∈ Finset.univ.filter (fun a : Fin n → ι ↦ Sym.ofFn a = s),
          Fintype.card {π : Equiv.Perm (Fin n) // a ∘ ⇑π = a}) = Nat.factorial n := by
      obtain ⟨a₀, rfl⟩ := Sym.ofFn_surjective s
      rw [Finset.sum_congr rfl fun a ha ↦ card_stab_eq (Finset.mem_filter.mp ha).2,
        Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype]
      exact card_fiber_mul_card_stab a₀
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Sym.card_sym_eq_choose,
      ← symSubspaceDim_def]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsumC : (∑ π : Equiv.Perm (Fin n), (permTensorMatrix (ι := ι) π).trace) =
      (symSubspaceDim n (Fintype.card ι) : ℂ) * (Nat.factorial n : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, permTensorMatrix_apply]; exact_mod_cast hsumN
  rw [symProjector_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hsumC,
    mul_comm (symSubspaceDim n (Fintype.card ι) : ℂ), inv_mul_cancel_left₀ hfac]

/-! ### 2. Haar tensor identity (`eq:global_haar_tensor_identity`) -/

section HaarTensorIdentity

section L2Aux
open scoped Matrix.Norms.L2Operator

private def matrixApplyCLM_L2 {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j

private lemma haarTensorTwirl_apply {d : Type*} [Fintype d] [DecidableEq d] (t : ℕ)
    (O : Matrix (Fin t → d) (Fin t → d) ℂ) (a b : Fin t → d) :
    Matrix.haarTensorTwirl t O a b =
      ∫ U : Matrix.unitaryGroup d ℂ,
        (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)) * O *
          (Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)))ᴴ) a b
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
  rw [Matrix.haarTensorTwirl_def]
  exact ((matrixApplyCLM_L2 a b).integral_comp_comm
    (Matrix.integrable_unitaryGroup_piKronecker_conj t O)).symm
end L2Aux

open scoped Matrix.Norms.Elementwise

private local instance instContinuousENormMatrixElementwise {m n α : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup α] : ContinuousENorm (Matrix m n α) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n α)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n α)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

private lemma entry_integral_eq {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] {f : α → Matrix m m ℂ} (hf : Integrable f μ) (a b : m) :
    (∫ x, f x ∂μ) a b = ∫ x, f x a b ∂μ := by
  let L : Matrix m m ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply b).comp (continuous_apply a) }
  exact (L.integral_comp_comm hf).symm

private lemma integral_mul_right_matrix {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] {f : α → Matrix m m ℂ} (hf : Integrable f μ)
    (C : Matrix m m ℂ) : (∫ x, f x ∂μ) * C = ∫ x, f x * C ∂μ := by
  let L : Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
    { toFun := (· * C), map_add' := fun _ _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _, cont := continuous_id.mul continuous_const }
  exact (L.integral_comp_comm hf).symm

private lemma trace_integral_eq {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).trace = ∫ x, (f x).trace ∂μ := by
  let L : Matrix m m ℂ →L[ℝ] ℂ :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add
      map_smul' := fun r M ↦ Matrix.trace_smul r M, cont := Continuous.matrix_trace continuous_id }
  exact (L.integral_comp_comm hf).symm

private lemma piKronecker_mulVec_rankOne {t : ℕ} {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (x : ι → ℂ) (a : Fin t → ι) :
    (Matrix.piKronecker (fun _ : Fin t ↦ A) *ᵥ (fun b : Fin t → ι ↦ ∏ r : Fin t, x (b r))) a =
      ∏ r : Fin t, (A *ᵥ x) (a r) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun r j ↦ A (a r) j * x j).symm

private lemma integrable_nCopyPureState {t : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] : Integrable (nCopyPureState (ι := ι) t) (haarPureStateMeasure (ι := ι)) :=
  (continuous_nCopyPureState t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma star_dotProduct_self_ne_zero {ι : Type*} [Fintype ι] {w : ι → ℂ} (hw : w ≠ 0) :
    star w ⬝ᵥ w ≠ 0 := fun h0 ↦ hw <| funext fun i ↦ by
  have hre : (∑ j : ι, (star (w j) * w j).re) = 0 := by
    simpa [dotProduct, map_sum] using congrArg Complex.re h0
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (star (w j) * w j).re := fun j _ ↦ by
    simpa [Complex.normSq_apply] using Complex.normSq_nonneg (w j)
  exact Complex.normSq_eq_zero.mp (by
    simpa [Complex.normSq_apply] using (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre i
      (Finset.mem_univ i))

/-- **Haar tensor identity** (`main.tex` eq. `eq:global_haar_tensor_identity`, L1293-1300):
`∫ ρ_φ^{⊗ t} dν(φ) = D_t⁻¹ • Π_sym^{(t)}`. -/
theorem integral_nCopyPureState_eq_symProjector {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (t : ℕ) :
    ∫ φ : ℙ ℂ (ι → ℂ), nCopyPureState t φ ∂haarPureStateMeasure (ι := ι) =
      (symSubspaceDim t (Fintype.card ι) : ℂ)⁻¹ • symProjector t ι := by
  let I : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
    ∫ φ : ℙ ℂ (ι → ℂ), nCopyPureState t φ ∂haarPureStateMeasure (ι := ι)
  let i₀ : ι := Classical.arbitrary ι; let e₀ : ι → ℂ := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h i₀
  let φ₀ : ℙ ℂ (ι → ℂ) := Projectivization.mk ℂ e₀ he₀
  have hI_twirl : I = Matrix.haarTensorTwirl t (nCopyPureState t φ₀) := by
    ext a b; dsimp only [I]
    rw [entry_integral_eq integrable_nCopyPureState a b, haarTensorTwirl_apply]
    have hmeas : AEMeasurable (fun g : Matrix.unitaryGroup ι ℂ ↦ unitaryRaySmul g φ₀)
        (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)) :=
      (continuous_unitaryRaySmul.comp (continuous_id.prodMk continuous_const)).aemeasurable
    have hae : AEStronglyMeasurable (fun φ : ℙ ℂ (ι → ℂ) ↦ nCopyPureState t φ a b)
        ((TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)).map (fun g ↦ unitaryRaySmul g φ₀)) :=
      (((continuous_apply b).comp (continuous_apply a)).comp
        (continuous_nCopyPureState t)).aestronglyMeasurable
    change ∫ φ, nCopyPureState t φ a b ∂haarPureStateMeasure (ι := ι) = _
    rw [haarPureStateMeasure_eq_map φ₀, integral_map hmeas hae]
    simp_rw [nCopyPureState_unitaryRaySmul]
  have hI_comm (U : Matrix.unitaryGroup ι ℂ) :
      Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) * I =
        I * Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)) := by
    let VK := Matrix.piKronecker (fun _ : Fin t ↦ (U : Matrix ι ι ℂ))
    have hconj : VK * I * VKᴴ = I := by
      rw [hI_twirl]; exact Matrix.unitary_piKronecker_conj_haarTensorTwirl t _ U
    have hVK : VKᴴ * VK = 1 := by
      rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
        show (fun _ : Fin t ↦ (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) = fun _ ↦ 1 from
          funext fun _ ↦ Unitary.coe_star_mul_self U, Matrix.piKronecker_one]
    calc VK * I = VK * I * (VKᴴ * VK) := by rw [hVK, Matrix.mul_one]
      _ = (VK * I * VKᴴ) * VK := by simp only [Matrix.mul_assoc]
      _ = I * VK := by rw [hconj]
  have hI_perm (π : Equiv.Perm (Fin t)) : I * permTensorMatrix π = I := by
    dsimp only [I]; rw [integral_mul_right_matrix integrable_nCopyPureState]
    simp_rw [nCopyPureState_mul_permTensorMatrix]
  let c : ℂ := I (fun _ ↦ i₀) (fun _ ↦ i₀)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((t : ℂ) + 1))
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp (((2 * Real.pi / ((t : ℝ) + 1) : ℝ) : ℂ) * Complex.I) by
      simp only [ζ]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let D : Matrix ι ι ℂ := Matrix.diagonal fun j ↦ if j = i₀ then ζ else 1
  have hD_mem : D ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      show Dᴴ = Matrix.diagonal fun j ↦ if j = i₀ then star ζ else 1 by
        ext a b; by_cases hab : a = b <;> simp [D, hab, Ne.symm, apply_ite star],
      Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : a = i₀
      · have hmul : ζ * starRingEnd ℂ ζ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm, one_pow, Complex.ofReal_one]
        simp [ha, hmul]
      · simp [ha]
    · simp [hab]
  let v₀ : (Fin t → ι) → ℂ := fun b ↦ ∏ r : Fin t, e₀ (b r)
  have hv₀_eq (b : Fin t → ι) : v₀ b = if b = (fun _ ↦ i₀) then 1 else 0 := by
    by_cases hb : b = fun _ ↦ i₀
    · subst hb; simp [v₀, e₀]
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hb; simp only [hb, ↓reduceIte, v₀]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [e₀, hr])
  have hI_v₀ : I *ᵥ v₀ = c • v₀ := by
    have hcommD := hI_comm ⟨D, hD_mem⟩
    let k (b : Fin t → ι) : ℕ := (Finset.univ.filter fun r : Fin t ↦ b r = i₀).card
    have hDK (b : Fin t → ι) : Matrix.piKronecker (fun _ : Fin t ↦ D) b b = ζ ^ k b := by
      simp only [Matrix.piKronecker_apply, D, Matrix.diagonal_apply, ↓reduceIte]
      rw [show (fun r ↦ if b r = i₀ then ζ else 1) =
          fun r ↦ if r ∈ Finset.univ.filter (fun r ↦ b r = i₀) then ζ else 1 from by ext r; simp,
        Finset.prod_ite_mem_eq, Finset.prod_const]
    have hDK_ne (b c' : Fin t → ι) (hbc : b ≠ c') :
        Matrix.piKronecker (fun _ : Fin t ↦ D) b c' = 0 := by
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hbc; simp only [Matrix.piKronecker_apply, D]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Matrix.diagonal_apply_ne _ hr])
    ext b; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hv₀_eq, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hb : b = fun _ ↦ i₀
    · subst hb; simp [c]
    · simp only [hb, ↓reduceIte]
      have hentry := congr_fun₂ hcommD b (fun _ ↦ i₀)
      simp only [Matrix.mul_apply] at hentry
      rw [Finset.sum_eq_single b (fun x _ hx ↦ by rw [hDK_ne b x hx.symm, zero_mul]) (by simp),
        Finset.sum_eq_single (fun _ ↦ i₀) (fun x _ hx ↦ by rw [hDK_ne x _ hx, mul_zero])
          (by simp), hDK b, hDK (fun _ ↦ i₀), show k (fun _ : Fin t ↦ i₀) = t by simp [k]]
        at hentry
      have hk_lt : k b < t := by
        obtain ⟨r, hr⟩ := Function.ne_iff.mp hb
        have hss : (Finset.univ.filter fun s : Fin t ↦ b s = i₀) ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]; intro hEq
          have hmem : r ∈ Finset.univ.filter (fun s : Fin t ↦ b s = i₀) := by
            rw [hEq]; exact Finset.mem_univ r
          exact hr (Finset.mem_filter.mp hmem).2
        simpa [k] using Finset.card_lt_card hss
      have hdiff_ne : ζ ^ t - ζ ^ k b ≠ 0 := fun h0 ↦ by
        have heq : ζ ^ (t - k b) = 1 := mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _))
          (by rw [← pow_add, Nat.sub_add_cancel hk_lt.le, one_mul]; exact sub_eq_zero.mp h0)
        rw [show ζ ^ (t - k b) = Complex.exp (2 * Real.pi * Complex.I * ((t - k b : ℕ) : ℂ) /
            ((t : ℂ) + 1)) from by rw [show ζ = _ from rfl, ← Complex.exp_nat_mul]; congr 1; ring,
          Complex.exp_eq_one_iff] at heq
        obtain ⟨m, hm⟩ := heq
        have hmR : ((t - k b : ℕ) : ℝ) / ((t : ℝ) + 1) = m := Complex.ofReal_injective <|
          mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
            (2 * Real.pi * Complex.I : ℂ) ≠ 0) (by
            calc _ = 2 * Real.pi * Complex.I * ((t - k b : ℕ) : ℂ) / ((t : ℂ) + 1) := by
                  push_cast; ring
              _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
              _ = _ := by push_cast; ring)
        have : (0 : ℤ) < m := by exact_mod_cast (hmR ▸ div_pos (Nat.cast_pos.mpr
          (Nat.sub_pos_of_lt hk_lt)) (by positivity))
        have : m < 1 := by exact_mod_cast (hmR ▸ (div_lt_one (by positivity)).mpr
          (by exact_mod_cast Nat.lt_succ_of_le (Nat.sub_le t (k b))))
        omega
      exact (mul_eq_zero.mp (by linear_combination hentry :
        (ζ ^ k b - ζ ^ t) * I b (fun _ ↦ i₀) = 0)).resolve_left fun h ↦
          hdiff_ne (by linear_combination -h)
  have hI_vec (w : ι → ℂ) :
      I *ᵥ (fun b : Fin t → ι ↦ ∏ r : Fin t, w (b r)) =
        c • (fun b : Fin t → ι ↦ ∏ r : Fin t, w (b r)) := by
    by_cases hw : w = 0
    · subst hw; simp only [Pi.zero_apply]; rcases eq_or_ne t 0 with rfl | ht
      · rw [show (fun _ : Fin 0 → ι ↦ ∏ _ : Fin 0, (0 : ℂ)) = v₀ from by ext b; simp [v₀], hI_v₀]
      · rw [show (fun _ : Fin t → ι ↦ ∏ _ : Fin t, (0 : ℂ)) = 0 from by
          ext b; simp [Finset.prod_const, ht], Matrix.mulVec_zero, smul_zero]
    · obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq φ₀ (Projectivization.mk ℂ w hw)
      have hmulw : ((g : Matrix ι ι ℂ) * pureState φ₀ * (g : Matrix ι ι ℂ)ᴴ) *ᵥ w = w := by
        rw [← pureState_unitaryRaySmul, hg, pureState_mk, TauCeti.rankOneHermitianProjector_mulVec,
          div_self (star_dotProduct_self_ne_zero hw), one_smul]
      let β : ℂ := star e₀ ⬝ᵥ ((g : Matrix ι ι ℂ)ᴴ *ᵥ w)
      have hβw : β • ((g : Matrix ι ι ℂ) *ᵥ e₀) = w := by
        have h1 : pureState φ₀ *ᵥ ((g : Matrix ι ι ℂ)ᴴ *ᵥ w) = β • e₀ := by
          have hnorm : star e₀ ⬝ᵥ e₀ = 1 := by simp [dotProduct, e₀, Pi.single_apply]
          rw [pureState_mk, TauCeti.rankOneHermitianProjector_mulVec, hnorm, div_one]
        rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul] at hmulw
      have hβ_ne : β ≠ 0 := fun h0 ↦ hw (by simpa [h0] using hβw.symm)
      have hg_e₀ : (g : Matrix ι ι ℂ) *ᵥ e₀ = β⁻¹ • w := by
        rw [← hβw, smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]
      let GK := Matrix.piKronecker (fun _ : Fin t ↦ (g : Matrix ι ι ℂ))
      have hGK_v₀ : GK *ᵥ v₀ = (β⁻¹ ^ t) • (fun b : Fin t → ι ↦ ∏ r : Fin t, w (b r)) := by
        ext a; rw [piKronecker_mulVec_rankOne, hg_e₀]; simp [Finset.prod_mul_distrib]
      have hI_GK : I *ᵥ (GK *ᵥ v₀) = c • (GK *ᵥ v₀) := by
        rw [Matrix.mulVec_mulVec, ← hI_comm g, ← Matrix.mulVec_mulVec, hI_v₀, Matrix.mulVec_smul]
      rw [hGK_v₀, Matrix.mulVec_smul, smul_comm c (β⁻¹ ^ t)] at hI_GK
      exact smul_right_injective _ (pow_ne_zero t (inv_ne_zero hβ_ne)) hI_GK
  have hI_entry : I = c • symProjector t ι := by
    ext a b; let μ (x : Fin t → ι) : ι →₀ ℕ := ∑ r : Fin t, Finsupp.single (x r) 1
    let P : MvPolynomial ι ℂ :=
      ∑ x : Fin t → ι, MvPolynomial.C (I a x) * ∏ r : Fin t, MvPolynomial.X (x r)
    let Q : MvPolynomial ι ℂ := MvPolynomial.C c * ∏ r : Fin t, MvPolynomial.X (a r)
    have hPQ : P = Q := MvPolynomial.funext fun w ↦ by
      simpa [P, Q, Matrix.mulVec, dotProduct, map_sum] using congrFun (hI_vec w) a
    have hcoeff := congrArg (fun p : MvPolynomial ι ℂ ↦ p.coeff (μ b)) hPQ
    have hmon (x : Fin t → ι) : (∏ r : Fin t, (MvPolynomial.X (x r) : MvPolynomial ι ℂ)) =
        MvPolynomial.monomial (μ x) (1 : ℂ) := by
      simp [μ, MvPolynomial.X, MvPolynomial.monomial_sum_one]
    simp only [P, Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, hmon,
      MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero] at hcoeff
    have hsym_orb (x y : Fin t → ι) (hμ : μ x = μ y) : I a x = I a y := by
      obtain ⟨π, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp (Sym.sum_single_eq_sum_single_iff.mp hμ)
      have hrow := congr_fun₂ (hI_perm π) a (x ∘ ⇑π)
      rw [mul_permTensorMatrix_apply] at hrow
      rwa [show (x ∘ ⇑π) ∘ ⇑π⁻¹ = x from by ext i; simp] at hrow
    have hlhs : (∑ x : Fin t → ι, if μ x = μ b then I a x else 0) =
        (Fintype.card {x : Fin t → ι // μ x = μ b} : ℂ) * I a b := by
      rw [← Finset.sum_filter, Finset.sum_congr rfl fun x hx ↦
        hsym_orb x b (Finset.mem_filter.mp hx).2, Finset.sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype]
    rw [hlhs] at hcoeff
    have hF_ne : (Fintype.card {x : Fin t → ι // μ x = μ b} : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨b, rfl⟩⟩).ne'
    by_cases hba : μ a = μ b
    · let F := {x : Fin t → ι // Sym.ofFn x = Sym.ofFn a}
      let S := {π : Equiv.Perm (Fin t) // a ∘ ⇑π = a}
      have hFS_eq : Fintype.card {x : Fin t → ι // μ x = μ b} = Fintype.card F :=
        Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun x ↦ by
          change μ x = μ b ↔ Sym.ofFn x = Sym.ofFn a
          rw [← hba]; exact Sym.sum_single_eq_sum_single_iff)
      have hsym_val : symProjector t ι a b = (Fintype.card F : ℂ)⁻¹ := by
        rw [symProjector_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        simp_rw [permTensorMatrix_apply]
        have hsumS : (∑ π : Equiv.Perm (Fin t), (if a ∘ ⇑π = b then (1 : ℂ) else 0)) =
            (Fintype.card S : ℂ) := by
          rw [Finset.sum_boole, ← Fintype.card_subtype]
          exact congrArg Nat.cast (card_perm_comp_eq (Sym.sum_single_eq_sum_single_iff.mp hba))
        have hS_ne : (Fintype.card S : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨1, rfl⟩⟩).ne'
        have hfacC : (Nat.factorial t : ℂ) = (Fintype.card F : ℂ) * (Fintype.card S : ℂ) := by
          exact_mod_cast (card_fiber_mul_card_stab a).symm
        rw [hsumS, hfacC, mul_inv, mul_assoc, inv_mul_cancel₀ hS_ne, mul_one]
      simp only [hba, ↓reduceIte] at hcoeff
      rw [Matrix.smul_apply, smul_eq_mul, hsym_val, ← hFS_eq]
      exact mul_left_cancel₀ hF_ne (by rw [hcoeff, mul_left_comm, mul_inv_cancel₀ hF_ne, mul_one])
    · simp only [hba, ↓reduceIte] at hcoeff
      have hno : ¬∃ π : Equiv.Perm (Fin t), a ∘ ⇑π = b := fun ⟨π, hπ⟩ ↦
        hba (Sym.sum_single_eq_sum_single_iff.mpr (Sym.ofFn_eq_ofFn_iff.mpr ⟨π, hπ⟩))
      have hsym0 : symProjector t ι a b = 0 := by
        rw [symProjector_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        simp_rw [permTensorMatrix_apply]
        rw [Finset.sum_eq_zero fun π _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hno ⟨π, heq⟩),
          mul_zero]
      rw [(mul_eq_zero.mp hcoeff).resolve_left hF_ne, Matrix.smul_apply, smul_eq_mul, hsym0,
        mul_zero]
  have htr : I.trace = 1 := by
    dsimp only [I]; rw [trace_integral_eq integrable_nCopyPureState]
    simp [nCopyPureState_trace, integral_const, probReal_univ]
  have hc : c = (symSubspaceDim t (Fintype.card ι) : ℂ)⁻¹ := by
    have htr2 := congrArg Matrix.trace hI_entry
    rw [htr, Matrix.trace_smul, smul_eq_mul, trace_symProjector] at htr2
    exact eq_inv_of_mul_eq_one_left htr2.symm
  rwa [← hc]

theorem integral_nCopyPureState_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (t : ℕ) (a b : Fin t → ι) :
    ∫ φ : ℙ ℂ (ι → ℂ), nCopyPureState t φ a b ∂haarPureStateMeasure (ι := ι) =
      (symSubspaceDim t (Fintype.card ι) : ℂ)⁻¹ * symProjector t ι a b := by
  rw [← entry_integral_eq integrable_nCopyPureState a b, integral_nCopyPureState_eq_symProjector t,
    Matrix.smul_apply, smul_eq_mul]

end HaarTensorIdentity

end Papers.arxiv_2609_10072
