module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Beyond
   Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
   Time-Dependent Interaction Strengths", arXiv:2608.19519 (v1),
   https://arxiv.org/abs/2608.19519v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.SiteSwap
public import Mathlib.GroupTheory.Perm.Sign

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Electron Antisymmetrization and Impurity-Spin Permutation Symmetry

Formalization of the electron-spin permutation action fixing the impurity site, the fermionic
antisymmetrization projector $\mathcal{A}$, and the electron-permutation invariance of the total
electron-impurity Heisenberg spin-exchange interaction from Parameshwar R. Pasnoori, *Beyond
Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
Time-Dependent Interaction Strengths*, `arXiv:2608.19519v1` (`main.tex:113, 158-170`), under
standard Lean axioms.

## Main declarations

- `electronSitePerm`, `electronSitePermHom`: embedding of electron index permutations
  `Equiv.Perm (Fin N)` into site permutations `Equiv.Perm (Fin (N + 1))` fixing the impurity
  site `0`.
- `wavefunctionPermAction`: simultaneous permutation action of `π : Equiv.Perm (Fin N)` on
  electron spatial coordinates `Fin N → ℝ` and spin indices in `QubitSpace (N + 1)`.
- `antisymmetrize`, `antisymmetrize_action`, `wavefunctionPermAction_antisymmetrize`,
  `antisymmetrize_swap_neg`, `wavefunctionPermAction_swap_antisymmetrize`,
  `antisymmetrize_idempotent`, `exists_antisymmetrize_ne_zero_fin_two`: fermionic
  antisymmetrization projector $\mathcal{A}$, sign-equivariance, oddness under transpositions,
  idempotence, and two-electron nontriviality witness (`main.tex:163-165`).
- `totalImpuritySpinOp`, `sitePermOp_comp_totalImpuritySpinOp`,
  `commutatorOp_sitePermOp_totalImpuritySpinOp`: total electron-impurity Heisenberg spin-exchange
  operator $\sum_{j=1}^N \vec{\sigma}_j \cdot \vec{\sigma}_0$ and its commutation with every
  electron site permutation (`main.tex:113, 169-170`).

## Source correspondence

Corresponds to `main.tex:113, 158-170` of `arXiv:2608.19519v1`.

## Formalization Notes

None for this module; see `README.md#formalization-notes` for paper-wide errata.
-/

public section

namespace Papers.arxiv_2608_19519

open scoped BigOperators

section ElectronPermutations

/-- Embedding of an electron index permutation `π : Equiv.Perm (Fin N)` into site permutations
`Equiv.Perm (Fin (N + 1))` fixing the impurity site `0` and sending `j.succ ↦ (π j).succ`. -/
def electronSitePerm {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.cases 0 fun j ↦ (π j).succ
  invFun := Fin.cases 0 fun j ↦ (π.symm j).succ
  left_inv k := by cases k using Fin.cases with | zero => rfl | succ j => simp
  right_inv k := by cases k using Fin.cases with | zero => rfl | succ j => simp

/-- `electronSitePerm π` fixes the impurity site `0`. -/
@[simp]
theorem electronSitePerm_zero {N : ℕ} (π : Equiv.Perm (Fin N)) :
    electronSitePerm π 0 = 0 := by
  rfl

/-- `electronSitePerm π` maps electron site `j.succ` to `(π j).succ`. -/
@[simp]
theorem electronSitePerm_succ {N : ℕ} (π : Equiv.Perm (Fin N)) (j : Fin N) :
    electronSitePerm π j.succ = (π j).succ := by
  rfl

/-- The inverse of `electronSitePerm π` is `electronSitePerm π.symm`. -/
@[simp]
theorem electronSitePerm_symm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (electronSitePerm π).symm = electronSitePerm π.symm := by
  rfl

/-- The identity permutation maps to the identity site permutation. -/
@[simp]
theorem electronSitePerm_one {N : ℕ} :
    electronSitePerm (1 : Equiv.Perm (Fin N)) = 1 := by
  ext k
  cases k using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- `electronSitePerm` respects permutation multiplication. -/
theorem electronSitePerm_mul {N : ℕ} (π σ : Equiv.Perm (Fin N)) :
    electronSitePerm (π * σ) = electronSitePerm π * electronSitePerm σ := by
  ext k
  cases k using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- `electronSitePerm` maps `π⁻¹` to `(electronSitePerm π)⁻¹`. -/
@[simp]
theorem electronSitePerm_inv {N : ℕ} (π : Equiv.Perm (Fin N)) :
    electronSitePerm π⁻¹ = (electronSitePerm π)⁻¹ := by
  rfl

/-- `electronSitePerm` maps transpositions `Equiv.swap i j` to `Equiv.swap i.succ j.succ`. -/
theorem electronSitePerm_swap {N : ℕ} (i j : Fin N) :
    electronSitePerm (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  ext k
  cases k using Fin.cases with
  | zero =>
    simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  | succ m =>
    by_cases hmi : m = i
    · subst hmi; simp
    · by_cases hmj : m = j
      · subst hmj; simp
      · have h1 : m.succ ≠ i.succ := Fin.succ_injective N |>.ne hmi
        have h2 : m.succ ≠ j.succ := Fin.succ_injective N |>.ne hmj
        simp [Equiv.swap_apply_of_ne_of_ne hmi hmj, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `electronSitePerm` is injective. -/
theorem electronSitePerm_injective {N : ℕ} :
    Function.Injective (electronSitePerm (N := N)) := by
  intro π σ h
  ext1 j
  have hk := congrArg (fun τ : Equiv.Perm (Fin (N + 1)) ↦ τ j.succ) h
  simpa using Fin.succ_injective N hk

/-- Bundled group homomorphism `Equiv.Perm (Fin N) →* Equiv.Perm (Fin (N + 1))` fixing the
impurity site `0`. -/
def electronSitePermHom (N : ℕ) : Equiv.Perm (Fin N) →* Equiv.Perm (Fin (N + 1)) where
  toFun := electronSitePerm
  map_one' := electronSitePerm_one
  map_mul' := electronSitePerm_mul

/-- Evaluation of `electronSitePermHom N` agrees with `electronSitePerm`. -/
@[simp]
theorem coe_electronSitePermHom_apply (N : ℕ) (π : Equiv.Perm (Fin N)) :
    electronSitePermHom N π = electronSitePerm π := by
  rfl

/-- Simultaneous permutation action of `π ∈ S_N` on electron spatial coordinates and spin indices,
fixing the impurity spin index `0`. -/
def wavefunctionPermAction {N : ℕ} (π : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) (x : Fin N → ℝ) :
    QuantumInformation.QubitSpace (N + 1) :=
  QuantumInformation.sitePermOp (electronSitePerm π) (F (fun j ↦ x (π j)))

/-- Definitional expansion of `wavefunctionPermAction`. -/
theorem wavefunctionPermAction_def {N : ℕ} (π : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction π F = fun x ↦
      QuantumInformation.sitePermOp (electronSitePerm π) (F (fun j ↦ x (π j))) := by
  rfl

/-- Pointwise evaluation of `wavefunctionPermAction`. -/
@[simp]
theorem wavefunctionPermAction_apply {N : ℕ} (π : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) (x : Fin N → ℝ) :
    wavefunctionPermAction π F x =
      QuantumInformation.sitePermOp (electronSitePerm π) (F (fun j ↦ x (π j))) := by
  rfl

/-- Coordinate representation of `wavefunctionPermAction` in spin indices and spatial
coordinates. -/
theorem wavefunctionPermAction_ofLp {N : ℕ} (π : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) (x : Fin N → ℝ)
    (b : Fin (N + 1) → Bool) :
    (wavefunctionPermAction π F x).ofLp b =
      (F (fun j ↦ x (π j))).ofLp (fun k ↦ b (electronSitePerm π k)) := by
  rw [wavefunctionPermAction_apply, QuantumInformation.sitePermOp_apply]

/-- The identity permutation acts trivially under `wavefunctionPermAction`. -/
@[simp]
theorem wavefunctionPermAction_one {N : ℕ}
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction (1 : Equiv.Perm (Fin N)) F = F := by
  ext x b
  simp

/-- `wavefunctionPermAction` satisfies the left monoid action associativity law. -/
theorem wavefunctionPermAction_mul {N : ℕ} (π σ : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction (π * σ) F =
      wavefunctionPermAction π (wavefunctionPermAction σ F) := by
  ext x b
  simp [Equiv.Perm.mul_apply, electronSitePerm_mul]

/-- Linearity of `wavefunctionPermAction` under pointwise addition. -/
theorem wavefunctionPermAction_add {N : ℕ} (π : Equiv.Perm (Fin N))
    (F G : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction π (F + G) =
      wavefunctionPermAction π F + wavefunctionPermAction π G := by
  ext x b
  simp

/-- Linearity of `wavefunctionPermAction` under scalar multiplication. -/
theorem wavefunctionPermAction_smul {N : ℕ} (π : Equiv.Perm (Fin N)) (c : ℂ)
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction π (c • F) = c • wavefunctionPermAction π F := by
  ext x b
  simp

/-- Fermionic antisymmetrization projector $\mathcal{A}$ acting simultaneously on electron spatial
coordinates and spin indices while preserving the impurity spin `0`. -/
noncomputable def antisymmetrize {N : ℕ}
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) (x : Fin N → ℝ) :
    QuantumInformation.QubitSpace (N + 1) :=
  (1 / (Nat.factorial N : ℂ)) •
    ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) • wavefunctionPermAction π F x

/-- Function-level definitional expansion of `antisymmetrize`. -/
theorem antisymmetrize_def {N : ℕ}
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    antisymmetrize F = fun x ↦ (1 / (Nat.factorial N : ℂ)) •
      ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) • wavefunctionPermAction π F x := by
  rfl

/-- Pointwise evaluation of `antisymmetrize`. -/
theorem antisymmetrize_apply {N : ℕ}
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) (x : Fin N → ℝ) :
    antisymmetrize F x = (1 / (Nat.factorial N : ℂ)) •
      ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) • wavefunctionPermAction π F x := by
  rfl

private lemma sign_cast_mul_sign_cast {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- Precomposing with `wavefunctionPermAction σ` multiplies `antisymmetrize F` by `sign σ`. -/
theorem antisymmetrize_action {N : ℕ} (σ : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    antisymmetrize (wavefunctionPermAction σ F) =
      (Equiv.Perm.sign σ : ℂ) • antisymmetrize F := by
  ext x b
  simp only [antisymmetrize_apply, Pi.smul_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul]
  have hsum :
      ∑ π : Equiv.Perm (Fin N),
          (Equiv.Perm.sign π : ℂ) *
            (wavefunctionPermAction π (wavefunctionPermAction σ F) x).ofLp b =
        ∑ τ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℂ) *
            ((Equiv.Perm.sign τ : ℂ) * (wavefunctionPermAction τ F x).ofLp b) := by
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π ↦ ?_
    rw [Equiv.coe_mulRight, ← wavefunctionPermAction_mul]
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    have hsq := sign_cast_mul_sign_cast σ
    calc
      (Equiv.Perm.sign π : ℂ) * (wavefunctionPermAction (π * σ) F x).ofLp b
          = ((Equiv.Perm.sign π : ℂ) * ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ))) *
              (wavefunctionPermAction (π * σ) F x).ofLp b := by
              rw [hsq, mul_one]
      _ = (Equiv.Perm.sign σ : ℂ) *
            (((Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign σ : ℂ)) *
              (wavefunctionPermAction (π * σ) F x).ofLp b) := by ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Acting on `antisymmetrize F` with `wavefunctionPermAction σ` multiplies it by `sign σ`. -/
theorem wavefunctionPermAction_antisymmetrize {N : ℕ} (σ : Equiv.Perm (Fin N))
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction σ (antisymmetrize F) =
      (Equiv.Perm.sign σ : ℂ) • antisymmetrize F := by
  ext x b
  rw [wavefunctionPermAction_ofLp, antisymmetrize_apply]
  simp only [antisymmetrize_apply, Pi.smul_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ π : Equiv.Perm (Fin N),
      (wavefunctionPermAction π F (fun j ↦ x (σ j))).ofLp
          (fun k ↦ b (electronSitePerm σ k)) =
        (wavefunctionPermAction (σ * π) F x).ofLp b := by
    intro π
    simp [electronSitePerm_mul, Equiv.Perm.mul_apply]
  have hsum :
      ∑ π : Equiv.Perm (Fin N),
          (Equiv.Perm.sign π : ℂ) *
            (wavefunctionPermAction π F (fun j ↦ x (σ j))).ofLp
              (fun k ↦ b (electronSitePerm σ k)) =
        ∑ τ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℂ) *
            ((Equiv.Perm.sign τ : ℂ) * (wavefunctionPermAction τ F x).ofLp b) := by
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π ↦ ?_
    rw [Equiv.coe_mulLeft, hterm π]
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    have hsq := sign_cast_mul_sign_cast σ
    calc
      (Equiv.Perm.sign π : ℂ) * (wavefunctionPermAction (σ * π) F x).ofLp b
          = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * (Equiv.Perm.sign π : ℂ) *
              (wavefunctionPermAction (σ * π) F x).ofLp b := by
              rw [hsq, one_mul]
      _ = (Equiv.Perm.sign σ : ℂ) *
            (((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign π : ℂ)) *
              (wavefunctionPermAction (σ * π) F x).ofLp b) := by ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Swapping two distinct electrons `i ≠ j` negates `antisymmetrize`. -/
theorem antisymmetrize_swap_neg {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    antisymmetrize (wavefunctionPermAction (Equiv.swap i j) F) = -antisymmetrize F := by
  rw [antisymmetrize_action, Equiv.Perm.sign_swap hij]
  simp

/-- `antisymmetrize F` is odd under swapping any two distinct electrons `i ≠ j`. -/
theorem wavefunctionPermAction_swap_antisymmetrize {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    wavefunctionPermAction (Equiv.swap i j) (antisymmetrize F) = -antisymmetrize F := by
  rw [wavefunctionPermAction_antisymmetrize, Equiv.Perm.sign_swap hij]
  simp

/-- The antisymmetrization operator $\mathcal{A}$ is idempotent:
$\mathcal{A}(\mathcal{A} F) = \mathcal{A} F$. -/
theorem antisymmetrize_idempotent {N : ℕ}
    (F : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) :
    antisymmetrize (antisymmetrize F) = antisymmetrize F := by
  ext x
  have hterm : ∀ π : Equiv.Perm (Fin N),
      (Equiv.Perm.sign π : ℂ) • wavefunctionPermAction π (antisymmetrize F) x =
        antisymmetrize F x := by
    intro π
    rw [wavefunctionPermAction_antisymmetrize, Pi.smul_apply, smul_smul,
      sign_cast_mul_sign_cast, one_smul]
  rw [antisymmetrize_apply]
  have hsum : ∑ π : Equiv.Perm (Fin N),
      (Equiv.Perm.sign π : ℂ) • wavefunctionPermAction π (antisymmetrize F) x =
      (Nat.factorial N : ℂ) • antisymmetrize F x := by
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hfac : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [hsum, smul_smul, one_div_mul_cancel hfac, one_smul]

/-- Nontriviality witness: for $N = 2$ electrons, antisymmetrizing a localized spin-basis
wavefunction yields a nonzero antisymmetric state. -/
theorem exists_antisymmetrize_ne_zero_fin_two :
    ∃ F : (Fin 2 → ℝ) → QuantumInformation.QubitSpace 3,
      antisymmetrize F ≠ 0 := by
  let F : (Fin 2 → ℝ) → QuantumInformation.QubitSpace 3 :=
    fun x ↦ if x 0 = 0 ∧ x 1 = 1 then QuantumInformation.ket ![false, false, true] else 0
  refine ⟨F, ?_⟩
  intro h
  have heval := congrArg (fun G : (Fin 2 → ℝ) → QuantumInformation.QubitSpace 3 ↦
    (G ![0, 1]).ofLp ![false, false, true]) h
  rw [antisymmetrize_apply] at heval
  have hperm : ∀ π : Equiv.Perm (Fin 2),
      π = 1 ∨ π = Equiv.swap 0 1 := by
    intro π
    by_cases h0 : π 0 = 0
    · left
      ext1 k
      fin_cases k
      · exact h0
      · have h1 : π 1 ≠ 0 := by
          intro h10
          have := π.injective (h10.trans h0.symm)
          omega
        exact Fin.eq_one_of_ne_zero _ h1
    · right
      have h01 : π 0 = 1 := Fin.eq_one_of_ne_zero _ h0
      have h10 : π 1 = 0 := by
        by_contra h11
        have := Fin.eq_one_of_ne_zero _ h11
        have := π.injective (this.trans h01.symm)
        omega
      ext1 k
      fin_cases k <;> simp [h01, h10]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext π
    simp [hperm π]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] at heval
  rw [hcard, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)] at heval
  have h1 : (wavefunctionPermAction (1 : Equiv.Perm (Fin 2)) F ![0, 1]).ofLp
      ![false, false, true] = 1 := by
    simp [F, QuantumInformation.ket_apply]
  have hswap : (wavefunctionPermAction (Equiv.swap (0 : Fin 2) 1) F ![0, 1]).ofLp
      ![false, false, true] = 0 := by
    simp [F]
  rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    h1, hswap] at heval
  norm_num at heval

/-- Total electron-impurity Heisenberg spin-exchange operator
$\sum_{j=1}^N \vec{\sigma}_j \cdot \vec{\sigma}_0$ on `QubitSpace (N + 1)` (impurity at `0`,
electrons at `1, ..., N`). -/
noncomputable def totalImpuritySpinOp (N : ℕ) :
    QuantumInformation.QubitSpace (N + 1) →ₗ[ℂ] QuantumInformation.QubitSpace (N + 1) :=
  ∑ j : Fin N, QuantumInformation.heisenbergSpinOp j.succ 0

/-- Definitional expansion of `totalImpuritySpinOp`. -/
theorem totalImpuritySpinOp_def (N : ℕ) :
    totalImpuritySpinOp N = ∑ j : Fin N, QuantumInformation.heisenbergSpinOp j.succ 0 := by
  rfl

/-- Pointwise evaluation of `totalImpuritySpinOp`. -/
@[simp]
theorem totalImpuritySpinOp_apply (N : ℕ) (ψ : QuantumInformation.QubitSpace (N + 1)) :
    totalImpuritySpinOp N ψ =
      ∑ j : Fin N, QuantumInformation.heisenbergSpinOp j.succ 0 ψ := by
  simp [totalImpuritySpinOp_def]

/-- Every electron site permutation `sitePermOp (electronSitePerm π)` commutes with
`totalImpuritySpinOp N`. -/
theorem sitePermOp_comp_totalImpuritySpinOp {N : ℕ} (π : Equiv.Perm (Fin N)) :
    QuantumInformation.sitePermOp (electronSitePerm π) ∘ₗ totalImpuritySpinOp N =
      totalImpuritySpinOp N ∘ₗ QuantumInformation.sitePermOp (electronSitePerm π) := by
  ext1 ψ
  simp only [LinearMap.comp_apply, totalImpuritySpinOp_apply, map_sum]
  have hterm :
      ∑ j : Fin N,
          QuantumInformation.sitePermOp (electronSitePerm π)
            (QuantumInformation.heisenbergSpinOp j.succ 0 ψ) =
        ∑ j : Fin N,
          QuantumInformation.heisenbergSpinOp (π j).succ 0
            (QuantumInformation.sitePermOp (electronSitePerm π) ψ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomp := DFunLike.congr_fun
      (QuantumInformation.sitePermOp_comp_heisenbergSpinOp (electronSitePerm π) j.succ 0) ψ
    simpa only [LinearMap.comp_apply, electronSitePerm_succ, electronSitePerm_zero] using hcomp
  rw [hterm]
  exact Equiv.sum_comp π fun j ↦
    QuantumInformation.heisenbergSpinOp j.succ 0
      (QuantumInformation.sitePermOp (electronSitePerm π) ψ)

/-- Operator commutator of `sitePermOp (electronSitePerm π)` and `totalImpuritySpinOp N`
vanishes. -/
theorem commutatorOp_sitePermOp_totalImpuritySpinOp {N : ℕ} (π : Equiv.Perm (Fin N)) :
    QuantumInformation.commutatorOp
      (QuantumInformation.sitePermOp (electronSitePerm π)) (totalImpuritySpinOp N) = 0 := by
  rw [QuantumInformation.commutatorOp_eq_zero_iff]
  exact sitePermOp_comp_totalImpuritySpinOp π

end ElectronPermutations

end Papers.arxiv_2608_19519
