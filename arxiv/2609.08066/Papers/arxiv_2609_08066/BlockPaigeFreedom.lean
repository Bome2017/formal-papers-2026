module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degrees of Freedom in the Block Paige Equations

Formalizes Proposition `\label{prop:dof}` from `arXiv:2609.08066` under standard Lean axioms:
counts the `m + m.choose 2` algebraic Paige equations and `s * m + m.choose 2` unknowns `(Γ, G_off)`
for `m` Ritz pairs and boundary width `s`, proves unique explicit solvability when `s = 1`, and
shows for general `1 ≤ s` with nonzero `w_i` and distinct `θ_i` that the solution set forms a
nonempty affine subspace whose direction is the kernel of the Paige linear operator with exact
dimension `m * (s - 1)`.

## Main declarations

- `PaigePair`, `card_paigePair`, `PaigeUnknown`, `PaigeEquation`, `finrank_paigeUnknown`,
  `finrank_paigeEquation`.
- `paigeLinearMap`, `paigeParticularSolution`, `paigeSolutionSpace`, `mem_paigeSolutionSpace_iff`,
  `direction_paigeSolutionSpace`, `mem_ker_paigeLinearMap_iff`.
- `paigeLinearMap_surjective`, `finrank_ker_paigeLinearMap`, `prop_block_paige_dof_unique_one`,
  `prop_block_paige_dof`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`),
  Proposition `\label{prop:dof}` (`main.tex:3591-3619`): `finrank_paigeUnknown`,
  `finrank_paigeEquation`, `prop_block_paige_dof_unique_one`, `prop_block_paige_dof`.
-/

public section

namespace Papers.arxiv_2609_08066

/-! ### Unknowns, equations, and `m + m.choose 2` / `s * m + m.choose 2` dimension counts -/

section PaigeSystemSpaces

/-- Strictly ordered index pairs `{p : ι × ι // p.1 < p.2}` parameterizing the off-diagonal
entries of the symmetric Ritz Gram matrix `Yᵀ Y`. -/
abbrev PaigePair (ι : Type*) [Preorder ι] := {p : ι × ι // p.1 < p.2}

private def paigePairEquivPowersetTwo (ι : Type*) [Fintype ι] [LinearOrder ι] :
    PaigePair ι ≃ {S : Finset ι // S ∈ (Finset.univ : Finset ι).powersetCard 2} where
  toFun p := ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩⟩
  invFun S :=
    have hcard : S.1.card = 2 := (Finset.mem_powersetCard.mp S.2).2
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    ⟨(S.1.min' hne, S.1.max' hne), lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hne))
      fun heq ↦ by
        have hsub : S.1 ⊆ {S.1.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
          (le_antisymm ((Finset.le_max' S.1 x hx).trans_eq heq.symm) (Finset.min'_le S.1 x hx))
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        omega⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    apply Prod.ext
    · refine le_antisymm (Finset.min'_le _ _ (by simp))
        (Finset.le_min' ({a, b} : Finset ι) (Finset.insert_nonempty _ _) _ fun x hx ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact le_rfl; exact hab.le]
    · refine le_antisymm
        (Finset.max'_le ({a, b} : Finset ι) (Finset.insert_nonempty _ _) _ fun x hx ↦ ?_)
        (Finset.le_max' ({a, b} : Finset ι) b (by simp))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hab.le; exact le_rfl]
  right_inv S := by
    have hcard : S.1.card = 2 := (Finset.mem_powersetCard.mp S.2).2
    have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : S.1.min' hne ≠ S.1.max' hne := fun heq ↦ by
      have hsub : S.1 ⊆ {S.1.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' S.1 x hx).trans_eq heq.symm) (Finset.min'_le S.1 x hx))
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    have hsub : ({S.1.min' hne, S.1.max' hne} : Finset ι) ⊆ S.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.min'_mem _ _
      · exact Finset.max'_mem _ _
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hlt, hcard]))

/-- There are `(Fintype.card ι).choose 2` strictly ordered off-diagonal index pairs. -/
theorem card_paigePair (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Fintype.card (PaigePair ι) = (Fintype.card ι).choose 2 := by
  rw [Fintype.card_congr (paigePairEquivPowersetTwo ι), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-- Unknown vector `(Γ, G_off)` of the algebraic Paige system, with columns `Γ i : Fin s → ℝ`
and strictly upper-triangular off-diagonal Gram entries `G_off ⟨(i, j), hij⟩ : ℝ`. -/
abbrev PaigeUnknown (ι : Type*) [Preorder ι] (s : ℕ) :=
  (ι → Fin s → ℝ) × (PaigePair ι → ℝ)

/-- Right-hand side space of the `m` diagonal and `m.choose 2` off-diagonal Paige equations. -/
abbrev PaigeEquation (ι : Type*) [Preorder ι] : Type _ :=
  (ι → ℝ) × (PaigePair ι → ℝ)

/-- The number of scalar unknowns in `PaigeUnknown ι s` is `s * m + m.choose 2`. -/
theorem finrank_paigeUnknown (ι : Type*) [Fintype ι] [LinearOrder ι] (s : ℕ) :
    Module.finrank ℝ (PaigeUnknown ι s) = s * Fintype.card ι + (Fintype.card ι).choose 2 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, card_paigePair, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι) s]

/-- The number of scalar equations in `PaigeEquation ι` is `m + m.choose 2`. -/
theorem finrank_paigeEquation (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Module.finrank ℝ (PaigeEquation ι) = Fintype.card ι + (Fintype.card ι).choose 2 := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, card_paigePair]

end PaigeSystemSpaces

/-! ### Paige Linear Operator, Affine Solution Space, and Kernel Dimension -/

section PaigeDegreesOfFreedom

/-- Linear operator of the algebraic block Paige system `\eqref{eq:block-paige-diag}`–
`\eqref{eq:block-paige-offdiag}` mapping `(g, G_off)` to
`(i ↦ w_i ⬝ᵥ g_i, (i < j) ↦ (θ_j - θ_i) * G_off_{ij} - (g_j ⬝ᵥ w_i - g_i ⬝ᵥ w_j))`. -/
def paigeLinearMap {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) :
    PaigeUnknown ι s →ₗ[ℝ] PaigeEquation ι where
  toFun u :=
    (fun i ↦ w i ⬝ᵥ u.1 i,
     fun p ↦ (θ p.1.2 - θ p.1.1) * u.2 p - (u.1 p.1.2 ⬝ᵥ w p.1.1 - u.1 p.1.1 ⬝ᵥ w p.1.2))
  map_add' u v := by
    ext i
    · simp [dotProduct_add]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]
      ring
  map_smul' c u := by
    ext i
    · simp [dotProduct_smul]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_dotProduct]
      ring

theorem paigeLinearMap_apply {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (u : PaigeUnknown ι s) :
    paigeLinearMap θ w u =
      (fun i ↦ w i ⬝ᵥ u.1 i,
       fun p ↦ (θ p.1.2 - θ p.1.1) * u.2 p - (u.1 p.1.2 ⬝ᵥ w p.1.1 - u.1 p.1.1 ⬝ᵥ w p.1.2)) := by
  rfl

/-- Explicit particular solution `(Γ₀, G_off₀)` obtained by placing `g_i` along `w_i` and solving
the off-diagonal equations via `θ_j - θ_i ≠ 0`. -/
noncomputable def paigeParticularSolution {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ) :
    PaigeUnknown ι s :=
  let g : ι → Fin s → ℝ := fun i ↦ (rhsDiag i / (w i ⬝ᵥ w i)) • w i
  let goff : PaigePair ι → ℝ := fun p ↦
    (g p.1.2 ⬝ᵥ w p.1.1 - g p.1.1 ⬝ᵥ w p.1.2 + rhsOff p) / (θ p.1.2 - θ p.1.1)
  (g, goff)

private lemma dotProduct_self_ne_zero {s : ℕ} {x : Fin s → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ x ≠ 0 := by
  intro h0
  apply hx
  ext a
  have hsum : ∑ b : Fin s, x b * x b = 0 := h0
  have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin s)), 0 ≤ x b * x b :=
    fun b _ ↦ mul_self_nonneg (x b)
  have hterm := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum a (Finset.mem_univ a)
  exact mul_self_eq_zero.mp hterm

theorem paigeLinearMap_paigeParticularSolution {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (hw : ∀ i, w i ≠ 0) (hθ : Function.Injective θ)
    (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ) :
    paigeLinearMap θ w (paigeParticularSolution θ w rhsDiag rhsOff) = (rhsDiag, rhsOff) := by
  ext i
  · simp only [paigeLinearMap_apply, paigeParticularSolution, dotProduct_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ (dotProduct_self_ne_zero (hw i))]
  · simp only [paigeLinearMap_apply, paigeParticularSolution]
    have hdiff : θ i.1.2 - θ i.1.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ i.2.ne' (hθ h)
    rw [mul_div_cancel₀ _ hdiff]
    ring

/-- The affine subspace of all solutions `(Γ, G_off)` to the algebraic Paige equations
`\eqref{eq:block-paige-diag}`–`\eqref{eq:block-paige-offdiag}`. -/
def paigeSolutionSpace {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ) :
    AffineSubspace ℝ (PaigeUnknown ι s) where
  carrier := {u | paigeLinearMap θ w u = (rhsDiag, rhsOff)}
  smul_vsub_vadd_mem' c u₁ u₂ u₃ h₁ h₂ h₃ := by
    change paigeLinearMap θ w (c • (u₁ -ᵥ u₂) +ᵥ u₃) = (rhsDiag, rhsOff)
    simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub]
    rw [Set.mem_ofPred.mp h₁, Set.mem_ofPred.mp h₂, Set.mem_ofPred.mp h₃, sub_self, smul_zero,
      zero_add]

theorem mem_paigeSolutionSpace_iff {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ)
    (u : PaigeUnknown ι s) :
    u ∈ paigeSolutionSpace θ w rhsDiag rhsOff ↔
      (∀ i, w i ⬝ᵥ u.1 i = rhsDiag i) ∧
      (∀ p : PaigePair ι,
        (θ p.1.2 - θ p.1.1) * u.2 p - (u.1 p.1.2 ⬝ᵥ w p.1.1 - u.1 p.1.1 ⬝ᵥ w p.1.2) =
          rhsOff p) := by
  change paigeLinearMap θ w u = (rhsDiag, rhsOff) ↔ _
  simp only [Prod.ext_iff, paigeLinearMap_apply, funext_iff]

theorem direction_paigeSolutionSpace {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (hw : ∀ i, w i ≠ 0) (hθ : Function.Injective θ)
    (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ) :
    (paigeSolutionSpace θ w rhsDiag rhsOff).direction = LinearMap.ker (paigeLinearMap θ w) := by
  let u₀ := paigeParticularSolution θ w rhsDiag rhsOff
  have hu₀ : u₀ ∈ paigeSolutionSpace θ w rhsDiag rhsOff := by
    change paigeLinearMap θ w u₀ = (rhsDiag, rhsOff)
    exact paigeLinearMap_paigeParticularSolution θ w hw hθ rhsDiag rhsOff
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hu₀, LinearMap.mem_ker]
  change paigeLinearMap θ w (v + u₀) = (rhsDiag, rhsOff) ↔ paigeLinearMap θ w v = 0
  rw [map_add, show paigeLinearMap θ w u₀ = (rhsDiag, rhsOff) from hu₀,
    add_eq_right]

theorem mem_ker_paigeLinearMap_iff {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (hθ : Function.Injective θ) (u : PaigeUnknown ι s) :
    u ∈ LinearMap.ker (paigeLinearMap θ w) ↔
      (∀ i, w i ⬝ᵥ u.1 i = 0) ∧
      ∀ p : PaigePair ι,
        u.2 p = (u.1 p.1.2 ⬝ᵥ w p.1.1 - u.1 p.1.1 ⬝ᵥ w p.1.2) / (θ p.1.2 - θ p.1.1) := by
  rw [LinearMap.mem_ker]
  simp only [Prod.ext_iff, paigeLinearMap_apply, funext_iff, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun p ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun p ↦ ?_⟩⟩
  · have hdiff : θ p.1.2 - θ p.1.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ p.2.ne' (hθ h)
    exact eq_div_of_mul_eq hdiff (by linarith [h2 p])
  · have hdiff : θ p.1.2 - θ p.1.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ p.2.ne' (hθ h)
    rw [h2 p, mul_div_cancel₀ _ hdiff, sub_self]

theorem paigeLinearMap_surjective {ι : Type*} [LinearOrder ι] {s : ℕ}
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (hw : ∀ i, w i ≠ 0) (hθ : Function.Injective θ) :
    Function.Surjective (paigeLinearMap θ w) := fun ⟨rhsDiag, rhsOff⟩ ↦
  ⟨paigeParticularSolution θ w rhsDiag rhsOff,
    paigeLinearMap_paigeParticularSolution θ w hw hθ rhsDiag rhsOff⟩

theorem finrank_ker_paigeLinearMap {ι : Type*} [Fintype ι] [LinearOrder ι] {s : ℕ}
    (hs : 1 ≤ s) (θ : ι → ℝ) (w : ι → Fin s → ℝ) (hw : ∀ i, w i ≠ 0)
    (hθ : Function.Injective θ) :
    Module.finrank ℝ (LinearMap.ker (paigeLinearMap θ w)) = Fintype.card ι * (s - 1) := by
  have hsurj : LinearMap.range (paigeLinearMap θ w) = ⊤ :=
    LinearMap.range_eq_top.mpr (paigeLinearMap_surjective θ w hw hθ)
  have hrk := LinearMap.finrank_range_add_finrank_ker (paigeLinearMap θ w)
  rw [hsurj, finrank_top, finrank_paigeEquation, finrank_paigeUnknown] at hrk
  have hle : Fintype.card ι ≤ s * Fintype.card ι := Nat.le_mul_of_pos_left _ hs
  rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (Fintype.card ι) s]
  omega

/-- Unique-solution case `s = 1` of Proposition `\label{prop:dof}`, with explicit coordinate
formulas `g_i = rhsDiag_i / w_i` and `G_off_{ij}`. -/
theorem prop_block_paige_dof_unique_one {ι : Type*} [Fintype ι] [LinearOrder ι]
    (θ : ι → ℝ) (w : ι → Fin 1 → ℝ) (hw : ∀ i, w i ≠ 0) (hθ : Function.Injective θ)
    (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ) :
    Module.finrank ℝ (PaigeEquation ι) = Fintype.card ι + (Fintype.card ι).choose 2 ∧
      Module.finrank ℝ (PaigeUnknown ι 1) = Fintype.card ι + (Fintype.card ι).choose 2 ∧
      ∃! u : PaigeUnknown ι 1, paigeLinearMap θ w u = (rhsDiag, rhsOff) ∧
        (∀ i, u.1 i 0 = rhsDiag i / w i 0) ∧
        ∀ p : PaigePair ι,
          u.2 p = (u.1 p.1.2 ⬝ᵥ w p.1.1 - u.1 p.1.1 ⬝ᵥ w p.1.2 + rhsOff p) /
            (θ p.1.2 - θ p.1.1) := by
  have hdim_eq := finrank_paigeEquation ι
  have hdim_unk : Module.finrank ℝ (PaigeUnknown ι 1) =
      Fintype.card ι + (Fintype.card ι).choose 2 := by
    simpa [one_mul] using finrank_paigeUnknown ι 1
  let u₀ := paigeParticularSolution θ w rhsDiag rhsOff
  have hu₀_map := paigeLinearMap_paigeParticularSolution θ w hw hθ rhsDiag rhsOff
  have hu₀_g : ∀ i, u₀.1 i 0 = rhsDiag i / w i 0 := fun i ↦ by
    have hwi : w i 0 ≠ 0 := fun h0 ↦ hw i (funext fun j ↦ by fin_cases j; exact h0)
    simp only [u₀, paigeParticularSolution, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_one]
    field_simp [hwi]
  have hu₀_off : ∀ p : PaigePair ι,
      u₀.2 p = (u₀.1 p.1.2 ⬝ᵥ w p.1.1 - u₀.1 p.1.1 ⬝ᵥ w p.1.2 + rhsOff p) /
        (θ p.1.2 - θ p.1.1) := fun _ ↦ rfl
  refine ⟨hdim_eq, hdim_unk, u₀, ⟨hu₀_map, hu₀_g, hu₀_off⟩, fun u ⟨hu_map, _, _⟩ ↦ ?_⟩
  have hker : u - u₀ ∈ LinearMap.ker (paigeLinearMap θ w) := by
    rw [LinearMap.mem_ker, map_sub, hu_map, hu₀_map, sub_self]
  have hker_bot : LinearMap.ker (paigeLinearMap θ w) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, finrank_ker_paigeLinearMap le_rfl θ w hw hθ]
    simp
  rw [hker_bot, Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- **Proposition `\label{prop:dof}`**: counts the `m + m.choose 2` Paige equations and
`s * m + m.choose 2` unknowns `(Γ, G_off)`; for `1 ≤ s`, `w_i ≠ 0`, and distinct `θ_i`, proves the
solution set is a nonempty `AffineSubspace` with direction dimension `m * (s - 1)` where each `g_i`
has fixed component along `w_i`, its `s - 1` orthogonal components are unconstrained, and `G_off`
is uniquely determined by `Γ`. -/
theorem prop_block_paige_dof {ι : Type*} [Fintype ι] [LinearOrder ι] {s : ℕ} (hs : 1 ≤ s)
    (θ : ι → ℝ) (w : ι → Fin s → ℝ) (hw : ∀ i, w i ≠ 0) (hθ : Function.Injective θ)
    (rhsDiag : ι → ℝ) (rhsOff : PaigePair ι → ℝ) :
    Module.finrank ℝ (PaigeEquation ι) = Fintype.card ι + (Fintype.card ι).choose 2 ∧
      Module.finrank ℝ (PaigeUnknown ι s) = s * Fintype.card ι + (Fintype.card ι).choose 2 ∧
      (paigeSolutionSpace θ w rhsDiag rhsOff : Set (PaigeUnknown ι s)).Nonempty ∧
      Module.finrank ℝ (paigeSolutionSpace θ w rhsDiag rhsOff).direction =
        Fintype.card ι * (s - 1) ∧
      (∀ u ∈ paigeSolutionSpace θ w rhsDiag rhsOff, ∀ δg : ι → Fin s → ℝ,
        (∀ i, w i ⬝ᵥ δg i = 0) →
        ∃! δG : PaigePair ι → ℝ,
          (u.1 + δg, u.2 + δG) ∈ paigeSolutionSpace θ w rhsDiag rhsOff) := by
  refine ⟨finrank_paigeEquation ι, finrank_paigeUnknown ι s,
    ⟨paigeParticularSolution θ w rhsDiag rhsOff,
      paigeLinearMap_paigeParticularSolution θ w hw hθ rhsDiag rhsOff⟩, ?_, ?_⟩
  · rw [direction_paigeSolutionSpace θ w hw hθ rhsDiag rhsOff]
    exact finrank_ker_paigeLinearMap hs θ w hw hθ
  · intro u hu δg hδg
    let S := paigeSolutionSpace θ w rhsDiag rhsOff
    let δG₀ : PaigePair ι → ℝ := fun p ↦
      (δg p.1.2 ⬝ᵥ w p.1.1 - δg p.1.1 ⬝ᵥ w p.1.2) / (θ p.1.2 - θ p.1.1)
    have hker : (δg, δG₀) ∈ LinearMap.ker (paigeLinearMap θ w) :=
      (mem_ker_paigeLinearMap_iff θ w hθ (δg, δG₀)).mpr ⟨hδg, fun _ ↦ rfl⟩
    have hu_map : paigeLinearMap θ w u = (rhsDiag, rhsOff) := hu
    refine ⟨δG₀, ?_, fun δG hδG ↦ ?_⟩
    · change paigeLinearMap θ w (u + (δg, δG₀)) = (rhsDiag, rhsOff)
      rw [map_add, hu_map, LinearMap.mem_ker.mp hker, add_zero]
    · have hker' : (δg, δG) ∈ LinearMap.ker (paigeLinearMap θ w) := by
        have hsum : paigeLinearMap θ w (u + (δg, δG)) = (rhsDiag, rhsOff) := hδG
        rw [map_add, hu_map] at hsum
        exact LinearMap.mem_ker.mpr (add_left_cancel (hsum.trans (add_zero _).symm))
      exact funext ((mem_ker_paigeLinearMap_iff θ w hθ (δg, δG)).mp hker').2

end PaigeDegreesOfFreedom

end Papers.arxiv_2609_08066
