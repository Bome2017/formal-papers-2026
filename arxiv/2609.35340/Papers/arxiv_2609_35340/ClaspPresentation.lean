module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35340.CyclicPresentation

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Clasp Generators and the Contraction Presentation of the Pure Braid Group

Formalizes Sections 5.1–5.4 and the contracted pure-braid presentation of Section 5.5 of Sofia
Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and bonded braids*
(`arXiv:2609.35340v1`), on `TauCeti.BraidGroup n`, `TauCeti.BraidGroup.pureSubgroup n`, and
`PresentedGroup`, in Lean with standard Lean axioms:

1. **Clasp generators, normal generation, and conjugation identities**: defines `claspGen i =
   sigma i ^ 2` and the clasp-conjugate pure braid generators `claspConjGen i j hij`, proves that
   `pureSubgroup n` is the normal closure of all clasps and (for `2 ≤ n`) of the single first clasp
   `claspGen 0`, and establishes all clasp-crossing conjugation identities together with the
   element-level contracted clasp identities in `BraidGroup n`.
2. **Contraction presentation of `P_n`**: defines `ClaspAmbientGroup n` imposing the Artin braid
   relations, far commutation, and the four contracted clasp
   relations of `\label{Pclaspres}`, proves all four cyclic pure braid relations `P₁–P₄` on
   `claspAmbientConjGen`, and deduces the subgroup isomorphism
   `claspAmbientPureSubgroupEquiv : claspAmbientPureSubgroup n ≃* pureSubgroup n`.
   (The `n = 4` counterexample `ClaspLiteralAmbientGroup 4` when `\label{Prel1}` is omitted and the
   redundant clasp presentation `ClaspBraidGroup n` of Section 5.5 live in `ClaspBraid.lean`.)

## Main declarations

- `claspGen`, `claspConjGen`, `claspConjGen_eq_rightPureGen`,
  `pureSubgroup_eq_normalClosure_claspGen`, `pureSubgroup_eq_normalClosure_firstClasp`.
- `claspGen_mul_sigma_succ_inv_mul_sigma_inv`, `sigma_inv_mul_claspGen_succ_mul_sigma`,
  `sigma_mul_claspGen_succ_mul_sigma_inv`, `sigma_succ_sigma_sigma_sigma_succ_mul_claspGen`,
  `sigma_mul_claspGen_mul_sigma_inv`, `claspGen_mul_sigma_comm`.
- `ClaspBraidGen`, `ClaspAmbientGroup`, `claspAmbientConjGen`, `claspAmbientConjGen_p1`..`p4`,
  `cyclicToClaspAmbient`, `claspAmbientPureSubgroup`, `claspAmbientToBraid`,
  `claspAmbientPureSubgroupEquiv`.

## Source correspondence (`newmain.tex`)

- Section 5.1: `claspGen`, `claspConjGen`, `pureSubgroup_eq_normalClosure_claspGen`,
  `pureSubgroup_eq_normalClosure_firstClasp`, `claspGen_mul_sigma_succ_inv_mul_sigma_inv`,
  `sigma_inv_mul_claspGen_succ_mul_sigma`, `claspGen_succ_mul_sigma_mul_sigma_succ`,
  `claspGen_succ_eq_conj_sigma_mul_sigma_succ`, `sigma_mul_claspGen_succ_mul_sigma_inv`,
  `sigma_succ_mul_sigma_mul_claspGen_succ`, `claspGen_succ_eq_conj_inv_sigma_succ_mul_sigma`,
  `sigma_succ_sigma_sigma_sigma_succ_mul_claspGen`,
  `sigma_sigma_succ_sigma_succ_sigma_mul_claspGen_succ`, `sigma_mul_claspGen_mul_sigma_inv`,
  `claspGen_mul_sigma_inv`, `sigma_inv_mul_claspGen`, `claspGen_mul_sigma_comm`.
- Sections 5.2–5.5: `claspGen_comm`, `claspGen_comm_add_two`, `claspConjGen_contracted_p2`,
  `claspGen_contracted_p2`, `sigma_claspGen_succ_sigma_comm`, `claspConjGen_contracted_p3`,
  `claspGen_contracted_p3`, `claspConjGen_contracted_p4`, `claspGen_contracted_p4`,
  `ClaspAmbientGroup`, `claspAmbientConjGen_p1`..`p4`, `claspAmbientPureSubgroupEquiv`.

## Formalization Notes

In `arXiv:2609.35340v1`, the printed statement of Theorem `\label{Pclaspres}` (Section 5.5) lists
the defining relations of `B_n`, Eq. `\label{Prel3}`, and far commutation `σ_j p_i σ_j⁻¹ = p_i`
(`|i - j| > 1`), omitting Eq. `\label{Prel1}` (`σ_i⁻¹ p_{i+1} σ_i = σ_{i+1} p_i σ_{i+1}⁻¹`), even
though the contraction proof in Section 5.4 invokes `\label{Prel1}` (and the paragraph immediately
following `\label{Pclaspres}` makes `\label{Prel1}` explicit). Including `\label{Prel1}` yields
`ClaspAmbientGroup n` and the pure braid isomorphism `claspAmbientPureSubgroupEquiv` (see
`ClaspBraid.lean` for the `n = 4` counterexample when `\label{Prel1}` is omitted).
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Clasp Generators, Normal Generation, and Conjugation Identities -/

section ClaspGeneratorsAndIdentities

/-- The `i`-th clasp generator `p_i = σ_i^2` in `BraidGroup n`. -/
def claspGen {n : ℕ} (i : Fin (n - 1)) : BraidGroup n := sigma i ^ 2

/-- Defining equation for `claspGen i` as `sigma i ^ 2`. -/
theorem claspGen_def {n : ℕ} (i : Fin (n - 1)) : claspGen i = sigma i ^ 2 := (rfl)

/-- Every clasp generator `claspGen i` lies in `pureSubgroup n`. -/
theorem claspGen_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) : claspGen i ∈ pureSubgroup n :=
  sigma_sq_mem_pureSubgroup i

/-- Every clasp generator `claspGen i` is nontrivial in `BraidGroup n`. -/
@[simp] theorem claspGen_ne_one {n : ℕ} (i : Fin (n - 1)) : claspGen i ≠ 1 := by
  rw [claspGen_def, ne_eq, sigma_pow_eq_one_iff]; decide

/-- The Artin exponent sum of `claspGen i` is `2`. -/
@[simp, grind =] theorem exponentSum_claspGen {n : ℕ} (i : Fin (n - 1)) :
    ArtinGroup.exponentSum _ (claspGen i) = Multiplicative.ofAdd 2 := by
  rw [claspGen_def, map_pow, exponentSum_sigma, ← ofAdd_nsmul, nsmul_eq_mul]; rfl

/-- Clasp-conjugate pure braid generator
`p_{i,j} = σ_i⁻¹ ⋯ σ_{j-2}⁻¹ * p_{j-1} * σ_{j-2} ⋯ σ_i` in `BraidGroup n` for `i < j`. -/
def claspConjGen {n : ℕ} (i j : Fin n) (hij : i < j) : BraidGroup n :=
  (descSweep n i.1 (j.1 - 1 - i.1))⁻¹ * claspGen ⟨j.1 - 1, by have := j.2; omega⟩ *
    descSweep n i.1 (j.1 - 1 - i.1)

/-- Defining formula for `claspConjGen i j hij`. -/
theorem claspConjGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    claspConjGen i j hij =
      (descSweep n i.1 (j.1 - 1 - i.1))⁻¹ * claspGen ⟨j.1 - 1, by have := j.2; omega⟩ *
        descSweep n i.1 (j.1 - 1 - i.1) := (rfl)

/-- Every clasp-conjugate generator `claspConjGen i j hij` coincides with Artin's right pure braid
generator `rightPureGen i j hij`. -/
@[simp, grind =] theorem claspConjGen_eq_rightPureGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    claspConjGen i j hij = rightPureGen i j hij := by
  rw [claspConjGen_def, claspGen_def, rightPureGen_def]

/-- For adjacent strands `i.1 + 1 = j.1`, `claspConjGen i j hij` equals `claspGen ⟨i.1, _⟩`. -/
theorem claspConjGen_of_succ {n : ℕ} {i j : Fin n} (hij : i < j) (hadj : i.1 + 1 = j.1) :
    claspConjGen i j hij = claspGen ⟨i.1, by have := j.2; omega⟩ := by
  rw [claspConjGen_eq_rightPureGen, rightPureGen_of_succ hij hadj, claspGen_def]

/-- Left-conjugation recurrence for non-adjacent clasp-conjugate generators (`i.1 + 1 < j.1`):
`p_{i,j} = σ_i⁻¹ * p_{i+1,j} * σ_i`. -/
theorem claspConjGen_step_left {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    claspConjGen i j (Fin.lt_def.mpr (by omega)) =
      (sigma ⟨i.1, by have := j.2; omega⟩)⁻¹ *
        claspConjGen ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij) *
        sigma ⟨i.1, by have := j.2; omega⟩ := by
  simp only [claspConjGen_eq_rightPureGen]; exact rightPureGen_step_left hij

/-- Every clasp-conjugate generator `claspConjGen i j hij` lies in `pureSubgroup n`. -/
theorem claspConjGen_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    claspConjGen i j hij ∈ pureSubgroup n := by
  rw [claspConjGen_eq_rightPureGen]; exact rightPureGen_mem_pureSubgroup i j hij

/-- Uniform strand inclusion preserves `claspConjGen`. -/
theorem castSuccHom_claspConjGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    castSuccHom n (claspConjGen i j hij) =
      claspConjGen i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) := by
  have hds : ∀ a l : ℕ, a + l ≤ n - 1 →
      castSuccHom n (descSweep n a l) = descSweep (n + 1) a l := fun a l hal ↦ by
    cases n with
    | zero => obtain ⟨rfl, rfl⟩ : a = 0 ∧ l = 0 := ⟨by omega, by omega⟩; simp
    | succ m => rw [castSuccHom_succ]; exact strandIncl_descSweep (by omega)
  have hle : i.1 + (j.1 - 1 - i.1) ≤ n - 1 := by have := j.2; omega
  simp only [claspConjGen_def, claspGen_def, Fin.val_castSucc, map_mul, map_inv, map_pow,
    hds i.1 _ hle, castSuccHom_sigma]

/-- The pure braid group `pureSubgroup n` equals the normal closure in `BraidGroup n` of all clasp
generators `claspGen i`. -/
theorem pureSubgroup_eq_normalClosure_claspGen (n : ℕ) :
    pureSubgroup n = Subgroup.normalClosure (Set.range (claspGen (n := n))) :=
  pureSubgroup_eq_normalClosure_sigma_sq n

/-- For `2 ≤ n`, `pureSubgroup n` equals the normal closure in `BraidGroup n` of the single first
clasp generator `claspGen ⟨0, _⟩`. -/
theorem pureSubgroup_eq_normalClosure_firstClasp {n : ℕ} (hn : 2 ≤ n) :
    pureSubgroup n = Subgroup.normalClosure {claspGen (n := n) ⟨0, by omega⟩} :=
  pureSubgroup_eq_normalClosure_sigma_zero_sq hn

private lemma braid_sq_mul_inv_inv {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a ^ 2 * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b ^ 2 := by
  have hab : a * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b := by
    calc a * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * (a * b * a) * b⁻¹ * a⁻¹ := by group
      _ = b⁻¹ * a⁻¹ * (b * a * b) * b⁻¹ * a⁻¹ := by rw [h]
      _ = b⁻¹ * a⁻¹ * b * (a * b * b⁻¹ * a⁻¹) := by group
      _ = b⁻¹ * a⁻¹ * b := by group
  have h1 : a * b⁻¹ * a⁻¹ * b = b⁻¹ * a⁻¹ * (b * b) := by rw [hab]; group
  calc a ^ 2 * b⁻¹ * a⁻¹ = a * (a * b⁻¹ * a⁻¹) := by rw [sq]; group
    _ = a * (b⁻¹ * a⁻¹ * b) := by rw [hab]
    _ = (a * b⁻¹ * a⁻¹) * b := by group
    _ = b⁻¹ * a⁻¹ * (b * b) := h1
    _ = b⁻¹ * a⁻¹ * b ^ 2 := by rw [sq]

private lemma comm_quad_of_clasp_shift {G : Type*} [Group G] {s₀ s₁ p₀ p₁ : G}
    (h1 : p₁ * s₀ * s₁ = s₀ * s₁ * p₀) (h3 : s₁ * s₀ * p₁ = p₀ * s₁ * s₀) :
    ((s₁ * s₀) * (s₀ * s₁)) * p₀ = p₀ * ((s₁ * s₀) * (s₀ * s₁)) ∧
      ((s₀ * s₁) * (s₁ * s₀)) * p₁ = p₁ * ((s₀ * s₁) * (s₁ * s₀)) :=
  ⟨by calc ((s₁ * s₀) * (s₀ * s₁)) * p₀ = (s₁ * s₀) * (s₀ * s₁ * p₀) := by group
        _ = (s₁ * s₀ * p₁) * (s₀ * s₁) := by rw [← h1]; group
        _ = p₀ * ((s₁ * s₀) * (s₀ * s₁)) := by rw [h3]; group,
   by calc ((s₀ * s₁) * (s₁ * s₀)) * p₁ = (s₀ * s₁) * (s₁ * s₀ * p₁) := by group
        _ = (s₀ * s₁ * p₀) * (s₁ * s₀) := by rw [h3]; group
        _ = p₁ * ((s₀ * s₁) * (s₁ * s₀)) := by rw [← h1]; group⟩

/-- Inverse-braiding clasp shift identity `p_i * σ_{i+1}⁻¹ * σ_i⁻¹ = σ_{i+1}⁻¹ * σ_i⁻¹ * p_{i+1}`
in `BraidGroup n`. -/
theorem claspGen_mul_sigma_succ_inv_mul_sigma_inv {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspGen (n := n) ⟨i, by omega⟩ * (sigma ⟨i + 1, hi⟩)⁻¹ * (sigma ⟨i, by omega⟩)⁻¹ =
      (sigma ⟨i + 1, hi⟩)⁻¹ * (sigma ⟨i, by omega⟩)⁻¹ * claspGen ⟨i + 1, hi⟩ := by
  simp only [claspGen_def]; exact braid_sq_mul_inv_inv (sigma_braid (Or.inl rfl))

/-- First equivalent form of the forward clasp-conjugation identity:
`σ_i⁻¹ * p_{i+1} * σ_i = σ_{i+1} * p_i * σ_{i+1}⁻¹`. -/
theorem sigma_inv_mul_claspGen_succ_mul_sigma {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    (sigma (n := n) ⟨i, by omega⟩)⁻¹ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ =
      sigma ⟨i + 1, hi⟩ * claspGen ⟨i, by omega⟩ * (sigma ⟨i + 1, hi⟩)⁻¹ := by
  simp only [claspGen_def]; exact sigma_inv_mul_sigma_succ_sq_mul_sigma rfl

/-- Second equivalent form of the forward clasp-conjugation identity:
`p_{i+1} * σ_i * σ_{i+1} = σ_i * σ_{i+1} * p_i`. -/
theorem claspGen_succ_mul_sigma_mul_sigma_succ {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspGen (n := n) ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ =
      sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * claspGen ⟨i, by omega⟩ := by
  have h := sigma_inv_mul_claspGen_succ_mul_sigma hi
  calc claspGen (n := n) ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩
      = sigma ⟨i, by omega⟩ *
          ((sigma ⟨i, by omega⟩)⁻¹ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) *
          sigma ⟨i + 1, hi⟩ := by group
    _ = sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * claspGen ⟨i, by omega⟩ := by rw [h]; group

/-- Third equivalent form of the forward clasp-conjugation identity:
`p_{i+1} = σ_i * σ_{i+1} * p_i * σ_{i+1}⁻¹ * σ_i⁻¹`. -/
theorem claspGen_succ_eq_conj_sigma_mul_sigma_succ {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspGen (n := n) ⟨i + 1, hi⟩ =
      sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * claspGen ⟨i, by omega⟩ *
        (sigma ⟨i + 1, hi⟩)⁻¹ * (sigma ⟨i, by omega⟩)⁻¹ := by
  rw [← claspGen_succ_mul_sigma_mul_sigma_succ hi]; group

/-- First equivalent form of the positive-crossing clasp-conjugation identity:
`σ_i * p_{i+1} * σ_i⁻¹ = σ_{i+1}⁻¹ * p_i * σ_{i+1}`. -/
theorem sigma_mul_claspGen_succ_mul_sigma_inv {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    sigma (n := n) ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * (sigma ⟨i, by omega⟩)⁻¹ =
      (sigma ⟨i + 1, hi⟩)⁻¹ * claspGen ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ := by
  simp only [claspGen_def]; exact sigma_mul_sigma_succ_sq_mul_sigma_inv rfl

/-- Second equivalent form of the positive-crossing clasp-conjugation identity:
`σ_{i+1} * σ_i * p_{i+1} = p_i * σ_{i+1} * σ_i`. -/
theorem sigma_succ_mul_sigma_mul_claspGen_succ {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    sigma (n := n) ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ =
      claspGen ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ := by
  have h := sigma_mul_claspGen_succ_mul_sigma_inv hi
  calc sigma (n := n) ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩
      = sigma ⟨i + 1, hi⟩ *
          (sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * (sigma ⟨i, by omega⟩)⁻¹) *
          sigma ⟨i, by omega⟩ := by group
    _ = claspGen ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ := by rw [h]; group

/-- Third equivalent form of the positive-crossing clasp-conjugation identity:
`p_{i+1} = σ_i⁻¹ * σ_{i+1}⁻¹ * p_i * σ_{i+1} * σ_i`. -/
theorem claspGen_succ_eq_conj_inv_sigma_succ_mul_sigma {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspGen (n := n) ⟨i + 1, hi⟩ =
      (sigma ⟨i, by omega⟩)⁻¹ * (sigma ⟨i + 1, hi⟩)⁻¹ * claspGen ⟨i, by omega⟩ *
        sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ := by
  have h := sigma_succ_mul_sigma_mul_claspGen_succ hi
  calc claspGen (n := n) ⟨i + 1, hi⟩
      = (sigma ⟨i, by omega⟩)⁻¹ * (sigma ⟨i + 1, hi⟩)⁻¹ *
          (sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩) := by group
    _ = (sigma ⟨i, by omega⟩)⁻¹ * (sigma ⟨i + 1, hi⟩)⁻¹ * claspGen ⟨i, by omega⟩ *
          sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ := by rw [h]; group

/-- Commutation of `(σ_{i+1} * σ_i) * (σ_i * σ_{i+1})` with `claspGen ⟨i, _⟩`. -/
theorem sigma_succ_sigma_sigma_sigma_succ_mul_claspGen {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    ((sigma (n := n) ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) *
        (sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩)) * claspGen ⟨i, by omega⟩ =
      claspGen ⟨i, by omega⟩ *
        ((sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) * (sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩)) :=
  (comm_quad_of_clasp_shift (claspGen_succ_mul_sigma_mul_sigma_succ hi)
    (sigma_succ_mul_sigma_mul_claspGen_succ hi)).1

/-- Commutation of `(σ_i * σ_{i+1}) * (σ_{i+1} * σ_i)` with `claspGen ⟨i + 1, hi⟩`. -/
theorem sigma_sigma_succ_sigma_succ_sigma_mul_claspGen_succ {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    ((sigma (n := n) ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩) *
        (sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩)) * claspGen ⟨i + 1, hi⟩ =
      claspGen ⟨i + 1, hi⟩ *
        ((sigma ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩) * (sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩)) :=
  (comm_quad_of_clasp_shift (claspGen_succ_mul_sigma_mul_sigma_succ hi)
    (sigma_succ_mul_sigma_mul_claspGen_succ hi)).2

/-- Self-conjugation invariance of a clasp generator: `σ_i * p_i * σ_i⁻¹ = p_i`. -/
@[simp, grind =] theorem sigma_mul_claspGen_mul_sigma_inv {n : ℕ} (i : Fin (n - 1)) :
    sigma i * claspGen i * (sigma i)⁻¹ = claspGen i := by rw [claspGen_def]; group

/-- Right cancellation of `σ_i⁻¹` against `claspGen i`: `p_i * σ_i⁻¹ = σ_i`. -/
@[simp, grind =] theorem claspGen_mul_sigma_inv {n : ℕ} (i : Fin (n - 1)) :
    claspGen i * (sigma i)⁻¹ = sigma i := by rw [claspGen_def]; group

/-- Left cancellation of `σ_i⁻¹` against `claspGen i`: `σ_i⁻¹ * p_i = σ_i`. -/
@[simp, grind =] theorem sigma_inv_mul_claspGen {n : ℕ} (i : Fin (n - 1)) :
    (sigma i)⁻¹ * claspGen i = sigma i := by rw [claspGen_def]; group

/-- Far commutation between clasp and crossing generators (`|i - j| ≥ 2`): `p_i * σ_j = σ_j * p_i`.
-/
theorem claspGen_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    claspGen i * sigma j = sigma j * claspGen i := (Commute.pow_left (sigma_mul_sigma_comm h) 2).eq

/-- Distant clasp generators commute in `BraidGroup n` (`|i - j| ≥ 2`): `p_i * p_j = p_j * p_i`. -/
theorem claspGen_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    claspGen i * claspGen j = claspGen j * claspGen i :=
  ((Commute.pow_left (sigma_mul_sigma_comm h) 2).pow_right 2).eq

/-- Distance-two contracted clasp commutation in `BraidGroup n`: `p_i * p_{i+2} = p_{i+2} * p_i`. -/
theorem claspGen_comm_add_two {n : ℕ} {i : ℕ} (hi : i + 2 < n - 1) :
    claspGen (n := n) ⟨i, by omega⟩ * claspGen ⟨i + 2, hi⟩ =
      claspGen ⟨i + 2, hi⟩ * claspGen ⟨i, by omega⟩ :=
  claspGen_comm (Or.inl (by dsimp; omega))

private lemma claspConjGen_add_two {n : ℕ} {k : ℕ} (hk : k + 1 < n - 1) :
    claspConjGen (n := n) ⟨k, by omega⟩ ⟨k + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      (sigma ⟨k, by omega⟩)⁻¹ * claspGen ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩ := by
  rw [claspConjGen_step_left (i := ⟨k, by omega⟩) (j := ⟨k + 2, by omega⟩) (by dsimp; omega)]
  have h := claspConjGen_of_succ (n := n) (i := ⟨k + 1, by omega⟩) (j := ⟨k + 2, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  exact congrArg (fun x ↦ (sigma (n := n) ⟨k, by omega⟩)⁻¹ * x * sigma ⟨k, by omega⟩) h

/-- Contracted cyclic relation 2 on consecutive clasp-conjugate generators in `BraidGroup n`:
`p_{i, i+1} * p_{i, i+2} * p_{i+1, i+2} = p_{i, i+2} * p_{i+1, i+2} * p_{i, i+1}`. -/
theorem claspConjGen_contracted_p2 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspConjGen (n := n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) := by
  simp only [claspConjGen_eq_rightPureGen]
  simpa only [mul_assoc] using
    rightPureGen_p2 (n := n) (i := ⟨i, by omega⟩) (r := ⟨i + 1, by omega⟩) (s := ⟨i + 2, by omega⟩)
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))

/-- Contracted relation 2 in clasp form in `BraidGroup n`:
`p_i * p_{i, i+2} * p_{i+1} = p_{i, i+2} * p_{i+1} * p_i`. -/
theorem claspGen_contracted_p2 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspGen (n := n) ⟨i, by omega⟩ *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspGen ⟨i + 1, hi⟩ =
      claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspGen ⟨i + 1, hi⟩ * claspGen ⟨i, by omega⟩ := by
  have h0 := claspConjGen_of_succ (n := n) (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  have h1 := claspConjGen_of_succ (n := n) (i := ⟨i + 1, by omega⟩) (j := ⟨i + 2, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  simpa only [h0, h1] using claspConjGen_contracted_p2 hi

/-- Reduced clasp commutation `(σ_i * p_{i+1} * σ_i) * p_{i+1} = p_{i+1} * (σ_i * p_{i+1} * σ_i)`
in `BraidGroup n`. -/
theorem sigma_claspGen_succ_sigma_comm {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    (sigma (n := n) ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) *
        claspGen ⟨i + 1, hi⟩ =
      claspGen ⟨i + 1, hi⟩ *
        (sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) := by
  have h := sigma_sigma_succ_sigma_succ_sigma_mul_claspGen_succ hi
  have hmid : (sigma (n := n) ⟨i, by omega⟩ * sigma ⟨i + 1, hi⟩) *
      (sigma ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩) =
      sigma ⟨i, by omega⟩ * claspGen ⟨i + 1, hi⟩ * sigma ⟨i, by omega⟩ := by
    rw [claspGen_def, sq]; group
  rwa [hmid] at h

/-- Contracted cyclic relation 3 on consecutive clasp-conjugate generators in `BraidGroup n`:
`p_{i, i+1} * p_{i, i+2} * p_{i+1, i+2} = p_{i+1, i+2} * p_{i, i+1} * p_{i, i+2}`. -/
theorem claspConjGen_contracted_p3 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspConjGen (n := n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      claspConjGen ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) := by
  simp only [claspConjGen_eq_rightPureGen]
  simpa only [mul_assoc] using
    (rightPureGen_p3 (n := n) (i := ⟨i, by omega⟩) (r := ⟨i + 1, by omega⟩)
      (s := ⟨i + 2, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega))).symm

/-- Contracted relation 3 in clasp form in `BraidGroup n`:
`p_i * p_{i, i+2} * p_{i+1} = p_{i+1} * p_i * p_{i, i+2}`. -/
theorem claspGen_contracted_p3 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspGen (n := n) ⟨i, by omega⟩ *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspGen ⟨i + 1, hi⟩ =
      claspGen ⟨i + 1, hi⟩ * claspGen ⟨i, by omega⟩ *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) := by
  have h0 := claspConjGen_of_succ (n := n) (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  have h1 := claspConjGen_of_succ (n := n) (i := ⟨i + 1, by omega⟩) (j := ⟨i + 2, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  simpa only [h0, h1] using claspConjGen_contracted_p3 hi

/-- Contracted cyclic sliding relation 4 on four consecutive strands in `BraidGroup n`:
`(p_{i, i+1} * p_{i, i+2} * p_{i, i+1}⁻¹) * p_{i-1, i+1} =
p_{i-1, i+1} * (p_{i, i+1} * p_{i, i+2} * p_{i, i+1}⁻¹)`. -/
theorem claspConjGen_contracted_p4 {n : ℕ} {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1) :
    (claspConjGen (n := n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (claspConjGen ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))⁻¹) *
        claspConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      claspConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (claspConjGen ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          (claspConjGen ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))⁻¹) := by
  simp only [claspConjGen_eq_rightPureGen]
  exact rightPureGen_p4 (i := ⟨i - 1, by omega⟩) (r := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩)
    (s := ⟨i + 2, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    (Fin.mk_lt_mk.mpr (by omega))

/-- Contracted relation 4 in clasp form in `BraidGroup n`:
`(p_i * p_{i, i+2} * p_i⁻¹) * p_{i-1, i+1} = p_{i-1, i+1} * (p_i * p_{i, i+2} * p_i⁻¹)`. -/
theorem claspGen_contracted_p4 {n : ℕ} {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1) :
    (claspGen (n := n) ⟨i, by omega⟩ *
        claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (claspGen ⟨i, by omega⟩)⁻¹) *
        claspConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      claspConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (claspGen ⟨i, by omega⟩ *
          claspConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          (claspGen ⟨i, by omega⟩)⁻¹) := by
  have h0 := claspConjGen_of_succ (n := n) (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  simpa only [h0] using claspConjGen_contracted_p4 hi0 hi

end ClaspGeneratorsAndIdentities

/-! ### 2. Contraction Presentation of the Pure Braid Group -/

section ClaspContractionPresentation

/-- Generator alphabet for ambient clasp-braid presentations on `n` strands, combining elementary
braid crossings `sigma k` and clasp generators `clasp k` for `k : Fin (n - 1)`. -/
inductive ClaspBraidGen (n : ℕ) : Type
  | sigma (k : Fin (n - 1))
  | clasp (k : Fin (n - 1))
  deriving DecidableEq

/-- Free-group crossing generator `of (.sigma k)`. -/
abbrev ClaspBraidGen.ofSigma {n : ℕ} (k : Fin (n - 1)) : FreeGroup (ClaspBraidGen n) :=
  FreeGroup.of (.sigma k)

/-- Defining equation for `ClaspBraidGen.ofSigma`. -/
theorem ClaspBraidGen.ofSigma_def {n : ℕ} (k : Fin (n - 1)) :
    ClaspBraidGen.ofSigma k = FreeGroup.of (.sigma k) := (rfl)

/-- Free-group clasp generator `of (.clasp k)`. -/
abbrev ClaspBraidGen.ofClasp {n : ℕ} (k : Fin (n - 1)) : FreeGroup (ClaspBraidGen n) :=
  FreeGroup.of (.clasp k)

/-- Defining equation for `ClaspBraidGen.ofClasp`. -/
theorem ClaspBraidGen.ofClasp_def {n : ℕ} (k : Fin (n - 1)) :
    ClaspBraidGen.ofClasp k = FreeGroup.of (.clasp k) := (rfl)

/-- Descending crossing sweep word in `FreeGroup (ClaspBraidGen n)`. -/
def ClaspBraidGen.freeDescSweep (n i : ℕ) : ℕ → FreeGroup (ClaspBraidGen n)
  | 0 => 1
  | l + 1 =>
    (if h : i + l < n - 1 then ClaspBraidGen.ofSigma ⟨i + l, h⟩ else 1) *
      ClaspBraidGen.freeDescSweep n i l

/-- Clasp-conjugate pure braid word `σ_i⁻¹ ⋯ σ_{j-2}⁻¹ * p_{j-1} * σ_{j-2} ⋯ σ_i` in
`FreeGroup (ClaspBraidGen n)` for `i < j`. -/
def ClaspBraidGen.ofConjGen {n : ℕ} (i j : Fin n) (hij : i < j) : FreeGroup (ClaspBraidGen n) :=
  (ClaspBraidGen.freeDescSweep n i.1 (j.1 - 1 - i.1))⁻¹ *
    ClaspBraidGen.ofClasp ⟨j.1 - 1, by have := Fin.lt_def.mp hij; have := j.2; omega⟩ *
    ClaspBraidGen.freeDescSweep n i.1 (j.1 - 1 - i.1)

open ClaspBraidGen in
/-- Defining relator predicate on `FreeGroup (ClaspBraidGen n)` for `ClaspAmbientGroup n`, imposing
the Artin braid relations, far commutation, both crossing-clasp transport equations, and the four
contracted clasp relations. -/
inductive ClaspAmbientRel (n : ℕ) : FreeGroup (ClaspBraidGen n) → Prop
  | sigma1 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ClaspAmbientRel n ((ofSigma i * ofSigma j) * (ofSigma j * ofSigma i)⁻¹)
  | sigma2 {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
      ClaspAmbientRel n ((ofSigma i * ofSigma j * ofSigma i) *
        (ofSigma j * ofSigma i * ofSigma j)⁻¹)
  | farComm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      ClaspAmbientRel n ((ofSigma j * ofClasp i * (ofSigma j)⁻¹) * (ofClasp i)⁻¹)
  | prel3 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspAmbientRel n (ofClasp ⟨i + 1, hi⟩ *
        ((ofSigma ⟨i, by omega⟩)⁻¹ * (ofSigma ⟨i + 1, hi⟩)⁻¹ * ofClasp ⟨i, by omega⟩ *
          ofSigma ⟨i + 1, hi⟩ * ofSigma ⟨i, by omega⟩)⁻¹)
  | prel1 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspAmbientRel n (((ofSigma ⟨i, by omega⟩)⁻¹ * ofClasp ⟨i + 1, hi⟩ *
          ofSigma ⟨i, by omega⟩) *
        (ofSigma ⟨i + 1, hi⟩ * ofClasp ⟨i, by omega⟩ * (ofSigma ⟨i + 1, hi⟩)⁻¹)⁻¹)
  | clasp1 {i : ℕ} (hi : i + 2 < n - 1) :
      ClaspAmbientRel n ((ofClasp ⟨i, by omega⟩ * ofClasp ⟨i + 2, hi⟩) *
        (ofClasp ⟨i + 2, hi⟩ * ofClasp ⟨i, by omega⟩)⁻¹)
  | clasp2 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspAmbientRel n
        ((ofClasp ⟨i, by omega⟩ *
            ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            ofClasp ⟨i + 1, hi⟩) *
          (ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            ofClasp ⟨i + 1, hi⟩ * ofClasp ⟨i, by omega⟩)⁻¹)
  | clasp3 {i : ℕ} (hi : i + 1 < n - 1) :
      ClaspAmbientRel n
        ((ofClasp ⟨i, by omega⟩ *
            ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            ofClasp ⟨i + 1, hi⟩) *
          (ofClasp ⟨i + 1, hi⟩ * ofClasp ⟨i, by omega⟩ *
            ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))⁻¹)
  | clasp4 {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1) :
      ClaspAmbientRel n
        (((ofClasp ⟨i, by omega⟩ *
              ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
              (ofClasp ⟨i, by omega⟩)⁻¹) *
            ofConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) *
          (ofConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
            (ofClasp ⟨i, by omega⟩ *
              ofConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
              (ofClasp ⟨i, by omega⟩)⁻¹))⁻¹)

/-- Set of defining relators for `ClaspAmbientGroup n`. -/
def claspAmbientRelSet (n : ℕ) : Set (FreeGroup (ClaspBraidGen n)) :=
  {w | ClaspAmbientRel n w}

/-- Membership in `claspAmbientRelSet n` unfolds to `ClaspAmbientRel n`. -/
@[simp, grind =]
theorem mem_claspAmbientRelSet_iff {n : ℕ} {w : FreeGroup (ClaspBraidGen n)} :
    w ∈ claspAmbientRelSet n ↔ ClaspAmbientRel n w := Iff.rfl

/-- Ambient presented group on `ClaspBraidGen n` for the contracted clasp presentation of `P_n`. -/
abbrev ClaspAmbientGroup (n : ℕ) : Type := PresentedGroup (claspAmbientRelSet n)

/-- Crossing generator `σ_k` in `ClaspAmbientGroup n`. -/
def claspAmbientSigma {n : ℕ} (k : Fin (n - 1)) : ClaspAmbientGroup n :=
  PresentedGroup.of (.sigma k)

/-- Defining equation for `claspAmbientSigma`. -/
theorem claspAmbientSigma_def {n : ℕ} (k : Fin (n - 1)) :
    claspAmbientSigma k = PresentedGroup.of (rels := claspAmbientRelSet n) (.sigma k) := (rfl)

/-- Clasp generator `p_k` in `ClaspAmbientGroup n`. -/
def claspAmbientClasp {n : ℕ} (k : Fin (n - 1)) : ClaspAmbientGroup n :=
  PresentedGroup.of (.clasp k)

/-- Defining equation for `claspAmbientClasp`. -/
theorem claspAmbientClasp_def {n : ℕ} (k : Fin (n - 1)) :
    claspAmbientClasp k = PresentedGroup.of (rels := claspAmbientRelSet n) (.clasp k) := (rfl)

/-- Descending sweep `σ_{i+l-1} ⋯ σ_i` in `ClaspAmbientGroup n`. -/
def ambientDescSweep (n i : ℕ) : ℕ → ClaspAmbientGroup n
  | 0 => 1
  | l + 1 =>
    (if h : i + l < n - 1 then claspAmbientSigma ⟨i + l, h⟩ else 1) * ambientDescSweep n i l

/-- Clasp-conjugate pure braid generator `p_{i, j}` in `ClaspAmbientGroup n` (`i < j`). -/
def claspAmbientConjGen {n : ℕ} (i j : Fin n) (hij : i < j) : ClaspAmbientGroup n :=
  (ambientDescSweep n i.1 (j.1 - 1 - i.1))⁻¹ *
    claspAmbientClasp ⟨j.1 - 1, by have := Fin.lt_def.mp hij; have := j.2; omega⟩ *
    ambientDescSweep n i.1 (j.1 - 1 - i.1)

/-- Defining formula for `claspAmbientConjGen`. -/
theorem claspAmbientConjGen_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    claspAmbientConjGen i j hij =
      (ambientDescSweep n i.1 (j.1 - 1 - i.1))⁻¹ *
        claspAmbientClasp ⟨j.1 - 1, by have := Fin.lt_def.mp hij; have := j.2; omega⟩ *
        ambientDescSweep n i.1 (j.1 - 1 - i.1) := (rfl)

private def evalClaspDescSweep {n : ℕ} {G : Type*} [Group G] (fσ : Fin (n - 1) → G) (i : ℕ) :
    ℕ → G
  | 0 => 1
  | l + 1 => (if h : i + l < n - 1 then fσ ⟨i + l, h⟩ else 1) * evalClaspDescSweep fσ i l

private lemma lift_freeDescSweep {n : ℕ} {G : Type*} [Group G]
    (f : ClaspBraidGen n → G) (i l : ℕ) :
    FreeGroup.lift f (ClaspBraidGen.freeDescSweep n i l) =
      evalClaspDescSweep (fun k ↦ f (.sigma k)) i l := by
  induction l with
  | zero => simp [ClaspBraidGen.freeDescSweep, evalClaspDescSweep]
  | succ l ih =>
    rw [ClaspBraidGen.freeDescSweep, map_mul, ih, evalClaspDescSweep]
    split_ifs with h <;> simp

/-- Evaluating `FreeGroup.lift f` on a distance-two clasp-conjugate free word
`ClaspBraidGen.ofConjGen ⟨k, _⟩ ⟨k + 2, _⟩ _` yields
`(f (.sigma k))⁻¹ * f (.clasp (k + 1)) * f (.sigma k)`. -/
theorem ClaspBraidGen.lift_ofConjGen_add_two {n : ℕ} {G : Type*} [Group G]
    (f : ClaspBraidGen n → G) {k : ℕ} (hk : k + 1 < n - 1) :
    FreeGroup.lift f
        (ClaspBraidGen.ofConjGen ⟨k, by omega⟩ ⟨k + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) =
      (f (.sigma ⟨k, by omega⟩))⁻¹ * f (.clasp ⟨k + 1, hk⟩) * f (.sigma ⟨k, by omega⟩) := by
  have h1 : (k + 2) - 1 - k = 1 := by omega
  have hk0 : k + 0 < n - 1 := by omega
  have hidx : (⟨(k + 2) - 1, by omega⟩ : Fin (n - 1)) = ⟨k + 1, hk⟩ := Fin.ext (by simp)
  have hidx0 : (⟨k + 0, hk0⟩ : Fin (n - 1)) = ⟨k, by omega⟩ := Fin.ext (by simp)
  simp only [ClaspBraidGen.ofConjGen, map_mul, map_inv, lift_freeDescSweep, h1,
    evalClaspDescSweep, hk0, ↓reduceDIte, mul_one, FreeGroup.lift_apply_of, hidx, hidx0]

private lemma mk_ofConjGen_claspAmbient {n : ℕ} (i j : Fin n) (hij : i < j) :
    PresentedGroup.mk (claspAmbientRelSet n) (ClaspBraidGen.ofConjGen i j hij) =
      claspAmbientConjGen i j hij := by
  have hds : ∀ l, PresentedGroup.mk (claspAmbientRelSet n) (ClaspBraidGen.freeDescSweep n i.1 l) =
      ambientDescSweep n i.1 l := fun l ↦ by
    induction l with
    | zero => exact map_one _
    | succ l ih =>
      rw [ClaspBraidGen.freeDescSweep, map_mul, ih, ambientDescSweep]
      split_ifs with h <;> simp [claspAmbientSigma_def, PresentedGroup.of]
  rw [ClaspBraidGen.ofConjGen, map_mul, map_mul, map_inv, hds, claspAmbientConjGen_def]
  rfl

/-- Universal lift out of `ClaspAmbientGroup n`. -/
def ClaspAmbientGroup.lift {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G)
    (hσ1 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hσ2 : ∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hfar : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fσ j * fP i * (fσ j)⁻¹ = fP i)
    (hprel3 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i + 1, hi⟩ = (fσ ⟨i, by omega⟩)⁻¹ * (fσ ⟨i + 1, hi⟩)⁻¹ * fP ⟨i, by omega⟩ *
        fσ ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩)
    (hprel1 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      (fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩ =
        fσ ⟨i + 1, hi⟩ * fP ⟨i, by omega⟩ * (fσ ⟨i + 1, hi⟩)⁻¹)
    (hc1 : ∀ {i : ℕ} (hi : i + 2 < n - 1),
      fP ⟨i, by omega⟩ * fP ⟨i + 2, hi⟩ = fP ⟨i + 2, hi⟩ * fP ⟨i, by omega⟩)
    (hc2 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
          fP ⟨i + 1, hi⟩ =
        ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) * fP ⟨i + 1, hi⟩ *
          fP ⟨i, by omega⟩)
    (hc3 : ∀ {i : ℕ} (hi : i + 1 < n - 1),
      fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
          fP ⟨i + 1, hi⟩ =
        fP ⟨i + 1, hi⟩ * fP ⟨i, by omega⟩ *
          ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩))
    (hc4 : ∀ {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1),
      (fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
          (fP ⟨i, by omega⟩)⁻¹) *
          ((fσ ⟨i - 1, by omega⟩)⁻¹ * fP ⟨i, by omega⟩ * fσ ⟨i - 1, by omega⟩) =
        ((fσ ⟨i - 1, by omega⟩)⁻¹ * fP ⟨i, by omega⟩ * fσ ⟨i - 1, by omega⟩) *
          (fP ⟨i, by omega⟩ * ((fσ ⟨i, by omega⟩)⁻¹ * fP ⟨i + 1, hi⟩ * fσ ⟨i, by omega⟩) *
            (fP ⟨i, by omega⟩)⁻¹)) :
    ClaspAmbientGroup n →* G :=
  PresentedGroup.toGroup (f := fun g ↦ match g with | .sigma k => fσ k | .clasp k => fP k)
    fun w hw ↦ by
      rcases hw with
        ⟨h⟩ | ⟨hij⟩ | ⟨h⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi⟩ | @⟨i, hi0, hi⟩
      · simp only [ClaspBraidGen.ofSigma, map_mul, map_inv, FreeGroup.lift_apply_of,
          mul_inv_eq_one]; exact hσ1 h
      · simp only [ClaspBraidGen.ofSigma, map_mul, map_inv, FreeGroup.lift_apply_of,
          mul_inv_eq_one]; exact hσ2 hij
      · simp only [ClaspBraidGen.ofSigma, ClaspBraidGen.ofClasp, map_mul, map_inv,
          FreeGroup.lift_apply_of, mul_inv_eq_one]; exact hfar h
      · simp only [ClaspBraidGen.ofSigma, ClaspBraidGen.ofClasp, map_mul, map_inv,
          FreeGroup.lift_apply_of, mul_inv_eq_one]; exact hprel3 hi
      · simp only [ClaspBraidGen.ofSigma, ClaspBraidGen.ofClasp, map_mul, map_inv,
          FreeGroup.lift_apply_of, mul_inv_eq_one]; exact hprel1 hi
      · simp only [ClaspBraidGen.ofClasp, map_mul, map_inv, FreeGroup.lift_apply_of,
          mul_inv_eq_one]; exact hc1 hi
      · simp only [ClaspBraidGen.ofClasp, map_mul, map_inv, FreeGroup.lift_apply_of,
          ClaspBraidGen.lift_ofConjGen_add_two _ hi, mul_inv_eq_one]; exact hc2 hi
      · simp only [ClaspBraidGen.ofClasp, map_mul, map_inv, FreeGroup.lift_apply_of,
          ClaspBraidGen.lift_ofConjGen_add_two _ hi, mul_inv_eq_one]; exact hc3 hi
      · have hprev : (⟨(i - 1) + 2, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
          Fin.ext (show (i - 1) + 2 = i + 1 by omega)
        have hidx1 : (⟨(i - 1) + 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ :=
          Fin.ext (show (i - 1) + 1 = i by omega)
        have hprev_eq : ClaspBraidGen.ofConjGen (n := n) ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) =
          ClaspBraidGen.ofConjGen ⟨i - 1, by omega⟩ ⟨(i - 1) + 2, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) := by simp only [hprev]
        simp only [hprev_eq, ClaspBraidGen.ofClasp, map_mul, map_inv, FreeGroup.lift_apply_of,
          ClaspBraidGen.lift_ofConjGen_add_two _ hi,
          ClaspBraidGen.lift_ofConjGen_add_two (n := n) _ (k := i - 1) (by omega), hidx1,
          mul_inv_eq_one]
        exact hc4 hi0 hi

/-- `ClaspAmbientGroup.lift` evaluates to `fσ k` on `claspAmbientSigma k`. -/
@[simp, grind =] theorem ClaspAmbientGroup.lift_sigma {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G) (hσ1) (hσ2) (hfar) (hprel3) (hprel1) (hc1) (hc2) (hc3) (hc4)
    (k : Fin (n - 1)) :
    ClaspAmbientGroup.lift fσ fP hσ1 hσ2 hfar hprel3 hprel1 hc1 hc2 hc3 hc4
        (claspAmbientSigma k) = fσ k := PresentedGroup.toGroup.of _

/-- `ClaspAmbientGroup.lift` evaluates to `fP k` on `claspAmbientClasp k`. -/
@[simp, grind =] theorem ClaspAmbientGroup.lift_clasp {n : ℕ} {G : Type*} [Group G]
    (fσ fP : Fin (n - 1) → G) (hσ1) (hσ2) (hfar) (hprel3) (hprel1) (hc1) (hc2) (hc3) (hc4)
    (k : Fin (n - 1)) :
    ClaspAmbientGroup.lift fσ fP hσ1 hσ2 hfar hprel3 hprel1 hc1 hc2 hc3 hc4
        (claspAmbientClasp k) = fP k := PresentedGroup.toGroup.of _

/-- Homomorphisms out of `ClaspAmbientGroup n` are determined on `claspAmbientSigma` and
`claspAmbientClasp`. -/
@[ext] theorem ClaspAmbientGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : ClaspAmbientGroup n →* G}
    (hσ : ∀ k : Fin (n - 1), φ (claspAmbientSigma k) = ψ (claspAmbientSigma k))
    (hP : ∀ k : Fin (n - 1), φ (claspAmbientClasp k) = ψ (claspAmbientClasp k)) : φ = ψ :=
  PresentedGroup.ext fun g ↦ match g with | .sigma k => hσ k | .clasp k => hP k

private lemma claspAmbientSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (claspAmbientSigma i) (claspAmbientSigma j) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspAmbientRel.sigma1 h)

private lemma claspAmbientSigma_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    claspAmbientSigma i * claspAmbientSigma j * claspAmbientSigma i =
      claspAmbientSigma j * claspAmbientSigma i * claspAmbientSigma j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspAmbientRel.sigma2 hij)

private lemma claspAmbient_farComm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (claspAmbientSigma j) (claspAmbientClasp i) := by
  have h0 : claspAmbientSigma j * claspAmbientClasp i * (claspAmbientSigma j)⁻¹ =
      claspAmbientClasp i := PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspAmbientRel.farComm h)
  rw [commute_iff_eq]
  calc claspAmbientSigma j * claspAmbientClasp i
      = (claspAmbientSigma j * claspAmbientClasp i * (claspAmbientSigma j)⁻¹) *
          claspAmbientSigma j := by group
    _ = claspAmbientClasp i * claspAmbientSigma j := by rw [h0]

private lemma claspAmbient_prel3 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspAmbientClasp (n := n) ⟨i + 1, hi⟩ =
      (claspAmbientSigma ⟨i, by omega⟩)⁻¹ * (claspAmbientSigma ⟨i + 1, hi⟩)⁻¹ *
        claspAmbientClasp ⟨i, by omega⟩ *
        claspAmbientSigma ⟨i + 1, hi⟩ * claspAmbientSigma ⟨i, by omega⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspAmbientRel.prel3 hi)

private lemma claspAmbient_prel1 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    (claspAmbientSigma (n := n) ⟨i, by omega⟩)⁻¹ * claspAmbientClasp ⟨i + 1, hi⟩ *
        claspAmbientSigma ⟨i, by omega⟩ =
      claspAmbientSigma ⟨i + 1, hi⟩ * claspAmbientClasp ⟨i, by omega⟩ *
        (claspAmbientSigma ⟨i + 1, hi⟩)⁻¹ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspAmbientRel.prel1 hi)

private lemma mk_ofClasp_claspAmbient {n : ℕ} (k : Fin (n - 1)) :
    PresentedGroup.mk (claspAmbientRelSet n) (ClaspBraidGen.ofClasp k) = claspAmbientClasp k := rfl

private lemma claspAmbient_clasp1 {n : ℕ} {i : ℕ} (hi : i + 2 < n - 1) :
    claspAmbientClasp (n := n) ⟨i, by omega⟩ * claspAmbientClasp ⟨i + 2, hi⟩ =
      claspAmbientClasp ⟨i + 2, hi⟩ * claspAmbientClasp ⟨i, by omega⟩ :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (ClaspAmbientRel.clasp1 hi)

private lemma claspAmbient_clasp2 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspAmbientClasp (n := n) ⟨i, by omega⟩ *
        claspAmbientConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspAmbientClasp ⟨i + 1, hi⟩ =
      claspAmbientConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspAmbientClasp ⟨i + 1, hi⟩ * claspAmbientClasp ⟨i, by omega⟩ := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := claspAmbientRelSet n)
    (ClaspAmbientRel.clasp2 (n := n) hi)
  simpa only [map_mul, mk_ofConjGen_claspAmbient, mk_ofClasp_claspAmbient] using h

private lemma claspAmbient_clasp3 {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspAmbientClasp (n := n) ⟨i, by omega⟩ *
        claspAmbientConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        claspAmbientClasp ⟨i + 1, hi⟩ =
      claspAmbientClasp ⟨i + 1, hi⟩ * claspAmbientClasp ⟨i, by omega⟩ *
        claspAmbientConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := claspAmbientRelSet n)
    (ClaspAmbientRel.clasp3 (n := n) hi)
  simpa only [map_mul, mk_ofConjGen_claspAmbient, mk_ofClasp_claspAmbient] using h

private lemma claspAmbient_clasp4 {n : ℕ} {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < n - 1) :
    (claspAmbientClasp (n := n) ⟨i, by omega⟩ *
        claspAmbientConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (claspAmbientClasp ⟨i, by omega⟩)⁻¹) *
        claspAmbientConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      claspAmbientConjGen ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
        (claspAmbientClasp ⟨i, by omega⟩ *
          claspAmbientConjGen ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          (claspAmbientClasp ⟨i, by omega⟩)⁻¹) := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := claspAmbientRelSet n)
    (ClaspAmbientRel.clasp4 (n := n) hi0 hi)
  simpa only [map_mul, map_inv, mk_ofConjGen_claspAmbient, mk_ofClasp_claspAmbient] using h

private lemma claspAmbientClasp_comm_of_le {n : ℕ} {a b : Fin (n - 1)} (hab : a.1 + 2 ≤ b.1) :
    Commute (claspAmbientClasp a) (claspAmbientClasp b) := by
  induction d : b.1 - (a.1 + 2) generalizing b with
  | zero =>
    have hb : a.1 + 2 < n - 1 := by have := b.2; omega
    have hbeq : b = ⟨a.1 + 2, hb⟩ := Fin.ext (show b.1 = a.1 + 2 by omega)
    subst hbeq; exact claspAmbient_clasp1 hb
  | succ t ih =>
    have hb1 : (b.1 - 1) + 1 < n - 1 := by have := b.2; omega
    have hbeq : b = ⟨(b.1 - 1) + 1, hb1⟩ := Fin.ext (show b.1 = (b.1 - 1) + 1 by omega)
    let b' : Fin (n - 1) := ⟨b.1 - 1, by omega⟩
    have hih := ih (b := b') (by dsimp [b']; omega) (by dsimp [b']; omega)
    have hc_b' : Commute (claspAmbientClasp a) (claspAmbientSigma b') :=
      (claspAmbient_farComm (Or.inl (by dsimp [b']; omega))).symm
    have hc_b : Commute (claspAmbientClasp a) (claspAmbientSigma ⟨(b.1 - 1) + 1, hb1⟩) :=
      (claspAmbient_farComm (Or.inl (by dsimp; omega))).symm
    rw [hbeq, claspAmbient_prel3 hb1]
    exact (((hc_b'.inv_right.mul_right hc_b.inv_right).mul_right hih).mul_right hc_b).mul_right
      hc_b'

private lemma claspAmbientClasp_comm {n : ℕ} {a b : Fin (n - 1)}
    (h : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a) :
    Commute (claspAmbientClasp a) (claspAmbientClasp b) :=
  h.elim claspAmbientClasp_comm_of_le fun hba ↦ (claspAmbientClasp_comm_of_le hba).symm

private lemma ambientDescSweep_succ_left {n : ℕ} (i l : ℕ) (h : i + l < n - 1) :
    ambientDescSweep n i (l + 1) =
      ambientDescSweep n (i + 1) l * claspAmbientSigma ⟨i, by omega⟩ := by
  induction l with
  | zero =>
    have hi0 : i + 0 < n - 1 := by omega
    have hidx : (⟨i + 0, hi0⟩ : Fin (n - 1)) = ⟨i, by omega⟩ := Fin.ext (show i + 0 = i by omega)
    simp only [ambientDescSweep, hi0, ↓reduceDIte, mul_one, one_mul, hidx]
  | succ t ih =>
    have hit1 : i + (t + 1) < n - 1 := by omega
    have hi1t : (i + 1) + t < n - 1 := by omega
    have hidx : (⟨i + (t + 1), hit1⟩ : Fin (n - 1)) = ⟨(i + 1) + t, hi1t⟩ :=
      Fin.ext (show i + (t + 1) = (i + 1) + t by omega)
    conv_lhs => rw [ambientDescSweep]
    conv_rhs => rw [ambientDescSweep]
    rw [ih (by omega)]
    simp only [hit1, hi1t, ↓reduceDIte, hidx, mul_assoc]

private lemma claspAmbientConjGen_of_succ {n : ℕ} {i j : Fin n} (hij : i < j)
    (hadj : i.1 + 1 = j.1) :
    claspAmbientConjGen i j hij = claspAmbientClasp ⟨i.1, by have := j.2; omega⟩ := by
  have h0 : j.1 - 1 - i.1 = 0 := by omega
  have hidx : (⟨j.1 - 1, by have := Fin.lt_def.mp hij; have := j.2; omega⟩ : Fin (n - 1)) =
      ⟨i.1, by have := j.2; omega⟩ := Fin.ext (show j.1 - 1 = i.1 by omega)
  simp [claspAmbientConjGen_def, ambientDescSweep, h0, hidx]

private lemma claspAmbientConjGen_step_left {n : ℕ} {i j : Fin n} (hij : i.1 + 1 < j.1) :
    claspAmbientConjGen i j (Fin.mk_lt_mk.mpr (by omega)) =
      (claspAmbientSigma ⟨i.1, by have := j.2; omega⟩)⁻¹ *
        claspAmbientConjGen ⟨i.1 + 1, by have := j.2; omega⟩ j (Fin.mk_lt_mk.mpr hij) *
        claspAmbientSigma ⟨i.1, by have := j.2; omega⟩ := by
  have hl : j.1 - 1 - i.1 = (j.1 - 1 - (i.1 + 1)) + 1 := by omega
  rw [claspAmbientConjGen_def, hl,
    ambientDescSweep_succ_left i.1 (j.1 - 1 - (i.1 + 1)) (by have := j.2; omega),
    claspAmbientConjGen_def]
  dsimp only; group

private lemma claspAmbientConjGen_add_two {n : ℕ} {i : ℕ} (hi : i + 1 < n - 1) :
    claspAmbientConjGen (n := n) ⟨i, by omega⟩ ⟨i + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) =
      (claspAmbientSigma ⟨i, by omega⟩)⁻¹ * claspAmbientClasp ⟨i + 1, hi⟩ *
        claspAmbientSigma ⟨i, by omega⟩ := by
  rw [claspAmbientConjGen_step_left (i := ⟨i, by omega⟩) (j := ⟨i + 2, by omega⟩) (by dsimp; omega)]
  have h := claspAmbientConjGen_of_succ (n := n) (i := ⟨i + 1, by omega⟩) (j := ⟨i + 2, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega)) rfl
  exact congrArg
    (fun x ↦ (claspAmbientSigma (n := n) ⟨i, by omega⟩)⁻¹ * x * claspAmbientSigma ⟨i, by omega⟩) h

private lemma claspAmbientConjGen_conj_right {n : ℕ} {i j : Fin n} (hij : i < j)
    (hj : j.1 + 1 < n) :
    claspAmbientSigma ⟨j.1, by omega⟩ * claspAmbientConjGen i j hij *
        (claspAmbientSigma ⟨j.1, by omega⟩)⁻¹ =
      claspAmbientConjGen i ⟨j.1 + 1, hj⟩
        (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hij; omega)) := by
  induction d : j.1 - 1 - i.1 generalizing i with
  | zero =>
    have hadj : i.1 + 1 = j.1 := by have := Fin.lt_def.mp hij; omega
    have hi : i.1 + 1 < n - 1 := by omega
    have hj1 : (⟨j.1, by omega⟩ : Fin (n - 1)) = ⟨i.1 + 1, hi⟩ :=
      Fin.ext (show j.1 = i.1 + 1 by omega)
    have hj2 : (⟨j.1 + 1, hj⟩ : Fin n) = ⟨i.1 + 2, by omega⟩ :=
      Fin.ext (show j.1 + 1 = i.1 + 2 by omega)
    have hieq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [claspAmbientConjGen_of_succ hij hadj, hj1, ← claspAmbient_prel1 hi]
    simpa only [← hieq, ← hj2] using (claspAmbientConjGen_add_two hi).symm
  | succ t ih =>
    have hij1 : i.1 + 1 < j.1 := by omega
    let i' : Fin n := ⟨i.1 + 1, by have := j.2; omega⟩
    have hi'j : i' < j := Fin.mk_lt_mk.mpr hij1
    have hcomm : Commute (claspAmbientSigma (n := n) ⟨j.1, by omega⟩)
        (claspAmbientSigma ⟨i.1, by have := j.2; omega⟩) :=
      claspAmbientSigma_comm (Or.inr (by dsimp; omega))
    rw [claspAmbientConjGen_step_left hij1,
      claspAmbientConjGen_step_left (i := i) (j := ⟨j.1 + 1, hj⟩) (by dsimp; omega),
      ← ih (i := i') hi'j (by dsimp [i']; omega)]
    calc claspAmbientSigma ⟨j.1, _⟩ *
          ((claspAmbientSigma ⟨i.1, _⟩)⁻¹ * claspAmbientConjGen i' j hi'j *
            claspAmbientSigma ⟨i.1, _⟩) * (claspAmbientSigma ⟨j.1, _⟩)⁻¹
        = (claspAmbientSigma ⟨j.1, _⟩ * (claspAmbientSigma ⟨i.1, _⟩)⁻¹) *
            claspAmbientConjGen i' j hi'j *
            (claspAmbientSigma ⟨i.1, _⟩ * (claspAmbientSigma ⟨j.1, _⟩)⁻¹) := by group
      _ = (claspAmbientSigma ⟨i.1, _⟩)⁻¹ *
            (claspAmbientSigma ⟨j.1, _⟩ * claspAmbientConjGen i' j hi'j *
              (claspAmbientSigma ⟨j.1, _⟩)⁻¹) * claspAmbientSigma ⟨i.1, _⟩ := by
          rw [hcomm.inv_right.eq, hcomm.symm.inv_right.eq]; group

private lemma claspAmbientSigma_comm_descSweep {n : ℕ} (k : Fin (n - 1)) (i l : ℕ)
    (hsep : ∀ m, m < l → k.1 + 2 ≤ i + m ∨ (i + m) + 2 ≤ k.1) :
    Commute (claspAmbientSigma k) (ambientDescSweep n i l) := by
  induction l with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [ambientDescSweep]
    split_ifs with ht
    · exact (claspAmbientSigma_comm (hsep t (Nat.lt_succ_self t))).mul_right
        (ih fun m hm ↦ hsep m (Nat.lt_succ_of_lt hm))
    · simpa using ih fun m hm ↦ hsep m (Nat.lt_succ_of_lt hm)

private lemma claspAmbientSigma_comm_conjGen {n : ℕ} (k : Fin (n - 1)) {r s : Fin n}
    (hrs : r < s) (hk : k.1 + 1 < r.1 ∨ (r.1 < k.1 ∧ k.1 + 1 < s.1) ∨ s.1 < k.1) :
    Commute (claspAmbientSigma k) (claspAmbientConjGen r s hrs) := by
  have hrs_lt := Fin.lt_def.mp hrs
  rcases hk with hlow | ⟨hmid1, hmid2⟩ | hhigh
  · exact ((claspAmbientSigma_comm_descSweep (n := n) k r.1 (s.1 - 1 - r.1)
        fun _ _ ↦ Or.inl (by omega)).inv_right.mul_right
      (claspAmbient_farComm (n := n) (i := ⟨s.1 - 1, by have := s.2; omega⟩) (j := k)
        (Or.inr (by dsimp; omega)))).mul_right
      (claspAmbientSigma_comm_descSweep (n := n) k r.1 (s.1 - 1 - r.1)
        fun _ _ ↦ Or.inl (by omega))
  · induction d : k.1 - 1 - r.1 generalizing r with
    | zero =>
      have hrk : r.1 + 1 = k.1 := by omega
      let m := s.1 - 2 - k.1
      have hS_eq : ambientDescSweep n r.1 (s.1 - 1 - r.1) =
          ambientDescSweep n (k.1 + 1) m * claspAmbientSigma k *
            claspAmbientSigma ⟨r.1, by have := k.2; omega⟩ := by
        rw [show s.1 - 1 - r.1 = m + 2 by omega,
          ambientDescSweep_succ_left r.1 (m + 1) (by have := s.2; omega),
          ambientDescSweep_succ_left (r.1 + 1) m (by have := s.2; omega)]
        have hk_eq : (⟨r.1 + 1, by have := s.2; omega⟩ : Fin (n - 1)) = k := Fin.ext hrk
        rw [hk_eq, show r.1 + 1 + 1 = k.1 + 1 by omega, mul_assoc]
      set U := ambientDescSweep n (k.1 + 1) m
      set sr := claspAmbientSigma (n := n) ⟨r.1, by have := k.2; omega⟩
      set sk := claspAmbientSigma k
      set ps := claspAmbientClasp (n := n) ⟨s.1 - 1, by have := s.2; omega⟩
      have hbraid : sk * sr * sk = sr * sk * sr := (claspAmbientSigma_braid hrk).symm
      have hU : Commute sr U := claspAmbientSigma_comm_descSweep _ _ _
        fun _ _ ↦ Or.inl (by dsimp; omega)
      have hps : Commute sr ps := claspAmbient_farComm (Or.inr (by dsimp; omega))
      have hshift : (U * sk * sr) * sk = sr * (U * sk * sr) := by
        calc (U * sk * sr) * sk = U * (sk * sr * sk) := by group
          _ = (U * sr) * sk * sr := by rw [hbraid]; group
          _ = sr * (U * sk * sr) := by rw [← hU.eq]; group
      have hconj : sk⁻¹ * claspAmbientConjGen r s hrs * sk = claspAmbientConjGen r s hrs := by
        rw [claspAmbientConjGen_def, hS_eq]
        change sk⁻¹ * ((U * sk * sr)⁻¹ * ps * (U * sk * sr)) * sk = _
        calc sk⁻¹ * ((U * sk * sr)⁻¹ * ps * (U * sk * sr)) * sk
            = ((U * sk * sr) * sk)⁻¹ * ps * ((U * sk * sr) * sk) := by group
          _ = (sr * (U * sk * sr))⁻¹ * ps * (sr * (U * sk * sr)) := by rw [hshift]
          _ = (U * sk * sr)⁻¹ * sr⁻¹ * (ps * sr) * (U * sk * sr) := by group
          _ = (U * sk * sr)⁻¹ * sr⁻¹ * (sr * ps) * (U * sk * sr) := by rw [← hps.eq]
          _ = (U * sk * sr)⁻¹ * ps * (U * sk * sr) := by group
      rw [commute_iff_eq]
      calc sk * claspAmbientConjGen r s hrs = sk * (sk⁻¹ * claspAmbientConjGen r s hrs * sk) := by
            rw [hconj]
        _ = claspAmbientConjGen r s hrs * sk := by group
    | succ t ih =>
      have hr1 : r.1 + 1 < s.1 := by omega
      have hsr : Commute (claspAmbientSigma k) (claspAmbientSigma ⟨r.1, by have := s.2; omega⟩) :=
        claspAmbientSigma_comm (Or.inr (by dsimp; omega))
      rw [claspAmbientConjGen_step_left hr1]
      exact (hsr.inv_right.mul_right
        (ih (r := ⟨r.1 + 1, by have := s.2; omega⟩) (Fin.mk_lt_mk.mpr hr1) hr1
          (by dsimp; omega) (by dsimp; omega))).mul_right hsr
  · exact ((claspAmbientSigma_comm_descSweep (n := n) k r.1 (s.1 - 1 - r.1)
        fun _ _ ↦ Or.inr (by omega)).inv_right.mul_right
      (claspAmbient_farComm (n := n) (i := ⟨s.1 - 1, by have := s.2; omega⟩) (j := k)
        (Or.inl (by dsimp; omega)))).mul_right
      (claspAmbientSigma_comm_descSweep (n := n) k r.1 (s.1 - 1 - r.1)
        fun _ _ ↦ Or.inr (by omega))

private lemma conj_inv_of_comm {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    MulAut.conj a⁻¹ b = b := by
  simp only [MulAut.conj_apply, inv_inv]; rw [h.inv_left.eq]; group

private lemma conj_of_comm {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    MulAut.conj a b = b := by
  simp only [MulAut.conj_apply]; rw [h.eq]; group

private lemma claspAmbientConjGen_congr {n : ℕ} {i₁ i₂ j₁ j₂ : Fin n} (h₁ : i₁ < j₁)
    (h₂ : i₂ < j₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    claspAmbientConjGen i₁ j₁ h₁ = claspAmbientConjGen i₂ j₂ h₂ := by
  subst hi hj; rfl

/-- Cyclic relation `P₁` in `ClaspAmbientGroup n` (`i < r < s < j` or `i < j < r < s`). -/
theorem claspAmbientConjGen_p1 {n : ℕ} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : (i < r ∧ s < j) ∨ j < r) :
    claspAmbientConjGen i j hij * claspAmbientConjGen r s hrs =
      claspAmbientConjGen r s hrs * claspAmbientConjGen i j hij := by
  change Commute (claspAmbientConjGen i j hij) (claspAmbientConjGen r s hrs)
  rcases h with ⟨hir, hsj⟩ | hjr
  · have hij_lt := Fin.lt_def.mp hij; have hrs_lt := Fin.lt_def.mp hrs
    have hir_lt := Fin.lt_def.mp hir; have hsj_lt := Fin.lt_def.mp hsj
    induction d : (j.1 - 3 - i.1) + (s.1 - 1 - r.1)
        generalizing i j r s with
    | zero =>
      have hi2 : i.1 + 2 < n - 1 := by have := j.2; omega
      have hbij : claspAmbientConjGen i j hij =
          (claspAmbientSigma ⟨i.1, by omega⟩)⁻¹ * ((claspAmbientSigma ⟨i.1 + 1, by omega⟩)⁻¹ *
            claspAmbientClasp ⟨i.1 + 2, hi2⟩ * claspAmbientSigma ⟨i.1 + 1, by omega⟩) *
            claspAmbientSigma ⟨i.1, by omega⟩ := by
        have hstep := claspAmbientConjGen_add_two (n := n) (i := i.1 + 1) hi2
        have hj3 : (⟨(i.1 + 1) + 2, by omega⟩ : Fin n) = j :=
          Fin.ext (show (i.1 + 1) + 2 = j.1 by omega)
        have hidx : (⟨(i.1 + 1) + 1, hi2⟩ : Fin (n - 1)) = ⟨i.1 + 2, hi2⟩ :=
          Fin.ext (show (i.1 + 1) + 1 = i.1 + 2 by omega)
        rw [claspAmbientConjGen_step_left (by omega)]
        rw [claspAmbientConjGen_congr (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
          rfl hj3.symm, hstep, hidx]
      have hbrs : claspAmbientConjGen r s hrs =
          (claspAmbientSigma ⟨i.1, by omega⟩)⁻¹ * (claspAmbientSigma ⟨i.1 + 1, by omega⟩)⁻¹ *
            claspAmbientClasp ⟨i.1, by omega⟩ * claspAmbientSigma ⟨i.1 + 1, by omega⟩ *
            claspAmbientSigma ⟨i.1, by omega⟩ := by
        rw [claspAmbientConjGen_of_succ hrs (by omega)]
        have hidx : (⟨r.1, by have := s.2; omega⟩ : Fin (n - 1)) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (show r.1 = i.1 + 1 by omega)
        rw [hidx, claspAmbient_prel3 (i := i.1) (by omega)]
      rw [hbij, hbrs, commute_iff_eq]
      set u := claspAmbientSigma (n := n) ⟨i.1 + 1, by omega⟩ * claspAmbientSigma ⟨i.1, by omega⟩
      calc (claspAmbientSigma ⟨i.1, _⟩)⁻¹ * ((claspAmbientSigma ⟨i.1 + 1, _⟩)⁻¹ *
              claspAmbientClasp ⟨i.1 + 2, hi2⟩ * claspAmbientSigma ⟨i.1 + 1, _⟩) *
            claspAmbientSigma ⟨i.1, _⟩ *
            ((claspAmbientSigma ⟨i.1, _⟩)⁻¹ * (claspAmbientSigma ⟨i.1 + 1, _⟩)⁻¹ *
              claspAmbientClasp ⟨i.1, _⟩ * claspAmbientSigma ⟨i.1 + 1, _⟩ *
              claspAmbientSigma ⟨i.1, _⟩)
          = u⁻¹ * (claspAmbientClasp ⟨i.1 + 2, hi2⟩ * claspAmbientClasp ⟨i.1, _⟩) * u := by
            dsimp [u]; group
        _ = u⁻¹ * (claspAmbientClasp ⟨i.1, _⟩ * claspAmbientClasp ⟨i.1 + 2, hi2⟩) * u := by
            rw [(claspAmbient_clasp1 hi2).symm]
        _ = _ := by dsimp [u]; group
    | succ m ih =>
      by_cases hi1 : i.1 + 1 < r.1
      · let i' : Fin n := ⟨i.1 + 1, by have := j.2; omega⟩
        have hih := ih (i := i') (Fin.mk_lt_mk.mpr (by omega)) hrs (Fin.mk_lt_mk.mpr hi1) hsj
          (by dsimp [i']; omega) hrs_lt (by dsimp [i']; omega) hsj_lt (by dsimp [i']; omega)
        let g := MulAut.conj (claspAmbientSigma (n := n) ⟨i.1, by have := j.2; omega⟩)⁻¹
        have h1 : g (claspAmbientConjGen i' j (Fin.mk_lt_mk.mpr (by omega))) =
            claspAmbientConjGen i j hij := (claspAmbientConjGen_step_left (by omega)).symm
        have h2 : g (claspAmbientConjGen r s hrs) = claspAmbientConjGen r s hrs :=
          conj_inv_of_comm (claspAmbientSigma_comm_conjGen _ hrs (Or.inl (by dsimp; omega)))
        simpa only [h1, h2] using hih.map g
      · by_cases hj1 : s.1 + 1 < j.1
        · let j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
          have hj'v : j'.1 = j.1 - 1 := rfl
          have hij' : i < j' := Fin.mk_lt_mk.mpr (by omega)
          have hih := ih hij' hrs hir (Fin.mk_lt_mk.mpr (by omega))
            (by omega) hrs_lt hir_lt (by omega) (by rw [hj'v]; omega)
          let g := MulAut.conj (claspAmbientSigma (n := n) ⟨j.1 - 1, by have := j.2; omega⟩)
          have hj_eq : (⟨j'.1 + 1, by omega⟩ : Fin n) = j := Fin.ext (show j'.1 + 1 = j.1 by omega)
          have h1 : g (claspAmbientConjGen i j' hij') = claspAmbientConjGen i j hij := by
            simpa only [g, MulAut.conj_apply, hj_eq] using
              claspAmbientConjGen_conj_right hij' (by omega)
          have h2 : g (claspAmbientConjGen r s hrs) = claspAmbientConjGen r s hrs :=
            conj_of_comm (claspAmbientSigma_comm_conjGen _ hrs (Or.inr (Or.inr (by dsimp; omega))))
          simpa only [h1, h2] using hih.map g
        · have hrs1 : r.1 + 1 < s.1 := by omega
          let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
          have hs'v : s'.1 = s.1 - 1 := rfl
          have hrs' : r < s' := Fin.mk_lt_mk.mpr (by omega)
          have hd' : (j.1 - 3 - i.1) + (s'.1 - 1 - r.1) = m := by
            rw [hs'v]; omega
          have hih := ih hij hrs' hir (Fin.mk_lt_mk.mpr (by omega))
            hij_lt (by omega) hir_lt (by omega) hd'
          let g := MulAut.conj (claspAmbientSigma (n := n) ⟨s.1 - 1, by have := j.2; omega⟩)
          have hs_eq : (⟨s'.1 + 1, by omega⟩ : Fin n) = s := Fin.ext (show s'.1 + 1 = s.1 by omega)
          have h1 : g (claspAmbientConjGen i j hij) = claspAmbientConjGen i j hij :=
            conj_of_comm (claspAmbientSigma_comm_conjGen _ hij
              (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
          have h2 : g (claspAmbientConjGen r s' hrs') = claspAmbientConjGen r s hrs := by
            simpa only [g, MulAut.conj_apply, hs_eq] using
              claspAmbientConjGen_conj_right hrs' (by omega)
          simpa only [h1, h2] using hih.map g
  · have hij_lt := Fin.lt_def.mp hij; have hrs_lt := Fin.lt_def.mp hrs
    have hjr_lt := Fin.lt_def.mp hjr
    induction d : (j.1 - 1 - i.1) + (s.1 - 1 - r.1) generalizing i s with
    | zero =>
      rw [claspAmbientConjGen_of_succ hij (by omega), claspAmbientConjGen_of_succ hrs (by omega)]
      exact claspAmbientClasp_comm (Or.inl (by dsimp; omega))
    | succ m ih =>
      by_cases hi1 : i.1 + 1 < j.1
      · let i' : Fin n := ⟨i.1 + 1, by have := j.2; omega⟩
        have hih := ih (i := i') (Fin.mk_lt_mk.mpr hi1) hrs hi1 hrs_lt (by dsimp [i']; omega)
        let g := MulAut.conj (claspAmbientSigma (n := n) ⟨i.1, by have := j.2; omega⟩)⁻¹
        have h1 : g (claspAmbientConjGen i' j (Fin.mk_lt_mk.mpr hi1)) =
            claspAmbientConjGen i j hij := (claspAmbientConjGen_step_left hi1).symm
        have h2 : g (claspAmbientConjGen r s hrs) = claspAmbientConjGen r s hrs :=
          conj_inv_of_comm (claspAmbientSigma_comm_conjGen _ hrs (Or.inl (by dsimp; omega)))
        simpa only [h1, h2] using hih.map g
      · have hrs1 : r.1 + 1 < s.1 := by omega
        let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
        have hs'v : s'.1 = s.1 - 1 := rfl
        have hrs' : r < s' := Fin.mk_lt_mk.mpr (by omega)
        have hih := ih hij hrs' hij_lt (by omega) (by rw [hs'v]; omega)
        let g := MulAut.conj (claspAmbientSigma (n := n) ⟨s.1 - 1, by have := s.2; omega⟩)
        have hs_eq : (⟨s'.1 + 1, by omega⟩ : Fin n) = s := Fin.ext (show s'.1 + 1 = s.1 by omega)
        have h1 : g (claspAmbientConjGen i j hij) = claspAmbientConjGen i j hij :=
          conj_of_comm (claspAmbientSigma_comm_conjGen _ hij (Or.inr (Or.inr (by dsimp; omega))))
        have h2 : g (claspAmbientConjGen r s' hrs') = claspAmbientConjGen r s hrs := by
          simpa only [g, MulAut.conj_apply, hs_eq] using
            claspAmbientConjGen_conj_right hrs' (by omega)
        simpa only [h1, h2] using hih.map g

private lemma claspAmbientConjGen_p2_p3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    Commute (claspAmbientConjGen i r hir)
        (claspAmbientConjGen i s (hir.trans hrs) * claspAmbientConjGen r s hrs) ∧
      Commute (claspAmbientConjGen r s hrs)
        (claspAmbientConjGen i r hir * claspAmbientConjGen i s (hir.trans hrs)) := by
  have hir_lt := Fin.lt_def.mp hir; have hrs_lt := Fin.lt_def.mp hrs
  induction d : (r.1 - 1 - i.1) + (s.1 - 1 - r.1) generalizing i s with
  | zero =>
    have hi : i.1 + 1 < n - 1 := by have := s.2; omega
    have hs_eq : s = ⟨i.1 + 2, by omega⟩ := Fin.ext (show s.1 = i.1 + 2 by omega)
    rw [claspAmbientConjGen_of_succ hir (by omega), claspAmbientConjGen_of_succ hrs (by omega)]
    have hidx : (⟨r.1, by have := s.2; omega⟩ : Fin (n - 1)) = ⟨i.1 + 1, hi⟩ :=
      Fin.ext (show r.1 = i.1 + 1 by omega)
    have his : claspAmbientConjGen i s (hir.trans hrs) =
        claspAmbientConjGen ⟨i.1, by omega⟩ ⟨i.1 + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) :=
      claspAmbientConjGen_congr _ _ (Fin.ext rfl) hs_eq
    rw [hidx, his]
    exact ⟨by rw [commute_iff_eq, ← mul_assoc]; exact claspAmbient_clasp2 hi,
      by rw [commute_iff_eq, ← mul_assoc]; exact (claspAmbient_clasp3 hi).symm⟩
  | succ m ih =>
    by_cases hi1 : i.1 + 1 < r.1
    · let i' : Fin n := ⟨i.1 + 1, by have := r.2; omega⟩
      obtain ⟨hp2, hp3⟩ := ih (i := i') (Fin.mk_lt_mk.mpr hi1) hrs hi1 hrs_lt (by dsimp [i']; omega)
      let g := MulAut.conj (claspAmbientSigma (n := n) ⟨i.1, by have := s.2; omega⟩)⁻¹
      have hg_rs : g (claspAmbientConjGen r s hrs) = claspAmbientConjGen r s hrs :=
        conj_inv_of_comm (claspAmbientSigma_comm_conjGen _ hrs (Or.inl (by dsimp; omega)))
      have hg_ir : g (claspAmbientConjGen i' r (Fin.mk_lt_mk.mpr hi1)) =
          claspAmbientConjGen i r hir := (claspAmbientConjGen_step_left hi1).symm
      have hg_is : g (claspAmbientConjGen i' s (Fin.mk_lt_mk.mpr (by omega))) =
          claspAmbientConjGen i s (hir.trans hrs) :=
        (claspAmbientConjGen_step_left (i := i) (j := s) (by omega)).symm
      exact ⟨by simpa only [map_mul, hg_ir, hg_is, hg_rs] using hp2.map g,
        by simpa only [map_mul, hg_ir, hg_is, hg_rs] using hp3.map g⟩
    · have hrs1 : r.1 + 1 < s.1 := by omega
      let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
      have hs'v : s'.1 = s.1 - 1 := rfl
      have hrs' : r < s' := Fin.mk_lt_mk.mpr (by omega)
      obtain ⟨hp2, hp3⟩ := ih hir hrs' hir_lt (by omega) (by rw [hs'v]; omega)
      let g := MulAut.conj (claspAmbientSigma (n := n) ⟨s.1 - 1, by have := s.2; omega⟩)
      have hs_eq : (⟨s'.1 + 1, by omega⟩ : Fin n) = s := Fin.ext (show s'.1 + 1 = s.1 by omega)
      have hg_ir : g (claspAmbientConjGen i r hir) = claspAmbientConjGen i r hir :=
        conj_of_comm (claspAmbientSigma_comm_conjGen _ hir (Or.inr (Or.inr (by dsimp; omega))))
      have hg_is : g (claspAmbientConjGen i s' (hir.trans hrs')) =
          claspAmbientConjGen i s (hir.trans hrs) := by
        simpa only [g, MulAut.conj_apply, hs_eq] using
          claspAmbientConjGen_conj_right (hir.trans hrs') (by omega)
      have hg_rs : g (claspAmbientConjGen r s' hrs') = claspAmbientConjGen r s hrs := by
        simpa only [g, MulAut.conj_apply, hs_eq] using
          claspAmbientConjGen_conj_right hrs' (by omega)
      exact ⟨by simpa only [map_mul, hg_ir, hg_is, hg_rs] using hp2.map g,
        by simpa only [map_mul, hg_ir, hg_is, hg_rs] using hp3.map g⟩

/-- Cyclic relation `P₂` in `ClaspAmbientGroup n` (`i < r < s`). -/
theorem claspAmbientConjGen_p2 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    claspAmbientConjGen i r hir *
        (claspAmbientConjGen i s (hir.trans hrs) * claspAmbientConjGen r s hrs) =
      (claspAmbientConjGen i s (hir.trans hrs) * claspAmbientConjGen r s hrs) *
        claspAmbientConjGen i r hir := (claspAmbientConjGen_p2_p3 hir hrs).1.eq

/-- Cyclic relation `P₃` in `ClaspAmbientGroup n` (`i < r < s`). -/
theorem claspAmbientConjGen_p3 {n : ℕ} {i r s : Fin n} (hir : i < r) (hrs : r < s) :
    claspAmbientConjGen r s hrs *
        (claspAmbientConjGen i r hir * claspAmbientConjGen i s (hir.trans hrs)) =
      (claspAmbientConjGen i r hir * claspAmbientConjGen i s (hir.trans hrs)) *
        claspAmbientConjGen r s hrs := (claspAmbientConjGen_p2_p3 hir hrs).2.eq

/-- Cyclic sliding relation `P₄` in `ClaspAmbientGroup n` (`i < r < j < s`). -/
theorem claspAmbientConjGen_p4 {n : ℕ} {i r j s : Fin n} (hir : i < r) (hrj : r < j)
    (hjs : j < s) :
    (claspAmbientConjGen r j hrj * claspAmbientConjGen r s (hrj.trans hjs) *
          (claspAmbientConjGen r j hrj)⁻¹) * claspAmbientConjGen i j (hir.trans hrj) =
      claspAmbientConjGen i j (hir.trans hrj) *
        (claspAmbientConjGen r j hrj * claspAmbientConjGen r s (hrj.trans hjs) *
          (claspAmbientConjGen r j hrj)⁻¹) := by
  change Commute (claspAmbientConjGen r j hrj * claspAmbientConjGen r s (hrj.trans hjs) *
    (claspAmbientConjGen r j hrj)⁻¹) (claspAmbientConjGen i j (hir.trans hrj))
  have hir_lt := Fin.lt_def.mp hir; have hrj_lt := Fin.lt_def.mp hrj
  have hjs_lt := Fin.lt_def.mp hjs
  induction d : (s.1 - 3 - i.1) + (j.1 - 1 - r.1)
      generalizing i r j s with
  | zero =>
    have hr0 : 1 ≤ r.1 := by omega
    have hr1 : r.1 + 1 < n - 1 := by have := s.2; omega
    have hi_eq : i = ⟨r.1 - 1, by omega⟩ := Fin.ext (show i.1 = r.1 - 1 by omega)
    have hj_eq : j = ⟨r.1 + 1, by omega⟩ := Fin.ext (show j.1 = r.1 + 1 by omega)
    have hs_eq : s = ⟨r.1 + 2, by omega⟩ := Fin.ext (show s.1 = r.1 + 2 by omega)
    rw [claspAmbientConjGen_of_succ hrj (by omega)]
    have hrs_eq : claspAmbientConjGen r s (hrj.trans hjs) =
        claspAmbientConjGen ⟨r.1, by omega⟩ ⟨r.1 + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) :=
      claspAmbientConjGen_congr _ _ (Fin.ext rfl) hs_eq
    have hij_eq : claspAmbientConjGen i j (hir.trans hrj) =
        claspAmbientConjGen ⟨r.1 - 1, by omega⟩ ⟨r.1 + 1, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) :=
      claspAmbientConjGen_congr _ _ hi_eq hj_eq
    rw [hrs_eq, hij_eq, commute_iff_eq]
    exact claspAmbient_clasp4 hr0 hr1
  | succ m ih =>
    by_cases hrj1 : r.1 + 1 < j.1
    · let j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
      have hj'v : j'.1 = j.1 - 1 := rfl
      have hrj' : r < j' := Fin.mk_lt_mk.mpr (by omega)
      have hj's : j' < s := Fin.mk_lt_mk.mpr (by omega)
      have hd' : (s.1 - 3 - i.1) + (j'.1 - 1 - r.1) = m := by
        rw [hj'v]; omega
      have hih := ih hir hrj' hj's hir_lt (by omega) (by omega) hd'
      let g := MulAut.conj (claspAmbientSigma (n := n) ⟨j.1 - 1, by have := s.2; omega⟩)
      have hj_eq : (⟨j'.1 + 1, by omega⟩ : Fin n) = j := Fin.ext (show j'.1 + 1 = j.1 by omega)
      have hg_rj : g (claspAmbientConjGen r j' hrj') = claspAmbientConjGen r j hrj := by
        simpa only [g, MulAut.conj_apply, hj_eq] using
          claspAmbientConjGen_conj_right hrj' (by omega)
      have hg_ij : g (claspAmbientConjGen i j' (hir.trans hrj')) =
          claspAmbientConjGen i j (hir.trans hrj) := by
        simpa only [g, MulAut.conj_apply, hj_eq] using
          claspAmbientConjGen_conj_right (hir.trans hrj') (by omega)
      have hg_rs : g (claspAmbientConjGen r s (hrj'.trans hj's)) =
          claspAmbientConjGen r s (hrj.trans hjs) :=
        conj_of_comm (claspAmbientSigma_comm_conjGen _ (hrj.trans hjs)
          (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
      simpa only [map_mul, map_inv, hg_rj, hg_ij, hg_rs] using hih.map g
    · by_cases hi1 : i.1 + 1 < r.1
      · let i' : Fin n := ⟨i.1 + 1, by have := r.2; omega⟩
        have hir' : i' < r := Fin.mk_lt_mk.mpr hi1
        have hih := ih hir' hrj hjs hi1 hrj_lt hjs_lt (by dsimp [i']; omega)
        let g := MulAut.conj (claspAmbientSigma (n := n) ⟨i.1, by have := s.2; omega⟩)⁻¹
        have hg_rj : g (claspAmbientConjGen r j hrj) = claspAmbientConjGen r j hrj :=
          conj_inv_of_comm (claspAmbientSigma_comm_conjGen _ hrj (Or.inl (by dsimp; omega)))
        have hg_rs : g (claspAmbientConjGen r s (hrj.trans hjs)) =
            claspAmbientConjGen r s (hrj.trans hjs) :=
          conj_inv_of_comm (claspAmbientSigma_comm_conjGen _ (hrj.trans hjs)
            (Or.inl (by dsimp; omega)))
        have hg_ij : g (claspAmbientConjGen i' j (hir'.trans hrj)) =
            claspAmbientConjGen i j (hir.trans hrj) :=
          (claspAmbientConjGen_step_left (i := i) (j := j) (by omega)).symm
        simpa only [map_mul, map_inv, hg_rj, hg_rs, hg_ij] using hih.map g
      · have hjs1 : j.1 + 1 < s.1 := by omega
        let s' : Fin n := ⟨s.1 - 1, by have := s.2; omega⟩
        have hs'v : s'.1 = s.1 - 1 := rfl
        have hjs' : j < s' := Fin.mk_lt_mk.mpr (by omega)
        have hih := ih hir hrj hjs' hir_lt hrj_lt (by omega) (by rw [hs'v]; omega)
        let g := MulAut.conj (claspAmbientSigma (n := n) ⟨s.1 - 1, by have := s.2; omega⟩)
        have hs_eq : (⟨s'.1 + 1, by omega⟩ : Fin n) = s := Fin.ext (show s'.1 + 1 = s.1 by omega)
        have hg_rj : g (claspAmbientConjGen r j hrj) = claspAmbientConjGen r j hrj :=
          conj_of_comm (claspAmbientSigma_comm_conjGen _ hrj (Or.inr (Or.inr (by dsimp; omega))))
        have hg_ij : g (claspAmbientConjGen i j (hir.trans hrj)) =
            claspAmbientConjGen i j (hir.trans hrj) :=
          conj_of_comm (claspAmbientSigma_comm_conjGen _ (hir.trans hrj)
            (Or.inr (Or.inr (by dsimp; omega))))
        have hg_rs : g (claspAmbientConjGen r s' (hrj.trans hjs')) =
            claspAmbientConjGen r s (hrj.trans hjs) := by
          simpa only [g, MulAut.conj_apply, hs_eq] using
            claspAmbientConjGen_conj_right (hrj.trans hjs') (by omega)
        simpa only [map_mul, map_inv, hg_rj, hg_ij, hg_rs] using hih.map g

/-- Canonical homomorphism `CyclicPureGroup n →* ClaspAmbientGroup n` sending each cyclic pure
generator `cyclicPureOf ⟨(i, j), hij⟩` to `claspAmbientConjGen i j hij`. -/
def cyclicToClaspAmbient (n : ℕ) : CyclicPureGroup n →* ClaspAmbientGroup n :=
  CyclicPureGroup.lift (fun p ↦ claspAmbientConjGen p.1.1 p.1.2 p.2)
    (fun hij hrs h ↦ claspAmbientConjGen_p1 hij hrs h)
    (fun hir hrs ↦ claspAmbientConjGen_p2 hir hrs)
    (fun hir hrs ↦ claspAmbientConjGen_p3 hir hrs)
    (fun hir hrj hjs ↦ claspAmbientConjGen_p4 hir hrj hjs)

/-- `cyclicToClaspAmbient n` maps `cyclicPureOf p` to `claspAmbientConjGen p.1.1 p.1.2 p.2`. -/
@[simp, grind =] theorem cyclicToClaspAmbient_of {n : ℕ} (p : StrandPair n) :
    cyclicToClaspAmbient n (cyclicPureOf p) = claspAmbientConjGen p.1.1 p.1.2 p.2 :=
  CyclicPureGroup.lift_of _ _ _ _ _ p

/-- Subgroup of `ClaspAmbientGroup n` generated by all clasp-conjugate pure braid generators
`claspAmbientConjGen i j hij`. -/
def claspAmbientPureSubgroup (n : ℕ) : Subgroup (ClaspAmbientGroup n) :=
  Subgroup.closure {x | ∃ (i j : Fin n) (hij : i < j), x = claspAmbientConjGen i j hij}

/-- Defining equation for `claspAmbientPureSubgroup n`. -/
theorem claspAmbientPureSubgroup_def (n : ℕ) :
    claspAmbientPureSubgroup n =
      Subgroup.closure {x | ∃ (i j : Fin n) (hij : i < j), x = claspAmbientConjGen i j hij} := (rfl)

/-- Every clasp-conjugate generator `claspAmbientConjGen i j hij` belongs to
`claspAmbientPureSubgroup n`. -/
theorem claspAmbientConjGen_mem_claspAmbientPureSubgroup {n : ℕ} (i j : Fin n) (hij : i < j) :
    claspAmbientConjGen i j hij ∈ claspAmbientPureSubgroup n :=
  Subgroup.subset_closure ⟨i, j, hij, rfl⟩

/-- `claspAmbientPureSubgroup n` coincides with the range of `cyclicToClaspAmbient n`. -/
theorem claspAmbientPureSubgroup_eq_range_cyclicToClaspAmbient (n : ℕ) :
    claspAmbientPureSubgroup n = (cyclicToClaspAmbient n).range := by
  have hgen := (PresentedGroup.closure_range_of (cyclicPureRelSet n)).symm
  rw [MonoidHom.range_eq_map, hgen, MonoidHom.map_closure, ← Set.range_comp,
    claspAmbientPureSubgroup_def]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply, ← cyclicPureOf_def]
  exact ⟨fun ⟨i, j, hij, hx⟩ ↦ ⟨⟨(i, j), hij⟩, (cyclicToClaspAmbient_of _).trans hx.symm⟩,
    fun ⟨⟨⟨i, j⟩, hij⟩, hx⟩ ↦ ⟨i, j, hij, hx.symm.trans (cyclicToClaspAmbient_of _)⟩⟩

/-- Canonical projection homomorphism `ClaspAmbientGroup n →* BraidGroup n` sending
`claspAmbientSigma k ↦ sigma k` and `claspAmbientClasp k ↦ claspGen k`. -/
def claspAmbientToBraid (n : ℕ) : ClaspAmbientGroup n →* BraidGroup n :=
  ClaspAmbientGroup.lift sigma claspGen
    (fun h ↦ sigma_mul_sigma_comm h) (fun hij ↦ sigma_braid (Or.inl hij))
    (fun h ↦ by rw [← claspGen_mul_sigma_comm h]; group)
    (fun hi ↦ claspGen_succ_eq_conj_inv_sigma_succ_mul_sigma hi)
    (fun hi ↦ sigma_inv_mul_claspGen_succ_mul_sigma hi) (fun hi ↦ claspGen_comm_add_two hi)
    (fun hi ↦ by simpa only [claspConjGen_add_two hi] using claspGen_contracted_p2 (n := n) hi)
    (fun hi ↦ by simpa only [claspConjGen_add_two hi] using claspGen_contracted_p3 (n := n) hi)
    (fun {i} hi0 hi ↦ by
      have h := claspGen_contracted_p4 (n := n) hi0 hi
      have hprev : (⟨(i - 1) + 2, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
        Fin.ext (show (i - 1) + 2 = i + 1 by omega)
      have hidx : (⟨(i - 1) + 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ :=
        Fin.ext (show (i - 1) + 1 = i by omega)
      have h2 : claspConjGen (n := n) ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) =
          (sigma ⟨i - 1, by omega⟩)⁻¹ * claspGen ⟨i, by omega⟩ * sigma ⟨i - 1, by omega⟩ := by
        simpa only [hprev, hidx] using claspConjGen_add_two (n := n) (k := i - 1) (by omega)
      rwa [claspConjGen_add_two hi, h2] at h)

/-- `claspAmbientToBraid n` maps `claspAmbientSigma k` to `sigma k`. -/
@[simp, grind =] theorem claspAmbientToBraid_sigma {n : ℕ} (k : Fin (n - 1)) :
    claspAmbientToBraid n (claspAmbientSigma k) = sigma k :=
  ClaspAmbientGroup.lift_sigma _ _ _ _ _ _ _ _ _ _ _ k

/-- `claspAmbientToBraid n` maps `claspAmbientClasp k` to `claspGen k`. -/
@[simp, grind =] theorem claspAmbientToBraid_clasp {n : ℕ} (k : Fin (n - 1)) :
    claspAmbientToBraid n (claspAmbientClasp k) = claspGen k :=
  ClaspAmbientGroup.lift_clasp _ _ _ _ _ _ _ _ _ _ _ k

private lemma claspAmbientToBraid_descSweep (n i l : ℕ) :
    claspAmbientToBraid n (ambientDescSweep n i l) = descSweep n i l := by
  induction l with
  | zero => simp [ambientDescSweep]
  | succ t ih =>
    rw [ambientDescSweep, map_mul, ih, descSweep_succ]
    split_ifs with ht
    · rw [claspAmbientToBraid_sigma, sigmaNat_eq_sigma ht]
    · rw [map_one, sigmaNat_of_le (Nat.le_of_not_lt ht)]

/-- `claspAmbientToBraid n` maps `claspAmbientConjGen i j hij` to `claspConjGen i j hij`. -/
@[simp, grind =] theorem claspAmbientToBraid_conjGen {n : ℕ} (i j : Fin n) (hij : i < j) :
    claspAmbientToBraid n (claspAmbientConjGen i j hij) = claspConjGen i j hij := by
  rw [claspAmbientConjGen_def, map_mul, map_mul, map_inv, claspAmbientToBraid_descSweep,
    claspAmbientToBraid_clasp, claspConjGen_def]

/-- Composing `cyclicToClaspAmbient n` with `claspAmbientToBraid n` coerces `cyclicPureGroupEquiv n`
into `BraidGroup n`. -/
theorem claspAmbientToBraid_cyclicToClaspAmbient {n : ℕ} (x : CyclicPureGroup n) :
    claspAmbientToBraid n (cyclicToClaspAmbient n x) =
      (cyclicPureGroupEquiv n x : BraidGroup n) := by
  suffices (claspAmbientToBraid n).comp (cyclicToClaspAmbient n) =
      (pureSubgroup n).subtype.comp (cyclicPureGroupEquiv n).toMonoidHom from
    DFunLike.congr_fun this x
  exact CyclicPureGroup.hom_ext fun p ↦ by simp

/-- The homomorphism `cyclicToClaspAmbient n` is injective for every `n : ℕ`. -/
theorem cyclicToClaspAmbient_injective (n : ℕ) :
    Function.Injective (cyclicToClaspAmbient n) := fun _ _ hxy ↦
  (cyclicPureGroupEquiv n).injective (Subtype.ext (by
    rw [← claspAmbientToBraid_cyclicToClaspAmbient, ← claspAmbientToBraid_cyclicToClaspAmbient,
      hxy]))

/-- Every element of `claspAmbientPureSubgroup n` maps into `pureSubgroup n` under
`claspAmbientToBraid n`. -/
theorem claspAmbientToBraid_mem_pureSubgroup {n : ℕ} {x : ClaspAmbientGroup n}
    (hx : x ∈ claspAmbientPureSubgroup n) : claspAmbientToBraid n x ∈ pureSubgroup n := by
  rw [claspAmbientPureSubgroup_eq_range_cyclicToClaspAmbient] at hx
  rcases hx with ⟨y, rfl⟩
  rw [claspAmbientToBraid_cyclicToClaspAmbient]
  exact (cyclicPureGroupEquiv n y).2

/-- Group isomorphism `claspAmbientPureSubgroup n ≃* pureSubgroup n` realizing the contracted clasp
presentation of the pure braid group inside `ClaspAmbientGroup n`. -/
noncomputable def claspAmbientPureSubgroupEquiv (n : ℕ) :
    claspAmbientPureSubgroup n ≃* pureSubgroup n :=
  MonoidHom.toMulEquiv
    { toFun := fun x ↦ ⟨claspAmbientToBraid n x.1, claspAmbientToBraid_mem_pureSubgroup x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    ({ toFun := fun p ↦ ⟨cyclicToClaspAmbient n ((cyclicPureGroupEquiv n).symm p), by
          rw [claspAmbientPureSubgroup_eq_range_cyclicToClaspAmbient]; exact ⟨_, rfl⟩⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun p q ↦ Subtype.ext (by simp) } :
      pureSubgroup n →* claspAmbientPureSubgroup n)
    (MonoidHom.ext fun x ↦ Subtype.ext (by
      have hx : x.1 ∈ (cyclicToClaspAmbient n).range :=
        (SetLike.ext_iff.mp (claspAmbientPureSubgroup_eq_range_cyclicToClaspAmbient n) x.1).mp x.2
      rcases hx with ⟨y, hy⟩
      change cyclicToClaspAmbient n ((cyclicPureGroupEquiv n).symm
        ⟨claspAmbientToBraid n x.1, _⟩) = x.1
      have hsub : (⟨claspAmbientToBraid n x.1, claspAmbientToBraid_mem_pureSubgroup x.2⟩ :
          pureSubgroup n) = cyclicPureGroupEquiv n y :=
        Subtype.ext (show claspAmbientToBraid n x.1 = (cyclicPureGroupEquiv n y : BraidGroup n) by
          rw [← hy, claspAmbientToBraid_cyclicToClaspAmbient])
      rw [hsub, MulEquiv.symm_apply_apply, hy]))
    (MonoidHom.ext fun p ↦ Subtype.ext (by
      change claspAmbientToBraid n (cyclicToClaspAmbient n ((cyclicPureGroupEquiv n).symm p)) = p.1
      rw [claspAmbientToBraid_cyclicToClaspAmbient, MulEquiv.apply_symm_apply]))

/-- Coercing `claspAmbientPureSubgroupEquiv n x` to `BraidGroup n` equals
`claspAmbientToBraid n x.1`. -/
@[simp, grind =] theorem coe_claspAmbientPureSubgroupEquiv {n : ℕ}
    (x : claspAmbientPureSubgroup n) :
    (claspAmbientPureSubgroupEquiv n x : BraidGroup n) = claspAmbientToBraid n x.1 := (rfl)

/-- `(claspAmbientPureSubgroupEquiv n).symm` maps `rightPureSubgen ⟨(i, j), hij⟩` to
`⟨claspAmbientConjGen i j hij, _⟩`. -/
@[simp, grind =] theorem claspAmbientPureSubgroupEquiv_symm_rightPureSubgen {n : ℕ}
    (i j : Fin n) (hij : i < j) :
    (claspAmbientPureSubgroupEquiv n).symm (rightPureSubgen ⟨(i, j), hij⟩) =
      ⟨claspAmbientConjGen i j hij, claspAmbientConjGen_mem_claspAmbientPureSubgroup i j hij⟩ := by
  apply (claspAmbientPureSubgroupEquiv n).injective; apply Subtype.ext; simp

end ClaspContractionPresentation

end Papers.arxiv_2609_35340
