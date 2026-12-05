module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.KinematicsAndLowPoint
public import Papers.arxiv_2609_40291.TreeIncidenceUnimodularity
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# General Dressed Theta Weights, Soft Expansion, Schwinger Factorization, and Parity

This module formalizes Section 3 of `arXiv:2609.40291v1`, preparing the general `(n + 2)`-point
Magnus Compton amplitude structures used in `GeneralMagnusShuffle`:

- General `n`-emission dressed Magnus theta weight `dressedThetaN`, subset-sum and `{±1}^{n-1}`
  causal-assignment forms (`dressedThetaN_eq_causal_sum`), bridge to `dressedThetaThree` at `n = 3`,
  and reversal reflection `dressedThetaN_mul_revPerm`.
- Soft phase `orderedPhase`, its ordering-sign expansion `orderedPhase_eq_sum_orderSign`, reversal
  antisymmetry `orderedPhase_mul_revPerm`, multigraph monomials `graphMonomial`, graph coefficients
  `magnusGraphCoeff`, the soft integrand `magnusIntegrandX`, and exact Taylor-term decomposition
  `magnusIntegrand_taylor_term`.
- General QFT Schwinger proper-time factorization (`eq:gen-expre` → `eq:NMatrixElemSchwinger` →
  `eq:NExpressionQFT`) on `HEFTKinematics` via `propDenomPerm_eq`, `schwingerZeroInt`,
  `sum_kinInvD_eq_zero`, and permutation unimodularity `abs_det_diffCoord_perm_conj`.
- Section 3.2 parity cancellations `magnusIntegrandCoeff_eq_zero_of_even` and
  `magnusGraphCoeff_eq_zero_of_even_add`.

## Main declarations

- `Papers.«arxiv-2609.40291».chainMuruaN`, `Papers.«arxiv-2609.40291».causalSign`,
  `Papers.«arxiv-2609.40291».subsetHeaviside`, `Papers.«arxiv-2609.40291».dressedThetaN`,
  `Papers.«arxiv-2609.40291».dressedThetaN_eq_causal_sum`,
  `Papers.«arxiv-2609.40291».dressedThetaN_three_eq_dressedThetaThree`,
  `Papers.«arxiv-2609.40291».dressedThetaN_mul_revPerm`.
- `Papers.«arxiv-2609.40291».orderedPhase`,
  `Papers.«arxiv-2609.40291».orderedPhase_eq_sum_orderSign`,
  `Papers.«arxiv-2609.40291».orderedPhase_mul_revPerm`,
  `Papers.«arxiv-2609.40291».graphMonomial`, `Papers.«arxiv-2609.40291».magnusGraphSum`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff`, `Papers.«arxiv-2609.40291».magnusIntegrandX`,
  `Papers.«arxiv-2609.40291».multigraphsOfEdgeCount`,
  `Papers.«arxiv-2609.40291».magnusIntegrand_taylor_term`.
- `Papers.«arxiv-2609.40291».propDenomPerm`, `Papers.«arxiv-2609.40291».propDenomPerm_eq`,
  `Papers.«arxiv-2609.40291».magnusComptonAmplitude`,
  `Papers.«arxiv-2609.40291».magnusComptonAmplitude_eq_integral`,
  `Papers.«arxiv-2609.40291».magnusIntegrand_factorization`.
- `Papers.«arxiv-2609.40291».magnusIntegrandCoeff_eq_zero_of_even`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_eq_zero_of_even_add`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `sec:GeneralClassicalLimit` (`eq:gen-expre`,
  `eq:NMatrixElemSchwinger`, `eq:ThetaMagnusGeneral`, `foot:Measures`, `eq:NExpressionQFT`,
  `eq:XnDefinition`, `eq:rewriting`, `eq:monomial-coefficient`), Section 3.2 (parity
  cancellations), and Section 4.0 (`eq:ThetaMagnusSubsetSum`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open Complex MeasureTheory Matrix
open scoped BigOperators

/-! ### Dressed Magnus theta weight for general multiplicity -/

/-- Unsigned Murua coefficient `1 / (n * choose (n - 1) k)` for a directed chain of `n` vertices
with `k` reversed propagators (`eq:muruaclosed-bis`). -/
noncomputable def chainMuruaN (n k : ℕ) : ℝ :=
  1 / ((n : ℝ) * (Nat.choose (n - 1) k : ℝ))

lemma chainMuruaN_def (n k : ℕ) :
    chainMuruaN n k = 1 / ((n : ℝ) * (Nat.choose (n - 1) k : ℝ)) := by rfl

@[simp]
lemma chainMuruaN_zero (k : ℕ) : chainMuruaN 0 k = 0 := by simp [chainMuruaN_def]

@[simp]
lemma chainMuruaN_one_zero : chainMuruaN 1 0 = 1 := by simp [chainMuruaN_def]

lemma neg_one_pow_mul_chainMuruaN (n k : ℕ) :
    (-1 : ℝ) ^ k * chainMuruaN n k = eulerianWeight ℝ n k := by
  rw [chainMuruaN_def, eulerianWeight_def]; ring

/-- Causal sign `σ ∈ {+1, -1}` encoded as `false ↦ +1` (retarded) and `true ↦ -1` (advanced). -/
def causalSign (b : Bool) : ℝ := if b then -1 else 1

lemma causalSign_def (b : Bool) : causalSign b = if b then -1 else 1 := by rfl

@[simp] lemma causalSign_false : causalSign false = 1 := by simp [causalSign_def]
@[simp] lemma causalSign_true : causalSign true = -1 := by simp [causalSign_def]

lemma causalSign_eq_one_or_neg_one (b : Bool) : causalSign b = 1 ∨ causalSign b = -1 := by
  cases b <;> simp

lemma prod_causalSign_eq_neg_one_pow {m : ℕ} (σ : Fin m → Bool) :
    (∏ j : Fin m, causalSign (σ j)) = (-1 : ℝ) ^ (Finset.univ.filter fun j ↦ σ j = true).card := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
    (fun j ↦ σ j = true) (fun j ↦ causalSign (σ j))
  have h1 : (∏ j ∈ Finset.univ.filter (fun j ↦ σ j = true), causalSign (σ j)) =
      (-1 : ℝ) ^ (Finset.univ.filter fun j ↦ σ j = true).card := by
    calc (∏ j ∈ Finset.univ.filter (fun j ↦ σ j = true), causalSign (σ j))
        = ∏ _j ∈ Finset.univ.filter (fun j ↦ σ j = true), (-1 : ℝ) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, causalSign_true]
      _ = _ := Finset.prod_const _
  have h2 : (∏ j ∈ Finset.univ.filter (fun j ↦ ¬ σ j = true), causalSign (σ j)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2, causalSign_false]
  rw [← hsplit, h1, h2, mul_one]

/-- Product of proper-time Heaviside step functions indexed by an advanced-propagator subset
`D ⊆ {0, …, n - 2}` along permutation ordering `ρ`. -/
noncomputable def subsetHeaviside {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (D : Finset (Fin (n - 1))) (τ : Fin n → ℝ) : ℝ :=
  (∏ j ∈ D, heaviside (τ (ρ ⟨j.1, by omega⟩) - τ (ρ ⟨j.1 + 1, by omega⟩))) *
    (∏ j ∈ Dᶜ, heaviside (τ (ρ ⟨j.1 + 1, by omega⟩) - τ (ρ ⟨j.1, by omega⟩)))

lemma subsetHeaviside_def {n : ℕ} (ρ : Equiv.Perm (Fin n)) (D : Finset (Fin (n - 1)))
    (τ : Fin n → ℝ) :
    subsetHeaviside ρ D τ =
      (∏ j ∈ D, heaviside (τ (ρ ⟨j.1, by omega⟩) - τ (ρ ⟨j.1 + 1, by omega⟩))) *
        (∏ j ∈ Dᶜ, heaviside (τ (ρ ⟨j.1 + 1, by omega⟩) - τ (ρ ⟨j.1, by omega⟩))) := by rfl

/-- General `n`-emission dressed Magnus theta weight `Θ_ρ^M(τ)` (`eq:ThetaMagnusGeneral`,
`eq:ThetaMagnusSubsetSum`). -/
noncomputable def dressedThetaN {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) : ℝ :=
  ∑ D : Finset (Fin (n - 1)), eulerianWeight ℝ n D.card * subsetHeaviside ρ D τ

lemma dressedThetaN_def {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    dressedThetaN ρ τ =
      ∑ D : Finset (Fin (n - 1)), eulerianWeight ℝ n D.card * subsetHeaviside ρ D τ := by rfl

@[simp]
lemma dressedThetaN_zero (ρ : Equiv.Perm (Fin 0)) (τ : Fin 0 → ℝ) :
    dressedThetaN ρ τ = 0 := by simp [dressedThetaN_def, eulerianWeight_def]

@[simp]
lemma dressedThetaN_one (ρ : Equiv.Perm (Fin 1)) (τ : Fin 1 → ℝ) :
    dressedThetaN ρ τ = 1 := by
  rw [dressedThetaN_def, Finset.sum_eq_single (∅ : Finset (Fin 0))]
  · simp [subsetHeaviside_def]
  · intro D _ hD
    exact absurd (Finset.eq_empty_of_isEmpty D) hD
  · intro h; exact (h (Finset.mem_univ _)).elim

private def causalToFinsetEquiv (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun σ := Finset.univ.filter fun j ↦ σ j = true
  invFun D j := decide (j ∈ D)
  left_inv σ := funext fun j ↦ by by_cases h : σ j = true <;> simp [h]
  right_inv D := by ext j; simp

/-- Equivalence between `dressedThetaN` and the sum over all `{±1}^{n-1}` causal assignments
`σ` weighted by `(-1)^{k(σ)} ω(σ)` (`eq:ThetaMagnusGeneral`). -/
theorem dressedThetaN_eq_causal_sum {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    dressedThetaN ρ τ =
      ∑ σ : Fin (n - 1) → Bool,
        (∏ j : Fin (n - 1), causalSign (σ j)) *
          chainMuruaN n (Finset.univ.filter fun j ↦ σ j = true).card *
          ∏ j : Fin (n - 1),
            heaviside (-causalSign (σ j) *
              (τ (ρ ⟨j.1, by omega⟩) - τ (ρ ⟨j.1 + 1, by omega⟩))) := by
  rw [dressedThetaN_def, ← Equiv.sum_comp (causalToFinsetEquiv (n - 1))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  set D : Finset (Fin (n - 1)) := causalToFinsetEquiv (n - 1) σ
  have hD : D = Finset.univ.filter fun j ↦ σ j = true := rfl
  have hcoeff : eulerianWeight ℝ n D.card =
      (∏ j : Fin (n - 1), causalSign (σ j)) *
        chainMuruaN n (Finset.univ.filter fun j ↦ σ j = true).card := by
    rw [prod_causalSign_eq_neg_one_pow, ← hD, neg_one_pow_mul_chainMuruaN]
  rw [hcoeff]
  congr 1
  rw [subsetHeaviside_def]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (n - 1)))
    (fun j ↦ j ∈ D)
    (fun j ↦ heaviside (-causalSign (σ j) * (τ (ρ ⟨j.1, by omega⟩) - τ (ρ ⟨j.1 + 1, by omega⟩))))
  have h1 : (Finset.univ.filter fun j : Fin (n - 1) ↦ j ∈ D) = D := by ext; simp
  have h2 : (Finset.univ.filter fun j : Fin (n - 1) ↦ ¬ j ∈ D) = Dᶜ := by ext; simp
  rw [h1, h2] at hsplit
  rw [← hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : σ j = true := by
      rw [hD, Finset.mem_filter] at hj
      exact hj.2
    simp [hj']
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : σ j = false := Bool.eq_false_iff.mpr fun ht ↦
      (Finset.mem_compl.mp hj)
        (by rw [hD]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩)
    simp [hj', neg_sub]

/-- Compatibility with `dressedThetaThree` from `KinematicsAndLowPoint` at `n = 3`. -/
theorem dressedThetaN_three_eq_dressedThetaThree (ρ : Equiv.Perm (Fin 3)) (τ : Fin 3 → ℝ) :
    dressedThetaN ρ τ = dressedThetaThree ρ τ := by
  rw [dressedThetaN_eq_causal_sum, dressedThetaThree_eq_causal_sum]
  let φ : (Fin 2 → Bool) ≃ Fin 2 × Fin 2 :=
    { toFun := fun σ ↦ (if σ 0 then 1 else 0, if σ 1 then 1 else 0)
      invFun := fun p ↦ ![decide (p.1 = 1), decide (p.2 = 1)]
      left_inv := fun σ ↦ funext (Fin.forall_fin_two.mpr
        ⟨by cases h : σ 0 <;> simp [h], by cases h : σ 1 <;> simp [h]⟩)
      right_inv := fun p ↦ by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp }
  rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  have hc00 : (Finset.univ.filter fun j : Fin 2 ↦ ![false, false] j = true).card = 0 := by
    decide
  have hc01 : (Finset.univ.filter fun j : Fin 2 ↦ ![false, true] j = true).card = 1 := by
    decide
  have hc10 : (Finset.univ.filter fun j : Fin 2 ↦ ![true, false] j = true).card = 1 := by
    decide
  have hc11 : (Finset.univ.filter fun j : Fin 2 ↦ ![true, true] j = true).card = 2 := by
    decide
  fin_cases σ₁ <;> fin_cases σ₂ <;>
    simp [φ, causalSign, chainMuruaN_def, chainMuruaThree_def, Fin.prod_univ_two,
      hc00, hc01, hc10, hc11] <;> norm_num <;> ring

private lemma map_rev_compl_invol {m : ℕ} (D : Finset (Fin m)) :
    ((D.map Fin.revPerm.toEmbedding)ᶜ.map Fin.revPerm.toEmbedding)ᶜ = D := by
  ext j
  simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply,
    not_exists, not_and]
  constructor
  · intro h; by_contra hj
    exact h j.rev (fun x hx hxr ↦ hj (by rw [← Fin.rev_rev j, ← hxr, Fin.rev_rev]; exact hx))
      (Fin.rev_rev j)
  · rintro hj x hx hxr; subst hxr; exact hx _ hj (Fin.rev_rev x)

/-- Order-reversal reflection identity for `dressedThetaN`:
`Θ_{ρ * revPerm}^M(τ) = (-1)^{n-1} Θ_ρ^M(τ)`. -/
theorem dressedThetaN_mul_revPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    dressedThetaN (ρ * Fin.revPerm) τ = (-1 : ℝ) ^ (n - 1) * dressedThetaN ρ τ := by
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, dressedThetaN_def, Finset.mul_sum]
    let φ : Finset (Fin m) ≃ Finset (Fin m) :=
      { toFun := fun D ↦ (D.map Fin.revPerm.toEmbedding)ᶜ
        invFun := fun D ↦ (D.map Fin.revPerm.toEmbedding)ᶜ
        left_inv := map_rev_compl_invol
        right_inv := map_rev_compl_invol }
    change (∑ D : Finset (Fin m),
        eulerianWeight ℝ (m + 1) D.card *
          subsetHeaviside (n := m + 1) (ρ * Fin.revPerm) D τ) =
      ∑ D : Finset (Fin m),
        (-1 : ℝ) ^ m * (eulerianWeight ℝ (m + 1) D.card *
          subsetHeaviside (n := m + 1) ρ D τ)
    rw [← Equiv.sum_comp φ.symm (fun D : Finset (Fin m) ↦
      eulerianWeight ℝ (m + 1) D.card *
        subsetHeaviside (n := m + 1) (ρ * Fin.revPerm) D τ)]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    set D' : Finset (Fin m) := φ.symm D
    have hD' : D' = (D.map Fin.revPerm.toEmbedding)ᶜ := rfl
    have hD'_card : D'.card = m - D.card := by
      rw [hD', Finset.card_compl, Finset.card_map, Fintype.card_fin]
    have hle : D.card ≤ m := (Finset.card_le_univ D).trans_eq (Fintype.card_fin m)
    have hw : eulerianWeight ℝ (m + 1) D'.card =
        (-1 : ℝ) ^ m * eulerianWeight ℝ (m + 1) D.card := by
      rw [hD'_card, eulerianWeight_def, eulerianWeight_def, Nat.add_sub_cancel,
        Nat.choose_symm hle]
      have h1 : (-1 : ℝ) ^ (m - D.card) * (-1 : ℝ) ^ D.card = (-1 : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hpow : (-1 : ℝ) ^ (m - D.card) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ D.card := by
        calc (-1 : ℝ) ^ (m - D.card)
            = (-1 : ℝ) ^ (m - D.card) * ((-1 : ℝ) ^ D.card * (-1 : ℝ) ^ D.card) := by
                rw [← mul_pow]; norm_num
          _ = ((-1 : ℝ) ^ (m - D.card) * (-1 : ℝ) ^ D.card) * (-1 : ℝ) ^ D.card := by ring
          _ = _ := by rw [h1]
      rw [hpow]; ring
    have hrev1 (k : Fin m) :
        (Fin.revPerm ⟨k.1, by omega⟩ : Fin (m + 1)) = ⟨k.rev.1 + 1, by omega⟩ := by
      ext; simp [Fin.revPerm_apply, Fin.val_rev]; omega
    have hrev2 (k : Fin m) :
        (Fin.revPerm ⟨k.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k.rev.1, by omega⟩ := by
      ext; simp [Fin.revPerm_apply, Fin.val_rev]
    have hDc1 : D'ᶜ = D.map Fin.revPerm.toEmbedding := by rw [hD', compl_compl]
    have hDc2 : Dᶜ = D'.map Fin.revPerm.toEmbedding := by
      have h := congr_arg compl (map_rev_compl_invol D)
      rw [compl_compl, ← hD'] at h
      exact h.symm
    let ρ' : Equiv.Perm (Fin (m + 1)) := ρ * Fin.revPerm
    have hs1 : (∏ j ∈ D', heaviside (τ (ρ' ⟨j.1, by omega⟩) -
        τ (ρ' ⟨j.1 + 1, by omega⟩))) =
        ∏ j ∈ Dᶜ, heaviside (τ (ρ ⟨j.1 + 1, by omega⟩) - τ (ρ ⟨j.1, by omega⟩)) := by
      rw [hDc2, Finset.prod_map]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      change heaviside (τ (ρ (Fin.revPerm ⟨k.1, by omega⟩)) -
          τ (ρ (Fin.revPerm ⟨k.1 + 1, by omega⟩))) =
        heaviside (τ (ρ ⟨(Fin.revPerm k).1 + 1, by omega⟩) -
          τ (ρ ⟨(Fin.revPerm k).1, by omega⟩))
      rw [hrev1 k, hrev2 k]; rfl
    have hs2 : (∏ j ∈ D'ᶜ, heaviside (τ (ρ' ⟨j.1 + 1, by omega⟩) -
        τ (ρ' ⟨j.1, by omega⟩))) =
        ∏ j ∈ D, heaviside (τ (ρ ⟨j.1, by omega⟩) - τ (ρ ⟨j.1 + 1, by omega⟩)) := by
      rw [hDc1, Finset.prod_map]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      change heaviside (τ (ρ (Fin.revPerm ⟨(Fin.revPerm k).1 + 1, by omega⟩)) -
          τ (ρ (Fin.revPerm ⟨(Fin.revPerm k).1, by omega⟩))) =
        heaviside (τ (ρ ⟨k.1, by omega⟩) - τ (ρ ⟨k.1 + 1, by omega⟩))
      have hrev1' (j : Fin m) : (⟨j.rev.1 + 1, by omega⟩ : Fin (m + 1)).rev = ⟨j.1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hrev2' (j : Fin m) : (⟨j.rev.1, by omega⟩ : Fin (m + 1)).rev = ⟨j.1 + 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      simp only [Fin.revPerm_apply]
      rw [hrev2' k, hrev1' k]
    have hsub : subsetHeaviside (n := m + 1) ρ' D' τ =
        subsetHeaviside (n := m + 1) ρ D τ := by
      rw [subsetHeaviside_def, subsetHeaviside_def, mul_comm]
      exact congrArg₂ (· * ·) hs2 hs1
    rw [hw, hsub]; ring

/-! ### Ordered phase, multigraph monomials, and soft Taylor expansion -/

/-- Ordered soft phase `φ_ρ = ∑_{i < j} c_{ρ_i ρ_j} (τ_{ρ_i} - τ_{ρ_j})` (`eq:XnDefinition`). -/
def orderedPhase {n : ℕ} (c : Fin n → Fin n → ℝ) (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), c (ρ i) (ρ j) * (τ (ρ i) - τ (ρ j))

lemma orderedPhase_def {n : ℕ} (c : Fin n → Fin n → ℝ) (ρ : Equiv.Perm (Fin n))
    (τ : Fin n → ℝ) :
    orderedPhase c ρ τ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), c (ρ i) (ρ j) * (τ (ρ i) - τ (ρ j)) := by rfl

@[simp]
lemma orderedPhase_add_const {n : ℕ} (c : Fin n → Fin n → ℝ) (ρ : Equiv.Perm (Fin n))
    (τ : Fin n → ℝ) (t₀ : ℝ) :
    orderedPhase c ρ (fun i ↦ τ i + t₀) = orderedPhase c ρ τ := by
  simp only [orderedPhase_def, add_sub_add_right_eq_sub]

@[simp]
lemma dressedThetaN_add_const {n : ℕ} (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) (t₀ : ℝ) :
    dressedThetaN ρ (fun i ↦ τ i + t₀) = dressedThetaN ρ τ := by
  simp only [dressedThetaN_def, subsetHeaviside_def, add_sub_add_right_eq_sub]

/-- Rewriting the soft phase in terms of canonical pairs `i < j` and ordering signs `s_ρ(i, j)`
(`eq:rewriting`). -/
theorem orderedPhase_eq_sum_orderSign {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i) (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    orderedPhase c ρ τ =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), orderSign ρ i j * c i j * (τ i - τ j) := by
  let F : Fin n → Fin n → ℝ := fun u v ↦ c u v * (τ u - τ v)
  have h1 : orderedPhase c ρ τ =
      ∑ u : Fin n, ∑ v : Fin n, if ρ⁻¹ u < ρ⁻¹ v then F u v else 0 := by
    rw [orderedPhase_def, ← Equiv.sum_comp ρ⁻¹]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_filter, ← Equiv.sum_comp ρ⁻¹]
    refine Finset.sum_congr rfl fun v _ ↦ by simp [F]
  have h2 : (∑ u : Fin n, ∑ v : Fin n, if ρ⁻¹ u < ρ⁻¹ v then F u v else 0) =
      (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·), if ρ⁻¹ u < ρ⁻¹ v then F u v else 0) +
      (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (· < u), if ρ⁻¹ u < ρ⁻¹ v then F u v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (u < ·)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (¬ u < ·)) (· < u)]
    have hlt : (Finset.univ.filter (¬ u < ·)).filter (· < u) = Finset.univ.filter (· < u) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt.mpr h.le, h⟩⟩
    have heq : ∑ v ∈ (Finset.univ.filter (¬ u < ·)).filter (¬ · < u),
        (if ρ⁻¹ u < ρ⁻¹ v then F u v else 0) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        have huv : u = v := le_antisymm hv.2 hv.1
        subst huv; simp
    rw [hlt, heq, add_zero]
  have h3 : (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (· < u),
        if ρ⁻¹ u < ρ⁻¹ v then F u v else 0) =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·),
        if ρ⁻¹ v < ρ⁻¹ u then -F u v else 0 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · simp only [F, hc v u]; ring
    · rfl
    · rfl
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hne : ρ⁻¹ u ≠ ρ⁻¹ v := ρ⁻¹.injective.ne (Finset.mem_filter.mp hv).2.ne
  rw [orderSign_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ ρ⁻¹ v < ρ⁻¹ u := not_lt.mpr hlt.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    simp [F]
  · have hnot : ¬ ρ⁻¹ u < ρ⁻¹ v := not_lt.mpr hgt.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    simp [F]

/-- Reversal antisymmetry of the ordered soft phase: `φ_{ρ * revPerm} = -φ_ρ`. -/
theorem orderedPhase_mul_revPerm {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i) (ρ : Equiv.Perm (Fin n)) (τ : Fin n → ℝ) :
    orderedPhase c (ρ * Fin.revPerm) τ = -orderedPhase c ρ τ := by
  rcases n with _ | m
  · simp [orderedPhase_def]
  · rw [orderedPhase_eq_sum_orderSign hc, orderedPhase_eq_sum_orderSign hc,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [orderSign_mul_revPerm ρ (Finset.mem_filter.mp hj).2.ne]; ring

/-- Undirected multigraph monomial `μ(ĝ) = ∏_{i < j} (c_{ij} τ_{ij})^{a_{ij}(ĝ)}`. -/
def graphMonomial {n : ℕ} (c : Fin n → Fin n → ℝ) (G : UndirectedMultigraph n)
    (τ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (c i j * (τ i - τ j)) ^ G.mult i j

lemma graphMonomial_def {n : ℕ} (c : Fin n → Fin n → ℝ) (G : UndirectedMultigraph n)
    (τ : Fin n → ℝ) :
    graphMonomial c G τ =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (c i j * (τ i - τ j)) ^ G.mult i j := by rfl

/-- Real-valued permutation-sum factor `∑_{ρ ∈ S_n} Θ_ρ^M(τ) ∏_{i < j} s_ρ(i, j)^{a_{ij}(ĝ)}`
inside `magnusGraphCoeff`. -/
noncomputable def magnusGraphSum {n : ℕ} (G : UndirectedMultigraph n) (τ : Fin n → ℝ) : ℝ :=
  ∑ ρ : Equiv.Perm (Fin n),
    dressedThetaN ρ τ *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), orderSign ρ i j ^ G.mult i j

lemma magnusGraphSum_def {n : ℕ} (G : UndirectedMultigraph n) (τ : Fin n → ℝ) :
    magnusGraphSum G τ =
      ∑ ρ : Equiv.Perm (Fin n),
        dressedThetaN ρ τ *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), orderSign ρ i j ^ G.mult i j := by rfl

/-- Complex multigraph coefficient `X_n(ĝ; τ)` in the soft Taylor expansion
(`eq:monomial-coefficient`). -/
noncomputable def magnusGraphCoeff {n : ℕ} (G : UndirectedMultigraph n) (τ : Fin n → ℝ) : ℂ :=
  (Complex.I ^ G.edgeCount /
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
    ∑ ρ : Equiv.Perm (Fin n),
      (dressedThetaN ρ τ : ℂ) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (orderSign ρ i j : ℂ) ^ G.mult i j

lemma magnusGraphCoeff_def {n : ℕ} (G : UndirectedMultigraph n) (τ : Fin n → ℝ) :
    magnusGraphCoeff G τ =
      (Complex.I ^ G.edgeCount /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        ∑ ρ : Equiv.Perm (Fin n),
          (dressedThetaN ρ τ : ℂ) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (orderSign ρ i j : ℂ) ^ G.mult i j := by
  rfl

lemma magnusGraphCoeff_eq_mul_magnusGraphSum {n : ℕ} (G : UndirectedMultigraph n)
    (τ : Fin n → ℝ) :
    magnusGraphCoeff G τ =
      (Complex.I ^ G.edgeCount /
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) *
        (magnusGraphSum G τ : ℂ) := by
  rw [magnusGraphCoeff_def, magnusGraphSum_def]; congr 1; push_cast; rfl

theorem magnusGraphCoeff_eq_zero_iff {n : ℕ} (G : UndirectedMultigraph n) (τ : Fin n → ℝ) :
    magnusGraphCoeff G τ = 0 ↔ magnusGraphSum G τ = 0 := by
  rw [magnusGraphCoeff_eq_mul_magnusGraphSum, mul_eq_zero, Complex.ofReal_eq_zero]
  have hden : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      ((G.mult i j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpref : Complex.I ^ G.edgeCount /
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hden
  exact ⟨fun h ↦ h.resolve_left hpref, fun h ↦ Or.inr h⟩

/-- Soft Schwinger integrand `X_n(c; τ) = ∑_{ρ ∈ S_n} Θ_ρ^M(τ) exp(i φ_ρ(τ))`
(`eq:XnDefinition`). -/
noncomputable def magnusIntegrandX {n : ℕ} (c : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) : ℂ :=
  ∑ ρ : Equiv.Perm (Fin n),
    (dressedThetaN ρ τ : ℂ) * Complex.exp (Complex.I * (orderedPhase c ρ τ : ℂ))

lemma magnusIntegrandX_def {n : ℕ} (c : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) :
    magnusIntegrandX c τ =
      ∑ ρ : Equiv.Perm (Fin n),
        (dressedThetaN ρ τ : ℂ) * Complex.exp (Complex.I * (orderedPhase c ρ τ : ℂ)) := by rfl

private def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private lemma prod_upperPairs_eq {α : Type*} [CommMonoid α] (n : ℕ)
    (f : Fin n → Fin n → α) :
    (∏ p ∈ upperPairs n, f p.1 p.2) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), f i j := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
    (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl)
    (by rintro ⟨i, j⟩ hj; exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hj).2).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_upperPairs_eq {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin n → Fin n → α) :
    (∑ p ∈ upperPairs n, f p.1 p.2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
    (by rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl)
    (by rintro ⟨i, j⟩ hj; exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hj).2).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private def multigraphOfUpper (n : ℕ) (a : (Fin n × Fin n) → ℕ) : UndirectedMultigraph n where
  mult i j := if i < j then a (i, j) else if j < i then a (j, i) else 0
  symm i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp
    · simp [hji, not_lt.mpr hji.le]
  loopless i := by simp

private lemma multigraphOfUpper_mult_of_lt {n : ℕ} (a : (Fin n × Fin n) → ℕ)
    {i j : Fin n} (hij : i < j) : (multigraphOfUpper n a).mult i j = a (i, j) := by
  simp [multigraphOfUpper, hij]

private lemma multigraphOfUpper_injOn (n r : ℕ) :
    Set.InjOn (multigraphOfUpper n) (((upperPairs n).piAntidiag r : Finset _) : Set _) := by
  intro a ha b hb heq
  rw [Finset.mem_coe, Finset.mem_piAntidiag] at ha hb
  ext ⟨i, j⟩
  by_cases hij : i < j
  · have h := congr_fun₂ (congr_arg UndirectedMultigraph.mult heq) i j
    rwa [multigraphOfUpper_mult_of_lt a hij, multigraphOfUpper_mult_of_lt b hij] at h
  · have hnot : (i, j) ∉ upperPairs n := by simp [upperPairs, hij]
    exact (by_contra fun h ↦ hnot (ha.2 _ h) : a (i, j) = 0).trans
      (by_contra fun h ↦ hnot (hb.2 _ h) : b (i, j) = 0).symm

/-- Finite set of all undirected multigraphs on `n` vertices with total edge count `r`. -/
def multigraphsOfEdgeCount (n r : ℕ) : Finset (UndirectedMultigraph n) :=
  ((upperPairs n).piAntidiag r).image (multigraphOfUpper n)

private lemma multigraphOfUpper_edgeCount {n : ℕ} (a : (Fin n × Fin n) → ℕ) :
    (multigraphOfUpper n a).edgeCount = ∑ p ∈ upperPairs n, a p := by
  rw [UndirectedMultigraph.edgeCount_def, ← sum_upperPairs_eq]
  exact Finset.sum_congr rfl fun p hp ↦
    multigraphOfUpper_mult_of_lt a (Finset.mem_filter.mp hp).2

/-- Membership characterization: `G ∈ multigraphsOfEdgeCount n r ↔ G.edgeCount = r`. -/
@[simp]
theorem mem_multigraphsOfEdgeCount {n r : ℕ} {G : UndirectedMultigraph n} :
    G ∈ multigraphsOfEdgeCount n r ↔ G.edgeCount = r := by
  rw [multigraphsOfEdgeCount, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [multigraphOfUpper_edgeCount, (Finset.mem_piAntidiag.mp ha).1]
  · intro hG
    let a : (Fin n × Fin n) → ℕ := fun p ↦ if p.1 < p.2 then G.mult p.1 p.2 else 0
    refine ⟨a, Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← hG, UndirectedMultigraph.edgeCount_def, ← sum_upperPairs_eq]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [a, (Finset.mem_filter.mp hp).2]
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      by_contra hnot; exact hp (by simp [a, hnot])
    · ext i j
      simp only [multigraphOfUpper, a]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij]
      · simp [G.loopless]
      · simp [not_lt.mpr hji.le, hji, G.symm j i]

/-- Exact multigraph decomposition of the `r`-th Taylor term of `magnusIntegrandX`
(`eq:monomial-coefficient`). -/
theorem magnusIntegrand_taylor_term {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i) (τ : Fin n → ℝ) (r : ℕ) :
    (∑ ρ : Equiv.Perm (Fin n),
      (dressedThetaN ρ τ : ℂ) *
        (Complex.I * (orderedPhase c ρ τ : ℂ)) ^ r / (r.factorial : ℂ)) =
      ∑ G ∈ multigraphsOfEdgeCount n r, magnusGraphCoeff G τ * (graphMonomial c G τ : ℂ) := by
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hterm (ρ : Equiv.Perm (Fin n)) :
      (dressedThetaN ρ τ : ℂ) * (Complex.I * (orderedPhase c ρ τ : ℂ)) ^ r / (r.factorial : ℂ) =
        ∑ a ∈ (upperPairs n).piAntidiag r,
          (Complex.I ^ r / ∏ p ∈ upperPairs n, ((a p).factorial : ℂ)) *
            ((dressedThetaN ρ τ : ℂ) *
              ∏ p ∈ upperPairs n, (orderSign ρ p.1 p.2 : ℂ) ^ a p) *
            (∏ p ∈ upperPairs n, ((c p.1 p.2 * (τ p.1 - τ p.2) : ℝ) : ℂ) ^ a p) := by
    have hop : orderedPhase c ρ τ =
        ∑ p ∈ upperPairs n, orderSign ρ p.1 p.2 * c p.1 p.2 * (τ p.1 - τ p.2) := by
      rw [orderedPhase_eq_sum_orderSign hc, ← sum_upperPairs_eq]
    have hpow : (orderedPhase c ρ τ) ^ r =
        ∑ a ∈ (upperPairs n).piAntidiag r, (Nat.multinomial (upperPairs n) a : ℝ) *
          ∏ p ∈ upperPairs n, (orderSign ρ p.1 p.2 * c p.1 p.2 * (τ p.1 - τ p.2)) ^ a p := by
      rw [hop, Finset.sum_pow_eq_sum_piAntidiag]
    have hpowC : ((orderedPhase c ρ τ : ℝ) : ℂ) ^ r =
        ∑ a ∈ (upperPairs n).piAntidiag r, (Nat.multinomial (upperPairs n) a : ℂ) *
          ∏ p ∈ upperPairs n,
            ((orderSign ρ p.1 p.2 : ℂ) * ((c p.1 p.2 * (τ p.1 - τ p.2) : ℝ) : ℂ)) ^ a p := by
      have hC := congr_arg Complex.ofReal hpow
      simp only [Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_prod] at hC
      refine hC.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      congr 1
      exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_assoc, Complex.ofReal_mul]
    rw [mul_pow, hpowC, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hsum_a : ∑ p ∈ upperPairs n, a p = r := (Finset.mem_piAntidiag.mp ha).1
    have hspec : (∏ p ∈ upperPairs n, ((a p).factorial : ℂ)) *
        (Nat.multinomial (upperPairs n) a : ℂ) = (r.factorial : ℂ) := by
      have hnat := Nat.multinomial_spec (upperPairs n) a
      rw [hsum_a] at hnat
      exact_mod_cast hnat
    have hfac_prod : (∏ p ∈ upperPairs n, ((a p).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmult_div : (Nat.multinomial (upperPairs n) a : ℂ) / (r.factorial : ℂ) =
        1 / ∏ p ∈ upperPairs n, ((a p).factorial : ℂ) := by
      field_simp [hr0, hfac_prod]; linear_combination hspec
    have hprod_split : (∏ p ∈ upperPairs n,
        ((orderSign ρ p.1 p.2 : ℂ) * ((c p.1 p.2 * (τ p.1 - τ p.2) : ℝ) : ℂ)) ^ a p) =
        (∏ p ∈ upperPairs n, (orderSign ρ p.1 p.2 : ℂ) ^ a p) *
        (∏ p ∈ upperPairs n, ((c p.1 p.2 * (τ p.1 - τ p.2) : ℝ) : ℂ) ^ a p) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]
    rw [hprod_split, show (dressedThetaN ρ τ : ℂ) * (Complex.I ^ r *
        ((Nat.multinomial (upperPairs n) a : ℂ) * _)) / (r.factorial : ℂ) =
        ((Nat.multinomial (upperPairs n) a : ℂ) / (r.factorial : ℂ)) * Complex.I ^ r *
        ((dressedThetaN ρ τ : ℂ) * ∏ p ∈ upperPairs n, (orderSign ρ p.1 p.2 : ℂ) ^ a p) *
        ∏ p ∈ upperPairs n, ((c p.1 p.2 * (τ p.1 - τ p.2) : ℝ) : ℂ) ^ a p by ring,
      hmult_div]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm, multigraphsOfEdgeCount, Finset.sum_image (multigraphOfUpper_injOn n r)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hedge : (multigraphOfUpper n a).edgeCount = r := by
    rw [multigraphOfUpper_edgeCount, (Finset.mem_piAntidiag.mp ha).1]
  have hfac : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      (((multigraphOfUpper n a).mult i j).factorial : ℂ)) =
      ∏ p ∈ upperPairs n, ((a p).factorial : ℂ) := by
    rw [← prod_upperPairs_eq]
    exact Finset.prod_congr rfl fun p hp ↦
      by rw [multigraphOfUpper_mult_of_lt a (Finset.mem_filter.mp hp).2]
  have hmon : (graphMonomial c (multigraphOfUpper n a) τ : ℂ) =
      ∏ p ∈ upperPairs n, ((c p.1 p.2 * (τ p.1 - τ p.2) : ℝ) : ℂ) ^ a p := by
    rw [graphMonomial_def]; push_cast; rw [← prod_upperPairs_eq]
    exact Finset.prod_congr rfl fun p hp ↦
      by rw [multigraphOfUpper_mult_of_lt a (Finset.mem_filter.mp hp).2]
  have hsgn (ρ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        (orderSign ρ i j : ℂ) ^ (multigraphOfUpper n a).mult i j) =
      ∏ p ∈ upperPairs n, (orderSign ρ p.1 p.2 : ℂ) ^ a p := by
    rw [← prod_upperPairs_eq]
    exact Finset.prod_congr rfl fun p hp ↦
      by rw [multigraphOfUpper_mult_of_lt a (Finset.mem_filter.mp hp).2]
  rw [magnusGraphCoeff_def, hedge, hfac, hmon]
  simp_rw [hsgn]
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Infinite series expansion of `magnusIntegrandX` over all undirected multigraphs grouped by
total edge count `r`. -/
theorem hasSum_magnusIntegrandX {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ i j, c i j = c j i) (τ : Fin n → ℝ) :
    HasSum (fun r : ℕ ↦
        ∑ G ∈ multigraphsOfEdgeCount n r, magnusGraphCoeff G τ * (graphMonomial c G τ : ℂ))
      (magnusIntegrandX c τ) := by
  have hterm (ρ : Equiv.Perm (Fin n)) :
      HasSum (fun r : ℕ ↦ (dressedThetaN ρ τ : ℂ) *
        (Complex.I * (orderedPhase c ρ τ : ℂ)) ^ r / (r.factorial : ℂ))
        ((dressedThetaN ρ τ : ℂ) * Complex.exp (Complex.I * (orderedPhase c ρ τ : ℂ))) := by
    have hsum : HasSum (fun r : ℕ ↦ (Complex.I * (orderedPhase c ρ τ : ℂ)) ^ r / (r.factorial : ℂ))
        (Complex.exp (Complex.I * (orderedPhase c ρ τ : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ)
        (Complex.I * (orderedPhase c ρ τ : ℂ))).congr_fun fun r ↦ ?_
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div]
    simpa [mul_div_assoc] using hsum.mul_left (dressedThetaN ρ τ : ℂ)
  have htot := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) fun ρ _ ↦ hterm ρ
  rw [← magnusIntegrandX_def] at htot
  exact htot.congr_fun fun r ↦ (magnusIntegrand_taylor_term hc τ r).symm

/-! ### QFT Schwinger factorization and proper-time measure permutation invariance -/

/-- Propagator denominator `(p - ∑_{i < r} q_{ρ(i)})^2 - m^2` along permutation ordering `ρ`. -/
noncomputable def propDenomPerm {n : ℕ} (K : HEFTKinematics n) (ρ : Equiv.Perm (Fin n))
    (r : ℕ) : ℝ :=
  minkDot (K.pIn - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.q (ρ i))
    (K.pIn - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.q (ρ i)) - K.m ^ 2

lemma propDenomPerm_def {n : ℕ} (K : HEFTKinematics n) (ρ : Equiv.Perm (Fin n)) (r : ℕ) :
    propDenomPerm K ρ r =
      minkDot (K.pIn - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.q (ρ i))
        (K.pIn - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.q (ρ i)) -
        K.m ^ 2 := by rfl

/-- Propagator denominator expansion along an arbitrary permutation ordering `ρ`
(`eq:gen-expre`). -/
theorem propDenomPerm_eq {n : ℕ} (K : HEFTKinematics n) (ρ : Equiv.Perm (Fin n)) (r : ℕ) :
    propDenomPerm K ρ r =
      -(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), K.kinInvD (ρ i)) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)), K.kinInvC (ρ i) (ρ j) := by
  rw [propDenomPerm_def]
  set sLt : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)
  set sGe : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ))
  set qLt : Fin 4 → ℝ := ∑ i ∈ sLt, K.q (ρ i)
  set qGe : Fin 4 → ℝ := ∑ j ∈ sGe, K.q (ρ j)
  have hsplit : K.qTot = qLt + qGe := by
    rw [HEFTKinematics.qTot_def, ← Equiv.sum_comp ρ K.q,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < r)]
    congr 1; exact Finset.sum_congr (by ext j; simp [sGe]) fun _ _ ↦ rfl
  have hp1 : K.pIn - qLt = K.pBar + (1 / 2 : ℝ) • (qGe - qLt) := by
    rw [HEFTKinematics.pIn_def, hsplit, smul_add, smul_sub]
    ext μ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hp2 : K.pIn = K.pBar + (1 / 2 : ℝ) • (qGe + qLt) := by
    rw [HEFTKinematics.pIn_def, hsplit, smul_add]
    ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff : minkDot (K.pIn - qLt) (K.pIn - qLt) - minkDot K.pIn K.pIn =
      -(2 * minkDot K.pBar qLt) - minkDot qLt qGe := by
    rw [hp1, hp2]
    simp only [minkDot_add_left, minkDot_add_right, minkDot_sub_left, minkDot_sub_right,
      minkDot_smul_left, minkDot_smul_right]
    rw [minkDot_symm qGe K.pBar, minkDot_symm qLt K.pBar, minkDot_symm qGe qLt]; ring
  rw [← K.pIn_minkSq, hdiff]
  congr 1
  · congr 1; simp only [qLt, minkDot_sum_right, Finset.mul_sum, HEFTKinematics.kinInvD_def]
  · simp only [qLt, qGe, minkDot_sum_left, minkDot_sum_right, HEFTKinematics.kinInvC_def]
    exact Finset.sum_comm

/-- Lift consecutive proper-time differences `Δ ∈ ℝ^m` to vertex times `τ ∈ ℝ^{m+1}` anchored at
`τ_m = 0` (`τ_i = ∑_{k ≥ i} Δ_k`). -/
def liftDiffCoords (m : ℕ) (Δ : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ ∑ k : Fin m, if (i : ℕ) ≤ (k : ℕ) then Δ k else 0

lemma liftDiffCoords_def (m : ℕ) (Δ : Fin m → ℝ) (i : Fin (m + 1)) :
    liftDiffCoords m Δ i = ∑ k : Fin m, if (i : ℕ) ≤ (k : ℕ) then Δ k else 0 := by rfl

@[simp]
lemma liftDiffCoords_last (m : ℕ) (Δ : Fin m → ℝ) :
    liftDiffCoords m Δ (Fin.last m) = 0 := by
  rw [liftDiffCoords_def]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [not_le.mpr k.isLt]

@[simp]
lemma liftDiffCoords_sub_succ (m : ℕ) (Δ : Fin m → ℝ) (r : Fin m) :
    liftDiffCoords m Δ r.castSucc - liftDiffCoords m Δ r.succ = Δ r := by
  rw [liftDiffCoords_def, liftDiffCoords_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · simp
  · intro k _ hkr
    have hne : r.1 ≠ k.1 := fun h ↦ hkr (Fin.ext h.symm)
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs with h1 h2
    · ring
    · exfalso; omega
    · exfalso; omega
    · ring
  · intro h; exact (h (Finset.mem_univ r)).elim

private lemma liftDiffCoords_eq_diffCoordInv_mulVec (m : ℕ) (Δ : Fin m → ℝ) :
    liftDiffCoords m Δ = diffCoordInvMatrix m *ᵥ Fin.snoc Δ 0 := by
  ext i
  rw [liftDiffCoords_def, mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp only [diffCoordInvMatrix_apply, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
  split_ifs <;> ring

/-- Induced `m × m` transformation matrix on consecutive proper-time differences `Δ` for vertex
permutation `ρ : Equiv.Perm (Fin (m + 1))`, extracted as the upper-left `m × m` block of
`diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m`. -/
def permDiffMatrix (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) : Matrix (Fin m) (Fin m) ℝ :=
  (diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m).submatrix Fin.castSucc Fin.castSucc

lemma permDiffMatrix_def (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    permDiffMatrix m ρ =
      (diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m).submatrix
        Fin.castSucc Fin.castSucc := by rfl

private lemma diffCoordPerm_mulVec_last (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1)))
    (i : Fin (m + 1)) :
    (diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m) i (Fin.last m) =
      if i = Fin.last m then 1 else 0 := by
  let eLast : Fin (m + 1) → ℝ := fun j ↦ if j = Fin.last m then 1 else 0
  have hcol :
      (diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m) i (Fin.last m) =
        ((diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m) *ᵥ eLast) i := by
    simp [mulVec, dotProduct, eLast]
  have hinv : diffCoordInvMatrix m *ᵥ eLast = fun _ ↦ 1 := by
    ext j; simp [mulVec, dotProduct, eLast, Fin.le_last]
  have hperm : ρ.permMatrix ℝ *ᵥ (fun _ : Fin (m + 1) ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [Matrix.permMatrix_mulVec]; rfl
  have hmul :
      (diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m) *ᵥ eLast = eLast := by
    rw [← Matrix.mulVec_mulVec, hinv, ← Matrix.mulVec_mulVec, hperm]
    ext j; rw [diffCoordMatrix_mulVec]
    by_cases hj : (j : ℕ) < m
    · have hne : j ≠ Fin.last m := fun h ↦ by simp [h] at hj
      simp [hj, hne, eLast]
    · have hj_eq : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
      simp [hj_eq, eLast]
  rw [hcol, hmul]

private lemma permDiffMatrix_mulVec_apply (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1)))
    (Δ : Fin m → ℝ) (r : Fin m) :
    (permDiffMatrix m ρ *ᵥ Δ) r =
      liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ) := by
  have hrow : (permDiffMatrix m ρ *ᵥ Δ) r =
      ((diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m) *ᵥ
        Fin.snoc Δ 0) r.castSucc := by
    simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      mul_zero, add_zero, permDiffMatrix_def, Matrix.submatrix_apply]
  rw [hrow, ← Matrix.mulVec_mulVec, ← liftDiffCoords_eq_diffCoordInv_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, diffCoordMatrix_mulVec]
  have hr : (r.castSucc : ℕ) < m := r.isLt
  rw [dite_eq_left hr]; rfl

private lemma permDiffMatrix_mul_inv (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    permDiffMatrix m ρ * permDiffMatrix m ρ⁻¹ = 1 := by
  let M1 := diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m
  let M2 := diffCoordMatrix m * ρ⁻¹.permMatrix ℝ * diffCoordInvMatrix m
  have hprod : M1 * M2 = 1 := by
    have hperm : ρ.permMatrix ℝ * ρ⁻¹.permMatrix ℝ = 1 := by
      rw [← Matrix.permMatrix_mul]; simp
    calc M1 * M2
        = diffCoordMatrix m *
            (ρ.permMatrix ℝ * (diffCoordInvMatrix m * diffCoordMatrix m) *
              ρ⁻¹.permMatrix ℝ) * diffCoordInvMatrix m := by
            simp only [M1, M2, Matrix.mul_assoc]
      _ = diffCoordMatrix m * (ρ.permMatrix ℝ * ρ⁻¹.permMatrix ℝ) *
            diffCoordInvMatrix m := by rw [diffCoordInvMatrix_mul, Matrix.mul_one]
      _ = 1 := by rw [hperm, Matrix.mul_one, diffCoordMatrix_mul_inv]
  ext i j
  rw [Matrix.mul_apply, permDiffMatrix_def, permDiffMatrix_def]
  have h1 := congr_fun₂ hprod i.castSucc j.castSucc
  dsimp only [M1, M2] at h1
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, diffCoordPerm_mulVec_last,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last i).ne,
    zero_mul, add_zero] at h1
  simpa [Matrix.one_apply, Fin.castSucc_inj] using h1

private lemma det_permDiffMatrix (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    (permDiffMatrix m ρ).det =
      (diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m).det := by
  let M := diffCoordMatrix m * ρ.permMatrix ℝ * diffCoordInvMatrix m
  rw [← Matrix.det_transpose M, Matrix.det_succ_row Mᵀ (Fin.last m),
    Finset.sum_eq_single (Fin.last m)]
  · have hlast : Mᵀ (Fin.last m) (Fin.last m) = 1 := by
      simp [M, diffCoordPerm_mulVec_last]
    have hsub : Mᵀ.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        (permDiffMatrix m ρ)ᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.succAbove_last,
        permDiffMatrix_def]
      rfl
    have hpow : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hlast, hsub, Matrix.det_transpose, hpow, one_mul, one_mul]
  · intro j _ hj
    have h0 : Mᵀ (Fin.last m) j = 0 := by
      dsimp only [M]
      rw [Matrix.transpose_apply, diffCoordPerm_mulVec_last]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
    rw [h0, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Unimodularity of the induced difference-coordinate permutation matrix:
`|(permDiffMatrix m ρ).det| = 1`. -/
theorem abs_det_permDiffMatrix (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    |(permDiffMatrix m ρ).det| = 1 := by
  rw [det_permDiffMatrix, abs_det_diffCoord_perm_conj]

private noncomputable def permDiffLinearEquiv (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun Δ := permDiffMatrix m ρ *ᵥ Δ
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' c x := Matrix.mulVec_smul _ c x
  invFun Δ := permDiffMatrix m ρ⁻¹ *ᵥ Δ
  left_inv Δ := by
    dsimp only
    have h := permDiffMatrix_mul_inv m ρ⁻¹
    rw [inv_inv] at h
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv Δ := by
    dsimp only
    rw [Matrix.mulVec_mulVec, permDiffMatrix_mul_inv m ρ, Matrix.one_mulVec]

private lemma measurePreserving_permDiffLinearEquiv (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (permDiffLinearEquiv m ρ) volume volume := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (permDiffLinearEquiv m ρ : (Fin m → ℝ) →ₗ[ℝ] _)
  have hdet : LinearMap.det L = (permDiffMatrix m ρ).det := by
    have hL : L = Matrix.toLin' (permDiffMatrix m ρ) := by
      rw [Matrix.toLin'_apply']; ext Δ i; rfl
    rw [hL, LinearMap.det_toLin']
  have hne : LinearMap.det L ≠ 0 := by
    intro h0
    have habs := abs_det_permDiffMatrix m ρ
    rw [← hdet, h0, abs_zero] at habs
    norm_num at habs
  have hmap : Measure.map L volume = volume := by
    have hm := Real.map_linearMap_volume_pi_eq_smul_volume_pi hne
    have habs : |LinearMap.det L| = 1 := by rw [hdet]; exact abs_det_permDiffMatrix m ρ
    simpa [habs] using hm
  exact ⟨L.continuous_of_finiteDimensional.measurable, hmap⟩

private noncomputable def permDiffMeasEquiv (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) where
  toEquiv := (permDiffLinearEquiv m ρ).toEquiv
  measurable_toFun := by
    change Measurable (permDiffLinearEquiv m ρ).toLinearMap
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  measurable_invFun := by
    change Measurable (permDiffLinearEquiv m ρ⁻¹).toLinearMap
    exact (LinearMap.continuous_of_finiteDimensional _).measurable

private lemma permDiffMeasEquiv_apply (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1)))
    (Δ : Fin m → ℝ) :
    permDiffMeasEquiv m ρ Δ = permDiffLinearEquiv m ρ Δ := by rfl

private lemma measurePreserving_permDiffMeasEquiv (m : ℕ) (ρ : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (permDiffMeasEquiv m ρ) volume volume := by
  have h : (⇑(permDiffMeasEquiv m ρ) : (Fin m → ℝ) → (Fin m → ℝ)) =
      ⇑(permDiffLinearEquiv m ρ) := funext (permDiffMeasEquiv_apply m ρ)
  rw [h]
  exact measurePreserving_permDiffLinearEquiv m ρ

private lemma sum_filter_le_diff : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
    (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ r.1),
      (f r.castSucc - f r.succ)) = f i - f (Fin.last m)
  | 0, f, i => by
    have hi : i = Fin.last 0 := Fin.ext (by omega)
    simp [hi]
  | m + 1, f, i => by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hzero : (Finset.univ.filter fun r : Fin (m + 1) ↦
          (Fin.last (m + 1) : ℕ) ≤ r.1) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
          Finset.notMem_empty, iff_false, not_le]; exact r.isLt
      rw [hzero, Finset.sum_empty, sub_self]
    · rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      have ih := sum_filter_le_diff (fun k : Fin (m + 1) ↦ f k.castSucc) i'
      rw [Finset.sum_filter] at ih
      have hm : (i'.castSucc : ℕ) ≤ (Fin.last m : ℕ) := by simp; omega
      have heq : (∑ r : Fin m, if (i'.castSucc : ℕ) ≤ (r.castSucc : ℕ) then
            f r.castSucc.castSucc - f r.castSucc.succ else 0) =
          ∑ r : Fin m, if (i' : ℕ) ≤ r.1 then
            f r.castSucc.castSucc - f r.succ.castSucc else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by simp [Fin.castSucc_succ]
      rw [heq, ih, ite_eq_left_iff.mpr fun h ↦ absurd hm h, Fin.succ_last]
      ring

private lemma sum_filter_le_lt_diff {m : ℕ} (f : Fin (m + 1) → ℝ)
    {i j : Fin (m + 1)} (hij : i < j) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ)),
      (f r.castSucc - f r.succ)) = f i - f j := by
  have hij' : (i : ℕ) < (j : ℕ) := hij
  have hsplit : ∀ r : Fin m,
      (if (i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ) then f r.castSucc - f r.succ else 0) =
        (if (i : ℕ) ≤ r.1 then f r.castSucc - f r.succ else 0) -
        (if (j : ℕ) ≤ r.1 then f r.castSucc - f r.succ else 0) := fun r ↦ by
    by_cases hi : (i : ℕ) ≤ r.1 <;> by_cases hj : (j : ℕ) ≤ r.1
    · have hnot : ¬ r.1 < (j : ℕ) := by omega
      simp [hi, hj, hnot]
    · have hlt : r.1 < (j : ℕ) := by omega
      simp [hi, hj, hlt]
    · omega
    · simp [hi, hj]
  simp_rw [Finset.sum_filter, hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter,
    sum_filter_le_diff]
  ring

private lemma sum_prefixKinInvD_mul_diff {m : ℕ} (K : HEFTKinematics (m + 1))
    (ρ : Equiv.Perm (Fin (m + 1))) (τ : Fin (m + 1) → ℝ) :
    (∑ r : Fin m,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < r.1 + 1),
            K.kinInvD (ρ i)) *
          (τ (ρ r.castSucc) - τ (ρ r.succ))) =
      ∑ i : Fin (m + 1), K.kinInvD i * τ i := by
  have hcons : ∑ i : Fin (m + 1), K.kinInvD (ρ i) = 0 := by
    rw [Equiv.sum_comp ρ K.kinInvD, K.sum_kinInvD_eq_zero]
  have hswap : (∑ r : Fin m,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < r.1 + 1),
          K.kinInvD (ρ i)) *
        (τ (ρ r.castSucc) - τ (ρ r.succ))) =
      ∑ i : Fin (m + 1), K.kinInvD (ρ i) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ r.1),
          (τ (ρ r.castSucc) - τ (ρ r.succ)) := by
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : (i : ℕ) ≤ r.1
    · simp [h]
    · have h' : ¬ (i : ℕ) < r.1 + 1 := by omega
      simp [h, h']
  have htele (i : Fin (m + 1)) :
      (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ r.1),
        (τ (ρ r.castSucc) - τ (ρ r.succ))) =
        τ (ρ i) - τ (ρ (Fin.last m)) :=
    sum_filter_le_diff (τ ∘ ρ) i
  rw [hswap]
  simp_rw [htele, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcons, zero_mul, sub_zero]
  exact Equiv.sum_comp ρ fun x ↦ K.kinInvD x * τ x

private lemma sum_prefixKinInvC_mul_diff {m : ℕ} (K : HEFTKinematics (m + 1))
    (ρ : Equiv.Perm (Fin (m + 1))) (τ : Fin (m + 1) → ℝ) :
    (∑ r : Fin m,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < r.1 + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ r.1 + 1 ≤ (j : ℕ)),
            K.kinInvC (ρ i) (ρ j)) *
          (τ (ρ r.castSucc) - τ (ρ r.succ))) =
      orderedPhase K.kinInvC ρ τ := by
  have hite : ∀ (P : Prop) [Decidable P] (g : Fin (m + 1) → ℝ),
      (if P then ∑ j, g j else 0) = ∑ j, if P then g j else 0 :=
    fun P _ g ↦ by split_ifs <;> simp
  have h1 : (∑ r : Fin m,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < r.1 + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ r.1 + 1 ≤ (j : ℕ)),
          K.kinInvC (ρ i) (ρ j)) *
        (τ (ρ r.castSucc) - τ (ρ r.succ))) =
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (i < ·),
        K.kinInvC (ρ i) (ρ j) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ)),
            (τ (ρ r.castSucc) - τ (ρ r.succ)) := by
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : (∑ x : Fin m, if (i : ℕ) < x.1 + 1 then
        ∑ j : Fin (m + 1), if x.1 + 1 ≤ (j : ℕ) then
          K.kinInvC (ρ i) (ρ j) * (τ (ρ x.castSucc) - τ (ρ x.succ)) else 0 else 0) =
        ∑ j : Fin (m + 1), ∑ x : Fin m, if (i : ℕ) < x.1 + 1 then
          if x.1 + 1 ≤ (j : ℕ) then
            K.kinInvC (ρ i) (ρ j) * (τ (ρ x.castSucc) - τ (ρ x.succ))
          else 0
        else 0 := by
      simp_rw [hite]; exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hij' : (i : ℕ) < (j : ℕ) := hij
      by_cases hi : (i : ℕ) < r.1 + 1 <;> by_cases hj : r.1 + 1 ≤ (j : ℕ)
      · have hc : (i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ) := by omega
        simp [hi, hc]
      · have hc : ¬ ((i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ)) := by omega
        simp [hi, hj, hc]
      · have hc : ¬ ((i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ)) := by omega
        simp [hi, hc]
      · have hc : ¬ ((i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ)) := by omega
        simp [hi, hc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hij' : ¬ (i : ℕ) < (j : ℕ) := hij
      by_cases hi : (i : ℕ) < r.1 + 1
      · have hj : ¬ r.1 + 1 ≤ (j : ℕ) := by omega
        simp [hi, hj]
      · simp [hi]
  have htele (i j : Fin (m + 1)) (hij : i < j) :
      (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (i : ℕ) ≤ r.1 ∧ r.1 < (j : ℕ)),
        (τ (ρ r.castSucc) - τ (ρ r.succ))) = τ (ρ i) - τ (ρ j) :=
    sum_filter_le_lt_diff (τ ∘ ρ) hij
  rw [h1, orderedPhase_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
    rw [htele i j (Finset.mem_filter.mp hj).2]

/-- Single momentum-space diagram term in `(n + 2)`-point Magnus Compton amplitude
(`eq:gen-expre`) for ordering `ρ` and causal signs `σ`. -/
noncomputable def propDiagramTerm {m : ℕ} (K : HEFTKinematics (m + 1)) (lam ε : ℝ)
    (ρ : Equiv.Perm (Fin (m + 1))) (σ : Fin m → Bool) : ℂ :=
  (Complex.I * (lam : ℂ)) ^ (m + 1) *
    ∏ r : Fin m,
      Complex.I /
        ((propDenomPerm K ρ (r.1 + 1) : ℂ) +
          Complex.I * (causalSign (σ r) : ℂ) * (ε : ℂ))

lemma propDiagramTerm_def {m : ℕ} (K : HEFTKinematics (m + 1)) (lam ε : ℝ)
    (ρ : Equiv.Perm (Fin (m + 1))) (σ : Fin m → Bool) :
    propDiagramTerm K lam ε ρ σ =
      (Complex.I * (lam : ℂ)) ^ (m + 1) *
        ∏ r : Fin m,
          Complex.I /
            ((propDenomPerm K ρ (r.1 + 1) : ℂ) +
              Complex.I * (causalSign (σ r) : ℂ) * (ε : ℂ)) := by rfl

/-- Full `(m + 3)`-point Magnus Compton amplitude `iN_{m+3}` in momentum space (`eq:gen-expre`),
summing over emission orderings `ρ` and causal assignments `σ` weighted by `chainMuruaN`. -/
noncomputable def magnusComptonAmplitude {m : ℕ} (K : HEFTKinematics (m + 1)) (lam ε : ℝ) :
    ℂ :=
  ∑ ρ : Equiv.Perm (Fin (m + 1)), ∑ σ : Fin m → Bool,
    (chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
      propDiagramTerm K lam ε ρ σ

lemma magnusComptonAmplitude_def {m : ℕ} (K : HEFTKinematics (m + 1)) (lam ε : ℝ) :
    magnusComptonAmplitude K lam ε =
      ∑ ρ : Equiv.Perm (Fin (m + 1)), ∑ σ : Fin m → Bool,
        (chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
          propDiagramTerm K lam ε ρ σ := by rfl

private lemma integrable_schwingerZero {ε : ℝ} (hε : 0 < ε) (A σ : ℝ) :
    Integrable (fun t : ℝ ↦
      (heaviside (-σ * t) : ℂ) *
        Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) - (ε : ℂ) * ((|t| : ℝ) : ℂ))) := by
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (-ε * |t|)) := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    refine ⟨(integrableOn_exp_mul_Iic hε 0).mono_set Set.Iio_subset_Iic_self
      |>.congr_fun (fun t ht ↦ by simp [abs_of_neg ht]) measurableSet_Iio, ?_⟩
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0).congr_fun
      (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hθeq : (fun t : ℝ ↦ (heaviside (-σ * t) : ℂ)) =
        fun t : ℝ ↦ if 0 < -σ * t then (1 : ℂ) else 0 := by
      ext t; rw [heaviside_def]; split_ifs <;> simp
    have hθ : Measurable (fun t : ℝ ↦ (heaviside (-σ * t) : ℂ)) := by
      rw [hθeq]
      exact Measurable.ite
        (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
        measurable_const measurable_const
    exact (hθ.mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hθ : ‖heaviside (-σ * t)‖ ≤ 1 := by
      rw [heaviside_def]; split_ifs <;> norm_num
    have hre :
        (-Complex.I * (A : ℂ) * (t : ℂ) - (ε : ℂ) * ((|t| : ℝ) : ℂ)).re = -ε * |t| := by
      simp [Complex.mul_re]
    rw [hre]
    calc ‖heaviside (-σ * t)‖ * Real.exp (-ε * |t|)
        ≤ 1 * Real.exp (-ε * |t|) := mul_le_mul_of_nonneg_right hθ (Real.exp_pos _).le
      _ = Real.exp (-ε * |t|) := one_mul _

private lemma exp_propDenomPerm_eq {m : ℕ} (K : HEFTKinematics (m + 1)) (ε : ℝ)
    (ρ : Equiv.Perm (Fin (m + 1))) (Δ : Fin m → ℝ) :
    (∏ r : Fin m,
        Complex.exp (-Complex.I * (propDenomPerm K ρ (r.1 + 1) : ℂ) *
            ((permDiffLinearEquiv m ρ Δ r : ℝ) : ℂ) -
          (ε : ℂ) * ((|permDiffLinearEquiv m ρ Δ r| : ℝ) : ℂ))) =
      Complex.exp
        (Complex.I *
          (∑ i : Fin (m + 1), (K.kinInvD i : ℂ) * (liftDiffCoords m Δ i : ℂ) +
            (orderedPhase K.kinInvC ρ (liftDiffCoords m Δ) : ℂ)) -
          (ε : ℂ) * ∑ r : Fin m,
            ((|liftDiffCoords m Δ (ρ r.castSucc) -
                liftDiffCoords m Δ (ρ r.succ)| : ℝ) : ℂ)) := by
  have hu' (r : Fin m) : permDiffLinearEquiv m ρ Δ r =
      liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ) :=
    permDiffMatrix_mulVec_apply m ρ Δ r
  simp_rw [hu', ← Complex.exp_sum]
  congr 1
  have hA : ∀ r : Fin m, -propDenomPerm K ρ (r.1 + 1) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < r.1 + 1),
          K.kinInvD (ρ i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < r.1 + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ r.1 + 1 ≤ (j : ℕ)),
          K.kinInvC (ρ i) (ρ j) := fun r ↦ by rw [propDenomPerm_eq]; ring
  have hreal : (∑ r : Fin m, (-propDenomPerm K ρ (r.1 + 1)) *
      (liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ))) =
      ∑ i : Fin (m + 1), K.kinInvD i * liftDiffCoords m Δ i +
        orderedPhase K.kinInvC ρ (liftDiffCoords m Δ) := by
    simp_rw [hA, add_mul, Finset.sum_add_distrib, sum_prefixKinInvD_mul_diff,
      sum_prefixKinInvC_mul_diff]
  have hrealC := congr_arg Complex.ofReal hreal
  push_cast at hrealC
  simp_rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  have h1 : (∑ r : Fin m, -Complex.I * (propDenomPerm K ρ (r.1 + 1) : ℂ) *
      ((liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ) : ℝ) : ℂ)) =
      Complex.I * ∑ r : Fin m, (-(propDenomPerm K ρ (r.1 + 1) : ℂ) *
        ((liftDiffCoords m Δ (ρ r.castSucc) -
          liftDiffCoords m Δ (ρ r.succ) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h1, ← hrealC]; simp

/-- Schwinger proper-time integral representation of a single ordered diagram `propDiagramTerm`
after the unimodular coordinate change `abs_det_diffCoord_perm_conj` onto the common proper-time
differences `Δ : Fin m → ℝ`. -/
theorem propDiagramTerm_eq_integral {m : ℕ} (K : HEFTKinematics (m + 1)) (lam : ℝ) {ε : ℝ}
    (hε : 0 < ε) (ρ : Equiv.Perm (Fin (m + 1))) (σ : Fin m → Bool) :
    propDiagramTerm K lam ε ρ σ =
      (Complex.I * (lam : ℂ)) ^ (m + 1) * (∏ r : Fin m, (causalSign (σ r) : ℂ)) *
        ∫ Δ : Fin m → ℝ,
          (∏ r : Fin m,
            (heaviside (-causalSign (σ r) *
              (liftDiffCoords m Δ (ρ r.castSucc) -
                liftDiffCoords m Δ (ρ r.succ))) : ℂ)) *
            Complex.exp
              (Complex.I *
                (∑ i : Fin (m + 1), (K.kinInvD i : ℂ) * (liftDiffCoords m Δ i : ℂ) +
                  (orderedPhase K.kinInvC ρ (liftDiffCoords m Δ) : ℂ)) -
                (ε : ℂ) * ∑ r : Fin m,
                  ((|liftDiffCoords m Δ (ρ r.castSucc) -
                      liftDiffCoords m Δ (ρ r.succ)| : ℝ) : ℂ)) := by
  let A (r : Fin m) : ℝ := propDenomPerm K ρ (r.1 + 1)
  have h1 : (∏ r : Fin m,
      Complex.I / ((A r : ℂ) + Complex.I * (causalSign (σ r) : ℂ) * (ε : ℂ))) =
      (∏ r : Fin m, (causalSign (σ r) : ℂ)) *
        ∏ r : Fin m, ∫ u : ℝ,
          (heaviside (-causalSign (σ r) * u) : ℂ) *
            Complex.exp
              (-Complex.I * (A r : ℂ) * (u : ℂ) - (ε : ℂ) * ((|u| : ℝ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦
      (schwingerZeroInt hε (A r) (causalSign (σ r))
        (causalSign_eq_one_or_neg_one _)).symm
  have hprod_int : (∏ r : Fin m, ∫ u : ℝ,
      (heaviside (-causalSign (σ r) * u) : ℂ) *
        Complex.exp (-Complex.I * (A r : ℂ) * (u : ℂ) - (ε : ℂ) * ((|u| : ℝ) : ℂ))) =
      ∫ u : Fin m → ℝ, ∏ r : Fin m,
        ((heaviside (-causalSign (σ r) * u r) : ℂ) *
          Complex.exp (-Complex.I * (A r : ℂ) * (u r : ℂ) -
            (ε : ℂ) * ((|u r| : ℝ) : ℂ))) :=
    (MeasureTheory.integral_fintype_prod_volume_eq_prod (fun (r : Fin m) (u : ℝ) ↦
      (heaviside (-causalSign (σ r) * u) : ℂ) *
        Complex.exp (-Complex.I * (A r : ℂ) * (u : ℂ) -
          (ε : ℂ) * ((|u| : ℝ) : ℂ)))).symm
  have heMeas_mp : MeasurePreserving (permDiffMeasEquiv m ρ) volume volume :=
    measurePreserving_permDiffMeasEquiv m ρ
  have hcomp := heMeas_mp.integral_comp'
    (fun u : Fin m → ℝ ↦ ∏ r : Fin m,
      ((heaviside (-causalSign (σ r) * u r) : ℂ) *
        Complex.exp (-Complex.I * (A r : ℂ) * (u r : ℂ) -
          (ε : ℂ) * ((|u r| : ℝ) : ℂ))))
  rw [propDiagramTerm_def, h1, hprod_int, ← hcomp, mul_assoc]
  congr 1; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun Δ ↦ ?_)
  have hu' (r : Fin m) : permDiffLinearEquiv m ρ Δ r =
      liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ) :=
    permDiffMatrix_mulVec_apply m ρ Δ r
  dsimp only [Function.comp_apply]
  simp_rw [permDiffMeasEquiv_apply]
  rw [Finset.prod_mul_distrib, exp_propDenomPerm_eq K ε ρ Δ]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ by rw [hu']

private noncomputable def propDiagramTermInt {m : ℕ} (K : HEFTKinematics (m + 1)) (ε : ℝ)
    (ρ : Equiv.Perm (Fin (m + 1))) (σ : Fin m → Bool) (Δ : Fin m → ℝ) : ℂ :=
  (chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
    (∏ r : Fin m, (causalSign (σ r) : ℂ)) *
    (∏ r : Fin m,
      (heaviside (-causalSign (σ r) *
        (liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ))) : ℂ)) *
    Complex.exp
      (Complex.I *
        (∑ i : Fin (m + 1), (K.kinInvD i : ℂ) * (liftDiffCoords m Δ i : ℂ) +
          (orderedPhase K.kinInvC ρ (liftDiffCoords m Δ) : ℂ)) -
        (ε : ℂ) * ∑ r : Fin m,
          ((|liftDiffCoords m Δ (ρ r.castSucc) -
              liftDiffCoords m Δ (ρ r.succ)| : ℝ) : ℂ))

private lemma integrable_propDiagramTermInt {m : ℕ} (K : HEFTKinematics (m + 1)) {ε : ℝ}
    (hε : 0 < ε) (ρ : Equiv.Perm (Fin (m + 1))) (σ : Fin m → Bool) :
    Integrable (propDiagramTermInt K ε ρ σ) := by
  have hint_u : Integrable (fun u : Fin m → ℝ ↦ ∏ r : Fin m,
      ((heaviside (-causalSign (σ r) * u r) : ℂ) *
        Complex.exp (-Complex.I * (propDenomPerm K ρ (r.1 + 1) : ℂ) * (u r : ℂ) -
          (ε : ℂ) * ((|u r| : ℝ) : ℂ)))) := by
    rw [MeasureTheory.volume_pi]
    exact @MeasureTheory.Integrable.fintype_prod ℂ (Fin m) _ _ ℝ _ _
      (fun _ ↦ MeasureTheory.volume) _ fun r ↦
      integrable_schwingerZero hε (propDenomPerm K ρ (r.1 + 1)) (causalSign (σ r))
  have hcomp := (measurePreserving_permDiffLinearEquiv m ρ).integrable_comp_of_integrable hint_u
  have hconst := hcomp.const_mul
    ((chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
      ∏ r : Fin m, (causalSign (σ r) : ℂ))
  refine hconst.congr (Filter.Eventually.of_forall fun Δ ↦ ?_)
  have hu' (r : Fin m) : permDiffLinearEquiv m ρ Δ r =
      liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ) :=
    permDiffMatrix_mulVec_apply m ρ Δ r
  dsimp only [Function.comp_apply, propDiagramTermInt]
  rw [Finset.prod_mul_distrib, exp_propDenomPerm_eq K ε ρ Δ]
  simp_rw [hu']
  ring

/-- Factorization of the `(n + 2)`-point Magnus Compton amplitude into the common Schwinger
proper-time integral over `Δ : Fin m → ℝ` weighted by `dressedThetaN`
(`eq:NMatrixElemSchwinger`). -/
theorem magnusComptonAmplitude_eq_integral {m : ℕ} (K : HEFTKinematics (m + 1)) (lam : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    magnusComptonAmplitude K lam ε =
      (Complex.I * (lam : ℂ)) ^ (m + 1) *
        ∫ Δ : Fin m → ℝ,
          ∑ ρ : Equiv.Perm (Fin (m + 1)),
            (dressedThetaN ρ (liftDiffCoords m Δ) : ℂ) *
              Complex.exp
                (Complex.I *
                  (∑ i : Fin (m + 1), (K.kinInvD i : ℂ) * (liftDiffCoords m Δ i : ℂ) +
                    (orderedPhase K.kinInvC ρ (liftDiffCoords m Δ) : ℂ)) -
                  (ε : ℂ) * ∑ r : Fin m,
                    ((|liftDiffCoords m Δ (ρ r.castSucc) -
                        liftDiffCoords m Δ (ρ r.succ)| : ℝ) : ℂ)) := by
  have hterm (ρ : Equiv.Perm (Fin (m + 1))) (σ : Fin m → Bool) :
      (chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
          propDiagramTerm K lam ε ρ σ =
        (Complex.I * (lam : ℂ)) ^ (m + 1) * ∫ Δ : Fin m → ℝ, propDiagramTermInt K ε ρ σ Δ := by
    rw [propDiagramTerm_eq_integral K lam hε ρ σ, ← mul_assoc, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Δ ↦ ?_)
    dsimp only [propDiagramTermInt]
    ring
  have hsum_term : (∑ ρ : Equiv.Perm (Fin (m + 1)), ∑ σ : Fin m → Bool,
      (chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
        propDiagramTerm K lam ε ρ σ) =
      (Complex.I * (lam : ℂ)) ^ (m + 1) *
        ∑ ρ : Equiv.Perm (Fin (m + 1)), ∑ σ : Fin m → Bool,
          ∫ Δ : Fin m → ℝ, propDiagramTermInt K ε ρ σ Δ := by
    simp_rw [hterm, ← Finset.mul_sum]
  rw [magnusComptonAmplitude_def, hsum_term]
  congr 1
  have hint_σ (ρ : Equiv.Perm (Fin (m + 1))) :
      Integrable (fun Δ : Fin m → ℝ ↦ ∑ σ : Fin m → Bool, propDiagramTermInt K ε ρ σ Δ) :=
    MeasureTheory.integrable_finsetSum _ fun σ _ ↦ integrable_propDiagramTermInt K hε ρ σ
  have hsum_σ (ρ : Equiv.Perm (Fin (m + 1))) :
      (∑ σ : Fin m → Bool, ∫ Δ : Fin m → ℝ, propDiagramTermInt K ε ρ σ Δ) =
        ∫ Δ : Fin m → ℝ, ∑ σ : Fin m → Bool, propDiagramTermInt K ε ρ σ Δ :=
    (MeasureTheory.integral_finsetSum _ fun σ _ ↦ integrable_propDiagramTermInt K hε ρ σ).symm
  simp_rw [hsum_σ]
  rw [← MeasureTheory.integral_finsetSum _ fun ρ _ ↦ hint_σ ρ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Δ ↦ ?_)
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hdt : (dressedThetaN ρ (liftDiffCoords m Δ) : ℂ) =
      ∑ σ : Fin m → Bool,
        (∏ r : Fin m, (causalSign (σ r) : ℂ)) *
          (chainMuruaN (m + 1) (Finset.univ.filter fun j ↦ σ j = true).card : ℂ) *
          ∏ r : Fin m,
            (heaviside (-causalSign (σ r) *
              (liftDiffCoords m Δ (ρ r.castSucc) - liftDiffCoords m Δ (ρ r.succ))) : ℂ) := by
    have h0 := congr_arg Complex.ofReal (dressedThetaN_eq_causal_sum ρ (liftDiffCoords m Δ))
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod] at h0
    exact h0
  rw [hdt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only [propDiagramTermInt]
  ring

/-- Integrand-level factorization extracting `exp(i ∑ D_i τ_i) * X_n(c; τ)`
(`eq:NExpressionQFT`). -/
theorem magnusIntegrand_factorization {n : ℕ} (K : HEFTKinematics n) (τ : Fin n → ℝ) :
    (∑ ρ : Equiv.Perm (Fin n),
      (dressedThetaN ρ τ : ℂ) *
        Complex.exp
          (Complex.I *
            (∑ i : Fin n, (K.kinInvD i : ℂ) * (τ i : ℂ) +
              (orderedPhase K.kinInvC ρ τ : ℂ)))) =
      Complex.exp (Complex.I * ∑ i : Fin n, (K.kinInvD i : ℂ) * (τ i : ℂ)) *
        magnusIntegrandX K.kinInvC τ := by
  rw [magnusIntegrandX_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ by rw [mul_add, Complex.exp_add]; ring

/-! ### Section 3.2 parity cancellations -/

/-- Parity cancellation for the `m`-th order soft-phase coefficient (`Sec 3.2`):
whenever `1 ≤ n` and `Even (m + n)`, `∑_{ρ ∈ S_n} Θ_ρ^M(τ) φ_ρ(τ)^m = 0`. -/
theorem magnusIntegrandCoeff_eq_zero_of_even {n m : ℕ} (hn : 1 ≤ n) (heven : Even (m + n))
    {c : Fin n → Fin n → ℝ} (hc : ∀ i j, c i j = c j i) (τ : Fin n → ℝ) :
    ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * (orderedPhase c ρ τ) ^ m = 0 := by
  have hodd : Odd (n - 1 + m) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hinv : (∑ ρ : Equiv.Perm (Fin n),
      dressedThetaN (ρ * Fin.revPerm) τ * (orderedPhase c (ρ * Fin.revPerm) τ) ^ m) =
      ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * (orderedPhase c ρ τ) ^ m :=
    Equiv.sum_comp (Equiv.mulRight Fin.revPerm)
      (fun ρ ↦ dressedThetaN ρ τ * (orderedPhase c ρ τ) ^ m)
  have hneg : (∑ ρ : Equiv.Perm (Fin n),
      dressedThetaN (ρ * Fin.revPerm) τ * (orderedPhase c (ρ * Fin.revPerm) τ) ^ m) =
      -(∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * (orderedPhase c ρ τ) ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [dressedThetaN_mul_revPerm, orderedPhase_mul_revPerm hc,
      neg_pow (orderedPhase c ρ τ) m]
    calc (-1 : ℝ) ^ (n - 1) * dressedThetaN ρ τ * ((-1 : ℝ) ^ m * orderedPhase c ρ τ ^ m)
        = (-1 : ℝ) ^ (n - 1 + m) * (dressedThetaN ρ τ * orderedPhase c ρ τ ^ m) := by
          rw [pow_add]; ring
      _ = -(dressedThetaN ρ τ * orderedPhase c ρ τ ^ m) := by rw [hodd.neg_one_pow]; ring
  linarith

/-- Parity cancellation for the real multigraph sign sum whenever `Even (G.edgeCount + n)`. -/
theorem magnusGraphSum_eq_zero_of_even_add {n : ℕ} (hn : 1 ≤ n) (G : UndirectedMultigraph n)
    (heven : Even (G.edgeCount + n)) (τ : Fin n → ℝ) :
    magnusGraphSum G τ = 0 := by
  rcases n with _ | k
  · omega
  · have hodd : Odd (k + G.edgeCount) := by rcases heven with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    have hinv : (∑ ρ : Equiv.Perm (Fin (k + 1)),
        dressedThetaN (ρ * Fin.revPerm) τ *
          ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
            orderSign (ρ * Fin.revPerm) i j ^ G.mult i j) =
        magnusGraphSum G τ := by
      rw [magnusGraphSum_def]
      exact Equiv.sum_comp (Equiv.mulRight Fin.revPerm) fun ρ ↦
        dressedThetaN ρ τ *
          ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
            orderSign ρ i j ^ G.mult i j
    have hneg : (∑ ρ : Equiv.Perm (Fin (k + 1)),
        dressedThetaN (ρ * Fin.revPerm) τ *
          ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
            orderSign (ρ * Fin.revPerm) i j ^ G.mult i j) =
        -magnusGraphSum G τ := by
      rw [magnusGraphSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hsgn : (∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
            orderSign (ρ * Fin.revPerm) i j ^ G.mult i j) =
          (-1 : ℝ) ^ G.edgeCount *
            ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
              orderSign ρ i j ^ G.mult i j := by
        have h1 : (∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
              orderSign (ρ * Fin.revPerm) i j ^ G.mult i j) =
            ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
              ((-1 : ℝ) ^ G.mult i j * orderSign ρ i j ^ G.mult i j) := by
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
          rw [orderSign_mul_revPerm ρ (Finset.mem_filter.mp hj).2.ne, ← neg_one_mul,
            mul_pow]
        rw [h1]
        simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [← UndirectedMultigraph.edgeCount_def]
      rw [dressedThetaN_mul_revPerm, Nat.add_sub_cancel, hsgn]
      set P := ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.filter (i < ·),
        orderSign ρ i j ^ G.mult i j
      calc (-1 : ℝ) ^ k * dressedThetaN ρ τ * ((-1 : ℝ) ^ G.edgeCount * P)
          = (-1 : ℝ) ^ (k + G.edgeCount) * (dressedThetaN ρ τ * P) := by rw [pow_add]; ring
        _ = -(dressedThetaN ρ τ * P) := by rw [hodd.neg_one_pow]; ring
    linarith

/-- Parity cancellation for the multigraph coefficient `X_n(ĝ; τ)` whenever `1 ≤ n` and
`Even (G.edgeCount + n)` (`Sec 3.2`). -/
theorem magnusGraphCoeff_eq_zero_of_even_add {n : ℕ} (hn : 1 ≤ n) (G : UndirectedMultigraph n)
    (heven : Even (G.edgeCount + n)) (τ : Fin n → ℝ) :
    magnusGraphCoeff G τ = 0 :=
  (magnusGraphCoeff_eq_zero_iff G τ).mpr (magnusGraphSum_eq_zero_of_even_add hn G heven τ)

end Papers.arxiv_2609_40291

