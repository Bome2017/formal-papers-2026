module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.Defs

/-!
# Blockwise Shor–Laflamme Weight Enumerators

This module formalizes Section IV-A (*Blockwise SL weight enumerators*) of
`arXiv:2608.10922v1` under standard Lean axioms, together with the subset Weyl–Heisenberg
completeness identity used in the blockwise unitary and MacWilliams theory.

## Main definitions

* `Papers.arxiv_2608_10922.slWeightEnumeratorSupportA`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorSupportB`: support-refined Shor–Laflamme weight
  enumerators $A_T^{\mathrm{SL}}(M_1, M_2)$ and $B_T^{\mathrm{SL}}(M_1, M_2)$.
* `Papers.arxiv_2608_10922.slWeightEnumeratorComplexA`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorComplexB`: two-operator blockwise Shor–Laflamme
  weight enumerators $A_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2)$ and
  $B_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2)$.
* `Papers.arxiv_2608_10922.slWeightEnumeratorA`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorB`: real-valued blockwise Shor–Laflamme weight
  enumerators $A_{\boldsymbol{i}}^{\mathrm{SL}}$ and $B_{\boldsymbol{i}}^{\mathrm{SL}}$ of a
  code projector $P$.
* `Papers.arxiv_2608_10922.globalSLWeightEnumeratorA`,
  `Papers.arxiv_2608_10922.globalSLWeightEnumeratorB`: standard global weight-$w$
  Shor–Laflamme weight enumerators $A_w^{\mathrm{SL}}$ and $B_w^{\mathrm{SL}}$.

## Main theorems

* `Papers.arxiv_2608_10922.sum_errorBasisOp_subset_mul_conjTranspose_apply`: subset
  Weyl–Heisenberg depolarization / swap completeness identity.
* `Papers.arxiv_2608_10922.slWeightEnumeratorA_nonneg`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorA_le_mul_slWeightEnumeratorB`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorA_zero`,
  `Papers.arxiv_2608_10922.slWeightEnumeratorB_zero`: Theorem 2(1).
* `Papers.arxiv_2608_10922.slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_iff`: exact
  detectability characterization for equality
  $A_{\boldsymbol{i}}^{\mathrm{SL}} = K B_{\boldsymbol{i}}^{\mathrm{SL}}$.
* `Papers.arxiv_2608_10922.sum_slWeightEnumeratorA_eq_global`,
  `Papers.arxiv_2608_10922.sum_slWeightEnumeratorB_eq_global`: recovery of the standard
  global weight-$w$ Shor–Laflamme enumerators by summing over blockwise profiles with
  $\sum_\ell i_\ell = w$.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset Matrix

/-! ### 1. Single-qudit and subset Weyl–Heisenberg completeness -/

/-- Sum of roots of unity $\sum_{v \in \mathbb{Z}_q} \omega^{w v} = q\, \delta_{w, 0}$. -/
theorem sum_rootOfUnity_mul {q : ℕ} [NeZero q] (w : ZMod q) :
    (∑ v : ZMod q, WeylHeisenberg.rootOfUnity (w * v)) =
      if w = 0 then (q : ℂ) else 0 := by
  have htr := Matrix.trace_weylHeisenberg (0 : ZMod q) w
  have hdiag : (Matrix.weylHeisenberg (0 : ZMod q) w).trace =
      ∑ v : ZMod q, WeylHeisenberg.rootOfUnity (w * v) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.weylHeisenberg_apply]
  rw [← hdiag, htr]
  simp

/-- Single-qudit Weyl–Heisenberg depolarization / swap completeness:
$\sum_{j \in \mathbb{Z}_q^2} (E_j)_{y_1, x_1} (E_j^\dagger)_{x_2, y_2}
= q\, \delta_{y_1, y_2}\, \delta_{x_1, x_2}$. -/
theorem sum_quditBasisOp_mul_conjTranspose_apply {q : ℕ} [NeZero q]
    (y₁ x₁ x₂ y₂ : ZMod q) :
    (∑ j : ZMod q × ZMod q, quditBasisOp j y₁ x₁ * (quditBasisOp j)ᴴ x₂ y₂) =
      if y₁ = y₂ ∧ x₁ = x₂ then (q : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [quditBasisOp_def, conjTranspose_apply, weylHeisenberg_apply]
  rw [sum_eq_single (y₁ - x₁)]
  · have hy₁ : y₁ = x₁ + (y₁ - x₁) := by ring
    simp only [eq_true hy₁, ↓reduceIte]
    by_cases hy : y₂ = x₂ + (y₁ - x₁)
    · simp only [eq_true hy, ↓reduceIte,
        WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add]
      have harg (v : ZMod q) : v * x₁ + -(v * x₂) = (x₁ - x₂) * v := by ring
      simp_rw [harg, sum_rootOfUnity_mul]
      by_cases hx : x₁ = x₂
      · subst hx
        have hy12 : y₁ = y₂ := by linear_combination -hy
        simp [hy12]
      · simp [hx, sub_ne_zero.mpr hx]
    · simp only [eq_false hy, ↓reduceIte, star_zero, mul_zero, sum_const_zero]
      have hnot : ¬(y₁ = y₂ ∧ x₁ = x₂) := by
        rintro ⟨rfl, rfl⟩
        exact hy (by ring)
      simp [eq_false hnot]
  · intro u _ hu
    have hne : y₁ ≠ x₁ + u := fun h ↦ hu (by linear_combination -h)
    simp [eq_false hne]
  · simp

/-- Entrywise product expansion of `errorBasisOp u σ τ` over `Fin s × Fin N`. -/
theorem errorBasisOp_apply {s N q : ℕ} [NeZero q]
    (u : Fin s → Fin N → ZMod q × ZMod q) (σ τ : BlockCfg s N q) :
    errorBasisOp u σ τ =
      ∏ p : Fin s × Fin N, quditBasisOp (u p.1 p.2) (σ p.1 p.2) (τ p.1 p.2) := by
  rw [errorBasisOp_def, piKronecker_apply]
  simp_rw [blockBasisOp_def, piKronecker_apply, Fintype.prod_prod_type]

/-- Entrywise product expansion of `(errorBasisOp u)ᴴ σ τ` over `Fin s × Fin N`. -/
theorem errorBasisOp_conjTranspose_apply {s N q : ℕ} [NeZero q]
    (u : Fin s → Fin N → ZMod q × ZMod q) (σ τ : BlockCfg s N q) :
    (errorBasisOp u)ᴴ σ τ =
      ∏ p : Fin s × Fin N, (quditBasisOp (u p.1 p.2))ᴴ (σ p.1 p.2) (τ p.1 p.2) := by
  simp only [conjTranspose_apply, errorBasisOp_apply, star_prod]

/-- Characterization of `p ∈ errorOpSupport u`. -/
@[simp]
theorem mem_errorOpSupport_iff {s N q : ℕ}
    (u : Fin s → Fin N → ZMod q × ZMod q) (p : Fin s × Fin N) :
    p ∈ errorOpSupport u ↔ u p.1 p.2 ≠ 0 := by
  simp [errorOpSupport_def]

/-- Characterization of `r ∈ blockOpSupport uℓ`. -/
@[simp]
theorem mem_blockOpSupport_iff {N q : ℕ}
    (uℓ : Fin N → ZMod q × ZMod q) (r : Fin N) :
    r ∈ blockOpSupport uℓ ↔ uℓ r ≠ 0 := by
  simp [blockOpSupport_def]

/-- Characterization of `errorOpSupport u ⊆ S`. -/
theorem errorOpSupport_subset_iff {s N q : ℕ}
    (u : Fin s → Fin N → ZMod q × ZMod q) (S : Finset (Fin s × Fin N)) :
    errorOpSupport u ⊆ S ↔ ∀ p : Fin s × Fin N, p ∉ S → u p.1 p.2 = 0 := by
  simp only [subset_iff, mem_errorOpSupport_iff]
  exact ⟨fun h p hp ↦ by_contra fun hne ↦ hp (h hne),
    fun h p hne ↦ by_contra fun hp ↦ hne (h p hp)⟩

/-- Subset Weyl–Heisenberg completeness: summing $(E_u)_{y_1, x_1} (E_u^\dagger)_{x_2, y_2}$
over all basis operators $E_u \in \mathcal{E}$ supported in $S \subseteq [s] \times [N]$ yields
$q^{|S|}$ when $(y_1, y_2)$ and $(x_1, x_2)$ agree on $S$ and $(y_1, x_1)$ and $(x_2, y_2)$
agree on $S^c$, and $0$ otherwise. -/
theorem sum_errorBasisOp_subset_mul_conjTranspose_apply {s N q : ℕ} [NeZero q]
    (S : Finset (Fin s × Fin N)) (y₁ x₁ x₂ y₂ : BlockCfg s N q) :
    (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
        errorBasisOp u y₁ x₁ * (errorBasisOp u)ᴴ x₂ y₂) =
      if (∀ p ∈ S, y₁ p.1 p.2 = y₂ p.1 p.2 ∧ x₁ p.1 p.2 = x₂ p.1 p.2) ∧
          (∀ p ∉ S, y₁ p.1 p.2 = x₁ p.1 p.2 ∧ x₂ p.1 p.2 = y₂ p.1 p.2) then
        (q : ℂ) ^ S.card
      else 0 := by
  let F (p : Fin s × Fin N) : Finset (ZMod q × ZMod q) := if p ∈ S then univ else {0}
  let g (p : Fin s × Fin N) (j : ZMod q × ZMod q) : ℂ :=
    quditBasisOp j (y₁ p.1 p.2) (x₁ p.1 p.2) * (quditBasisOp j)ᴴ (x₂ p.1 p.2) (y₂ p.1 p.2)
  have hcur :
      (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
          errorBasisOp u y₁ x₁ * (errorBasisOp u)ᴴ x₂ y₂) =
        ∑ w ∈ Fintype.piFinset F, ∏ p : Fin s × Fin N, g p (w p) := by
    simp_rw [errorBasisOp_apply, errorBasisOp_conjTranspose_apply, ← prod_mul_distrib]
    refine sum_bij (fun u _ p ↦ u p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and, errorOpSupport_subset_iff] at hu
      rw [Fintype.mem_piFinset]
      intro p
      dsimp [F]
      by_cases hp : p ∈ S <;> simp [hp, hu p]
    · intro u₁ _ u₂ _ h
      exact funext fun ℓ ↦ funext fun r ↦ congrFun h (ℓ, r)
    · intro w hw
      refine ⟨fun ℓ r ↦ w (ℓ, r), ?_, rfl⟩
      rw [Fintype.mem_piFinset] at hw
      simp only [mem_filter, mem_univ, true_and, errorOpSupport_subset_iff]
      intro p hp
      have hwp := hw p
      dsimp [F] at hwp
      simpa [hp] using hwp
  rw [hcur, ← Finset.prod_univ_sum]
  have hfactor (p : Fin s × Fin N) :
      (∑ j ∈ F p, g p j) =
        if p ∈ S then
          (if y₁ p.1 p.2 = y₂ p.1 p.2 ∧ x₁ p.1 p.2 = x₂ p.1 p.2 then (q : ℂ) else 0)
        else
          (if y₁ p.1 p.2 = x₁ p.1 p.2 ∧ x₂ p.1 p.2 = y₂ p.1 p.2 then 1 else 0) := by
    dsimp [F, g]
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte]
      exact sum_quditBasisOp_mul_conjTranspose_apply (y₁ p.1 p.2) (x₁ p.1 p.2)
        (x₂ p.1 p.2) (y₂ p.1 p.2)
    · simp only [hp, ↓reduceIte, sum_singleton, quditBasisOp_zero, Matrix.one_apply]
      by_cases h1 : y₁ p.1 p.2 = x₁ p.1 p.2 <;> by_cases h2 : x₂ p.1 p.2 = y₂ p.1 p.2 <;>
        simp [h1, h2, eq_comm]
  simp_rw [hfactor]
  by_cases hcond :
      (∀ p ∈ S, y₁ p.1 p.2 = y₂ p.1 p.2 ∧ x₁ p.1 p.2 = x₂ p.1 p.2) ∧
        (∀ p ∉ S, y₁ p.1 p.2 = x₁ p.1 p.2 ∧ x₂ p.1 p.2 = y₂ p.1 p.2)
  · simp only [eq_true hcond, ↓reduceIte]
    rw [← prod_subset (subset_univ S)]
    · have hS :
          (∏ p ∈ S,
              if p ∈ S then
                if y₁ p.1 p.2 = y₂ p.1 p.2 ∧ x₁ p.1 p.2 = x₂ p.1 p.2 then (q : ℂ) else 0
              else
                if y₁ p.1 p.2 = x₁ p.1 p.2 ∧ x₂ p.1 p.2 = y₂ p.1 p.2 then 1 else 0) =
            ∏ _p ∈ S, (q : ℂ) :=
        prod_congr rfl fun p hp ↦ by simp [hp, eq_true (hcond.1 p hp)]
      rw [hS, prod_const]
    · intro p _ hp
      simp [hp, eq_true (hcond.2 p hp)]
  · simp only [eq_false hcond, ↓reduceIte]
    rw [not_and_or] at hcond
    rcases hcond with hS | hSc
    · push Not at hS
      rcases hS with ⟨p, hpS, hpne⟩
      refine prod_eq_zero (mem_univ p) ?_
      have hnot : ¬(y₁ p.1 p.2 = y₂ p.1 p.2 ∧ x₁ p.1 p.2 = x₂ p.1 p.2) :=
        fun h ↦ hpne h.1 h.2
      simp [hpS, eq_false hnot]
    · push Not at hSc
      rcases hSc with ⟨p, hpS, hpne⟩
      refine prod_eq_zero (mem_univ p) ?_
      have hnot : ¬(y₁ p.1 p.2 = x₁ p.1 p.2 ∧ x₂ p.1 p.2 = y₂ p.1 p.2) :=
        fun h ↦ hpne h.1 h.2
      simp [hpS, eq_false hnot]

/-! ### 2. Blockwise Shor–Laflamme weight enumerators -/

/-- Support-refined SL weight enumerator $A_T^{\mathrm{SL}}(M_1, M_2) :=
\sum_{\mathrm{supp}(E) = T} \mathrm{Tr}(E M_1) \mathrm{Tr}(E^\dagger M_2)$. -/
def slWeightEnumeratorSupportA {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (T : Finset (Fin s × Fin N)) : ℂ :=
  ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u = T),
    (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace

/-- Definitional expansion of `slWeightEnumeratorSupportA`. -/
theorem slWeightEnumeratorSupportA_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (T : Finset (Fin s × Fin N)) :
    slWeightEnumeratorSupportA M₁ M₂ T =
      ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u = T),
        (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace := by rfl

/-- Support-refined SL weight enumerator $B_T^{\mathrm{SL}}(M_1, M_2) :=
\sum_{\mathrm{supp}(E) = T} \mathrm{Tr}(E M_1 E^\dagger M_2)$. -/
def slWeightEnumeratorSupportB {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (T : Finset (Fin s × Fin N)) : ℂ :=
  ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u = T),
    (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace

/-- Definitional expansion of `slWeightEnumeratorSupportB`. -/
theorem slWeightEnumeratorSupportB_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (T : Finset (Fin s × Fin N)) :
    slWeightEnumeratorSupportB M₁ M₂ T =
      ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u = T),
        (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace := by rfl

/-- Complex two-operator blockwise SL weight enumerator
$A_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2)$. -/
def slWeightEnumeratorComplexA {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℂ :=
  ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = i),
    (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace

/-- Definitional expansion of `slWeightEnumeratorComplexA`. -/
theorem slWeightEnumeratorComplexA_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorComplexA M₁ M₂ i =
      ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = i),
        (errorBasisOp u * M₁).trace * ((errorBasisOp u)ᴴ * M₂).trace := by rfl

/-- Complex two-operator blockwise SL weight enumerator
$B_{\boldsymbol{i}}^{\mathrm{SL}}(M_1, M_2)$. -/
def slWeightEnumeratorComplexB {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℂ :=
  ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = i),
    (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace

/-- Definitional expansion of `slWeightEnumeratorComplexB`. -/
theorem slWeightEnumeratorComplexB_def {s N q : ℕ} [NeZero q]
    (M₁ M₂ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorComplexB M₁ M₂ i =
      ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = i),
        (errorBasisOp u * M₁ * (errorBasisOp u)ᴴ * M₂).trace := by rfl

/-- Real-valued blockwise SL weight enumerator $A_{\boldsymbol{i}}^{\mathrm{SL}} =
A_{\boldsymbol{i}}^{\mathrm{SL}}(P, P)$ of a code projector $P$. -/
def slWeightEnumeratorA {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℝ :=
  (slWeightEnumeratorComplexA P P i).re

/-- Definitional expansion of `slWeightEnumeratorA`. -/
theorem slWeightEnumeratorA_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorA P i = (slWeightEnumeratorComplexA P P i).re := by rfl

/-- Real-valued blockwise SL weight enumerator $B_{\boldsymbol{i}}^{\mathrm{SL}} =
B_{\boldsymbol{i}}^{\mathrm{SL}}(P, P)$ of a code projector $P$. -/
def slWeightEnumeratorB {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) : ℝ :=
  (slWeightEnumeratorComplexB P P i).re

/-- Definitional expansion of `slWeightEnumeratorB`. -/
theorem slWeightEnumeratorB_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorB P i = (slWeightEnumeratorComplexB P P i).re := by rfl

/-- For Hermitian $P$, $\mathrm{Tr}(E^\dagger P) = \overline{\mathrm{Tr}(E P)}$. -/
theorem trace_conjTranspose_mul_of_isHermitian {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℂ} (hPHerm : P.IsHermitian) (E : Matrix Ω Ω ℂ) :
    (Eᴴ * P).trace = star (E * P).trace := by
  calc (Eᴴ * P).trace = (Eᴴ * Pᴴ).trace := by rw [hPHerm.eq]
    _ = ((P * E)ᴴ).trace := by rw [conjTranspose_mul]
    _ = star (E * P).trace := by rw [trace_conjTranspose, trace_mul_comm]

/-- For Hermitian $P$, $\mathrm{Tr}(E P) \mathrm{Tr}(E^\dagger P) =
\mathrm{normSq}(\mathrm{Tr}(E P))$ is a nonnegative real number. -/
theorem trace_mul_mul_trace_conjTranspose_mul {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℂ} (hPHerm : P.IsHermitian) (E : Matrix Ω Ω ℂ) :
    (E * P).trace * (Eᴴ * P).trace = (Complex.normSq (E * P).trace : ℂ) := by
  rw [trace_conjTranspose_mul_of_isHermitian hPHerm, RCLike.star_def, Complex.mul_conj]

/-- For a Hermitian idempotent $P$, $\mathrm{Tr}(E P E^\dagger P) =
\mathrm{Tr}((P E P)^\dagger (P E P))$. -/
theorem trace_mul_conjTranspose_mul_eq_trace_conjTranspose_mul_self {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℂ} (hPHerm : P.IsHermitian) (hPidem : P * P = P) (E : Matrix Ω Ω ℂ) :
    (E * P * Eᴴ * P).trace = ((P * E * P)ᴴ * (P * E * P)).trace := by
  have h1 : (P * E * P)ᴴ * (P * E * P) = (P * Eᴴ) * (P * E * P) := by
    rw [conjTranspose_mul, conjTranspose_mul, hPHerm.eq]
    calc P * (Eᴴ * P) * (P * E * P) = P * Eᴴ * (P * P) * E * P := by
          simp only [Matrix.mul_assoc]
      _ = (P * Eᴴ) * (P * E * P) := by
          rw [hPidem]
          simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_comm (P * Eᴴ) (P * E * P)]
  have h2 : P * E * P * (P * Eᴴ) = P * (E * P * Eᴴ) := by
    calc P * E * P * (P * Eᴴ) = P * E * (P * P) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = P * (E * P * Eᴴ) := by
          rw [hPidem]
          simp only [Matrix.mul_assoc]
  rw [h2, trace_mul_comm P (E * P * Eᴴ)]

/-- For any matrix $X$, $\mathrm{Tr}(X^\dagger X) = \sum_{a, b} \mathrm{normSq}(X_{a, b})$. -/
theorem trace_conjTranspose_mul_self_eq_sum_normSq {Ω : Type*} [Fintype Ω]
    (X : Matrix Ω Ω ℂ) :
    (Xᴴ * X).trace = (∑ a : Ω, ∑ b : Ω, Complex.normSq (X b a) : ℝ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
  push_cast
  rfl

/-- `((Xᴴ * X).trace).re` is nonnegative. -/
theorem trace_conjTranspose_mul_self_re_nonneg {Ω : Type*} [Fintype Ω] (X : Matrix Ω Ω ℂ) :
    0 ≤ (Xᴴ * X).trace.re := by
  rw [trace_conjTranspose_mul_self_eq_sum_normSq, Complex.ofReal_re]
  exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ Complex.normSq_nonneg (X b a)

/-- `((Xᴴ * X).trace).re = 0` iff `X = 0`. -/
theorem trace_conjTranspose_mul_self_re_eq_zero_iff {Ω : Type*} [Fintype Ω] (X : Matrix Ω Ω ℂ) :
    (Xᴴ * X).trace.re = 0 ↔ X = 0 := by
  rw [trace_conjTranspose_mul_self_eq_sum_normSq, Complex.ofReal_re,
    sum_eq_zero_iff_of_nonneg (fun a _ ↦ sum_nonneg fun b _ ↦ Complex.normSq_nonneg _)]
  simp only [mem_univ, forall_true_left,
    sum_eq_zero_iff_of_nonneg (fun b _ ↦ Complex.normSq_nonneg _), Complex.normSq_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun b a ↦ h a b, fun h a b ↦ by simp [h]⟩

/-- For a Hermitian matrix $P$, `slWeightEnumeratorA P i` casts to
`slWeightEnumeratorComplexA P P i`. -/
theorem ofReal_slWeightEnumeratorA {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hPHerm : P.IsHermitian)
    (i : Fin s → Fin (N + 1)) :
    (slWeightEnumeratorA P i : ℂ) = slWeightEnumeratorComplexA P P i := by
  rw [slWeightEnumeratorA_def, slWeightEnumeratorComplexA_def]
  simp_rw [trace_mul_mul_trace_conjTranspose_mul hPHerm]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- For a Hermitian idempotent $P$, `slWeightEnumeratorB P i` casts to
`slWeightEnumeratorComplexB P P i`. -/
theorem ofReal_slWeightEnumeratorB {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hPHerm : P.IsHermitian) (hPidem : P * P = P) (i : Fin s → Fin (N + 1)) :
    (slWeightEnumeratorB P i : ℂ) = slWeightEnumeratorComplexB P P i := by
  rw [slWeightEnumeratorB_def, slWeightEnumeratorComplexB_def]
  simp_rw [trace_mul_conjTranspose_mul_eq_trace_conjTranspose_mul_self hPHerm hPidem,
    trace_conjTranspose_mul_self_eq_sum_normSq]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Fundamental Cauchy–Schwarz defect identity for a code projector $P$:
setting $W = K (P E P) - \mathrm{Tr}(E P) P$,
$\mathrm{Tr}(W^\dagger W) = K (K \mathrm{Tr}(E P E^\dagger P) -
\mathrm{Tr}(E P) \mathrm{Tr}(E^\dagger P))$. -/
theorem trace_defect_conjTranspose_mul_self {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℂ} {K : ℕ} (hP : IsCodeProjector P K) (E : Matrix Ω Ω ℂ) :
    (((K : ℂ) • (P * E * P) - (E * P).trace • P)ᴴ *
        ((K : ℂ) • (P * E * P) - (E * P).trace • P)).trace =
      (K : ℂ) * ((K : ℂ) * (E * P * Eᴴ * P).trace - (E * P).trace * (Eᴴ * P).trace) := by
  rw [isCodeProjector_def] at hP
  rcases hP with ⟨hPHerm, hPidem, hPtr⟩
  have hPEP_tr : (P * E * P).trace = (E * P).trace := by
    rw [trace_mul_cycle, hPidem, trace_mul_comm]
  have hPEdaggerP_tr : ((P * E * P)ᴴ).trace = (Eᴴ * P).trace := by
    rw [trace_conjTranspose, hPEP_tr, ← trace_conjTranspose_mul_of_isHermitian hPHerm]
  have hP_PEP : P * (P * E * P) = P * E * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPidem]
  have hPEdagger_P : (P * E * P)ᴴ * P = (P * E * P)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hPHerm.eq, Matrix.mul_assoc,
      Matrix.mul_assoc, hPidem]
  rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub]
  simp only [conjTranspose_smul, RCLike.star_def, Complex.conj_natCast, hPHerm.eq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_PEP, hPEdagger_P, hPidem,
    trace_sub, trace_smul, hPEP_tr, hPEdaggerP_tr, hPtr,
    ← trace_mul_conjTranspose_mul_eq_trace_conjTranspose_mul_self hPHerm hPidem E,
    ← trace_conjTranspose_mul_of_isHermitian hPHerm E, smul_eq_mul]
  ring

/-- Termwise Cauchy–Schwarz inequality for a code projector $P$ of dimension $K$:
$((\mathrm{Tr}(E P) \mathrm{Tr}(E^\dagger P)).\mathrm{re}) \le
K (\mathrm{Tr}(E P E^\dagger P)).\mathrm{re}$. -/
theorem term_sl_le_mul_term_sl {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℂ} {K : ℕ} (hP : IsCodeProjector P K) (E : Matrix Ω Ω ℂ) :
    ((E * P).trace * (Eᴴ * P).trace).re ≤ (K : ℝ) * (E * P * Eᴴ * P).trace.re := by
  by_cases hK : K = 0
  · subst hK
    have hP' := (isCodeProjector_def P 0).mp hP
    have hP0 : P = 0 := (trace_conjTranspose_mul_self_re_eq_zero_iff P).mp
      (by rw [hP'.1.eq, hP'.2.1, hP'.2.2]; simp)
    simp [hP0]
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hdef := congrArg Complex.re (trace_defect_conjTranspose_mul_self hP E)
    conv at hdef =>
      rhs
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re,
        Complex.re_ofReal_mul]
    have hnn :=
      trace_conjTranspose_mul_self_re_nonneg ((K : ℂ) • (P * E * P) - (E * P).trace • P)
    rw [hdef] at hnn
    linarith [nonneg_of_mul_nonneg_right hnn hKpos]

/-- Termwise Cauchy–Schwarz equality holds iff $E$ is detectable on $P$ (`IsDetectable P E`). -/
theorem term_sl_eq_mul_term_sl_iff_isDetectable {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℂ} {K : ℕ} (hP : IsCodeProjector P K) (E : Matrix Ω Ω ℂ) :
    (K : ℝ) * (E * P * Eᴴ * P).trace.re = ((E * P).trace * (Eᴴ * P).trace).re ↔
      IsDetectable P E := by
  by_cases hK : K = 0
  · subst hK
    have hP' := (isCodeProjector_def P 0).mp hP
    have hP0 : P = 0 := (trace_conjTranspose_mul_self_re_eq_zero_iff P).mp
      (by rw [hP'.1.eq, hP'.2.1, hP'.2.2]; simp)
    simp [hP0, isDetectable_def]
  · have hP' := (isCodeProjector_def P K).mp hP
    have hKne_R : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    have hKne_C : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    have hdef := congrArg Complex.re (trace_defect_conjTranspose_mul_self hP E)
    conv at hdef =>
      rhs
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re,
        Complex.re_ofReal_mul]
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left hKne_R, ← hdef,
      trace_conjTranspose_mul_self_re_eq_zero_iff, sub_eq_zero, isDetectable_def]
    refine ⟨fun h ↦ ⟨(K : ℂ)⁻¹ * (E * P).trace, ?_⟩, ?_⟩
    · calc P * E * P = (K : ℂ)⁻¹ • ((K : ℂ) • (P * E * P)) := by
            rw [smul_smul, inv_mul_cancel₀ hKne_C, one_smul]
        _ = ((K : ℂ)⁻¹ * (E * P).trace) • P := by rw [h, smul_smul]
    · rintro ⟨c, hc⟩
      have htr : (E * P).trace = c * (K : ℂ) := by
        rw [← trace_mul_comm, ← hP'.2.1, ← trace_mul_cycle, hc, trace_smul, hP'.2.2, smul_eq_mul]
      rw [hc, htr, smul_smul, mul_comm (K : ℂ) c]

/-- Theorem 2(1) (`\label{thm:LRCweight}`, nonnegativity of $A_{\boldsymbol{i}}^{\mathrm{SL}}$):
$A_{\boldsymbol{i}}^{\mathrm{SL}} \ge 0$ for all $\boldsymbol{i} \in \mathcal{I}_N^s$. -/
theorem slWeightEnumeratorA_nonneg {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hPHerm : P.IsHermitian)
    (i : Fin s → Fin (N + 1)) :
    0 ≤ slWeightEnumeratorA P i := by
  rw [slWeightEnumeratorA_def, slWeightEnumeratorComplexA_def]
  simp_rw [trace_mul_mul_trace_conjTranspose_mul hPHerm]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact sum_nonneg fun u _ ↦ Complex.normSq_nonneg _

/-- Theorem 2(1) (`\label{thm:LRCweight}`, Cauchy–Schwarz inequality
$K B_{\boldsymbol{i}}^{\mathrm{SL}} \ge A_{\boldsymbol{i}}^{\mathrm{SL}}$):
for every code projector $P$ of dimension $K$ and every $\boldsymbol{i} \in \mathcal{I}_N^s$,
$A_{\boldsymbol{i}}^{\mathrm{SL}} \le K\, B_{\boldsymbol{i}}^{\mathrm{SL}}$. -/
theorem slWeightEnumeratorA_le_mul_slWeightEnumeratorB {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorA P i ≤ (K : ℝ) * slWeightEnumeratorB P i := by
  rw [slWeightEnumeratorA_def, slWeightEnumeratorB_def, slWeightEnumeratorComplexA_def,
    slWeightEnumeratorComplexB_def, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact sum_le_sum fun u _ ↦ term_sl_le_mul_term_sl hP (errorBasisOp u)

/-- Theorem 2(1) (`\label{thm:LRCweight}`, $A_{\mathbf{0}}^{\mathrm{SL}} = K^2$). -/
theorem slWeightEnumeratorA_zero {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ} (hP : IsCodeProjector P K) :
    slWeightEnumeratorA P 0 = (K : ℝ) ^ 2 := by
  have hP' := (isCodeProjector_def P K).mp hP
  rw [slWeightEnumeratorA_def, slWeightEnumeratorComplexA_def]
  have hfilt :
      univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = 0) = {0} := by
    ext u
    simp
  rw [hfilt, sum_singleton, errorBasisOp_zero, Matrix.one_mul, conjTranspose_one,
    Matrix.one_mul, hP'.2.2, ← sq, ← Nat.cast_pow, Complex.natCast_re, Nat.cast_pow]

/-- Theorem 2(1) (`\label{thm:LRCweight}`, $B_{\mathbf{0}}^{\mathrm{SL}} = K$). -/
theorem slWeightEnumeratorB_zero {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} {K : ℕ} (hP : IsCodeProjector P K) :
    slWeightEnumeratorB P 0 = (K : ℝ) := by
  have hP' := (isCodeProjector_def P K).mp hP
  rw [slWeightEnumeratorB_def, slWeightEnumeratorComplexB_def]
  have hfilt :
      univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = 0) = {0} := by
    ext u
    simp
  rw [hfilt, sum_singleton, errorBasisOp_zero, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one, hP'.2.1, hP'.2.2, Complex.natCast_re]

/-- Exact detectability characterization for equality in Theorem 2(1):
$A_{\boldsymbol{i}}^{\mathrm{SL}} = K B_{\boldsymbol{i}}^{\mathrm{SL}}$ holds if and only if
every error basis operator of blockwise weight profile $\boldsymbol{i}$ is detectable on $P$. -/
theorem slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_iff {s N q K : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (i : Fin s → Fin (N + 1)) :
    slWeightEnumeratorA P i = (K : ℝ) * slWeightEnumeratorB P i ↔
      ∀ u : Fin s → Fin N → ZMod q × ZMod q,
        errorBlockWeight u = i → IsDetectable P (errorBasisOp u) := by
  rw [slWeightEnumeratorA_def, slWeightEnumeratorB_def, slWeightEnumeratorComplexA_def,
    slWeightEnumeratorComplexB_def, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_eq_sum_iff_of_le (fun u _ ↦ term_sl_le_mul_term_sl hP (errorBasisOp u))]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hmem : u ∈ univ.filter (fun u ↦ errorBlockWeight u = i) := by
      simp [hu]
    exact (term_sl_eq_mul_term_sl_iff_isDetectable hP (errorBasisOp u)).mp (h u hmem).symm
  · simp only [mem_filter, mem_univ, true_and] at hu
    exact ((term_sl_eq_mul_term_sl_iff_isDetectable hP (errorBasisOp u)).mpr (h u hu)).symm

/-! ### 3. Total-weight Shor–Laflamme enumerator recovery -/

/-- Standard global weight-$w$ Shor–Laflamme weight enumerator
$A_w^{\mathrm{SL}} = \sum_{\mathrm{wt}(E) = w} \mathrm{Tr}(E P) \mathrm{Tr}(E^\dagger P)$. -/
def globalSLWeightEnumeratorA {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) : ℝ :=
  (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorTotalWeight u = w),
    (errorBasisOp u * P).trace * ((errorBasisOp u)ᴴ * P).trace).re

/-- Definitional expansion of `globalSLWeightEnumeratorA`. -/
theorem globalSLWeightEnumeratorA_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    globalSLWeightEnumeratorA P w =
      (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorTotalWeight u = w),
        (errorBasisOp u * P).trace * ((errorBasisOp u)ᴴ * P).trace).re := by rfl

/-- Standard global weight-$w$ Shor–Laflamme weight enumerator
$B_w^{\mathrm{SL}} = \sum_{\mathrm{wt}(E) = w} \mathrm{Tr}(E P E^\dagger P)$. -/
def globalSLWeightEnumeratorB {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) : ℝ :=
  (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorTotalWeight u = w),
    (errorBasisOp u * P * (errorBasisOp u)ᴴ * P).trace).re

/-- Definitional expansion of `globalSLWeightEnumeratorB`. -/
theorem globalSLWeightEnumeratorB_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    globalSLWeightEnumeratorB P w =
      (∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorTotalWeight u = w),
        (errorBasisOp u * P * (errorBasisOp u)ᴴ * P).trace).re := by rfl

/-- Summing a function of error basis indices over all blockwise profiles with total weight $w$
recovers the sum over all error basis indices of global weight $w$. -/
private theorem sum_filter_errorBlockWeight_eq_sum_filter_errorTotalWeight
    {M : Type*} [AddCommMonoid M] {s N q : ℕ} [NeZero q]
    (f : (Fin s → Fin N → ZMod q × ZMod q) → M) (w : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ, (i ℓ).1) = w),
        ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorBlockWeight u = i),
          f u) =
      ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorTotalWeight u = w),
        f u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := errorBlockWeight)
    (t := univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ, (i ℓ).1) = w))]
  · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    rw [errorTotalWeight_def, ← hi]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← h, errorBlockWeight_coe]
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    simpa [errorBlockWeight_coe, errorTotalWeight_def] using hu

/-- Summing the blockwise SL weight enumerator $A_{\boldsymbol{i}}^{\mathrm{SL}}$ over all
blockwise profiles $\boldsymbol{i} \in \mathcal{I}_N^s$ with $\sum_\ell i_\ell = w$ recovers
the standard global weight-$w$ SL enumerator $A_w^{\mathrm{SL}}$. -/
theorem sum_slWeightEnumeratorA_eq_global {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ, (i ℓ).1) = w),
        slWeightEnumeratorA P i) =
      globalSLWeightEnumeratorA P w := by
  simp_rw [slWeightEnumeratorA_def, slWeightEnumeratorComplexA_def]
  rw [globalSLWeightEnumeratorA_def, ← Complex.re_sum]
  exact congrArg Complex.re (sum_filter_errorBlockWeight_eq_sum_filter_errorTotalWeight _ w)

/-- Summing the blockwise SL weight enumerator $B_{\boldsymbol{i}}^{\mathrm{SL}}$ over all
blockwise profiles $\boldsymbol{i} \in \mathcal{I}_N^s$ with $\sum_\ell i_\ell = w$ recovers
the standard global weight-$w$ SL enumerator $B_w^{\mathrm{SL}}$. -/
theorem sum_slWeightEnumeratorB_eq_global {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (w : ℕ) :
    (∑ i ∈ univ.filter (fun i : Fin s → Fin (N + 1) ↦ (∑ ℓ, (i ℓ).1) = w),
        slWeightEnumeratorB P i) =
      globalSLWeightEnumeratorB P w := by
  simp_rw [slWeightEnumeratorB_def, slWeightEnumeratorComplexB_def]
  rw [globalSLWeightEnumeratorB_def, ← Complex.re_sum]
  exact congrArg Complex.re (sum_filter_errorBlockWeight_eq_sum_filter_errorTotalWeight _ w)

end Papers.arxiv_2608_10922
