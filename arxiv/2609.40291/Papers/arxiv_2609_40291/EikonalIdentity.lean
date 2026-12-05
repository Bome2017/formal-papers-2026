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

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2609_40291.KinematicsAndLowPoint
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid

/-!
# Generalized Eikonal Identity for Retarded and Advanced Prescriptions

This module formalizes Appendix D of `arXiv:2609.40291v1`, proving the generalized eikonal
identity for arbitrary retarded (`σ_k = +1`) and advanced (`σ_k = -1`) propagator prescriptions
paired against Schwartz test functions on the momentum-conserving hyperplane
`ω_0 + ⋯ + ω_m = 0` under standard Lean axioms:

- Parameterization `extendZeroSum` of the zero-sum hyperplane in `ℝ^{m+1}` over
  `EuclideanSpace ℝ (Fin m)`.
- The causal chain partial order `CausalChainPoset σ` on `Fin (m + 1)` determined by propagator
  signs `σ : Fin m → ℝ`, its linear extension count `causalChainExtCount σ`, equivalence with
  `Order.linearExtensionCount (CausalChainPoset σ)` and fixed-descent-set permutations, the
  Heaviside symmetrization identity `sum_perm_chainHeaviside` on distinct proper times, the
  all-plus evaluation `causalChainExtCount_const_one`, and the four-vertex tree example
  `causalChainExtCount_example_four = 3`.
- Proper-time reconstruction `timeFromDiff`, the telescopic phase identity
  `sum_prefix_extendZeroSum_mul_eq`, and the unimodular proper-time change of variables
  `tauPermMap` (`|det(tauPermMap π)| = 1`).
- Regulated eikonal kernel `eikonalKernel σ ε ω`, exact finite-`ε` Fourier integral formula
  `integral_eikonalKernel_mul_schwartz_eq`, distributional limit
  `tendsto_integral_eikonalKernel_schwartz` as `ε → 0⁺`, Saotome–Akhoury Feynman specialization
  `tendsto_integral_feynman_eikonal_schwartz`, and non-zero Gaussian Schwartz verification
  `tendsto_integral_eikonalKernel_gaussian_two`.

## Main declarations

- `Papers.«arxiv-2609.40291».extendZeroSum`,
  `Papers.«arxiv-2609.40291».sum_extendZeroSum`.
- `Papers.«arxiv-2609.40291».CausalChainPoset`,
  `Papers.«arxiv-2609.40291».causalChainExtCount`,
  `Papers.«arxiv-2609.40291».causalChainExtCount_eq_linearExtensionCount`,
  `Papers.«arxiv-2609.40291».causalChainExtCount_eq_card_descentSet`,
  `Papers.«arxiv-2609.40291».sum_perm_chainHeaviside`,
  `Papers.«arxiv-2609.40291».causalChainExtCount_const_one`,
  `Papers.«arxiv-2609.40291».causalChainExtCount_example_four`.
- `Papers.«arxiv-2609.40291».timeFromDiff`,
  `Papers.«arxiv-2609.40291».sum_prefix_extendZeroSum_mul_eq`,
  `Papers.«arxiv-2609.40291».tauPermMap`,
  `Papers.«arxiv-2609.40291».sum_prefix_extendZeroSum_mul_eq_inner`,
  `Papers.«arxiv-2609.40291».abs_det_tauPermMap`.
- `Papers.«arxiv-2609.40291».eikonalKernel`,
  `Papers.«arxiv-2609.40291».integral_eikonalKernel_mul_schwartz_eq`,
  `Papers.«arxiv-2609.40291».tendsto_integral_eikonalKernel_schwartz`,
  `Papers.«arxiv-2609.40291».tendsto_integral_feynman_eikonal_schwartz`,
  `Papers.«arxiv-2609.40291».tendsto_integral_eikonalKernel_gaussian_two`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `section: New Eikonal Identity` (`eq:MagicEikonalIdGeneralised`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open Complex MeasureTheory Filter Set
open scoped Topology BigOperators FourierTransform RealInnerProductSpace

/-! ### Momentum-conserving hyperplane parameterization -/

/-- Parameterization of the momentum-conserving hyperplane `∑ j : Fin (m + 1), ω_j = 0` by
`ω : EuclideanSpace ℝ (Fin m)`, setting the first `m` components to `ω i` and the last component
to `-∑ i : Fin m, ω i`. -/
def extendZeroSum {m : ℕ} (ω : EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) : ℝ :=
  Fin.lastCases (-∑ i : Fin m, ω.ofLp i) (fun i : Fin m ↦ ω.ofLp i) j

theorem extendZeroSum_def {m : ℕ} (ω : EuclideanSpace ℝ (Fin m)) :
    extendZeroSum ω = Fin.lastCases (-∑ i : Fin m, ω.ofLp i) (fun i : Fin m ↦ ω.ofLp i) := by
  rfl

@[simp]
theorem extendZeroSum_castSucc {m : ℕ} (ω : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    extendZeroSum ω i.castSucc = ω.ofLp i := by
  exact Fin.lastCases_castSucc i

@[simp]
theorem extendZeroSum_last {m : ℕ} (ω : EuclideanSpace ℝ (Fin m)) :
    extendZeroSum ω (Fin.last m) = -∑ i : Fin m, ω.ofLp i := by
  exact Fin.lastCases_last

/-- Momentum conservation: the components of `extendZeroSum ω` sum to zero. -/
@[simp]
theorem sum_extendZeroSum {m : ℕ} (ω : EuclideanSpace ℝ (Fin m)) :
    ∑ j : Fin (m + 1), extendZeroSum ω j = 0 := by
  rw [Fin.sum_univ_castSucc, extendZeroSum_last]
  simp [extendZeroSum_castSucc]

/-! ### Causal chain poset and linear extension count -/

/-- Order relation on `Fin (m + 1)` generated by causal chain step signs `σ : Fin m → ℝ`. -/
def chainLE {m : ℕ} (σ : Fin m → ℝ) (i j : Fin (m + 1)) : Prop :=
  (i.val ≤ j.val ∧ ∀ k : Fin m, i.val ≤ k.val → k.val < j.val → σ k = -1) ∨
    (j.val ≤ i.val ∧ ∀ k : Fin m, j.val ≤ k.val → k.val < i.val → σ k = 1)

private lemma chainLE_refl {m : ℕ} (σ : Fin m → ℝ) (i : Fin (m + 1)) : chainLE σ i i :=
  Or.inl ⟨le_rfl, fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩

private lemma chainLE_antisymm {m : ℕ} (σ : Fin m → ℝ) {i j : Fin (m + 1)}
    (hij : chainLE σ i j) (hji : chainLE σ j i) : i = j := by
  by_contra hne
  have hval : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hk_lt : i.val < m := by omega
    let k : Fin m := ⟨i.val, hk_lt⟩
    have h1 : σ k = -1 := by
      rcases hij with ⟨_, h⟩ | ⟨hle, _⟩
      · exact h k le_rfl hlt
      · omega
    have h2 : σ k = 1 := by
      rcases hji with ⟨hle, _⟩ | ⟨_, h⟩
      · omega
      · exact h k le_rfl hlt
    linarith
  · have hk_lt : j.val < m := by omega
    let k : Fin m := ⟨j.val, hk_lt⟩
    have h1 : σ k = 1 := by
      rcases hij with ⟨hle, _⟩ | ⟨_, h⟩
      · omega
      · exact h k le_rfl hgt
    have h2 : σ k = -1 := by
      rcases hji with ⟨_, h⟩ | ⟨hle, _⟩
      · exact h k le_rfl hgt
      · omega
    linarith

private lemma chainLE_trans {m : ℕ} (σ : Fin m → ℝ) {i j l : Fin (m + 1)}
    (hij : chainLE σ i j) (hjl : chainLE σ j l) : chainLE σ i l := by
  rcases hij with ⟨hij_le, hij_s⟩ | ⟨hji_le, hij_s⟩ <;>
    rcases hjl with ⟨hjl_le, hjl_s⟩ | ⟨hlj_le, hjl_s⟩
  · refine Or.inl ⟨le_trans hij_le hjl_le, fun k hik hkl ↦ ?_⟩
    by_cases hkj : k.val < j.val
    · exact hij_s k hik hkj
    · exact hjl_s k (not_lt.mp hkj) hkl
  · rcases eq_or_lt_of_le hij_le with hij_eq | hij_lt
    · exact Fin.ext hij_eq ▸ Or.inr ⟨hlj_le, hjl_s⟩
    · rcases eq_or_lt_of_le hlj_le with hlj_eq | hlj_lt
      · exact (Fin.ext hlj_eq).symm ▸ Or.inl ⟨hij_le, hij_s⟩
      · let k : Fin m := ⟨j.val - 1, by omega⟩
        have h1 : σ k = -1 := hij_s k (by dsimp only [k]; omega) (by dsimp only [k]; omega)
        have h2 : σ k = 1 := hjl_s k (by dsimp only [k]; omega) (by dsimp only [k]; omega)
        linarith
  · rcases eq_or_lt_of_le hji_le with hji_eq | hji_lt
    · exact (Fin.ext hji_eq).symm ▸ Or.inl ⟨hjl_le, hjl_s⟩
    · rcases eq_or_lt_of_le hjl_le with hjl_eq | hjl_lt
      · exact (Fin.ext hjl_eq).symm ▸ Or.inr ⟨hji_le, hij_s⟩
      · let k : Fin m := ⟨j.val, by omega⟩
        have h1 : σ k = 1 := hij_s k le_rfl (by dsimp only [k]; omega)
        have h2 : σ k = -1 := hjl_s k le_rfl (by dsimp only [k]; omega)
        linarith
  · refine Or.inr ⟨le_trans hlj_le hji_le, fun k hlk hki ↦ ?_⟩
    by_cases hkj : k.val < j.val
    · exact hjl_s k hlk hkj
    · exact hij_s k (not_lt.mp hkj) hki

/-- Vertex type of the causal chain partial order on `m + 1` proper-time vertices generated by
adjacent step constraints `k + 1 ≤ k` when `σ k = 1` and `k ≤ k + 1` when `σ k = -1`. -/
@[ext]
structure CausalChainPoset {m : ℕ} (σ : Fin m → ℝ) where
  /-- Underlying vertex index in `Fin (m + 1)`. -/
  toFin : Fin (m + 1)
deriving DecidableEq

/-- Canonical equivalence between `CausalChainPoset σ` and `Fin (m + 1)`. -/
def CausalChainPoset.equivFin {m : ℕ} (σ : Fin m → ℝ) : CausalChainPoset σ ≃ Fin (m + 1) where
  toFun := CausalChainPoset.toFin
  invFun := CausalChainPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

theorem CausalChainPoset.equivFin_def {m : ℕ} (σ : Fin m → ℝ) :
    CausalChainPoset.equivFin σ =
      ⟨CausalChainPoset.toFin, CausalChainPoset.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

@[simp]
theorem CausalChainPoset.equivFin_apply {m : ℕ} (σ : Fin m → ℝ) (x : CausalChainPoset σ) :
    CausalChainPoset.equivFin σ x = x.toFin := by
  rfl

@[simp]
theorem CausalChainPoset.equivFin_symm_apply {m : ℕ} (σ : Fin m → ℝ) (i : Fin (m + 1)) :
    (CausalChainPoset.equivFin σ).symm i = ⟨i⟩ := by
  rfl

instance instFintypeCausalChainPoset {m : ℕ} (σ : Fin m → ℝ) : Fintype (CausalChainPoset σ) :=
  Fintype.ofEquiv (Fin (m + 1)) (CausalChainPoset.equivFin σ).symm

@[simp]
theorem CausalChainPoset.card_eq {m : ℕ} (σ : Fin m → ℝ) :
    Fintype.card (CausalChainPoset σ) = m + 1 := by
  rw [Fintype.card_congr (CausalChainPoset.equivFin σ), Fintype.card_fin]

instance instPartialOrderCausalChainPoset {m : ℕ} (σ : Fin m → ℝ) :
    PartialOrder (CausalChainPoset σ) where
  le x y := chainLE σ x.toFin y.toFin
  le_refl x := by exact chainLE_refl σ x.toFin
  le_trans _ _ _ := by exact chainLE_trans σ
  le_antisymm _ _ hxy hyx := by exact CausalChainPoset.ext (chainLE_antisymm σ hxy hyx)

@[simp]
theorem CausalChainPoset.le_iff {m : ℕ} {σ : Fin m → ℝ} {x y : CausalChainPoset σ} :
    x ≤ y ↔
      (x.toFin.val ≤ y.toFin.val ∧
          ∀ k : Fin m, x.toFin.val ≤ k.val → k.val < y.toFin.val → σ k = -1) ∨
        (y.toFin.val ≤ x.toFin.val ∧
          ∀ k : Fin m, y.toFin.val ≤ k.val → k.val < x.toFin.val → σ k = 1) := by
  rfl

theorem CausalChainPoset.succ_le_castSucc_of_eq_one {m : ℕ} {σ : Fin m → ℝ} {k : Fin m}
    (hk : σ k = 1) : (⟨k.succ⟩ : CausalChainPoset σ) ≤ ⟨k.castSucc⟩ := by
  rw [CausalChainPoset.le_iff]
  refine Or.inr ⟨Nat.le_succ k.val, fun r hr1 hr2 ↦ ?_⟩
  have hrek : r = k := Fin.ext (by simp at hr1 hr2; omega)
  exact hrek ▸ hk

theorem CausalChainPoset.castSucc_le_succ_of_eq_neg_one {m : ℕ} {σ : Fin m → ℝ} {k : Fin m}
    (hk : σ k = -1) : (⟨k.castSucc⟩ : CausalChainPoset σ) ≤ ⟨k.succ⟩ := by
  rw [CausalChainPoset.le_iff]
  refine Or.inl ⟨Nat.le_succ k.val, fun r hr1 hr2 ↦ ?_⟩
  have hrek : r = k := Fin.ext (by simp at hr1 hr2; omega)
  exact hrek ▸ hk

/-- Number `ϕ(g)` of linear extensions of the causal chain poset determined by `σ : Fin m → ℝ`. -/
noncomputable def causalChainExtCount {m : ℕ} (σ : Fin m → ℝ) : ℕ :=
  {ρ : Equiv.Perm (Fin (m + 1)) |
    ∀ k : Fin m,
      (σ k = 1 → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧
        (σ k = -1 → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ)}.toFinite.toFinset.card

theorem causalChainExtCount_def {m : ℕ} (σ : Fin m → ℝ) :
    causalChainExtCount σ =
      {ρ : Equiv.Perm (Fin (m + 1)) |
        ∀ k : Fin m,
          (σ k = 1 → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧
            (σ k = -1 → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ)}.toFinite.toFinset.card := by
  rfl

private lemma chainLE_imp_perm_inv_le {m : ℕ} {σ : Fin m → ℝ} {ρ : Equiv.Perm (Fin (m + 1))}
    (hρ : ∀ k : Fin m,
      (σ k = 1 → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧ (σ k = -1 → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ))
    {i j : Fin (m + 1)} (hij : chainLE σ i j) : ρ⁻¹ i ≤ ρ⁻¹ j := by
  rcases hij with ⟨hle, hs⟩ | ⟨hle, hs⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val - i.val = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero =>
      have heq : i = j := Fin.ext (by omega)
      exact heq ▸ le_rfl
    | succ d ih =>
      have hk_lt : j.val - 1 < m := by omega
      let k : Fin m := ⟨j.val - 1, hk_lt⟩
      have hks : k.succ = j := Fin.ext (by simp only [k, Fin.val_succ]; omega)
      have hle' : i.val ≤ k.castSucc.val := by simp only [k, Fin.val_castSucc]; omega
      have hs' : ∀ r : Fin m, i.val ≤ r.val → r.val < k.castSucc.val → σ r = -1 := fun r h1 h2 ↦
        hs r h1 (by simp only [k, Fin.val_castSucc] at h2; omega)
      have h1 : ρ⁻¹ i ≤ ρ⁻¹ k.castSucc := ih hle' hs' (by simp only [k, Fin.val_castSucc]; omega)
      have h2 : ρ⁻¹ k.castSucc < ρ⁻¹ k.succ :=
        (hρ k).2 (hs k (by dsimp only [k]; omega) (by dsimp only [k]; omega))
      exact hks ▸ le_trans h1 h2.le
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, i.val - j.val = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero =>
      have heq : i = j := Fin.ext (by omega)
      exact heq ▸ le_rfl
    | succ d ih =>
      have hk_lt : j.val < m := by omega
      let k : Fin m := ⟨j.val, hk_lt⟩
      have hkc : k.castSucc = j := Fin.ext rfl
      have hle' : k.succ.val ≤ i.val := by simp only [k, Fin.val_succ]; omega
      have hs' : ∀ r : Fin m, k.succ.val ≤ r.val → r.val < i.val → σ r = 1 := fun r h1 h2 ↦
        hs r (by simp only [k, Fin.val_succ] at h1; omega) h2
      have h1 : ρ⁻¹ i ≤ ρ⁻¹ k.succ := ih hle' hs' (by simp only [k, Fin.val_succ]; omega)
      have h2 : ρ⁻¹ k.succ < ρ⁻¹ k.castSucc :=
        (hρ k).1 (hs k le_rfl (by dsimp only [k]; omega))
      exact hkc ▸ le_trans h1 h2.le

/-- `causalChainExtCount σ` agrees with the canonical poset linear extension count
`Order.linearExtensionCount (CausalChainPoset σ)`. -/
theorem causalChainExtCount_eq_linearExtensionCount {m : ℕ} (σ : Fin m → ℝ) :
    causalChainExtCount σ = Order.linearExtensionCount (CausalChainPoset σ) := by
  rw [causalChainExtCount_def, Order.linearExtensionCount_eq_natCard]
  let hc : Fintype.card (CausalChainPoset σ) = m + 1 := CausalChainPoset.card_eq σ
  let cIso : Fin (Fintype.card (CausalChainPoset σ)) ≃o Fin (m + 1) := Fin.castOrderIso hc
  have hbij :
      {ρ : Equiv.Perm (Fin (m + 1)) //
          ∀ k : Fin m,
            (σ k = 1 → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧
              (σ k = -1 → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ)} ≃
        {e : Fin (Fintype.card (CausalChainPoset σ)) ≃ CausalChainPoset σ //
          e.IsLinearExtension} := by
    refine
      { toFun := fun ⟨ρ, hρ⟩ ↦
          ⟨cIso.toEquiv.trans (ρ.trans (CausalChainPoset.equivFin σ).symm), ?_⟩
        invFun := fun ⟨e, he⟩ ↦
          ⟨cIso.symm.toEquiv.trans (e.trans (CausalChainPoset.equivFin σ)), ?_⟩
        left_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext (by ext i; simp)
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by ext i; simp) }
    · rw [Equiv.isLinearExtension_iff_monotone_symm]
      intro x y hxy
      change cIso.symm (ρ⁻¹ x.toFin) ≤ cIso.symm (ρ⁻¹ y.toFin)
      exact cIso.symm.monotone (chainLE_imp_perm_inv_le hρ hxy)
    · intro k
      rw [Equiv.isLinearExtension_iff_strictMono_symm] at he
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · have hlt : (⟨k.succ⟩ : CausalChainPoset σ) < ⟨k.castSucc⟩ :=
          lt_of_le_of_ne (CausalChainPoset.succ_le_castSucc_of_eq_one hk)
            (fun h ↦ by have := congr_arg (fun x ↦ x.toFin.val) h; simp at this)
        simpa using cIso.strictMono (he hlt)
      · have hlt : (⟨k.castSucc⟩ : CausalChainPoset σ) < ⟨k.succ⟩ :=
          lt_of_le_of_ne (CausalChainPoset.castSucc_le_succ_of_eq_neg_one hk)
            (fun h ↦ by have := congr_arg (fun x ↦ x.toFin.val) h; simp at this)
        simpa using cIso.strictMono (he hlt)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans hbij)

/-- For `±1` propagator signs, `causalChainExtCount σ` counts permutations in `S_{m+1}` whose
descent set is `{k.castSucc | σ k = 1}`. -/
theorem causalChainExtCount_eq_card_descentSet {m : ℕ} (σ : Fin m → ℝ)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    causalChainExtCount σ =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
        τ.descentSet =
          {k : Fin m | σ k = 1}.toFinite.toFinset.map Fin.castSuccEmb).card := by
  rw [causalChainExtCount_def]
  refine Finset.card_bij (fun ρ _ ↦ ρ⁻¹) (fun ρ hρ ↦ ?_) (fun _ _ _ _ h ↦ inv_injective h)
    (fun τ hτ ↦ ⟨τ⁻¹, ?_, inv_inv τ⟩)
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp
    | cast k =>
      simp only [Equiv.Perm.castSucc_mem_descentSet_iff, Finset.mem_map, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      rcases hσ k with hk | hk
      · exact ⟨fun _ ↦ hk, fun _ ↦ (hρ k).1 hk⟩
      · refine ⟨fun hlt ↦ absurd hlt (not_lt.mpr ((hρ k).2 hk).le), fun h1 ↦ by linarith⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, inv_inv]
    intro k
    have hmem : k.castSucc ∈ τ.descentSet ↔ σ k = 1 := by
      rw [hτ]
      simp [Fin.castSucc_inj]
    rw [Equiv.Perm.castSucc_mem_descentSet_iff] at hmem
    refine ⟨hmem.mpr, fun hneg ↦ ?_⟩
    have hnot : ¬ τ k.succ < τ k.castSucc := fun hlt ↦ by linarith [hmem.mp hlt]
    exact lt_of_le_of_ne (not_lt.mp hnot) (τ.injective.ne (by simp [Fin.ext_iff]))

/-- Symmetrizing the causal chain product of Heaviside step functions over all permutations of
pairwise distinct proper times yields `causalChainExtCount σ`. -/
theorem sum_perm_chainHeaviside {m : ℕ} (σ : Fin m → ℝ) (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (t : Fin (m + 1) → ℝ) (ht : Pairwise fun i j ↦ t i ≠ t j) :
    (∑ π : Equiv.Perm (Fin (m + 1)),
        ∏ k : Fin m, heaviside (-σ k * (t (π k.succ) - t (π k.castSucc)))) =
      (causalChainExtCount σ : ℝ) := by
  classical
  have hfilter : causalChainExtCount σ =
      (Finset.univ.filter fun ρ : Equiv.Perm (Fin (m + 1)) ↦
        ∀ k : Fin m,
          (σ k = 1 → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧
            (σ k = -1 → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ)).card := by
    rw [causalChainExtCount_def]; congr 1; ext ρ; simp
  have ht_inj : Function.Injective t := fun i j hij ↦ by_contra fun hne ↦ ht hne hij
  let α : Equiv.Perm (Fin (m + 1)) := Tuple.sort t
  have hα_strict : StrictMono (t ∘ α) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht_inj.comp α.injective)
  have hlt_iff : ∀ x y : Fin (m + 1), t x < t y ↔ α⁻¹ x < α⁻¹ y := fun x y ↦ by
    have hx : α (α⁻¹ x) = x := by simp
    have hy : α (α⁻¹ y) = y := by simp
    conv_lhs => rw [← hx, ← hy]
    exact hα_strict.lt_iff_lt
  have hbij : (∑ π : Equiv.Perm (Fin (m + 1)),
        ∏ k : Fin m, heaviside (-σ k * (t (π k.succ) - t (π k.castSucc)))) =
      ∑ ρ : Equiv.Perm (Fin (m + 1)),
        ∏ k : Fin m, heaviside (-σ k * (t ((α * ρ⁻¹) k.succ) - t ((α * ρ⁻¹) k.castSucc))) :=
    (((Equiv.inv (Equiv.Perm (Fin (m + 1)))).trans (Equiv.mulLeft α)).sum_comp fun π ↦
      ∏ k : Fin m, heaviside (-σ k * (t (π k.succ) - t (π k.castSucc)))).symm
  rw [hbij, hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  by_cases hgood :
      ∀ k : Fin m,
        (σ k = 1 → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧ (σ k = -1 → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgood h, Nat.cast_one]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rcases hσ k with hk | hk
    · have hlt : t ((α * ρ⁻¹) k.succ) < t ((α * ρ⁻¹) k.castSucc) := by
        rw [hlt_iff]; simpa using (hgood k).1 hk
      rw [hk, heaviside_of_pos (by linarith)]
    · have hlt : t ((α * ρ⁻¹) k.castSucc) < t ((α * ρ⁻¹) k.succ) := by
        rw [hlt_iff]; simpa using (hgood k).2 hk
      rw [hk, heaviside_of_pos (by linarith)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgood, Nat.cast_zero]
    rw [not_forall] at hgood
    obtain ⟨k, hk_bad⟩ := hgood
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rcases hσ k with hk | hk
    · have hle : ¬ t ((α * ρ⁻¹) k.succ) < t ((α * ρ⁻¹) k.castSucc) := by
        rw [hlt_iff]
        intro hlt
        exact hk_bad ⟨fun _ ↦ by simpa using hlt, fun h ↦ by linarith⟩
      have hnonpos : -σ k * (t ((α * ρ⁻¹) k.succ) - t ((α * ρ⁻¹) k.castSucc)) ≤ 0 := by
        rw [hk]; linarith [not_lt.mp hle]
      exact heaviside_of_nonpos hnonpos
    · have hle : ¬ t ((α * ρ⁻¹) k.castSucc) < t ((α * ρ⁻¹) k.succ) := by
        rw [hlt_iff]
        intro hlt
        exact hk_bad ⟨fun h ↦ by linarith, fun _ ↦ by simpa using hlt⟩
      have hnonpos : -σ k * (t ((α * ρ⁻¹) k.succ) - t ((α * ρ⁻¹) k.castSucc)) ≤ 0 := by
        rw [hk]; linarith [not_lt.mp hle]
      exact heaviside_of_nonpos hnonpos

/-- For the all-plus Feynman prescription `σ = +1`, the causal chain is totally ordered and has a
unique linear extension (`ϕ = 1`). -/
@[simp]
theorem causalChainExtCount_const_one (m : ℕ) :
    causalChainExtCount (fun _ : Fin m ↦ (1 : ℝ)) = 1 := by
  rw [causalChainExtCount_eq_linearExtensionCount]
  let f : CausalChainPoset (fun _ : Fin m ↦ (1 : ℝ)) ≃o (Fin (m + 1))ᵒᵈ :=
    { toEquiv := (CausalChainPoset.equivFin _).trans OrderDual.toDual
      map_rel_iff' := by
        intro x y
        simp only [Equiv.trans_apply, CausalChainPoset.equivFin_apply, OrderDual.toDual_le_toDual,
          CausalChainPoset.le_iff, Fin.le_def]
        refine ⟨fun h ↦ Or.inr ⟨h, fun _ _ _ ↦ trivial⟩, fun h ↦ ?_⟩
        rcases h with ⟨hle, hs⟩ | ⟨hle, _⟩
        · by_cases hlt : x.toFin.val < y.toFin.val
          · exfalso
            have hk : (1 : ℝ) = -1 := hs ⟨x.toFin.val, by omega⟩ le_rfl hlt
            linarith
          · omega
        · exact hle }
  rw [f.linearExtensionCount_eq, Order.linearExtensionCount_of_linearOrder]

private def chainExtCountSign {m : ℕ} (s : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun ρ : Equiv.Perm (Fin (m + 1)) ↦
    ∀ k : Fin m,
      (s k = true → ρ⁻¹ k.succ < ρ⁻¹ k.castSucc) ∧
        (s k = false → ρ⁻¹ k.castSucc < ρ⁻¹ k.succ)).card

private lemma causalChainExtCount_boolSign {m : ℕ} (s : Fin m → Bool) :
    causalChainExtCount (fun k : Fin m ↦ if s k then (1 : ℝ) else -1) = chainExtCountSign s := by
  classical
  rw [causalChainExtCount_def, chainExtCountSign]
  congr 1
  ext ρ
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine forall_congr' fun k ↦ ?_
  cases hk : s k <;> norm_num

/-- Four-vertex (`m = 3`) tree example from Appendix D (`2` precedes `1` and `2` precedes `3`
precedes `4`, corresponding to `σ = ![1, -1, -1]`): there are exactly `3` linear extensions. -/
theorem causalChainExtCount_example_four :
    causalChainExtCount (![1, -1, -1] : Fin 3 → ℝ) = 3 := by
  have hfun : (![1, -1, -1] : Fin 3 → ℝ) =
      fun k : Fin 3 ↦ if (![true, false, false] : Fin 3 → Bool) k then (1 : ℝ) else -1 := by
    ext k; fin_cases k <;> simp
  rw [hfun, causalChainExtCount_boolSign]
  decide

private lemma causalChainExtCount_two_one_neg_one :
    causalChainExtCount (![1, -1] : Fin 2 → ℝ) = 2 := by
  have hfun : (![1, -1] : Fin 2 → ℝ) =
      fun k : Fin 2 ↦ if (![true, false] : Fin 2 → Bool) k then (1 : ℝ) else -1 := by
    ext k; fin_cases k <;> simp
  rw [hfun, causalChainExtCount_boolSign]
  decide

/-! ### Proper-time reconstruction, telescopic phase, and unimodular change of variables -/

private def timeFromDiffRing {R : Type*} [CommRing R] {m : ℕ} (τ : Fin m → R)
    (j : Fin (m + 1)) : R :=
  -∑ k : Fin m, if j.val ≤ k.val then τ k else 0

private lemma timeFromDiffRing_succ_sub_castSucc {R : Type*} [CommRing R] {m : ℕ}
    (τ : Fin m → R) (k : Fin m) :
    timeFromDiffRing τ k.succ - timeFromDiffRing τ k.castSucc = τ k := by
  simp only [timeFromDiffRing, Fin.val_succ, Fin.val_castSucc, neg_sub_neg,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin m,
      (if k.val ≤ r.val then τ r else 0) - (if k.val + 1 ≤ r.val then τ r else 0) =
        if r = k then τ k else 0 := by
    intro r
    by_cases hrk : r = k
    · subst hrk; simp
    · have hne : r.val ≠ k.val := fun h ↦ hrk (Fin.ext h)
      have hiff : k.val ≤ r.val ↔ k.val + 1 ≤ r.val := by omega
      by_cases h1 : k.val ≤ r.val
      · simp [h1, hiff.mp h1, hrk]
      · simp [h1, mt hiff.mpr h1, hrk]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Proper-time coordinates `t : Fin (m + 1) → ℝ` reconstructed from adjacent differences
`τ_k = t_{k+1} - t_k` with gauge choice `t_m = 0`: `t_j = -∑_{k ≥ j} τ_k`. -/
def timeFromDiff {m : ℕ} (τ : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  -∑ k : Fin m, if j.val ≤ k.val then τ k else 0

theorem timeFromDiff_def {m : ℕ} (τ : Fin m → ℝ) :
    timeFromDiff τ = fun j : Fin (m + 1) ↦ -∑ k : Fin m, if j.val ≤ k.val then τ k else 0 := by
  rfl

@[simp]
theorem timeFromDiff_last {m : ℕ} (τ : Fin m → ℝ) : timeFromDiff τ (Fin.last m) = 0 := by
  rw [timeFromDiff_def]
  simp only [Fin.val_last]
  have hfalse : ∀ k : Fin m, ¬ m ≤ k.val := fun k ↦ not_le.mpr k.isLt
  simp [hfalse]

@[simp]
theorem timeFromDiff_succ_sub_castSucc {m : ℕ} (τ : Fin m → ℝ) (k : Fin m) :
    timeFromDiff τ k.succ - timeFromDiff τ k.castSucc = τ k :=
  timeFromDiffRing_succ_sub_castSucc τ k

/-- Telescopic summation by parts for the Schwinger proper-time exponent:
`∑_{k < m} (∑_{j ≤ k} ω̃_{π(j)}) τ_k = -∑_j ω̃_{π(j)} t_j`. -/
theorem sum_prefix_extendZeroSum_mul_eq {m : ℕ} (ω : EuclideanSpace ℝ (Fin m))
    (π : Equiv.Perm (Fin (m + 1))) (τ : Fin m → ℝ) :
    (∑ k : Fin m,
        (∑ j : Fin (m + 1), if j.val ≤ k.val then extendZeroSum ω (π j) else 0) * τ k) =
      -∑ j : Fin (m + 1), extendZeroSum ω (π j) * timeFromDiff τ j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [timeFromDiff_def, mul_neg, neg_neg, Finset.mul_sum, ite_mul, zero_mul, mul_ite,
    mul_zero]

private def extendZeroLastRing {R : Type*} [CommRing R] {m : ℕ} (y : Fin m → R) :
    Fin (m + 1) → R :=
  Fin.lastCases 0 y

private def tauPermMapRing (R : Type*) [CommRing R] {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Fin m → R) →ₗ[R] (Fin m → R) where
  toFun τ i := -(timeFromDiffRing τ (π⁻¹ i.castSucc) - timeFromDiffRing τ (π⁻¹ (Fin.last m)))
  map_add' τ₁ τ₂ := by
    ext i
    simp only [timeFromDiffRing, Pi.add_apply, ite_add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  map_smul' c τ := by
    ext i
    simp only [timeFromDiffRing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_neg,
      Finset.mul_sum, mul_ite, mul_zero]

/-- Inverse proper-time linear transformation sending `y : Fin m → R` (extended by `y_m = 0`)
to the permuted adjacent differences `y_{π(k)} - y_{π(k+1)}`. -/
def tauPermInvRing (R : Type*) [CommRing R] {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Fin m → R) →ₗ[R] (Fin m → R) where
  toFun y k := extendZeroLastRing y (π k.castSucc) - extendZeroLastRing y (π k.succ)
  map_add' y₁ y₂ := by
    ext k
    have hadd : ∀ r : Fin (m + 1),
        extendZeroLastRing (y₁ + y₂) r = extendZeroLastRing y₁ r + extendZeroLastRing y₂ r := by
      intro r; induction r using Fin.lastCases <;> simp [extendZeroLastRing]
    simp only [Pi.add_apply, hadd]; ring
  map_smul' c y := by
    ext k
    have hsmul : ∀ r : Fin (m + 1),
        extendZeroLastRing (c • y) r = c * extendZeroLastRing y r := by
      intro r; induction r using Fin.lastCases <;> simp [extendZeroLastRing, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul]; ring

private lemma diff_eq_of_step_eq {R : Type*} [CommRing R] {m : ℕ} {f g : Fin (m + 1) → R}
    (h : ∀ k : Fin m, f k.succ - f k.castSucc = g k.succ - g k.castSucc)
    (j j' : Fin (m + 1)) : f j - f j' = g j - g j' := by
  have h0 : ∀ r : Fin (m + 1), f r - f 0 = g r - g 0 := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ k ih =>
      calc
        f k.succ - f 0 = (f k.succ - f k.castSucc) + (f k.castSucc - f 0) := by ring
        _ = (g k.succ - g k.castSucc) + (g k.castSucc - g 0) := by rw [h k, ih]
        _ = g k.succ - g 0 := by ring
  calc
    f j - f j' = (f j - f 0) - (f j' - f 0) := by ring
    _ = (g j - g 0) - (g j' - g 0) := by rw [h0 j, h0 j']
    _ = g j - g j' := by ring

private lemma tauPermInvRing_comp_tauPermMapRing (R : Type*) [CommRing R] {m : ℕ}
    (π : Equiv.Perm (Fin (m + 1))) :
    (tauPermInvRing R π).comp (tauPermMapRing R π) = LinearMap.id := by
  apply LinearMap.ext; intro τ; ext k
  have hext : ∀ r : Fin (m + 1),
      extendZeroLastRing (tauPermMapRing R π τ) r =
        -(timeFromDiffRing τ (π⁻¹ r) - timeFromDiffRing τ (π⁻¹ (Fin.last m))) := by
    intro r
    induction r using Fin.lastCases with
    | last => simp [extendZeroLastRing]
    | cast i => simp [extendZeroLastRing, tauPermMapRing]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, tauPermInvRing, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hext, hext]
  have h1 : π⁻¹ (π k.castSucc) = k.castSucc := by simp
  have h2 : π⁻¹ (π k.succ) = k.succ := by simp
  rw [h1, h2, ← timeFromDiffRing_succ_sub_castSucc τ k]
  ring

private lemma tauPermMapRing_comp_tauPermInvRing (R : Type*) [CommRing R] {m : ℕ}
    (π : Equiv.Perm (Fin (m + 1))) :
    (tauPermMapRing R π).comp (tauPermInvRing R π) = LinearMap.id := by
  apply LinearMap.ext; intro y; ext i
  let τ : Fin m → R := tauPermInvRing R π y
  let u : Fin (m + 1) → R := fun j ↦ -extendZeroLastRing y (π j)
  have hstep : ∀ k : Fin m,
      timeFromDiffRing τ k.succ - timeFromDiffRing τ k.castSucc = u k.succ - u k.castSucc := by
    intro k
    rw [timeFromDiffRing_succ_sub_castSucc]
    simp only [τ, tauPermInvRing, u, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have hdiff := diff_eq_of_step_eq hstep (π⁻¹ i.castSucc) (π⁻¹ (Fin.last m))
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  change -(timeFromDiffRing τ (π⁻¹ i.castSucc) - timeFromDiffRing τ (π⁻¹ (Fin.last m))) = y i
  rw [hdiff]
  simp [u, extendZeroLastRing]

/-- Permutation-dependent linear change of proper-time variables
`y_i = -(t_{π⁻¹(i)} - t_{π⁻¹(m)})` aligning the Schwinger phase with `⟪ω, y⟫`. -/
def tauPermMap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  tauPermMapRing ℝ π

theorem tauPermMap_def {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (tauPermMap π : (Fin m → ℝ) → Fin m → ℝ) =
      fun τ i ↦ -(timeFromDiff τ (π⁻¹ i.castSucc) - timeFromDiff τ (π⁻¹ (Fin.last m))) := by
  rfl

@[simp]
theorem tauPermMap_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (τ : Fin m → ℝ) (i : Fin m) :
    tauPermMap π τ i = -(timeFromDiff τ (π⁻¹ i.castSucc) - timeFromDiff τ (π⁻¹ (Fin.last m))) := by
  rfl

/-- Under momentum conservation `∑ r, extendZeroSum ω r = 0`, the Schwinger proper-time exponent
equals `⟪ω, tauPermMap π τ⟫`. -/
theorem sum_prefix_extendZeroSum_mul_eq_inner {m : ℕ} (ω : EuclideanSpace ℝ (Fin m))
    (π : Equiv.Perm (Fin (m + 1))) (τ : Fin m → ℝ) :
    (∑ k : Fin m,
        (∑ j : Fin (m + 1), if j.val ≤ k.val then extendZeroSum ω (π j) else 0) * τ k) =
      inner ℝ ω (WithLp.toLp 2 (tauPermMap π τ)) := by
  rw [sum_prefix_extendZeroSum_mul_eq]
  have hreindex : (∑ j : Fin (m + 1), extendZeroSum ω (π j) * timeFromDiff τ j) =
      ∑ r : Fin (m + 1), extendZeroSum ω r * timeFromDiff τ (π⁻¹ r) := by
    rw [← Equiv.sum_comp π (fun r ↦ extendZeroSum ω r * timeFromDiff τ (π⁻¹ r))]
    simp
  have hzero : ∑ r : Fin (m + 1), extendZeroSum ω r * timeFromDiff τ (π⁻¹ (Fin.last m)) = 0 := by
    rw [← Finset.sum_mul, sum_extendZeroSum, zero_mul]
  rw [hreindex]
  have hshift : -(∑ r : Fin (m + 1), extendZeroSum ω r * timeFromDiff τ (π⁻¹ r)) =
      -∑ r : Fin (m + 1),
        extendZeroSum ω r * (timeFromDiff τ (π⁻¹ r) - timeFromDiff τ (π⁻¹ (Fin.last m))) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
  rw [hshift, Fin.sum_univ_castSucc, sub_self, mul_zero, add_zero, ← Finset.sum_neg_distrib,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [extendZeroSum_castSucc, tauPermMap_apply, star_trivial]
  ring

/-- The proper-time transformation `tauPermMap π` is unimodular (`|det(tauPermMap π)| = 1`). -/
theorem abs_det_tauPermMap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    |LinearMap.det (tauPermMap π)| = 1 := by
  let Mℤ : Matrix (Fin m) (Fin m) ℤ := LinearMap.toMatrix' (tauPermMapRing ℤ π)
  let Nℤ : Matrix (Fin m) (Fin m) ℤ := LinearMap.toMatrix' (tauPermInvRing ℤ π)
  have hmul : Mℤ * Nℤ = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    change LinearMap.toMatrix' ((tauPermMapRing ℤ π).comp (tauPermInvRing ℤ π)) = 1
    rw [tauPermMapRing_comp_tauPermInvRing, LinearMap.toMatrix'_id]
  have hdetℤ : Mℤ.det * Nℤ.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hcast : LinearMap.toMatrix' (tauPermMap π) = (Int.castRingHom ℝ).mapMatrix Mℤ := by
    ext i k
    simp only [Mℤ, tauPermMap, LinearMap.toMatrix'_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast, tauPermMapRing, timeFromDiffRing, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.single_apply]
    push_cast
    rfl
  have hdetℝ : LinearMap.det (tauPermMap π) = (Mℤ.det : ℝ) := by
    rw [← LinearMap.det_toMatrix', hcast, ← RingHom.map_det, eq_intCast]
  rw [hdetℝ]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdetℤ with h1 | h1 <;> simp [h1]

private noncomputable def tauPermLinearEquiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofLinearMap (tauPermMap π) (tauPermInvRing ℝ π)
    (tauPermMapRing_comp_tauPermInvRing ℝ π) (tauPermInvRing_comp_tauPermMapRing ℝ π)

private noncomputable def tauPermMeasurableEquiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  (tauPermLinearEquiv π).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_tauPermInv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (tauPermMeasurableEquiv π).symm volume volume := by
  have hdet : LinearMap.det (tauPermMap π) ≠ 0 := by
    intro h0; have := abs_det_tauPermMap π; simp [h0] at this
  have hmap_fwd : Measure.map (tauPermMeasurableEquiv π) volume = volume := by
    change Measure.map (tauPermMap π) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, abs_inv, abs_det_tauPermMap,
      inv_one, ENNReal.ofReal_one, one_smul]
  exact MeasurePreserving.symm (tauPermMeasurableEquiv π)
    ⟨(tauPermMeasurableEquiv π).measurable, hmap_fwd⟩

/-! ### Regulated eikonal kernel and generalized eikonal identity -/

/-- Regulated eikonal kernel for `n = m + 1` lines on the momentum-conserving hyperplane with
propagator prescriptions `σ : Fin m → ℝ` and regulator `ε : ℝ`. -/
noncomputable def eikonalKernel {m : ℕ} (σ : Fin m → ℝ) (ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) : ℂ :=
  ∑ π : Equiv.Perm (Fin (m + 1)), ∏ k : Fin m,
    (1 : ℂ) /
      (((∑ j : Fin (m + 1), if j.val ≤ k.val then extendZeroSum ω (π j) else 0 : ℝ) : ℂ) +
        Complex.I * (σ k : ℂ) * (ε : ℂ))

theorem eikonalKernel_def {m : ℕ} (σ : Fin m → ℝ) (ε : ℝ) :
    eikonalKernel σ ε = fun ω : EuclideanSpace ℝ (Fin m) ↦
      ∑ π : Equiv.Perm (Fin (m + 1)), ∏ k : Fin m,
        (1 : ℂ) /
          (((∑ j : Fin (m + 1), if j.val ≤ k.val then extendZeroSum ω (π j) else 0 : ℝ) : ℂ) +
            Complex.I * (σ k : ℂ) * (ε : ℂ)) := by
  rfl

@[simp]
theorem eikonalKernel_apply {m : ℕ} (σ : Fin m → ℝ) (ε : ℝ) (ω : EuclideanSpace ℝ (Fin m)) :
    eikonalKernel σ ε ω =
      ∑ π : Equiv.Perm (Fin (m + 1)), ∏ k : Fin m,
        (1 : ℂ) /
          (((∑ j : Fin (m + 1), if j.val ≤ k.val then extendZeroSum ω (π j) else 0 : ℝ) : ℂ) +
            Complex.I * (σ k : ℂ) * (ε : ℂ)) := by
  rfl

private lemma measurable_heaviside : Measurable heaviside := by
  have heq : heaviside = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : 0 < x
    · rw [heaviside_of_pos hx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
    · rw [heaviside_of_nonpos (not_lt.mp hx), Set.indicator_of_notMem (by simpa using hx)]
  rw [heq]
  exact measurable_const.indicator measurableSet_Ioi

private lemma norm_heaviside_le_one (x : ℝ) : ‖heaviside x‖ ≤ 1 := by
  by_cases hx : 0 < x
  · simp [heaviside_of_pos hx]
  · simp [heaviside_of_nonpos (not_lt.mp hx)]

private lemma integrable_exp_neg_mul_abs {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : ℝ ↦ Real.exp (-ε * |t|)) := by
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_exp_mul_Iic hε 0).mono_set Set.Iio_subset_Iic_self
      |>.congr_fun (fun t ht ↦ by simp [abs_of_neg ht]) measurableSet_Iio
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0).congr_fun
      (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi

private lemma norm_inv_add_I_mul_le {A σ ε : ℝ} (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) :
    ‖(1 : ℂ) / ((A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ))‖ ≤ 1 / ε := by
  rw [norm_div, norm_one]
  have him : |((A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)).im| = ε := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hε]
  have hle : ε ≤ ‖(A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)‖ :=
    calc
      ε = |((A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)).im| := him.symm
      _ ≤ ‖(A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ)‖ := Complex.abs_im_le_norm _
  exact one_div_le_one_div_of_le hε hle

private lemma add_I_mul_ne_zero {A σ ε : ℝ} (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) :
    (A : ℂ) + Complex.I * (σ : ℂ) * (ε : ℂ) ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  rcases hσ with rfl | rfl <;> simp at him <;> linarith

private lemma continuous_extendZeroSum {m : ℕ} (j : Fin (m + 1)) :
    Continuous (fun ω : EuclideanSpace ℝ (Fin m) ↦ extendZeroSum ω j) := by
  induction j using Fin.lastCases with
  | last =>
    simp only [extendZeroSum_last]
    exact continuous_finsetSum _ (fun i _ ↦ PiLp.continuous_apply 2 _ i) |>.neg
  | cast i =>
    simp only [extendZeroSum_castSucc]
    exact PiLp.continuous_apply 2 _ i

private lemma integral_exp_neg_I_inner_schwartz {m : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (y : EuclideanSpace ℝ (Fin m)) :
    (∫ ω : EuclideanSpace ℝ (Fin m),
        Complex.exp (-Complex.I * (inner ℝ ω y : ℂ)) * φ ω) =
      (𝓕 φ) ((1 / (2 * Real.pi)) • y) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [inner_smul_right, smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma integrable_fourier_scaled_pi {m : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Integrable (fun y : Fin m → ℝ ↦
      (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)) volume := by
  let r : ℝ := 1 / (2 * Real.pi)
  have hr : r ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hscale : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ (𝓕 φ) (r • z)) volume :=
    (𝓕 φ).integrable.comp_smul hr
  have mp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  exact (mp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding).mpr
    hscale

private lemma integral_fourier_scaled_pi {m : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    (∫ y : Fin m → ℝ, (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)) =
      (2 * Real.pi : ℂ) ^ m * φ 0 := by
  let r : ℝ := (2 * Real.pi)⁻¹
  have hr0 : 0 < 2 * Real.pi := by positivity
  have hr : r ≠ 0 := inv_ne_zero hr0.ne'
  have mp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  have h1 : (∫ y : Fin m → ℝ, (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)) =
      ∫ z : EuclideanSpace ℝ (Fin m), (𝓕 φ) (r • z) := by
    simp only [one_div]
    exact mp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding
      (fun z ↦ (𝓕 φ) (r • z))
  rw [h1]
  have hmap : (∫ z : EuclideanSpace ℝ (Fin m), (𝓕 φ) (r • z)) =
      ∫ w : EuclideanSpace ℝ (Fin m), (𝓕 φ) w ∂(Measure.map (r • ·) volume) :=
    (integral_map (measurable_const_smul r).aemeasurable
      (𝓕 φ).continuous.aestronglyMeasurable).symm
  rw [hmap, Measure.map_addHaar_smul volume hr, finrank_euclideanSpace_fin]
  have habs : |(r ^ m)⁻¹| = (2 * Real.pi) ^ m := by
    rw [← inv_pow, inv_inv, abs_of_pos (pow_pos hr0 m)]
  rw [habs, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr0.le m),
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  have hinv0 : (∫ w : EuclideanSpace ℝ (Fin m), (𝓕 φ) w) = 𝓕⁻ (𝓕 (φ : _ → ℂ)) 0 := by
    rw [Real.fourierInv_eq]
    simp [SchwartzMap.fourier_coe]
  rw [hinv0, φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable]

private def extendZeroLastLM {m : ℕ} (r : Fin (m + 1)) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  Fin.lastCases 0 LinearMap.proj r

private lemma extendZeroLastLM_apply {m : ℕ} (r : Fin (m + 1)) (y : Fin m → ℝ) :
    extendZeroLastLM r y = extendZeroLastRing y r := by
  induction r using Fin.lastCases <;> simp [extendZeroLastLM, extendZeroLastRing]

private lemma ae_pairwise_neg_extendZeroLast_ne (m : ℕ) :
    ∀ᵐ y : Fin m → ℝ ∂volume,
      Pairwise (fun r s : Fin (m + 1) ↦ -extendZeroLastRing y r ≠ -extendZeroLastRing y s) := by
  let S : Set (Fin (m + 1) × Fin (m + 1)) := {p | p.1 ≠ p.2}
  have hker_null : ∀ p ∈ S,
      volume (LinearMap.ker (extendZeroLastLM p.1 - extendZeroLastLM p.2) : Set (Fin m → ℝ)) =
        0 := by
    rintro ⟨r, s⟩ (hrs : r ≠ s)
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hzero : ∀ y : Fin m → ℝ, (extendZeroLastLM r - extendZeroLastLM s) y = 0 := fun y ↦
      LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    induction r using Fin.lastCases with
    | last =>
      induction s using Fin.lastCases with
      | last => exact hrs rfl
      | cast j =>
        have hval := hzero (Pi.single j 1)
        simp [extendZeroLastLM_apply, extendZeroLastRing] at hval
    | cast i =>
      induction s using Fin.lastCases with
      | last =>
        have hval := hzero (Pi.single i 1)
        simp [extendZeroLastLM_apply, extendZeroLastRing] at hval
      | cast j =>
        have hij : i ≠ j := fun h ↦ hrs (congr_arg Fin.castSucc h)
        have hval := hzero (Pi.single i 1)
        simp [extendZeroLastLM_apply, extendZeroLastRing, Pi.single_eq_of_ne hij.symm] at hval
  have hunion_null :
      volume (⋃ p ∈ S,
        (LinearMap.ker (extendZeroLastLM p.1 - extendZeroLastLM p.2) : Set (Fin m → ℝ))) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff S.toFinite.countable).mpr hker_null
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hunion_null
  simp only [Set.mem_ofPred_eq, Pairwise] at hy
  push Not at hy
  obtain ⟨r, s, hrs, heq⟩ := hy
  have hp : (r, s) ∈ S := hrs
  refine Set.mem_biUnion hp ?_
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, extendZeroLastLM_apply,
    extendZeroLastLM_apply]
  linarith

private lemma continuous_fourier_scaled_pi {m : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Continuous (fun y : Fin m → ℝ ↦ (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)) := by
  have htoLp : Continuous (fun y : Fin m → ℝ ↦ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))) :=
    PiLp.continuous_toLp 2 _
  exact (𝓕 φ).continuous.comp ((continuous_const_smul (1 / (2 * Real.pi))).comp htoLp)

private lemma measurable_heaviside_exp_term {m : ℕ} (σ : Fin m → ℝ)
    (π : Equiv.Perm (Fin (m + 1))) (ε : ℝ) :
    Measurable (fun y : Fin m → ℝ ↦
      (∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
        Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))) := by
  have hm1 : Measurable (fun y : Fin m → ℝ ↦
      ∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) :=
    Finset.measurable_prod _ fun k _ ↦ Complex.continuous_ofReal.measurable.comp
      (measurable_heaviside.comp (measurable_const.mul
        (((continuous_apply k).comp
          (tauPermInvRing ℝ π).continuous_of_finiteDimensional).measurable)))
  have hc_abs : Continuous (fun y : Fin m → ℝ ↦ ∑ k : Fin m, |tauPermInvRing ℝ π y k|) :=
    continuous_finsetSum _ fun k _ ↦ continuous_abs.comp
      ((continuous_apply k).comp (tauPermInvRing ℝ π).continuous_of_finiteDimensional)
  have hc2 : Continuous (fun y : Fin m → ℝ ↦
      Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hc_abs))
  exact hm1.mul hc2.measurable

/-- Exact finite-`ε` proper-time and Fourier representation of the regulated eikonal kernel paired
against a Schwartz test function `φ`. -/
theorem integral_eikonalKernel_mul_schwartz_eq {m : ℕ} (σ : Fin m → ℝ)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ ω : EuclideanSpace ℝ (Fin m), eikonalKernel σ ε ω * φ ω) =
      ((-Complex.I) ^ m * ((∏ k : Fin m, σ k : ℝ) : ℂ)) *
        ∫ y : Fin m → ℝ,
          (∑ π : Equiv.Perm (Fin (m + 1)),
            (∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
              Complex.exp
                (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))) *
            (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y) := by
  let A : Equiv.Perm (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) → Fin m → ℝ :=
    fun π ω k ↦ ∑ j : Fin (m + 1), if j.val ≤ k.val then extendZeroSum ω (π j) else 0
  have hA_cont : ∀ π k, Continuous (fun ω ↦ A π ω k) := fun π k ↦
    continuous_finsetSum _ fun j _ ↦ by
      by_cases h : j.val ≤ k.val <;> simp [h, continuous_extendZeroSum, continuous_const]
  have hterm_int : ∀ π : Equiv.Perm (Fin (m + 1)),
      Integrable (fun ω : EuclideanSpace ℝ (Fin m) ↦
        (∏ k : Fin m, (1 : ℂ) /
          ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ))) * φ ω) := by
    intro π
    refine (φ.integrable.norm.const_mul ((1 / ε) ^ m)).mono' ?_
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ φ.continuous)
      refine continuous_finsetProd _ fun k _ ↦ ?_
      have hden : Continuous (fun ω ↦ (A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ)) :=
        (Complex.continuous_ofReal.comp (hA_cont π k)).add continuous_const
      exact Continuous.div continuous_const hden (fun ω ↦ add_I_mul_ne_zero hε (hσ k))
    · rw [norm_mul, norm_prod]
      have hprod_le : (∏ k : Fin m,
          ‖(1 : ℂ) / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ))‖) ≤ (1 / ε) ^ m := by
        calc
          _ ≤ ∏ _k : Fin m, (1 / ε) := by
            gcongr with k _
            exact norm_inv_add_I_mul_le hε (hσ k)
          _ = (1 / ε) ^ m := by simp
      exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  have hsum_ω : (∫ ω : EuclideanSpace ℝ (Fin m), eikonalKernel σ ε ω * φ ω) =
      ∑ π : Equiv.Perm (Fin (m + 1)),
        ∫ ω : EuclideanSpace ℝ (Fin m),
          (∏ k : Fin m, (1 : ℂ) / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ))) * φ ω := by
    simp_rw [eikonalKernel_apply, Finset.sum_mul]
    exact integral_finsetSum _ fun π _ ↦ hterm_int π
  rw [hsum_ω]
  let Cσ : ℂ := (-Complex.I) ^ m * ((∏ k : Fin m, σ k : ℝ) : ℂ)
  have hπ_eq : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∫ ω : EuclideanSpace ℝ (Fin m),
        (∏ k : Fin m, (1 : ℂ) / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ))) * φ ω) =
      Cσ * ∫ y : Fin m → ℝ,
        ((∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
          Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))) *
          (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y) := by
    intro π
    have hpoint : ∀ ω : EuclideanSpace ℝ (Fin m),
        (∏ k : Fin m, (1 : ℂ) / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ))) * φ ω =
          Cσ * ∫ τ : Fin m → ℝ,
            ((∏ k : Fin m, (heaviside (-σ k * τ k) : ℂ)) *
              Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |τ k| : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (inner ℝ ω (WithLp.toLp 2 (tauPermMap π τ)) : ℂ))) *
              φ ω := by
      intro ω
      have hfac : ∀ k : Fin m,
          (1 : ℂ) / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ)) =
            (-Complex.I * (σ k : ℂ)) * ∫ t : ℝ,
              (heaviside (-σ k * t) : ℂ) *
                Complex.exp
                  (-Complex.I * (A π ω k : ℂ) * (t : ℂ) - (ε : ℂ) * ((|t| : ℝ) : ℂ)) := by
        intro k
        have hs := congr_arg (-Complex.I * ·) (schwingerZeroInt hε (A π ω k) (σ k) (hσ k))
        have hI : -Complex.I * (Complex.I / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ))) =
            (1 : ℂ) / ((A π ω k : ℂ) + Complex.I * (σ k : ℂ) * (ε : ℂ)) := by
          rw [← mul_div_assoc, neg_mul, Complex.I_mul_I, neg_neg]
        rw [hI, ← mul_assoc] at hs
        exact hs.symm
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib]
      have hCσ : (∏ k : Fin m, (-Complex.I * (σ k : ℂ))) = Cσ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.ofReal_prod]
      rw [hCσ, ← MeasureTheory.integral_fin_nat_prod_volume_eq_prod, mul_assoc,
        ← integral_mul_const]
      congr 2; ext τ
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      have hexp : (∑ k : Fin m,
          (-Complex.I * (A π ω k : ℂ) * (τ k : ℂ) - (ε : ℂ) * ((|τ k| : ℝ) : ℂ))) =
          -(ε : ℂ) * ((∑ k : Fin m, |τ k| : ℝ) : ℂ) +
            (-Complex.I * (inner ℝ ω (WithLp.toLp 2 (tauPermMap π τ)) : ℂ)) := by
        rw [Finset.sum_sub_distrib, ← sum_prefix_extendZeroSum_mul_eq_inner ω π τ]
        dsimp only [A]
        push_cast
        simp_rw [mul_assoc, ← Finset.mul_sum]
        ring
      rw [hexp, Complex.exp_add, ← mul_assoc]
    simp_rw [hpoint]
    rw [integral_const_mul]
    congr 1
    let K : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) → ℂ := fun ω τ ↦
      ((∏ k : Fin m, (heaviside (-σ k * τ k) : ℂ)) *
        Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |τ k| : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (inner ℝ ω (WithLp.toLp 2 (tauPermMap π τ)) : ℂ))) * φ ω
    have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
      have hτ_dom : Integrable (fun τ : Fin m → ℝ ↦ ∏ k : Fin m, Real.exp (-ε * |τ k|)) :=
        MeasureTheory.Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_abs hε)
      refine (φ.integrable.norm.mul_prod hτ_dom).mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
      · refine Measurable.aestronglyMeasurable ?_
        have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦
            ∏ k : Fin m, (heaviside (-σ k * p.2 k) : ℂ)) :=
          Finset.measurable_prod _ fun k _ ↦ Complex.continuous_ofReal.measurable.comp
            (measurable_heaviside.comp (measurable_const.mul ((measurable_pi_apply k).comp
              measurable_snd)))
        have hc_abs : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦
            ∑ k : Fin m, |p.2 k|) :=
          continuous_finsetSum _ fun k _ ↦
            continuous_abs.comp ((continuous_apply k).comp continuous_snd)
        have hc_exp1 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦
            Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |p.2 k| : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hc_abs))
        have hc_map : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦
            WithLp.toLp 2 (tauPermMap π p.2)) :=
          (PiLp.continuous_toLp 2 _).comp
            ((tauPermMap π).continuous_of_finiteDimensional.comp continuous_snd)
        have hc_in : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦
            inner ℝ p.1 (WithLp.toLp 2 (tauPermMap π p.2))) :=
          continuous_inner.comp (continuous_fst.prodMk hc_map)
        have hc_exp2 : Continuous (fun p : EuclideanSpace ℝ (Fin m) × (Fin m → ℝ) ↦
            Complex.exp (-Complex.I * (inner ℝ p.1 (WithLp.toLp 2 (tauPermMap π p.2)) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hc_in))
        exact ((hm1.mul hc_exp1.measurable).mul hc_exp2.measurable).mul
          (φ.continuous.measurable.comp measurable_fst)
      · dsimp only [Function.uncurry, K]
        rw [norm_mul, norm_mul, norm_mul, norm_prod, Complex.norm_exp, Complex.norm_exp]
        have hθ : (∏ k : Fin m, ‖(heaviside (-σ k * p.2 k) : ℂ)‖) ≤ 1 := by
          calc
            _ ≤ ∏ _k : Fin m, (1 : ℝ) := by
              gcongr with k _
              simpa [Complex.norm_real] using norm_heaviside_le_one (-σ k * p.2 k)
            _ = 1 := Finset.prod_const_one
        have hre1 : (-(ε : ℂ) * ((∑ k : Fin m, |p.2 k| : ℝ) : ℂ)).re =
            ∑ k : Fin m, (-ε * |p.2 k|) := by
          simp [Finset.mul_sum]
        have hre2 : (-Complex.I * (inner ℝ p.1 (WithLp.toLp 2 (tauPermMap π p.2)) : ℂ)).re = 0 :=
          by simp
        rw [hre1, hre2, Real.exp_zero, mul_one, Real.exp_sum]
        calc
          ((∏ k : Fin m, ‖(heaviside (-σ k * p.2 k) : ℂ)‖) *
              ∏ k : Fin m, Real.exp (-ε * |p.2 k|)) * ‖φ p.1‖
            ≤ (1 * ∏ k : Fin m, Real.exp (-ε * |p.2 k|)) * ‖φ p.1‖ := by gcongr
          _ = ‖φ p.1‖ * ∏ k : Fin m, Real.exp (-ε * |p.2 k|) := by ring
    rw [MeasureTheory.integral_integral_swap hK_int]
    have hinner_eval : ∀ τ : Fin m → ℝ,
        (∫ ω : EuclideanSpace ℝ (Fin m), K ω τ) =
          ((∏ k : Fin m, (heaviside (-σ k * τ k) : ℂ)) *
            Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |τ k| : ℝ) : ℂ))) *
            (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 (tauPermMap π τ)) := by
      intro τ
      simp only [K, mul_assoc]
      rw [integral_const_mul, integral_const_mul, integral_exp_neg_I_inner_schwartz]
    simp_rw [hinner_eval]
    have mp_inv := measurePreserving_tauPermInv π
    rw [← mp_inv.integral_comp (tauPermMeasurableEquiv π).symm.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsymm : (tauPermMeasurableEquiv π).symm y = tauPermInvRing ℝ π y := rfl
    have hfwd : tauPermMap π (tauPermInvRing ℝ π y) = y :=
      LinearMap.congr_fun (tauPermMapRing_comp_tauPermInvRing ℝ π) y
    rw [hsymm, hfwd]
  simp_rw [hπ_eq, ← Finset.mul_sum]
  congr 1
  have hy_int : ∀ π : Equiv.Perm (Fin (m + 1)),
      Integrable (fun y : Fin m → ℝ ↦
        ((∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
          Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))) *
          (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)) := by
    intro π
    refine (integrable_fourier_scaled_pi φ).norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact ((measurable_heaviside_exp_term σ π ε).mul
        (continuous_fourier_scaled_pi φ).measurable).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_prod, Complex.norm_exp]
      have hθ : (∏ k : Fin m, ‖(heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)‖) ≤ 1 := by
        calc
          _ ≤ ∏ _k : Fin m, (1 : ℝ) := by
            gcongr with k _
            simpa [Complex.norm_real] using norm_heaviside_le_one (-σ k * tauPermInvRing ℝ π y k)
          _ = 1 := Finset.prod_const_one
      have hre : (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ)).re ≤ 0 := by
        have hnonneg : 0 ≤ ∑ k : Fin m, |tauPermInvRing ℝ π y k| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith
      have hexp :
          Real.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ)).re ≤ 1 :=
        Real.exp_le_one_iff.mpr hre
      calc
        ((∏ k : Fin m, ‖(heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)‖) *
            Real.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ)).re) *
            ‖(𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)‖
          ≤ (1 * 1) * ‖(𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)‖ := by gcongr
        _ = ‖(𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)‖ := by ring
  rw [← integral_finsetSum _ fun π _ ↦ hy_int π]
  simp_rw [Finset.sum_mul]

/-- **Generalized Eikonal Identity** (`eq:MagicEikonalIdGeneralised`): paired against any Schwartz
test function `φ` on the momentum-conserving hyperplane `ω_0 + ⋯ + ω_m = 0`, the regulated eikonal
kernel with propagator signs `σ_k = ±1` converges as `ε → 0⁺` to
`(∏ k, σ_k) ϕ(g) (-2π i)^m φ(0)`. -/
theorem tendsto_integral_eikonalKernel_schwartz {m : ℕ} (σ : Fin m → ℝ)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Tendsto (fun ε : ℝ ↦ ∫ ω : EuclideanSpace ℝ (Fin m), eikonalKernel σ ε ω * φ ω)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((∏ k : Fin m, σ k : ℝ) : ℂ) * (causalChainExtCount σ : ℂ) *
        (-2 * (Real.pi : ℂ) * Complex.I) ^ m * φ 0)) := by
  let G : (Fin m → ℝ) → ℂ := fun y ↦ (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y)
  have hG_meas : Measurable G := (continuous_fourier_scaled_pi φ).measurable
  let F : ℝ → (Fin m → ℝ) → ℂ := fun ε y ↦
    (∑ π : Equiv.Perm (Fin (m + 1)),
      (∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
        Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))) * G y
  let F₀ : (Fin m → ℝ) → ℂ := fun y ↦
    (∑ π : Equiv.Perm (Fin (m + 1)),
      ∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) * G y
  let bound : (Fin m → ℝ) → ℝ := fun y ↦
    (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℝ) * ‖G y‖
  have hbound_int : Integrable bound volume :=
    (integrable_fourier_scaled_pi φ).norm.const_mul _
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) volume := fun ε ↦
    ((Finset.measurable_sum _ fun π _ ↦
      measurable_heaviside_exp_term σ π ε).mul hG_meas).aestronglyMeasurable
  have hF_dom : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ y : Fin m → ℝ ∂volume, ‖F ε y‖ ≤ bound y := by
    refine eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      Filter.Eventually.of_forall fun y ↦ ?_
    dsimp only [F, bound]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖∑ π : Equiv.Perm (Fin (m + 1)),
          (∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
            Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))‖
        ≤ ∑ π : Equiv.Perm (Fin (m + 1)),
            ‖(∏ k : Fin m, (heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)) *
              Complex.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _π : Equiv.Perm (Fin (m + 1)), (1 : ℝ) := by
        refine Finset.sum_le_sum fun π _ ↦ ?_
        rw [norm_mul, norm_prod, Complex.norm_exp]
        have hθ : (∏ k : Fin m, ‖(heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)‖) ≤ 1 := by
          calc
            _ ≤ ∏ _k : Fin m, (1 : ℝ) := by
              gcongr with k _
              simpa [Complex.norm_real] using norm_heaviside_le_one (-σ k * tauPermInvRing ℝ π y k)
            _ = 1 := Finset.prod_const_one
        have hre : (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ)).re ≤ 0 := by
          have hnonneg : 0 ≤ ∑ k : Fin m, |tauPermInvRing ℝ π y k| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero]
          nlinarith
        calc
          (∏ k : Fin m, ‖(heaviside (-σ k * (tauPermInvRing ℝ π y k)) : ℂ)‖) *
              Real.exp (-(ε : ℂ) * ((∑ k : Fin m, |tauPermInvRing ℝ π y k| : ℝ) : ℂ)).re
            ≤ 1 * 1 := mul_le_mul hθ (Real.exp_le_one_iff.mpr hre) (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      _ = (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℝ) := by simp
  have hF_lim :
      ∀ᵐ y : Fin m → ℝ ∂volume, Tendsto (fun ε : ℝ ↦ F ε y) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ y)) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hc : Continuous (fun ε : ℝ ↦ F ε y) := by
      dsimp only [F]
      refine (continuous_finsetSum _ fun π _ ↦ continuous_const.mul ?_).mul continuous_const
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.neg).mul continuous_const)
    have h0 : F 0 y = F₀ y := by simp [F, F₀]
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdct : Tendsto (fun ε : ℝ ↦ ∫ y : Fin m → ℝ, F ε y) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y : Fin m → ℝ, F₀ y)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall hF_meas) hF_dom hbound_int hF_lim
  have hF₀_eval : (∫ y : Fin m → ℝ, F₀ y) =
      (causalChainExtCount σ : ℂ) * ((2 * Real.pi : ℂ) ^ m * φ 0) := by
    have hae : F₀ =ᵐ[volume] fun y : Fin m → ℝ ↦
        (causalChainExtCount σ : ℂ) * (𝓕 φ) ((1 / (2 * Real.pi)) • WithLp.toLp 2 y) := by
      filter_upwards [ae_pairwise_neg_extendZeroLast_ne m] with y hy
      dsimp only [F₀]
      congr 1
      have hstep : ∀ π : Equiv.Perm (Fin (m + 1)), ∀ k : Fin m,
          tauPermInvRing ℝ π y k =
            (-extendZeroLastRing y (π k.succ)) - (-extendZeroLastRing y (π k.castSucc)) := by
        intro π k
        simp only [tauPermInvRing, LinearMap.coe_mk, AddHom.coe_mk]; ring
      simp_rw [hstep]
      have hreal := congr_arg (Complex.ofReal : ℝ → ℂ)
        (sum_perm_chainHeaviside σ hσ (fun r ↦ -extendZeroLastRing y r) hy)
      simpa [Complex.ofReal_sum, Complex.ofReal_prod] using hreal
    rw [integral_congr_ae hae, integral_const_mul, integral_fourier_scaled_pi]
  rw [hF₀_eval] at hdct
  have hconst_lim := hdct.const_mul ((-Complex.I) ^ m * ((∏ k : Fin m, σ k : ℝ) : ℂ))
  have halg : ((-Complex.I) ^ m * ((∏ k : Fin m, σ k : ℝ) : ℂ)) *
      ((causalChainExtCount σ : ℂ) * ((2 * Real.pi : ℂ) ^ m * φ 0)) =
      ((∏ k : Fin m, σ k : ℝ) : ℂ) * (causalChainExtCount σ : ℂ) *
        (-2 * (Real.pi : ℂ) * Complex.I) ^ m * φ 0 := by
    have hpow : (-Complex.I) ^ m * (2 * (Real.pi : ℂ)) ^ m =
        (-2 * (Real.pi : ℂ) * Complex.I) ^ m := by
      rw [← mul_pow]; ring
    calc
      ((-Complex.I) ^ m * ((∏ k : Fin m, σ k : ℝ) : ℂ)) *
          ((causalChainExtCount σ : ℂ) * ((2 * Real.pi : ℂ) ^ m * φ 0))
        = ((∏ k : Fin m, σ k : ℝ) : ℂ) * (causalChainExtCount σ : ℂ) *
            ((-Complex.I) ^ m * (2 * (Real.pi : ℂ)) ^ m) * φ 0 := by
          push_cast; ring
      _ = ((∏ k : Fin m, σ k : ℝ) : ℂ) * (causalChainExtCount σ : ℂ) *
            (-2 * (Real.pi : ℂ) * Complex.I) ^ m * φ 0 := by rw [hpow]
  rw [halg] at hconst_lim
  exact hconst_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
    (integral_eikonalKernel_mul_schwartz_eq σ hσ φ hε).symm)

/-- **Saotome–Akhoury Feynman Eikonal Identity**: for the all-plus Feynman prescription
`σ = fun _ ↦ 1`, the regulated eikonal kernel paired against any Schwartz test function `φ`
converges as `ε → 0⁺` to `(-2π i)^m φ(0)`. -/
theorem tendsto_integral_feynman_eikonal_schwartz {m : ℕ}
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Tendsto (fun ε : ℝ ↦
        ∫ ω : EuclideanSpace ℝ (Fin m), eikonalKernel (fun _ : Fin m ↦ (1 : ℝ)) ε ω * φ ω)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-2 * (Real.pi : ℂ) * Complex.I) ^ m * φ 0)) := by
  simpa using tendsto_integral_eikonalKernel_schwartz (fun _ : Fin m ↦ (1 : ℝ))
    (fun _ ↦ Or.inl rfl) φ

/-- Non-vacuity verification on the canonical Gaussian Schwartz function `e^{-‖ω‖²}` for `m = 2`
and mixed retarded/advanced signs `σ = ![1, -1]` (`causalChainExtCount = 2`): the limit exists and
is strictly non-zero (`8 π²`). -/
theorem tendsto_integral_eikonalKernel_gaussian_two :
    let φ : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
      SchwartzMap.gaussian (b := (1 : ℂ)) (by simp)
    Tendsto (fun ε : ℝ ↦
        ∫ ω : EuclideanSpace ℝ (Fin 2), eikonalKernel (![1, -1] : Fin 2 → ℝ) ε ω * φ ω)
      (𝓝[>] (0 : ℝ))
      (𝓝 (8 * (Real.pi : ℂ) ^ 2)) ∧
      (8 * (Real.pi : ℂ) ^ 2 : ℂ) ≠ 0 := by
  intro φ
  refine ⟨?_, ?_⟩
  · have hσ : ∀ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k = 1 ∨ (![1, -1] : Fin 2 → ℝ) k = -1 := by
      intro k; fin_cases k <;> simp
    have hlim := tendsto_integral_eikonalKernel_schwartz (![1, -1] : Fin 2 → ℝ) hσ φ
    have hprod : (∏ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k) = -1 := by
      simp [Fin.prod_univ_two]
    have hφ0 : φ 0 = 1 := by
      simp [φ, SchwartzMap.gaussian_apply]
    have heval : (((∏ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k : ℝ) : ℂ) *
        (causalChainExtCount (![1, -1] : Fin 2 → ℝ) : ℂ) *
        (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * φ 0) = 8 * (Real.pi : ℂ) ^ 2 := by
      rw [hprod, causalChainExtCount_two_one_neg_one, hφ0]
      push_cast
      linear_combination (-4 * (Real.pi : ℂ) ^ 2 * 2) * Complex.I_sq
    rwa [heval] at hlim
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

end Papers.arxiv_2609_40291
