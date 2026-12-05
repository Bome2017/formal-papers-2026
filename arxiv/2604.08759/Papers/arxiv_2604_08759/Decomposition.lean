module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Chao Tian, Krishna
   Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
   Constraints", arXiv:2604.08759 (v1), https://arxiv.org/abs/2604.08759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.DegreeSequence
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2604_08759.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alphabet Transport, $T$-Hot Representability, $P_X$ Decomposition, and Basis $P_m^{(1)}$

Formalization of Sections 5.1–5.2 and Appendices A–C.1 of Yu-Shin Huang, Chao Tian, and Krishna
Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
Constraints" (`arXiv:2604.08759v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Alphabet transport and sorting**: `transportScheme`, `transportDecoder`,
  `isValidScheme_transport`, `alphaBoundedTotalSum_transport`, `cappedColSum_transport`,
  `worstCaseFalseAlarm_transport`, `worstCaseMissDetection_transport`, `sum_min_comp_equiv`,
  `sortedFinEquiv`, `monotone_comp_sortedFinEquiv`, `isProbDist_comp_sortedFinEquiv`.
- **$T$-hot representability**: `THotVec`, `tHotVecEquivPowersetCard`, `IsTHotRepresentable`,
  `isTHotRepresentable_iff_mem_uniformDegreeCone`, `tHotRepresentable_iff_mul_le_sum`.
- **Three-way decomposition of $P_X$**: `capVec`, `tildeK`, `decompK`, `decompLevelY`,
  `decompPX1`, `decompPX2`, `decompPX3`, `decompPX1_add_decompPX2_add_decompPX3`,
  `decompPX1_add_decompPX2_eq_capVec`, `isTHotRepresentable_decompPX1`, `decompPX2_eq_zero_iff`,
  `decomp_case_eq`.
- **Structural-basis construction $P_m^{(1)}$**: `structuralSupportKeys`,
  `card_structuralSupportKeys_inter_preimageX`, `pm1OfWeights`, `pm1`, `pm1_nonneg`,
  `pm1_eq_zero_of_decoder_ne`, `pm1_zeroReducedKey`, `xMarginal_pm1`, `sum_pm1_preimageX`,
  `zMarginal_pm1_eq`, `sum_zMarginal_pm1_preimageX`.

## Source correspondence (`opt_multibit_WM.tex`, `v1`)

- Section 5.1 (nondecreasing ordering WLOG): `transportScheme`, `transportDecoder`,
  `sortedFinEquiv`, `monotone_comp_sortedFinEquiv`.
- Section 5.1 (Def. 8, Lem. 1, Alg. 1) & Appendix A: `THotVec`, `tHotVecEquivPowersetCard`,
  `IsTHotRepresentable`, `isTHotRepresentable_iff_mem_uniformDegreeCone`,
  `tHotRepresentable_iff_mul_le_sum`.
- Section 5.1 (Prop. 3) & Appendix B (Alg. 2): `capVec`, `tildeK`, `decompK`, `decompLevelY`,
  `decompPX1`, `decompPX2`, `decompPX3`, `isTHotRepresentable_decompPX1`, `decomp_case_eq`.
- Section 5.2 (Prop. 4, Alg. 2bis) & Appendix C.1: `structuralSupportKeys`,
  `card_structuralSupportKeys_inter_preimageX`, `pm1OfWeights`, `pm1`, `xMarginal_pm1`,
  `zMarginal_pm1_eq`, `sum_zMarginal_pm1_preimageX`.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory
open TauCeti.UniformHypergraph
  (edgeIndicator edgeIndicator_apply sum_edgeIndicator uniformDegreeCone
    zero_mem_uniformDegreeCone mem_uniformDegreeCone_iff_nonneg_and_mul_le_sum)

namespace Papers.arxiv_2604_08759

/-! ### Alphabet Transport and Tuple Sorting -/

section TransportAndSorting

variable {𝒳 𝒴 𝒵 : Type*} {T : ℕ}

/-- Transport a message-indexed family of joint distributions along a bijection `e : 𝒴 ≃ 𝒳`. -/
def transportScheme (e : 𝒴 ≃ 𝒳) (P_m : Fin T → 𝒴 × 𝒵 → ℝ) (m : Fin T) (p : 𝒳 × 𝒵) : ℝ :=
  P_m m (e.symm p.1, p.2)

/-- Unfolding formula for `transportScheme`. -/
lemma transportScheme_def (e : 𝒴 ≃ 𝒳) (P_m : Fin T → 𝒴 × 𝒵 → ℝ) :
    transportScheme e P_m = fun m p ↦ P_m m (e.symm p.1, p.2) := rfl

/-- Pointwise evaluation of `transportScheme`. -/
@[simp, grind =]
lemma transportScheme_apply (e : 𝒴 ≃ 𝒳) (P_m : Fin T → 𝒴 × 𝒵 → ℝ) (m : Fin T) (p : 𝒳 × 𝒵) :
    transportScheme e P_m m p = P_m m (e.symm p.1, p.2) := rfl

/-- Transport a watermarking decoder along a bijection `e : 𝒴 ≃ 𝒳`. -/
def transportDecoder (e : 𝒴 ≃ 𝒳) (γ : WatermarkingDecoder 𝒴 𝒵 T) :
    WatermarkingDecoder 𝒳 𝒵 T :=
  fun x ζ ↦ γ (e.symm x) ζ

/-- Unfolding formula for `transportDecoder`. -/
lemma transportDecoder_def (e : 𝒴 ≃ 𝒳) (γ : WatermarkingDecoder 𝒴 𝒵 T) :
    transportDecoder e γ = fun x ζ ↦ γ (e.symm x) ζ := rfl

/-- Pointwise evaluation of `transportDecoder`. -/
@[simp, grind =]
lemma transportDecoder_apply (e : 𝒴 ≃ 𝒳) (γ : WatermarkingDecoder 𝒴 𝒵 T) (x : 𝒳) (ζ : 𝒵) :
    transportDecoder e γ x ζ = γ (e.symm x) ζ := rfl

/-- The $\mathcal{X}$-marginal of `transportScheme e P_m m` is `xMarginal (P_m m) ∘ e.symm`. -/
lemma xMarginal_transportScheme [Fintype 𝒵] (e : 𝒴 ≃ 𝒳) (P_m : Fin T → 𝒴 × 𝒵 → ℝ)
    (m : Fin T) :
    xMarginal (transportScheme e P_m m) = xMarginal (P_m m) ∘ e.symm := by
  ext x; simp only [xMarginal_apply, transportScheme_apply, Function.comp_apply]

/-- The $\mathcal{Z}$-marginal of `transportScheme e P_m m` coincides with `zMarginal (P_m m)`. -/
lemma zMarginal_transportScheme [Fintype 𝒳] [Fintype 𝒴] (e : 𝒴 ≃ 𝒳)
    (P_m : Fin T → 𝒴 × 𝒵 → ℝ) (m : Fin T) :
    zMarginal (transportScheme e P_m m) = zMarginal (P_m m) := by
  ext ζ; simp only [zMarginal_apply, transportScheme_apply]
  exact Equiv.sum_comp e.symm (fun y ↦ P_m m (y, ζ))

/-- Bijection equivalence for scheme validity under `transportScheme`. -/
lemma isValidScheme_transport_iff [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (e : 𝒴 ≃ 𝒳)
    (P_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒴 × 𝒵 → ℝ) :
    IsValidScheme P_X P_Z (transportScheme e P_m) ↔ IsValidScheme (P_X ∘ e) P_Z P_m := by
  simp only [isValidScheme_def, zMarginal_transportScheme]
  refine and_congr Iff.rfl (forall_congr' fun m ↦ and_congr ?_ (and_congr ?_ Iff.rfl))
  · have hcomp : transportScheme e P_m m =
        P_m m ∘ ⇑(e.symm.prodCongr (Equiv.refl 𝒵)) := by ext ⟨x, ζ⟩; simp
    rw [hcomp, isProbDist_comp_equiv_iff (e.symm.prodCongr (Equiv.refl 𝒵))]
  · rw [xMarginal_transportScheme]
    exact ⟨fun h ↦ by ext y; simpa using congr_fun h (e y),
      fun h ↦ by ext x; simpa using congr_fun h (e.symm x)⟩

/-- Transporting a valid scheme for `P_X ∘ e` along `e : 𝒴 ≃ 𝒳` yields a valid scheme for `P_X`.
-/
theorem isValidScheme_transport [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (e : 𝒴 ≃ 𝒳)
    {P_X : 𝒳 → ℝ} {P_Z : 𝒵 → ℝ} {P_m : Fin T → 𝒴 × 𝒵 → ℝ}
    (hScheme : IsValidScheme (P_X ∘ e) P_Z P_m) :
    IsValidScheme P_X P_Z (transportScheme e P_m) :=
  (isValidScheme_transport_iff e P_X P_Z P_m).mpr hScheme

/-- Bijection invariance of `AlphaBoundedTotalSum` under `transportDecoder`. -/
lemma alphaBoundedTotalSum_transport_iff [Fintype 𝒵] (e : 𝒴 ≃ 𝒳) (P_Z : 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒴 𝒵 T) (α : ℝ) :
    AlphaBoundedTotalSum P_Z (transportDecoder e γ) α ↔ AlphaBoundedTotalSum P_Z γ α := by
  simp only [alphaBoundedTotalSum_def, transportDecoder_apply]
  exact ⟨fun h y ↦ by simpa using h (e y), fun h x ↦ h (e.symm x)⟩

/-- `AlphaBoundedTotalSum` is preserved by `transportDecoder`. -/
theorem alphaBoundedTotalSum_transport [Fintype 𝒵] (e : 𝒴 ≃ 𝒳) {P_Z : 𝒵 → ℝ}
    {γ : WatermarkingDecoder 𝒴 𝒵 T} {α : ℝ} (h : AlphaBoundedTotalSum P_Z γ α) :
    AlphaBoundedTotalSum P_Z (transportDecoder e γ) α :=
  (alphaBoundedTotalSum_transport_iff e P_Z γ α).mpr h

/-- Bijection invariance of `CappedColSum` under `transportScheme` and `transportDecoder`. -/
lemma cappedColSum_transport_iff [Fintype 𝒵] (e : 𝒴 ≃ 𝒳) (P_X : 𝒳 → ℝ)
    (P_m : Fin T → 𝒴 × 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒴 𝒵 T) (α : ℝ) :
    CappedColSum P_X (transportScheme e P_m) (transportDecoder e γ) α ↔
      CappedColSum (P_X ∘ e) P_m γ α := by
  simp only [cappedColSum_def, transportScheme_apply, transportDecoder_apply, Function.comp_apply]
  exact ⟨fun h m y ↦ by have hy := h m (e y); simp only [e.symm_apply_apply] at hy; exact hy,
    fun h m x ↦ by have hx := h m (e.symm x); simp only [e.apply_symm_apply] at hx; exact hx⟩

/-- `CappedColSum` is preserved by `transportScheme` and `transportDecoder`. -/
theorem cappedColSum_transport [Fintype 𝒵] (e : 𝒴 ≃ 𝒳) {P_X : 𝒳 → ℝ}
    {P_m : Fin T → 𝒴 × 𝒵 → ℝ} {γ : WatermarkingDecoder 𝒴 𝒵 T} {α : ℝ}
    (h : CappedColSum (P_X ∘ e) P_m γ α) :
    CappedColSum P_X (transportScheme e P_m) (transportDecoder e γ) α :=
  (cappedColSum_transport_iff e P_X P_m γ α).mpr h

private lemma iSup_comp_equiv [Finite 𝒳] [Finite 𝒴] (e : 𝒴 ≃ 𝒳) (g : 𝒴 → ℝ) :
    ⨆ x : 𝒳, g (e.symm x) = ⨆ y : 𝒴, g y := by
  by_cases hY : Nonempty 𝒴
  · have : Nonempty 𝒳 := ⟨e (Classical.arbitrary 𝒴)⟩
    refine le_antisymm
      (ciSup_le fun x ↦ le_ciSup (Set.Finite.bddAbove (Set.finite_range g)) (e.symm x))
      (ciSup_le fun y ↦ by
        simpa using le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x ↦ g (e.symm x))) (e y))
  · have : IsEmpty 𝒴 := not_nonempty_iff.mp hY
    have : IsEmpty 𝒳 := e.symm.isEmpty
    simp [iSup_of_empty']

/-- `worstCaseFalseAlarm` is invariant under `transportDecoder`. -/
theorem worstCaseFalseAlarm_transport [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (e : 𝒴 ≃ 𝒳)
    (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒴 𝒵 T) :
    worstCaseFalseAlarm P_Z (transportDecoder e γ) = worstCaseFalseAlarm P_Z γ := by
  rw [worstCaseFalseAlarm_eq_iSup, worstCaseFalseAlarm_eq_iSup]
  simp only [transportDecoder_apply]
  exact iSup_comp_equiv e (fun y ↦ ∑ m : Fin T, ∑ ζ : 𝒵, if γ y ζ = m.succ then P_Z ζ else 0)

/-- `worstCaseMissDetection` is invariant under `transportScheme` and `transportDecoder`. -/
theorem worstCaseMissDetection_transport [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (e : 𝒴 ≃ 𝒳)
    (P_m : Fin T → 𝒴 × 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒴 𝒵 T) :
    worstCaseMissDetection (transportScheme e P_m) (transportDecoder e γ) =
      worstCaseMissDetection P_m γ := by
  rw [worstCaseMissDetection_def, worstCaseMissDetection_def]; congr 1; ext m
  rw [missDetectionError_def, missDetectionError_def]
  simp only [transportScheme_apply, transportDecoder_apply]
  exact Equiv.sum_comp e.symm
    (fun y ↦ ∑ ζ : 𝒵, if γ y ζ ≠ m.succ then P_m m (y, ζ) else 0)

/-- Reindexing $\sum_{y} \min(c, P_X(e(y)))$ along a bijection `e : 𝒴 ≃ 𝒳`. -/
theorem sum_min_comp_equiv [Fintype 𝒳] [Fintype 𝒴] (e : 𝒴 ≃ 𝒳) (c : ℝ) (P_X : 𝒳 → ℝ) :
    ∑ y : 𝒴, min c ((P_X ∘ e) y) = ∑ x : 𝒳, min c (P_X x) :=
  Equiv.sum_comp e (fun x ↦ min c (P_X x))

/-- Canonical bijection from `Fin (Fintype.card 𝒳)` to `𝒳` sorting `P_X : 𝒳 → ℝ` in
nondecreasing order. -/
noncomputable def sortedFinEquiv [Fintype 𝒳] (P_X : 𝒳 → ℝ) : Fin (Fintype.card 𝒳) ≃ 𝒳 :=
  let e₀ := Fintype.equivFin 𝒳
  (Tuple.sort (P_X ∘ e₀.symm)).trans e₀.symm

/-- Unfolding formula for `sortedFinEquiv`. -/
lemma sortedFinEquiv_def [Fintype 𝒳] (P_X : 𝒳 → ℝ) :
    sortedFinEquiv P_X =
      (Tuple.sort (P_X ∘ (Fintype.equivFin 𝒳).symm)).trans (Fintype.equivFin 𝒳).symm :=
  rfl

/-- Precomposing `P_X` with `sortedFinEquiv P_X` produces a nondecreasing tuple. -/
theorem monotone_comp_sortedFinEquiv [Fintype 𝒳] (P_X : 𝒳 → ℝ) :
    Monotone (P_X ∘ sortedFinEquiv P_X) := by
  change Monotone ((P_X ∘ (Fintype.equivFin 𝒳).symm) ∘ Tuple.sort (P_X ∘ (Fintype.equivFin 𝒳).symm))
  exact Tuple.monotone_sort _

/-- Precomposing a probability distribution `P_X` with `sortedFinEquiv P_X` preserves
`IsProbDist`. -/
theorem isProbDist_comp_sortedFinEquiv [Fintype 𝒳] {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) :
    IsProbDist (P_X ∘ sortedFinEquiv P_X) :=
  hPX.comp_equiv (sortedFinEquiv P_X)

end TransportAndSorting

/-! ### $T$-Hot Representability -/

section THotRepresentable

/-- The set $\Omega_T$ of $T$-hot binary vectors in $\{0, 1\}^N$ summing to $T$. -/
def THotVec (N T : ℕ) : Type :=
  {ω : Fin N → ℝ // (∀ i, ω i = 0 ∨ ω i = 1) ∧ ∑ i, ω i = (T : ℝ)}

/-- Extensionality for `THotVec N T`. -/
@[ext]
lemma THotVec.ext {N T : ℕ} {ω₁ ω₂ : THotVec N T} (h : ω₁.1 = ω₂.1) : ω₁ = ω₂ :=
  Subtype.ext h

/-- Every coordinate of a $T$-hot vector is $0$ or $1$. -/
lemma THotVec.zero_or_one {N T : ℕ} (ω : THotVec N T) (i : Fin N) : ω.1 i = 0 ∨ ω.1 i = 1 :=
  ω.2.1 i

/-- The coordinates of a $T$-hot vector sum to $T$. -/
lemma THotVec.sum_eq {N T : ℕ} (ω : THotVec N T) : ∑ i : Fin N, ω.1 i = (T : ℝ) :=
  ω.2.2

/-- Canonical equivalence between `THotVec N T` and $T$-element subsets of `Fin N`. -/
noncomputable def tHotVecEquivPowersetCard (N T : ℕ) :
    THotVec N T ≃ ((Finset.univ : Finset (Fin N)).powersetCard T) := by
  classical
  refine
    { toFun := fun ω ↦ ⟨Finset.univ.filter fun i : Fin N ↦ ω.1 i = 1, ?_⟩
      invFun := fun S ↦ ⟨edgeIndicator ℝ S.1, ?_⟩
      left_inv := fun ω ↦ ?_
      right_inv := fun S ↦ ?_ }
  · let S := Finset.univ.filter fun i : Fin N ↦ ω.1 i = 1
    have hω_ind : ω.1 = edgeIndicator ℝ S := by
      ext i; rw [edgeIndicator_apply]
      by_cases hi : ω.1 i = 1
      · have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        simp [his, hi]
      · have hnot : i ∉ S := fun hm ↦ hi (Finset.mem_filter.mp hm).2
        simp [hnot, (ω.zero_or_one i).resolve_right hi]
    have hcard : (S.card : ℝ) = (T : ℝ) := by
      rw [← sum_edgeIndicator ℝ S, ← hω_ind, ω.sum_eq]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, Nat.cast_injective hcard⟩
  · refine ⟨fun i ↦ ?_, by rw [sum_edgeIndicator, (Finset.mem_powersetCard.mp S.2).2]⟩
    rw [edgeIndicator_apply]; split_ifs <;> simp
  · apply THotVec.ext; ext i; dsimp only; rw [edgeIndicator_apply]
    by_cases hi : ω.1 i = 1
    · have his : i ∈ Finset.univ.filter (fun j : Fin N ↦ ω.1 j = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      simp [his, hi]
    · have hnot : i ∉ Finset.univ.filter (fun j : Fin N ↦ ω.1 j = 1) :=
        fun hm ↦ hi (Finset.mem_filter.mp hm).2
      simp [hnot, (ω.zero_or_one i).resolve_right hi]
  · apply Subtype.ext; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S.1 <;> simp [hi]

/-- Membership in `(tHotVecEquivPowersetCard N T ω).1` holds iff `ω.1 i = 1`. -/
@[simp]
lemma mem_tHotVecEquivPowersetCard {N T : ℕ} (ω : THotVec N T) (i : Fin N) :
    i ∈ (tHotVecEquivPowersetCard N T ω).1 ↔ ω.1 i = 1 := by
  classical
  change i ∈ Finset.univ.filter (fun j : Fin N ↦ ω.1 j = 1) ↔ ω.1 i = 1
  simp

/-- Pointwise evaluation of `(tHotVecEquivPowersetCard N T).symm`. -/
@[simp]
lemma tHotVecEquivPowersetCard_symm_coe {N T : ℕ}
    (S : ((Finset.univ : Finset (Fin N)).powersetCard T)) :
    ((tHotVecEquivPowersetCard N T).symm S).1 = edgeIndicator ℝ S.1 := rfl

/-- Coordinatewise evaluation of `(tHotVecEquivPowersetCard N T).symm`. -/
@[simp]
lemma tHotVecEquivPowersetCard_symm_apply {N T : ℕ}
    (S : ((Finset.univ : Finset (Fin N)).powersetCard T)) (i : Fin N) :
    ((tHotVecEquivPowersetCard N T).symm S).1 i = edgeIndicator ℝ S.1 i := rfl

/-- The indicator of `(tHotVecEquivPowersetCard N T ω).1` recovers `ω.1`. -/
@[simp]
lemma edgeIndicator_tHotVecEquivPowersetCard {N T : ℕ} (ω : THotVec N T) :
    edgeIndicator ℝ (tHotVecEquivPowersetCard N T ω).1 = ω.1 :=
  congrArg Subtype.val ((tHotVecEquivPowersetCard N T).left_inv ω)

noncomputable instance instFintypeTHotVec (N T : ℕ) : Fintype (THotVec N T) :=
  Fintype.ofEquiv _ (tHotVecEquivPowersetCard N T).symm

/-- A vector `a : Fin N → ℝ` is $T$-hot representable if it is a nonnegative weighted sum over
`THotVec N T`. -/
def IsTHotRepresentable (N T : ℕ) (a : Fin N → ℝ) : Prop :=
  ∃ lam : THotVec N T → ℝ, (∀ ω, 0 ≤ lam ω) ∧ a = ∑ ω : THotVec N T, lam ω • ω.1

/-- Unfolding formula for `IsTHotRepresentable`. -/
lemma isTHotRepresentable_def (N T : ℕ) (a : Fin N → ℝ) :
    IsTHotRepresentable N T a =
      ∃ lam : THotVec N T → ℝ, (∀ ω, 0 ≤ lam ω) ∧ a = ∑ ω : THotVec N T, lam ω • ω.1 := rfl

/-- Equivalence between `IsTHotRepresentable N T a` and membership in `uniformDegreeCone T (Fin N)`.
-/
theorem isTHotRepresentable_iff_mem_uniformDegreeCone (N T : ℕ) (a : Fin N → ℝ) :
    IsTHotRepresentable N T a ↔ a ∈ uniformDegreeCone T (Fin N) := by
  let e := tHotVecEquivPowersetCard N T
  let pc : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard T
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨fun S ↦ if hS : S ∈ pc then lam (e.symm ⟨S, hS⟩) else 0, fun S hS ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hmem
      · exact hlam _
      · exact False.elim (hmem hS)
    have hsum1 :
        ∑ ω : THotVec N T, lam ω • ω.1 =
          ∑ S : ↥pc, lam (e.symm S) • edgeIndicator ℝ S.1 := by
      refine (Equiv.sum_comp e.symm (fun ω ↦ lam ω • ω.1)).symm.trans ?_
      exact Finset.sum_congr rfl fun S _ ↦ by rw [tHotVecEquivPowersetCard_symm_coe]
    rw [← Finset.sum_coe_sort pc (fun S ↦
      (if hS : S ∈ pc then lam (e.symm ⟨S, hS⟩) else 0) • edgeIndicator ℝ S)]
    exact (Finset.sum_congr rfl fun S _ ↦ by
      simp only [S.2, ↓reduceDIte, Subtype.eta]).trans hsum1.symm
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun ω ↦ w (e ω).1, fun ω ↦ hw _ (e ω).2, ?_⟩
    have hsum2 :
        ∑ ω : THotVec N T, w (e ω).1 • ω.1 =
          ∑ S : ↥pc, w S.1 • edgeIndicator ℝ S.1 := by
      have hcongr : ∑ ω : THotVec N T, w (e ω).1 • ω.1 =
          ∑ ω : THotVec N T, w (e ω).1 • edgeIndicator ℝ (e ω).1 :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [edgeIndicator_tHotVecEquivPowersetCard]
      rw [hcongr]
      exact Equiv.sum_comp e (fun S : ↥pc ↦ w S.1 • edgeIndicator ℝ S.1)
    rw [hsum2, Finset.sum_coe_sort pc (fun S ↦ w S • edgeIndicator ℝ S)]

/-- Necessary and sufficient criterion for $T$-hot representability when $1 \le T$: coordinatewise
nonnegativity and $(T : \mathbb{R}) \cdot a_i \le \sum_j a_j$ for all $i$. -/
theorem tHotRepresentable_iff_mul_le_sum {N T : ℕ} (hT : 1 ≤ T) (a : Fin N → ℝ) :
    IsTHotRepresentable N T a ↔ (∀ i, 0 ≤ a i) ∧ ∀ i, (T : ℝ) * a i ≤ ∑ j, a j :=
  (isTHotRepresentable_iff_mem_uniformDegreeCone N T a).trans
    (mem_uniformDegreeCone_iff_nonneg_and_mul_le_sum hT a)

end THotRepresentable

/-! ### Three-Way Decomposition of $P_X$ -/

section PXDecomposition

variable {N T : ℕ}

/-- The $\frac{\alpha}{T}$-capped vector $\boldsymbol{a}(i) = \min(\alpha / T, P_X(i))$. -/
noncomputable def capVec (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) : ℝ :=
  min (α / T) (P_X i)

/-- Unfolding formula for `capVec`. -/
lemma capVec_def (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    capVec T α P_X = fun i ↦ min (α / T) (P_X i) := rfl

/-- Pointwise evaluation of `capVec`. -/
@[simp, grind =]
lemma capVec_apply (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    capVec T α P_X i = min (α / T) (P_X i) := rfl

/-- The count $\tilde{K}$ of entries $i \in \mathrm{Fin}\,N$ satisfying
$\alpha / T \le P_X(i)$. -/
noncomputable def tildeK (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin N ↦ α / T ≤ P_X i).card

/-- Unfolding formula for `tildeK`. -/
lemma tildeK_def (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    tildeK T α P_X = by classical exact (Finset.univ.filter fun i : Fin N ↦ α / T ≤ P_X i).card :=
  rfl

/-- The tail residual $P_X^{(3)}(i) = \max(P_X(i) - \alpha / T, 0)$. -/
noncomputable def decompPX3 (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) : ℝ :=
  max (P_X i - α / T) 0

/-- Unfolding formula for `decompPX3`. -/
lemma decompPX3_def (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompPX3 T α P_X = fun i ↦ max (P_X i - α / T) 0 := rfl

/-- Pointwise evaluation of `decompPX3`. -/
@[simp, grind =]
lemma decompPX3_apply (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    decompPX3 T α P_X i = max (P_X i - α / T) 0 := rfl

/-- Nonnegativity of `decompPX3`. -/
lemma decompPX3_nonneg (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    0 ≤ decompPX3 T α P_X i :=
  le_max_right _ _

/-- The extraction index $K$: $0$ when `capVec T α P_X` is $T$-hot representable, and otherwise
the smallest $k \in [\tilde{K}, T - 1]$ where all prefix entries up to $N - k$ are bounded by
the leveling value $(\sum_{i < N - k} a_i) / (T - k)$. -/
noncomputable def decompK (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) : ℕ := by
  classical
  let a := capVec T α P_X
  let S := (Finset.Icc (tildeK T α P_X) (T - 1)).filter fun k ↦
    ∀ j : Fin N, j.val < N - k →
      a j ≤ (∑ i : Fin N, if i.val < N - k then a i else 0) / ((T : ℝ) - k)
  exact if IsTHotRepresentable N T a then 0 else if h : S.Nonempty then S.min' h else 0

/-- Unfolding formula for `decompK`. -/
lemma decompK_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompK N T α P_X = by
      classical
      let a := capVec T α P_X
      let S := (Finset.Icc (tildeK T α P_X) (T - 1)).filter fun k ↦
        ∀ j : Fin N, j.val < N - k →
          a j ≤ (∑ i : Fin N, if i.val < N - k then a i else 0) / ((T : ℝ) - k)
      exact if IsTHotRepresentable N T a then 0 else if h : S.Nonempty then S.min' h else 0 :=
  rfl

/-- The leveling height $y = \frac{1}{T - K} \sum_{i < N - K} \boldsymbol{a}(i)$. -/
noncomputable def decompLevelY (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) : ℝ :=
  let K := decompK N T α P_X
  (∑ i : Fin N, if i.val < N - K then capVec T α P_X i else 0) / ((T : ℝ) - K)

/-- Unfolding formula for `decompLevelY`. -/
lemma decompLevelY_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompLevelY N T α P_X =
      (∑ i : Fin N, if i.val < N - decompK N T α P_X then capVec T α P_X i else 0) /
        ((T : ℝ) - decompK N T α P_X) := rfl

/-- The first decomposition component $P_X^{(1)}$, leveling the last $K$ coordinates of
`capVec T α P_X` at `decompLevelY N T α P_X`. -/
noncomputable def decompPX1 (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i.val < N - decompK N T α P_X then capVec T α P_X i else decompLevelY N T α P_X

/-- Unfolding formula for `decompPX1`. -/
lemma decompPX1_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompPX1 N T α P_X = fun i ↦
      if i.val < N - decompK N T α P_X then capVec T α P_X i else decompLevelY N T α P_X := rfl

/-- Pointwise evaluation of `decompPX1`. -/
@[simp, grind =]
lemma decompPX1_apply (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    decompPX1 N T α P_X i =
      if i.val < N - decompK N T α P_X then capVec T α P_X i else decompLevelY N T α P_X := rfl

/-- The second decomposition component $P_X^{(2)} = \boldsymbol{a} - P_X^{(1)}$. -/
noncomputable def decompPX2 (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) : ℝ :=
  capVec T α P_X i - decompPX1 N T α P_X i

/-- Unfolding formula for `decompPX2`. -/
lemma decompPX2_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompPX2 N T α P_X = fun i ↦ capVec T α P_X i - decompPX1 N T α P_X i := rfl

/-- Pointwise evaluation of `decompPX2`. -/
@[simp, grind =]
lemma decompPX2_apply (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    decompPX2 N T α P_X i = capVec T α P_X i - decompPX1 N T α P_X i := rfl

/-- $P_X^{(1)} + P_X^{(2)} = \min(\alpha / T, P_X)$ unconditionally. -/
theorem decompPX1_add_decompPX2_eq_capVec (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompPX1 N T α P_X + decompPX2 N T α P_X = capVec T α P_X := by
  ext i; simp only [Pi.add_apply, decompPX2_apply]; ring

/-- Pointwise identity $P_X^{(1)}(i) + P_X^{(2)}(i) = \boldsymbol{a}(i)$. -/
lemma decompPX1_add_decompPX2_eq_capVec_apply (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (i : Fin N) :
    decompPX1 N T α P_X i + decompPX2 N T α P_X i = capVec T α P_X i := by
  simp [decompPX2_apply]

/-- $P_X^{(1)} + P_X^{(2)} + P_X^{(3)} = P_X$ unconditionally. -/
theorem decompPX1_add_decompPX2_add_decompPX3 (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    decompPX1 N T α P_X + decompPX2 N T α P_X + decompPX3 T α P_X = P_X := by
  ext i
  simp only [Pi.add_apply, decompPX2_apply, decompPX3_apply, capVec_apply]
  rcases le_total (P_X i) (α / T) with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- Pointwise identity $P_X^{(1)}(i) + P_X^{(2)}(i) + P_X^{(3)}(i) = P_X(i)$. -/
lemma decompPX1_add_decompPX2_add_decompPX3_apply (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ)
    (i : Fin N) :
    decompPX1 N T α P_X i + decompPX2 N T α P_X i + decompPX3 T α P_X i = P_X i :=
  congr_fun (decompPX1_add_decompPX2_add_decompPX3 N T α P_X) i

/-- In Case 1 (`IsTHotRepresentable N T (capVec T α P_X)`), `decompK` vanishes. -/
lemma decompK_eq_zero_of_isTHotRepresentable {α : ℝ} {P_X : Fin N → ℝ}
    (ha : IsTHotRepresentable N T (capVec T α P_X)) :
    decompK N T α P_X = 0 := by
  classical simp [decompK_def, ha]

/-- In Case 1 (`IsTHotRepresentable N T (capVec T α P_X)`), $P_X^{(1)} = \boldsymbol{a}$. -/
lemma decompPX1_eq_capVec_of_isTHotRepresentable {α : ℝ} {P_X : Fin N → ℝ}
    (ha : IsTHotRepresentable N T (capVec T α P_X)) :
    decompPX1 N T α P_X = capVec T α P_X := by
  ext i; simp [decompPX1_apply, decompK_eq_zero_of_isTHotRepresentable ha, i.isLt]

/-- In Case 1 (`IsTHotRepresentable N T (capVec T α P_X)`), $P_X^{(2)} = 0$. -/
lemma decompPX2_eq_zero_of_isTHotRepresentable {α : ℝ} {P_X : Fin N → ℝ}
    (ha : IsTHotRepresentable N T (capVec T α P_X)) :
    decompPX2 N T α P_X = 0 := by
  ext i; rw [decompPX2_apply, decompPX1_eq_capVec_of_isTHotRepresentable ha, sub_self,
    Pi.zero_apply]

/-- Prefix evaluation of `decompPX1` for $i < N - K$. -/
lemma decompPX1_of_lt {α : ℝ} {P_X : Fin N → ℝ} {i : Fin N}
    (hi : i.val < N - decompK N T α P_X) :
    decompPX1 N T α P_X i = capVec T α P_X i := by
  simp [decompPX1_apply, hi]

/-- Tail evaluation of `decompPX1` for $N - K \le i$. -/
lemma decompPX1_of_le {α : ℝ} {P_X : Fin N → ℝ} {i : Fin N}
    (hi : N - decompK N T α P_X ≤ i.val) :
    decompPX1 N T α P_X i = decompLevelY N T α P_X := by
  simp [decompPX1_apply, Nat.not_lt.mpr hi]

/-- Prefix evaluation of `decompPX2` for $i < N - K$. -/
lemma decompPX2_of_lt {α : ℝ} {P_X : Fin N → ℝ} {i : Fin N}
    (hi : i.val < N - decompK N T α P_X) :
    decompPX2 N T α P_X i = 0 := by
  rw [decompPX2_apply, decompPX1_of_lt hi, sub_self]

/-- Tail evaluation of `decompPX2` for $N - K \le i$. -/
lemma decompPX2_of_le {α : ℝ} {P_X : Fin N → ℝ} {i : Fin N}
    (hi : N - decompK N T α P_X ≤ i.val) :
    decompPX2 N T α P_X i = capVec T α P_X i - decompLevelY N T α P_X := by
  rw [decompPX2_apply, decompPX1_of_le hi]

/-- Monotonicity of `capVec T α P_X` when `P_X` is monotone. -/
lemma monotone_capVec (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X) :
    Monotone (capVec T α P_X) := fun _ _ hij ↦
  min_le_min le_rfl (hMono hij)

private lemma capVec_nonneg {T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} (hα0 : 0 ≤ α)
    (hPX0 : ∀ i, 0 ≤ P_X i) (i : Fin N) : 0 ≤ capVec T α P_X i :=
  le_min (div_nonneg hα0 (Nat.cast_nonneg T)) (hPX0 i)

private lemma card_filter_lt_eq (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.val < N - k).card = N - k := by
  have himg : Finset.univ.filter (fun i : Fin N ↦ i.val < N - k) =
      Finset.univ.image (fun j : Fin (N - k) ↦ ⟨j.val, by omega⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ hm ↦ Fin.ext (Fin.mk.inj hm)),
    Finset.card_fin]

private lemma card_filter_ge_eq (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ N - k ≤ i.val).card = k := by
  have hcompl : Finset.univ.filter (fun i : Fin N ↦ N - k ≤ i.val) =
      (Finset.univ.filter (fun i : Fin N ↦ i.val < N - k))ᶜ := by
    ext i; simp [not_lt]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_lt_eq N k hk]
  omega

/-- Under `Monotone P_X`, $i < N - \tilde{K}$ if and only if $P_X(i) < \alpha / T$. -/
lemma lt_sub_tildeK_iff (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X) (i : Fin N) :
    i.val < N - tildeK T α P_X ↔ P_X i < α / T := by
  classical
  have hcompl : Finset.univ.filter (fun j : Fin N ↦ P_X j < α / T) =
      (Finset.univ.filter (fun j : Fin N ↦ α / T ≤ P_X j))ᶜ := by
    ext j; simp [not_le]
  have hlt_card : (Finset.univ.filter fun j : Fin N ↦ P_X j < α / T).card = N - tildeK T α P_X := by
    rw [hcompl, Finset.card_compl, Fintype.card_fin, tildeK_def]
  rw [← hlt_card]
  exact Tuple.lt_card_lt_iff_apply_lt_of_monotone hMono

/-- Under `Monotone P_X`, $N - \tilde{K} \le i$ if and only if $\alpha / T \le P_X(i)$. -/
lemma sub_tildeK_le_iff (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X) (i : Fin N) :
    N - tildeK T α P_X ≤ i.val ↔ α / T ≤ P_X i := by
  rw [← not_lt, lt_sub_tildeK_iff T α hMono i, not_lt]

/-- On $i < N - \tilde{K}$, `capVec T α P_X i = P_X i` when `P_X` is monotone. -/
lemma capVec_of_lt (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X) {i : Fin N}
    (hi : i.val < N - tildeK T α P_X) :
    capVec T α P_X i = P_X i :=
  min_eq_right ((lt_sub_tildeK_iff T α hMono i).mp hi).le

/-- On $N - \tilde{K} \le i$, `capVec T α P_X i = α / T` when `P_X` is monotone. -/
lemma capVec_of_le (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X) {i : Fin N}
    (hi : N - tildeK T α P_X ≤ i.val) :
    capVec T α P_X i = α / T :=
  min_eq_left ((sub_tildeK_le_iff T α hMono i).mp hi)

/-- For $i < N - \tilde{K}$, $P_X^{(3)}(i) = 0$ when `P_X` is monotone. -/
theorem decompPX3_eq_zero_of_lt (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X)
    {i : Fin N} (hi : i.val < N - tildeK T α P_X) :
    decompPX3 T α P_X i = 0 := by
  rw [decompPX3_apply, max_eq_right (sub_nonpos.mpr ((lt_sub_tildeK_iff T α hMono i).mp hi).le)]

/-- For $N - \tilde{K} \le i$, $P_X^{(3)}(i) = P_X(i) - \alpha / T$ when `P_X` is monotone. -/
lemma decompPX3_of_le (T : ℕ) (α : ℝ) {P_X : Fin N → ℝ} (hMono : Monotone P_X)
    {i : Fin N} (hi : N - tildeK T α P_X ≤ i.val) :
    decompPX3 T α P_X i = P_X i - α / T := by
  rw [decompPX3_apply, max_eq_left (sub_nonneg.mpr ((sub_tildeK_le_iff T α hMono i).mp hi))]

private lemma tildeK_bounds_of_not_isTHotRepresentable (hT : 1 ≤ T) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    2 ≤ T ∧ 1 ≤ tildeK T α P_X ∧ tildeK T α P_X ≤ T - 1 := by
  classical
  let a := capVec T α P_X
  have ha0 : ∀ i, 0 ≤ a i := capVec_nonneg hα0 hPX.nonneg
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT2 : 2 ≤ T := by
    by_contra hlt
    have hT1 : T = 1 := by omega
    subst hT1
    refine hnot ((tHotRepresentable_iff_mul_le_sum le_rfl a).mpr ⟨ha0, fun i ↦ ?_⟩)
    rw [Nat.cast_one, one_mul]
    exact Finset.single_le_sum (fun j _ ↦ ha0 j) (Finset.mem_univ i)
  have hk1 : 1 ≤ tildeK T α P_X := by
    by_contra hk0
    have hcard0 : tildeK T α P_X = 0 := by omega
    have hlt_all : ∀ i : Fin N, P_X i < α / T := fun i ↦ by
      by_contra hge
      rw [not_lt] at hge
      have hpos : 0 < (Finset.univ.filter fun j : Fin N ↦ α / T ≤ P_X j).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩⟩
      rw [← tildeK_def] at hpos; omega
    have hsum : ∑ j : Fin N, a j = 1 := by
      simp_rw [show ∀ i, a i = P_X i from fun i ↦ min_eq_right (hlt_all i).le]
      exact hPX.sum_eq_one
    refine hnot ((tHotRepresentable_iff_mul_le_sum hT a).mpr ⟨ha0, fun i ↦ ?_⟩)
    rw [hsum]
    have hmul : (T : ℝ) * a i ≤ (T : ℝ) * (α / T) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hTpos.le
    rw [mul_div_cancel₀ _ hTpos.ne'] at hmul
    exact hmul.trans hα1
  have hkT : tildeK T α P_X ≤ T - 1 := by
    by_contra hge
    have hTk : T ≤ tildeK T α P_X := by omega
    let F := Finset.univ.filter fun i : Fin N ↦ α / T ≤ P_X i
    have hF_card : F.card = tildeK T α P_X := rfl
    have hsum_ge : α ≤ ∑ j : Fin N, a j := by
      have hsub : ∑ j ∈ F, a j ≤ ∑ j : Fin N, a j := Finset.sum_le_univ_sum_of_nonneg ha0
      have hF_val : ∑ j ∈ F, a j = (F.card : ℝ) * (α / T) := by
        have hconst : ∑ j ∈ F, a j = ∑ _j ∈ F, (α / T) :=
          Finset.sum_congr rfl fun j hj ↦ min_eq_left (Finset.mem_filter.mp hj).2
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hTk_real : (T : ℝ) ≤ (F.card : ℝ) := by rw [hF_card]; exact_mod_cast hTk
      have hmul : (T : ℝ) * (α / T) ≤ (F.card : ℝ) * (α / T) :=
        mul_le_mul_of_nonneg_right hTk_real (div_nonneg hα0 hTpos.le)
      rw [mul_div_cancel₀ _ hTpos.ne'] at hmul
      linarith
    refine hnot ((tHotRepresentable_iff_mul_le_sum hT a).mpr ⟨ha0, fun i ↦ ?_⟩)
    have hmul : (T : ℝ) * a i ≤ (T : ℝ) * (α / T) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hTpos.le
    rw [mul_div_cancel₀ _ hTpos.ne'] at hmul
    exact hmul.trans hsum_ge
  exact ⟨hT2, hk1, hkT⟩

private lemma decompK_spec (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    tildeK T α P_X ≤ decompK N T α P_X ∧
      decompK N T α P_X ≤ T - 1 ∧
      (∀ j : Fin N, j.val < N - decompK N T α P_X →
        capVec T α P_X j ≤ decompLevelY N T α P_X) ∧
      (∀ k : ℕ, tildeK T α P_X ≤ k → k ≤ T - 1 →
        (∀ j : Fin N, j.val < N - k →
          capVec T α P_X j ≤
            (∑ i : Fin N, if i.val < N - k then capVec T α P_X i else 0) / ((T : ℝ) - k)) →
        decompK N T α P_X ≤ k) := by
  classical
  have ⟨_, _, hkT⟩ := tildeK_bounds_of_not_isTHotRepresentable hT hα0 hα1 hPX hnot
  have ha0 : ∀ i, 0 ≤ capVec T α P_X i := capVec_nonneg hα0 hPX.nonneg
  rw [decompK_def]; dsimp only
  simp only [hnot, ↓reduceIte]
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    have hbounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
    refine ⟨hbounds.1, hbounds.2, ?_, fun k hk1 hk2 hk3 ↦ ?_⟩
    · intro j hj
      have hy := (Finset.mem_filter.mp hmem).2 j hj
      rw [decompLevelY_def, decompK_def]; dsimp only
      simp only [hnot, hne, ↓reduceIte, ↓reduceDIte]
      exact hy
    · exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hk3⟩)
  · exfalso
    refine hne ⟨T - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkT, le_rfl⟩, fun j hj ↦ ?_⟩⟩
    have hden : (T : ℝ) - ((T - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hT, Nat.cast_one]; ring
    rw [hden, div_one]
    have hle := Finset.single_le_sum
      (f := fun i : Fin N ↦ if i.val < N - (T - 1) then capVec T α P_X i else 0)
      (fun i _ ↦ by split_ifs <;> [exact ha0 i; exact le_rfl]) (Finset.mem_univ j)
    simpa [hj] using hle

/-- In Case 2, $2 \le T$. -/
theorem two_le_of_not_isTHotRepresentable_capVec (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) : 2 ≤ T :=
  (tildeK_bounds_of_not_isTHotRepresentable hT hα0 hα1 hPX hnot).1

/-- In Case 2, $1 \le \tilde{K}$. -/
lemma one_le_tildeK_of_not_isTHotRepresentable_capVec (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) : 1 ≤ tildeK T α P_X :=
  (tildeK_bounds_of_not_isTHotRepresentable hT hα0 hα1 hPX hnot).2.1

/-- In Case 2, $\tilde{K} \le T - 1$. -/
lemma tildeK_le_sub_one_of_not_isTHotRepresentable_capVec (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) : tildeK T α P_X ≤ T - 1 :=
  (tildeK_bounds_of_not_isTHotRepresentable hT hα0 hα1 hPX hnot).2.2

/-- In Case 2, $\tilde{K} \le K$. -/
theorem tildeK_le_decompK (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    tildeK T α P_X ≤ decompK N T α P_X :=
  (decompK_spec hT hα0 hα1 hPX hnot).1

/-- In Case 2, $1 \le K$. -/
theorem one_le_decompK (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    1 ≤ decompK N T α P_X :=
  (one_le_tildeK_of_not_isTHotRepresentable_capVec hT hα0 hα1 hPX hnot).trans
    (tildeK_le_decompK hT hα0 hα1 hPX hnot)

/-- In Case 2, $K \le T - 1$. -/
theorem decompK_le_sub_one (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    decompK N T α P_X ≤ T - 1 :=
  (decompK_spec hT hα0 hα1 hPX hnot).2.1

/-- In Case 2, $0 < \alpha$ strictly. -/
theorem zero_lt_alpha_of_not_isTHotRepresentable_capVec {α : ℝ} (hα0 : 0 ≤ α)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) : 0 < α := by
  by_contra hle
  have hαz : α = 0 := le_antisymm (not_lt.mp hle) hα0
  subst hαz
  have hzero : capVec T 0 P_X = 0 := by
    ext i
    simp [capVec_apply, hPX.nonneg i]
  refine hnot ?_
  rw [hzero, isTHotRepresentable_iff_mem_uniformDegreeCone]
  exact zero_mem_uniformDegreeCone

/-- In Case 2, every prefix entry $\boldsymbol{a}(j)$ ($j < N - K$) is at most `decompLevelY`. -/
lemma capVec_le_decompLevelY_of_lt (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) {j : Fin N}
    (hj : j.val < N - decompK N T α P_X) :
    capVec T α P_X j ≤ decompLevelY N T α P_X :=
  (decompK_spec hT hα0 hα1 hPX hnot).2.2.1 j hj

/-- In Case 2, $(T - K) \cdot y = \sum_{i < N - K} \boldsymbol{a}(i)$. -/
lemma mul_decompLevelY_eq_sum_prefix (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    ((T : ℝ) - decompK N T α P_X) * decompLevelY N T α P_X =
      ∑ i : Fin N, if i.val < N - decompK N T α P_X then capVec T α P_X i else 0 := by
  have hK_le := decompK_le_sub_one hT hα0 hα1 hPX hnot
  have hden_pos : (0 : ℝ) < (T : ℝ) - decompK N T α P_X := by
    have hltR : (decompK N T α P_X : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : _ < T)
    linarith
  rw [decompLevelY_def, mul_div_cancel₀ _ hden_pos.ne']

/-- In Case 2 with `Monotone P_X`, $(T - K) \cdot y = \sum_{i < N - K} P_X(i)$. -/
lemma mul_decompLevelY_eq_sum_prefix_PX (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    ((T : ℝ) - decompK N T α P_X) * decompLevelY N T α P_X =
      ∑ i : Fin N, if i.val < N - decompK N T α P_X then P_X i else 0 := by
  rw [mul_decompLevelY_eq_sum_prefix hT hα0 hα1 hPX hnot]
  have hktilde := tildeK_le_decompK hT hα0 hα1 hPX hnot
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · exact capVec_of_lt T α hMono (by omega)
  · rfl

/-- In Case 2, $\sum_i P_X^{(1)}(i) = T \cdot y$. -/
lemma sum_decompPX1_eq_mul_decompLevelY_of_not (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    ∑ i : Fin N, decompPX1 N T α P_X i = (T : ℝ) * decompLevelY N T α P_X := by
  let K := decompK N T α P_X
  let y := decompLevelY N T α P_X
  have hK_le := decompK_le_sub_one hT hα0 hα1 hPX hnot
  have hKN : K ≤ N := by omega
  have hsplit : ∑ i : Fin N, decompPX1 N T α P_X i =
      (∑ i : Fin N, if i.val < N - K then capVec T α P_X i else 0) +
        ∑ i : Fin N, if i.val < N - K then 0 else y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [decompPX1_apply]; split_ifs <;> ring
  have htail_sum : ∑ i : Fin N, (if i.val < N - K then (0 : ℝ) else y) = (K : ℝ) * y := by
    have hrew : ∑ i : Fin N, (if i.val < N - K then (0 : ℝ) else y) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ N - K ≤ i.val), y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < N - K
      · simp [hi, Nat.not_le.mpr hi]
      · simp [hi, Nat.le_of_not_lt hi]
    rw [hrew, Finset.sum_const, card_filter_ge_eq N K hKN, nsmul_eq_mul]
  rw [hsplit, htail_sum, ← mul_decompLevelY_eq_sum_prefix hT hα0 hα1 hPX hnot]
  ring

/-- In Case 2, the leveling value `decompLevelY` is strictly smaller than every tail entry
`capVec T α P_X i` ($N - K \le i$). -/
lemma decompLevelY_lt_capVec_of_le (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) {i : Fin N}
    (hi : N - decompK N T α P_X ≤ i.val) :
    decompLevelY N T α P_X < capVec T α P_X i := by
  let a := capVec T α P_X
  let ktilde := tildeK T α P_X
  let K := decompK N T α P_X
  let y := decompLevelY N T α P_X
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_ge1 := one_le_decompK hT hα0 hα1 hPX hnot
  have hK_le := decompK_le_sub_one hT hα0 hα1 hPX hnot
  have hktilde_le_K := tildeK_le_decompK hT hα0 hα1 hPX hnot
  have hKN : K ≤ N := by omega
  let i₀ : Fin N := ⟨N - K, by omega⟩
  have ha_mono : Monotone a := monotone_capVec T α hMono
  suffices hlt₀ : y < a i₀ from hlt₀.trans_le (ha_mono (show i₀ ≤ i from hi))
  by_contra hle₀
  rw [not_lt] at hle₀
  have hpref : ((T : ℝ) - K) * y = ∑ j : Fin N, if j.val < N - K then a j else 0 :=
    mul_decompLevelY_eq_sum_prefix hT hα0 hα1 hPX hnot
  have hTK_nonneg : (0 : ℝ) ≤ (T : ℝ) - K := by
    have : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : K ≤ T)
    linarith
  rcases eq_or_lt_of_le hktilde_le_K with hEq | hStrict
  · have hEq' : K = ktilde := hEq.symm
    have hi₀_tail : N - ktilde ≤ i₀.val := by dsimp only [i₀]; rw [hEq']
    have ha_i₀ : a i₀ = α / T := capVec_of_le T α hMono hi₀_tail
    have hmul_le : ((T : ℝ) - ktilde) * (α / T) ≤
        ∑ j : Fin N, if j.val < N - ktilde then a j else 0 := by
      have hmul := mul_le_mul_of_nonneg_left hle₀ hTK_nonneg
      rw [hpref, ha_i₀] at hmul
      change ((T : ℝ) - K) * (α / T) ≤ ∑ j : Fin N, if j.val < N - K then a j else 0 at hmul
      rwa [hEq'] at hmul
    have hkN : ktilde ≤ N := by omega
    have htail_sum : ∑ j : Fin N, (if j.val < N - ktilde then (0 : ℝ) else a j) =
        (ktilde : ℝ) * (α / T) := by
      have hrew : ∑ j : Fin N, (if j.val < N - ktilde then (0 : ℝ) else a j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - ktilde ≤ j.val), a j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < N - ktilde
        · simp [hj, Nat.not_le.mpr hj]
        · simp [hj, Nat.le_of_not_lt hj]
      have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ N - ktilde ≤ j.val), a j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ N - ktilde ≤ j.val), (α / T) :=
        Finset.sum_congr rfl fun j hj ↦ capVec_of_le T α hMono (Finset.mem_filter.mp hj).2
      rw [hrew, hconst, Finset.sum_const, card_filter_ge_eq N ktilde hkN, nsmul_eq_mul]
    have hsum_a : ∑ j : Fin N, a j =
        (∑ j : Fin N, if j.val < N - ktilde then a j else 0) +
          ∑ j : Fin N, if j.val < N - ktilde then 0 else a j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hsum_ge_alpha : α ≤ ∑ j : Fin N, a j := by
      rw [hsum_a, htail_sum]
      have hTalpha : ((T : ℝ) - ktilde) * (α / T) + (ktilde : ℝ) * (α / T) = α := by
        field_simp [hTpos.ne']; ring
      linarith
    refine hnot ((tHotRepresentable_iff_mul_le_sum hT a).mpr
      ⟨capVec_nonneg hα0 hPX.nonneg, fun j ↦ ?_⟩)
    have hmul : (T : ℝ) * a j ≤ (T : ℝ) * (α / T) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hTpos.le
    rw [mul_div_cancel₀ _ hTpos.ne'] at hmul
    exact hmul.trans hsum_ge_alpha
  · let k' := K - 1
    have hpref_succ : ∑ j : Fin N, (if j.val < N - k' then a j else 0) =
        (∑ j : Fin N, if j.val < N - K then a j else 0) + a i₀ := by
      have hsub : N - k' = N - K + 1 := by omega
      simp_rw [hsub]
      have hsplit : ∑ j : Fin N, (if j.val < N - K + 1 then a j else 0) =
          (∑ j : Fin N, if j.val < N - K then a j else 0) +
            ∑ j : Fin N, if j = i₀ then a j else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : j.val < N - K <;> by_cases h2 : j = i₀
        · subst h2; simp only [i₀] at h1; omega
        · have hlt : j.val < N - K + 1 := by omega
          simp [h1, h2, hlt]
        · subst h2; have hlt : i₀.val < N - K + 1 := by simp [i₀]
          simp [h1, hlt]
        · have hne : j.val ≠ N - K := fun hv ↦ h2 (Fin.ext hv)
          have hnot : ¬ j.val < N - K + 1 := by omega
          simp [h1, h2, hnot]
      rw [hsplit]; simp
    have hk'_den_pos : (0 : ℝ) < (T : ℝ) - k' := by
      have hltR : (k' : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : k' < T)
      linarith
    have hmul_k' : ((T : ℝ) - k') * a i₀ ≤
        ∑ j : Fin N, if j.val < N - k' then a j else 0 := by
      have hmul := mul_le_mul_of_nonneg_left hle₀ hTK_nonneg
      rw [hpref] at hmul
      have hk'_cast : (k' : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK_ge1, Nat.cast_one]
      rw [hpref_succ, hk'_cast]; linarith
    have hle_min := (decompK_spec hT hα0 hα1 hPX hnot).2.2.2 k' (by omega) (by omega)
      fun j hj ↦ (ha_mono (show j ≤ i₀ from by change j.val ≤ N - K; omega)).trans
        ((le_div_iff₀ hk'_den_pos).mpr (by rw [mul_comm]; exact hmul_k'))
    change K ≤ k' at hle_min
    omega

/-- Property 1 of the $P_X$ decomposition: `decompPX1 N T α P_X` is $T$-hot representable. -/
theorem isTHotRepresentable_decompPX1 (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) :
    IsTHotRepresentable N T (decompPX1 N T α P_X) := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rwa [decompPX1_eq_capVec_of_isTHotRepresentable ha]
  · have hsum := sum_decompPX1_eq_mul_decompLevelY_of_not hT hTN hα0 hα1 hPX ha
    have hK_le := decompK_le_sub_one hT hα0 hα1 hPX ha
    have hden_pos : (0 : ℝ) < (T : ℝ) - decompK N T α P_X := by
      have hltR : (decompK N T α P_X : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : _ < T)
      linarith
    have hy0 : 0 ≤ decompLevelY N T α P_X := by
      rw [decompLevelY_def]
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by
        split_ifs <;> [exact capVec_nonneg hα0 hPX.nonneg i; exact le_rfl]) hden_pos.le
    refine (tHotRepresentable_iff_mul_le_sum hT _).mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [decompPX1_apply]
      split_ifs <;> [exact capVec_nonneg hα0 hPX.nonneg i; exact hy0]
    · rw [hsum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
      rw [decompPX1_apply]
      split_ifs with hi
      · exact capVec_le_decompLevelY_of_lt hT hα0 hα1 hPX ha hi
      · exact le_rfl

/-- Nonnegativity of `decompPX1 N T α P_X`. -/
theorem decompPX1_nonneg (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (i : Fin N) :
    0 ≤ decompPX1 N T α P_X i :=
  ((tHotRepresentable_iff_mul_le_sum hT _).mp
    (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX)).1 i

/-- Monotonicity of `decompPX1 N T α P_X`. -/
theorem monotone_decompPX1 (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    Monotone (decompPX1 N T α P_X) := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [decompPX1_eq_capVec_of_isTHotRepresentable ha]; exact monotone_capVec T α hMono
  · intro i j hij
    by_cases hj : j.val < N - decompK N T α P_X
    · have hi : i.val < N - decompK N T α P_X := lt_of_le_of_lt hij hj
      rw [decompPX1_of_lt hi, decompPX1_of_lt hj]; exact monotone_capVec T α hMono hij
    · by_cases hi : i.val < N - decompK N T α P_X
      · rw [decompPX1_of_lt hi, decompPX1_of_le (Nat.le_of_not_lt hj)]
        exact capVec_le_decompLevelY_of_lt hT hα0 hα1 hPX ha hi
      · rw [decompPX1_of_le (Nat.le_of_not_lt hi), decompPX1_of_le (Nat.le_of_not_lt hj)]

/-- Nonnegativity of `decompPX2 N T α P_X`. -/
theorem decompPX2_nonneg (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) (i : Fin N) :
    0 ≤ decompPX2 N T α P_X i := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [decompPX2_eq_zero_of_isTHotRepresentable ha]; exact le_rfl
  · by_cases hi : i.val < N - decompK N T α P_X
    · rw [decompPX2_of_lt hi]
    · rw [decompPX2_of_le (Nat.le_of_not_lt hi)]
      exact sub_nonneg.mpr
        (decompLevelY_lt_capVec_of_le hT hTN hα0 hα1 hPX hMono ha (Nat.le_of_not_lt hi)).le

/-- Monotonicity of `decompPX2 N T α P_X`. -/
theorem monotone_decompPX2 (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    Monotone (decompPX2 N T α P_X) := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [decompPX2_eq_zero_of_isTHotRepresentable ha]; exact monotone_const
  · intro i j hij
    by_cases hj : j.val < N - decompK N T α P_X
    · have hi : i.val < N - decompK N T α P_X := lt_of_le_of_lt hij hj
      rw [decompPX2_of_lt hi, decompPX2_of_lt hj]
    · by_cases hi : i.val < N - decompK N T α P_X
      · rw [decompPX2_of_lt hi]; exact decompPX2_nonneg hT hTN hα0 hα1 hPX hMono j
      · rw [decompPX2_of_le (Nat.le_of_not_lt hi), decompPX2_of_le (Nat.le_of_not_lt hj)]
        exact sub_le_sub_right (monotone_capVec T α hMono hij) _

/-- Zero characterization of `decompPX2`: `decompPX2 N T α P_X i = 0` iff
$i < N - \mathrm{decompK}\,N\,T\,\alpha\,P_X$ (which holds for all $i$ in Case 1). -/
theorem decompPX2_eq_zero_iff (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) (i : Fin N) :
    decompPX2 N T α P_X i = 0 ↔ i.val < N - decompK N T α P_X := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [decompPX2_eq_zero_of_isTHotRepresentable ha,
      decompK_eq_zero_of_isTHotRepresentable ha]
    simp [i.isLt]
  · refine ⟨fun h0 ↦ ?_, decompPX2_of_lt⟩
    by_contra hnot_lt
    have hpos := sub_pos.mpr
      (decompLevelY_lt_capVec_of_le hT hTN hα0 hα1 hPX hMono ha (Nat.le_of_not_lt hnot_lt))
    rw [decompPX2_of_le (Nat.le_of_not_lt hnot_lt)] at h0
    linarith

/-- In Case 2, `⨆ i, decompPX1 N T α P_X i = decompLevelY N T α P_X`. -/
lemma iSup_decompPX1_eq_decompLevelY_of_not (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    ⨆ i : Fin N, decompPX1 N T α P_X i = decompLevelY N T α P_X := by
  have hK1 := one_le_decompK hT hα0 hα1 hPX hnot
  have hKle := decompK_le_sub_one hT hα0 hα1 hPX hnot
  let i₀ : Fin N := ⟨N - decompK N T α P_X, by omega⟩
  have : Nonempty (Fin N) := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
  · rw [decompPX1_apply]
    split_ifs with hi
    · exact capVec_le_decompLevelY_of_lt hT hα0 hα1 hPX hnot hi
    · exact le_rfl
  · rw [← decompPX1_of_le (show N - decompK N T α P_X ≤ i₀.val from le_rfl)]
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) i₀

/-- Dichotomy of the $P_X$ decomposition: either $P_X^{(2)} = 0$ identically, or
$T \cdot y = \sum_i P_X^{(1)}(i)$ and $T \cdot \sup_i P_X^{(1)}(i) = \sum_i P_X^{(1)}(i)$. -/
theorem decomp_case_eq (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) :
    decompPX2 N T α P_X = 0 ∨
      ((T : ℝ) * decompLevelY N T α P_X = ∑ i : Fin N, decompPX1 N T α P_X i ∧
       (T : ℝ) * (⨆ i : Fin N, decompPX1 N T α P_X i) = ∑ i : Fin N, decompPX1 N T α P_X i) := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · exact Or.inl (decompPX2_eq_zero_of_isTHotRepresentable ha)
  · refine Or.inr ⟨(sum_decompPX1_eq_mul_decompLevelY_of_not hT hTN hα0 hα1 hPX ha).symm, ?_⟩
    rw [iSup_decompPX1_eq_decompLevelY_of_not hT hTN hα0 hα1 hPX ha]
    exact (sum_decompPX1_eq_mul_decompLevelY_of_not hT hTN hα0 hα1 hPX ha).symm

end PXDecomposition

/-! ### Structural-Basis Construction $P_m^{(1)}$ -/

section StructuralBasisPM1

/-- The set $\mathcal{Z}_{\boldsymbol{\omega}}$ of reduced keys whose nonzero positions equal `S`.
-/
def structuralSupportKeys (N T : ℕ) (S : Finset (Fin N)) : Finset (ReducedKey N T) :=
  Finset.univ.filter fun ζ ↦ (Finset.univ.filter fun i : Fin N ↦ ζ.1 i ≠ 0) = S

/-- Unfolding formula for `structuralSupportKeys`. -/
lemma structuralSupportKeys_def (N T : ℕ) (S : Finset (Fin N)) :
    structuralSupportKeys N T S =
      Finset.univ.filter fun ζ ↦ (Finset.univ.filter fun i : Fin N ↦ ζ.1 i ≠ 0) = S := rfl

/-- Membership characterization for `structuralSupportKeys`. -/
@[simp, grind =]
lemma mem_structuralSupportKeys {N T : ℕ} {S : Finset (Fin N)} {ζ : ReducedKey N T} :
    ζ ∈ structuralSupportKeys N T S ↔
      (Finset.univ.filter fun i : Fin N ↦ ζ.1 i ≠ 0) = S := by
  simp [structuralSupportKeys_def]

/-- When $x \notin S$, no key in `structuralSupportKeys N T S` decodes `(x, ζ)` to `m.succ`. -/
theorem card_structuralSupportKeys_inter_preimageX_of_notMem {N T : ℕ}
    {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S) (m : Fin T) :
    (structuralSupportKeys N T S ∩
      decoderPreimageX (reducedKeyDecoder N T) x m.succ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ζ hζ
  rw [Finset.mem_inter, mem_structuralSupportKeys, mem_decoderPreimageX,
    reducedKeyDecoder_apply] at hζ
  have hx_mem : x ∈ Finset.univ.filter fun i : Fin N ↦ ζ.1 i ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hζ.2]; exact Fin.succ_ne_zero m⟩
  rw [hζ.1] at hx_mem
  exact hx hx_mem

private lemma support_keyOfEmbedding {N T : ℕ} (e : Fin T ↪ Fin N) :
    (Finset.univ.filter fun i : Fin N ↦ keyOfEmbedding e i ≠ 0) = Finset.univ.image e := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi; by_contra him
    exact hi (keyOfEmbedding_apply_of_notMem e fun ⟨k, hk⟩ ↦ him ⟨k, hk⟩)
  · rintro ⟨k, rfl⟩; rw [keyOfEmbedding_apply_self]; exact Fin.succ_ne_zero k

private lemma keyOfEmbedding_eq_succ_iff {N T : ℕ} (e : Fin T ↪ Fin N) (x : Fin N) (m : Fin T) :
    keyOfEmbedding e x = m.succ ↔ e m = x :=
  ⟨fun h ↦ (keyOfEmbedding_unique e m).unique (keyOfEmbedding_apply_self e m) h,
   fun h ↦ by rw [← h, keyOfEmbedding_apply_self]⟩

/-- Counting $|\mathcal{Z}_{\boldsymbol{\omega}} \cap \gamma_x^{-1}(m)| = (T - 1)!$ when
$1 \le T \le N$, $|S| = T$, and $x \in S$. -/
theorem card_structuralSupportKeys_inter_preimageX {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N)
    {S : Finset (Fin N)} (hS : S.card = T) {x : Fin N} (hx : x ∈ S) (m : Fin T) :
    (structuralSupportKeys N T S ∩
      decoderPreimageX (reducedKeyDecoder N T) x m.succ).card = (T - 1).factorial := by
  classical
  let Kset := structuralSupportKeys N T S ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ
  let Eset := {e : Fin T ↪ Fin N // Finset.univ.image e = S ∧ e m = x}
  let A := {k : Fin T // k ≠ m}
  let B := ↥(S.erase x)
  have hA_card : Fintype.card A = T - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hB_card : Fintype.card B = T - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hx, hS]
  let redEquiv := reducedKeyEquivOptionEmbedding hT hTN
  have hnot_none : ∀ ζ : Kset, redEquiv ζ.1 ≠ none := fun ζ hre ↦ by
    have hζ_dec : ζ.1.1 x = m.succ := by
      simpa [mem_decoderPreimageX, reducedKeyDecoder_apply] using (Finset.mem_inter.mp ζ.2).2
    have hzero : ζ.1 = zeroReducedKey N T := redEquiv.eq_symm_apply.mpr hre
    have h0 : ζ.1.1 = 0 := congrArg Subtype.val hzero
    rw [h0, Pi.zero_apply] at hζ_dec
    exact Fin.succ_ne_zero m hζ_dec.symm
  let e1 : Kset ≃ Eset :=
    { toFun := fun ζ ↦
        let hsome : (redEquiv ζ.1).isSome := Option.isSome_iff_ne_none.mpr (hnot_none ζ)
        let e := (redEquiv ζ.1).get hsome
        have hre : redEquiv ζ.1 = some e := (Option.some_get hsome).symm
        have hζ_coe : ζ.1.1 = keyOfEmbedding e :=
          congrArg Subtype.val (redEquiv.eq_symm_apply.mpr hre)
        have hζ_mem := Finset.mem_inter.mp ζ.2
        ⟨e, ⟨(by
          rw [← support_keyOfEmbedding e, ← hζ_coe]
          exact mem_structuralSupportKeys.mp hζ_mem.1),
          (keyOfEmbedding_eq_succ_iff e x m).mp (by
            rw [← hζ_coe]
            simpa [mem_decoderPreimageX, reducedKeyDecoder_apply] using hζ_mem.2)⟩⟩
      invFun := fun e ↦ ⟨redEquiv.symm (some e.1), Finset.mem_inter.mpr ⟨by
          rw [mem_structuralSupportKeys]
          change (Finset.univ.filter fun i ↦ keyOfEmbedding e.1 i ≠ 0) = S
          rw [support_keyOfEmbedding, e.2.1], by
          rw [mem_decoderPreimageX, reducedKeyDecoder_apply]
          change keyOfEmbedding e.1 x = m.succ
          rw [keyOfEmbedding_eq_succ_iff]; exact e.2.2⟩⟩
      left_inv := fun ζ ↦ by
        apply Subtype.ext; apply redEquiv.injective
        rw [redEquiv.apply_symm_apply]
        exact Option.some_get _
      right_inv := fun e ↦ by
        apply Subtype.ext; dsimp only
        exact Option.some.inj ((Option.some_get _).trans (redEquiv.apply_symm_apply (some e.1))) }
  let e2 : Eset ≃ (A ≃ B) :=
    { toFun := fun e ↦ Equiv.ofBijective
        (fun k ↦ ⟨e.1 k.1, Finset.mem_erase.mpr ⟨fun h ↦ k.2 (e.1.injective (h.trans e.2.2.symm)),
          by have hmem := Finset.mem_image_of_mem e.1 (Finset.mem_univ k.1); rwa [e.2.1] at hmem⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun k₁ k₂ hk ↦ Subtype.ext (e.1.injective (congrArg Subtype.val hk)),
            hA_card.trans hB_card.symm⟩)
      invFun := fun σ ↦
        let f : Fin T → Fin N := fun k ↦ if hk : k = m then x else (σ ⟨k, hk⟩).1
        have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ by
          dsimp only [f] at hfk
          by_cases h1 : k₁ = m <;> by_cases h2 : k₂ = m
          · exact h1.trans h2.symm
          · simp only [h1, ↓reduceDIte, h2] at hfk
            exact False.elim ((Finset.mem_erase.mp (σ ⟨k₂, h2⟩).2).1 hfk.symm)
          · simp only [h1, ↓reduceDIte, h2] at hfk
            exact False.elim ((Finset.mem_erase.mp (σ ⟨k₁, h1⟩).2).1 hfk)
          · simp only [h1, ↓reduceDIte, h2] at hfk
            exact congrArg Subtype.val (σ.injective (Subtype.ext hfk))
        let e : Fin T ↪ Fin N := ⟨f, hf_inj⟩
        ⟨e, ⟨Finset.eq_of_subset_of_card_le (fun y hy ↦ by
            rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
            change f k ∈ S; dsimp only [f]
            split_ifs with hk
            · exact hx
            · exact (Finset.mem_erase.mp (σ ⟨k, hk⟩).2).2)
            (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, hS]),
          by change f m = x; simp [f]⟩⟩
      left_inv := fun e ↦ by
        apply Subtype.ext; ext k; dsimp only [Equiv.ofBijective_apply]
        by_cases hk : k = m
        · subst hk; simp [e.2.2]
        · simp [hk]
      right_inv := fun σ ↦ by
        ext k; dsimp only [Equiv.ofBijective_apply]; simp [k.2] }
  rw [← Fintype.card_coe Kset, Fintype.card_congr (e1.trans e2)]
  let eAB : A ≃ B := Fintype.equivOfCardEq (hA_card.trans hB_card.symm)
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) eAB.symm), Fintype.card_perm, hA_card]

/-- The structural-basis table built explicitly from weights `w : Finset (Fin N) → ℝ`. -/
noncomputable def pm1OfWeights {N T : ℕ} (w : Finset (Fin N) → ℝ) (m : Fin T)
    (p : Fin N × ReducedKey N T) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T,
    if p.2 ∈ structuralSupportKeys N T S ∧ p.2.1 p.1 = m.succ then
      w S / ((T - 1).factorial : ℝ)
    else 0

/-- Unfolding formula for `pm1OfWeights`. -/
lemma pm1OfWeights_def {N T : ℕ} (w : Finset (Fin N) → ℝ) (m : Fin T)
    (p : Fin N × ReducedKey N T) :
    pm1OfWeights w m p =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T,
        if p.2 ∈ structuralSupportKeys N T S ∧ p.2.1 p.1 = m.succ then
          w S / ((T - 1).factorial : ℝ)
        else 0 := rfl

/-- The structural-basis joint distribution $P_m^{(1)}$ associated to a $T$-hot representable
vector `a`. -/
noncomputable def pm1 (N T : ℕ) {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (m : Fin T) (p : Fin N × ReducedKey N T) : ℝ :=
  pm1OfWeights (Classical.choose ((isTHotRepresentable_iff_mem_uniformDegreeCone N T a).mp ha)) m p

/-- Unfolding formula for `pm1`. -/
lemma pm1_def (N T : ℕ) {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a) (m : Fin T)
    (p : Fin N × ReducedKey N T) :
    pm1 N T ha m p =
      pm1OfWeights
        (Classical.choose ((isTHotRepresentable_iff_mem_uniformDegreeCone N T a).mp ha)) m p :=
  rfl

private lemma pm1_weights_spec {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a) :
    let w := Classical.choose ((isTHotRepresentable_iff_mem_uniformDegreeCone N T a).mp ha)
    (∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T, 0 ≤ w S) ∧
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T, w S • edgeIndicator ℝ S = a :=
  Classical.choose_spec ((isTHotRepresentable_iff_mem_uniformDegreeCone N T a).mp ha)

/-- Every entry of `pm1 N T ha m` is nonnegative. -/
theorem pm1_nonneg {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a) (m : Fin T)
    (p : Fin N × ReducedKey N T) : 0 ≤ pm1 N T ha m p := by
  have hw := (pm1_weights_spec ha).1
  rw [pm1_def, pm1OfWeights_def]
  exact Finset.sum_nonneg fun S hS ↦ by
    split_ifs <;> [exact div_nonneg (hw S hS) (Nat.cast_nonneg _); exact le_rfl]

/-- `pm1 N T ha m p = 0` whenever `reducedKeyDecoder N T p.1 p.2 ≠ m.succ`. -/
theorem pm1_eq_zero_of_decoder_ne {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    {m : Fin T} {p : Fin N × ReducedKey N T}
    (h : reducedKeyDecoder N T p.1 p.2 ≠ m.succ) :
    pm1 N T ha m p = 0 := by
  rw [pm1_def, pm1OfWeights_def]
  exact Finset.sum_eq_zero fun S _ ↦ by simp [show p.2.1 p.1 ≠ m.succ from h]

/-- `pm1 N T ha m` assigns zero mass to the all-zero key `zeroReducedKey N T`. -/
theorem pm1_zeroReducedKey {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (m : Fin T) (x : Fin N) :
    pm1 N T ha m (x, zeroReducedKey N T) = 0 :=
  pm1_eq_zero_of_decoder_ne ha (by simp [Ne.symm (Fin.succ_ne_zero m)])

private lemma powersetCard_univ_fin_eq_empty {N T : ℕ} (h : N < T) :
    ((Finset.univ : Finset (Fin N)).powersetCard T) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
    have hle := Finset.card_le_univ S
    rw [(Finset.mem_powersetCard.mp hS).2, Fintype.card_fin] at hle
    omega

/-- Column-sum invariance for $P_m^{(1)}$: `xMarginal (pm1 N T ha m) = a`. -/
theorem xMarginal_pm1 {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a) (m : Fin T) :
    xMarginal (pm1 N T ha m) = a := by
  classical
  have hT : 1 ≤ T := Nat.succ_le_of_lt (Fin.pos m)
  let w := Classical.choose ((isTHotRepresentable_iff_mem_uniformDegreeCone N T a).mp ha)
  have hrep :
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T, w S • edgeIndicator ℝ S = a :=
    (pm1_weights_spec ha).2
  have hfac : ((T - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (T - 1))
  ext x
  by_cases hTN : T ≤ N
  · calc xMarginal (pm1 N T ha m) x
        = ∑ ζ : ReducedKey N T, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T,
            if ζ ∈ structuralSupportKeys N T S ∧ ζ.1 x = m.succ then
              w S / ((T - 1).factorial : ℝ) else 0 := rfl
      _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T, ∑ ζ : ReducedKey N T,
            if ζ ∈ structuralSupportKeys N T S ∩
                decoderPreimageX (reducedKeyDecoder N T) x m.succ then
              w S / ((T - 1).factorial : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
          simp [Finset.mem_inter, mem_decoderPreimageX, reducedKeyDecoder_apply]
      _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T,
            ((structuralSupportKeys N T S ∩
                decoderPreimageX (reducedKeyDecoder N T) x m.succ).card : ℝ) *
              (w S / ((T - 1).factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T,
            w S * edgeIndicator ℝ S x := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hScard : S.card = T := (Finset.mem_powersetCard.mp hS).2
          by_cases hx : x ∈ S
          · rw [card_structuralSupportKeys_inter_preimageX hT hTN hScard hx m,
              edgeIndicator_apply]
            simp only [hx, ↓reduceIte, mul_one]
            exact mul_div_cancel₀ _ hfac
          · rw [card_structuralSupportKeys_inter_preimageX_of_notMem hx m,
              edgeIndicator_apply]
            simp only [CharP.cast_eq_zero, zero_mul, hx, ↓reduceIte, mul_zero]
      _ = a x := by rw [← hrep]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [xMarginal_apply]
    simp [pm1_def, pm1OfWeights_def, powersetCard_univ_fin_eq_empty (Nat.lt_of_not_ge hTN), ← hrep]

/-- Exact preimage column sum: $\sum_{\zeta : \gamma(x, \zeta) = m} P_m^{(1)}(x, \zeta) = a(x)$. -/
theorem sum_pm1_preimageX {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (x : Fin N) (m : Fin T) :
    (∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then pm1 N T ha m (x, ζ) else 0) = a x := by
  have hcongr : (∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then pm1 N T ha m (x, ζ) else 0) =
      xMarginal (pm1 N T ha m) x := by
    rw [xMarginal_apply]
    exact Finset.sum_congr rfl fun ζ _ ↦ by
      split_ifs with h
      · rfl
      · exact (pm1_eq_zero_of_decoder_ne ha h).symm
  rw [hcongr, xMarginal_pm1]

private lemma zMarginal_pm1_eq_of_ne_zero {N T : ℕ} {a : Fin N → ℝ}
    (ha : IsTHotRepresentable N T a) (hTN : T ≤ N) {ζ : ReducedKey N T}
    (hζ : ζ ≠ zeroReducedKey N T) (m : Fin T) :
    zMarginal (pm1 N T ha m) ζ =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard T,
        if ζ ∈ structuralSupportKeys N T S then
          (Classical.choose ((isTHotRepresentable_iff_mem_uniformDegreeCone N T a).mp ha)) S /
            ((T - 1).factorial : ℝ)
        else 0 := by
  have huniq : ∃! x : Fin N, ζ.1 x = m.succ :=
    ((isReducedKey_iff_unique_pos hTN ζ.1).mp ζ.2).resolve_left
      (fun h0 ↦ hζ (Subtype.ext h0)) m
  rcases huniq with ⟨x₀, hx₀, hx₀_uniq⟩
  rw [zMarginal_apply, Finset.sum_eq_single x₀]
  · rw [pm1_def, pm1OfWeights_def]
    exact Finset.sum_congr rfl fun S _ ↦ by simp [hx₀]
  · intro x _ hxne
    exact pm1_eq_zero_of_decoder_ne ha fun heq ↦ hxne (hx₀_uniq x heq)
  · intro hx₀_mem; exact False.elim (hx₀_mem (Finset.mem_univ x₀))

/-- Row-sum invariance for $P_m^{(1)}$ across all messages $m_1, m_2 \in \mathrm{Fin}\,T$. -/
theorem zMarginal_pm1_eq {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (m₁ m₂ : Fin T) :
    zMarginal (pm1 N T ha m₁) = zMarginal (pm1 N T ha m₂) := by
  ext ζ
  by_cases hTN : T ≤ N
  · by_cases hζ : ζ = zeroReducedKey N T
    · subst hζ; simp [zMarginal_apply, pm1_zeroReducedKey]
    · rw [zMarginal_pm1_eq_of_ne_zero ha hTN hζ m₁, zMarginal_pm1_eq_of_ne_zero ha hTN hζ m₂]
  · simp [zMarginal_apply, pm1_def, pm1OfWeights_def,
      powersetCard_univ_fin_eq_empty (Nat.lt_of_not_ge hTN)]

/-- Nonnegativity of `zMarginal (pm1 N T ha m) ζ`. -/
lemma zMarginal_pm1_nonneg {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (m : Fin T) (ζ : ReducedKey N T) : 0 ≤ zMarginal (pm1 N T ha m) ζ :=
  Finset.sum_nonneg fun x _ ↦ pm1_nonneg ha m (x, ζ)

/-- `zMarginal (pm1 N T ha m)` vanishes at the all-zero key `zeroReducedKey N T`. -/
lemma zMarginal_pm1_zeroReducedKey {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (m : Fin T) : zMarginal (pm1 N T ha m) (zeroReducedKey N T) = 0 := by
  simp [zMarginal_apply, pm1_zeroReducedKey]

/-- Preimage row-sum identity for $P_m^{(1)}$:
$\sum_{\zeta : \gamma(x, \zeta) = m} \sum_{x'} P_{m_0}^{(1)}(x', \zeta) = a(x)$. -/
theorem sum_zMarginal_pm1_preimageX {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (x : Fin N) (m m₀ : Fin T) :
    (∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then zMarginal (pm1 N T ha m₀) ζ else 0) = a x := by
  have hcongr : (∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then zMarginal (pm1 N T ha m₀) ζ else 0) =
      ∑ ζ : ReducedKey N T,
        if reducedKeyDecoder N T x ζ = m.succ then pm1 N T ha m (x, ζ) else 0 := by
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    split_ifs with hdec
    · rw [zMarginal_pm1_eq ha m₀ m, zMarginal_apply, Finset.sum_eq_single x]
      · intro x' _ hx'
        refine pm1_eq_zero_of_decoder_ne ha fun heq ↦ ?_
        have hdisj := disjoint_decoderPreimageX_reducedKey hx' m
        rw [Finset.disjoint_left] at hdisj
        exact hdisj (mem_decoderPreimageX.mpr heq) (mem_decoderPreimageX.mpr hdec)
      · intro hxm; exact False.elim (hxm (Finset.mem_univ x))
    · rfl
  rw [hcongr, sum_pm1_preimageX]

/-- Total mass of `pm1 N T ha m` equals $\sum_i a_i$. -/
lemma sum_pm1_eq_sum {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a) (m : Fin T) :
    ∑ p : Fin N × ReducedKey N T, pm1 N T ha m p = ∑ x : Fin N, a x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← xMarginal_apply, xMarginal_pm1]

/-- Total mass of `zMarginal (pm1 N T ha m)` equals $\sum_i a_i$. -/
lemma sum_zMarginal_pm1_eq_sum {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (m : Fin T) :
    ∑ ζ : ReducedKey N T, zMarginal (pm1 N T ha m) ζ = ∑ x : Fin N, a x := by
  simp_rw [zMarginal_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← xMarginal_apply, xMarginal_pm1]

/-- When `IsProbDist a`, every `pm1 N T ha m` is a joint probability distribution. -/
theorem isProbDist_pm1 {N T : ℕ} {a : Fin N → ℝ} (ha : IsTHotRepresentable N T a)
    (ha_prob : IsProbDist a) (m : Fin T) : IsProbDist (pm1 N T ha m) :=
  isProbDist_iff.mpr ⟨pm1_nonneg ha m, (sum_pm1_eq_sum ha m).trans ha_prob.sum_eq_one⟩

end StructuralBasisPM1

end Papers.arxiv_2604_08759
