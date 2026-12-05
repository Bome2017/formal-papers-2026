/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Bayati, Fereshteh Sady,
   "Multiplicative spectral functions on some Banach function algebras", arXiv:2605.04575,
   https://arxiv.org/abs/2605.04575. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_04575/README.md.
-/

public import Papers.arxiv_2605_04575.SpectrumAndPeaking

import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous and Lipschitz Function Algebras, Naturality, and Lemma 2.4

This module constructs the concrete Banach function algebras `C(X)` and `Lip(X)` from Section 2
and establishes Lemma 2.4 for `Lip(X)` in
N. Bayati and F. Sady, *Multiplicative spectral functions on some Banach function algebras*
(`arXiv:2605.04575`):

* **Self-adjoint inverse-closed naturality criterion** (`isNatural_of_star_closed_inv_closed`):
  any conjugate-closed Banach function algebra `A` on a compact Hausdorff space `X` in which
  every nowhere-vanishing element is invertible is natural (`A.IsNatural`).
* **The uniform algebra `C(X)`** (`continuousFunctionAlgebra`,
  `continuousFunctionAlgebra_isUniformAlgebra`, `continuousFunctionAlgebra_isNatural`,
  `continuousFunctionAlgebra_choquetBoundary`, `continuousFunctionAlgebra_hasConj`).
* **The Lipschitz Banach function algebra `Lip(X)`** (`lipConst`, `lipschitzSubalgebra`,
  `lipschitzFunctionAlgebra`, `lipschitzFunctionAlgebra_isNatural`,
  `lipschitzFunctionAlgebra_choquetBoundary`, `lipschitzFunctionAlgebra_hasConj`) endowed with
  the norm `‖f‖ = ‖(f : C(X, ℂ))‖ + lipConst f`.
* **Lemma 2.4 for `Lip(X)` and Bishop property** (`lemma_mult_lip`,
  `lipschitzFunctionAlgebra_hasBishopProperty`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_04575

open Filter Metric Set Topology
open scoped NNReal

section NaturalityAndContinuous

universe u

/-- Any conjugate-closed Banach function algebra `A` on a compact Hausdorff space `X` in which
every nowhere-vanishing element is a unit is natural (`A.IsNatural`). -/
theorem isNatural_of_star_closed_inv_closed {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : BanachFunctionAlgebra X)
    (hconj : ∀ f : A, ∃ f_conj : A,
      ∀ x : X, A.toContinuousMap f_conj x = star (A.toContinuousMap f x))
    (hinv : ∀ f : A, (∀ x : X, A.toContinuousMap f x ≠ 0) → IsUnit f) :
    A.IsNatural := by
  intro ψ
  by_contra hnot
  push Not at hnot
  have hex_g : ∀ x : X, ∃ g : A, ψ g = 0 ∧ A.toContinuousMap g x ≠ 0 := by
    intro x
    obtain ⟨f, hf⟩ := hnot x
    refine ⟨f - algebraMap ℂ A (ψ f), ?_, ?_⟩
    · simp
    · simp only [map_sub, ContinuousMap.sub_apply, BanachFunctionAlgebra.toContinuousMap_apply]
      have halg : (algebraMap ℂ A (ψ f)).val = algebraMap ℂ C(X, ℂ) (ψ f) := rfl
      rw [halg, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      exact sub_ne_zero.mpr hf.symm
  choose gx hgx_ψ hgx_x using hex_g
  let U : X → Set X := fun x ↦ {y : X | A.toContinuousMap (gx x) y ≠ 0}
  have hU_open : ∀ x : X, IsOpen (U x) := fun x ↦
    isOpen_ne.preimage (A.toContinuousMap (gx x)).continuous
  have hU_cover : (univ : Set X) ⊆ ⋃ x : X, U x := fun y _ ↦
    mem_iUnion.mpr ⟨y, hgx_x y⟩
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  choose gx_conj hgx_conj using fun x : X ↦ hconj (gx x)
  let h : A := ∑ x ∈ s, gx x * gx_conj x
  have hψ_h : ψ h = 0 := by
    simp only [h, map_sum, map_mul, hgx_ψ, zero_mul, Finset.sum_const_zero]
  have hh_ne : ∀ y : X, A.toContinuousMap h y ≠ 0 := by
    intro y
    have hy_mem : y ∈ ⋃ x ∈ s, U x := hs_cover (mem_univ y)
    rw [mem_iUnion₂] at hy_mem
    obtain ⟨x₀, hx₀s, hyU⟩ := hy_mem
    have hre_pos : 0 < (A.toContinuousMap h y).re := by
      have hre_eq : (A.toContinuousMap h y).re =
          ∑ x ∈ s, Complex.normSq (A.toContinuousMap (gx x) y) := by
        simp only [h, map_sum, map_mul, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
          Complex.re_sum, hgx_conj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hre_eq]
      refine Finset.sum_pos' (fun x _ ↦ Complex.normSq_nonneg _) ⟨x₀, hx₀s, ?_⟩
      exact Complex.normSq_pos.mpr hyU
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hu : IsUnit (ψ h) := (hinv h hh_ne).map ψ
  rw [hψ_h, isUnit_zero_iff] at hu
  exact zero_ne_one hu

private def ofRealContinuousMap {X : Type u} [TopologicalSpace X] (g : C(X, ℝ)) : C(X, ℂ) where
  toFun x := (g x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp g.continuous

private def starContinuousMap {X : Type u} [TopologicalSpace X] (f : C(X, ℂ)) : C(X, ℂ) where
  toFun x := star (f x)
  continuous_toFun := continuous_star.comp f.continuous

/-- The uniform algebra `C(X, ℂ)` of all continuous complex-valued functions on a compact
Hausdorff space `X`. -/
def continuousFunctionAlgebra (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    BanachFunctionAlgebra X where
  carrier := ⊤
  separatesPoints := by
    intro x y hxy
    obtain ⟨g, hgx, hgy, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (Set.disjoint_singleton.mpr hxy)
    refine ⟨ofRealContinuousMap g, trivial, ?_⟩
    simp [ofRealContinuousMap, hgx (mem_singleton x), hgy (mem_singleton y)]
  normedCommRing := inferInstance
  normedAlgebra := inferInstance
  completeSpace :=
    (isClosed_univ : IsClosed ((⊤ : Subalgebra ℂ C(X, ℂ)) : Set C(X, ℂ))).completeSpace_coe

/-- `continuousFunctionAlgebra X` is a uniform algebra. -/
theorem continuousFunctionAlgebra_isUniformAlgebra (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    (continuousFunctionAlgebra X).IsUniformAlgebra := fun _ ↦ rfl

/-- Every element of `continuousFunctionAlgebra X` has its pointwise complex conjugate in the
algebra. -/
theorem continuousFunctionAlgebra_hasConj (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : continuousFunctionAlgebra X) :
    ∃ f_conj : continuousFunctionAlgebra X,
      ∀ x : X, (continuousFunctionAlgebra X).toContinuousMap f_conj x =
        star ((continuousFunctionAlgebra X).toContinuousMap f x) :=
  ⟨⟨⟨starContinuousMap ((continuousFunctionAlgebra X).toContinuousMap f), trivial⟩⟩,
    fun _ ↦ rfl⟩

/-- `continuousFunctionAlgebra X` is natural (`IsNatural`). -/
theorem continuousFunctionAlgebra_isNatural (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    (continuousFunctionAlgebra X).IsNatural := by
  refine isNatural_of_star_closed_inv_closed (continuousFunctionAlgebra X)
    (continuousFunctionAlgebra_hasConj X) fun f hne ↦ ?_
  let g : C(X, ℂ) :=
    { toFun := fun x ↦ ((continuousFunctionAlgebra X).toContinuousMap f x)⁻¹
      continuous_toFun :=
        ((continuousFunctionAlgebra X).toContinuousMap f).continuous.inv₀ hne }
  refine isUnit_iff_exists_inv.mpr ⟨⟨⟨g, trivial⟩⟩, ?_⟩
  ext x
  exact mul_inv_cancel₀ (hne x)

/-- Every point of `X` belongs to the Choquet boundary of `continuousFunctionAlgebra X`. -/
theorem continuousFunctionAlgebra_choquetBoundary (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    (continuousFunctionAlgebra X).choquetBoundary = Set.univ := by
  ext x₀
  simp only [mem_univ, iff_true]
  refine (continuousFunctionAlgebra X).strongBoundary_subset_choquetBoundary ?_
  rw [BanachFunctionAlgebra.mem_strongBoundary_iff]
  intro U hU ε hε
  obtain ⟨V, hVU, hV_open, hx₀V⟩ := mem_nhds_iff.mp hU
  obtain ⟨g, hgV, hgx₀, hgrange⟩ := exists_continuous_zero_one_of_isClosed
    hV_open.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.mpr (not_not.mpr hx₀V))
  let f : continuousFunctionAlgebra X := ⟨⟨ofRealContinuousMap g, trivial⟩⟩
  have hfnorm : ‖(continuousFunctionAlgebra X).toContinuousMap f‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_) ?_
    · have h01 := hgrange x
      simp only [f, BanachFunctionAlgebra.toContinuousMap_apply, ofRealContinuousMap,
        ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg h01.1]
      exact h01.2
    · calc (1 : ℝ) = ‖(continuousFunctionAlgebra X).toContinuousMap f x₀‖ := by
            simp [f, ofRealContinuousMap, hgx₀ (mem_singleton x₀)]
        _ ≤ ‖(continuousFunctionAlgebra X).toContinuousMap f‖ :=
            ContinuousMap.norm_coe_le_norm _ x₀
  refine ⟨f, ?_, hfnorm, fun x hxU ↦ ?_⟩
  · simp [f, ofRealContinuousMap, hgx₀ (mem_singleton x₀)]
  · have hxV : x ∈ Vᶜ := fun hx ↦ hxU (hVU hx)
    simp [f, ofRealContinuousMap, hgV hxV, hε.le]

end NaturalityAndContinuous

section LipschitzSemiNorm

universe u

variable {X : Type u} [MetricSpace X]

/-- The minimal Lipschitz constant `p(f) = ⨅ {K : ℝ≥0 // LipschitzWith K f}, (K : ℝ)` of a
continuous complex-valued function `f : C(X, ℂ)`. -/
def lipConst (f : C(X, ℂ)) : ℝ :=
  ⨅ (K : {K : ℝ≥0 // LipschitzWith K f}), (K.1 : ℝ)

theorem lipConst_nonneg (f : C(X, ℂ)) : 0 ≤ lipConst f := by
  by_cases h : Nonempty {K : ℝ≥0 // LipschitzWith K f}
  · have : Nonempty {K : ℝ≥0 // LipschitzWith K f} := h
    exact le_ciInf fun K ↦ K.1.coe_nonneg
  · rw [not_nonempty_iff] at h
    simp [lipConst]

/-- The minimal Lipschitz constant of `f` bundled as a nonnegative real `ℝ≥0`. -/
def lipConstNNReal (f : C(X, ℂ)) : ℝ≥0 :=
  ⟨lipConst f, lipConst_nonneg f⟩

theorem lipConst_le_of_lipschitzWith {f : C(X, ℂ)} {K : ℝ≥0} (hK : LipschitzWith K f) :
    lipConst f ≤ K :=
  ciInf_le (f := fun K : {K : ℝ≥0 // LipschitzWith K f} ↦ (K.1 : ℝ))
    ⟨0, by rintro _ ⟨_, rfl⟩; exact NNReal.coe_nonneg _⟩ ⟨K, hK⟩

theorem lipschitzWith_lipConst {f : C(X, ℂ)} (hf : ∃ K : ℝ≥0, LipschitzWith K f) :
    LipschitzWith ⟨lipConst f, lipConst_nonneg f⟩ f := by
  obtain ⟨K₀, hK₀⟩ := hf
  have : Nonempty {K : ℝ≥0 // LipschitzWith K f} := ⟨⟨K₀, hK₀⟩⟩
  change LipschitzWith (lipConstNNReal f) f
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · rw [← hd0, mul_zero, dist_le_zero]
    exact dist_eq_zero.mp hd0.symm ▸ rfl
  · change dist (f x) (f y) ≤ lipConst f * dist x y
    rw [← div_le_iff₀ hdpos]
    refine le_ciInf fun K ↦ ?_
    rw [div_le_iff₀ hdpos]
    exact (lipschitzWith_iff_dist_le_mul.mp K.2) x y

theorem lipConst_zero : lipConst (0 : C(X, ℂ)) = 0 :=
  le_antisymm ((lipConst_le_of_lipschitzWith (LipschitzWith.const' (0 : ℂ))).trans_eq
    NNReal.coe_zero) (lipConst_nonneg _)

theorem lipConst_one : lipConst (1 : C(X, ℂ)) = 0 :=
  le_antisymm ((lipConst_le_of_lipschitzWith (LipschitzWith.const' (1 : ℂ))).trans_eq
    NNReal.coe_zero) (lipConst_nonneg _)

theorem lipConst_neg (f : C(X, ℂ)) : lipConst (-f) = lipConst f := by
  have heq : ∀ K : ℝ≥0, LipschitzWith K (-f) ↔ LipschitzWith K f := fun K ↦ by
    simp only [lipschitzWith_iff_dist_le_mul, ContinuousMap.neg_apply, dist_neg_neg]
  by_cases h : Nonempty {K : ℝ≥0 // LipschitzWith K f}
  · obtain ⟨K₀, hK₀⟩ := h
    refine le_antisymm ?_ ?_
    · have : Nonempty {K : ℝ≥0 // LipschitzWith K f} := ⟨⟨K₀, hK₀⟩⟩
      exact le_ciInf fun K ↦ lipConst_le_of_lipschitzWith ((heq K.1).mpr K.2)
    · have : Nonempty {K : ℝ≥0 // LipschitzWith K (-f)} := ⟨⟨K₀, (heq K₀).mpr hK₀⟩⟩
      exact le_ciInf fun K ↦ lipConst_le_of_lipschitzWith ((heq K.1).mp K.2)
  · have h1 : IsEmpty {K : ℝ≥0 // LipschitzWith K f} := not_nonempty_iff.mp h
    have h2 : IsEmpty {K : ℝ≥0 // LipschitzWith K (-f)} :=
      ⟨fun K ↦ h1.false ⟨K.1, (heq K.1).mp K.2⟩⟩
    simp [lipConst]

theorem lipConst_add_le {f g : C(X, ℂ)} (hf : ∃ K, LipschitzWith K f)
    (hg : ∃ K, LipschitzWith K g) :
    lipConst (f + g) ≤ lipConst f + lipConst g := by
  have hsum : LipschitzWith (lipConstNNReal f + lipConstNNReal g) (f + g) :=
    (lipschitzWith_lipConst hf).add (lipschitzWith_lipConst hg)
  exact (lipConst_le_of_lipschitzWith hsum).trans le_rfl

theorem lipConst_smul_le (c : ℂ) {f : C(X, ℂ)} (hf : ∃ K, LipschitzWith K f) :
    lipConst (c • f) ≤ ‖c‖ * lipConst f := by
  have hsmul : LipschitzWith (‖c‖₊ * lipConstNNReal f) (c • f) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have h1 : dist (f x) (f y) ≤ lipConst f * dist x y :=
      (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_lipConst hf)) x y
    simp only [ContinuousMap.smul_apply, smul_eq_mul, dist_eq_norm, ← mul_sub, norm_mul] at h1 ⊢
    calc ‖c‖ * ‖f x - f y‖ ≤ ‖c‖ * (lipConst f * dist x y) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
      _ = (‖c‖ * lipConst f) * dist x y := (mul_assoc _ _ _).symm
  exact (lipConst_le_of_lipschitzWith hsmul).trans le_rfl

theorem lipConst_mul_le [CompactSpace X] {f g : C(X, ℂ)} (hf : ∃ K, LipschitzWith K f)
    (hg : ∃ K, LipschitzWith K g) :
    lipConst (f * g) ≤ ‖f‖ * lipConst g + ‖g‖ * lipConst f := by
  let Kf : ℝ≥0 := lipConstNNReal f
  let Kg : ℝ≥0 := lipConstNNReal g
  have hmul : LipschitzWith (‖f‖₊ * Kg + ‖g‖₊ * Kf : ℝ≥0) (f * g) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [ContinuousMap.mul_apply, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]
    have hsplit : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    have hgx := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_lipConst hg)) x y
    have hfx := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_lipConst hf)) x y
    simp only [dist_eq_norm] at hgx hfx
    calc ‖f x * g x - f y * g y‖
        ≤ ‖f x * (g x - g y)‖ + ‖g y * (f x - f y)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖f x‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖f‖ * (Kg * dist x y) + ‖g‖ * (Kf * dist x y) :=
          add_le_add
            (mul_le_mul (ContinuousMap.norm_coe_le_norm f x) hgx (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (ContinuousMap.norm_coe_le_norm g y) hfx (norm_nonneg _) (norm_nonneg _))
      _ = (‖f‖ * Kg + ‖g‖ * Kf) * dist x y := by ring
  exact (lipConst_le_of_lipschitzWith hmul).trans le_rfl

end LipschitzSemiNorm

section LipschitzAlgebra

universe u

/-- The unital complex subalgebra `Lip(X)` of complex-valued Lipschitz functions on a compact
metric space `X`. -/
def lipschitzSubalgebra (X : Type u) [MetricSpace X] [CompactSpace X] :
    Subalgebra ℂ C(X, ℂ) where
  carrier := {f : C(X, ℂ) | ∃ K : ℝ≥0, LipschitzWith K f}
  mul_mem' {f g} hf hg := ⟨(‖f‖₊ * lipConstNNReal g + ‖g‖₊ * lipConstNNReal f : ℝ≥0), by
    let Kf : ℝ≥0 := lipConstNNReal f
    let Kg : ℝ≥0 := lipConstNNReal g
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [ContinuousMap.mul_apply, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]
    have hsplit : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    have hgx := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_lipConst hg)) x y
    have hfx := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_lipConst hf)) x y
    simp only [dist_eq_norm] at hgx hfx
    calc ‖f x * g x - f y * g y‖
        ≤ ‖f x * (g x - g y)‖ + ‖g y * (f x - f y)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖f x‖ * ‖g x - g y‖ + ‖g y‖ * ‖f x - f y‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖f‖ * (Kg * dist x y) + ‖g‖ * (Kf * dist x y) :=
          add_le_add
            (mul_le_mul (ContinuousMap.norm_coe_le_norm f x) hgx (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (ContinuousMap.norm_coe_le_norm g y) hfx (norm_nonneg _) (norm_nonneg _))
      _ = (‖f‖ * Kg + ‖g‖ * Kf) * dist x y := by ring⟩
  one_mem' := ⟨0, LipschitzWith.const' (1 : ℂ)⟩
  add_mem' {f g} hf hg := ⟨_, (lipschitzWith_lipConst hf).add (lipschitzWith_lipConst hg)⟩
  zero_mem' := ⟨0, LipschitzWith.const' (0 : ℂ)⟩
  algebraMap_mem' c := ⟨0, LipschitzWith.const' c⟩

@[simp]
theorem mem_lipschitzSubalgebra_iff {X : Type u} [MetricSpace X] [CompactSpace X]
    (f : C(X, ℂ)) :
    f ∈ lipschitzSubalgebra X ↔ ∃ K : ℝ≥0, LipschitzWith K f :=
  Iff.rfl

/-- The normed commutative ring structure on `lipschitzSubalgebra X` given by
`‖f‖ = ‖(f : C(X, ℂ))‖ + lipConst f`. -/
@[instance_reducible]
def lipschitzNormedCommRing (X : Type u) [MetricSpace X] [CompactSpace X] :
    NormedCommRing (lipschitzSubalgebra X) where
  norm f := ‖(f : C(X, ℂ))‖ + lipConst (f : C(X, ℂ))
  dist f g := ‖((f - g : lipschitzSubalgebra X) : C(X, ℂ))‖ +
    lipConst ((f - g : lipschitzSubalgebra X) : C(X, ℂ))
  dist_self f := by simp [lipConst_zero]
  dist_comm f g := by
    change ‖(f : C(X, ℂ)) - (g : C(X, ℂ))‖ + lipConst ((f : C(X, ℂ)) - (g : C(X, ℂ))) =
      ‖(g : C(X, ℂ)) - (f : C(X, ℂ))‖ + lipConst ((g : C(X, ℂ)) - (f : C(X, ℂ)))
    rw [norm_sub_rev (f : C(X, ℂ)) (g : C(X, ℂ)), ← neg_sub (g : C(X, ℂ)) (f : C(X, ℂ)),
      lipConst_neg]
  dist_triangle f g h := by
    simp only [Subalgebra.coe_sub]
    have hsub : (f : C(X, ℂ)) - (h : C(X, ℂ)) =
        ((f : C(X, ℂ)) - (g : C(X, ℂ))) + ((g : C(X, ℂ)) - (h : C(X, ℂ))) := by abel
    rw [hsub]
    have h1 := norm_add_le ((f : C(X, ℂ)) - (g : C(X, ℂ))) ((g : C(X, ℂ)) - (h : C(X, ℂ)))
    have h2 := lipConst_add_le (f := (f : C(X, ℂ)) - (g : C(X, ℂ)))
      (g := (g : C(X, ℂ)) - (h : C(X, ℂ)))
      ((mem_lipschitzSubalgebra_iff _).mp ((lipschitzSubalgebra X).sub_mem f.2 g.2))
      ((mem_lipschitzSubalgebra_iff _).mp ((lipschitzSubalgebra X).sub_mem g.2 h.2))
    linarith
  eq_of_dist_eq_zero {f g} h := by
    change ‖((f - g : lipschitzSubalgebra X) : C(X, ℂ))‖ +
      lipConst ((f - g : lipschitzSubalgebra X) : C(X, ℂ)) = 0 at h
    have h1 : ‖((f - g : lipschitzSubalgebra X) : C(X, ℂ))‖ ≤ 0 := by
      linarith [lipConst_nonneg ((f - g : lipschitzSubalgebra X) : C(X, ℂ))]
    have h2 := norm_le_zero_iff.mp h1
    exact sub_eq_zero.mp (Subtype.ext h2)
  dist_eq f g := by
    have heq : f - g = -(-f + g) := by abel
    rw [heq, Subalgebra.coe_neg, norm_neg, lipConst_neg]
  norm_mul_le f g := by
    simp only [Subalgebra.coe_mul]
    have h1 := norm_mul_le (f : C(X, ℂ)) (g : C(X, ℂ))
    have h2 := lipConst_mul_le (f := (f : C(X, ℂ))) (g := (g : C(X, ℂ)))
      ((mem_lipschitzSubalgebra_iff _).mp f.2) ((mem_lipschitzSubalgebra_iff _).mp g.2)
    have hnf := norm_nonneg (f : C(X, ℂ))
    have hng := norm_nonneg (g : C(X, ℂ))
    have hlf := lipConst_nonneg (f : C(X, ℂ))
    have hlg := lipConst_nonneg (g : C(X, ℂ))
    nlinarith

/-- The Banach function algebra `Lip(X)` on a compact metric space `(X, d)` endowed with the norm
`‖f‖ = ‖(f : C(X, ℂ))‖ + lipConst f` (Section 2(i)). -/
def lipschitzFunctionAlgebra (X : Type u) [MetricSpace X] [CompactSpace X] :
    BanachFunctionAlgebra X where
  carrier := lipschitzSubalgebra X
  separatesPoints := by
    intro x y hxy
    let g : C(X, ℂ) :=
      { toFun := fun z ↦ (dist z x : ℂ)
        continuous_toFun :=
          Complex.continuous_ofReal.comp (continuous_id.dist continuous_const) }
    have hg_lip : g ∈ lipschitzSubalgebra X := by
      rw [mem_lipschitzSubalgebra_iff]
      refine ⟨1, lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_⟩
      simp only [g, ContinuousMap.coe_mk, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      exact abs_dist_sub_le a b x
    refine ⟨g, hg_lip, ?_⟩
    simp only [g, ContinuousMap.coe_mk, dist_self, Complex.ofReal_zero, ne_eq]
    rw [eq_comm, Complex.ofReal_eq_zero, dist_eq_zero]
    exact Ne.symm hxy
  normedCommRing := lipschitzNormedCommRing X
  toCommRing_eq := rfl
  normedAlgebra :=
    let _ := (lipschitzNormedCommRing X).toSeminormedRing
    { toAlgebra := (lipschitzSubalgebra X).algebra
      norm_smul_le c f := by
        change ‖((c • f : lipschitzSubalgebra X) : C(X, ℂ))‖ +
          lipConst ((c • f : lipschitzSubalgebra X) : C(X, ℂ)) ≤
          ‖c‖ * (‖(f : C(X, ℂ))‖ + lipConst (f : C(X, ℂ)))
        simp only [SetLike.val_smul]
        have h1 : ‖c • (f : C(X, ℂ))‖ = ‖c‖ * ‖(f : C(X, ℂ))‖ := norm_smul c (f : C(X, ℂ))
        have h2 := lipConst_smul_le c (f := (f : C(X, ℂ)))
          ((mem_lipschitzSubalgebra_iff _).mp f.2)
        linarith }
  toSMul_eq := rfl
  completeSpace :=
    @Metric.complete_of_cauchySeq_tendsto (lipschitzSubalgebra X)
      (lipschitzNormedCommRing X).toPseudoMetricSpace fun F hF ↦ by
      rw [@Metric.cauchySeq_iff (lipschitzSubalgebra X) ℕ
        (lipschitzNormedCommRing X).toPseudoMetricSpace] at hF
      have hF_unif : CauchySeq (fun n ↦ ((F n : lipschitzSubalgebra X) : C(X, ℂ))) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hF ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 := hN m hm n hn
        change ‖((F m - F n : lipschitzSubalgebra X) : C(X, ℂ))‖ +
          lipConst ((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) < ε at h1
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (lipConst_nonneg _)).trans_lt h1
      obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete hF_unif
      obtain ⟨N0, hN0⟩ := hF 1 zero_lt_one
      let M : ℝ := ‖((F N0 : lipschitzSubalgebra X) : C(X, ℂ))‖ +
        lipConst ((F N0 : lipschitzSubalgebra X) : C(X, ℂ)) + 1
      have hM_nonneg : 0 ≤ M := by
        dsimp [M]
        linarith [norm_nonneg ((F N0 : lipschitzSubalgebra X) : C(X, ℂ)),
          lipConst_nonneg ((F N0 : lipschitzSubalgebra X) : C(X, ℂ))]
      let M_nn : ℝ≥0 := ⟨M, hM_nonneg⟩
      have hFn_lip : ∀ n ≥ N0, LipschitzWith M_nn
          ((F n : lipschitzSubalgebra X) : C(X, ℂ)) := by
        intro n hn
        have hd := hN0 n hn N0 le_rfl
        change ‖((F n - F N0 : lipschitzSubalgebra X) : C(X, ℂ))‖ +
          lipConst ((F n - F N0 : lipschitzSubalgebra X) : C(X, ℂ)) < 1 at hd
        have hle : lipConst ((F n : lipschitzSubalgebra X) : C(X, ℂ)) ≤ M := by
          have hsub : ((F n : lipschitzSubalgebra X) : C(X, ℂ)) =
              (((F n - F N0 : lipschitzSubalgebra X) : C(X, ℂ))) +
                ((F N0 : lipschitzSubalgebra X) : C(X, ℂ)) :=
            congrArg Subtype.val (sub_add_cancel (F n) (F N0)).symm
          rw [hsub]
          have h1 := lipConst_add_le
            (f := ((F n - F N0 : lipschitzSubalgebra X) : C(X, ℂ)))
            (g := ((F N0 : lipschitzSubalgebra X) : C(X, ℂ)))
            ((mem_lipschitzSubalgebra_iff _).mp ((lipschitzSubalgebra X).sub_mem (F n).2 (F N0).2))
            ((mem_lipschitzSubalgebra_iff _).mp (F N0).2)
          have h2 : lipConst (((F n - F N0 : lipschitzSubalgebra X) : C(X, ℂ))) ≤ 1 :=
            (le_add_of_nonneg_left (norm_nonneg _)).trans hd.le
          refine h1.trans ?_
          calc lipConst (((F n - F N0 : lipschitzSubalgebra X) : C(X, ℂ))) +
                  lipConst ((F N0 : lipschitzSubalgebra X) : C(X, ℂ))
              ≤ 1 + lipConst ((F N0 : lipschitzSubalgebra X) : C(X, ℂ)) := by linarith [h2]
            _ ≤ M := by
                dsimp [M]
                linarith [norm_nonneg ((F N0 : lipschitzSubalgebra X) : C(X, ℂ))]
        exact (lipschitzWith_lipConst ((mem_lipschitzSubalgebra_iff _).mp (F n).2)).weaken
          (Subtype.mk_le_mk.mpr hle)
      have hlim_lip : LipschitzWith M_nn lim := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        have ht1 : Tendsto (fun n ↦ dist (((F n : lipschitzSubalgebra X) : C(X, ℂ)) x)
            (((F n : lipschitzSubalgebra X) : C(X, ℂ)) y)) atTop (𝓝 (dist (lim x) (lim y))) :=
          ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at x).dist
            ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at y)
        refine le_of_tendsto ht1 ?_
        filter_upwards [eventually_ge_atTop N0] with n hn
        exact (lipschitzWith_iff_dist_le_mul.mp (hFn_lip n hn)) x y
      let limSub : lipschitzSubalgebra X := ⟨lim, ⟨M_nn, hlim_lip⟩⟩
      refine ⟨limSub, (@Metric.tendsto_nhds _ _
        (lipschitzNormedCommRing X).toPseudoMetricSpace).mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hF (ε / 3) (by positivity)
      filter_upwards [eventually_ge_atTop N] with m hm
      have hdiff_unif : ‖(((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)))‖ ≤ ε / 3 := by
        have ht : Tendsto (fun n ↦ ‖(((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)))‖) atTop
            (𝓝 ‖(((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)))‖) := by
          have h1 : Tendsto (fun n ↦ ((F m : lipschitzSubalgebra X) : C(X, ℂ)) -
              ((F n : lipschitzSubalgebra X) : C(X, ℂ))) atTop
              (𝓝 (((F m : lipschitzSubalgebra X) : C(X, ℂ)) - lim)) :=
            tendsto_const_nhds.sub hlim
          simpa [Subalgebra.coe_sub, limSub] using h1.norm
        refine le_of_tendsto ht ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hd := (hN m hm n hn).le
        change ‖((F m - F n : lipschitzSubalgebra X) : C(X, ℂ))‖ +
          lipConst ((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) ≤ ε / 3 at hd
        exact (le_add_of_nonneg_right (lipConst_nonneg _)).trans hd
      let eps3_nn : ℝ≥0 := ⟨ε / 3, by positivity⟩
      have hdiff_lip : LipschitzWith eps3_nn
          (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ))) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        have ht : Tendsto (fun n ↦ dist
            (((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) x)
            (((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) y)) atTop
            (𝓝 (dist (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)) x)
              (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)) y))) := by
          have hx_lim : Tendsto (fun n ↦ (((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) x))
              atTop (𝓝 (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)) x)) := by
            have h1 := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at x
            simpa [Subalgebra.coe_sub, limSub] using tendsto_const_nhds.sub h1
          have hy_lim : Tendsto (fun n ↦ (((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) y))
              atTop (𝓝 (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)) y)) := by
            have h1 := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim).tendsto_at y
            simpa [Subalgebra.coe_sub, limSub] using tendsto_const_nhds.sub h1
          exact hx_lim.dist hy_lim
        refine le_of_tendsto ht ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hd := (hN m hm n hn).le
        change ‖((F m - F n : lipschitzSubalgebra X) : C(X, ℂ))‖ +
          lipConst ((F m - F n : lipschitzSubalgebra X) : C(X, ℂ)) ≤ ε / 3 at hd
        have hlc : lipConst (((F m - F n : lipschitzSubalgebra X) : C(X, ℂ))) ≤ ε / 3 :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans hd
        have h1 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_lipConst
          ((mem_lipschitzSubalgebra_iff _).mp ((lipschitzSubalgebra X).sub_mem (F m).2 (F n).2))))
          x y
        change dist _ _ ≤ lipConst _ * dist x y at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hlc dist_nonneg)
      have hlip_le : lipConst (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ))) ≤ ε / 3 :=
        lipConst_le_of_lipschitzWith hdiff_lip
      change ‖(((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ)))‖ +
        lipConst (((F m - limSub : lipschitzSubalgebra X) : C(X, ℂ))) < ε
      linarith

/-- Every element of `lipschitzFunctionAlgebra X` has its pointwise complex conjugate in the
algebra. -/
theorem lipschitzFunctionAlgebra_hasConj (X : Type u) [MetricSpace X] [CompactSpace X]
    (f : lipschitzFunctionAlgebra X) :
    ∃ f_conj : lipschitzFunctionAlgebra X,
      ∀ x : X, (lipschitzFunctionAlgebra X).toContinuousMap f_conj x =
        star ((lipschitzFunctionAlgebra X).toContinuousMap f x) := by
  obtain ⟨K, hK⟩ := (mem_lipschitzSubalgebra_iff _).mp f.val.2
  have hstar_lip : starContinuousMap ((lipschitzFunctionAlgebra X).toContinuousMap f) ∈
      (lipschitzFunctionAlgebra X).carrier := by
    rw [show (lipschitzFunctionAlgebra X).carrier = lipschitzSubalgebra X from rfl,
      mem_lipschitzSubalgebra_iff]
    refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    simpa [starContinuousMap, dist_star_star] using
      (lipschitzWith_iff_dist_le_mul.mp hK) x y
  exact ⟨⟨⟨starContinuousMap ((lipschitzFunctionAlgebra X).toContinuousMap f), hstar_lip⟩⟩,
    fun _ ↦ rfl⟩

/-- `lipschitzFunctionAlgebra X` is natural (`IsNatural`). -/
theorem lipschitzFunctionAlgebra_isNatural (X : Type u) [MetricSpace X] [CompactSpace X] :
    (lipschitzFunctionAlgebra X).IsNatural := by
  refine isNatural_of_star_closed_inv_closed (lipschitzFunctionAlgebra X)
    (lipschitzFunctionAlgebra_hasConj X) fun f hne ↦ ?_
  by_cases hX : IsEmpty X
  · refine isUnit_iff_exists_inv.mpr ⟨1, ?_⟩
    ext x
    exact IsEmpty.elim hX x
  · rw [not_isEmpty_iff] at hX
    obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((lipschitzFunctionAlgebra X).toContinuousMap f).continuous.norm.continuousOn
    set δ : ℝ := ‖(lipschitzFunctionAlgebra X).toContinuousMap f xmin‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne xmin)
    have hδ_le : ∀ x : X, δ ≤ ‖(lipschitzFunctionAlgebra X).toContinuousMap f x‖ := fun x ↦
      hxmin (mem_univ x)
    obtain ⟨K, hK⟩ := (mem_lipschitzSubalgebra_iff _).mp f.val.2
    let g_cm : C(X, ℂ) :=
      { toFun := fun x ↦ ((lipschitzFunctionAlgebra X).toContinuousMap f x)⁻¹
        continuous_toFun :=
          ((lipschitzFunctionAlgebra X).toContinuousMap f).continuous.inv₀ hne }
    let K_inv : ℝ≥0 := ⟨(δ ^ 2)⁻¹ * K, by positivity⟩
    have hg_lip : g_cm ∈ (lipschitzFunctionAlgebra X).carrier := by
      rw [show (lipschitzFunctionAlgebra X).carrier = lipschitzSubalgebra X from rfl,
        mem_lipschitzSubalgebra_iff]
      refine ⟨K_inv, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
      simp only [g_cm, ContinuousMap.coe_mk, dist_eq_norm, K_inv]
      have hsub : ((lipschitzFunctionAlgebra X).toContinuousMap f x)⁻¹ -
          ((lipschitzFunctionAlgebra X).toContinuousMap f y)⁻¹ =
          ((lipschitzFunctionAlgebra X).toContinuousMap f y -
            (lipschitzFunctionAlgebra X).toContinuousMap f x) /
            ((lipschitzFunctionAlgebra X).toContinuousMap f x *
              (lipschitzFunctionAlgebra X).toContinuousMap f y) :=
        inv_sub_inv (hne x) (hne y)
      rw [hsub, norm_div, norm_mul]
      have hnum : ‖(lipschitzFunctionAlgebra X).toContinuousMap f y -
          (lipschitzFunctionAlgebra X).toContinuousMap f x‖ ≤ K * dist x y := by
        simpa [dist_eq_norm, dist_comm] using (lipschitzWith_iff_dist_le_mul.mp hK) y x
      have hden : δ ^ 2 ≤ ‖(lipschitzFunctionAlgebra X).toContinuousMap f x‖ *
          ‖(lipschitzFunctionAlgebra X).toContinuousMap f y‖ := by
        nlinarith [hδ_le x, hδ_le y]
      calc ‖(lipschitzFunctionAlgebra X).toContinuousMap f y -
              (lipschitzFunctionAlgebra X).toContinuousMap f x‖ /
            (‖(lipschitzFunctionAlgebra X).toContinuousMap f x‖ *
              ‖(lipschitzFunctionAlgebra X).toContinuousMap f y‖)
          ≤ (K * dist x y) / (δ ^ 2) :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ_pos) hden
        _ = (δ ^ 2)⁻¹ * K * dist x y := by ring
    refine isUnit_iff_exists_inv.mpr ⟨⟨⟨g_cm, hg_lip⟩⟩, ?_⟩
    ext x
    exact mul_inv_cancel₀ (hne x)

private def strictPeakingLip (X : Type u) [MetricSpace X] [CompactSpace X] (x₀ : X) :
    lipschitzFunctionAlgebra X :=
  let D : ℝ := Metric.diam (univ : Set X) + 1
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith [Metric.diam_nonneg (s := (univ : Set X))]
  let p_cm : C(X, ℂ) :=
    { toFun := fun x ↦ ((max 0 (1 - dist x x₀ / D) : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.sub
          ((continuous_id.dist continuous_const).div_const D))) }
  have hp_lip : p_cm ∈ (lipschitzFunctionAlgebra X).carrier := by
    rw [show (lipschitzFunctionAlgebra X).carrier = lipschitzSubalgebra X from rfl,
      mem_lipschitzSubalgebra_iff]
    refine ⟨⟨D⁻¹, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_⟩
    simp only [p_cm, ContinuousMap.coe_mk, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : |max (0 : ℝ) (1 - dist a x₀ / D) - max (0 : ℝ) (1 - dist b x₀ / D)| ≤
        |(1 - dist a x₀ / D) - (1 - dist b x₀ / D)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(1 - dist a x₀ / D) - (1 - dist b x₀ / D)| = |dist b x₀ - dist a x₀| / D := by
      have heq : (1 - dist a x₀ / D) - (1 - dist b x₀ / D) = (dist b x₀ - dist a x₀) / D := by
        field_simp [hD_pos.ne']
        ring
      rw [heq, abs_div, abs_of_pos hD_pos]
    calc |max (0 : ℝ) (1 - dist a x₀ / D) - max (0 : ℝ) (1 - dist b x₀ / D)|
        ≤ |dist b x₀ - dist a x₀| / D := h1.trans h2.le
      _ ≤ dist b a / D := div_le_div_of_nonneg_right (abs_dist_sub_le b a x₀) hD_pos.le
      _ = D⁻¹ * dist a b := by rw [dist_comm, div_eq_inv_mul]
  ⟨⟨p_cm, hp_lip⟩⟩

private lemma strictPeakingLip_mem_nonnegCone (X : Type u) [MetricSpace X] [CompactSpace X]
    (x₀ : X) : strictPeakingLip X x₀ ∈ nonnegCone (lipschitzFunctionAlgebra X) := by
  intro x
  simp [strictPeakingLip]

private lemma strictPeakingLip_apply_self (X : Type u) [MetricSpace X] [CompactSpace X]
    (x₀ : X) : (lipschitzFunctionAlgebra X).toContinuousMap (strictPeakingLip X x₀) x₀ = 1 := by
  simp [strictPeakingLip]

private lemma strictPeakingLip_apply_lt_one (X : Type u) [MetricSpace X] [CompactSpace X]
    (x₀ : X) {x : X} (hx : x ≠ x₀) :
    ‖(lipschitzFunctionAlgebra X).toContinuousMap (strictPeakingLip X x₀) x‖ < 1 := by
  let D : ℝ := Metric.diam (univ : Set X) + 1
  have hD_pos : 0 < D := by
    dsimp [D]
    linarith [Metric.diam_nonneg (s := (univ : Set X))]
  have hd_pos : 0 < dist x x₀ := dist_pos.mpr hx
  have hval : ‖(lipschitzFunctionAlgebra X).toContinuousMap (strictPeakingLip X x₀) x‖ =
      max 0 (1 - dist x x₀ / D) := by
    simp only [strictPeakingLip, BanachFunctionAlgebra.toContinuousMap_apply, ContinuousMap.coe_mk,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (le_max_left _ _)
  rw [hval, max_lt_iff]
  refine ⟨zero_lt_one, ?_⟩
  have hdiv_pos : 0 < dist x x₀ / D := div_pos hd_pos hD_pos
  linarith

private lemma strictPeakingLip_mem_peakingFunctionsAt (X : Type u) [MetricSpace X]
    [CompactSpace X] (x₀ : X) :
    strictPeakingLip X x₀ ∈ (lipschitzFunctionAlgebra X).peakingFunctionsAt x₀ := by
  refine ⟨strictPeakingLip_apply_self X x₀, fun x ↦ ?_⟩
  by_cases hx : x = x₀
  · subst hx
    exact Or.inr (strictPeakingLip_apply_self X x)
  · left
    rw [Metric.mem_ball, dist_zero_right]
    exact strictPeakingLip_apply_lt_one X x₀ hx

/-- Every point of a compact metric space `X` lies in `(lipschitzFunctionAlgebra X).choquetBoundary`
(Section 2(i)). -/
theorem lipschitzFunctionAlgebra_choquetBoundary (X : Type u) [MetricSpace X] [CompactSpace X] :
    (lipschitzFunctionAlgebra X).choquetBoundary = Set.univ := by
  ext x₀
  simp only [mem_univ, iff_true]
  refine (lipschitzFunctionAlgebra X).strongBoundary_subset_choquetBoundary
    ((lipschitzFunctionAlgebra X).isPeakPoint_mem_strongBoundary ?_)
  refine ⟨strictPeakingLip X x₀, strictPeakingLip_mem_peakingFunctionsAt X x₀, fun x hx1 ↦ ?_⟩
  by_contra hne
  have hlt := strictPeakingLip_apply_lt_one X x₀ hne
  rw [hx1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- **Lemma 2.4 for `Lip(X)`**: for any compact metric space `(X, d)`,
`x₀ : X`, and `f : lipschitzFunctionAlgebra X` with `f x₀ ≠ 0`, there exists a nonnegative
peaking function `g` at `x₀` such that `(f x₀)⁻¹ • f * g` is also a peaking function at `x₀`. -/
theorem lemma_mult_lip (X : Type u) [MetricSpace X] [CompactSpace X] (x₀ : X)
    (f : lipschitzFunctionAlgebra X)
    (hf : (lipschitzFunctionAlgebra X).toContinuousMap f x₀ ≠ 0) :
    ∃ g ∈ (lipschitzFunctionAlgebra X).peakingFunctionsAt x₀ ∩
      nonnegCone (lipschitzFunctionAlgebra X),
      ((lipschitzFunctionAlgebra X).toContinuousMap f x₀)⁻¹ • f * g ∈
        (lipschitzFunctionAlgebra X).peakingFunctionsAt x₀ := by
  set c : ℂ := (lipschitzFunctionAlgebra X).toContinuousMap f x₀
  let ftilde : lipschitzFunctionAlgebra X := c⁻¹ • f
  have hftilde_x₀ : (lipschitzFunctionAlgebra X).toContinuousMap ftilde x₀ = 1 := by
    simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  have hftilde_val_x₀ : (ftilde.val : C(X, ℂ)) x₀ = 1 := hftilde_x₀
  obtain ⟨K, hK⟩ := (mem_lipschitzSubalgebra_iff _).mp ftilde.val.2
  let g₀_cm : C(X, ℂ) :=
    { toFun := fun x ↦
        ((max 0 (min 1 (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde x‖)) : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.min
          (continuous_const.sub
            ((lipschitzFunctionAlgebra X).toContinuousMap ftilde).continuous.norm))) }
  have hg₀_lip : g₀_cm ∈ (lipschitzFunctionAlgebra X).carrier := by
    rw [show (lipschitzFunctionAlgebra X).carrier = lipschitzSubalgebra X from rfl,
      mem_lipschitzSubalgebra_iff]
    refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_⟩
    simp only [g₀_cm, ContinuousMap.coe_mk, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 :
        |max (0 : ℝ) (min 1 (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖)) -
          max (0 : ℝ) (min 1 (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖))| ≤
        |min (1 : ℝ) (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          min (1 : ℝ) (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 :
        |min (1 : ℝ) (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          min (1 : ℝ) (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖)| ≤
        |(2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖)| := by
      rcases le_total (1 : ℝ) (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) with
          h₁ | h₁ <;>
        rcases le_total (1 : ℝ) (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖) with
          h₂ | h₂
      · simp only [min_eq_left h₁, min_eq_left h₂, sub_self, abs_zero, abs_nonneg]
      · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (by linarith)]
        exact (by linarith :
          1 - (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖) ≤
          (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖)).trans (le_abs_self _)
      · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by linarith)]
        exact (by linarith :
          -((2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) - 1) ≤
          -((2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖))).trans (neg_le_abs _)
      · rw [min_eq_right h₁, min_eq_right h₂]
    have h3 :
        |(2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖)| ≤
        ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a -
          (lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖ := by
      have heq : (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖) -
          (2 - ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖) =
          ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖ -
          ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a‖ := by ring
      rw [heq, norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    calc _ ≤ ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde a -
              (lipschitzFunctionAlgebra X).toContinuousMap ftilde b‖ :=
            h1.trans (h2.trans h3)
      _ ≤ K * dist a b := by
            simpa [dist_eq_norm] using (lipschitzWith_iff_dist_le_mul.mp hK) a b
  let g₀ : lipschitzFunctionAlgebra X := ⟨⟨g₀_cm, hg₀_lip⟩⟩
  let h₀ : lipschitzFunctionAlgebra X := strictPeakingLip X x₀
  let g : lipschitzFunctionAlgebra X := h₀ * g₀ * g₀
  have hg₀_nonneg : g₀ ∈ nonnegCone (lipschitzFunctionAlgebra X) := fun x ↦ by
    simp [g₀, g₀_cm]
  have hg_nonneg : g ∈ nonnegCone (lipschitzFunctionAlgebra X) :=
    mul_mem_nonnegCone (mul_mem_nonnegCone (strictPeakingLip_mem_nonnegCone X x₀) hg₀_nonneg)
      hg₀_nonneg
  have hg₀_x₀ : (lipschitzFunctionAlgebra X).toContinuousMap g₀ x₀ = 1 := by
    simp [g₀, g₀_cm, hftilde_val_x₀]
    norm_num
  have hg_x₀ : (lipschitzFunctionAlgebra X).toContinuousMap g x₀ = 1 := by
    simp only [g, map_mul, ContinuousMap.mul_apply, h₀,
      strictPeakingLip_apply_self X x₀, hg₀_x₀, mul_one]
  have hg₀_norm_le1 : ∀ x : X, ‖(lipschitzFunctionAlgebra X).toContinuousMap g₀ x‖ ≤ 1 := by
    intro x
    simp only [g₀, g₀_cm, BanachFunctionAlgebra.toContinuousMap_apply, ContinuousMap.coe_mk,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hg_peak : g ∈ (lipschitzFunctionAlgebra X).peakingFunctionsAt x₀ := by
    refine ⟨hg_x₀, fun x ↦ ?_⟩
    by_cases hx : x = x₀
    · subst hx
      exact Or.inr hg_x₀
    · left
      rw [Metric.mem_ball, dist_zero_right]
      have hh₀_lt := strictPeakingLip_apply_lt_one X x₀ hx
      have hg₀_le := hg₀_norm_le1 x
      have hgnorm : ‖(lipschitzFunctionAlgebra X).toContinuousMap g x‖ ≤
          ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ := by
        simp only [g, map_mul, ContinuousMap.mul_apply, norm_mul]
        calc ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ *
              ‖(lipschitzFunctionAlgebra X).toContinuousMap g₀ x‖ *
              ‖(lipschitzFunctionAlgebra X).toContinuousMap g₀ x‖
            ≤ ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ * 1 * 1 := by
              gcongr
          _ = ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ := by ring
      exact hgnorm.trans_lt hh₀_lt
  refine ⟨g, ⟨hg_peak, hg_nonneg⟩, ?_⟩
  change ftilde * g ∈ (lipschitzFunctionAlgebra X).peakingFunctionsAt x₀
  refine ⟨by simp only [map_mul, ContinuousMap.mul_apply, hftilde_x₀, hg_x₀, mul_one], fun x ↦ ?_⟩
  by_cases hx : x = x₀
  · subst hx
    exact Or.inr (mem_singleton_iff.mpr
      (by simp only [map_mul, ContinuousMap.mul_apply, hftilde_x₀, hg_x₀, mul_one]))
  · left
    rw [Metric.mem_ball, dist_zero_right, map_mul, ContinuousMap.mul_apply, norm_mul]
    set t : ℝ := ‖(lipschitzFunctionAlgebra X).toContinuousMap ftilde x‖
    set u : ℝ := max 0 (min 1 (2 - t))
    have hu_nonneg : 0 ≤ u := le_max_left _ _
    have hu_le1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have htu_le1 : t * u ≤ 1 := by
      by_cases ht2 : 2 ≤ t
      · have hu0 : u = 0 := max_eq_left (min_le_of_right_le (by linarith))
        rw [hu0, mul_zero]
        exact zero_le_one
      · push Not at ht2
        have hu_eq : u = min 1 (2 - t) := max_eq_right (le_min zero_le_one (by linarith))
        by_cases ht1 : t ≤ 1
        · nlinarith [norm_nonneg ((lipschitzFunctionAlgebra X).toContinuousMap ftilde x)]
        · push Not at ht1
          have hu_eq' : u = 2 - t := by
            rw [hu_eq, min_eq_right (by linarith)]
          rw [hu_eq']
          nlinarith
    have hg_norm_eq : ‖(lipschitzFunctionAlgebra X).toContinuousMap g x‖ =
        ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ * (u * u) := by
      have hg₀_norm : ‖(lipschitzFunctionAlgebra X).toContinuousMap g₀ x‖ = u := by
        simp only [g₀, g₀_cm, BanachFunctionAlgebra.toContinuousMap_apply, ContinuousMap.coe_mk,
          Complex.norm_real, Real.norm_eq_abs, u, t]
        exact abs_of_nonneg (le_max_left _ _)
      simp only [g, map_mul, ContinuousMap.mul_apply, norm_mul, hg₀_norm, mul_assoc]
    rw [hg_norm_eq]
    have hh₀_lt := strictPeakingLip_apply_lt_one X x₀ hx
    have hprod_le : t * (‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ * (u * u)) ≤
        ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ := by
      have h1 : t * (u * u) = (t * u) * u := by ring
      have h2 : (t * u) * u ≤ 1 * 1 :=
        mul_le_mul htu_le1 hu_le1 hu_nonneg zero_le_one
      have h3 : t * (u * u) ≤ 1 := by linarith
      calc t * (‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ * (u * u))
          = ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ * (t * (u * u)) := by ring
        _ ≤ ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ * 1 :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = ‖(lipschitzFunctionAlgebra X).toContinuousMap h₀ x‖ := mul_one _
    exact hprod_le.trans_lt hh₀_lt

/-- `lipschitzFunctionAlgebra X` satisfies the Bishop property (`HasBishopProperty`, line 256). -/
theorem lipschitzFunctionAlgebra_hasBishopProperty (X : Type u) [MetricSpace X] [CompactSpace X] :
    HasBishopProperty (lipschitzFunctionAlgebra X) := by
  intro x₀ _ f hf
  obtain ⟨g, ⟨hg_peak, hg_nonneg⟩, hfg_peak⟩ := lemma_mult_lip X x₀ f hf
  exact ⟨g, hg_peak, Or.inr hg_nonneg, hfg_peak⟩

end LipschitzAlgebra

end Papers.arxiv_2605_04575
