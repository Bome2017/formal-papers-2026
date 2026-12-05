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

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2605_04575.SpectrumAndPeaking

import Mathlib.Analysis.Normed.Field.Basic

/-!
# The Banach Function Algebra `AC([0,1])`, Naturality, and Lemma 2.4

This module constructs the Banach function algebra `AC([0,1])` of absolutely continuous
complex-valued functions on `[0,1]` endowed with the norm `‖f‖ = ‖f‖_{[0,1]} + var(f)`
(Section 2(iii)) and proves Lemma 2.4 and the Bishop property for
`AC([0,1])` in N. Bayati and F. Sady, *Multiplicative spectral functions on some Banach
function algebras* (`arXiv:2605.04575`):

* **Unit interval and extension** (`UnitInterval`, `extendIcc`).
* **Subalgebra and total variation norm** (`absolutelyContinuousSubalgebra`,
  `absolutelyContinuousAlgebra`, `absolutelyContinuousAlgebra_hasConj`,
  `absolutelyContinuousAlgebra_isNatural`, `absolutelyContinuousAlgebra_choquetBoundary`).
* **Lemma 2.4 for `AC([0,1])` and Bishop property** (`lemma_mult_lip_ac`,
  `absolutelyContinuousAlgebra_hasBishopProperty`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_04575

private theorem isNatural_of_star_closed_inv_closed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (A : BanachFunctionAlgebra X)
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

section AbsolutelyContinuous

/-- The closed unit interval `[0, 1]`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- Canonical extension of a continuous function `f : C(UnitInterval, ℂ)` to `ℝ` via
`Set.projIcc 0 1 zero_le_one`. -/
def extendIcc (f : C(UnitInterval, ℂ)) : ℝ → ℂ :=
  fun t ↦ f (Set.projIcc 0 1 zero_le_one t)

theorem extendIcc_apply_of_mem {f : C(UnitInterval, ℂ)} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc f t = f ⟨t, ht⟩ := by
  simp [extendIcc, Set.projIcc_of_mem zero_le_one ht]

theorem continuous_extendIcc (f : C(UnitInterval, ℂ)) : Continuous (extendIcc f) :=
  f.continuous.comp continuous_projIcc

theorem eVariationOn_extendIcc_eq (f : C(UnitInterval, ℂ)) :
    eVariationOn (extendIcc f) (Set.Icc 0 1) = eVariationOn f Set.univ := by
  refine le_antisymm ?_ ?_
  · simp only [eVariationOn, iSup_le_iff]
    rintro ⟨n, u, hu_mono, hu_mem⟩
    let v : ℕ → UnitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (u i)
    have hv_mono : Monotone v := fun i j hij ↦ Set.monotone_projIcc zero_le_one (hu_mono hij)
    exact le_iSup_of_le ⟨n, v, hv_mono, fun _ ↦ mem_univ _⟩ (le_of_eq rfl)
  · simp only [eVariationOn, iSup_le_iff]
    rintro ⟨n, v, hv_mono, _⟩
    let u : ℕ → ℝ := fun i ↦ (v i : ℝ)
    have hu_mono : Monotone u := fun i j hij ↦ hv_mono hij
    have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ (v i).2
    refine le_iSup_of_le ⟨n, u, hu_mono, hu_mem⟩ (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u, extendIcc_apply_of_mem (hu_mem _)]

theorem lipschitzWith_extendIcc_of_lipschitzWith {f : C(UnitInterval, ℂ)} {K : ℝ≥0}
    (hK : LipschitzWith K f) : LipschitzWith K (extendIcc f) := by
  have h : LipschitzWith (K * 1) (extendIcc f) := hK.comp (LipschitzWith.projIcc zero_le_one)
  simpa only [mul_one] using h

theorem absolutelyContinuousOnInterval_const (c : ℂ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  ((LipschitzWith.const' (K := 0) c).lipschitzOnWith
    (s := Set.uIcc a b)).absolutelyContinuousOnInterval

/-- The unital complex subalgebra `AC([0,1])` of absolutely continuous functions on `[0,1]`. -/
def absolutelyContinuousSubalgebra : Subalgebra ℂ C(UnitInterval, ℂ) where
  carrier := {f : C(UnitInterval, ℂ) | AbsolutelyContinuousOnInterval (extendIcc f) 0 1}
  mul_mem' {f g} hf hg := by
    have hmul : extendIcc (f * g) = extendIcc f * extendIcc g := rfl
    change AbsolutelyContinuousOnInterval (extendIcc (f * g)) 0 1
    rw [hmul]
    exact hf.smul hg
  one_mem' := by
    have h1 : extendIcc (1 : C(UnitInterval, ℂ)) = fun _ : ℝ ↦ (1 : ℂ) := rfl
    change AbsolutelyContinuousOnInterval (extendIcc (1 : C(UnitInterval, ℂ))) 0 1
    rw [h1]
    exact absolutelyContinuousOnInterval_const 1 0 1
  add_mem' {f g} hf hg := by
    have hadd : extendIcc (f + g) = extendIcc f + extendIcc g := rfl
    change AbsolutelyContinuousOnInterval (extendIcc (f + g)) 0 1
    rw [hadd]
    exact hf.add hg
  zero_mem' := by
    have h0 : extendIcc (0 : C(UnitInterval, ℂ)) = fun _ : ℝ ↦ (0 : ℂ) := rfl
    change AbsolutelyContinuousOnInterval (extendIcc (0 : C(UnitInterval, ℂ))) 0 1
    rw [h0]
    exact absolutelyContinuousOnInterval_const 0 0 1
  algebraMap_mem' c := by
    have hc : extendIcc (algebraMap ℂ C(UnitInterval, ℂ) c) =
        fun _ : ℝ ↦ algebraMap ℂ ℂ c := rfl
    change AbsolutelyContinuousOnInterval (extendIcc (algebraMap ℂ C(UnitInterval, ℂ) c)) 0 1
    rw [hc]
    exact absolutelyContinuousOnInterval_const (algebraMap ℂ ℂ c) 0 1

/-- Embedding of an element of `absolutelyContinuousSubalgebra` into
`BoundedVariationFun UnitInterval ℂ`. -/
def acToBV (f : absolutelyContinuousSubalgebra) : BoundedVariationFun UnitInterval ℂ where
  toFun x := (f : C(UnitInterval, ℂ)) x
  boundedVariationOn_univ' := by
    rw [BoundedVariationOn, ← eVariationOn_extendIcc_eq]
    have hbv : BoundedVariationOn (extendIcc (f : C(UnitInterval, ℂ))) (Set.uIcc 0 1) :=
      f.2.boundedVariationOn
    rwa [Set.uIcc_of_le zero_le_one, BoundedVariationOn] at hbv

theorem acToBV_sub (f g : absolutelyContinuousSubalgebra) :
    acToBV (f - g) = acToBV f - acToBV g :=
  BoundedVariationFun.ext fun _ ↦ rfl

theorem acToBV_mul (f g : absolutelyContinuousSubalgebra) :
    acToBV (f * g) = acToBV f * acToBV g :=
  BoundedVariationFun.ext fun _ ↦ rfl

theorem acToBV_supNorm (f : absolutelyContinuousSubalgebra) :
    (acToBV f).supNorm = ‖(f : C(UnitInterval, ℂ))‖ := by
  refine le_antisymm ?_ ?_
  · rw [BoundedVariationFun.supNorm_le_iff (norm_nonneg _)]
    intro x
    exact ContinuousMap.norm_coe_le_norm _ x
  · rw [ContinuousMap.norm_le _ (BoundedVariationFun.supNorm_nonneg _)]
    intro x
    exact (acToBV f).norm_apply_le_supNorm x

theorem acToBV_variation (f : absolutelyContinuousSubalgebra) :
    (acToBV f).variation =
      (eVariationOn (extendIcc (f : C(UnitInterval, ℂ))) (Set.Icc 0 1)).toReal := by
  rw [BoundedVariationFun.variation_def, eVariationOn_extendIcc_eq]
  rfl

theorem acToBV_norm (f : absolutelyContinuousSubalgebra) :
    ‖acToBV f‖ = ‖(f : C(UnitInterval, ℂ))‖ +
      (eVariationOn (extendIcc (f : C(UnitInterval, ℂ))) (Set.Icc 0 1)).toReal := by
  rw [BoundedVariationFun.norm_def, acToBV_supNorm, acToBV_variation]

theorem sum_edist_le_eVariationOn_of_strict {g : ℝ → ℂ} {s : Finset ℕ}
    {I : ℕ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ i ∈ s, (I i).1 ∈ Set.Icc a b ∧ (I i).2 ∈ Set.Icc a b)
    (hstrict : ∀ i ∈ s, min (I i).1 (I i).2 < max (I i).1 (I i).2)
    (hdisj : Set.PairwiseDisjoint (s : Set ℕ) (fun i ↦ Set.uIoc (I i).1 (I i).2)) :
    ∑ i ∈ s, edist (g (I i).1) (g (I i).2) ≤ eVariationOn g (Set.Icc a b) := by
  classical
  induction s using Finset.strongInduction generalizing a b with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · let l : ℕ → ℝ := fun i ↦ min (I i).1 (I i).2
      let u : ℕ → ℝ := fun i ↦ max (I i).1 (I i).2
      have hlu_mem : ∀ i ∈ s, l i ∈ Set.Icc a b ∧ u i ∈ Set.Icc a b := by
        intro i hi
        obtain ⟨h1, h2⟩ := hsub i hi
        refine ⟨⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩,
          ⟨h1.1.trans (le_max_left _ _), max_le h1.2 h2.2⟩⟩
      obtain ⟨i₀, hi₀s, hi₀_max⟩ := Finset.exists_max_image s l hs
      set m : ℝ := l i₀
      have hm_mem : m ∈ Set.Icc a b := (hlu_mem i₀ hi₀s).1
      have hm_lt_ui₀ : m < u i₀ := hstrict i₀ hi₀s
      let s' : Finset ℕ := s.erase i₀
      have hs'_ssub : s' ⊂ s := Finset.erase_ssubset hi₀s
      have hsplit_sum : ∑ i ∈ s, edist (g (I i).1) (g (I i).2) =
          (∑ i ∈ s', edist (g (I i).1) (g (I i).2)) + edist (g (I i₀).1) (g (I i₀).2) := by
        rw [add_comm, ← Finset.add_sum_erase s _ hi₀s]
      have h_left : ∑ i ∈ s', edist (g (I i).1) (g (I i).2) ≤ eVariationOn g (Set.Icc a m) := by
        refine ih s' hs'_ssub hm_mem.1 (fun i hi ↦ ?_)
          (fun i hi ↦ hstrict i (Finset.mem_of_mem_erase hi))
          (hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
        rw [Finset.mem_erase] at hi
        obtain ⟨hine, his⟩ := hi
        obtain ⟨hli, hui⟩ := hlu_mem i his
        have hli_le_m : l i ≤ m := hi₀_max i his
        have hui_le_m : u i ≤ m := by
          by_contra hm_lt_ui
          push Not at hm_lt_ui
          have hdisj_i := hdisj his hi₀s hine
          set z : ℝ := min (u i) (u i₀)
          have hz_gt_m : m < z := lt_min hm_lt_ui hm_lt_ui₀
          have hz1 : z ∈ Set.uIoc (I i).1 (I i).2 := by
            change z ∈ Set.Ioc (l i) (u i)
            exact ⟨lt_of_le_of_lt hli_le_m hz_gt_m, min_le_left _ _⟩
          have hz2 : z ∈ Set.uIoc (I i₀).1 (I i₀).2 := by
            change z ∈ Set.Ioc m (u i₀)
            exact ⟨hz_gt_m, min_le_right _ _⟩
          exact Set.disjoint_left.mp hdisj_i hz1 hz2
        refine ⟨⟨hli.1.trans (min_le_left _ _), (le_max_left _ _).trans hui_le_m⟩,
          ⟨hli.1.trans (min_le_right _ _), (le_max_right _ _).trans hui_le_m⟩⟩
      have h_right : edist (g (I i₀).1) (g (I i₀).2) ≤ eVariationOn g (Set.Icc m b) := by
        have h1 : (I i₀).1 ∈ Set.Icc m b :=
          ⟨min_le_left _ _, (hsub i₀ hi₀s).1.2⟩
        have h2 : (I i₀).2 ∈ Set.Icc m b :=
          ⟨min_le_right _ _, (hsub i₀ hi₀s).2.2⟩
        exact eVariationOn.edist_le g h1 h2
      have hadd_var := eVariationOn.Icc_add_Icc g hm_mem.1 hm_mem.2 (mem_univ m)
      simp only [Set.univ_inter] at hadd_var
      rw [hsplit_sum, ← hadd_var]
      exact add_le_add h_left h_right

theorem sum_dist_le_eVariationOn_of_mem_disjWithin {g : ℝ → ℂ}
    (hg : BoundedVariationOn g (Set.Icc 0 1))
    {E : ℕ × (ℕ → ℝ × ℝ)} (hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1) :
    ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) ≤
      (eVariationOn g (Set.Icc 0 1)).toReal := by
  classical
  let l : ℕ → ℝ := fun i ↦ min (E.2 i).1 (E.2 i).2
  let u : ℕ → ℝ := fun i ↦ max (E.2 i).1 (E.2 i).2
  let s_act : Finset ℕ := (Finset.range E.1).filter fun i ↦ l i < u i
  have hsum_eq : ∑ i ∈ Finset.range E.1, edist (g (E.2 i).1) (g (E.2 i).2) =
      ∑ i ∈ s_act, edist (g (E.2 i).1) (g (E.2 i).2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hlt
    · rfl
    · have heq : (E.2 i).1 = (E.2 i).2 := by
        have h2 : l i = u i := le_antisymm min_le_max (not_lt.mp hlt)
        have hmin : min (E.2 i).1 (E.2 i).2 = max (E.2 i).1 (E.2 i).2 := h2
        linarith [min_le_left (E.2 i).1 (E.2 i).2, min_le_right (E.2 i).1 (E.2 i).2,
          le_max_left (E.2 i).1 (E.2 i).2, le_max_right (E.2 i).1 (E.2 i).2]
      simp [heq]
  have hsub_Icc : ∀ i ∈ s_act, (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    have hir : i ∈ Finset.range E.1 := (Finset.mem_filter.mp hi).1
    have h1 := hE.1 i hir
    rwa [Set.uIcc_of_le zero_le_one] at h1
  have h_edist_le : ∑ i ∈ Finset.range E.1, edist (g (E.2 i).1) (g (E.2 i).2) ≤
      eVariationOn g (Set.Icc 0 1) := by
    rw [hsum_eq]
    exact sum_edist_le_eVariationOn_of_strict zero_le_one hsub_Icc
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (hE.2.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have h_toReal := ENNReal.toReal_mono hg h_edist_le
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at h_toReal
  simpa only [dist_edist] using h_toReal

/-- The normed commutative ring structure on `absolutelyContinuousSubalgebra` given by
`‖f‖ = ‖f‖_{[0,1]} + var(f)`. -/
@[instance_reducible]
def acNormedCommRing : NormedCommRing absolutelyContinuousSubalgebra where
  norm f := ‖acToBV f‖
  dist f g := ‖acToBV (f - g)‖
  dist_self f := by
    rw [sub_self, show acToBV 0 = 0 from BoundedVariationFun.ext fun _ ↦ rfl, norm_zero]
  dist_comm f g := by
    rw [acToBV_sub, acToBV_sub, ← norm_neg (acToBV g - acToBV f), neg_sub]
  dist_triangle f g h := by
    rw [acToBV_sub, acToBV_sub, acToBV_sub]
    have h1 : acToBV f - acToBV h = (acToBV f - acToBV g) + (acToBV g - acToBV h) := by abel
    rw [h1]
    exact norm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {f g} h := by
    have h1 : acToBV (f - g) = 0 := norm_eq_zero.mp h
    ext x
    have h2 : (acToBV (f - g)) x = 0 := by rw [h1]; rfl
    exact sub_eq_zero.mp h2
  dist_eq f g := by
    have heq : f - g = -(-f + g) := by abel
    have hneg : acToBV (-(-f + g)) = -acToBV (-f + g) :=
      BoundedVariationFun.ext fun _ ↦ rfl
    rw [heq, hneg, norm_neg]
  norm_mul_le f g := by
    rw [acToBV_mul]
    exact norm_mul_le (acToBV f) (acToBV g)

/-- The Banach function algebra `AC([0,1])` of absolutely continuous complex-valued functions on
`[0,1]` endowed with the norm `‖f‖ = ‖f‖_{[0,1]} + var(f)` (Section 2(iii)). -/
def absolutelyContinuousAlgebra : BanachFunctionAlgebra UnitInterval where
  carrier := absolutelyContinuousSubalgebra
  separatesPoints := by
    intro x y hxy
    let g : C(UnitInterval, ℂ) :=
      { toFun := fun t ↦ ((t : ℝ) : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp continuous_subtype_val }
    have hg_lip : LipschitzWith 1 g := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      simp only [g, ContinuousMap.coe_mk, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      rfl
    have hg_ac : g ∈ absolutelyContinuousSubalgebra :=
      (lipschitzWith_extendIcc_of_lipschitzWith
        hg_lip).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨g, hg_ac, ?_⟩
    simp only [g, ContinuousMap.coe_mk, ne_eq, Complex.ofReal_inj, Subtype.coe_inj]
    exact hxy
  normedCommRing := acNormedCommRing
  toCommRing_eq := rfl
  normedAlgebra :=
    let _ := acNormedCommRing.toSeminormedRing
    { toAlgebra := absolutelyContinuousSubalgebra.algebra
      norm_smul_le c f := by
        change ‖acToBV (c • f)‖ ≤ ‖c‖ * ‖acToBV f‖
        rw [acToBV_norm, acToBV_norm]
        simp only [SetLike.val_smul, norm_smul]
        have hvar :
            (eVariationOn (extendIcc (c • (f : C(UnitInterval, ℂ)))) (Set.Icc 0 1)).toReal ≤
            ‖c‖ * (eVariationOn (extendIcc (f : C(UnitInterval, ℂ))) (Set.Icc 0 1)).toReal := by
          have h1 : eVariationOn (extendIcc (c • (f : C(UnitInterval, ℂ)))) (Set.Icc 0 1) ≤
              ‖c‖ₑ * eVariationOn (extendIcc (f : C(UnitInterval, ℂ))) (Set.Icc 0 1) := by
            have heq : extendIcc (c • (f : C(UnitInterval, ℂ))) =
                fun t ↦ c • extendIcc (f : C(UnitInterval, ℂ)) t := rfl
            rw [heq]
            have hconst : eVariationOn (fun _ : ℝ ↦ c) (Set.Icc 0 1) = 0 := by
              refine le_antisymm ?_ zero_le
              rw [eVariationOn]
              refine iSup_le fun ⟨n, u, _, _⟩ ↦ ?_
              simp
            have hsmul := eVariationOn_fun_smul_le (f := fun _ : ℝ ↦ c)
              (g := extendIcc (f : C(UnitInterval, ℂ))) (C := ‖c‖ₑ) (D := ⊤)
              (s := Set.Icc 0 1) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_top)
            rwa [hconst, mul_zero, add_zero] at hsmul
          have h2 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (by
              have hbv := f.2.boundedVariationOn
              rwa [Set.uIcc_of_le zero_le_one, BoundedVariationOn] at hbv)) h1
          rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
        linarith }
  toSMul_eq := rfl
  completeSpace :=
    @Metric.complete_of_cauchySeq_tendsto absolutelyContinuousSubalgebra
      acNormedCommRing.toPseudoMetricSpace fun F hF ↦ by
      rw [@Metric.cauchySeq_iff absolutelyContinuousSubalgebra ℕ
        acNormedCommRing.toPseudoMetricSpace] at hF
      have hF_bv : CauchySeq (fun n ↦ acToBV (F n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hF ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 := hN m hm n hn
        change ‖acToBV (F m - F n)‖ < ε at h1
        rw [dist_eq_norm, ← acToBV_sub]
        exact h1
      obtain ⟨limBV, hlimBV⟩ := cauchySeq_tendsto_of_complete hF_bv
      let limCM : C(UnitInterval, ℂ) := ⟨limBV, by
        rw [Metric.continuous_iff]
        intro x ε hε
        rw [Metric.tendsto_nhds] at hlimBV
        obtain ⟨N, hN⟩ := (hlimBV (ε / 3) (by positivity)).exists
        rw [dist_eq_norm] at hN
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp
          (F N : C(UnitInterval, ℂ)).continuous x (ε / 3) (by positivity)
        refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
        have h1 : dist (limBV y) ((F N : C(UnitInterval, ℂ)) y) < ε / 3 := by
          rw [dist_comm, dist_eq_norm]
          exact ((acToBV (F N) - limBV).norm_apply_le_norm y).trans_lt hN
        have h2 : dist ((F N : C(UnitInterval, ℂ)) y) ((F N : C(UnitInterval, ℂ)) x) < ε / 3 :=
          hδ y hy
        have h3 : dist ((F N : C(UnitInterval, ℂ)) x) (limBV x) < ε / 3 := by
          rw [dist_eq_norm]
          exact ((acToBV (F N) - limBV).norm_apply_le_norm x).trans_lt hN
        calc dist (limBV y) (limBV x)
            ≤ dist (limBV y) ((F N : C(UnitInterval, ℂ)) y) +
                dist ((F N : C(UnitInterval, ℂ)) y) (limBV x) := dist_triangle _ _ _
          _ ≤ dist (limBV y) ((F N : C(UnitInterval, ℂ)) y) +
                (dist ((F N : C(UnitInterval, ℂ)) y) ((F N : C(UnitInterval, ℂ)) x) +
                  dist ((F N : C(UnitInterval, ℂ)) x) (limBV x)) :=
              add_le_add_right (dist_triangle _ _ _) _
          _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
          _ = ε := by ring⟩
      have hlim_ac : AbsolutelyContinuousOnInterval (extendIcc limCM) 0 1 := by
        rw [absolutelyContinuousOnInterval_iff]
        intro ε hε
        rw [Metric.tendsto_nhds] at hlimBV
        obtain ⟨N, hN⟩ := (hlimBV (ε / 2) (by positivity)).exists
        have hFN_ac : AbsolutelyContinuousOnInterval
            (extendIcc (F N : C(UnitInterval, ℂ))) 0 1 := (F N).2
        rw [absolutelyContinuousOnInterval_iff] at hFN_ac
        obtain ⟨δ, hδ_pos, hδ⟩ := hFN_ac (ε / 2) (by positivity)
        refine ⟨δ, hδ_pos, fun E hE hlen ↦ ?_⟩
        have h1 := hδ E hE hlen
        have hdiff_bv : BoundedVariationOn (extendIcc ((F N : C(UnitInterval, ℂ)) - limCM))
            (Set.Icc 0 1) := by
          rw [BoundedVariationOn, eVariationOn_extendIcc_eq]
          exact (acToBV (F N) - limBV).boundedVariationOn
        have h2 := sum_dist_le_eVariationOn_of_mem_disjWithin hdiff_bv hE
        have hvar_lt : (eVariationOn (extendIcc ((F N : C(UnitInterval, ℂ)) - limCM))
            (Set.Icc 0 1)).toReal < ε / 2 := by
          rw [eVariationOn_extendIcc_eq]
          have hle : (acToBV (F N) - limBV).variation ≤ ‖acToBV (F N) - limBV‖ :=
            (acToBV (F N) - limBV).variation_le_norm
          rw [BoundedVariationFun.variation_def] at hle
          rw [dist_eq_norm] at hN
          exact hle.trans_lt hN
        have htri : ∑ i ∈ Finset.range E.1, dist (extendIcc limCM (E.2 i).1)
            (extendIcc limCM (E.2 i).2) ≤
            (∑ i ∈ Finset.range E.1, dist (extendIcc (F N : C(UnitInterval, ℂ)) (E.2 i).1)
              (extendIcc (F N : C(UnitInterval, ℂ)) (E.2 i).2)) +
            (∑ i ∈ Finset.range E.1,
              dist (extendIcc ((F N : C(UnitInterval, ℂ)) - limCM) (E.2 i).1)
                (extendIcc ((F N : C(UnitInterval, ℂ)) - limCM) (E.2 i).2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [extendIcc, ContinuousMap.sub_apply, dist_eq_norm]
          have heq : limCM (Set.projIcc 0 1 zero_le_one (E.2 i).1) -
              limCM (Set.projIcc 0 1 zero_le_one (E.2 i).2) =
              ((F N : C(UnitInterval, ℂ)) (Set.projIcc 0 1 zero_le_one (E.2 i).1) -
                (F N : C(UnitInterval, ℂ)) (Set.projIcc 0 1 zero_le_one (E.2 i).2)) -
              (((F N : C(UnitInterval, ℂ)) (Set.projIcc 0 1 zero_le_one (E.2 i).1) -
                limCM (Set.projIcc 0 1 zero_le_one (E.2 i).1)) -
               ((F N : C(UnitInterval, ℂ)) (Set.projIcc 0 1 zero_le_one (E.2 i).2) -
                limCM (Set.projIcc 0 1 zero_le_one (E.2 i).2))) := by ring
          rw [heq]
          exact norm_sub_le _ _
        linarith
      refine ⟨⟨limCM, hlim_ac⟩, (@Metric.tendsto_nhds _ _
        acNormedCommRing.toPseudoMetricSpace).mpr fun ε hε ↦ ?_⟩
      rw [Metric.tendsto_nhds] at hlimBV
      filter_upwards [hlimBV ε hε] with n hn
      exact hn

/-- Every element of `absolutelyContinuousAlgebra` has its pointwise complex conjugate in the
algebra. -/
theorem absolutelyContinuousAlgebra_hasConj (f : absolutelyContinuousAlgebra) :
    ∃ f_conj : absolutelyContinuousAlgebra,
      ∀ x : UnitInterval, absolutelyContinuousAlgebra.toContinuousMap f_conj x =
        star (absolutelyContinuousAlgebra.toContinuousMap f x) := by
  let g_cm : C(UnitInterval, ℂ) :=
    { toFun := fun x ↦ star (absolutelyContinuousAlgebra.toContinuousMap f x)
      continuous_toFun :=
        continuous_star.comp (absolutelyContinuousAlgebra.toContinuousMap f).continuous }
  have hg_ac : g_cm ∈ absolutelyContinuousAlgebra.carrier := by
    rw [show absolutelyContinuousAlgebra.carrier = absolutelyContinuousSubalgebra from rfl]
    change AbsolutelyContinuousOnInterval (extendIcc g_cm) 0 1
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    have hf_ac : AbsolutelyContinuousOnInterval
        (extendIcc (absolutelyContinuousAlgebra.toContinuousMap f)) 0 1 := f.val.2
    rw [absolutelyContinuousOnInterval_iff] at hf_ac
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_ac ε hε
    refine ⟨δ, hδ_pos, fun E hE hlen ↦ ?_⟩
    have h1 := hδ E hE hlen
    simpa only [extendIcc, g_cm, ContinuousMap.coe_mk, dist_star_star] using h1
  exact ⟨⟨⟨g_cm, hg_ac⟩⟩, fun _ ↦ rfl⟩

/-- `absolutelyContinuousAlgebra` is natural (`IsNatural`). -/
theorem absolutelyContinuousAlgebra_isNatural : absolutelyContinuousAlgebra.IsNatural := by
  refine isNatural_of_star_closed_inv_closed absolutelyContinuousAlgebra
    absolutelyContinuousAlgebra_hasConj fun f hne ↦ ?_
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (absolutelyContinuousAlgebra.toContinuousMap f).continuous.norm.continuousOn
  set δ : ℝ := ‖absolutelyContinuousAlgebra.toContinuousMap f xmin‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne xmin)
  have hδ_le : ∀ x : UnitInterval, δ ≤ ‖absolutelyContinuousAlgebra.toContinuousMap f x‖ :=
    fun x ↦ hxmin (mem_univ x)
  let g_cm : C(UnitInterval, ℂ) :=
    { toFun := fun x ↦ (absolutelyContinuousAlgebra.toContinuousMap f x)⁻¹
      continuous_toFun :=
        (absolutelyContinuousAlgebra.toContinuousMap f).continuous.inv₀ hne }
  have hg_ac : g_cm ∈ absolutelyContinuousAlgebra.carrier := by
    rw [show absolutelyContinuousAlgebra.carrier = absolutelyContinuousSubalgebra from rfl]
    change AbsolutelyContinuousOnInterval (extendIcc g_cm) 0 1
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    have hf_ac : AbsolutelyContinuousOnInterval
        (extendIcc (absolutelyContinuousAlgebra.toContinuousMap f)) 0 1 := f.val.2
    rw [absolutelyContinuousOnInterval_iff] at hf_ac
    obtain ⟨δ', hδ'_pos, hδ'⟩ := hf_ac (ε * δ ^ 2) (by positivity)
    refine ⟨δ', hδ'_pos, fun E hE hlen ↦ ?_⟩
    have h1 := hδ' E hE hlen
    have hsum_le : ∑ i ∈ Finset.range E.1, dist (extendIcc g_cm (E.2 i).1)
        (extendIcc g_cm (E.2 i).2) ≤
        (δ ^ 2)⁻¹ * ∑ i ∈ Finset.range E.1,
          dist (extendIcc (absolutelyContinuousAlgebra.toContinuousMap f) (E.2 i).1)
            (extendIcc (absolutelyContinuousAlgebra.toContinuousMap f) (E.2 i).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [extendIcc, g_cm, ContinuousMap.coe_mk, dist_eq_norm]
      have ha_ne := hne (Set.projIcc 0 1 zero_le_one (E.2 i).1)
      have hb_ne := hne (Set.projIcc 0 1 zero_le_one (E.2 i).2)
      rw [inv_sub_inv ha_ne hb_ne, norm_div, norm_mul]
      have hden : δ ^ 2 ≤ ‖absolutelyContinuousAlgebra.toContinuousMap f
          (Set.projIcc 0 1 zero_le_one (E.2 i).1)‖ *
          ‖absolutelyContinuousAlgebra.toContinuousMap f
          (Set.projIcc 0 1 zero_le_one (E.2 i).2)‖ := by
        nlinarith [hδ_le (Set.projIcc 0 1 zero_le_one (E.2 i).1),
          hδ_le (Set.projIcc 0 1 zero_le_one (E.2 i).2)]
      calc ‖absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).2) -
            absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).1)‖ /
            (‖absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).1)‖ *
            ‖absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).2)‖)
          ≤ ‖absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).2) -
            absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).1)‖ / (δ ^ 2) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ_pos) hden
        _ = (δ ^ 2)⁻¹ * ‖absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).1) -
            absolutelyContinuousAlgebra.toContinuousMap f
              (Set.projIcc 0 1 zero_le_one (E.2 i).2)‖ := by
              rw [norm_sub_rev, div_eq_inv_mul]
    calc ∑ i ∈ Finset.range E.1, dist (extendIcc g_cm (E.2 i).1) (extendIcc g_cm (E.2 i).2)
        ≤ (δ ^ 2)⁻¹ * ∑ i ∈ Finset.range E.1,
            dist (extendIcc (absolutelyContinuousAlgebra.toContinuousMap f) (E.2 i).1)
              (extendIcc (absolutelyContinuousAlgebra.toContinuousMap f) (E.2 i).2) := hsum_le
      _ < (δ ^ 2)⁻¹ * (ε * δ ^ 2) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (sq_pos_of_pos hδ_pos))
      _ = ε := by field_simp [hδ_pos.ne']
  refine IsUnit.of_mul_eq_one ⟨⟨g_cm, hg_ac⟩⟩ ?_
  ext x
  exact mul_inv_cancel₀ (hne x)

private def strictPeakingAC (x₀ : UnitInterval) : absolutelyContinuousAlgebra :=
  let p_cm : C(UnitInterval, ℂ) :=
    { toFun := fun t ↦ ((1 - |(t : ℝ) - (x₀ : ℝ)| : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.sub continuous_const).abs) }
  have hp_lip : LipschitzWith 1 p_cm := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simp only [p_cm, ContinuousMap.coe_mk, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    have h1 : |(1 - |(a : ℝ) - (x₀ : ℝ)|) - (1 - |(b : ℝ) - (x₀ : ℝ)|)| =
        abs (|(b : ℝ) - (x₀ : ℝ)| - |(a : ℝ) - (x₀ : ℝ)|) := by
      congr 1
      ring
    rw [h1]
    calc abs (|(b : ℝ) - (x₀ : ℝ)| - |(a : ℝ) - (x₀ : ℝ)|)
        ≤ |((b : ℝ) - (x₀ : ℝ)) - ((a : ℝ) - (x₀ : ℝ))| := abs_abs_sub_abs_le _ _
      _ = |(a : ℝ) - (b : ℝ)| := by
          rw [← abs_neg]
          congr 1
          ring
      _ = dist a b := rfl
  have hp_ac : p_cm ∈ absolutelyContinuousAlgebra.carrier :=
    (lipschitzWith_extendIcc_of_lipschitzWith
      hp_lip).lipschitzOnWith.absolutelyContinuousOnInterval
  ⟨⟨p_cm, hp_ac⟩⟩

private lemma strictPeakingAC_apply_self (x₀ : UnitInterval) :
    absolutelyContinuousAlgebra.toContinuousMap (strictPeakingAC x₀) x₀ = 1 := by
  simp [strictPeakingAC]

private lemma strictPeakingAC_mem_nonnegCone (x₀ : UnitInterval) :
    strictPeakingAC x₀ ∈ nonnegCone absolutelyContinuousAlgebra := by
  intro t
  simp only [strictPeakingAC, BanachFunctionAlgebra.toContinuousMap_apply, ContinuousMap.coe_mk,
    Complex.ofReal_im, Complex.ofReal_re, sub_nonneg, true_and]
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hx0 := x₀.2.1
  have hx1 := x₀.2.2
  rw [abs_le]
  constructor <;> linarith

private lemma strictPeakingAC_apply_lt_one (x₀ : UnitInterval) {t : UnitInterval} (ht : t ≠ x₀) :
    ‖absolutelyContinuousAlgebra.toContinuousMap (strictPeakingAC x₀) t‖ < 1 := by
  have hdiff_pos : 0 < |(t : ℝ) - (x₀ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ht))
  have hnonneg : 0 ≤ 1 - |(t : ℝ) - (x₀ : ℝ)| := (strictPeakingAC_mem_nonnegCone x₀ t).2
  simp only [strictPeakingAC, BanachFunctionAlgebra.toContinuousMap_apply, ContinuousMap.coe_mk,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  linarith

private lemma strictPeakingAC_mem_peakingFunctionsAt (x₀ : UnitInterval) :
    strictPeakingAC x₀ ∈ absolutelyContinuousAlgebra.peakingFunctionsAt x₀ := by
  refine ⟨strictPeakingAC_apply_self x₀, fun t ↦ ?_⟩
  by_cases ht : t = x₀
  · subst ht
    exact Or.inr (strictPeakingAC_apply_self t)
  · left
    rw [Metric.mem_ball, dist_zero_right]
    exact strictPeakingAC_apply_lt_one x₀ ht

/-- Every point of `[0, 1]` lies in `absolutelyContinuousAlgebra.choquetBoundary`
(Section 2(iii)). -/
theorem absolutelyContinuousAlgebra_choquetBoundary :
    absolutelyContinuousAlgebra.choquetBoundary = Set.univ := by
  ext x₀
  simp only [mem_univ, iff_true]
  refine absolutelyContinuousAlgebra.strongBoundary_subset_choquetBoundary
    (absolutelyContinuousAlgebra.isPeakPoint_mem_strongBoundary ?_)
  refine ⟨strictPeakingAC x₀, strictPeakingAC_mem_peakingFunctionsAt x₀, fun t ht1 ↦ ?_⟩
  by_contra hne
  have hlt := strictPeakingAC_apply_lt_one x₀ hne
  rw [ht1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- **Lemma 2.4 for `AC([0,1])`**: for every `x₀ : UnitInterval` and
`f : absolutelyContinuousAlgebra` with `f x₀ ≠ 0`, there exists a nonnegative peaking function `g`
at `x₀` such that `(f x₀)⁻¹ • f * g` is also a peaking function at `x₀`. -/
theorem lemma_mult_lip_ac (x₀ : UnitInterval) (f : absolutelyContinuousAlgebra)
    (hf : absolutelyContinuousAlgebra.toContinuousMap f x₀ ≠ 0) :
    ∃ g ∈ absolutelyContinuousAlgebra.peakingFunctionsAt x₀ ∩
      nonnegCone absolutelyContinuousAlgebra,
      (absolutelyContinuousAlgebra.toContinuousMap f x₀)⁻¹ • f * g ∈
        absolutelyContinuousAlgebra.peakingFunctionsAt x₀ := by
  set c : ℂ := absolutelyContinuousAlgebra.toContinuousMap f x₀
  let ftilde : absolutelyContinuousAlgebra := c⁻¹ • f
  have hftilde_x₀ : absolutelyContinuousAlgebra.toContinuousMap ftilde x₀ = 1 := by
    simp only [ftilde, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  let φ_trunc : ℂ → ℂ := fun z ↦ ((max 0 (min 1 (2 - ‖z‖)) : ℝ) : ℂ)
  have hφ_lip : LipschitzWith 1 φ_trunc := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [φ_trunc, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, NNReal.coe_one, one_mul]
    have h1 : |max (0 : ℝ) (min 1 (2 - ‖z₁‖)) - max (0 : ℝ) (min 1 (2 - ‖z₂‖))| ≤
        |min (1 : ℝ) (2 - ‖z₁‖) - min (1 : ℝ) (2 - ‖z₂‖)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |min (1 : ℝ) (2 - ‖z₁‖) - min (1 : ℝ) (2 - ‖z₂‖)| ≤
        |(2 - ‖z₁‖) - (2 - ‖z₂‖)| := by
      rcases le_total (1 : ℝ) (2 - ‖z₁‖) with h₁ | h₁ <;>
        rcases le_total (1 : ℝ) (2 - ‖z₂‖) with h₂ | h₂
      · simp [min_eq_left h₁, min_eq_left h₂]
      · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (by linarith)]
        exact (by linarith : 1 - (2 - ‖z₂‖) ≤ (2 - ‖z₁‖) - (2 - ‖z₂‖)).trans (le_abs_self _)
      · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by linarith)]
        exact (by linarith : -((2 - ‖z₁‖) - 1) ≤ -((2 - ‖z₁‖) - (2 - ‖z₂‖))).trans
          (neg_le_abs _)
      · simp [min_eq_right h₁, min_eq_right h₂]
    have h3 : |(2 - ‖z₁‖) - (2 - ‖z₂‖)| ≤ ‖z₁ - z₂‖ := by
      have heq : (2 - ‖z₁‖) - (2 - ‖z₂‖) = ‖z₂‖ - ‖z₁‖ := by ring
      rw [heq, abs_sub_comm]
      exact abs_norm_sub_norm_le z₁ z₂
    exact h1.trans (h2.trans h3)
  let g₀_cm : C(UnitInterval, ℂ) :=
    { toFun := fun t ↦ φ_trunc (absolutelyContinuousAlgebra.toContinuousMap ftilde t)
      continuous_toFun :=
        hφ_lip.continuous.comp (absolutelyContinuousAlgebra.toContinuousMap ftilde).continuous }
  have hg₀_ac : g₀_cm ∈ absolutelyContinuousAlgebra.carrier := by
    have hcomp : extendIcc g₀_cm =
        φ_trunc ∘ extendIcc (absolutelyContinuousAlgebra.toContinuousMap ftilde) := rfl
    rw [show absolutelyContinuousAlgebra.carrier = absolutelyContinuousSubalgebra from rfl]
    change AbsolutelyContinuousOnInterval (extendIcc g₀_cm) 0 1
    rw [hcomp]
    have hft_ac : AbsolutelyContinuousOnInterval
        (extendIcc (absolutelyContinuousAlgebra.toContinuousMap ftilde)) 0 1 := ftilde.val.2
    exact hφ_lip.comp_absolutelyContinuousOnInterval hft_ac
  let g₀ : absolutelyContinuousAlgebra := ⟨⟨g₀_cm, hg₀_ac⟩⟩
  let h₀ : absolutelyContinuousAlgebra := strictPeakingAC x₀
  let g : absolutelyContinuousAlgebra := h₀ * g₀ * g₀
  have hg₀_nonneg : g₀ ∈ nonnegCone absolutelyContinuousAlgebra := fun t ↦ by
    simp [g₀, g₀_cm, φ_trunc]
  have hg_nonneg : g ∈ nonnegCone absolutelyContinuousAlgebra :=
    mul_mem_nonnegCone (mul_mem_nonnegCone (strictPeakingAC_mem_nonnegCone x₀) hg₀_nonneg)
      hg₀_nonneg
  have hg₀_x₀ : absolutelyContinuousAlgebra.toContinuousMap g₀ x₀ = 1 := by
    simp only [g₀, g₀_cm, φ_trunc, BanachFunctionAlgebra.toContinuousMap_mk,
      ContinuousMap.coe_mk, hftilde_x₀, norm_one]
    norm_num
  have hg_x₀ : absolutelyContinuousAlgebra.toContinuousMap g x₀ = 1 := by
    simp only [g, h₀, map_mul, ContinuousMap.mul_apply, strictPeakingAC_apply_self, hg₀_x₀, mul_one]
  have hg₀_norm_le1 : ∀ t : UnitInterval,
      ‖absolutelyContinuousAlgebra.toContinuousMap g₀ t‖ ≤ 1 := by
    intro t
    simp only [g₀, g₀_cm, φ_trunc, BanachFunctionAlgebra.toContinuousMap_mk,
      ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hg_peak : g ∈ absolutelyContinuousAlgebra.peakingFunctionsAt x₀ := by
    refine ⟨hg_x₀, fun t ↦ ?_⟩
    by_cases ht : t = x₀
    · subst ht
      exact Or.inr hg_x₀
    · left
      rw [Metric.mem_ball, dist_zero_right]
      have hh₀_lt := strictPeakingAC_apply_lt_one x₀ ht
      have hg₀_le := hg₀_norm_le1 t
      have hgnorm : ‖absolutelyContinuousAlgebra.toContinuousMap g t‖ ≤
          ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ := by
        simp only [g, map_mul, ContinuousMap.mul_apply, norm_mul]
        calc ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ *
                ‖absolutelyContinuousAlgebra.toContinuousMap g₀ t‖ *
                ‖absolutelyContinuousAlgebra.toContinuousMap g₀ t‖
            ≤ ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ * 1 * 1 := by gcongr
          _ = ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ := by ring
      exact hgnorm.trans_lt hh₀_lt
  refine ⟨g, ⟨hg_peak, hg_nonneg⟩, ?_⟩
  change ftilde * g ∈ absolutelyContinuousAlgebra.peakingFunctionsAt x₀
  refine ⟨by simp only [map_mul, ContinuousMap.mul_apply, hftilde_x₀, hg_x₀, mul_one], fun t ↦ ?_⟩
  by_cases ht : t = x₀
  · subst ht
    exact Or.inr (mem_singleton_iff.mpr
      (by simp only [map_mul, ContinuousMap.mul_apply, hftilde_x₀, hg_x₀, mul_one]))
  · left
    rw [Metric.mem_ball, dist_zero_right, map_mul, ContinuousMap.mul_apply, norm_mul]
    set s : ℝ := ‖absolutelyContinuousAlgebra.toContinuousMap ftilde t‖
    set u : ℝ := max 0 (min 1 (2 - s))
    have hu_nonneg : 0 ≤ u := le_max_left _ _
    have hu_le1 : u ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hsu_le1 : s * u ≤ 1 := by
      by_cases hs2 : 2 ≤ s
      · have hu0 : u = 0 := max_eq_left (min_le_of_right_le (by linarith))
        rw [hu0, mul_zero]
        exact zero_le_one
      · push Not at hs2
        have hu_eq : u = min 1 (2 - s) := max_eq_right (le_min zero_le_one (by linarith))
        by_cases hs1 : s ≤ 1
        · nlinarith [norm_nonneg (absolutelyContinuousAlgebra.toContinuousMap ftilde t)]
        · push Not at hs1
          have hu_eq' : u = 2 - s := by
            rw [hu_eq, min_eq_right (by linarith)]
          rw [hu_eq']
          nlinarith
    have hg_norm_eq : ‖absolutelyContinuousAlgebra.toContinuousMap g t‖ =
        ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ * (u * u) := by
      have hg₀_norm : ‖absolutelyContinuousAlgebra.toContinuousMap g₀ t‖ = u := by
        simp only [g₀, g₀_cm, φ_trunc, BanachFunctionAlgebra.toContinuousMap_apply,
          ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, u, s]
        exact abs_of_nonneg (le_max_left _ _)
      simp only [g, map_mul, ContinuousMap.mul_apply, norm_mul, hg₀_norm, mul_assoc]
    rw [hg_norm_eq]
    have hh₀_lt := strictPeakingAC_apply_lt_one x₀ ht
    have hprod_le : s * (‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ * (u * u)) ≤
        ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ := by
      have h1 : s * (u * u) = (s * u) * u := by ring
      have h2 : (s * u) * u ≤ 1 * 1 := mul_le_mul hsu_le1 hu_le1 hu_nonneg zero_le_one
      have h3 : s * (u * u) ≤ 1 := by linarith
      calc s * (‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ * (u * u))
          = ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ * (s * (u * u)) := by ring
        _ ≤ ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ * 1 :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = ‖absolutelyContinuousAlgebra.toContinuousMap h₀ t‖ := mul_one _
    exact hprod_le.trans_lt hh₀_lt

/-- `absolutelyContinuousAlgebra` satisfies the Bishop property (`HasBishopProperty`,
line 256). -/
theorem absolutelyContinuousAlgebra_hasBishopProperty :
    HasBishopProperty absolutelyContinuousAlgebra := by
  intro x₀ _ f hf
  obtain ⟨g, ⟨hg_peak, hg_nonneg⟩, hfg_peak⟩ := lemma_mult_lip_ac x₀ f hf
  exact ⟨g, hg_peak, Or.inr hg_nonneg, hfg_peak⟩

end AbsolutelyContinuous

end Papers.arxiv_2605_04575
