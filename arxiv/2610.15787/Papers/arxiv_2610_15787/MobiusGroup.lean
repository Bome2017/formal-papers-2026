/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.Conformal

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Möbius Transformation Group and Two-Form Linear Pullbacks (Section 5)

This module develops the algebraic and differential foundations for Lemma
`lem:vector-conformal-invariance` from Section 5 of `arXiv:2610.15787`:
1. Linear-algebraic functoriality, Parseval orthogonality, and conformal scaling of two-form
   pullbacks on `EuclideanSpace ℝ (AntisymPair d)`.
2. The generated group `MobiusTransform d` of Möbius transformations of `ℝ^d ∪ {∞}`
   (translations, orthogonal maps, positive dilations, unit-sphere inversion, and compositions),
   finite singular-locus regularity, and pointwise pullback operators `pullbackOneForm` and
   `pullbackTwoForm`.

## Source correspondence

* `Frank_Loss_conjectures17.tex` (Section 5, lines 971--1021):
  algebraic and pointwise differential setup for `lem:vector-conformal-invariance`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Linear-algebraic two-form pullback and conformal norm scaling -/

section TwoFormLinearAlgebra

private lemma single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)) j = if j = i then a else 0 := by
  simp only [EuclideanSpace.single, PiLp.single_apply]

private lemma sum_prod_eq_sum_antisym {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hdiag : ∀ i, f i i = 0) :
    ∑ p : Fin d × Fin d, f p.1 p.2 =
      ∑ p : AntisymPair d, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  let ltSet := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2
  let gtSet := Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1
  let eqSet := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2
  have hdisj1 : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    rcases hp1 with h | h
    · exact h.ne hp2
    · exact h.ne' hp2
  have hall : ltSet ∪ gtSet ∪ eqSet = Finset.univ := by
    ext p
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have heq0 : ∑ p ∈ eqSet, f p.1 p.2 = 0 := Finset.sum_eq_zero fun p hp ↦ by
    have h12 : p.1 = p.2 := (Finset.mem_filter.1 hp).2
    rw [h12, hdiag]
  have hgt : ∑ p ∈ gtSet, f p.1 p.2 = ∑ p ∈ ltSet, f p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simpa [ltSet, gtSet] using (Finset.mem_filter.1 hp).2)
      (fun a b _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [ltSet, gtSet] using (Finset.mem_filter.1 hp).2, by simp⟩)
      (fun _ _ ↦ rfl)
  have hsub : ∀ g : Fin d × Fin d → ℝ, ∑ p ∈ ltSet, g p = ∑ p : AntisymPair d, g p.1 := fun g ↦
    Finset.sum_subtype ltSet (fun p ↦ by simp [ltSet]) g
  rw [← hall, Finset.sum_union hdisj2, Finset.sum_union hdisj1, heq0, add_zero, hgt,
    hsub, hsub, ← Finset.sum_add_distrib]

private lemma wedgeVec_inner_eq_of_skew {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)
    (hskew : ∀ u, B u u = 0) (u v : EuclideanSpace ℝ (Fin d)) :
    B u v = ⟪wedgeVec u v, WithLp.toLp 2 fun p : AntisymPair d ↦
      B (EuclideanSpace.single p.1.1 1) (EuclideanSpace.single p.1.2 1)⟫_ℝ := by
  have halt : ∀ x y, B x y = -B y x := fun x y ↦ by
    have h := hskew (x + y)
    simp only [map_add, LinearMap.add_apply, hskew x, hskew y] at h
    linarith
  have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  have hL : B u v = ∑ i : Fin d, ∑ j : Fin d, u i * v j *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hu]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hL, ← Fintype.sum_prod_type']
  change ∑ p : Fin d × Fin d, u p.1 * v p.2 *
      B (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) = _
  rw [sum_prod_eq_sum_antisym
    (fun i j ↦ u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (fun i ↦ by rw [hskew, mul_zero]), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [halt (EuclideanSpace.single p.1.2 1) (EuclideanSpace.single p.1.1 1)]
  simp only [RCLike.inner_apply, conj_trivial, wedgeVec_apply]
  ring

private def bMat {d : ℕ} (b : EuclideanSpace ℝ (AntisymPair d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d,
    if h : i < j then u i * b ⟨(i, j), h⟩
    else if h' : j < i then -u i * b ⟨(j, i), h'⟩ else 0
  map_add' u v := by
    ext j
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  map_smul' c u := by
    ext j
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring

private lemma inner_bMat_eq_inner_wedgeVec {d : ℕ} (b : EuclideanSpace ℝ (AntisymPair d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, bMat b u⟫_ℝ = ⟪wedgeVec u v, b⟫_ℝ := by
  let Bil : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪y, bMat b x⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_left _ _ _
          map_smul' := fun c y ↦ real_inner_smul_left _ _ _ }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, inner_add_right]
      map_smul' := fun c x ↦ by
        ext y; simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          real_inner_smul_right, smul_eq_mul, RingHom.id_apply] }
  have hskew : ∀ w, Bil w w = 0 := fun w ↦ by
    let g : Fin d → Fin d → ℝ := fun j i ↦
      (if h : i < j then w i * b ⟨(i, j), h⟩
       else if h' : j < i then -w i * b ⟨(j, i), h'⟩ else 0) * w j
    change ∑ j : Fin d, (∑ i : Fin d,
      if h : i < j then w i * b ⟨(i, j), h⟩
      else if h' : j < i then -w i * b ⟨(j, i), h'⟩ else 0) * w j = 0
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type' g, sum_prod_eq_sum_antisym g (fun i ↦ by simp [g])]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp : p.1.1 < p.1.2 := p.2
    have hnot : ¬ p.1.2 < p.1.1 := lt_asymm hp
    simp only [g, hp, hnot, ↓reduceDIte]
    ring
  have hrepr := wedgeVec_inner_eq_of_skew Bil hskew u v
  change Bil u v = _
  rw [hrepr]
  congr 1
  ext p
  simp only [Bil, LinearMap.coe_mk, AddHom.coe_mk, bMat, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single p.1.2
    (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [single_apply, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single p.1.1
    (fun i _ hi ↦ by split_ifs <;> simp)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hp : p.1.1 < p.1.2 := p.2
  simp [hp]

/-- Linear pullback of a two-form along a bounded linear map `L : ℝ^d →L[ℝ] ℝ^d`. -/
def pullbackTwoFormLin {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) : EuclideanSpace ℝ (AntisymPair d) :=
  WithLp.toLp 2 fun p : AntisymPair d ↦
    ⟪wedgeVec (L (EuclideanSpace.single p.1.1 1)) (L (EuclideanSpace.single p.1.2 1)), b⟫_ℝ

/-- Component evaluation of `pullbackTwoFormLin`. -/
@[simp] theorem pullbackTwoFormLin_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) (p : AntisymPair d) :
    pullbackTwoFormLin L b p =
      ⟪wedgeVec (L (EuclideanSpace.single p.1.1 1)) (L (EuclideanSpace.single p.1.2 1)), b⟫_ℝ := by
  rw [pullbackTwoFormLin, PiLp.toLp_apply]

/-- Bilinear naturality `⟪wedgeVec (L u) (L v), b⟫ = ⟪wedgeVec u v, pullbackTwoFormLin L b⟫`. -/
theorem inner_wedgeVec_comp {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪wedgeVec (L u) (L v), b⟫_ℝ = ⟪wedgeVec u v, pullbackTwoFormLin L b⟫_ℝ := by
  let Bil : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪L y, bMat b (L x)⟫_ℝ
          map_add' := fun y₁ y₂ ↦ by rw [map_add, inner_add_left]
          map_smul' := fun c y ↦ by rw [map_smul, real_inner_smul_left]; rfl }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, inner_add_right]
      map_smul' := fun c x ↦ by
        ext y; simp [map_smul, real_inner_smul_right] }
  have hBil : ∀ x y, Bil x y = ⟪wedgeVec (L x) (L y), b⟫_ℝ := fun x y ↦
    inner_bMat_eq_inner_wedgeVec b (L x) (L y)
  have hskew : ∀ w, Bil w w = 0 := fun w ↦ by
    rw [hBil w w, show wedgeVec (L w) (L w) = 0 from by ext p; simp; ring, inner_zero_left]
  calc
    ⟪wedgeVec (L u) (L v), b⟫_ℝ = Bil u v := (hBil u v).symm
    _ = ⟪wedgeVec u v, WithLp.toLp 2 fun p : AntisymPair d ↦
          Bil (EuclideanSpace.single p.1.1 1) (EuclideanSpace.single p.1.2 1)⟫_ℝ :=
        wedgeVec_inner_eq_of_skew Bil hskew u v
    _ = ⟪wedgeVec u v, pullbackTwoFormLin L b⟫_ℝ := by
        congr 1; ext p; simp [hBil]

/-- Functoriality
`pullbackTwoFormLin (L₂ ∘L L₁) b = pullbackTwoFormLin L₁ (pullbackTwoFormLin L₂ b)`. -/
theorem pullbackTwoFormLin_comp {d : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) :
    pullbackTwoFormLin (L₂.comp L₁) b = pullbackTwoFormLin L₁ (pullbackTwoFormLin L₂ b) := by
  ext p
  simp only [pullbackTwoFormLin_apply, ContinuousLinearMap.comp_apply]
  exact inner_wedgeVec_comp L₂ b (L₁ (EuclideanSpace.single p.1.1 1))
    (L₁ (EuclideanSpace.single p.1.2 1))

/-- Homogeneity `pullbackTwoFormLin (c • L) b = c^2 • pullbackTwoFormLin L b`. -/
theorem pullbackTwoFormLin_smul {d : ℕ} (c : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) :
    pullbackTwoFormLin (c • L) b = (c ^ 2) • pullbackTwoFormLin L b := by
  ext p
  simp only [pullbackTwoFormLin_apply, smul_apply, PiLp.smul_apply, smul_eq_mul]
  have hw : wedgeVec (c • L (EuclideanSpace.single p.1.1 1))
      (c • L (EuclideanSpace.single p.1.2 1)) =
      (c ^ 2) • wedgeVec (L (EuclideanSpace.single p.1.1 1))
        (L (EuclideanSpace.single p.1.2 1)) := by
    ext q; simp only [wedgeVec_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hw, real_inner_smul_left]

/-- Identity `pullbackTwoFormLin id b = b`. -/
@[simp] theorem pullbackTwoFormLin_id {d : ℕ} (b : EuclideanSpace ℝ (AntisymPair d)) :
    pullbackTwoFormLin (ContinuousLinearMap.id ℝ _) b = b := by
  ext p
  simp only [pullbackTwoFormLin_apply, ContinuousLinearMap.id_apply]
  rw [PiLp.inner_apply, Finset.sum_eq_single p
    (fun q _ hq ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p) h)]
  · have hne : p.1.1 ≠ p.1.2 := p.2.ne
    simp [RCLike.inner_apply, hne]
  · have h1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
      hq (Subtype.ext (Prod.ext h1.symm h2.symm))
    have h2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨ha, hb⟩ ↦ by
      have hp := p.2; have hq' := q.2; omega
    simp only [RCLike.inner_apply, conj_trivial, wedgeVec_apply, single_apply]
    by_cases ha : q.1.1 = p.1.1 <;> by_cases hb : q.1.2 = p.1.2 <;>
      by_cases hc : q.1.2 = p.1.1 <;> by_cases hd' : q.1.1 = p.1.2 <;>
      simp_all

/-- Orthogonal linear isometries preserve the Frobenius norm on
`EuclideanSpace ℝ (AntisymPair d)`. -/
theorem norm_pullbackTwoFormLin_isometry {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) :
    ‖pullbackTwoFormLin O.toContinuousLinearEquiv.toContinuousLinearMap b‖ = ‖b‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : Fin d → E := fun i ↦ EuclideanSpace.single i 1
  have hparseval : ∀ (U : E ≃ₗᵢ[ℝ] E) (w : E),
      ∑ j : Fin d, ⟪U (e j), w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := fun U w ↦ by
    have hb := (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right (U.symm w)
    have h1 : ∑ j : Fin d, ‖⟪EuclideanSpace.basisFun (Fin d) ℝ j, U.symm w⟫_ℝ‖ ^ 2 =
        ∑ j : Fin d, ⟪U (e j), w⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.basisFun_apply]
      change ⟪e j, U.symm w⟫_ℝ ^ 2 = ⟪U (e j), w⟫_ℝ ^ 2
      rw [← U.inner_map_map (e j) (U.symm w), U.apply_symm_apply]
    rw [h1, U.symm.norm_map] at hb
    exact hb
  have hnorm_sum : ∀ L : E →L[ℝ] E,
      2 * ‖pullbackTwoFormLin L b‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, ⟪wedgeVec (L (e i)) (L (e j)), b⟫_ℝ ^ 2 := fun L ↦ by
    have hL : ‖pullbackTwoFormLin L b‖ ^ 2 =
        ∑ p : AntisymPair d, ⟪wedgeVec (L (e p.1.1)) (L (e p.1.2)), b⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, pullbackTwoFormLin_apply]
    rw [hL, ← Fintype.sum_prod_type' (fun i j ↦ ⟪wedgeVec (L (e i)) (L (e j)), b⟫_ℝ ^ 2),
      sum_prod_eq_sum_antisym (fun i j ↦ ⟪wedgeVec (L (e i)) (L (e j)), b⟫_ℝ ^ 2)
        (fun i ↦ by
          rw [show wedgeVec (L (e i)) (L (e i)) = 0 from by
            ext q; simp only [wedgeVec_apply, PiLp.zero_apply]; ring,
            inner_zero_left, sq, mul_zero]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hanti : wedgeVec (L (e p.1.2)) (L (e p.1.1)) =
        -wedgeVec (L (e p.1.1)) (L (e p.1.2)) := by
      ext q; simp only [wedgeVec_apply, PiLp.neg_apply]; ring
    rw [hanti, inner_neg_left, neg_sq, two_mul]
  have hsum_eq : ∀ U : E ≃ₗᵢ[ℝ] E,
      ∑ i : Fin d, ∑ j : Fin d, ⟪wedgeVec (U (e i)) (U (e j)), b⟫_ℝ ^ 2 =
        ∑ k : Fin d, ‖bMat b (e k)‖ ^ 2 := fun U ↦ by
    calc
      ∑ i : Fin d, ∑ j : Fin d, ⟪wedgeVec (U (e i)) (U (e j)), b⟫_ℝ ^ 2
        = ∑ i : Fin d, ∑ j : Fin d, ⟪U (e j), bMat b (U (e i))⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_bMat_eq_inner_wedgeVec]
      _ = ∑ i : Fin d, ‖bMat b (U (e i))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ hparseval U _
      _ = ∑ i : Fin d, ∑ k : Fin d, ⟪(LinearIsometryEquiv.refl ℝ E) (e k),
            bMat b (U (e i))⟫_ℝ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hparseval (LinearIsometryEquiv.refl ℝ E)]
      _ = ∑ k : Fin d, ∑ i : Fin d, ⟪U (e i), bMat b (e k)⟫_ℝ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hid : (LinearIsometryEquiv.refl ℝ E) (e k) = e k := rfl
            rw [hid, inner_bMat_eq_inner_wedgeVec,
              show wedgeVec (U (e i)) (e k) = -wedgeVec (e k) (U (e i)) from by
                ext q; simp only [wedgeVec_apply, PiLp.neg_apply]; ring,
              inner_neg_left, ← inner_bMat_eq_inner_wedgeVec, neg_sq]
      _ = ∑ k : Fin d, ‖bMat b (e k)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ hparseval U _
  have h1 := hnorm_sum (O.toContinuousLinearEquiv.toContinuousLinearMap)
  have h2 := hnorm_sum (ContinuousLinearMap.id ℝ E)
  rw [pullbackTwoFormLin_id] at h2
  have h3 := hsum_eq O
  have h4 := hsum_eq (LinearIsometryEquiv.refl ℝ E)
  have he1 : ∑ i : Fin d, ∑ j : Fin d,
      ⟪wedgeVec ((O.toContinuousLinearEquiv.toContinuousLinearMap) (e i))
        ((O.toContinuousLinearEquiv.toContinuousLinearMap) (e j)), b⟫_ℝ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ⟪wedgeVec (O (e i)) (O (e j)), b⟫_ℝ ^ 2 := rfl
  have he2 : ∑ i : Fin d, ∑ j : Fin d,
      ⟪wedgeVec ((ContinuousLinearMap.id ℝ E) (e i))
        ((ContinuousLinearMap.id ℝ E) (e j)), b⟫_ℝ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ⟪wedgeVec ((LinearIsometryEquiv.refl ℝ E) (e i))
          ((LinearIsometryEquiv.refl ℝ E) (e j)), b⟫_ℝ ^ 2 := rfl
  rw [he1] at h1
  rw [he2] at h2
  have hsq : ‖pullbackTwoFormLin O.toContinuousLinearEquiv.toContinuousLinearMap b‖ ^ 2 =
      ‖b‖ ^ 2 := by linarith [h1, h2, h3, h4]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Conformal linear maps scale the Frobenius norm of a pulled-back two-form by `λ^2`. -/
theorem norm_pullbackTwoFormLin_conformal {d : ℕ} (lam : ℝ)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (AntisymPair d)) :
    ‖pullbackTwoFormLin (lam • O.toContinuousLinearEquiv.toContinuousLinearMap) b‖ =
      lam ^ 2 * ‖b‖ := by
  rw [pullbackTwoFormLin_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg lam),
    norm_pullbackTwoFormLin_isometry]

/-- Orthogonal linear isometries have unit absolute determinant `|det O| = 1`. -/
theorem abs_det_linearIsometryEquiv {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    |LinearMap.det (O.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix b b (O.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hMT : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hentry : ∀ a k : Fin d, M a k = ⟪b a, O (b k)⟫_ℝ := fun a k ↦ by
      simp only [M, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      rw [show b a = EuclideanSpace.single a 1 from by simp [b, EuclideanSpace.basisFun_apply],
        EuclideanSpace.inner_single_left]
      simp [b, EuclideanSpace.basisFun_repr]
    simp_rw [Matrix.transpose_apply, hentry]
    have hpar := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner (O (b i)) (O (b j))
    have hpar' : ∑ k : Fin d, ⟪b k, O (b i)⟫_ℝ * ⟪b k, O (b j)⟫_ℝ = ⟪O (b i), O (b j)⟫_ℝ := by
      rw [← hpar]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪b k, O (b i)⟫_ℝ * ⟪b k, O (b j)⟫_ℝ =
        ⟪O (b i), (EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ *
          ⟪(EuclideanSpace.basisFun (Fin d) ℝ) k, O (b j)⟫_ℝ
      rw [real_inner_comm (O (b i))]
      rfl
    rw [hpar', O.inner_map_map,
      show b i = EuclideanSpace.single i 1 from by simp [b, EuclideanSpace.basisFun_apply],
      show b j = EuclideanSpace.single j 1 from by simp [b, EuclideanSpace.basisFun_apply],
      EuclideanSpace.inner_single_left, single_apply]
    by_cases hij : i = j <;> simp [hij]
  have hdet_sq : M.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hMT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  have hdet_eq : LinearMap.det (O.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = M.det := by
    simp [M]
  rw [hdet_eq]
  rcases sq_eq_one_iff.1 hdet_sq with h | h <;> simp [h]

/-- Determinant of a conformal linear map `λ O` has absolute value `λ^d`. -/
theorem abs_det_conformal {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    |(lam • O.toContinuousLinearEquiv.toContinuousLinearMap).det| = lam ^ d := by
  change |LinearMap.det ((lam • O.toContinuousLinearEquiv.toContinuousLinearMap :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = lam ^ d
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, abs_mul,
    finrank_euclideanSpace_fin, abs_pow, abs_of_nonneg hlam, abs_det_linearIsometryEquiv, mul_one]

/-- Skew-symmetrized derivative identity `⟪L u, v⟫ - ⟪L v, u⟫ = ⟪u ∧ v, dA_L⟫`. -/
theorem inner_fderiv_sub_wedgeVec {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪L u, v⟫_ℝ - ⟪L v, u⟫_ℝ =
      ⟪wedgeVec u v, WithLp.toLp 2 fun p : AntisymPair d ↦
        L (EuclideanSpace.single p.1.1 1) p.1.2 - L (EuclideanSpace.single p.1.2 1) p.1.1⟫_ℝ := by
  let Bil : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪L x, y⟫_ℝ - ⟪L y, x⟫_ℝ
          map_add' := fun y₁ y₂ ↦ by rw [map_add, inner_add_right, inner_add_left]; ring
          map_smul' := fun c y ↦ by
            rw [map_smul, real_inner_smul_right, real_inner_smul_left]; simp; ring }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, inner_add_left, inner_add_right]; ring
      map_smul' := fun c x ↦ by
        ext y; simp [map_smul, real_inner_smul_left, real_inner_smul_right]; ring }
  have hskew : ∀ w, Bil w w = 0 := fun w ↦ sub_self _
  have h := wedgeVec_inner_eq_of_skew Bil hskew u v
  change Bil u v = _
  rw [h]
  congr 1
  ext p
  simp only [Bil, LinearMap.coe_mk, AddHom.coe_mk]
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp

end TwoFormLinearAlgebra

/-! ### 2. Möbius transformations, regularity, and pullback operators -/

section MobiusGroup

private lemma finite_inter_preimage {α β : Type*} {f : α → β} {U : Set α} {T : Set β}
    (hT : T.Finite) (hinj : InjOn f U) : (U ∩ f ⁻¹' T).Finite := by
  have him : U ∩ f ⁻¹' T = (Subtype.val : U → α) '' ((fun x : U ↦ f x) ⁻¹' T) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
  rw [him]
  refine (hT.preimage ?_).image Subtype.val
  intro x _ y _ hxy
  exact Subtype.ext (hinj x.2 y.2 hxy)

/-- The group of Möbius transformations of `ℝ^d ∪ {∞}`, generated by translations, orthogonal
maps, positive dilations, and unit-sphere inversion. -/
inductive MobiusTransform (d : ℕ) : Type
  | id : MobiusTransform d
  | trans (a : EuclideanSpace ℝ (Fin d)) : MobiusTransform d
  | orth (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : MobiusTransform d
  | dil (c : ℝ) (hc : 0 < c) : MobiusTransform d
  | inv : MobiusTransform d
  | comp (F G : MobiusTransform d) : MobiusTransform d

/-- Pointwise evaluation of a Möbius transformation on `ℝ^d`. -/
@[expose] def MobiusTransform.eval {d : ℕ} :
    MobiusTransform d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | .id, x => x
  | .trans a, x => x + a
  | .orth O, x => O x
  | .dil c _, x => c • x
  | .inv, x => EuclideanGeometry.inversion 0 1 x
  | .comp F G, x => F.eval (G.eval x)

/-- Formal inverse of a Möbius transformation. -/
@[expose] def MobiusTransform.symm {d : ℕ} : MobiusTransform d → MobiusTransform d
  | .id => .id
  | .trans a => .trans (-a)
  | .orth O => .orth O.symm
  | .dil c hc => .dil c⁻¹ (inv_pos.mpr hc)
  | .inv => .inv
  | .comp F G => .comp G.symm F.symm

@[simp] theorem eval_id {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (MobiusTransform.id : MobiusTransform d).eval x = x := rfl

@[simp] theorem eval_trans {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    (MobiusTransform.trans a).eval x = x + a := rfl

@[simp] theorem eval_orth {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (MobiusTransform.orth O).eval x = O x := rfl

@[simp] theorem eval_dil {d : ℕ} {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    (MobiusTransform.dil c hc).eval x = c • x := rfl

@[simp] theorem eval_inv {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (MobiusTransform.inv : MobiusTransform d).eval x = EuclideanGeometry.inversion 0 1 x := rfl

@[simp] theorem eval_comp {d : ℕ} (F G : MobiusTransform d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (MobiusTransform.comp F G).eval x = F.eval (G.eval x) := rfl

/-- Regularity, finite singular locus, cofinite range, invertibility, and conformal differential
structure `DF(x) = λ O` away from a finite singular set `S` for every `F : MobiusTransform d`. -/
theorem MobiusTransform.regularity {d : ℕ} (F : MobiusTransform d) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧
      InjOn F.eval Sᶜ ∧
      (∀ x ∈ Sᶜ, ContDiffAt ℝ (⊤ : ℕ∞) F.eval x) ∧
      (F.eval '' Sᶜ)ᶜ.Finite ∧
      (∀ x ∈ Sᶜ, F.symm.eval (F.eval x) = x) ∧
      (∀ x ∈ Sᶜ, ∃ (lam : ℝ) (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
        0 < lam ∧ fderiv ℝ F.eval x = lam • O.toContinuousLinearEquiv.toContinuousLinearMap) := by
  let E := EuclideanSpace ℝ (Fin d)
  induction F with
  | id =>
    have hev : (MobiusTransform.id : MobiusTransform d).eval = _root_.id := funext eval_id
    refine ⟨∅, finite_empty, injOn_id _, fun x _ ↦ ?_, ?_, fun _ _ ↦ rfl,
      fun x _ ↦ ⟨1, LinearIsometryEquiv.refl ℝ E, one_pos, ?_⟩⟩
    · rw [hev]; exact contDiff_id.contDiffAt
    · rw [hev]; simp
    · rw [hev, fderiv_id, one_smul]; rfl
  | trans a =>
    have hev : (MobiusTransform.trans a).eval = fun y : E ↦ y + a := funext (eval_trans a)
    refine ⟨∅, finite_empty, ?_, fun x _ ↦ ?_, ?_, fun x _ ↦ add_neg_cancel_right x a,
      fun x _ ↦ ⟨1, LinearIsometryEquiv.refl ℝ E, one_pos, ?_⟩⟩
    · intro x _ y _ h; exact add_right_cancel h
    · rw [hev]; exact (contDiff_id.add contDiff_const).contDiffAt
    · have him : (fun x : E ↦ x + a) '' (∅ : Set E)ᶜ = Set.univ := by
        rw [compl_empty, image_univ]; exact (Equiv.addRight a).range_eq_univ
      rw [hev, him]; simp
    · have hf : HasFDerivAt (fun y : E ↦ y + a) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).add_const a
      rw [hev, hf.fderiv, one_smul]; rfl
  | orth O =>
    have hev : (MobiusTransform.orth O).eval = O.toContinuousLinearEquiv.toContinuousLinearMap :=
      funext (eval_orth O)
    refine ⟨∅, finite_empty, fun x _ y _ h ↦ O.injective h, fun x _ ↦ ?_, ?_,
      fun x _ ↦ O.symm_apply_apply x, fun x _ ↦ ⟨1, O, one_pos, ?_⟩⟩
    · rw [hev]; exact O.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
    · have him : (O : E → E) '' (∅ : Set E)ᶜ = Set.univ := by
        rw [compl_empty, image_univ]; exact O.toEquiv.range_eq_univ
      rw [hev]; change ((O : E → E) '' (∅ : Set E)ᶜ)ᶜ.Finite; rw [him]; simp
    · rw [hev, O.toContinuousLinearEquiv.toContinuousLinearMap.fderiv, one_smul]
  | dil c hc =>
    have hev : (MobiusTransform.dil c hc).eval = c • ContinuousLinearMap.id ℝ E :=
      funext (eval_dil hc)
    refine ⟨∅, finite_empty, fun x _ y _ h ↦ smul_right_injective E hc.ne' h, fun x _ ↦ ?_, ?_,
      fun x _ ↦ inv_smul_smul₀ hc.ne' x,
      fun x _ ↦ ⟨c, LinearIsometryEquiv.refl ℝ E, hc, ?_⟩⟩
    · rw [hev]; exact (c • ContinuousLinearMap.id ℝ E).contDiff.contDiffAt
    · have him : (fun x : E ↦ c • x) '' (∅ : Set E)ᶜ = Set.univ := by
        rw [compl_empty, image_univ]
        exact Set.eq_univ_iff_forall.2 fun y ↦ ⟨c⁻¹ • y, smul_inv_smul₀ hc.ne' y⟩
      rw [hev]; change ((fun x : E ↦ c • x) '' (∅ : Set E)ᶜ)ᶜ.Finite; rw [him]; simp
    · rw [hev, (c • ContinuousLinearMap.id ℝ E).fderiv]; rfl
  | inv =>
    have hev : (MobiusTransform.inv : MobiusTransform d).eval = EuclideanGeometry.inversion 0 1 :=
      funext eval_inv
    refine ⟨{0}, finite_singleton 0, ?_, fun x hx ↦ ?_, ?_, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · intro x _ y _ h
      have h' := congrArg (EuclideanGeometry.inversion (0 : E) 1) h
      rwa [eval_inv, eval_inv, EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero x,
        EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero y] at h'
    · rw [hev]; exact EuclideanGeometry.contDiffAt_inversion hx
    · have him : EuclideanGeometry.inversion (0 : E) 1 '' ({0} : Set E)ᶜ = ({0} : Set E)ᶜ := by
        ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩ h0
          have h' := congrArg (EuclideanGeometry.inversion (0 : E) 1) h0
          rw [EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero x,
            EuclideanGeometry.inversion_self (0 : E) 1] at h'
          exact hx h'
        · intro hy
          refine ⟨EuclideanGeometry.inversion 0 1 y, ?_,
            EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero y⟩
          intro h0
          have h' := congrArg (EuclideanGeometry.inversion (0 : E) 1) h0
          rw [EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero y,
            EuclideanGeometry.inversion_self (0 : E) 1] at h'
          exact hy h'
      rw [hev, him, compl_compl]
      exact finite_singleton 0
    · exact EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero x
    · have hx' : x ≠ 0 := by simpa using hx
      refine ⟨(1 / dist x (0 : E)) ^ 2, (ℝ ∙ (x - (0 : E)))ᗮ.reflection,
        pow_pos (div_pos one_pos (dist_pos.mpr hx')) 2, ?_⟩
      rw [hev]
      exact EuclideanGeometry.fderiv_inversion x
  | comp F G ihF ihG =>
    rcases ihF with ⟨SF, hSF_fin, hSF_inj, hSF_diff, hSF_im, hSF_symm, hSF_fd⟩
    rcases ihG with ⟨SG, hSG_fin, hSG_inj, hSG_diff, hSG_im, hSG_symm, hSG_fd⟩
    let S' : Set E := {x ∈ SGᶜ | G.eval x ∈ SF}
    let S : Set E := SG ∪ S'
    have hS'_fin : S'.Finite := by
      have hsub : S' = SGᶜ ∩ G.eval ⁻¹' SF := by ext x; simp [S']
      rw [hsub]
      exact finite_inter_preimage hSF_fin hSG_inj
    have hS_fin : S.Finite := hSG_fin.union hS'_fin
    have hS_sub : Sᶜ ⊆ SGᶜ := compl_subset_compl.2 subset_union_left
    have hG_mem : ∀ x ∈ Sᶜ, G.eval x ∈ SFᶜ := fun x hx hmem ↦
      hx (Or.inr ⟨hS_sub hx, hmem⟩)
    refine ⟨S, hS_fin, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy h
      exact hSG_inj (hS_sub hx) (hS_sub hy) (hSF_inj (hG_mem x hx) (hG_mem y hy) h)
    · intro x hx
      exact (hSF_diff (G.eval x) (hG_mem x hx)).comp x (hSG_diff x (hS_sub hx))
    · have him_eq : (F.comp G).eval '' Sᶜ = F.eval '' (SFᶜ ∩ G.eval '' SGᶜ) := by
        ext y; simp only [mem_image, eval_comp, mem_inter_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨G.eval x, ⟨hG_mem x hx, x, hS_sub hx, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨hzF, x, hxG, rfl⟩, rfl⟩
          refine ⟨x, fun hx ↦ ?_, rfl⟩
          rcases hx with h1 | ⟨_, h2⟩
          · exact hxG h1
          · exact hzF h2
      have hsub : ((F.comp G).eval '' Sᶜ)ᶜ ⊆
          (F.eval '' SFᶜ)ᶜ ∪ F.eval '' (SFᶜ ∩ (G.eval '' SGᶜ)ᶜ) := by
        intro y hy
        by_cases hyF : y ∈ F.eval '' SFᶜ
        · right
          rcases hyF with ⟨z, hzF, rfl⟩
          refine ⟨z, ⟨hzF, fun hzG ↦ hy ?_⟩, rfl⟩
          rw [him_eq]
          exact ⟨z, ⟨hzF, hzG⟩, rfl⟩
        · left; exact hyF
      exact (hSF_im.union ((hSG_im.subset inter_subset_right).image F.eval)).subset hsub
    · intro x hx
      change G.symm.eval (F.symm.eval (F.eval (G.eval x))) = x
      rw [hSF_symm (G.eval x) (hG_mem x hx), hSG_symm x (hS_sub hx)]
    · intro x hx
      obtain ⟨lamF, OF, hlamF, hfdF⟩ := hSF_fd (G.eval x) (hG_mem x hx)
      obtain ⟨lamG, OG, hlamG, hfdG⟩ := hSG_fd x (hS_sub hx)
      refine ⟨lamF * lamG, OG.trans OF, mul_pos hlamF hlamG, ?_⟩
      have hcomp : fderiv ℝ (F.comp G).eval x =
          (fderiv ℝ F.eval (G.eval x)).comp (fderiv ℝ G.eval x) := by
        have hF : DifferentiableAt ℝ F.eval (G.eval x) :=
          (hSF_diff (G.eval x) (hG_mem x hx)).differentiableAt (by simp)
        have hG : DifferentiableAt ℝ G.eval x :=
          (hSG_diff x (hS_sub hx)).differentiableAt (by simp)
        exact fderiv_comp x hF hG
      rw [hcomp, hfdF, hfdG]
      ext v i
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, PiLp.smul_apply, smul_eq_mul,
        LinearIsometryEquiv.trans_apply, map_smul]
      ring

/-- Conformal pullback `(F^* A)(x) = DF(x)^T A(F(x))` of a one-form/vector field `A`. -/
def MobiusTransform.pullbackOneForm {d : ℕ} (F : MobiusTransform d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ F.eval x)) (A (F.eval x))

/-- Conformal pullback `F^* B` of an antisymmetric two-form `B`. -/
def MobiusTransform.pullbackTwoForm {d : ℕ} (F : MobiusTransform d)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (AntisymPair d) :=
  pullbackTwoFormLin (fderiv ℝ F.eval x) (B (F.eval x))

/-- Evaluation of `pullbackOneForm`. -/
@[simp] theorem pullbackOneForm_apply {d : ℕ} (F : MobiusTransform d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    F.pullbackOneForm A x = (ContinuousLinearMap.adjoint (fderiv ℝ F.eval x)) (A (F.eval x)) := by
  rw [MobiusTransform.pullbackOneForm]

/-- Evaluation of `pullbackTwoForm`. -/
@[simp] theorem pullbackTwoForm_apply {d : ℕ} (F : MobiusTransform d)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d))
    (x : EuclideanSpace ℝ (Fin d)) :
    F.pullbackTwoForm B x = pullbackTwoFormLin (fderiv ℝ F.eval x) (B (F.eval x)) := by
  rw [MobiusTransform.pullbackTwoForm]

@[simp] theorem pullbackOneForm_zero {d : ℕ} (F : MobiusTransform d) :
    F.pullbackOneForm (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext1 x; simp

@[simp] theorem pullbackTwoForm_zero {d : ℕ} (F : MobiusTransform d) :
    F.pullbackTwoForm (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) = 0 := by
  ext1 x; ext p; simp

theorem pullbackOneForm_add {d : ℕ} (F : MobiusTransform d)
    (A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    F.pullbackOneForm (A₁ + A₂) = F.pullbackOneForm A₁ + F.pullbackOneForm A₂ := by
  ext1 x; simp [map_add]

theorem pullbackOneForm_sub {d : ℕ} (F : MobiusTransform d)
    (A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    F.pullbackOneForm (A₁ - A₂) = F.pullbackOneForm A₁ - F.pullbackOneForm A₂ := by
  ext1 x; simp [map_sub]

theorem pullbackOneForm_smul {d : ℕ} (F : MobiusTransform d) (c : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    F.pullbackOneForm (c • A) = c • F.pullbackOneForm A := by
  ext1 x; simp [map_smul]

theorem pullbackTwoForm_sub {d : ℕ} (F : MobiusTransform d)
    (B₁ B₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    F.pullbackTwoForm (B₁ - B₂) = F.pullbackTwoForm B₁ - F.pullbackTwoForm B₂ := by
  ext1 x; ext p; simp [inner_sub_right]

theorem pullbackTwoForm_smul {d : ℕ} (F : MobiusTransform d) (c : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    F.pullbackTwoForm (c • B) = c • F.pullbackTwoForm B := by
  ext1 x; ext p; simp [real_inner_smul_right]

theorem volume_finite_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Finite) : volume S = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    exact ⟨⟨e0, 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h
      simp [e0] at h0⟩⟩
  exact hS.measure_zero volume

/-- Composition law `(F.comp G)^* A =ᵐ G^* (F^* A)`. -/
theorem pullbackOneForm_comp_ae {d : ℕ} (hd : 1 ≤ d) (F G : MobiusTransform d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (F.comp G).pullbackOneForm A =ᵐ[volume] G.pullbackOneForm (F.pullbackOneForm A) := by
  obtain ⟨SF, hSF_fin, _, hSF_diff, _, _, _⟩ := F.regularity
  obtain ⟨SG, hSG_fin, hSG_inj, hSG_diff, _, _, _⟩ := G.regularity
  let S : Set (EuclideanSpace ℝ (Fin d)) := SG ∪ (SGᶜ ∩ G.eval ⁻¹' SF)
  have hS_fin : S.Finite := hSG_fin.union (finite_inter_preimage hSF_fin hSG_inj)
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ∉ S :=
    compl_mem_ae_iff.2 (by simpa only [compl_compl] using volume_finite_eq_zero hd hS_fin)
  filter_upwards [hae] with x hx
  have hxG : x ∈ SGᶜ := fun h ↦ hx (Or.inl h)
  have hxF : G.eval x ∈ SFᶜ := fun h ↦ hx (Or.inr ⟨hxG, h⟩)
  have hF : DifferentiableAt ℝ F.eval (G.eval x) := (hSF_diff _ hxF).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G.eval x := (hSG_diff _ hxG).differentiableAt (by simp)
  have hfd : fderiv ℝ (F.comp G).eval x = (fderiv ℝ F.eval (G.eval x)).comp (fderiv ℝ G.eval x) :=
    fderiv_comp x hF hG
  simp only [pullbackOneForm_apply, eval_comp, hfd, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply]

/-- Composition law `(F.comp G)^* B =ᵐ G^* (F^* B)` on two-forms. -/
theorem pullbackTwoForm_comp_ae {d : ℕ} (hd : 1 ≤ d) (F G : MobiusTransform d)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    (F.comp G).pullbackTwoForm B =ᵐ[volume] G.pullbackTwoForm (F.pullbackTwoForm B) := by
  obtain ⟨SF, hSF_fin, _, hSF_diff, _, _, _⟩ := F.regularity
  obtain ⟨SG, hSG_fin, hSG_inj, hSG_diff, _, _, _⟩ := G.regularity
  let S : Set (EuclideanSpace ℝ (Fin d)) := SG ∪ (SGᶜ ∩ G.eval ⁻¹' SF)
  have hS_fin : S.Finite := hSG_fin.union (finite_inter_preimage hSF_fin hSG_inj)
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ∉ S :=
    compl_mem_ae_iff.2 (by simpa only [compl_compl] using volume_finite_eq_zero hd hS_fin)
  filter_upwards [hae] with x hx
  have hxG : x ∈ SGᶜ := fun h ↦ hx (Or.inl h)
  have hxF : G.eval x ∈ SFᶜ := fun h ↦ hx (Or.inr ⟨hxG, h⟩)
  have hF : DifferentiableAt ℝ F.eval (G.eval x) := (hSF_diff _ hxF).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G.eval x := (hSG_diff _ hxG).differentiableAt (by simp)
  have hfd : fderiv ℝ (F.comp G).eval x = (fderiv ℝ F.eval (G.eval x)).comp (fderiv ℝ G.eval x) :=
    fderiv_comp x hF hG
  simp only [pullbackTwoForm_apply, eval_comp, hfd, pullbackTwoFormLin_comp]

/-- Left invertibility `F^* (F.symm^* A) =ᵐ A`. -/
theorem pullbackOneForm_symm_ae {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    F.pullbackOneForm (F.symm.pullbackOneForm A) =ᵐ[volume] A := by
  obtain ⟨S, hS_fin, hS_inj, hS_diff, _, hS_symm, _⟩ := F.regularity
  obtain ⟨Ss, hSs_fin, _, hSs_diff, _, _, _⟩ := F.symm.regularity
  let S' : Set (EuclideanSpace ℝ (Fin d)) := S ∪ (Sᶜ ∩ F.eval ⁻¹' Ss)
  have hS'_fin : S'.Finite := hS_fin.union (finite_inter_preimage hSs_fin hS_inj)
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ∉ S' :=
    compl_mem_ae_iff.2 (by simpa only [compl_compl] using volume_finite_eq_zero hd hS'_fin)
  filter_upwards [hae] with x hx
  have hxS : x ∈ Sᶜ := fun h ↦ hx (Or.inl h)
  have hxSs : F.eval x ∈ Ssᶜ := fun h ↦ hx (Or.inr ⟨hxS, h⟩)
  have hcomp_ev : (fun y ↦ F.symm.eval (F.eval y)) =ᶠ[𝓝 x] _root_.id := by
    refine Filter.eventually_of_mem (hS_fin.isClosed.isOpen_compl.mem_nhds hxS) fun y hy ↦ ?_
    exact hS_symm y hy
  have hF : DifferentiableAt ℝ F.eval x := (hS_diff x hxS).differentiableAt (by simp)
  have hFs : DifferentiableAt ℝ F.symm.eval (F.eval x) :=
    (hSs_diff (F.eval x) hxSs).differentiableAt (by simp)
  have hchain : (fderiv ℝ F.symm.eval (F.eval x)).comp (fderiv ℝ F.eval x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← fderiv_comp x hFs hF]
    exact (hcomp_ev.fderiv_eq).trans fderiv_id
  have hadj : (fderiv ℝ F.eval x).adjoint.comp (fderiv ℝ F.symm.eval (F.eval x)).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← ContinuousLinearMap.adjoint_comp, hchain, ContinuousLinearMap.adjoint_id]
  simp only [pullbackOneForm_apply, hS_symm x hxS]
  change ((fderiv ℝ F.eval x).adjoint.comp (fderiv ℝ F.symm.eval (F.eval x)).adjoint) (A x) = A x
  rw [hadj, ContinuousLinearMap.id_apply]

/-- Right invertibility `F.symm^* (F^* A) =ᵐ A`. -/
theorem symm_pullbackOneForm_ae {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    F.symm.pullbackOneForm (F.pullbackOneForm A) =ᵐ[volume] A := by
  obtain ⟨S, hS_fin, hS_inj, hS_diff, hS_im, hS_symm, _⟩ := F.regularity
  obtain ⟨Ss, hSs_fin, _, hSs_diff, _, _, _⟩ := F.symm.regularity
  let S' : Set (EuclideanSpace ℝ (Fin d)) := S ∪ (Sᶜ ∩ F.eval ⁻¹' Ss)
  have hS'_fin : S'.Finite := hS_fin.union (finite_inter_preimage hSs_fin hS_inj)
  let R : Set (EuclideanSpace ℝ (Fin d)) := F.eval '' S'ᶜ
  have hRc_fin : Rᶜ.Finite := by
    have hsub : Rᶜ ⊆ (F.eval '' Sᶜ)ᶜ ∪ F.eval '' (Sᶜ ∩ S') := by
      intro y hy
      by_cases hy0 : y ∈ F.eval '' Sᶜ
      · right
        rcases hy0 with ⟨x, hxS, rfl⟩
        refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
        by_contra hnot
        exact hy ⟨x, hnot, rfl⟩
      · left; exact hy0
    exact (hS_im.union ((hS'_fin.subset inter_subset_right).image F.eval)).subset hsub
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin d), y ∈ R :=
    ae_iff.2 (volume_finite_eq_zero hd hRc_fin)
  filter_upwards [hae] with y hy
  rcases hy with ⟨x, hx', rfl⟩
  have hxS : x ∈ Sᶜ := fun h ↦ hx' (Or.inl h)
  have hxSs : F.eval x ∈ Ssᶜ := fun h ↦ hx' (Or.inr ⟨hxS, h⟩)
  have hcomp_ev : (fun z ↦ F.eval (F.symm.eval z)) =ᶠ[𝓝 (F.eval x)] _root_.id := by
    refine Filter.eventually_of_mem
      (hRc_fin.isClosed.isOpen_compl.mem_nhds (by
        simp only [mem_compl_iff, not_not]; exact ⟨x, hx', rfl⟩)) fun z hz ↦ ?_
    have hzR : z ∈ R := by simpa only [mem_compl_iff, not_not] using hz
    rcases hzR with ⟨w, hw', rfl⟩
    have hwS : w ∈ Sᶜ := fun h ↦ hw' (Or.inl h)
    dsimp only
    rw [hS_symm w hwS]
    rfl
  have hF : DifferentiableAt ℝ F.eval (F.symm.eval (F.eval x)) := by
    rw [hS_symm x hxS]
    exact (hS_diff x hxS).differentiableAt (by simp)
  have hFs : DifferentiableAt ℝ F.symm.eval (F.eval x) :=
    (hSs_diff (F.eval x) hxSs).differentiableAt (by simp)
  have hchain : (fderiv ℝ F.eval x).comp (fderiv ℝ F.symm.eval (F.eval x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hfc := fderiv_comp (F.eval x) hF hFs
    rw [hS_symm x hxS] at hfc
    rw [← hfc]
    exact (hcomp_ev.fderiv_eq).trans fderiv_id
  have hadj : (fderiv ℝ F.symm.eval (F.eval x)).adjoint.comp (fderiv ℝ F.eval x).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← ContinuousLinearMap.adjoint_comp, hchain, ContinuousLinearMap.adjoint_id]
  simp only [pullbackOneForm_apply, hS_symm x hxS]
  change ((fderiv ℝ F.symm.eval (F.eval x)).adjoint.comp (fderiv ℝ F.eval x).adjoint)
    (A (F.eval x)) = A (F.eval x)
  rw [hadj, ContinuousLinearMap.id_apply]

/-- Right invertibility `F.symm^* (F^* B) =ᵐ B` on two-forms. -/
theorem symm_pullbackTwoForm_ae {d : ℕ} (hd : 1 ≤ d) (F : MobiusTransform d)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)) :
    F.symm.pullbackTwoForm (F.pullbackTwoForm B) =ᵐ[volume] B := by
  obtain ⟨S, hS_fin, hS_inj, hS_diff, hS_im, hS_symm, _⟩ := F.regularity
  obtain ⟨Ss, hSs_fin, _, hSs_diff, _, _, _⟩ := F.symm.regularity
  let S' : Set (EuclideanSpace ℝ (Fin d)) := S ∪ (Sᶜ ∩ F.eval ⁻¹' Ss)
  have hS'_fin : S'.Finite := hS_fin.union (finite_inter_preimage hSs_fin hS_inj)
  let R : Set (EuclideanSpace ℝ (Fin d)) := F.eval '' S'ᶜ
  have hRc_fin : Rᶜ.Finite := by
    have hsub : Rᶜ ⊆ (F.eval '' Sᶜ)ᶜ ∪ F.eval '' (Sᶜ ∩ S') := by
      intro y hy
      by_cases hy0 : y ∈ F.eval '' Sᶜ
      · right
        rcases hy0 with ⟨x, hxS, rfl⟩
        refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
        by_contra hnot
        exact hy ⟨x, hnot, rfl⟩
      · left; exact hy0
    exact (hS_im.union ((hS'_fin.subset inter_subset_right).image F.eval)).subset hsub
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin d), y ∈ R :=
    ae_iff.2 (volume_finite_eq_zero hd hRc_fin)
  filter_upwards [hae] with y hy
  rcases hy with ⟨x, hx', rfl⟩
  have hxS : x ∈ Sᶜ := fun h ↦ hx' (Or.inl h)
  have hxSs : F.eval x ∈ Ssᶜ := fun h ↦ hx' (Or.inr ⟨hxS, h⟩)
  have hcomp_ev : (fun z ↦ F.eval (F.symm.eval z)) =ᶠ[𝓝 (F.eval x)] _root_.id := by
    refine Filter.eventually_of_mem
      (hRc_fin.isClosed.isOpen_compl.mem_nhds (by
        simp only [mem_compl_iff, not_not]; exact ⟨x, hx', rfl⟩)) fun z hz ↦ ?_
    have hzR : z ∈ R := by simpa only [mem_compl_iff, not_not] using hz
    rcases hzR with ⟨w, hw', rfl⟩
    have hwS : w ∈ Sᶜ := fun h ↦ hw' (Or.inl h)
    dsimp only
    rw [hS_symm w hwS]
    rfl
  have hF : DifferentiableAt ℝ F.eval (F.symm.eval (F.eval x)) := by
    rw [hS_symm x hxS]
    exact (hS_diff x hxS).differentiableAt (by simp)
  have hFs : DifferentiableAt ℝ F.symm.eval (F.eval x) :=
    (hSs_diff (F.eval x) hxSs).differentiableAt (by simp)
  have hchain : (fderiv ℝ F.eval x).comp (fderiv ℝ F.symm.eval (F.eval x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hfc := fderiv_comp (F.eval x) hF hFs
    rw [hS_symm x hxS] at hfc
    rw [← hfc]
    exact (hcomp_ev.fderiv_eq).trans fderiv_id
  simp only [pullbackTwoForm_apply, hS_symm x hxS, ← pullbackTwoFormLin_comp, hchain,
    pullbackTwoFormLin_id]

end MobiusGroup

end Papers.arxiv_2610_15787
