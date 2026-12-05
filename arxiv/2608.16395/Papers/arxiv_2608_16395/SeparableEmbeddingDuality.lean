module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.BoundedOperatorsDuality
public import Papers.arxiv_2608_16395.SubsystemsAndQuotients
public import Mathlib.Topology.Algebra.StarSubalgebra

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Dual Operator Systems via Separable or Tracial `C^*`-Embeddings

Formalization of Section 3.4 (Remark 3.5 and Corollary 3.6, `duality.tex` lines 653–683) from
Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- `Papers.arxiv_2608_16395.OperatorSystem.IsCStarCover` and
  `Papers.arxiv_2608_16395.OperatorSystem.IsCStarEnvelope`: `C^*`-covers and Hamana
  `C^*`-envelopes of operator systems.
- `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_embed_matrixContinuous`:
  every operator subsystem of `Mat_d(C(X))` (`d ≥ 1`, compact Hausdorff `X` with full-support
  Borel probability measure) admits a dual operator system (**Remark 3.5**, lines 653–660).
- `Papers.arxiv_2608_16395.exists_faithful_rep_separableSpace_of_separable_cstarAlgebra`:
  every separable unital `C^*`-algebra admits a faithful unital `*`-representation on a separable
  complex Hilbert space via a countable GNS direct sum.
- `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_embed_cstarAlgebra_tracial`,
  `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_embed_separable_cstarAlgebra`,
  `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_embed_separable_or_tracial`,
  `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_cstarCover_separable_or_tracial`, and
  `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_cstarEnvelope_separable_or_tracial`:
  every operator system whose `C^*`-envelope (or any `C^*`-cover or ambient `C^*`-embedding) is
  separable or admits a faithful tracial state admits a dual operator system
  (**Corollary 3.6**, lines 675–683).

## Source correspondence

- `duality.tex`, Section 3.4 (Remark 3.5 and Corollary 3.6,
  lines 653–683).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Function MeasureTheory Set TensorProduct

namespace Papers.arxiv_2608_16395

section SeparableOrTracialEmbedDuality

universe u v

/-- A unital complete order embedding `ι : V →ₗ[ℝ] selfAdjoint A` into a unital `C^*`-algebra
`A` is a *`C^*`-cover* of the operator system `C` if `ι(V)` generates `A` as a `C^*`-algebra, i.e.,
`(StarAlgebra.adjoin ℂ (Subtype.val '' Set.range ι)).topologicalClosure = ⊤`
(Section 3.4, Corollary 3.6, lines 675–683; Section 3.6, lines 845–855). -/
def OperatorSystem.IsCStarCover {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : OperatorSystem V) (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ι : V →ₗ[ℝ] selfAdjoint A) : Prop :=
  C.IsUnital (cstarOpSys A) ι ∧
    C.IsCompleteOrderEmbedding (cstarOpSys A) ι ∧
    (StarAlgebra.adjoin ℂ ((Subtype.val : selfAdjoint A → A) '' Set.range ι)).topologicalClosure = ⊤

/-- A `C^*`-cover `(A, ι)` of an operator system `C` is a *`C^*`-envelope* of `C`
(Section 3.4, Corollary 3.6, lines 675–683; Section 3.6, lines 845–855) if for every unital
`C^*`-algebra `B` in the same universe and every `C^*`-cover `κ : V →ₗ[ℝ] selfAdjoint B` of `C`,
there exists a surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] A` satisfying `π (κ v) = ι v` for
all `v : V`. -/
def OperatorSystem.IsCStarEnvelope {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : OperatorSystem V) (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ι : V →ₗ[ℝ] selfAdjoint A) : Prop :=
  C.IsCStarCover A ι ∧
    ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (κ : V →ₗ[ℝ] selfAdjoint B), C.IsCStarCover B κ →
      ∃ π : B →⋆ₐ[ℂ] A, Function.Surjective π ∧ ∀ v : V, π (κ v : B) = (ι v : A)

private lemma exists_state_norm_apply_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (a : selfAdjoint A) :
    ∃ ω : A →ₚ[ℂ] ℂ, ω 1 = 1 ∧
      ‖(PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ)‖ = 1 ∧ ‖ω (a : A)‖ = ‖(a : A)‖ := by
  obtain ⟨t, ht_abs, ht_spec⟩ : ∃ t : ℝ, |t| = ‖(a : A)‖ ∧ t ∈ spectrum ℝ (a : A) := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a : A) a.2 with h | h
    · exact ⟨‖(a : A)‖, abs_of_nonneg (norm_nonneg _), h⟩
    · exact ⟨-‖(a : A)‖, by rw [abs_neg, abs_of_nonneg (norm_nonneg _)], h⟩
  have htC : (t : ℂ) ∈ spectrum ℂ (a : A) := spectrum.algebraMap_mem ℂ ht_spec
  have hspec_comb : ∀ u v : ℂ, u + v * (t : ℂ) ∈ spectrum ℂ (u • (1 : A) + v • (a : A)) := by
    intro u v
    rw [spectrum.mem_iff]
    intro hunit
    have heq : algebraMap ℂ A (u + v * (t : ℂ)) - (u • (1 : A) + v • (a : A)) =
        v • (algebraMap ℂ A (t : ℂ) - (a : A)) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul, mul_smul,
        smul_sub]
      abel
    rw [heq] at hunit
    by_cases hv : v = 0
    · simp [hv] at hunit
    · have hv_inv_unit : IsUnit (algebraMap ℂ A v⁻¹) :=
        IsUnit.map (algebraMap ℂ A) (Ne.isUnit (inv_ne_zero hv))
      have hmul : algebraMap ℂ A v⁻¹ * (v • (algebraMap ℂ A (t : ℂ) - (a : A))) =
          algebraMap ℂ A (t : ℂ) - (a : A) := by
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]
      exact spectrum.mem_iff.mp htC (hmul ▸ hv_inv_unit.mul hunit)
  let S : Submodule ℂ A := Submodule.span ℂ ({(1 : A), (a : A)} : Set A)
  have hex : ∀ x : S, ∃ c : ℂ × ℂ, (x : A) = c.1 • 1 + c.2 • (a : A) := fun x ↦ by
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp x.2
    exact ⟨(c₁, c₂), hc.symm⟩
  choose coeff hcoeff using hex
  have hwell : ∀ (u₁ u₂ v₁ v₂ : ℂ),
      u₁ • (1 : A) + u₂ • (a : A) = v₁ • 1 + v₂ • (a : A) →
      u₁ + u₂ * (t : ℂ) = v₁ + v₂ * (t : ℂ) := by
    intro u₁ u₂ v₁ v₂ heq
    have h0 : (u₁ - v₁) • (1 : A) + (u₂ - v₂) • (a : A) = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, heq, sub_self]
    have hmem0 := hspec_comb (u₁ - v₁) (u₂ - v₂)
    rw [h0, spectrum.zero_eq, Set.mem_singleton_iff] at hmem0
    linear_combination hmem0
  let φ₀ : S →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ (coeff x).1 + (coeff x).2 * (t : ℂ)
        map_add' := fun x y ↦ by
          have h1 := hwell (coeff (x + y)).1 (coeff (x + y)).2
            ((coeff x).1 + (coeff y).1) ((coeff x).2 + (coeff y).2)
            (by rw [← hcoeff (x + y), Submodule.coe_add, hcoeff x, hcoeff y, add_smul, add_smul]
                abel)
          rw [h1]; ring
        map_smul' := fun c x ↦ by
          have h1 := hwell (coeff (c • x)).1 (coeff (c • x)).2
            (c * (coeff x).1) (c * (coeff x).2)
            (by rw [← hcoeff (c • x), Submodule.coe_smul, hcoeff x, smul_add, smul_smul, smul_smul])
          rw [h1, RingHom.id_apply]; ring }
      1 (fun x ↦ by
        rw [one_mul]
        have hm := hspec_comb (coeff x).1 (coeff x).2
        rw [← hcoeff x] at hm
        exact spectrum.norm_le_norm_of_mem hm)
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq S φ₀
  have h1_mem : (1 : A) ∈ S := Submodule.subset_span (by simp)
  have ha_mem : (a : A) ∈ S := Submodule.subset_span (by simp)
  have hg1 : g 1 = 1 := by
    have h1 := hg_ext ⟨1, h1_mem⟩
    have h2 : φ₀ ⟨1, h1_mem⟩ = 1 := by
      have hw := hwell (coeff ⟨1, h1_mem⟩).1 (coeff ⟨1, h1_mem⟩).2 1 0
        (by rw [← hcoeff ⟨1, h1_mem⟩]; simp)
      dsimp [φ₀, LinearMap.mkContinuous_apply]; rw [hw]; ring
    simpa [h2] using h1
  have hga : g (a : A) = (t : ℂ) := by
    have h1 := hg_ext ⟨(a : A), ha_mem⟩
    have h2 : φ₀ ⟨(a : A), ha_mem⟩ = (t : ℂ) := by
      have hw := hwell (coeff ⟨(a : A), ha_mem⟩).1 (coeff ⟨(a : A), ha_mem⟩).2 0 1
        (by rw [← hcoeff ⟨(a : A), ha_mem⟩]; simp)
      dsimp [φ₀, LinearMap.mkContinuous_apply]; rw [hw]; ring
    simpa [h2] using h1
  have hg_norm1 : ‖g‖ = 1 := by
    refine le_antisymm (hg_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)) ?_
    have h1 : ‖g 1‖ ≤ ‖g‖ * ‖(1 : A)‖ := g.le_opNorm 1
    simpa [hg1] using h1
  have hstate : StrongDual.toWeakDual g ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨by simpa using hg_norm1, hg1⟩
  obtain ⟨ω, hω_norm, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hstate
  have hω_eval : ∀ y : A, ω y = g y := fun y ↦ by
    have h1 := congrArg (fun φ : WeakDual ℂ A ↦ φ y) hω_eq
    simpa using h1
  refine ⟨ω, by rw [hω_eval, hg1], hω_norm, ?_⟩
  rw [hω_eval, hga, Complex.norm_real, Real.norm_eq_abs, ht_abs]

/-- **Conway (2000), Theorem 7.10** (used in Corollary 3.6, lines 681–682): every separable unital
`C^*`-algebra `A` admits a faithful unital `*`-representation on a separable complex Hilbert
space `H`. -/
theorem exists_faithful_rep_separableSpace_of_separable_cstarAlgebra (A : Type u) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      Function.Injective π := by
  by_cases hnt : Nontrivial A
  · have : Nontrivial A := hnt
    let projSA : A → selfAdjoint A := fun a ↦
      ⟨(2⁻¹ : ℝ) • (a + star a), by
        rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, star_trivial, add_comm]⟩
    have hproj_cont : Continuous projSA :=
      Continuous.subtype_mk (continuous_const.smul (continuous_id.add continuous_star)) _
    have hproj_surj : Function.Surjective projSA := fun x ↦
      ⟨x.1, Subtype.ext <| by
        dsimp [projSA]
        rw [x.2.star_eq, ← two_smul ℝ x.1, smul_smul]
        norm_num⟩
    have : TopologicalSpace.SeparableSpace (selfAdjoint A) :=
      hproj_surj.denseRange.separableSpace hproj_cont
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (selfAdjoint A)
    obtain ⟨x, hx_range⟩ := hs_cnt.exists_eq_range hs_dense.nonempty
    choose ω _ hω_norm hω_att using fun n ↦ exists_state_norm_apply_eq (x n)
    let H : Type u := lp (fun n : ℕ ↦ (ω n).GNS) 2
    have : ∀ n : ℕ, TopologicalSpace.SeparableSpace ((ω n).GNS) := fun n ↦
      (ω n).denseRange_toGNS.separableSpace (ω n).toGNS.continuous
    have : TopologicalSpace.SeparableSpace H := lp.separableSpace (by norm_num)
    have hnorm_le : ∀ (a : A) (n : ℕ), ‖(ω n).gnsStarAlgHom a‖ ≤ ‖a‖ := fun a n ↦
      NonUnitalStarAlgHom.nnNorm_apply_le (ω n).gnsStarAlgHom a
    let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun a ↦ lp.mapCLM 2 (fun n ↦ (ω n).gnsStarAlgHom a) (norm_nonneg a) (hnorm_le a)
        map_one' :=
          (lp.mapCLM_congr (funext fun n ↦ map_one (ω n).gnsStarAlgHom)
            (norm_nonneg (1 : A)) (hnorm_le 1) zero_le_one
            (fun _ ↦ ContinuousLinearMap.norm_id_le)).trans
            (lp.mapCLM_id zero_le_one _)
        map_mul' := fun a b ↦
          (lp.mapCLM_congr (funext fun n ↦ map_mul (ω n).gnsStarAlgHom a b)
            (norm_nonneg (a * b)) (hnorm_le (a * b))
            (mul_nonneg (norm_nonneg a) (norm_nonneg b))
            (fun n ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hnorm_le a n) (hnorm_le b n) (norm_nonneg _) (norm_nonneg _)))).trans
            (lp.mapCLM_comp _ _ (norm_nonneg a) (hnorm_le a) (norm_nonneg b) (hnorm_le b) _ _)
        map_zero' :=
          (lp.mapCLM_congr (funext fun n ↦ map_zero (ω n).gnsStarAlgHom)
            (norm_nonneg (0 : A)) (hnorm_le 0) le_rfl (fun _ ↦ by simp)).trans
            (lp.mapCLM_zero le_rfl _)
        map_add' := fun a b ↦
          (lp.mapCLM_congr (funext fun n ↦ map_add (ω n).gnsStarAlgHom a b)
            (norm_nonneg (a + b)) (hnorm_le (a + b))
            (add_nonneg (norm_nonneg a) (norm_nonneg b))
            (fun n ↦ (norm_add_le _ _).trans (add_le_add (hnorm_le a n) (hnorm_le b n)))).trans
            (lp.mapCLM_add _ _ (norm_nonneg a) (hnorm_le a) (norm_nonneg b) (hnorm_le b) _ _)
        commutes' := fun c ↦ by
          have hc1 : (fun n : ℕ ↦ (ω n).gnsStarAlgHom (algebraMap ℂ A c)) =
              fun n ↦ c • ContinuousLinearMap.id ℂ ((ω n).GNS) :=
            funext fun n ↦ (AlgHom.commutes (ω n).gnsStarAlgHom.toAlgHom c).trans
              (Algebra.algebraMap_eq_smul_one c)
          refine (lp.mapCLM_congr hc1 (norm_nonneg _) (hnorm_le _) (norm_nonneg c)
            (fun n ↦ by
              rw [norm_smul]
              exact mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le)).trans ?_
          rw [lp.mapCLM_smul c (fun n ↦ ContinuousLinearMap.id ℂ ((ω n).GNS)) zero_le_one
            (fun _ ↦ ContinuousLinearMap.norm_id_le), lp.mapCLM_id,
            Algebra.algebraMap_eq_smul_one]
          rfl
        map_star' := fun a ↦ by
          symm
          refine (lp.star_mapCLM (fun n ↦ (ω n).gnsStarAlgHom a) (norm_nonneg a) (hnorm_le a)
            (norm_nonneg (star a)) (fun n ↦ by rw [← map_star]; exact hnorm_le (star a) n)).trans ?_
          exact lp.mapCLM_congr (funext fun n ↦ (map_star (ω n).gnsStarAlgHom a).symm) _ _ _ _ }
    refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, π, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    let b : selfAdjoint A := ⟨star a * a, IsSelfAdjoint.star_mul_self a⟩
    have hπb : π (b : A) = 0 := by
      change π (star a * a) = 0; rw [map_mul, map_star, ha, mul_zero]
    have hωb : ∀ n : ℕ, ω n (b : A) = 0 := fun n ↦ by
      have hv : (ω n).gnsStarAlgHom (b : A) (ω n).gnsVector = 0 := by
        have h1 : lp.mapCLM 2 (fun k ↦ (ω k).gnsStarAlgHom (b : A))
            (norm_nonneg (b : A)) (hnorm_le (b : A)) (lp.single 2 n (ω n).gnsVector) = 0 := by
          change π (b : A) (lp.single 2 n (ω n).gnsVector) = 0
          rw [hπb]; rfl
        rw [lp.mapCLM_single] at h1
        simpa using congrArg (lp.evalCLM ℂ (fun k : ℕ ↦ (ω k).GNS) 2 n) h1
      rw [← PositiveLinearMap.inner_gnsVector_coe,
        ← PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector]
      change inner ℂ (ω n).gnsVector ((ω n).gnsStarAlgHom (b : A) (ω n).gnsVector) = 0
      rw [hv, inner_zero_right]
    have hb0 : (b : A) = 0 := by
      by_contra hb_ne0
      have hε : 0 < ‖(b : A)‖ / 3 := by positivity
      obtain ⟨y, hy_dist, hy_mem⟩ := Metric.dense_iff.mp hs_dense b (‖(b : A)‖ / 3) hε
      rw [hx_range] at hy_mem
      obtain ⟨n, rfl⟩ := hy_mem
      have hdiff : ‖(x n : A) - (b : A)‖ < ‖(b : A)‖ / 3 := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hy_dist
        exact hy_dist
      have hω_le : ‖ω n ((x n : A) - (b : A))‖ ≤ ‖(x n : A) - (b : A)‖ := by
        have h1 := (PositiveContinuousLinearMap.ofClass (ω n) : A →L[ℂ] ℂ).le_opNorm
          ((x n : A) - (b : A))
        simpa [hω_norm n] using h1
      have hxn_le : ‖(x n : A)‖ ≤ ‖(x n : A) - (b : A)‖ := by
        calc ‖(x n : A)‖ = ‖ω n (x n : A)‖ := (hω_att n).symm
          _ = ‖ω n (((x n : A) - (b : A)) + (b : A))‖ := by congr 2; abel
          _ = ‖ω n ((x n : A) - (b : A))‖ := by rw [map_add, hωb n, add_zero]
          _ ≤ ‖(x n : A) - (b : A)‖ := hω_le
      have htri : ‖(b : A)‖ ≤ ‖(x n : A)‖ + ‖(x n : A) - (b : A)‖ := by
        calc ‖(b : A)‖ = ‖(x n : A) - ((x n : A) - (b : A))‖ := by abel_nf
          _ ≤ ‖(x n : A)‖ + ‖(x n : A) - (b : A)‖ := norm_sub_le _ _
      linarith
    exact star_mul_self_eq_zero.mp hb0
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton A := hnt
    let H : Type u := lp (fun _ : PEmpty.{u + 1} ↦ ℂ) 2
    have : Subsingleton H := ⟨fun f g ↦ lp.ext <| funext fun e ↦ PEmpty.elim e⟩
    let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ by simp
        map_zero' := rfl
        map_add' := fun _ _ ↦ by simp
        commutes' := fun _ ↦ Subsingleton.elim _ _
        map_star' := fun _ ↦ by simp }
    exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, π,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def selfAdjointStarAlgHomMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) : selfAdjoint A →ₗ[ℝ] selfAdjoint B where
  toFun a := ⟨π a, a.2.map π⟩
  map_add' _ _ := Subtype.ext (map_add π _ _)
  map_smul' r a := Subtype.ext <| by
    change π (r • (a : A)) = r • π (a : A)
    rw [← IsScalarTower.algebraMap_smul ℂ r (a : A), map_smul, IsScalarTower.algebraMap_smul]

private lemma cstarOpSys_isUnital_and_isCompleteOrderEmbedding_of_injective {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (π : A →⋆ₐ[ℂ] B) (hπ : Function.Injective π) :
    (cstarOpSys A).IsUnital (cstarOpSys B) (selfAdjointStarAlgHomMap π) ∧
      (cstarOpSys A).IsCompleteOrderEmbedding (cstarOpSys B) (selfAdjointStarAlgHomMap π) := by
  refine ⟨Subtype.ext (map_one π), fun a b hab ↦ Subtype.ext (hπ (congrArg Subtype.val hab)),
    fun m ↦ SetLike.ext fun z ↦ ?_⟩
  change (0 : CStarMatrix (Fin m) (Fin m) B) ≤
      (herSpaceEquivSelfAdjointMatrix m B (ampMap m (selfAdjointStarAlgHomMap π) z) :
        CStarMatrix (Fin m) (Fin m) B) ↔
    (0 : CStarMatrix (Fin m) (Fin m) A) ≤
      (herSpaceEquivSelfAdjointMatrix m A z : CStarMatrix (Fin m) (Fin m) A)
  have hamp : (herSpaceEquivSelfAdjointMatrix m B (ampMap m (selfAdjointStarAlgHomMap π) z) :
      CStarMatrix (Fin m) (Fin m) B) =
      (herSpaceEquivSelfAdjointMatrix m A z : CStarMatrix (Fin m) (Fin m) A).map π := by
    induction z using TensorProduct.inductionOn with
    | tmul M a =>
      ext i j
      simp [ampMap_tmul, selfAdjointStarAlgHomMap, herSpaceEquivSelfAdjointMatrix_tmul,
        CStarMatrix.map_apply, map_smul]
    | add _ _ hx hy =>
      ext i j; simp [map_add, hx, hy, CStarMatrix.map_apply]
  rw [hamp]
  let π_mat : CStarMatrix (Fin m) (Fin m) A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) B :=
    { toFun := fun M ↦ M.map π
      map_zero' := by ext i j; simp [CStarMatrix.map_apply]
      map_add' := fun M N ↦ by ext i j; simp [CStarMatrix.map_apply]
      map_mul' := fun M N ↦ by
        ext i j; simp [CStarMatrix.map_apply, CStarMatrix.mul_apply, map_sum, map_mul]
      map_smul' := fun c M ↦ by ext i j; simp [CStarMatrix.map_apply, map_smul]
      map_star' := fun M ↦ by
        ext i j; simp [CStarMatrix.map_apply, CStarMatrix.star_apply, map_star] }
  have hπ_mat_inj : Function.Injective π_mat := fun M N hMN ↦ by
    ext i j; exact hπ (by simpa [π_mat, CStarMatrix.map_apply] using congrFun (congrFun hMN i) j)
  change (0 : CStarMatrix (Fin m) (Fin m) B) ≤
      π_mat (herSpaceEquivSelfAdjointMatrix m A z : CStarMatrix (Fin m) (Fin m) A) ↔ _
  rw [← map_zero π_mat]
  exact NonUnitalStarAlgHom.map_le_map_iff π_mat hπ_mat_inj

private def transportComapDuality {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {C : OperatorSystem U} {C' : OperatorSystem V} {E : OperatorSystem W}
    {ι : U →ₗ[ℝ] V} (hι : C.IsCompleteOrderEmbedding C' ι) (hunit : ι C.unit = C'.unit)
    (hdu : OperatorSystemDuality (C'.comap ι hι.1 C.unit hunit) E) :
    OperatorSystemDuality C E where
  pairing := hdu.pairing
  isDualPair := hdu.isDualPair
  levelwise_conic m := by
    have hm := hdu.levelwise_conic m
    change IsConicPairing (matrixDualPairing hdu.pairing m)
      ((C'.cone m).comap (ampMap m ι)) (E.cone m) at hm
    rwa [hι.2 m] at hm

/-- **Remark 3.5 (lines 653–660)**: every operator subsystem of `Mat_d(C(X))` (`d ≥ 1`, compact
Hausdorff `X` carrying a full-support Borel probability measure `μ`) admits a dual operator
system. -/
theorem exists_operatorSystemDuality_of_embed_matrixContinuous
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    {X : Type v} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hμ : μ Set.univ = 1) {d : ℕ} (hd : 0 < d)
    (ι : V →ₗ[ℝ] selfAdjoint (CStarMatrix (Fin d) (Fin d) C(X, ℂ)))
    (hunit : C.IsUnital (cstarOpSys (CStarMatrix (Fin d) (Fin d) C(X, ℂ))) ι)
    (hι : C.IsCompleteOrderEmbedding (cstarOpSys (CStarMatrix (Fin d) (Fin d) C(X, ℂ))) ι) :
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℝ W) (D : OperatorSystem W),
      Nonempty (OperatorSystemDuality C D) := by
  obtain ⟨dMat⟩ := operatorSystemDuality_matrixContinuous_self μ hμ hd
  obtain ⟨E, ⟨hdu⟩⟩ := operatorSystemDuality_comap_quotientDual dMat ι hι.1 C.unit hunit
  exact ⟨_, inferInstance, inferInstance, E, ⟨transportComapDuality hι hunit hdu⟩⟩

/-- **Corollary 3.6 (tracial case, lines 675–683)**: if an operator system `C` admits a unital
complete order embedding into a unital `C^*`-algebra `A` with a faithful tracial state, then `C`
admits a dual operator system. -/
theorem exists_operatorSystemDuality_of_embed_cstarAlgebra_tracial
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ)
    (ι : V →ₗ[ℝ] selfAdjoint A) (hunit : C.IsUnital (cstarOpSys A) ι)
    (hι : C.IsCompleteOrderEmbedding (cstarOpSys A) ι) :
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℝ W) (D : OperatorSystem W),
      Nonempty (OperatorSystemDuality C D) := by
  obtain ⟨dA⟩ := operatorSystemDuality_cstarAlgebra_self hτ
  obtain ⟨E, ⟨hdu⟩⟩ := operatorSystemDuality_comap_quotientDual dA ι hι.1 C.unit hunit
  exact ⟨_, inferInstance, inferInstance, E, ⟨transportComapDuality hι hunit hdu⟩⟩

/-- **Corollary 3.6 (separable case, lines 675–683)**: if an operator system `C` admits a unital
complete order embedding into a separable unital `C^*`-algebra `A`, then `C` admits a dual
operator system. -/
theorem exists_operatorSystemDuality_of_embed_separable_cstarAlgebra
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A]
    (ι : V →ₗ[ℝ] selfAdjoint A) (hunit : C.IsUnital (cstarOpSys A) ι)
    (hι : C.IsCompleteOrderEmbedding (cstarOpSys A) ι) :
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℝ W) (D : OperatorSystem W),
      Nonempty (OperatorSystemDuality C D) := by
  obtain ⟨H, _, _, _, _, π, hπ⟩ := exists_faithful_rep_separableSpace_of_separable_cstarAlgebra A
  obtain ⟨dBH⟩ := operatorSystemDuality_boundedOperators_self H
  obtain ⟨hπ_unit, hπ_emb⟩ := cstarOpSys_isUnital_and_isCompleteOrderEmbedding_of_injective π hπ
  let ι' : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H) := (selfAdjointStarAlgHomMap π).comp ι
  have hunit' : ι' C.unit = (boundedOperatorsOpSys H).unit := by
    change selfAdjointStarAlgHomMap π (ι C.unit) = 1
    rw [hunit]; exact hπ_unit
  have hι' : C.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) ι' := by
    refine ⟨hπ_emb.1.comp hι.1, fun m ↦ ?_⟩
    rw [boundedOperatorsOpSys_cone_eq_cstarOpSys_cone H m]
    ext z
    simp only [PointedCone.mem_comap, ι']
    have hamp : ampMap m ((selfAdjointStarAlgHomMap π).comp ι) z =
        ampMap m (selfAdjointStarAlgHomMap π) (ampMap m ι z) := by
      induction z using TensorProduct.inductionOn with
      | tmul M v => rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    change ampMap m ((selfAdjointStarAlgHomMap π).comp ι) z ∈ (cstarOpSys (H →L[ℂ] H)).cone m ↔ _
    rw [hamp, ← PointedCone.mem_comap (f := ampMap m (selfAdjointStarAlgHomMap π)), hπ_emb.2 m,
      ← PointedCone.mem_comap (f := ampMap m ι), hι.2 m]
  obtain ⟨E, ⟨hdu⟩⟩ := operatorSystemDuality_comap_quotientDual dBH ι' hι'.1 C.unit hunit'
  exact ⟨_, inferInstance, inferInstance, E, ⟨transportComapDuality hι' hunit' hdu⟩⟩

/-- **Corollary 3.6 (general embedding form, lines 675–683)**: every operator system admitting a
unital complete order embedding into a separable unital `C^*`-algebra or into a unital
`C^*`-algebra with a faithful tracial state admits a dual operator system. -/
theorem exists_operatorSystemDuality_of_embed_separable_or_tracial
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : TopologicalSpace.SeparableSpace A ∨
      ∃ τ : A →L[ℂ] ℂ, IsFaithfulTracialState τ)
    (ι : V →ₗ[ℝ] selfAdjoint A) (hunit : C.IsUnital (cstarOpSys A) ι)
    (hι : C.IsCompleteOrderEmbedding (cstarOpSys A) ι) :
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℝ W) (D : OperatorSystem W),
      Nonempty (OperatorSystemDuality C D) := by
  rcases hA with hsep | ⟨τ, hτ⟩
  · have : TopologicalSpace.SeparableSpace A := hsep
    exact exists_operatorSystemDuality_of_embed_separable_cstarAlgebra C ι hunit hι
  · exact exists_operatorSystemDuality_of_embed_cstarAlgebra_tracial C hτ ι hunit hι

/-- **Corollary 3.6 (`C^*`-cover form, lines 675–683)**: every operator system admitting a
`C^*`-cover `(A, ι)` that is separable or carries a faithful tracial state admits a dual operator
system. -/
theorem exists_operatorSystemDuality_of_cstarCover_separable_or_tracial
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ι : V →ₗ[ℝ] selfAdjoint A} (hcov : C.IsCStarCover A ι)
    (hA : TopologicalSpace.SeparableSpace A ∨
      ∃ τ : A →L[ℂ] ℂ, IsFaithfulTracialState τ) :
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℝ W) (D : OperatorSystem W),
      Nonempty (OperatorSystemDuality C D) :=
  exists_operatorSystemDuality_of_embed_separable_or_tracial C hA ι hcov.1 hcov.2.1

/-- **Corollary 3.6 (`C^*`-envelope form, lines 675–683)**: every operator system whose
`C^*`-envelope `(A, ι)` is separable or admits a faithful tracial state admits a dual operator
system. -/
theorem exists_operatorSystemDuality_of_cstarEnvelope_separable_or_tracial
    {V : Type v} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ι : V →ₗ[ℝ] selfAdjoint A} (henv : C.IsCStarEnvelope A ι)
    (hA : TopologicalSpace.SeparableSpace A ∨
      ∃ τ : A →L[ℂ] ℂ, IsFaithfulTracialState τ) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℝ W) (D : OperatorSystem W),
      Nonempty (OperatorSystemDuality C D) :=
  exists_operatorSystemDuality_of_cstarCover_separable_or_tracial C henv.1 hA

private lemma finiteDimensional_of_selfAdjoint_finiteDimensional (A : Type u)
    [CStarAlgebra A] [FiniteDimensional ℝ (selfAdjoint A)] :
    FiniteDimensional ℂ A := by
  let saReconstruct : (selfAdjoint A × selfAdjoint A) →ₗ[ℝ] A :=
    { toFun := fun p ↦ (p.1 : A) + Complex.I • (p.2 : A)
      map_add' := fun p q ↦ by simp [smul_add]; abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, selfAdjoint.val_smul, RingHom.id_apply, smul_add]
        rw [← IsScalarTower.algebraMap_smul ℂ r (Complex.I • (p.2 : A)),
          ← IsScalarTower.algebraMap_smul ℂ r (p.2 : A), smul_smul, mul_comm, ← smul_smul] }
  have hsa_surj : Function.Surjective saReconstruct := fun a ↦ by
    let x : selfAdjoint A := ⟨(2⁻¹ : ℂ) • (a + star a), by
      rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, Complex.star_def, map_inv₀,
        Complex.conj_ofNat, add_comm]⟩
    let y : selfAdjoint A := ⟨(-(2⁻¹ : ℂ) * Complex.I) • (a - star a), by
      have hstar_c : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by simp
      rw [selfAdjoint.mem_iff, star_smul, star_sub, star_star, hstar_c,
        show (2⁻¹ : ℂ) * Complex.I = -(-(2⁻¹ : ℂ) * Complex.I) by ring, neg_smul, ← smul_neg,
        neg_sub]⟩
    refine ⟨(x, y), ?_⟩
    dsimp [saReconstruct, x, y]
    rw [smul_smul, show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) by
      linear_combination -(2⁻¹ : ℂ) * Complex.I_mul_I, smul_add, smul_sub]
    have hcancel : (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • star a + ((2⁻¹ : ℂ) • a - (2⁻¹ : ℂ) • star a) =
        (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a := by abel
    rw [hcancel, ← add_smul]
    norm_num
  have : FiniteDimensional ℝ A := Module.Finite.of_surjective saReconstruct hsa_surj
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := A)
  refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun a _ ↦ ?_⟩
  have ha : a ∈ Submodule.span ℝ (s : Set A) := hs ▸ Submodule.mem_top
  exact Submodule.span_le.mpr
    (show (s : Set A) ⊆ ((Submodule.span ℂ (s : Set A)).restrictScalars ℝ : Set A) from
      Submodule.subset_span) ha

/-- Every unital `C^*`-algebra `A` whose self-adjoint part `selfAdjoint A` is finite-dimensional
over `ℝ` admits a faithful unital `*`-representation on a finite-dimensional complex Hilbert
space `H`. -/
theorem exists_faithful_rep_finiteDimensional_of_finiteDimensional_cstarAlgebra (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℝ (selfAdjoint A)] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : FiniteDimensional ℂ H) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      Function.Injective π := by
  have : FiniteDimensional ℂ A := finiteDimensional_of_selfAdjoint_finiteDimensional A
  by_cases hnt : Nontrivial A
  · have : Nontrivial A := hnt
    let S : Set (selfAdjoint A) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    obtain ⟨t, ht_cov⟩ := hS_comp.elim_finite_subcover
      (fun x : selfAdjoint A ↦ Metric.ball x (1 / 3))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
    choose ω _ hω_norm hω_att using fun x : t ↦ exists_state_norm_apply_eq x.1
    let H : Type u := lp (fun x : t ↦ (ω x).GNS) 2
    have hfin_gns : ∀ x : t, FiniteDimensional ℂ ((ω x).GNS) := fun x ↦ by
      let R : Submodule ℂ ((ω x).GNS) := LinearMap.range (ω x).toGNS.toLinearMap
      have : FiniteDimensional ℂ R := LinearMap.finiteDimensional_range (ω x).toGNS.toLinearMap
      have hR_closed : IsClosed (R : Set ((ω x).GNS)) := R.isClosed_of_finiteDimensional
      have hsurj : Function.Surjective (ω x).toGNS.toLinearMap := fun v ↦ by
        have hv : v ∈ closure (Set.range (ω x).toGNS) := (ω x).denseRange_toGNS v
        rw [show Set.range ⇑(ω x).toGNS = (R : Set ((ω x).GNS)) from rfl,
          hR_closed.closure_eq] at hv
        exact hv
      exact Module.Finite.of_surjective (ω x).toGNS.toLinearMap hsurj
    have : FiniteDimensional ℂ H := by
      let evalPi : H →ₗ[ℂ] (∀ x : t, (ω x).GNS) :=
        { toFun := fun f x ↦ f x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact FiniteDimensional.of_injective evalPi fun f g hfg ↦ lp.ext (funext (congrFun hfg))
    have hnorm_le : ∀ (a : A) (x : t), ‖(ω x).gnsStarAlgHom a‖ ≤ ‖a‖ := fun a x ↦
      NonUnitalStarAlgHom.nnNorm_apply_le (ω x).gnsStarAlgHom a
    let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun a ↦ lp.mapCLM 2 (fun x ↦ (ω x).gnsStarAlgHom a) (norm_nonneg a) (hnorm_le a)
        map_one' :=
          (lp.mapCLM_congr (funext fun x ↦ map_one (ω x).gnsStarAlgHom)
            (norm_nonneg (1 : A)) (hnorm_le 1) zero_le_one
            (fun _ ↦ ContinuousLinearMap.norm_id_le)).trans
            (lp.mapCLM_id zero_le_one _)
        map_mul' := fun a b ↦
          (lp.mapCLM_congr (funext fun x ↦ map_mul (ω x).gnsStarAlgHom a b)
            (norm_nonneg (a * b)) (hnorm_le (a * b))
            (mul_nonneg (norm_nonneg a) (norm_nonneg b))
            (fun x ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hnorm_le a x) (hnorm_le b x) (norm_nonneg _) (norm_nonneg _)))).trans
            (lp.mapCLM_comp _ _ (norm_nonneg a) (hnorm_le a) (norm_nonneg b) (hnorm_le b) _ _)
        map_zero' :=
          (lp.mapCLM_congr (funext fun x ↦ map_zero (ω x).gnsStarAlgHom)
            (norm_nonneg (0 : A)) (hnorm_le 0) le_rfl (fun _ ↦ by simp)).trans
            (lp.mapCLM_zero le_rfl _)
        map_add' := fun a b ↦
          (lp.mapCLM_congr (funext fun x ↦ map_add (ω x).gnsStarAlgHom a b)
            (norm_nonneg (a + b)) (hnorm_le (a + b))
            (add_nonneg (norm_nonneg a) (norm_nonneg b))
            (fun x ↦ (norm_add_le _ _).trans (add_le_add (hnorm_le a x) (hnorm_le b x)))).trans
            (lp.mapCLM_add _ _ (norm_nonneg a) (hnorm_le a) (norm_nonneg b) (hnorm_le b) _ _)
        commutes' := fun c ↦ by
          have hc1 : (fun x : t ↦ (ω x).gnsStarAlgHom (algebraMap ℂ A c)) =
              fun x ↦ c • ContinuousLinearMap.id ℂ ((ω x).GNS) :=
            funext fun x ↦ (AlgHom.commutes (ω x).gnsStarAlgHom.toAlgHom c).trans
              (Algebra.algebraMap_eq_smul_one c)
          refine (lp.mapCLM_congr hc1 (norm_nonneg _) (hnorm_le _) (norm_nonneg c)
            (fun x ↦ by
              rw [norm_smul]
              exact mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le)).trans ?_
          rw [lp.mapCLM_smul c (fun x ↦ ContinuousLinearMap.id ℂ ((ω x).GNS)) zero_le_one
            (fun _ ↦ ContinuousLinearMap.norm_id_le), lp.mapCLM_id,
            Algebra.algebraMap_eq_smul_one]
          rfl
        map_star' := fun a ↦ by
          symm
          refine (lp.star_mapCLM (fun x ↦ (ω x).gnsStarAlgHom a) (norm_nonneg a) (hnorm_le a)
            (norm_nonneg (star a)) (fun x ↦ by rw [← map_star]; exact hnorm_le (star a) x)).trans ?_
          exact lp.mapCLM_congr (funext fun x ↦ (map_star (ω x).gnsStarAlgHom a).symm) _ _ _ _ }
    refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, π, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    let b : selfAdjoint A := ⟨star a * a, IsSelfAdjoint.star_mul_self a⟩
    have hπb : π (b : A) = 0 := by
      change π (star a * a) = 0; rw [map_mul, map_star, ha, mul_zero]
    classical
    have hωb : ∀ x : t, ω x (b : A) = 0 := fun x ↦ by
      have hv : (ω x).gnsStarAlgHom (b : A) (ω x).gnsVector = 0 := by
        have h1 : lp.mapCLM 2 (fun k ↦ (ω k).gnsStarAlgHom (b : A))
            (norm_nonneg (b : A)) (hnorm_le (b : A)) (lp.single 2 x (ω x).gnsVector) = 0 := by
          change π (b : A) (lp.single 2 x (ω x).gnsVector) = 0
          rw [hπb]; rfl
        rw [lp.mapCLM_single] at h1
        simpa using congrArg (lp.evalCLM ℂ (fun k : t ↦ (ω k).GNS) 2 x) h1
      rw [← PositiveLinearMap.inner_gnsVector_coe,
        ← PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector]
      change inner ℂ (ω x).gnsVector ((ω x).gnsStarAlgHom (b : A) (ω x).gnsVector) = 0
      rw [hv, inner_zero_right]
    have hb0 : (b : A) = 0 := by
      by_contra hb_ne0
      have hb_norm_pos : 0 < ‖(b : A)‖ := norm_pos_iff.mpr hb_ne0
      let b₁ : selfAdjoint A := ‖(b : A)‖⁻¹ • b
      have hb₁_norm : ‖(b₁ : A)‖ = 1 := by
        simp [b₁, norm_smul, inv_mul_cancel₀ hb_norm_pos.ne']
      have hb₁_mem : b₁ ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right]
        exact hb₁_norm
      have hcov := ht_cov hb₁_mem
      rw [Set.mem_iUnion₂] at hcov
      obtain ⟨x₀, hx₀_mem, hx₀_ball⟩ := hcov
      let idx : t := ⟨x₀, hx₀_mem⟩
      have hdiff : ‖(x₀ : A) - (b₁ : A)‖ < 1 / 3 := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hx₀_ball
        exact hx₀_ball
      have hω_b₁ : ω idx (b₁ : A) = 0 := by
        change ω idx (‖(b : A)‖⁻¹ • (b : A)) = 0
        rw [← IsScalarTower.algebraMap_smul ℂ, map_smul, hωb idx, smul_zero]
      have hω_le : ‖ω idx ((x₀ : A) - (b₁ : A))‖ ≤ ‖(x₀ : A) - (b₁ : A)‖ := by
        have h1 := (PositiveContinuousLinearMap.ofClass (ω idx) : A →L[ℂ] ℂ).le_opNorm
          ((x₀ : A) - (b₁ : A))
        simpa [hω_norm idx] using h1
      have hx₀_le : ‖(x₀ : A)‖ ≤ ‖(x₀ : A) - (b₁ : A)‖ := by
        calc ‖(x₀ : A)‖ = ‖ω idx (x₀ : A)‖ := (hω_att idx).symm
          _ = ‖ω idx (((x₀ : A) - (b₁ : A)) + (b₁ : A))‖ := by congr 2; abel
          _ = ‖ω idx ((x₀ : A) - (b₁ : A))‖ := by rw [map_add, hω_b₁, add_zero]
          _ ≤ ‖(x₀ : A) - (b₁ : A)‖ := hω_le
      have htri : ‖(b₁ : A)‖ ≤ ‖(x₀ : A)‖ + ‖(x₀ : A) - (b₁ : A)‖ := by
        calc ‖(b₁ : A)‖ = ‖(x₀ : A) - ((x₀ : A) - (b₁ : A))‖ := by abel_nf
          _ ≤ ‖(x₀ : A)‖ + ‖(x₀ : A) - (b₁ : A)‖ := norm_sub_le _ _
      linarith
    exact star_mul_self_eq_zero.mp hb0
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton A := hnt
    let H : Type u := lp (fun _ : PEmpty.{u + 1} ↦ ℂ) 2
    have : Subsingleton H := ⟨fun f g ↦ lp.ext <| funext fun e ↦ PEmpty.elim e⟩
    have : FiniteDimensional ℂ H :=
      Module.Finite.of_fg_top
        ⟨∅, eq_top_iff.mpr fun h _ ↦ Subsingleton.elim h 0 ▸ Submodule.zero_mem _⟩
    let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ by simp
        map_zero' := rfl
        map_add' := fun _ _ ↦ by simp
        commutes' := fun _ ↦ Subsingleton.elim _ _
        map_star' := fun _ ↦ by simp }
    exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, π,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Every operator system admitting a unital complete order embedding into `boundedOperatorsOpSys H`
for a finite-dimensional complex Hilbert space `H` also admits a unital complete order embedding
into `herMatOperatorSystem (Module.finrank ℂ H)`. -/
theorem exists_embed_herMat_of_embed_boundedOperators_finiteDim
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H]
    (ι : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H))
    (hunit : C.IsUnital (boundedOperatorsOpSys H) ι)
    (hι : C.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) ι) :
    ∃ Φ : V →ₗ[ℝ] HerMat (Module.finrank ℂ H),
      C.IsUnital (herMatOperatorSystem (Module.finrank ℂ H)) Φ ∧
        C.IsCompleteOrderEmbedding (herMatOperatorSystem (Module.finrank ℂ H)) Φ := by
  let N := Module.finrank ℂ H
  let bH : OrthonormalBasis (Fin N) ℂ H := stdOrthonormalBasis ℂ H
  let clmToHerMat : selfAdjoint (H →L[ℂ] H) →ₗ[ℝ] HerMat N :=
    { toFun := fun T ↦ ⟨Matrix.of fun k l ↦ ⟪bH k, (T : H →L[ℂ] H) (bH l)⟫_ℂ, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext k l
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, inner_conj_symm]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          T.2.star_eq]⟩
      map_add' := fun S T ↦ Subtype.ext <| Matrix.ext fun k l ↦ by
        simp [add_apply]
      map_smul' := fun r T ↦ Subtype.ext <| Matrix.ext fun k l ↦ by
        simp only [selfAdjoint.val_smul, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply]
        rw [← IsScalarTower.algebraMap_smul ℂ r (T : H →L[ℂ] H), smul_apply, inner_smul_right]
        exact (Algebra.smul_def r ⟪bH k, (T : H →L[ℂ] H) (bH l)⟫_ℂ).symm }
  have hclm_unit : clmToHerMat 1 = 1 :=
    Subtype.ext <| Matrix.ext fun k l ↦ by
      simp [clmToHerMat, one_apply_eq_self, bH.inner_eq_ite, Matrix.one_apply]
  have hclm_inj : Function.Injective clmToHerMat := fun S T hST ↦ by
    have hentry : ∀ k l : Fin N,
        ⟪bH k, (S : H →L[ℂ] H) (bH l)⟫_ℂ = ⟪bH k, (T : H →L[ℂ] H) (bH l)⟫_ℂ := fun k l ↦ by
      simpa [clmToHerMat] using congrFun (congrFun (congrArg Subtype.val hST) k) l
    have hbasis : ∀ l : Fin N, (S : H →L[ℂ] H) (bH l) = (T : H →L[ℂ] H) (bH l) := fun l ↦ by
      rw [← bH.sum_repr' ((S : H →L[ℂ] H) (bH l)), ← bH.sum_repr' ((T : H →L[ℂ] H) (bH l))]
      simp_rw [hentry]
    refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
    rw [← bH.sum_repr' x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_smul, hbasis l]
  have hkron_herm : ∀ (m : ℕ) (z : HerSpace m (HerMat N)),
      (kronToMatrix m N z).IsHermitian := fun m z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul P X =>
      ext ⟨r, k⟩ ⟨s, l⟩
      simp only [kronToMatrix_tmul, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        star_mul']
      have hP : star ((P : Matrix (Fin m) (Fin m) ℂ) s r) = (P : Matrix (Fin m) (Fin m) ℂ) r s := by
        simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun P.2.star_eq r) s
      have hX : star ((X : Matrix (Fin N) (Fin N) ℂ) l k) = (X : Matrix (Fin N) (Fin N) ℂ) k l := by
        simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun X.2.star_eq k) l
      rw [hP, hX]
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
  have hquad_eq : ∀ (m : ℕ) (a : HerSpace m (selfAdjoint (H →L[ℂ] H))) (v : Fin m × Fin N → ℂ),
      star v ⬝ᵥ (kronToMatrix m N (ampMap m clmToHerMat a) *ᵥ v) =
        ∑ r : Fin m, ∑ s : Fin m,
          ⟪∑ k : Fin N, v (r, k) • bH k,
            herSpaceToBoundedMatrix H m a r s (∑ l : Fin N, v (s, l) • bH l)⟫_ℂ := by
    intro m a v
    induction a using TensorProduct.inductionOn with
    | tmul P T =>
      simp only [ampMap_tmul, kronToMatrix_tmul, herSpaceToBoundedMatrix_tmul_apply, dotProduct,
        Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Pi.star_apply,
        clmToHerMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, smul_apply, map_sum,
        map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.star_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, Matrix.add_mulVec, dotProduct_add, ha₁, ha₂, Matrix.add_apply, add_apply,
        inner_add_right, Finset.sum_add_distrib]
  have hclm_cone : ∀ (m : ℕ) (a : HerSpace m (selfAdjoint (H →L[ℂ] H))),
      ampMap m clmToHerMat a ∈ (herMatOperatorSystem N).cone m ↔
        a ∈ (boundedOperatorsOpSys H).cone m := fun m a ↦ by
    change (kronToMatrix m N (ampMap m clmToHerMat a)).PosSemidef ↔
      ∀ ξ : Fin m → (H →L[ℂ] H),
        (∑ r : Fin m, ∑ s : Fin m,
          ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix H m a r s * ξ s).IsPositive
    refine ⟨fun hPSD ξ ↦ ?_, fun ha ↦ ?_⟩
    · rw [ContinuousLinearMap.isPositive_iff_complex]
      intro x
      let Q : H →L[ℂ] H := ∑ r : Fin m, ∑ s : Fin m, ContinuousLinearMap.adjoint (ξ r) *
        herSpaceToBoundedMatrix H m a r s * ξ s
      change (RCLike.re ⟪Q x, x⟫_ℂ : ℂ) = ⟪Q x, x⟫_ℂ ∧ 0 ≤ RCLike.re ⟪Q x, x⟫_ℂ
      let v : Fin m × Fin N → ℂ := fun pq ↦ ⟪bH pq.2, ξ pq.1 x⟫_ℂ
      have hv_sum : ∀ r : Fin m, ∑ k : Fin N, v (r, k) • bH k = ξ r x := fun r ↦
        bH.sum_repr' (ξ r x)
      have hinner_eq : ⟪x, Q x⟫_ℂ =
          star v ⬝ᵥ (kronToMatrix m N (ampMap m clmToHerMat a) *ᵥ v) := by
        rw [hquad_eq m a v]
        simp_rw [hv_sum]
        simp [Q, sum_apply, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      have hnn := Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg v)
      have him0 : (⟪x, Q x⟫_ℂ).im = 0 := by rw [hinner_eq]; exact hnn.2.symm
      have hre_nn : 0 ≤ (⟪x, Q x⟫_ℂ).re := by rw [hinner_eq]; exact hnn.1
      have hsymm : ⟪Q x, x⟫_ℂ = ⟪x, Q x⟫_ℂ := by
        rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr him0]
      rw [hsymm]
      exact ⟨Complex.ext rfl him0.symm, hre_nn⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (hkron_herm m (ampMap m clmToHerMat a)) fun v ↦ ?_
      rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
      · have hv0 : v = 0 := funext fun ⟨_, k⟩ ↦ Fin.elim0 (hN0 ▸ k)
        simp [hv0]
      · let k₀ : Fin N := ⟨0, hN_pos⟩
        let h₀ : H := bH k₀
        let ξ : Fin m → (H →L[ℂ] H) :=
          fun r ↦ InnerProductSpace.rankOne ℂ (∑ k : Fin N, v (r, k) • bH k) h₀
        have hξ_apply : ∀ r : Fin m, ξ r h₀ = ∑ k : Fin N, v (r, k) • bH k := fun r ↦ by
          simp [ξ, h₀]
        let Q : H →L[ℂ] H := ∑ r : Fin m, ∑ s : Fin m, ContinuousLinearMap.adjoint (ξ r) *
          herSpaceToBoundedMatrix H m a r s * ξ s
        have hpos : (RCLike.re ⟪Q h₀, h₀⟫_ℂ : ℂ) = ⟪Q h₀, h₀⟫_ℂ ∧ 0 ≤ RCLike.re ⟪Q h₀, h₀⟫_ℂ :=
          (ContinuousLinearMap.isPositive_iff_complex Q).mp (ha ξ) h₀
        have him0 : (⟪Q h₀, h₀⟫_ℂ).im = 0 := by
          have h := congrArg Complex.im hpos.1
          simpa using h.symm
        have hsymm : ⟪h₀, Q h₀⟫_ℂ = ⟪Q h₀, h₀⟫_ℂ := by
          rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr him0]
        have hinner_eq : ⟪h₀, Q h₀⟫_ℂ =
            star v ⬝ᵥ (kronToMatrix m N (ampMap m clmToHerMat a) *ᵥ v) := by
          rw [hquad_eq m a v]
          simp_rw [← hξ_apply]
          simp [Q, sum_apply, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        rw [← hinner_eq, hsymm]
        exact Complex.nonneg_iff.mpr ⟨by simpa using hpos.2, him0.symm⟩
  let Φ : V →ₗ[ℝ] HerMat N := clmToHerMat.comp ι
  refine ⟨Φ, ?_, hclm_inj.comp hι.1, fun m ↦ ?_⟩
  · change clmToHerMat (ι C.unit) = 1
    rw [show ι C.unit = 1 from hunit, hclm_unit]
  · ext z
    simp only [PointedCone.mem_comap, Φ]
    have hamp : ampMap m (clmToHerMat.comp ι) z = ampMap m clmToHerMat (ampMap m ι z) := by
      induction z using TensorProduct.inductionOn with
      | tmul M v => rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    change ampMap m (clmToHerMat.comp ι) z ∈ (herMatOperatorSystem N).cone m ↔ _
    rw [hamp, hclm_cone m (ampMap m ι z), ← PointedCone.mem_comap (f := ampMap m ι), hι.2 m]

/-- Every operator system admitting a unital complete order embedding into a unital `C^*`-algebra
`A` with `FiniteDimensional ℝ (selfAdjoint A)` also admits a unital complete order embedding into
`herMatOperatorSystem N` for some `N : ℕ` (used in Section 3.6, lines 847–853). -/
theorem exists_embed_herMat_of_embed_finiteDim_cstarAlgebra
    {V : Type u} [AddCommGroup V] [Module ℝ V] (C : OperatorSystem V)
    (A : Type v) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℝ (selfAdjoint A)]
    (ι : V →ₗ[ℝ] selfAdjoint A) (hunit : C.IsUnital (cstarOpSys A) ι)
    (hι : C.IsCompleteOrderEmbedding (cstarOpSys A) ι) :
    ∃ (N : ℕ) (Φ : V →ₗ[ℝ] HerMat N),
      C.IsUnital (herMatOperatorSystem N) Φ ∧
        C.IsCompleteOrderEmbedding (herMatOperatorSystem N) Φ := by
  obtain ⟨H, _, _, _, _, π, hπ⟩ :=
    exists_faithful_rep_finiteDimensional_of_finiteDimensional_cstarAlgebra A
  obtain ⟨hπ_unit, hπ_emb⟩ := cstarOpSys_isUnital_and_isCompleteOrderEmbedding_of_injective π hπ
  let ι' : V →ₗ[ℝ] selfAdjoint (H →L[ℂ] H) := (selfAdjointStarAlgHomMap π).comp ι
  have hunit' : C.IsUnital (boundedOperatorsOpSys H) ι' := by
    change selfAdjointStarAlgHomMap π (ι C.unit) = 1
    rw [hunit]; exact hπ_unit
  have hι' : C.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) ι' := by
    refine ⟨hπ_emb.1.comp hι.1, fun m ↦ ?_⟩
    rw [boundedOperatorsOpSys_cone_eq_cstarOpSys_cone H m]
    ext z
    simp only [PointedCone.mem_comap, ι']
    have hamp : ampMap m ((selfAdjointStarAlgHomMap π).comp ι) z =
        ampMap m (selfAdjointStarAlgHomMap π) (ampMap m ι z) := by
      induction z using TensorProduct.inductionOn with
      | tmul M v => rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    change ampMap m ((selfAdjointStarAlgHomMap π).comp ι) z ∈ (cstarOpSys (H →L[ℂ] H)).cone m ↔ _
    rw [hamp, ← PointedCone.mem_comap (f := ampMap m (selfAdjointStarAlgHomMap π)), hπ_emb.2 m,
      ← PointedCone.mem_comap (f := ampMap m ι), hι.2 m]
  obtain ⟨Φ, hΦ_unit, hΦ_emb⟩ := exists_embed_herMat_of_embed_boundedOperators_finiteDim C H ι'
    hunit' hι'
  exact ⟨Module.finrank ℂ H, Φ, hΦ_unit, hΦ_emb⟩

end SeparableOrTracialEmbedDuality

end Papers.arxiv_2608_16395
