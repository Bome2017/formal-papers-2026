module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23669.ConvexReformulation

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Unconditional Finite-Dimensional Strong Duality for Corollary 1

This module formalizes **Sharp Repair A** for Corollary 1 of *Strategically Robust Aggregative
Games*
(`arXiv:2604.23669v1`): in any finite-dimensional real normed space $E$,
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ unconditionally equals the infimum (`sInf`)
of `corollary1DualObjective` over $v, z_k \in E^*$ and $\tau_k \ge 0$, without requiring Slater's
constraint qualification (though the infimum need not be attained when Slater's condition fails;
see `corollary1_not_attained_without_slater`).

## Main declarations

- `augmentedCost_eq_sInf_corollary1DualObjective`: unconditional finite-dimensional strong `sInf`
  duality for Corollary 1.

## Source correspondence

- `chapters/2_theory.tex`,
  `\label{eq:equivalent_game1:computational}` (Corollary 1, lines 186–210).

## Formalization Notes

See `README.md#formalization-notes` and `ConvexReformulation.lean`
(`corollary1_not_attained_without_slater`): Corollary 1 states `\min` without a constraint
qualification; this module proves that replacing `\min` by `\inf` (`sInf`) holds unconditionally in
finite dimensions.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2604_23669

section Helpers

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, ((g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma ereal_le_coe_of_forall_pos {x : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((c + ε : ℝ) : EReal)) : x ≤ (c : EReal) := by
  induction x with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top (c + 1) (top_le_iff.1 (h 1 zero_lt_one)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (h ε hε)

private lemma convex_dense_eq_univ_of_finiteDimensional {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hS_conv : Convex ℝ S) (hS_dense : closure S = Set.univ) : S = Set.univ := by
  classical
  ext u
  refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
  let b := Module.finBasis ℝ V
  have hcoord (j : Fin (Module.finrank ℝ V)) : Continuous (fun v : V ↦ b.repr v j) :=
    (b.coord j).continuous_of_finiteDimensional
  have hstep : ∀ s : Finset (Fin (Module.finrank ℝ V)),
      ∀ (w : V) {ε : ℝ}, 0 < ε →
        ∃ y ∈ S, dist y w < ε ∧ ∀ j ∈ s, b.repr y j = b.repr w j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w ε hε
      have hw : w ∈ closure S := hS_dense.symm ▸ Set.mem_univ w
      obtain ⟨y, hyS, hy⟩ := Metric.mem_closure_iff.1 hw ε hε
      exact ⟨y, hyS, dist_comm w y ▸ hy, fun _ hj ↦ (Finset.notMem_empty _ hj).elim⟩
    | @insert j₀ s hj₀ ih =>
      intro w ε hε
      have hb_pos : 0 < ‖b j₀‖ := norm_pos_iff.2 (b.ne_zero j₀)
      let δ : ℝ := (ε / 4) / ‖b j₀‖
      have hδ_pos : 0 < δ := div_pos (by linarith) hb_pos
      obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ :=
        Metric.continuousAt_iff.1 ((hcoord j₀).continuousAt (x := w - δ • b j₀)) (δ / 2)
          (half_pos hδ_pos)
      obtain ⟨η₂, hη₂_pos, hη₂_ball⟩ :=
        Metric.continuousAt_iff.1 ((hcoord j₀).continuousAt (x := w + δ • b j₀)) (δ / 2)
          (half_pos hδ_pos)
      let η : ℝ := min (ε / 4) (min η₁ η₂)
      have hη_pos : 0 < η := lt_min (by linarith) (lt_min hη₁_pos hη₂_pos)
      obtain ⟨y₁, hy₁S, hy₁_dist, hy₁_eq⟩ := ih (w - δ • b j₀) hη_pos
      obtain ⟨y₂, hy₂S, hy₂_dist, hy₂_eq⟩ := ih (w + δ • b j₀) hη_pos
      have hrep₁ : b.repr (w - δ • b j₀) j₀ = b.repr w j₀ - δ := by
        simp [map_sub, map_smul, b.repr_self]
      have hrep₂ : b.repr (w + δ • b j₀) j₀ = b.repr w j₀ + δ := by
        simp [map_add, map_smul, b.repr_self]
      have hd₁ : |b.repr y₁ j₀ - (b.repr w j₀ - δ)| < δ / 2 := by
        rw [← hrep₁, ← Real.dist_eq]
        exact hη₁_ball (hy₁_dist.trans_le (min_le_of_right_le (min_le_left _ _)))
      have hd₂ : |b.repr y₂ j₀ - (b.repr w j₀ + δ)| < δ / 2 := by
        rw [← hrep₂, ← Real.dist_eq]
        exact hη₂_ball (hy₂_dist.trans_le (min_le_of_right_le (min_le_right _ _)))
      have hy₁_lt : b.repr y₁ j₀ < b.repr w j₀ := by linarith [(abs_lt.1 hd₁).2]
      have hy₂_gt : b.repr w j₀ < b.repr y₂ j₀ := by linarith [(abs_lt.1 hd₂).1]
      have hden_pos : 0 < b.repr y₂ j₀ - b.repr y₁ j₀ := sub_pos.2 (hy₁_lt.trans hy₂_gt)
      let t : ℝ := (b.repr w j₀ - b.repr y₁ j₀) / (b.repr y₂ j₀ - b.repr y₁ j₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hy₁_lt.le) hden_pos.le
      have ht1 : t ≤ 1 := (div_le_one hden_pos).2 (sub_le_sub_right hy₂_gt.le _)
      have h1t0 : 0 ≤ 1 - t := sub_nonneg.2 ht1
      let y : V := (1 - t) • y₁ + t • y₂
      have hyS : y ∈ S := hS_conv hy₁S hy₂S h1t0 ht0 (sub_add_cancel 1 t)
      have hdist_bnd (v : V) (s_sign : V) (hs : dist s_sign w = ε / 4)
          (hv : dist v s_sign < η) : dist v w < ε := by
        calc dist v w ≤ dist v s_sign + dist s_sign w := dist_triangle _ _ _
          _ < ε := by linarith [hv, hs, min_le_left (ε / 4) (min η₁ η₂)]
      have hs_minus : dist (w - δ • b j₀) w = ε / 4 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
        exact div_mul_cancel₀ _ hb_pos.ne'
      have hs_plus : dist (w + δ • b j₀) w = ε / 4 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
        exact div_mul_cancel₀ _ hb_pos.ne'
      have hy_dist : dist y w < ε := by
        rw [dist_eq_norm, show y - w = (1 - t) • (y₁ - w) + t • (y₂ - w) by
          dsimp [y]
          calc (1 - t) • y₁ + t • y₂ - w
              = (1 - t) • y₁ + t • y₂ - ((1 - t) + t) • w := by rw [sub_add_cancel, one_smul]
            _ = (1 - t) • (y₁ - w) + t • (y₂ - w) := by
              rw [add_smul, smul_sub, smul_sub]; abel]
        calc ‖(1 - t) • (y₁ - w) + t • (y₂ - w)‖
            ≤ ‖(1 - t) • (y₁ - w)‖ + ‖t • (y₂ - w)‖ := norm_add_le _ _
          _ = (1 - t) * dist y₁ w + t * dist y₂ w := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t0, Real.norm_of_nonneg ht0,
                dist_eq_norm, dist_eq_norm]
          _ < (1 - t) * ε + t * ε := by
              rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
              · rw [← ht0']; simp [hdist_bnd y₁ (w - δ • b j₀) hs_minus hy₁_dist]
              · have h1 := mul_le_mul_of_nonneg_left
                  (hdist_bnd y₁ (w - δ • b j₀) hs_minus hy₁_dist).le h1t0
                have h2 := mul_lt_mul_of_pos_left
                  (hdist_bnd y₂ (w + δ • b j₀) hs_plus hy₂_dist) ht_pos
                linarith
          _ = ε := by ring
      refine ⟨y, hyS, hy_dist, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · simp only [y, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, t]
        field_simp [hden_pos.ne']; ring
      · have hj_ne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjs)
        have heq₁ : b.repr y₁ j = b.repr w j := by
          rw [hy₁_eq j hjs, map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply, ite_eq_right hj_ne.symm,
            mul_zero, sub_zero]
        have heq₂ : b.repr y₂ j = b.repr w j := by
          rw [hy₂_eq j hjs, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply, ite_eq_right hj_ne.symm,
            mul_zero, add_zero]
        simp only [y, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, heq₁, heq₂]
        ring
  obtain ⟨y, hyS, -, hy_rep⟩ := hstep Finset.univ u zero_lt_one
  have hyu : y = u := b.repr.injective (Finsupp.ext fun j ↦ hy_rep j (Finset.mem_univ j))
  exact hyu ▸ hyS

private lemma finrank_linearMap_real (W : Type*)
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    Module.finrank ℝ (W →ₗ[ℝ] ℝ) = Module.finrank ℝ W := by
  let b := Module.finBasis ℝ W
  let eW : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W :=
    ({ toFun := fun f i ↦ f (b i)
       invFun := b.constr ℝ
       left_inv := fun f ↦ b.ext fun i ↦ by simp
       right_inv := fun c ↦ funext fun i ↦ by simp
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
        (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ)).trans b.equivFun.symm
  exact eW.finrank_eq

private lemma inclusionInDoubleDual_surjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  let e : StrongDual ℝ E ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := fun f ↦ ⟨f, f.continuous_of_finiteDimensional⟩
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h1 : Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E := by
    rw [e.finrank_eq, finrank_linearMap_real E]
  have : FiniteDimensional ℝ (StrongDual ℝ E) := e.symm.finiteDimensional
  let e₂ : StrongDual ℝ (StrongDual ℝ E) ≃ₗ[ℝ] ((StrongDual ℝ E) →ₗ[ℝ] ℝ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := fun f ↦ ⟨f, f.continuous_of_finiteDimensional⟩
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ E)) = Module.finrank ℝ E := by
    rw [e₂.finrank_eq, finrank_linearMap_real (StrongDual ℝ E), h1]
  have hinj : Function.Injective (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap :=
    fun _ _ h ↦ (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective
      (ContinuousLinearMap.ext fun u ↦ congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ E) ↦ ψ u) h)
  change Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).1 hinj

end Helpers

section SharpRepairA

variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def perspSumInf (f : Fin K → E → EReal) (u : StrongDual ℝ E) : EReal :=
  sInf {val : EReal | ∃ (τ : Fin K → ℝ) (z : Fin K → StrongDual ℝ E),
    (∀ k, 0 ≤ τ k) ∧ (∑ k : Fin K, z k = u) ∧
      val = ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)}

private lemma le_perspSumInf_of_mem (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    {σ₀ : E} (hσ₀ : σ₀ ∈ convexConstraintAggregateSpace f) (u : StrongDual ℝ E) :
    (u σ₀ : EReal) ≤ perspSumInf f u := by
  refine le_sInf ?_
  rintro val ⟨τ, z, hτ, hz, rfl⟩
  calc (u σ₀ : EReal) = ((∑ k : Fin K, z k σ₀ : ℝ) : EReal) := by
        simp [← hz]
    _ = ∑ k : Fin K, (z k σ₀ : EReal) := ereal_coe_finset_sum Finset.univ _
    _ ≤ ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k) :=
        ereal_sum_le_sum Finset.univ fun k _ ↦
          apply_le_perspectiveConjugateEReal (hf_bot k) (hf_conv k) (hf_lsc k)
            (mem_convexConstraintAggregateSpace_iff.1 hσ₀ k) (hτ k) (z k)

private lemma perspSumInf_zero_le (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hf_top : ∀ k, ∃ σ₀, f k σ₀ ≠ ⊤) :
    perspSumInf f 0 ≤ 0 := by
  have hz (k : Fin K) : perspectiveConjugateEReal (f k) 0 0 = 0 := by
    obtain ⟨σ₀, hσ₀⟩ := hf_top k
    exact perspectiveConjugateEReal_zero_zero
      (TauCeti.isProper_iff.2 ⟨hf_bot k, σ₀, hσ₀⟩) (hf_conv k) (hf_lsc k)
  exact sInf_le ⟨0, 0, fun _ ↦ le_rfl, by simp, by simp [hz]⟩

private lemma perspSumInf_smul_lt_top_of_pos (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hf_top : ∀ k, ∃ σ₀, f k σ₀ ≠ ⊤)
    {u : StrongDual ℝ E} (hu : perspSumInf f u ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    perspSumInf f (t • u) ≠ ⊤ := by
  have hlt : perspSumInf f u < ⊤ := lt_top_iff_ne_top.2 hu
  obtain ⟨val, ⟨τ, z, hτ, hz, rfl⟩, hval_lt⟩ := sInf_lt_iff.1 hlt
  have hS_bot : (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) ≠ ⊥ :=
    ereal_sum_ne_bot Finset.univ fun k _ ↦ by
      obtain ⟨σ₀, hσ₀⟩ := hf_top k
      exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_iff.2 ⟨hf_bot k, σ₀, hσ₀⟩)
        (hf_conv k) (hf_lsc k) _ _
  have hmem : (t : EReal) * (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) ∈
      {v : EReal | ∃ (τ' : Fin K → ℝ) (z' : Fin K → StrongDual ℝ E),
        (∀ k, 0 ≤ τ' k) ∧ (∑ k : Fin K, z' k = t • u) ∧
          v = ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ' k) (z' k)} := by
    refine ⟨fun k ↦ t * τ k, fun k ↦ t • z k, fun k ↦ mul_nonneg ht.le (hτ k),
      by rw [← Finset.smul_sum, hz], ?_⟩
    have hterm (k : Fin K) : perspectiveConjugateEReal (f k) (t * τ k) (t • z k) =
        (t : EReal) * perspectiveConjugateEReal (f k) (τ k) (z k) :=
      perspectiveConjugateEReal_smul_of_pos (f k) ht _ _
    simp_rw [hterm]
    clear hterm
    have hmul_add (A B : EReal) (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
        (t : EReal) * (A + B) = (t : EReal) * A + (t : EReal) * B := by
      induction A with
      | bot => exact False.elim (hA rfl)
      | top =>
        induction B with
        | bot => exact False.elim (hB rfl)
        | top =>
          rw [EReal.top_add_of_ne_bot top_ne_bot, EReal.coe_mul_top_of_pos ht,
            EReal.top_add_of_ne_bot top_ne_bot]
        | coe r₂ =>
          rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos ht,
            ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      | coe r₁ =>
        induction B with
        | bot => exact False.elim (hB rfl)
        | top =>
          rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos ht,
            ← EReal.coe_mul, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        | coe r₂ =>
          simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      have hne_bot₁ : perspectiveConjugateEReal (f k) (τ k) (z k) ≠ ⊥ := by
        obtain ⟨σ₀, hσ₀⟩ := hf_top k
        exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_iff.2 ⟨hf_bot k, σ₀, hσ₀⟩)
          (hf_conv k) (hf_lsc k) _ _
      have hne_bot₂ : (∑ j ∈ s, perspectiveConjugateEReal (f j) (τ j) (z j)) ≠ ⊥ :=
        ereal_sum_ne_bot s fun j _ ↦ by
          obtain ⟨σ₀, hσ₀⟩ := hf_top j
          exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_iff.2 ⟨hf_bot j, σ₀, hσ₀⟩)
            (hf_conv j) (hf_lsc j) _ _
      exact hmul_add _ _ hne_bot₁ hne_bot₂
  have hle := sInf_le hmem
  have hS_eq :
      ((∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)).toReal : EReal) =
        ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k) :=
    EReal.coe_toReal hval_lt.ne hS_bot
  have htop_prod :
      (t : EReal) * (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) < ⊤ := by
    rw [← hS_eq, ← EReal.coe_mul]
    exact EReal.coe_lt_top _
  exact (hle.trans_lt htop_prod).ne

private lemma convex_epigraph_perspSumInf (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hf_top : ∀ k, ∃ σ₀, f k σ₀ ≠ ⊤) :
    Convex ℝ {q : StrongDual ℝ E × ℝ | perspSumInf f q.1 ≤ q.2} := by
  rintro ⟨u₁, r₁⟩ hr₁ ⟨u₂, r₂⟩ hr₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hr₁ hr₂ ⊢
  refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
  have h1 : perspSumInf f u₁ < ((r₁ + ε : ℝ) : EReal) :=
    hr₁.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have h2 : perspSumInf f u₂ < ((r₂ + ε : ℝ) : EReal) :=
    hr₂.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  obtain ⟨v₁, ⟨τ₁, z₁, hτ₁, hz₁, rfl⟩, hv₁⟩ := sInf_lt_iff.1 h1
  obtain ⟨v₂, ⟨τ₂, z₂, hτ₂, hz₂, rfl⟩, hv₂⟩ := sInf_lt_iff.1 h2
  have hne_bot (k : Fin K) (τk : ℝ) (zk : StrongDual ℝ E) :
      perspectiveConjugateEReal (f k) τk zk ≠ ⊥ := by
    obtain ⟨σ₀, hσ₀⟩ := hf_top k
    exact perspectiveConjugateEReal_ne_bot (TauCeti.isProper_iff.2 ⟨hf_bot k, σ₀, hσ₀⟩)
      (hf_conv k) (hf_lsc k) τk zk
  have hne_top₁ (k : Fin K) : perspectiveConjugateEReal (f k) (τ₁ k) (z₁ k) ≠ ⊤ := by
    intro htop
    have hsum_top : (∑ j : Fin K, perspectiveConjugateEReal (f j) (τ₁ j) (z₁ j)) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), htop]
      exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun j _ ↦ hne_bot j _ _)
    exact not_top_lt (hv₁.trans_eq' hsum_top)
  have hne_top₂ (k : Fin K) : perspectiveConjugateEReal (f k) (τ₂ k) (z₂ k) ≠ ⊤ := by
    intro htop
    have hsum_top : (∑ j : Fin K, perspectiveConjugateEReal (f j) (τ₂ j) (z₂ j)) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), htop]
      exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun j _ ↦ hne_bot j _ _)
    exact not_top_lt (hv₂.trans_eq' hsum_top)
  let s₁ : Fin K → ℝ := fun k ↦ (perspectiveConjugateEReal (f k) (τ₁ k) (z₁ k)).toReal
  let s₂ : Fin K → ℝ := fun k ↦ (perspectiveConjugateEReal (f k) (τ₂ k) (z₂ k)).toReal
  have hs₁_eq (k : Fin K) :
      ((s₁ k : ℝ) : EReal) = perspectiveConjugateEReal (f k) (τ₁ k) (z₁ k) :=
    EReal.coe_toReal (hne_top₁ k) (hne_bot k _ _)
  have hs₂_eq (k : Fin K) :
      ((s₂ k : ℝ) : EReal) = perspectiveConjugateEReal (f k) (τ₂ k) (z₂ k) :=
    EReal.coe_toReal (hne_top₂ k) (hne_bot k _ _)
  have hcomb (k : Fin K) :
      perspectiveConjugateEReal (f k) (a * τ₁ k + b * τ₂ k) (a • z₁ k + b • z₂ k) ≤
        ((a * s₁ k + b * s₂ k : ℝ) : EReal) := by
    have hk := convex_epigraph_perspectiveConjugateEReal (hf_bot k) (hf_conv k) (hf_lsc k)
      (hf_top k) (x := ((τ₁ k, z₁ k), s₁ k)) (hs₁_eq k).symm.le
      (y := ((τ₂ k, z₂ k), s₂ k)) (hs₂_eq k).symm.le ha hb hab
    simpa [smul_eq_mul] using hk
  have hmem :
      (∑ k : Fin K, perspectiveConjugateEReal (f k) (a * τ₁ k + b * τ₂ k) (a • z₁ k + b • z₂ k)) ∈
        {val : EReal | ∃ (τ : Fin K → ℝ) (z : Fin K → StrongDual ℝ E),
          (∀ k, 0 ≤ τ k) ∧ (∑ k : Fin K, z k = a • u₁ + b • u₂) ∧
            val = ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)} :=
    ⟨fun k ↦ a * τ₁ k + b * τ₂ k, fun k ↦ a • z₁ k + b • z₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (hτ₁ k)) (mul_nonneg hb (hτ₂ k)),
      by simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hz₁, hz₂], rfl⟩
  have hsum_le :
      (∑ k : Fin K, perspectiveConjugateEReal (f k) (a * τ₁ k + b * τ₂ k) (a • z₁ k + b • z₂ k)) ≤
        ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
    refine (ereal_sum_le_sum Finset.univ fun k _ ↦ hcomb k).trans ?_
    rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff]
    have hs1_sum : ∑ k : Fin K, s₁ k < r₁ + ε := by
      rw [← EReal.coe_lt_coe_iff, ereal_coe_finset_sum]
      simpa only [hs₁_eq] using hv₁
    have hs2_sum : ∑ k : Fin K, s₂ k < r₂ + ε := by
      rw [← EReal.coe_lt_coe_iff, ereal_coe_finset_sum]
      simpa only [hs₂_eq] using hv₂
    calc ∑ k : Fin K, (a * s₁ k + b * s₂ k)
        = a * (∑ k : Fin K, s₁ k) + b * (∑ k : Fin K, s₂ k) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * (r₁ + ε) + b * (r₂ + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hs1_sum.le ha)
            (mul_le_mul_of_nonneg_left hs2_sum.le hb)
      _ = a * r₁ + b * r₂ + ε := by
          calc a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + (a + b) * ε := by ring
            _ = a * r₁ + b * r₂ + ε := by rw [hab, one_mul]
  exact (sInf_le hmem).trans hsum_le

private lemma fenchelConjugate_perspSumInf_eq_erealIndicator (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_ne : (convexConstraintAggregateSpace f).Nonempty) (σ_hat : E) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (perspSumInf f) σ_hat =
      TauCeti.erealIndicator (convexConstraintAggregateSpace f) σ_hat := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hXσ_ne
  have hf_top (k : Fin K) : ∃ s, f k s ≠ ⊤ :=
    ⟨σ₀, ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_convexConstraintAggregateSpace_iff.1 hσ₀ k)⟩
  by_cases hmem : σ_hat ∈ convexConstraintAggregateSpace f
  · rw [TauCeti.erealIndicator_of_mem hmem]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun u ↦ ?_) ?_
    · rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]
      have hle := le_perspSumInf_of_mem f hf_bot hf_conv hf_lsc hmem u
      induction hpu : perspSumInf f u with
      | bot => exact False.elim (EReal.coe_ne_bot (u σ_hat) (le_bot_iff.1 (hpu ▸ hle)))
      | top => rw [EReal.sub_top]; exact bot_le
      | coe r =>
        rw [hpu, EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
        (perspSumInf f) (0 : StrongDual ℝ E) σ_hat
      have h0_eq : perspSumInf f 0 = 0 := le_antisymm
        (perspSumInf_zero_le f hf_bot hf_conv hf_lsc hf_top)
        (by simpa using le_perspSumInf_of_mem f hf_bot hf_conv hf_lsc hσ₀ 0)
      simpa [h0_eq] using h0
  · rw [TauCeti.erealIndicator_of_notMem hmem]
    simp only [mem_convexConstraintAggregateSpace_iff, not_forall, not_le] at hmem
    obtain ⟨k₀, hk₀⟩ := hmem
    have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (B := TauCeti.strongDualPairing (E := E))
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ TauCeti.strongDualPairing_apply _ ℓ⟩)
      (hf_conv k₀) (hf_lsc k₀) (hf_bot k₀)
    have hpos : (0 : EReal) <
        TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
          (TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k₀)) σ_hat := by
      rw [hbiconj]; exact hk₀
    rw [TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hpos
    obtain ⟨w₀, hw₀⟩ := hpos
    rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply] at hw₀
    have hw₀_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k₀) w₀ ≠ ⊤ := by
      intro htop
      rw [htop, EReal.sub_top] at hw₀
      exact not_lt_bot hw₀
    have hw₀_bot : TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k₀) w₀ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot _ (hf_top k₀).choose_spec w₀
    let c : ℝ := (TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k₀) w₀).toReal
    have hc_eq : (c : EReal) = TauCeti.fenchelConjugate TauCeti.strongDualPairing (f k₀) w₀ :=
      EReal.coe_toReal hw₀_top hw₀_bot
    rw [← hc_eq, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hw₀
    have hδ : 0 < w₀ σ_hat - c := hw₀
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun M _ ↦ ?_)
    let t : ℝ := (max M 0 + 1) / (w₀ σ_hat - c)
    have ht : 0 < t := div_pos (by linarith [le_max_right M 0]) hδ
    let τ : Fin K → ℝ := Function.update (fun _ ↦ 0) k₀ t
    let z : Fin K → StrongDual ℝ E := Function.update (fun _ ↦ 0) k₀ (t • w₀)
    have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ by
      by_cases hk : k = k₀ <;> simp [τ, hk, ht.le]
    have hz_sum : ∑ k : Fin K, z k = t • w₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have hrest : ∑ k ∈ Finset.univ.erase k₀, z k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [z, Finset.ne_of_mem_erase hk]
      simp [z, hrest]
    have hpersp_sum : ∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k) =
        ((t * c : ℝ) : EReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have hrest : ∑ k ∈ Finset.univ.erase k₀, perspectiveConjugateEReal (f k) (τ k) (z k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_ne : k ≠ k₀ := Finset.ne_of_mem_erase hk
          obtain ⟨σk, hσk⟩ := hf_top k
          simp [τ, z, hk_ne, perspectiveConjugateEReal_zero_zero
            (TauCeti.isProper_iff.2 ⟨hf_bot k, σk, hσk⟩) (hf_conv k) (hf_lsc k)]
      rw [hrest, add_zero]
      simp only [τ, z, Function.update_self, perspectiveConjugateEReal_of_pos (f k₀) ht,
        inv_smul_smul₀ ht.ne', ← hc_eq, ← EReal.coe_mul]
    have hle_p : perspSumInf f (t • w₀) ≤ ((t * c : ℝ) : EReal) :=
      sInf_le ⟨τ, z, hτ_nn, hz_sum, hpersp_sum.symm⟩
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
      (perspSumInf f) (t • w₀) σ_hat
    have hbound : ((M : ℝ) : EReal) ≤
        TauCeti.strongDualPairing.flip (t • w₀) σ_hat - perspSumInf f (t • w₀) := by
      refine (EReal.coe_le_coe_iff.2 ?_).trans
        (EReal.sub_le_sub (le_refl ((TauCeti.strongDualPairing.flip (t • w₀) σ_hat : ℝ) : EReal))
          hle_p)
      · rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, smul_apply, smul_eq_mul]
        have hm : t * (w₀ σ_hat - c) = max M 0 + 1 := by
          dsimp only [t]; exact div_mul_cancel₀ _ hδ.ne'
        linarith [le_max_left M 0]
    exact hbound.trans hsub

private lemma closure_dom_perspSumInf_eq_univ [FiniteDimensional ℝ E]
    (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_comp : IsCompact (convexConstraintAggregateSpace f))
    (hXσ_ne : (convexConstraintAggregateSpace f).Nonempty) :
    closure {u : StrongDual ℝ E | perspSumInf f u ≠ ⊤} = Set.univ := by
  obtain ⟨σ₀, hσ₀⟩ := hXσ_ne
  have hf_top (k : Fin K) : ∃ s, f k s ≠ ⊤ :=
    ⟨σ₀, ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_convexConstraintAggregateSpace_iff.1 hσ₀ k)⟩
  let D : Set (StrongDual ℝ E) := {u : StrongDual ℝ E | perspSumInf f u ≠ ⊤}
  have hD_conv : Convex ℝ D :=
    TauCeti.convex_setOf_ne_top
      (convex_epigraph_perspSumInf f hf_bot hf_conv hf_lsc hf_top)
  have h0D : (0 : StrongDual ℝ E) ∈ D := by
    change perspSumInf f 0 ≠ ⊤
    exact (lt_of_le_of_lt (perspSumInf_zero_le f hf_bot hf_conv hf_lsc hf_top)
      (EReal.coe_lt_top 0)).ne
  ext u₀
  refine ⟨fun _ ↦ Set.mem_univ u₀, fun _ ↦ ?_⟩
  by_contra hu₀
  obtain ⟨Φ, α, hΦ_cl, hΦ_u₀⟩ :=
    geometric_hahn_banach_closed_point hD_conv.closure isClosed_closure hu₀
  obtain ⟨d, hd⟩ := inclusionInDoubleDual_surjective (E := E) Φ
  have hd_apply (u : StrongDual ℝ E) : Φ u = u d :=
    congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ E) ↦ ψ u) hd.symm
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0_lt := hΦ_cl 0 (subset_closure h0D)
    rw [hd_apply 0, zero_apply] at h0_lt
    rw [hd_apply u₀, hd0, map_zero] at hΦ_u₀
    linarith
  have hud_nonpos (u : StrongDual ℝ E) (hu : u ∈ D) : u d ≤ 0 := by
    by_contra! hud_pos
    let t : ℝ := (max α 0 + 1) / u d
    have ht_pos : 0 < t := div_pos (by linarith [le_max_right α 0]) hud_pos
    have htu : t • u ∈ D :=
      perspSumInf_smul_lt_top_of_pos f hf_bot hf_conv hf_lsc hf_top hu ht_pos
    have hlt := hΦ_cl (t • u) (subset_closure htu)
    rw [hd_apply (t • u), smul_apply, smul_eq_mul,
      show t * u d = max α 0 + 1 by dsimp only [t]; exact div_mul_cancel₀ _ hud_pos.ne'] at hlt
    linarith [le_max_left α 0]
  have hray (t : ℝ) (ht : 0 ≤ t) : σ₀ + t • d ∈ convexConstraintAggregateSpace f := by
    have hconj_le :
        TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (perspSumInf f) (σ₀ + t • d) ≤
          0 := by
      refine TauCeti.fenchelConjugate_le _ fun u ↦ ?_
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_add, map_smul, smul_eq_mul]
      by_cases hu : u ∈ D
      · have hle₀ := le_perspSumInf_of_mem f hf_bot hf_conv hf_lsc hσ₀ u
        have hle_d : t * u d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hud_nonpos u hu)
        induction hpu : perspSumInf f u with
        | bot => exact False.elim (EReal.coe_ne_bot (u σ₀) (le_bot_iff.1 (hpu ▸ hle₀)))
        | top => exact False.elim (hu hpu)
        | coe r =>
          rw [hpu, EReal.coe_le_coe_iff] at hle₀
          rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          linarith
      · have htop : perspSumInf f u = ⊤ := not_not.1 hu
        rw [htop, EReal.sub_top]; exact bot_le
    rw [fenchelConjugate_perspSumInf_eq_erealIndicator f hf_bot hf_conv hf_lsc ⟨σ₀, hσ₀⟩]
      at hconj_le
    by_contra hnot
    rw [TauCeti.erealIndicator_of_notMem hnot] at hconj_le
    exact EReal.coe_ne_top 0 (top_le_iff.1 hconj_le)
  obtain ⟨R, hR⟩ := hXσ_comp.isBounded.subset_closedBall σ₀
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
  let T : ℝ := (max R 0 + 1) / ‖d‖
  have hT_nonneg : 0 ≤ T := div_nonneg (by linarith [le_max_right R 0]) hd_norm.le
  have hmem := hR (hray T hT_nonneg)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hT_nonneg,
    show T * ‖d‖ = max R 0 + 1 by dsimp only [T]; exact div_mul_cancel₀ _ hd_norm.ne'] at hmem
  linarith [le_max_left R 0]

private lemma fenchelConjugate_erealIndicator_eq_perspSumInf [FiniteDimensional ℝ E]
    (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_comp : IsCompact (convexConstraintAggregateSpace f))
    (hXσ_ne : (convexConstraintAggregateSpace f).Nonempty) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (TauCeti.erealIndicator (convexConstraintAggregateSpace f)) = perspSumInf f := by
  obtain ⟨σ₀, hσ₀⟩ := hXσ_ne
  have hf_top (k : Fin K) : ∃ s, f k s ≠ ⊤ :=
    ⟨σ₀, ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_convexConstraintAggregateSpace_iff.1 hσ₀ k)⟩
  let e : StrongDual ℝ E ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := fun f ↦ ⟨f, f.continuous_of_finiteDimensional⟩
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℝ (StrongDual ℝ E) := e.symm.finiteDimensional
  have hconv : Convex ℝ {q : StrongDual ℝ E × ℝ | perspSumInf f q.1 ≤ q.2} :=
    convex_epigraph_perspSumInf f hf_bot hf_conv hf_lsc hf_top
  have hbot (u : StrongDual ℝ E) : perspSumInf f u ≠ ⊥ := fun hb ↦
    EReal.coe_ne_bot (u σ₀)
      (le_bot_iff.1 (hb ▸ le_perspSumInf_of_mem f hf_bot hf_conv hf_lsc hσ₀ u))
  have hdom : {u : StrongDual ℝ E | perspSumInf f u ≠ ⊤} = Set.univ :=
    convex_dense_eq_univ_of_finiteDimensional (TauCeti.convex_setOf_ne_top hconv)
      (closure_dom_perspSumInf_eq_univ f hf_bot hf_conv hf_lsc hXσ_comp ⟨σ₀, hσ₀⟩)
  have hconv_real : ConvexOn ℝ Set.univ (fun u : StrongDual ℝ E ↦ (perspSumInf f u).toReal) :=
    hdom ▸ TauCeti.convexOn_toReal hconv hbot
  have hcont_real : Continuous (fun u : StrongDual ℝ E ↦ (perspSumInf f u).toReal) :=
    continuousOn_univ.1 (hconv_real.continuousOn isOpen_univ)
  have hlsc : LowerSemicontinuous (perspSumInf f) := by
    have heq : perspSumInf f = fun u ↦ ((perspSumInf f u).toReal : EReal) := by
      ext u
      have hut : perspSumInf f u ≠ ⊤ := by
        have hu : u ∈ ({w : StrongDual ℝ E | perspSumInf f w ≠ ⊤} : Set _) := hdom ▸ Set.mem_univ u
        exact hu
      exact (EReal.coe_toReal hut (hbot u)).symm
    rw [heq]
    exact (continuous_coe_real_ereal.comp hcont_real).lowerSemicontinuous
  have hB : ∀ ℓ : StrongDual ℝ E →L[ℝ] ℝ,
      ∃ x : E, ∀ u : StrongDual ℝ E, TauCeti.strongDualPairing.flip u x = ℓ u := fun ℓ ↦ by
    obtain ⟨x, hx⟩ := inclusionInDoubleDual_surjective (E := E) ℓ
    exact ⟨x, fun u ↦ by
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]
      exact congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ E) ↦ ψ u) hx⟩
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hconv hlsc hbot
  have hind : TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (perspSumInf f) =
      TauCeti.erealIndicator (convexConstraintAggregateSpace f) :=
    funext (fenchelConjugate_perspSumInf_eq_erealIndicator f hf_bot hf_conv hf_lsc ⟨σ₀, hσ₀⟩)
  simpa [hind, LinearMap.flip_flip] using hbiconj

/-- **Sharp Repair A for Corollary 1**: in any finite-dimensional real normed space $E$,
$\tilde{J}_\varepsilon^i((x^i, \lambda^i), \sigma)$ unconditionally equals the infimum of
`corollary1DualObjective` over $v, z_k \in E^*$ and $\tau_k \ge 0$, even when Slater's condition
fails (in which case the infimum need not be attained). -/
theorem augmentedCost_eq_sInf_corollary1DualObjective {N : ℕ}
    [FiniteDimensional ℝ E] (G : AggregativeGame N E) (f : Fin K → E → EReal)
    (hf_bot : ∀ k σ', f k σ' ≠ ⊥)
    (hf_conv : ∀ k, Convex ℝ {q : E × ℝ | f k q.1 ≤ q.2})
    (hf_lsc : ∀ k, LowerSemicontinuous (f k))
    (hXσ_comp : IsCompact (convexConstraintAggregateSpace f))
    (hXσ_ne : (convexConstraintAggregateSpace f).Nonempty)
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (i : Fin N) (x_i : E)
    (hJ_conc : ConcaveOn ℝ Set.univ (fun σ' : E ↦ G.cost i x_i σ'))
    {lam : ℝ} (hlam : 0 ≤ lam) (σ : E) :
    (G.augmentedCost (convexConstraintAggregateSpace f) p ε i (x_i, lam) σ : EReal) =
      sInf {val : EReal | ∃ (v : StrongDual ℝ E) (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ),
        (∀ k, 0 ≤ τ k) ∧ val = corollary1DualObjective G f p ε i x_i lam σ v z τ} := by
  let Xσ : Set E := convexConstraintAggregateSpace f
  let S : Set EReal :=
    {val : EReal | ∃ (v : StrongDual ℝ E) (z : Fin K → StrongDual ℝ E) (τ : Fin K → ℝ),
      (∀ k, 0 ≤ τ k) ∧ val = corollary1DualObjective G f p ε i x_i lam σ v z τ}
  refine le_antisymm (le_sInf fun val ⟨v, z, τ, _, hval⟩ ↦
    hval ▸ augmentedCost_le_corollary1DualObjective G f hf_bot hf_conv hf_lsc hXσ_ne hp ε i x_i
      hlam σ v z τ) ?_
  refine ereal_le_coe_of_forall_pos fun δ hδ ↦ ?_
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hJ_neg_conv : ConvexOn ℝ Set.univ (fun σ' : E ↦ -G.cost i x_i σ') := hJ_conc.neg
  have hJ_cont : Continuous (fun σ' : E ↦ -G.cost i x_i σ') :=
    continuousOn_univ.1 (hJ_neg_conv.continuousOn isOpen_univ)
  have hnorm_conv : ConvexOn ℝ Set.univ (fun σ' : E ↦ lam * ‖σ - σ'‖ ^ p) := by
    refine ConvexOn.smul hlam ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖σ - (a • x + b • y)‖ ≤ a * ‖σ - x‖ + b * ‖σ - y‖ := by
      calc ‖σ - (a • x + b • y)‖ = ‖a • (σ - x) + b • (σ - y)‖ := by
            congr 1
            calc σ - (a • x + b • y) = (a + b) • σ - (a • x + b • y) := by rw [hab, one_smul]
              _ = a • (σ - x) + b • (σ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
        _ ≤ ‖a • (σ - x)‖ + ‖b • (σ - y)‖ := norm_add_le _ _
        _ = a * ‖σ - x‖ + b * ‖σ - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hp_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p) := convexOn_rpow hp
    calc ‖σ - (a • x + b • y)‖ ^ p
        ≤ (a * ‖σ - x‖ + b * ‖σ - y‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
      _ ≤ a * ‖σ - x‖ ^ p + b * ‖σ - y‖ ^ p :=
          hp_conv.2 (norm_nonneg _) (norm_nonneg _) ha hb hab
  have hnorm_cont : Continuous (fun σ' : E ↦ lam * ‖σ - σ'‖ ^ p) :=
    continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
      fun _ ↦ Or.inr hp_pos.le)
  let obj : E → ℝ := fun σ' ↦ G.cost i x_i σ' - lam * ‖σ - σ'‖ ^ p
  have hJ_cont' : Continuous (fun σ' : E ↦ G.cost i x_i σ') := by simpa using hJ_cont.neg
  have hobj_cont : Continuous obj := hJ_cont'.sub hnorm_cont
  obtain ⟨σ_star, hσ_star_mem, hσ_star_max⟩ :=
    hXσ_comp.exists_isMaxOn hXσ_ne hobj_cont.continuousOn
  have haug_val : G.augmentedCost Xσ p ε i (x_i, lam) σ = obj σ_star + lam * ε ^ p := by
    rw [AggregativeGame.augmentedCost_def]
    have hsup : sSup (obj '' Xσ) = obj σ_star :=
      le_antisymm (csSup_le (hXσ_ne.image obj) fun _ ⟨s, hs, hse⟩ ↦ hse ▸ hσ_star_max hs)
        (le_csSup (hXσ_comp.image hobj_cont).bddAbove (Set.mem_image_of_mem obj hσ_star_mem))
    rw [hsup]
  let Φ₁ : E → EReal := TauCeti.erealIndicator Xσ
  let Φ₂ : E → EReal := fun σ' ↦ ((-G.cost i x_i σ' : ℝ) : EReal)
  let Φ₃ : E → EReal := fun σ' ↦ ((lam * ‖σ - σ'‖ ^ p : ℝ) : EReal)
  have hXσ_conv : Convex ℝ Xσ := by
    have heq : Xσ = ⋂ k : Fin K, {s : E | f k s ≤ 0} := by
      ext s; simp [Xσ, mem_convexConstraintAggregateSpace_iff]
    rw [heq]
    refine convex_iInter fun k s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_
    have h1 := (hf_conv k) (x := (s₁, 0)) hs₁ (y := (s₂, 0)) hs₂ ha hb hab
    simpa [smul_zero, add_zero] using h1
  have hΦ₁_conv : Convex ℝ {q : E × ℝ | Φ₁ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    by_cases h1 : q₁.1 ∈ Xσ <;> by_cases h2 : q₂.1 ∈ Xσ
    · have h12 : a • q₁.1 + b • q₂.1 ∈ Xσ := hXσ_conv h1 h2 ha hb hab
      simp only [Set.mem_ofPred_eq, Φ₁, TauCeti.erealIndicator_of_mem h1,
        TauCeti.erealIndicator_of_mem h2, TauCeti.erealIndicator_of_mem h12,
        Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
      nlinarith
    · simp [Φ₁, TauCeti.erealIndicator_of_notMem h2] at hq₂
    · simp [Φ₁, TauCeti.erealIndicator_of_notMem h1] at hq₁
    · simp [Φ₁, TauCeti.erealIndicator_of_notMem h1] at hq₁
  have hΦ₂_conv : Convex ℝ {q : E × ℝ | Φ₂ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Φ₂, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have h := hJ_neg_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at h
    nlinarith
  have hΦ₂₃_conv : Convex ℝ {q : E × ℝ | (Φ₂ q.1 + Φ₃ q.1) ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Φ₂, Φ₃, ← EReal.coe_add, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have h2 := hJ_neg_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    have h3 := hnorm_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at h2 h3
    nlinarith
  obtain ⟨σ₀, hσ₀⟩ := hXσ_ne
  have hΦ₂₃_nhds (s : E) : ∃ U ∈ 𝓝 s, ∃ M : ℝ, ∀ y ∈ U, (Φ₂ y + Φ₃ y) ≤ (M : EReal) := by
    let M : ℝ := (-G.cost i x_i s + lam * ‖σ - s‖ ^ p) + 1
    have hcont : Continuous (fun y : E ↦ -G.cost i x_i y + lam * ‖σ - y‖ ^ p) :=
      hJ_cont.add hnorm_cont
    refine ⟨(fun y : E ↦ -G.cost i x_i y + lam * ‖σ - y‖ ^ p) ⁻¹' Set.Iio M,
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith)), M, fun y hy ↦ ?_⟩
    simp only [Φ₂, Φ₃, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_of_lt hy
  obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hΦ₂₃_nhds σ₀
  have hq₁ : TauCeti.HasFenchelQualification Φ₁ (fun y ↦ Φ₂ y + Φ₃ y)
      (ContinuousLinearMap.id ℝ E) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨fun y ↦ TauCeti.erealIndicator_ne_bot Xσ y,
        fun y ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩,
        σ₀, U₁, M₁, by simpa using hU₁,
        by dsimp only [Φ₁]; rw [TauCeti.erealIndicator_of_mem hσ₀]; exact EReal.zero_ne_top,
        hM₁⟩
  have hprim₁ : TauCeti.fenchelPrimalVal Φ₁ (fun y ↦ Φ₂ y + Φ₃ y)
      (ContinuousLinearMap.id ℝ E) = ((-obj σ_star : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine (TauCeti.fenchelPrimalVal_le _ _ _ σ_star).trans_eq ?_
      dsimp only [Φ₁, Φ₂, Φ₃, obj]
      rw [ContinuousLinearMap.id_apply, TauCeti.erealIndicator_of_mem hσ_star_mem, zero_add,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
    · refine TauCeti.le_fenchelPrimalVal_iff.2 fun s ↦ ?_
      by_cases hs : s ∈ Xσ
      · simp only [Φ₁, Φ₂, Φ₃, ContinuousLinearMap.id_apply, TauCeti.erealIndicator_of_mem hs,
          zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hm : obj s ≤ obj σ_star := hσ_star_max hs
        dsimp only [obj] at hm; linarith
      · dsimp only [Φ₁]
        rw [ContinuousLinearMap.id_apply, TauCeti.erealIndicator_of_notMem hs,
          EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩)]
        exact le_top
  obtain ⟨yStar, -, hyStar⟩ := TauCeti.exists_fenchelDual_attainment hΦ₁_conv hΦ₂₃_conv hq₁
    (by rw [hprim₁]; exact EReal.coe_ne_bot _)
  have hneg_prim₁ : ((obj σ_star : ℝ) : EReal) =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ₁ (-yStar) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun y ↦ Φ₂ y + Φ₃ y) yStar := by
    have h := congrArg Neg.neg hyStar
    rw [hprim₁, neg_neg, ← EReal.coe_neg, neg_neg] at h
    simpa [ContinuousLinearMap.comp_id] using h
  have hind_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing Φ₁ (-yStar) =
      perspSumInf f (-yStar) :=
    congrFun (fenchelConjugate_erealIndicator_eq_perspSumInf f hf_bot hf_conv hf_lsc hXσ_comp
      ⟨σ₀, hσ₀⟩) (-yStar)
  rw [hind_eq] at hneg_prim₁
  let g₂ : E → EReal := Φ₂
  let g₃ : E → EReal := fun s ↦ Φ₃ s - (yStar s : EReal)
  have hg₃_conv : Convex ℝ {q : E × ℝ | g₃ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, g₃, Φ₃, ← EReal.coe_sub, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hq₁ hq₂ ⊢
    have h3 := hnorm_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul, map_add, map_smul] at h3 ⊢
    nlinarith
  obtain ⟨U₂, hU₂, M₂, hM₂⟩ := show ∃ U ∈ 𝓝 (0 : E), ∃ M : ℝ, ∀ y ∈ U, g₃ y ≤ (M : EReal) from by
    let M₂ : ℝ := (lam * ‖σ - 0‖ ^ p - yStar 0) + 1
    have hcont : Continuous (fun y : E ↦ lam * ‖σ - y‖ ^ p - yStar y) :=
      hnorm_cont.sub yStar.continuous
    refine ⟨(fun y : E ↦ lam * ‖σ - y‖ ^ p - yStar y) ⁻¹' Set.Iio M₂,
      hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith)), M₂, fun y hy ↦ ?_⟩
    simp only [g₃, Φ₃, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact le_of_lt hy
  have hq₂ : TauCeti.HasFenchelQualification g₂ g₃ (ContinuousLinearMap.id ℝ E) :=
    TauCeti.hasFenchelQualification_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _,
        fun y ↦ by dsimp only [g₃, Φ₃]; rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _,
        0, U₂, M₂, by simpa using hU₂, EReal.coe_ne_top _, hM₂⟩
  have hconj23_ne_top :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun y ↦ Φ₂ y + Φ₃ y) yStar ≠ ⊤ := by
    intro htop
    have hpersp_bot : perspSumInf f (-yStar) ≠ ⊥ := fun hb ↦
      EReal.coe_ne_bot ((-yStar) σ₀)
        (le_bot_iff.1 (hb ▸ le_perspSumInf_of_mem f hf_bot hf_conv hf_lsc hσ₀ (-yStar)))
    rw [htop, EReal.add_top_of_ne_bot hpersp_bot] at hneg_prim₁
    exact EReal.coe_ne_top _ hneg_prim₁
  have hprim₂_eq : -TauCeti.fenchelPrimalVal g₂ g₃ (ContinuousLinearMap.id ℝ E) =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun y ↦ Φ₂ y + Φ₃ y) yStar := by
    rw [TauCeti.fenchelPrimalVal_def, TauCeti.fenchelConjugate_apply]
    have hid (s : E) : -(g₂ s + g₃ (ContinuousLinearMap.id ℝ E s)) =
        (TauCeti.strongDualPairing s yStar : EReal) - (Φ₂ s + Φ₃ s) := by
      simp only [g₂, g₃, Φ₂, Φ₃, ContinuousLinearMap.id_apply, TauCeti.strongDualPairing_apply,
        ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg]
      rw [EReal.coe_eq_coe_iff]; ring
    have hneg_iInf : -(⨅ s : E, (g₂ s + g₃ (ContinuousLinearMap.id ℝ E s))) =
        ⨆ s : E, -(g₂ s + g₃ (ContinuousLinearMap.id ℝ E s)) := by
      refine le_antisymm ?_ (iSup_le fun s ↦ EReal.neg_le_neg_iff.2 (iInf_le _ s))
      rw [EReal.neg_le]
      refine le_iInf fun s ↦ EReal.neg_le.2 ?_
      exact le_iSup (fun x : E ↦ -(g₂ x + g₃ (ContinuousLinearMap.id ℝ E x))) s
    rw [hneg_iInf]
    refine le_antisymm (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ ?_)
    · rw [hid s]
      exact le_iSup
        (fun x ↦ (TauCeti.strongDualPairing x yStar : EReal) - (Φ₂ x + Φ₃ x)) s
    · rw [← hid s]; exact le_iSup (fun x ↦ -(g₂ x + g₃ (ContinuousLinearMap.id ℝ E x))) s
  have hprim₂_ne_bot :
      TauCeti.fenchelPrimalVal g₂ g₃ (ContinuousLinearMap.id ℝ E) ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.neg_bot] at hprim₂_eq
    exact hconj23_ne_top hprim₂_eq.symm
  obtain ⟨vStar, -, hvStar⟩ := TauCeti.exists_fenchelDual_attainment hΦ₂_conv hg₃_conv hq₂
    hprim₂_ne_bot
  let v : StrongDual ℝ E := -vStar
  let u : StrongDual ℝ E := -yStar
  have hconj23_eq :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun y ↦ Φ₂ y + Φ₃ y) yStar =
        G.partialCostConjugate i x_i v +
          ((-(v + u) σ : ℝ) : EReal) + dualNormOptPenalty p lam (-(v + u)) := by
    have hneg := congrArg Neg.neg hvStar
    rw [hprim₂_eq, neg_neg] at hneg
    simp only [ContinuousLinearMap.comp_id] at hneg
    have hpart : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₂ (-vStar) =
        G.partialCostConjugate i x_i v := by
      rw [AggregativeGame.partialCostConjugate_def]
      dsimp only [g₂, Φ₂, v]
      congr 1
    have hnorm_c : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₃ vStar =
        ((-(v + u) σ : ℝ) : EReal) + dualNormOptPenalty p lam (-(v + u)) := by
      have heq_conj : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₃ vStar =
          TauCeti.fenchelConjugate TauCeti.strongDualPairing
            (fun σ_hat : E ↦ ((lam * ‖σ_hat - σ‖ ^ p : ℝ) : EReal)) (-(v + u)) := by
        have heq_w : -(v + u) = vStar + yStar := by simp [v, u]; abel
        rw [heq_w, TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
        congr 1; ext x
        simp only [g₃, Φ₃, TauCeti.strongDualPairing_apply, add_apply, norm_sub_rev,
          ← EReal.coe_sub]
        rw [EReal.coe_eq_coe_iff]; ring
      rw [show -(v + u) σ = (-(v + u)) σ from (neg_apply _ _).symm,
        ← fenchelConjugate_mul_norm_sub_eq_dualNormOptPenalty hp hlam σ (-(v + u)),
        heq_conj]
    rw [hneg, hpart, hnorm_c, add_assoc]
  rw [hconj23_eq] at hneg_prim₁
  let R : EReal := G.partialCostConjugate i x_i v +
    ((-(v + u) σ : ℝ) : EReal) + dualNormOptPenalty p lam (-(v + u)) +
    ((lam * ε ^ p : ℝ) : EReal)
  have haug_sum :
      ((G.augmentedCost Xσ p ε i (x_i, lam) σ : ℝ) : EReal) = perspSumInf f u + R := by
    rw [haug_val, EReal.coe_add, hneg_prim₁]
    dsimp only [u, R]; simp only [add_assoc]
  have hp_bot : G.partialCostConjugate i x_i v ≠ ⊥ := by
    rw [AggregativeGame.partialCostConjugate_def]
    exact TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing
      (f := fun σ' : E ↦ (-G.cost i x_i σ' : EReal)) (EReal.coe_ne_top (-G.cost i x_i 0)) v
  have hd_bot : dualNormOptPenalty p lam (-(v + u)) ≠ ⊥ := dualNormOptPenalty_ne_bot _ _ _
  have hR_ne_bot : R ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
    ⟨EReal.add_ne_bot_iff.2 ⟨hp_bot, EReal.coe_ne_bot _⟩, hd_bot⟩, EReal.coe_ne_bot _⟩
  have hpersp_bot : perspSumInf f u ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot (u σ₀)
    (le_bot_iff.1 (hb ▸ le_perspSumInf_of_mem f hf_bot hf_conv hf_lsc hσ₀ u))
  have hR_ne_top : R ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot hpersp_bot] at haug_sum
    exact EReal.coe_ne_top _ haug_sum
  have hpersp_top : perspSumInf f u ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hR_ne_bot] at haug_sum
    exact EReal.coe_ne_top _ haug_sum
  let r₀ : ℝ := R.toReal
  have hr₀ : (r₀ : EReal) = R := EReal.coe_toReal hR_ne_top hR_ne_bot
  let p₀ : ℝ := (perspSumInf f u).toReal
  have hp₀ : (p₀ : EReal) = perspSumInf f u := EReal.coe_toReal hpersp_top hpersp_bot
  have hsum_real : G.augmentedCost Xσ p ε i (x_i, lam) σ = p₀ + r₀ := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, hp₀, hr₀, haug_sum]
  have hlt_p : perspSumInf f u < ((p₀ + δ : ℝ) : EReal) := by
    rw [← hp₀, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨val, ⟨τ, z, hτ, hz, rfl⟩, hval⟩ := sInf_lt_iff.1 hlt_p
  have hmem_S : corollary1DualObjective G f p ε i x_i lam σ v z τ ∈ S :=
    ⟨v, z, τ, hτ, rfl⟩
  have hobj_le : corollary1DualObjective G f p ε i x_i lam σ v z τ ≤
      ((G.augmentedCost Xσ p ε i (x_i, lam) σ + δ : ℝ) : EReal) := by
    have heq_obj : corollary1DualObjective G f p ε i x_i lam σ v z τ =
        (∑ k : Fin K, perspectiveConjugateEReal (f k) (τ k) (z k)) + R := by
      rw [corollary1DualObjective_def, hz]
      dsimp only [R]; simp only [add_assoc, add_left_comm]
    rw [heq_obj, ← hr₀, hsum_real]
    exact (add_le_add hval.le (le_refl (r₀ : EReal))).trans_eq
      (by rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring)
  exact (sInf_le hmem_S).trans hobj_le

end SharpRepairA

end Papers.arxiv_2604_23669

end

end
