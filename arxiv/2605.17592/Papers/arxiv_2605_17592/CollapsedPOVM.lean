module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_17592.Defs

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Collapsed Ordered POVMs and Collapse Fibers

Formalization of Section 4 of James Tian, *Ordered POVMs and Residual Collapse*
(`arXiv:2605.17592`), characterizing the image and fibers of the collapse map `𝒞` on ordered
discrete POVMs:

* Algebraic properties of collapsed POVMs (`def:4-1`): commutation and product identity
  `B_i B_esc = B_esc B_i = B_i - B_i ^ 2`, and equivalence of strong support exhaustiveness
  `∑' k, S_k = 1` with trivial joint kernel `⨅ k, ker B_k = ⊥`.
* Range characterization (`thm:4-2`): a discrete POVM `(B_0, B_1, …, B_esc)` lies in the range
  of `collapseMap` if and only if it is collapsed (`IsCollapsedPOVM B`).
* Fiber characterization (`thm:4-3`): for a collapsed POVM `B`, an ordered POVM `A` satisfies
  `collapseMap A = B` if and only if `orderedKernelSubspace A.effects k = ⨅ j < k, ker B_j` and
  `P_{E_k} A_k P_{E_k} = B_k` for all `k : ℕ`.
* Two-dimensional qubit fiber example (`Example 4.4`): explicit diagonal and off-diagonal
  realizations on `EuclideanSpace ℂ (Fin 2)` with identical collapsed image.
* Off-diagonal fiber realization (`prop:4-5`): general `2 × 2` block-operator coupling between
  the first two support sectors `S_0 H` and `S_1 H` inside the collapse fiber of `B`.

## Main declarations

* `Papers.arxiv_2605_17592.IsCollapsedPOVM.effect_mul_escape`,
  `Papers.arxiv_2605_17592.IsCollapsedPOVM.escape_mul_effect`,
  `Papers.arxiv_2605_17592.IsCollapsedPOVM.commute_effect_escape`,
  `Papers.arxiv_2605_17592.IsCollapsedPOVM.iInf_ker_eq_bot`,
  `Papers.arxiv_2605_17592.isCollapsedPOVM_iff_iInf_ker_eq_bot`: algebraic and kernel
  properties of collapsed POVMs (`def:4-1`).
* `Papers.arxiv_2605_17592.mem_range_collapseMap_iff`: range theorem for the collapse map
  (`thm:4-2`).
* `Papers.arxiv_2605_17592.collapseMap_eq_iff`: fiber theorem over a collapsed POVM (`thm:4-3`).
* `Papers.arxiv_2605_17592.example4_4POVM`, `Papers.arxiv_2605_17592.example4_4POVM'`,
  `Papers.arxiv_2605_17592.example4_4_c2_fiber`: qubit off-diagonal fiber example (`Example 4.4`).
* `Papers.arxiv_2605_17592.exists_offDiagonal_realization_in_fiber`: general off-diagonal
  coupling construction in a collapse fiber (`prop:4-5`).

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `def:4-1`, `enu:4-1-a`, `enu:4-1-b`: `IsCollapsedPOVM.effect_mul_escape`,
  `IsCollapsedPOVM.escape_mul_effect`, `IsCollapsedPOVM.commute_effect_escape`,
  `IsCollapsedPOVM.iInf_ker_eq_bot`, `isCollapsedPOVM_iff_iInf_ker_eq_bot`.
* `thm:4-2`: `mem_range_collapseMap_iff`.
* `thm:4-3`: `collapseMap_eq_iff`.
* `Example 4.4`: `example4_4POVM`, `example4_4POVM'`, `example4_4_c2_fiber`.
* `prop:4-5`: `exists_offDiagonal_realization_in_fiber`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_17592

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma starProjection_congr {K₁ K₂ : Submodule ℂ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  subst h
  rfl

variable [CompleteSpace H]

omit [CompleteSpace H] in
private lemma hasSum_inl_sub_inr_zero (B : DiscretePOVM (ℕ ⊕ Fin 1) H) (x : H) :
    HasSum (fun k : ℕ ↦ B.effects (Sum.inl k) x) (x - B.effects (Sum.inr 0) x) := by
  let g : ℕ ⊕ Fin 1 → H := fun idx ↦ B.effects idx x
  let g_inr : ℕ ⊕ Fin 1 → H := Sum.elim (fun _ ↦ (0 : H)) (fun i ↦ g (Sum.inr i))
  have h_inr_fin : HasSum (fun i : Fin 1 ↦ g (Sum.inr i)) (g (Sum.inr 0)) :=
    hasSum_unique _
  have h_inr : HasSum g_inr (g (Sum.inr 0)) := by
    refine (Function.Injective.hasSum_iff Sum.inr_injective ?_).mp h_inr_fin
    rintro (k | i) hne
    · rfl
    · exact (hne ⟨i, rfl⟩).elim
  have h_sub : HasSum (fun idx : ℕ ⊕ Fin 1 ↦ g idx - g_inr idx) (x - g (Sum.inr 0)) :=
    (B.hasSum_id x).sub h_inr
  have h_eq : (fun idx : ℕ ⊕ Fin 1 ↦ g idx - g_inr idx) =
      Sum.elim (fun k : ℕ ↦ g (Sum.inl k)) (fun _ : Fin 1 ↦ (0 : H)) := by
    ext (k | i) <;> simp [g_inr]
  rw [h_eq] at h_sub
  refine (Function.Injective.hasSum_iff Sum.inl_injective ?_).mpr h_sub
  rintro (k | i) hne
  · exact (hne ⟨k, rfl⟩).elim
  · rfl

private lemma apply_eq_zero_of_nonneg_of_inner_eq_zero {T : H →L[ℂ] H} (hT : 0 ≤ T) {x : H}
    (hx : ⟪x, T x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg T
  have hRsa0 : IsSelfAdjoint R :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hRsa : R.adjoint = R := hRsa0
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hRx_inner : ⟪R x, R x⟫_ℂ = 0 := by
    calc
      ⟪R x, R x⟫_ℂ = ⟪R.adjoint (R x), x⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left R x (R x)).symm
      _ = ⟪R (R x), x⟫_ℂ := by rw [hRsa]
      _ = ⟪T x, x⟫_ℂ := by rw [← hRR]; rfl
      _ = starRingEnd ℂ ⟪x, T x⟫_ℂ := (inner_conj_symm (T x) x).symm
      _ = 0 := by rw [hx, map_zero]
  have hRx0 : R x = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp hRx_inner
  calc
    T x = R (R x) := by rw [← hRR]; rfl
    _ = 0 := by rw [hRx0, map_zero]

private lemma supportProjection_apply_eq_zero_iff_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (x : H) :
    T.supportProjection x = 0 ↔ T x = 0 := by
  constructor
  · intro hS
    have hcomp : T (T.supportProjection x) = T x :=
      DFunLike.congr_fun (ContinuousLinearMap.self_comp_supportProjection_of_isSelfAdjoint hT) x
    rw [← hcomp, hS, map_zero]
  · intro hTx
    exact Submodule.starProjection_orthogonal_apply_eq_zero hTx

private lemma isStarProjection_finset_sum_supportProjection
    {T : ℕ → (H →L[ℂ] H)} (hsa : ∀ k, IsSelfAdjoint (T k))
    (horth : ∀ i j, i ≠ j → T i * T j = 0) (s : Finset ℕ) :
    IsStarProjection (∑ k ∈ s, (T k).supportProjection) := by
  have hS_orth : ∀ i j, i ≠ j →
      (T i).supportProjection * (T j).supportProjection = 0 := fun i j hij ↦
    (ContinuousLinearMap.supportProjection_comp_eq_zero_iff (hsa i) (hsa j)).mpr (horth i j hij)
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (ContinuousLinearMap.isStarProjection_supportProjection _).isIdempotentElem
    · intro j _ hji
      exact hS_orth i j hji.symm
    · intro hi'
      exact (hi' hi).elim
  · change star (∑ k ∈ s, (T k).supportProjection) = ∑ k ∈ s, (T k).supportProjection
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (ContinuousLinearMap.isStarProjection_supportProjection _).isSelfAdjoint

end Helpers

section CollapsedProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a collapsed POVM `B`, each non-escape effect satisfies
`B_i * B_esc = B_i - B_i ^ 2` (`def:4-1`). -/
theorem IsCollapsedPOVM.effect_mul_escape {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (hB : IsCollapsedPOVM B) (i : ℕ) :
    B.effects (Sum.inl i) * B.effects (Sum.inr 0) =
      B.effects (Sum.inl i) - B.effects (Sum.inl i) ^ 2 := by
  have ⟨hB_orth, _⟩ := (isCollapsedPOVM_iff B).mp hB
  ext x
  have hsum := (hasSum_inl_sub_inr_zero B x).map (B.effects (Sum.inl i))
    (B.effects (Sum.inl i)).continuous
  have hsingle : HasSum (fun k : ℕ ↦ B.effects (Sum.inl i) (B.effects (Sum.inl k) x))
      ((B.effects (Sum.inl i) ^ 2) x) := by
    refine hasSum_single i fun k hki ↦ ?_
    have horth := DFunLike.congr_fun (hB_orth i k hki.symm) x
    simpa using horth
  have huniq := hsum.unique hsingle
  rw [map_sub] at huniq
  calc
    (B.effects (Sum.inl i) * B.effects (Sum.inr 0)) x =
        B.effects (Sum.inl i) x -
          (B.effects (Sum.inl i) x - B.effects (Sum.inl i) (B.effects (Sum.inr 0) x)) :=
      (sub_sub_self _ _).symm
    _ = B.effects (Sum.inl i) x - (B.effects (Sum.inl i) ^ 2) x := by rw [huniq]

/-- For a collapsed POVM `B`, the escape effect satisfies
`B_esc * B_i = B_i - B_i ^ 2` (`def:4-1`). -/
theorem IsCollapsedPOVM.escape_mul_effect {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (hB : IsCollapsedPOVM B) (i : ℕ) :
    B.effects (Sum.inr 0) * B.effects (Sum.inl i) =
      B.effects (Sum.inl i) - B.effects (Sum.inl i) ^ 2 := by
  have hstar := congrArg star (hB.effect_mul_escape i)
  have hsi : IsSelfAdjoint (B.effects (Sum.inl i)) := B.isSelfAdjoint (Sum.inl i)
  have hse : IsSelfAdjoint (B.effects (Sum.inr 0)) := B.isSelfAdjoint (Sum.inr 0)
  rw [star_mul, hsi, hse, star_sub, star_pow, hsi] at hstar
  exact hstar

/-- For a collapsed POVM `B`, the escape effect commutes with every non-escape effect
(`def:4-1`). -/
theorem IsCollapsedPOVM.commute_effect_escape {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (hB : IsCollapsedPOVM B) (i : ℕ) :
    Commute (B.effects (Sum.inl i)) (B.effects (Sum.inr 0)) :=
  (hB.effect_mul_escape i).trans (hB.escape_mul_effect i).symm

/-- For a collapsed POVM `B`, the non-escape effects have trivial common kernel
`⨅ k : ℕ, (B.effects (Sum.inl k)).ker = ⊥` (`def:4-1`). -/
theorem IsCollapsedPOVM.iInf_ker_eq_bot {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (hB : IsCollapsedPOVM B) :
    (⨅ k : ℕ, (B.effects (Sum.inl k)).ker) = ⊥ := by
  have ⟨hB_orth, hB_sum⟩ := (isCollapsedPOVM_iff B).mp hB
  exact (ContinuousLinearMap.iInf_ker_eq_bot_iff_hasSum_supportProjection
    (fun k : ℕ ↦ B.effects (Sum.inl k))
    (fun k : ℕ ↦ B.isSelfAdjoint (Sum.inl k)) hB_orth).mpr hB_sum

/-- A discrete POVM with pairwise orthogonal non-escape effects is collapsed if and only if
its non-escape effects have trivial common kernel (`def:4-1`). -/
theorem isCollapsedPOVM_iff_iInf_ker_eq_bot {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (horth : ∀ i j : ℕ, i ≠ j → B.effects (Sum.inl i) * B.effects (Sum.inl j) = 0) :
    IsCollapsedPOVM B ↔ (⨅ k : ℕ, (B.effects (Sum.inl k)).ker) = ⊥ := by
  constructor
  · exact IsCollapsedPOVM.iInf_ker_eq_bot
  · intro hker
    exact (isCollapsedPOVM_iff B).mpr
      ⟨horth, (ContinuousLinearMap.iInf_ker_eq_bot_iff_hasSum_supportProjection
        (fun k : ℕ ↦ B.effects (Sum.inl k))
        (fun k : ℕ ↦ B.isSelfAdjoint (Sum.inl k)) horth).mp hker⟩

end CollapsedProperties

section RangeAndFiber

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma apply_mem_orderedKernelSubspace_of_orth {T : ℕ → (H →L[ℂ] H)}
    (horth : ∀ i j : ℕ, i ≠ j → T i * T j = 0) (k : ℕ) (y : H) :
    T k y ∈ orderedKernelSubspace T k := by
  rw [mem_orderedKernelSubspace_iff]
  intro j hjk
  exact DFunLike.congr_fun (horth j k (Nat.ne_of_lt hjk)) y

private lemma apply_starProjection_orderedKernelSubspace_eq_self {T : ℕ → (H →L[ℂ] H)}
    (hsa : ∀ k : ℕ, IsSelfAdjoint (T k)) (horth : ∀ i j : ℕ, i ≠ j → T i * T j = 0)
    (k : ℕ) (x : H) :
    T k ((orderedKernelSubspace T k).starProjection x) = T k x := by
  set u := (orderedKernelSubspace T k).starProjection x
  have hdiff_orth : x - u ∈ (orderedKernelSubspace T k)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := orderedKernelSubspace T k) x
  have hTdiff : T k (x - u) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hadj : (T k).adjoint = T k := hsa k
    calc
      ⟪T k (x - u), T k (x - u)⟫_ℂ =
          ⟪(T k).adjoint (T k (x - u)), x - u⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left (T k) (x - u) (T k (x - u))).symm
      _ = ⟪T k (T k (x - u)), x - u⟫_ℂ := by rw [hadj]
      _ = 0 :=
        (Submodule.mem_orthogonal (orderedKernelSubspace T k) (x - u)).mp hdiff_orth _
          (apply_mem_orderedKernelSubspace_of_orth horth k (T k (x - u)))
  rw [map_sub, sub_eq_zero] at hTdiff
  exact hTdiff.symm

private lemma tendsto_apply_zero_of_hasSum_supportProjection {T : ℕ → (H →L[ℂ] H)}
    (hsa : ∀ k : ℕ, IsSelfAdjoint (T k)) (hnorm : ∀ k : ℕ, ‖T k‖ ≤ 1)
    (hsum : ∀ x : H, HasSum (fun k : ℕ ↦ (T k).supportProjection x) x) (x : H) :
    Tendsto (fun N : ℕ ↦ T N x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hS_norm : Tendsto (fun N : ℕ ↦ ‖(T N).supportProjection x‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hsum x).summable.tendsto_atTop_zero
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hS_norm
  have hTS : T N ((T N).supportProjection x) = T N x :=
    DFunLike.congr_fun
      (ContinuousLinearMap.self_comp_supportProjection_of_isSelfAdjoint (hsa N)) x
  calc
    ‖T N x‖ = ‖T N ((T N).supportProjection x)‖ := by rw [hTS]
    _ ≤ ‖T N‖ * ‖(T N).supportProjection x‖ := (T N).le_opNorm _
    _ ≤ 1 * ‖(T N).supportProjection x‖ :=
      mul_le_mul_of_nonneg_right (hnorm N) (norm_nonneg _)
    _ = ‖(T N).supportProjection x‖ := one_mul _

private lemma orderedKernelSubspace_eq_of_collapsedEffect_eq {A : DiscretePOVM ℕ H}
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (heff : ∀ k : ℕ, collapsedEffect A.effects k = B.effects (Sum.inl k)) (k : ℕ) :
    orderedKernelSubspace A.effects k =
      orderedKernelSubspace (fun j ↦ B.effects (Sum.inl j)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orderedKernelSubspace_succ, ih, orderedKernelSubspace_succ]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine and_congr_right fun hxE ↦ ?_
    have hxF : x ∈ orderedKernelSubspace A.effects k := ih ▸ hxE
    have hPx : orderedKernelProj A.effects k x = x :=
      Submodule.starProjection_eq_self_iff.mpr hxF
    have hPadj : (orderedKernelProj A.effects k).adjoint = orderedKernelProj A.effects k :=
      (isStarProjection_orderedKernelProj A.effects k).isSelfAdjoint
    have hinner : ⟪x, B.effects (Sum.inl k) x⟫_ℂ = ⟪x, A.effects k x⟫_ℂ := by
      rw [← heff k, collapsedEffect_def]
      calc
        ⟪x, (orderedKernelProj A.effects k * A.effects k * orderedKernelProj A.effects k) x⟫_ℂ =
            ⟪x, orderedKernelProj A.effects k (A.effects k (orderedKernelProj A.effects k x))⟫_ℂ :=
          rfl
        _ = ⟪(orderedKernelProj A.effects k).adjoint x,
              A.effects k (orderedKernelProj A.effects k x)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (orderedKernelProj A.effects k)
            (A.effects k (orderedKernelProj A.effects k x)) x).symm
        _ = ⟪orderedKernelProj A.effects k x,
              A.effects k (orderedKernelProj A.effects k x)⟫_ℂ := by
          rw [hPadj]
        _ = ⟪x, A.effects k x⟫_ℂ := by rw [hPx]
    constructor
    · intro hAx
      have h0 : ⟪x, B.effects (Sum.inl k) x⟫_ℂ = 0 := by rw [hinner, hAx, inner_zero_right]
      exact apply_eq_zero_of_nonneg_of_inner_eq_zero (B.nonneg (Sum.inl k)) h0
    · intro hBx
      have h0 : ⟪x, A.effects k x⟫_ℂ = 0 := by rw [← hinner, hBx, inner_zero_right]
      exact apply_eq_zero_of_nonneg_of_inner_eq_zero (A.nonneg k) h0

private lemma collapsedEscape_eq_inr_of_eq {A : DiscretePOVM ℕ H}
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H}
    (heff : ∀ k : ℕ, collapsedEffect A.effects k = B.effects (Sum.inl k)) :
    collapsedEscape A = B.effects (Sum.inr 0) := by
  ext x
  have h1 := hasSum_collapsedEffect_add_collapsedEscape A x
  have hA_inl : HasSum (fun k : ℕ ↦ collapsedEffect A.effects k x) (x - collapsedEscape A x) := by
    have h_inr : HasSum (Sum.elim (fun _ : ℕ ↦ (0 : H)) (fun _ : Fin 1 ↦ collapsedEscape A x))
        (collapsedEscape A x) := by
      refine (Function.Injective.hasSum_iff Sum.inr_injective ?_).mp ?_
      · rintro (k | i) hne
        · rfl
        · exact (hne ⟨i, rfl⟩).elim
      · exact hasSum_unique _
    have hsub := h1.sub h_inr
    have heq : (fun idx : ℕ ⊕ Fin 1 ↦
          Sum.elim (collapsedEffect A.effects) (fun _ ↦ collapsedEscape A) idx x -
            Sum.elim (fun _ : ℕ ↦ (0 : H)) (fun _ : Fin 1 ↦ collapsedEscape A x) idx) =
        Sum.elim (fun k : ℕ ↦ collapsedEffect A.effects k x) (fun _ : Fin 1 ↦ (0 : H)) := by
      ext (k | i) <;> simp
    rw [heq] at hsub
    refine (Function.Injective.hasSum_iff Sum.inl_injective ?_).mpr hsub
    rintro (k | i) hne
    · exact (hne ⟨k, rfl⟩).elim
    · rfl
  have hB_inl := hasSum_inl_sub_inr_zero B x
  have heq_fn : (fun k : ℕ ↦ collapsedEffect A.effects k x) =
      fun k : ℕ ↦ B.effects (Sum.inl k) x := by
    ext k
    rw [heff k]
  rw [heq_fn] at hA_inl
  exact sub_right_inj.mp (hA_inl.unique hB_inl)

/-- **Theorem 4.2 (`thm:4-2`)**: A discrete POVM `B = (B_0, B_1, …, B_esc)` lies in the range of
the collapse map `𝒞` if and only if `B` is a collapsed POVM. -/
theorem mem_range_collapseMap_iff (B : DiscretePOVM (ℕ ⊕ Fin 1) H) :
    B ∈ Set.range (collapseMap (H := H)) ↔ IsCollapsedPOVM B := by
  constructor
  · rintro ⟨A, rfl⟩
    refine (isCollapsedPOVM_iff _).mpr
      ⟨fun i j hij ↦ collapsedEffect_comp_eq_zero_of_ne A.isPositiveContraction hij, ?_⟩
    refine (ContinuousLinearMap.iInf_ker_eq_bot_iff_hasSum_supportProjection
      (fun k : ℕ ↦ (collapseMap A).effects (Sum.inl k))
      (fun k : ℕ ↦ (collapseMap A).isSelfAdjoint (Sum.inl k))
      (fun i j hij ↦ collapsedEffect_comp_eq_zero_of_ne A.isPositiveContraction hij)).mp ?_
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hx_ker : ∀ k : ℕ, x ∈ orderedKernelSubspace A.effects k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [orderedKernelSubspace_succ, Submodule.mem_inf]
        refine ⟨ih, ?_⟩
        have hPx : orderedKernelProj A.effects k x = x :=
          Submodule.starProjection_eq_self_iff.mpr ih
        have hPadj : (orderedKernelProj A.effects k).adjoint = orderedKernelProj A.effects k :=
          (isStarProjection_orderedKernelProj A.effects k).isSelfAdjoint
        have hBk : collapsedEffect A.effects k x = 0 := hx k
        have hinner : ⟪x, A.effects k x⟫_ℂ = 0 := by
          calc
            ⟪x, A.effects k x⟫_ℂ =
                ⟪orderedKernelProj A.effects k x,
                  A.effects k (orderedKernelProj A.effects k x)⟫_ℂ := by rw [hPx]
            _ = ⟪(orderedKernelProj A.effects k).adjoint x,
                  A.effects k (orderedKernelProj A.effects k x)⟫_ℂ := by rw [hPadj]
            _ = ⟪x, collapsedEffect A.effects k x⟫_ℂ := by
              rw [collapsedEffect_def]
              exact ContinuousLinearMap.adjoint_inner_left (orderedKernelProj A.effects k)
                (A.effects k (orderedKernelProj A.effects k x)) x
            _ = 0 := by rw [hBk, inner_zero_right]
        exact apply_eq_zero_of_nonneg_of_inner_eq_zero (A.nonneg k) hinner
    have hAx0 : ∀ k : ℕ, A.effects k x = 0 := fun k ↦
      (mem_orderedKernelSubspace_iff A.effects (k + 1) x).mp (hx_ker (k + 1)) k (Nat.lt_succ_self k)
    have hsum_zero : HasSum (fun k : ℕ ↦ A.effects k x) 0 := by
      simp [hAx0]
    exact (A.hasSum_id x).unique hsum_zero
  · intro hB
    have ⟨hB_orth, hB_sum⟩ := (isCollapsedPOVM_iff B).mp hB
    let B_op : ℕ → (H →L[ℂ] H) := fun k ↦ B.effects (Sum.inl k)
    let S : ℕ → (H →L[ℂ] H) := fun k ↦ (B_op k).supportProjection
    have hB_le_S : ∀ k : ℕ, B_op k ≤ S k := fun k ↦
      ContinuousLinearMap.le_supportProjection_of_isPositive_of_norm_le_one
        (B.nonneg (Sum.inl k)) (B.isPositiveContraction (Sum.inl k)).norm_le_one
    let A_fun : ℕ → (H →L[ℂ] H)
      | 0 => B_op 0
      | k + 1 => B_op (k + 1) + (S k - B_op k)
    have hA_nonneg : ∀ k : ℕ, 0 ≤ A_fun k := by
      rintro (_ | k)
      · exact B.nonneg (Sum.inl 0)
      · exact add_nonneg (B.nonneg (Sum.inl (k + 1))) (sub_nonneg.mpr (hB_le_S k))
    have hA_partial : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), A_fun k = (∑ k ∈ Finset.range N, S k) + B_op N := by
      intro N
      induction N with
      | zero => simp [A_fun]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        dsimp only [A_fun]
        abel
    have hA_sum_le_one : ∀ M : ℕ, ∑ k ∈ Finset.range M, A_fun k ≤ 1 := by
      rintro (_ | N)
      · simp
      · rw [hA_partial N]
        have hle : (∑ k ∈ Finset.range N, S k) + B_op N ≤ ∑ k ∈ Finset.range (N + 1), S k := by
          rw [Finset.sum_range_succ]
          exact add_le_add_right (hB_le_S N) _
        have hproj_sum : IsStarProjection (∑ k ∈ Finset.range (N + 1), S k) :=
          isStarProjection_finset_sum_supportProjection
            (fun k ↦ B.isSelfAdjoint (Sum.inl k)) hB_orth (Finset.range (N + 1))
        exact hle.trans (IsPositiveContraction.of_isStarProjection (H := H) hproj_sum).le_one
    have hA_hasSum : ∀ x : H, HasSum (fun k : ℕ ↦ A_fun k x) x := by
      intro x
      have hsumm := summable_apply_of_sum_le_one hA_nonneg hA_sum_le_one x
      have htend1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), A_fun k x) atTop
          (𝓝 (∑' k : ℕ, A_fun k x)) :=
        hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hB_zero := tendsto_apply_zero_of_hasSum_supportProjection
        (fun k ↦ B.isSelfAdjoint (Sum.inl k))
        (fun k ↦ (B.isPositiveContraction (Sum.inl k)).norm_le_one) hB_sum x
      have htend2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), A_fun k x) atTop (𝓝 x) := by
        have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), A_fun k x) =
            fun N ↦ (∑ k ∈ Finset.range N, S k x) + B_op N x := by
          ext N
          have hN := DFunLike.congr_fun (hA_partial N) x
          simpa [sum_apply] using hN
        rw [heq]
        have hadd := (hB_sum x).tendsto_sum_nat.add hB_zero
        rwa [add_zero] at hadd
      have htsum_eq : ∑' k : ℕ, A_fun k x = x := tendsto_nhds_unique htend1 htend2
      simpa [htsum_eq] using hsumm.hasSum
    let A : DiscretePOVM ℕ H :=
      { effects := A_fun
        nonneg := hA_nonneg
        hasSum_id := hA_hasSum }
    let E : ℕ → Submodule ℂ H := orderedKernelSubspace B_op
    have hA_on_E : ∀ (k : ℕ) (u : H), u ∈ E k → A.effects k u = B_op k u := by
      intro k u huE
      cases k with
      | zero => rfl
      | succ m =>
        have hBm0 : B_op m u = 0 := by
          change u ∈ orderedKernelSubspace B_op (m + 1) at huE
          rw [orderedKernelSubspace_succ] at huE
          exact huE.2
        have hSm0 : S m u = 0 :=
          (supportProjection_apply_eq_zero_iff_of_isSelfAdjoint
            (B.isSelfAdjoint (Sum.inl m)) u).mpr hBm0
        change B_op (m + 1) u + (S m u - B_op m u) = B_op (m + 1) u
        rw [hSm0, hBm0, sub_zero, add_zero]
    have hF_eq_E : ∀ k : ℕ, orderedKernelSubspace A.effects k = E k := by
      intro k
      induction k with
      | zero => simp [E]
      | succ k ih =>
        rw [orderedKernelSubspace_succ, ih]
        change orderedKernelSubspace B_op k ⊓ (A.effects k).ker = orderedKernelSubspace B_op (k + 1)
        rw [orderedKernelSubspace_succ]
        ext x
        simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        refine and_congr_right fun hxE ↦ ?_
        rw [hA_on_E k x hxE]
    have hcoll_eff : ∀ k : ℕ, collapsedEffect A.effects k = B.effects (Sum.inl k) := by
      intro k
      ext x
      change orderedKernelProj A.effects k (A.effects k (orderedKernelProj A.effects k x)) =
        B_op k x
      rw [orderedKernelProj_def, starProjection_congr (hF_eq_E k)]
      set u := (orderedKernelSubspace B_op k).starProjection x
      have huE : u ∈ E k := Submodule.starProjection_apply_mem (orderedKernelSubspace B_op k) x
      rw [hA_on_E k u huE,
        Submodule.starProjection_eq_self_iff.mpr
          (apply_mem_orderedKernelSubspace_of_orth hB_orth k u)]
      exact apply_starProjection_orderedKernelSubspace_eq_self
        (fun j ↦ B.isSelfAdjoint (Sum.inl j)) hB_orth k x
    refine ⟨A, ?_⟩
    apply DiscretePOVM.ext
    ext (k | i) x
    · exact DFunLike.congr_fun (hcoll_eff k) x
    · fin_cases i
      exact DFunLike.congr_fun (collapsedEscape_eq_inr_of_eq hcoll_eff) x

/-- **Theorem 4.3 (`thm:4-3`)**: For a collapsed POVM `B = (B_0, B_1, …, B_esc)` and an ordered
POVM `A`, we have `𝒞(A) = B` if and only if `orderedKernelSubspace A.effects k = ⨅ j < k, ker B_j`
and `P_{E_k} A_k P_{E_k} = B_k` for every `k : ℕ`. -/
theorem collapseMap_eq_iff {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B)
    (A : DiscretePOVM ℕ H) :
    collapseMap A = B ↔
      ∀ k : ℕ,
        orderedKernelSubspace A.effects k =
            orderedKernelSubspace (fun j ↦ B.effects (Sum.inl j)) k ∧
          orderedKernelProj (fun j ↦ B.effects (Sum.inl j)) k * A.effects k *
            orderedKernelProj (fun j ↦ B.effects (Sum.inl j)) k = B.effects (Sum.inl k) := by
  let _ := hB
  constructor
  · intro hAB k
    have heff : ∀ m : ℕ, collapsedEffect A.effects m = B.effects (Sum.inl m) := fun m ↦
      congrFun (congrArg DiscretePOVM.effects hAB) (Sum.inl m)
    have hF_eq : orderedKernelSubspace A.effects k =
        orderedKernelSubspace (fun j ↦ B.effects (Sum.inl j)) k :=
      orderedKernelSubspace_eq_of_collapsedEffect_eq heff k
    refine ⟨hF_eq, ?_⟩
    have hP_eq : orderedKernelProj (fun j ↦ B.effects (Sum.inl j)) k =
        orderedKernelProj A.effects k := by
      rw [orderedKernelProj_def, orderedKernelProj_def, starProjection_congr hF_eq]
    rw [hP_eq]
    exact heff k
  · intro hcond
    have heff : ∀ k : ℕ, collapsedEffect A.effects k = B.effects (Sum.inl k) := by
      intro k
      rcases hcond k with ⟨hF_eq, hcomp⟩
      rw [collapsedEffect_def, orderedKernelProj_def, starProjection_congr hF_eq]
      exact hcomp
    apply DiscretePOVM.ext
    ext (k | i) x
    · exact DFunLike.congr_fun (heff k) x
    · fin_cases i
      exact DFunLike.congr_fun (collapsedEscape_eq_inr_of_eq heff) x

end RangeAndFiber

section Example44

private abbrev C2 := EuclideanSpace ℂ (Fin 2)

private def c2OpOfEntries (a b c d : ℂ) : C2 →L[ℂ] C2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma c2OpOfEntries_apply_zero (a b c d : ℂ) (v : C2) :
    c2OpOfEntries a b c d v 0 = a * v 0 + b * v 1 :=
  rfl

private lemma c2OpOfEntries_apply_one (a b c d : ℂ) (v : C2) :
    c2OpOfEntries a b c d v 1 = c * v 0 + d * v 1 :=
  rfl

private lemma c2OpOfEntries_inner (a b c d : ℂ) (u v : C2) :
    ⟪u, c2OpOfEntries a b c d v⟫_ℂ =
      starRingEnd ℂ (u 0) * (a * v 0 + b * v 1) +
        starRingEnd ℂ (u 1) * (c * v 0 + d * v 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [c2OpOfEntries_apply_zero, c2OpOfEntries_apply_one, mul_comm]

private lemma c2OpOfEntries_isSelfAdjoint {a b c d : ℂ}
    (ha : starRingEnd ℂ a = a) (hd : starRingEnd ℂ d = d) (hbc : starRingEnd ℂ b = c) :
    IsSelfAdjoint (c2OpOfEntries a b c d) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  have h1 : ⟪v, (star (c2OpOfEntries a b c d)) u⟫_ℂ =
      starRingEnd ℂ ⟪u, c2OpOfEntries a b c d v⟫_ℂ := by
    calc
      ⟪v, (star (c2OpOfEntries a b c d)) u⟫_ℂ =
          ⟪v, (c2OpOfEntries a b c d).adjoint u⟫_ℂ := rfl
      _ = ⟪(c2OpOfEntries a b c d) v, u⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right (c2OpOfEntries a b c d) v u
      _ = starRingEnd ℂ ⟪u, c2OpOfEntries a b c d v⟫_ℂ :=
        (inner_conj_symm _ _).symm
  have hcb : starRingEnd ℂ c = b := by
    rw [← hbc]
    exact Complex.conj_conj b
  rw [h1, c2OpOfEntries_inner, c2OpOfEntries_inner, map_add, map_mul, map_mul, map_add, map_add,
    map_mul, map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, ha, hd, hbc, hcb]
  ring

private lemma c2OpOfEntries_nonneg_of_diag {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ c2OpOfEntries (a : ℂ) 0 0 (d : ℂ) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨c2OpOfEntries_isSelfAdjoint (Complex.conj_ofReal a) (Complex.conj_ofReal d)
    (map_zero _), fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.re_to_complex,
    Complex.conj_re, ← RCLike.re_to_complex, c2OpOfEntries_inner]
  have h0 : starRingEnd ℂ (v 0) * ((a : ℂ) * v 0 + 0 * v 1) =
      ((a * Complex.normSq (v 0) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.normSq_apply]; ring
    · simp; ring
  have h1 : starRingEnd ℂ (v 1) * (0 * v 0 + (d : ℂ) * v 1) =
      ((d * Complex.normSq (v 1) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.normSq_apply]; ring
    · simp; ring
  rw [h0, h1, ← Complex.ofReal_add]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact add_nonneg (mul_nonneg ha (Complex.normSq_nonneg _))
    (mul_nonneg hd (Complex.normSq_nonneg _))

private lemma c2OpOfEntries_nonneg_offDiag {s : ℝ} (hs : 0 ≤ s) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    0 ≤ c2OpOfEntries (s : ℂ) ((s * σ : ℝ) : ℂ) ((s * σ : ℝ) : ℂ) ((2 * s : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨c2OpOfEntries_isSelfAdjoint (Complex.conj_ofReal _) (Complex.conj_ofReal _)
    (Complex.conj_ofReal _), fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.re_to_complex,
    Complex.conj_re, ← RCLike.re_to_complex, c2OpOfEntries_inner]
  let w : ℂ := v 0 + (σ : ℂ) * v 1
  have hid : starRingEnd ℂ (v 0) * ((s : ℂ) * v 0 + ((s * σ : ℝ) : ℂ) * v 1) +
      starRingEnd ℂ (v 1) * (((s * σ : ℝ) : ℂ) * v 0 + ((2 * s : ℝ) : ℂ) * v 1) =
      ((s * (Complex.normSq w + Complex.normSq (v 1)) : ℝ) : ℂ) := by
    apply Complex.ext
    · dsimp only [w]
      simp [Complex.normSq_apply]
      linear_combination -s * ((v 1).re ^ 2 + (v 1).im ^ 2) * hσ
    · dsimp only [w]
      simp
      ring
  rw [hid]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact mul_nonneg hs (add_nonneg (Complex.normSq_nonneg w) (Complex.normSq_nonneg (v 1)))

private lemma c2OpOfEntries_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    c2OpOfEntries a₁ b₁ c₁ d₁ + c2OpOfEntries a₂ b₂ c₂ d₂ =
      c2OpOfEntries (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext v i
  fin_cases i <;>
    simp [c2OpOfEntries_apply_zero, c2OpOfEntries_apply_one] <;> ring

private lemma c2OpOfEntries_one :
    c2OpOfEntries 1 0 0 1 = (1 : C2 →L[ℂ] C2) := by
  ext v i
  fin_cases i <;> simp [c2OpOfEntries_apply_zero, c2OpOfEntries_apply_one]

private def example4_4Effects : ℕ → (C2 →L[ℂ] C2)
  | 0 => c2OpOfEntries (1 / 2 : ℝ) 0 0 0
  | 1 => c2OpOfEntries 0 0 0 (1 / 2 : ℝ)
  | 2 => c2OpOfEntries (1 / 2 : ℝ) 0 0 (1 / 2 : ℝ)
  | _ + 3 => 0

private def example4_4Effects' : ℕ → (C2 →L[ℂ] C2)
  | 0 => c2OpOfEntries (1 / 2 : ℝ) 0 0 0
  | 1 => c2OpOfEntries (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 2 : ℝ)
  | 2 => c2OpOfEntries (1 / 4 : ℝ) (-1 / 4 : ℝ) (-1 / 4 : ℝ) (1 / 2 : ℝ)
  | _ + 3 => 0

/-- First ordered POVM `A = ((1/2) P_0, (1/2) P_1, (1/2) I, 0, …)` on `EuclideanSpace ℂ (Fin 2)`
from Example 4.4 (`povm.tex`, Section 4). -/
def example4_4POVM : DiscretePOVM ℕ (EuclideanSpace ℂ (Fin 2)) where
  effects := example4_4Effects
  nonneg := by
    rintro (_ | _ | _ | k)
    · exact c2OpOfEntries_nonneg_of_diag (by norm_num) le_rfl
    · exact c2OpOfEntries_nonneg_of_diag le_rfl (by norm_num)
    · exact c2OpOfEntries_nonneg_of_diag (by norm_num) (by norm_num)
    · exact le_rfl
  hasSum_id v := by
    have hfin : HasSum (fun i : Fin 3 ↦ example4_4Effects i.1 v)
        (∑ i : Fin 3, example4_4Effects i.1 v) := hasSum_fintype _
    have hsum3 : (∑ i : Fin 3, example4_4Effects i.1) = (1 : C2 →L[ℂ] C2) := by
      rw [Fin.sum_univ_three]
      dsimp only [example4_4Effects]
      rw [c2OpOfEntries_add, c2OpOfEntries_add]
      norm_num
      exact c2OpOfEntries_one
    have hval : (∑ i : Fin 3, example4_4Effects i.1 v) = v := by
      have h := DFunLike.congr_fun hsum3 v
      simpa [sum_apply] using h
    rw [hval] at hfin
    change HasSum ((fun k ↦ example4_4Effects k v) ∘ Fin.val) v at hfin
    refine (Function.Injective.hasSum_iff Fin.val_injective ?_).mp hfin
    intro k hk
    have hge : 3 ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hk ⟨⟨k, hlt⟩, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    simp [Nat.add_comm 3 m, example4_4Effects]

/-- Second ordered POVM `A' = ((1/2) P_0, [[1/4, 1/4], [1/4, 1/2]], [[1/4, -1/4], [-1/4, 1/2]],
0, …)` on `EuclideanSpace ℂ (Fin 2)` from Example 4.4 (`povm.tex`, Section 4). -/
def example4_4POVM' : DiscretePOVM ℕ (EuclideanSpace ℂ (Fin 2)) where
  effects := example4_4Effects'
  nonneg := by
    rintro (_ | _ | _ | k)
    · exact c2OpOfEntries_nonneg_of_diag (by norm_num) le_rfl
    · have heq : example4_4Effects' 1 =
          c2OpOfEntries ((1 / 4 : ℝ) : ℂ) (((1 / 4 : ℝ) * (1 : ℝ) : ℝ) : ℂ)
            (((1 / 4 : ℝ) * (1 : ℝ) : ℝ) : ℂ) ((2 * (1 / 4 : ℝ) : ℝ) : ℂ) := by
        ext v i
        fin_cases i <;>
          simp [example4_4Effects', c2OpOfEntries_apply_zero, c2OpOfEntries_apply_one]
        norm_num
      rw [heq]
      exact c2OpOfEntries_nonneg_offDiag (s := 1 / 4) (by norm_num) 1 (by norm_num)
    · have heq : example4_4Effects' 2 =
          c2OpOfEntries ((1 / 4 : ℝ) : ℂ) (((1 / 4 : ℝ) * (-1 : ℝ) : ℝ) : ℂ)
            (((1 / 4 : ℝ) * (-1 : ℝ) : ℝ) : ℂ) ((2 * (1 / 4 : ℝ) : ℝ) : ℂ) := by
        ext v i
        fin_cases i
        · simp [example4_4Effects', c2OpOfEntries_apply_zero]; norm_num
        · simp [example4_4Effects', c2OpOfEntries_apply_one]; norm_num
      rw [heq]
      exact c2OpOfEntries_nonneg_offDiag (s := 1 / 4) (by norm_num) (-1) (by norm_num)
    · exact le_rfl
  hasSum_id v := by
    have hfin : HasSum (fun i : Fin 3 ↦ example4_4Effects' i.1 v)
        (∑ i : Fin 3, example4_4Effects' i.1 v) := hasSum_fintype _
    have hsum3 : (∑ i : Fin 3, example4_4Effects' i.1) = (1 : C2 →L[ℂ] C2) := by
      rw [Fin.sum_univ_three]
      dsimp only [example4_4Effects']
      rw [c2OpOfEntries_add, c2OpOfEntries_add]
      norm_num
      exact c2OpOfEntries_one
    have hval : (∑ i : Fin 3, example4_4Effects' i.1 v) = v := by
      have h := DFunLike.congr_fun hsum3 v
      simpa [sum_apply] using h
    rw [hval] at hfin
    change HasSum ((fun k ↦ example4_4Effects' k v) ∘ Fin.val) v at hfin
    refine (Function.Injective.hasSum_iff Fin.val_injective ?_).mp hfin
    intro k hk
    have hge : 3 ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hk ⟨⟨k, hlt⟩, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    simp [Nat.add_comm 3 m, example4_4Effects']

private lemma ker_example4_4_zero_inf_one :
    (example4_4Effects 0).ker ⊓ (example4_4Effects 1).ker = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv
  have hv0 : v 0 = 0 := by
    have h0 := congrArg (fun u : C2 ↦ u 0) hv.1
    change ((1 / 2 : ℝ) : ℂ) * v 0 + 0 * v 1 = 0 at h0
    simpa using h0
  have hv1 : v 1 = 0 := by
    have h1 := congrArg (fun u : C2 ↦ u 1) hv.2
    change 0 * v 0 + ((1 / 2 : ℝ) : ℂ) * v 1 = 0 at h1
    simpa using h1
  ext i
  fin_cases i <;> simp [hv0, hv1]

private lemma ker_example4_4'_zero_inf_one :
    (example4_4Effects' 0).ker ⊓ (example4_4Effects' 1).ker = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv
  have hv0 : v 0 = 0 := by
    have h0 := congrArg (fun u : C2 ↦ u 0) hv.1
    change ((1 / 2 : ℝ) : ℂ) * v 0 + 0 * v 1 = 0 at h0
    simpa using h0
  have hv1 : v 1 = 0 := by
    have h1 := congrArg (fun u : C2 ↦ u 1) hv.2
    change ((1 / 4 : ℝ) : ℂ) * v 0 + ((1 / 2 : ℝ) : ℂ) * v 1 = 0 at h1
    rw [hv0] at h1
    simpa using h1
  ext i
  fin_cases i <;> simp [hv0, hv1]

private lemma starProjection_eq_zero_of_mem_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K : Submodule ℂ H} [K.HasOrthogonalProjection] {w : H}
    (hw : w ∈ Kᗮ) :
    K.starProjection w = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have h1 : ⟪w - K.starProjection w, K.starProjection w⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero w (K.starProjection w)
      (Submodule.starProjection_apply_mem K w)
  have h2 : ⟪w, K.starProjection w⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal K w).mp hw _ (Submodule.starProjection_apply_mem K w), map_zero]
  rw [inner_sub_left, h2, zero_sub, neg_eq_zero] at h1
  exact h1

private lemma starProjection_ker_example4_4_zero :
    ((example4_4Effects 0).ker).starProjection = c2OpOfEntries 0 0 0 1 := by
  apply ContinuousLinearMap.ext
  intro v
  set u := c2OpOfEntries 0 0 0 1 v
  have hmem : u ∈ (example4_4Effects 0).ker := by
    change example4_4Effects 0 u = 0
    ext i
    fin_cases i <;>
      simp [u, example4_4Effects, c2OpOfEntries_apply_zero, c2OpOfEntries_apply_one]
  have horth : v - u ∈ (example4_4Effects 0).kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw0 : w 0 = 0 := by
      have h0 := congrArg (fun u' : C2 ↦ u' 0) hw
      change ((1 / 2 : ℝ) : ℂ) * w 0 + 0 * w 1 = 0 at h0
      simpa using h0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [u, hw0, c2OpOfEntries_apply_one]
  calc
    ((example4_4Effects 0).ker).starProjection v =
        ((example4_4Effects 0).ker).starProjection (u + (v - u)) := by rw [add_sub_cancel]
    _ = ((example4_4Effects 0).ker).starProjection u +
          ((example4_4Effects 0).ker).starProjection (v - u) := map_add _ _ _
    _ = u + 0 := by
      rw [Submodule.starProjection_eq_self_iff.mpr hmem,
        starProjection_eq_zero_of_mem_orthogonal horth]
    _ = u := add_zero u

private lemma c2OpOfEntries_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    c2OpOfEntries a₁ b₁ c₁ d₁ * c2OpOfEntries a₂ b₂ c₂ d₂ =
      c2OpOfEntries (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext v i
  fin_cases i <;>
    simp [c2OpOfEntries_apply_zero, c2OpOfEntries_apply_one] <;> ring

private lemma collapsedEffect_example4_4_eq (k : ℕ) :
    collapsedEffect example4_4POVM.effects k = collapsedEffect example4_4POVM'.effects k := by
  match k with
  | 0 =>
    simp [example4_4POVM, example4_4POVM', example4_4Effects, example4_4Effects']
  | 1 =>
    have hF1 : orderedKernelSubspace example4_4POVM.effects 1 = (example4_4Effects 0).ker := by
      rw [orderedKernelSubspace_succ, orderedKernelSubspace_zero, top_inf_eq]
      rfl
    have hF1' : orderedKernelSubspace example4_4POVM'.effects 1 = (example4_4Effects 0).ker := by
      rw [orderedKernelSubspace_succ, orderedKernelSubspace_zero, top_inf_eq]
      rfl
    rw [collapsedEffect_def, collapsedEffect_def, orderedKernelProj_def, orderedKernelProj_def,
      starProjection_congr hF1, starProjection_congr hF1', starProjection_ker_example4_4_zero]
    change c2OpOfEntries 0 0 0 1 * example4_4Effects 1 * c2OpOfEntries 0 0 0 1 =
      c2OpOfEntries 0 0 0 1 * example4_4Effects' 1 * c2OpOfEntries 0 0 0 1
    dsimp only [example4_4Effects, example4_4Effects']
    rw [c2OpOfEntries_mul, c2OpOfEntries_mul, c2OpOfEntries_mul, c2OpOfEntries_mul]
    congr 1 <;> ring
  | m + 2 =>
    have hF2 : orderedKernelSubspace example4_4POVM.effects 2 = ⊥ := by
      rw [orderedKernelSubspace_succ, orderedKernelSubspace_succ, orderedKernelSubspace_zero,
        top_inf_eq]
      exact ker_example4_4_zero_inf_one
    have hF2' : orderedKernelSubspace example4_4POVM'.effects 2 = ⊥ := by
      rw [orderedKernelSubspace_succ, orderedKernelSubspace_succ, orderedKernelSubspace_zero,
        top_inf_eq]
      exact ker_example4_4'_zero_inf_one
    have hFm : orderedKernelSubspace example4_4POVM.effects (m + 2) = ⊥ :=
      le_bot_iff.mp
        (hF2 ▸ antitone_orderedKernelSubspace example4_4POVM.effects (Nat.le_add_left 2 m))
    have hFm' : orderedKernelSubspace example4_4POVM'.effects (m + 2) = ⊥ :=
      le_bot_iff.mp
        (hF2' ▸ antitone_orderedKernelSubspace example4_4POVM'.effects (Nat.le_add_left 2 m))
    rw [collapsedEffect_def, collapsedEffect_def, orderedKernelProj_def, orderedKernelProj_def,
      starProjection_congr hFm, starProjection_congr hFm']
    simp

/-- **Example 4.4 (`Example 4.4`, `povm.tex`, Section 4)**: on `EuclideanSpace ℂ (Fin 2)`, the
diagonal ordered POVM `example4_4POVM` and the coherently coupled ordered POVM `example4_4POVM'`
are distinct (`example4_4POVM ≠ example4_4POVM'`) yet lie in the same fiber of the collapse map
(`collapseMap example4_4POVM = collapseMap example4_4POVM'`). -/
theorem example4_4_c2_fiber :
    example4_4POVM ≠ example4_4POVM' ∧
      collapseMap example4_4POVM = collapseMap example4_4POVM' := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 : example4_4POVM.effects 1 (EuclideanSpace.single 0 1) 0 =
        example4_4POVM'.effects 1 (EuclideanSpace.single 0 1) 0 :=
      congrArg (fun f : C2 →L[ℂ] C2 ↦ f (EuclideanSpace.single 0 1) 0)
        (congrFun (congrArg DiscretePOVM.effects heq) 1)
    change (0 : ℂ) * 1 + 0 * 0 = ((1 / 4 : ℝ) : ℂ) * 1 + ((1 / 4 : ℝ) : ℂ) * 0 at h1
    norm_num at h1
  · apply DiscretePOVM.ext
    funext idx
    rcases idx with k | i
    · exact collapsedEffect_example4_4_eq k
    · fin_cases i
      exact collapsedEscape_eq_inr_of_eq (A := example4_4POVM)
        (B := collapseMap example4_4POVM') collapsedEffect_example4_4_eq

end Example44

section Proposition45

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isClosed_range_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsClosed (P.range : Set H) := by
  have heq : (P.range : Set H) = ((1 - P).ker : Set H) := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y, P y = x) ↔ x - P x = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact (DFunLike.congr_fun hP.isIdempotentElem y).symm
    · intro hx
      exact ⟨x, hx.symm⟩
  rw [heq]
  exact (1 - P).isClosed_ker

local instance instCompleteSpaceSupportProjectionRange (T : H →L[ℂ] H) :
    CompleteSpace ↥T.supportProjection.range :=
  (isClosed_range_of_isStarProjection
    (ContinuousLinearMap.isStarProjection_supportProjection T)).completeSpace_coe

private def pairRangeProj {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range] :
    H →L[ℂ] WithLp 2 (↥S₀.range × ↥S₁.range) :=
  WithLp.inlL 2 ℂ ↥S₀.range ↥S₁.range ∘L S₀.range.orthogonalProjectionOnto +
    WithLp.inrL 2 ℂ ↥S₀.range ↥S₁.range ∘L S₁.range.orthogonalProjectionOnto

omit [CompleteSpace H] in
private lemma pairRangeProj_apply {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range] (x : H) :
    (pairRangeProj (S₀ := S₀) (S₁ := S₁)) x =
      WithLp.toLp 2 (S₀.range.orthogonalProjectionOnto x, S₁.range.orthogonalProjectionOnto x) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [pairRangeProj]

private lemma adjoint_pairRangeProj_apply {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range]
    (u : WithLp 2 (↥S₀.range × ↥S₁.range)) :
    (pairRangeProj (S₀ := S₀) (S₁ := S₁)).adjoint u = (u.fst : H) + (u.snd : H) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, pairRangeProj_apply, WithLp.prod_inner_apply,
    inner_add_right]
  have h0 : ⟪x - S₀.range.starProjection x, (u.fst : H)⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero x (u.fst : H) u.fst.2
  have h1 : ⟪x - S₁.range.starProjection x, (u.snd : H)⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero x (u.snd : H) u.snd.2
  rw [inner_sub_left, sub_eq_zero] at h0 h1
  change ⟪(S₀.range.starProjection x : H), (u.fst : H)⟫_ℂ +
      ⟪(S₁.range.starProjection x : H), (u.snd : H)⟫_ℂ =
    ⟪x, (u.fst : H)⟫_ℂ + ⟪x, (u.snd : H)⟫_ℂ
  rw [h0, h1]

private lemma starProjection_range_eq_of_isStarProjection {P : H →L[ℂ] H}
    (hP : IsStarProjection P) [CompleteSpace ↥P.range] :
    P.range.starProjection = P := by
  ext x
  have hmem : P x ∈ P.range := ⟨x, rfl⟩
  have h1 : P.range.starProjection (P x) = P x :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have horth : x - P x ∈ P.rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rcases hy with ⟨z, rfl⟩
    have hadj : P.adjoint = P := hP.isSelfAdjoint
    have hPP : P (P z) = P z := DFunLike.congr_fun hP.isIdempotentElem z
    have hPPx : P (P x) = P x := DFunLike.congr_fun hP.isIdempotentElem x
    calc
      ⟪P z, x - P x⟫_ℂ = ⟪P (P z), x - P x⟫_ℂ := by rw [hPP]
      _ = ⟪P.adjoint (P z), x - P x⟫_ℂ := by rw [hadj]
      _ = ⟪P z, P (x - P x)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left P (x - P x) (P z)
      _ = 0 := by rw [map_sub, hPPx, sub_self, inner_zero_right]
  have h2 : P.range.starProjection (x - P x) = 0 :=
    starProjection_eq_zero_of_mem_orthogonal horth
  rw [map_sub, sub_eq_zero] at h2
  rw [h2, h1]

omit [CompleteSpace H] in
private lemma orthogonalProjectionOnto_range_coe {P : H →L[ℂ] H}
    [CompleteSpace ↥P.range] (u : ↥P.range) :
    P.range.orthogonalProjectionOnto (u : H) = u := by
  apply Subtype.ext
  change P.range.starProjection (u : H) = (u : H)
  exact Submodule.starProjection_eq_self_iff.mpr u.2

private lemma orthogonalProjectionOnto_range_coe_eq_zero_of_mul_eq_zero
    {S₀ S₁ : H →L[ℂ] H} (hS₀ : IsStarProjection S₀)
    (horth : S₀ * S₁ = 0) [CompleteSpace ↥S₀.range]
    (v : ↥S₁.range) :
    S₀.range.orthogonalProjectionOnto (v : H) = 0 := by
  apply Subtype.ext
  change S₀.range.starProjection (v : H) = 0
  rw [starProjection_range_eq_of_isStarProjection hS₀]
  rcases v.2 with ⟨y, hy⟩
  rw [← hy]
  exact DFunLike.congr_fun horth y

private def liftPairBlock {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range]
    (M : WithLp 2 (↥S₀.range × ↥S₁.range) →L[ℂ] WithLp 2 (↥S₀.range × ↥S₁.range)) :
    H →L[ℂ] H :=
  (pairRangeProj (S₀ := S₀) (S₁ := S₁)).adjoint ∘L M ∘L
    (pairRangeProj (S₀ := S₀) (S₁ := S₁))

private lemma liftPairBlock_nonneg {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range]
    {M : WithLp 2 (↥S₀.range × ↥S₁.range) →L[ℂ] WithLp 2 (↥S₀.range × ↥S₁.range)}
    (hM : 0 ≤ M) :
    0 ≤ liftPairBlock (S₀ := S₀) (S₁ := S₁) M := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).conj_adjoint
    (pairRangeProj (S₀ := S₀) (S₁ := S₁)).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint] at hpos
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos

private lemma liftPairBlock_blockOp_apply {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range]
    (A₁₁ : ↥S₀.range →L[ℂ] ↥S₀.range) (A₁₂ : ↥S₁.range →L[ℂ] ↥S₀.range)
    (A₂₁ : ↥S₀.range →L[ℂ] ↥S₁.range) (A₂₂ : ↥S₁.range →L[ℂ] ↥S₁.range) (x : H) :
    liftPairBlock (S₀ := S₀) (S₁ := S₁) (ContinuousLinearMap.blockOp A₁₁ A₁₂ A₂₁ A₂₂) x =
      ((A₁₁ (S₀.range.orthogonalProjectionOnto x) +
          A₁₂ (S₁.range.orthogonalProjectionOnto x) : ↥S₀.range) : H) +
        ((A₂₁ (S₀.range.orthogonalProjectionOnto x) +
          A₂₂ (S₁.range.orthogonalProjectionOnto x) : ↥S₁.range) : H) := by
  change (pairRangeProj (S₀ := S₀) (S₁ := S₁)).adjoint
    (ContinuousLinearMap.blockOp A₁₁ A₁₂ A₂₁ A₂₂ (pairRangeProj (S₀ := S₀) (S₁ := S₁) x)) = _
  rw [pairRangeProj_apply, ContinuousLinearMap.blockOp_apply, adjoint_pairRangeProj_apply]
  rfl

private lemma liftPairBlock_add {S₀ S₁ : H →L[ℂ] H}
    [CompleteSpace ↥S₀.range] [CompleteSpace ↥S₁.range]
    (M₁ M₂ : WithLp 2 (↥S₀.range × ↥S₁.range) →L[ℂ] WithLp 2 (↥S₀.range × ↥S₁.range)) :
    liftPairBlock (S₀ := S₀) (S₁ := S₁) (M₁ + M₂) =
      liftPairBlock (S₀ := S₀) (S₁ := S₁) M₁ + liftPairBlock (S₀ := S₀) (S₁ := S₁) M₂ := by
  ext x
  simp [liftPairBlock]

private lemma subtypeL_comp_compressionSubmodule_of_support {P T : H →L[ℂ] H}
    (hP : IsStarProjection P) (hPT : P * T * P = T) [CompleteSpace ↥P.range] :
    P.range.subtypeL ∘L ContinuousLinearMap.compressionSubmodule P.range T ∘L
      P.range.orthogonalProjectionOnto = T := by
  ext x
  change P.range.starProjection (T (P.range.starProjection x)) = T x
  rw [starProjection_range_eq_of_isStarProjection hP]
  exact DFunLike.congr_fun hPT x

private def prop45Effects (B_op L : ℕ → (H →L[ℂ] H)) (lift₁ lift₂ : H →L[ℂ] H) :
    ℕ → (H →L[ℂ] H)
  | 0 => B_op 0
  | 1 => lift₁
  | 2 => B_op 2 + lift₂
  | k + 3 => B_op (k + 3) + L (k + 2)

/-- **Proposition 4.5 (`prop:4-5`)**: Given a collapsed POVM `B = (B_0, B_1, …, B_esc)` with
support projections `S_k = (B_k).supportProjection` and residual defects `L_k = S_k - B_k`, any
positive operator `C` on `S_0 H` (`0 ≤ C ≤ compressionSubmodule S_0.range L_0`) and nonzero
operator `X : S_0 H →L[ℂ] S_1 H` such that both `2 × 2` block operators
`[[C, X†], [X, compressionSubmodule S_1.range B_1]]` and
`[[compressionSubmodule S_0.range L_0 - C, -X†], [-X, compressionSubmodule S_1.range L_1]]`
are positive on `S_0 H ⊕ S_1 H` yield an ordered POVM `A` in the collapse fiber `𝒞(A) = B`
whose second coordinate `A_1` has a nonzero off-diagonal component `S_1 A_1 S_0 ≠ 0`. -/
theorem exists_offDiagonal_realization_in_fiber
    {B : DiscretePOVM (ℕ ⊕ Fin 1) H} (hB : IsCollapsedPOVM B)
    {C : ↥(B.effects (Sum.inl 0)).supportProjection.range →L[ℂ]
      ↥(B.effects (Sum.inl 0)).supportProjection.range}
    {X : ↥(B.effects (Sum.inl 0)).supportProjection.range →L[ℂ]
      ↥(B.effects (Sum.inl 1)).supportProjection.range}
    (hC0 : 0 ≤ C)
    (hCL : C ≤ ContinuousLinearMap.compressionSubmodule
      (B.effects (Sum.inl 0)).supportProjection.range
      ((B.effects (Sum.inl 0)).supportProjection - B.effects (Sum.inl 0)))
    (hX : X ≠ 0)
    (hM₁ : 0 ≤ ContinuousLinearMap.blockOp C X.adjoint X
      (ContinuousLinearMap.compressionSubmodule
        (B.effects (Sum.inl 1)).supportProjection.range (B.effects (Sum.inl 1))))
    (hM₂ : 0 ≤ ContinuousLinearMap.blockOp
      (ContinuousLinearMap.compressionSubmodule
        (B.effects (Sum.inl 0)).supportProjection.range
        ((B.effects (Sum.inl 0)).supportProjection - B.effects (Sum.inl 0)) - C)
      (-X.adjoint) (-X)
      (ContinuousLinearMap.compressionSubmodule
        (B.effects (Sum.inl 1)).supportProjection.range
        ((B.effects (Sum.inl 1)).supportProjection - B.effects (Sum.inl 1)))) :
    ∃ A : DiscretePOVM ℕ H,
      collapseMap A = B ∧
        (B.effects (Sum.inl 1)).supportProjection * A.effects 1 *
          (B.effects (Sum.inl 0)).supportProjection ≠ 0 := by
  let _ := hC0
  let _ := hCL
  have ⟨hB_orth, hB_sum⟩ := (isCollapsedPOVM_iff B).mp hB
  let B_op : ℕ → (H →L[ℂ] H) := fun k ↦ B.effects (Sum.inl k)
  let S : ℕ → (H →L[ℂ] H) := fun k ↦ (B.effects (Sum.inl k)).supportProjection
  let L : ℕ → (H →L[ℂ] H) := fun k ↦ S k - B_op k
  have hB_le_S : ∀ k : ℕ, B_op k ≤ S k := fun k ↦
    ContinuousLinearMap.le_supportProjection_of_isPositive_of_norm_le_one
      (B.nonneg (Sum.inl k)) (B.isPositiveContraction (Sum.inl k)).norm_le_one
  have hS_proj : ∀ k : ℕ, IsStarProjection (S k) := fun k ↦
    ContinuousLinearMap.isStarProjection_supportProjection (B.effects (Sum.inl k))
  have hS_orth : ∀ i j : ℕ, i ≠ j → S i * S j = 0 := fun i j hij ↦
    (ContinuousLinearMap.supportProjection_comp_eq_zero_iff
      (B.isSelfAdjoint (Sum.inl i)) (B.isSelfAdjoint (Sum.inl j))).mpr (hB_orth i j hij)
  have hSBS : ∀ k : ℕ, S k * B_op k * S k = B_op k := fun k ↦ by
    rw [ContinuousLinearMap.supportProjection_comp_self_of_isSelfAdjoint
      (B.isSelfAdjoint (Sum.inl k)),
      ContinuousLinearMap.self_comp_supportProjection_of_isSelfAdjoint
        (B.isSelfAdjoint (Sum.inl k))]
  have hSLS : ∀ k : ℕ, S k * L k * S k = L k := fun k ↦ by
    dsimp only [L]
    have hSS : S k * S k = S k := (hS_proj k).isIdempotentElem
    calc
      S k * (S k - B_op k) * S k = S k * S k * S k - S k * B_op k * S k := by noncomm_ring
      _ = S k - B_op k := by rw [hSS, hSS, hSBS k]
  let M_A1 := ContinuousLinearMap.blockOp C X.adjoint X
    (ContinuousLinearMap.compressionSubmodule
      (B.effects (Sum.inl 1)).supportProjection.range (B_op 1))
  let M_A2 := ContinuousLinearMap.blockOp
    (ContinuousLinearMap.compressionSubmodule
      (B.effects (Sum.inl 0)).supportProjection.range (L 0) - C) (-X.adjoint) (-X)
    (ContinuousLinearMap.compressionSubmodule
      (B.effects (Sum.inl 1)).supportProjection.range (L 1))
  let lift₁ := liftPairBlock
    (S₀ := (B.effects (Sum.inl 0)).supportProjection)
    (S₁ := (B.effects (Sum.inl 1)).supportProjection) M_A1
  let lift₂ := liftPairBlock
    (S₀ := (B.effects (Sum.inl 0)).supportProjection)
    (S₁ := (B.effects (Sum.inl 1)).supportProjection) M_A2
  have hlift_sum : lift₁ + lift₂ = L 0 + S 1 := by
    dsimp only [lift₁, lift₂]
    rw [← liftPairBlock_add]
    have hM_sum : M_A1 + M_A2 =
        ContinuousLinearMap.blockOp
          (ContinuousLinearMap.compressionSubmodule
            (B.effects (Sum.inl 0)).supportProjection.range (L 0)) 0 0
          (ContinuousLinearMap.compressionSubmodule
            (B.effects (Sum.inl 1)).supportProjection.range (S 1)) := by
      dsimp only [M_A1, M_A2]
      rw [← ContinuousLinearMap.blockOp_add]
      congr 1
      · abel
      · abel
      · abel
      · ext u
        simp [L]
    rw [hM_sum]
    ext x
    rw [liftPairBlock_blockOp_apply]
    simp only [zero_apply, add_zero, zero_add, add_apply]
    have hL0 : ((ContinuousLinearMap.compressionSubmodule
        (B.effects (Sum.inl 0)).supportProjection.range (L 0)
        ((B.effects (Sum.inl 0)).supportProjection.range.orthogonalProjectionOnto x) :
          ↥(B.effects (Sum.inl 0)).supportProjection.range) : H) = L 0 x :=
      DFunLike.congr_fun
        (subtypeL_comp_compressionSubmodule_of_support (hS_proj 0) (hSLS 0)) x
    have hS1 : ((ContinuousLinearMap.compressionSubmodule
        (B.effects (Sum.inl 1)).supportProjection.range (S 1)
        ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto x) :
          ↥(B.effects (Sum.inl 1)).supportProjection.range) : H) = S 1 x :=
      DFunLike.congr_fun
        (subtypeL_comp_compressionSubmodule_of_support (hS_proj 1)
          (by rw [(hS_proj 1).isIdempotentElem, (hS_proj 1).isIdempotentElem])) x
    rw [hL0, hS1]
  let A_fun : ℕ → (H →L[ℂ] H) := prop45Effects B_op L lift₁ lift₂
  have hA_nonneg : ∀ k : ℕ, 0 ≤ A_fun k := by
    rintro (_ | _ | _ | k)
    · exact B.nonneg (Sum.inl 0)
    · exact liftPairBlock_nonneg hM₁
    · exact add_nonneg (B.nonneg (Sum.inl 2)) (liftPairBlock_nonneg hM₂)
    · exact add_nonneg (B.nonneg (Sum.inl (k + 3))) (sub_nonneg.mpr (hB_le_S (k + 2)))
  have hA_sum3 : ∑ k ∈ Finset.range 3, A_fun k = S 0 + S 1 + B_op 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change B_op 0 + lift₁ + (B_op 2 + lift₂) = S 0 + S 1 + B_op 2
    calc
      B_op 0 + lift₁ + (B_op 2 + lift₂) = B_op 0 + (lift₁ + lift₂) + B_op 2 := by abel
      _ = B_op 0 + (L 0 + S 1) + B_op 2 := by rw [hlift_sum]
      _ = S 0 + S 1 + B_op 2 := by dsimp only [L]; abel
  have hA_partial : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 3), A_fun k = (∑ k ∈ Finset.range (N + 2), S k) + B_op (N + 2) := by
    intro N
    induction N with
    | zero => rw [hA_sum3, Finset.sum_range_succ, Finset.sum_range_one]
    | succ N ih =>
      rw [Finset.sum_range_succ _ (N + 3), ih, Finset.sum_range_succ _ (N + 2)]
      change (∑ k ∈ Finset.range (N + 2), S k) + B_op (N + 2) + (B_op (N + 3) + L (N + 2)) =
        (∑ k ∈ Finset.range (N + 2), S k) + S (N + 2) + B_op (N + 3)
      dsimp only [L]
      abel
  have hA_sum_le_one : ∀ M : ℕ, ∑ k ∈ Finset.range M, A_fun k ≤ 1 := by
    rintro (_ | _ | _ | N)
    · simp
    · rw [Finset.sum_range_one]
      exact B.le_one (Sum.inl 0)
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h01 : A_fun 0 + A_fun 1 ≤ S 0 + S 1 := by
        change B_op 0 + lift₁ ≤ S 0 + S 1
        have h1 : B_op 0 + lift₁ ≤ B_op 0 + (lift₁ + lift₂) :=
          add_le_add_right (le_add_of_nonneg_right (liftPairBlock_nonneg hM₂)) _
        rw [hlift_sum] at h1
        have h2 : B_op 0 + (L 0 + S 1) = S 0 + S 1 := by dsimp only [L]; abel
        rwa [h2] at h1
      have hproj_sum : IsStarProjection (∑ k ∈ Finset.range 2, S k) :=
        isStarProjection_finset_sum_supportProjection
          (fun k ↦ B.isSelfAdjoint (Sum.inl k)) hB_orth (Finset.range 2)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hproj_sum
      exact h01.trans (IsPositiveContraction.of_isStarProjection (H := H) hproj_sum).le_one
    · rw [hA_partial N]
      have hle : (∑ k ∈ Finset.range (N + 2), S k) + B_op (N + 2) ≤
          ∑ k ∈ Finset.range (N + 3), S k := by
        rw [Finset.sum_range_succ (fun k ↦ S k) (N + 2)]
        exact add_le_add_right (hB_le_S (N + 2)) _
      have hproj_sum : IsStarProjection (∑ k ∈ Finset.range (N + 3), S k) :=
        isStarProjection_finset_sum_supportProjection
          (fun k ↦ B.isSelfAdjoint (Sum.inl k)) hB_orth (Finset.range (N + 3))
      exact hle.trans (IsPositiveContraction.of_isStarProjection (H := H) hproj_sum).le_one
  have hA_hasSum : ∀ x : H, HasSum (fun k : ℕ ↦ A_fun k x) x := by
    intro x
    have hsumm := summable_apply_of_sum_le_one hA_nonneg hA_sum_le_one x
    have htend1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 3), A_fun k x) atTop
        (𝓝 (∑' k : ℕ, A_fun k x)) :=
      hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
    have hB_zero := tendsto_apply_zero_of_hasSum_supportProjection
      (fun k ↦ B.isSelfAdjoint (Sum.inl k))
      (fun k ↦ (B.isPositiveContraction (Sum.inl k)).norm_le_one) hB_sum x
    have htend2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 3), A_fun k x) atTop (𝓝 x) := by
      have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 3), A_fun k x) =
          fun N ↦ (∑ k ∈ Finset.range (N + 2), S k x) + B_op (N + 2) x := by
        ext N
        have hN := DFunLike.congr_fun (hA_partial N) x
        simpa [sum_apply] using hN
      rw [heq]
      have hadd := ((hB_sum x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).add
        (hB_zero.comp (tendsto_add_atTop_nat 2))
      rwa [add_zero] at hadd
    have htsum_eq : ∑' k : ℕ, A_fun k x = x := tendsto_nhds_unique htend1 htend2
    simpa [htsum_eq] using hsumm.hasSum
  let A : DiscretePOVM ℕ H :=
    { effects := A_fun
      nonneg := hA_nonneg
      hasSum_id := hA_hasSum }
  let E : ℕ → Submodule ℂ H := orderedKernelSubspace B_op
  have h_proj0_zero_of_mem_E1 : ∀ x ∈ E 1,
      (B.effects (Sum.inl 0)).supportProjection.range.orthogonalProjectionOnto x = 0 := by
    intro x hx
    change x ∈ orderedKernelSubspace B_op 1 at hx
    rw [orderedKernelSubspace_succ] at hx
    have hS0x : (B.effects (Sum.inl 0)).supportProjection x = 0 :=
      (supportProjection_apply_eq_zero_iff_of_isSelfAdjoint
        (B.isSelfAdjoint (Sum.inl 0)) x).mpr hx.2
    apply Subtype.ext
    change (B.effects (Sum.inl 0)).supportProjection.range.starProjection x = 0
    rw [starProjection_range_eq_of_isStarProjection (hS_proj 0)]
    exact hS0x
  have h_proj1_zero_of_mem_E2 : ∀ x ∈ E 2,
      (B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto x = 0 := by
    intro x hx
    change x ∈ orderedKernelSubspace B_op 2 at hx
    rw [orderedKernelSubspace_succ] at hx
    have hS1x : (B.effects (Sum.inl 1)).supportProjection x = 0 :=
      (supportProjection_apply_eq_zero_iff_of_isSelfAdjoint
        (B.isSelfAdjoint (Sum.inl 1)) x).mpr hx.2
    apply Subtype.ext
    change (B.effects (Sum.inl 1)).supportProjection.range.starProjection x = 0
    rw [starProjection_range_eq_of_isStarProjection (hS_proj 1)]
    exact hS1x
  have h_lift1_on_E1 : ∀ x ∈ E 1,
      lift₁ x =
        ((X.adjoint ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto x) :
            ↥(B.effects (Sum.inl 0)).supportProjection.range) : H) +
          B_op 1 x := by
    intro x hx
    dsimp only [lift₁, M_A1]
    rw [liftPairBlock_blockOp_apply, h_proj0_zero_of_mem_E1 x hx, map_zero, zero_add, map_zero,
      zero_add]
    congr 1
    exact DFunLike.congr_fun
      (subtypeL_comp_compressionSubmodule_of_support (hS_proj 1) (hSBS 1)) x
  have h_lift2_on_E2 : ∀ x ∈ E 2, lift₂ x = 0 := by
    intro x hx
    have hx1 : x ∈ E 1 := by
      change x ∈ orderedKernelSubspace B_op 2 at hx
      rw [orderedKernelSubspace_succ] at hx
      exact hx.1
    dsimp only [lift₂, M_A2]
    rw [liftPairBlock_blockOp_apply, h_proj0_zero_of_mem_E1 x hx1, h_proj1_zero_of_mem_E2 x hx]
    simp
  have h_step : ∀ k : ℕ,
      orderedKernelSubspace A.effects k = E k →
        orderedKernelSubspace A.effects (k + 1) = E (k + 1) ∧
          orderedKernelProj B_op k * A.effects k * orderedKernelProj B_op k = B_op k := by
    intro k hk
    match k with
    | 0 =>
      refine ⟨?_, ?_⟩
      · rw [orderedKernelSubspace_succ, hk]
        exact (orderedKernelSubspace_succ B_op 0).symm
      · rw [orderedKernelProj_zero, one_mul, mul_one]
        rfl
    | 1 =>
      have hker1 : ∀ x ∈ E 1, A.effects 1 x = 0 ↔ B_op 1 x = 0 := by
        intro x hx
        change lift₁ x = 0 ↔ B_op 1 x = 0
        rw [h_lift1_on_E1 x hx]
        constructor
        · intro hsum
          have hS1_apply := congrArg (fun z : H ↦ S 1 z) hsum
          rw [map_add, map_zero] at hS1_apply
          have hS1_S0 : S 1 ((X.adjoint
              ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto x) :
              ↥(B.effects (Sum.inl 0)).supportProjection.range) : H) = 0 := by
            rcases (X.adjoint
              ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto x)).2 with
              ⟨y, hy⟩
            rw [← hy]
            exact DFunLike.congr_fun (hS_orth 1 0 one_ne_zero) y
          have hS1_B1 : S 1 (B_op 1 x) = B_op 1 x :=
            DFunLike.congr_fun
              (ContinuousLinearMap.supportProjection_comp_self_of_isSelfAdjoint
                (B.isSelfAdjoint (Sum.inl 1))) x
          rw [hS1_S0, zero_add, hS1_B1] at hS1_apply
          exact hS1_apply
        · intro hB1x
          have hp1 :
              (B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto x = 0 := by
            apply Subtype.ext
            change (B.effects (Sum.inl 1)).supportProjection.range.starProjection x = 0
            rw [starProjection_range_eq_of_isStarProjection (hS_proj 1)]
            exact (supportProjection_apply_eq_zero_iff_of_isSelfAdjoint
              (B.isSelfAdjoint (Sum.inl 1)) x).mpr hB1x
          rw [hp1, map_zero, Submodule.coe_zero, hB1x, add_zero]
      refine ⟨?_, ?_⟩
      · rw [orderedKernelSubspace_succ, hk]
        change orderedKernelSubspace B_op 1 ⊓ (A.effects 1).ker = orderedKernelSubspace B_op 2
        conv_rhs => rw [orderedKernelSubspace_succ]
        ext x
        simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        exact and_congr_right fun hx ↦ hker1 x hx
      · ext x
        set u := (orderedKernelSubspace B_op 1).starProjection x
        have hu : u ∈ E 1 := Submodule.starProjection_apply_mem (orderedKernelSubspace B_op 1) x
        change (orderedKernelSubspace B_op 1).starProjection (lift₁ u) = B_op 1 x
        rw [h_lift1_on_E1 u hu, map_add]
        have h_kill : (orderedKernelSubspace B_op 1).starProjection
            ((X.adjoint
              ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto u) :
              ↥(B.effects (Sum.inl 0)).supportProjection.range) : H) = 0 := by
          apply starProjection_eq_zero_of_mem_orthogonal
          rw [Submodule.mem_orthogonal]
          intro w hw
          change w ∈ orderedKernelSubspace B_op 1 at hw
          rw [orderedKernelSubspace_succ] at hw
          have hS0w : S 0 w = 0 :=
            (supportProjection_apply_eq_zero_iff_of_isSelfAdjoint
              (B.isSelfAdjoint (Sum.inl 0)) w).mpr hw.2
          rcases (X.adjoint
            ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto u)).2 with
            ⟨y, hy⟩
          have hadj : (S 0).adjoint = S 0 := (hS_proj 0).isSelfAdjoint
          calc
            ⟪w, ((X.adjoint
                ((B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto u) :
                ↥(B.effects (Sum.inl 0)).supportProjection.range) : H)⟫_ℂ =
                ⟪w, S 0 y⟫_ℂ := by rw [← hy]; rfl
            _ = ⟪w, (S 0).adjoint y⟫_ℂ := by rw [hadj]
            _ = ⟪S 0 w, y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (S 0) w y
            _ = 0 := by rw [hS0w, inner_zero_left]
        rw [h_kill, zero_add,
          Submodule.starProjection_eq_self_iff.mpr
            (apply_mem_orderedKernelSubspace_of_orth hB_orth 1 u)]
        exact apply_starProjection_orderedKernelSubspace_eq_self
          (fun j ↦ B.isSelfAdjoint (Sum.inl j)) hB_orth 1 x
    | 2 =>
      have hA2_on_E2 : ∀ x ∈ E 2, A.effects 2 x = B_op 2 x := by
        intro x hx
        change B_op 2 x + lift₂ x = B_op 2 x
        rw [h_lift2_on_E2 x hx, add_zero]
      refine ⟨?_, ?_⟩
      · rw [orderedKernelSubspace_succ, hk]
        change orderedKernelSubspace B_op 2 ⊓ (A.effects 2).ker = orderedKernelSubspace B_op 3
        conv_rhs => rw [orderedKernelSubspace_succ]
        ext x
        simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        refine and_congr_right fun hx ↦ ?_
        rw [hA2_on_E2 x hx]
      · ext x
        set u := (orderedKernelSubspace B_op 2).starProjection x
        have hu : u ∈ E 2 := Submodule.starProjection_apply_mem (orderedKernelSubspace B_op 2) x
        change (orderedKernelSubspace B_op 2).starProjection (A.effects 2 u) = B_op 2 x
        rw [hA2_on_E2 u hu,
          Submodule.starProjection_eq_self_iff.mpr
            (apply_mem_orderedKernelSubspace_of_orth hB_orth 2 u)]
        exact apply_starProjection_orderedKernelSubspace_eq_self
          (fun j ↦ B.isSelfAdjoint (Sum.inl j)) hB_orth 2 x
    | m + 3 =>
      have hAm_on_Em : ∀ x ∈ E (m + 3), A.effects (m + 3) x = B_op (m + 3) x := by
        intro x hx
        have hx_m2 : B_op (m + 2) x = 0 := by
          change x ∈ orderedKernelSubspace B_op (m + 3) at hx
          rw [orderedKernelSubspace_succ] at hx
          exact hx.2
        have hSm2 : S (m + 2) x = 0 :=
          (supportProjection_apply_eq_zero_iff_of_isSelfAdjoint
            (B.isSelfAdjoint (Sum.inl (m + 2))) x).mpr hx_m2
        change B_op (m + 3) x + (S (m + 2) x - B_op (m + 2) x) = B_op (m + 3) x
        rw [hSm2, hx_m2, sub_zero, add_zero]
      refine ⟨?_, ?_⟩
      · rw [orderedKernelSubspace_succ, hk]
        change orderedKernelSubspace B_op (m + 3) ⊓ (A.effects (m + 3)).ker =
          orderedKernelSubspace B_op (m + 4)
        conv_rhs => rw [orderedKernelSubspace_succ]
        ext x
        simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        refine and_congr_right fun hx ↦ ?_
        rw [hAm_on_Em x hx]
      · ext x
        set u := (orderedKernelSubspace B_op (m + 3)).starProjection x
        have hu : u ∈ E (m + 3) :=
          Submodule.starProjection_apply_mem (orderedKernelSubspace B_op (m + 3)) x
        change (orderedKernelSubspace B_op (m + 3)).starProjection (A.effects (m + 3) u) =
          B_op (m + 3) x
        rw [hAm_on_Em u hu,
          Submodule.starProjection_eq_self_iff.mpr
            (apply_mem_orderedKernelSubspace_of_orth hB_orth (m + 3) u)]
        exact apply_starProjection_orderedKernelSubspace_eq_self
          (fun j ↦ B.isSelfAdjoint (Sum.inl j)) hB_orth (m + 3) x
  have hF_all : ∀ k : ℕ, orderedKernelSubspace A.effects k = E k := by
    intro k
    induction k with
    | zero => simp [E]
    | succ k ih => exact (h_step k ih).1
  refine ⟨A, ?_, ?_⟩
  · refine (collapseMap_eq_iff hB A).mpr fun k ↦ ?_
    exact ⟨hF_all k, (h_step k (hF_all k)).2⟩
  · intro hoff0
    apply hX
    ext u
    have hu_mem : (u : H) ∈ (S 0).range := u.2
    have hS0u : S 0 (u : H) = (u : H) := by
      rw [← starProjection_range_eq_of_isStarProjection (hS_proj 0)]
      exact Submodule.starProjection_eq_self_iff.mpr hu_mem
    have hp0u : (B.effects (Sum.inl 0)).supportProjection.range.orthogonalProjectionOnto (u : H) =
        u :=
      orthogonalProjectionOnto_range_coe u
    have hp1u : (B.effects (Sum.inl 1)).supportProjection.range.orthogonalProjectionOnto (u : H) =
        0 :=
      orthogonalProjectionOnto_range_coe_eq_zero_of_mul_eq_zero (hS_proj 1)
        (hS_orth 1 0 one_ne_zero) u
    have hA1u : A.effects 1 (u : H) =
        ((C u : ↥(B.effects (Sum.inl 0)).supportProjection.range) : H) +
          ((X u : ↥(B.effects (Sum.inl 1)).supportProjection.range) : H) := by
      change lift₁ (u : H) = _
      dsimp only [lift₁, M_A1]
      rw [liftPairBlock_blockOp_apply, hp0u, hp1u, map_zero, add_zero, map_zero, add_zero]
    have hS1_Cu : S 1 ((C u : ↥(B.effects (Sum.inl 0)).supportProjection.range) : H) = 0 := by
      rcases (C u).2 with ⟨y, hy⟩
      rw [← hy]
      exact DFunLike.congr_fun (hS_orth 1 0 one_ne_zero) y
    have hS1_Xu : S 1 ((X u : ↥(B.effects (Sum.inl 1)).supportProjection.range) : H) =
        ((X u : ↥(B.effects (Sum.inl 1)).supportProjection.range) : H) := by
      rw [← starProjection_range_eq_of_isStarProjection (hS_proj 1)]
      exact Submodule.starProjection_eq_self_iff.mpr (X u).2
    have h0 := DFunLike.congr_fun hoff0 (u : H)
    change S 1 (A.effects 1 (S 0 (u : H))) = 0 at h0
    rw [hS0u, hA1u, map_add, hS1_Cu, zero_add, hS1_Xu] at h0
    exact h0

end Proposition45

end Papers.arxiv_2605_17592
