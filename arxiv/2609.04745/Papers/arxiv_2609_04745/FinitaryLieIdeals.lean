module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04745.ToeplitzRepresentations
public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.Algebra.Algebra.CyclicQuotient

import Mathlib.Tactic.Abel

/-!
# The Finitary Lie Ideal `[F, F]`, Derived Ideal `[T, T] = F`, and Center of `T_K`

This module develops the trace-zero commutator Lie ideal `s = [F, F]` of the finitary ideal
`F = I(w)`, identifies the derived algebra `[T_K, T_K] = F`, classifies the Lie ideals of `F^-`
over a field, determines the center `Z(T_K) = K1`, and proves that every noncentral Lie ideal of
`T_K^-` contains `s`.

## Main declarations

* `traceF`, `traceF_FMat`, `traceF_mul_comm`: the trace linear functional on `FSubmodule K`.
* `sSubmodule`, `mem_sSubmodule_iff_mem_FSubmodule_and_traceF_eq_zero`,
  `FSubmodule_eq_span_FMat00_sup_s`, `disjoint_span_FMat00_sSubmodule`,
  `sInFSubmodule`, `isCompl_span_FBasis00_sInFSubmodule`, `sInFSubmodule_eq_ker_traceF`:
  the commutator subspace `s = [F, F]` and the direct sum `F = K F_{00} ⊕ s` (`lem:s-trace-zero`).
* `commutatorSubmodule_toeplitz_eq_FSubmodule`, `derived_top_eq_FLieIdeal`: `[T_K, T_K] = F`
  (`prop:derived`).
* `sLieIdeal`, `sLieIdealF`: `s` as a Lie ideal of `T_K^-` and of `F^-` (`lem:s-ideal`).
* `sLieIdealF_le_of_ne_bot`, `lieIdeal_F_eq_bot_or_s_or_top`: classification of Lie ideals of
  `F^-` as `⊥`, `s`, or `⊤` (`lem:F-lie-ideals`).
* `centerLieIdeal`, `center_toeplitz_eq`, `mem_center_toeplitz_iff`,
  `subalgebra_center_toeplitz_eq_bot`: `Z(T_K) = K1` (`lem:center`).
* `sLieIdeal_le_of_not_le_center`: every noncentral Lie ideal of `T_K^-` contains `s`
  (`prop:noncentral-contains-s`).

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Section 4, L168-275:
* Trace-zero commutator `s = [F, F]` and `lem:s-trace-zero` (L168-176) — `traceF`,
  `sSubmodule`, `FSubmodule_eq_span_FMat00_sup_s`, `isCompl_span_FBasis00_sInFSubmodule`.
* `prop:derived` (L178-190) — `commutatorSubmodule_toeplitz_eq_FSubmodule`,
  `derived_top_eq_FLieIdeal`.
* `lem:s-ideal` (L194-206) — `sLieIdeal`, `sLieIdealF`.
* `lem:F-lie-ideals` (L211-239) — `sLieIdealF_le_of_ne_bot`, `lieIdeal_F_eq_bot_or_s_or_top`.
* `lem:center` (L241-264) — `centerLieIdeal`, `center_toeplitz_eq`, `mem_center_toeplitz_iff`,
  `subalgebra_center_toeplitz_eq_bot`.
* `prop:noncentral-contains-s` (L267-275) — `sLieIdeal_le_of_not_le_center`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open TauCeti

universe u

/-! ### 1. Trace on `F` and the commutator subspace `s = [F, F]` (`lem:s-trace-zero`) -/

section TraceAndCommutator

variable (K : Type u) [CommRing K]

/-- The trace linear functional `Tr : FSubmodule K →ₗ[K] K`, summing the diagonal coefficients
in the matrix-unit basis `FBasis K`. -/
noncomputable def traceF : FSubmodule K →ₗ[K] K :=
  (FBasis K).constr K fun p ↦ if p.1 = p.2 then 1 else 0

theorem traceF_def :
    traceF K = (FBasis K).constr K fun p ↦ if p.1 = p.2 then 1 else 0 := by
  rw [traceF]

@[simp] theorem traceF_FBasis (p : ℕ × ℕ) :
    traceF K (FBasis K p) = if p.1 = p.2 then 1 else 0 := by
  rw [traceF_def, Module.Basis.constr_basis]

@[simp] theorem traceF_FMat (i j : ℕ) :
    traceF K ⟨FMat K i j, FMat_mem_FSubmodule K i j⟩ = if i = j then 1 else 0 := by
  have h : (⟨FMat K i j, FMat_mem_FSubmodule K i j⟩ : FSubmodule K) = FBasis K (i, j) :=
    Subtype.ext (FBasis_apply K (i, j)).symm
  rw [h, traceF_FBasis]

theorem traceF_eq_sum_FBasis_repr (x : FSubmodule K) :
    traceF K x = ∑ p ∈ ((FBasis K).repr x).support,
      if p.1 = p.2 then ((FBasis K).repr x) p else 0 := by
  rw [traceF_def, Module.Basis.constr_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 = p.2 <;> simp [hp]

private noncomputable def mulLeftFSub (y : FSubmodule K) : FSubmodule K →ₗ[K] FSubmodule K where
  toFun x := ⟨x.1 * y.1, mul_mem_FSubmodule_right K y.1 x.2⟩
  map_add' a b := Subtype.ext (add_mul a.1 b.1 y.1)
  map_smul' c a := Subtype.ext (smul_mul_assoc c a.1 y.1)

private noncomputable def mulRightFSub (y : FSubmodule K) : FSubmodule K →ₗ[K] FSubmodule K where
  toFun x := ⟨y.1 * x.1, mul_mem_FSubmodule_left K y.1 x.2⟩
  map_add' a b := Subtype.ext (mul_add y.1 a.1 b.1)
  map_smul' c a := Subtype.ext (mul_smul_comm c y.1 a.1)

theorem traceF_mul_comm {x y : ToeplitzAlgebra K}
    (hx : x ∈ FSubmodule K) (hy : y ∈ FSubmodule K) :
    traceF K ⟨x * y, mul_mem_FSubmodule_left K x hy⟩ =
      traceF K ⟨y * x, mul_mem_FSubmodule_left K y hx⟩ := by
  have hbasis : ∀ p q : ℕ × ℕ,
      traceF K ⟨(FBasis K p : ToeplitzAlgebra K) * (FBasis K q : ToeplitzAlgebra K),
        mul_mem_FSubmodule_left K _ (FBasis K q).2⟩ =
      if p.2 = q.1 ∧ p.1 = q.2 then 1 else 0 := fun p q ↦ by
    have hm : (⟨(FBasis K p : ToeplitzAlgebra K) * (FBasis K q : ToeplitzAlgebra K),
        mul_mem_FSubmodule_left K _ (FBasis K q).2⟩ : FSubmodule K) =
        if p.2 = q.1 then FBasis K (p.1, q.2) else 0 := by
      ext; simp only [FBasis_apply, FMat_mul_FMat]; split_ifs <;> simp
    rw [hm]; split_ifs <;> simp_all
  let L₁ : FSubmodule K →ₗ[K] K := (traceF K).comp (mulLeftFSub K ⟨y, hy⟩)
  let L₂ : FSubmodule K →ₗ[K] K := (traceF K).comp (mulRightFSub K ⟨y, hy⟩)
  have hEq : L₁ = L₂ := (FBasis K).ext fun p ↦ by
    let R₁ : FSubmodule K →ₗ[K] K := (traceF K).comp (mulRightFSub K (FBasis K p))
    let R₂ : FSubmodule K →ₗ[K] K := (traceF K).comp (mulLeftFSub K (FBasis K p))
    have hR : R₁ = R₂ := (FBasis K).ext fun q ↦ by
      change traceF K ⟨(FBasis K p : ToeplitzAlgebra K) * (FBasis K q : ToeplitzAlgebra K), _⟩ =
        traceF K ⟨(FBasis K q : ToeplitzAlgebra K) * (FBasis K p : ToeplitzAlgebra K), _⟩
      rw [hbasis p q, hbasis q p]
      split_ifs <;> first | rfl | omega
    exact congrArg (fun f : FSubmodule K →ₗ[K] K ↦ f ⟨y, hy⟩) hR
  exact congrArg (fun f : FSubmodule K →ₗ[K] K ↦ f ⟨x, hx⟩) hEq

/-- The commutator subspace `s = [F, F]` inside `ToeplitzAlgebra K`. -/
noncomputable def sSubmodule : Submodule K (ToeplitzAlgebra K) :=
  Submodule.span K { z | ∃ x ∈ FSubmodule K, ∃ y ∈ FSubmodule K, z = x * y - y * x }

theorem sSubmodule_def :
    sSubmodule K =
      Submodule.span K { z | ∃ x ∈ FSubmodule K, ∃ y ∈ FSubmodule K, z = x * y - y * x } := by
  rw [sSubmodule]

theorem mul_sub_mul_mem_sSubmodule {x y : ToeplitzAlgebra K}
    (hx : x ∈ FSubmodule K) (hy : y ∈ FSubmodule K) : x * y - y * x ∈ sSubmodule K := by
  rw [sSubmodule_def]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem sSubmodule_le_FSubmodule : sSubmodule K ≤ FSubmodule K := by
  rw [sSubmodule_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Submodule.sub_mem _ (mul_mem_FSubmodule_left K x hy) (mul_mem_FSubmodule_left K y hx)

theorem traceF_eq_zero_of_mem_sSubmodule {x : ToeplitzAlgebra K} (hx : x ∈ sSubmodule K) :
    traceF K ⟨x, sSubmodule_le_FSubmodule K hx⟩ = 0 := by
  have hle : sSubmodule K ≤ (LinearMap.ker (traceF K)).map (FSubmodule K).subtype := by
    rw [sSubmodule_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨a * b - b * a, Submodule.sub_mem _ (mul_mem_FSubmodule_left K a hb)
      (mul_mem_FSubmodule_left K b ha)⟩, ?_, rfl⟩
    change traceF K (⟨a * b, mul_mem_FSubmodule_left K a hb⟩ -
      ⟨b * a, mul_mem_FSubmodule_left K b ha⟩) = 0
    rw [map_sub, traceF_mul_comm K ha hb, sub_self]
  obtain ⟨y, hyker, hyx⟩ := hle hx
  have hyEq : y = ⟨x, sSubmodule_le_FSubmodule K hx⟩ := Subtype.ext hyx
  rwa [← hyEq, ← LinearMap.mem_ker]

theorem FMat_of_ne_mem_sSubmodule {i j : ℕ} (hij : i ≠ j) : FMat K i j ∈ sSubmodule K := by
  rw [show FMat K i j = FMat K i i * FMat K i j - FMat K i j * FMat K i i by
    simp [FMat_mul_FMat, hij.symm]]
  exact mul_sub_mul_mem_sSubmodule K (FMat_mem_FSubmodule K i i) (FMat_mem_FSubmodule K i j)

theorem FMat_diag_sub_mem_sSubmodule (i j : ℕ) : FMat K i i - FMat K j j ∈ sSubmodule K := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [show FMat K i i - FMat K j j =
      FMat K i j * FMat K j i - FMat K j i * FMat K i j by simp [FMat_mul_FMat]]
    exact mul_sub_mul_mem_sSubmodule K (FMat_mem_FSubmodule K i j) (FMat_mem_FSubmodule K j i)

private theorem sum_repr_FBasis (x : FSubmodule K) :
    (∑ p ∈ ((FBasis K).repr x).support, ((FBasis K).repr x) p • FMat K p.1 p.2) = x.1 := by
  have hr := (FBasis K).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr
  have hv := congrArg (FSubmodule K).subtype hr
  rw [map_sum] at hv
  exact (Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, Submodule.coe_subtype, FBasis_apply]).trans hv

private theorem sub_traceF_smul_FMat00_mem_sSubmodule (x : FSubmodule K) :
    x.1 - traceF K x • FMat K 0 0 ∈ sSubmodule K := by
  let c := (FBasis K).repr x
  have htr : traceF K x • FMat K 0 0 =
      ∑ p ∈ c.support, c p • (if p.1 = p.2 then FMat K 0 0 else 0) := by
    rw [traceF_eq_sum_FBasis_repr, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.1 = p.2 <;> simp [c, hp]
  rw [← sum_repr_FBasis K x, htr, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  by_cases hp : p.1 = p.2
  · simpa [hp] using FMat_diag_sub_mem_sSubmodule K p.2 0
  · simpa [hp] using FMat_of_ne_mem_sSubmodule K hp

theorem mem_sSubmodule_iff_mem_FSubmodule_and_traceF_eq_zero {x : ToeplitzAlgebra K} :
    x ∈ sSubmodule K ↔ ∃ hx : x ∈ FSubmodule K, traceF K ⟨x, hx⟩ = 0 := by
  refine ⟨fun hx ↦ ⟨sSubmodule_le_FSubmodule K hx, traceF_eq_zero_of_mem_sSubmodule K hx⟩, ?_⟩
  rintro ⟨hx, htr⟩
  simpa [htr] using sub_traceF_smul_FMat00_mem_sSubmodule K ⟨x, hx⟩

/-- Decomposition `F = K F_{00} ⊕ s` (`lem:s-trace-zero`). -/
theorem FSubmodule_eq_span_FMat00_sup_s :
    FSubmodule K = Submodule.span K {FMat K 0 0} ⊔ sSubmodule K := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le
    (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact FMat_mem_FSubmodule K 0 0)
    (sSubmodule_le_FSubmodule K))
  rw [show x = traceF K ⟨x, hx⟩ • FMat K 0 0 + (x - traceF K ⟨x, hx⟩ • FMat K 0 0) by abel]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (sub_traceF_smul_FMat00_mem_sSubmodule K ⟨x, hx⟩)

theorem disjoint_span_FMat00_sSubmodule :
    Disjoint (Submodule.span K {FMat K 0 0}) (sSubmodule K) := by
  rw [Submodule.disjoint_def]
  intro z hz1 hz2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  have htr := traceF_eq_zero_of_mem_sSubmodule K hz2
  have hEq : (⟨c • FMat K 0 0, sSubmodule_le_FSubmodule K hz2⟩ : FSubmodule K) =
      c • ⟨FMat K 0 0, FMat_mem_FSubmodule K 0 0⟩ := rfl
  rw [hEq, map_smul, traceF_FMat] at htr
  simp only [↓reduceIte, smul_eq_mul, mul_one] at htr
  rw [htr, zero_smul]

/-- The commutator subspace `s = [F, F]` viewed as a `K`-submodule of `FSubmodule K`. -/
noncomputable def sInFSubmodule : Submodule K (FSubmodule K) :=
  (sSubmodule K).comap (FSubmodule K).subtype

theorem sInFSubmodule_def : sInFSubmodule K = (sSubmodule K).comap (FSubmodule K).subtype := by
  rw [sInFSubmodule]

@[simp] theorem mem_sInFSubmodule_iff {x : FSubmodule K} :
    x ∈ sInFSubmodule K ↔ (x : ToeplitzAlgebra K) ∈ sSubmodule K := Iff.rfl

theorem sInFSubmodule_eq_ker_traceF : sInFSubmodule K = LinearMap.ker (traceF K) := by
  ext x
  rw [mem_sInFSubmodule_iff, LinearMap.mem_ker,
    mem_sSubmodule_iff_mem_FSubmodule_and_traceF_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩

/-- Direct sum complement `F = K F_{00} ⊕ s` inside `FSubmodule K` (`lem:s-trace-zero`). -/
theorem isCompl_span_FBasis00_sInFSubmodule :
    IsCompl (Submodule.span K {FBasis K (0, 0)}) (sInFSubmodule K) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    rw [sInFSubmodule_eq_ker_traceF, LinearMap.mem_ker, map_smul, traceF_FBasis] at hx2
    simp only [↓reduceIte, smul_eq_mul, mul_one] at hx2
    rw [hx2, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsub : x - traceF K x • FBasis K (0, 0) ∈ sInFSubmodule K := by
      rw [sInFSubmodule_eq_ker_traceF, LinearMap.mem_ker, map_sub, map_smul, traceF_FBasis]
      simp
    rw [show x = traceF K x • FBasis K (0, 0) + (x - traceF K x • FBasis K (0, 0)) by abel]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hsub

end TraceAndCommutator

/-! ### 2. Derived ideal `[T, T] = F` (`prop:derived`) and Lie ideal `s` (`lem:s-ideal`) -/

section DerivedAndSIdeal

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

theorem lie_eStar_eGen : ⁅eStar K, eGen K⁆ = FMat K 1 1 := by
  rw [LieRing.of_associative_ring_bracket, eStar_mul_eGen, eGen_mul_eStar_eq, FMat_one_one]
  abel

theorem lie_fStar_fGen : ⁅fStar K, fGen K⁆ = FMat K 0 0 - FMat K 1 1 := by
  rw [LieRing.of_associative_ring_bracket, fStar_mul_fGen, FMat_zero_zero, FMat_one_one]

/-- The commutator submodule `[T_K, T_K]` equals the finitary matrix ideal `F`
(`prop:derived`). -/
theorem commutatorSubmodule_toeplitz_eq_FSubmodule :
    TauCeti.commutatorSubmodule K (ToeplitzAlgebra K) = FSubmodule K := by
  apply le_antisymm
  · have hle := (commutatorSubmodule_le_ker_iff (laurentHom K).toLinearMap).mpr fun a b ↦ by
      simp [mul_comm]
    exact fun x hx ↦ (mem_ker_laurentHom_iff K).mp (hle hx)
  · rw [FSubmodule_eq_span_FMat00_sup_s, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [show FMat K 0 0 =
          (eStar K * eGen K - eGen K * eStar K) + (fStar K * fGen K - fGen K * fStar K) by
        rw [← LieRing.of_associative_ring_bracket, ← LieRing.of_associative_ring_bracket,
          lie_eStar_eGen, lie_fStar_fGen]; abel]
      exact Submodule.add_mem _ (mul_sub_mul_mem_commutatorSubmodule K _ _ _)
        (mul_sub_mul_mem_commutatorSubmodule K _ _ _)
    · rw [sSubmodule_def, Submodule.span_le]
      rintro _ ⟨x, _, y, _, rfl⟩
      exact mul_sub_mul_mem_commutatorSubmodule K _ x y

/-- The derived Lie ideal `[T_K^-, T_K^-]` equals `FLieIdeal K` (`prop:derived`). -/
theorem derived_top_eq_FLieIdeal :
    (⁅(⊤ : LieIdeal K (ToeplitzAlgebra K)), (⊤ : LieIdeal K (ToeplitzAlgebra K))⁆ :
      LieIdeal K (ToeplitzAlgebra K)) = FLieIdeal K := by
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.lieIdeal_oper_eq_linear_span',
    FLieIdeal_toSubmodule]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, _, b, _, rfl⟩
    rw [SetLike.mem_coe, ← mem_ker_laurentHom_iff, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul, mul_comm (laurentHom K a), sub_self]
  · rw [FSubmodule_eq_span_FMat00_sup_s, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [show FMat K 0 0 = ⁅eStar K, eGen K⁆ + ⁅fStar K, fGen K⁆ by
        rw [lie_eStar_eGen, lie_fStar_fGen]; abel]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨eStar K, trivial, eGen K, trivial, rfl⟩)
        (Submodule.subset_span ⟨fStar K, trivial, fGen K, trivial, rfl⟩)
    · rw [sSubmodule_def, Submodule.span_le]
      rintro _ ⟨x, _, y, _, rfl⟩
      exact Submodule.subset_span ⟨x, trivial, y, trivial, rfl⟩

/-- The trace-zero commutator subspace `s = [F, F]` as a Lie ideal of `T_K^-` (`lem:s-ideal`). -/
noncomputable def sLieIdeal : LieIdeal K (ToeplitzAlgebra K) where
  __ := sSubmodule K
  lie_mem := by
    intro a z hz
    change ⁅a, z⁆ ∈ sSubmodule K
    rw [sSubmodule_def] at hz
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [lie_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [lie_smul]; exact Submodule.smul_mem _ c hu) hz
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change ⁅a, ⁅x, y⁆⁆ ∈ sSubmodule K
    rw [leibniz_lie]
    have hax : ⁅a, x⁆ ∈ FSubmodule K :=
      (mem_FLieIdeal_iff K).mp ((FLieIdeal K).lie_mem ((mem_FLieIdeal_iff K).mpr hx))
    have hay : ⁅a, y⁆ ∈ FSubmodule K :=
      (mem_FLieIdeal_iff K).mp ((FLieIdeal K).lie_mem ((mem_FLieIdeal_iff K).mpr hy))
    exact Submodule.add_mem _ (mul_sub_mul_mem_sSubmodule K hax hy)
      (mul_sub_mul_mem_sSubmodule K hx hay)

@[simp] theorem sLieIdeal_toSubmodule : (sLieIdeal K).toSubmodule = sSubmodule K := by
  rw [sLieIdeal]

@[simp] theorem mem_sLieIdeal_iff {x : ToeplitzAlgebra K} :
    x ∈ sLieIdeal K ↔ x ∈ sSubmodule K := Iff.rfl

/-- The trace-zero commutator subspace `s = [F, F]` viewed as a Lie ideal of `F^-`. -/
noncomputable def sLieIdealF : LieIdeal K ↥(FLieIdeal K) where
  __ := (sSubmodule K).comap (FLieIdeal K).toSubmodule.subtype
  lie_mem := fun {a x} hx ↦ by
    change ⁅(a : ToeplitzAlgebra K), (x : ToeplitzAlgebra K)⁆ ∈ sSubmodule K
    exact (sLieIdeal K).lie_mem hx

@[simp] theorem mem_sLieIdealF_iff {x : ↥(FLieIdeal K)} :
    x ∈ sLieIdealF K ↔ (x : ToeplitzAlgebra K) ∈ sSubmodule K := Iff.rfl

end DerivedAndSIdeal

/-! ### 3. Lie ideals of `F^-` over a field (`lem:F-lie-ideals`) -/

section FLieIdeals

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K]

private noncomputable def FMatF (i j : ℕ) : ↥(FLieIdeal K) :=
  ⟨FMat K i j, (mem_FLieIdeal_iff K).mpr (FMat_mem_FSubmodule K i j)⟩

private theorem FMatF_bracket (i j k l : ℕ) :
    ⁅FMatF K i j, FMatF K k l⁆ =
      (if j = k then FMatF K i l else 0) - (if l = i then FMatF K k j else 0) := by
  ext
  change ⁅FMat K i j, FMat K k l⁆ = _
  rw [LieRing.of_associative_ring_bracket, FMat_mul_FMat, FMat_mul_FMat]
  simp only [AddSubgroupClass.coe_sub]
  split_ifs <;> rfl

/-- Every nonzero Lie ideal of `F^-` contains `s = [F, F]` (`lem:F-lie-ideals`). -/
theorem sLieIdealF_le_of_ne_bot (J : LieIdeal K ↥(FLieIdeal K)) (hJ : J ≠ ⊥) :
    sLieIdealF K ≤ J := by
  have lie_right_mem : ∀ {x y : ↥(FLieIdeal K)}, x ∈ J → ⁅x, y⁆ ∈ J := fun hx ↦ by
    rw [← lie_skew]; exact J.neg_mem (J.lie_mem hx)
  obtain ⟨A, hAJ, hA0⟩ : ∃ A ∈ J, A ≠ 0 := by
    by_contra h; exact hJ (eq_bot_iff.mpr fun x hx ↦ by_contra fun hx0 ↦ h ⟨x, hx, hx0⟩)
  let c := (FBasis K).repr ⟨A.1, (mem_FLieIdeal_iff K).mp A.2⟩
  let Ω := c.support
  obtain ⟨⟨i, j⟩, hij⟩ : Ω.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    intro hc0; apply hA0; ext
    simpa [c, hc0] using (sum_repr_FBasis K ⟨A.1, (mem_FLieIdeal_iff K).mp A.2⟩).symm
  have haij : c (i, j) ≠ 0 := Finsupp.mem_support_iff.mp hij
  let S : Finset ℕ := Ω.image Prod.fst ∪ Ω.image Prod.snd
  let r : ℕ := S.sup id + 1
  let s : ℕ := S.sup id + 2
  have hrs : r ≠ s := by omega
  have hr_out : ∀ p ∈ Ω, p.1 ≠ r ∧ p.2 ≠ r := fun p hp ↦ by
    have h1 : p.1 ≤ S.sup id := Finset.le_sup (f := id)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    have h2 : p.2 ≤ S.sup id := Finset.le_sup (f := id)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))
    omega
  have hstep2 : ⁅⁅FMatF K r i, A⁆, FMatF K j s⁆ ∈ J := lie_right_mem (J.lie_mem hAJ)
  have hcalc : ⁅⁅FMatF K r i, A⁆, FMatF K j s⁆ = c (i, j) • FMatF K r s := by
    ext
    change ⁅⁅FMat K r i, A.1⁆, FMat K j s⁆ = c (i, j) • FMat K r s
    have hA_sum : A.1 = ∑ p ∈ Ω, c p • FMat K p.1 p.2 :=
      (sum_repr_FBasis K ⟨A.1, (mem_FLieIdeal_iff K).mp A.2⟩).symm
    have h1 : ⁅FMat K r i, A.1⁆ =
        ∑ p ∈ Ω, c p • (if i = p.1 then FMat K r p.2 else 0) := by
      rw [hA_sum, lie_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [lie_smul, LieRing.of_associative_ring_bracket, FMat_mul_FMat, FMat_mul_FMat]
      simp [(hr_out p hp).2]
    rw [h1, sum_lie]
    have hterm : ∀ p ∈ Ω, ⁅c p • (if i = p.1 then FMat K r p.2 else 0), FMat K j s⁆ =
        if p = (i, j) then c (i, j) • FMat K r s else 0 := by
      rintro ⟨p1, p2⟩ _
      rw [smul_lie]
      by_cases hp1 : i = p1 <;> by_cases hp2 : p2 = j
      · subst hp1 hp2
        simp [LieRing.of_associative_ring_bracket, FMat_mul_FMat, hrs.symm]
      · simp [hp1, hp2, LieRing.of_associative_ring_bracket, FMat_mul_FMat, hrs.symm]
      · simp [hp1, Ne.symm hp1]
      · simp [hp1, Ne.symm hp1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hij]
  rw [hcalc] at hstep2
  have hFrs : FMatF K r s ∈ J := by
    simpa [smul_smul, inv_mul_cancel₀ haij] using J.smul_mem (c (i, j))⁻¹ hstep2
  have hFas : ∀ a : ℕ, a ≠ s → FMatF K a s ∈ J := fun a has ↦ by
    have hmem := J.lie_mem (x := FMatF K a r) hFrs
    rw [FMatF_bracket] at hmem
    simpa [has.symm] using hmem
  have hoff : ∀ a b : ℕ, a ≠ b → FMatF K a b ∈ J := by
    intro a b hab
    by_cases has : a ≠ s
    · have hmem := lie_right_mem (y := FMatF K s b) (hFas a has)
      rw [FMatF_bracket] at hmem
      simpa [hab.symm] using hmem
    · have ha : a = s := not_not.mp has
      subst ha
      let d : ℕ := s + b + 1
      have hcd : FMatF K d b ∈ J := by
        have hmem := lie_right_mem (y := FMatF K s b) (hFas d (by omega))
        rw [FMatF_bracket] at hmem
        simpa [show b ≠ d by omega] using hmem
      have hmem := lie_right_mem (y := FMatF K s d) hcd
      rw [FMatF_bracket] at hmem
      simpa [show b ≠ s from hab.symm] using J.neg_mem hmem
  have hdiag : ∀ a b : ℕ, FMatF K a a - FMatF K b b ∈ J := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · have hmem := lie_right_mem (y := FMatF K b a) (hoff a b hab)
      rw [FMatF_bracket] at hmem
      simpa using hmem
  intro x hx
  obtain ⟨hxF, htr⟩ := (mem_sSubmodule_iff_mem_FSubmodule_and_traceF_eq_zero K).mp
    ((mem_sLieIdealF_iff K).mp hx)
  let d := (FBasis K).repr ⟨x.1, hxF⟩
  have hsum_x : (∑ p ∈ d.support, d p • FMat K p.1 p.2) = x.1 := sum_repr_FBasis K ⟨x.1, hxF⟩
  have htr_sum : (∑ p ∈ d.support, d p • (if p.1 = p.2 then FMatF K 0 0 else 0)) = 0 := by
    have hre : (∑ p ∈ d.support, d p • (if p.1 = p.2 then FMatF K 0 0 else 0)) =
        (∑ p ∈ d.support, if p.1 = p.2 then d p else 0) • FMatF K 0 0 := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.1 = p.2 <;> simp [hp]
    rw [hre, ← traceF_eq_sum_FBasis_repr, htr, zero_smul]
  have hx_eq : x = ∑ p ∈ d.support, d p • (FMatF K p.1 p.2 -
      if p.1 = p.2 then FMatF K 0 0 else 0) := by
    simp only [smul_sub, Finset.sum_sub_distrib, htr_sum, sub_zero]
    ext
    rw [← hsum_x]
    exact (map_sum (FLieIdeal K).toSubmodule.subtype
      (fun p ↦ d p • FMatF K p.1 p.2) d.support).symm
  rw [hx_eq]
  refine Submodule.sum_mem _ fun p _ ↦ J.smul_mem _ ?_
  by_cases hp : p.1 = p.2
  · simpa [hp] using hdiag p.2 0
  · simpa [hp] using hoff p.1 p.2 hp

/-- Classification of Lie ideals of `F^-`: the only Lie ideals are `⊥`, `s`, and `⊤`
(`lem:F-lie-ideals`). -/
theorem lieIdeal_F_eq_bot_or_s_or_top (J : LieIdeal K ↥(FLieIdeal K)) :
    J = ⊥ ∨ J = sLieIdealF K ∨ J = ⊤ := by
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  have hsJ : sLieIdealF K ≤ J := sLieIdealF_le_of_ne_bot K J hJ
  by_cases h00 : FMatF K 0 0 ∈ J
  · right; right; rw [eq_top_iff]; intro x _
    have hxF : x.1 ∈ FSubmodule K := (mem_FLieIdeal_iff K).mp x.2
    have hsub : x - traceF K ⟨x.1, hxF⟩ • FMatF K 0 0 ∈ sLieIdealF K :=
      (mem_sLieIdealF_iff K).mpr (sub_traceF_smul_FMat00_mem_sSubmodule K ⟨x.1, hxF⟩)
    simpa using J.add_mem (hsJ hsub) (J.smul_mem (traceF K ⟨x.1, hxF⟩) h00)
  · right; left; refine le_antisymm (fun x hxJ ↦ ?_) hsJ
    have hxF : x.1 ∈ FSubmodule K := (mem_FLieIdeal_iff K).mp x.2
    let lam := traceF K ⟨x.1, hxF⟩
    have hsub : x - lam • FMatF K 0 0 ∈ sLieIdealF K :=
      (mem_sLieIdealF_iff K).mpr (sub_traceF_smul_FMat00_mem_sSubmodule K ⟨x.1, hxF⟩)
    have hlam : lam • FMatF K 0 0 ∈ J := by simpa using J.sub_mem hxJ (hsJ hsub)
    have hlam0 : lam = 0 := by
      by_contra hne; apply h00
      simpa [smul_smul, inv_mul_cancel₀ hne] using J.smul_mem lam⁻¹ hlam
    exact (mem_sLieIdealF_iff K).mpr
      ((mem_sSubmodule_iff_mem_FSubmodule_and_traceF_eq_zero K).mpr ⟨hxF, hlam0⟩)

end FLieIdeals

/-! ### 4. Center of `T_K` (`lem:center`) and noncentral ideals (`prop:noncentral-contains-s`) -/

section CenterAndNoncentral

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRingCenter

variable (K : Type u) [CommRing K]

/-- The central Lie ideal `K1` of `ToeplitzAlgebra K`. -/
noncomputable def centerLieIdeal : LieIdeal K (ToeplitzAlgebra K) where
  __ := Submodule.span K {(1 : ToeplitzAlgebra K)}
  lie_mem := by
    intro a x hx
    change x ∈ Submodule.span K {(1 : ToeplitzAlgebra K)} at hx
    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change a * (lam • 1) - (lam • 1) * a ∈ Submodule.span K {(1 : ToeplitzAlgebra K)}
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul, sub_self]
    exact Submodule.zero_mem _

@[simp] theorem centerLieIdeal_toSubmodule :
    (centerLieIdeal K).toSubmodule = Submodule.span K {(1 : ToeplitzAlgebra K)} := by
  rw [centerLieIdeal]

@[simp] theorem mem_centerLieIdeal_iff {a : ToeplitzAlgebra K} :
    a ∈ centerLieIdeal K ↔ ∃ lam : K, a = lam • (1 : ToeplitzAlgebra K) := by
  change a ∈ Submodule.span K {(1 : ToeplitzAlgebra K)} ↔ _
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨lam, h⟩ ↦ ⟨lam, h.symm⟩, fun ⟨lam, h⟩ ↦ ⟨lam, h.symm⟩⟩

private theorem eGen_pow_mul_FMat {m i j : ℕ} (hi : 1 ≤ i) :
    eGen K ^ m * FMat K i j = FMat K (i + m) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, eGen_mul_FMat]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_assoc]

private theorem FMat_mul_eStar_pow {n i j : ℕ} (hj : 1 ≤ j) :
    FMat K i j * eStar K ^ n = FMat K i (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, FMat_mul_eStar]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_assoc]

private theorem FMat_mul_eGen {i j : ℕ} (hj : 2 ≤ j) :
    FMat K i j * eGen K = FMat K i (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [FMat_def, mul_assoc, αStarPath_succ K (k + 1), pow_succ, ← mul_assoc (fStar K),
    mul_assoc (fStar K * eStar K ^ k), eStar_mul_eGen, ← αStarPath_succ K k, αStarPath_mul_vIdem]
  simp [FMat_def]

private theorem FMat_mul_eGen_pow {m i j : ℕ} (hj : m + 1 ≤ j) :
    FMat K i j * eGen K ^ m = FMat K i (j - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih (by omega), FMat_mul_eGen K (by omega)]
    congr 1

private theorem eStar_mul_FMat {i j : ℕ} (hi : 2 ≤ i) :
    eStar K * FMat K i j = FMat K (i - 1) j := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [FMat_def, ← mul_assoc, αPath_succ K (k + 1), pow_succ', mul_assoc (eGen K),
    ← mul_assoc (eStar K), eStar_mul_eGen, ← αPath_succ K k, vIdem_mul_αPath]
  simp [FMat_def]

private theorem eStar_pow_mul_FMat {n i j : ℕ} (hi : n + 1 ≤ i) :
    eStar K ^ n * FMat K i j = FMat K (i - n) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih (by omega), eStar_mul_FMat K (by omega)]
    congr 1

private def unitalBound : ℤ ⊕ ℕ × ℕ → ℕ
  | .inl k => k.natAbs + 2
  | .inr (row, col) => max row col + 1

private theorem shiftRep_bracket_basis_FMat_entry_col {r : ℕ} {p : ℤ ⊕ ℕ × ℕ}
    (hp : unitalBound p ≤ r) (m : ℕ) :
    (shiftRep K ⁅unitalPathBasisElem K p, FMat K r r⁆).entry (r + m + 1) r =
      if p = .inl ((m + 1 : ℕ) : ℤ) then 1 else 0 := by
  classical
  rcases p with k | ⟨row, col⟩
  · cases k with
    | ofNat q =>
      cases q with
      | zero =>
        simp only [Int.ofNat_eq_natCast, Nat.cast_zero, unitalPathBasisElem_inl_zero]
        rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self, map_zero,
          Matrix.RcfMatrix.entry_zero]
        split_ifs with h
        · have := Sum.inl.inj h; omega
        · rfl
      | succ k =>
        dsimp [unitalBound] at hp
        rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ,
          LieRing.of_associative_ring_bracket, eGen_pow_mul_FMat K (by omega),
          FMat_mul_eGen_pow K (by omega), map_sub, shiftRep_FMat, shiftRep_FMat,
          Matrix.RcfMatrix.entry_sub]
        have h2 : (Matrix.RcfMatrix.single r (r - (k + 1)) (1 : K)).entry (r + m + 1) r = 0 :=
          Matrix.RcfMatrix.entry_single_of_ne
            (fun h ↦ by obtain ⟨h1, _⟩ := Prod.mk.inj h; omega) 1
        rw [h2, sub_zero, Matrix.RcfMatrix.entry_single]
        by_cases hkm : k = m
        · subst hkm; simp [add_assoc]
        · simp [hkm, show r + (k + 1) ≠ r + m + 1 by omega]
    | negSucc n =>
      dsimp [unitalBound] at hp
      rw [unitalPathBasisElem_inl_negSucc, LieRing.of_associative_ring_bracket,
        eStar_pow_mul_FMat K (by omega), FMat_mul_eStar_pow K (by omega), map_sub,
        shiftRep_FMat, shiftRep_FMat, Matrix.RcfMatrix.entry_sub,
        Matrix.RcfMatrix.entry_single_of_ne (fun h ↦ by obtain ⟨h1, _⟩ := Prod.mk.inj h; omega),
        Matrix.RcfMatrix.entry_single_of_ne (fun h ↦ by obtain ⟨h1, _⟩ := Prod.mk.inj h; omega),
        sub_zero]
      split_ifs with h
      · have := Sum.inl.inj h; omega
      · rfl
  · dsimp [unitalBound] at hp
    rw [unitalPathBasisElem_inr, LieRing.of_associative_ring_bracket, FMat_mul_FMat,
      FMat_mul_FMat]
    simp [show col ≠ r by omega, show r ≠ row by omega]

private theorem shiftRep_bracket_basis_FMat_entry_row {r : ℕ} {p : ℤ ⊕ ℕ × ℕ}
    (hp : unitalBound p ≤ r) (n : ℕ) :
    (shiftRep K ⁅unitalPathBasisElem K p, FMat K r r⁆).entry r (r + n + 1) =
      if p = .inl (Int.negSucc n) then -1 else 0 := by
  classical
  rcases p with k | ⟨row, col⟩
  · cases k with
    | ofNat q =>
      cases q with
      | zero =>
        simp only [Int.ofNat_eq_natCast, Nat.cast_zero, unitalPathBasisElem_inl_zero]
        rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self, map_zero]
        simp
      | succ k =>
        dsimp [unitalBound] at hp
        rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ,
          LieRing.of_associative_ring_bracket, eGen_pow_mul_FMat K (by omega),
          FMat_mul_eGen_pow K (by omega), map_sub, shiftRep_FMat, shiftRep_FMat,
          Matrix.RcfMatrix.entry_sub,
          Matrix.RcfMatrix.entry_single_of_ne (fun h ↦ by obtain ⟨h1, _⟩ := Prod.mk.inj h; omega),
          Matrix.RcfMatrix.entry_single_of_ne (fun h ↦ by obtain ⟨_, h2⟩ := Prod.mk.inj h; omega),
          sub_zero]
        split_ifs with h
        · have := Sum.inl.inj h; omega
        · rfl
    | negSucc q =>
      dsimp [unitalBound] at hp
      rw [unitalPathBasisElem_inl_negSucc, LieRing.of_associative_ring_bracket,
        eStar_pow_mul_FMat K (by omega), FMat_mul_eStar_pow K (by omega), map_sub,
        shiftRep_FMat, shiftRep_FMat, Matrix.RcfMatrix.entry_sub,
        Matrix.RcfMatrix.entry_single_of_ne (fun h ↦ by obtain ⟨_, h2⟩ := Prod.mk.inj h; omega),
        zero_sub, Matrix.RcfMatrix.entry_single]
      by_cases hqn : q = n
      · subst hqn; simp [add_assoc]
      · have hpne : (Sum.inl (Int.negSucc q) : ℤ ⊕ ℕ × ℕ) ≠ .inl (Int.negSucc n) := by
          intro h; exact hqn (Int.negSucc.inj (Sum.inl.inj h))
        simp [hpne, show r + (q + 1) ≠ r + n + 1 by omega]
  · dsimp [unitalBound] at hp
    rw [unitalPathBasisElem_inr, LieRing.of_associative_ring_bracket, FMat_mul_FMat,
      FMat_mul_FMat]
    simp [show col ≠ r by omega, show r ≠ row by omega]

/-- The Lie center `Z(T_K)` equals `K1` (`lem:center`). -/
theorem center_toeplitz_eq :
    LieAlgebra.center K (ToeplitzAlgebra K) = centerLieIdeal K := by
  apply le_antisymm
  · intro a ha
    let c := (unitalPathBasis K).repr a
    have hsum : (∑ p ∈ c.support, c p • unitalPathBasisElem K p) = a := by
      have hr := (unitalPathBasis K).linearCombination_repr a
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hr
      exact (Finset.sum_congr rfl fun p _ ↦ by rw [unitalPathBasis_apply]).trans hr
    let r : ℕ := c.support.sup unitalBound + 2
    have hbound : ∀ p ∈ c.support, unitalBound p ≤ r := fun p hp ↦
      (Finset.le_sup hp).trans (Nat.le_add_right _ 2)
    have hshift :
        ∑ p ∈ c.support, shiftRep K ⁅c p • unitalPathBasisElem K p, FMat K r r⁆ = 0 := by
      have hcom : ⁅a, FMat K r r⁆ = 0 := by rw [← lie_skew, ha (FMat K r r), neg_zero]
      have hs := congrArg (shiftRep K) hcom
      rwa [map_zero, ← hsum, sum_lie, map_sum] at hs
    have hinl_pos : ∀ m : ℕ, Sum.inl ((m + 1 : ℕ) : ℤ) ∈ c.support →
        c (.inl ((m + 1 : ℕ) : ℤ)) = 0 := fun m hm ↦ by
      have hent := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry (r + m + 1) r) hshift
      simp only [Matrix.RcfMatrix.entry_zero, Matrix.RcfMatrix.entry_sum, smul_lie, map_smul,
        Matrix.RcfMatrix.entry_smul, smul_eq_mul] at hent
      have hcongr : ∑ p ∈ c.support,
          c p * (shiftRep K ⁅unitalPathBasisElem K p, FMat K r r⁆).entry (r + m + 1) r =
          ∑ p ∈ c.support, if p = .inl ((m + 1 : ℕ) : ℤ) then c p else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [shiftRep_bracket_basis_FMat_entry_col K (hbound p hp) m]
          split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq'] at hent
      simpa [hm] using hent
    have hinl_neg : ∀ n : ℕ, Sum.inl (Int.negSucc n) ∈ c.support →
        c (.inl (Int.negSucc n)) = 0 := fun n hn ↦ by
      have hent := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry r (r + n + 1)) hshift
      simp only [Matrix.RcfMatrix.entry_zero, Matrix.RcfMatrix.entry_sum, smul_lie, map_smul,
        Matrix.RcfMatrix.entry_smul, smul_eq_mul] at hent
      have hcongr : ∑ p ∈ c.support,
          c p * (shiftRep K ⁅unitalPathBasisElem K p, FMat K r r⁆).entry r (r + n + 1) =
          ∑ p ∈ c.support, if p = .inl (Int.negSucc n) then -c p else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [shiftRep_bracket_basis_FMat_entry_row K (hbound p hp) n]
          split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq'] at hent
      simpa [hn] using hent
    let lam : K := c (.inl 0)
    let f : ToeplitzAlgebra K := a - lam • (1 : ToeplitzAlgebra K)
    have hf_mem : f ∈ FSubmodule K := by
      rw [← mem_ker_laurentHom_iff]
      have hkill : ∀ p ∈ c.support, p ≠ .inl 0 →
          laurentHom K (c p • unitalPathBasisElem K p) = 0 := fun p hp hne ↦ by
        rcases p with ((_ | m) | n) | ⟨row, col⟩
        · exact (hne rfl).elim
        · rw [Int.ofNat_eq_natCast, hinl_pos m hp, zero_smul, map_zero]
        · rw [hinl_neg n hp, zero_smul, map_zero]
        · simp
      have hrho : laurentHom K a = laurentHom K (lam • (1 : ToeplitzAlgebra K)) := by
        conv_lhs => rw [← hsum]
        rw [map_sum]
        by_cases h0 : (.inl 0 : ℤ ⊕ ℕ × ℕ) ∈ c.support
        · rw [Finset.sum_eq_single (.inl 0) (fun p hp hne ↦ hkill p hp hne)
            (fun h ↦ (h h0).elim), unitalPathBasisElem_inl_zero]
        · have hlam0 : lam = 0 := Finsupp.notMem_support_iff.mp h0
          rw [hlam0, zero_smul, map_zero]
          exact Finset.sum_eq_zero fun p hp ↦ hkill p hp (fun h ↦ h0 (h ▸ hp))
      rw [map_sub, hrho, sub_self]
    have hf_center : f ∈ LieAlgebra.center K (ToeplitzAlgebra K) := by
      refine (LieAlgebra.center K (ToeplitzAlgebra K)).sub_mem ha fun b ↦ ?_
      change ⁅b, lam • (1 : ToeplitzAlgebra K)⁆ = 0
      rw [lie_smul, LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, smul_zero]
    let d := (FBasis K).repr ⟨f, hf_mem⟩
    let Ωf := d.support
    have hf_sum : (∑ q ∈ Ωf, d q • FMat K q.1 q.2) = f := sum_repr_FBasis K ⟨f, hf_mem⟩
    have hd_zero : ∀ p i : ℕ, d (p, i) = 0 := fun p i ↦ by
      classical
      let j : ℕ := Ωf.sup Prod.fst + 1
      have hj_out : ∀ q ∈ Ωf, q.1 ≠ j := fun q hq ↦ by
        have hle : q.1 ≤ Ωf.sup Prod.fst := Finset.le_sup (f := Prod.fst) hq; omega
      have hcom : ⁅f, FMat K i j⁆ = 0 := by rw [← lie_skew, hf_center (FMat K i j), neg_zero]
      have hsf := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry p j)
        (congrArg (shiftRep K) hcom)
      rw [map_zero, ← hf_sum, sum_lie, map_sum, Matrix.RcfMatrix.entry_zero,
        Matrix.RcfMatrix.entry_sum] at hsf
      have hterm : ∑ q ∈ Ωf, (shiftRep K ⁅d q • FMat K q.1 q.2, FMat K i j⁆).entry p j =
          ∑ q ∈ Ωf, if q = (p, i) then d q else 0 := Finset.sum_congr rfl fun q hq ↦ by
        rw [smul_lie, LieRing.of_associative_ring_bracket, FMat_mul_FMat, FMat_mul_FMat]
        simp only [(hj_out q hq).symm, ↓reduceIte, sub_zero]
        by_cases hqi : q.2 = i
        · simp only [hqi, ↓reduceIte, map_smul, shiftRep_FMat, Matrix.RcfMatrix.entry_smul,
            Matrix.RcfMatrix.entry_single, smul_eq_mul]
          by_cases hqp : q.1 = p
          · have hqeq : q = (p, i) := Prod.ext hqp hqi
            simp [hqeq]
          · simp [hqp, show q ≠ (p, i) from fun h ↦ hqp (congrArg Prod.fst h)]
        · simp [hqi, show q ≠ (p, i) from fun h ↦ hqi (congrArg Prod.snd h)]
      rw [hterm, Finset.sum_ite_eq'] at hsf
      by_cases hpi : (p, i) ∈ Ωf
      · simpa [hpi] using hsf
      · exact Finsupp.notMem_support_iff.mp hpi
    have hf0 : f = 0 := by
      rw [← hf_sum]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [hd_zero q.1 q.2, zero_smul]
    rw [mem_centerLieIdeal_iff]
    exact ⟨lam, eq_add_of_sub_eq hf0 ▸ by simp⟩
  · intro a ha b
    obtain ⟨lam, rfl⟩ := (mem_centerLieIdeal_iff K).mp ha
    change ⁅b, lam • (1 : ToeplitzAlgebra K)⁆ = 0
    rw [lie_smul, LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, smul_zero]

theorem mem_center_toeplitz_iff {a : ToeplitzAlgebra K} :
    a ∈ LieAlgebra.center K (ToeplitzAlgebra K) ↔
      ∃ lam : K, a = lam • (1 : ToeplitzAlgebra K) := by
  rw [center_toeplitz_eq, mem_centerLieIdeal_iff]

/-- The associative center of `ToeplitzAlgebra K` is `⊥ = K1` (`lem:center`). -/
theorem subalgebra_center_toeplitz_eq_bot :
    Subalgebra.center K (ToeplitzAlgebra K) = ⊥ := by
  ext a
  rw [Subalgebra.mem_center_iff, Algebra.mem_bot]
  have hiff : (∀ b : ToeplitzAlgebra K, b * a = a * b) ↔
      a ∈ LieAlgebra.center K (ToeplitzAlgebra K) := by
    simp only [LieModule.mem_maxTrivSubmodule, LieRing.of_associative_ring_bracket, sub_eq_zero]
  rw [hiff, mem_center_toeplitz_iff]
  exact ⟨fun ⟨lam, h⟩ ↦ ⟨lam, h ▸ (Algebra.algebraMap_eq_smul_one lam).symm⟩,
    fun ⟨lam, h⟩ ↦ ⟨lam, h ▸ Algebra.algebraMap_eq_smul_one lam⟩⟩

end CommRingCenter

section Noncentral

variable (K : Type u) [Field K]

/-- Every noncentral Lie ideal of `T_K^-` contains `s = [F, F]` (`prop:noncentral-contains-s`). -/
theorem sLieIdeal_le_of_not_le_center (L : LieIdeal K (ToeplitzAlgebra K))
    (hL : ¬ L ≤ LieAlgebra.center K (ToeplitzAlgebra K)) :
    sLieIdeal K ≤ L := by
  obtain ⟨a, haL, hac⟩ : ∃ a ∈ L, a ∉ LieAlgebra.center K (ToeplitzAlgebra K) := by
    by_contra h; exact hL fun a ha ↦ by_contra fun hac ↦ h ⟨a, ha, hac⟩
  rw [LieModule.mem_maxTrivSubmodule] at hac
  obtain ⟨b, hba_ne⟩ : ∃ b : ToeplitzAlgebra K, ⁅b, a⁆ ≠ 0 := by
    by_contra h; exact hac fun b ↦ by_contra fun hb0 ↦ h ⟨b, hb0⟩
  have hba_F : ⁅b, a⁆ ∈ FLieIdeal K := by
    rw [mem_FLieIdeal_iff, ← mem_ker_laurentHom_iff, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul, mul_comm (laurentHom K b), sub_self]
  let J : LieIdeal K ↥(FLieIdeal K) := L.comap (FLieIdeal K).incl
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ by
    apply hba_ne
    have hmem : (⟨⁅b, a⁆, hba_F⟩ : ↥(FLieIdeal K)) ∈ J :=
      (LieIdeal.mem_comap (f := (FLieIdeal K).incl)).mpr (L.lie_mem haL)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  intro x hx
  have hxF : x ∈ FLieIdeal K := (mem_FLieIdeal_iff K).mpr (sSubmodule_le_FSubmodule K hx)
  exact (LieIdeal.mem_comap (f := (FLieIdeal K).incl)).mp
    (sLieIdealF_le_of_ne_bot K J hJ_ne
      ((mem_sLieIdealF_iff K (x := ⟨x, hxF⟩)).mpr ((mem_sLieIdeal_iff K).mp hx)))

end Noncentral

end CenterAndNoncentral

end Papers.arxiv_2609_04745
