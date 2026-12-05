module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Linear Group Sampling Helpers (Section 5.1)

This module provides `GL(n, F)` reparametrization, exact single-point and pairwise near-uniformity
bounds, finite Bonferroni, and linear-independence sample concentration used in the small-distance
analysis of semi-sample-based testers (`main.tex:1100-1147`).
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section SmallDistanceHelpers

variable {F : Type*} [Field F] [Fintype F]

/-- Noncomputable `Fintype` instance on `GL(n, F) = (Fin n → F) ≃ₗ[F] (Fin n → F)`. -/
@[instance_reducible]
noncomputable def fintypeLinearEquiv (n : ℕ) :
    Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := by
  have _ : Finite ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
    Finite.of_injective (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ (T : (Fin n → F) → (Fin n → F)))
      DFunLike.coe_injective
  exact Fintype.ofFinite _

omit [Fintype F] in
/-- Restricting an affine-invariant family `C` on `Fin n → F` to `n`-dimensional subspaces yields
`C` itself. -/
theorem restrictedFamily_self {n : ℕ} {C : Set ((Fin n → F) → F)} (hC : IsAffineInvariant C) :
    restrictedFamily C n = C := by
  let W₀ : LinearSubspaceK F n n := ⟨⊤, by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]⟩
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := (linearParam W₀).trans Submodule.topEquiv
  have hW₀ : ∀ z, linearEmbed W₀ z = e z := fun _ ↦ by rw [linearEmbed_apply]; rfl
  ext g
  have hg_eq : g = restrictLinear (g ∘ e.symm) W₀ := by
    ext z; simp [restrictLinear_apply, hW₀]
  constructor
  · intro hg
    rw [hg_eq, restrictLinear_mem_restrictedFamily_iff hC] at hg
    obtain ⟨h, hh, hagree⟩ := hg
    have heq : g ∘ e.symm = h := funext fun x ↦ hagree x trivial
    have h' := hC.comp_linearEquiv hh e
    convert h' using 1
    ext z; simp [← heq]
  · intro hg
    rw [hg_eq, restrictLinear_mem_restrictedFamily_iff hC]
    exact ⟨g ∘ e.symm, hC.comp_linearEquiv hg e.symm, fun _ _ ↦ rfl⟩

/-- Existence of a canonical `k`-dimensional linear subspace of `Fin n → F` whenever `k ≤ n`. -/
noncomputable def stdSubspaceK {n k : ℕ} (hkn : k ≤ n) : LinearSubspaceK F n k :=
  let L : (Fin k → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun z i ↦ if h : i.val < k then z ⟨i.val, h⟩ else 0
      map_add' := fun x y ↦ by ext i; by_cases h : i.val < k <;> simp [h]
      map_smul' := fun c x ↦ by ext i; by_cases h : i.val < k <;> simp [h] }
  have hinj : Function.Injective L := fun x y h ↦ by
    ext j
    have hj : j.val < n := lt_of_lt_of_le j.isLt hkn
    have hval := congrFun h ⟨j.val, hj⟩
    simpa [L, j.isLt] using hval
  ⟨LinearMap.range L, by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]⟩

/-- Averaging `sampleBasedRejectProb (C_k) s (f ∘ T ∘ linearEmbed U₀)` over all `T ∈ GL(n, F)`
equals `semiSampleRejectProb C k s f` (`main.tex:1100-1109`). -/
theorem semiSampleRejectProb_eq_avg_linearEquiv {n k s : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hkn : k ≤ n) (U₀ : LinearSubspaceK F n k)
    (f : (Fin n → F) → F) :
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    semiSampleRejectProb C k s f =
      (∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
          sampleBasedRejectProb (restrictedFamily C k) s (f ∘ T ∘ linearEmbed U₀)) /
        (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) := by
  classical
  intro _
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  let Φ : ((Fin n → F) ≃ₗ[F] (Fin n → F)) → LinearSubspaceK F n k :=
    fun T ↦ ⟨U₀.1.map T.toLinearMap, by rw [LinearEquiv.finrank_map_eq, U₀.2]⟩
  -- Every fiber `{T | Φ T = U}` has the same size as `{T | Φ T = U₀}`.
  have hfib_card : ∀ U : LinearSubspaceK F n k,
      (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ Φ T = U).card =
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ Φ T = U₀).card := by
    intro U
    obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq (linearEmbed U₀) (linearEmbed U)
      (linearEmbed_injective U₀) (linearEmbed_injective U)
    have hAU : U₀.1.map A.toLinearMap = U.1 := by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨y, hy, rfl⟩
        let z := (linearParam U₀).symm ⟨y, hy⟩
        have hyz : linearEmbed U₀ z = y := by simp [z, linearEmbed_apply]
        rw [← hyz, hA z, linearEmbed_apply]
        exact (linearParam U z).2
      · intro hx
        let z := (linearParam U).symm ⟨x, hx⟩
        have hxz : linearEmbed U z = x := by simp [z, linearEmbed_apply]
        refine ⟨linearEmbed U₀ z, ?_, ?_⟩
        · rw [linearEmbed_apply]; exact (linearParam U₀ z).2
        · rw [hA z, hxz]
    refine Finset.card_bij (fun T _ ↦ T.trans A.symm) (fun T hT ↦ ?_)
      (fun T₁ _ T₂ _ h ↦ LinearEquiv.ext fun x ↦ by
        have hx := congrArg (fun E ↦ A (E x)) h; simpa using hx) ?_
    · have hTU : U₀.1.map T.toLinearMap = U.1 := congrArg Subtype.val (Finset.mem_filter.mp hT).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
      change U₀.1.map (A.symm.toLinearMap.comp T.toLinearMap) = U₀.1
      rw [Submodule.map_comp, hTU, ← hAU, ← Submodule.map_comp]
      ext x
      simp
    · intro T hT
      have hTU₀ : U₀.1.map T.toLinearMap = U₀.1 := congrArg Subtype.val (Finset.mem_filter.mp hT).2
      refine ⟨T.trans A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, ?_⟩
      · change U₀.1.map (A.toLinearMap.comp T.toLinearMap) = U.1
        rw [Submodule.map_comp, hTU₀, hAU]
      · exact LinearEquiv.ext fun x ↦ by simp
  -- On any `T` with `Φ T = U`, `sampleBasedRejectProb` agrees with `restrictLinear f U`.
  have hfib_val : ∀ (U : LinearSubspaceK F n k) (T : (Fin n → F) ≃ₗ[F] (Fin n → F)),
      Φ T = U →
        sampleBasedRejectProb (restrictedFamily C k) s (f ∘ T ∘ linearEmbed U₀) =
          sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f U) := by
    intro U T hTU
    have hmap : U₀.1.map T.toLinearMap = U.1 := congrArg Subtype.val hTU
    have hmem : ∀ z : Fin k → F, T (linearEmbed U₀ z) ∈ U.1 := fun z ↦ by
      rw [← hmap]
      exact Submodule.mem_map.mpr ⟨linearEmbed U₀ z,
        by rw [linearEmbed_apply]; exact (linearParam U₀ z).2, rfl⟩
    let L : (Fin k → F) →ₗ[F] (Fin k → F) :=
      { toFun := fun z ↦ (linearParam U).symm ⟨T (linearEmbed U₀ z), hmem z⟩
        map_add' := fun x y ↦ by
          apply (linearParam U).injective
          simp only [LinearEquiv.apply_symm_apply, map_add]
          rfl
        map_smul' := fun c x ↦ by
          apply (linearParam U).injective
          simp only [LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
          rfl }
    have hinj : Function.Injective L := fun x y h ↦ by
      have h1 := congrArg (fun w ↦ ((linearParam U w : U.1) : Fin n → F)) h
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply] at h1
      exact linearEmbed_injective U₀ (T.injective h1)
    let e : (Fin k → F) ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective L
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hcomp : f ∘ T ∘ linearEmbed U₀ = restrictLinear f U ∘ e := by
      ext z
      simp only [Function.comp_apply, restrictLinear_apply, linearEmbed_apply, e,
        LinearEquiv.ofBijective_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.apply_symm_apply]
    rw [hcomp]
    exact sampleBasedRejectProb_comp_linearEquiv (restrictedFamily_isAffineInvariant hC) s
      (restrictLinear f U) e
  -- Partition `∑ T` by `U = Φ T`
  set c₀ := (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ Φ T = U₀).card
  have hc₀_pos : 0 < c₀ := by
    refine Finset.card_pos.mpr ⟨LinearEquiv.refl F (Fin n → F), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    exact Submodule.map_id U₀.1
  have hcard_GL : Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) =
      c₀ * Fintype.card (LinearSubspaceK F n k) := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ((Fin n → F) ≃ₗ[F] (Fin n → F))))
      (t := (Finset.univ : Finset (LinearSubspaceK F n k)))
      (f := Φ) (fun _ _ ↦ Finset.mem_univ _)
    have h2 : ∑ U : LinearSubspaceK F n k,
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ Φ T = U).card =
        ∑ _U : LinearSubspaceK F n k, c₀ := Finset.sum_congr rfl fun U _ ↦ hfib_card U
    rw [Finset.card_univ, h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
    exact h1
  have hsum_part : ∑ T : (Fin n → F) ≃ₗ[F] (Fin n → F),
        sampleBasedRejectProb (restrictedFamily C k) s (f ∘ T ∘ linearEmbed U₀) =
      (c₀ : ℝ) * ∑ U : LinearSubspaceK F n k,
        sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f U) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Φ)
      (t := (Finset.univ : Finset (LinearSubspaceK F n k))) (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hterm : ∀ T ∈ Finset.univ.filter (fun T ↦ Φ T = U),
        sampleBasedRejectProb (restrictedFamily C k) s (f ∘ T ∘ linearEmbed U₀) =
          sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f U) :=
      fun T hT ↦ hfib_val U T (Finset.mem_filter.mp hT).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfib_card U, nsmul_eq_mul]
  rw [semiSampleRejectProb_eq_div, hsum_part, hcard_GL, Nat.cast_mul]
  have hc₀_ne : (c₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc₀_pos)
  have hGk_ne : (Fintype.card (LinearSubspaceK F n k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_linearSubspaceK_pos (F := F) hkn))
  field_simp

/-- Exact single-point uniformity of `T u` over `F^n \ {0}` for `T ∈ GL(n, F)` and `u ≠ 0`. -/
theorem card_linearEquiv_apply_mem {n : ℕ} {u : Fin n → F} (hu : u ≠ 0)
    (Δ' : Finset (Fin n → F)) (h0 : (0 : Fin n → F) ∉ Δ') :
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    let _ : DecidablePred (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u ∈ Δ') := Classical.decPred _
    ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u ∈ Δ').card : ℝ) /
      (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) =
      (Δ'.card : ℝ) / ((Fintype.card F : ℝ) ^ n - 1) := by
  classical
  intro _ _
  have hfib : ∀ v : Fin n → F, v ≠ 0 →
      (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u = v).card =
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u = u).card := by
    intro v hv
    let Lu : (Fin 1 → F) →ₗ[F] (Fin n → F) :=
      { toFun := fun c ↦ c 0 • u
        map_add' := fun a b ↦ by simp [add_smul]
        map_smul' := fun r a ↦ by simp [mul_smul] }
    let Lv : (Fin 1 → F) →ₗ[F] (Fin n → F) :=
      { toFun := fun c ↦ c 0 • v
        map_add' := fun a b ↦ by simp [add_smul]
        map_smul' := fun r a ↦ by simp [mul_smul] }
    have hLu : Function.Injective Lu := fun a b h ↦ by
      ext i; fin_cases i
      have : (a 0 - b 0) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact h
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hu)
    have hLv : Function.Injective Lv := fun a b h ↦ by
      ext i; fin_cases i
      have : (a 0 - b 0) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact h
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)
    obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq Lu Lv hLu hLv
    have hAu : A u = v := by
      have := hA (fun _ ↦ 1)
      simpa [Lu, Lv] using this
    refine Finset.card_bij (fun T _ ↦ T.trans A.symm) (fun T hT ↦ ?_)
      (fun T₁ _ T₂ _ h ↦ LinearEquiv.ext fun x ↦ by
        have := congrArg (fun E ↦ A (E x)) h; simpa using this) ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [LinearEquiv.trans_apply, (Finset.mem_filter.mp hT).2, ← hAu,
        LinearEquiv.symm_apply_apply]
    · intro T hT
      refine ⟨T.trans A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        LinearEquiv.ext fun x ↦ by simp⟩
      simp only [LinearEquiv.trans_apply, (Finset.mem_filter.mp hT).2, hAu]
  set c₁ := (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u = u).card
  have hc₁_pos : 0 < c₁ := Finset.card_pos.mpr
    ⟨LinearEquiv.refl F (Fin n → F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let nz : Finset (Fin n → F) := Finset.univ.erase 0
  have hcard_nz : nz.card = Fintype.card F ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hGL : Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) = c₁ * nz.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ((Fin n → F) ≃ₗ[F] (Fin n → F)))) (t := nz)
      (f := fun T ↦ T u) (fun T _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hu (T.injective (h.trans (map_zero T).symm)), Finset.mem_univ _⟩)
    have h2 : ∑ v ∈ nz, (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u = v).card =
        ∑ _v ∈ nz, c₁ := Finset.sum_congr rfl fun v hv ↦ hfib v (Finset.mem_erase.mp hv).1
    rw [Finset.card_univ, h2, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hhit : (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u ∈ Δ').card =
      c₁ * Δ'.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u ∈ Δ') (t := Δ')
      (f := fun T ↦ T u) (fun T hT ↦ (Finset.mem_filter.mp hT).2)
    have h2 : ∑ v ∈ Δ', ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n →
      F) ↦ T u ∈ Δ').filter
          fun T ↦ T u = v).card = ∑ _v ∈ Δ', c₁ := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
      rw [← hfib v hne0]
      congr 1; ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl; exact hv
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have h1_le : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n _ (Fintype.card_pos (α := F))
  have hnz_pos : 0 < nz.card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩⟩
  have hnz_cast : (nz.card : ℝ) = (Fintype.card F : ℝ) ^ n - 1 := by
    rw [hcard_nz, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one]
  have hhit_eq : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u ∈ Δ').card : ℝ) =
      (c₁ : ℝ) * (Δ'.card : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast hhit
  rw [hhit_eq, hGL, Nat.cast_mul, hnz_cast]
  have hc₁_ne : (c₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc₁_pos)
  have hden_ne : (Fintype.card F : ℝ) ^ n - 1 ≠ 0 := by
    rw [← hnz_cast]; exact Nat.cast_ne_zero.mpr (ne_of_gt hnz_pos)
  field_simp

/-- Pairwise near-independence of `(T u₁, T u₂)` for linearly independent `u₁, u₂` and uniform
`T ∈ GL(n, F)`. -/
theorem card_linearEquiv_apply_pair_mem {n : ℕ} {u₁ u₂ : Fin n → F}
    (hu₁ : u₁ ≠ 0) (hind : ∀ c : F, u₂ ≠ c • u₁)
    (Δ' : Finset (Fin n → F)) (h0 : (0 : Fin n → F) ∉ Δ') :
    let _ : Fintype ((Fin n → F) ≃ₗ[F] (Fin n → F)) := fintypeLinearEquiv n
    let _ : DecidablePred (fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u₁ ∈ Δ' ∧ T u₂ ∈ Δ') :=
      Classical.decPred _
    ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        T u₁ ∈ Δ' ∧ T u₂ ∈ Δ').card : ℝ) /
      (Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) : ℝ) ≤
      (Δ'.card : ℝ) ^ 2 /
        (((Fintype.card F : ℝ) ^ n - 1) * ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ))) := by
  classical
  intro _ _
  let Indep : Finset ((Fin n → F) × (Fin n → F)) :=
    Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧ ∀ c : F, p.2 ≠ c • p.1
  have hu_mem : (u₁, u₂) ∈ Indep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁, hind⟩
  let pairMap (p : (Fin n → F) × (Fin n → F)) : (Fin 2 → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun c ↦ c 0 • p.1 + c 1 • p.2
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_add, mul_smul] }
  have hlinMap_inj : ∀ p ∈ Indep, Function.Injective (pairMap p) := by
    rintro ⟨v₁, v₂⟩ hp a b h
    have ⟨hv₁, hvind⟩ := (Finset.mem_filter.mp hp).2
    have hdiff : (a 0 - b 0) • v₁ + (a 1 - b 1) • v₂ = 0 := by
      simp only [sub_smul]
      have h' : a 0 • v₁ + a 1 • v₂ = b 0 • v₁ + b 1 • v₂ := h
      calc
        a 0 • v₁ - b 0 • v₁ + (a 1 • v₂ - b 1 • v₂)
          = (a 0 • v₁ + a 1 • v₂) - (b 0 • v₁ + b 1 • v₂) := by abel
        _ = 0 := sub_eq_zero.mpr h'
    have h1 : a 1 = b 1 := by
      by_contra hne
      have hne0 : a 1 - b 1 ≠ 0 := sub_ne_zero.mpr hne
      have hv2 : v₂ = (-(a 1 - b 1)⁻¹ * (a 0 - b 0)) • v₁ := by
        have hmul := congrArg (fun x ↦ (a 1 - b 1)⁻¹ • x) hdiff
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at hmul
        have heq := eq_neg_of_add_eq_zero_right hmul
        rw [heq, ← neg_smul, neg_mul]
      exact hvind _ hv2
    have h0' : a 0 = b 0 := by
      rw [h1, sub_self, zero_smul, add_zero] at hdiff
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hv₁)
    ext i; fin_cases i <;> assumption
  have hfib : ∀ p ∈ Indep,
      (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ (T u₁, T u₂) = p).card =
        (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (T u₁, T u₂) = (u₁, u₂)).card := by
    intro p hp
    obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq (pairMap (u₁, u₂)) (pairMap p)
      (hlinMap_inj _ hu_mem) (hlinMap_inj _ hp)
    have hA1 : A u₁ = p.1 := by
      have := hA ![1, 0]; simpa [pairMap] using this
    have hA2 : A u₂ = p.2 := by
      have := hA ![0, 1]; simpa [pairMap] using this
    refine Finset.card_bij (fun T _ ↦ T.trans A.symm) (fun T hT ↦ ?_)
      (fun T₁ _ T₂ _ h ↦ LinearEquiv.ext fun x ↦ by
        have := congrArg (fun E ↦ A (E x)) h; simpa using this) ?_
    · have hTp := (Finset.mem_filter.mp hT).2
      have h1 : T u₁ = p.1 := congrArg Prod.fst hTp
      have h2 : T u₂ = p.2 := congrArg Prod.snd hTp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · simp [h1, ← hA1]
      · simp [h2, ← hA2]
    · intro T hT
      have hTu := (Finset.mem_filter.mp hT).2
      have h1 : T u₁ = u₁ := congrArg Prod.fst hTu
      have h2 : T u₂ = u₂ := congrArg Prod.snd hTu
      refine ⟨T.trans A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩,
        LinearEquiv.ext fun x ↦ by simp⟩
      · simp [h1, hA1]
      · simp [h2, hA2]
  -- Count `Indep.card = (q^n - 1) * (q^n - q)`
  have hcard_Indep : Indep.card =
    (Fintype.card F ^ n - 1) * (Fintype.card F ^ n - Fintype.card F) := by
    have hsum : Indep.card =
        ∑ v₁ ∈ (Finset.univ.erase (0 : Fin n → F)),
          (Finset.univ.filter fun v₂ : Fin n → F ↦ ∀ c : F, v₂ ≠ c • v₁).card := by
      have hbi : Indep = (Finset.univ.erase (0 : Fin n → F)).biUnion fun v₁ ↦
          (Finset.univ.filter fun v₂ : Fin n →
            F ↦ ∀ c : F, v₂ ≠ c • v₁).image fun v₂ ↦ (v₁, v₂) := by
        ext ⟨v₁, v₂⟩
        simp only [Indep, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_biUnion,
          Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hv₁, hv₂⟩; exact ⟨v₁, hv₁, v₂, hv₂, rfl, rfl⟩
        · rintro ⟨w₁, hw₁, w₂, hw₂, rfl, rfl⟩; exact ⟨hw₁, hw₂⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.card_image_of_injective _ (fun a b h ↦ by
          simpa using h)
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p ha hb
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hb
        exact hab (congrArg Prod.fst heq).symm
    have hinner : ∀ v₁ ∈ Finset.univ.erase (0 : Fin n → F),
        (Finset.univ.filter fun v₂ : Fin n → F ↦ ∀ c : F, v₂ ≠ c • v₁).card =
          Fintype.card F ^ n - Fintype.card F := fun v₁ hv₁ ↦ by
      have hne0 : v₁ ≠ 0 := (Finset.mem_erase.mp hv₁).1
      let line : Finset (Fin n → F) := Finset.univ.image fun c : F ↦ c • v₁
      have hline_card : line.card = Fintype.card F := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          have : (a - b) • v₁ = 0 := by rw [sub_smul, sub_eq_zero]; exact h
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hne0)), Finset.card_univ]
      have hsdiff : Finset.univ.filter (fun v₂ : Fin n → F ↦ ∀ c : F, v₂ ≠ c • v₁) =
          Finset.univ \ line := by
        ext v₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, line,
          Finset.mem_image, not_exists]
        exact ⟨fun h c heq ↦ h c heq.symm, fun h c heq ↦ h c heq.symm⟩
      rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, hline_card]
    rw [hsum, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  set c₂ := (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
    (T u₁, T u₂) = (u₁, u₂)).card
  have hc₂_pos : 0 < c₂ := Finset.card_pos.mpr
    ⟨LinearEquiv.refl F (Fin n → F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hT_mem : ∀ T : (Fin n → F) ≃ₗ[F] (Fin n → F), (T u₁, T u₂) ∈ Indep := fun T ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ hu₁ (T.injective (h.trans (map_zero T).symm)),
      fun c h ↦ hind c (T.injective (h.trans (map_smul T c u₁).symm))⟩
  have hGL : Fintype.card ((Fin n → F) ≃ₗ[F] (Fin n → F)) = c₂ * Indep.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ((Fin n → F) ≃ₗ[F] (Fin n → F)))) (t := Indep)
      (f := fun T ↦ (T u₁, T u₂)) (fun T _ ↦ hT_mem T)
    have h2 : ∑ p ∈ Indep, (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
          (T u₁, T u₂) = p).card = ∑ _p ∈ Indep, c₂ := Finset.sum_congr rfl hfib
    rw [Finset.card_univ, h2, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  let hitIndep : Finset ((Fin n → F) × (Fin n → F)) :=
    Indep.filter fun p ↦ p.1 ∈ Δ' ∧ p.2 ∈ Δ'
  have hhit_eq : (Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        T u₁ ∈ Δ' ∧ T u₂ ∈ Δ').card = c₂ * hitIndep.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦ T u₁ ∈ Δ' ∧ T u₂ ∈ Δ')
      (t := hitIndep) (f := fun T ↦ (T u₁, T u₂))
      (fun T hT ↦ Finset.mem_filter.mpr ⟨hT_mem T, (Finset.mem_filter.mp hT).2⟩)
    have h2 : ∑ p ∈ hitIndep,
          ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
              T u₁ ∈ Δ' ∧ T u₂ ∈ Δ').filter fun T ↦ (T u₁, T u₂) = p).card =
          ∑ _p ∈ hitIndep, c₂ := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← hfib p (Finset.mem_filter.mp hp).1]
      congr 1; ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro heq
      have hhp := (Finset.mem_filter.mp hp).2
      have h1 : T u₁ = p.1 := congrArg Prod.fst heq
      have h2 : T u₂ = p.2 := congrArg Prod.snd heq
      rw [h1, h2]
      exact hhp
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hhit_le : hitIndep.card ≤ Δ'.card * Δ'.card := by
    have hsub : hitIndep ⊆ Δ' ×ˢ Δ' := fun p hp ↦
      Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_product Δ' Δ')
  have hIndep_pos : 0 < Indep.card := Finset.card_pos.mpr ⟨(u₁, u₂), hu_mem⟩
  have hq_le_qn : Fintype.card F ≤ Fintype.card F ^ n := by
    have hn1 : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0; exact hu₁ (Subsingleton.elim _ _)
    calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hn1
  have h1_le_qn : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n _ (Fintype.card_pos (α := F))
  have hIndep_cast : (Indep.card : ℝ) =
      ((Fintype.card F : ℝ) ^ n - 1) * ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ)) := by
    rw [hcard_Indep, Nat.cast_mul, Nat.cast_sub h1_le_qn, Nat.cast_sub hq_le_qn,
      Nat.cast_pow, Nat.cast_one]
  have hnum_eq : ((Finset.univ.filter fun T : (Fin n → F) ≃ₗ[F] (Fin n → F) ↦
        T u₁ ∈ Δ' ∧ T u₂ ∈ Δ').card : ℝ) = (c₂ : ℝ) * (hitIndep.card : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast hhit_eq
  rw [hnum_eq, hGL, Nat.cast_mul, hIndep_cast]
  have hc₂_posR : (0 : ℝ) < (c₂ : ℝ) := Nat.cast_pos.mpr hc₂_pos
  have hIndep_posR : (0 : ℝ) <
      ((Fintype.card F : ℝ) ^ n - 1) * ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ)) := by
    rw [← hIndep_cast]; exact Nat.cast_pos.mpr hIndep_pos
  rw [mul_div_mul_left _ _ (ne_of_gt hc₂_posR)]
  refine div_le_div_of_nonneg_right ?_ hIndep_posR.le
  have hcast : (hitIndep.card : ℝ) ≤ (Δ'.card : ℝ) * (Δ'.card : ℝ) := by exact_mod_cast hhit_le
  linarith [sq (Δ'.card : ℝ)]

/-- Elementary Bonferroni inequality for a finite union of events over a finite sample space. -/
theorem bonferroni_exists {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (I : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun ω : Ω ↦ ∃ i ∈ I, P i ω)] :
    (∑ i ∈ I, ((Finset.univ.filter fun ω : Ω ↦ P i ω).card : ℝ)) -
        (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I.erase i,
          ((Finset.univ.filter fun ω : Ω ↦ P i ω ∧ P j ω).card : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω ↦ ∃ i ∈ I, P i ω).card : ℝ) := by
  have hpoint : ∀ ω : Ω,
      (∑ i ∈ I, if P i ω then (1 : ℝ) else 0) -
          (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I.erase i, (if P i ω ∧ P j ω then (1 : ℝ) else 0) ≤
        if ∃ i ∈ I, P i ω then (1 : ℝ) else 0 := by
    intro ω
    set k : ℕ := (I.filter fun i ↦ P i ω).card
    have h1 : ∑ i ∈ I, (if P i ω then (1 : ℝ) else 0) = (k : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ I, ∑ j ∈ I.erase i, (if P i ω ∧ P j ω then (1 : ℝ) else 0) =
        (k : ℝ) * ((k : ℝ) - 1) := by
      have hterm : ∀ i ∈ I,
          ∑ j ∈ I.erase i, (if P i ω ∧ P j ω then (1 : ℝ) else 0) =
            if P i ω then ((k : ℝ) - 1) else 0 := fun i hi ↦ by
        by_cases hPi : P i ω
        · simp only [hPi, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfil : (I.erase i).filter (fun j ↦ P j ω) = (I.filter fun j ↦ P j ω).erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have hi_mem : i ∈ I.filter (fun j ↦ P j ω) := Finset.mem_filter.mpr ⟨hi, hPi⟩
          have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i, hi_mem⟩
          rw [hfil, Finset.card_erase_of_mem hi_mem, Nat.cast_sub hk1, Nat.cast_one]
        · simp only [hPi, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
    by_cases hex : ∃ i ∈ I, P i ω
    · simp only [hex, ↓reduceIte]
      have hk1 : 1 ≤ k := by
        obtain ⟨i, hi, hPi⟩ := hex
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hPi⟩⟩
      have hquad : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        by_cases hk2 : k = 1
        · rw [hk2]; norm_num
        · have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
          nlinarith
      linarith
    · simp only [hex, ↓reduceIte]
      have hk0 : k = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hPi; exact hex ⟨i, hi, hPi⟩
      rw [hk0]; norm_num
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦ hpoint ω
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hA : ∑ ω : Ω, ∑ i ∈ I, (if P i ω then (1 : ℝ) else 0) =
      ∑ i ∈ I, ((Finset.univ.filter fun ω : Ω ↦ P i ω).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB : ∑ ω : Ω, ∑ i ∈ I, ∑ j ∈ I.erase i, (if P i ω ∧ P j ω then (1 : ℝ) else 0) =
      ∑ i ∈ I, ∑ j ∈ I.erase i, ((Finset.univ.filter fun ω : Ω ↦ P i ω ∧ P j ω).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hC : ∑ ω : Ω, (if ∃ i ∈ I, P i ω then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun ω : Ω ↦ ∃ i ∈ I, P i ω).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hA, hB, hC] at hsum
  exact hsum

/-- Indices `j : Fin s₂` whose sample `S₂ j` is nonzero and not a scalar multiple of any earlier
sample `S₂ i` (`i < j`), forming a pairwise linearly independent subset of `S₂`. -/
noncomputable def linIndepIdx {k s₂ : ℕ} (S₂ : Fin s₂ → (Fin k → F)) : Finset (Fin s₂) :=
  let _ : DecidablePred (fun j : Fin s₂ ↦
      S₂ j ≠ 0 ∧ ∀ i : Fin s₂, i < j → ∀ c : F, S₂ j ≠ c • S₂ i) := Classical.decPred _
  Finset.univ.filter fun j : Fin s₂ ↦
    S₂ j ≠ 0 ∧ ∀ i : Fin s₂, i < j → ∀ c : F, S₂ j ≠ c • S₂ i

omit [Fintype F] in
theorem mem_linIndepIdx_iff {k s₂ : ℕ} (S₂ : Fin s₂ → (Fin k → F)) (j : Fin s₂) :
    j ∈ linIndepIdx S₂ ↔ S₂ j ≠ 0 ∧ ∀ i : Fin s₂, i < j → ∀ c : F, S₂ j ≠ c • S₂ i := by
  unfold linIndepIdx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- When `q * s₂ / q^k ≤ 1 / 1000`, at least `95%` of uniform `s₂`-tuples `S₂` in `F^k` have
`0.98 * s₂ ≤ (linIndepIdx S₂).card`. -/
theorem prob_linIndepIdx_large {k s₂ : ℕ} (hs₂ : 0 < s₂)
    (hsq : (Fintype.card F : ℝ) * (s₂ : ℝ) / (Fintype.card F : ℝ) ^ k ≤ 1 / 1000) :
    let _ : DecidablePred (fun S₂ : Fin s₂ → (Fin k → F) ↦
        (0.98 : ℝ) * (s₂ : ℝ) ≤ ((linIndepIdx S₂).card : ℝ)) := Classical.decPred _
    (0.95 : ℝ) ≤
      ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin k → F) ↦
          (0.98 : ℝ) * (s₂ : ℝ) ≤ ((linIndepIdx S₂).card : ℝ)).card : ℝ) /
        (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
  classical
  intro _
  set q : ℝ := (Fintype.card F : ℝ)
  have hqk_pos : (0 : ℝ) < q ^ k := card_field_pow_pos F k
  have htot_eq : (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) = (q ^ k) ^ s₂ := by
    simp [q]
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
    rw [htot_eq]; positivity
  -- For each `j : Fin s₂`, at most `(s₂ * q) * (q^k)^(s₂ - 1)` tuples have `j ∉ linIndepIdx S₂`.
  have hmiss_j : ∀ j : Fin s₂,
      ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin k → F) ↦ j ∉ linIndepIdx S₂).card : ℝ) ≤
        (q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1) := by
    intro j
    let e := Equiv.piSplitAt j (fun _ : Fin s₂ ↦ Fin k → F)
    let badPair (rest : {i : Fin s₂ // i ≠ j} → (Fin k → F)) : Finset (Fin k → F) :=
      insert 0 ((Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j).biUnion fun i ↦
        Finset.univ.image fun c : F ↦ c • rest i)
    have hbad_card : ∀ rest, (badPair rest).card ≤ Fintype.card F * s₂ := fun rest ↦ by
      have h1 : (badPair rest).card ≤ 1 +
          ((Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j).biUnion fun i ↦
            Finset.univ.image fun c : F ↦ c • rest i).card :=
        (Finset.card_insert_le _ _).trans_eq (Nat.add_comm _ 1)
      have h2 : ((Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j).biUnion fun i ↦
            Finset.univ.image fun c : F ↦ c • rest i).card ≤
          (Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j).card * Fintype.card F := by
        calc
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j),
                (Finset.univ.image fun c : F ↦ c • rest i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j),
                Fintype.card F := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hlt_cnt : (Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j).card ≤
        s₂ - 1 := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j)
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique] at hle
        exact hle
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
      have hmul : (s₂ - 1) * Fintype.card F + 1 ≤ Fintype.card F * s₂ := by
        have h : s₂ = (s₂ - 1) + 1 := by omega
        calc (s₂ - 1) * Fintype.card F + 1 ≤ (s₂ - 1) * Fintype.card F + Fintype.card F := by omega
          _ = Fintype.card F * ((s₂ - 1) + 1) := by ring
          _ = Fintype.card F * s₂ := by rw [← h]
      have hle' : (Finset.univ.filter fun i : {i : Fin s₂ // i ≠ j} ↦ i.1 < j).card *
          Fintype.card F ≤ (s₂ - 1) * Fintype.card F := Nat.mul_le_mul_right _ hlt_cnt
      omega
    let badAll : Finset ((Fin k → F) × ({i : Fin s₂ // i ≠ j} → (Fin k → F))) :=
      Finset.univ.biUnion fun rest ↦ (badPair rest).image fun x ↦ (x, rest)
    have hsub : (Finset.univ.filter fun S₂ : Fin s₂ → (Fin k → F) ↦ j ∉ linIndepIdx S₂).card ≤
        badAll.card := by
      refine Finset.card_le_card_of_injOn (fun S₂ ↦ e S₂) (fun S₂ hS₂ ↦ ?_)
        (fun a _ b _ h ↦ e.injective h)
      have hnot := (Finset.mem_filter.mp hS₂).2
      simp only [linIndepIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        Classical.not_forall, not_ne_iff] at hnot
      refine Finset.mem_biUnion.mpr ⟨(e S₂).2, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(e S₂).1, ?_, rfl⟩⟩
      simp only [badPair, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      by_cases h0 : S₂ j = 0
      · exact Or.inl h0
      · obtain ⟨i, hij, c, hc⟩ := hnot h0
        refine Or.inr ⟨⟨i, ne_of_lt hij⟩, hij, c, ?_⟩
        change c • S₂ i = S₂ j
        exact hc.symm
    have hbadAll_le : badAll.card ≤ (Fintype.card F * s₂) * (Fintype.card F ^ k) ^ (s₂ - 1) := by
      calc
        badAll.card ≤ ∑ rest : {i : Fin s₂ // i ≠ j} → (Fin k → F),
            ((badPair rest).image fun x ↦ (x, rest)).card := Finset.card_biUnion_le
        _ ≤ ∑ rest : {i : Fin s₂ // i ≠ j} → (Fin k → F), (badPair rest).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _rest : {i : Fin s₂ // i ≠ j} → (Fin k → F), (Fintype.card F * s₂) :=
            Finset.sum_le_sum fun rest _ ↦ hbad_card rest
        _ = Fintype.card ({i : Fin s₂ // i ≠ j} → (Fin k → F)) * (Fintype.card F * s₂) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (Fintype.card F * s₂) * (Fintype.card F ^ k) ^ (s₂ - 1) := by
            rw [mul_comm, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_subtype_compl, Fintype.card_unique (α := {i : Fin s₂ // i = j}),
              Fintype.card_fin]
    have hcast : ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin k → F) ↦
          j ∉ linIndepIdx S₂).card : ℝ) ≤
        ((Fintype.card F * s₂) * (Fintype.card F ^ k) ^ (s₂ - 1) : ℕ) :=
      Nat.cast_le.mpr (hsub.trans hbadAll_le)
    simpa [q] using hcast
  -- Sum over `j : Fin s₂`: expected missing count `≤ 0.001 * s₂`
  have hsum_miss : ∑ S₂ : Fin s₂ → (Fin k → F), ((s₂ : ℝ) - ((linIndepIdx S₂).card : ℝ)) ≤
      (s₂ : ℝ) * (q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1) := by
    have hswap : ∑ S₂ : Fin s₂ → (Fin k → F), ((s₂ : ℝ) - ((linIndepIdx S₂).card : ℝ)) =
        ∑ j : Fin s₂,
          ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin k → F) ↦ j ∉ linIndepIdx S₂).card : ℝ) := by
      have hterm : ∀ S₂ : Fin s₂ → (Fin k → F),
          (s₂ : ℝ) - ((linIndepIdx S₂).card : ℝ) =
            ∑ j : Fin s₂, if j ∉ linIndepIdx S₂ then (1 : ℝ) else 0 := fun S₂ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin s₂))) (p := fun j ↦ j ∈ linIndepIdx S₂)
        have hfl : Finset.univ.filter (fun j : Fin s₂ ↦ j ∈ linIndepIdx S₂) = linIndepIdx S₂ := by
          ext j; simp
        rw [hfl, Finset.card_univ, Fintype.card_fin] at h
        have hcast : ((linIndepIdx S₂).card : ℝ) +
            ((Finset.univ.filter fun j : Fin s₂ ↦ j ∉ linIndepIdx S₂).card : ℝ) = (s₂ : ℝ) := by
          exact_mod_cast h
        linarith
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    calc
      ∑ j : Fin s₂, ((Finset.univ.filter fun S₂ : Fin s₂ → (Fin k → F) ↦
            j ∉ linIndepIdx S₂).card : ℝ)
        ≤ ∑ _j : Fin s₂, ((q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1)) :=
            Finset.sum_le_sum fun j _ ↦ hmiss_j j
      _ = (s₂ : ℝ) * (q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Markov on `badS₂ = {S₂ | (linIndepIdx S₂).card < 0.98 * s₂}`
  let badS₂ : Finset (Fin s₂ → (Fin k → F)) :=
    Finset.univ.filter fun S₂ ↦ ((linIndepIdx S₂).card : ℝ) < (0.98 : ℝ) * (s₂ : ℝ)
  let goodS₂ : Finset (Fin s₂ → (Fin k → F)) :=
    Finset.univ.filter fun S₂ ↦ (0.98 : ℝ) * (s₂ : ℝ) ≤ ((linIndepIdx S₂).card : ℝ)
  have hmarkov : (badS₂.card : ℝ) * ((0.02 : ℝ) * (s₂ : ℝ)) ≤
      (s₂ : ℝ) * (q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1) := by
    calc
      (badS₂.card : ℝ) * ((0.02 : ℝ) * (s₂ : ℝ))
        = ∑ _S₂ ∈ badS₂, ((0.02 : ℝ) * (s₂ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S₂ ∈ badS₂, ((s₂ : ℝ) - ((linIndepIdx S₂).card : ℝ)) :=
          Finset.sum_le_sum fun S₂ hS₂ ↦ by
            have := (Finset.mem_filter.mp hS₂).2; linarith
      _ ≤ ∑ S₂ : Fin s₂ → (Fin k → F), ((s₂ : ℝ) - ((linIndepIdx S₂).card : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun S₂ ↦ by
            have hle : ((linIndepIdx S₂).card : ℝ) ≤ (s₂ : ℝ) := by
              have : (linIndepIdx S₂).card ≤ s₂ :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
              exact_mod_cast this
            linarith
      _ ≤ (s₂ : ℝ) * (q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1) := hsum_miss
  have hbad_prob : (badS₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) ≤ 0.05 := by
    rw [htot_eq, div_le_iff₀ (pow_pos hqk_pos s₂)]
    have hpow : (q ^ k) ^ s₂ = q ^ k * (q ^ k) ^ (s₂ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs₂]
    have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
    have hsq' : q * (s₂ : ℝ) ≤ (1 / 1000 : ℝ) * q ^ k := (div_le_iff₀ hqk_pos).mp hsq
    have hpow_nn : (0 : ℝ) ≤ (q ^ k) ^ (s₂ - 1) := pow_nonneg hqk_pos.le _
    have hstep : (s₂ : ℝ) * (q * (s₂ : ℝ)) * (q ^ k) ^ (s₂ - 1) ≤
        (s₂ : ℝ) * ((1 / 1000 : ℝ) * q ^ k) * (q ^ k) ^ (s₂ - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq' hs₂_pos.le) hpow_nn
    rw [hpow]
    nlinarith
  have hcompl : (goodS₂.card : ℝ) + (badS₂.card : ℝ) =
      (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin s₂ → (Fin k → F))))
      (p := fun S₂ ↦ (0.98 : ℝ) * (s₂ : ℝ) ≤ ((linIndepIdx S₂).card : ℝ))
    have hbad_eq : badS₂ = Finset.univ.filter (fun S₂ ↦
        ¬ ((0.98 : ℝ) * (s₂ : ℝ) ≤ ((linIndepIdx S₂).card : ℝ))) := by
      ext S₂; simp [badS₂]
    rw [← hbad_eq, Finset.card_univ] at h
    exact_mod_cast h
  have hgood_prob : (0.95 : ℝ) ≤
      (goodS₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) := by
    have h1 : (goodS₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) +
        (badS₂.card : ℝ) / (Fintype.card (Fin s₂ → (Fin k → F)) : ℝ) = 1 := by
      rw [← add_div, hcompl, div_self (ne_of_gt htot_pos)]
    linarith
  convert hgood_prob using 2


end SmallDistanceHelpers

end Papers.arxiv_2605_22813
