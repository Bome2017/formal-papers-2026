module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.VLProjections

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_02894.KneserLemmas

/-!
# Fishy Projections and Three-Translate Hyperplane Covering

This module formalizes the fishiness of codimension-two projection weight functions of dense
sum-free sets and the three-translate hyperplane-covering claim for dense antipodal fiber pairs
from Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces II"*
(`arXiv:2604.02894`), under standard Lean axioms:

1. **Fishy projections of dense sum-free sets**: `lem_1922` establishing that $f^A_\phi$ is fishy
   for every sum-free set $A \subseteq \mathbb{F}_5^n$ with $|A| \ge 28 \cdot 5^{n - 3}$ and every
   linear epimorphism $\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^2$.
2. **Three-translate hyperplane covering**: `clm_1312` producing an $(n - 3)$-dimensional subspace
   $K_Q \le \ker(\phi)$ whose translates cover both $A^\phi_{P_\star}$ and
   $A^\phi_Q \cup A^\phi_{P_\star + Q}$ by three cosets each whenever $f^A_\phi(P_\star) > 2.8$,
   $f^A_\phi(Q), f^A_\phi(P_\star + Q) > 0$, and $f^A_\phi(Q) + f^A_\phi(P_\star + Q) > 2.2$.

## Source correspondence

- `VL-configurations.tex`:
  - `\label{lem:1922}`: `lem_1922`
  - `\label{clm:1312}`: `clm_1312`

## Formalization notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Kernel Pullback Helpers -/

private lemma prime_five : Nat.Prime 5 := by decide

private lemma five_zpow_pos (k : ℤ) : (0 : ℝ) < (5 : ℝ) ^ k :=
  zpow_pos (by norm_num) k

private lemma zpow_five_sub_three {n : ℕ} (hn : 3 ≤ n) :
    (5 : ℝ) ^ ((n : ℤ) - 3) = ((5 ^ (n - 3) : ℕ) : ℝ) := by
  rw [show ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast; rfl

private lemma finrank_ker_codim2_and_le {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ) :
    2 ≤ n ∧ Module.finrank (ZMod 5) (LinearMap.ker φ) = n - 2 := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrk
  exact ⟨by omega, by omega⟩

private lemma exists_ker_emb {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ) :
    ∃ ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5),
      Function.Injective ι ∧ LinearMap.range ι = LinearMap.ker φ := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hdim : Module.finrank (ZMod 5) (LinearMap.ker φ) =
      Module.finrank (ZMod 5) (Fin (n - 2) → ZMod 5) := by
    rw [(finrank_ker_codim2_and_le hφ).2, Module.finrank_fin_fun]
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨(LinearMap.ker φ).subtype.comp e.symm.toLinearMap,
    Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext v
  simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (e.symm w).2,
    fun hv ↦ ⟨e ⟨v, hv⟩, congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)⟩⟩

private def posPull {n : ℕ} (ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5))
    (A : Set (Fin n → ZMod 5)) (u : Fin n → ZMod 5) : Set (Fin (n - 2) → ZMod 5) :=
  {w | u + ι w ∈ A}

private def negPull {n : ℕ} (ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5))
    (A : Set (Fin n → ZMod 5)) (u : Fin n → ZMod 5) : Set (Fin (n - 2) → ZMod 5) :=
  {w | u - ι w ∈ A}

private lemma image_posPull {n : ℕ} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)}
    (hι_range : LinearMap.range ι = LinearMap.ker φ) (A : Set (Fin n → ZMod 5))
    {u : Fin n → ZMod 5} {P : Fin 2 → ZMod 5} (hu : φ u = P) :
    (fun w ↦ u + ι w) '' posPull ι A u = fiberSet A φ P := by
  ext x
  simp only [Set.mem_image, posPull, Set.mem_ofPred_eq, mem_fiberSet_iff]
  refine ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨hwx ▸ hw, ?_⟩, fun ⟨hxA, hxP⟩ ↦ ?_⟩
  · have h0 : φ (ι w) = 0 := LinearMap.mem_ker.mp (hι_range ▸ LinearMap.mem_range_self ι w)
    rw [← hwx, map_add, hu, h0, add_zero]
  · have hker : x - u ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, map_sub, hxP, hu, sub_self]
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hι_range.symm ▸ hker)
    exact ⟨w, by rwa [hw, add_sub_cancel], by rw [hw, add_sub_cancel]⟩

private lemma image_negPull {n : ℕ} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)}
    (hι_range : LinearMap.range ι = LinearMap.ker φ) (A : Set (Fin n → ZMod 5))
    {u : Fin n → ZMod 5} {P : Fin 2 → ZMod 5} (hu : φ u = P) :
    (fun w ↦ u - ι w) '' negPull ι A u = fiberSet A φ P := by
  ext x
  simp only [Set.mem_image, negPull, Set.mem_ofPred_eq, mem_fiberSet_iff]
  refine ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨hwx ▸ hw, ?_⟩, fun ⟨hxA, hxP⟩ ↦ ?_⟩
  · have h0 : φ (ι w) = 0 := LinearMap.mem_ker.mp (hι_range ▸ LinearMap.mem_range_self ι w)
    rw [← hwx, map_sub, hu, h0, sub_zero]
  · have hker : u - x ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, map_sub, hu, hxP, sub_self]
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hι_range.symm ▸ hker)
    exact ⟨w, by rwa [hw, sub_sub_cancel], by rw [hw, sub_sub_cancel]⟩

private lemma ncard_posPull {n : ℕ} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)} (hι_inj : Function.Injective ι)
    (hι_range : LinearMap.range ι = LinearMap.ker φ) (A : Set (Fin n → ZMod 5))
    {u : Fin n → ZMod 5} {P : Fin 2 → ZMod 5} (hu : φ u = P) :
    (posPull ι A u).ncard = (fiberSet A φ P).ncard := by
  have hinj : Function.Injective fun w ↦ u + ι w := fun _ _ h ↦ hι_inj (add_left_cancel h)
  rw [← image_posPull hι_range A hu, Set.ncard_image_of_injective _ hinj]

private lemma ncard_negPull {n : ℕ} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5)} (hι_inj : Function.Injective ι)
    (hι_range : LinearMap.range ι = LinearMap.ker φ) (A : Set (Fin n → ZMod 5))
    {u : Fin n → ZMod 5} {P : Fin 2 → ZMod 5} (hu : φ u = P) :
    (negPull ι A u).ncard = (fiberSet A φ P).ncard := by
  have hinj : Function.Injective fun w ↦ u - ι w := fun _ _ h ↦ hι_inj (sub_right_injective h)
  rw [← image_negPull hι_range A hu, Set.ncard_image_of_injective _ hinj]

private lemma disjoint_posPull_add {n : ℕ} (ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5))
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (u₁ u₂ : Fin n → ZMod 5) :
    Disjoint (posPull ι A u₁ + posPull ι A u₂) (posPull ι A (u₁ + u₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩ hw₃
  have hsum : (u₁ + ι w₁) + (u₂ + ι w₂) = (u₁ + u₂) + ι (w₁ + w₂) := by rw [map_add]; abel
  exact hA hw₁ hw₂ (hsum ▸ hw₃)

private lemma disjoint_posPull_negPull {n : ℕ}
    (ι : (Fin (n - 2) → ZMod 5) →ₗ[ZMod 5] (Fin n → ZMod 5))
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (u₁ u₂ : Fin n → ZMod 5) :
    Disjoint (posPull ι A u₁ + negPull ι A u₂) (posPull ι A (u₁ - u₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩ hw₃
  have hsum : ((u₁ - u₂) + ι (w₁ + w₂)) + (u₂ - ι w₂) = u₁ + ι w₁ := by rw [map_add]; abel
  exact hA hw₃ hw₂ (hsum ▸ hw₁)

private lemma ncard_preimage_singleton_fin2 {n : ℕ}
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    (P : Fin 2 → ZMod 5) :
    (φ ⁻¹' {P}).ncard = 5 ^ (n - 2) := by
  obtain ⟨ι, hι_inj, hι_range⟩ := exists_ker_emb hφ
  obtain ⟨u, hu⟩ := hφ P
  have huniv : fiberSet Set.univ φ P = φ ⁻¹' {P} :=
    (fiberSet_def Set.univ φ P).trans (Set.univ_inter _)
  have hpull : posPull ι Set.univ u = Set.univ := Set.eq_univ_of_forall fun _ ↦ trivial
  rw [← huniv, ← ncard_posPull hι_inj hι_range Set.univ hu, hpull, Set.ncard_univ,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-! ### 2. Fishy Projections and Three-Translate Hyperplane Covering -/

/-- Every codimension-two linear epimorphism $\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^2$ sends
a sum-free set $A \subseteq \mathbb{F}_5^n$ of cardinality $|A| \ge 28 \cdot 5^{n - 3}$ to a fishy
projection weight function $f^A_\phi$. -/
theorem lem_1922 {n : ℕ} {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ))
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ) :
    IsFishy (projWeight A φ) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  obtain ⟨hn2, hker_dim⟩ := finrank_ker_codim2_and_le hφ
  have hpow_pos : (0 : ℝ) < (5 : ℝ) ^ ((n : ℤ) - 3) := five_zpow_pos _
  refine (isFishy_iff (projWeight A φ)).mpr ⟨projWeight_nonneg A φ, ?_, ?_, ?_, ?_⟩
  · rw [sum_projWeight_eq, le_div_iff₀ hpow_pos]; exact hcard
  · intro P
    rw [projWeight_apply, div_le_iff₀ hpow_pos]
    have hle_nat : (fiberSet A φ P).ncard ≤ 5 ^ (n - 2) := by
      rw [fiberSet_def]
      exact (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
        (ncard_preimage_singleton_fin2 hφ P)
    have hrhs : 5 * (5 : ℝ) ^ ((n : ℤ) - 3) = ((5 ^ (n - 2) : ℕ) : ℝ) := by
      have h5 : (5 : ℝ) ≠ 0 := by norm_num
      calc 5 * (5 : ℝ) ^ ((n : ℤ) - 3)
          = (5 : ℝ) ^ (1 : ℤ) * (5 : ℝ) ^ ((n : ℤ) - 3) := by simp
        _ = (5 : ℝ) ^ ((1 : ℤ) + ((n : ℤ) - 3)) := (zpow_add₀ h5 _ _).symm
        _ = (5 : ℝ) ^ ((n - 2 : ℕ) : ℤ) := by congr 1; omega
        _ = ((5 ^ (n - 2) : ℕ) : ℝ) := by rw [zpow_natCast]; push_cast; rfl
    rw [hrhs]; exact_mod_cast hle_nat
  · rintro ⟨X, k, hk_odd, hX_sum⟩
    by_cases hn_eq : n = 2
    · subst hn_eq
      let M : ℕ := ∑ P ∈ X, 5 * (fiberSet A φ P).ncard
      have hM : ∑ P ∈ X, projWeight A φ P = (M : ℝ) := by
        simp only [M, Nat.cast_sum, projWeight_apply]
        exact Finset.sum_congr rfl fun P _ ↦ by norm_num; ring
      rw [hM] at hX_sum
      have hint : 2 * (M : ℤ) = k := by
        exact_mod_cast (show ((2 * (M : ℤ) : ℤ) : ℝ) = (k : ℝ) by push_cast; linarith)
      rcases hk_odd with ⟨m, rfl⟩; omega
    · have hn3 : 3 ≤ n := by omega
      let M : ℕ := ∑ P ∈ X, (fiberSet A φ P).ncard
      let D : ℕ := 5 ^ (n - 3)
      have hM : ∑ P ∈ X, projWeight A φ P = (M : ℝ) / (D : ℝ) := by
        simp_rw [projWeight_apply, zpow_five_sub_three hn3, ← Finset.sum_div, ← Nat.cast_sum]; rfl
      rw [hM] at hX_sum
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hint : 2 * (M : ℤ) = (D : ℤ) * k := by
        have h1 := (div_eq_iff hD_pos.ne').mp hX_sum
        exact_mod_cast (show ((2 * (M : ℤ) : ℤ) : ℝ) = (((D : ℤ) * k : ℤ) : ℝ) by
          push_cast; linarith)
      have hD_cast : (D : ℤ) = (5 : ℤ) ^ (n - 3) := Nat.cast_pow 5 (n - 3)
      rw [hD_cast] at hint
      have hprod_odd : Odd (((5 : ℤ) ^ (n - 3)) * k) := (Odd.pow ⟨2, by ring⟩).mul hk_odd
      rcases hprod_odd with ⟨m, hm⟩; omega
  · intro P Q ε hε hP_pos hQ_pos hR_pos
    let R := P + ε • Q
    have hfib_ne : ∀ S : Fin 2 → ZMod 5, 0 < projWeight A φ S → (fiberSet A φ S).Nonempty := by
      intro S hS
      rw [projWeight_apply, div_pos_iff_of_pos_right hpow_pos, Nat.cast_pos] at hS
      exact Set.nonempty_of_ncard_ne_zero hS.ne'
    have hP_ne := hfib_ne P hP_pos
    have hQ_ne := hfib_ne Q hQ_pos
    have hR_ne := hfib_ne R hR_pos
    by_cases hn_eq : n = 2
    · subst hn_eq; exfalso
      have hinj : Function.Injective φ :=
        LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_dim)
      have himg_sf : (φ '' A).IsSumFree :=
        (LinearEquiv.ofBijective φ ⟨hinj, hφ⟩).toAddEquiv.isSumFree_image_iff.mpr hA
      obtain ⟨xP, hxP_mem⟩ := hP_ne; obtain ⟨hxP, rfl⟩ := mem_fiberSet_iff.mp hxP_mem
      obtain ⟨xQ, hxQ_mem⟩ := hQ_ne; obtain ⟨hxQ, hφQ⟩ := mem_fiberSet_iff.mp hxQ_mem
      obtain ⟨xR, hxR_mem⟩ := hR_ne; obtain ⟨hxR, hφR⟩ := mem_fiberSet_iff.mp hxR_mem
      have hPm : φ xP ∈ φ '' A := ⟨xP, hxP, rfl⟩
      have hQm : Q ∈ φ '' A := ⟨xQ, hxQ, hφQ⟩
      have hRm : R ∈ φ '' A := ⟨xR, hxR, hφR⟩
      rcases hε with rfl | rfl
      · simp only [R, one_smul] at hRm; exact himg_sf hPm hQm hRm
      · have hsub : R = φ xP - Q := by simp [R, sub_eq_add_neg]
        rw [hsub] at hRm
        have hadd : (φ xP - Q) + Q = φ xP := sub_add_cancel (φ xP) Q
        exact himg_sf hRm hQm (by rwa [hadd])
    · have hn3 : 3 ≤ n := by omega
      have hℓ : 1 ≤ n - 2 := by omega
      have hexp : (n - 2) - 1 = n - 3 := by omega
      obtain ⟨ι, hι_inj, hι_range⟩ := exists_ker_emb hφ
      obtain ⟨u_P, hu_P⟩ := hφ P
      obtain ⟨u_Q, hu_Q⟩ := hφ Q
      have hex_sets : ∃ X₀ Y₀ Z₀ : Set (Fin (n - 2) → ZMod 5),
          X₀.Nonempty ∧ Y₀.Nonempty ∧ Z₀.Nonempty ∧ Disjoint (X₀ + Y₀) Z₀ ∧
          X₀.ncard = (fiberSet A φ P).ncard ∧
          Y₀.ncard = (fiberSet A φ Q).ncard ∧
          Z₀.ncard = (fiberSet A φ R).ncard := by
        rcases hε with rfl | rfl
        · have hu_R : φ (u_P + u_Q) = R := by simp [R, map_add, hu_P, hu_Q]
          exact ⟨posPull ι A u_P, posPull ι A u_Q, posPull ι A (u_P + u_Q),
            (Set.ncard_pos (Set.toFinite _)).mp
              (by rw [ncard_posPull hι_inj hι_range A hu_P]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr hP_ne),
            (Set.ncard_pos (Set.toFinite _)).mp
              (by rw [ncard_posPull hι_inj hι_range A hu_Q]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr hQ_ne),
            (Set.ncard_pos (Set.toFinite _)).mp
              (by rw [ncard_posPull hι_inj hι_range A hu_R]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr hR_ne),
            disjoint_posPull_add ι hA u_P u_Q,
            ncard_posPull hι_inj hι_range A hu_P,
            ncard_posPull hι_inj hι_range A hu_Q,
            ncard_posPull hι_inj hι_range A hu_R⟩
        · have hu_R : φ (u_P - u_Q) = R := by simp [R, sub_eq_add_neg, hu_P, hu_Q]
          exact ⟨posPull ι A u_P, negPull ι A u_Q, posPull ι A (u_P - u_Q),
            (Set.ncard_pos (Set.toFinite _)).mp
              (by rw [ncard_posPull hι_inj hι_range A hu_P]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr hP_ne),
            (Set.ncard_pos (Set.toFinite _)).mp
              (by rw [ncard_negPull hι_inj hι_range A hu_Q]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr hQ_ne),
            (Set.ncard_pos (Set.toFinite _)).mp
              (by rw [ncard_posPull hι_inj hι_range A hu_R]
                  exact (Set.ncard_pos (Set.toFinite _)).mpr hR_ne),
            disjoint_posPull_negPull ι hA u_P u_Q,
            ncard_posPull hι_inj hι_range A hu_P,
            ncard_negPull hι_inj hι_range A hu_Q,
            ncard_posPull hι_inj hι_range A hu_R⟩
      obtain ⟨X₀, Y₀, Z₀, hX₀, hY₀, hZ₀, hdisj, hX_c, hY_c, hZ_c⟩ := hex_sets
      set c : ℤ := Int.ceil (projWeight A φ R)
      set t : ℤ := 5 * c - 5
      have h5pow_pos : (0 : ℝ) < (5 : ℝ) ^ (n - 3) := by positivity
      have hZ_lt : t * (5 ^ ((n - 2) - 1) : ℤ) < 5 * ((Z₀.ncard : ℕ) : ℤ) := by
        have hlt : (c : ℝ) < projWeight A φ R + 1 := Int.ceil_lt_add_one (projWeight A φ R)
        have hR_eq : projWeight A φ R = (Z₀.ncard : ℝ) / (5 : ℝ) ^ (n - 3) := by
          rw [projWeight_apply, zpow_five_sub_three hn3, Nat.cast_pow, Nat.cast_ofNat, hZ_c]
        rw [hR_eq] at hlt
        have hmul : ((c : ℝ) - 1) * (5 : ℝ) ^ (n - 3) < (Z₀.ncard : ℝ) :=
          (lt_div_iff₀ h5pow_pos).mp (by linarith)
        rw [hexp]
        exact_mod_cast (show (((5 * c - 5 : ℤ) * (5 ^ (n - 3) : ℤ) : ℤ) : ℝ) <
          ((5 * ((Z₀.ncard : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; linarith)
      have hXY_le : 5 * ((X₀.ncard + Y₀.ncard : ℕ) : ℤ) ≤
          (25 - t) * (5 ^ ((n - 2) - 1) : ℤ) := by
        by_contra hgt; push Not at hgt
        exact (lem_1419_int hℓ hX₀ hY₀ hZ₀ hdisj t hgt hZ_lt).1 ⟨c - 1, by dsimp [t]; ring⟩
      have hXY_div : ((X₀.ncard + Y₀.ncard : ℕ) : ℤ) ≤ (6 - c) * (5 ^ (n - 3) : ℤ) := by
        rw [hexp, show (25 - t : ℤ) = 5 * (6 - c) by dsimp [t]; ring, mul_assoc] at hXY_le
        exact le_of_mul_le_mul_left hXY_le (by omega : (0 : ℤ) < 5)
      have hXY_real : (X₀.ncard : ℝ) + (Y₀.ncard : ℝ) ≤ (6 - (c : ℝ)) * (5 : ℝ) ^ (n - 3) := by
        have h1 : (((X₀.ncard + Y₀.ncard : ℕ) : ℤ) : ℝ) ≤
            (((6 - c) * (5 ^ (n - 3) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hXY_div
        push_cast at h1; exact h1
      have hdiv : projWeight A φ P + projWeight A φ Q ≤ 6 - (c : ℝ) := by
        rw [projWeight_apply, projWeight_apply, zpow_five_sub_three hn3, Nat.cast_pow,
          Nat.cast_ofNat, ← add_div, div_le_iff₀ h5pow_pos, ← hX_c, ← hY_c]
        exact hXY_real
      linarith

/-- Hyperplane-covering claim for dense antipodal fiber pairs: if $3 \le n$,
$A \subseteq \mathbb{F}_5^n$ is sum-free, $\phi \colon \mathbb{F}_5^n \to \mathbb{F}_5^2$ is a
surjective linear map, $f^A_\phi(P_\star) > 2.8$, $f^A_\phi(Q) > 0$, $f^A_\phi(P_\star + Q) > 0$,
and $f^A_\phi(Q) + f^A_\phi(P_\star + Q) > 2.2$, then there exists an $(n - 3)$-dimensional
subspace $K_Q \le \ker(\phi)$ such that both $A^\phi_{P_\star}$ and
$A^\phi_Q \cup A^\phi_{P_\star + Q}$ are covered by three translates of $K_Q$. -/
theorem clm_1312 {n : ℕ} (hn : 3 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {Pstar Q : Fin 2 → ZMod 5}
    (hPstar : (2.8 : ℝ) < projWeight A φ Pstar)
    (hQ : 0 < projWeight A φ Q)
    (hPQ : 0 < projWeight A φ (Pstar + Q))
    (hsum : (2.2 : ℝ) < projWeight A φ Q + projWeight A φ (Pstar + Q)) :
    ∃ K_Q : Submodule (ZMod 5) (Fin n → ZMod 5),
      K_Q ≤ LinearMap.ker φ ∧
      Module.finrank (ZMod 5) K_Q = n - 3 ∧
      (∃ v₁ v₂ v₃ : Fin n → ZMod 5,
        fiberSet A φ Pstar ⊆
          (v₁ +ᵥ (K_Q : Set _)) ∪ (v₂ +ᵥ (K_Q : Set _)) ∪ (v₃ +ᵥ (K_Q : Set _))) ∧
      (∃ u₁ u₂ u₃ : Fin n → ZMod 5,
        fiberSet A φ Q ∪ fiberSet A φ (Pstar + Q) ⊆
          (u₁ +ᵥ (K_Q : Set _)) ∪ (u₂ +ᵥ (K_Q : Set _)) ∪ (u₃ +ᵥ (K_Q : Set _))) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hℓ : 1 ≤ n - 2 := by omega
  have hexp : (n - 2) - 1 = n - 3 := by omega
  obtain ⟨ι, hι_inj, hι_range⟩ := exists_ker_emb hφ
  obtain ⟨v_P, hv_P⟩ := hφ Pstar
  obtain ⟨v_Q, hv_Q⟩ := hφ Q
  have hv_PQ : φ (v_P + v_Q) = Pstar + Q := by rw [map_add, hv_P, hv_Q]
  let X₀ := posPull ι A (v_P + v_Q)
  let Y₀ := negPull ι A v_Q
  let Z₀ := posPull ι A v_P
  have hX_c : X₀.ncard = (fiberSet A φ (Pstar + Q)).ncard := ncard_posPull hι_inj hι_range A hv_PQ
  have hY_c : Y₀.ncard = (fiberSet A φ Q).ncard := ncard_negPull hι_inj hι_range A hv_Q
  have hZ_c : Z₀.ncard = (fiberSet A φ Pstar).ncard := ncard_posPull hι_inj hι_range A hv_P
  have h5pow_pos : (0 : ℝ) < (5 : ℝ) ^ (n - 3) := by positivity
  have hne_of_pos : ∀ (S : Fin 2 → ZMod 5) (T : Set (Fin (n - 2) → ZMod 5)),
      T.ncard = (fiberSet A φ S).ncard → 0 < projWeight A φ S → T.Nonempty := by
    intro S T hTc hpos
    rw [projWeight_apply, zpow_five_sub_three hn, Nat.cast_pow, Nat.cast_ofNat,
      div_pos_iff_of_pos_right h5pow_pos, Nat.cast_pos] at hpos
    exact Set.nonempty_of_ncard_ne_zero (hTc ▸ hpos.ne')
  have hX₀ : X₀.Nonempty := hne_of_pos (Pstar + Q) X₀ hX_c hPQ
  have hY₀ : Y₀.Nonempty := hne_of_pos Q Y₀ hY_c hQ
  have hZ₀ : Z₀.Nonempty := hne_of_pos Pstar Z₀ hZ_c (by linarith)
  have hdisj : Disjoint (X₀ + Y₀) Z₀ := by
    simpa [X₀, Y₀, Z₀, add_sub_cancel_right] using disjoint_posPull_negPull ι hA (v_P + v_Q) v_Q
  have hXY_int : ((25 - 14 : ℤ) * (5 ^ ((n - 2) - 1) : ℤ)) <
      5 * ((X₀.ncard + Y₀.ncard : ℕ) : ℤ) := by
    rw [projWeight_apply, projWeight_apply, zpow_five_sub_three hn, Nat.cast_pow, Nat.cast_ofNat,
      ← add_div, lt_div_iff₀ h5pow_pos, ← hY_c, ← hX_c] at hsum
    rw [hexp]
    exact_mod_cast (show (((25 - 14 : ℤ) * (5 ^ (n - 3) : ℤ) : ℤ) : ℝ) <
      ((5 * ((X₀.ncard + Y₀.ncard : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; linarith)
  have hZ_int : (14 : ℤ) * (5 ^ ((n - 2) - 1) : ℤ) < 5 * ((Z₀.ncard : ℕ) : ℤ) := by
    rw [projWeight_apply, zpow_five_sub_three hn, Nat.cast_pow, Nat.cast_ofNat,
      lt_div_iff₀ h5pow_pos, ← hZ_c] at hPstar
    rw [hexp]
    exact_mod_cast (show (((14 : ℤ) * (5 ^ (n - 3) : ℤ) : ℤ) : ℝ) <
      ((5 * ((Z₀.ncard : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; linarith)
  obtain ⟨_, K₀, a, b, hK₀_dim, ha_pos, hb_pos, hab_ceil,
    ⟨SX, hSX_card, hSX_cov⟩, ⟨SY, hSY_card, hSY_cov⟩, ⟨SZ, hSZ_card, hSZ_cov⟩⟩ :=
    lem_1419_int hℓ hX₀ hY₀ hZ₀ hdisj 14 hXY_int hZ_int
  have hceil14 : Int.ceil (((14 : ℤ) : ℚ) / 5) = 3 := by rw [Int.ceil_eq_iff]; norm_num
  rw [hceil14] at hab_ceil hSZ_card
  have hSZ_nat : SZ.card = 3 := by exact_mod_cast hSZ_card
  let K_Q : Submodule (ZMod 5) (Fin n → ZMod 5) := Submodule.map ι K₀
  have hvadd_pos : ∀ (u : Fin n → ZMod 5) {w w₀ : Fin (n - 2) → ZMod 5},
      w ∈ w₀ +ᵥ (K₀ : Set (Fin (n - 2) → ZMod 5)) →
      u + ι w ∈ (u + ι w₀) +ᵥ (K_Q : Set (Fin n → ZMod 5)) := by
    rintro u w w₀ ⟨k, hk, rfl⟩
    exact ⟨ι k, ⟨k, hk, rfl⟩, by simp only [vadd_eq_add, map_add]; abel⟩
  have hvadd_neg : ∀ (u : Fin n → ZMod 5) {w w₀ : Fin (n - 2) → ZMod 5},
      w ∈ w₀ +ᵥ (K₀ : Set (Fin (n - 2) → ZMod 5)) →
      u - ι w ∈ (u - ι w₀) +ᵥ (K_Q : Set (Fin n → ZMod 5)) := by
    rintro u w w₀ ⟨k, hk, rfl⟩
    refine ⟨ι (-k), ⟨-k, K₀.neg_mem hk, rfl⟩, ?_⟩
    simp only [vadd_eq_add, map_add, map_neg]; abel
  obtain ⟨z₁, z₂, z₃, -, -, -, rfl⟩ := Finset.card_eq_three.mp hSZ_nat
  refine ⟨K_Q, by rintro _ ⟨w, -, rfl⟩; exact hι_range ▸ LinearMap.mem_range_self ι w,
    by rw [(Submodule.equivMapOfInjective ι hι_inj _).finrank_eq.symm]; omega,
    ⟨v_P + ι z₁, v_P + ι z₂, v_P + ι z₃, ?_⟩, ?_⟩
  · intro x hx
    rw [← image_posPull hι_range A hv_P] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hz_mem := hSZ_cov hw
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with ⟨z, rfl | rfl | rfl, hwz⟩
    · exact Or.inl (Or.inl (hvadd_pos v_P hwz))
    · exact Or.inl (Or.inr (hvadd_pos v_P hwz))
    · exact Or.inr (hvadd_pos v_P hwz)
  · have hab_cases : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x₁, rfl⟩ := Finset.card_eq_one.mp hSX_card
      obtain ⟨y₁, y₂, -, rfl⟩ := Finset.card_eq_two.mp hSY_card
      refine ⟨(v_P + v_Q) + ι x₁, v_Q - ι y₁, v_Q - ι y₂, fun x hx ↦ ?_⟩
      rcases hx with hxQ | hxPQ
      · rw [← image_negPull hι_range A hv_Q] at hxQ; obtain ⟨w, hw, rfl⟩ := hxQ
        have hy_mem := hSY_cov hw
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with ⟨y, rfl | rfl, hwy⟩
        · exact Or.inl (Or.inr (hvadd_neg v_Q hwy))
        · exact Or.inr (hvadd_neg v_Q hwy)
      · rw [← image_posPull hι_range A hv_PQ] at hxPQ; obtain ⟨w, hw, rfl⟩ := hxPQ
        have hx_mem := hSX_cov hw
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_singleton] at hx_mem
        obtain ⟨_, rfl, hwx⟩ := hx_mem
        exact Or.inl (Or.inl (hvadd_pos (v_P + v_Q) hwx))
    · obtain ⟨x₁, x₂, -, rfl⟩ := Finset.card_eq_two.mp hSX_card
      obtain ⟨y₁, rfl⟩ := Finset.card_eq_one.mp hSY_card
      refine ⟨(v_P + v_Q) + ι x₁, (v_P + v_Q) + ι x₂, v_Q - ι y₁, fun x hx ↦ ?_⟩
      rcases hx with hxQ | hxPQ
      · rw [← image_negPull hι_range A hv_Q] at hxQ; obtain ⟨w, hw, rfl⟩ := hxQ
        have hy_mem := hSY_cov hw
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_singleton] at hy_mem
        obtain ⟨_, rfl, hwy⟩ := hy_mem
        exact Or.inr (hvadd_neg v_Q hwy)
      · rw [← image_posPull hι_range A hv_PQ] at hxPQ; obtain ⟨w, hw, rfl⟩ := hxPQ
        have hx_mem := hSX_cov hw
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with ⟨x₀, rfl | rfl, hwx⟩
        · exact Or.inl (Or.inl (hvadd_pos (v_P + v_Q) hwx))
        · exact Or.inl (Or.inr (hvadd_pos (v_P + v_Q) hwx))

end Papers.arxiv_2604_02894
