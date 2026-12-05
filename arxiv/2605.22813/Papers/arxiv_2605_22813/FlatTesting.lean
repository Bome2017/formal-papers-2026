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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian
public import Papers.arxiv_2605_22813.Prelims

import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Flat-to-Subspace Local Testing and Binary Degree-1 Witness

This module formalizes **Theorem 2.3** (`thm: rm local testability`, `main.tex:439-452`) and
provides an unconditional intended-domain local-testability witness for $\mathrm{RM}[n, 2, 1]$.

## Main results

* `card_affineSubspaceK`: exact cardinality $q^{n - r} \binom{n}{r}_q$ of affine $r$-flats.
* `flatRejectProb_le_subspaceRejectProb` and `rm_local_testability_of_flat_test`:
  **Theorem 2.3** (`thm: rm local testability`) — deriving linear $t$-space local testability from
  affine $(t - 1)$-flat local testability with the same soundness constant.
* `rm_binary_deg_one_flat_test` and `rm_binary_deg_one_subspace_test`: unconditional local
  testability of $\mathrm{RM}[n, 2, 1]$ for all $n \ge 3$ with $c_{\mathrm{KM}} = 3$, proved via
  `Cslib.BitString.exists_hammingDist_xor_parityOn_le_of_le_affinityAcceptance`.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset MvPolynomial

section FlatCounting

variable {F : Type*} [Field F] [Fintype F]

/-- The set of affine `r`-flats with fixed direction `W` is in bijection with
`(Fin n → F) ⧸ W.1`. -/
private noncomputable def affineFiberEquivQuot {n r : ℕ} (W : LinearSubspaceK F n r) :
    {U : AffineSubspaceK F n r // U.1.direction = W.1} ≃ ((Fin n → F) ⧸ W.1) where
  toFun := fun ⟨U, _⟩ ↦ W.1.mkQ U.2.1.some
  invFun := fun q ↦
    ⟨⟨AffineSubspace.mk' (Quotient.out q) W.1,
      ⟨⟨Quotient.out q, AffineSubspace.self_mem_mk' _ _⟩,
       by rw [AffineSubspace.direction_mk']; exact W.2⟩⟩,
     AffineSubspace.direction_mk' _ _⟩
  left_inv := fun ⟨⟨U, hne, hdim⟩, hdir⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    dsimp only at hdir ⊢
    have hmk : W.1.mkQ (Quotient.out (W.1.mkQ hne.some)) = W.1.mkQ hne.some := Quotient.out_eq _
    have hsub : Quotient.out (W.1.mkQ hne.some) - hne.some ∈ U.direction := by
      rw [hdir]
      exact (Submodule.Quotient.eq W.1).mp hmk
    have hmem : Quotient.out (W.1.mkQ hne.some) ∈ U := by
      have : Quotient.out (W.1.mkQ hne.some) =
          (Quotient.out (W.1.mkQ hne.some) - hne.some) + hne.some := by abel
      rw [this]
      exact AffineSubspace.vadd_mem_of_mem_direction hsub hne.some_mem
    have hmk_eq : AffineSubspace.mk' (Quotient.out (W.1.mkQ hne.some)) W.1 =
        AffineSubspace.mk' (Quotient.out (W.1.mkQ hne.some)) U.direction := by rw [hdir]
    rw [hmk_eq]
    exact AffineSubspace.mk'_eq hmem
  right_inv := fun q ↦ by
    dsimp only
    set U := AffineSubspace.mk' (Quotient.out q) W.1
    have hne : (U : Set (Fin n → F)).Nonempty := ⟨Quotient.out q, AffineSubspace.self_mem_mk' _ _⟩
    have hmem : hne.some ∈ U := hne.some_mem
    have hsub : hne.some - Quotient.out q ∈ W.1 := by
      simpa [U, AffineSubspace.mem_mk'] using hmem
    have heq : W.1.mkQ hne.some = W.1.mkQ (Quotient.out q) := (Submodule.Quotient.eq W.1).mpr hsub
    rw [heq]
    exact Quotient.out_eq q

/-- Counting affine `r`-flats in `F^n`:
`# AffineSubspaceK F n r = q ^ (n - r) * qBinom q n r`. -/
theorem card_affineSubspaceK (n r : ℕ) (hrn : r ≤ n) :
    let _ : Fintype (AffineSubspaceK F n r) := fintypeAffineSubspaceK F n r
    (Fintype.card (AffineSubspaceK F n r) : ℝ) =
      (Fintype.card F : ℝ) ^ (n - r) * qBinom (Fintype.card F) n r := by
  classical
  intro _
  let _ : Fintype (LinearSubspaceK F n r) := fintypeLinearSubspaceK F n r
  let e : AffineSubspaceK F n r ≃
      Σ W : LinearSubspaceK F n r, {U : AffineSubspaceK F n r // U.1.direction = W.1} :=
    { toFun := fun U ↦ ⟨⟨U.1.direction, U.2.2⟩, ⟨U, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨W, ⟨U, hdir⟩⟩ ↦ by
        have hW : (⟨U.1.direction, U.2.2⟩ : LinearSubspaceK F n r) = W := Subtype.ext hdir
        refine Sigma.ext hW ?_
        refine (Subtype.heq_iff_coe_eq (fun _ ↦ ?_)).mpr rfl
        dsimp only
        rw [hdir] }
  have hcard_nat : Fintype.card (AffineSubspaceK F n r) =
      Fintype.card F ^ (n - r) * Fintype.card (LinearSubspaceK F n r) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ W : LinearSubspaceK F n r,
        Fintype.card {U : AffineSubspaceK F n r // U.1.direction = W.1} =
          Fintype.card F ^ (n - r) := fun W ↦ by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (affineFiberEquivQuot W),
        Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := F) (V := (Fin n → F) ⧸ W.1)]
      congr 1
      have hadd := Submodule.finrank_quotient_add_finrank W.1
      rw [W.2, Module.finrank_pi, Fintype.card_fin] at hadd
      omega
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hcard_nat, Nat.cast_mul, Nat.cast_pow, card_linearSubspaceK]

omit [Fintype F] in
private theorem direction_le_of_subset {n t r : ℕ} (W : LinearSubspaceK F n t)
    (U : AffineSubspaceK F n r) (hUW : (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))) :
    U.1.direction ≤ W.1 := fun v hv ↦ by
  have h1 : v + U.2.1.some ∈ W.1 :=
    hUW (AffineSubspace.vadd_mem_of_mem_direction hv U.2.1.some_mem)
  have h2 : U.2.1.some ∈ W.1 := hUW U.2.1.some_mem
  have : v = (v + U.2.1.some) - U.2.1.some := by abel
  rw [this]; exact W.1.sub_mem h1 h2

/-- Forward map from affine `r`-flats inside `W` to `AffineSubspaceK F t r`. -/
private noncomputable def affineContainedTo {n t r : ℕ} (W : LinearSubspaceK F n t)
    (p : {U : AffineSubspaceK F n r // (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))}) :
    AffineSubspaceK F t r :=
  let U := p.1
  let hUW := p.2
  let x₀ : Fin t → F := (linearParam W).symm ⟨U.2.1.some, hUW U.2.1.some_mem⟩
  let dir : Submodule F (Fin t → F) :=
    (U.1.direction.comap W.1.subtype).map (linearParam W).symm.toLinearMap
  have hdirW : U.1.direction ≤ W.1 := direction_le_of_subset W U hUW
  have hdim : Module.finrank F dir = r := by
    rw [LinearEquiv.finrank_map_eq]
    have hmap : (U.1.direction.comap W.1.subtype).map W.1.subtype = U.1.direction := by
      rw [Submodule.map_comap_eq_of_le]; simpa [Submodule.range_subtype] using hdirW
    have hinj : Function.Injective (W.1.subtype.domRestrict (U.1.direction.comap W.1.subtype)) :=
      fun a b h ↦ Subtype.ext (W.1.injective_subtype (by simpa using h))
    have hrange : LinearMap.range (W.1.subtype.domRestrict (U.1.direction.comap W.1.subtype)) =
        (U.1.direction.comap W.1.subtype).map W.1.subtype := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
        Subtype.exists, exists_prop]
    have hfr := LinearMap.finrank_range_of_inj hinj
    rw [hrange, hmap, U.2.2] at hfr
    exact hfr.symm
  ⟨AffineSubspace.mk' x₀ dir,
   ⟨⟨x₀, AffineSubspace.self_mem_mk' _ _⟩, by rw [AffineSubspace.direction_mk']; exact hdim⟩⟩

/-- Inverse map from `AffineSubspaceK F t r` to affine `r`-flats inside `W`. -/
private noncomputable def affineContainedInv {n t r : ℕ} (W : LinearSubspaceK F n t)
    (V : AffineSubspaceK F t r) :
    {U : AffineSubspaceK F n r // (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))} :=
  let x₀ : Fin n → F := linearEmbed W V.2.1.some
  let dir : Submodule F (Fin n → F) := V.1.direction.map (linearEmbed W)
  have hdim : Module.finrank F dir = r := by
    have hinj : Function.Injective ((linearEmbed W).domRestrict V.1.direction) :=
      fun a b h ↦ Subtype.ext (linearEmbed_injective W (by simpa using h))
    have hrange : LinearMap.range ((linearEmbed W).domRestrict V.1.direction) = dir := by
      ext y
      simp only [dir, LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
        Subtype.exists, exists_prop]
    have hfr := LinearMap.finrank_range_of_inj hinj
    rw [hrange] at hfr
    rw [hfr, V.2.2]
  ⟨⟨AffineSubspace.mk' x₀ dir,
    ⟨⟨x₀, AffineSubspace.self_mem_mk' _ _⟩, by rw [AffineSubspace.direction_mk']; exact hdim⟩⟩,
   fun x hx ↦ by
    have hv : x - x₀ ∈ dir := by simpa [AffineSubspace.mem_mk'] using hx
    rcases Submodule.mem_map.mp hv with ⟨v, -, hvEq⟩
    have hx_eq : x = linearEmbed W (v + V.2.1.some) := by
      rw [map_add, hvEq]
      exact (sub_add_cancel x x₀).symm
    rw [hx_eq, linearEmbed_apply]
    exact (linearParam W _).2⟩

/-- Bijection between affine `r`-flats contained in a fixed linear `t`-subspace `W` and
`AffineSubspaceK F t r`. -/
private noncomputable def affineContainedEquiv {n t r : ℕ} (W : LinearSubspaceK F n t) :
    {U : AffineSubspaceK F n r // (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))} ≃
      AffineSubspaceK F t r where
  toFun := affineContainedTo W
  invFun := affineContainedInv W
  left_inv := fun ⟨U, hUW⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext
    have hdirW : U.1.direction ≤ W.1 := direction_le_of_subset W U hUW
    set V := affineContainedTo W ⟨U, hUW⟩
    have hVdir : V.1.direction =
        (U.1.direction.comap W.1.subtype).map (linearParam W).symm.toLinearMap :=
      AffineSubspace.direction_mk' _ _
    have hdir_eq : V.1.direction.map (linearEmbed W) = U.1.direction := by
      rw [hVdir]
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, linearEmbed_apply,
        LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
      constructor
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      · intro hx
        exact ⟨(linearParam W).symm ⟨x, hdirW hx⟩, ⟨⟨x, hdirW hx⟩, hx, rfl⟩, by simp⟩
    have hpt : linearEmbed W V.2.1.some ∈ U.1 := by
      set x₀ := (linearParam W).symm ⟨U.2.1.some, hUW U.2.1.some_mem⟩
      have hx₀V : x₀ ∈ V.1 := AffineSubspace.self_mem_mk' x₀ _
      have hv : V.2.1.some - x₀ ∈ V.1.direction :=
        AffineSubspace.vsub_mem_direction V.2.1.some_mem hx₀V
      have hmap_v' : linearEmbed W V.2.1.some - U.2.1.some ∈ V.1.direction.map (linearEmbed W) := by
        refine Submodule.mem_map.mpr ⟨V.2.1.some - x₀, hv, ?_⟩
        rw [map_sub]
        congr 1
        simp [x₀, linearEmbed_apply]
      have hmap_v : linearEmbed W V.2.1.some - U.2.1.some ∈ U.1.direction :=
        (Submodule.ext_iff.mp hdir_eq _).mp hmap_v'
      have : linearEmbed W V.2.1.some =
          (linearEmbed W V.2.1.some - U.2.1.some) + U.2.1.some := by abel
      rw [this]
      exact AffineSubspace.vadd_mem_of_mem_direction hmap_v U.2.1.some_mem
    change AffineSubspace.mk' (linearEmbed W V.2.1.some) (V.1.direction.map (linearEmbed W)) = U.1
    rw [hdir_eq]
    exact AffineSubspace.mk'_eq hpt
  right_inv := fun V ↦ by
    apply Subtype.ext
    set U := (affineContainedInv W V).1
    have hUW := (affineContainedInv W V).2
    have hUdir : U.1.direction = V.1.direction.map (linearEmbed W) :=
      AffineSubspace.direction_mk' _ _
    have hdir_eq : (U.1.direction.comap W.1.subtype).map (linearParam W).symm.toLinearMap =
        V.1.direction := by
      rw [hUdir]
      ext z
      simp only [Submodule.mem_map, Submodule.mem_comap, linearEmbed_apply,
        LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
      constructor
      · rintro ⟨y, ⟨w, hw, hy⟩, rfl⟩
        have heq : y = linearParam W w := Subtype.ext hy.symm
        rw [heq]; simpa using hw
      · intro hz
        exact ⟨linearParam W z, ⟨z, hz, rfl⟩, by simp⟩
    have hpt : (linearParam W).symm ⟨U.2.1.some, hUW U.2.1.some_mem⟩ ∈ V.1 := by
      have hv : U.2.1.some - linearEmbed W V.2.1.some ∈ V.1.direction.map (linearEmbed W) := by
        simpa [U, affineContainedInv, AffineSubspace.mem_mk'] using U.2.1.some_mem
      rcases Submodule.mem_map.mp hv with ⟨v, hvV, hvEq⟩
      have hsub_eq : (linearParam W).symm ⟨U.2.1.some, hUW U.2.1.some_mem⟩ = v + V.2.1.some := by
        apply (linearParam W).injective
        apply Subtype.ext
        rw [LinearEquiv.apply_symm_apply, map_add, Submodule.coe_add]
        have h1 : ((linearParam W v : W.1) : Fin n → F) = linearEmbed W v :=
          (linearEmbed_apply W v).symm
        have h2 : ((linearParam W V.2.1.some : W.1) : Fin n → F) = linearEmbed W V.2.1.some :=
          (linearEmbed_apply W V.2.1.some).symm
        rw [h1, h2, hvEq]
        exact (sub_add_cancel _ _).symm
      rw [hsub_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction hvV V.2.1.some_mem
    change AffineSubspace.mk' ((linearParam W).symm ⟨U.2.1.some, hUW U.2.1.some_mem⟩)
      ((U.1.direction.comap W.1.subtype).map (linearParam W).symm.toLinearMap) = V.1
    rw [hdir_eq]
    exact AffineSubspace.mk'_eq hpt

/-- Double-counting identity for adjacent Grassmannians:
`qBinom q n (t - 1) * ((q^(n - (t - 1)) - 1) / (q - 1)) = qBinom q n t * qBinom q t (t - 1)`. -/
private theorem qBinom_step_double {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    qBinom (Fintype.card F) n (t - 1) *
        (((Fintype.card F : ℝ) ^ (n - (t - 1)) - 1) / ((Fintype.card F : ℝ) - 1)) =
      qBinom (Fintype.card F) n t * qBinom (Fintype.card F) t (t - 1) := by
  classical
  let _ : Fintype (LinearSubspaceK F n t) := fintypeLinearSubspaceK F n t
  let _ : Fintype (LinearSubspaceK F n (t - 1)) := fintypeLinearSubspaceK F n (t - 1)
  let _ : Fintype (LinearSubspaceK F t (t - 1)) := fintypeLinearSubspaceK F t (t - 1)
  let _ : Fintype (LinearSubspaceK F (n - (t - 1)) (t - (t - 1))) :=
    fintypeLinearSubspaceK F (n - (t - 1)) (t - (t - 1))
  have hswap :
      ∑ V : LinearSubspaceK F n (t - 1),
        ((Finset.univ.filter fun W' : LinearSubspaceK F n t ↦ V.1 ≤ W'.1).card : ℝ) =
      ∑ W' : LinearSubspaceK F n t,
        ((Finset.univ.filter fun V : LinearSubspaceK F n (t - 1) ↦ V.1 ≤ W'.1).card : ℝ) := by
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  have hlhs :
      ∑ V : LinearSubspaceK F n (t - 1),
        ((Finset.univ.filter fun W' : LinearSubspaceK F n t ↦ V.1 ≤ W'.1).card : ℝ) =
      qBinom (Fintype.card F) n (t - 1) *
        (((Fintype.card F : ℝ) ^ (n - (t - 1)) - 1) / ((Fintype.card F : ℝ) - 1)) := by
    have hV : ∀ V : LinearSubspaceK F n (t - 1),
        ((Finset.univ.filter fun W' : LinearSubspaceK F n t ↦ V.1 ≤ W'.1).card : ℝ) =
          ((Fintype.card F : ℝ) ^ (n - (t - 1)) - 1) / ((Fintype.card F : ℝ) - 1) := fun V ↦ by
      have hcnt := card_linearSubspaceK_containing V (by omega : t - 1 ≤ t)
      have hcnt' : (Finset.univ.filter fun W' : LinearSubspaceK F n t ↦ V.1 ≤ W'.1).card =
          Fintype.card (LinearSubspaceK F (n - (t - 1)) (t - (t - 1))) := by convert hcnt
      rw [hcnt', card_linearSubspaceK, show t - (t - 1) = 1 by omega, qBinom_one (by omega)]
    simp_rw [hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_linearSubspaceK]
  have hrhs :
      ∑ W' : LinearSubspaceK F n t,
        ((Finset.univ.filter fun V : LinearSubspaceK F n (t - 1) ↦ V.1 ≤ W'.1).card : ℝ) =
      qBinom (Fintype.card F) n t * qBinom (Fintype.card F) t (t - 1) := by
    have hW' : ∀ W' : LinearSubspaceK F n t,
        ((Finset.univ.filter fun V : LinearSubspaceK F n (t - 1) ↦ V.1 ≤ W'.1).card : ℝ) =
          qBinom (Fintype.card F) t (t - 1) := fun W' ↦ by
      have hcnt := card_linearSubspaceK_contained_in (k := t - 1) W'
      have hcnt' : (Finset.univ.filter fun V : LinearSubspaceK F n (t - 1) ↦ V.1 ≤ W'.1).card =
          Fintype.card (LinearSubspaceK F t (t - 1)) := by convert hcnt
      rw [hcnt', card_linearSubspaceK]
    simp_rw [hW', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_linearSubspaceK]
  linarith

/-- **Theorem 2.3 (General Flat-to-Subspace Reduction)** (`thm: rm local testability`,
`main.tex:439-452`): for any affine-invariant code `C` and `1 ≤ t ≤ n`, the linear `t`-space test
rejects every function `f` with probability at least that of the affine `(t - 1)`-flat test. -/
theorem flatRejectProb_le_subspaceRejectProb {n t : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (ht1 : 1 ≤ t) (htn : t ≤ n) (f : (Fin n → F) → F) :
    flatRejectProb C (t - 1) f ≤ subspaceRejectProb C t f := by
  classical
  let _ : Fintype (AffineSubspaceK F n (t - 1)) := fintypeAffineSubspaceK F n (t - 1)
  let _ : Fintype (LinearSubspaceK F n t) := fintypeLinearSubspaceK F n t
  let _ : Fintype (LinearSubspaceK F n (t - 1)) := fintypeLinearSubspaceK F n (t - 1)
  let _ : Fintype (LinearSubspaceK F t (t - 1)) := fintypeLinearSubspaceK F t (t - 1)
  let _ : Fintype (LinearSubspaceK F (n - (t - 1)) (t - (t - 1))) :=
    fintypeLinearSubspaceK F (n - (t - 1)) (t - (t - 1))
  let rejFlat : AffineSubspaceK F n (t - 1) → ℝ := fun U ↦
    if restrictAffine f U ∉ affineRestrictedFamily C (t - 1) then 1 else 0
  let rejSub : LinearSubspaceK F n t → ℝ := fun W ↦
    if restrictLinear f W ∉ restrictedFamily C t then 1 else 0
  have hmono : ∀ (U : AffineSubspaceK F n (t - 1)) (W : LinearSubspaceK F n t),
      (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F)) → rejFlat U ≤ rejSub W := by
    intro U W hUW
    simp only [rejFlat, rejSub]
    by_cases hU : restrictAffine f U ∉ affineRestrictedFamily C (t - 1)
    · by_cases hW : restrictLinear f W ∉ restrictedFamily C t
      · simp [hU, hW]
      · exfalso
        apply hU
        push Not at hW
        obtain ⟨g, hg, hagree⟩ := (restrictLinear_mem_restrictedFamily_iff hC f W).mp hW
        refine mem_affineRestrictedFamily_iff.mpr ⟨g, hg, U, ?_⟩
        ext z
        rw [restrictAffine_apply, restrictAffine_apply]
        have hz : affineEmbed U z ∈ (U.1 : Set (Fin n → F)) := by
          rw [← range_affineEmbed]; exact ⟨z, rfl⟩
        exact hagree (affineEmbed U z) (hUW hz)
    · simp only [hU, ↓reduceIte]
      split_ifs <;> norm_num
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
  have hqm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  let cLin : ℝ := ((Fintype.card F : ℝ) ^ (n - (t - 1)) - 1) / ((Fintype.card F : ℝ) - 1)
  have hcLin_pos : 0 < cLin := by
    have hpow : (1 : ℝ) < (Fintype.card F : ℝ) ^ (n - (t - 1)) :=
      one_lt_pow₀ (by linarith) (by omega)
    exact div_pos (by linarith) hqm1_pos
  let w : AffineSubspaceK F n (t - 1) → ℝ := fun U ↦
    if (0 : Fin n → F) ∈ U.1 then cLin⁻¹ else 1
  have hU_weight : ∀ U : AffineSubspaceK F n (t - 1),
      ((Finset.univ.filter fun W : LinearSubspaceK F n t ↦
          (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))).card : ℝ) * w U = 1 := by
    intro U
    by_cases h0 : (0 : Fin n → F) ∈ U.1
    · have hU_eq : (U.1 : Set (Fin n → F)) = (U.1.direction : Set (Fin n → F)) := by
        ext x
        constructor
        · intro hx; simpa using AffineSubspace.vsub_mem_direction hx h0
        · intro hx; simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0
      let V : LinearSubspaceK F n (t - 1) := ⟨U.1.direction, U.2.2⟩
      have hflt : (Finset.univ.filter fun W : LinearSubspaceK F n t ↦
            (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))) =
          (Finset.univ.filter fun W : LinearSubspaceK F n t ↦ V.1 ≤ W.1) := by
        ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU_eq, V]; rfl
      rw [hflt]
      have hcnt := card_linearSubspaceK_containing V (by omega : t - 1 ≤ t)
      have hcnt' : (Finset.univ.filter fun W : LinearSubspaceK F n t ↦ V.1 ≤ W.1).card =
          Fintype.card (LinearSubspaceK F (n - (t - 1)) (t - (t - 1))) := by convert hcnt
      rw [hcnt', card_linearSubspaceK, show t - (t - 1) = 1 by omega, qBinom_one (by omega)]
      simp only [w, h0, ↓reduceIte, cLin]
      exact mul_inv_cancel₀ (ne_of_gt hcLin_pos)
    · let x₀ : Fin n → F := U.2.1.some
      have hx₀_mem : x₀ ∈ U.1 := U.2.1.some_mem
      have hx₀_not : x₀ ∉ U.1.direction := by
        intro hx; apply h0
        simpa [vadd_eq_add] using
          AffineSubspace.vadd_mem_of_mem_direction (U.1.direction.neg_mem hx) hx₀_mem
      have hdisj : Disjoint U.1.direction (Submodule.span F {x₀}) := by
        rw [Submodule.disjoint_span_singleton]
        intro hx
        exact False.elim (hx₀_not hx)
      have hx₀_ne : x₀ ≠ 0 := fun h ↦ h0 (h ▸ hx₀_mem)
      let W₀ : LinearSubspaceK F n t := ⟨U.1.direction ⊔ Submodule.span F {x₀}, by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq U.1.direction (Submodule.span F {x₀})
        rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, U.2.2,
          finrank_span_singleton hx₀_ne] at hadd
        omega⟩
      have hsub₀ : (U.1 : Set (Fin n → F)) ⊆ (W₀.1 : Set (Fin n → F)) := fun x hx ↦ by
        have hv : x - x₀ ∈ U.1.direction := AffineSubspace.vsub_mem_direction hx hx₀_mem
        have : x = (x - x₀) + x₀ := by abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hv)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x₀)))
      have hflt : (Finset.univ.filter fun W : LinearSubspaceK F n t ↦
            (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))) = {W₀} := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hUW
          have hle : W₀.1 ≤ W.1 := by
            refine sup_le ?_ ?_
            · intro v hv
              have h1 : v + x₀ ∈ W.1 := hUW (AffineSubspace.vadd_mem_of_mem_direction hv hx₀_mem)
              have h2 : x₀ ∈ W.1 := hUW hx₀_mem
              have : v = (v + x₀) - x₀ := by abel
              rw [this]; exact W.1.sub_mem h1 h2
            · rw [Submodule.span_singleton_le_iff_mem]; exact hUW hx₀_mem
          exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (by rw [W₀.2, W.2])).symm
        · rintro rfl; exact hsub₀
      rw [hflt, Finset.card_singleton]
      simp [w, h0]
  let ratio : ℝ := (Fintype.card (AffineSubspaceK F n (t - 1)) : ℝ) /
    (Fintype.card (LinearSubspaceK F n t) : ℝ)
  have hW_sum : ∀ W : LinearSubspaceK F n t,
      ∑ U ∈ Finset.univ.filter (fun U : AffineSubspaceK F n (t - 1) ↦
          (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))), w U = ratio := by
    intro W
    let S_W := Finset.univ.filter fun U : AffineSubspaceK F n (t - 1) ↦
      (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))
    let S_lin := S_W.filter fun U ↦ (0 : Fin n → F) ∈ U.1
    let S_aff := S_W.filter fun U ↦ (0 : Fin n → F) ∉ U.1
    have hsplit : ∑ U ∈ S_W, w U = (S_lin.card : ℝ) * cLin⁻¹ + (S_aff.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_W (fun U ↦ (0 : Fin n → F) ∈ U.1)]
      congr 1
      · have : ∀ U ∈ S_lin, w U = cLin⁻¹ := fun U hU ↦ by simp [w, (Finset.mem_filter.mp hU).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      · have : ∀ U ∈ S_aff, w U = 1 := fun U hU ↦ by simp [w, (Finset.mem_filter.mp hU).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hSlin_card : (S_lin.card : ℝ) = qBinom (Fintype.card F) t (t - 1) := by
      have hnat : S_lin.card = (Finset.univ.filter fun V : LinearSubspaceK F n (t - 1) ↦
          V.1 ≤ W.1).card := by
        refine Finset.card_bij (fun U _ ↦ ⟨U.1.direction, U.2.2⟩) (fun U hU ↦ ?_) ?_ ?_
        · simp only [S_lin, S_W, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
          intro v hv
          exact hU.1 (by simpa using AffineSubspace.vadd_mem_of_mem_direction hv hU.2)
        · intro U₁ h₁ U₂ h₂ hdir
          have h01 : (0 : Fin n → F) ∈ U₁.1 := (Finset.mem_filter.mp h₁).2
          have h02 : (0 : Fin n → F) ∈ U₂.1 := (Finset.mem_filter.mp h₂).2
          have hd : U₁.1.direction = U₂.1.direction := congrArg Subtype.val hdir
          apply Subtype.ext
          rw [← AffineSubspace.mk'_eq h01, ← AffineSubspace.mk'_eq h02, hd]
        · intro V hV
          have hVW : V.1 ≤ W.1 := (Finset.mem_filter.mp hV).2
          let U : AffineSubspaceK F n (t - 1) :=
            ⟨V.1.toAffineSubspace, ⟨⟨0, V.1.zero_mem⟩, by
              rw [Submodule.toAffineSubspace_direction]; exact V.2⟩⟩
          refine ⟨U, ?_, Subtype.ext (by simp [U])⟩
          simp only [S_lin, S_W, Finset.mem_filter, Finset.mem_univ, true_and, U]
          exact ⟨fun x hx ↦ hVW hx, V.1.zero_mem⟩
      rw [hnat]
      have hcnt := card_linearSubspaceK_contained_in (k := t - 1) W
      have hcnt' : (Finset.univ.filter fun V : LinearSubspaceK F n (t - 1) ↦ V.1 ≤ W.1).card =
          Fintype.card (LinearSubspaceK F t (t - 1)) := by convert hcnt
      rw [hcnt', card_linearSubspaceK]
    have hSW_card : (S_W.card : ℝ) = (Fintype.card F : ℝ) * qBinom (Fintype.card F) t (t - 1) := by
      let _ : Fintype (AffineSubspaceK F t (t - 1)) := fintypeAffineSubspaceK F t (t - 1)
      have hcard_eq : S_W.card = Fintype.card (AffineSubspaceK F t (t - 1)) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          Nat.card_congr (affineContainedEquiv (r := t - 1) W), Nat.card_eq_fintype_card]
      rw [hcard_eq, card_affineSubspaceK t (t - 1) (by omega), show t - (t - 1) = 1 by omega,
        pow_one]
    have hSaff_card : (S_aff.card : ℝ) =
        ((Fintype.card F : ℝ) - 1) * qBinom (Fintype.card F) t (t - 1) := by
      have hsum := Finset.card_filter_add_card_filter_not (s := S_W)
        (p := fun U ↦ (0 : Fin n → F) ∈ U.1)
      have hsumR : (S_lin.card : ℝ) + (S_aff.card : ℝ) = (S_W.card : ℝ) := by exact_mod_cast hsum
      linarith
    rw [hsplit, hSlin_card, hSaff_card]
    have hqBin_double : qBinom (Fintype.card F) n (t - 1) * cLin =
        qBinom (Fintype.card F) n t * qBinom (Fintype.card F) t (t - 1) :=
      qBinom_step_double ht1 htn
    have hcard_aff := card_affineSubspaceK (F := F) n (t - 1) (by omega)
    have hcard_lin := card_linearSubspaceK F n t
    have hGt_pos : 0 < qBinom (Fintype.card F) n t := qBinom_pos (card_field_ge_two F) htn
    have hcLin_mul : ((Fintype.card F : ℝ) - 1) * cLin + 1 =
        (Fintype.card F : ℝ) ^ (n - (t - 1)) := by
      simp only [cLin]
      have hne : (Fintype.card F : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
      field_simp
      ring
    simp only [ratio, hcard_aff, hcard_lin]
    have hcLin_ne : cLin ≠ 0 := ne_of_gt hcLin_pos
    have hGt_ne : qBinom (Fintype.card F) n t ≠ 0 := ne_of_gt hGt_pos
    rw [eq_div_iff hGt_ne]
    calc
      (qBinom (Fintype.card F) t (t - 1) * cLin⁻¹ +
          ((Fintype.card F : ℝ) - 1) * qBinom (Fintype.card F) t (t - 1)) *
          qBinom (Fintype.card F) n t
        = (qBinom (Fintype.card F) n t * qBinom (Fintype.card F) t (t - 1)) *
            (cLin⁻¹ + ((Fintype.card F : ℝ) - 1)) := by ring
      _ = (qBinom (Fintype.card F) n (t - 1) * cLin) *
            (cLin⁻¹ + ((Fintype.card F : ℝ) - 1)) := by rw [← hqBin_double]
      _ = qBinom (Fintype.card F) n (t - 1) *
            (((Fintype.card F : ℝ) - 1) * cLin + 1) := by
          have : cLin * (cLin⁻¹ + ((Fintype.card F : ℝ) - 1)) =
              ((Fintype.card F : ℝ) - 1) * cLin + 1 := by
            rw [mul_add, mul_inv_cancel₀ hcLin_ne]; ring
          rw [mul_assoc, this]
      _ = (Fintype.card F : ℝ) ^ (n - (t - 1)) * qBinom (Fintype.card F) n (t - 1) := by
          rw [hcLin_mul, mul_comm]
  have hdouble :
      ∑ U : AffineSubspaceK F n (t - 1), rejFlat U ≤
        ratio * ∑ W : LinearSubspaceK F n t, rejSub W := by
    calc
      ∑ U : AffineSubspaceK F n (t - 1), rejFlat U
        = ∑ U : AffineSubspaceK F n (t - 1),
            ((Finset.univ.filter fun W : LinearSubspaceK F n t ↦
              (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))).card : ℝ) * w U * rejFlat U := by
            refine Finset.sum_congr rfl fun U _ ↦ by rw [hU_weight U, one_mul]
      _ = ∑ U : AffineSubspaceK F n (t - 1),
            ∑ W : LinearSubspaceK F n t,
              if (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F)) then w U * rejFlat U else 0 := by
            refine Finset.sum_congr rfl fun U _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ W : LinearSubspaceK F n t,
            ∑ U ∈ Finset.univ.filter (fun U : AffineSubspaceK F n (t - 1) ↦
                (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))),
              w U * rejFlat U := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun W _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ ∑ W : LinearSubspaceK F n t,
            ∑ U ∈ Finset.univ.filter (fun U : AffineSubspaceK F n (t - 1) ↦
                (U.1 : Set (Fin n → F)) ⊆ (W.1 : Set (Fin n → F))),
              w U * rejSub W := by
            refine Finset.sum_le_sum fun W _ ↦ Finset.sum_le_sum fun U hU ↦ ?_
            have hw0 : 0 ≤ w U := by simp only [w]; split_ifs <;> positivity
            exact mul_le_mul_of_nonneg_left (hmono U W (Finset.mem_filter.mp hU).2) hw0
      _ = ∑ W : LinearSubspaceK F n t, ratio * rejSub W := by
            refine Finset.sum_congr rfl fun W _ ↦ by rw [← Finset.sum_mul, hW_sum W]
      _ = ratio * ∑ W : LinearSubspaceK F n t, rejSub W := (Finset.mul_sum _ _ _).symm
  have hflat_eq : flatRejectProb C (t - 1) f =
      (∑ U : AffineSubspaceK F n (t - 1), rejFlat U) /
        (Fintype.card (AffineSubspaceK F n (t - 1)) : ℝ) := by
    rw [flatRejectProb_eq]
    congr 1
    simp only [rejFlat, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; convert rfl
  have hsub_eq : subspaceRejectProb C t f =
      (∑ W : LinearSubspaceK F n t, rejSub W) /
        (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
    rw [subspaceRejectProb_eq]
    congr 1
    simp only [rejSub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; convert rfl
  have haff_pos : (0 : ℝ) < (Fintype.card (AffineSubspaceK F n (t - 1)) : ℝ) := by
    rw [card_affineSubspaceK n (t - 1) (by omega)]
    exact mul_pos (card_field_pow_pos F _) (qBinom_pos (card_field_ge_two F) (by omega))
  have hlin_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
    exact_mod_cast card_linearSubspaceK_pos F htn
  rw [hflat_eq, hsub_eq, div_le_div_iff₀ haff_pos hlin_pos]
  have hr : ratio * (Fintype.card (LinearSubspaceK F n t) : ℝ) =
      (Fintype.card (AffineSubspaceK F n (t - 1)) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hlin_pos)
  have hmul := mul_le_mul_of_nonneg_right hdouble hlin_pos.le
  calc
    (∑ U : AffineSubspaceK F n (t - 1), rejFlat U) * (Fintype.card (LinearSubspaceK F n t) : ℝ)
      ≤ ratio * (∑ W : LinearSubspaceK F n t, rejSub W) *
          (Fintype.card (LinearSubspaceK F n t) : ℝ) := hmul
    _ = (∑ W : LinearSubspaceK F n t, rejSub W) *
          (ratio * (Fintype.card (LinearSubspaceK F n t) : ℝ)) := by ring
    _ = (∑ W : LinearSubspaceK F n t, rejSub W) *
          (Fintype.card (AffineSubspaceK F n (t - 1)) : ℝ) := by rw [hr]

/-- **Theorem 2.3** (`thm: rm local testability`, `main.tex:439-452`):
Given the affine `(testingDim F d - 1)`-flat local testability bound for `RM[n, q, d]` with
constant `cKM` (Theorem 2.2 / `kaufman2025improved` Theorem 1.3), the linear `testingDim F d`-space
test satisfies the exact same soundness bound for every `n ≥ testingDim F d`. -/
theorem rm_local_testability_of_flat_test {n d : ℕ} {cKM : ℝ}
    (htn : testingDim F d ≤ n)
    (hflat : IsLocallyTestableViaFlatTest (rmCode F d n) (testingDim F d - 1)
      (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) *
        min 1 ((Fintype.card F : ℝ) ^ testingDim F d * ε))) :
    IsLocallyTestableViaSubspaceTest (rmCode F d n) (testingDim F d)
      (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) *
        min 1 ((Fintype.card F : ℝ) ^ testingDim F d * ε)) := by
  rw [isLocallyTestableViaFlatTest_iff] at hflat
  rw [isLocallyTestableViaSubspaceTest_iff]
  refine ⟨hflat.1, hflat.2.1, hflat.2.2.1, fun f ↦ ?_⟩
  have ht1 : 1 ≤ testingDim F d := by rw [testingDim_eq]; omega
  exact (hflat.2.2.2 f).trans
    (flatRejectProb_le_subspaceRejectProb (rmCode_isAffineInvariant n d) ht1 htn f)

end FlatCounting

section BinaryDegOneWitness

private def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

private theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = (zmod2ToBool x ^^ zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

private theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact False.elim (ha rfl)
  · rfl

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem testingDim_zmod2_one : testingDim (ZMod 2) 1 = 3 := by
  rw [testingDim_eq]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  rw [hcard, hchar]
  norm_num

/-- Every affine Boolean function `(b, S)` corresponds to a codeword of `rmCode (ZMod 2) 1 n`. -/
private theorem affineBool_mem_rmCode {n : ℕ} (b : Bool) (S : Finset (Fin n)) :
    (fun x : Fin n → ZMod 2 ↦
      boolToZMod2 (b ^^ Cslib.parityOn S (fun i ↦ zmod2ToBool (x i)))) ∈
      rmCode (ZMod 2) 1 n := by
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    MvPolynomial.C (boolToZMod2 b) + ∑ i ∈ S, MvPolynomial.X i
  have hPdeg : P.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X i).le
  refine Cslib.Code.mem_reedMuller.mpr ⟨P, hPdeg, ?_⟩
  ext x
  simp only [P, map_add, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X, boolToZMod2_xor]
  congr 1
  clear b P hPdeg
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Cslib.parityOn_empty]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Cslib.parityOn_insert ha, boolToZMod2_xor,
      boolToZMod2_zmod2ToBool, ih]

/-- Every codeword of `rmCode (ZMod 2) 1 n` satisfies `g x + g y + g z = g (x + y + z)`. -/
private theorem rmCode_one_four_point {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2}
    (hg : g ∈ rmCode (ZMod 2) 1 n) (x y z : Fin n → ZMod 2) :
    g x + g y + g z = g (x + y + z) := by
  obtain ⟨P, hPdeg, rfl⟩ := Cslib.Code.mem_reedMuller.mp hg
  have hPsum : P = ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m 1 := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
  conv_lhs => rw [hPsum]
  conv_rhs => rw [hPsum]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg_m : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hPdeg
  by_cases hm0 : m = 0
  · subst hm0
    simp only [MvPolynomial.monomial_zero', map_one, mul_one]
    have h2 : (P.coeff 0) + (P.coeff 0) = 0 := CharTwo.add_self_eq_zero _
    rw [h2, zero_add]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum_eq : ∑ j : Fin n, m j = m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _)]; intro _ _; rfl
    have hmi_eq : m i = 1 := by
      have hle : m i ≤ ∑ j : Fin n, m j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hother : ∀ j : Fin n, j ≠ i → m j = 0 := fun j hj ↦ by
      by_contra hne
      have h2 : m i + m j ≤ ∑ k : Fin n, m k := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin n ↦ m k) hsub
          (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hj.symm] at hle
      omega
    have hmeq : m = Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hmi_eq]
      · simp [hother j hji, hji]
    subst hmeq
    simp only [MvPolynomial.eval_monomial, one_mul, Pi.add_apply]
    have hprod : ∀ v : Fin n → ZMod 2,
        ((Finsupp.single i 1).prod fun j e ↦ v j ^ e) = v i := fun v ↦ by
      rw [Finsupp.prod_single_index (h := fun j e ↦ v j ^ e) (pow_zero (v i)), pow_one]
    rw [hprod x, hprod y, hprod z, hprod (fun j ↦ x j + y j + z j)]
    ring

private theorem zmod2_pi_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private theorem zmod2_pi_neg {n : ℕ} (x : Fin n → ZMod 2) : -x = x :=
  funext fun i ↦ CharTwo.neg_eq (x i)

/-- Every failing 4-point triple `(x, y, z)` spans a rejecting affine 2-flat containing `x, y, z`
as distinct points. -/
private theorem badTriple_exists_rejFlat {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) {x y z : Fin n → ZMod 2}
    (hp : f x + f y + f z ≠ f (x + y + z)) :
    ∃ U : AffineSubspaceK (ZMod 2) n 2,
      restrictAffine f U ∉ affineRestrictedFamily (rmCode (ZMod 2) 1 n) 2 ∧
      x ∈ U.1 ∧ y ∈ U.1 ∧ z ∈ U.1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hxy : x ≠ y := by
    rintro rfl; apply hp
    rw [CharTwo.add_self_eq_zero, zmod2_pi_add_self, zero_add, zero_add]
  have hxz : x ≠ z := by
    rintro rfl; apply hp
    have hx : x + y + x = y := by rw [add_comm x y, add_assoc, zmod2_pi_add_self, add_zero]
    have hfx : f x + f y + f x = f y := by
      rw [add_comm (f x) (f y), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hx, hfx]
  have hyz : y ≠ z := by
    rintro rfl; apply hp
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero,
      add_assoc, zmod2_pi_add_self, add_zero]
  let v₁ := y - x
  let v₂ := z - x
  have hlin : LinearIndependent (ZMod 2) ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have h0 : c 0 = 0 := by
      by_contra hc0
      have hc0_1 : c 0 = 1 := zmod2_eq_one_of_ne_zero hc0
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
      · rw [hc0_1, hc1, one_smul, zero_smul, add_zero] at hc
        exact hxy (sub_eq_zero.mp hc).symm
      · rw [hc0_1, hc1, one_smul, one_smul] at hc
        have heq : y - x = z - x := by
          have hneg : y - x = -(z - x) := eq_neg_of_add_eq_zero_left hc
          rwa [zmod2_pi_neg] at hneg
        exact hyz (sub_left_inj.mp heq)
    have h1 : c 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hc
      by_contra hc1
      have hc1_1 : c 1 = 1 := zmod2_eq_one_of_ne_zero hc1
      rw [hc1_1, one_smul] at hc
      exact hxz (sub_eq_zero.mp hc).symm
    intro i; fin_cases i <;> assumption
  let dir := Submodule.span (ZMod 2) (Set.range ![v₁, v₂])
  have hdim : Module.finrank (ZMod 2) dir = 2 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  let U : AffineSubspaceK (ZMod 2) n 2 :=
    ⟨AffineSubspace.mk' x dir,
     ⟨⟨x, AffineSubspace.self_mem_mk' _ _⟩, by rw [AffineSubspace.direction_mk']; exact hdim⟩⟩
  have hdirU : U.1.direction = dir := AffineSubspace.direction_mk' x dir
  have hxU : x ∈ U.1 := AffineSubspace.self_mem_mk' x dir
  have hyU : y ∈ U.1 := by
    have hv : y - x ∈ U.1.direction := by rw [hdirU]; exact Submodule.subset_span ⟨0, rfl⟩
    have : y = (y - x) + x := by abel
    rw [this]; exact AffineSubspace.vadd_mem_of_mem_direction hv hxU
  have hzU : z ∈ U.1 := by
    have hv : z - x ∈ U.1.direction := by rw [hdirU]; exact Submodule.subset_span ⟨1, rfl⟩
    have : z = (z - x) + x := by abel
    rw [this]; exact AffineSubspace.vadd_mem_of_mem_direction hv hxU
  refine ⟨U, ?_, hxU, hyU, hzU, hxy, hxz, hyz⟩
  intro hmem
  have hrm2 : restrictAffine f U ∈ rmCode (ZMod 2) 1 2 := by
    rw [affineRestrictedFamily_eq_restrictedFamily (rmCode_isAffineInvariant n 1),
      restrictedFamily_rmCode hn 1] at hmem
    exact hmem
  have hrange := range_affineEmbed U
  obtain ⟨ax, hax⟩ := hrange.symm.subset hxU
  obtain ⟨ay, hay⟩ := hrange.symm.subset hyU
  obtain ⟨az, haz⟩ := hrange.symm.subset hzU
  have hsum_emb : affineEmbed U (ax + ay + az) = x + y + z := by
    have h2 : ∀ u : Fin 2 → ZMod 2, affineEmbed U u =
        (affineEmbed U).linear u + affineEmbed U 0 := fun u ↦ by
      have h := (affineEmbed U).map_vadd 0 u
      simpa [vadd_eq_add] using h
    rw [h2 (ax + ay + az), map_add, map_add, ← hax, ← hay, ← haz, h2 ax, h2 ay, h2 az]
    have h02 : affineEmbed U 0 + affineEmbed U 0 = 0 := zmod2_pi_add_self _
    calc
      (affineEmbed U).linear ax + (affineEmbed U).linear ay + (affineEmbed U).linear az +
          affineEmbed U 0
        = (affineEmbed U).linear ax + (affineEmbed U).linear ay +
            (affineEmbed U).linear az + affineEmbed U 0 +
            (affineEmbed U 0 + affineEmbed U 0) := by rw [h02, add_zero]
      _ = ((affineEmbed U).linear ax + affineEmbed U 0) +
            ((affineEmbed U).linear ay + affineEmbed U 0) +
            ((affineEmbed U).linear az + affineEmbed U 0) := by abel
  have hfour := rmCode_one_four_point hrm2 ax ay az
  simp only [restrictAffine_apply, hax, hay, haz, hsum_emb] at hfour
  exact hp hfour

/-- **Unconditional Binary Degree-1 Local Testability (Affine 2-Flat Test)**:
For every `n ≥ 2`, `rmCode (ZMod 2) 1 n` is locally testable via the affine 2-flat test
(`testingDim (ZMod 2) 1 - 1 = 2`) with optimal soundness constant `cKM = 3`, proved unconditionally
from `Cslib.BitString.exists_hammingDist_xor_parityOn_le_of_le_affinityAcceptance`. -/
theorem rm_binary_deg_one_flat_test {n : ℕ} (hn : 2 ≤ n) :
    IsLocallyTestableViaFlatTest (rmCode (ZMod 2) 1 n) (testingDim (ZMod 2) 1 - 1)
      (fun ε ↦ (Fintype.card (ZMod 2) : ℝ) ^ (-(3 : ℝ)) *
        min 1 ((Fintype.card (ZMod 2) : ℝ) ^ testingDim (ZMod 2) 1 * ε)) := by
  classical
  rw [testingDim_zmod2_one, show (3 : ℕ) - 1 = 2 by rfl, isLocallyTestableViaFlatTest_iff]
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  refine ⟨?_, ?_, ?_, fun f ↦ ?_⟩
  · fun_prop
  · intro a b hab
    dsimp only
    gcongr
  · simp
  · have hc_le : (Fintype.card (ZMod 2) : ℝ) ^ (-(3 : ℝ)) *
        min 1 ((Fintype.card (ZMod 2) : ℝ) ^ (3 : ℕ) * distToFamily f (rmCode (ZMod 2) 1 n)) ≤
        distToFamily f (rmCode (ZMod 2) 1 n) := by
      rw [hcard2]
      have hprod1 : (2 : ℝ) ^ (-(3 : ℝ)) * (2 : ℝ) ^ (3 : ℕ) = 1 := by norm_num
      calc
        (2 : ℝ) ^ (-(3 : ℝ)) * min 1 ((2 : ℝ) ^ (3 : ℕ) * distToFamily f (rmCode (ZMod 2) 1 n))
          ≤ (2 : ℝ) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ (3 : ℕ) * distToFamily f (rmCode (ZMod 2) 1 n)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ((2 : ℝ) ^ (-(3 : ℝ)) * (2 : ℝ) ^ (3 : ℕ)) * distToFamily f (rmCode (ZMod 2) 1 n) := by
            ring
        _ = distToFamily f (rmCode (ZMod 2) 1 n) := by rw [hprod1, one_mul]
    refine hc_le.trans ?_
    let fB : (Fin n → Bool) → Bool := fun x ↦ zmod2ToBool (f (fun i ↦ boolToZMod2 (x i)))
    obtain ⟨b, S, hdistB⟩ :=
      Cslib.BitString.exists_hammingDist_xor_parityOn_le_of_le_affinityAcceptance
        (f := fB) (ε := 1 - Cslib.BitString.affinityAcceptance fB) (by linarith)
    let g : (Fin n → ZMod 2) → ZMod 2 :=
      fun x ↦ boolToZMod2 (b ^^ Cslib.parityOn S (fun i ↦ zmod2ToBool (x i)))
    have hg_mem : g ∈ rmCode (ZMod 2) 1 n := affineBool_mem_rmCode b S
    have hdist_le :
        distToFamily f (rmCode (ZMod 2) 1 n) ≤ 1 - Cslib.BitString.affinityAcceptance fB := by
      refine (distToFamily_le hg_mem).trans ?_
      rw [relHammingDist_eq_div, hcard2]
      have hhd : hammingDist f g = hammingDist fB (fun x ↦ b ^^ Cslib.parityOn S x) := by
        let eDom : (Fin n → ZMod 2) ≃ (Fin n → Bool) :=
          { toFun := fun x i ↦ zmod2ToBool (x i)
            invFun := fun x i ↦ boolToZMod2 (x i)
            left_inv := fun x ↦ funext fun i ↦ boolToZMod2_zmod2ToBool (x i)
            right_inv := fun x ↦ funext fun i ↦ zmod2ToBool_boolToZMod2 (x i) }
        simp only [hammingDist]
        refine Finset.card_bij (fun x _ ↦ eDom x) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ h ↦ eDom.injective h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro heq
          apply hx
          have h1 : boolToZMod2 (fB (eDom x)) =
              boolToZMod2 (b ^^ Cslib.parityOn S (eDom x)) := congrArg boolToZMod2 heq
          have h2 : boolToZMod2 (fB (eDom x)) = f x := by
            simp only [fB, eDom, Equiv.coe_fn_mk]
            have : (fun i ↦ boolToZMod2 (zmod2ToBool (x i))) = x :=
              funext fun i ↦ boolToZMod2_zmod2ToBool (x i)
            rw [this, boolToZMod2_zmod2ToBool]
          rw [h2] at h1
          exact h1
        · intro y hy
          refine ⟨eDom.symm y, ?_, eDom.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro heq
          apply hy
          have h1 : zmod2ToBool (f (eDom.symm y)) = zmod2ToBool (g (eDom.symm y)) :=
            congrArg zmod2ToBool heq
          simpa [fB, g, eDom, zmod2ToBool_boolToZMod2] using h1
      rw [hhd]
      simpa using hdistB
    refine hdist_le.trans ?_
    let badTriples : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
      Finset.univ.filter fun p ↦ f p.1 + f p.2.1 + f p.2.2 ≠ f (p.1 + p.2.1 + p.2.2)
    have haff_eq : 1 - Cslib.BitString.affinityAcceptance fB =
        (badTriples.card : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
      have h1 : Cslib.BitString.affinityAcceptance fB =
          (((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ↦
              (fB p.1 ^^ fB p.2.1 ^^ fB p.2.2) = fB (p.1 + p.2.1 + p.2.2)).card : ℝ)) /
            ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
        simp only [Cslib.BitString.affinityAcceptance, Finset.expect_eq_sum_div_card,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        have hsum3 :
            ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
              (if (fB x ^^ fB y ^^ fB z) = fB (x + y + z) then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ↦
              (fB p.1 ^^ fB p.2.1 ^^ fB p.2.2) = fB (p.1 + p.2.1 + p.2.2)).card : ℝ) := by
          rw [← Finset.sum_product', ← Finset.sum_product']
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
          refine Finset.sum_bij (fun p _ ↦ (p.1.1, (p.1.2, p.2))) (fun _ _ ↦ Finset.mem_univ _)
            (fun ⟨⟨a1, a2⟩, a3⟩ _ ⟨⟨b1, b2⟩, b3⟩ _ h ↦ by
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rfl)
            (fun q _ ↦ ⟨((q.1, q.2.1), q.2.2), Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum3]
        ring
      have hcompl :
          ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ↦
              (fB p.1 ^^ fB p.2.1 ^^ fB p.2.2) = fB (p.1 + p.2.1 + p.2.2)).card : ℝ) +
          (badTriples.card : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        have hbadB : badTriples.card =
            (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) ↦
              (fB p.1 ^^ fB p.2.1 ^^ fB p.2.2) ≠ fB (p.1 + p.2.1 + p.2.2)).card := by
          let eDom : (Fin n → ZMod 2) ≃ (Fin n → Bool) :=
            { toFun := fun x i ↦ zmod2ToBool (x i)
              invFun := fun x i ↦ boolToZMod2 (x i)
              left_inv := fun x ↦ funext fun i ↦ boolToZMod2_zmod2ToBool (x i)
              right_inv := fun x ↦ funext fun i ↦ zmod2ToBool_boolToZMod2 (x i) }
          have heDom_add : ∀ a b : Fin n → ZMod 2, eDom (a + b) = eDom a + eDom b := fun a b ↦ by
            ext i; simp only [eDom, Equiv.coe_fn_mk, Pi.add_apply, zmod2ToBool_add]; rfl
          refine Finset.card_bij (fun p _ ↦ (eDom p.1, eDom p.2.1, eDom p.2.2))
            (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) ?_
          · simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            intro heq
            apply hp
            have hL : fB (eDom p.1) = zmod2ToBool (f p.1) := by
              simp [fB, eDom, boolToZMod2_zmod2ToBool]
            have hM : fB (eDom p.2.1) = zmod2ToBool (f p.2.1) := by
              simp [fB, eDom, boolToZMod2_zmod2ToBool]
            have hR : fB (eDom p.2.2) = zmod2ToBool (f p.2.2) := by
              simp [fB, eDom, boolToZMod2_zmod2ToBool]
            have hS : fB (eDom p.1 + eDom p.2.1 + eDom p.2.2) =
                zmod2ToBool (f (p.1 + p.2.1 + p.2.2)) := by
              rw [← heDom_add, ← heDom_add]
              dsimp only [fB, eDom, Equiv.coe_fn_mk]
              congr 2
              ext i
              exact boolToZMod2_zmod2ToBool _
            rw [hL, hM, hR, hS, ← zmod2ToBool_add, ← zmod2ToBool_add] at heq
            have := congrArg boolToZMod2 heq
            simpa [boolToZMod2_zmod2ToBool] using this
          · simp only [Prod.mk.injEq] at h
            exact Prod.ext (eDom.injective h.1)
              (Prod.ext (eDom.injective h.2.1) (eDom.injective h.2.2))
          · intro q hq
            refine ⟨(eDom.symm q.1, eDom.symm q.2.1, eDom.symm q.2.2), ?_, by simp⟩
            simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            intro heq
            apply hq
            have hsum_symm : eDom.symm q.1 + eDom.symm q.2.1 + eDom.symm q.2.2 =
                eDom.symm (q.1 + q.2.1 + q.2.2) := by
              ext i; simp [eDom, boolToZMod2_add]
            rw [hsum_symm] at heq
            have := congrArg zmod2ToBool heq
            simpa [fB, eDom, zmod2ToBool_add] using this
        rw [hbadB]
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))))
          (p := fun p ↦ (fB p.1 ^^ fB p.2.1 ^^ fB p.2.2) = fB (p.1 + p.2.1 + p.2.2))
        have hcard3 : Fintype.card ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) =
            2 ^ n * 2 ^ n * 2 ^ n := by
          simp [Fintype.card_prod]; ring
        rw [Finset.card_univ, hcard3] at hsum
        exact_mod_cast hsum
      rw [h1]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by positivity
      field_simp
      linarith
    rw [haff_eq, flatRejectProb_eq]
    let _ : Fintype (AffineSubspaceK (ZMod 2) n 2) := fintypeAffineSubspaceK (ZMod 2) n 2
    let rejFlats : Finset (AffineSubspaceK (ZMod 2) n 2) :=
      Finset.univ.filter fun U : AffineSubspaceK (ZMod 2) n 2 ↦
        restrictAffine f U ∉ affineRestrictedFamily (rmCode (ZMod 2) 1 n) 2
    have hbad_le : badTriples.card ≤ 24 * rejFlats.card := by
      let distTriples (U : AffineSubspaceK (ZMod 2) n 2) :
          Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
        Finset.univ.filter fun p ↦
          p.1 ∈ U.1 ∧ p.2.1 ∈ U.1 ∧ p.2.2 ∈ U.1 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
      have hsub : badTriples ⊆ rejFlats.biUnion distTriples := by
        rintro ⟨x, y, z⟩ hp
        have hfx := (Finset.mem_filter.mp hp).2
        obtain ⟨U, hUrej, hrest⟩ := badTriple_exists_rejFlat hn f hfx
        exact Finset.mem_biUnion.mpr
          ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUrej⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrest⟩⟩
      have hU_card : ∀ U : AffineSubspaceK (ZMod 2) n 2, (distTriples U).card ≤ 24 := by
        intro U
        let S_U : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x ↦ x ∈ U.1
        have hU4 : S_U.card = 4 := by
          have hrange := range_affineEmbed U
          have heq : S_U = Finset.univ.image (affineEmbed U) := by
            ext x
            simp only [S_U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact Set.ext_iff.mp hrange.symm x
          rw [heq, Finset.card_image_of_injective _ (affineEmbed_injective U), Finset.card_univ,
            Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
          norm_num
        let triples : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
          S_U.biUnion fun x ↦ (S_U.erase x).biUnion fun y ↦
            ((S_U.erase x).erase y).image fun z ↦ (x, y, z)
        have hsub_t : distTriples U ⊆ triples := by
          rintro ⟨x, y, z⟩ hp
          simp only [distTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [triples, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, S_U,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hp.1, y, ⟨hp.2.2.2.1.symm, hp.2.1⟩, z,
            ⟨hp.2.2.2.2.2.symm, hp.2.2.2.2.1.symm, hp.2.2.1⟩, rfl⟩
        calc
          (distTriples U).card ≤ triples.card := Finset.card_le_card hsub_t
          _ ≤ ∑ x ∈ S_U, ((S_U.erase x).biUnion fun y ↦
                ((S_U.erase x).erase y).image fun z ↦ (x, y, z)).card := Finset.card_biUnion_le
          _ ≤ ∑ x ∈ S_U, ∑ y ∈ S_U.erase x,
                (((S_U.erase x).erase y).image fun z ↦ (x, y, z)).card :=
              Finset.sum_le_sum fun x _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ x ∈ S_U, ∑ y ∈ S_U.erase x, ((S_U.erase x).erase y).card :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.card_image_le
          _ = ∑ x ∈ S_U, ∑ _y ∈ S_U.erase x, 2 := by
              refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
              rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hU4]
          _ = ∑ x ∈ S_U, 3 * 2 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, hU4]
          _ = 24 := by rw [Finset.sum_const, smul_eq_mul, hU4]
      calc
        badTriples.card ≤ (rejFlats.biUnion distTriples).card := Finset.card_le_card hsub
        _ ≤ ∑ U ∈ rejFlats, (distTriples U).card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ rejFlats, 24 := Finset.sum_le_sum fun U _ ↦ hU_card U
        _ = 24 * rejFlats.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hden_le : 24 * (Fintype.card (AffineSubspaceK (ZMod 2) n 2) : ℝ) ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [card_affineSubspaceK n 2 hn, hcard2, qBinom_of_le hn]
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      norm_num
      have hpow : (2 : ℝ) ^ (n - 2) * 4 = (2 : ℝ) ^ n := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hn]
      have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      have hcalc : 24 * ((2 : ℝ) ^ (n - 2) *
          (((2 : ℝ) ^ n - 1) / 3 * (((2 : ℝ) ^ n - 2) / 2))) =
          (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2) := by
        calc
          24 * ((2 : ℝ) ^ (n - 2) * (((2 : ℝ) ^ n - 1) / 3 * (((2 : ℝ) ^ n - 2) / 2)))
            = ((2 : ℝ) ^ (n - 2) * 4) * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2) := by ring
          _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2) := by rw [hpow]
      rw [hcalc]
      nlinarith
    have haff_pos : (0 : ℝ) < (Fintype.card (AffineSubspaceK (ZMod 2) n 2) : ℝ) := by
      rw [card_affineSubspaceK n 2 hn]
      exact mul_pos (card_field_pow_pos (ZMod 2) _) (qBinom_pos (card_field_ge_two (ZMod 2)) hn)
    have hden3_pos : (0 : ℝ) < (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by positivity
    have hbad_leR : (badTriples.card : ℝ) ≤ 24 * (rejFlats.card : ℝ) := by exact_mod_cast hbad_le
    have hgoal : (badTriples.card : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n) ≤
        (rejFlats.card : ℝ) / (Fintype.card (AffineSubspaceK (ZMod 2) n 2) : ℝ) := by
      rw [div_le_div_iff₀ hden3_pos haff_pos]
      calc
        (badTriples.card : ℝ) * (Fintype.card (AffineSubspaceK (ZMod 2) n 2) : ℝ)
          ≤ (24 * (rejFlats.card : ℝ)) * (Fintype.card (AffineSubspaceK (ZMod 2) n 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hbad_leR haff_pos.le
        _ = (rejFlats.card : ℝ) * (24 * (Fintype.card (AffineSubspaceK (ZMod 2) n 2) : ℝ)) := by
            ring
        _ ≤ (rejFlats.card : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
    convert hgoal using 2
    congr 2
    ext U
    simp [rejFlats]

/-- **Unconditional Binary Degree-1 Local Testability (Linear 3-Space Test)**:
For every `n ≥ 3`, `rmCode (ZMod 2) 1 n` is locally testable via the linear 3-space test
(`testingDim (ZMod 2) 1 = 3`) with optimal soundness constant `cKM = 3`. -/
theorem rm_binary_deg_one_subspace_test {n : ℕ} (hn : 3 ≤ n) :
    IsLocallyTestableViaSubspaceTest (rmCode (ZMod 2) 1 n) (testingDim (ZMod 2) 1)
      (fun ε ↦ (Fintype.card (ZMod 2) : ℝ) ^ (-(3 : ℝ)) *
        min 1 ((Fintype.card (ZMod 2) : ℝ) ^ testingDim (ZMod 2) 1 * ε)) :=
  rm_local_testability_of_flat_test (by rw [testingDim_zmod2_one]; omega)
    (rm_binary_deg_one_flat_test (by omega))

end BinaryDegOneWitness

end Papers.arxiv_2605_22813
