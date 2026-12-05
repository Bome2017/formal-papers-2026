module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarik Anowar, Ripan Saha, Sayan Thokdar,
   "Nilpotency and Engel-Type Theorems for Lie Affgebras", arXiv:2608.15190,
   https://arxiv.org/abs/2608.15190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15190.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import Mathlib.Algebra.Lie.Nilpotent

import Mathlib.Tactic.Abel

/-!
# Affine Nilpotency, Affine Map Nilpotency, Examples, and the Affine Adjoint Map

Formalization of Section 6 of T. Anowar, R. Saha, and S. Thokdar, *Affine Nilpotency and
Engel's Theorem for Lie Affgebras* (`arXiv:2608.15190`):

1. **Affine nilpotency implies tangent Lie algebra nilpotency**
   (`lowerCentralSeries_eq_bot_of_isAffinelyNilpotentAt`,
   `tangentFibre_isNilpotent_of_isAffinelyNilpotent`): if `P` is affinely nilpotent of index
   `n : ℕ`, then for every basepoint `o : P`, the `n`-th term of the lower central series of
   `Affgebra.TangentFibre K P o` vanishes, so every tangent Lie algebra is nilpotent.
2. **Converse for `a(g; 0, 0, s)` with `ad_s = 0` and center remarks**
   (`model_zero_zero_lowerAffineSeries_eq`, `model_zero_zero_isAffinelyNilpotentAt_iff`,
   `model_zero_zero_isAffinelyNilpotent_iff`, `absorbingSet_subset_centerSubspace`,
   `centerSubspace_nonempty_of_isAffinelyNilpotent`, `ideaf_inter_centerSubspace_nonempty`).
3. **Nilpotency of affine endomorphisms** (`isAffinelyMapNilpotentAt_iff_linear_pow_eq_zero`,
   `isAffinelyMapNilpotent_iff_isNilpotent_linear`): an affine map `f : P →ᵃ[K] P` is affinely
   nilpotent of index `n` iff `f.linear ^ n = 0`.
4. **Illustrative examples** (abelian models `a(g; 0, 0, s)` of index `1` and the 3-dimensional
   Heisenberg model `a(heisenberg K; 0, 0, s)` of exact index `2`).
5. **Affine adjoint map** (`model_affAd_apply_linear`, `model_affAd_apply_ofVal_zero`,
   `model_affAd_apply_ofVal`, `affAd_map_vsub_vadd`, `affAd_map_lineMap`, `affAd_map_br`,
   `affAd_map_haction`).

All declarations rely only on standard Lean axioms.

## Source correspondence

`Affine_version_of_Engel_theorem_14-08-26.tex`:
- Section 6:
  `lowerCentralSeries_map_toVectorLinearEquiv_le_direction`,
  `lowerCentralSeries_eq_bot_of_isAffinelyNilpotentAt`,
  `tangentFibre_isNilpotent_of_isAffinelyNilpotent`.
- Section 6 (converse theorem for `(T_o a, 0, 0; s)` with `ad_s = 0`):
  `zero_zero_isGenDerivPair`, `model_zero_zero_absorbingSet`,
  `model_zero_zero_lowerAffineSeries_eq`, `model_zero_zero_isAffinelyNilpotentAt_iff`,
  `model_zero_zero_isAffinelyNilpotent_iff`.
- Section 6 (Remark (i)–(iii)): `absorbingSet_subset_centerSubspace`,
  `absorbingSet_nonempty_of_isAffinelyNilpotent`,
  `centerSubspace_nonempty_of_isAffinelyNilpotent`, `ideaf_inter_centerSubspace_nonempty`.
- Section 6: `affineMap_iterate_vsub`,
  `isAffinelyMapNilpotentAt_iff_linear_pow_eq_zero`,
  `isAffinelyMapNilpotent_iff_isNilpotent_linear`.
- Section 6.1 (Abelian and Heisenberg `\label{oneside}` examples):
  `abelian_zero_zero_isAbelian`, `abelian_zero_zero_lowerAffineSeries_one`,
  `abelian_zero_zero_isAffinelyNilpotentAt_one`,
  `abelian_zero_zero_not_isAffinelyNilpotentAt_zero`, `abelian_zero_zero_isAffinelyNilpotent`,
  `heisenberg_zero_zero_lowerAffineSeries_two`, `heisenberg_zero_zero_isAffinelyNilpotentAt_two`,
  `heisenberg_zero_zero_not_isAffinelyNilpotentAt_one`,
  `heisenberg_zero_zero_isAffinelyNilpotent`.
- Section 6.2 (model formula and Proposition on `ad^{aff}`): `model_affAd_apply_linear`,
  `model_affAd_apply_ofVal_zero`, `model_affAd_apply_ofVal`, `affAd_map_vsub_vadd`,
  `affAd_map_lineMap`, `affAd_map_br`, `affAd_map_haction`.
-/

public section

namespace Papers.arxiv_2608_15190

open LieAlgebra
open scoped Affine

/-! ### Section 1: Affine Nilpotency Implies Tangent Lie Algebra Nilpotency -/

section AffgebraToTangent

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- For every basepoint `o : P` and every `m : ℕ`, the image of the `m`-th lower central series
term of the tangent Lie algebra `TangentFibre K P o` under `toVectorLinearEquiv o` is contained in
the direction of the `m`-th term of the lower affine central series `lowerAffineSeries K P m`. -/
theorem lowerCentralSeries_map_toVectorLinearEquiv_le_direction (o : P) (m : ℕ) :
    Submodule.map (Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o).toLinearMap
        (LieModule.lowerCentralSeries K (Affgebra.TangentFibre K P o)
          (Affgebra.TangentFibre K P o) m).toSubmodule ≤
      (lowerAffineSeries K P m).direction := by
  induction m with
  | zero =>
    rw [lowerAffineSeries_zero, AffineSubspace.direction_top]
    exact le_top
  | succ m ih =>
    rw [Submodule.map_le_iff_le_comap, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨a, _, b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
    have hv : Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o b ∈
        (lowerAffineSeries K P m).direction :=
      ih ⟨b, hb, rfl⟩
    obtain ⟨p₀, hp₀⟩ := lowerAffineSeries_nonempty K (P := P) m
    let v : V := Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o b
    let p₁ : P := v +ᵥ p₀
    have hp₁ : p₁ ∈ lowerAffineSeries K P m :=
      AffineSubspace.vadd_mem_of_mem_direction hv hp₀
    have hv_eq : Affgebra.ofTangent (K := K) o b -ᵥ o = p₁ -ᵥ p₀ := by
      simp [p₁, v]
    have hstep : ∀ c : P,
        Affgebra.ibracket (K := K) c (Affgebra.ofTangent (K := K) o b) -ᵥ
            Affgebra.ibracket (K := K) c o ∈
          (lowerAffineSeries K P (m + 1)).direction := fun c ↦ by
      have heq :
          Affgebra.ibracket (K := K) c (Affgebra.ofTangent (K := K) o b) -ᵥ
              Affgebra.ibracket (K := K) c o =
            Affgebra.ibracket (K := K) c p₁ -ᵥ Affgebra.ibracket (K := K) c p₀ := by
        calc Affgebra.ibracket (K := K) c (Affgebra.ofTangent (K := K) o b) -ᵥ
                Affgebra.ibracket (K := K) c o
          _ = (Affgebra.ibracketRight (K := K) c).linear
                (Affgebra.ofTangent (K := K) o b -ᵥ o) := by
              rw [AffineMap.linear_apply_vsub, Affgebra.ibracketRight_apply,
                Affgebra.ibracketRight_apply]
          _ = (Affgebra.ibracketRight (K := K) c).linear (p₁ -ᵥ p₀) := by rw [hv_eq]
          _ = Affgebra.ibracket (K := K) c p₁ -ᵥ Affgebra.ibracket (K := K) c p₀ := by
              rw [AffineMap.linear_apply_vsub, Affgebra.ibracketRight_apply,
                Affgebra.ibracketRight_apply]
      rw [heq]
      exact AffineSubspace.vsub_mem_direction
        (ibracket_mem_lowerAffineSeries_succ K c hp₁)
        (ibracket_mem_lowerAffineSeries_succ K c hp₀)
    rw [Affgebra.TangentFibre.toVectorLinearEquiv_lie]
    exact Submodule.sub_mem _ (hstep (Affgebra.ofTangent (K := K) o a)) (hstep o)

/-- If a Lie affgebra `P` is affinely nilpotent of index `n`, then for every basepoint `o : P`,
the `n`-th term of the lower central series of the tangent Lie algebra `TangentFibre K P o`
is `⊥`. -/
theorem lowerCentralSeries_eq_bot_of_isAffinelyNilpotentAt {n : ℕ}
    (h : IsAffinelyNilpotentAt K P n) (o : P) :
    LieModule.lowerCentralSeries K (Affgebra.TangentFibre K P o)
        (Affgebra.TangentFibre K P o) n = ⊥ := by
  have hcoe : (lowerAffineSeries K P n : Set P) = absorbingSet K (P := P) :=
    (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mp h
  have hsub : (lowerAffineSeries K P n : Set P).Subsingleton := by
    rw [hcoe]
    exact absorbingSet_subsingleton K
  have hdir : (lowerAffineSeries K P n).direction = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨p, hp⟩ := lowerAffineSeries_nonempty K (P := P) n
    have hvp : v +ᵥ p ∈ lowerAffineSeries K P n :=
      AffineSubspace.vadd_mem_of_mem_direction hv hp
    have heq : v +ᵥ p = p := hsub hvp hp
    simpa only [vadd_vsub, vsub_self] using congrArg (· -ᵥ p) heq
  have hle := lowerCentralSeries_map_toVectorLinearEquiv_le_direction K o n
  rw [hdir, le_bot_iff] at hle
  rw [eq_bot_iff]
  intro x hx
  have hx0 : Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o x ∈ (⊥ : Submodule K V) := by
    rw [← hle]
    exact ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot] at hx0
  exact (Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o).injective
    (hx0.trans (map_zero _).symm)

/-- If a Lie affgebra `P` is affinely nilpotent, then its tangent Lie algebra at every basepoint
`o : P` is nilpotent. -/
theorem tangentFibre_isNilpotent_of_isAffinelyNilpotent (h : IsAffinelyNilpotent K P) (o : P) :
    LieRing.IsNilpotent (Affgebra.TangentFibre K P o) := by
  obtain ⟨n, hn⟩ := (isAffinelyNilpotent_def K).mp h
  exact (LieModule.isNilpotent_iff (R := K) (Affgebra.TangentFibre K P o)
    (Affgebra.TangentFibre K P o)).mpr
      ⟨n, lowerCentralSeries_eq_bot_of_isAffinelyNilpotentAt K hn o⟩

end AffgebraToTangent

/-! ### Section 2: Converse for `a(g; 0, 0, s)` with `ad_s = 0` and Center Remarks -/

section ModelZeroZero

variable (K : Type*) {g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

/-- The zero pair `(0, 0)` is a generalized derivation pair on any Lie algebra `g`. -/
theorem zero_zero_isGenDerivPair :
    Affgebra.IsGenDerivPair K (0 : g →ₗ[K] g) (0 : g →ₗ[K] g) := by
  rw [Affgebra.isGenDerivPair_iff]
  intro a b
  simp

/-- In `Model K g 0 0 _ s` with `ad_s = 0`, the absorbing set is the singleton `{ofVal s}`. -/
theorem model_zero_zero_absorbingSet {s : g} (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    absorbingSet K (P := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) =
      {Affgebra.Model.ofVal s} := by
  have hs_mem :
      (Affgebra.Model.ofVal s : Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) ∈
        absorbingSet K := by
    rw [mem_absorbingSet_iff]
    intro a
    constructor
    · apply Affgebra.Model.ext
      have h1 := Affgebra.Model.ibracket_apply (K := K) (κ := 0) (lam := 0)
        (hpair := zero_zero_isGenDerivPair K) (s := s) s (Affgebra.Model.val a)
      rw [Affgebra.Model.ofVal_val] at h1
      rw [h1, Affgebra.Model.val_ofVal]
      have hskew : ⁅s, Affgebra.Model.val a⁆ = 0 := by
        rw [← lie_skew, hs, neg_zero]
      simp [hskew]
    · apply Affgebra.Model.ext
      have h1 := Affgebra.Model.ibracket_apply (K := K) (κ := 0) (lam := 0)
        (hpair := zero_zero_isGenDerivPair K) (s := s) (Affgebra.Model.val a) s
      rw [Affgebra.Model.ofVal_val] at h1
      rw [h1, Affgebra.Model.val_ofVal]
      simp [hs]
  ext p
  exact ⟨fun hp ↦ absorbingSet_subsingleton K hp hs_mem, fun hp ↦ hp ▸ hs_mem⟩

/-- In `Model K g 0 0 _ s` with `ad_s = 0`, the `m`-th term of the lower affine central series is
the translate by `ofVal s` of the `m`-th term of the lower central series of `g`. -/
theorem model_zero_zero_lowerAffineSeries_eq {s : g} (hs : ∀ x : g, ⁅x, s⁆ = 0) (m : ℕ) :
    lowerAffineSeries K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) m =
      AffineSubspace.mk' (Affgebra.Model.ofVal s)
        (LieModule.lowerCentralSeries K g g m).toSubmodule := by
  induction m with
  | zero =>
    rw [lowerAffineSeries_zero, LieModule.lowerCentralSeries_zero]
    exact AffineSubspace.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  | succ m ih =>
    let M := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s
    let S : Set M :=
      {y : M | ∃ a : M, ∃ b ∈ lowerAffineSeries K M m, y = Affgebra.ibracket (K := K) a b}
    have hs_mem_m : (Affgebra.Model.ofVal s : M) ∈ lowerAffineSeries K M m := by
      rw [ih, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, sub_self]
      exact Submodule.zero_mem _
    have hs_mem_S : (Affgebra.Model.ofVal s : M) ∈ S := by
      refine ⟨Affgebra.Model.ofVal 0, Affgebra.Model.ofVal s, hs_mem_m, ?_⟩
      apply Affgebra.Model.ext
      rw [Affgebra.Model.ibracket_apply, Affgebra.Model.val_ofVal]
      simp
    have hs_mem_succ : (Affgebra.Model.ofVal s : M) ∈ lowerAffineSeries K M (m + 1) := by
      rw [lowerAffineSeries_succ]
      exact subset_affineSpan K S hs_mem_S
    apply le_antisymm
    · rw [lowerAffineSeries_succ, affineSpan_le]
      rintro y ⟨a, b, hb, rfl⟩
      rw [ih, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal] at hb
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq,
        Affgebra.Model.val_ofVal]
      have hbr : Affgebra.Model.val (Affgebra.ibracket (K := K) a b) - s =
          ⁅Affgebra.Model.val a, Affgebra.Model.val b - s⁆ := by
        have h1 := Affgebra.Model.ibracket_apply (K := K) (κ := 0) (lam := 0)
          (hpair := zero_zero_isGenDerivPair K) (s := s) (Affgebra.Model.val a)
          (Affgebra.Model.val b)
        rw [Affgebra.Model.ofVal_val, Affgebra.Model.ofVal_val] at h1
        rw [h1]
        simp only [LinearMap.zero_apply, add_zero, add_sub_cancel_right, lie_sub, hs, sub_zero]
      rw [hbr, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (by trivial : Affgebra.Model.val a ∈ (⊤ : LieIdeal K g)) hb
    · intro p hp
      rw [AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal] at hp
      have hdir : (LieModule.lowerCentralSeries K g g (m + 1)).toSubmodule ≤
          (lowerAffineSeries K M (m + 1)).direction := by
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
          Submodule.span_le]
        rintro _ ⟨x, _, v, hv, rfl⟩
        have hb : (Affgebra.Model.ofVal (v + s) : M) ∈ lowerAffineSeries K M m := by
          rw [ih, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
            Affgebra.Model.val_ofVal, add_sub_cancel_right]
          exact hv
        have hmem :
            Affgebra.ibracket (K := K) (Affgebra.Model.ofVal x : M)
                (Affgebra.Model.ofVal (v + s)) ∈
              lowerAffineSeries K M (m + 1) :=
          ibracket_mem_lowerAffineSeries_succ K (Affgebra.Model.ofVal x) hb
        have hsub := AffineSubspace.vsub_mem_direction hmem hs_mem_succ
        have heq :
            Affgebra.ibracket (K := K) (Affgebra.Model.ofVal x : M)
                (Affgebra.Model.ofVal (v + s)) -ᵥ
              (Affgebra.Model.ofVal s : M) = ⁅x, v⁆ := by
          rw [Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply, Affgebra.Model.val_ofVal]
          simp only [LinearMap.zero_apply, add_zero, add_sub_cancel_right, lie_add, hs]
        rw [heq] at hsub
        exact hsub
      have hp_eq : p = (Affgebra.Model.val p - s) +ᵥ (Affgebra.Model.ofVal s : M) := by
        apply Affgebra.Model.ext
        rw [Affgebra.Model.val_vadd, Affgebra.Model.val_ofVal, sub_add_cancel]
      rw [hp_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction (hdir hp) hs_mem_succ

/-- In `Model K g 0 0 _ s` with `ad_s = 0`, affine nilpotency of index `n` is equivalent to
vanishing of the `n`-th term of the lower central series of `g`. -/
theorem model_zero_zero_isAffinelyNilpotentAt_iff {s : g} (hs : ∀ x : g, ⁅x, s⁆ = 0) (n : ℕ) :
    IsAffinelyNilpotentAt K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) n ↔
      LieModule.lowerCentralSeries K g g n = ⊥ := by
  let M := Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s
  rw [isAffinelyNilpotentAt_iff_coe_eq_absorbingSet, model_zero_zero_lowerAffineSeries_eq K hs n,
    model_zero_zero_absorbingSet K hs]
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hv
    have hmem : (Affgebra.Model.ofVal (v + s) : M) ∈
        ((AffineSubspace.mk' (Affgebra.Model.ofVal s : M)
          (LieModule.lowerCentralSeries K g g n).toSubmodule : AffineSubspace K M) : Set M) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq,
        Affgebra.Model.val_ofVal, Affgebra.Model.val_ofVal, add_sub_cancel_right]
      exact hv
    rw [h, Set.mem_singleton_iff] at hmem
    have hv0 : v + s = s := by
      simpa only [Affgebra.Model.val_ofVal] using congrArg Affgebra.Model.val hmem
    have : v = 0 := by simpa using congrArg (· - s) hv0
    rw [this]
    exact LieSubmodule.zero_mem _
  · intro h
    ext p
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal,
      h, LieSubmodule.bot_toSubmodule, Submodule.mem_bot, sub_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ Affgebra.Model.ext (hp.trans (Affgebra.Model.val_ofVal s).symm),
      fun hp ↦ (congrArg Affgebra.Model.val hp).trans (Affgebra.Model.val_ofVal s)⟩

/-- In `Model K g 0 0 _ s` with `ad_s = 0`, the model Lie affgebra is affinely nilpotent if and
only if the underlying Lie algebra `g` is nilpotent. -/
theorem model_zero_zero_isAffinelyNilpotent_iff {s : g} (hs : ∀ x : g, ⁅x, s⁆ = 0) :
    IsAffinelyNilpotent K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) ↔
      LieRing.IsNilpotent g := by
  rw [isAffinelyNilpotent_def]
  change (∃ n, IsAffinelyNilpotentAt K _ n) ↔ LieModule.IsNilpotent g g
  rw [LieModule.isNilpotent_iff (R := K)]
  exact exists_congr fun n ↦ model_zero_zero_isAffinelyNilpotentAt_iff K hs n

end ModelZeroZero

section CenterRemarks

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- Every element of the absorbing set belongs to the center `centerSubspace K P`. -/
theorem absorbingSet_subset_centerSubspace :
    absorbingSet K (P := P) ⊆ (centerSubspace K (P := P) : Set P) := by
  intro x hx
  rw [mem_absorbingSet_iff] at hx
  rw [SetLike.mem_coe, mem_centerSubspace_iff]
  intro a
  exact (hx a).2.trans (hx a).1.symm

/-- The absorbing set of an affinely nilpotent Lie affgebra is nonempty. -/
theorem absorbingSet_nonempty_of_isAffinelyNilpotent (h : IsAffinelyNilpotent K P) :
    (absorbingSet K (P := P)).Nonempty := by
  obtain ⟨n, hn⟩ := (isAffinelyNilpotent_def K).mp h
  rw [← (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mp hn]
  exact lowerAffineSeries_nonempty K n

/-- The center of an affinely nilpotent Lie affgebra is nonempty. -/
theorem centerSubspace_nonempty_of_isAffinelyNilpotent (h : IsAffinelyNilpotent K P) :
    (centerSubspace K (P := P) : Set P).Nonempty :=
  (absorbingSet_nonempty_of_isAffinelyNilpotent K h).mono (absorbingSet_subset_centerSubspace K)

/-- Every nonempty ideaf of an affinely nilpotent Lie affgebra intersects the center nontrivially
(in fact contains the unique absorbing element). -/
theorem ideaf_inter_centerSubspace_nonempty (h : IsAffinelyNilpotent K P)
    {I : AffineSubspace K P} (hI : IsIdeaf K I) (hne : (I : Set P).Nonempty) :
    ((I ⊓ centerSubspace K (P := P) : AffineSubspace K P) : Set P).Nonempty := by
  obtain ⟨e, he⟩ := absorbingSet_nonempty_of_isAffinelyNilpotent K h
  obtain ⟨b, hb⟩ := hne
  have heI : e ∈ I := by
    have hL : IsLeftIdeaf K I := ((isIdeaf_iff_left_right K).mp hI).1
    have heb : Affgebra.ibracket (K := K) e b ∈ I := (isLeftIdeaf_iff K).mp hL e b hb
    have heb_eq : Affgebra.ibracket (K := K) e b = e := ((mem_absorbingSet_iff K).mp he b).1
    rwa [heb_eq] at heb
  have heZ : e ∈ centerSubspace K (P := P) := absorbingSet_subset_centerSubspace K he
  exact ⟨e, heI, heZ⟩

end CenterRemarks

/-! ### Section 3: Affine Map Nilpotency -/

section AffineMapNilpotency

variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]

/-- The `m`-th iterate of an affine endomorphism satisfies
`f^[m] x -ᵥ f^[m] y = (f.linear ^ m) (x -ᵥ y)`. -/
theorem affineMap_iterate_vsub (f : P →ᵃ[K] P) (m : ℕ) (x y : P) :
    f^[m] x -ᵥ f^[m] y = (f.linear ^ m) (x -ᵥ y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← AffineMap.linear_apply_vsub,
      ih, pow_succ', mul_apply_eq_comp]

/-- An affine endomorphism `f : P →ᵃ[K] P` is affinely nilpotent of index `n` if and only if
`f.linear ^ n = 0`. -/
theorem isAffinelyMapNilpotentAt_iff_linear_pow_eq_zero (f : P →ᵃ[K] P) (n : ℕ) :
    IsAffinelyMapNilpotentAt f n ↔ f.linear ^ n = 0 := by
  rw [isAffinelyMapNilpotentAt_def]
  constructor
  · rintro ⟨c, hc⟩
    let o : P := Classical.arbitrary P
    ext v
    have h1 : f^[n] (v +ᵥ o) = c := by simpa only [add_zero] using hc 0 (v +ᵥ o)
    have h2 : f^[n] o = c := by simpa only [add_zero] using hc 0 o
    have hsub := affineMap_iterate_vsub f n (v +ᵥ o) o
    rw [h1, h2, vsub_self, vadd_vsub] at hsub
    exact hsub.symm
  · intro hf
    let o : P := Classical.arbitrary P
    refine ⟨f^[n] o, fun k x ↦ ?_⟩
    rw [Function.iterate_add_apply, ← vsub_eq_zero_iff_eq, affineMap_iterate_vsub, hf,
      LinearMap.zero_apply]

/-- An affine endomorphism `f : P →ᵃ[K] P` is affinely nilpotent if and only if its linear part
`f.linear` is nilpotent. -/
theorem isAffinelyMapNilpotent_iff_isNilpotent_linear (f : P →ᵃ[K] P) :
    IsAffinelyMapNilpotent f ↔ IsNilpotent f.linear := by
  rw [isAffinelyMapNilpotent_def, IsNilpotent]
  exact exists_congr fun n ↦ isAffinelyMapNilpotentAt_iff_linear_pow_eq_zero f n

end AffineMapNilpotency

/-! ### Section 4: Illustrative Examples (Abelian and Heisenberg Lie Affgebras) -/

section Examples

section AbelianExample

variable (K : Type*) {g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] [IsLieAbelian g]

/-- On an abelian Lie algebra `g`, the model `Model K g 0 0 _ s` is an abelian Lie affgebra. -/
theorem abelian_zero_zero_isAbelian (s : g) :
    IsAbelian K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) := by
  rw [isAbelian_iff]
  intro a b
  apply Affgebra.Model.ext
  have hab := Affgebra.Model.ibracket_apply (K := K) (κ := 0) (lam := 0)
    (hpair := zero_zero_isGenDerivPair K) (s := s) (Affgebra.Model.val a) (Affgebra.Model.val b)
  have hba := Affgebra.Model.ibracket_apply (K := K) (κ := 0) (lam := 0)
    (hpair := zero_zero_isGenDerivPair K) (s := s) (Affgebra.Model.val b) (Affgebra.Model.val a)
  rw [Affgebra.Model.ofVal_val, Affgebra.Model.ofVal_val] at hab hba
  rw [hab, hba]
  simp [LieModule.IsTrivial.trivial]

/-- On an abelian Lie algebra `g`, the first term of the lower affine central series of
`Model K g 0 0 _ s` collapses to the singleton `{ofVal s}`. -/
theorem abelian_zero_zero_lowerAffineSeries_one (s : g) :
    lowerAffineSeries K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) 1 =
      AffineSubspace.mk' (Affgebra.Model.ofVal s) ⊥ := by
  have hs : ∀ x : g, ⁅x, s⁆ = 0 := fun x ↦ LieModule.IsTrivial.trivial x s
  have h1 : LieModule.lowerCentralSeries K g g 1 = ⊥ :=
    (LieModule.trivial_iff_lower_central_eq_bot K g g).mp inferInstance
  rw [model_zero_zero_lowerAffineSeries_eq K hs 1, h1, LieSubmodule.bot_toSubmodule]

/-- On an abelian Lie algebra `g`, `Model K g 0 0 _ s` is affinely nilpotent of index `1`. -/
theorem abelian_zero_zero_isAffinelyNilpotentAt_one (s : g) :
    IsAffinelyNilpotentAt K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) 1 := by
  have hs : ∀ x : g, ⁅x, s⁆ = 0 := fun x ↦ LieModule.IsTrivial.trivial x s
  rw [model_zero_zero_isAffinelyNilpotentAt_iff K hs 1]
  exact (LieModule.trivial_iff_lower_central_eq_bot K g g).mp inferInstance

/-- When `g` is nontrivial and abelian, `Model K g 0 0 _ s` is not affinely nilpotent of index
`0`. -/
theorem abelian_zero_zero_not_isAffinelyNilpotentAt_zero [Nontrivial g] (s : g) :
    ¬ IsAffinelyNilpotentAt K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) 0 := by
  have hs : ∀ x : g, ⁅x, s⁆ = 0 := fun x ↦ LieModule.IsTrivial.trivial x s
  rw [model_zero_zero_isAffinelyNilpotentAt_iff K hs 0, LieModule.lowerCentralSeries_zero]
  intro htop
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  have hmem : x ∈ (⊥ : LieSubmodule K g g) := htop ▸ trivial
  exact hx (by simpa using hmem)

/-- On an abelian Lie algebra `g`, `Model K g 0 0 _ s` is affinely nilpotent. -/
theorem abelian_zero_zero_isAffinelyNilpotent (s : g) :
    IsAffinelyNilpotent K (Affgebra.Model K g 0 0 (zero_zero_isGenDerivPair K) s) :=
  (isAffinelyNilpotent_def K).mpr ⟨1, abelian_zero_zero_isAffinelyNilpotentAt_one K s⟩

end AbelianExample

section HeisenbergExample

variable (K : Type*) [CommRing K]

/-- In the 3-dimensional Heisenberg Lie affgebra `Model K (TauCeti.heisenberg K) 0 0 _ s` with
`ad_s = 0`, the second term of the lower affine central series equals `{ofVal s}`. -/
theorem heisenberg_zero_zero_lowerAffineSeries_two {s : TauCeti.heisenberg K}
    (hs : ∀ x : TauCeti.heisenberg K, ⁅x, s⁆ = 0) :
    lowerAffineSeries K
        (Affgebra.Model K (TauCeti.heisenberg K) 0 0 (zero_zero_isGenDerivPair K) s) 2 =
      AffineSubspace.mk' (Affgebra.Model.ofVal s) ⊥ := by
  rw [model_zero_zero_lowerAffineSeries_eq K hs 2, TauCeti.lowerCentralSeries_heisenberg_two K,
    LieSubmodule.bot_toSubmodule]

/-- The 3-dimensional Heisenberg Lie affgebra `Model K (TauCeti.heisenberg K) 0 0 _ s` with
`ad_s = 0` is affinely nilpotent of index `2`. -/
theorem heisenberg_zero_zero_isAffinelyNilpotentAt_two {s : TauCeti.heisenberg K}
    (hs : ∀ x : TauCeti.heisenberg K, ⁅x, s⁆ = 0) :
    IsAffinelyNilpotentAt K
      (Affgebra.Model K (TauCeti.heisenberg K) 0 0 (zero_zero_isGenDerivPair K) s) 2 := by
  rw [model_zero_zero_isAffinelyNilpotentAt_iff K hs 2]
  exact TauCeti.lowerCentralSeries_heisenberg_two K

/-- Over any nontrivial commutative ring `K`, the Heisenberg Lie affgebra
`Model K (TauCeti.heisenberg K) 0 0 _ s` with `ad_s = 0` is not affinely nilpotent of index `1`,
showing that the nilpotency index `2` is exact. -/
theorem heisenberg_zero_zero_not_isAffinelyNilpotentAt_one [Nontrivial K]
    {s : TauCeti.heisenberg K} (hs : ∀ x : TauCeti.heisenberg K, ⁅x, s⁆ = 0) :
    ¬ IsAffinelyNilpotentAt K
        (Affgebra.Model K (TauCeti.heisenberg K) 0 0 (zero_zero_isGenDerivPair K) s) 1 := by
  rw [model_zero_zero_isAffinelyNilpotentAt_iff K hs 1]
  intro hbot
  have htriv : LieModule.IsTrivial (TauCeti.heisenberg K) (TauCeti.heisenberg K) :=
    (LieModule.trivial_iff_lower_central_eq_bot K (TauCeti.heisenberg K)
      (TauCeti.heisenberg K)).mpr hbot
  exact TauCeti.not_isLieAbelian_heisenberg K htriv

/-- The 3-dimensional Heisenberg Lie affgebra `Model K (TauCeti.heisenberg K) 0 0 _ s` with
`ad_s = 0` is affinely nilpotent. -/
theorem heisenberg_zero_zero_isAffinelyNilpotent {s : TauCeti.heisenberg K}
    (hs : ∀ x : TauCeti.heisenberg K, ⁅x, s⁆ = 0) :
    IsAffinelyNilpotent K
      (Affgebra.Model K (TauCeti.heisenberg K) 0 0 (zero_zero_isGenDerivPair K) s) :=
  (isAffinelyNilpotent_def K).mpr ⟨2, heisenberg_zero_zero_isAffinelyNilpotentAt_two K hs⟩

end HeisenbergExample

end Examples

/-! ### Section 5: Affine Adjoint Map -/

section AffineAdjoint

section ModelFormula

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] {κ lam : g →ₗ[K] g}
  {hpair : Affgebra.IsGenDerivPair K κ lam} {s : g}

/-- The linear part of the left affine adjoint map `affAd` at `ofVal a` in the model Lie affgebra
`a(g; κ, lam, s)` equals `ad a + lam`. -/
theorem model_affAd_apply_linear (a : g) :
    (affAd K (Affgebra.Model K g κ lam hpair s) (Affgebra.Model.ofVal a)).linear =
      (LieAlgebra.ad K g a : g →ₗ[K] g) + lam := by
  ext v
  let M := Affgebra.Model K g κ lam hpair s
  have hsub :=
    (affAd K M (Affgebra.Model.ofVal a)).linear_apply_vsub (Affgebra.Model.ofVal v)
      (Affgebra.Model.ofVal 0)
  rw [Affgebra.Model.vsub_eq, Affgebra.Model.val_ofVal, Affgebra.Model.val_ofVal, sub_zero,
    affAd_apply_apply, affAd_apply_apply, Affgebra.Model.vsub_eq, Affgebra.Model.ibracket_apply,
    Affgebra.Model.ibracket_apply] at hsub
  rw [hsub]
  simp only [LinearMap.add_apply, LieAlgebra.ad_apply, lie_zero, zero_sub, map_sub, map_neg,
    zero_add]
  abel

/-- The constant term of `affAd` at `ofVal a` in `a(g; κ, lam, s)` evaluated at `ofVal 0` equals
`(κ - lam) a + s`. -/
theorem model_affAd_apply_ofVal_zero (a : g) :
    Affgebra.Model.val
        (affAd K (Affgebra.Model K g κ lam hpair s) (Affgebra.Model.ofVal a)
          (Affgebra.Model.ofVal 0)) =
      (κ - lam) a + s := by
  rw [affAd_apply_apply, Affgebra.Model.ibracket_apply]
  simp only [lie_zero, zero_add, zero_sub, map_neg, LinearMap.sub_apply]
  abel

/-- Explicit decomposition of `affAd` on `Model K g κ lam hpair s` into linear part `ad a + lam`
plus constant `(κ - lam) a + s`. -/
theorem model_affAd_apply_ofVal (a b : g) :
    Affgebra.Model.val
        (affAd K (Affgebra.Model K g κ lam hpair s) (Affgebra.Model.ofVal a)
          (Affgebra.Model.ofVal b)) =
      ((LieAlgebra.ad K g a : g →ₗ[K] g) + lam) b + ((κ - lam) a + s) := by
  rw [affAd_apply_apply, Affgebra.Model.ibracket_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LieAlgebra.ad_apply, map_sub]
  abel

end ModelFormula

section AffinePreservation

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- The left affine adjoint map preserves the ternary affine combination `(a -ᵥ b) +ᵥ c`. -/
theorem affAd_map_vsub_vadd (a b c : P) :
    affAd K P ((a -ᵥ b) +ᵥ c) =
      AffineMap.ternarComb (affAd K P a) (affAd K P b) (affAd K P c) := by
  rw [(affAd K P).map_vadd, AffineMap.linear_apply_vsub, AffineMap.ternarComb_def]

/-- The left affine adjoint map preserves `AffineMap.lineMap`. -/
theorem affAd_map_lineMap (α : K) (a b : P) :
    affAd K P (AffineMap.lineMap a b α) =
      AffineMap.lineMap (affAd K P a) (affAd K P b) α :=
  (affAd K P).apply_lineMap a b α

/-- The left affine adjoint map preserves the canonical heap ternary bracket
`Heap.AffineModule.ofAffineSpace`. -/
theorem affAd_map_br (a b c : P) :
    affAd K P (@Ternar.br P (Heap.AffineModule.ofAffineSpace K P).toTernar a b c) =
      @Ternar.br (P →ᵃ[K] P) (Heap.AffineModule.ofAffineSpace K (P →ᵃ[K] P)).toTernar
        (affAd K P a) (affAd K P b) (affAd K P c) := by
  rw [Heap.AffineModule.ofAffineSpace_br, Heap.AffineModule.ofAffineSpace_br,
    affAd_map_vsub_vadd, AffineMap.ternarComb_def]

/-- The left affine adjoint map preserves the canonical heap ternary scalar action
`Heap.AffineModule.ofAffineSpace`. -/
theorem affAd_map_haction (α : K) (a b : P) :
    affAd K P (@Heap.AffineModule.haction K _ P (Heap.AffineModule.ofAffineSpace K P) α a b) =
      @Heap.AffineModule.haction K _ (P →ᵃ[K] P)
        (Heap.AffineModule.ofAffineSpace K (P →ᵃ[K] P)) α (affAd K P a) (affAd K P b) := by
  rw [Heap.AffineModule.ofAffineSpace_haction, Heap.AffineModule.ofAffineSpace_haction,
    affAd_map_lineMap]

end AffinePreservation

end AffineAdjoint

end Papers.arxiv_2608_15190
