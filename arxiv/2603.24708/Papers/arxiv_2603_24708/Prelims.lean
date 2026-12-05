module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.Defs
public import PaperLib.GroupTheory.Perm.FirstReturn.Orbit
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Preliminaries: Canonical Cycles, Kempe Invariance, Return Maps, and the Odometer

This module formalizes the preliminary structural results from Section 2 of SangHyun Park's paper
*"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*
(`arXiv:2603.24708`), under standard Lean axioms:

1. **Canonical coloring cycle structure**: exact minimal period `m` at every vertex, orbit
   count `m ^ 2`, and even-`m` permutation sign `1` for every color of `canonicalColoring m`.
2. **Kempe swaps and the sign-product invariant**: validity of Kempe swaps (`kempeSwap`)
   supported on any cycle-union of `kempeMap C r s`, preservation of the product of signs across the
   three colors (`kempeSwap_sign_prod`), and the even-`m` parity obstruction against reaching a
   Hamilton decomposition from `canonicalColoring m` via `KempeReachable`.
3. **Plane invariance and plane swaps**: preservation of `layerS` under `kempeMap`, validity of
   full-plane Kempe swaps (`planeSwap`), and their membership in `KempeStep`.
4. **Return-map reduction and return-map validity**: the first-return permutation `returnPerm C c`
   on `P₀`, identification with `returnMap`, constant return time `m`, cycle-orbit bijection with
   `m`-fold length scaling, single-cycle equivalence (`returnMap_isSingleCycle_iff`), and the
   layerwise validity theorem (`layerMaps_bijective_of_returnMap_bijective`,
   `bijective_of_returnMap_bijective`).
5. **The two-dimensional odometer**: `m`-step carry formula `odometer_iterate_m` and the
   single-cycle property `odometer_isSingleCycle` for `1 ≤ m`.

## Main declarations

- `Papers.arxiv_2603_24708.canonicalColoring_minimalPeriod`, `canonicalColoring_orbitCount`,
  `canonicalColoring_sign`
- `Papers.arxiv_2603_24708.kempeSwap`, `kempeSwap_sign_prod`, `KempeStep`, `KempeReachable`,
  `kempeReachable_sign_prod`, `not_kempeReachable_hamiltonDecomp_of_even`
- `Papers.arxiv_2603_24708.layerS_kempeMap`, `isUnionOfCycles_plane`, `planeSwap`
- `Papers.arxiv_2603_24708.returnPerm`, `returnPerm_apply`, `firstReturnTime_coloring`,
  `return_orbit_equiv_and_card`, `returnMap_isSingleCycle_iff`, `layerPred`, `layerMap`,
  `layerMaps_bijective_of_returnMap_bijective`, `bijective_of_returnMap_bijective`,
  `bijective_of_returnMap_bijective_of_pos`
- `Papers.arxiv_2603_24708.odometer_iterate_m`, `odometer_isSingleCycle`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`
  (Section `\label{sec:prelim}`):
  - `\label{ex:canonical}`: `canonicalColoring_minimalPeriod`, `canonicalColoring_orbitCount`,
    `canonicalColoring_sign`.
  - `\label{lem:kempe-valid}`: `kempeSwap`, `kempeSwap_perm_left`, `kempeSwap_perm_right`,
    `kempeSwap_perm_of_ne`, `kempeSwap_perm_eq_kempeSwapFun`.
  - `\label{thm:sign-invariant}`: `kempeSwap_sign_prod`.
  - `\label{cor:parity-barrier}`: `KempeStep`, `KempeReachable`, `kempeReachable_sign_prod`,
    `not_kempeReachable_hamiltonDecomp_of_even`.
  - `\label{lem:plane-invariant}`: `layerS_kempeMap`.
  - `\label{cor:plane-swaps}`: `isUnionOfCycles_plane`, `planeSwap`.
  - `\label{lem:return}`: `returnPerm`, `returnPerm_apply`, `firstReturnTime_coloring`,
    `return_orbit_equiv_and_card`, `return_orbitCount_eq`, `returnMap_isSingleCycle_iff`.
  - `\label{lem:return-validity}`: `layerPred`, `layerMap`,
    `layerMaps_bijective_of_returnMap_bijective`, `bijective_of_returnMap_bijective`.
  - `\label{lem:odometer}`: `odometer_iterate_m`, `odometer_isSingleCycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Canonical Coloring Cycle Structure -/

section CanonicalCycles

/-- Iterating color `0` of `canonicalColoring m` for `k` steps adds `(k : ZMod m)` to the first
coordinate. -/
theorem canonicalColoring_perm_iterate_zero (m k : ℕ) (v : Vertex m) :
    (((canonicalColoring m).perm 0)^[k]) v = (v.1 + k, v.2.1, v.2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, canonicalColoring_perm_zero, bumpI_def]
    simp [Nat.cast_succ, add_assoc]

/-- Iterating color `1` of `canonicalColoring m` for `k` steps adds `(k : ZMod m)` to the second
coordinate. -/
theorem canonicalColoring_perm_iterate_one (m k : ℕ) (v : Vertex m) :
    (((canonicalColoring m).perm 1)^[k]) v = (v.1, v.2.1 + k, v.2.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, canonicalColoring_perm_one, bumpJ_def]
    simp [Nat.cast_succ, add_assoc]

/-- Iterating color `2` of `canonicalColoring m` for `k` steps adds `(k : ZMod m)` to the third
coordinate. -/
theorem canonicalColoring_perm_iterate_two (m k : ℕ) (v : Vertex m) :
    (((canonicalColoring m).perm 2)^[k]) v = (v.1, v.2.1, v.2.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, canonicalColoring_perm_two, bumpK_def]
    simp [Nat.cast_succ, add_assoc]

/-- A vertex `v` is `k`-periodic under any color `c` of `canonicalColoring m` iff `m ∣ k`. -/
theorem canonicalColoring_isPeriodicPt_iff (m k : ℕ) (c : Fin 3) (v : Vertex m) :
    Function.IsPeriodicPt ((canonicalColoring m).perm c) k v ↔ m ∣ k := by
  rcases v with ⟨i, j, l⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  fin_cases c
  · dsimp
    rw [canonicalColoring_perm_iterate_zero]
    simp [Prod.mk.injEq, add_eq_left, ZMod.natCast_eq_zero_iff]
  · dsimp
    rw [canonicalColoring_perm_iterate_one]
    simp [Prod.mk.injEq, add_eq_left, ZMod.natCast_eq_zero_iff]
  · dsimp
    rw [canonicalColoring_perm_iterate_two]
    simp [Prod.mk.injEq, add_eq_left, ZMod.natCast_eq_zero_iff]

/-- For `1 ≤ m`, every vertex has minimal period `m` under each color of `canonicalColoring m`. -/
theorem canonicalColoring_minimalPeriod {m : ℕ} (hm : 1 ≤ m) (c : Fin 3) (v : Vertex m) :
    Function.minimalPeriod ((canonicalColoring m).perm c) v = m := by
  have hmpos : 0 < m := hm
  have hper : Function.IsPeriodicPt ((canonicalColoring m).perm c) m v :=
    (canonicalColoring_isPeriodicPt_iff m m c v).mpr (dvd_refl m)
  have hle : Function.minimalPeriod ((canonicalColoring m).perm c) v ≤ m :=
    hper.minimalPeriod_le hmpos
  have hpos : 0 < Function.minimalPeriod ((canonicalColoring m).perm c) v :=
    hper.minimalPeriod_pos hmpos
  have hdvd : m ∣ Function.minimalPeriod ((canonicalColoring m).perm c) v :=
    (canonicalColoring_isPeriodicPt_iff m _ c v).mp (Function.isPeriodicPt_minimalPeriod _ v)
  exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)

/-- When `1 ≤ m`, every cycle orbit of a color of `canonicalColoring m` has cardinality `m`. -/
theorem card_permOrbit_canonicalColoring {m : ℕ} [NeZero m] (c : Fin 3) (v : Vertex m) :
    (((canonicalColoring m).perm c).permOrbit v).card = m := by
  rw [← Set.ncard_coe_finset]
  have hset :
      ((((canonicalColoring m).perm c).permOrbit v : Finset (Vertex m)) : Set (Vertex m)) =
        {y | ((canonicalColoring m).perm c).SameCycle v y} := by
    ext y
    simp
  rw [hset, Equiv.Perm.ncard_setOf_sameCycle]
  exact canonicalColoring_minimalPeriod (NeZero.pos m) c v

/-- When `1 ≤ m`, each color permutation of `canonicalColoring m` has `m ^ 2` cycle orbits. -/
theorem canonicalColoring_orbitCount {m : ℕ} [NeZero m] (c : Fin 3) :
    TauCeti.orbitCount ((canonicalColoring m).perm c) = m ^ 2 := by
  classical
  let σ := (canonicalColoring m).perm c
  have : Fintype (Equiv.Perm.OrbitQuotient σ) := Fintype.ofFinite _
  have hsum := Equiv.Perm.sum_orbitMinPeriod_eq_card σ
  have hconst : ∀ o : Equiv.Perm.OrbitQuotient σ, Equiv.Perm.orbitMinPeriod σ o = m := by
    intro o
    obtain ⟨v, rfl⟩ := Equiv.Perm.mkOrbitQuotient_surjective σ o
    rw [Equiv.Perm.orbitMinPeriod_mkOrbitQuotient]
    exact canonicalColoring_minimalPeriod (NeZero.pos m) c v
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hcard : Fintype.card (Vertex m) = m ^ 2 * m := by
    simp [ZMod.card]
    ring
  rw [hcard] at hsum
  have hmul : Fintype.card (Equiv.Perm.OrbitQuotient σ) = m ^ 2 :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos m) hsum
  rw [TauCeti.orbitCount_def, ← Equiv.Perm.OrbitQuotient_def, Nat.card_eq_fintype_card, hmul]

/-- When `m` is even and positive, every color permutation of `canonicalColoring m` has sign `1`.
-/
theorem canonicalColoring_sign {m : ℕ} [NeZero m] (hm : Even m) (c : Fin 3) :
    Equiv.Perm.sign ((canonicalColoring m).perm c) = 1 := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, canonicalColoring_orbitCount c]
  have hcard : Fintype.card (Vertex m) = m ^ 3 := by
    simp [ZMod.card]
    ring
  have hpow2 : Even (m ^ 2) := hm.pow_of_ne_zero (by decide)
  have hsub : m ^ 3 - m ^ 2 = m ^ 2 * (m - 1) := by
    rw [pow_succ, Nat.mul_sub_one]
  obtain ⟨t, ht⟩ := (hpow2.mul_right (m - 1))
  rw [hcard, hsub, ht, ← two_mul, pow_mul, neg_one_sq, one_pow]

end CanonicalCycles

/-! ### 2. Kempe Swaps, Sign-Product Invariance, and Parity Barrier -/

section KempeAndParity

/-- A union of cycles `X` of a permutation `τ` is invariant under `τ` in both directions. -/
theorem isUnionOfCycles_mem_apply_iff {α : Type*} {τ : Equiv.Perm α} {X : Set α}
    (hX : IsUnionOfCycles τ X) (v : α) : v ∈ X ↔ τ v ∈ X :=
  ⟨fun hv ↦ hX v hv (τ v) ⟨1, by simp⟩, fun hv ↦ hX (τ v) hv v ⟨-1, by simp⟩⟩

/-- A union of cycles `X` of a permutation `τ` is invariant under `τ⁻¹` in both directions. -/
theorem isUnionOfCycles_mem_inv_apply_iff {α : Type*} {τ : Equiv.Perm α} {X : Set α}
    (hX : IsUnionOfCycles τ X) (v : α) : v ∈ X ↔ τ⁻¹ v ∈ X :=
  ⟨fun hv ↦ hX v hv (τ⁻¹ v) ⟨-1, by simp⟩, fun hv ↦ hX (τ⁻¹ v) hv v ⟨1, by simp⟩⟩

/-- Kempe swap of colors `r ≠ s` along a union of cycles `X` of `kempeMap C r s`, producing a
new valid `Coloring m`. -/
def kempeSwap {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s) (X : Set (Vertex m))
    [DecidablePred (· ∈ X)] (hX : IsUnionOfCycles (kempeMap C r s) X) : Coloring m :=
  let permR : Equiv.Perm (Vertex m) :=
    { toFun := fun v ↦ if v ∈ X then C.perm s v else C.perm r v
      invFun := fun w ↦ if (C.perm s)⁻¹ w ∈ X then (C.perm s)⁻¹ w else (C.perm r)⁻¹ w
      left_inv := fun v ↦ by
        dsimp only
        by_cases hv : v ∈ X
        · have hmem : (C.perm s)⁻¹ (C.perm s v) ∈ X := by simpa using hv
          rw [ite_eq_left hv, ite_eq_left hmem]
          simp
        · have hmem : (C.perm s)⁻¹ (C.perm r v) ∉ X :=
            fun h ↦ hv ((isUnionOfCycles_mem_apply_iff hX v).mpr h)
          rw [ite_eq_right hv, ite_eq_right hmem]
          simp
      right_inv := fun w ↦ by
        dsimp only
        by_cases hw : (C.perm s)⁻¹ w ∈ X
        · rw [ite_eq_left hw, ite_eq_left hw]
          exact (C.perm s).apply_symm_apply w
        · have hmem : (C.perm r)⁻¹ w ∉ X := by
            intro h
            have hτ := (isUnionOfCycles_mem_apply_iff hX ((C.perm r)⁻¹ w)).mp h
            exact hw (by simpa [kempeMap_apply] using hτ)
          rw [ite_eq_right hw, ite_eq_right hmem]
          simp }
  let permS : Equiv.Perm (Vertex m) :=
    { toFun := fun v ↦ if v ∈ X then C.perm r v else C.perm s v
      invFun := fun w ↦ if (C.perm r)⁻¹ w ∈ X then (C.perm r)⁻¹ w else (C.perm s)⁻¹ w
      left_inv := fun v ↦ by
        dsimp only
        by_cases hv : v ∈ X
        · have hmem : (C.perm r)⁻¹ (C.perm r v) ∈ X := by simpa using hv
          rw [ite_eq_left hv, ite_eq_left hmem]
          simp
        · have hmem : (C.perm r)⁻¹ (C.perm s v) ∉ X := by
            intro h
            have hτ : (kempeMap C r s)⁻¹ v ∈ X := by
              simpa [kempeMap_def, Equiv.Perm.mul_apply] using h
            exact hv ((isUnionOfCycles_mem_inv_apply_iff hX v).mpr hτ)
          rw [ite_eq_right hv, ite_eq_right hmem]
          simp
      right_inv := fun w ↦ by
        dsimp only
        by_cases hw : (C.perm r)⁻¹ w ∈ X
        · rw [ite_eq_left hw, ite_eq_left hw]
          exact (C.perm r).apply_symm_apply w
        · have hmem : (C.perm s)⁻¹ w ∉ X := by
            intro h
            have hτ := (isUnionOfCycles_mem_inv_apply_iff hX ((C.perm s)⁻¹ w)).mp h
            exact hw (by simpa [kempeMap_def, Equiv.Perm.mul_apply] using hτ)
          rw [ite_eq_right hw, ite_eq_right hmem]
          simp }
  Coloring.mk
    (fun c : Fin 3 ↦ if c = r then permR else if c = s then permS else C.perm c)
    (fun v ↦ by
      by_cases hv : v ∈ X
      · have hcomp :
            (fun c : Fin 3 ↦
              (if c = r then permR else if c = s then permS else C.perm c) v) =
              (fun c ↦ C.perm c v) ∘ Equiv.swap r s := by
          funext c
          by_cases hcr : c = r
          · subst hcr
            simp [permR, hv]
          · by_cases hcs : c = s
            · subst hcs
              rw [ite_eq_right hrs.symm, ite_eq_left rfl]
              simp [permS, hv]
            · rw [ite_eq_right hcr, ite_eq_right hcs]
              simp [Equiv.swap_apply_of_ne_of_ne hcr hcs]
        rw [hcomp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
        exact C.range_eq v
      · have hcomp :
            (fun c : Fin 3 ↦
              (if c = r then permR else if c = s then permS else C.perm c) v) =
              fun c ↦ C.perm c v := by
          funext c
          by_cases hcr : c = r
          · subst hcr
            simp [permR, hv]
          · by_cases hcs : c = s
            · subst hcs
              rw [ite_eq_right hrs.symm, ite_eq_left rfl]
              simp [permS, hv]
            · rw [ite_eq_right hcr, ite_eq_right hcs]
        rw [hcomp]
        exact C.range_eq v)

/-- Evaluating `kempeSwap` on the first swapped color `r`. -/
@[simp, grind =] theorem kempeSwap_perm_left {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (hX : IsUnionOfCycles (kempeMap C r s) X)
    (v : Vertex m) :
    (kempeSwap C r s hrs X hX).perm r v = if v ∈ X then C.perm s v else C.perm r v := by
  simp [kempeSwap]

/-- Evaluating `kempeSwap` on the second swapped color `s`. -/
@[simp, grind =] theorem kempeSwap_perm_right {m : ℕ} (C : Coloring m) {r s : Fin 3}
    (hrs : r ≠ s) (X : Set (Vertex m)) [DecidablePred (· ∈ X)]
    (hX : IsUnionOfCycles (kempeMap C r s) X) (v : Vertex m) :
    (kempeSwap C r s hrs X hX).perm s v = if v ∈ X then C.perm r v else C.perm s v := by
  simp [kempeSwap, hrs.symm]

/-- Evaluating `kempeSwap` on a color `c` distinct from `r` and `s` leaves `C.perm c` unchanged. -/
theorem kempeSwap_perm_of_ne {m : ℕ} (C : Coloring m) {r s c : Fin 3} (hrs : r ≠ s)
    (hcr : c ≠ r) (hcs : c ≠ s) (X : Set (Vertex m)) [DecidablePred (· ∈ X)]
    (hX : IsUnionOfCycles (kempeMap C r s) X) :
    (kempeSwap C r s hrs X hX).perm c = C.perm c := by
  ext v : 1
  simp [kempeSwap, hcr, hcs]

/-- The permutations of `kempeSwap C r s hrs X hX` agree pointwise with `kempeSwapFun`. -/
theorem kempeSwap_perm_eq_kempeSwapFun {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (hX : IsUnionOfCycles (kempeMap C r s) X)
    (c : Fin 3) (v : Vertex m) :
    (kempeSwap C r s hrs X hX).perm c v =
      kempeSwapFun (fun c' ↦ (C.perm c' : Vertex m → Vertex m)) r s X c v := by
  by_cases hcr : c = r
  · subst hcr
    simp
  · by_cases hcs : c = s
    · subst hcs
      simp [kempeSwapFun_right _ hrs]
    · simp [kempeSwap_perm_of_ne C hrs hcr hcs X hX, kempeSwapFun_of_ne _ hcr hcs]

private def kempeCyclePerm {m : ℕ} (τ : Equiv.Perm (Vertex m)) (X : Set (Vertex m))
    [DecidablePred (· ∈ X)] (hX : IsUnionOfCycles τ X) : Equiv.Perm (Vertex m) where
  toFun v := if v ∈ X then τ v else v
  invFun v := if v ∈ X then τ⁻¹ v else v
  left_inv v := by
    dsimp only
    by_cases hv : v ∈ X
    · have hτv : τ v ∈ X := (isUnionOfCycles_mem_apply_iff hX v).mp hv
      rw [ite_eq_left hv, ite_eq_left hτv]
      simp
    · rw [ite_eq_right hv, ite_eq_right hv]
  right_inv v := by
    dsimp only
    by_cases hv : v ∈ X
    · have hτv : τ⁻¹ v ∈ X := (isUnionOfCycles_mem_inv_apply_iff hX v).mp hv
      rw [ite_eq_left hv, ite_eq_left hτv]
      simp
    · rw [ite_eq_right hv, ite_eq_right hv]

private lemma kempeSwap_perm_left_eq_mul_inv {m : ℕ} (C : Coloring m) (r s : Fin 3)
    (hrs : r ≠ s) (X : Set (Vertex m)) [DecidablePred (· ∈ X)]
    (hX : IsUnionOfCycles (kempeMap C r s) X) :
    (kempeSwap C r s hrs X hX).perm r =
      C.perm r * (kempeCyclePerm (kempeMap C r s) X hX)⁻¹ := by
  ext v : 1
  rw [kempeSwap_perm_left, Equiv.Perm.mul_apply]
  change (if v ∈ X then C.perm s v else C.perm r v) =
    C.perm r (if v ∈ X then (kempeMap C r s)⁻¹ v else v)
  by_cases hv : v ∈ X
  · simp [hv, kempeMap_def, Equiv.Perm.mul_apply]
  · simp [hv]

private lemma kempeSwap_perm_right_eq_mul {m : ℕ} (C : Coloring m) {r s : Fin 3} (hrs : r ≠ s)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (hX : IsUnionOfCycles (kempeMap C r s) X) :
    (kempeSwap C r s hrs X hX).perm s =
      C.perm s * kempeCyclePerm (kempeMap C r s) X hX := by
  ext v : 1
  rw [kempeSwap_perm_right C hrs X hX v, Equiv.Perm.mul_apply]
  change (if v ∈ X then C.perm r v else C.perm s v) =
    C.perm s (if v ∈ X then kempeMap C r s v else v)
  by_cases hv : v ∈ X
  · simp [hv, kempeMap_def, Equiv.Perm.mul_apply]
  · simp [hv]

/-- A Kempe swap preserves the product of permutation signs across the three colors. -/
theorem kempeSwap_sign_prod {m : ℕ} [NeZero m] (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s)
    (X : Set (Vertex m)) [DecidablePred (· ∈ X)] (hX : IsUnionOfCycles (kempeMap C r s) X) :
    ∏ c : Fin 3, Equiv.Perm.sign ((kempeSwap C r s hrs X hX).perm c) =
      ∏ c : Fin 3, Equiv.Perm.sign (C.perm c) := by
  let C' := kempeSwap C r s hrs X hX
  let σ := kempeCyclePerm (kempeMap C r s) X hX
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase (Finset.univ.erase r) _
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase (Finset.univ.erase r) _
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  symm
  have hrest :
      ∏ c ∈ (Finset.univ.erase r).erase s, Equiv.Perm.sign (C'.perm c) =
        ∏ c ∈ (Finset.univ.erase r).erase s, Equiv.Perm.sign (C.perm c) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hcs : c ≠ s := (Finset.mem_erase.mp hc).1
    have hcr : c ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    rw [kempeSwap_perm_of_ne C hrs hcr hcs X hX]
  have hr : Equiv.Perm.sign (C'.perm r) = Equiv.Perm.sign (C.perm r) * Equiv.Perm.sign σ⁻¹ := by
    rw [← Equiv.Perm.sign_mul, ← kempeSwap_perm_left_eq_mul_inv]
  have hs : Equiv.Perm.sign (C'.perm s) = Equiv.Perm.sign (C.perm s) * Equiv.Perm.sign σ := by
    rw [← Equiv.Perm.sign_mul, ← kempeSwap_perm_right_eq_mul]
  rw [hrest, ← mul_assoc, ← mul_assoc, hr, hs]
  congr 1
  calc
    Equiv.Perm.sign (C.perm r) * Equiv.Perm.sign σ⁻¹ *
        (Equiv.Perm.sign (C.perm s) * Equiv.Perm.sign σ)
        = (Equiv.Perm.sign (C.perm r) * Equiv.Perm.sign (C.perm s)) *
            (Equiv.Perm.sign σ⁻¹ * Equiv.Perm.sign σ) := mul_mul_mul_comm _ _ _ _
    _ = Equiv.Perm.sign (C.perm r) * Equiv.Perm.sign (C.perm s) := by
          rw [← Equiv.Perm.sign_mul σ⁻¹ σ, inv_mul_cancel, Equiv.Perm.sign_one, mul_one]

/-- One Kempe swap step from coloring `C` to coloring `C'`. -/
def KempeStep (m : ℕ) (C C' : Coloring m) : Prop :=
  ∃ (r s : Fin 3) (hrs : r ≠ s) (X : Set (Vertex m))
    (hX : IsUnionOfCycles (kempeMap C r s) X),
    C' = by classical exact kempeSwap C r s hrs X hX

/-- Definitional unfolding of `KempeStep`. -/
lemma kempeStep_def (m : ℕ) (C C' : Coloring m) :
    KempeStep m C C' =
      ∃ (r s : Fin 3) (hrs : r ≠ s) (X : Set (Vertex m))
        (hX : IsUnionOfCycles (kempeMap C r s) X),
        C' = by classical exact kempeSwap C r s hrs X hX := rfl

/-- Characterization of `KempeStep`. -/
@[simp, grind =] theorem kempeStep_iff {m : ℕ} {C C' : Coloring m} :
    KempeStep m C C' ↔
      ∃ (r s : Fin 3) (hrs : r ≠ s) (X : Set (Vertex m))
        (hX : IsUnionOfCycles (kempeMap C r s) X),
        C' = by classical exact kempeSwap C r s hrs X hX := .rfl

/-- A single `KempeStep` preserves the three-color sign product. -/
theorem KempeStep.sign_prod {m : ℕ} [NeZero m] {C C' : Coloring m} (h : KempeStep m C C') :
    ∏ c : Fin 3, Equiv.Perm.sign (C'.perm c) = ∏ c : Fin 3, Equiv.Perm.sign (C.perm c) := by
  rcases h with ⟨r, s, hrs, X, hX, rfl⟩
  classical
  exact kempeSwap_sign_prod C r s hrs X hX

/-- Reflexive-transitive closure of `KempeStep m`. -/
def KempeReachable (m : ℕ) : Coloring m → Coloring m → Prop :=
  Relation.ReflTransGen (KempeStep m)

/-- Definitional unfolding of `KempeReachable`. -/
lemma kempeReachable_def (m : ℕ) :
    KempeReachable m = Relation.ReflTransGen (KempeStep m) := rfl

/-- Any sequence of Kempe swaps preserves the product of permutation signs across the three
colors. -/
theorem kempeReachable_sign_prod {m : ℕ} [NeZero m] {C C' : Coloring m}
    (h : KempeReachable m C C') :
    ∏ c : Fin 3, Equiv.Perm.sign (C'.perm c) = ∏ c : Fin 3, Equiv.Perm.sign (C.perm c) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.sign_prod.trans ih

/-- A single-cycle permutation on a nonempty type has orbit count `1`. -/
theorem orbitCount_eq_one_of_isSingleCycle_perm {α : Type*} [Nonempty α] (σ : Equiv.Perm α)
    (hσ : IsSingleCycle σ) : TauCeti.orbitCount σ = 1 := by
  have hEq : Equiv.ofBijective (σ : α → α) hσ.bijective = σ := Equiv.ext fun _ ↦ rfl
  simpa [hEq] using hσ.orbitCount_eq_one

/-- When `m` is even and positive, any Hamilton color permutation has sign `-1`. -/
theorem Coloring.IsHamilton.sign_eq_neg_one_of_even {m : ℕ} [NeZero m] (hm : Even m)
    {C : Coloring m} {c : Fin 3} (hc : C.IsHamilton c) :
    Equiv.Perm.sign (C.perm c) = -1 := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    orbitCount_eq_one_of_isSingleCycle_perm (C.perm c) hc]
  have hcard : Fintype.card (Vertex m) = m ^ 3 := by
    simp [ZMod.card]
    ring
  have hpos : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (NeZero.pos m)
  obtain ⟨t, ht⟩ := hm.pow_of_ne_zero (by decide : 3 ≠ 0)
  have htsub : m ^ 3 - 1 = 2 * (t - 1) + 1 := by omega
  rw [hcard, htsub, pow_add, pow_mul, pow_one, neg_one_sq, one_pow, one_mul]

/-- Parity barrier: when `m` is even, no coloring Kempe-reachable from `canonicalColoring m` can
be a Hamilton decomposition. -/
theorem not_kempeReachable_hamiltonDecomp_of_even {m : ℕ} [NeZero m] (hm : Even m)
    {C : Coloring m} (hreach : KempeReachable m (canonicalColoring m) C) :
    ¬ C.IsHamiltonDecomp := by
  intro hC
  have hprodC : ∏ c : Fin 3, Equiv.Perm.sign (C.perm c) = -1 := by
    have hconst : ∀ c : Fin 3, Equiv.Perm.sign (C.perm c) = (-1 : ℤˣ) :=
      fun c ↦ (hC c).sign_eq_neg_one_of_even hm
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hprod0 : ∏ c : Fin 3, Equiv.Perm.sign ((canonicalColoring m).perm c) = 1 := by
    simp [canonicalColoring_sign hm]
  have hEq := kempeReachable_sign_prod hreach
  rw [hprodC, hprod0] at hEq
  revert hEq
  decide

end KempeAndParity

/-! ### 3. Plane Invariance and Plane Swaps -/

section PlaneSwaps

/-- The Kempe map `kempeMap C r s` preserves the layer function `layerS`. -/
theorem layerS_kempeMap {m : ℕ} (C : Coloring m) (r s : Fin 3) (v : Vertex m) :
    layerS (kempeMap C r s v) = layerS v := by
  have hs := layerS_coloring_perm C s (kempeMap C r s v)
  have hr := layerS_coloring_perm C r v
  rw [kempeMap_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hs
  exact add_right_cancel (hs.symm.trans hr)

/-- Points in the same cycle of `kempeMap C r s` lie on the same layer `layerS`. -/
theorem layerS_eq_of_sameCycle_kempeMap {m : ℕ} (C : Coloring m) (r s : Fin 3) {a b : Vertex m}
    (hab : (kempeMap C r s).SameCycle a b) : layerS a = layerS b :=
  hab.apply_eq_of_apply_eq (layerS_kempeMap C r s)

/-- Every layer plane `plane m t` is a union of cycles of `kempeMap C r s`. -/
theorem isUnionOfCycles_plane {m : ℕ} (C : Coloring m) (r s : Fin 3) (t : ZMod m) :
    IsUnionOfCycles (kempeMap C r s) (plane m t) := by
  intro a ha b hab
  rw [mem_plane_iff] at ha ⊢
  exact (layerS_eq_of_sameCycle_kempeMap C r s hab).symm.trans ha

/-- Swapping colors `r` and `s` (`r ≠ s`) across the entire plane `plane m t`. -/
noncomputable def planeSwap {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s) (t : ZMod m) :
    Coloring m := by
  classical
  exact kempeSwap C r s hrs (plane m t) (isUnionOfCycles_plane C r s t)

/-- Definitional unfolding of `planeSwap`. -/
lemma planeSwap_def {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s) (t : ZMod m) :
    planeSwap C r s hrs t =
      by classical exact kempeSwap C r s hrs (plane m t) (isUnionOfCycles_plane C r s t) :=
  rfl

/-- Evaluating `planeSwap` on color `r`. -/
@[simp, grind =] theorem planeSwap_perm_left {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s)
    (t : ZMod m) (v : Vertex m) :
    (planeSwap C r s hrs t).perm r v = if layerS v = t then C.perm s v else C.perm r v := by
  classical
  change (kempeSwap C r s hrs (plane m t) (isUnionOfCycles_plane C r s t)).perm r v = _
  rw [kempeSwap_perm_left]
  simp [mem_plane_iff]

/-- Evaluating `planeSwap` on color `s`. -/
@[simp, grind =] theorem planeSwap_perm_right {m : ℕ} (C : Coloring m) {r s : Fin 3} (hrs : r ≠ s)
    (t : ZMod m) (v : Vertex m) :
    (planeSwap C r s hrs t).perm s v = if layerS v = t then C.perm r v else C.perm s v := by
  classical
  change (kempeSwap C r s hrs (plane m t) (isUnionOfCycles_plane C r s t)).perm s v = _
  rw [kempeSwap_perm_right C hrs]
  simp [mem_plane_iff]

/-- Evaluating `planeSwap` on a color `c` distinct from `r` and `s`. -/
theorem planeSwap_perm_of_ne {m : ℕ} (C : Coloring m) {r s c : Fin 3} (hrs : r ≠ s)
    (hcr : c ≠ r) (hcs : c ≠ s) (t : ZMod m) :
    (planeSwap C r s hrs t).perm c = C.perm c := by
  classical
  exact kempeSwap_perm_of_ne C hrs hcr hcs (plane m t) (isUnionOfCycles_plane C r s t)

/-- Every plane swap is a valid `KempeStep`. -/
theorem kempeStep_planeSwap {m : ℕ} (C : Coloring m) (r s : Fin 3) (hrs : r ≠ s) (t : ZMod m) :
    KempeStep m C (planeSwap C r s hrs t) :=
  ⟨r, s, hrs, plane m t, isUnionOfCycles_plane C r s t, rfl⟩

end PlaneSwaps

/-! ### 4. Return-Map Reduction and Return-Map Validity -/

section ReturnReduction

/-- For `1 ≤ m`, every permutation shifting `layerS` by `1` has constant first-return time `m`
to `layerS v = 0`. -/
theorem firstReturnTime_eq_m_of_layerS {m : ℕ} [NeZero m] (σ : Equiv.Perm (Vertex m))
    (hσ : ∀ v, layerS (σ v) = layerS v + 1) (x : {v : Vertex m // layerS v = 0}) :
    σ.firstReturnTime (fun v ↦ layerS v = 0) x = m := by
  rw [Equiv.Perm.firstReturnTime_eq_iff]
  refine ⟨NeZero.pos m, ?_, fun k hk₀ hk hmem ↦ ?_⟩
  · rw [Equiv.Perm.coe_pow, layerS_iterate σ hσ m x.1, x.2, ZMod.natCast_self, zero_add]
  · rw [Equiv.Perm.coe_pow, layerS_iterate σ hσ k x.1, x.2, zero_add,
      ZMod.natCast_eq_zero_iff] at hmem
    exact hk₀.ne' (Nat.eq_zero_of_dvd_of_lt hmem hk)

/-- For `1 ≤ m`, every coloring color permutation has constant first-return time `m` to
`layerS v = 0`. -/
theorem firstReturnTime_coloring {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3)
    (x : {v : Vertex m // layerS v = 0}) :
    (C.perm c).firstReturnTime (fun v ↦ layerS v = 0) x = m :=
  firstReturnTime_eq_m_of_layerS (C.perm c) (layerS_coloring_perm C c) x

/-- The induced first-return permutation on `(ZMod m × ZMod m)` obtained by conjugating
`Equiv.Perm.firstReturn` on `{v : Vertex m // layerS v = 0}` via `p0Param m`. -/
def returnPerm {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    Equiv.Perm (ZMod m × ZMod m) :=
  (p0Param m).symm.permCongr ((C.perm c).firstReturn (fun v ↦ layerS v = 0))

/-- Definitional unfolding of `returnPerm`. -/
lemma returnPerm_def {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    returnPerm C c = (p0Param m).symm.permCongr ((C.perm c).firstReturn (fun v ↦ layerS v = 0)) :=
  rfl

/-- `returnPerm C c` acts identically to `returnMap (C.perm c) (layerS_coloring_perm C c)`. -/
@[simp, grind =] theorem returnPerm_apply {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3)
    (z : ZMod m × ZMod m) :
    returnPerm C c z = returnMap (C.perm c) (layerS_coloring_perm C c) z := by
  simp only [returnPerm, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.firstReturn_apply,
    firstReturnTime_coloring, Equiv.Perm.coe_pow, returnMap_def]

/-- For any coloring `C` and color `c` when `1 ≤ m`, the return map on `P₀` is bijective. -/
theorem returnMap_bijective_of_coloring {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    Function.Bijective (returnMap (C.perm c) (layerS_coloring_perm C c)) := by
  have hEq : returnMap (C.perm c) (layerS_coloring_perm C c) = (returnPerm C c) :=
    funext fun z ↦ (returnPerm_apply C c z).symm
  rw [hEq]
  exact (returnPerm C c).bijective

private lemma exists_mem_layerZero_of_mem_orbitsFinset {m : ℕ} [NeZero m] (C : Coloring m)
    (c : Fin 3) {O : Finset (Vertex m)} (hO : O ∈ (C.perm c).orbitsFinset) :
    ∃ a ∈ O, layerS a = 0 := by
  obtain ⟨v, rfl⟩ := Equiv.Perm.mem_orbitsFinset.mp hO
  refine ⟨((C.perm c) ^ (-layerS v).val) v,
    Equiv.Perm.pow_apply_mem_permOrbit (C.perm c) ((C.perm c).self_mem_permOrbit v) _, ?_⟩
  rw [Equiv.Perm.coe_pow, layerS_iterate _ (layerS_coloring_perm C c), ZMod.natCast_zmod_val,
    add_neg_cancel]

private def orbitsFinsetPermCongrEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (φ : α ≃ β) (τ : Equiv.Perm α) :
    τ.orbitsFinset ≃ (φ.permCongr τ).orbitsFinset where
  toFun O := ⟨O.1.map φ.toEmbedding, by
    obtain ⟨x, hx⟩ := Equiv.Perm.mem_orbitsFinset.mp O.2
    refine Equiv.Perm.mem_orbitsFinset.mpr ⟨φ x, ?_⟩
    ext y
    rw [Equiv.Perm.mem_permOrbit, Finset.mem_map, ← hx]
    simp only [Equiv.Perm.mem_permOrbit, Equiv.toEmbedding_apply]
    constructor
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [← Equiv.Perm.sameCycle_permCongr (e := φ) (σ := τ), φ.apply_symm_apply]
      exact hy
    · rintro ⟨a, ha, rfl⟩
      rw [Equiv.Perm.sameCycle_permCongr]
      exact ha⟩
  invFun O' := ⟨O'.1.map φ.symm.toEmbedding, by
    obtain ⟨y, hy⟩ := Equiv.Perm.mem_orbitsFinset.mp O'.2
    refine Equiv.Perm.mem_orbitsFinset.mpr ⟨φ.symm y, ?_⟩
    ext x
    rw [Equiv.Perm.mem_permOrbit, Finset.mem_map, ← hy]
    simp only [Equiv.Perm.mem_permOrbit, Equiv.toEmbedding_apply]
    constructor
    · intro hx
      refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
      have h := Equiv.Perm.sameCycle_permCongr (e := φ) (σ := τ) (x := φ.symm y) (y := x)
      rw [φ.apply_symm_apply] at h
      exact h.mpr hx
    · rintro ⟨b, hb, rfl⟩
      rw [← Equiv.Perm.sameCycle_permCongr (e := φ) (σ := τ), φ.apply_symm_apply,
        φ.apply_symm_apply]
      exact hb⟩
  left_inv O := by
    apply Subtype.ext
    ext x
    simp
  right_inv O' := by
    apply Subtype.ext
    ext y
    simp

/-- When `1 ≤ m`, the cycle orbits of `C.perm c` on `Vertex m` are in bijection with those of
`returnPerm C c` on `ZMod m × ZMod m`, with each full orbit having `m` times the cardinality of
its return-map orbit. -/
theorem return_orbit_equiv_and_card {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    ∃ e : (C.perm c).orbitsFinset ≃ (returnPerm C c).orbitsFinset,
      ∀ O : (C.perm c).orbitsFinset,
        (O : Finset (Vertex m)).card = m * ((e O : Finset (ZMod m × ZMod m))).card := by
  let σ := C.perm c
  let p : Vertex m → Prop := fun v ↦ layerS v = 0
  let e₁ : σ.orbitsFinset ≃ {O : Finset (Vertex m) // O ∈ σ.orbitsFinset ∧ ∃ a ∈ O, p a} :=
    { toFun := fun O ↦ ⟨O.1, O.2, exists_mem_layerZero_of_mem_orbitsFinset C c O.2⟩
      invFun := fun O ↦ ⟨O.1, O.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ := σ.orbitsFinsetFirstReturnEquiv p
  let e₃ := orbitsFinsetPermCongrEquiv (p0Param m).symm (σ.firstReturn p)
  refine ⟨(e₁.trans e₂).trans e₃, fun O ↦ ?_⟩
  have hkac := σ.sum_firstReturnTime_subtype_eq_card p O.2
    (exists_mem_layerZero_of_mem_orbitsFinset C c O.2)
  have hconst :
      ∑ x : {a : Vertex m // a ∈ (O : Finset (Vertex m)) ∧ p a},
          σ.firstReturnTime p ⟨x.1, x.2.2⟩ =
        Fintype.card {a : Vertex m // a ∈ (O : Finset (Vertex m)) ∧ p a} * m := by
    have hpt : ∀ x : {a : Vertex m // a ∈ (O : Finset (Vertex m)) ∧ p a},
        σ.firstReturnTime p ⟨x.1, x.2.2⟩ = m := fun x ↦ firstReturnTime_coloring C c ⟨x.1, x.2.2⟩
    simp [hpt]
  have hcard_sub :
      Fintype.card {a : Vertex m // a ∈ (O : Finset (Vertex m)) ∧ p a} =
        ((O : Finset (Vertex m)).subtype p).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, Finset.mem_subtype.mpr x.2.1⟩
        invFun := fun y ↦ ⟨y.1.1, Finset.mem_subtype.mp y.2, y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcard_img :
      (((e₁.trans e₂).trans e₃ O : (returnPerm C c).orbitsFinset) :
        Finset (ZMod m × ZMod m)).card = ((O : Finset (Vertex m)).subtype p).card := by
    change (((e₂ (e₁ O)).1).map (p0Param m).symm.toEmbedding).card = _
    rw [Finset.card_map, Equiv.Perm.coe_orbitsFinsetFirstReturnEquiv_apply]
    rfl
  rw [← hkac, hconst, hcard_sub, ← hcard_img, mul_comm]
  rfl

/-- For `1 ≤ m`, `C.perm c` and `returnPerm C c` have the same number of cycle orbits. -/
theorem return_orbitCount_eq {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    TauCeti.orbitCount (C.perm c) = TauCeti.orbitCount (returnPerm C c) := by
  obtain ⟨e, _⟩ := return_orbit_equiv_and_card C c
  rw [← Equiv.Perm.card_orbitsFinset, ← Equiv.Perm.card_orbitsFinset, ← Fintype.card_coe,
    ← Fintype.card_coe]
  exact Fintype.card_congr e

/-- Color `c` is Hamilton on `Vertex m` iff `returnPerm C c` is a single cycle on
`ZMod m × ZMod m`. -/
theorem returnPerm_isSingleCycle_iff {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    C.IsHamilton c ↔ IsSingleCycle (returnPerm C c) := by
  rw [Coloring.isHamilton_iff, isSingleCycle_perm_iff, isSingleCycle_perm_iff,
    ← TauCeti.orbitCount_le_one_iff, ← TauCeti.orbitCount_le_one_iff, return_orbitCount_eq]

/-- Color `c` is Hamilton on `Vertex m` iff `returnMap (C.perm c) (layerS_coloring_perm C c)` is
a single cycle on `ZMod m × ZMod m`. -/
theorem returnMap_isSingleCycle_iff {m : ℕ} [NeZero m] (C : Coloring m) (c : Fin 3) :
    C.IsHamilton c ↔ IsSingleCycle (returnMap (C.perm c) (layerS_coloring_perm C c)) := by
  have hEq : returnMap (C.perm c) (layerS_coloring_perm C c) = (returnPerm C c) :=
    funext fun z ↦ (returnPerm_apply C c z).symm
  rw [hEq]
  exact returnPerm_isSingleCycle_iff C c

/-- The layer subtype `P_t = {v : Vertex m // layerS v = t}`. -/
abbrev layerPred (m : ℕ) (t : ZMod m) : Type :=
  {v : Vertex m // layerS v = t}

/-- Explicit parametrization of the layer `layerPred m t` by `(ZMod m × ZMod m)`. -/
def layerEquiv (m : ℕ) (t : ZMod m) : (ZMod m × ZMod m) ≃ layerPred m t where
  toFun z := ⟨(z.1, t - z.1 - z.2, z.2), by simp only [layerS_def]; ring⟩
  invFun v := (v.1.1, v.1.2.2)
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    rcases v with ⟨⟨i, j, k⟩, hv⟩
    have hj : t - i - k = j := by
      have hlayer : i + j + k = t := hv
      rw [← hlayer]
      ring
    exact Prod.ext rfl (Prod.ext hj rfl)

/-- Every layer `layerPred m t` has cardinality `m ^ 2` when `1 ≤ m`. -/
theorem card_layerPred {m : ℕ} [NeZero m] (t : ZMod m) :
    Fintype.card (layerPred m t) = m ^ 2 := by
  rw [← Fintype.card_congr (layerEquiv m t)]
  simp [ZMod.card, sq]

/-- The layer transition map `P_t → P_{t+1}` induced by a layer-incrementing map `f`. -/
def layerMap {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (t : ZMod m) (v : {v : Vertex m // layerS v = t}) : {v : Vertex m // layerS v = t + 1} :=
  ⟨f v.1, by rw [hf, v.2]⟩

/-- Definitional unfolding of `layerMap`. -/
lemma layerMap_def {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (t : ZMod m) (v : {v : Vertex m // layerS v = t}) :
    layerMap f hf t v = ⟨f v.1, by rw [hf, v.2]⟩ := rfl

/-- Underlying vertex of `layerMap f hf t v`. -/
@[simp, grind =] theorem coe_layerMap_apply {m : ℕ} (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (t : ZMod m) (v : {v : Vertex m // layerS v = t}) :
    ((layerMap f hf t v : {v : Vertex m // layerS v = t + 1}) : Vertex m) = f v.1 := rfl

private def layerCast {m : ℕ} {t₁ t₂ : ZMod m} (h : t₁ = t₂) :
    {v : Vertex m // layerS v = t₁} ≃ {v : Vertex m // layerS v = t₂} :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [h]

private def layerIter {m : ℕ} (f : Vertex m → Vertex m) (hf : ∀ v, layerS (f v) = layerS v + 1)
    (k : ℕ) (t : ZMod m) (v : {v : Vertex m // layerS v = t}) :
    {v : Vertex m // layerS v = t + k} :=
  ⟨(f^[k]) v.1, by rw [layerS_iterate f hf k v.1, v.2]⟩

private lemma bijective_of_comp_layer {m : ℕ} [NeZero m] {t₁ t₂ t₃ : ZMod m}
    (g : layerPred m t₂ → layerPred m t₃) (h : layerPred m t₁ → layerPred m t₂)
    (hcomp : Function.Bijective (g ∘ h)) :
    Function.Bijective h ∧ Function.Bijective g := by
  have hh_bij : Function.Bijective h :=
    (Fintype.bijective_iff_injective_and_card h).mpr
      ⟨Function.Injective.of_comp hcomp.injective, by rw [card_layerPred, card_layerPred]⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨Function.Surjective.of_comp hcomp.surjective, by rw [card_layerPred, card_layerPred]⟩
  exact ⟨hh_bij, hg_bij⟩

/-- For `1 ≤ m`, if the return map `returnMap f hf` on `P₀` is bijective, then every induced
layer transition map `layerMap f hf t` (`t : ZMod m`) is bijective. -/
theorem layerMaps_bijective_of_returnMap_bijective {m : ℕ} [NeZero m] (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (hret : Function.Bijective (returnMap f hf))
    (t : ZMod m) : Function.Bijective (layerMap f hf t) := by
  have hm0 : (0 : ZMod m) + (m : ZMod m) = 0 := by simp
  have hiter_eq :
      layerIter f hf m 0 =
        (layerCast hm0).symm.toFun ∘ (p0Param m).toFun ∘ returnMap f hf ∘
          (p0Param m).symm.toFun := by
    funext v
    apply Subtype.ext
    change (f^[m]) v.1 = (p0Param m (returnMap f hf ((p0Param m).symm v))).1
    rw [p0Param_returnMap, (p0Param m).apply_symm_apply]
  have hiter_m_bij : Function.Bijective (layerIter f hf m 0) := by
    rw [hiter_eq]
    exact (layerCast hm0).symm.bijective.comp
      ((p0Param m).bijective.comp (hret.comp (p0Param m).symm.bijective))
  let a := t.val
  have ha_lt : a < m := ZMod.val_lt t
  let b := m - a
  have hab : a + b = m := Nat.add_sub_of_le ha_lt.le
  have h_ab : (0 : ZMod m) + (m : ZMod m) = ((0 : ZMod m) + a) + b := by
    rw [← hab]
    push_cast
    ring
  have hcomp_ab :
      (layerCast h_ab).toFun ∘ layerIter f hf m 0 =
        layerIter f hf b ((0 : ZMod m) + a) ∘ layerIter f hf a 0 := by
    funext v
    apply Subtype.ext
    simp [layerCast, layerIter, ← hab, add_comm a b, Function.iterate_add_apply]
  have hcomp_ab_bij :
      Function.Bijective (layerIter f hf b ((0 : ZMod m) + a) ∘ layerIter f hf a 0) := by
    rw [← hcomp_ab]
    exact (layerCast h_ab).bijective.comp hiter_m_bij
  have hiter_b_bij : Function.Bijective (layerIter f hf b ((0 : ZMod m) + a)) :=
    (bijective_of_comp_layer _ _ hcomp_ab_bij).2
  let c := b - 1
  have hbc : 1 + c = b := by omega
  have h_bc : ((0 : ZMod m) + a) + b = (((0 : ZMod m) + a) + 1) + c := by
    rw [← hbc]
    push_cast
    ring
  have hcomp_bc :
      (layerCast h_bc).toFun ∘ layerIter f hf b ((0 : ZMod m) + a) =
        layerIter f hf c (((0 : ZMod m) + a) + 1) ∘ layerMap f hf ((0 : ZMod m) + a) := by
    funext v
    apply Subtype.ext
    simp [layerCast, layerIter, layerMap, ← hbc, add_comm 1 c, Function.iterate_add_apply]
  have hcomp_bc_bij :
      Function.Bijective
        (layerIter f hf c (((0 : ZMod m) + a) + 1) ∘ layerMap f hf ((0 : ZMod m) + a)) := by
    rw [← hcomp_bc]
    exact (layerCast h_bc).bijective.comp hiter_b_bij
  have hmap_bij := (bijective_of_comp_layer _ _ hcomp_bc_bij).1
  have ha_eq : (0 : ZMod m) + (a : ZMod m) = t := by
    rw [zero_add, ZMod.natCast_zmod_val]
  rwa [← ha_eq]

/-- For `1 ≤ m`, if the return map `returnMap f hf` on `P₀` is bijective, then `f` is a
bijection on `Vertex m`. -/
theorem bijective_of_returnMap_bijective {m : ℕ} [NeZero m] (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (hret : Function.Bijective (returnMap f hf)) :
    Function.Bijective f := by
  have hlayers := layerMaps_bijective_of_returnMap_bijective f hf hret
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
  · have hS : layerS u = layerS v := by
      apply add_right_cancel (b := 1)
      rw [← hf u, ← hf v, huv]
    have hEq := (hlayers (layerS u)).injective
      (Subtype.ext huv : layerMap f hf (layerS u) ⟨u, rfl⟩ =
        layerMap f hf (layerS u) ⟨v, hS.symm⟩)
    exact congrArg Subtype.val hEq
  · obtain ⟨⟨u, _⟩, hu⟩ := (hlayers (layerS w - 1)).surjective ⟨w, by ring⟩
    exact ⟨u, congrArg Subtype.val hu⟩

/-- Variant of `bijective_of_returnMap_bijective` taking `1 ≤ m` explicitly instead of
`[NeZero m]`. -/
theorem bijective_of_returnMap_bijective_of_pos {m : ℕ} (hm : 1 ≤ m) (f : Vertex m → Vertex m)
    (hf : ∀ v, layerS (f v) = layerS v + 1) (hret : Function.Bijective (returnMap f hf)) :
    Function.Bijective f := by
  have : NeZero m := ⟨by omega⟩
  exact bijective_of_returnMap_bijective f hf hret

/-- For `1 ≤ m`, a direction assignment `δ` is a valid coloring (`δ.IsColoring`) whenever all
three induced return maps `returnMap (δ.colorMap c) (layerS_colorMap δ c)` are bijective. -/
theorem DirectionAssignment.isColoring_of_returnMap_bijective {m : ℕ} (hm : 1 ≤ m)
    (δ : DirectionAssignment m)
    (h : ∀ c : Fin 3, Function.Bijective (returnMap (δ.colorMap c) (layerS_colorMap δ c))) :
    δ.IsColoring :=
  fun c ↦ bijective_of_returnMap_bijective_of_pos hm (δ.colorMap c) (layerS_colorMap δ c) (h c)

end ReturnReduction

/-! ### 5. The Standard Two-Dimensional Odometer -/

section Odometer

/-- First coordinate of the `k`-th iterate of `odometer m`. -/
theorem odometer_iterate_fst (m k : ℕ) (z : ZMod m × ZMod m) :
    (((odometer m)^[k]) z).1 = z.1 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', odometer_fst, ih, Nat.cast_succ, add_assoc]

/-- Second coordinate of the `k`-th iterate of `odometer m`. -/
theorem odometer_iterate_snd (m k : ℕ) (z : ZMod m × ZMod m) :
    (((odometer m)^[k]) z).2 =
      z.2 + ∑ i ∈ Finset.range k, if z.1 + (i : ZMod m) = 0 then (1 : ZMod m) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', odometer_snd, ih, odometer_iterate_fst,
      Finset.sum_range_succ, add_assoc]

/-- Iterating `odometer m` for `m` steps advances the second coordinate by `1` while keeping the
first coordinate unchanged. -/
theorem odometer_iterate_m {m : ℕ} [NeZero m] (z : ZMod m × ZMod m) :
    ((odometer m)^[m]) z = (z.1, z.2 + 1) := by
  apply Prod.ext
  · rw [odometer_iterate_fst, ZMod.natCast_self, add_zero]
  · rw [odometer_iterate_snd]
    have hsum :
        ∑ i ∈ Finset.range m, (if z.1 + (i : ZMod m) = 0 then (1 : ZMod m) else 0) = 1 := by
      have hmem : (-z.1).val ∈ Finset.range m := Finset.mem_range.mpr (ZMod.val_lt (-z.1))
      rw [Finset.sum_eq_single (-z.1).val]
      · simp
      · intro i hi hne
        have hzero : z.1 + (i : ZMod m) ≠ 0 := by
          intro h
          have hi_eq : (i : ZMod m) = -z.1 := eq_neg_of_add_eq_zero_right h
          have hval : i = (-z.1).val := by
            have := congrArg ZMod.val hi_eq
            rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at this
          exact hne hval
        simp [hzero]
      · intro hnot
        exact (hnot hmem).elim
    rw [hsum]

/-- Iterating `odometer m` for `k * m` steps adds `(k : ZMod m)` to the second coordinate. -/
theorem odometer_iterate_mul_m {m : ℕ} [NeZero m] (k : ℕ) (z : ZMod m × ZMod m) :
    ((odometer m)^[k * m]) z = (z.1, z.2 + k) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, odometer_iterate_m, ih, Nat.cast_succ,
      add_assoc, add_comm (1 : ZMod m) (k : ZMod m)]

/-- For `1 ≤ m`, `odometer m` is a single `m ^ 2`-cycle on `ZMod m × ZMod m`. -/
theorem odometer_isSingleCycle {m : ℕ} (hm : 1 ≤ m) : IsSingleCycle (odometer m) := by
  have : NeZero m := ⟨by omega⟩
  refine isSingleCycle_of_forall_exists_iterate fun x y ↦ ?_
  let r : ℕ := (y.1 - x.1).val
  let z : ZMod m × ZMod m := ((odometer m)^[r]) x
  have hz1 : z.1 = y.1 := by
    change (((odometer m)^[r]) x).1 = y.1
    rw [odometer_iterate_fst]
    simp [r]
  let k : ℕ := (y.2 - z.2).val
  refine ⟨k * m + r, ?_⟩
  rw [Function.iterate_add_apply]
  change ((odometer m)^[k * m]) z = y
  rw [odometer_iterate_mul_m, hz1]
  ext
  · rfl
  · simp [k]

/-- For any `m : ℕ`, `odometer m` is a bijection on `ZMod m × ZMod m`. -/
theorem odometer_bijective (m : ℕ) : Function.Bijective (odometer m) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h1 : x.1 = y.1 := add_right_cancel (congrArg Prod.fst hxy)
    have h2 : x.2 = y.2 := by
      have hsnd := congrArg Prod.snd hxy
      simp only [odometer_snd, h1] at hsnd
      exact add_right_cancel hsnd
    exact Prod.ext h1 h2
  · refine ⟨(y.1 - 1, y.2 - if y.1 - 1 = 0 then 1 else 0), ?_⟩
    ext <;> simp [odometer_def]

/-- For `1 ≤ m`, every point in `ZMod m × ZMod m` has minimal period `m ^ 2` under `odometer m`.
-/
theorem odometer_minimalPeriod {m : ℕ} (hm : 1 ≤ m) (z : ZMod m × ZMod m) :
    Function.minimalPeriod (odometer m) z = m ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  have hsc := odometer_isSingleCycle hm
  let σ : Equiv.Perm (ZMod m × ZMod m) := Equiv.ofBijective (odometer m) hsc.bijective
  have hEq : (σ : ZMod m × ZMod m → ZMod m × ZMod m) = odometer m := rfl
  rw [← hEq, Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ
    (fun y ↦ hsc.sameCycle z y) z, Nat.card_eq_fintype_card]
  simp [ZMod.card, sq]

end Odometer

end Papers.arxiv_2603_24708
