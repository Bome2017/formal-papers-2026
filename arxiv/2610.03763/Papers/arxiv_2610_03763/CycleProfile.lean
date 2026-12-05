module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03763.CutBasics
public import Mathlib.Data.Finset.Sort

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Primitive Lattice Rays, Residue Count, and Torus 1-Chain Intersection

This module formalizes the step lattice `\Lambda_D` for two-generator Cayley digraphs on
`ZMod q` with consecutive differences `D` and `D + 1`, its primitive rays and multiplicities,
the exact residue count identity (`lem:residue-count`), and the discrete torus 1-chain
intersection-determinant identity used in the cut-surgery proof of the cycle profile.

## Main declarations

* `Papers.arxiv_2610_03763.stepLattice`, `Papers.arxiv_2610_03763.vecLen`,
  `Papers.arxiv_2610_03763.IsPrimitiveInStepLattice`,
  `Papers.arxiv_2610_03763.internalPrimitiveRays`,
  `Papers.arxiv_2610_03763.rayMultiplicity`, `Papers.arxiv_2610_03763.allPrimitiveRays`,
  `Papers.arxiv_2610_03763.rayWeights`:
  the step lattice `\Lambda_D`, vector length `\mathcal{L}`, primitive vectors, ordered internal
  rays `U_1, ..., U_k`, multiplicities `H_i`, and boundary rays.
* `Papers.arxiv_2610_03763.internalStepLatticePoints`,
  `Papers.arxiv_2610_03763.card_internalStepLattice_eq`,
  `Papers.arxiv_2610_03763.total_multiplicity_eq`:
  exact residue count for internal lattice points and total multiplicity identity.
* `Papers.arxiv_2610_03763.IsClosedOneChain`, `Papers.arxiv_2610_03763.chainDisp`,
  `Papers.arxiv_2610_03763.torusIntersection`,
  `Papers.arxiv_2610_03763.q_mul_torusIntersection_eq_det`:
  discrete torus 1-chains and the algebraic intersection-determinant identity.

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
* `\label{eq:lattice}`: `stepLattice`, `vecLen`, `IsPrimitiveInStepLattice`,
  `internalPrimitiveRays`, `rayMultiplicity`, `allPrimitiveRays`, `rayWeights`.
* `\label{app:profile}` (torus covolume and intersection number): `index_stepLattice`,
  `IsClosedOneChain`, `chainDisp`, `chainDisp_mem_stepLattice`, `torusIntersection`,
  `q_mul_torusIntersection_eq_det`.
* `\label{lem:residue-count}`, `\label{eq:total-multiplicity}`:
  `card_internalStepLattice_eq`, `total_multiplicity_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_03763

/-! ### Section 1: Step Lattice, Vector Length, and Primitive Rays -/

section StepLattice

private lemma fst_nsmul (k : ℕ) (u : ℤ × ℤ) : (k • u).1 = (k : ℤ) * u.1 := by
  simp [nsmul_eq_mul]

private lemma snd_nsmul (k : ℕ) (u : ℤ × ℤ) : (k • u).2 = (k : ℤ) * u.2 := by
  simp [nsmul_eq_mul]

/-- The step lattice `\Lambda_D = {(x, y) \in \mathbb{Z}^2 : D x + (D + 1) y \equiv 0 \pmod q}`.
-/
def stepLattice (q : ℕ) (D : ZMod q) : AddSubgroup (ℤ × ℤ) where
  carrier := {u : ℤ × ℤ | (u.1 : ZMod q) * D + (u.2 : ZMod q) * (D + 1) = 0}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Int.cast_add] at hu hv ⊢
    calc
      ((u.1 : ZMod q) + v.1) * D + ((u.2 : ZMod q) + v.2) * (D + 1)
          = ((u.1 : ZMod q) * D + (u.2 : ZMod q) * (D + 1)) +
            ((v.1 : ZMod q) * D + (v.2 : ZMod q) * (D + 1)) := by ring
      _ = 0 := by rw [hu, hv, add_zero]
  neg_mem' := fun {u} hu ↦ by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg] at hu ⊢
    calc
      (-(u.1 : ZMod q)) * D + (-(u.2 : ZMod q)) * (D + 1)
          = -((u.1 : ZMod q) * D + (u.2 : ZMod q) * (D + 1)) := by ring
      _ = 0 := by rw [hu, neg_zero]

/-- Definitional unfolding of `stepLattice`. -/
lemma stepLattice_def (q : ℕ) (D : ZMod q) :
    (stepLattice q D : Set (ℤ × ℤ)) =
      {u : ℤ × ℤ | (u.1 : ZMod q) * D + (u.2 : ZMod q) * (D + 1) = 0} := rfl

/-- Membership characterization for `stepLattice q D`. -/
@[simp, grind =] theorem mem_stepLattice_iff {q : ℕ} {D : ZMod q} {u : ℤ × ℤ} :
    u ∈ stepLattice q D ↔ (u.1 : ZMod q) * D + (u.2 : ZMod q) * (D + 1) = 0 := .rfl

/-- Any two vectors in `stepLattice q D` have determinant divisible by `q`. -/
theorem dvd_det_of_mem_stepLattice {q : ℕ} {D : ZMod q} {u v : ℤ × ℤ}
    (hu : u ∈ stepLattice q D) (hv : v ∈ stepLattice q D) :
    (q : ℤ) ∣ u.1 * v.2 - u.2 * v.1 := by
  rw [mem_stepLattice_iff] at hu hv
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
  push_cast
  have hD : ((u.1 : ZMod q) * v.2 - u.2 * v.1) * D =
      ((u.1 : ZMod q) * D + u.2 * (D + 1)) * v.2 -
        ((v.1 : ZMod q) * D + v.2 * (D + 1)) * u.2 := by ring
  have hD1 : ((u.1 : ZMod q) * v.2 - u.2 * v.1) * (D + 1) =
      ((v.1 : ZMod q) * D + v.2 * (D + 1)) * u.1 -
        ((u.1 : ZMod q) * D + u.2 * (D + 1)) * v.1 := by ring
  rw [hu, hv] at hD hD1
  calc
    (u.1 : ZMod q) * v.2 - u.2 * v.1
        = ((u.1 : ZMod q) * v.2 - u.2 * v.1) * (D + 1) -
          ((u.1 : ZMod q) * v.2 - u.2 * v.1) * D := by ring
    _ = 0 := by rw [hD1, hD]; ring

/-- The step lattice `stepLattice q D` has index (covolume) `q` in `ℤ × ℤ`. -/
theorem index_stepLattice (q : ℕ) [NeZero q] (D : ZMod q) : (stepLattice q D).index = q := by
  let φ : (ℤ × ℤ) →+ ZMod q :=
    { toFun := fun u ↦ (u.1 : ZMod q) * D + (u.2 : ZMod q) * (D + 1)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
  have hker : φ.ker = stepLattice q D := by ext u; simp [φ, mem_stepLattice_iff]
  have hsurj : Function.Surjective φ := fun r ↦ ⟨(-(r.val : ℤ), (r.val : ℤ)), by
    change ((-(r.val : ℤ) : ℤ) : ZMod q) * D + ((r.val : ℤ) : ZMod q) * (D + 1) = r
    push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
  rw [← hker, AddSubgroup.index,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Length form `\mathcal{L}(x, y) = x + y` on `ℤ × ℤ`. -/
def vecLen (u : ℤ × ℤ) : ℤ := u.1 + u.2

/-- Definitional unfolding of `vecLen`. -/
lemma vecLen_def (u : ℤ × ℤ) : vecLen u = u.1 + u.2 := rfl

/-- Additivity of `vecLen`. -/
@[simp] theorem vecLen_add (u v : ℤ × ℤ) : vecLen (u + v) = vecLen u + vecLen v := by
  simp only [vecLen, Prod.fst_add, Prod.snd_add]; ring

/-- Scalar multiplication of `vecLen` by a natural number. -/
theorem vecLen_nsmul (k : ℕ) (u : ℤ × ℤ) : vecLen (k • u) = k * vecLen u := by
  simp only [vecLen, fst_nsmul, snd_nsmul]; ring

/-- A vector `u` is primitive in `stepLattice q D` if it is a nonzero lattice vector that cannot
be written as `k • v` for any `v ∈ stepLattice q D` and `k ≥ 2`. -/
def IsPrimitiveInStepLattice (q : ℕ) (D : ZMod q) (u : ℤ × ℤ) : Prop :=
  u ∈ stepLattice q D ∧ u ≠ 0 ∧
    ∀ (k : ℕ) (v : ℤ × ℤ), 1 ≤ k → v ∈ stepLattice q D → u = k • v → k = 1

/-- Definitional unfolding of `IsPrimitiveInStepLattice`. -/
lemma isPrimitiveInStepLattice_def (q : ℕ) (D : ZMod q) (u : ℤ × ℤ) :
    IsPrimitiveInStepLattice q D u =
      (u ∈ stepLattice q D ∧ u ≠ 0 ∧
        ∀ (k : ℕ) (v : ℤ × ℤ), 1 ≤ k → v ∈ stepLattice q D → u = k • v → k = 1) := rfl

/-- Characterization of `IsPrimitiveInStepLattice`. -/
@[simp, grind =] theorem isPrimitiveInStepLattice_iff {q : ℕ} {D : ZMod q}
    {u : ℤ × ℤ} :
    IsPrimitiveInStepLattice q D u ↔
      u ∈ stepLattice q D ∧ u ≠ 0 ∧
        ∀ (k : ℕ) (v : ℤ × ℤ), 1 ≤ k → v ∈ stepLattice q D → u = k • v → k = 1 := .rfl

/-- Every nonzero first-quadrant vector in `stepLattice q D` factors as `m • v` with `m ≥ 1` and
`v` a first-quadrant primitive vector in `stepLattice q D`. -/
theorem exists_primitive_smul {q : ℕ} {D : ZMod q} {u : ℤ × ℤ}
    (hu : u ∈ stepLattice q D) (hx : 0 ≤ u.1) (hy : 0 ≤ u.2) (hne : u ≠ 0) :
    ∃ (m : ℕ) (v : ℤ × ℤ), 1 ≤ m ∧ IsPrimitiveInStepLattice q D v ∧
      0 ≤ v.1 ∧ 0 ≤ v.2 ∧ u = m • v := by
  have hlen_pos : 0 < (u.1 + u.2).toNat := by
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rcases eq_or_lt_of_le hy with hy0 | hypos
      · exact False.elim (hne (Prod.ext hx0.symm hy0.symm))
      · omega
    · omega
  induction hN : (u.1 + u.2).toNat using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hprim : IsPrimitiveInStepLattice q D u
    · exact ⟨1, u, le_rfl, hprim, hx, hy, (one_nsmul u).symm⟩
    · simp only [IsPrimitiveInStepLattice, hu, ne_eq, hne, not_false_eq_true, true_and,
        not_forall] at hprim
      rcases hprim with ⟨k, v, hk1, hv, huv, hk_ne⟩
      have hk2 : 2 ≤ k := by omega
      have hfst : u.1 = (k : ℤ) * v.1 := by simpa [fst_nsmul] using congrArg Prod.fst huv
      have hsnd : u.2 = (k : ℤ) * v.2 := by simpa [snd_nsmul] using congrArg Prod.snd huv
      have hvx : 0 ≤ v.1 := by nlinarith
      have hvy : 0 ≤ v.2 := by nlinarith
      have hvne : v ≠ 0 := fun hv0 ↦ hne (by rw [huv, hv0, smul_zero])
      have hlen_v_pos : 0 < (v.1 + v.2).toNat := by
        rcases eq_or_lt_of_le hvx with hvx0 | _
        · rcases eq_or_lt_of_le hvy with hvy0 | _
          · exact False.elim (hvne (Prod.ext hvx0.symm hvy0.symm))
          · omega
        · omega
      have hlen_lt : (v.1 + v.2).toNat < n := by
        rw [← hN]
        have hcast : ((u.1 + u.2).toNat : ℤ) = ((k * (v.1 + v.2).toNat : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          linarith
        have : (u.1 + u.2).toNat = k * (v.1 + v.2).toNat := Int.ofNat.inj hcast
        nlinarith
      obtain ⟨m, w, hm1, hwprim, hwx, hwy, hvw⟩ :=
        ih (v.1 + v.2).toNat hlen_lt hv hvx hvy hvne hlen_v_pos rfl
      exact ⟨k * m, w, by nlinarith, hwprim, hwx, hwy, by rw [huv, hvw, smul_smul]⟩

/-- Uniqueness of primitive factorization for lattice vectors. -/
theorem primitive_smul_unique {q : ℕ} {D : ZMod q} {m₁ m₂ : ℕ} {v₁ v₂ : ℤ × ℤ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hv₁ : IsPrimitiveInStepLattice q D v₁) (hv₂ : IsPrimitiveInStepLattice q D v₂)
    (heq : m₁ • v₁ = m₂ • v₂) : m₁ = m₂ ∧ v₁ = v₂ := by
  let g := Nat.gcd m₁ m₂
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left m₂ (by omega)
  let a := m₁ / g
  let b := m₂ / g
  have ha : m₁ = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)).symm
  have hb : m₂ = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)).symm
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.gcd_le_left m₂ hm₁) hgpos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.gcd_le_right m₁ hm₂) hgpos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hgpos
  have hab_eq : a • v₁ = b • v₂ := by
    have h1 : g • (a • v₁) = g • (b • v₂) := by
      rw [← mul_nsmul, ← mul_nsmul, mul_comm a g, mul_comm b g, ← ha, ← hb, heq]
    ext
    · exact mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
        (by simpa [fst_nsmul] using congrArg Prod.fst h1)
    · exact mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
        (by simpa [snd_nsmul] using congrArg Prod.snd h1)
  have hcop_int : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd1 : (a : ℤ) ∣ v₂.1 := hcop_int.dvd_of_dvd_mul_left ⟨v₁.1, by
    simpa [fst_nsmul] using (congrArg Prod.fst hab_eq).symm⟩
  have hdvd2 : (a : ℤ) ∣ v₂.2 := hcop_int.dvd_of_dvd_mul_left ⟨v₁.2, by
    simpa [snd_nsmul] using (congrArg Prod.snd hab_eq).symm⟩
  let w : ℤ × ℤ := (v₂.1 / (a : ℤ), v₂.2 / (a : ℤ))
  have haw : a • w = v₂ := by
    ext
    · simpa [w, fst_nsmul] using Int.mul_ediv_cancel' hdvd1
    · simpa [w, snd_nsmul] using Int.mul_ediv_cancel' hdvd2
  have hbw : b • w = v₁ := by
    have h1 : a • (b • w) = a • v₁ := by
      rw [← mul_nsmul, mul_comm b a, mul_nsmul, haw, hab_eq]
    ext
    · exact mul_left_cancel₀ (by positivity : (a : ℤ) ≠ 0)
        (by simpa [fst_nsmul] using congrArg Prod.fst h1)
    · exact mul_left_cancel₀ (by positivity : (a : ℤ) ≠ 0)
        (by simpa [snd_nsmul] using congrArg Prod.snd h1)
  have hw_mem : w ∈ stepLattice q D := by
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      simpa [Nat.Coprime.gcd_eq_one hcop] using Nat.gcd_eq_gcd_ab a b
    have hw_eq : w = Nat.gcdA a b • v₂ + Nat.gcdB a b • v₁ := by
      rw [← haw, ← hbw]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc
          w.1 = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) * w.1 := by rw [← hbez, one_mul]
          _ = Nat.gcdA a b * ((a : ℤ) * w.1) + Nat.gcdB a b * ((b : ℤ) * w.1) := by ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc
          w.2 = ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) * w.2 := by rw [← hbez, one_mul]
          _ = Nat.gcdA a b * ((a : ℤ) * w.2) + Nat.gcdB a b * ((b : ℤ) * w.2) := by ring
    rw [hw_eq]
    exact (stepLattice q D).add_mem ((stepLattice q D).zsmul_mem hv₂.1 _)
      ((stepLattice q D).zsmul_mem hv₁.1 _)
  have ha1 : a = 1 := hv₂.2.2 a w ha_pos hw_mem haw.symm
  have hb1 : b = 1 := hv₁.2.2 b w hb_pos hw_mem hbw.symm
  exact ⟨by rw [ha, hb, ha1, hb1], by simpa [ha1, hb1] using hab_eq⟩

/-- Two first-quadrant primitive vectors in `stepLattice q D` with zero determinant are equal. -/
theorem eq_of_isPrimitiveInStepLattice_of_det_eq_zero {q : ℕ} {D : ZMod q}
    {u v : ℤ × ℤ} (hu : IsPrimitiveInStepLattice q D u) (hv : IsPrimitiveInStepLattice q D v)
    (hux : 0 ≤ u.1) (huy : 0 ≤ u.2) (hvx : 0 ≤ v.1) (hvy : 0 ≤ v.2)
    (hdet : u.1 * v.2 = u.2 * v.1) : u = v := by
  by_cases hux0 : u.1 = 0
  · have huy_pos : 0 < u.2 :=
      lt_of_le_of_ne huy fun h ↦ hu.2.1 (Prod.ext hux0 h.symm)
    have hvx0 : v.1 = 0 := by nlinarith
    have hvy_pos : 0 < v.2 :=
      lt_of_le_of_ne hvy fun h ↦ hv.2.1 (Prod.ext hvx0 h.symm)
    have heq : v.2.toNat • u = u.2.toNat • v := by
      ext
      · rw [fst_nsmul, fst_nsmul, hux0, hvx0, mul_zero, mul_zero]
      · rw [snd_nsmul, snd_nsmul, Int.toNat_of_nonneg huy, Int.toNat_of_nonneg hvy, mul_comm]
    exact (primitive_smul_unique (by omega) (by omega) hu hv heq).2
  · have hux_pos : 0 < u.1 := lt_of_le_of_ne hux (Ne.symm hux0)
    have hvx_pos : 0 < v.1 := by
      by_contra hle
      have hvx0 : v.1 = 0 := by omega
      have hvy_pos : 0 < v.2 :=
        lt_of_le_of_ne hvy fun h ↦ hv.2.1 (Prod.ext hvx0 h.symm)
      nlinarith
    have heq : v.1.toNat • u = u.1.toNat • v := by
      ext
      · rw [fst_nsmul, fst_nsmul, Int.toNat_of_nonneg hux, Int.toNat_of_nonneg hvx, mul_comm]
      · rw [snd_nsmul, snd_nsmul, Int.toNat_of_nonneg hux, Int.toNat_of_nonneg hvx]
        linarith
    exact (primitive_smul_unique (by omega) (by omega) hu hv heq).2

private lemma div_gcd_dvd_of_mul_zmod_eq_zero {q : ℕ} [NeZero q] (a : ZMod q) {x : ℕ}
    (hx : (x : ZMod q) * a = 0) : q / Nat.gcd q a.val ∣ x := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set d := Nat.gcd q a.val
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left a.val hqpos
  have hdvd : q ∣ x * a.val := by
    apply Int.ofNat_dvd.mp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hx
  have hcop : Nat.Coprime (q / d) (a.val / d) := Nat.coprime_div_gcd_div_gcd hdpos
  have hmul : (q / d) * d ∣ x * ((a.val / d) * d) := by
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left q a.val),
      Nat.div_mul_cancel (Nat.gcd_dvd_right q a.val)]
  rcases hmul with ⟨k, hk⟩
  exact hcop.dvd_of_dvd_mul_right ⟨k, Nat.eq_of_mul_eq_mul_right hdpos (by nlinarith)⟩

private lemma div_gcd_mul_zmod_eq_zero {q : ℕ} [NeZero q] (a : ZMod q) :
    ((q / Nat.gcd q a.val : ℕ) : ZMod q) * a = 0 := by
  nth_rw 2 [← ZMod.natCast_zmod_val a]
  rw [← Nat.cast_mul]
  have hdvd : q ∣ (q / Nat.gcd q a.val) * a.val := ⟨a.val / Nat.gcd q a.val, by
    calc
      (q / Nat.gcd q a.val) * a.val
          = (q / Nat.gcd q a.val) * (Nat.gcd q a.val * (a.val / Nat.gcd q a.val)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right q a.val)]
      _ = q * (a.val / Nat.gcd q a.val) := by
            rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left q a.val)]⟩
  have hz : (((((q / Nat.gcd q a.val) * a.val : ℕ) : ℤ) : ZMod q)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.natCast_dvd_natCast.mpr hdvd)
  rw [Int.cast_natCast] at hz
  exact hz

/-- Every positive `y`-axis vector `(0, y)` in `stepLattice q D` is a positive multiple of
`(0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ))`. -/
theorem yAxis_smul_of_mem_stepLattice {q : ℕ} [NeZero q] {D : ZMod q} {y : ℤ}
    (hy : 0 < y) (hmem : (0, y) ∈ stepLattice q D) :
    ∃ m : ℕ, 1 ≤ m ∧ (0, y) = m • (0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) := by
  rw [mem_stepLattice_iff] at hmem
  simp only [Int.cast_zero, zero_mul, zero_add] at hmem
  have hy_nat : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy.le
  obtain ⟨m, hm⟩ := div_gcd_dvd_of_mul_zmod_eq_zero (D + 1)
    (by rw [← Int.cast_natCast, hy_nat]; exact hmem : ((y.toNat : ℕ) : ZMod q) * (D + 1) = 0)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm; omega
  refine ⟨m, hm1, Prod.ext (by simp) ?_⟩
  simp only [nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast]
  rw [← hy_nat, hm, Nat.cast_mul, mul_comm]

/-- The positive `y`-axis vector `(0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ))` is primitive in
`stepLattice q D`. -/
theorem isPrimitiveInStepLattice_yAxis (q : ℕ) [NeZero q] (D : ZMod q) :
    IsPrimitiveInStepLattice q D (0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set d := Nat.gcd q (D + 1).val
  have hb_pos : (0 : ℤ) < ((q / d : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hqpos)
  refine ⟨by
    rw [mem_stepLattice_iff]
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast]
    exact div_gcd_mul_zmod_eq_zero (D + 1),
    fun h0 ↦ by have := congrArg Prod.snd h0; simp only [Prod.snd_zero] at this; omega, ?_⟩
  intro k v hk1 hv huv
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  rw [fst_nsmul] at h1; rw [snd_nsmul] at h2
  have hv1 : v.1 = 0 := by nlinarith
  have hv2_pos : 0 < v.2 := by nlinarith
  have hv_eq : (0, v.2) = v := Prod.ext hv1.symm rfl
  obtain ⟨m, hm1, hm_eq⟩ := yAxis_smul_of_mem_stepLattice hv2_pos (hv_eq.symm ▸ hv)
  have h3 := congrArg Prod.snd hm_eq
  simp only [nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast] at h3
  have hkm : (k : ℤ) * (m : ℤ) = 1 := by
    refine mul_right_cancel₀ hb_pos.ne' ?_
    calc
      (k : ℤ) * (m : ℤ) * ((q / d : ℕ) : ℤ) = (k : ℤ) * v.2 := by
        rw [h3]; dsimp only [d]; ring
      _ = 1 * ((q / d : ℕ) : ℤ) := by linarith
  nlinarith

/-- Every positive `x`-axis vector `(x, 0)` in `stepLattice q D` is a positive multiple of
`(((q / Nat.gcd q D.val : ℕ) : ℤ), 0)`. -/
theorem xAxis_smul_of_mem_stepLattice {q : ℕ} [NeZero q] {D : ZMod q} {x : ℤ}
    (hx : 0 < x) (hmem : (x, 0) ∈ stepLattice q D) :
    ∃ m : ℕ, 1 ≤ m ∧ (x, 0) = m • (((q / Nat.gcd q D.val : ℕ) : ℤ), 0) := by
  rw [mem_stepLattice_iff] at hmem
  simp only [Int.cast_zero, zero_mul, add_zero] at hmem
  have hx_nat : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx.le
  obtain ⟨m, hm⟩ := div_gcd_dvd_of_mul_zmod_eq_zero D
    (by rw [← Int.cast_natCast, hx_nat]; exact hmem : ((x.toNat : ℕ) : ZMod q) * D = 0)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm; omega
  refine ⟨m, hm1, Prod.ext ?_ (by simp)⟩
  simp only [nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast]
  rw [← hx_nat, hm, Nat.cast_mul, mul_comm]

/-- The positive `x`-axis vector `(((q / Nat.gcd q D.val : ℕ) : ℤ), 0)` is primitive in
`stepLattice q D`. -/
theorem isPrimitiveInStepLattice_xAxis (q : ℕ) [NeZero q] (D : ZMod q) :
    IsPrimitiveInStepLattice q D (((q / Nat.gcd q D.val : ℕ) : ℤ), 0) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set d := Nat.gcd q D.val
  have hb_pos : (0 : ℤ) < ((q / d : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hqpos)
  refine ⟨by
    rw [mem_stepLattice_iff]
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_natCast]
    exact div_gcd_mul_zmod_eq_zero D,
    fun h0 ↦ by have := congrArg Prod.fst h0; simp only [Prod.fst_zero] at this; omega, ?_⟩
  intro k v hk1 hv huv
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  rw [fst_nsmul] at h1; rw [snd_nsmul] at h2
  have hv2 : v.2 = 0 := by nlinarith
  have hv1_pos : 0 < v.1 := by nlinarith
  have hv_eq : (v.1, 0) = v := Prod.ext rfl hv2.symm
  obtain ⟨m, hm1, hm_eq⟩ := xAxis_smul_of_mem_stepLattice hv1_pos (hv_eq.symm ▸ hv)
  have h3 := congrArg Prod.fst hm_eq
  simp only [nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast] at h3
  have hkm : (k : ℤ) * (m : ℤ) = 1 := by
    refine mul_right_cancel₀ hb_pos.ne' ?_
    calc
      (k : ℤ) * (m : ℤ) * ((q / d : ℕ) : ℤ) = (k : ℤ) * v.1 := by
        dsimp only [d]; rw [mul_assoc, ← h3]
      _ = 1 * ((q / d : ℕ) : ℤ) := by linarith
  nlinarith

/-- Multiplicity `H(u) = \lfloor (q - 1) / \mathcal{L}(u) \rfloor` of a first-quadrant lattice
vector `u`. -/
def rayMultiplicity (q : ℕ) (u : ℤ × ℤ) : ℕ := (q - 1) / (u.1 + u.2).toNat

/-- Definitional unfolding of `rayMultiplicity`. -/
lemma rayMultiplicity_def (q : ℕ) (u : ℤ × ℤ) :
    rayMultiplicity q u = (q - 1) / (u.1 + u.2).toNat := rfl

private lemma pred_div_div_gcd (q d : ℕ) (hq : 0 < q) (hd : d ∣ q) :
    (q - 1) / (q / d) = d - 1 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  set b := q / d
  have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd hq hd) hdpos
  have hqeq : d * b = q := Nat.mul_div_cancel' hd
  have h1 : d - 1 ≤ (q - 1) / b := (Nat.le_div_iff_mul_le hbpos).mpr (by
    rw [← hqeq, Nat.sub_mul, one_mul]; omega)
  have h2 : (q - 1) / b < d := (Nat.div_lt_iff_lt_mul hbpos).mpr (by
    rw [← hqeq]; exact Nat.sub_lt (Nat.mul_pos hdpos hbpos) zero_lt_one)
  omega

/-- The multiplicity of the primitive `y`-axis vector equals `Nat.gcd q (D + 1).val - 1`. -/
theorem rayMultiplicity_yAxis (q : ℕ) [NeZero q] (D : ZMod q) :
    rayMultiplicity q (0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ)) =
      Nat.gcd q (D + 1).val - 1 := by
  rw [rayMultiplicity_def, zero_add, Int.toNat_natCast]
  exact pred_div_div_gcd q (Nat.gcd q (D + 1).val) (Nat.pos_of_ne_zero (NeZero.ne q))
    (Nat.gcd_dvd_left q (D + 1).val)

/-- The multiplicity of the primitive `x`-axis vector equals `Nat.gcd q D.val - 1`. -/
theorem rayMultiplicity_xAxis (q : ℕ) [NeZero q] (D : ZMod q) :
    rayMultiplicity q (((q / Nat.gcd q D.val : ℕ) : ℤ), 0) = Nat.gcd q D.val - 1 := by
  rw [rayMultiplicity_def, add_zero, Int.toNat_natCast]
  exact pred_div_div_gcd q (Nat.gcd q D.val) (Nat.pos_of_ne_zero (NeZero.ne q))
    (Nat.gcd_dvd_left q D.val)

/-- Finset of internal primitive vectors in `stepLattice q D` of length at most `q - 1`. -/
noncomputable def internalPrimitiveRaySet (q : ℕ) (D : ZMod q) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Ico 1 q ×ˢ Finset.Ico 1 q).image
    fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))).filter
    fun u ↦ u.1 + u.2 ≤ (q : ℤ) - 1 ∧ IsPrimitiveInStepLattice q D u

/-- Membership characterization for `internalPrimitiveRaySet q D`. -/
theorem mem_internalPrimitiveRaySet_iff {q : ℕ} {D : ZMod q} {u : ℤ × ℤ} :
    u ∈ internalPrimitiveRaySet q D ↔
      0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ (q : ℤ) - 1 ∧ IsPrimitiveInStepLattice q D u := by
  classical
  simp only [internalPrimitiveRaySet, mem_filter, mem_image, mem_product, mem_Ico, Prod.exists]
  constructor
  · rintro ⟨⟨x, y, ⟨hx, hy⟩, rfl⟩, hlen, hprim⟩
    exact ⟨by omega, by omega, hlen, hprim⟩
  · rintro ⟨hx, hy, hlen, hprim⟩
    refine ⟨⟨u.1.toNat, u.2.toNat, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩,
      hlen, hprim⟩
    ext <;> simp [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le]

/-- The ordered list `U₁, ..., Uₖ` of internal primitive vectors in `stepLattice q D` with
`0 < x`, `0 < y`, and `x + y ≤ q - 1`, sorted strictly from the `y`-axis to the `x`-axis by
increasing `x / y`. -/
noncomputable def internalPrimitiveRays (q : ℕ) (D : ZMod q) : List (ℤ × ℤ) :=
  let S := internalPrimitiveRaySet q D
  let r : {u : ℤ × ℤ // u ∈ S} → {u : ℤ × ℤ // u ∈ S} → Prop :=
    fun a b ↦ a.1.1 * b.1.2 ≤ b.1.1 * a.1.2
  have htrans : IsTrans {u : ℤ × ℤ // u ∈ S} r := ⟨fun a b c h₁ h₂ ↦ by
    have ha := mem_internalPrimitiveRaySet_iff.mp a.2
    have hb := mem_internalPrimitiveRaySet_iff.mp b.2
    have hc := mem_internalPrimitiveRaySet_iff.mp c.2
    change a.1.1 * c.1.2 ≤ c.1.1 * a.1.2
    nlinarith [show a.1.1 * b.1.2 ≤ b.1.1 * a.1.2 from h₁,
      show b.1.1 * c.1.2 ≤ c.1.1 * b.1.2 from h₂]⟩
  have hanti : Std.Antisymm r := ⟨fun a b h₁ h₂ ↦ Subtype.ext <| by
    have ha := mem_internalPrimitiveRaySet_iff.mp a.2
    have hb := mem_internalPrimitiveRaySet_iff.mp b.2
    exact eq_of_isPrimitiveInStepLattice_of_det_eq_zero ha.2.2.2 hb.2.2.2
      ha.1.le ha.2.1.le hb.1.le hb.2.1.le
      ((le_antisymm (show a.1.1 * b.1.2 ≤ b.1.1 * a.1.2 from h₁)
        (show b.1.1 * a.1.2 ≤ a.1.1 * b.1.2 from h₂)).trans (mul_comm _ _))⟩
  have htot : Std.Total r := ⟨fun a b ↦ le_total (a.1.1 * b.1.2) (b.1.1 * a.1.2)⟩
  (@Finset.sort _ S.attach r inferInstance htrans hanti htot).map Subtype.val

/-- Membership characterization for `internalPrimitiveRays q D`. -/
theorem mem_internalPrimitiveRays_iff {q : ℕ} {D : ZMod q} {u : ℤ × ℤ} :
    u ∈ internalPrimitiveRays q D ↔
      0 < u.1 ∧ 0 < u.2 ∧ u.1 + u.2 ≤ (q : ℤ) - 1 ∧ IsPrimitiveInStepLattice q D u := by
  rw [internalPrimitiveRays, List.mem_map]
  constructor
  · rintro ⟨a, _, rfl⟩; exact mem_internalPrimitiveRaySet_iff.mp a.2
  · intro hu
    refine ⟨⟨u, mem_internalPrimitiveRaySet_iff.mpr hu⟩, ?_, rfl⟩
    rw [Finset.mem_sort]; exact Finset.mem_attach _ _

/-- `internalPrimitiveRays q D` contains no duplicate vectors. -/
theorem nodup_internalPrimitiveRays (q : ℕ) (D : ZMod q) :
    (internalPrimitiveRays q D).Nodup := by
  let S := internalPrimitiveRaySet q D
  let r : {u : ℤ × ℤ // u ∈ S} → {u : ℤ × ℤ // u ∈ S} → Prop :=
    fun a b ↦ a.1.1 * b.1.2 ≤ b.1.1 * a.1.2
  have htrans : IsTrans {u : ℤ × ℤ // u ∈ S} r := ⟨fun a b c h₁ h₂ ↦ by
    have ha := mem_internalPrimitiveRaySet_iff.mp a.2
    have hb := mem_internalPrimitiveRaySet_iff.mp b.2
    have hc := mem_internalPrimitiveRaySet_iff.mp c.2
    change a.1.1 * c.1.2 ≤ c.1.1 * a.1.2
    nlinarith [show a.1.1 * b.1.2 ≤ b.1.1 * a.1.2 from h₁,
      show b.1.1 * c.1.2 ≤ c.1.1 * b.1.2 from h₂]⟩
  have hanti : Std.Antisymm r := ⟨fun a b h₁ h₂ ↦ Subtype.ext <| by
    have ha := mem_internalPrimitiveRaySet_iff.mp a.2
    have hb := mem_internalPrimitiveRaySet_iff.mp b.2
    exact eq_of_isPrimitiveInStepLattice_of_det_eq_zero ha.2.2.2 hb.2.2.2
      ha.1.le ha.2.1.le hb.1.le hb.2.1.le
      ((le_antisymm (show a.1.1 * b.1.2 ≤ b.1.1 * a.1.2 from h₁)
        (show b.1.1 * a.1.2 ≤ a.1.1 * b.1.2 from h₂)).trans (mul_comm _ _))⟩
  have htot : Std.Total r := ⟨fun a b ↦ le_total (a.1.1 * b.1.2) (b.1.1 * a.1.2)⟩
  change ((@Finset.sort _ S.attach r inferInstance htrans hanti htot).map Subtype.val).Nodup
  exact (@Finset.sort_nodup _ S.attach r inferInstance htrans hanti htot).map Subtype.val_injective

/-- Consecutive and arbitrary pairs `u, v` in `internalPrimitiveRays q D` satisfy
`u.1 * v.2 < v.1 * u.2`, i.e. strictly increasing `x / y` from the `y`-axis to the `x`-axis. -/
theorem pairwise_internalPrimitiveRays (q : ℕ) (D : ZMod q) :
    (internalPrimitiveRays q D).Pairwise (fun u v ↦ u.1 * v.2 < v.1 * u.2) := by
  let S := internalPrimitiveRaySet q D
  let r : {u : ℤ × ℤ // u ∈ S} → {u : ℤ × ℤ // u ∈ S} → Prop :=
    fun a b ↦ a.1.1 * b.1.2 ≤ b.1.1 * a.1.2
  have htrans : IsTrans {u : ℤ × ℤ // u ∈ S} r := ⟨fun a b c h₁ h₂ ↦ by
    have ha := mem_internalPrimitiveRaySet_iff.mp a.2
    have hb := mem_internalPrimitiveRaySet_iff.mp b.2
    have hc := mem_internalPrimitiveRaySet_iff.mp c.2
    change a.1.1 * c.1.2 ≤ c.1.1 * a.1.2
    nlinarith [show a.1.1 * b.1.2 ≤ b.1.1 * a.1.2 from h₁,
      show b.1.1 * c.1.2 ≤ c.1.1 * b.1.2 from h₂]⟩
  have hanti : Std.Antisymm r := ⟨fun a b h₁ h₂ ↦ Subtype.ext <| by
    have ha := mem_internalPrimitiveRaySet_iff.mp a.2
    have hb := mem_internalPrimitiveRaySet_iff.mp b.2
    exact eq_of_isPrimitiveInStepLattice_of_det_eq_zero ha.2.2.2 hb.2.2.2
      ha.1.le ha.2.1.le hb.1.le hb.2.1.le
      ((le_antisymm (show a.1.1 * b.1.2 ≤ b.1.1 * a.1.2 from h₁)
        (show b.1.1 * a.1.2 ≤ a.1.1 * b.1.2 from h₂)).trans (mul_comm _ _))⟩
  have htot : Std.Total r := ⟨fun a b ↦ le_total (a.1.1 * b.1.2) (b.1.1 * a.1.2)⟩
  change ((@Finset.sort _ S.attach r inferInstance htrans hanti htot).map Subtype.val).Pairwise
    (fun u v ↦ u.1 * v.2 < v.1 * u.2)
  rw [List.pairwise_map]
  have hpw := @Finset.pairwise_sort _ S.attach r inferInstance htrans hanti htot
  have hnd := @Finset.sort_nodup _ S.attach r inferInstance htrans hanti htot
  refine (hpw.and hnd).imp fun {a b} ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hne (Subtype.ext ?_)
  have ha := mem_internalPrimitiveRaySet_iff.mp a.2
  have hb := mem_internalPrimitiveRaySet_iff.mp b.2
  exact eq_of_isPrimitiveInStepLattice_of_det_eq_zero ha.2.2.2 hb.2.2.2
    ha.1.le ha.2.1.le hb.1.le hb.2.1.le (heq.trans (mul_comm _ _))

/-- Every vector in `internalPrimitiveRays q D` has multiplicity at least `1`. -/
theorem one_le_rayMultiplicity_of_mem {q : ℕ} {D : ZMod q} {u : ℤ × ℤ}
    (hu : u ∈ internalPrimitiveRays q D) : 1 ≤ rayMultiplicity q u := by
  obtain ⟨hx, hy, hlen, _⟩ := mem_internalPrimitiveRays_iff.mp hu
  rw [rayMultiplicity_def]
  exact Nat.div_pos (by omega) (by omega)

/-- All first-quadrant primitive rays, starting with the `y`-axis boundary ray, followed by
`internalPrimitiveRays q D`, and ending with the `x`-axis boundary ray. -/
noncomputable def allPrimitiveRays (q : ℕ) [NeZero q] (D : ZMod q) : List (ℤ × ℤ) :=
  let val : ZMod q → ℕ := fun x ↦ (ZMod.finEquiv q).symm x
  [(0, ((q / Nat.gcd q (val (D + 1)) : ℕ) : ℤ))] ++ internalPrimitiveRays q D ++
    [(((q / Nat.gcd q (val D) : ℕ) : ℤ), 0)]

/-- Definitional unfolding of `allPrimitiveRays`. -/
lemma allPrimitiveRays_def (q : ℕ) [NeZero q] (D : ZMod q) :
    allPrimitiveRays q D =
      [(0, ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ))] ++ internalPrimitiveRays q D ++
        [(((q / Nat.gcd q D.val : ℕ) : ℤ), 0)] := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- Ordered weights `L, H₁, ..., Hₖ, R` of the cut sequence `Z_q(D) - 1`. -/
noncomputable def rayWeights (q : ℕ) [NeZero q] (D : ZMod q) : List ℕ :=
  let val : ZMod q → ℕ := fun x ↦ (ZMod.finEquiv q).symm x
  [Nat.gcd q (val (D + 1)) - 1] ++
    ((internalPrimitiveRays q D).map (rayMultiplicity q)) ++
    [Nat.gcd q (val D) - 1]

/-- Definitional unfolding of `rayWeights`. -/
lemma rayWeights_def (q : ℕ) [NeZero q] (D : ZMod q) :
    rayWeights q D =
      [Nat.gcd q (D + 1).val - 1] ++
        ((internalPrimitiveRays q D).map (rayMultiplicity q)) ++
        [Nat.gcd q D.val - 1] := by
  rcases q with _ | q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- Mapping `rayMultiplicity q` across `allPrimitiveRays q D` yields `rayWeights q D`. -/
theorem map_rayMultiplicity_allPrimitiveRays (q : ℕ) [NeZero q] (D : ZMod q) :
    (allPrimitiveRays q D).map (rayMultiplicity q) = rayWeights q D := by
  simp only [allPrimitiveRays_def, rayWeights_def, List.map_append, List.map_cons, List.map_nil,
    rayMultiplicity_yAxis, rayMultiplicity_xAxis]

/-- `allPrimitiveRays q D` is strictly ordered by `u.1 * v.2 < v.1 * u.2` from the `y`-axis to the
`x`-axis. -/
theorem pairwise_allPrimitiveRays (q : ℕ) [NeZero q] (D : ZMod q) :
    (allPrimitiveRays q D).Pairwise (fun u v ↦ u.1 * v.2 < v.1 * u.2) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hy_pos : (0 : ℤ) < ((q / Nat.gcd q (D + 1).val : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hqpos)
  have hx_pos : (0 : ℤ) < ((q / Nat.gcd q D.val : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hqpos)
  rw [allPrimitiveRays_def, List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    refine ⟨fun u hu ↦ ?_, pairwise_internalPrimitiveRays q D⟩
    obtain ⟨hx, _, _⟩ := mem_internalPrimitiveRays_iff.mp hu
    simp only [zero_mul]; exact mul_pos hx hy_pos
  · intro u hu v hv
    rw [List.mem_singleton] at hv; subst hv
    rw [List.singleton_append, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · simp only [zero_mul]; exact mul_pos hx_pos hy_pos
    · obtain ⟨_, hy, _⟩ := mem_internalPrimitiveRays_iff.mp hu'
      simp only [mul_zero]; exact mul_pos hx_pos hy

/-- Every entry of `allPrimitiveRays q D` is a nonnegative primitive vector in `stepLattice q D`.
-/
theorem isPrimitiveInStepLattice_of_mem_allPrimitiveRays {q : ℕ} [NeZero q] {D : ZMod q}
    {u : ℤ × ℤ} (hu : u ∈ allPrimitiveRays q D) :
    IsPrimitiveInStepLattice q D u ∧ 0 ≤ u.1 ∧ 0 ≤ u.2 := by
  rw [allPrimitiveRays_def, List.mem_append, List.singleton_append, List.mem_cons,
    List.mem_singleton] at hu
  rcases hu with (rfl | hu) | rfl
  · exact ⟨isPrimitiveInStepLattice_yAxis q D, le_rfl, by positivity⟩
  · obtain ⟨hx, hy, _, hprim⟩ := mem_internalPrimitiveRays_iff.mp hu
    exact ⟨hprim, hx.le, hy.le⟩
  · exact ⟨isPrimitiveInStepLattice_xAxis q D, by positivity, le_rfl⟩

end StepLattice

/-! ### Section 2: Residue Count and Total Multiplicity -/

section ResidueCount

/-- The finite set of internal first-quadrant lattice points `(x, y) : ℕ × ℕ` in
`stepLattice q D` with `0 < x`, `0 < y`, and `x + y ≤ q - 1`. -/
def internalStepLatticePoints (q : ℕ) (D : ZMod q) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 q ×ˢ Finset.Ico 1 q).filter
    fun p ↦ p.1 + p.2 ≤ q - 1 ∧ ((p.1 : ZMod q) * D + (p.2 : ZMod q) * (D + 1) = 0)

/-- Membership characterization for `internalStepLatticePoints q D`. -/
@[simp, grind =] theorem mem_internalStepLatticePoints_iff {q : ℕ} [NeZero q] {D : ZMod q}
    {p : ℕ × ℕ} :
    p ∈ internalStepLatticePoints q D ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ q - 1 ∧ ((p.1 : ℤ), (p.2 : ℤ)) ∈ stepLattice q D := by
  simp only [internalStepLatticePoints, mem_filter, mem_product, mem_Ico, mem_stepLattice_iff,
    Int.cast_natCast]
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hlen, hlat⟩ ↦ ⟨h1, h2, hlen, hlat⟩,
    fun ⟨h1, h2, hlen, hlat⟩ ↦ ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, hlen, hlat⟩⟩

private lemma card_filter_dvd_Ico_one {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    ((Finset.Ico 1 q).filter fun l ↦ q / d ∣ l).card = d - 1 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  set b := q / d
  have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd hq hd) hdpos
  have hqeq : d * b = q := Nat.mul_div_cancel' hd
  have hbij : ((Finset.Ico 1 q).filter fun l ↦ b ∣ l).card = (Finset.Ico 1 d).card := by
    symm
    refine Finset.card_bij (fun m _ ↦ m * b) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_)
      (fun l hl ↦ ?_)
    · rw [mem_Ico] at hm; rw [mem_filter, mem_Ico]
      exact ⟨⟨Nat.mul_pos hm.1 hbpos, by nlinarith⟩, dvd_mul_left b m⟩
    · exact Nat.eq_of_mul_eq_mul_right hbpos h
    · rw [mem_filter, mem_Ico] at hl
      rcases hl.2 with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hl; omega
      have hmd : m < d := by
        by_contra hge
        have : d * b ≤ b * m := by nlinarith
        omega
      exact ⟨m, mem_Ico.mpr ⟨hm1, hmd⟩, by ring⟩
  rw [hbij, Nat.card_Ico]

private lemma card_internalStepLattice_and_double (q : ℕ) [NeZero q] (D : ZMod q) :
    (internalStepLatticePoints q D).card =
      (q + 1 - Nat.gcd q D.val - Nat.gcd q (D + 1).val) / 2 ∧
    (Nat.gcd q (D + 1).val - 1) + 2 * (internalStepLatticePoints q D).card +
      (Nat.gcd q D.val - 1) = q - 1 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set d₀ := Nat.gcd q D.val
  set d₁ := Nat.gcd q (D + 1).val
  let yL : ℕ → ℕ := fun l ↦ (-(l : ZMod q) * D).val
  let Lset : Finset ℕ := (Finset.Ico 1 q).filter fun l ↦ 0 < yL l ∧ yL l < l
  have hyL_of_mem : ∀ p ∈ internalStepLatticePoints q D, yL (p.1 + p.2) = p.2 := by
    intro p hp
    rw [mem_internalStepLatticePoints_iff, mem_stepLattice_iff] at hp
    rcases hp with ⟨_, _, hlen, hlat⟩
    have h1 : (p.1 : ZMod q) * D + (p.2 : ZMod q) * (D + 1) = 0 := by simpa using hlat
    have hcast_y : (p.2 : ZMod q) = -((p.1 + p.2 : ℕ) : ZMod q) * D := by
      push_cast
      calc
        (p.2 : ZMod q) = (p.2 : ZMod q) - ((p.1 : ZMod q) * D + (p.2 : ZMod q) * (D + 1)) := by
          rw [h1, sub_zero]
        _ = -((p.1 : ZMod q) + p.2) * D := by ring
    change (-((p.1 + p.2 : ℕ) : ZMod q) * D).val = p.2
    rw [← hcast_y, ZMod.val_natCast_of_lt (by omega)]
  have hcard_eq : (internalStepLatticePoints q D).card = Lset.card := by
    refine Finset.card_bij (fun p _ ↦ p.1 + p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hsum ↦ ?_)
      (fun l hl ↦ ?_)
    · have hy_val := hyL_of_mem p hp; rw [mem_internalStepLatticePoints_iff] at hp
      rw [mem_filter, mem_Ico]; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · have hy₁ := hyL_of_mem p₁ hp₁; have hy₂ := hyL_of_mem p₂ hp₂
      have hy_eq : p₁.2 = p₂.2 := by rw [← hy₁, ← hy₂, hsum]
      ext <;> omega
    · rw [mem_filter, mem_Ico] at hl; rcases hl with ⟨⟨hl1, hlq⟩, hy0, hyl⟩
      refine ⟨(l - yL l, yL l), ?_, by omega⟩
      rw [mem_internalStepLatticePoints_iff, mem_stepLattice_iff]
      refine ⟨by omega, hy0, by omega, ?_⟩
      simp only [Int.cast_natCast]
      rw [Nat.cast_sub hyl.le, ZMod.natCast_zmod_val]; ring
  let A₀ : Finset ℕ := (Finset.Ico 1 q).filter fun l ↦ yL l = 0
  let A₁ : Finset ℕ := (Finset.Ico 1 q).filter fun l ↦ yL l = l
  have hA₀_eq : A₀ = (Finset.Ico 1 q).filter fun l ↦ q / d₀ ∣ l := by
    ext l; simp only [A₀, mem_filter, mem_Ico]
    refine and_congr_right fun _ ↦ ?_
    change (-(l : ZMod q) * D).val = 0 ↔ q / d₀ ∣ l
    rw [ZMod.val_eq_zero, show -(l : ZMod q) * D = -((l : ZMod q) * D) by ring, neg_eq_zero]
    refine ⟨div_gcd_dvd_of_mul_zmod_eq_zero D, fun ⟨m, hm⟩ ↦ ?_⟩
    rw [hm, Nat.cast_mul, mul_comm (q / d₀ : ZMod q) (m : ZMod q), mul_assoc,
      div_gcd_mul_zmod_eq_zero D, mul_zero]
  have hA₁_eq : A₁ = (Finset.Ico 1 q).filter fun l ↦ q / d₁ ∣ l := by
    ext l; simp only [A₁, mem_filter, mem_Ico]
    refine and_congr_right fun hl ↦ ?_
    change (-(l : ZMod q) * D).val = l ↔ q / d₁ ∣ l
    have hiff : (-(l : ZMod q) * D).val = l ↔ (l : ZMod q) * (D + 1) = 0 := ⟨fun h ↦ by
      have hcast : -(l : ZMod q) * D = (l : ZMod q) := by
        rw [← ZMod.natCast_zmod_val (-(l : ZMod q) * D), h]
      calc (l : ZMod q) * (D + 1) = (l : ZMod q) + -(-(l : ZMod q) * D) := by ring
        _ = 0 := by rw [hcast, add_neg_cancel], fun h ↦ by
      have hcast : -(l : ZMod q) * D = (l : ZMod q) := by
        calc -(l : ZMod q) * D = (l : ZMod q) - (l : ZMod q) * (D + 1) := by ring
          _ = (l : ZMod q) := by rw [h, sub_zero]
      rw [hcast, ZMod.val_natCast_of_lt hl.2]⟩
    rw [hiff]
    refine ⟨div_gcd_dvd_of_mul_zmod_eq_zero (D + 1), fun ⟨m, hm⟩ ↦ ?_⟩
    rw [hm, Nat.cast_mul, mul_comm (q / d₁ : ZMod q) (m : ZMod q), mul_assoc,
      div_gcd_mul_zmod_eq_zero (D + 1), mul_zero]
  have hA₀_card : A₀.card = d₀ - 1 := by
    rw [hA₀_eq]; exact card_filter_dvd_Ico_one hqpos (Nat.gcd_dvd_left q D.val)
  have hA₁_card : A₁.card = d₁ - 1 := by
    rw [hA₁_eq]; exact card_filter_dvd_Ico_one hqpos (Nat.gcd_dvd_left q (D + 1).val)
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun l h0 h1 ↦ by
    rw [mem_filter, mem_Ico] at h0 h1; omega
  let B : Finset ℕ := Finset.Ico 1 q \ (A₀ ∪ A₁)
  let B_lt : Finset ℕ := B.filter fun l ↦ yL l < l
  let B_gt : Finset ℕ := B.filter fun l ↦ l < yL l
  have hsub : A₀ ∪ A₁ ⊆ Finset.Ico 1 q := union_subset (filter_subset _ _) (filter_subset _ _)
  have hB_card : B.card = q - 1 - ((d₀ - 1) + (d₁ - 1)) := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj, hA₀_card, hA₁_card,
      Nat.card_Ico]
  have hle_sum : (d₀ - 1) + (d₁ - 1) ≤ q - 1 := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, hA₀_card, hA₁_card, Nat.card_Ico] at hle
  have hB_lt_eq : B_lt = Lset := by
    ext l; simp only [B_lt, Lset, B, A₀, A₁, mem_filter, mem_sdiff, mem_union, mem_Ico]; omega
  have hB_part : B.card = B_lt.card + B_gt.card := by
    have hdisj_lt_gt : Disjoint B_lt B_gt := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      rw [mem_filter] at h1 h2; omega
    have hunion : B_lt ∪ B_gt = B := by
      ext l; simp only [B_lt, B_gt, B, A₀, A₁, mem_union, mem_filter, mem_sdiff, mem_Ico]; omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj_lt_gt]
  have hy_neg : ∀ l < q, 0 < yL l → yL (q - l) = q - yL l := by
    intro l hlq hy_pos
    have hnz : -(l : ZMod q) * D ≠ 0 := fun h ↦ by
      have : yL l = 0 := by change (-(l : ZMod q) * D).val = 0; rw [h, ZMod.val_zero]
      omega
    have : NeZero (-(l : ZMod q) * D) := ⟨hnz⟩
    have hcast : -((q - l : ℕ) : ZMod q) * D = -(-(l : ZMod q) * D) := by
      rw [Nat.cast_sub hlq.le, ZMod.natCast_self]; ring
    change (-((q - l : ℕ) : ZMod q) * D).val = q - (-(l : ZMod q) * D).val
    rw [hcast, ZMod.val_neg_of_ne_zero]
  have hB_symm : B_lt.card = B_gt.card := by
    refine Finset.card_bij (fun l _ ↦ q - l) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
      (fun l' hl' ↦ ?_)
    · simp only [B_lt, B, A₀, A₁, mem_filter, mem_sdiff, mem_union, mem_Ico] at hl
      rcases hl with ⟨⟨⟨hl1, hlq⟩, hnot⟩, hyl⟩
      have hneg := hy_neg l hlq (by omega)
      have hy_lt : yL l < q := ZMod.val_lt _
      simp only [B_gt, B, A₀, A₁, mem_filter, mem_sdiff, mem_union, mem_Ico]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rintro (⟨_, h0⟩ | ⟨_, h1⟩) <;> omega
    · simp only [B_lt, B, mem_filter, mem_sdiff, mem_Ico] at hl₁ hl₂; omega
    · simp only [B_gt, B, A₀, A₁, mem_filter, mem_sdiff, mem_union, mem_Ico] at hl'
      rcases hl' with ⟨⟨⟨hl1, hlq⟩, hnot⟩, hyl⟩
      have hneg := hy_neg l' hlq (by omega)
      have hy_lt : yL l' < q := ZMod.val_lt _
      refine ⟨q - l', ?_, by omega⟩
      simp only [B_lt, B, A₀, A₁, mem_filter, mem_sdiff, mem_union, mem_Ico]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rintro (⟨_, h0⟩ | ⟨_, h1⟩) <;> omega
  have h2L : 2 * Lset.card = B.card := by rw [hB_part, ← hB_symm, hB_lt_eq]; omega
  have hd0_pos : 1 ≤ d₀ := Nat.gcd_pos_of_pos_left _ hqpos
  have hd1_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left _ hqpos
  rw [hcard_eq]; constructor <;> omega

/-- Exact residue count for internal lattice points of length at most `q - 1`:
there are `(q + 1 - Nat.gcd q D.val - Nat.gcd q (D + 1).val) / 2` points `(x, y) ∈ ℕ × ℕ`
with `0 < x`, `0 < y`, `x + y ≤ q - 1`, and `((x : ℤ), (y : ℤ)) ∈ stepLattice q D`. -/
theorem card_internalStepLattice_eq (q : ℕ) [NeZero q] (D : ZMod q) :
    (internalStepLatticePoints q D).card =
      (q + 1 - Nat.gcd q D.val - Nat.gcd q (D + 1).val) / 2 :=
  (card_internalStepLattice_and_double q D).1

/-- Bijection between internal lattice points in `internalStepLatticePoints q D` and pairs `(u, m)`
with `u ∈ internalPrimitiveRays q D` and `1 ≤ m ≤ rayMultiplicity q u`. -/
theorem card_internalStepLattice_eq_sum_rayMultiplicity (q : ℕ) [NeZero q] (D : ZMod q) :
    (internalStepLatticePoints q D).card =
      ((internalPrimitiveRays q D).map (rayMultiplicity q)).sum := by
  classical
  let R := (internalPrimitiveRays q D).toFinset
  have hcard_sum :
      (R.sigma fun u ↦ Finset.Icc 1 (rayMultiplicity q u)).card =
        (internalStepLatticePoints q D).card := by
    refine Finset.card_bij
      (fun um _ ↦ (um.2 * um.1.1.toNat, um.2 * um.1.2.toNat))
      (fun um hum ↦ ?_) (fun um₁ hum₁ um₂ hum₂ hEq ↦ ?_) (fun p hp ↦ ?_)
    · rw [mem_sigma, List.mem_toFinset, mem_internalPrimitiveRays_iff, mem_Icc] at hum
      rcases hum with ⟨⟨hx, hy, _, hprim⟩, hm1, hm_le⟩
      have hsum_le : um.2 * (um.1.1 + um.1.2).toNat ≤ q - 1 :=
        (Nat.mul_le_mul_right _ hm_le).trans (Nat.div_mul_le_self (q - 1) _)
      have hsum_eq : um.2 * um.1.1.toNat + um.2 * um.1.2.toNat =
          um.2 * (um.1.1 + um.1.2).toNat := by
        have h1 : um.1.1.toNat + um.1.2.toNat = (um.1.1 + um.1.2).toNat := by omega
        rw [← Nat.mul_add, h1]
      rw [mem_internalStepLatticePoints_iff]
      refine ⟨Nat.mul_pos hm1 (by omega), Nat.mul_pos hm1 (by omega), by omega, ?_⟩
      have hvec : (((um.2 * um.1.1.toNat : ℕ) : ℤ), ((um.2 * um.1.2.toNat : ℕ) : ℤ)) =
          um.2 • um.1 := by
        ext <;> dsimp only
        · rw [fst_nsmul, Nat.cast_mul, Int.toNat_of_nonneg hx.le]
        · rw [snd_nsmul, Nat.cast_mul, Int.toNat_of_nonneg hy.le]
      rw [hvec]; exact (stepLattice q D).nsmul_mem hprim.1 um.2
    · rw [mem_sigma, List.mem_toFinset, mem_internalPrimitiveRays_iff, mem_Icc] at hum₁ hum₂
      rcases hum₁ with ⟨⟨hx₁, hy₁, _, hprim₁⟩, hm₁, _⟩
      rcases hum₂ with ⟨⟨hx₂, hy₂, _, hprim₂⟩, hm₂, _⟩
      have hsmul : um₁.2 • um₁.1 = um₂.2 • um₂.1 := by
        have hfst := congrArg (fun p : ℕ × ℕ ↦ (p.1 : ℤ)) hEq
        have hsnd := congrArg (fun p : ℕ × ℕ ↦ (p.2 : ℤ)) hEq
        simp only [Nat.cast_mul, Int.toNat_of_nonneg hx₁.le, Int.toNat_of_nonneg hx₂.le,
          Int.toNat_of_nonneg hy₁.le, Int.toNat_of_nonneg hy₂.le] at hfst hsnd
        ext
        · rw [fst_nsmul, fst_nsmul]; exact hfst
        · rw [snd_nsmul, snd_nsmul]; exact hsnd
      obtain ⟨hm_eq, hu_eq⟩ := primitive_smul_unique hm₁ hm₂ hprim₁ hprim₂ hsmul
      exact Sigma.ext hu_eq (heq_of_eq hm_eq)
    · rw [mem_internalStepLatticePoints_iff] at hp
      rcases hp with ⟨hx, hy, hlen, hlat⟩
      obtain ⟨m, u, hm1, hprim, hux, huy, hu_eq⟩ :=
        exists_primitive_smul hlat (by positivity) (by positivity) fun h0 ↦ by
          have := congrArg Prod.fst h0; simp only [Prod.fst_zero] at this; omega
      have hm1z : (1 : ℤ) ≤ m := by exact_mod_cast hm1
      have h1 := congrArg Prod.fst hu_eq; have h2 := congrArg Prod.snd hu_eq
      rw [fst_nsmul] at h1; rw [snd_nsmul] at h2; dsimp only at h1 h2
      have hlen_z : (p.1 : ℤ) + p.2 ≤ (q : ℤ) - 1 := by omega
      have hux_pos : 0 < u.1 := by nlinarith
      have huy_pos : 0 < u.2 := by nlinarith
      have hlen_u : u.1 + u.2 ≤ (q : ℤ) - 1 := by nlinarith
      have hu_mem : u ∈ internalPrimitiveRays q D :=
        mem_internalPrimitiveRays_iff.mpr ⟨hux_pos, huy_pos, hlen_u, hprim⟩
      have hm_le : m ≤ rayMultiplicity q u := by
        rw [rayMultiplicity_def, Nat.le_div_iff_mul_le (by omega)]
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hmul_le : (m : ℤ) * (u.1 + u.2) ≤ (q : ℤ) - 1 := by nlinarith
        zify [hq1]; rw [Int.toNat_of_nonneg (by omega)]; exact hmul_le
      refine ⟨⟨u, m⟩, mem_sigma.mpr ⟨List.mem_toFinset.mpr hu_mem, mem_Icc.mpr ⟨hm1, hm_le⟩⟩, ?_⟩
      ext <;> dsimp only
      · zify; rw [Int.toNat_of_nonneg hux]; linarith
      · zify; rw [Int.toNat_of_nonneg huy]; linarith
  rw [← hcard_sum, Finset.card_sigma]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← List.sum_toFinset (rayMultiplicity q) (nodup_internalPrimitiveRays q D)]

/-- Total multiplicity identity:
`L + 2 * ∑ H(U) + R = q - 1`, where `L = Nat.gcd q (D + 1).val - 1` and
`R = Nat.gcd q D.val - 1`. -/
theorem total_multiplicity_eq (q : ℕ) [NeZero q] (D : ZMod q) :
    (Nat.gcd q (D + 1).val - 1) +
      2 * ((internalPrimitiveRays q D).map (rayMultiplicity q)).sum +
      (Nat.gcd q D.val - 1) = q - 1 := by
  rw [← card_internalStepLattice_eq_sum_rayMultiplicity q D]
  exact (card_internalStepLattice_and_double q D).2

end ResidueCount

/-! ### Section 3: Discrete Torus 1-Chain Intersection -/

section TorusIntersection

/-- A pair `(f, g) : (ZMod q → ℤ) × (ZMod q → ℤ)` is a closed 1-chain for steps `D, D + 1` if at
every vertex `u`, outgoing multiplicity `f u + g u` equals incoming multiplicity
`f (u - D) + g (u - D - 1)`. -/
def IsClosedOneChain (q : ℕ) (D : ZMod q) (f g : ZMod q → ℤ) : Prop :=
  ∀ u : ZMod q, f u + g u = f (u - D) + g (u - D - 1)

/-- Definitional unfolding of `IsClosedOneChain`. -/
lemma isClosedOneChain_def (q : ℕ) (D : ZMod q) (f g : ZMod q → ℤ) :
    IsClosedOneChain q D f g = ∀ u : ZMod q, f u + g u = f (u - D) + g (u - D - 1) := rfl

/-- Total horizontal and vertical displacement `(∑ v, f v, ∑ v, g v)` of a 1-chain `(f, g)`. -/
def chainDisp (q : ℕ) [NeZero q] (f g : ZMod q → ℤ) : ℤ × ℤ :=
  (∑ v : ZMod q, f v, ∑ v : ZMod q, g v)

/-- Definitional unfolding of `chainDisp`. -/
lemma chainDisp_def (q : ℕ) [NeZero q] (f g : ZMod q → ℤ) :
    chainDisp q f g = (∑ v : ZMod q, f v, ∑ v : ZMod q, g v) := rfl

/-- The total displacement of a closed 1-chain lies in `stepLattice q D`. -/
theorem chainDisp_mem_stepLattice {q : ℕ} [NeZero q] {D : ZMod q} {f g : ZMod q → ℤ}
    (h : IsClosedOneChain q D f g) : chainDisp q f g ∈ stepLattice q D := by
  rw [mem_stepLattice_iff, chainDisp_def]
  have hsum :
      (∑ u : ZMod q, u * ((f u : ZMod q) + (g u : ZMod q))) =
        ∑ u : ZMod q, u * ((f (u - D) : ZMod q) + (g (u - D - 1) : ZMod q)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu := congrArg (Int.cast (R := ZMod q)) (h u)
    push_cast at hu; rw [hu]
  have hlhs :
      (∑ u : ZMod q, u * ((f u : ZMod q) + (g u : ZMod q))) =
        (∑ u : ZMod q, u * (f u : ZMod q)) + (∑ u : ZMod q, u * (g u : ZMod q)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hrhs1 :
      (∑ u : ZMod q, u * (f (u - D) : ZMod q)) =
        (∑ u : ZMod q, u * (f u : ZMod q)) + D * (∑ u : ZMod q, (f u : ZMod q)) := by
    rw [← Equiv.sum_comp (Equiv.addRight D)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hrhs2 :
      (∑ u : ZMod q, u * (g (u - D - 1) : ZMod q)) =
        (∑ u : ZMod q, u * (g u : ZMod q)) + (D + 1) * (∑ u : ZMod q, (g u : ZMod q)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (D + 1))]
    simp only [Equiv.coe_addRight]
    have hsimp : (∑ x : ZMod q, (x + (D + 1)) * (g (x + (D + 1) - D - 1) : ZMod q)) =
        ∑ x : ZMod q, (x + (D + 1)) * (g x : ZMod q) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [show x + (D + 1) - D - 1 = x by ring]
    rw [hsimp]; simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs :
      (∑ u : ZMod q, u * ((f (u - D) : ZMod q) + (g (u - D - 1) : ZMod q))) =
        (∑ u : ZMod q, u * (f u : ZMod q)) + (∑ u : ZMod q, u * (g u : ZMod q)) +
          (D * (∑ u : ZMod q, (f u : ZMod q)) + (D + 1) * (∑ u : ZMod q, (g u : ZMod q))) := by
    simp only [mul_add, Finset.sum_add_distrib, hrhs1, hrhs2]; ring
  rw [hlhs, hrhs] at hsum
  have hzero : D * (∑ u : ZMod q, (f u : ZMod q)) +
      (D + 1) * (∑ u : ZMod q, (g u : ZMod q)) = 0 := by
    have hdiff := congrArg (fun t ↦ t -
      ((∑ u : ZMod q, u * (f u : ZMod q)) + (∑ u : ZMod q, u * (g u : ZMod q)))) hsum
    simpa [sub_self] using hdiff.symm
  dsimp only; simpa only [Int.cast_sum, mul_comm] using hzero

/-- Discrete torus intersection pairing between two 1-chains `(f₁, g₁)` and `(f₂, g₂)`. -/
def torusIntersection (q : ℕ) [NeZero q] (f₁ g₁ f₂ g₂ : ZMod q → ℤ) : ℤ :=
  (∑ v : ZMod q, f₁ v * g₂ v) - (∑ v : ZMod q, g₁ v * f₂ (v + 1))

/-- Definitional unfolding of `torusIntersection`. -/
lemma torusIntersection_def (q : ℕ) [NeZero q] (f₁ g₁ f₂ g₂ : ZMod q → ℤ) :
    torusIntersection q f₁ g₁ f₂ g₂ =
      (∑ v : ZMod q, f₁ v * g₂ v) - (∑ v : ZMod q, g₁ v * f₂ (v + 1)) := rfl

private def sqF (q : ℕ) (D w u : ZMod q) : ℤ :=
  (if u = w then 1 else 0) - (if u = w + D + 1 then 1 else 0)

private def sqG (q : ℕ) (D w u : ZMod q) : ℤ :=
  (if u = w + D then 1 else 0) - (if u = w then 1 else 0)

private lemma torusIntersection_sq_eq_zero {q : ℕ} [NeZero q] {D : ZMod q} (w : ZMod q)
    {f₂ g₂ : ZMod q → ℤ} (h₂ : IsClosedOneChain q D f₂ g₂) :
    torusIntersection q (sqF q D w) (sqG q D w) f₂ g₂ = 0 := by
  have h1 : (∑ v : ZMod q, sqF q D w v * g₂ v) = g₂ w - g₂ (w + D + 1) := by
    simp [sqF, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have h2 : (∑ v : ZMod q, sqG q D w v * f₂ (v + 1)) = f₂ (w + D + 1) - f₂ (w + 1) := by
    simp [sqG, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [torusIntersection, h1, h2]
  have hc := h₂ (w + D + 1)
  rw [show w + D + 1 - D - 1 = w by ring, show w + D + 1 - D = w + 1 by ring] at hc
  linarith

private lemma sum_weighted_eq_single_shift {q : ℕ} [NeZero q] (c : ZMod q → ℤ) (a b : ZMod q) :
    (∑ w : ZMod q, c w * (if a = w + b then (1 : ℤ) else 0)) = c (a - b) := by
  rw [Finset.sum_eq_single (a - b)]
  · have heq : a = (a - b) + b := by ring
    rw [← heq]; simp
  · intro w _ hw; simp [show a ≠ w + b from fun h ↦ hw (by rw [h]; ring)]
  · intro h; exact (h (mem_univ _)).elim

/-- For any two closed 1-chains `(f₁, g₁)` and `(f₂, g₂)`,
`q * torusIntersection q f₁ g₁ f₂ g₂ = det(chainDisp f₁ g₁, chainDisp f₂ g₂)`. -/
theorem q_mul_torusIntersection_eq_det {q : ℕ} [NeZero q] {D : ZMod q}
    {f₁ g₁ f₂ g₂ : ZMod q → ℤ}
    (h₁ : IsClosedOneChain q D f₁ g₁) (h₂ : IsClosedOneChain q D f₂ g₂) :
    (q : ℤ) * torusIntersection q f₁ g₁ f₂ g₂ =
      (chainDisp q f₁ g₁).1 * (chainDisp q f₂ g₂).2 -
        (chainDisp q f₁ g₁).2 * (chainDisp q f₂ g₂).1 := by
  let x₁ : ℤ := ∑ v : ZMod q, f₁ v
  let y₁ : ℤ := ∑ v : ZMod q, g₁ v
  let F : ZMod q → ℤ := fun u ↦ (q : ℤ) * f₁ u - x₁
  let G : ZMod q → ℤ := fun u ↦ (q : ℤ) * g₁ u - y₁
  have hF_sum : (∑ u : ZMod q, F u) = 0 := by
    simp only [F, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, x₁]; ring
  have hG_sum : (∑ u : ZMod q, G u) = 0 := by
    simp only [G, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, y₁]; ring
  have hFG_closed : IsClosedOneChain q D F G := fun u ↦ by
    change ((q : ℤ) * f₁ u - x₁) + ((q : ℤ) * g₁ u - y₁) =
      ((q : ℤ) * f₁ (u - D) - x₁) + ((q : ℤ) * g₁ (u - D - 1) - y₁)
    rw [show ((q : ℤ) * f₁ u - x₁) + ((q : ℤ) * g₁ u - y₁) =
      (q : ℤ) * (f₁ u + g₁ u) - (x₁ + y₁) by ring, h₁ u]; ring
  let c : ZMod q → ℤ := fun u ↦
    ∑ j ∈ Finset.range u.val, (F ((j : ZMod q) + D + 1) + G ((j : ZMod q) + D + 1))
  have hc_step : ∀ v : ZMod q, c (v + 1) - c v = F (v + D + 1) + G (v + D + 1) := by
    intro v; have hlt := ZMod.val_lt v
    by_cases hwrap : v.val + 1 < q
    · have hval : (v + 1).val = v.val + 1 := by
        have hcast : ((v.val + 1 : ℕ) : ZMod q) = v + 1 := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← hcast, ZMod.val_natCast_of_lt hwrap]
      simp only [c, hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]; ring
    · have hv_eq : v.val + 1 = q := by omega
      have hv1 : v + 1 = 0 := by
        have hcast : ((v.val + 1 : ℕ) : ZMod q) = v + 1 := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← hcast, hv_eq, ZMod.natCast_self]
      have hfull : (∑ j ∈ Finset.range q,
          (F ((j : ZMod q) + D + 1) + G ((j : ZMod q) + D + 1))) = 0 := by
        have hbij : (∑ j ∈ Finset.range q,
            (F ((j : ZMod q) + D + 1) + G ((j : ZMod q) + D + 1))) =
            ∑ w : ZMod q, (F (w + D + 1) + G (w + D + 1)) := by
          refine Finset.sum_bij (fun j _ ↦ (j : ZMod q)) (fun j _ ↦ mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_) (fun w _ ↦ ⟨w.val, mem_range.mpr (ZMod.val_lt w),
              ZMod.natCast_zmod_val w⟩) (fun j _ ↦ rfl)
          rw [mem_range] at hj₁ hj₂
          have h1 := congrArg ZMod.val hEq
          rwa [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at h1
        rw [hbij, Finset.sum_add_distrib]
        have hFs := Equiv.sum_comp (Equiv.addRight (D + 1)) F
        have hGs := Equiv.sum_comp (Equiv.addRight (D + 1)) G
        simp only [Equiv.coe_addRight, ← add_assoc] at hFs hGs
        rw [hFs, hGs, hF_sum, hG_sum, add_zero]
      have hv_range : Finset.range (v.val + 1) = Finset.range q := by rw [hv_eq]
      have hsplit : c v + (F (v + D + 1) + G (v + D + 1)) = 0 := by
        rw [← hfull, ← hv_range]; simp only [c, Finset.sum_range_succ, ZMod.natCast_zmod_val]
      have hc0 : c (v + 1) = 0 := by simp [c, hv1]
      linarith
  let RF : ZMod q → ℤ := fun u ↦ c u - c (u - D - 1) - F u
  let RG : ZMod q → ℤ := fun u ↦ c (u - D) - c u - G u
  have hRF_RG : ∀ u : ZMod q, RF u + RG u = 0 := fun u ↦ by
    have hstep := hc_step (u - D - 1)
    rw [show u - D - 1 + 1 = u - D by ring, show u - D - 1 + D + 1 = u by ring] at hstep
    simp only [RF, RG]; linarith
  have hRF_step : ∀ u : ZMod q, RF (u + 1) = RF u := fun u ↦ by
    have h1 := hc_step u; have h2 := hc_step (u - D - 1)
    rw [show u - D - 1 + 1 = u - D by ring, show u - D - 1 + D + 1 = u by ring] at h2
    have hc_u := hFG_closed (u + D + 1)
    rw [show u + D + 1 - D - 1 = u by ring, show u + D + 1 - D = u + 1 by ring] at hc_u
    simp only [RF, show u + 1 - D - 1 = u - D by ring]; linarith
  have hRF_const : ∀ u : ZMod q, RF u = RF 0 := by
    have hnat : ∀ n : ℕ, RF (n : ZMod q) = RF 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_add, Nat.cast_one, hRF_step, ih]
    exact fun u ↦ by rw [← ZMod.natCast_zmod_val u, hnat]
  have hRF_zero : ∀ u : ZMod q, RF u = 0 := by
    have hc_shift : (∑ u : ZMod q, c (u - D - 1)) = ∑ u : ZMod q, c u := by
      have hcomp := Equiv.sum_comp (Equiv.addRight (D + 1)) (fun x ↦ c (x - D - 1))
      simp only [Equiv.coe_addRight] at hcomp
      rw [← hcomp]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [show x + (D + 1) - D - 1 = x by ring]
    have hsum_RF : (∑ u : ZMod q, RF u) = 0 := by
      simp only [RF, Finset.sum_sub_distrib, hc_shift, hF_sum, sub_self]
    have hmul_RF : (q : ℤ) * RF 0 = 0 := by
      calc (q : ℤ) * RF 0 = ∑ _u : ZMod q, RF 0 := by simp [Finset.sum_const, ZMod.card]
        _ = ∑ u : ZMod q, RF u := Finset.sum_congr rfl fun u _ ↦ (hRF_const u).symm
        _ = 0 := hsum_RF
    have h0 : RF 0 = 0 :=
      (mul_eq_zero.mp hmul_RF).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne q))
    exact fun u ↦ by rw [hRF_const u, h0]
  have hRG_zero : ∀ u : ZMod q, RG u = 0 := fun u ↦ by
    have := hRF_RG u; rw [hRF_zero u, zero_add] at this; exact this
  have hF_rep : ∀ u : ZMod q, F u = ∑ w : ZMod q, c w * sqF q D w u := fun u ↦ by
    have hsum : (∑ w : ZMod q, c w * sqF q D w u) = c u - c (u - D - 1) := by
      simp only [sqF, mul_sub, Finset.sum_sub_distrib]
      have h1 := sum_weighted_eq_single_shift c u 0
      have h2 := sum_weighted_eq_single_shift c u (D + 1)
      simp only [add_zero, sub_zero] at h1
      simp only [← add_assoc] at h2
      rw [show u - (D + 1) = u - D - 1 by ring] at h2
      rw [h1, h2]
    have hRFu := hRF_zero u; dsimp only [RF] at hRFu; linarith
  have hG_rep : ∀ u : ZMod q, G u = ∑ w : ZMod q, c w * sqG q D w u := fun u ↦ by
    have hsum : (∑ w : ZMod q, c w * sqG q D w u) = c (u - D) - c u := by
      simp only [sqG, mul_sub, Finset.sum_sub_distrib]
      have h1 := sum_weighted_eq_single_shift c u D
      have h2 := sum_weighted_eq_single_shift c u 0
      simp only [add_zero, sub_zero] at h2
      rw [h1, h2]
    have hRGu := hRG_zero u; dsimp only [RG] at hRGu; linarith
  have hinter_FG_zero : torusIntersection q F G f₂ g₂ = 0 := by
    rw [torusIntersection]
    have hsum1 : (∑ v : ZMod q, F v * g₂ v) =
        ∑ w : ZMod q, c w * ∑ v : ZMod q, sqF q D w v * g₂ v := by
      calc (∑ v : ZMod q, F v * g₂ v)
          = ∑ v : ZMod q, (∑ w : ZMod q, c w * sqF q D w v) * g₂ v :=
            Finset.sum_congr rfl fun v _ ↦ by rw [hF_rep v]
        _ = ∑ v : ZMod q, ∑ w : ZMod q, c w * (sqF q D w v * g₂ v) :=
            Finset.sum_congr rfl fun v _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ ↦ by ring
        _ = ∑ w : ZMod q, ∑ v : ZMod q, c w * (sqF q D w v * g₂ v) := Finset.sum_comm
        _ = ∑ w : ZMod q, c w * ∑ v : ZMod q, sqF q D w v * g₂ v :=
            Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum2 : (∑ v : ZMod q, G v * f₂ (v + 1)) =
        ∑ w : ZMod q, c w * ∑ v : ZMod q, sqG q D w v * f₂ (v + 1) := by
      calc (∑ v : ZMod q, G v * f₂ (v + 1))
          = ∑ v : ZMod q, (∑ w : ZMod q, c w * sqG q D w v) * f₂ (v + 1) :=
            Finset.sum_congr rfl fun v _ ↦ by rw [hG_rep v]
        _ = ∑ v : ZMod q, ∑ w : ZMod q, c w * (sqG q D w v * f₂ (v + 1)) :=
            Finset.sum_congr rfl fun v _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ ↦ by ring
        _ = ∑ w : ZMod q, ∑ v : ZMod q, c w * (sqG q D w v * f₂ (v + 1)) := Finset.sum_comm
        _ = ∑ w : ZMod q, c w * ∑ v : ZMod q, sqG q D w v * f₂ (v + 1) :=
            Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [← mul_sub]
    have hz := torusIntersection_sq_eq_zero w h₂
    rw [torusIntersection] at hz; rw [hz, mul_zero]
  have hf2_shift : (∑ v : ZMod q, f₂ (v + 1)) = ∑ v : ZMod q, f₂ v := by
    simpa [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) f₂
  have hinter_FG_expand : torusIntersection q F G f₂ g₂ =
      (q : ℤ) * torusIntersection q f₁ g₁ f₂ g₂ -
        ((chainDisp q f₁ g₁).1 * (chainDisp q f₂ g₂).2 -
          (chainDisp q f₁ g₁).2 * (chainDisp q f₂ g₂).1) := by
    simp only [torusIntersection, F, G, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, chainDisp, hf2_shift, x₁, y₁]
    ring
  linarith

end TorusIntersection

end Papers.arxiv_2610_03763
