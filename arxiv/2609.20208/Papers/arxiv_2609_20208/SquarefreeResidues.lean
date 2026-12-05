module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Leonetti, "A characterization of
   Sophie Germain primes - II", arXiv:2609.20208, https://arxiv.org/abs/2609.20208. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20208/README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_20208.TwoCopiesAbelian

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors

/-!
# Squarefree Residue Multiplier Property

This module formalizes Claim 2 from Paolo Leonetti's
*A characterization of Sophie Germain primes - II* (`arXiv:2609.20208`): for every squarefree
positive integer `s`, there exist maps `ρ₁, ρ₂ : ZMod s → ZMod s` whose combined value multiset
contains every element of `ZMod s` twice and such that both `x ↦ x * ρ₁ x` and `x ↦ x * ρ₂ x`
are permutations of `ZMod s`.

The proof partitions `ZMod s` into the fibers `X_d = {x : ZMod s // Nat.gcd x.val s = d}` over
`d ∈ s.divisors`, fixes `0` on `X_s = {0}`, identifies `X_d` with `(ZMod (s / d))ˣ` via the
Chinese remainder theorem and multiplication by `d` for `d < s`, and applies
`exists_perm_quotient_multiset_eq_two_copies` on `(ZMod (s / d))ˣ`.

## Main declarations

* `Papers.arxiv_2609_20208.exists_maps_squarefree_zmod`: existence of maps `ρ₁, ρ₂` on
  `ZMod s` whose mapped multisets sum to `Finset.univ.val + Finset.univ.val` and such that
  `x ↦ x * ρ₁ x` and `x ↦ x * ρ₂ x` are bijective.
* `Papers.arxiv_2609_20208.exists_maps_squarefree_zmod_count`: multiplicity formulation
  asserting that every `r : ZMod s` appears with count `2` in the combined value multiset.

## Source correspondence

* `main.tex` (Section 2, Claim 2
  , lines 226--318, `arXiv:2609.20208`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20208

/-! ### Partition of `ZMod s` by `gcd` fibers -/

private abbrev GcdFiber (s d : ℕ) : Type :=
  {x : ZMod s // Nat.gcd x.val s = d}

private def gcdPartitionEquiv (s : ℕ) [NeZero s] :
    (Σ d : {d : ℕ // d ∈ s.divisors}, GcdFiber s d.1) ≃ ZMod s where
  toFun p := p.2.1
  invFun x :=
    ⟨⟨Nat.gcd x.val s, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x.val s, NeZero.ne s⟩⟩,
      ⟨x, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨⟨d, hd⟩, ⟨x, hx⟩⟩
    dsimp only at hx
    subst hx
    rfl
  right_inv _ := rfl

private lemma multiset_map_sigma_fiber {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (f : ∀ i, κ i → κ i) :
    (Finset.univ : Finset (Σ i, κ i)).val.map (fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, κ i)) =
      (Finset.univ : Finset ι).val.sigma
        (fun i ↦ (Finset.univ : Finset (κ i)).val.map (f i)) := by
  rw [← Finset.univ_sigma_univ]
  change ((Finset.univ : Finset ι).val.sigma (fun i ↦ (Finset.univ : Finset (κ i)).val)).map
      (fun p ↦ (⟨p.1, f p.1 p.2⟩ : Σ i, κ i)) = _
  simp only [Multiset.sigma, Multiset.map_bind, Multiset.map_map, Function.comp_def]

private lemma multiset_map_sigma_two_copies {ι γ : Type*} [Finite ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (e : (Σ i, κ i) ≃ γ) [Fintype γ]
    (r₁ r₂ : ∀ i, κ i → κ i)
    (hr : ∀ i, (Finset.univ : Finset (κ i)).val.map (r₁ i) +
      (Finset.univ : Finset (κ i)).val.map (r₂ i) =
      (Finset.univ : Finset (κ i)).val + (Finset.univ : Finset (κ i)).val) :
    (Finset.univ : Finset γ).val.map (fun x ↦ e ⟨(e.symm x).1, r₁ (e.symm x).1 (e.symm x).2⟩) +
      (Finset.univ : Finset γ).val.map
        (fun x ↦ e ⟨(e.symm x).1, r₂ (e.symm x).1 (e.symm x).2⟩) =
      (Finset.univ : Finset γ).val + (Finset.univ : Finset γ).val := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let R₁ : (Σ i, κ i) → (Σ i, κ i) := fun p ↦ ⟨p.1, r₁ p.1 p.2⟩
  let R₂ : (Σ i, κ i) → (Σ i, κ i) := fun p ↦ ⟨p.1, r₂ p.1 p.2⟩
  have huniv : (Finset.univ : Finset γ).val =
      (Finset.univ : Finset (Σ i, κ i)).val.map e := by
    rw [← Finset.map_univ_equiv e, Finset.map_val]
    rfl
  have hmap (R : (Σ i, κ i) → (Σ i, κ i)) :
      (Finset.univ : Finset γ).val.map (fun x ↦ e (R (e.symm x))) =
        ((Finset.univ : Finset (Σ i, κ i)).val.map R).map e := by
    rw [huniv, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp [Function.comp_apply]
  have hsum : (Finset.univ : Finset (Σ i, κ i)).val.map R₁ +
      (Finset.univ : Finset (Σ i, κ i)).val.map R₂ =
      (Finset.univ : Finset (Σ i, κ i)).val +
        (Finset.univ : Finset (Σ i, κ i)).val := by
    rw [multiset_map_sigma_fiber r₁, multiset_map_sigma_fiber r₂, ← Multiset.sigma_add]
    have hfun : (fun i ↦ (Finset.univ : Finset (κ i)).val.map (r₁ i) +
        (Finset.univ : Finset (κ i)).val.map (r₂ i)) =
        (fun i ↦ (Finset.univ : Finset (κ i)).val +
          (Finset.univ : Finset (κ i)).val) := funext hr
    rw [hfun, Multiset.sigma_add, ← Finset.univ_sigma_univ]
    rfl
  rw [hmap R₁, hmap R₂, ← Multiset.map_add, hsum, Multiset.map_add, ← huniv]

/-! ### Fiber `d = s` -/

private lemma gcdFiber_self_eq_zero {s : ℕ} [NeZero s] (x : GcdFiber s s) : x.1 = 0 := by
  have hdvd : s ∣ x.1.val := by
    conv_lhs => rw [← x.2]
    exact Nat.gcd_dvd_left x.1.val s
  exact (ZMod.val_eq_zero x.1).mp (Nat.eq_zero_of_dvd_of_lt hdvd x.1.val_lt)

/-! ### Fibers `d < s` via the Chinese Remainder Theorem -/

private def crtEquiv {s d m : ℕ} (hdm : d * m = s) (hcop : d.Coprime m) :
    ZMod s ≃+* ZMod d × ZMod m :=
  (ZMod.ringEquivCongr hdm.symm).trans (ZMod.chineseRemainder hcop)

private lemma crtEquiv_natCast {s d m : ℕ} (hdm : d * m = s) (hcop : d.Coprime m) (k : ℕ) :
    crtEquiv hdm hcop (k : ZMod s) = ((k : ZMod d), (k : ZMod m)) := by
  exact map_natCast (crtEquiv hdm hcop) k

private lemma gcd_eq_iff_dvd_and_coprime {s d m x : ℕ} (hd : 0 < d)
    (hdm : d * m = s) (hcop : d.Coprime m) :
    Nat.gcd x s = d ↔ d ∣ x ∧ Nat.Coprime x m := by
  constructor
  · intro hgcd
    have hdx : d ∣ x := hgcd ▸ Nat.gcd_dvd_left x s
    rcases hdx with ⟨k, rfl⟩
    have hmul : d * Nat.gcd k m = d * 1 := by
      calc
        d * Nat.gcd k m = Nat.gcd (d * k) (d * m) := (Nat.gcd_mul_left d k m).symm
        _ = Nat.gcd (d * k) s := by rw [hdm]
        _ = d * 1 := by rw [hgcd, mul_one]
    have hkm : Nat.Coprime k m := Nat.mul_left_cancel hd hmul
    exact ⟨⟨k, rfl⟩, hcop.mul_left hkm⟩
  · rintro ⟨⟨k, rfl⟩, hxm⟩
    have hkm : Nat.gcd k m = 1 := (Nat.coprime_mul_iff_left.mp hxm).2
    calc
      Nat.gcd (d * k) s = Nat.gcd (d * k) (d * m) := by rw [hdm]
      _ = d * Nat.gcd k m := Nat.gcd_mul_left d k m
      _ = d := by rw [hkm, mul_one]

private def thetaMap {s d m : ℕ} (hdm : d * m = s) (hcop : d.Coprime m)
    (u : (ZMod m)ˣ) : ZMod s :=
  (crtEquiv hdm hcop).symm (0, (u : ZMod m))

private lemma thetaMap_mem_fiber {s d m : ℕ} [NeZero s] (hd : 0 < d)
    (hdm : d * m = s) (hcop : d.Coprime m) (u : (ZMod m)ˣ) :
    Nat.gcd (thetaMap hdm hcop u).val s = d := by
  set x : ZMod s := thetaMap hdm hcop u
  have hcrt : crtEquiv hdm hcop x = (0, (u : ZMod m)) :=
    (crtEquiv hdm hcop).apply_symm_apply _
  have hval : crtEquiv hdm hcop x = ((x.val : ZMod d), (x.val : ZMod m)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact crtEquiv_natCast hdm hcop x.val
  have hpair := hval.symm.trans hcrt
  have hdvd : d ∣ x.val :=
    (ZMod.natCast_eq_zero_iff x.val d).mp (congrArg Prod.fst hpair)
  have h2 : (x.val : ZMod m) = (u : ZMod m) := congrArg Prod.snd hpair
  have hunit : IsUnit (x.val : ZMod m) := by
    rw [h2]
    exact u.isUnit
  have hx_cop : Nat.Coprime x.val m := (ZMod.isUnit_iff_coprime x.val m).mp hunit
  exact (gcd_eq_iff_dvd_and_coprime hd hdm hcop).mpr ⟨hdvd, hx_cop⟩

private def thetaEquiv {s d m : ℕ} [NeZero s] (hd : 0 < d)
    (hdm : d * m = s) (hcop : d.Coprime m) : (ZMod m)ˣ ≃ GcdFiber s d where
  toFun u := ⟨thetaMap hdm hcop u, thetaMap_mem_fiber hd hdm hcop u⟩
  invFun x :=
    ZMod.unitOfCoprime x.1.val ((gcd_eq_iff_dvd_and_coprime hd hdm hcop).mp x.2).2
  left_inv u := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    set x : ZMod s := thetaMap hdm hcop u
    have hcrt : crtEquiv hdm hcop x = (0, (u : ZMod m)) :=
      (crtEquiv hdm hcop).apply_symm_apply _
    have hval : crtEquiv hdm hcop x = ((x.val : ZMod d), (x.val : ZMod m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact crtEquiv_natCast hdm hcop x.val
    exact congrArg Prod.snd (hval.symm.trans hcrt)
  right_inv x := by
    apply Subtype.ext
    apply (crtEquiv hdm hcop).injective
    have hdx : d ∣ x.1.val := ((gcd_eq_iff_dvd_and_coprime hd hdm hcop).mp x.2).1
    have hx0 : (x.1.val : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff x.1.val d).mpr hdx
    have hcrt : crtEquiv hdm hcop x.1 = ((x.1.val : ZMod d), (x.1.val : ZMod m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x.1]
      exact crtEquiv_natCast hdm hcop x.1.val
    dsimp only [thetaMap]
    rw [(crtEquiv hdm hcop).apply_symm_apply, ZMod.coe_unitOfCoprime, hcrt, hx0]

private def muMap {s d m : ℕ} (u : (ZMod m)ˣ) : ZMod s :=
  (d : ZMod s) * ((u : ZMod m).val : ZMod s)

private lemma muMap_eq_thetaMap {s d m : ℕ} [NeZero m]
    (hdm : d * m = s) (hcop : d.Coprime m) (u : (ZMod m)ˣ) :
    muMap (s := s) (d := d) u = thetaMap hdm hcop (ZMod.unitOfCoprime d hcop * u) := by
  apply (crtEquiv hdm hcop).injective
  rw [muMap, thetaMap, (crtEquiv hdm hcop).apply_symm_apply, map_mul,
    crtEquiv_natCast, crtEquiv_natCast]
  ext <;> simp

private def muEquiv {s d m : ℕ} [NeZero s] (hd : 0 < d)
    (hdm : d * m = s) (hcop : d.Coprime m) : (ZMod m)ˣ ≃ GcdFiber s d :=
  (Equiv.mulLeft (ZMod.unitOfCoprime d hcop)).trans (thetaEquiv hd hdm hcop)

private lemma muEquiv_apply_val {s d m : ℕ} [NeZero s] [NeZero m] (hd : 0 < d)
    (hdm : d * m = s) (hcop : d.Coprime m) (u : (ZMod m)ˣ) :
    (muEquiv hd hdm hcop u).1 = muMap (s := s) (d := d) u := by
  change thetaMap hdm hcop (ZMod.unitOfCoprime d hcop * u) = muMap (s := s) (d := d) u
  exact (muMap_eq_thetaMap hdm hcop u).symm

private lemma muMap_mul_thetaMap {s d m : ℕ} [NeZero m]
    (hdm : d * m = s) (hcop : d.Coprime m) (u v : (ZMod m)ˣ) :
    muMap (s := s) (d := d) u * thetaMap hdm hcop v = muMap (s := s) (d := d) (u * v) := by
  rw [muMap_eq_thetaMap hdm hcop u, muMap_eq_thetaMap hdm hcop (u * v)]
  apply (crtEquiv hdm hcop).injective
  simp only [thetaMap, map_mul, (crtEquiv hdm hcop).apply_symm_apply, Prod.mk_mul_mk,
    mul_zero, Units.val_mul, mul_assoc]

/-! ### Per-fiber construction and main theorem -/

private lemma exists_fiber_maps {s : ℕ} [NeZero s] (hs : Squarefree s)
    (d : {d : ℕ // d ∈ s.divisors}) :
    ∃ (r₁ r₂ : GcdFiber s d.1 → GcdFiber s d.1)
      (mul₁ mul₂ : Equiv.Perm (GcdFiber s d.1)),
      ((Finset.univ : Finset (GcdFiber s d.1)).val.map r₁ +
        (Finset.univ : Finset (GcdFiber s d.1)).val.map r₂ =
        (Finset.univ : Finset (GcdFiber s d.1)).val +
        (Finset.univ : Finset (GcdFiber s d.1)).val) ∧
      (∀ x : GcdFiber s d.1, x.1 * (r₁ x).1 = (mul₁ x).1) ∧
      (∀ x : GcdFiber s d.1, x.1 * (r₂ x).1 = (mul₂ x).1) := by
  rcases d with ⟨d, hd⟩
  dsimp only
  by_cases hds : d = s
  · subst hds
    refine ⟨id, id, Equiv.refl _, Equiv.refl _, ?_, ?_, ?_⟩
    · simp
    · intro x
      have hx : x.1 = 0 := gcdFiber_self_eq_zero x
      simp [hx]
    · intro x
      have hx : x.1 = 0 := gcdFiber_self_eq_zero x
      simp [hx]
  · have hd_dvd : d ∣ s := (Nat.mem_divisors.mp hd).1
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne s) hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
    let m : ℕ := s / d
    have hdm : d * m = s := Nat.mul_div_cancel' hd_dvd
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hdm
      exact NeZero.ne s hdm.symm
    have : NeZero m := ⟨hm_ne⟩
    have hs_mul : Squarefree (d * m) := by rwa [hdm]
    have hcop : d.Coprime m := (Nat.squarefree_mul_iff.mp hs_mul).1
    obtain ⟨α, β, hαβ⟩ := exists_perm_quotient_multiset_eq_two_copies (ZMod m)ˣ
    let eθ := thetaEquiv hd_pos hdm hcop
    let eμ := muEquiv hd_pos hdm hcop
    let r₁ : GcdFiber s d → GcdFiber s d := fun x ↦ eθ (α (eμ.symm x) * (eμ.symm x)⁻¹)
    let r₂ : GcdFiber s d → GcdFiber s d := fun x ↦ eθ (β (eμ.symm x) * (eμ.symm x)⁻¹)
    let mul₁ : Equiv.Perm (GcdFiber s d) := (eμ.symm.trans α).trans eμ
    let mul₂ : Equiv.Perm (GcdFiber s d) := (eμ.symm.trans β).trans eμ
    refine ⟨r₁, r₂, mul₁, mul₂, ?_, ?_, ?_⟩
    · have hmap (γ : Equiv.Perm (ZMod m)ˣ) :
          (Finset.univ : Finset (GcdFiber s d)).val.map
              (fun x ↦ eθ (γ (eμ.symm x) * (eμ.symm x)⁻¹)) =
            ((Finset.univ : Finset (ZMod m)ˣ).val.map (fun u ↦ γ u * u⁻¹)).map eθ := by
        rw [← Finset.map_univ_equiv eμ, Finset.map_val, Multiset.map_map, Multiset.map_map]
        refine Multiset.map_congr rfl fun u _ ↦ ?_
        simp [Function.comp_apply]
      have hunivθ : (Finset.univ : Finset (GcdFiber s d)).val =
          (Finset.univ : Finset (ZMod m)ˣ).val.map eθ := by
        rw [← Finset.map_univ_equiv eθ, Finset.map_val]
        rfl
      dsimp only [r₁, r₂]
      rw [hmap α, hmap β, ← Multiset.map_add, hαβ, Multiset.map_add, ← hunivθ]
    · intro x
      let u := eμ.symm x
      have hx : x.1 = muMap (s := s) (d := d) u := by
        rw [← muEquiv_apply_val hd_pos hdm hcop u]
        exact congrArg Subtype.val (eμ.apply_symm_apply x).symm
      have hmul : (mul₁ x).1 = muMap (s := s) (d := d) (α u) :=
        muEquiv_apply_val hd_pos hdm hcop (α u)
      have hr1 : (r₁ x).1 = thetaMap hdm hcop (α u * u⁻¹) := rfl
      rw [hx, hmul, hr1, muMap_mul_thetaMap]
      congr 2
      rw [mul_comm (α u) u⁻¹, mul_inv_cancel_left]
    · intro x
      let u := eμ.symm x
      have hx : x.1 = muMap (s := s) (d := d) u := by
        rw [← muEquiv_apply_val hd_pos hdm hcop u]
        exact congrArg Subtype.val (eμ.apply_symm_apply x).symm
      have hmul : (mul₂ x).1 = muMap (s := s) (d := d) (β u) :=
        muEquiv_apply_val hd_pos hdm hcop (β u)
      have hr2 : (r₂ x).1 = thetaMap hdm hcop (β u * u⁻¹) := rfl
      rw [hx, hmul, hr2, muMap_mul_thetaMap]
      congr 2
      rw [mul_comm (β u) u⁻¹, mul_inv_cancel_left]

/-- For every squarefree positive integer `s`, there exist maps `ρ₁, ρ₂ : ZMod s → ZMod s`
whose combined value multiset equals two copies of `ZMod s` and such that both
`x ↦ x * ρ₁ x` and `x ↦ x * ρ₂ x` are bijective on `ZMod s`. -/
theorem exists_maps_squarefree_zmod {s : ℕ} [NeZero s] (hs : Squarefree s) :
    ∃ ρ₁ ρ₂ : ZMod s → ZMod s,
      (Finset.univ.val.map ρ₁ + Finset.univ.val.map ρ₂ =
        Finset.univ.val + Finset.univ.val) ∧
      Function.Bijective (fun x : ZMod s ↦ x * ρ₁ x) ∧
      Function.Bijective (fun x : ZMod s ↦ x * ρ₂ x) := by
  choose r₁ r₂ mul₁ mul₂ hr hm₁ hm₂ using exists_fiber_maps hs
  let e := gcdPartitionEquiv s
  let ρ₁ : ZMod s → ZMod s := fun x ↦ e ⟨(e.symm x).1, r₁ (e.symm x).1 (e.symm x).2⟩
  let ρ₂ : ZMod s → ZMod s := fun x ↦ e ⟨(e.symm x).1, r₂ (e.symm x).1 (e.symm x).2⟩
  refine ⟨ρ₁, ρ₂, multiset_map_sigma_two_copies e r₁ r₂ hr, ?_, ?_⟩
  · let M₁ : Equiv.Perm (ZMod s) :=
      e.symm.trans ((Equiv.sigmaCongrRight mul₁).trans e)
    have hfun : (fun x : ZMod s ↦ x * ρ₁ x) = M₁ := by
      ext x
      have hx : x = (e.symm x).2.1 := by
        change x = e (e.symm x)
        rw [e.apply_symm_apply]
      conv_lhs => rw [hx]
      exact hm₁ (e.symm x).1 (e.symm x).2
    rw [hfun]
    exact M₁.bijective
  · let M₂ : Equiv.Perm (ZMod s) :=
      e.symm.trans ((Equiv.sigmaCongrRight mul₂).trans e)
    have hfun : (fun x : ZMod s ↦ x * ρ₂ x) = M₂ := by
      ext x
      have hx : x = (e.symm x).2.1 := by
        change x = e (e.symm x)
        rw [e.apply_symm_apply]
      conv_lhs => rw [hx]
      exact hm₂ (e.symm x).1 (e.symm x).2
    rw [hfun]
    exact M₂.bijective

/-- For every squarefree positive integer `s`, there exist maps `ρ₁, ρ₂ : ZMod s → ZMod s`
such that every `r : ZMod s` appears with multiplicity `2` in the combined value multiset
and both `x ↦ x * ρ₁ x` and `x ↦ x * ρ₂ x` are bijective on `ZMod s`. -/
theorem exists_maps_squarefree_zmod_count {s : ℕ} [NeZero s] (hs : Squarefree s) :
    ∃ ρ₁ ρ₂ : ZMod s → ZMod s,
      (∀ r : ZMod s,
        (Finset.univ.val.map ρ₁ + Finset.univ.val.map ρ₂).count r = 2) ∧
      Function.Bijective (fun x : ZMod s ↦ x * ρ₁ x) ∧
      Function.Bijective (fun x : ZMod s ↦ x * ρ₂ x) := by
  obtain ⟨ρ₁, ρ₂, hmult, hbij₁, hbij₂⟩ := exists_maps_squarefree_zmod hs
  refine ⟨ρ₁, ρ₂, fun r ↦ ?_, hbij₁, hbij₂⟩
  rw [hmult, Multiset.count_add,
    Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ r)]

end Papers.arxiv_2609_20208
