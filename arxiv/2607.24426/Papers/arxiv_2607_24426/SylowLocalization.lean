module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   Zhengchun Zhou, "When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?",
   arXiv:2607.24426, https://arxiv.org/abs/2607.24426. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2607_24426.TwoDesignEnergy

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Primary Localization and Local Weight Identity for Subset-Sum $2$-Designs

This module formalizes the primary decomposition setup and Lemmas 4.2–4.4 of Liu, Tang, Fan, and
Zhou (`arXiv:2607.24426`), localizing the global cyclic poset energy system onto each Sylow
`p`-component `charSylowSubgroup G p` and evaluating the local weights `A_{d|D|} R_D(x_p)`.

## Main declarations

- `charSylowSubgroup`, `charPrimeComplSubgroup`, `addPrimeComplSubgroup`,
  `primaryPart`, `primeComplPart`: primary Sylow `p`-component `Ĝ_p` and `p'`-complement `Ĝ^{(p)}`
  of `CharGroup G`, together with the canonical dual decomposition `x = x_p + x^{(p)}` in `G`.
- `charVal_primaryPart_of_mem_charSylow`, `charVal_primeComplPart_of_mem_charPrimeCompl`,
  `ramanujanSum_primaryPart_of_le`, `ramanujanSum_primeComplPart_of_le`: invariance of `p`-primary
  and `p'`-complement character values and Ramanujan sums under projection.
- `sylow_localization`: localized cyclic poset equations on `Ĝ_p` with nonzero right-hand side
  `κ_p = κ / R_M(x^{(p)})`.
- `mulPowPrimeSubgroup`, `mulTorsionSubgroup`, `card_mulTorsion_mul_card_mulPowPrime`,
  `cyclicCoversPrimeMul`, `card_cyclicCoversPrimeMul`: degree-`p` cyclic covers `ℛ(D)` above a
  nontrivial cyclic subgroup `D ≤ S` and the root-count formula `|ℛ(D)| = |S[p]| / p` when
  `D ≤ S^p` and `0` otherwise.
- `local_weight_identity`: evaluation of `A_{d|D|} R_D(x_p)` via the one-step zeta identity.

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`), Section 4:
  - Primary / `p'`-complement setup (`\widehat{G}_p`, `\widehat{G}^{(p)}`, `x = x_p + x^{(p)}`):
    `charSylowSubgroup`, `charPrimeComplSubgroup`, `addPrimeComplSubgroup`,
    `primaryPart`, `primeComplPart`.
  - Proposition `\label{prop:sylow-localization}` (Equation `\eqref{eq:local-equations}`):
    `sylow_localization`.
  - Lemma `\label{lem:root-count}`: `cyclicCoversPrimeMul`, `card_cyclicCoversPrimeMul`.
  - Lemma `\label{lem:local-weight-identity}` (Equation `\eqref{eq:local-weight-identity}`):
    `local_weight_identity`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### 1. Primary and $p'$-Complement Decomposition -/

section PrimaryDecomposition

/-- The `p`-primary (Sylow `p`-) subgroup `Ĝ_p` of `CharGroup G`. -/
def charSylowSubgroup (G : Type*) [AddCommGroup G] (p : ℕ) : Subgroup (CharGroup G) :=
  CommGroup.primaryComponent (CharGroup G) p

/-- Definitional unfolding of `charSylowSubgroup`. -/
lemma charSylowSubgroup_def (G : Type*) [AddCommGroup G] (p : ℕ) :
    charSylowSubgroup G p = CommGroup.primaryComponent (CharGroup G) p := rfl

/-- The `p'`-complement subgroup `Ĝ^{(p)} = {χ ∈ Ĝ : gcd(ord(χ), p) = 1}` of `CharGroup G`. -/
def charPrimeComplSubgroup (G : Type*) [AddCommGroup G] (p : ℕ) : Subgroup (CharGroup G) where
  carrier := {χ : CharGroup G | Nat.Coprime (orderOf χ) p}
  one_mem' := by simp
  mul_mem' {a b} ha hb :=
    Nat.Coprime.coprime_dvd_left (Commute.all a b).orderOf_mul_dvd_mul_orderOf (ha.mul_left hb)
  inv_mem' {a} ha := by
    change Nat.Coprime (orderOf a⁻¹) p
    rwa [orderOf_inv]

/-- Membership characterization for `charPrimeComplSubgroup G p`. -/
@[simp, grind =]
lemma mem_charPrimeComplSubgroup_iff {G : Type*} [AddCommGroup G] {p : ℕ} {χ : CharGroup G} :
    χ ∈ charPrimeComplSubgroup G p ↔ Nat.Coprime (orderOf χ) p := Iff.rfl

/-- The `p'`-complement subgroup `G^{(p)} = G[|G| / p^{v_p(|G|)}]` of a finite additive abelian
group `G`. -/
noncomputable def addPrimeComplSubgroup (G : Type*) [AddCommGroup G] (p : ℕ) :
    AddSubgroup G :=
  AddSubgroup.torsionBy G ((Nat.card G / p ^ (Nat.card G).factorization p : ℕ) : ℤ)

/-- Canonical `p`-primary projection `x_p ∈ G_p` of `x ∈ G` via Bézout coefficients. -/
noncomputable def primaryPart (G : Type*) [AddCommGroup G] (p : ℕ) (x : G) : G :=
  let a := (Nat.card G).factorization p
  let m := Nat.card G / p ^ a
  ((m : ℤ) * Nat.gcdB (p ^ a) m) • x

/-- Canonical `p'`-complement projection `x^{(p)} ∈ G^{(p)}` of `x ∈ G` via Bézout coefficients. -/
noncomputable def primeComplPart (G : Type*) [AddCommGroup G] (p : ℕ) (x : G) : G :=
  let a := (Nat.card G).factorization p
  let m := Nat.card G / p ^ a
  ((p ^ a : ℕ) * Nat.gcdA (p ^ a) m) • x

/-- `primaryPart` commutes with negation. -/
@[simp]
lemma primaryPart_neg {G : Type*} [AddCommGroup G] (p : ℕ) (x : G) :
    primaryPart G p (-x) = -primaryPart G p x := by
  simp [primaryPart, smul_neg]

/-- `primeComplPart` commutes with negation. -/
@[simp]
lemma primeComplPart_neg {G : Type*} [AddCommGroup G] (p : ℕ) (x : G) :
    primeComplPart G p (-x) = -primeComplPart G p x := by
  simp [primeComplPart, smul_neg]

/-- If `m • x = 0`, then `primeComplPart G p x = 0` whenever `p ^ (Nat.card G).factorization p ∣ m`
(in particular for `x ∈ AddCommGroup.primaryComponent G p`). -/
lemma primeComplPart_eq_zero_of_mem_primaryComponent {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {x : G} (hx : x ∈ AddCommGroup.primaryComponent G p) :
    primeComplPart G p x = 0 := by
  rw [AddCommGroup.primaryComponent_eq_torsionBy_pow_factorization hp,
    AddSubgroup.torsionBy.nsmul_iff] at hx
  dsimp only [primeComplPart]
  rw [mul_comm, mul_zsmul, natCast_zsmul, hx, zsmul_zero]

/-- Primary-plus-complement decomposition `x_p + x^{(p)} = x` for every prime `p`. -/
theorem primaryPart_add_primeComplPart {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (x : G) :
    primaryPart G p x + primeComplPart G p x = x := by
  dsimp only [primaryPart, primeComplPart]
  set a := (Nat.card G).factorization p
  set m := Nat.card G / p ^ a
  have hcop : Nat.Coprime (p ^ a) m :=
    (Nat.coprime_ordCompl hp Nat.card_pos.ne').pow_left a
  have hbez := Nat.gcd_eq_gcd_ab (p ^ a) m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hlin : (m : ℤ) * Nat.gcdB (p ^ a) m + ((p ^ a : ℕ) : ℤ) * Nat.gcdA (p ^ a) m = 1 := by
    linear_combination -hbez
  rw [← add_smul, hlin, one_zsmul]

/-- `primaryPart G p x` belongs to `AddCommGroup.primaryComponent G p`. -/
theorem primaryPart_mem {G : Type*} [AddCommGroup G] [Finite G] (p : ℕ) (x : G) :
    primaryPart G p x ∈ AddCommGroup.primaryComponent G p := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [AddCommGroup.mem_primaryComponent]
  refine ⟨(Nat.card G).factorization p, ?_⟩
  dsimp only [primaryPart]
  set a := (Nat.card G).factorization p
  set m := Nat.card G / p ^ a
  rw [← natCast_zsmul, ← mul_zsmul, ← mul_assoc, ← Int.natCast_mul,
    Nat.ordProj_mul_ordCompl_eq_self, mul_zsmul, natCast_zsmul, Nat.card_eq_fintype_card,
    card_nsmul_eq_zero]

/-- `primeComplPart G p x` belongs to `addPrimeComplSubgroup G p`. -/
theorem primeComplPart_mem {G : Type*} [AddCommGroup G] [Finite G] (p : ℕ) (x : G) :
    primeComplPart G p x ∈ addPrimeComplSubgroup G p := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [addPrimeComplSubgroup, AddSubgroup.torsionBy.nsmul_iff]
  dsimp only [primeComplPart]
  set a := (Nat.card G).factorization p
  set m := Nat.card G / p ^ a
  rw [← natCast_zsmul, ← mul_zsmul, ← mul_assoc, ← Int.natCast_mul, mul_comm m (p ^ a),
    Nat.ordProj_mul_ordCompl_eq_self, mul_zsmul, natCast_zsmul, Nat.card_eq_fintype_card,
    card_nsmul_eq_zero]

private lemma charVal_eq_one_of_coprime_order {G : Type*} [AddCommGroup G]
    {χ : CharGroup G} {m : ℕ} (hcop : Nat.Coprime (orderOf χ) m)
    {y : G} (hy : m • y = 0) : charVal χ y = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab (orderOf χ) m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hy_z : (m : ℤ) • y = 0 := by rw [natCast_zsmul, hy]
  have hord_χ : χ ^ (orderOf χ : ℤ) = 1 := by
    rw [zpow_natCast, pow_orderOf_eq_one]
  have hy_second : ((m : ℤ) * Nat.gcdB (orderOf χ) m) • y = 0 := by
    calc ((m : ℤ) * Nat.gcdB (orderOf χ) m) • y
        = (Nat.gcdB (orderOf χ) m * (m : ℤ)) • y := by rw [mul_comm]
      _ = Nat.gcdB (orderOf χ) m • ((m : ℤ) • y) := mul_zsmul _ _ _
      _ = 0 := by rw [hy_z, smul_zero]
  have hy_eq : y = ((orderOf χ : ℤ) * Nat.gcdA (orderOf χ) m) • y := by
    calc y = (1 : ℤ) • y := (one_zsmul y).symm
      _ = ((orderOf χ : ℤ) * Nat.gcdA (orderOf χ) m + (m : ℤ) * Nat.gcdB (orderOf χ) m) • y := by
          rw [← hbez]
      _ = ((orderOf χ : ℤ) * Nat.gcdA (orderOf χ) m) • y +
            ((m : ℤ) * Nat.gcdB (orderOf χ) m) • y := add_zsmul _ _ _
      _ = ((orderOf χ : ℤ) * Nat.gcdA (orderOf χ) m) • y := by rw [hy_second, add_zero]
  have h_ofAdd : Multiplicative.ofAdd y =
      (Multiplicative.ofAdd (Nat.gcdA (orderOf χ) m • y)) ^ (orderOf χ : ℤ) := by
    rw [← ofAdd_zsmul, ← mul_zsmul]
    exact congrArg Multiplicative.ofAdd hy_eq
  rw [charVal_def, h_ofAdd, map_zpow, ← MonoidHom.zpow_apply, hord_χ, MonoidHom.one_apply,
    Units.val_one]

/-- Characters in `charSylowSubgroup G p` depend only on `primaryPart G p x`. -/
theorem charVal_primaryPart_of_mem_charSylow {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {η : CharGroup G} (hη : η ∈ charSylowSubgroup G p) (x : G) :
    charVal η (primaryPart G p x) = charVal η x := by
  obtain ⟨b, hb⟩ := CommGroup.mem_primaryComponent.mp hη
  have hord_dvd : orderOf η ∣ p ^ b := orderOf_dvd_of_pow_eq_one hb
  have hcop : Nat.Coprime (orderOf η) (Nat.card G / p ^ (Nat.card G).factorization p) :=
    Nat.Coprime.coprime_dvd_left hord_dvd
      (Nat.Coprime.pow_left b (Nat.coprime_ordCompl hp Nat.card_pos.ne'))
  have hkill : charVal η (primeComplPart G p x) = 1 :=
    charVal_eq_one_of_coprime_order hcop
      (AddSubgroup.torsionBy.nsmul_iff.mp (primeComplPart_mem p x))
  calc charVal η (primaryPart G p x)
      = charVal η (primaryPart G p x) * charVal η (primeComplPart G p x) := by
          rw [hkill, mul_one]
    _ = charVal η (primaryPart G p x + primeComplPart G p x) := (charVal_add _ _ _).symm
    _ = charVal η x := by rw [primaryPart_add_primeComplPart hp x]

/-- Characters in `charPrimeComplSubgroup G p` depend only on `primeComplPart G p x`. -/
theorem charVal_primeComplPart_of_mem_charPrimeCompl {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {μ : CharGroup G} (hμ : μ ∈ charPrimeComplSubgroup G p) (x : G) :
    charVal μ (primeComplPart G p x) = charVal μ x := by
  set a := (Nat.card G).factorization p
  have hcop : Nat.Coprime (orderOf μ) (p ^ a) :=
    (mem_charPrimeComplSubgroup_iff.mp hμ).pow_right a
  have hmem_p : primaryPart G p x ∈ AddCommGroup.primaryComponent G p := primaryPart_mem p x
  rw [AddCommGroup.primaryComponent_eq_torsionBy_pow_factorization hp,
    AddSubgroup.torsionBy.nsmul_iff] at hmem_p
  have hkill : charVal μ (primaryPart G p x) = 1 :=
    charVal_eq_one_of_coprime_order hcop hmem_p
  calc charVal μ (primeComplPart G p x)
      = charVal μ (primaryPart G p x) * charVal μ (primeComplPart G p x) := by
          rw [hkill, one_mul]
    _ = charVal μ (primaryPart G p x + primeComplPart G p x) := (charVal_add _ _ _).symm
    _ = charVal μ x := by rw [primaryPart_add_primeComplPart hp x]

/-- Ramanujan sums of subgroups of `charSylowSubgroup G p` depend only on `primaryPart G p x`. -/
theorem ramanujanSum_primaryPart_of_le {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) {E : Subgroup (CharGroup G)} (hE : E ≤ charSylowSubgroup G p)
    (x : G) :
    ramanujanSum E (primaryPart G p x) = ramanujanSum E x := by
  rw [ramanujanSum_def, ramanujanSum_def]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [← primaryPart_neg]
  exact charVal_primaryPart_of_mem_charSylow hp (hE (mem_of_mem_cyclicGenerators hη)) (-x)

/-- Ramanujan sums of subgroups of `charPrimeComplSubgroup G p` depend only on
`primeComplPart G p x`. -/
theorem ramanujanSum_primeComplPart_of_le {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) {M : Subgroup (CharGroup G)} (hM : M ≤ charPrimeComplSubgroup G p)
    (x : G) :
    ramanujanSum M (primeComplPart G p x) = ramanujanSum M x := by
  rw [ramanujanSum_def, ramanujanSum_def]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [← primeComplPart_neg]
  exact charVal_primeComplPart_of_mem_charPrimeCompl hp (hM (mem_of_mem_cyclicGenerators hμ)) (-x)

end PrimaryDecomposition

/-! ### 2. Sylow Localization of the Cyclic Poset System -/

section SylowLocalization

private lemma orderOf_subgroup_elem {H : Type*} [Group H] {K : Subgroup H} {x : H} (hx : x ∈ K) :
    orderOf (⟨x, hx⟩ : K) = orderOf x :=
  (orderOf_injective K.subtype Subtype.coe_injective (⟨x, hx⟩ : K)).symm

private lemma isCyclic_of_le {H : Type*} [Group H] {A B : Subgroup H}
    (hB : IsCyclic B) (hAB : A ≤ B) : IsCyclic A := by
  obtain ⟨⟨b, hbB⟩, hbgen⟩ := hB.exists_generator
  have hbA : IsCyclic (A.subgroupOf B) := by
    let _ : IsCyclic B := ⟨⟨⟨b, hbB⟩, hbgen⟩⟩
    exact Subgroup.isCyclic (A.subgroupOf B)
  obtain ⟨⟨a, haA⟩, hagen⟩ := hbA.exists_generator
  refine ⟨⟨⟨a.1, haA⟩, fun ⟨x, hxA⟩ ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hagen ⟨⟨x, hAB hxA⟩, hxA⟩
  exact ⟨k, Subtype.ext (congrArg (fun u : B ↦ (u : H)) (congrArg Subtype.val hk))⟩

private lemma isCyclic_subgroupOf_of_le {H : Type*} [Group H] {A B : Subgroup H}
    (hA : IsCyclic A) (hAB : A ≤ B) : IsCyclic (A.subgroupOf B) := by
  obtain ⟨⟨a, haA⟩, hagen⟩ := hA.exists_generator
  refine ⟨⟨⟨⟨a, hAB haA⟩, haA⟩, fun ⟨⟨x, hxB⟩, hxA⟩ ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hagen ⟨x, hxA⟩
  exact ⟨k, Subtype.ext (Subtype.ext (congrArg (fun u : A ↦ (u : H)) hk))⟩

private lemma natCard_subgroupOf_of_le {H : Type*} [Group H] {A B : Subgroup H}
    (hAB : A ≤ B) : Nat.card (A.subgroupOf B) = Nat.card A := by
  calc Nat.card (A.subgroupOf B)
      = Nat.card ((A.subgroupOf B).map B.subtype) :=
        Nat.card_congr ((A.subgroupOf B).equivMapOfInjective B.subtype
          Subtype.coe_injective).toEquiv
    _ = Nat.card A := by rw [Subgroup.map_subgroupOf_eq_of_le hAB]

private lemma coprime_natCard_of_le_sylow_primeCompl {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {E M : Subgroup (CharGroup G)}
    (hE : E ≤ charSylowSubgroup G p) (hM : M ≤ charPrimeComplSubgroup G p) :
    Nat.Coprime (Nat.card E) (Nat.card M) := by
  have : Finite E := Subtype.finite
  have : Finite M := Subtype.finite
  have hEp : IsPGroup p E := fun ⟨η, hη⟩ ↦ by
    obtain ⟨b, hb⟩ := CommGroup.mem_primaryComponent.mp (hE hη)
    exact ⟨b, Subtype.ext hb⟩
  obtain ⟨r, hr⟩ := isPGroup_iff_card_dvd_pow.mp hEp
  refine Nat.Coprime.coprime_dvd_left hr (Nat.Coprime.pow_left r ?_)
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hpdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨μ, hμM⟩, hμ_ord⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  rw [orderOf_subgroup_elem hμM] at hμ_ord
  have hcop := mem_charPrimeComplSubgroup_iff.mp (hM hμM)
  rw [hμ_ord, Nat.coprime_self] at hcop
  exact hp.ne_one hcop

private lemma cyclic_subgroup_decomp_prime {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {C : Subgroup (CharGroup G)} (_hC : IsCyclic C) :
    C = (C ⊓ charSylowSubgroup G p) ⊔ (C ⊓ charPrimeComplSubgroup G p) := by
  apply le_antisymm
  · intro χ hχC
    have hfin : Finite (CharGroup G) := by
      let _ : Fintype G := Fintype.ofFinite G
      exact Fintype.finite inferInstance
    have hord_pos : 0 < orderOf χ := orderOf_pos χ
    set a := (orderOf χ).factorization p
    set m := orderOf χ / p ^ a
    have hcop : Nat.Coprime (p ^ a) m := (Nat.coprime_ordCompl hp hord_pos.ne').pow_left a
    have hbez := Nat.gcd_eq_gcd_ab (p ^ a) m
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let χ₁ : CharGroup G := χ ^ ((m : ℤ) * Nat.gcdB (p ^ a) m)
    let χ₂ : CharGroup G := χ ^ (((p ^ a : ℕ) : ℤ) * Nat.gcdA (p ^ a) m)
    have hlin : (m : ℤ) * Nat.gcdB (p ^ a) m + ((p ^ a : ℕ) : ℤ) * Nat.gcdA (p ^ a) m = 1 := by
      linear_combination -hbez
    have hprod : χ₁ * χ₂ = χ := by
      dsimp only [χ₁, χ₂]
      rw [← zpow_add, hlin, zpow_one]
    have hχ₁_mem : χ₁ ∈ C ⊓ charSylowSubgroup G p := by
      refine ⟨C.zpow_mem hχC _, CommGroup.mem_primaryComponent.mpr ⟨a, ?_⟩⟩
      dsimp only [χ₁]
      have hexp1 : ((m : ℤ) * Nat.gcdB (p ^ a) m) * ((p ^ a : ℕ) : ℤ) =
          ((p ^ a * m : ℕ) : ℤ) * Nat.gcdB (p ^ a) m := by
        rw [Int.natCast_mul]
        ring
      rw [← zpow_natCast, ← zpow_mul, hexp1, Nat.ordProj_mul_ordCompl_eq_self, zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hχ₂_mem : χ₂ ∈ C ⊓ charPrimeComplSubgroup G p := by
      refine ⟨C.zpow_mem hχC _, mem_charPrimeComplSubgroup_iff.mpr ?_⟩
      have hkill_m : χ₂ ^ m = 1 := by
        dsimp only [χ₂]
        have hexp2 : (((p ^ a : ℕ) : ℤ) * Nat.gcdA (p ^ a) m) * (m : ℤ) =
            ((p ^ a * m : ℕ) : ℤ) * Nat.gcdA (p ^ a) m := by
          rw [Int.natCast_mul]
          ring
        rw [← zpow_natCast, ← zpow_mul, hexp2, Nat.ordProj_mul_ordCompl_eq_self, zpow_mul,
          zpow_natCast, pow_orderOf_eq_one, one_zpow]
      exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hkill_m)
        (Nat.coprime_ordCompl hp hord_pos.ne').symm
    rw [← hprod]
    exact Subgroup.mul_mem_sup hχ₁_mem hχ₂_mem
  · exact sup_le inf_le_left inf_le_left

/-- Proposition 4.2 (`prop:sylow-localization`): under `GlobalEnergyConst G k x κ` with
`2 ≤ k ≤ |G| - 1` and `exp(G) ∣ k`, for any prime `p ∣ exp(G)` and cyclic `M ≤ Ĝ^{(p)}` of
order `d = exp(G) / p^{v_p(exp(G))}`, we have `R_M(x^{(p)}) ≠ 0`, `κ ≠ 0`, and for every
nontrivial cyclic `D ≤ Ĝ_p`,
`∑_{E ≤ Ĝ_p cyclic, D ≤ E} A_{d|E|} R_E(x_p) = κ / R_M(x^{(p)})`. -/
theorem sylow_localization {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G} {κ : ℂ}
    (he_dvd : Monoid.exponent (Multiplicative G) ∣ k)
    (hκ : GlobalEnergyConst G k x κ)
    {p : ℕ} (hp : p.Prime) (hpe : p ∣ Monoid.exponent (Multiplicative G))
    {M : Subgroup (CharGroup G)} (hM_le : M ≤ charPrimeComplSubgroup G p)
    (hM_cyc : IsCyclic M)
    (hM_card : Nat.card M =
      Monoid.exponent (Multiplicative G) /
        p ^ (Monoid.exponent (Multiplicative G)).factorization p) :
    ramanujanSum M (primeComplPart G p x) ≠ 0 ∧ κ ≠ 0 ∧
      ∀ D : Subgroup (CharGroup G), D ≠ ⊥ → IsCyclic D → D ≤ charSylowSubgroup G p →
        (by
          classical
          exact ∑ E ∈ (cyclicSubgroupsContaining D).filter (fun E ↦ E ≤ charSylowSubgroup G p),
            designCoeffA (Fintype.card G) k
              ((Monoid.exponent (Multiplicative G) /
                p ^ (Monoid.exponent (Multiplicative G)).factorization p) * Nat.card E) *
              ramanujanSum E (primaryPart G p x)) =
          κ / ramanujanSum M (primeComplPart G p x) := by
  classical
  set e : ℕ := Monoid.exponent (Multiplicative G)
  set d : ℕ := e / p ^ (e.factorization p)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hd_pos : 0 < d := Nat.ordCompl_pos p he_pos.ne'
  have hd_cop : Nat.Coprime d p := (Nat.coprime_ordCompl hp he_pos.ne').symm
  have hκ_ne : κ ≠ 0 := by
    intro hκ0
    let P := {C : Subgroup (CharGroup G) // C ≠ ⊥ ∧ IsCyclic C}
    let _ : Fintype (Subgroup (CharGroup G)) := Fintype.ofFinite _
    let _ : Fintype P := Fintype.ofFinite P
    let w : P → ℂ := fun C ↦ designCoeffA (Fintype.card G) k (Nat.card C.1) * ramanujanSum C.1 x
    have hzeta0 : ∀ a : P, upperZetaTransform w a = 0 := by
      intro a
      rw [upperZetaTransform_eq, ← hκ0, ← hκ a.1 a.2.1 a.2.2]
      refine Finset.sum_bij (fun C _ ↦ C.1) (fun C hC ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun C hC ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter] at hC
        exact mem_cyclicSubgroupsContaining_iff.mpr ⟨C.2.2, hC.2⟩
      · obtain ⟨hcycC, haC⟩ := mem_cyclicSubgroupsContaining_iff.mp hC
        have hneC : C ≠ ⊥ := fun hbot ↦ a.2.1 (le_bot_iff.mp (hbot ▸ haC))
        exact ⟨⟨C, hneC, hcycC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp_card : p ∣ Fintype.card (CharGroup G) := by
      rw [card_charGroup, ← Fintype.card_multiplicative]
      exact dvd_trans hpe Group.exponent_dvd_card
    obtain ⟨χ₀, hχ₀_ord⟩ := exists_prime_orderOf_dvd_card p hp_card
    let C₀ : Subgroup (CharGroup G) := Subgroup.zpowers χ₀
    have hC₀_card : Nat.card C₀ = p := by rw [Nat.card_zpowers, hχ₀_ord]
    have hC₀_ne : C₀ ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hC₀_card
      exact hp.ne_one hC₀_card.symm
    have hw0 : w ⟨C₀, hC₀_ne, Subgroup.isCyclic_zpowers χ₀⟩ = 0 :=
      eq_zero_of_upperZetaTransform_eq_zero hzeta0 ⟨C₀, hC₀_ne, Subgroup.isCyclic_zpowers χ₀⟩
    have hp_n : p ∣ Fintype.card G := by
      rw [← Fintype.card_multiplicative]
      exact dvd_trans hpe Group.exponent_dvd_card
    have hA_ne : designCoeffA (Fintype.card G) k (Nat.card C₀) ≠ 0 := by
      rw [hC₀_card]
      exact designCoeffA_ne_zero hp.two_le (dvd_trans hpe he_dvd) hp_n hk2 hkn
    have hR_ne : ramanujanSum C₀ x ≠ 0 := ramanujanSum_ne_zero_of_prime_card hp hC₀_card x
    exact mul_ne_zero hA_ne hR_ne hw0
  have hexp_char : Monoid.exponent (CharGroup G) = e := by
    have : HasEnoughRootsOfUnity ℂ e :=
      { prim := ⟨Complex.exp (2 * Real.pi * Complex.I / e),
          Complex.isPrimitiveRoot_exp e he_pos.ne'⟩
        cyc := by
          have : NeZero e := ⟨he_pos.ne'⟩
          refine isCyclic_of_injective_ringHom
            ((Units.coeHom ℂ).comp (rootsOfUnity e ℂ).subtype)
            (fun a b h ↦ Subtype.ext (Units.ext h)) }
    obtain ⟨eqv⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ
    exact Monoid.exponent_eq_of_mulEquiv eqv
  obtain ⟨η_max, hη_max⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (CharGroup G))
  rw [hexp_char] at hη_max
  let N : Subgroup (CharGroup G) := Subgroup.zpowers (η_max ^ d)
  have hN_card : Nat.card N = p ^ (e.factorization p) := by
    have hdiv_dvd : d ∣ e := Nat.ordCompl_dvd e p
    rw [Nat.card_zpowers, orderOf_pow' η_max hd_pos.ne', hη_max, Nat.gcd_eq_right hdiv_dvd]
    exact Nat.div_div_self (Nat.ordProj_dvd e p) he_pos.ne'
  have hN_le : N ≤ charSylowSubgroup G p := by
    rw [charSylowSubgroup_def, CommGroup.primaryComponent, Subgroup.zpowers_le]
    refine ⟨e.factorization p, ?_⟩
    rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, ← hη_max, pow_orderOf_eq_one]
  have hNM_cop : Nat.Coprime (Nat.card N) (Nat.card M) :=
    coprime_natCard_of_le_sylow_primeCompl hp hN_le hM_le
  have hNM_cyc : IsCyclic (N ⊔ M : Subgroup (CharGroup G)) :=
    isCyclic_sup_of_coprime (Subgroup.isCyclic_zpowers _) hM_cyc hNM_cop
  have hNM_card : Nat.card (N ⊔ M : Subgroup (CharGroup G)) = e := by
    rw [natCard_sup_of_coprime (Subgroup.isCyclic_zpowers _) hM_cyc hNM_cop, hN_card, hM_card,
      Nat.ordProj_mul_ordCompl_eq_self]
  have hNM_ne : (N ⊔ M : Subgroup (CharGroup G)) ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hNM_card
    have := Nat.le_of_dvd he_pos hpe
    have := hp.two_le
    omega
  have hNM_top : ∀ C : Subgroup (CharGroup G), IsCyclic C → (N ⊔ M) ≤ C → C = N ⊔ M := by
    intro C hC hle
    have : Finite C := Subtype.finite
    refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rw [hNM_card]
    obtain ⟨γ, hγ⟩ := C.isCyclic_iff_exists_zpowers_eq.mp hC
    rw [← hγ, Nat.card_zpowers, ← hexp_char]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
      (Monoid.order_dvd_exponent γ)
  have hNM_eq :
      designCoeffA (Fintype.card G) k e *
        (ramanujanSum N x * ramanujanSum M x) = κ := by
    have hsum := hκ (N ⊔ M) hNM_ne hNM_cyc
    have hfilt : cyclicSubgroupsContaining (N ⊔ M) = {N ⊔ M} := by
      ext C
      rw [mem_cyclicSubgroupsContaining_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hC, hle⟩ ↦ hNM_top C hC hle, fun h ↦ h.symm ▸ ⟨hNM_cyc, le_rfl⟩⟩
    rw [hfilt, Finset.sum_singleton, hNM_card,
      ramanujanSum_sup_of_coprime (Subgroup.isCyclic_zpowers _) hM_cyc hNM_cop x] at hsum
    exact hsum
  have hRM_x_ne : ramanujanSum M x ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hNM_eq
    exact hκ_ne hNM_eq.symm
  have hRM_ne : ramanujanSum M (primeComplPart G p x) ≠ 0 := by
    rwa [ramanujanSum_primeComplPart_of_le hp hM_le x]
  refine ⟨hRM_ne, hκ_ne, fun D hD hD_cyc hD_le ↦ ?_⟩
  have hDM_cop : Nat.Coprime (Nat.card D) (Nat.card M) :=
    coprime_natCard_of_le_sylow_primeCompl hp hD_le hM_le
  have hDM_cyc : IsCyclic (D ⊔ M : Subgroup (CharGroup G)) :=
    isCyclic_sup_of_coprime hD_cyc hM_cyc hDM_cop
  have hDM_ne : (D ⊔ M : Subgroup (CharGroup G)) ≠ ⊥ := fun hbot ↦
    hD (le_bot_iff.mp (hbot ▸ le_sup_left))
  have hbij :
      ∑ C ∈ cyclicSubgroupsContaining (D ⊔ M),
        designCoeffA (Fintype.card G) k (Nat.card C) * ramanujanSum C x =
      ∑ E ∈ (cyclicSubgroupsContaining D).filter (fun E ↦ E ≤ charSylowSubgroup G p),
        designCoeffA (Fintype.card G) k (d * Nat.card E) *
          (ramanujanSum E (primaryPart G p x) * ramanujanSum M (primeComplPart G p x)) := by
    refine Finset.sum_bij (fun C _ ↦ C ⊓ charSylowSubgroup G p)
      (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ hEq ↦ ?_) (fun E hE ↦ ?_) (fun C hC ↦ ?_)
    · obtain ⟨hC_cyc, hDMC⟩ := mem_cyclicSubgroupsContaining_iff.mp hC
      rw [Finset.mem_filter, mem_cyclicSubgroupsContaining_iff]
      refine ⟨⟨isCyclic_of_le hC_cyc inf_le_left,
        le_inf (le_trans le_sup_left hDMC) hD_le⟩, inf_le_right⟩
    · obtain ⟨hC₁_cyc, hDMC₁⟩ := mem_cyclicSubgroupsContaining_iff.mp hC₁
      obtain ⟨hC₂_cyc, hDMC₂⟩ := mem_cyclicSubgroupsContaining_iff.mp hC₂
      have hM_inf : ∀ C : Subgroup (CharGroup G), IsCyclic C → (D ⊔ M) ≤ C →
          C ⊓ charPrimeComplSubgroup G p = M := by
        intro C hC_cyc hDMC
        have hle1 : M ≤ C ⊓ charPrimeComplSubgroup G p :=
          le_inf (le_trans le_sup_right hDMC) hM_le
        have : Finite ↥(C ⊓ charPrimeComplSubgroup G p) := Subtype.finite
        refine (Subgroup.eq_of_le_of_card_ge hle1 ?_).symm
        rw [hM_card]
        obtain ⟨γ, hγ⟩ := (C ⊓ charPrimeComplSubgroup G p).isCyclic_iff_exists_zpowers_eq.mp
          (isCyclic_of_le hC_cyc inf_le_left)
        rw [← hγ, Nat.card_zpowers]
        have hγ_ord_e : orderOf γ ∣ e := by
          rw [← hexp_char]
          exact Monoid.order_dvd_exponent γ
        have hγ_cop : Nat.Coprime (orderOf γ) p :=
          mem_charPrimeComplSubgroup_iff.mp
            (Subgroup.mem_inf.mp (by rw [← hγ]; exact Subgroup.mem_zpowers γ)).2
        have hγ_cop_pa : Nat.Coprime (orderOf γ) (p ^ (e.factorization p)) :=
          hγ_cop.pow_right _
        have hmul_dvd : orderOf γ ∣ p ^ (e.factorization p) * d := by
          rwa [Nat.ordProj_mul_ordCompl_eq_self]
        exact Nat.le_of_dvd hd_pos (hγ_cop_pa.dvd_of_dvd_mul_left hmul_dvd)
      rw [cyclic_subgroup_decomp_prime hp hC₁_cyc, cyclic_subgroup_decomp_prime hp hC₂_cyc,
        hEq, hM_inf C₁ hC₁_cyc hDMC₁, hM_inf C₂ hC₂_cyc hDMC₂]
    · rw [Finset.mem_filter, mem_cyclicSubgroupsContaining_iff] at hE
      rcases hE with ⟨⟨hE_cyc, hDE⟩, hE_le⟩
      have hEM_cop : Nat.Coprime (Nat.card E) (Nat.card M) :=
        coprime_natCard_of_le_sylow_primeCompl hp hE_le hM_le
      refine ⟨E ⊔ M, mem_cyclicSubgroupsContaining_iff.mpr
        ⟨isCyclic_sup_of_coprime hE_cyc hM_cyc hEM_cop, sup_le_sup_right hDE M⟩, ?_⟩
      apply le_antisymm
      · intro χ hχ
        rcases Subgroup.mem_sup.mp hχ.1 with ⟨a, haE, b, hbM, rfl⟩
        have hb_eq_one : b = 1 := by
          have hb_sylow : b ∈ charSylowSubgroup G p := by
            have ha_sylow : a ∈ charSylowSubgroup G p := hE_le haE
            simpa using (charSylowSubgroup G p).mul_mem hχ.2
              ((charSylowSubgroup G p).inv_mem ha_sylow)
          have hdisj : Disjoint (charSylowSubgroup G p) (charPrimeComplSubgroup G p) := by
            rw [Subgroup.disjoint_def]
            intro z hz1 hz2
            obtain ⟨r, hr⟩ := CommGroup.mem_primaryComponent.mp hz1
            have hcop := (mem_charPrimeComplSubgroup_iff.mp hz2).pow_right r
            have hdvd : orderOf z ∣ 1 :=
              hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (orderOf_dvd_of_pow_eq_one hr)
            exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
          exact Subgroup.disjoint_def.mp hdisj hb_sylow (hM_le hbM)
        rw [hb_eq_one, mul_one]
        exact haE
      · exact le_inf le_sup_left hE_le
    · obtain ⟨hC_cyc, hDMC⟩ := mem_cyclicSubgroupsContaining_iff.mp hC
      have hM_inf : C ⊓ charPrimeComplSubgroup G p = M := by
        have hle1 : M ≤ C ⊓ charPrimeComplSubgroup G p :=
          le_inf (le_trans le_sup_right hDMC) hM_le
        have : Finite ↥(C ⊓ charPrimeComplSubgroup G p) := Subtype.finite
        refine (Subgroup.eq_of_le_of_card_ge hle1 ?_).symm
        rw [hM_card]
        obtain ⟨γ, hγ⟩ := (C ⊓ charPrimeComplSubgroup G p).isCyclic_iff_exists_zpowers_eq.mp
          (isCyclic_of_le hC_cyc inf_le_left)
        rw [← hγ, Nat.card_zpowers]
        have hγ_ord_e : orderOf γ ∣ e := by
          rw [← hexp_char]
          exact Monoid.order_dvd_exponent γ
        have hγ_cop : Nat.Coprime (orderOf γ) p :=
          mem_charPrimeComplSubgroup_iff.mp
            (Subgroup.mem_inf.mp (by rw [← hγ]; exact Subgroup.mem_zpowers γ)).2
        have hmul_dvd : orderOf γ ∣ p ^ (e.factorization p) * d := by
          rwa [Nat.ordProj_mul_ordCompl_eq_self]
        exact Nat.le_of_dvd hd_pos ((hγ_cop.pow_right _).dvd_of_dvd_mul_left hmul_dvd)
      have hC_eq : C = (C ⊓ charSylowSubgroup G p) ⊔ M := by
        calc C = (C ⊓ charSylowSubgroup G p) ⊔ (C ⊓ charPrimeComplSubgroup G p) :=
              cyclic_subgroup_decomp_prime hp hC_cyc
          _ = (C ⊓ charSylowSubgroup G p) ⊔ M := by rw [hM_inf]
      have hEM_cop : Nat.Coprime (Nat.card ↥(C ⊓ charSylowSubgroup G p)) (Nat.card ↥M) :=
        coprime_natCard_of_le_sylow_primeCompl hp inf_le_right hM_le
      have hcard_eq : Nat.card ↥C = Nat.card ↥((C ⊓ charSylowSubgroup G p) ⊔ M) :=
        congrArg (fun K : Subgroup (CharGroup G) ↦ Nat.card K) hC_eq
      have hcard_C : Nat.card ↥C = d * Nat.card ↥(C ⊓ charSylowSubgroup G p) := by
        rw [hcard_eq,
          natCard_sup_of_coprime (isCyclic_of_le hC_cyc inf_le_left) hM_cyc hEM_cop,
          hM_card, mul_comm]
      have hR_C : ramanujanSum C x =
          ramanujanSum (C ⊓ charSylowSubgroup G p) (primaryPart G p x) *
            ramanujanSum M (primeComplPart G p x) := by
        rw [congrArg (fun K : Subgroup (CharGroup G) ↦ ramanujanSum K x) hC_eq,
          ramanujanSum_sup_of_coprime (isCyclic_of_le hC_cyc inf_le_left) hM_cyc hEM_cop x,
          ramanujanSum_primaryPart_of_le hp inf_le_right x,
          ramanujanSum_primeComplPart_of_le hp hM_le x]
      rw [hcard_C, hR_C]
  have hsum_DM := hκ (D ⊔ M) hDM_ne hDM_cyc
  rw [hbij] at hsum_DM
  simp_rw [← mul_assoc] at hsum_DM
  rw [← Finset.sum_mul] at hsum_DM
  exact eq_div_of_mul_eq hRM_ne hsum_DM

end SylowLocalization

/-! ### 3. Degree-$p$ Cyclic Covers and Local Weight Identity -/

section RootCountAndWeights

/-- The `p`-th power subgroup `S^p = {y^p : y ∈ S}` of a commutative group `S`. -/
def mulPowPrimeSubgroup (S : Type*) [CommGroup S] (p : ℕ) : Subgroup S :=
  (powMonoidHom p).range

/-- Membership characterization for `mulPowPrimeSubgroup S p`. -/
@[simp, grind =]
lemma mem_mulPowPrimeSubgroup_iff {S : Type*} [CommGroup S] {p : ℕ} {x : S} :
    x ∈ mulPowPrimeSubgroup S p ↔ ∃ y : S, y ^ p = x := Iff.rfl

/-- The `m`-torsion subgroup `S[m] = {y ∈ S : y^m = 1}` of a commutative group `S`. -/
def mulTorsionSubgroup (S : Type*) [CommGroup S] (m : ℕ) : Subgroup S :=
  (powMonoidHom m).ker

/-- Membership characterization for `mulTorsionSubgroup S m`. -/
@[simp, grind =]
lemma mem_mulTorsionSubgroup_iff {S : Type*} [CommGroup S] {m : ℕ} {x : S} :
    x ∈ mulTorsionSubgroup S m ↔ x ^ m = 1 := Iff.rfl

/-- Product identity `|S[p]| * |S^p| = |S|` for any finite commutative group `S`. -/
theorem card_mulTorsion_mul_card_mulPowPrime (S : Type*) [CommGroup S] [Finite S] (p : ℕ) :
    Nat.card (mulTorsionSubgroup S p) * Nat.card (mulPowPrimeSubgroup S p) = Nat.card S := by
  rw [mulTorsionSubgroup, mulPowPrimeSubgroup, mul_comm, ← Subgroup.index_range,
    Subgroup.card_mul_index]

/-- The finset `ℛ(D)` of cyclic subgroups `E ≤ S` with `D < E` and `|E| = p * |D|`. -/
noncomputable def cyclicCoversPrimeMul {S : Type*} [CommGroup S] [Finite S]
    (p : ℕ) (D : Subgroup S) : Finset (Subgroup S) := by
  classical
  let _ : Fintype (Subgroup S) := Fintype.ofFinite _
  exact (Finset.univ : Finset (Subgroup S)).filter
    (fun E ↦ IsCyclic E ∧ D < E ∧ Nat.card E = p * Nat.card D)

/-- Membership characterization for `cyclicCoversPrimeMul p D`. -/
@[simp, grind =]
lemma mem_cyclicCoversPrimeMul_iff {S : Type*} [CommGroup S] [Finite S]
    {p : ℕ} {D E : Subgroup S} :
    E ∈ cyclicCoversPrimeMul p D ↔ IsCyclic E ∧ D < E ∧ Nat.card E = p * Nat.card D := by
  classical
  rw [cyclicCoversPrimeMul]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma orderOf_pow_prime_of_prime_pow {S : Type*} [Group S] {p s : ℕ} (hp : p.Prime)
    {y : S} (hy : orderOf y = p ^ (s + 1)) : orderOf (y ^ p) = p ^ s := by
  rw [orderOf_pow' y hp.ne_zero, hy, Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero s)),
    pow_succ', Nat.mul_div_cancel_left _ hp.pos]

private lemma orderOf_eq_prime_pow_succ_of_pow_prime {S : Type*} [Group S] {p s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) {y : S} (hyp : orderOf (y ^ p) = p ^ s) :
    orderOf y = p ^ (s + 1) := by
  have hy_kill : y ^ p ^ (s + 1) = 1 := by
    rw [pow_succ', pow_mul, ← hyp, pow_orderOf_eq_one]
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hy_kill)
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero] at ht
    have hy1 : y = 1 := orderOf_eq_one_iff.mp ht
    rw [hy1, one_pow, orderOf_one] at hyp
    have hgt1 : 1 < p ^ s := one_lt_pow₀ hp.one_lt (by omega)
    omega
  have hyp_ord : orderOf (y ^ p) = p ^ (t - 1) := by
    have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht_pos).symm
    exact orderOf_pow_prime_of_prime_pow hp (ht_eq ▸ ht)
  rw [hyp] at hyp_ord
  have hts : s = t - 1 := Nat.pow_right_injective hp.two_le hyp_ord
  rw [ht, show t = s + 1 by omega]

private lemma eq_of_isCyclic_of_natCard_eq {E : Type*} [Group E] [IsCyclic E] [Finite E]
    {A B : Subgroup E} (hcard : Nat.card A = Nat.card B) : A = B := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let d := Nat.card A
  have hd_pos : 0 < d := Nat.card_pos
  have hsub : ∀ H : Subgroup E, Nat.card H = d →
      (Finset.univ.filter (fun x : E ↦ x ∈ H)) ⊆ Finset.univ.filter (fun x : E ↦ x ^ d = 1) := by
    intro H hH x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have : Finite H := Subtype.finite
    have hdvd : orderOf (⟨x, hx⟩ : H) ∣ d := hH ▸ orderOf_dvd_natCard (x := (⟨x, hx⟩ : H))
    exact Subtype.ext_iff.mp (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  have hle : (Finset.univ.filter (fun x : E ↦ x ^ d = 1)).card ≤ d :=
    IsCyclic.card_pow_eq_one_le hd_pos
  have hcard_filt :
      ∀ H : Subgroup E, (Finset.univ.filter (fun x : E ↦ x ∈ H)).card = Nat.card H := by
    intro H
    let _ : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ ↦ (⟨x, (Finset.mem_filter.mp ‹_›).2⟩ : H))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun ⟨x, hx⟩ _ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hA_eq : Finset.univ.filter (fun x : E ↦ x ∈ A) =
      Finset.univ.filter (fun x : E ↦ x ^ d = 1) :=
    Finset.eq_of_subset_of_card_le (hsub A rfl) (by rw [hcard_filt A]; exact hle)
  have hB_eq : Finset.univ.filter (fun x : E ↦ x ∈ B) =
      Finset.univ.filter (fun x : E ↦ x ^ d = 1) :=
    Finset.eq_of_subset_of_card_le (hsub B hcard.symm) (by rw [hcard_filt B, ← hcard]; exact hle)
  ext x
  have hmem : x ∈ Finset.univ.filter (fun y : E ↦ y ∈ A) ↔
      x ∈ Finset.univ.filter (fun y : E ↦ y ∈ B) := by rw [hA_eq, hB_eq]
  simpa using hmem

/-- Lemma 4.3 (`lem:root-count`): for a finite abelian `p`-group `S` and nontrivial cyclic
`D ≤ S`, `|ℛ(D)| = |S[p]| / p` if `D ≤ S^p` and `0` otherwise. -/
theorem card_cyclicCoversPrimeMul {S : Type*} [CommGroup S] [Finite S]
    {p : ℕ} (hp : p.Prime) (hS : IsPGroup p S) {D : Subgroup S} (hD_ne : D ≠ ⊥)
    (hD_cyc : IsCyclic D) :
    (cyclicCoversPrimeMul p D).card =
      by
        classical
        exact if D ≤ mulPowPrimeSubgroup S p then Nat.card (mulTorsionSubgroup S p) / p else 0 := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Finite D := Subtype.finite
  have hDp : IsPGroup p D := fun ⟨x, hx⟩ ↦ by
    obtain ⟨k, hk⟩ := hS x
    exact ⟨k, Subtype.ext hk⟩
  obtain ⟨s, hs⟩ := isPGroup_iff_card_dvd_pow.mp hDp
  obtain ⟨s₀, -, hs₀⟩ := (Nat.dvd_prime_pow hp).mp hs
  have hs₀_pos : 1 ≤ s₀ := by
    by_contra h0
    have hzero : s₀ = 0 := by omega
    rw [hzero, pow_zero] at hs₀
    exact hD_ne (Subgroup.card_eq_one.mp hs₀)
  by_cases hD_le : D ≤ mulPowPrimeSubgroup S p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hD_le h)]
    let genFinset : Subgroup S → Finset S := fun H ↦
      Finset.univ.filter (fun z : S ↦ Subgroup.zpowers z = H)
    have hgen_card : ∀ H : Subgroup S, IsCyclic H →
        (genFinset H).card = Nat.totient (Nat.card H) := by
      intro H hH
      have : Finite H := Subtype.finite
      let _ : Fintype H := Fintype.ofFinite H
      have htot : (Finset.univ.filter (fun η : H ↦ orderOf η = Fintype.card H)).card =
          Nat.totient (Fintype.card H) :=
        IsCyclic.card_orderOf_eq_totient dvd_rfl
      rw [Nat.card_eq_fintype_card, ← htot]
      refine Finset.card_bij (fun z hz ↦ (⟨z, by
          have hz_eq : Subgroup.zpowers z = H := (Finset.mem_filter.mp hz).2
          rw [← hz_eq]
          exact Subgroup.mem_zpowers z⟩ : H))
        (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.mk.inj h) (fun ⟨z, hzH⟩ hord ↦ ?_)
      · have hz_eq : Subgroup.zpowers z = H := (Finset.mem_filter.mp hz).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [orderOf_subgroup_elem, ← Nat.card_zpowers, hz_eq, Nat.card_eq_fintype_card]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hord ⊢
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzH) ?_
        rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ← hord, orderOf_subgroup_elem hzH]
    let Y : Finset S := Finset.univ.filter (fun y : S ↦ Subgroup.zpowers (y ^ p) = D)
    have hY_lhs : Y.card = Nat.totient (p ^ s₀) * Nat.card (mulTorsionSubgroup S p) := by
      have hmaps : ∀ y ∈ Y, y ^ p ∈ genFinset D := fun y hy ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      have hY_sum : Y.card = ∑ _y ∈ Y, 1 := by simp
      rw [hY_sum, ← Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1)]
      have hfib_card : ∀ z ∈ genFinset D,
          (Y.filter (fun y : S ↦ y ^ p = z)).card = Nat.card (mulTorsionSubgroup S p) := by
        intro z hz
        have hz_eq : Subgroup.zpowers z = D := (Finset.mem_filter.mp hz).2
        have hzD : z ∈ D := by
          rw [← hz_eq]
          exact Subgroup.mem_zpowers z
        obtain ⟨y₀, hy₀⟩ := mem_mulPowPrimeSubgroup_iff.mp (hD_le hzD)
        have : Finite (mulTorsionSubgroup S p) := Subtype.finite
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Eq.symm (Finset.card_bij (fun t _ ↦ y₀ * t.1) (fun t _ ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel h)) (fun y hy ↦ ?_))
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y] at hz ⊢
          have hyp : (y₀ * t.1) ^ p = z := by
            rw [mul_pow, hy₀, mem_mulTorsionSubgroup_iff.mp t.2, mul_one]
          rw [hyp]
          exact ⟨(Finset.mem_filter.mp hz).2, rfl⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y] at hy
          refine ⟨⟨y₀⁻¹ * y, mem_mulTorsionSubgroup_iff.mpr ?_⟩, Finset.mem_univ _,
            mul_inv_cancel_left y₀ y⟩
          rw [mul_pow, inv_pow, hy₀, hy.2, inv_mul_cancel]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
        hgen_card D hD_cyc, hs₀]
    have hY_rhs : Y.card = (cyclicCoversPrimeMul p D).card * (p * Nat.totient (p ^ s₀)) := by
      have hmaps : ∀ y ∈ Y, Subgroup.zpowers y ∈ cyclicCoversPrimeMul p D := by
        intro y hy
        have hyp : Subgroup.zpowers (y ^ p) = D := (Finset.mem_filter.mp hy).2
        have hyp_ord : orderOf (y ^ p) = p ^ s₀ := by
          rw [← Nat.card_zpowers, hyp, hs₀]
        have hy_ord : orderOf y = p ^ (s₀ + 1) :=
          orderOf_eq_prime_pow_succ_of_pow_prime hp hs₀_pos hyp_ord
        rw [mem_cyclicCoversPrimeMul_iff]
        refine ⟨Subgroup.isCyclic_zpowers y, ?_, ?_⟩
        · rw [lt_iff_le_and_ne]
          refine ⟨by
            rw [← hyp]
            exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) p),
            ?_⟩
          intro hEq
          have hcards := congrArg (fun K : Subgroup S ↦ Nat.card K) hEq
          rw [hs₀, Nat.card_zpowers, hy_ord, pow_succ] at hcards
          have hpos : 0 < p ^ s₀ := pow_pos hp.pos s₀
          have := hp.two_le
          nlinarith
        · rw [Nat.card_zpowers, hy_ord, hs₀, pow_succ']
      have hY_sum : Y.card = ∑ _y ∈ Y, 1 := by simp
      rw [hY_sum, ← Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1)]
      have hfib_card : ∀ E ∈ cyclicCoversPrimeMul p D,
          (Y.filter (fun y : S ↦ Subgroup.zpowers y = E)).card = p * Nat.totient (p ^ s₀) := by
        intro E hE
        obtain ⟨hE_cyc, hDE, hE_card⟩ := mem_cyclicCoversPrimeMul_iff.mp hE
        have hEq_gen : Y.filter (fun y : S ↦ Subgroup.zpowers y = E) = genFinset E := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y, genFinset]
          refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
          have hy_ord : orderOf y = p ^ (s₀ + 1) := by
            rw [← Nat.card_zpowers, h, hE_card, hs₀, pow_succ']
          have hyp_ord : orderOf (y ^ p) = p ^ s₀ :=
            orderOf_pow_prime_of_prime_pow hp hy_ord
          have hyp_le_E : Subgroup.zpowers (y ^ p) ≤ E := by
            rw [← h]
            exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) p)
          have hDE_le : D ≤ E := hDE.le
          have hE_fin : Finite E := Subtype.finite
          have h1 : D.subgroupOf E = (Subgroup.zpowers (y ^ p)).subgroupOf E := by
            apply eq_of_isCyclic_of_natCard_eq
            rw [natCard_subgroupOf_of_le hDE_le, hs₀,
              natCard_subgroupOf_of_le hyp_le_E, Nat.card_zpowers, hyp_ord]
          ext z
          refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
          · have hz' : (⟨z, hyp_le_E hz⟩ : E) ∈ (Subgroup.zpowers (y ^ p)).subgroupOf E := hz
            rw [← h1] at hz'
            exact hz'
          · have hz' : (⟨z, hDE_le hz⟩ : E) ∈ D.subgroupOf E := hz
            rw [h1] at hz'
            exact hz'
        rw [hEq_gen, hgen_card E hE_cyc, hE_card, hs₀, ← pow_succ',
          Nat.totient_prime_pow hp (Nat.succ_pos s₀), Nat.totient_prime_pow hp hs₀_pos]
        cases s₀ with
        | zero => omega
        | succ k => simp [pow_succ]; ring
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    have htot_pos : 0 < Nat.totient (p ^ s₀) :=
      Nat.totient_pos.mpr (pow_pos hp.pos s₀)
    have hmul_eq : Nat.totient (p ^ s₀) * Nat.card (mulTorsionSubgroup S p) =
        Nat.totient (p ^ s₀) * ((cyclicCoversPrimeMul p D).card * p) := by
      rw [← hY_lhs, hY_rhs]
      ring
    have hcancel := Nat.mul_left_cancel htot_pos hmul_eq
    rw [hcancel, Nat.mul_div_cancel _ hp.pos]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hD_le), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro E hE
    obtain ⟨hE_cyc, hDE, hE_card⟩ := mem_cyclicCoversPrimeMul_iff.mp hE
    have hE_fin : Finite E := Subtype.finite
    obtain ⟨γ, hγ⟩ := E.isCyclic_iff_exists_zpowers_eq.mp hE_cyc
    have hγ_ord : orderOf γ = p ^ (s₀ + 1) := by
      rw [← Nat.card_zpowers, hγ, hE_card, hs₀, pow_succ']
    have hγp_ord : orderOf (γ ^ p) = p ^ s₀ := orderOf_pow_prime_of_prime_pow hp hγ_ord
    have hγp_le : Subgroup.zpowers (γ ^ p) ≤ E := by
      rw [← hγ]
      exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) p)
    have huniq : D.subgroupOf E = (Subgroup.zpowers (γ ^ p)).subgroupOf E := by
      apply eq_of_isCyclic_of_natCard_eq
      rw [natCard_subgroupOf_of_le hDE.le, hs₀,
        natCard_subgroupOf_of_le hγp_le, Nat.card_zpowers, hγp_ord]
    apply hD_le
    intro z hzD
    have hz' : (⟨z, hDE.le hzD⟩ : E) ∈ D.subgroupOf E := hzD
    rw [huniq] at hz'
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz'
    refine mem_mulPowPrimeSubgroup_iff.mpr ⟨γ ^ k, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact hk

/-- Lemma 4.4 (`lem:local-weight-identity`): on `S = charSylowSubgroup G p`, for every nontrivial
cyclic `D ≤ S`,
`A_{d|D|} R_D(x_p) = (1 - ℓ) κ_p` if `D ≤ S^p` and `κ_p` otherwise, where `ℓ = |S[p]| / p`. -/
theorem local_weight_identity {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} {x : G} {p : ℕ} (hp : p.Prime)
    {d : ℕ} {κ_p : ℂ}
    (hloc : ∀ D : Subgroup (CharGroup G), D ≠ ⊥ → IsCyclic D → D ≤ charSylowSubgroup G p →
      (by
        classical
        exact ∑ E ∈ (cyclicSubgroupsContaining D).filter (fun E ↦ E ≤ charSylowSubgroup G p),
          designCoeffA (Fintype.card G) k (d * Nat.card E) *
            ramanujanSum E (primaryPart G p x)) = κ_p)
    {D : Subgroup (CharGroup G)} (hD_ne : D ≠ ⊥) (hD_cyc : IsCyclic D)
    (hD_le : D ≤ charSylowSubgroup G p) :
    designCoeffA (Fintype.card G) k (d * Nat.card D) *
        ramanujanSum D (primaryPart G p x) =
      by
        classical
        exact if D.subgroupOf (charSylowSubgroup G p) ≤
            mulPowPrimeSubgroup (charSylowSubgroup G p) p then
          (1 - ((Nat.card (mulTorsionSubgroup (charSylowSubgroup G p) p) / p : ℕ) : ℂ)) * κ_p
        else κ_p := by
  classical
  set S := charSylowSubgroup G p
  have hS_fin : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  let P := {E : Subgroup S // E ≠ ⊥ ∧ IsCyclic E}
  let _ : Fintype (Subgroup S) := Fintype.ofFinite _
  let _ : Fintype P := Fintype.ofFinite P
  let w : P → ℂ := fun E ↦
    designCoeffA (Fintype.card G) k (d * Nat.card (E.1.map S.subtype)) *
      ramanujanSum (E.1.map S.subtype) (primaryPart G p x)
  have hzeta : ∀ B : P, upperZetaTransform w B = κ_p := by
    intro B
    rw [upperZetaTransform_eq]
    have hB_map_ne : B.1.map S.subtype ≠ ⊥ := by
      intro hbot
      apply B.2.1
      ext y
      simp only [Subgroup.mem_bot]
      refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ B.1.one_mem⟩
      have hy_mem : (y : CharGroup G) ∈ B.1.map S.subtype := ⟨y, hy, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hy_mem
      exact Subtype.ext hy_mem
    have hB_map_cyc : IsCyclic (B.1.map S.subtype) := by
      obtain ⟨γ, hγ⟩ := B.1.isCyclic_iff_exists_zpowers_eq.mp B.2.2
      refine (B.1.map S.subtype).isCyclic_iff_exists_zpowers_eq.mpr ⟨γ.1, ?_⟩
      ext z
      simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_map]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨γ ^ m, ?_, by simpa using hm⟩,
        fun ⟨y, hy, hyz⟩ ↦ ?_⟩
      · rw [← hγ]; exact (Subgroup.zpowers γ).zpow_mem (Subgroup.mem_zpowers γ) m
      · rw [← hγ] at hy
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact ⟨m, by rw [← hyz, ← hm]; simp⟩
    rw [← hloc (B.1.map S.subtype) hB_map_ne hB_map_cyc (Subgroup.map_subtype_le B.1)]
    refine Finset.sum_bij (fun E _ ↦ E.1.map S.subtype) (fun E hE ↦ ?_)
      (fun E₁ _ E₂ _ hEq ↦ ?_) (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, mem_cyclicSubgroupsContaining_iff]
      refine ⟨⟨?_, Subgroup.map_mono (Finset.mem_filter.mp hE).2⟩, Subgroup.map_subtype_le E.1⟩
      obtain ⟨γ, hγ⟩ := E.1.isCyclic_iff_exists_zpowers_eq.mp E.2.2
      refine (E.1.map S.subtype).isCyclic_iff_exists_zpowers_eq.mpr ⟨γ.1, ?_⟩
      ext z
      simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_map]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨γ ^ m, ?_, by simpa using hm⟩,
        fun ⟨y, hy, hyz⟩ ↦ ?_⟩
      · rw [← hγ]; exact (Subgroup.zpowers γ).zpow_mem (Subgroup.mem_zpowers γ) m
      · rw [← hγ] at hy
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact ⟨m, by rw [← hyz, ← hm]; simp⟩
    · apply Subtype.ext
      ext y
      have hmem : (y : CharGroup G) ∈ E₁.1.map S.subtype ↔
          (y : CharGroup G) ∈ E₂.1.map S.subtype := by rw [hEq]
      simpa [Subgroup.mem_map] using hmem
    · rw [Finset.mem_filter, mem_cyclicSubgroupsContaining_iff] at hF
      rcases hF with ⟨⟨hF_cyc, hBF⟩, hF_le⟩
      let E₀ : Subgroup S := F.subgroupOf S
      have hE₀_map : E₀.map S.subtype = F := Subgroup.map_subgroupOf_eq_of_le hF_le
      have hE₀_cyc : IsCyclic E₀ := isCyclic_subgroupOf_of_le hF_cyc hF_le
      have hE₀_ne : E₀ ≠ ⊥ := fun hbot ↦ hB_map_ne (by
        rw [← hE₀_map, hbot, Subgroup.map_bot] at hBF
        exact le_bot_iff.mp hBF)
      refine ⟨⟨E₀, hE₀_ne, hE₀_cyc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hE₀_map⟩
      intro y hy
      exact hBF ⟨y, hy, rfl⟩
  let D₀ : P := ⟨D.subgroupOf S,
    fun hbot ↦ hD_ne (by
      have hmap := Subgroup.map_subgroupOf_eq_of_le hD_le
      rw [hbot, Subgroup.map_bot] at hmap
      exact hmap.symm),
    isCyclic_subgroupOf_of_le hD_cyc hD_le⟩
  let R : Finset P := Finset.univ.filter (fun E : P ↦ E.1 ∈ cyclicCoversPrimeMul p D₀.1)
  have hR_gt : ∀ r ∈ R, D₀ < r := fun r hr ↦
    (mem_cyclicCoversPrimeMul_iff.mp (Finset.mem_filter.mp hr).2).2.1
  have hR_uniq : ∀ B : P, D₀ < B → ∃! r ∈ R, r ≤ B := by
    intro B hDB
    have hB_fin : Finite B.1 := Subtype.finite
    have hD_fin : Finite D₀.1 := Subtype.finite
    have hSp : IsPGroup p S := CommGroup.primaryComponent.isPGroup
    have hBp : IsPGroup p B.1 := fun ⟨x, hx⟩ ↦ by
      obtain ⟨k, hk⟩ := hSp x
      exact ⟨k, Subtype.ext hk⟩
    have hDp : IsPGroup p D₀.1 := fun ⟨x, hx⟩ ↦ by
      obtain ⟨k, hk⟩ := hSp x
      exact ⟨k, Subtype.ext hk⟩
    obtain ⟨s, hs⟩ := isPGroup_iff_card_dvd_pow.mp hDp
    obtain ⟨s', -, hs'⟩ := (Nat.dvd_prime_pow hp).mp hs
    obtain ⟨t, ht⟩ := isPGroup_iff_card_dvd_pow.mp hBp
    obtain ⟨t', -, ht'⟩ := (Nat.dvd_prime_pow hp).mp ht
    have hst : s' < t' := by
      have hle_card : Nat.card D₀.1 ≤ Nat.card B.1 :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hDB.le)
      have hlt_card : Nat.card D₀.1 < Nat.card B.1 :=
        Nat.lt_of_le_of_ne hle_card fun hc ↦
          hDB.ne (Subtype.ext (Subgroup.eq_of_le_of_card_ge hDB.le hc.ge))
      rw [hs', ht'] at hlt_card
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_card
    obtain ⟨γ, hγ⟩ := B.1.isCyclic_iff_exists_zpowers_eq.mp B.2.2
    have hγ_ord : orderOf γ = p ^ t' := by
      rw [← Nat.card_zpowers, hγ, ht']
    let e_gen : S := γ ^ (p ^ (t' - (s' + 1)))
    have he_gen_ord : orderOf e_gen = p ^ (s' + 1) := by
      dsimp only [e_gen]
      have hdiv_dvd : p ^ (t' - (s' + 1)) ∣ p ^ t' := pow_dvd_pow p (by omega)
      rw [orderOf_pow' γ (pow_ne_zero _ hp.ne_zero), hγ_ord, Nat.gcd_eq_right hdiv_dvd,
        Nat.pow_div (by omega : t' - (s' + 1) ≤ t') hp.pos]
      congr 1
      omega
    let E₁ : Subgroup S := Subgroup.zpowers e_gen
    have hE₁_le_B : E₁ ≤ B.1 := by
      rw [Subgroup.zpowers_le, ← hγ]
      exact (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) _
    have hE₁_card : Nat.card E₁ = p * Nat.card D₀.1 := by
      rw [Nat.card_zpowers, he_gen_ord, hs', pow_succ']
    have hD_le_E₁ : D₀.1 ≤ E₁ := by
      have he_gen_p_ord : orderOf (e_gen ^ p) = p ^ s' := by
        have hs1 : 1 ≤ s' := by
          by_contra h0
          have hs0 : s' = 0 := by omega
          rw [hs0, pow_zero] at hs'
          exact D₀.2.1 (Subgroup.card_eq_one.mp hs')
        exact orderOf_pow_prime_of_prime_pow hp he_gen_ord
      have hle_B : Subgroup.zpowers (e_gen ^ p) ≤ B.1 :=
        le_trans
          (Subgroup.zpowers_le.mpr
            ((Subgroup.zpowers e_gen).pow_mem (Subgroup.mem_zpowers e_gen) p))
          hE₁_le_B
      have huniq : D₀.1.subgroupOf B.1 = (Subgroup.zpowers (e_gen ^ p)).subgroupOf B.1 := by
        have : IsCyclic B.1 := B.2.2
        apply eq_of_isCyclic_of_natCard_eq
        rw [natCard_subgroupOf_of_le hDB.le, hs',
          natCard_subgroupOf_of_le hle_B, Nat.card_zpowers, he_gen_p_ord]
      intro y hyD
      have hy' : (⟨y, hDB.le hyD⟩ : B.1) ∈ D₀.1.subgroupOf B.1 := hyD
      rw [huniq] at hy'
      exact Subgroup.zpowers_le.mpr
        ((Subgroup.zpowers e_gen).pow_mem (Subgroup.mem_zpowers e_gen) p) hy'
    have hD_lt_E₁ : D₀.1 < E₁ := by
      rw [lt_iff_le_and_ne]
      refine ⟨hD_le_E₁, fun hEq ↦ ?_⟩
      have hc := congrArg (fun K : Subgroup S ↦ Nat.card K) hEq
      rw [hE₁_card, hs'] at hc
      have := hp.two_le
      have := pow_pos hp.pos s'
      nlinarith
    have hE₁_ne : E₁ ≠ ⊥ := fun hbot ↦ D₀.2.1 (le_bot_iff.mp (le_trans hD_le_E₁ (le_of_eq hbot)))
    refine ⟨⟨E₁, hE₁_ne, Subgroup.isCyclic_zpowers e_gen⟩,
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_cyclicCoversPrimeMul_iff.mpr ⟨Subgroup.isCyclic_zpowers e_gen, hD_lt_E₁, hE₁_card⟩⟩,
        hE₁_le_B⟩, ?_⟩
    rintro ⟨E₂, hE₂_ne, hE₂_cyc⟩ ⟨hE₂R, hE₂_le_B⟩
    obtain ⟨_, _, hE₂_card⟩ := mem_cyclicCoversPrimeMul_iff.mp (Finset.mem_filter.mp hE₂R).2
    have huniqE : E₂.subgroupOf B.1 = E₁.subgroupOf B.1 := by
      have : IsCyclic B.1 := B.2.2
      apply eq_of_isCyclic_of_natCard_eq
      rw [natCard_subgroupOf_of_le hE₂_le_B, hE₂_card,
        natCard_subgroupOf_of_le hE₁_le_B, hE₁_card]
    apply Subtype.ext
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hy' : (⟨y, hE₂_le_B hy⟩ : B.1) ∈ E₂.subgroupOf B.1 := hy
      rw [huniqE] at hy'
      exact hy'
    · have hy' : (⟨y, hE₁_le_B hy⟩ : B.1) ∈ E₁.subgroupOf B.1 := hy
      rw [← huniqE] at hy'
      exact hy'
  have hstep := one_step_zeta_identity hzeta hR_gt hR_uniq
  have hD₀_map : D₀.1.map S.subtype = D := Subgroup.map_subgroupOf_eq_of_le hD_le
  have hR_card : R.card = (cyclicCoversPrimeMul p D₀.1).card := by
    refine Finset.card_bij (fun r _ ↦ r.1)
      (fun r hr ↦ (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun E hE ↦ ?_)
    obtain ⟨hE_cyc, hDE, _⟩ := mem_cyclicCoversPrimeMul_iff.mp hE
    have hE_ne : E ≠ ⊥ := fun hbot ↦ D₀.2.1 (le_bot_iff.mp (hbot ▸ hDE.le))
    exact ⟨⟨E, hE_ne, hE_cyc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩
  have hwD₀ : w D₀ = designCoeffA (Fintype.card G) k (d * Nat.card D) *
      ramanujanSum D (primaryPart G p x) := by
    dsimp only [w]
    rw [hD₀_map]
  rw [hwD₀] at hstep
  have hSp : IsPGroup p S := CommGroup.primaryComponent.isPGroup
  have hcard_cov := card_cyclicCoversPrimeMul hp hSp D₀.2.1 D₀.2.2
  dsimp only [D₀] at hstep hR_card hcard_cov
  rw [hstep, hR_card, hcard_cov]
  split_ifs <;> simp

end RootCountAndWeights

end Papers.arxiv_2607_24426
