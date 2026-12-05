module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.EndomorphismReduction

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Large-Modulus Prime-Power Cohomology: Expansions, Simplifications, and Dyadic Case

This module formalizes the first part of Subsection 2.2 of `arXiv:2606.05520v1`: modular quotient
and product-subgroup utilities, the binomial action and Spivey $2$-cocycle expansions in the
large-modulus regime, the simplified action and $2$-cocycle formulas for $p = 2$, odd $p$ with
$2\eta \le r$, and $a = 1$, and the complete classification and cohomology group structures in the
dyadic case $(p, \eta, r) = (2, 1, 2)$. All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.zmodHomOfNsmul`,
  `Papers.arxiv_2606_05520.quotientProdSubgroupAddEquiv`,
  `Papers.arxiv_2606_05520.quotientZmultiplesPowOfLeAddEquiv`,
  `Papers.arxiv_2606_05520.quotientZmultiplesProdAddEquiv`,
  `Papers.arxiv_2606_05520.isCompleteCosetRepSet_zmultiples_prod`,
  `Papers.arxiv_2606_05520.quotientCongrSubgroupEq`: modular quotient and coset-representative
  utilities for products of prime-power subgroups.
- `Papers.arxiv_2606_05520.kParam22`, `Papers.arxiv_2606_05520.action_subsec22_eq`,
  `Papers.arxiv_2606_05520.fCocycle_subsec22_eq`: binomial action and Spivey $2$-cocycle
  expansions in the regime `IsSubsec22Regime p η r`.
- `Papers.arxiv_2606_05520.dyadic_action_simplified`,
  `Papers.arxiv_2606_05520.dyadic_rightAction_simplified`,
  `Papers.arxiv_2606_05520.dyadic_fCocycle_simplified`,
  `Papers.arxiv_2606_05520.odd_two_eta_le_r_action_simplified`,
  `Papers.arxiv_2606_05520.odd_two_eta_le_r_fCocycle_simplified`,
  `Papers.arxiv_2606_05520.action_one_simplified`,
  `Papers.arxiv_2606_05520.fCocycle_one_simplified`: simplified action and cocycle formulas.
- `Papers.arxiv_2606_05520.admissible_dyadic_iff`,
  `Papers.arxiv_2606_05520.prop_4_10_prime_dyadic_0_1`,
  `Papers.arxiv_2606_05520.prop_4_10_prime_dyadic_0_3`,
  `Papers.arxiv_2606_05520.prop_4_10_prime_dyadic_2_1`,
  `Papers.arxiv_2606_05520.prop_4_10_prime_dyadic_2_3`,
  `Papers.arxiv_2606_05520.h2ModelZp_dyadic_1_0_equiv`,
  `Papers.arxiv_2606_05520.h2ModelZp_dyadic_1_2_equiv`,
  `Papers.arxiv_2606_05520.h2ModelZp_dyadic_3_0_equiv`,
  `Papers.arxiv_2606_05520.h2ModelZp_dyadic_3_2_equiv`: dyadic coset representatives and group
  structures.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Subsection 2.2 equations `\label{accion1 ej 4'}` and `\label{cociclo1 ej 4'}` (lines 928–948):
    `kParam22`, `action_subsec22_eq`, `fCocycle_subsec22_eq`.
  - Remark on simplified formulas (lines 1497–1511): `dyadic_action_simplified`,
    `dyadic_rightAction_simplified`, `dyadic_fCocycle_simplified`,
    `odd_two_eta_le_r_action_simplified`, `odd_two_eta_le_r_fCocycle_simplified`,
    `action_one_simplified`, `fCocycle_one_simplified`.
  - Theorem `\label{prop 4.10'}` First Case (lines 1023–1037, 1100–1122) and Remark (lines
    1521–1524): `admissible_dyadic_iff`, `prop_4_10_prime_dyadic_*`, `h2ModelZp_dyadic_*_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05520

/-! ### Shared modular quotient and product-subgroup utilities -/

/-- Additive homomorphism $\mathbb{Z}/n\mathbb{Z} \to+ A$ sending $1 \mapsto g$ when $n \cdot g =
0$. -/
def zmodHomOfNsmul {A : Type*} [AddGroup A] (n : ℕ) (g : A) (hg : n • g = 0) :
    ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A g, by simp [hg]⟩

/-- Evaluation of `zmodHomOfNsmul` on `z : ZMod n`. -/
@[simp]
theorem zmodHomOfNsmul_apply {A : Type*} [AddGroup A] {n : ℕ} [NeZero n] (g : A)
    (hg : n • g = 0) (z : ZMod n) : zmodHomOfNsmul n g hg z = z.val • g := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast]
  rw [zmodHomOfNsmul, ZMod.lift_coe]
  exact natCast_zsmul g z.val

/-- Evaluation of `zmodHomOfNsmul` on an integer cast `(m : ZMod n)`. -/
theorem zmodHomOfNsmul_intCast {A : Type*} [AddGroup A] (n : ℕ) (g : A) (hg : n • g = 0)
    (m : ℤ) : zmodHomOfNsmul n g hg (m : ZMod n) = m • g := by
  rw [zmodHomOfNsmul, ZMod.lift_coe]; simp

private lemma pow_zmod_eq_zero_of_le {p r k : ℕ} (h : r ≤ k) :
    (p : ZMod (p ^ r)) ^ k = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p h

/-- Additive isomorphism $(A_1 \times A_2)/(B_1 \times B_2) \simeq+ (A_1/B_1) \times (A_2/B_2)$. -/
noncomputable def quotientProdSubgroupAddEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (A₁ B₁ : AddSubgroup M₁) (A₂ B₂ : AddSubgroup M₂) :
    ↥(A₁.prod A₂) ⧸ (B₁.prod B₂).comap (A₁.prod A₂).subtype ≃+
      (↥A₁ ⧸ B₁.comap A₁.subtype) × (↥A₂ ⧸ B₂.comap A₂.subtype) := by
  let φ : ↥(A₁.prod A₂) →+ (↥A₁ ⧸ B₁.comap A₁.subtype) × (↥A₂ ⧸ B₂.comap A₂.subtype) :=
    AddMonoidHom.mk'
      (fun x ↦ (QuotientAddGroup.mk ⟨x.1.1, x.2.1⟩, QuotientAddGroup.mk ⟨x.1.2, x.2.2⟩))
      (fun _ _ ↦ by ext <;> rfl)
  have hsurj : Function.Surjective φ := by
    rintro ⟨q₁, q₂⟩
    rcases QuotientAddGroup.mk_surjective q₁ with ⟨⟨a₁, ha₁⟩, rfl⟩
    rcases QuotientAddGroup.mk_surjective q₂ with ⟨⟨a₂, ha₂⟩, rfl⟩
    exact ⟨⟨(a₁, a₂), ⟨ha₁, ha₂⟩⟩, rfl⟩
  have hker : φ.ker = (B₁.prod B₂).comap (A₁.prod A₂).subtype := by
    ext ⟨⟨a₁, a₂⟩, ha₁, ha₂⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
      AddSubgroup.mem_prod, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, φ, AddMonoidHom.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- For prime $p$ and $k \le m \le r$,
$(p^k \mathbb{Z}/p^r\mathbb{Z}) / (p^m \mathbb{Z}/p^r\mathbb{Z}) \simeq+
\mathbb{Z}/p^{m - k}\mathbb{Z}$. -/
noncomputable def quotientZmultiplesPowOfLeAddEquiv {p r k m : ℕ} (hp : p.Prime) (hkm : k ≤ m)
    (hmr : m ≤ r) :
    ↥(AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r))) ⧸
        (AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ r))).comap
          (AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r))).subtype ≃+
      ZMod (p ^ (m - k)) := by
  have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero (m - k) hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let A := AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r))
  let B := AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ r))
  let g : ↥A ⧸ B.comap A.subtype :=
    QuotientAddGroup.mk ⟨((p ^ k : ℕ) : ZMod (p ^ r)), AddSubgroup.mem_zmultiples _⟩
  have hord : p ^ (m - k) • g = 0 := by
    change QuotientAddGroup.mk (p ^ (m - k) •
      (⟨((p ^ k : ℕ) : ZMod (p ^ r)), AddSubgroup.mem_zmultiples _⟩ : ↥A)) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    change (p ^ (m - k) • ((p ^ k : ℕ) : ZMod (p ^ r))) ∈ B
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hkm]
    exact AddSubgroup.mem_zmultiples _
  let φ : ZMod (p ^ (m - k)) →+ ↥A ⧸ B.comap A.subtype := zmodHomOfNsmul (p ^ (m - k)) g hord
  refine (AddEquiv.ofBijective φ ⟨?_, ?_⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro z hz
    rw [zmodHomOfNsmul_apply] at hz
    change QuotientAddGroup.mk (z.val •
      (⟨((p ^ k : ℕ) : ZMod (p ^ r)), AddSubgroup.mem_zmultiples _⟩ : ↥A)) = 0 at hz
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at hz
    change (z.val • ((p ^ k : ℕ) : ZMod (p ^ r))) ∈ B at hz
    rw [nsmul_eq_mul, ZMod.mem_zmultiples_pow_iff_le_pVal hp hmr, Nat.cast_pow,
      ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp] at hz
    have hmk_le_r : m - k ≤ r := by omega
    have hdvd := (ZMod.pow_dvd_val_iff_le_pVal hp hmk_le_r (z.val : ZMod (p ^ r))).mpr (by omega)
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le z.val_lt (Nat.pow_le_pow_right hp.pos hmk_le_r))]
      at hdvd
    rw [← ZMod.natCast_zmod_val z, Nat.eq_zero_of_dvd_of_lt hdvd z.val_lt, Nat.cast_zero]
  · intro q
    rcases QuotientAddGroup.mk_surjective q with ⟨⟨_, n, rfl⟩, rfl⟩
    exact ⟨(n : ZMod (p ^ (m - k))), zmodHomOfNsmul_intCast (p ^ (m - k)) g hord n⟩

/-- Product version of `quotientZmultiplesPowOfLeAddEquiv`. -/
noncomputable def quotientZmultiplesProdAddEquiv {p r k₁ m₁ k₂ m₂ : ℕ} (hp : p.Prime)
    (hk₁ : k₁ ≤ m₁) (hm₁ : m₁ ≤ r) (hk₂ : k₂ ≤ m₂) (hm₂ : m₂ ≤ r) :
    ↥((AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ k₂ : ℕ) : ZMod (p ^ r)))) ⧸
      ((AddSubgroup.zmultiples ((p ^ m₁ : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ m₂ : ℕ) : ZMod (p ^ r)))).comap
          ((AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))).prod
            (AddSubgroup.zmultiples ((p ^ k₂ : ℕ) : ZMod (p ^ r)))).subtype ≃+
      ZMod (p ^ (m₁ - k₁)) × ZMod (p ^ (m₂ - k₂)) :=
  (quotientProdSubgroupAddEquiv _ _ _ _).trans
    (AddEquiv.prodCongr (quotientZmultiplesPowOfLeAddEquiv hp hk₁ hm₁)
      (quotientZmultiplesPowOfLeAddEquiv hp hk₂ hm₂))

/-- For prime $p$ and $k \le r$, if $p^{r - k} z_1 = p^{r - k} z_2$ in $\mathbb{Z}/p^r\mathbb{Z}$
with $z_1, z_2 < p^k$, then $z_1 = z_2$. -/
theorem eq_of_pow_mul_natCast_eq {p r k z₁ z₂ : ℕ} (hp : p.Prime) (hkr : k ≤ r)
    (hz₁ : z₁ < p ^ k) (hz₂ : z₂ < p ^ k)
    (heq : (p : ZMod (p ^ r)) ^ (r - k) * (z₁ : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ (r - k) * (z₂ : ZMod (p ^ r))) :
    z₁ = z₂ := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hsub : ((p ^ (r - k) : ℕ) : ZMod (p ^ r)) * ((z₁ : ZMod (p ^ r)) - (z₂ : ZMod (p ^ r))) =
      0 := by rw [Nat.cast_pow, mul_sub, heq, sub_self]
  have hpv := (ZMod.pow_mul_eq_zero_iff_le_pVal hp hkr _).mp hsub
  have hhom := (ZMod.castHom_eq_zero_iff_le_pVal hp hkr _).mpr hpv
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hhom
  have hval := congrArg ZMod.val hhom
  rwa [ZMod.val_natCast_of_lt hz₁, ZMod.val_natCast_of_lt hz₂] at hval

/-- For prime $p$ and $k \le m \le r$, if $p^k z_1 - p^k z_2 \in p^m \mathbb{Z}/p^r\mathbb{Z}$
with $z_1, z_2 < p^{m - k}$, then $z_1 = z_2$. -/
theorem eq_of_pow_mul_sub_mem_zmultiples {p r k m z₁ z₂ : ℕ} (hp : p.Prime) (hkm : k ≤ m)
    (hmr : m ≤ r) (hz₁ : z₁ < p ^ (m - k)) (hz₂ : z₂ < p ^ (m - k))
    (hmem : (p : ZMod (p ^ r)) ^ k * (z₁ : ZMod (p ^ r)) -
      (p : ZMod (p ^ r)) ^ k * (z₂ : ZMod (p ^ r)) ∈
        AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ r))) :
    z₁ = z₂ := by
  have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← mul_sub, ZMod.mem_zmultiples_pow_iff_le_pVal hp hmr, ZMod.pVal_mul_eq_min hp,
    ZMod.pVal_pow hp] at hmem
  have hhom := (ZMod.castHom_eq_zero_iff_le_pVal hp (by omega : m - k ≤ r)
    ((z₁ : ZMod (p ^ r)) - (z₂ : ZMod (p ^ r)))).mpr (by omega)
  rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hhom
  have hv := congrArg ZMod.val hhom
  rwa [ZMod.val_natCast_of_lt hz₁, ZMod.val_natCast_of_lt hz₂] at hv

/-- For prime $p$ and $k \le r$, if $r - k \le \mathrm{pVal}_{p, r}(x)$, then $x = p^{r - k} z$
for some $z < p^k$. -/
theorem exists_lt_pow_of_le_pVal {p r k : ℕ} (hp : p.Prime) (hkr : k ≤ r) {x : ZMod (p ^ r)}
    (hx : r - k ≤ ZMod.pVal p r x) :
    ∃ z < p ^ k, x = (p : ZMod (p ^ r)) ^ (r - k) * (z : ZMod (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rcases (ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r k) x).mpr hx with ⟨z, hz⟩
  have hz_lt : z < p ^ k := by
    refine (Nat.mul_lt_mul_left (pow_pos hp.pos (r - k))).mp ?_
    rw [← hz, ← pow_add, Nat.sub_add_cancel hkr]; exact x.val_lt
  exact ⟨z, hz_lt, by rw [← ZMod.natCast_zmod_val x, hz, Nat.cast_mul, Nat.cast_pow]⟩

/-- Every element of $p^m \mathbb{Z}/p^r\mathbb{Z}$ is represented by $p^m z$ with
$z < p^{r - m}$. -/
theorem mem_zmultiples_pow_iff_exists_lt {p r m : ℕ} (hp : p.Prime) (hmr : m ≤ r)
    (x : ZMod (p ^ r)) :
    x ∈ AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ r)) ↔
      ∃ z < p ^ (r - m), x = (p : ZMod (p ^ r)) ^ m * (z : ZMod (p ^ r)) := by
  rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp hmr]
  constructor
  · intro hx
    obtain ⟨z, hz, hxeq⟩ := exists_lt_pow_of_le_pVal hp (Nat.sub_le r m) (x := x)
      (by rw [Nat.sub_sub_self hmr]; exact hx)
    rw [Nat.sub_sub_self hmr] at hxeq
    exact ⟨z, hz, hxeq⟩
  · rintro ⟨z, _, rfl⟩
    rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega

/-- Complete coset representative set for a product of prime-power subgroups
$(p^{k_1}\mathbb{Z}/p^r\mathbb{Z} \times p^{k_2}\mathbb{Z}/p^r\mathbb{Z})$ modulo
$(p^{m_1}\mathbb{Z}/p^r\mathbb{Z} \times p^{m_2}\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem isCompleteCosetRepSet_zmultiples_prod {p r k₁ m₁ k₂ m₂ : ℕ} (hp : p.Prime)
    (hk₁ : k₁ ≤ m₁) (hm₁ : m₁ ≤ r) (hk₂ : k₂ ≤ m₂) (hm₂ : m₂ ≤ r) :
    IsCompleteCosetRepSet
      ((AddSubgroup.zmultiples ((p ^ k₁ : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ k₂ : ℕ) : ZMod (p ^ r))))
      ((AddSubgroup.zmultiples ((p ^ m₁ : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ m₂ : ℕ) : ZMod (p ^ r))))
      {v | ∃ z₁ z₂ : ℕ, z₁ < p ^ (m₁ - k₁) ∧ z₂ < p ^ (m₂ - k₂) ∧
        v = ((p : ZMod (p ^ r)) ^ k₁ * (z₁ : ZMod (p ^ r)),
             (p : ZMod (p ^ r)) ^ k₂ * (z₂ : ZMod (p ^ r)))} := by
  have h1s : ∀ {k m : ℕ} (x : ZMod (p ^ r)), k ≤ m → m ≤ r →
      x ∈ AddSubgroup.zmultiples ((p ^ k : ℕ) : ZMod (p ^ r)) →
      ∃ z < p ^ (m - k), x - (p : ZMod (p ^ r)) ^ k * (z : ZMod (p ^ r)) ∈
        AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ r)) := by
    intro k m x hkm hmr hx
    obtain ⟨u, _, rfl⟩ := (mem_zmultiples_pow_iff_exists_lt hp (le_trans hkm hmr) x).mp hx
    refine ⟨u % p ^ (m - k), Nat.mod_lt u (pow_pos hp.pos _), ?_⟩
    rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp hmr]
    have hdiv := congrArg (Nat.cast (R := ZMod (p ^ r))) (Nat.div_add_mod u (p ^ (m - k))).symm
    push_cast at hdiv
    have hdiff : (p : ZMod (p ^ r)) ^ k * (u : ZMod (p ^ r)) -
        (p : ZMod (p ^ r)) ^ k * ((u % p ^ (m - k) : ℕ) : ZMod (p ^ r)) =
        (p : ZMod (p ^ r)) ^ m * ((u / p ^ (m - k) : ℕ) : ZMod (p ^ r)) := by
      rw [hdiv]
      calc (p : ZMod (p ^ r)) ^ k *
              ((p : ZMod (p ^ r)) ^ (m - k) * ((u / p ^ (m - k) : ℕ) : ZMod (p ^ r)) +
                ((u % p ^ (m - k) : ℕ) : ZMod (p ^ r))) -
            (p : ZMod (p ^ r)) ^ k * ((u % p ^ (m - k) : ℕ) : ZMod (p ^ r))
          = (p : ZMod (p ^ r)) ^ (k + (m - k)) * ((u / p ^ (m - k) : ℕ) : ZMod (p ^ r)) := by
            rw [pow_add]; ring
        _ = (p : ZMod (p ^ r)) ^ m * ((u / p ^ (m - k) : ℕ) : ZMod (p ^ r)) := by
            rw [Nat.add_sub_cancel' hkm]
    rw [hdiff, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega
  rw [isCompleteCosetRepSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z₁, z₂, _, _, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_prod]
    exact ⟨by rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (le_trans hk₁ hm₁),
        ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega,
      by rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (le_trans hk₂ hm₂),
        ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega⟩
  · rintro _ ⟨z₁, z₂, hz₁, hz₂, rfl⟩ _ ⟨w₁, w₂, hw₁, hw₂, rfl⟩ hmem
    rw [AddSubgroup.mem_prod, Prod.fst_sub, Prod.snd_sub] at hmem
    have e1 := eq_of_pow_mul_sub_mem_zmultiples hp hk₁ hm₁ hz₁ hw₁ hmem.1
    have e2 := eq_of_pow_mul_sub_mem_zmultiples hp hk₂ hm₂ hz₂ hw₂ hmem.2
    subst e1; subst e2; rfl
  · rintro ⟨x, y⟩ hxy
    rw [AddSubgroup.mem_prod] at hxy
    obtain ⟨z₁, hz₁, hx'⟩ := h1s x hk₁ hm₁ hxy.1
    obtain ⟨z₂, hz₂, hy'⟩ := h1s y hk₂ hm₂ hxy.2
    exact ⟨_, ⟨z₁, z₂, hz₁, hz₂, rfl⟩, ⟨hx', hy'⟩⟩

/-- Transport a subgroup quotient equivalence across equalities of numerator and denominator
subgroups. -/
noncomputable def quotientCongrSubgroupEq {G : Type*} [AddCommGroup G]
    {K₁ K₂ L₁ L₂ : AddSubgroup G} (hK : K₁ = K₂) (hL : L₁ = L₂) :
    ↥K₁ ⧸ L₁.comap K₁.subtype ≃+ ↥K₂ ⧸ L₂.comap K₂.subtype := by
  subst hK; subst hL; exact AddEquiv.refl _

/-! ### Action and $2$-cocycle formulas in the regime $\eta < r$ -/

/-- The canonical shifted increment $k = p^u s \in \mathbb{Z}/p^r\mathbb{Z}$ satisfying
$a = 1 + p^{r - \eta} k$ in the regime $\eta < r$. -/
noncomputable def kParam22 (p η r : ℕ) [Fact p.Prime] (a : ZMod (p ^ r)) : ZMod (p ^ r) :=
  (p : ZMod (p ^ r)) ^ uParam22 p η r a * (sUnit22 p r a : ZMod (p ^ r))

/-- Definitional unfolding of `kParam22`. -/
theorem kParam22_def (p η r : ℕ) [Fact p.Prime] (a : ZMod (p ^ r)) :
    kParam22 p η r a = (p : ZMod (p ^ r)) ^ uParam22 p η r a * (sUnit22 p r a : ZMod (p ^ r)) := by
  rfl

/-- Canonical decomposition $a = 1 + p^{r - \eta} k$ under `IsSubsec22Regime p η r` and
$a^{p^\eta} = 1$. -/
theorem a_eq_one_add_pow_r_sub_eta_mul_kParam22 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec22Regime p η r) {a : ZMod (p ^ r)} (ha : a ^ (p ^ η) = 1) :
    a = 1 + (p : ZMod (p ^ r)) ^ (r - η) * kParam22 p η r a := by
  conv_lhs => rw [a_eq_one_add_pow_uParam22_mul_sUnit22 hreg ha]
  rw [pow_add, mul_assoc, kParam22_def]

/-- Binomial action formula $a^h y = \sum_{i = 0}^h \binom{h}{i} p^{(r - \eta) i} k^i y$ in the
regime $\eta < r$. -/
theorem action_subsec22_eq {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec22Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) (h : ℕ)
    (y : ZMod (p ^ r)) :
    a ^ h * y =
      ∑ i ∈ Finset.range (h + 1),
        (Nat.choose h i : ZMod (p ^ r)) *
          (p : ZMod (p ^ r)) ^ ((r - η) * i) * kParam22 p η r a ^ i * y := by
  conv_lhs => rw [a_eq_one_add_pow_r_sub_eta_mul_kParam22 hreg
    (isAdmissiblePrimePowerPair_iff.mp hadm).1]
  rw [one_add_pow_mul_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul]; ring

private lemma fCocycle_mulEnd_raw {p η r : ℕ} (a b f₀ : ZMod (p ^ r)) (h h' : ZMod (p ^ η)) :
    fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h h' =
      (∑ j ∈ Finset.range h.val, (h'.val : ZMod (p ^ r)) * (a ^ (h.val - 1 - j) * f₀)) +
        ∑ j ∈ Finset.Ico 1 h.val,
          (j : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) * (b * (a ^ j * f₀)) := by
  rw [fCocycle_apply]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mulEnd_pow, mulEnd_apply, nsmul_eq_mul, Nat.sub_right_comm]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mulEnd_pow, mulEnd_apply, mulEnd_apply, nsmul_eq_mul, Nat.cast_mul]

/-- Spivey binomial expansion of the cyclic $2$-cocycle $f_{f_0}(h, h')$ in the regime
$\eta < r$. -/
theorem fCocycle_subsec22_eq {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec22Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) (f₀ : ZMod (p ^ r))
    (h h' : ZMod (p ^ η)) :
    fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h h' =
      (∑ l ∈ Finset.range h.val,
        (Nat.choose h.val (l + 1) : ZMod (p ^ r)) *
          (p : ZMod (p ^ r)) ^ ((r - η) * l) * kParam22 p η r a ^ l * f₀ *
            (h'.val : ZMod (p ^ r))) +
      (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
        ∑ l ∈ Finset.range h.val,
          (((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (l + 1) : ZMod (p ^ r)) -
            (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
            (p : ZMod (p ^ r)) ^ ((r - η) * l) * kParam22 p η r a ^ l * f₀ *
              (h'.val : ZMod (p ^ r)) := by
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  rw [fCocycle_mulEnd_raw, cocycle_raw_sum_eq]
  conv_lhs => rw [a_eq_one_add_pow_r_sub_eta_mul_kParam22 hreg ha, spivey_cocycle_sum_eq,
    ← b_eq_pow_betaParam_mul_kPrimeUnit b]
  congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, ← pow_mul]; ring
  · congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, ← pow_mul]; ring

/-! ### Simplified action and $2$-cocycle formulas -/

/-- Admissible pairs $(a, b)$ in $\mathbb{Z}/4\mathbb{Z}$ for $(p, \eta, r) = (2, 1, 2)$ are
precisely $(b, a) \in \{(0, 1), (0, 3), (2, 1), (2, 3)\}$. -/
theorem admissible_dyadic_iff (a b : ZMod (2 ^ 2)) :
    IsAdmissiblePrimePowerPair 2 1 2 a b ↔
      (b, a) ∈ ({(0, 1), (0, 3), (2, 1), (2, 3)} : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) := by
  rw [isAdmissiblePrimePowerPair_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have h : ∀ x y : ZMod 4,
      (x ^ (2 ^ 1) = 1 ∧ ((2 ^ 1 : ℕ) : ZMod 4) * y = 0 ∧ y ^ 2 = 0) ↔
        y = 0 ∧ x = 1 ∨ y = 0 ∧ x = 3 ∨ y = 2 ∧ x = 1 ∨ y = 2 ∧ x = 3 := by decide
  exact h a b

/-- Simplified left action formula when $(p, \eta, r) = (2, 1, 2)$. -/
theorem dyadic_action_simplified {a b : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 1 2 a b) (h : ℕ) (y : ZMod (2 ^ 2)) :
    a ^ h * y = if a = 1 then y else (3 : ZMod (2 ^ 2)) ^ h * y := by
  have hmem := (admissible_dyadic_iff a b).mp hadm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have h31 : (3 : ZMod (2 ^ 2)) ≠ 1 := by decide
  rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [h31]

/-- Simplified right action formula when $(p, \eta, r) = (2, 1, 2)$. -/
theorem dyadic_rightAction_simplified {a b : ZMod (2 ^ 2)}
    (hadm : IsAdmissiblePrimePowerPair 2 1 2 a b) (h : ℕ) (y : ZMod (2 ^ 2)) :
    b * y * (h : ZMod (2 ^ 2)) = if b = 0 then 0 else 2 * (h : ZMod (2 ^ 2)) * y := by
  have hmem := (admissible_dyadic_iff a b).mp hadm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have h20 : (2 : ZMod (2 ^ 2)) ≠ 0 := by decide
  rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [h20] <;> ring

/-- Simplified $2$-cocycle formula $f_{f_0}(h, h') = f_0 h h'$ when $(p, \eta, r) = (2, 1, 2)$. -/
theorem dyadic_fCocycle_simplified (a b f₀ : ZMod (2 ^ 2)) (h h' : ZMod (2 ^ 1)) :
    fCocycle (2 ^ 1) (mulEnd a) (mulEnd b) f₀ h h' =
      f₀ * (h.val : ZMod (2 ^ 2)) * (h'.val : ZMod (2 ^ 2)) := by
  have hh : h.val = 0 ∨ h.val = 1 := by have := h.val_lt; omega
  rcases hh with h0 | h1
  · rw [fCocycle_apply, h0]; simp
  · rw [fCocycle_apply, h1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, pow_zero,
      AddMonoid.End.one_apply, nsmul_eq_mul, Finset.Ico_self, Finset.sum_empty, add_zero,
      Nat.cast_one]
    ring

private lemma choose_two_identity {R : Type*} [CommRing R] (h : ℕ) :
    ((h : R) - 1) * (h : R) - (Nat.choose h 2 : R) = (Nat.choose h 2 : R) := by
  have h2 : 2 * Nat.choose h 2 = h * (h - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · have h2R : (2 : R) * (Nat.choose h 2 : R) = (h : R) * ((h : R) - 1) := by
      have hcast := congrArg (Nat.cast (R := R)) h2
      push_cast at hcast; rwa [Nat.cast_sub hh, Nat.cast_one] at hcast
    rw [mul_comm ((h : R) - 1), ← h2R]; ring

/-- Simplified left action formula $a^h y = y + h p^{r - \eta} k y$ when $p$ is odd and
$2\eta \le r$. -/
theorem odd_two_eta_le_r_action_simplified {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) (h2η : 2 * η ≤ r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (h : ℕ) (y : ZMod (p ^ r)) :
    a ^ h * y = y + (h : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (r - η) * kParam22 p η r a * y := by
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  rw [action_subsec22_eq hreg hadm h y]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < h + 1)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by decide, Finset.mem_range.mpr (by omega : 1 < h + 1)⟩)]
    have hrest : ∑ x ∈ ((Finset.range (h + 1)).erase 0).erase 1,
        (Nat.choose h x : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ ((r - η) * x) *
          kParam22 p η r a ^ x * y = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      have hge : r ≤ (r - η) * i :=
        le_trans (show r ≤ (r - η) * 2 by omega) (Nat.mul_le_mul_left (r - η) (by omega))
      rw [pow_zmod_eq_zero_of_le hge, mul_zero, zero_mul, zero_mul]
    rw [hrest, add_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, one_mul,
      Nat.choose_one_right, mul_one, pow_one]

/-- Simplified $2$-cocycle formula when $p$ is odd and $2\eta \le r$. -/
theorem odd_two_eta_le_r_fCocycle_simplified {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) (h2η : 2 * η ≤ r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (f₀ : ZMod (p ^ r)) (h h' : ZMod (p ^ η)) :
    fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h h' =
      f₀ * (h.val : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) +
        f₀ * (p : ZMod (p ^ r)) ^ (r - η) * kParam22 p η r a *
          (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) +
        f₀ * b * (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  rw [fCocycle_subsec22_eq hreg hadm f₀ h h', b_eq_pow_betaParam_mul_kPrimeUnit b]
  have hr_le_βη : r ≤ betaParam p r b + η :=
    le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _)
  have hsum1 : ∑ l ∈ Finset.range h.val,
      (Nat.choose h.val (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ ((r - η) * l) *
        kParam22 p η r a ^ l * f₀ * (h'.val : ZMod (p ^ r)) =
      f₀ * (h.val : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) +
        f₀ * (p : ZMod (p ^ r)) ^ (r - η) * kParam22 p η r a *
          (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) := by
    rcases Nat.eq_zero_or_pos h.val with h0 | hpos
    · rw [h0]; simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
      · rw [← h1]; simp
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr hgt1⟩)]
        have hrest : ∑ x ∈ ((Finset.range h.val).erase 0).erase 1,
            (Nat.choose h.val (x + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ ((r - η) * x) *
              kParam22 p η r a ^ x * f₀ * (h'.val : ZMod (p ^ r)) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_range] at hl
          have hge : r ≤ (r - η) * l :=
            le_trans (show r ≤ (r - η) * 2 by omega) (Nat.mul_le_mul_left (r - η) (by omega))
          rw [pow_zmod_eq_zero_of_le hge, mul_zero, zero_mul, zero_mul, zero_mul]
        rw [hrest, add_zero]
        simp only [zero_add, Nat.choose_one_right, mul_zero, pow_zero, mul_one, pow_one]; ring
  have hsum2 : b * ∑ l ∈ Finset.range h.val,
      (((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (l + 1) : ZMod (p ^ r)) -
        (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
        (p : ZMod (p ^ r)) ^ ((r - η) * l) * kParam22 p η r a ^ l * f₀ *
          (h'.val : ZMod (p ^ r)) =
      f₀ * b * (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) := by
    rw [Finset.mul_sum]
    rcases Nat.eq_zero_or_pos h.val with h0 | hpos
    · rw [h0]; simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos)]
      have hrest : ∑ x ∈ (Finset.range h.val).erase 0,
          b * ((((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (x + 1) : ZMod (p ^ r)) -
            (Nat.choose h.val (x + 2) : ZMod (p ^ r))) *
            (p : ZMod (p ^ r)) ^ ((r - η) * x) * kParam22 p η r a ^ x * f₀ *
              (h'.val : ZMod (p ^ r))) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hl
        have hge : r ≤ betaParam p r b + (r - η) * l := by
          have := Nat.le_mul_of_pos_right (r - η) (by omega : 0 < l); omega
        have hbp0 : b * (p : ZMod (p ^ r)) ^ ((r - η) * l) = 0 := by
          have hb := b_eq_pow_betaParam_mul_kPrimeUnit b
          conv_lhs => rw [← hb]
          rw [mul_right_comm, ← pow_add, pow_zmod_eq_zero_of_le hge, zero_mul]
        linear_combination ((((h.val : ZMod (p ^ r)) - 1) *
          (Nat.choose h.val (l + 1) : ZMod (p ^ r)) - (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
          kParam22 p η r a ^ l * f₀ * (h'.val : ZMod (p ^ r))) * hbp0
      rw [hrest, add_zero]
      simp only [zero_add, Nat.choose_one_right, mul_zero, pow_zero, mul_one]
      rw [choose_two_identity h.val]; ring
  rw [hsum1, hsum2]

/-- Simplified left action formula when $a = 1$. -/
theorem action_one_simplified {p r : ℕ} (h : ℕ) (y : ZMod (p ^ r)) :
    (1 : ZMod (p ^ r)) ^ h * y = y := by simp

/-- Simplified $2$-cocycle formula when $a = 1$. -/
theorem fCocycle_one_simplified {p η r : ℕ} (b f₀ : ZMod (p ^ r)) (h h' : ZMod (p ^ η)) :
    fCocycle (p ^ η) (mulEnd (1 : ZMod (p ^ r))) (mulEnd b) f₀ h h' =
      f₀ * (h.val : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) +
        f₀ * b * (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) := by
  rw [fCocycle_mulEnd_raw, cocycle_raw_sum_eq, show (1 : ZMod (p ^ r)) = 1 + 0 by ring,
    spivey_cocycle_sum_eq]
  rcases Nat.eq_zero_or_pos h.val with h0 | hpos
  · rw [h0]; simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos)]
    have hz1 : ∑ x ∈ (Finset.range h.val).erase 0,
        (Nat.choose h.val (x + 1) : ZMod (p ^ r)) * (0 : ZMod (p ^ r)) ^ x * f₀ *
          (h'.val : ZMod (p ^ r)) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [zero_pow (Finset.mem_erase.mp hl).1]; ring
    have hz2 : ∑ x ∈ (Finset.range h.val).erase 0,
        (((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (x + 1) : ZMod (p ^ r)) -
          (Nat.choose h.val (x + 2) : ZMod (p ^ r))) * (0 : ZMod (p ^ r)) ^ x * f₀ *
            (h'.val : ZMod (p ^ r)) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [zero_pow (Finset.mem_erase.mp hl).1]; ring
    rw [hz1, hz2, add_zero, add_zero]
    simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one]
    rw [choose_two_identity h.val]; ring

/-! ### Dyadic case ($p = 2, \eta = 1, r = 2$) -/

private lemma T1Zp_dyadic_apply (a : ZMod (2 ^ 2)) (x : ZMod (2 ^ 2) × ZMod (2 ^ 2)) :
    T1Zp 2 1 2 a x = 2 * x.2 + (1 - a) * x.1 := by
  rw [T1Zp_apply]; norm_num

private lemma T2Zp_dyadic_apply (a b : ZMod (2 ^ 2)) (x : ZMod (2 ^ 2) × ZMod (2 ^ 2)) :
    T2Zp 2 1 2 a b x = (b * a + 1 + a) * x.2 - b * x.1 := by
  rw [T2Zp_apply, normElem_apply]
  have h1 : Finset.Ico 1 (2 ^ 1) = {1} := by decide
  have h2 : Finset.range (2 ^ 1) = {0, 1} := by decide
  rw [h1, h2]
  simp only [Finset.sum_singleton, Nat.cast_one, one_mul, pow_one,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), pow_zero]
  ring

private lemma SZp_dyadic_apply (a b t : ZMod (2 ^ 2)) :
    SZp 2 1 2 a b t = (2 * t, (b * a + a - 1) * t) := by
  rw [SZp_apply]; norm_num

private lemma dyadic_rep_of_dec {a b : ZMod (2 ^ 2)}
    (R : Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2)))
    (h1 : ∀ p ∈ R, 2 * p.2 + (1 - a) * p.1 = 0 ∧ (b * a + 1 + a) * p.2 - b * p.1 = 0)
    (h2 : ∀ p ∈ R, ∀ q ∈ R, ∀ t : ZMod (2 ^ 2),
      (2 * t, (b * a + a - 1) * t) = p - q → p = q)
    (h3 : ∀ p : ZMod (2 ^ 2) × ZMod (2 ^ 2),
      2 * p.2 + (1 - a) * p.1 = 0 → (b * a + 1 + a) * p.2 - b * p.1 = 0 →
      ∃ r ∈ R, ∃ t : ZMod (2 ^ 2), (2 * t, (b * a + a - 1) * t) = p - r) :
    IsCompleteCosetRepSet ((T1Zp 2 1 2 a).ker ⊓ (T2Zp 2 1 2 a b).ker) (SZp 2 1 2 a b).range
      (R : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) := by
  rw [isCompleteCosetRepSet_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp q hq ⟨t, ht⟩ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [SetLike.mem_coe, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
      T1Zp_dyadic_apply, T2Zp_dyadic_apply]
    exact h1 p hp
  · rw [SZp_dyadic_apply] at ht; exact h2 p hp q hq t ht
  · rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
      T1Zp_dyadic_apply, T2Zp_dyadic_apply] at hp
    obtain ⟨r, hr, t, ht⟩ := h3 p hp.1 hp.2
    exact ⟨r, hr, ⟨t, by rw [SZp_dyadic_apply]; exact ht⟩⟩

/-- Complete coset representative set for $(p, \eta, r) = (2, 1, 2)$ and $(b, a) = (0, 1)$. -/
theorem prop_4_10_prime_dyadic_0_1 :
    IsCompleteCosetRepSet ((T1Zp 2 1 2 1).ker ⊓ (T2Zp 2 1 2 1 0).ker) (SZp 2 1 2 1 0).range
      ({(0, 0), (0, 2), (1, 0), (1, 2)} : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    dyadic_rep_of_dec (a := 1) (b := 0) {(0, 0), (0, 2), (1, 0), (1, 2)}
      (by decide) (by decide) (by decide)

/-- Complete coset representative set for $(p, \eta, r) = (2, 1, 2)$ and $(b, a) = (0, 3)$. -/
theorem prop_4_10_prime_dyadic_0_3 :
    IsCompleteCosetRepSet ((T1Zp 2 1 2 3).ker ⊓ (T2Zp 2 1 2 3 0).ker) (SZp 2 1 2 3 0).range
      ({(0, 0), (2, 0), (1, 1), (3, 1)} : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    dyadic_rep_of_dec (a := 3) (b := 0) {(0, 0), (2, 0), (1, 1), (3, 1)}
      (by decide) (by decide) (by decide)

/-- Complete coset representative set for $(p, \eta, r) = (2, 1, 2)$ and $(b, a) = (2, 1)$. -/
theorem prop_4_10_prime_dyadic_2_1 :
    IsCompleteCosetRepSet ((T1Zp 2 1 2 1).ker ⊓ (T2Zp 2 1 2 1 2).ker) (SZp 2 1 2 1 2).range
      ({(0, 0), (2, 0)} : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    dyadic_rep_of_dec (a := 1) (b := 2) {(0, 0), (2, 0)} (by decide) (by decide) (by decide)

/-- Complete coset representative set for $(p, \eta, r) = (2, 1, 2)$ and $(b, a) = (2, 3)$. -/
theorem prop_4_10_prime_dyadic_2_3 :
    IsCompleteCosetRepSet ((T1Zp 2 1 2 3).ker ⊓ (T2Zp 2 1 2 3 2).ker) (SZp 2 1 2 3 2).range
      ({(0, 0), (2, 2), (1, 1), (3, 3)} : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))) := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    dyadic_rep_of_dec (a := 3) (b := 2) {(0, 0), (2, 2), (1, 1), (3, 3)}
      (by decide) (by decide) (by decide)

private noncomputable def dyadic_equiv_zmod2_prod {a b : ZMod (2 ^ 2)}
    {R : Set (ZMod (2 ^ 2) × ZMod (2 ^ 2))}
    (hrep : IsCompleteCosetRepSet ((T1Zp 2 1 2 a).ker ⊓ (T2Zp 2 1 2 a b).ker)
      (SZp 2 1 2 a b).range R)
    (v₁ v₂ : ZMod (2 ^ 2) × ZMod (2 ^ 2)) (hv₁ : v₁ ∈ R) (hv₂ : v₂ ∈ R)
    (hord₁ : ∃ t : ZMod (2 ^ 2), SZp 2 1 2 a b t = 2 • v₁)
    (hord₂ : ∃ t : ZMod (2 ^ 2), SZp 2 1 2 a b t = 2 • v₂)
    (hR : R = {0, v₁, v₂, v₁ + v₂}) (hcard : Nat.card R = 4) :
    H2ModelZp 2 1 2 a b ≃+ ZMod 2 × ZMod 2 := by
  rw [T1Zp_def, T2Zp_def, SZp_def] at hrep
  let g₁ : H2ModelZp 2 1 2 a b := QuotientAddGroup.mk ⟨v₁, hrep.subset hv₁⟩
  let g₂ : H2ModelZp 2 1 2 a b := QuotientAddGroup.mk ⟨v₂, hrep.subset hv₂⟩
  have hg₁ : 2 • g₁ = 0 := by
    change QuotientAddGroup.mk (2 • (⟨v₁, hrep.subset hv₁⟩ :
      ↥((T1End (2 ^ 1) (mulEnd a)).ker ⊓ (T2End (2 ^ 1) (mulEnd a) (mulEnd b)).ker))) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    rcases hord₁ with ⟨t, ht⟩; rw [SZp_def] at ht; exact ⟨t, ht⟩
  have hg₂ : 2 • g₂ = 0 := by
    change QuotientAddGroup.mk (2 • (⟨v₂, hrep.subset hv₂⟩ :
      ↥((T1End (2 ^ 1) (mulEnd a)).ker ⊓ (T2End (2 ^ 1) (mulEnd a) (mulEnd b)).ker))) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    rcases hord₂ with ⟨t, ht⟩; rw [SZp_def] at ht; exact ⟨t, ht⟩
  let φ : ZMod 2 × ZMod 2 →+ H2ModelZp 2 1 2 a b :=
    (zmodHomOfNsmul 2 g₁ hg₁).coprod (zmodHomOfNsmul 2 g₂ hg₂)
  refine (AddEquiv.ofBijective φ ((Nat.bijective_iff_surjective_and_card φ).mpr ⟨?_, ?_⟩)).symm
  · intro q
    obtain ⟨⟨r, hr⟩, rfl⟩ := hrep.equivQuotient.surjective q
    rw [hR] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, by
        rw [map_zero, hrep.equivQuotient_apply]
        exact (QuotientAddGroup.mk_zero _).symm⟩
    · exact ⟨(1, 0), by
        rw [hrep.equivQuotient_apply]
        dsimp only [φ]
        rw [AddMonoidHom.coprod_apply, zmodHomOfNsmul_apply, map_zero, add_zero,
          ZMod.val_one, one_smul]⟩
    · exact ⟨(0, 1), by
        rw [hrep.equivQuotient_apply]
        dsimp only [φ]
        rw [AddMonoidHom.coprod_apply, map_zero, zero_add, zmodHomOfNsmul_apply,
          ZMod.val_one, one_smul]⟩
    · exact ⟨(1, 1), by
        rw [hrep.equivQuotient_apply]
        dsimp only [φ]
        rw [AddMonoidHom.coprod_apply, zmodHomOfNsmul_apply, zmodHomOfNsmul_apply]
        simp only [ZMod.val_one, one_smul, g₁, g₂, ← QuotientAddGroup.mk_add]
        rfl⟩
  · rw [← Nat.card_congr hrep.equivQuotient, hcard, Nat.card_prod, Nat.card_zmod]

private lemma natCard_coe_finset {α : Type*} (s : Finset α) :
    Nat.card (s : Set α) = s.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Explicit additive group isomorphism $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_2, \mathbb{Z}_4)
\simeq \mathbb{Z}_2 \times \mathbb{Z}_2$ for $(a, b) = (1, 0)$. -/
noncomputable def h2ModelZp_dyadic_1_0_equiv : H2ModelZp 2 1 2 1 0 ≃+ ZMod 2 × ZMod 2 :=
  dyadic_equiv_zmod2_prod prop_4_10_prime_dyadic_0_1 (1, 0) (0, 2) (by simp) (by simp)
    ⟨1, by rw [SZp_dyadic_apply]; decide⟩ ⟨0, by rw [SZp_dyadic_apply]; decide⟩
    (by ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert p; decide)
    (by
      have h4 : ({(0, 0), (0, 2), (1, 0), (1, 2)} :
          Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2))).card = 4 := by decide
      have := (natCard_coe_finset ({(0, 0), (0, 2), (1, 0), (1, 2)} :
        Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2)))).trans h4
      simpa only [Finset.coe_insert, Finset.coe_singleton] using this)

/-- Explicit additive group isomorphism $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_2, \mathbb{Z}_4)
\simeq \mathbb{Z}_2$ for $(a, b) = (1, 2)$. -/
noncomputable def h2ModelZp_dyadic_1_2_equiv : H2ModelZp 2 1 2 1 2 ≃+ ZMod 2 := by
  have hrep := prop_4_10_prime_dyadic_2_1
  rw [T1Zp_def, T2Zp_def, SZp_def] at hrep
  let g₁ : H2ModelZp 2 1 2 1 2 := QuotientAddGroup.mk ⟨(2, 0), hrep.subset (by simp)⟩
  have hg₁ : 2 • g₁ = 0 := by
    change QuotientAddGroup.mk (2 • (⟨(2, 0), hrep.subset (by simp)⟩ :
      ↥((T1End (2 ^ 1) (mulEnd (1 : ZMod (2 ^ 2)))).ker ⊓
        (T2End (2 ^ 1) (mulEnd (1 : ZMod (2 ^ 2))) (mulEnd (2 : ZMod (2 ^ 2)))).ker))) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    have h0 : SZp 2 1 2 1 2 0 = 2 • ((2, 0) : ZMod (2 ^ 2) × ZMod (2 ^ 2)) := by
      rw [SZp_dyadic_apply]; decide
    rw [SZp_def] at h0; exact ⟨0, h0⟩
  let φ : ZMod 2 →+ H2ModelZp 2 1 2 1 2 := zmodHomOfNsmul 2 g₁ hg₁
  have hcard : Nat.card (H2ModelZp 2 1 2 1 2) = 2 := by
    rw [← Nat.card_congr hrep.equivQuotient]
    have h2 : ({(0, 0), (2, 0)} : Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2))).card = 2 := by decide
    have := (natCard_coe_finset ({(0, 0), (2, 0)} :
      Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2)))).trans h2
    simpa only [Finset.coe_insert, Finset.coe_singleton] using this
  refine (AddEquiv.ofBijective φ ((Nat.bijective_iff_surjective_and_card φ).mpr ⟨?_, by
    simp [hcard]⟩)).symm
  intro q
  obtain ⟨⟨r, hr⟩, rfl⟩ := hrep.equivQuotient.surjective q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · exact ⟨0, by rw [map_zero, hrep.equivQuotient_apply]; exact (QuotientAddGroup.mk_zero _).symm⟩
  · exact ⟨1, by
      rw [hrep.equivQuotient_apply]
      dsimp only [φ]
      rw [zmodHomOfNsmul_apply, ZMod.val_one, one_smul]⟩

/-- Explicit additive group isomorphism $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_2, \mathbb{Z}_4)
\simeq \mathbb{Z}_2 \times \mathbb{Z}_2$ for $(a, b) = (3, 0)$. -/
noncomputable def h2ModelZp_dyadic_3_0_equiv : H2ModelZp 2 1 2 3 0 ≃+ ZMod 2 × ZMod 2 :=
  dyadic_equiv_zmod2_prod prop_4_10_prime_dyadic_0_3 (1, 1) (2, 0) (by simp) (by simp)
    ⟨1, by rw [SZp_dyadic_apply]; decide⟩ ⟨0, by rw [SZp_dyadic_apply]; decide⟩
    (by ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert p; decide)
    (by
      have h4 : ({(0, 0), (2, 0), (1, 1), (3, 1)} :
          Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2))).card = 4 := by decide
      have := (natCard_coe_finset ({(0, 0), (2, 0), (1, 1), (3, 1)} :
        Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2)))).trans h4
      simpa only [Finset.coe_insert, Finset.coe_singleton] using this)

/-- Explicit additive group isomorphism $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_2, \mathbb{Z}_4)
\simeq \mathbb{Z}_4$ for $(a, b) = (3, 2)$. -/
noncomputable def h2ModelZp_dyadic_3_2_equiv : H2ModelZp 2 1 2 3 2 ≃+ ZMod 4 := by
  have hrep := prop_4_10_prime_dyadic_2_3
  rw [T1Zp_def, T2Zp_def, SZp_def] at hrep
  let g₁ : H2ModelZp 2 1 2 3 2 := QuotientAddGroup.mk ⟨(1, 1), hrep.subset (by simp)⟩
  have hg₁ : 4 • g₁ = 0 := by
    change QuotientAddGroup.mk (4 • (⟨(1, 1), hrep.subset (by simp)⟩ :
      ↥((T1End (2 ^ 1) (mulEnd (3 : ZMod (2 ^ 2)))).ker ⊓
        (T2End (2 ^ 1) (mulEnd (3 : ZMod (2 ^ 2))) (mulEnd (2 : ZMod (2 ^ 2)))).ker))) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    have h0 : SZp 2 1 2 3 2 0 = 4 • ((1, 1) : ZMod (2 ^ 2) × ZMod (2 ^ 2)) := by
      rw [SZp_dyadic_apply]; decide
    rw [SZp_def] at h0; exact ⟨0, h0⟩
  let φ : ZMod 4 →+ H2ModelZp 2 1 2 3 2 := zmodHomOfNsmul 4 g₁ hg₁
  have hcard : Nat.card (H2ModelZp 2 1 2 3 2) = 4 := by
    rw [← Nat.card_congr hrep.equivQuotient]
    have h4 : ({(0, 0), (2, 2), (1, 1), (3, 3)} :
        Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2))).card = 4 := by decide
    have := (natCard_coe_finset ({(0, 0), (2, 2), (1, 1), (3, 3)} :
      Finset (ZMod (2 ^ 2) × ZMod (2 ^ 2)))).trans h4
    simpa only [Finset.coe_insert, Finset.coe_singleton] using this
  refine (AddEquiv.ofBijective φ ((Nat.bijective_iff_surjective_and_card φ).mpr ⟨?_, by
    simp [hcard]⟩)).symm
  intro q
  obtain ⟨⟨r, hr⟩, rfl⟩ := hrep.equivQuotient.surjective q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [map_zero, hrep.equivQuotient_apply]; exact (QuotientAddGroup.mk_zero _).symm⟩
  · exact ⟨2, by
      rw [hrep.equivQuotient_apply]; dsimp only [φ]; rw [zmodHomOfNsmul_apply]
      dsimp only [g₁]; rw [← QuotientAddGroup.mk_nsmul]; rfl⟩
  · exact ⟨1, by
      have : Fact (1 < 4) := ⟨by decide⟩
      rw [hrep.equivQuotient_apply]
      dsimp only [φ]
      rw [zmodHomOfNsmul_apply, ZMod.val_one, one_smul]⟩
  · exact ⟨3, by
      rw [hrep.equivQuotient_apply]; dsimp only [φ]; rw [zmodHomOfNsmul_apply]
      dsimp only [g₁]; rw [← QuotientAddGroup.mk_nsmul]; rfl⟩

end Papers.arxiv_2606_05520
