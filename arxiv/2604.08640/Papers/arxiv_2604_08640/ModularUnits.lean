module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii,
"Galois theory for finite fields", arXiv:2604.08640 (v1),
https://arxiv.org/abs/2604.08640. Original paper copyright (c) 2026 Askold
Khovanskii, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2604_08640/README.md. -/

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Chinese Remainder Decompositions, Cyclic Groups, Roots of Unity, and Modular Unit Groups

This module formalizes Sections 3, 4, and 5 of Askold Khovanskii, *Galois theory for finite
fields* (`arXiv:2604.08640v1`), establishing the ring, multiplicative-unit, and additive-group
forms of the Chinese Remainder Theorem over integer residue rings, the subgroup characterization of
finite cyclic commutative groups with its application to roots of unity in arbitrary fields, and
the complete structure of the multiplicative unit groups $(\mathbb{Z}/p^n\mathbb{Z})^\times$ for
odd primes $p$ and for $p = 2$.

## Main declarations

- **Section 3 (Chinese Remainder Theorem and modular units)**:
  - `ZMod.piCastRingHom`, `ZMod.piCastRingHom_def`, `ZMod.piCastRingHom_apply`: product projection
    ring homomorphism $\mathbb{Z} \to \prod_{i} \mathbb{Z}/m_i\mathbb{Z}$.
  - `ZMod.ker_piCastRingHom_eq_span_prod`: kernel identity
    $\ker \pi = (\prod_i m_i)\mathbb{Z}$ for pairwise coprime moduli.
  - `ZMod.prodRingEquivPi`, `ZMod.prodRingEquivPi_def`, `ZMod.prodRingEquivPi_apply`,
    `ZMod.prodRingEquivPi_intCast`: ring isomorphism
    $\mathbb{Z}/(\prod_i m_i)\mathbb{Z} \simeq \prod_i \mathbb{Z}/m_i\mathbb{Z}$.
  - `ZMod.unitsProdMulEquivPi`, `ZMod.unitsProdMulEquivPi_def`, `ZMod.unitsProdMulEquivPi_apply`:
    unit-group isomorphism
    $(\mathbb{Z}/(\prod_i m_i)\mathbb{Z})^\times \simeq \prod_i (\mathbb{Z}/m_i\mathbb{Z})^\times$.
  - `ZMod.natCard_units_prime_pow`, `ZMod.natCard_units_eq_prod_prime_pow`: cardinality of
    $(\mathbb{Z}/p^m\mathbb{Z})^\times$ and $(\mathbb{Z}/(\prod_i p_i^{k_i})\mathbb{Z})^\times$.
  - `ZMod.prodAddEquivPi`, `ZMod.prodAddEquivPi_def`, `ZMod.prodAddEquivPi_apply`: additive
    isomorphism $\mathbb{Z}_{\prod_i m_i} \simeq \bigoplus_i \mathbb{Z}_{m_i}$.
- **Section 4 (Cyclic groups and roots of unity in fields)**:
  - `IsCyclic.subgroup_isCyclic`: every subgroup of a cyclic group is cyclic.
  - `ZMod.exists_addSubgroup_natCard_eq_iff_dvd`,
    `ZMod.existsUnique_addSubgroup_natCard_eq_and_coe`: existence, uniqueness, and $k$-torsion
    description of order-$k$ additive subgroups of $\mathbb{Z}/n\mathbb{Z}$ ($n \ne 0$).
  - `IsCyclic.iff_atMost_one_cyclic_subgroup_of_natCard`: a finite commutative group is cyclic if
    and only if it has at most one cyclic subgroup of each order $k$.
  - `Field.rootsOfUnity_isCyclic_and_coe_eq`: cyclicity and polynomial root characterization of
    `rootsOfUnity n K` in any field $K$ for $n \ne 0$.
- **Section 5 (Structure of $(\mathbb{Z}/p^n\mathbb{Z})^\times$)**:
  - `ZMod.powCastHom`, `ZMod.powCastHom_def`, `ZMod.powCastHom_apply`, `ZMod.unitsPowCastHom`,
    `ZMod.unitsPowCastHom_def`, `ZMod.unitsPowCastHom_apply`: reduction homomorphisms modulo $p$
    from $\mathbb{Z}/p^n\mathbb{Z}$ and $(\mathbb{Z}/p^n\mathbb{Z})^\times$.
  - `ZMod.oneAddPrimeUnit`, `ZMod.oneAddPrimeUnit_def`, `ZMod.val_oneAddPrimeUnit`: the canonical
    unit $1 + p \in (\mathbb{Z}/p^n\mathbb{Z})^\times$ for prime $p$ and $n > 1$.
  - `ZMod.isCyclic_and_natCard_ker_unitsPowCastHom`, `ZMod.mem_ker_and_orderOf_oneAddPrimeUnit`,
    `ZMod.isCyclic_units_prime_pow`: cyclicity and order $p^{n-1}$ of the reduction kernel and of
    $1 + p \bmod p^n$, and cyclicity of $(\mathbb{Z}/p^n\mathbb{Z})^\times$ for odd primes $p$.
  - `Int.pow_two_pow_modEq_one_of_modEq_one_or_neg_one`,
    `Int.pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three`,
    `Int.not_three_pow_two_pow_one_modEq_two_pow`,
    `Int.not_pow_two_pow_modEq_two_pow_of_modEq_three_or_neg_three`: dyadic $2^k$-th power lifting
    congruences modulo $2^{k+3}$ for $a \equiv \pm 1, \pm 3 \pmod 8$ and counterexamples to the
    unrepaired print formula.
  - `ZMod.unitThreeTwoPow`, `ZMod.unitThreeTwoPow_def`, `ZMod.val_unitThreeTwoPow`,
    `ZMod.unitsTwoPowMulEquiv`, `ZMod.unitsTwoPowMulEquiv_symm_apply`: multiplicative group
    isomorphism $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq \mathbb{Z}/2^{n-2}\mathbb{Z} \times
    \mathbb{Z}/2\mathbb{Z}$ for $n > 2$.
  - `ZMod.unitsFourMulEquiv`, `ZMod.unitsFourMulEquiv_apply`, `ZMod.unitsFourMulEquiv_symm_apply`,
    `ZMod.subsingleton_and_natCard_units_two`: small dyadic unit groups
    $(\mathbb{Z}/4\mathbb{Z})^\times \simeq \mathbb{Z}/2\mathbb{Z}$ and triviality of
    $(\mathbb{Z}/2\mathbb{Z})^\times$.

## Source correspondence

- `arXiv:2604.08640v1`, Section 3 (lines 84–123):
  - Display homomorphism $\pi$ (line 88): `ZMod.piCastRingHom`, `ZMod.piCastRingHom_def`,
    `ZMod.piCastRingHom_apply`.
  - Lemma 3.1 (line 90): `ZMod.ker_piCastRingHom_eq_span_prod`.
  - Corollary 3.2 (line 97): `ZMod.prodRingEquivPi`,
    `ZMod.prodRingEquivPi_def`, `ZMod.prodRingEquivPi_apply`, `ZMod.prodRingEquivPi_intCast`.
  - Corollary 3.3 (line 103): `ZMod.unitsProdMulEquivPi`,
    `ZMod.unitsProdMulEquivPi_def`, `ZMod.unitsProdMulEquivPi_apply`.
  - Corollary 3.4 (line 112): `ZMod.natCard_units_prime_pow`,
    `ZMod.natCard_units_eq_prod_prime_pow`.
  - Corollary 3.5 (line 118): `ZMod.prodAddEquivPi`, `ZMod.prodAddEquivPi_def`,
    `ZMod.prodAddEquivPi_apply`.
- `arXiv:2604.08640v1`, Section 4 (lines 124–150):
  - Lemma 4.1 (line 128): `IsCyclic.subgroup_isCyclic`,
    `ZMod.exists_addSubgroup_natCard_eq_iff_dvd`,
    `ZMod.existsUnique_addSubgroup_natCard_eq_and_coe`.
  - Theorem 4.2 (line 134):
    `IsCyclic.iff_atMost_one_cyclic_subgroup_of_natCard`.
  - Theorem 4.3 (line 144): `Field.rootsOfUnity_isCyclic_and_coe_eq`.
- `arXiv:2604.08640v1`, Section 5 (lines 151–216):
  - Reduction maps $\pi, \pi_1$ and element $1 + p \bmod p^n$ (line 155): `ZMod.powCastHom`,
    `ZMod.powCastHom_def`, `ZMod.powCastHom_apply`, `ZMod.unitsPowCastHom`,
    `ZMod.unitsPowCastHom_def`, `ZMod.unitsPowCastHom_apply`, `ZMod.oneAddPrimeUnit`,
    `ZMod.oneAddPrimeUnit_def`, `ZMod.val_oneAddPrimeUnit`.
  - Lemma 5.1 (line 157): `ZMod.isCyclic_and_natCard_ker_unitsPowCastHom`.
  - Lemma 5.2 (line 162): `ZMod.mem_ker_and_orderOf_oneAddPrimeUnit`.
  - Theorem 5.3 (line 174): `ZMod.isCyclic_units_prime_pow`.
  - Lemma 5.4 (lines 184–190):
    `Int.pow_two_pow_modEq_one_of_modEq_one_or_neg_one`,
    `Int.pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three`,
    `Int.not_three_pow_two_pow_one_modEq_two_pow`,
    `Int.not_pow_two_pow_modEq_two_pow_of_modEq_three_or_neg_three`.
  - Theorem 5.5 (line 203): `ZMod.unitThreeTwoPow`,
    `ZMod.unitThreeTwoPow_def`, `ZMod.val_unitThreeTwoPow`, `ZMod.unitsTwoPowMulEquiv`,
    `ZMod.unitsTwoPowMulEquiv_symm_apply`.
  - Lemma 5.6 (line 214): `ZMod.unitsFourMulEquiv`, `ZMod.unitsFourMulEquiv_apply`,
    `ZMod.unitsFourMulEquiv_symm_apply`, `ZMod.subsingleton_and_natCard_units_two`.
-/

public section

namespace Papers.arxiv_2604_08640

/-! ### Section 3: Chinese Remainder Theorem and Modular Unit Decompositions -/

namespace ZMod

/-- Product projection ring homomorphism $\mathbb{Z} \to \prod_{i : \mathrm{Fin}\,n}
\mathbb{Z}/m_i\mathbb{Z}$ sending an integer $z$ to $(z \bmod m_i)_{i}$. -/
def piCastRingHom {n : ℕ} (m : Fin n → ℕ) : ℤ →+* ∀ i : Fin n, ZMod (m i) :=
  RingHom.pi fun i ↦ Int.castRingHom (ZMod (m i))

/-- Definitional expansion of `ZMod.piCastRingHom` in terms of `RingHom.pi`. -/
theorem piCastRingHom_def {n : ℕ} (m : Fin n → ℕ) :
    piCastRingHom m = RingHom.pi fun i ↦ Int.castRingHom (ZMod (m i)) := by
  rfl

/-- Coordinatewise evaluation of `ZMod.piCastRingHom` on an integer `z`. -/
@[simp, grind =]
theorem piCastRingHom_apply {n : ℕ} (m : Fin n → ℕ) (z : ℤ) (i : Fin n) :
    piCastRingHom m z i = (z : ZMod (m i)) := by
  rfl

/-- For pairwise coprime natural numbers $m_0, \dots, m_{n-1}$, the kernel of
`ZMod.piCastRingHom m` is the principal ideal generated by $\prod_i m_i$ in $\mathbb{Z}$. -/
theorem ker_piCastRingHom_eq_span_prod {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    RingHom.ker (piCastRingHom m) = Ideal.span {(∏ i : Fin n, (m i : ℤ))} := by
  ext z
  rw [RingHom.mem_ker, funext_iff, Ideal.mem_span_singleton]
  simp only [piCastRingHom_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcop : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (Function.onFun IsCoprime fun i : Fin n ↦ (m i : ℤ)) :=
    fun _ _ _ _ hij ↦ (hm hij).cast
  exact ⟨fun h ↦ Finset.prod_dvd_of_coprime hcop fun i _ ↦ h i,
    fun hdvd i ↦ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd⟩

/-- Chinese Remainder Theorem ring isomorphism
$\mathbb{Z}/(\prod_i m_i)\mathbb{Z} \simeq+* \prod_i \mathbb{Z}/m_i\mathbb{Z}$ for pairwise coprime
moduli `m : Fin n → ℕ`. -/
noncomputable def prodRingEquivPi {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    ZMod (∏ i : Fin n, m i) ≃+* ∀ i : Fin n, ZMod (m i) :=
  ZMod.prodEquivPi m hm

/-- Definitional expansion of `ZMod.prodRingEquivPi` via `ZMod.prodEquivPi`. -/
theorem prodRingEquivPi_def {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    prodRingEquivPi hm = ZMod.prodEquivPi m hm := by
  rfl

/-- Coordinatewise evaluation of `ZMod.prodRingEquivPi`. -/
@[simp, grind =]
theorem prodRingEquivPi_apply {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) (x : ZMod (∏ i : Fin n, m i)) (i : Fin n) :
    prodRingEquivPi hm x i =
      ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) x := by
  rw [prodRingEquivPi_def, ZMod.prodEquivPi_apply]

/-- Evaluation of `ZMod.prodRingEquivPi` on an integer residue class `(z : ℤ)`. -/
theorem prodRingEquivPi_intCast {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) (z : ℤ) :
    prodRingEquivPi hm (z : ZMod (∏ i : Fin n, m i)) = fun i ↦ (z : ZMod (m i)) := by
  ext i
  rw [prodRingEquivPi_apply, map_intCast]

/-- Chinese Remainder Theorem isomorphism for multiplicative unit groups: for pairwise coprime
moduli `m : Fin n → ℕ`, $(\mathbb{Z}/(\prod_i m_i)\mathbb{Z})^\times$ is isomorphic to
$\prod_i (\mathbb{Z}/m_i\mathbb{Z})^\times$. -/
noncomputable def unitsProdMulEquivPi {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    (ZMod (∏ i : Fin n, m i))ˣ ≃* ∀ i : Fin n, (ZMod (m i))ˣ :=
  (Units.mapEquiv (prodRingEquivPi hm).toMulEquiv).trans MulEquiv.piUnits

/-- Definitional expansion of `ZMod.unitsProdMulEquivPi`. -/
theorem unitsProdMulEquivPi_def {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    unitsProdMulEquivPi hm =
      (Units.mapEquiv (prodRingEquivPi hm).toMulEquiv).trans MulEquiv.piUnits := by
  rfl

/-- Coordinatewise evaluation of `ZMod.unitsProdMulEquivPi` via `ZMod.unitsMap`. -/
@[simp, grind =]
theorem unitsProdMulEquivPi_apply {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) (u : (ZMod (∏ i : Fin n, m i))ˣ)
    (i : Fin n) :
    unitsProdMulEquivPi hm u i =
      ZMod.unitsMap (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) u := by
  ext
  simp only [unitsProdMulEquivPi_def, MulEquiv.trans_apply, MulEquiv.val_piUnits_apply,
    Units.coe_mapEquiv, ZMod.unitsMap_val]
  change prodRingEquivPi hm u i = _
  rw [prodRingEquivPi_apply, ZMod.castHom_apply]

/-- For any prime $p$ and positive exponent $m > 0$, the unit group
$(\mathbb{Z}/p^m\mathbb{Z})^\times$ has cardinality $p^{m-1}(p - 1)$. -/
theorem natCard_units_prime_pow (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    Nat.card (ZMod (p ^ m))ˣ = p ^ (m - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hm]

/-- For distinct primes $p_0, \dots, p_{m-1}$ and positive exponents $k_0, \dots, k_{m-1}$, the
unit group $(\mathbb{Z}/(\prod_i p_i^{k_i})\mathbb{Z})^\times$ has cardinality
$\prod_i p_i^{k_i - 1}(p_i - 1)$. -/
theorem natCard_units_eq_prod_prime_pow {m : ℕ} {p k : Fin m → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hk : ∀ i, 0 < k i) :
    Nat.card (ZMod (∏ i : Fin m, p i ^ k i))ˣ =
      ∏ i : Fin m, p i ^ (k i - 1) * (p i - 1) := by
  have hcop : Pairwise (Function.onFun Nat.Coprime fun i : Fin m ↦ p i ^ k i) :=
    fun i j hij ↦ ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (k i) (k j)
  rw [Nat.card_congr (unitsProdMulEquivPi hcop).toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : Fact (p i).Prime := ⟨hp i⟩
  exact natCard_units_prime_pow (p i) (hk i)

/-- Chinese Remainder Theorem isomorphism of additive cyclic groups: for pairwise coprime moduli
`m : Fin n → ℕ`, $\mathbb{Z}/(\prod_i m_i)\mathbb{Z}$ is additively isomorphic to
$\prod_i \mathbb{Z}/m_i\mathbb{Z}$. -/
noncomputable def prodAddEquivPi {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    ZMod (∏ i : Fin n, m i) ≃+ ∀ i : Fin n, ZMod (m i) :=
  (prodRingEquivPi hm).toAddEquiv

/-- Definitional expansion of `ZMod.prodAddEquivPi` as `(prodRingEquivPi hm).toAddEquiv`. -/
theorem prodAddEquivPi_def {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) :
    prodAddEquivPi hm = (prodRingEquivPi hm).toAddEquiv := by
  rfl

/-- Coordinatewise evaluation of `ZMod.prodAddEquivPi`. -/
@[simp, grind =]
theorem prodAddEquivPi_apply {n : ℕ} {m : Fin n → ℕ}
    (hm : Pairwise (Function.onFun Nat.Coprime m)) (x : ZMod (∏ i : Fin n, m i)) (i : Fin n) :
    prodAddEquivPi hm x i =
      ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) x := by
  rw [prodAddEquivPi_def]
  exact prodRingEquivPi_apply hm x i

end ZMod

/-! ### Section 4: Cyclic Groups and Multiplicative Groups of Roots of Unity -/

namespace IsCyclic

/-- Every subgroup of a cyclic group is cyclic. -/
theorem subgroup_isCyclic {G : Type*} [Group G] [IsCyclic G] (H : Subgroup G) :
    IsCyclic H :=
  Subgroup.isCyclic H

/-- A finite commutative group $G$ is cyclic if and only if for every natural number $k$, $G$
contains at most one cyclic subgroup of cardinality $k$. -/
theorem iff_atMost_one_cyclic_subgroup_of_natCard {G : Type*} [CommGroup G] [Finite G] :
    IsCyclic G ↔
      ∀ (k : ℕ) (H₁ H₂ : Subgroup G),
        IsCyclic H₁ → IsCyclic H₂ → Nat.card H₁ = k → Nat.card H₂ = k → H₁ = H₂ := by
  refine ⟨fun _ k H₁ H₂ _ _ hk₁ hk₂ ↦
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hk₁.trans hk₂.symm), fun huniq ↦ ?_⟩
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
  refine ⟨⟨g, fun x ↦ ?_⟩⟩
  have hdvd : orderOf x ∣ orderOf g := hg ▸ Monoid.order_dvd_exponent x
  let y : G := g ^ (orderOf g / orderOf x)
  have hy_ord : orderOf y = orderOf x := orderOf_pow_orderOf_div (orderOf_pos g).ne' hdvd
  have hsub_eq : Subgroup.zpowers x = Subgroup.zpowers y :=
    huniq (orderOf x) (Subgroup.zpowers x) (Subgroup.zpowers y)
      inferInstance inferInstance (Nat.card_zpowers x)
      ((Nat.card_zpowers y).trans hy_ord)
  exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers g _)
    (hsub_eq ▸ Subgroup.mem_zpowers x)

end IsCyclic

namespace ZMod

/-- For a nonzero natural number $n$, the cyclic additive group `ZMod n` has an additive subgroup
of cardinality $k$ if and only if $k \mid n$. -/
theorem exists_addSubgroup_natCard_eq_iff_dvd (n : ℕ) [NeZero n] (k : ℕ) :
    (∃ H : AddSubgroup (ZMod n), Nat.card H = k) ↔ k ∣ n := by
  refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨H, rfl⟩
    simpa only [Nat.card_zmod] using H.card_addSubgroup_dvd_card
  · refine ⟨AddSubgroup.zmultiples ((n / k : ℕ) : ZMod n), ?_⟩
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe (n / k) (NeZero.ne n),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk), Nat.div_div_self hk (NeZero.ne n)]

/-- For $n \ne 0$ and $k \mid n$, `ZMod n` possesses a unique additive subgroup of cardinality $k$,
and the underlying set of any additive subgroup of cardinality $k$ is
$\{x \in \mathbb{Z}/n\mathbb{Z} \mid k \cdot x = 0\}$. -/
theorem existsUnique_addSubgroup_natCard_eq_and_coe {n k : ℕ} [NeZero n] (hk : k ∣ n) :
    (∃! H : AddSubgroup (ZMod n), Nat.card H = k) ∧
      ∀ H : AddSubgroup (ZMod n), Nat.card H = k →
        (H : Set (ZMod n)) = {x : ZMod n | k • x = 0} := by
  have hcoe : ∀ H : AddSubgroup (ZMod n), Nat.card H = k →
      (H : Set (ZMod n)) = {x : ZMod n | k • x = 0} := by
    intro H hH
    let K : AddSubgroup (ZMod n) := (nsmulAddMonoidHom k : ZMod n →+ ZMod n).ker
    have hle : H ≤ K := fun x hx ↦ by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← hH]
      exact AddSubgroup.coe_nsmul H ⟨x, hx⟩ (Nat.card H) ▸
        congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : H)))
    have hcard_K : Nat.card K = k := by
      rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_eq_right hk]
    have hHK : H = K := AddSubgroup.eq_of_le_of_card_ge hle (hH.trans hcard_K.symm).ge
    rw [hHK]
    rfl
  refine ⟨?_, hcoe⟩
  obtain ⟨H₀, hH₀⟩ := (exists_addSubgroup_natCard_eq_iff_dvd n k).mpr hk
  exact ⟨H₀, hH₀, fun H hH ↦ SetLike.coe_injective ((hcoe H hH).trans (hcoe H₀ hH₀).symm)⟩

end ZMod

namespace Field

/-- For any field $K$ and nonzero natural number $n$, the subgroup `rootsOfUnity n K` of $K^\times$
is cyclic and its coercion image in $K$ is $\{x \in K \mid x^n - 1 = 0\}$. -/
theorem rootsOfUnity_isCyclic_and_coe_eq (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    IsCyclic (rootsOfUnity n K) ∧
      ((↑) '' ((rootsOfUnity n K : Subgroup Kˣ) : Set Kˣ) : Set K) =
        {x : K | x ^ n - 1 = 0} := by
  refine ⟨inferInstance, ?_⟩
  rw [Units.val_set_image_rootsOfUnity]
  ext x
  simp only [Set.mem_ofPred_eq, sub_eq_zero]

end Field

/-! ### Section 5: Structure of the Multiplicative Group `(ZMod (p ^ n))ˣ` -/

namespace ZMod

/-- Canonical ring homomorphism $\mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ reducing
residue classes modulo $p^n$ ($n > 0$) to residue classes modulo $p$. -/
def powCastHom (p n : ℕ) (hn : 0 < n) : ZMod (p ^ n) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)

/-- Definitional expansion of `ZMod.powCastHom`. -/
theorem powCastHom_def (p n : ℕ) (hn : 0 < n) :
    powCastHom p n hn = ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) := by
  rfl

/-- Evaluation of `ZMod.powCastHom` via `ZMod.cast`. -/
@[simp, grind =]
theorem powCastHom_apply (p n : ℕ) (hn : 0 < n) (x : ZMod (p ^ n)) :
    powCastHom p n hn x = ZMod.cast x := by
  rfl

/-- Canonical multiplicative group homomorphism $(\mathbb{Z}/p^n\mathbb{Z})^\times \to
(\mathbb{Z}/p\mathbb{Z})^\times$ induced by reduction modulo $p$ ($n > 0$). -/
def unitsPowCastHom (p n : ℕ) (hn : 0 < n) : (ZMod (p ^ n))ˣ →* (ZMod p)ˣ :=
  ZMod.unitsMap (dvd_pow_self p hn.ne')

/-- Definitional expansion of `ZMod.unitsPowCastHom` in terms of `ZMod.unitsMap`. -/
theorem unitsPowCastHom_def (p n : ℕ) (hn : 0 < n) :
    unitsPowCastHom p n hn = ZMod.unitsMap (dvd_pow_self p hn.ne') := by
  rfl

/-- Evaluation of `ZMod.unitsPowCastHom` on a unit `u`. -/
@[simp, grind =]
theorem unitsPowCastHom_apply (p n : ℕ) (hn : 0 < n) (u : (ZMod (p ^ n))ˣ) :
    unitsPowCastHom p n hn u = Units.map (powCastHom p n hn).toMonoidHom u := by
  rfl

/-- The canonical unit $1 + p \bmod p^n$ in $(\mathbb{Z}/p^n\mathbb{Z})^\times$ for $p : \mathbb{N}$
and exponent $n > 1$. -/
def oneAddPrimeUnit (p n : ℕ) (hn : 1 < n) : (ZMod (p ^ n))ˣ :=
  ZMod.unitOfCoprime (1 + p)
    ((Nat.coprime_pow_right_iff (zero_lt_one.trans hn) (1 + p) p).mpr (by simp))

/-- Definitional expansion of `ZMod.oneAddPrimeUnit`. -/
theorem oneAddPrimeUnit_def (p n : ℕ) (hn : 1 < n) :
    oneAddPrimeUnit p n hn =
      ZMod.unitOfCoprime (1 + p)
        ((Nat.coprime_pow_right_iff (zero_lt_one.trans hn) (1 + p) p).mpr (by simp)) := by
  rfl

/-- Coercion of `ZMod.oneAddPrimeUnit` to `ZMod (p ^ n)` equals `1 + p`. -/
@[simp, grind =]
theorem val_oneAddPrimeUnit (p n : ℕ) (hn : 1 < n) :
    ((ZMod.oneAddPrimeUnit p n hn : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 + p := by
  simp only [oneAddPrimeUnit_def, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one]

/-- For an odd prime $p \ne 2$ and $n > 1$, the element $1 + p \bmod p^n$ lies in the kernel of
`ZMod.unitsPowCastHom` and has multiplicative order $p^{n - 1}$ in
$(\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
theorem mem_ker_and_orderOf_oneAddPrimeUnit (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : 1 < n) :
    ZMod.oneAddPrimeUnit p n hn ∈ (ZMod.unitsPowCastHom p n (zero_lt_one.trans hn)).ker ∧
      orderOf (ZMod.oneAddPrimeUnit p n hn) = p ^ (n - 1) := by
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    ext
    rw [unitsPowCastHom_apply, Units.coe_map, Units.val_one]
    change powCastHom p n (zero_lt_one.trans hn) (oneAddPrimeUnit p n hn : ZMod (p ^ n)) = 1
    rw [val_oneAddPrimeUnit, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn.le).symm⟩
    rw [← orderOf_units, val_oneAddPrimeUnit, Nat.add_sub_cancel_right]
    exact ZMod.orderOf_one_add_prime (Fact.out : p.Prime) hp k

/-- For an odd prime $p \ne 2$ and $n > 0$, the kernel of
`ZMod.unitsPowCastHom p n hn : (ZMod (p ^ n))ˣ →* (ZMod p)ˣ` is cyclic of cardinality
$p^{n - 1}$. -/
theorem isCyclic_and_natCard_ker_unitsPowCastHom (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hn : 0 < n) :
    IsCyclic (ZMod.unitsPowCastHom p n hn).ker ∧
      Nat.card (ZMod.unitsPowCastHom p n hn).ker = p ^ (n - 1) := by
  have hprime : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hprime.ne_zero⟩
  have : NeZero p := ⟨hprime.ne_zero⟩
  have hcard : Nat.card (ZMod.unitsPowCastHom p n hn).ker = p ^ (n - 1) := by
    have hsurj : Function.Surjective (ZMod.unitsPowCastHom p n hn) :=
      ZMod.unitsMap_surjective (dvd_pow_self p hn.ne')
    have hmul := Subgroup.card_ker_mul_card_of_surjective hsurj
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
      Nat.card_eq_fintype_card (α := (ZMod (p ^ n))ˣ),
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime hprime, Nat.totient_prime_pow hprime hn] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hprime.one_lt) hmul
  refine ⟨?_, hcard⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hn1 | rfl
  · obtain ⟨hmem, hord⟩ := mem_ker_and_orderOf_oneAddPrimeUnit p n hp hn1
    let g : (ZMod.unitsPowCastHom p n hn).ker := ⟨oneAddPrimeUnit p n hn1, hmem⟩
    have hg_ord : orderOf g = Nat.card (ZMod.unitsPowCastHom p n hn).ker := by
      rw [Subgroup.orderOf_mk, hord, hcard]
    exact isCyclic_of_orderOf_eq_card g hg_ord
  · have : Subsingleton (ZMod.unitsPowCastHom p 1 hn).ker :=
      (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
    exact isCyclic_of_subsingleton

/-- For any odd prime $p \ne 2$ and any natural number $n$, the multiplicative unit group
$(\mathbb{Z}/p^n\mathbb{Z})^\times$ is cyclic. -/
theorem isCyclic_units_prime_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    IsCyclic (ZMod (p ^ n))ˣ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    exact ZMod.isCyclic_units_one
  · have hprime : p.Prime := Fact.out
    obtain ⟨hker_cyc, hker_card⟩ := isCyclic_and_natCard_ker_unitsPowCastHom p n hp hn
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hprime.ne_zero⟩
    have : NeZero p := ⟨hprime.ne_zero⟩
    have hcop : (Nat.card (ZMod.unitsPowCastHom p n hn).ker).Coprime (Nat.card (ZMod p)ˣ) := by
      rw [hker_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hprime]
      exact ((Nat.coprime_self_sub_right hprime.pos).mpr (Nat.coprime_one_right p)).pow_left _
    exact Group.isCyclic_of_coprime_card_ker (ZMod.unitsPowCastHom p n hn) hcop
      (ZMod.unitsMap_surjective (dvd_pow_self p hn.ne'))

end ZMod

namespace Int

/-- If $a \equiv \pm 1 \pmod 8$, then $a^{2^k} \equiv 1 \pmod{2^{k + 3}}$ for every $k \ge 1$. -/
theorem pow_two_pow_modEq_one_of_modEq_one_or_neg_one {a : ℤ}
    (ha : a ≡ 1 [ZMOD 8] ∨ a ≡ -1 [ZMOD 8]) {k : ℕ} (hk : 1 ≤ k) :
    a ^ 2 ^ k ≡ 1 [ZMOD 2 ^ (k + 3)] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m with
  | zero =>
    rcases ha with h1 | hneg1
    · rw [Int.modEq_iff_dvd] at h1 ⊢
      obtain ⟨c, hc⟩ := h1
      have ha_eq : a = 1 - 8 * c := by omega
      exact ⟨c - 4 * c ^ 2, by rw [ha_eq]; ring⟩
    · rw [Int.modEq_iff_dvd] at hneg1 ⊢
      obtain ⟨c, hc⟩ := hneg1
      have ha_eq : a = -1 - 8 * c := by omega
      exact ⟨-c - 4 * c ^ 2, by rw [ha_eq]; ring⟩
  | succ m ih =>
    have ih' := ih (Nat.succ_pos m)
    rw [Int.modEq_iff_dvd] at ih' ⊢
    obtain ⟨c, hc⟩ := ih'
    have hpow : a ^ 2 ^ (m + 2) = (a ^ 2 ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have hbase : a ^ 2 ^ (m + 1) = 1 - (2 : ℤ) ^ (m + 1 + 3) * c := by linarith
    refine ⟨c - (2 : ℤ) ^ (m + 3) * c ^ 2, ?_⟩
    rw [hpow, hbase]
    ring

/-- If $a \equiv \pm 3 \pmod 8$, then $a^{2^k} \equiv 1 + 2^{k + 2} \pmod{2^{k + 3}}$ for every
$k \ge 1$. -/
theorem pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three {a : ℤ}
    (ha : a ≡ 3 [ZMOD 8] ∨ a ≡ -3 [ZMOD 8]) {k : ℕ} (hk : 1 ≤ k) :
    a ^ 2 ^ k ≡ 1 + 2 ^ (k + 2) [ZMOD 2 ^ (k + 3)] := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m with
  | zero =>
    rcases ha with h3 | hneg3
    · rw [Int.modEq_iff_dvd] at h3 ⊢
      obtain ⟨c, hc⟩ := h3
      have ha_eq : a = 3 - 8 * c := by omega
      exact ⟨3 * c - 4 * c ^ 2, by rw [ha_eq]; ring⟩
    · rw [Int.modEq_iff_dvd] at hneg3 ⊢
      obtain ⟨c, hc⟩ := hneg3
      have ha_eq : a = -3 - 8 * c := by omega
      exact ⟨-3 * c - 4 * c ^ 2, by rw [ha_eq]; ring⟩
  | succ m ih =>
    have ih' := ih (Nat.succ_pos m)
    rw [Int.modEq_iff_dvd] at ih' ⊢
    obtain ⟨c, hc⟩ := ih'
    have hpow : a ^ 2 ^ (m + 2) = (a ^ 2 ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have hbase : a ^ 2 ^ (m + 1) = 1 + (2 : ℤ) ^ (m + 3) - (2 : ℤ) ^ (m + 1 + 3) * c := by
      linarith
    refine ⟨c + (2 : ℤ) ^ (m + 3) * c - (2 : ℤ) ^ (m + 1) - (2 : ℤ) ^ (m + 3) * c ^ 2, ?_⟩
    rw [hpow, hbase]
    ring

/-- Concrete witness at $a = 3$ and $k = 1$: $3 \equiv 3 \pmod 8$ and $1 \le 1$, whereas
$3^{2^1} = 9 \not\equiv 2^{1 + 2} \pmod{2^{1 + 3}}$. -/
theorem not_three_pow_two_pow_one_modEq_two_pow :
    (3 : ℤ) ≡ 3 [ZMOD 8] ∧ 1 ≤ (1 : ℕ) ∧
      ¬ ((3 : ℤ) ^ 2 ^ 1 ≡ 2 ^ (1 + 2) [ZMOD 2 ^ (1 + 3)]) :=
  ⟨Int.ModEq.rfl, le_rfl, by decide⟩

/-- For every integer $a \equiv \pm 3 \pmod 8$ and every $k \ge 1$, the congruence
$a^{2^k} \equiv 2^{k + 2} \pmod{2^{k + 3}}$ fails. -/
theorem not_pow_two_pow_modEq_two_pow_of_modEq_three_or_neg_three {a : ℤ}
    (ha : a ≡ 3 [ZMOD 8] ∨ a ≡ -3 [ZMOD 8]) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (a ^ 2 ^ k ≡ 2 ^ (k + 2) [ZMOD 2 ^ (k + 3)]) := by
  intro hbad
  have hgood := pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three ha hk
  have h1 : (1 : ℤ) + 2 ^ (k + 2) ≡ 2 ^ (k + 2) [ZMOD 2 ^ (k + 3)] := hgood.symm.trans hbad
  rw [Int.modEq_iff_dvd] at h1
  have hdvd : (2 : ℤ) ^ (k + 3) ∣ 1 := by
    have hsub : (2 : ℤ) ^ (k + 2) - (1 + 2 ^ (k + 2)) = -1 := by ring
    rw [hsub, dvd_neg] at h1
    exact h1
  have hle : (2 : ℤ) ^ (k + 3) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have hgt : (1 : ℤ) < (2 : ℤ) ^ (k + 3) := one_lt_pow₀ (by decide) (by omega)
  omega

end Int

namespace ZMod

/-- The canonical unit $3 \bmod 2^n$ in $(\mathbb{Z}/2^n\mathbb{Z})^\times$. -/
def unitThreeTwoPow (n : ℕ) : (ZMod (2 ^ n))ˣ :=
  ZMod.unitOfCoprime 3 (by cases n <;> norm_num)

/-- Definitional expansion of `ZMod.unitThreeTwoPow`. -/
theorem unitThreeTwoPow_def (n : ℕ) :
    unitThreeTwoPow n = ZMod.unitOfCoprime 3 (by cases n <;> norm_num) := by
  rfl

/-- Coercion of `ZMod.unitThreeTwoPow` to `ZMod (2 ^ n)` is `3`. -/
@[simp, grind =]
theorem val_unitThreeTwoPow (n : ℕ) :
    (unitThreeTwoPow n : ZMod (2 ^ n)) = 3 := by
  rfl

private lemma orderOf_unitThreeTwoPow {n : ℕ} (hn : 2 < n) :
    orderOf (unitThreeTwoPow n) = 2 ^ (n - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn3
  · exact orderOf_eq_prime (by decide) (by decide)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn3.le).symm⟩
    have hk1 : 1 ≤ k := by omega
    have hsub : k + 3 - 2 = k + 1 := by omega
    rw [hsub]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [Units.ext_iff, Units.val_pow_eq_pow_val, val_unitThreeTwoPow, Units.val_one]
      intro h1
      have hcast : (((3 : ℤ) ^ 2 ^ k : ℤ) : ZMod (2 ^ (k + 3))) = (1 : ℤ) := by
        push_cast
        exact h1
      have hmod1 : (3 : ℤ) ^ 2 ^ k ≡ 1 [ZMOD 2 ^ (k + 3)] :=
        (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (k + 3))).mp (by simpa using hcast)
      have hmod_good :=
        Int.pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three
          (a := 3) (Or.inl Int.ModEq.rfl) hk1
      have hdvd : (2 : ℤ) ^ (k + 3) ∣ (2 : ℤ) ^ (k + 2) := by
        have htr := hmod1.symm.trans hmod_good
        rw [Int.modEq_iff_dvd] at htr
        simpa using htr
      have hle : (2 : ℤ) ^ (k + 3) ≤ (2 : ℤ) ^ (k + 2) :=
        Int.le_of_dvd (by positivity) hdvd
      have hlt : (2 : ℤ) ^ (k + 2) < (2 : ℤ) ^ (k + 3) :=
        pow_lt_pow_right₀ (by decide) (by omega)
      omega
    · rw [Units.ext_iff, Units.val_pow_eq_pow_val, val_unitThreeTwoPow, Units.val_one]
      have hmod_next :=
        Int.pow_two_pow_modEq_one_add_of_modEq_three_or_neg_three
          (a := 3) (Or.inl Int.ModEq.rfl) (k := k + 1) (by omega)
      have hmod1 : (3 : ℤ) ^ 2 ^ (k + 1) ≡ 1 [ZMOD 2 ^ (k + 3)] := by
        rw [Int.modEq_iff_dvd] at hmod_next ⊢
        obtain ⟨c, hc⟩ := hmod_next
        refine ⟨2 * c - 1, ?_⟩
        calc (1 : ℤ) - 3 ^ 2 ^ (k + 1)
            = (1 + 2 ^ (k + 1 + 2) - 3 ^ 2 ^ (k + 1)) - 2 ^ (k + 3) := by
                rw [show k + 1 + 2 = k + 3 by omega]; ring
          _ = 2 ^ (k + 1 + 3) * c - 2 ^ (k + 3) := by rw [hc]
          _ = 2 ^ (k + 3) * (2 * c - 1) := by
                rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
      have hcast := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (k + 3))).mpr
        (by simpa using hmod1)
      simpa using hcast

private def unitsTwoPowInvHom {n : ℕ} (hn : 2 < n) :
    Multiplicative (ZMod (2 ^ (n - 2)) × ZMod 2) →* (ZMod (2 ^ n))ˣ where
  toFun x :=
    unitThreeTwoPow n ^ (Multiplicative.toAdd x).1.val *
      (-1 : (ZMod (2 ^ n))ˣ) ^ (Multiplicative.toAdd x).2.val
  map_one' := by simp
  map_mul' x y := by
    have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero _ (by decide)⟩
    let k₁ : ℕ := (Multiplicative.toAdd x).1.val
    let k₂ : ℕ := (Multiplicative.toAdd y).1.val
    have hpow3 : unitThreeTwoPow n ^ ((Multiplicative.toAdd (x * y)).1).val =
        unitThreeTwoPow n ^ k₁ * unitThreeTwoPow n ^ k₂ := by
      rw [toAdd_mul, Prod.fst_add, ZMod.val_add]
      change unitThreeTwoPow n ^ ((k₁ + k₂) % 2 ^ (n - 2)) = _
      rw [← orderOf_unitThreeTwoPow hn, pow_mod_orderOf, pow_add]
    have hpow_neg : (-1 : (ZMod (2 ^ n))ˣ) ^ ((Multiplicative.toAdd (x * y)).2).val =
        (-1 : (ZMod (2 ^ n))ˣ) ^ (Multiplicative.toAdd x).2.val *
          (-1 : (ZMod (2 ^ n))ˣ) ^ (Multiplicative.toAdd y).2.val := by
      rw [toAdd_mul, Prod.snd_add, ZMod.val_add, ← pow_add]
      have hmod := Nat.div_add_mod ((Multiplicative.toAdd x).2.val +
        (Multiplicative.toAdd y).2.val) 2
      conv_rhs => rw [← hmod, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow3, hpow_neg, mul_mul_mul_comm]

/-- For every natural number $n > 2$, the multiplicative unit group
$(\mathbb{Z}/2^n\mathbb{Z})^\times$ is isomorphic to the direct product
`Multiplicative (ZMod (2 ^ (n - 2)) × ZMod 2)` of cyclic groups of orders $2^{n - 2}$ and $2$. -/
noncomputable def unitsTwoPowMulEquiv {n : ℕ} (hn : 2 < n) :
    (ZMod (2 ^ n))ˣ ≃* Multiplicative (ZMod (2 ^ (n - 2)) × ZMod 2) :=
  (MulEquiv.ofBijective (unitsTwoPowInvHom hn) <| by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero _ (by decide)⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨(injective_iff_map_eq_one _).mpr fun x hx ↦ ?_, ?_⟩
    · set a := (Multiplicative.toAdd x).1
      set b := (Multiplicative.toAdd x).2
      have hb0 : b = 0 := by
        by_contra hb_ne
        have hb1 : b.val = 1 := by
          have hlt := b.val_lt
          have hne0 : b.val ≠ 0 := ZMod.val_ne_zero b |>.mpr hb_ne
          omega
        have hx1 : unitThreeTwoPow n ^ a.val * (-1 : (ZMod (2 ^ n))ˣ) = 1 := by
          simpa only [unitsTwoPowInvHom, MonoidHom.coe_mk, OneHom.coe_mk, a, b, hb1, pow_one]
            using hx
        have hdvd8 : 2 ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 (show 3 ≤ n by omega)
        have hmap := congrArg (ZMod.unitsMap hdvd8) hx1
        have hu3 : ZMod.unitsMap hdvd8 (unitThreeTwoPow n) = unitThreeTwoPow 3 := by
          ext
          rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, val_unitThreeTwoPow,
            val_unitThreeTwoPow, map_ofNat]
        have hneg1 : ZMod.unitsMap hdvd8 (-1 : (ZMod (2 ^ n))ˣ) = -1 := by
          rw [ZMod.unitsMap_def, Units.map_neg_one]
        rw [map_mul, map_pow, hu3, hneg1, map_one] at hmap
        have hsq : unitThreeTwoPow 3 ^ 2 = 1 := by decide
        have hrem : unitThreeTwoPow 3 ^ (a.val % 2) * (-1 : (ZMod (2 ^ 3))ˣ) = 1 := by
          have hdiv := Nat.div_add_mod a.val 2
          rw [← hdiv, pow_add, pow_mul, hsq, one_pow, one_mul] at hmap
          exact hmap
        rcases Nat.mod_two_eq_zero_or_one a.val with h0 | h1
        · rw [h0] at hrem
          exact (by decide : ¬ (unitThreeTwoPow 3 ^ 0 * (-1) = 1)) hrem
        · rw [h1] at hrem
          exact (by decide : ¬ (unitThreeTwoPow 3 ^ 1 * (-1) = 1)) hrem
      have ha0 : a = 0 := by
        let k : ℕ := a.val
        have hx' : unitThreeTwoPow n ^ k = 1 := by
          simpa [unitsTwoPowInvHom, a, b, hb0, k] using hx
        have hdvd : 2 ^ (n - 2) ∣ k :=
          orderOf_unitThreeTwoPow hn ▸ orderOf_dvd_of_pow_eq_one hx'
        have ha_lt : k < 2 ^ (n - 2) := a.val_lt
        have hval0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd ha_lt
        exact (ZMod.val_eq_zero a).mp hval0
      exact Multiplicative.toAdd.injective (Prod.ext ha0 hb0)
    · rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, ZMod.card,
        ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (zero_lt_two.trans hn)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn.le).symm⟩
      simp only [Nat.add_sub_cancel_right, Nat.reduceSub, mul_one]
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ]).symm

/-- Inverse evaluation of `ZMod.unitsTwoPowMulEquiv`: `Multiplicative.ofAdd (a, b)` maps to
`unitThreeTwoPow n ^ a.val * (-1) ^ b.val` in `(ZMod (2 ^ n))ˣ`. -/
@[simp, grind =]
theorem unitsTwoPowMulEquiv_symm_apply {n : ℕ} (hn : 2 < n) (a : ZMod (2 ^ (n - 2)))
    (b : ZMod 2) :
    (unitsTwoPowMulEquiv hn).symm (Multiplicative.ofAdd (a, b)) =
      unitThreeTwoPow n ^ a.val * (-1 : (ZMod (2 ^ n))ˣ) ^ b.val := by
  rfl

/-- Explicit multiplicative group isomorphism $(\mathbb{Z}/4\mathbb{Z})^\times \simeq*
\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$. -/
def unitsFourMulEquiv : (ZMod 4)ˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  invFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Forward evaluation of `ZMod.unitsFourMulEquiv`. -/
@[simp, grind =]
theorem unitsFourMulEquiv_apply (u : (ZMod 4)ˣ) :
    unitsFourMulEquiv u = if u = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1 := by
  rfl

/-- Inverse evaluation of `ZMod.unitsFourMulEquiv`. -/
@[simp, grind =]
theorem unitsFourMulEquiv_symm_apply (x : Multiplicative (ZMod 2)) :
    unitsFourMulEquiv.symm x = if Multiplicative.toAdd x = 0 then 1 else -1 := by
  rfl

/-- The multiplicative unit group $(\mathbb{Z}/2\mathbb{Z})^\times$ is a subsingleton of
cardinality $1$. -/
theorem subsingleton_and_natCard_units_two :
    Subsingleton (ZMod 2)ˣ ∧ Nat.card (ZMod 2)ˣ = 1 :=
  ⟨inferInstance, Nat.card_unique⟩

end ZMod

end Papers.arxiv_2604_08640
