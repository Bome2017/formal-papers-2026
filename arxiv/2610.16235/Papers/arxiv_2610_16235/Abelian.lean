module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Nasrin Soltankhah,
and Mohsen Ghasemi, "Subgroup Perfect Codes in Bi-Cayley Graphs", arXiv:2610.16235 (v1),
https://arxiv.org/abs/2610.16235. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_16235.NormalSubgroups

import PaperLib.GroupTheory.Coset.Transversal
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Cyclic $2$-Factor Projections and Empty-Cross-Set Abelian Bi-Cayley Perfect Codes

Direct-product decompositions of Sylow $2$-subgroups of finite abelian groups into nontrivial
cyclic $2$-factors, coordinate-projection criteria for subgroup perfect codes in empty-cross-set
bi-Cayley graphs $\mathrm{BC}(G; R, L, \emptyset)$, concrete $(\mathbb{Z}/4\mathbb{Z}) \times
(\mathbb{Z}/4\mathbb{Z})$ benchmarks and counterexamples, and the odd-order/odd-index
characterization for cyclic groups.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2610_16235`.

- **Primary cyclic decomposition and parity-intersection laws for Sylow $2$-subgroups**
 :
  `exists_directProduct_zpowers_two_pow`,
  `inf_sylow_two_eq_bot_iff_odd_card`,
  `sylow_two_le_iff_odd_index`.
- **Direct-factor projection necessity and cyclic-intersection characterization**:
  `eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_biCayley_empty`,
  `exists_isPerfectCode_biCayley_empty_iff_of_isCyclic_inf_sylow`,
  `exists_isPerfectCode_biCayley_empty_cyclic_iff`.
- **Concrete $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ benchmarks and repair**
 :
  `zmodFourProdIndep`, `zmodFourProdSup`,
  `isPerfectCode_and_not_surjective_directFactorProj_zmod_four_prod`,
  `surjective_directFactorProj_and_not_isPerfectCode_biCayley_empty_zmod_four_prod`,
  `isPerfectCode_biCayley_closure_zmod_four_prod`.

## Source correspondence

Formalizes the cyclic $2$-factor projection portion of Subsection 3.1 (`\label{Abeli}`,
lines 393–441) of `arXiv:2610.16235v1`
(`subgroupPerfectCodesBi-CayleyGraphs.tex`):
- Standing Sylow $2$-subgroup direct-product decomposition $P = \langle a_1 \rangle \times \cdots
  \times \langle a_n \rangle$ with $o(a_i) = 2^{m_i} > 1$ (line 393):
  `exists_directProduct_zpowers_two_pow`.
- Example 3.15 (`\label{ProjectEx}`, lines 394–403):
  `isPerfectCode_and_not_surjective_directFactorProj_zmod_four_prod`.
- Lemma 3.16 (`\label{OneCyclic}`, lines 405–414):
  `eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_biCayley_empty`.
- Example 3.17 (`\label{ExOneCyclic}`, lines 416–423):
  `surjective_directFactorProj_and_not_isPerfectCode_biCayley_empty_zmod_four_prod`,
  `isPerfectCode_biCayley_closure_zmod_four_prod`.
- Theorem 3.18 (`\label{ThCyclic}`, lines 425–435):
  `exists_isPerfectCode_biCayley_empty_iff_of_isCyclic_inf_sylow`.
- Corollary 3.19 (unlabelled, lines 436–441):
  `inf_sylow_two_eq_bot_iff_odd_card`,
  `sylow_two_le_iff_odd_index`,
  `exists_isPerfectCode_biCayley_empty_cyclic_iff`.

## Formalization Notes

In Example 3.17 (`\label{ExOneCyclic}`, lines 416–423 of `arXiv:2610.16235v1`), on
$G = \langle a \rangle \times \langle b \rangle \cong (\mathbb{Z}/4\mathbb{Z}) \times
(\mathbb{Z}/4\mathbb{Z})$ with $H = \langle a, b^2 \rangle$, the calculation $(b h)^2 =
a^{2i} b^2 \neq 1_G$ for all $h \in H$ shows that Property 3.4 fails at $S = \emptyset$, so
$H_0 \cup H_1$ is not a perfect code in any empty-cross-set bi-Cayley graph
$\mathrm{BC}(G; R, L, \emptyset)$
(`surjective_directFactorProj_and_not_isPerfectCode_biCayley_empty_zmod_four_prod`),
confirming that the projection condition of Lemma 3.16 is not sufficient when $S = \emptyset$.
However, the final sentence on line 422 ("$H$ cannot be a perfect code in any bi-Cayley graph",
invoking the unquantified-$S$ statement of Theorem 3.5) does not hold for nonempty $S$: taking
$R = L = \emptyset$ and $S = \{b\}$ gives a valid bi-Cayley graph $\mathrm{BC}(G; \emptyset,
\emptyset, \{b\})$ in which $H_0 \cup H_1$ is a subgroup perfect code
(`isPerfectCode_biCayley_closure_zmod_four_prod`).
-/

public section

open scoped Pointwise

/-! ### 1. Primary Cyclic Decomposition and Sylow $2$-Intersection Parity Laws -/

namespace Papers.arxiv_2610_16235

open SimpleGraph

private lemma orderOf_ofAdd_one_zmod {d : ℕ} (hd : 0 < d) :
    orderOf (Multiplicative.ofAdd (1 : ZMod d)) = d := by
  have : NeZero d := ⟨by omega⟩
  refine (orderOf_eq_iff hd).mpr ⟨?_, fun r hrlt hr0 hpow ↦ ?_⟩
  · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hpow
    have hr_zero : (r : ZMod d) = 0 := Multiplicative.ofAdd.injective hpow
    have hmod : r % d = 0 := by simpa [ZMod.val_natCast] using congrArg ZMod.val hr_zero
    rw [Nat.mod_eq_of_lt hrlt] at hmod
    omega

/-- Every Sylow `2`-subgroup `P` of a finite abelian group `G` decomposes as the internal direct
product of finitely many nontrivial cyclic `2`-subgroups `⟨a i⟩` (`i : Fin k`) of orders
`2 ^ m i` with `0 < m i` (with `k = 0` when `P = ⊥`). -/
theorem exists_directProduct_zpowers_two_pow {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) :
    ∃ (k : ℕ) (a : Fin k → G) (m : Fin k → ℕ),
      iSupIndep (fun i ↦ Subgroup.zpowers (a i)) ∧
      (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G) ∧
      (∀ i, orderOf (a i) = 2 ^ m i) ∧
      (∀ i, 0 < m i) := by
  classical
  obtain ⟨ι, hι, n, hn_gt, ⟨e₀⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
  let k : ℕ := @Fintype.card ι hι
  let eι : Fin k ≃ ι := (@Fintype.equivFin ι hι).symm
  let p₀ : ι → P := fun j ↦ e₀.symm (Pi.mulSingle j (Multiplicative.ofAdd 1))
  let a₀ : ι → G := fun j ↦ (p₀ j : G)
  have hord_a₀ : ∀ j : ι, orderOf (a₀ j) = n j := fun j ↦ by
    have : NeZero (n j) := ⟨by have := hn_gt j; omega⟩
    have h1 : orderOf (a₀ j) = orderOf (p₀ j) := Subgroup.orderOf_coe (p₀ j)
    have h2 : orderOf (p₀ j) =
        orderOf (Pi.mulSingle (M := fun j' ↦ Multiplicative (ZMod (n j'))) j
          (Multiplicative.ofAdd (1 : ZMod (n j)))) :=
      MulEquiv.orderOf_eq e₀.symm
        (Pi.mulSingle (M := fun j' ↦ Multiplicative (ZMod (n j'))) j
          (Multiplicative.ofAdd (1 : ZMod (n j))))
    have h3 : orderOf (Pi.mulSingle (M := fun j' ↦ Multiplicative (ZMod (n j'))) j
        (Multiplicative.ofAdd (1 : ZMod (n j)))) =
        orderOf (Multiplicative.ofAdd (1 : ZMod (n j))) := by
      refine (orderOf_eq_iff (orderOf_pos _)).mpr ⟨?_, fun r hrlt hr0 hpow ↦ ?_⟩
      · rw [← Pi.mulSingle_pow, pow_orderOf_eq_one, Pi.mulSingle_one]
      · rw [← Pi.mulSingle_pow] at hpow
        have hx1 : (Multiplicative.ofAdd (1 : ZMod (n j))) ^ r = 1 := by
          simpa using congrFun hpow j
        exact absurd (orderOf_le_of_pow_eq_one hr0 hx1) (by omega)
    rw [h1, h2, h3, orderOf_ofAdd_one_zmod (by have := hn_gt j; omega)]
  have hexp : ∀ j : ι, ∃ t : ℕ, n j = 2 ^ t ∧ 0 < t := fun j ↦ by
    obtain ⟨r, hr⟩ := P.isPGroup (p₀ j)
    have hdvd : n j ∣ 2 ^ r := by
      rw [← hord_a₀ j]
      exact orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val hr)
    obtain ⟨t, _, ht_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    refine ⟨t, ht_eq, ?_⟩
    by_contra! ht0
    have hnj1 : n j = 1 := by rw [ht_eq, Nat.le_zero.mp ht0, pow_zero]
    have := hn_gt j; omega
  choose m₀ hm₀_eq hm₀_pos using hexp
  let a : Fin k → G := fun i ↦ a₀ (eι i)
  let m : Fin k → ℕ := fun i ↦ m₀ (eι i)
  refine ⟨k, a, m, ?_, ?_, fun i ↦ (hord_a₀ (eι i)).trans (hm₀_eq (eι i)),
    fun i ↦ hm₀_pos (eι i)⟩
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hx_i, hx_rest⟩
    let M : Subgroup G :=
      { carrier := {z : G | ∃ hz : z ∈ (P : Subgroup G), e₀ ⟨z, hz⟩ (eι i) = 1}
        mul_mem' := fun {u v} ⟨hu, hu0⟩ ⟨hv, hv0⟩ ↦
          ⟨(P : Subgroup G).mul_mem hu hv, by
            change (e₀ (⟨u, hu⟩ * ⟨v, hv⟩)) (eι i) = 1
            rw [map_mul, Pi.mul_apply, hu0, hv0, mul_one]⟩
        one_mem' := ⟨(P : Subgroup G).one_mem, by
          change (e₀ 1) (eι i) = 1; rw [map_one]; rfl⟩
        inv_mem' := fun {u} ⟨hu, hu0⟩ ↦
          ⟨(P : Subgroup G).inv_mem hu, by
            change (e₀ ⟨u, hu⟩⁻¹) (eι i) = 1
            rw [map_inv, Pi.inv_apply, hu0, inv_one]⟩ }
    have hrest_le : (⨆ j ≠ i, Subgroup.zpowers (a j)) ≤ M := by
      refine iSup₂_le fun j hji ↦ Subgroup.zpowers_le.mpr ?_
      refine ⟨(p₀ (eι j)).2, ?_⟩
      change (e₀ (p₀ (eι j))) (eι i) = 1
      rw [e₀.apply_symm_apply, Pi.mulSingle_eq_of_ne (eι.injective.ne hji.symm)]
    obtain ⟨hxP, hxi1⟩ := hrest_le hx_rest
    obtain ⟨s, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_i
    have hxp : (⟨a i ^ s, hxP⟩ : P) = p₀ (eι i) ^ s := rfl
    have he₀_one : e₀ ⟨a i ^ s, hxP⟩ = 1 := by
      funext j
      by_cases hj : j = eι i
      · subst hj; exact hxi1
      · change (Pi.evalMonoidHom (fun j' ↦ Multiplicative (ZMod (n j'))) j)
            (e₀ ⟨a i ^ s, hxP⟩) = 1
        rw [hxp, map_zpow, map_zpow, e₀.apply_symm_apply]
        change (Pi.mulSingle (M := fun j' ↦ Multiplicative (ZMod (n j'))) (eι i)
            (Multiplicative.ofAdd 1) j) ^ s = 1
        rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
    exact congrArg Subtype.val (e₀.injective (he₀_one.trans e₀.map_one.symm))
  · refine le_antisymm (iSup_le fun i ↦ Subgroup.zpowers_le.mpr (p₀ (eι i)).2) fun x hxP ↦ ?_
    let f := e₀ ⟨x, hxP⟩
    have hf_prod : (∏ j : ι, Pi.mulSingle j (f j)) = f := by
      funext j₀
      rw [Finset.prod_apply, Finset.prod_eq_single j₀]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    have hf_pow : ∀ j : ι,
        Pi.mulSingle j (f j) =
          (Pi.mulSingle (M := fun j' ↦ Multiplicative (ZMod (n j'))) j
            (Multiplicative.ofAdd (1 : ZMod (n j)))) ^
            (Multiplicative.toAdd (f j)).val := fun j ↦ by
      have hj_eq : f j = (Multiplicative.ofAdd (1 : ZMod (n j))) ^
          (Multiplicative.toAdd (f j)).val := by
        have hval : ((Multiplicative.toAdd (f j)).val : ZMod (n j)) = Multiplicative.toAdd (f j) :=
          @ZMod.natCast_zmod_val (n j) ⟨by have := hn_gt j; omega⟩ (Multiplicative.toAdd (f j))
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, hval, ofAdd_toAdd]
      conv_lhs => rw [hj_eq]
      rw [← Pi.mulSingle_pow]
    have hp_eq : (⟨x, hxP⟩ : P) = ∏ j : ι, p₀ j ^ (Multiplicative.toAdd (f j)).val := by
      apply e₀.injective
      rw [map_prod]
      conv_rhs =>
        arg 2; ext j
        rw [map_pow, e₀.apply_symm_apply, ← hf_pow j]
      exact hf_prod.symm
    have hx_eq : x = ∏ j : ι, a₀ j ^ (Multiplicative.toAdd (f j)).val := by
      have hval := congrArg Subtype.val hp_eq
      simpa [a₀] using hval
    rw [hx_eq]
    refine Subgroup.prod_mem _ fun j _ ↦ ?_
    have hj_le : Subgroup.zpowers (a₀ j) ≤ ⨆ i : Fin k, Subgroup.zpowers (a i) := by
      have heq : a₀ j = a (eι.symm j) := by simp [a]
      rw [heq]
      exact le_iSup (fun i : Fin k ↦ Subgroup.zpowers (a i)) (eι.symm j)
    exact hj_le ((Subgroup.zpowers (a₀ j)).pow_mem (Subgroup.mem_zpowers (a₀ j)) _)


/-- In a finite abelian group `G` with Sylow `2`-subgroup `P`, a subgroup `H ≤ G` satisfies
`H ⊓ P = ⊥` if and only if `Nat.card H` is odd. -/
theorem inf_sylow_two_eq_bot_iff_odd_card {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (H : Subgroup G) :
    H ⊓ (P : Subgroup G) = ⊥ ↔ Odd (Nat.card H) := by
  refine ⟨fun hbot ↦ ?_, fun hodd ↦ eq_bot_iff.mpr fun x ⟨hxH, hxP⟩ ↦ ?_⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hdvd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card 2 hdvd
    have hy_ordG : orderOf (y : G) = 2 := by rw [Subgroup.orderOf_coe, hy_ord]
    have hpZ : IsPGroup 2 (Subgroup.zpowers (y : G)) :=
      IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, hy_ordG, pow_one]⟩
    have hyP : (y : G) ∈ (P : Subgroup G) :=
      hpZ.le_sylow_of_normal P (Subgroup.mem_zpowers (y : G))
    have hy1 : (y : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨y.2, hyP⟩)
    rw [hy1, orderOf_one] at hy_ordG
    omega
  · obtain ⟨r, hr⟩ := P.isPGroup ⟨x, hxP⟩
    have hd1 : orderOf x ∣ 2 ^ r := orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val hr)
    let y : H := ⟨x, hxH⟩
    have hd2 : orderOf x ∣ Nat.card H := by
      change orderOf (y : G) ∣ Nat.card H
      rw [Subgroup.orderOf_coe]
      exact orderOf_dvd_natCard y
    have hcop : Nat.Coprime (2 ^ r) (Nat.card H) := hodd.coprime_two_left.pow_left r
    have hd_one : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_one))

/-- In a finite abelian group `G` with Sylow `2`-subgroup `P`, a subgroup `H ≤ G` contains `P`
(`(P : Subgroup G) ≤ H`) if and only if `H.index` is odd. -/
theorem sylow_two_le_iff_odd_index {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (H : Subgroup G) :
    (P : Subgroup G) ≤ H ↔ Odd H.index := by
  refine ⟨fun hPH ↦ ?_, fun hodd x hxP ↦ ?_⟩
  · have hodd_P : Odd (P : Subgroup G).index := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro (hdvd : 2 ∣ Nat.card (G ⧸ (P : Subgroup G)))
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fintype (G ⧸ (P : Subgroup G)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hdvd
      obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card 2 hdvd
      have hq2 : q ^ 2 = 1 := (congrArg (q ^ ·) hq_ord.symm).trans (pow_orderOf_eq_one q)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg2_P : g ^ 2 ∈ (P : Subgroup G) :=
        (QuotientGroup.eq_one_iff (g ^ 2)).mp (by rwa [← QuotientGroup.mk_pow] at hq2)
      obtain ⟨r, hr⟩ := P.isPGroup ⟨g ^ 2, hg2_P⟩
      have hg_pow : g ^ (2 ^ (r + 1)) = 1 := by
        rw [pow_succ', pow_mul]
        exact congrArg Subtype.val hr
      have hpZ : IsPGroup 2 (Subgroup.zpowers g) := fun ⟨_, ⟨m, rfl⟩⟩ ↦
        ⟨r + 1, Subtype.ext <| by
          change (g ^ m) ^ (2 ^ (r + 1)) = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg_pow, one_zpow]⟩
      have hgP : g ∈ (P : Subgroup G) := hpZ.le_sylow_of_normal P (Subgroup.mem_zpowers g)
      rw [(QuotientGroup.eq_one_iff g).mpr hgP, orderOf_one] at hq_ord
      omega
    exact Odd.of_dvd_nat hodd_P (Subgroup.index_dvd_of_le hPH)
  · obtain ⟨r, hr⟩ := P.isPGroup ⟨x, hxP⟩
    let q : G ⧸ H := QuotientGroup.mk x
    have hx_pow : x ^ (2 ^ r) = 1 := congrArg Subtype.val hr
    have hq_pow : q ^ (2 ^ r) = 1 := by
      rw [← QuotientGroup.mk_pow, hx_pow, QuotientGroup.mk_one]
    have hd1 : orderOf q ∣ 2 ^ r := orderOf_dvd_iff_pow_eq_one.mpr hq_pow
    have hd2 : orderOf q ∣ H.index := orderOf_dvd_natCard q
    have hcop : Nat.Coprime (2 ^ r) H.index := hodd.coprime_two_left.pow_left r
    have hd_one : orderOf q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd_one))


/-! ### 2. Direct-Factor Setup and Counterexamples on $(\mathbb{Z}/4\mathbb{Z})^2$ -/

section ZModFourProd

private abbrev G4 := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)

private abbrev a4 : G4 := (Multiplicative.ofAdd 1, 1)

private abbrev b4 : G4 := (1, Multiplicative.ofAdd 1)

private abbrev gen4 (i : Fin 2) : G4 := if i = 0 then a4 else b4

private lemma sylow_two_zmod_four_prod_eq_top (P : Sylow 2 G4) : (P : Subgroup G4) = ⊤ :=
  eq_top_iff.mpr ((IsPGroup.iff_card.mpr ⟨4, by simp [G4]⟩ :
    IsPGroup 2 (⊤ : Subgroup G4)).le_sylow_of_normal P)

private lemma mem_zpowers_a4_iff (x : G4) : x ∈ Subgroup.zpowers a4 ↔ x.2 = 1 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx2 ↦ ?_⟩
  · rw [← hk]; change ((1 : Multiplicative (ZMod 4)) ^ k) = 1; exact one_zpow k
  · rcases x with ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    dsimp only at hx2; subst hx2
    rw [Subgroup.mem_zpowers_iff]
    fin_cases ua
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

private lemma mem_zpowers_b4_iff (x : G4) : x ∈ Subgroup.zpowers b4 ↔ x.1 = 1 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx1 ↦ ?_⟩
  · rw [← hk]; change ((1 : Multiplicative (ZMod 4)) ^ k) = 1; exact one_zpow k
  · rcases x with ⟨u, v⟩
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    dsimp only at hx1; subst hx1
    rw [Subgroup.mem_zpowers_iff]
    fin_cases va
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

/-- Independence of the coordinate cyclic subgroups `⟨(ofAdd 1, 1)⟩` and `⟨(1, ofAdd 1)⟩` in
`Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`. -/
theorem zmodFourProdIndep :
    iSupIndep (fun i : Fin 2 ↦
      Subgroup.zpowers (if i = 0 then
          ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod 4) × Multiplicative (ZMod 4))
        else (1, Multiplicative.ofAdd 1))) := by
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff, eq_bot_iff]
  intro x ⟨hxi, hxrest⟩
  fin_cases i
  · have hx2 : x.2 = 1 := (mem_zpowers_a4_iff x).mp hxi
    have hle : (⨆ j ≠ (0 : Fin 2), Subgroup.zpowers (gen4 j)) ≤ Subgroup.zpowers b4 :=
      iSup₂_le fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; exact le_rfl]
    exact Subgroup.mem_bot.mpr (Prod.ext ((mem_zpowers_b4_iff x).mp (hle hxrest)) hx2)
  · have hx1 : x.1 = 1 := (mem_zpowers_b4_iff x).mp hxi
    have hle : (⨆ j ≠ (1 : Fin 2), Subgroup.zpowers (gen4 j)) ≤ Subgroup.zpowers a4 :=
      iSup₂_le fun j hj ↦ by fin_cases j <;> [exact le_rfl; exact absurd rfl hj]
    exact Subgroup.mem_bot.mpr (Prod.ext hx1 ((mem_zpowers_a4_iff x).mp (hle hxrest)))

/-- The supremum of the coordinate cyclic subgroups `⟨(ofAdd 1, 1)⟩` and `⟨(1, ofAdd 1)⟩` equals
the Sylow `2`-subgroup `P` of `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`. -/
theorem zmodFourProdSup (P : Sylow 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))) :
    (⨆ i : Fin 2,
      Subgroup.zpowers (if i = 0 then
          ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod 4) × Multiplicative (ZMod 4))
        else (1, Multiplicative.ofAdd 1))) =
      (P : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))) := by
  rw [sylow_two_zmod_four_prod_eq_top P, eq_top_iff]
  rintro ⟨u, v⟩ _
  have hu : (u, (1 : Multiplicative (ZMod 4))) ∈
      ⨆ i : Fin 2, Subgroup.zpowers (gen4 i) :=
    le_iSup (fun i : Fin 2 ↦ Subgroup.zpowers (gen4 i)) 0 ((mem_zpowers_a4_iff _).mpr rfl)
  have hv : ((1 : Multiplicative (ZMod 4)), v) ∈
      ⨆ i : Fin 2, Subgroup.zpowers (gen4 i) :=
    le_iSup (fun i : Fin 2 ↦ Subgroup.zpowers (gen4 i)) 1 ((mem_zpowers_b4_iff _).mpr rfl)
  have hprod : (u, (1 : Multiplicative (ZMod 4))) * (1, v) = (u, v) :=
    Prod.ext (mul_one u) (one_mul v)
  exact hprod ▸ Subgroup.mul_mem _ hu hv

private lemma coe_directFactorProj_zmodFourProd (P : Sylow 2 G4) (p : P) :
    ((directFactorProj zmodFourProdIndep (zmodFourProdSup P) 0 p : Subgroup.zpowers a4) : G4) =
        (p.1.1, 1) ∧
      ((directFactorProj zmodFourProdIndep (zmodFourProdSup P) 1 p : Subgroup.zpowers b4) : G4) =
        (1, p.1.2) := by
  let f : (i : Fin 2) → Subgroup.zpowers (gen4 i) :=
    Fin.cases ⟨(p.1.1, 1), (mem_zpowers_a4_iff _).mpr rfl⟩
      (Fin.cases ⟨(1, p.1.2), (mem_zpowers_b4_iff _).mpr rfl⟩ (fun i ↦ i.elim0))
  have hfp : directProductCyclicEquiv zmodFourProdIndep (zmodFourProdSup P) f = p := by
    apply Subtype.ext
    rw [coe_directProductCyclicEquiv_apply, Fin.prod_univ_two]
    exact Prod.ext (mul_one p.1.1) (one_mul p.1.2)
  have h0 : directFactorProj zmodFourProdIndep (zmodFourProdSup P) 0 p = f 0 := by
    rw [← hfp, directFactorProj_directProductCyclicEquiv]
  have h1 : directFactorProj zmodFourProdIndep (zmodFourProdSup P) 1 p = f 1 := by
    rw [← hfp, directFactorProj_directProductCyclicEquiv]
  rw [h0, h1]
  exact ⟨rfl, rfl⟩

/-- **Connected bi-Cayley subgroup perfect code on $(\mathbb{Z}/4\mathbb{Z})^2$ failing all
direct-factor projections**: for `a = (ofAdd 1, 1)`, `b = (1, ofAdd 1)`, `H = ⟨a ^ 2⟩`,
`R = {b ^ 2}`, and `S = {a, a * b, a * b ^ 2, a * b ^ 3, b, b ^ 3}`, `H_0 ∪ H_1` is a subgroup
perfect code in the connected bi-Cayley graph `biCayleySum R R S` with nontrivial Sylow
`2`-intersection `H ⊓ P = H ≠ ⊥`, yet `H.subgroupOf P` projects onto neither `⟨a⟩` nor `⟨b⟩`. -/
theorem isPerfectCode_and_not_surjective_directFactorProj_zmod_four_prod
    (P : Sylow 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))) :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
    let a : G := (Multiplicative.ofAdd 1, 1)
    let b : G := (1, Multiplicative.ofAdd 1)
    let H : Subgroup G := Subgroup.zpowers (a ^ 2)
    let R : Set G := {b ^ 2}
    let S : Set G := {a, a * b, a * b ^ 2, a * b ^ 3, b, b ^ 3}
    orderOf a = 4 ∧ orderOf b = 4 ∧ (P : Subgroup G) = ⊤ ∧
      R⁻¹ = R ∧ (1 : G) ∉ R ∪ R ∧
      Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set G) ∧
      Subgroup.IsComplement (R ∪ S ∪ {1}) (H : Set G) ∧
      (biCayleySum R R S).Connected ∧
      (biCayleySum R R S).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) ∧
      H ⊓ (P : Subgroup G) = H ∧ H ⊓ (P : Subgroup G) ≠ ⊥ ∧
      ∀ i : Fin 2, ¬ Function.Surjective
        (fun x : ↥(H.subgroupOf P) ↦
          directFactorProj zmodFourProdIndep (zmodFourProdSup P) i x.1) := by
  dsimp only
  let a : G4 := a4
  let b : G4 := b4
  let H : Subgroup G4 := Subgroup.zpowers (a ^ 2)
  let R : Set G4 := {b ^ 2}
  let S : Set G4 := {a, a * b, a * b ^ 2, a * b ^ 3, b, b ^ 3}
  have hord_a : orderOf a = 4 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hord_b : orderOf b = 4 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hP_top : (P : Subgroup G4) = ⊤ := sylow_two_zmod_four_prod_eq_top P
  have hH_mem : ∀ x : G4, x ∈ H ↔ (x.1 = 1 ∨ x.1 = Multiplicative.ofAdd 2) ∧ x.2 = 1 := by
    intro x; rw [Subgroup.mem_zpowers_iff]
    refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rintro ⟨k, rfl⟩
      have ha2 : (a ^ 2) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : (a ^ 2) ^ (m + m) = 1 := by
          rw [show m + m = 2 * m by ring, zpow_mul, ha2, one_zpow]
        rw [hm]; exact ⟨Or.inl rfl, rfl⟩
      · have hm : (a ^ 2) ^ (2 * m + 1) = a ^ 2 := by
          rw [zpow_add, zpow_mul, ha2, one_zpow, one_mul, zpow_one]
        rw [hm]; exact ⟨Or.inr rfl, rfl⟩
    · rcases hx1 with h1 | h2
      · exact ⟨0, Prod.ext h1.symm hx2.symm⟩
      · exact ⟨1, by rw [zpow_one]; exact Prod.ext h2.symm hx2.symm⟩
  have hR_inv : R⁻¹ = R := by
    ext ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    simp only [R, b, b4, Set.mem_inv, Set.mem_singleton_iff]
    fin_cases ua <;> fin_cases va <;> decide
  have h1_not : (1 : G4) ∉ R ∪ R := by
    simp only [R, b, b4, Set.union_self, Set.mem_singleton_iff]; decide
  have hcomp_LS : Subgroup.IsComplement (R ∪ S ∪ {1}) (H : Set G4) := by
    rw [← isLeftTransversalIn_univ_iff_isComplement,
      isLeftTransversalIn_iff_injOn_mul]
    refine ⟨?_, Set.eq_univ_of_forall fun ⟨u, v⟩ ↦ ?_⟩
    · rintro ⟨t₁, h₁⟩ ⟨ht₁, hh₁⟩ ⟨t₂, h₂⟩ ⟨ht₂, hh₂⟩ (hmul : t₁ * h₁ = t₂ * h₂)
      change h₁ ∈ H at hh₁; change h₂ ∈ H at hh₂
      rw [hH_mem] at hh₁ hh₂
      rcases h₁ with ⟨h₁u, h₁v⟩; rcases h₂ with ⟨h₂u, h₂v⟩
      rcases hh₁ with ⟨rfl | rfl, rfl⟩ <;> rcases hh₂ with ⟨rfl | rfl, rfl⟩ <;>
      · simp only [R, S, a, b, a4, b4, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ht₁ ht₂
        rcases ht₁ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
          rcases ht₂ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
          revert hmul <;> decide
    · obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
      have hmem : ∀ t h : G4, t ∈ R ∪ S ∪ {1} → h ∈ H → t * h = (.ofAdd ua, .ofAdd va) →
          ((.ofAdd ua, .ofAdd va) : G4) ∈ (R ∪ S ∪ {1}) * (H : Set G4) :=
        fun t h ht hh hmul ↦ ⟨t, ht, h, hh, hmul⟩
      have h1H : (1 : G4) ∈ H := H.one_mem
      have ha2H : a ^ 2 ∈ H := Subgroup.mem_zpowers (a ^ 2)
      have ht_1 : (1 : G4) ∈ R ∪ S ∪ {1} := Or.inr rfl
      have ht_b2 : b ^ 2 ∈ R ∪ S ∪ {1} := Or.inl (Or.inl rfl)
      have ht_a : a ∈ R ∪ S ∪ {1} := Or.inl (Or.inr (Or.inl rfl))
      have ht_ab : a * b ∈ R ∪ S ∪ {1} := Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      have ht_ab2 : a * b ^ 2 ∈ R ∪ S ∪ {1} := Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have ht_ab3 : a * b ^ 3 ∈ R ∪ S ∪ {1} :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have ht_b : b ∈ R ∪ S ∪ {1} :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have ht_b3 : b ^ 3 ∈ R ∪ S ∪ {1} :=
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      fin_cases ua <;> fin_cases va
      exacts [hmem 1 1 ht_1 h1H (by decide), hmem b 1 ht_b h1H (by decide),
        hmem (b ^ 2) 1 ht_b2 h1H (by decide), hmem (b ^ 3) 1 ht_b3 h1H (by decide),
        hmem a 1 ht_a h1H (by decide), hmem (a * b) 1 ht_ab h1H (by decide),
        hmem (a * b ^ 2) 1 ht_ab2 h1H (by decide), hmem (a * b ^ 3) 1 ht_ab3 h1H (by decide),
        hmem 1 (a ^ 2) ht_1 ha2H (by decide), hmem b (a ^ 2) ht_b ha2H (by decide),
        hmem (b ^ 2) (a ^ 2) ht_b2 ha2H (by decide), hmem (b ^ 3) (a ^ 2) ht_b3 ha2H (by decide),
        hmem a (a ^ 2) ht_a ha2H (by decide), hmem (a * b) (a ^ 2) ht_ab ha2H (by decide),
        hmem (a * b ^ 2) (a ^ 2) ht_ab2 ha2H (by decide),
        hmem (a * b ^ 3) (a ^ 2) ht_ab3 ha2H (by decide)]
  have hinv_RS : (R ∪ S ∪ {1})⁻¹ = R ∪ S⁻¹ ∪ {1} := by
    rw [Set.union_inv, Set.union_inv, hR_inv, Set.inv_singleton, inv_one]
  have hcomp_RS : Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set G4) :=
    hinv_RS ▸ Subgroup.isComplement_inv_left.mpr
      (Subgroup.isComplement_comm_of_normal.mp hcomp_LS)
  have hperf : (biCayleySum R R S).IsPerfectCode (biCayleyCode (H : Set G4) (H : Set G4)) := by
    rw [isPerfectCode_biCayley_diag_iff hR_inv hR_inv h1_not H]
    refine ⟨?_, ?_, ?_, hcomp_RS, hcomp_LS⟩
    · simp only [S, a, b, a4, b4, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · refine Set.disjoint_left.mpr fun x hxR hxS ↦ ?_
      rw [Set.mem_singleton_iff.mp hxR] at hxS
      simp only [S, a, b, a4, b4, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      revert hxS; decide
    · refine Set.disjoint_left.mpr fun x hxR hxS ↦ ?_
      rw [Set.mem_singleton_iff.mp hxR] at hxS
      simp only [S, a, b, a4, b4, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      revert hxS; decide
  have hconn : (biCayleySum R R S).Connected := by
    have hstep_b : ∀ x : G4,
        (biCayleySum R R S).Reachable (Sum.inl x) (Sum.inl (b * x)) := fun x ↦ by
      have h1 : (biCayleySum R R S).Adj (Sum.inl x) (Sum.inr (a * b * x)) := by
        rw [biCayleySum_adj_inl_inr, mul_inv_cancel_right]; exact Or.inr (Or.inl rfl)
      have h2 : (biCayleySum R R S).Adj (Sum.inr (a * b * x)) (Sum.inl (b * x)) := by
        rw [biCayleySum_adj_inr_inl]
        have heq : a * b * x * (b * x)⁻¹ = a := by
          rw [mul_inv_rev, mul_assoc a b x, mul_assoc a (b * x), ← mul_inv_rev,
            mul_inv_cancel, mul_one]
        rw [heq]; exact Or.inl rfl
      exact h1.reachable.trans h2.reachable
    have hstep_a : ∀ x : G4,
        (biCayleySum R R S).Reachable (Sum.inl x) (Sum.inl (a * x)) := fun x ↦ by
      have h1 : (biCayleySum R R S).Adj (Sum.inl x) (Sum.inr (a * b * x)) := by
        rw [biCayleySum_adj_inl_inr, mul_inv_cancel_right]; exact Or.inr (Or.inl rfl)
      have h2 : (biCayleySum R R S).Adj (Sum.inr (a * b * x)) (Sum.inl (a * x)) := by
        rw [biCayleySum_adj_inr_inl]
        have heq : a * b * x * (a * x)⁻¹ = b := by rw [mul_comm a b]; group
        rw [heq]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      exact h1.reachable.trans h2.reachable
    have hpow_a : ∀ m : ℕ, ∀ x : G4,
        (biCayleySum R R S).Reachable (Sum.inl x) (Sum.inl (a ^ m * x)) := by
      intro m; induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [pow_succ', mul_assoc]; exact (ih x).trans (hstep_a _)
    have hpow_b : ∀ n : ℕ, (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inl (b ^ n)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ']; exact ih.trans (hstep_b _)
    have hreach_inl : ∀ g : G4, (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inl g) := by
      rintro ⟨u, v⟩
      obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
      have huv : ∃ m n : ℕ, a ^ m * b ^ n = (.ofAdd ua, .ofAdd va) := by
        fin_cases ua <;> fin_cases va
        exacts [⟨0, 0, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, ⟨0, 3, by decide⟩,
          ⟨1, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩,
          ⟨2, 0, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 2, by decide⟩, ⟨2, 3, by decide⟩,
          ⟨3, 0, by decide⟩, ⟨3, 1, by decide⟩, ⟨3, 2, by decide⟩, ⟨3, 3, by decide⟩]
      obtain ⟨m, n, hmn⟩ := huv
      exact hmn ▸ (hpow_b n).trans (hpow_a m (b ^ n))
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 1, ?_⟩
    rintro (g | g)
    · exact hreach_inl g
    · refine (hreach_inl (a⁻¹ * g)).trans (Adj.reachable ?_)
      rw [biCayleySum_adj_inl_inr, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      exact Or.inl rfl
  have hHP_eq : H ⊓ (P : Subgroup G4) = H := by rw [hP_top, inf_top_eq]
  have hHP_ne : H ⊓ (P : Subgroup G4) ≠ ⊥ := by
    rw [hHP_eq]
    intro hbot
    have hmem : a ^ 2 ∈ (⊥ : Subgroup G4) := hbot ▸ Subgroup.mem_zpowers (a ^ 2)
    rw [Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hnot_surj : ∀ i : Fin 2, ¬ Function.Surjective
      (fun x : ↥(H.subgroupOf P) ↦
        directFactorProj zmodFourProdIndep (zmodFourProdSup P) i x.1) := by
    intro i hsurj
    fin_cases i
    · obtain ⟨x, hx⟩ := hsurj ⟨a4, Subgroup.mem_zpowers a4⟩
      have hval : ((directFactorProj zmodFourProdIndep (zmodFourProdSup P) 0 x.1 :
          Subgroup.zpowers a4) : G4) = a4 := congrArg Subtype.val hx
      rw [(coe_directFactorProj_zmodFourProd P x.1).1] at hval
      have hxH : (x.1 : G4) ∈ H := x.2
      obtain ⟨hx1, _⟩ := (hH_mem x.1).mp hxH
      have hf := congrArg Prod.fst hval
      rcases hx1 with heq | heq <;> (rw [heq] at hf; revert hf; decide)
    · obtain ⟨x, hx⟩ := hsurj ⟨b4, Subgroup.mem_zpowers b4⟩
      have hval : ((directFactorProj zmodFourProdIndep (zmodFourProdSup P) 1 x.1 :
          Subgroup.zpowers b4) : G4) = b4 := congrArg Subtype.val hx
      rw [(coe_directFactorProj_zmodFourProd P x.1).2] at hval
      have hxH : (x.1 : G4) ∈ H := x.2
      obtain ⟨_, hx2⟩ := (hH_mem x.1).mp hxH
      have hs := congrArg Prod.snd hval
      rw [hx2] at hs; revert hs; decide
  exact ⟨hord_a, hord_b, hP_top, hR_inv, h1_not, hcomp_RS, hcomp_LS, hconn, hperf,
    hHP_eq, hHP_ne, hnot_surj⟩

/-! ### 3. Empty-Cross-Set Projection Necessity and Non-Sufficiency Benchmark -/

/-- **Necessary direct-factor projection condition for empty-cross-set abelian bi-Cayley subgroup
perfect codes**: if the Sylow `2`-subgroup `P` of a finite abelian group `G` decomposes as the
internal direct product of cyclic subgroups `⟨a i⟩` of orders `2 ^ m i` and `H_0 ∪ K_1` is a
perfect code in `biCayleySum R L ∅` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`), then each of `H ⊓ P` and
`K ⊓ P` is either trivial (`⊥`) or projects surjectively onto at least one direct factor `⟨a i⟩`. -/
theorem eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_biCayley_empty
    {G : Type*} [CommGroup G] [Finite G] {P : Sylow 2 G} {ι : Type*} [Fintype ι]
    {a : ι → G} {m : ι → ℕ}
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (ha : ∀ i, orderOf (a i) = 2 ^ m i)
    {R L : Set G} (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    {H K : Subgroup G}
    (hperf : (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    (H ⊓ (P : Subgroup G) = ⊥ ∨
      ∃ i : ι, Function.Surjective
        (fun x : ↥(H.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.1)) ∧
    (K ⊓ (P : Subgroup G) = ⊥ ∨
      ∃ i : ι, Function.Surjective
        (fun x : ↥(K.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.1)) := by
  rw [biCayleySum_empty, isPerfectCode_sum_iff, preimage_inl_biCayleyCode,
    preimage_inr_biCayleyCode] at hperf
  exact ⟨eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_leftCayley
      h_indep h_sup ha hR (fun h ↦ hRL (Set.mem_union_left _ h)) hperf.1,
    eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_leftCayley
      h_indep h_sup ha hL (fun h ↦ hRL (Set.mem_union_right _ h)) hperf.2⟩

private lemma mem_closure_a4_b4_sq_iff (x : G4) :
    x ∈ Subgroup.closure {a4, b4 ^ 2} ↔ x.2 = 1 ∨ x.2 = Multiplicative.ofAdd 2 := by
  let M : Subgroup G4 :=
    { carrier := {g : G4 | g.2 = 1 ∨ g.2 = Multiplicative.ofAdd 2}
      mul_mem' := fun {u v} hu hv ↦ by
        change (u * v).2 = 1 ∨ (u * v).2 = Multiplicative.ofAdd 2; rw [Prod.snd_mul]
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := fun {u} hu ↦ by
        change u⁻¹.2 = 1 ∨ u⁻¹.2 = Multiplicative.ofAdd 2; rw [Prod.snd_inv]
        rcases hu with hu | hu <;> rw [hu] <;> decide }
  have h_eq : Subgroup.closure {a4, b4 ^ 2} = M := by
    refine le_antisymm ((Subgroup.closure_le M).mpr ?_) fun ⟨u, v⟩ hv ↦ ?_
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    · change v = 1 ∨ v = Multiplicative.ofAdd 2 at hv
      have hu_mem : (u, (1 : Multiplicative (ZMod 4))) ∈ Subgroup.closure {a4, b4 ^ 2} := by
        obtain ⟨k, hk⟩ := (mem_zpowers_a4_iff (u, 1)).mpr rfl
        rw [← hk]
        exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert a4 _)) k
      have hv_mem : ((1 : Multiplicative (ZMod 4)), v) ∈ Subgroup.closure {a4, b4 ^ 2} := by
        rcases hv with rfl | rfl
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have hprod : (u, (1 : Multiplicative (ZMod 4))) * (1, v) = (u, v) :=
        Prod.ext (mul_one u) (one_mul v)
      exact hprod ▸ Subgroup.mul_mem _ hu_mem hv_mem
  rw [h_eq]; rfl

/-- **Non-sufficiency of the projection condition at `S = ∅` on $(\mathbb{Z}/4\mathbb{Z})^2$**:
for `H = Subgroup.closure {a, b ^ 2}` in `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`,
`H.subgroupOf P` projects surjectively onto `⟨a⟩`, yet `b ^ 2 ∈ H` has `(b * h) ^ 2 ≠ 1` for all
`h ∈ H`, so `NormalSquareProperty H H ∅` fails and `H_0 ∪ H_1` is not a perfect code in any
empty-cross-set bi-Cayley graph `biCayleySum R L ∅`. -/
theorem surjective_directFactorProj_and_not_isPerfectCode_biCayley_empty_zmod_four_prod
    (P : Sylow 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))) :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
    let a : G := (Multiplicative.ofAdd 1, 1)
    let b : G := (1, Multiplicative.ofAdd 1)
    let H : Subgroup G := Subgroup.closure {a, b ^ 2}
    Function.Surjective
        (fun x : ↥(H.subgroupOf P) ↦
          directFactorProj zmodFourProdIndep (zmodFourProdSup P) 0 x.1) ∧
      b ^ 2 ∈ H ∧ (∀ h ∈ H, (b * h) ^ 2 ≠ 1) ∧
      ¬ NormalSquareProperty H H ∅ ∧
      ¬ ∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) := by
  dsimp only
  let H : Subgroup G4 := Subgroup.closure {a4, b4 ^ 2}
  have hP_top : (P : Subgroup G4) = ⊤ := sylow_two_zmod_four_prod_eq_top P
  have hsurj : Function.Surjective
      (fun x : ↥(H.subgroupOf P) ↦
        directFactorProj zmodFourProdIndep (zmodFourProdSup P) 0 x.1) := by
    intro ⟨g, hg⟩
    have hg2 : g.2 = 1 := (mem_zpowers_a4_iff g).mp hg
    have hgH : g ∈ H := (mem_closure_a4_b4_sq_iff g).mpr (Or.inl hg2)
    have hgP : g ∈ (P : Subgroup G4) := hP_top ▸ Subgroup.mem_top g
    refine ⟨⟨⟨g, hgP⟩, hgH⟩, Subtype.ext ?_⟩
    rw [(coe_directFactorProj_zmodFourProd P ⟨g, hgP⟩).1]
    exact Prod.ext rfl hg2.symm
  have hb2_mem : b4 ^ 2 ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hbh_ne : ∀ h ∈ H, (b4 * h) ^ 2 ≠ 1 := by
    intro h hh hsq
    have hv := (mem_closure_a4_b4_sq_iff h).mp hh
    have hs : (b4.2 * h.2) ^ 2 = 1 := congrArg Prod.snd hsq
    rcases hv with heq | heq <;> (rw [heq] at hs; revert hs; decide)
  have hnot_sq : ¬ NormalSquareProperty H H ∅ := by
    rw [normalSquareProperty_iff]
    rintro ⟨hsqH, -⟩
    obtain ⟨h, hh, hbh⟩ := hsqH b4 (by simp) hb2_mem
    exact hbh_ne h hh hbh
  have hnot_empty : ¬ ∃ R L : Set G4, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G4) ∉ R ∪ L ∧
      (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G4) (H : Set G4)) := by
    rintro ⟨R, L, hR, hL, hRL, hperf⟩
    exact hnot_sq (NormalSquareProperty.of_isPerfectCode_biCayley hR hL hRL hperf)
  exact ⟨hsurj, hb2_mem, hbh_ne, hnot_sq, hnot_empty⟩

/-- **Nonempty-cross-set perfect code on $(\mathbb{Z}/4\mathbb{Z})^2$ for `H = ⟨a, b ^ 2⟩`**
(showing that `H` *is* a subgroup perfect code in `biCayleySum ∅ ∅ {b}`): for
`H = Subgroup.closure {a, b ^ 2}` in `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`,
`(biCayleySum ∅ ∅ {b}).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G))` holds, hence
`IsBiCayleyPerfectCode (H : Set G) (H : Set G)`. -/
theorem isPerfectCode_biCayley_closure_zmod_four_prod :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
    let a : G := (Multiplicative.ofAdd 1, 1)
    let b : G := (1, Multiplicative.ofAdd 1)
    let H : Subgroup G := Subgroup.closure {a, b ^ 2}
    (biCayleySum (∅ : Set G) ∅ {b}).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) ∧
      IsBiCayleyPerfectCode (H : Set G) (H : Set G) := by
  dsimp only
  let H : Subgroup G4 := Subgroup.closure {a4, b4 ^ 2}
  have hRL : (1 : G4) ∉ (∅ : Set G4) ∪ ∅ := by simp
  have hcomp_LS : Subgroup.IsComplement ((∅ : Set G4) ∪ {b4} ∪ {1}) (H : Set G4) := by
    rw [← isLeftTransversalIn_univ_iff_isComplement,
      isLeftTransversalIn_iff_injOn_mul]
    refine ⟨?_, Set.eq_univ_of_forall fun ⟨u, v⟩ ↦ ?_⟩
    · rintro ⟨t₁, h₁⟩ ⟨ht₁, hh₁⟩ ⟨t₂, h₂⟩ ⟨ht₂, hh₂⟩ (hmul : t₁ * h₁ = t₂ * h₂)
      change h₁ ∈ H at hh₁; change h₂ ∈ H at hh₂
      rw [mem_closure_a4_b4_sq_iff] at hh₁ hh₂
      simp only [Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff, false_or] at ht₁ ht₂
      have hs : t₁.2 * h₁.2 = t₂.2 * h₂.2 := congrArg Prod.snd hmul
      have ht_eq : t₁ = t₂ := by
        rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
          rcases hh₁ with heq₁ | heq₁ <;> rcases hh₂ with heq₂ | heq₂ <;>
          first | rfl | (exfalso; rw [heq₁, heq₂] at hs; revert hs; decide)
      subst ht_eq
      exact Prod.ext rfl (mul_left_cancel hmul)
    · obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
      have ht_1 : (1 : G4) ∈ (∅ : Set G4) ∪ {b4} ∪ {1} := Or.inr rfl
      have ht_b : b4 ∈ (∅ : Set G4) ∪ {b4} ∪ {1} := Or.inl (Or.inr rfl)
      fin_cases va
      · exact ⟨1, ht_1, (u, 1), (mem_closure_a4_b4_sq_iff _).mpr (Or.inl rfl), one_mul _⟩
      · refine ⟨b4, ht_b, (u, 1), (mem_closure_a4_b4_sq_iff _).mpr (Or.inl rfl), ?_⟩
        exact Prod.ext (one_mul u) (mul_one _)
      · exact ⟨1, ht_1, (u, .ofAdd 2), (mem_closure_a4_b4_sq_iff _).mpr (Or.inr rfl), one_mul _⟩
      · refine ⟨b4, ht_b, (u, .ofAdd 2), (mem_closure_a4_b4_sq_iff _).mpr (Or.inr rfl), ?_⟩
        exact Prod.ext (one_mul u)
          (by change b4.2 * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 3; decide)
  have hinv_eq : ((∅ : Set G4) ∪ {b4} ∪ {1})⁻¹ = (∅ : Set G4) ∪ ({b4} : Set G4)⁻¹ ∪ {1} := by
    ext x; simp
  have hperf : (biCayleySum (∅ : Set G4) ∅ {b4}).IsPerfectCode
      (biCayleyCode (H : Set G4) (H : Set G4)) := by
    rw [isPerfectCode_biCayley_diag_iff Set.inv_empty Set.inv_empty hRL H]
    exact ⟨by simp only [b4, Set.mem_singleton_iff]; decide, by simp, by simp,
      hinv_eq ▸ Subgroup.isComplement_inv_left.mpr
        (Subgroup.isComplement_comm_of_normal.mp hcomp_LS),
      hcomp_LS⟩
  exact ⟨hperf, (isBiCayleyPerfectCode_iff _ _).mpr
    ⟨∅, ∅, {b4}, Set.inv_empty, Set.inv_empty, hRL, hperf⟩⟩

end ZModFourProd

/-! ### 4. Cyclic Sylow-$2$-Intersection Characterization and Cyclic Group Corollary -/

section CyclicSylowIntersection

/-- **Characterization of empty-cross-set abelian bi-Cayley subgroup perfect codes with cyclic
Sylow `2`-intersections**: if the Sylow `2`-subgroup `P` of a finite abelian group `G` decomposes
as the internal direct product of nontrivial cyclic `2`-groups `⟨a i⟩` of orders `2 ^ m i`
(`0 < m i`), and `H ⊓ P` and `K ⊓ P` are cyclic, then `H_0 ∪ K_1` is a perfect code in some
`biCayleySum R L ∅` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`) if and only if each of `H ⊓ P` and `K ⊓ P`
is either trivial (`⊥`) or projects surjectively onto at least one direct factor `⟨a i⟩`. -/
theorem exists_isPerfectCode_biCayley_empty_iff_of_isCyclic_inf_sylow
    {G : Type*} [CommGroup G] [Finite G] {P : Sylow 2 G} {ι : Type*} [Fintype ι]
    {a : ι → G} {m : ι → ℕ}
    (h_indep : iSupIndep (fun i ↦ Subgroup.zpowers (a i)))
    (h_sup : (⨆ i, Subgroup.zpowers (a i)) = (P : Subgroup G))
    (ha : ∀ i, orderOf (a i) = 2 ^ m i) (hm : ∀ i, 0 < m i)
    {H K : Subgroup G}
    (hH : IsCyclic ↥(H ⊓ (P : Subgroup G))) (hK : IsCyclic ↥(K ⊓ (P : Subgroup G))) :
    (∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
      (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) ↔
    (H ⊓ (P : Subgroup G) = ⊥ ∨
      ∃ i : ι, Function.Surjective
        (fun x : ↥(H.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.1)) ∧
    (K ⊓ (P : Subgroup G) = ⊥ ∨
      ∃ i : ι, Function.Surjective
        (fun x : ↥(K.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.1)) := by
  have hH_cyc : IsCyclic ↥(H.subgroupOf P) := (isCyclic_subgroupOf_iff_inf H P).mpr hH
  have hK_cyc : IsCyclic ↥(K.subgroupOf P) := (isCyclic_subgroupOf_iff_inf K P).mpr hK
  have hsplit :
      (∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) ↔
      (∃ R : Set G, R⁻¹ = R ∧ (1 : G) ∉ R ∧ (leftCayley R).IsPerfectCode (H : Set G)) ∧
        (∃ L : Set G, L⁻¹ = L ∧ (1 : G) ∉ L ∧ (leftCayley L).IsPerfectCode (K : Set G)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨R, L, hR, hL, hRL, hperf⟩
      rw [biCayleySum_empty, isPerfectCode_sum_iff, preimage_inl_biCayleyCode,
        preimage_inr_biCayleyCode] at hperf
      exact ⟨⟨R, hR, fun h ↦ hRL (Set.mem_union_left _ h), hperf.1⟩,
        ⟨L, hL, fun h ↦ hRL (Set.mem_union_right _ h), hperf.2⟩⟩
    · rintro ⟨⟨R, hR, h1R, hpH⟩, ⟨L, hL, h1L, hpK⟩⟩
      refine ⟨R, L, hR, hL, fun h ↦ h.elim h1R h1L, ?_⟩
      rw [biCayleySum_empty, isPerfectCode_sum_iff, preimage_inl_biCayleyCode,
        preimage_inr_biCayleyCode]
      exact ⟨hpH, hpK⟩
  rw [hsplit,
    @exists_isPerfectCode_leftCayley_iff_of_isCyclic_inf_sylow _ _ _ _ _ _ _ _
      h_indep h_sup ha hm H hH_cyc,
    @exists_isPerfectCode_leftCayley_iff_of_isCyclic_inf_sylow _ _ _ _ _ _ _ _
      h_indep h_sup ha hm K hK_cyc]

/-- **Characterization of empty-cross-set bi-Cayley subgroup perfect codes over finite cyclic
groups**: for subgroups `H, K ≤ G` of a finite cyclic group `G`, `H_0 ∪ K_1` is a perfect code in
some `biCayleySum R L ∅` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`) if and only if either `Nat.card H` or
`H.index` is odd, and either `Nat.card K` or `K.index` is odd. -/
theorem exists_isPerfectCode_biCayley_empty_cyclic_iff {G : Type*} [CommGroup G] [Finite G]
    [IsCyclic G] (H K : Subgroup G) :
    (∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
      (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) ↔
    (Odd (Nat.card H) ∨ Odd H.index) ∧ (Odd (Nat.card K) ∨ Odd K.index) := by
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  rw [← inf_sylow_two_eq_bot_iff_odd_card P H,
    ← sylow_two_le_iff_odd_index P H,
    ← inf_sylow_two_eq_bot_iff_odd_card P K,
    ← sylow_two_le_iff_odd_index P K]
  by_cases hP_bot : (P : Subgroup G) = ⊥
  · have hH_odd : Odd (Nat.card H) :=
      (inf_sylow_two_eq_bot_iff_odd_card P H).mp (by rw [hP_bot, inf_bot_eq])
    have hK_odd : Odd (Nat.card K) :=
      (inf_sylow_two_eq_bot_iff_odd_card P K).mp (by rw [hP_bot, inf_bot_eq])
    refine ⟨fun _ ↦ ⟨Or.inl (by rw [hP_bot, inf_bot_eq]), Or.inl (by rw [hP_bot, inf_bot_eq])⟩,
      fun _ ↦ exists_isPerfectCode_biCayley_empty_of_odd_card_or_index
        (Or.inl hH_odd) (Or.inl hK_odd)⟩
  · obtain ⟨g₀, hg₀_eq⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (P : Subgroup G)).mp
      inferInstance
    have hg₀_P : g₀ ∈ (P : Subgroup G) := hg₀_eq ▸ Subgroup.mem_zpowers g₀
    obtain ⟨r, hr⟩ := P.isPGroup ⟨g₀, hg₀_P⟩
    have hg₀_pow : g₀ ^ (2 ^ r) = 1 := congrArg Subtype.val hr
    obtain ⟨m₀, _, hm₀_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr hg₀_pow)
    have hm₀_pos : 0 < m₀ := by
      by_contra! hm0
      rw [Nat.le_zero.mp hm0, pow_zero, orderOf_eq_one_iff] at hm₀_eq
      rw [hm₀_eq, Subgroup.zpowers_one_eq_bot] at hg₀_eq
      exact hP_bot hg₀_eq.symm
    have h_indep : iSupIndep (fun _ : Fin 1 ↦ Subgroup.zpowers g₀) := by
      rw [iSupIndep_def]
      intro i
      have hrest : (⨆ j ≠ i, Subgroup.zpowers g₀) = ⊥ :=
        eq_bot_iff.mpr (iSup₂_le fun j hji ↦ absurd (Subsingleton.elim j i) hji)
      rw [hrest]; exact disjoint_bot_right
    have h_sup : (⨆ _ : Fin 1, Subgroup.zpowers g₀) = (P : Subgroup G) := by
      rw [ciSup_const, hg₀_eq]
    have ha : ∀ _ : Fin 1, orderOf g₀ = 2 ^ m₀ := fun _ ↦ hm₀_eq
    have hm : ∀ _ : Fin 1, 0 < m₀ := fun _ ↦ hm₀_pos
    have hproj_coe : ∀ p : P, ((directFactorProj h_indep h_sup 0 p : Subgroup.zpowers g₀) : G) =
        (p : G) := fun p ↦ by
      have hprod := prod_coe_directFactorProj h_indep h_sup p
      simpa only [Fin.prod_univ_one] using hprod
    have hsurj_iff : ∀ N : Subgroup G,
        (∃ i : Fin 1, Function.Surjective
          (fun x : ↥(N.subgroupOf P) ↦ directFactorProj h_indep h_sup i x.1)) ↔
          (P : Subgroup G) ≤ N := fun N ↦ by
      refine ⟨fun ⟨i, hsurj⟩ x hxP ↦ ?_, fun hPN ↦ ⟨0, fun ⟨z, hz⟩ ↦ ?_⟩⟩
      · obtain ⟨y, hy⟩ := hsurj ⟨x, hg₀_eq.symm ▸ hxP⟩
        have hy0 : directFactorProj h_indep h_sup 0 y.1 = ⟨x, hg₀_eq.symm ▸ hxP⟩ := by
          rwa [Subsingleton.elim i 0] at hy
        have hval : ((directFactorProj h_indep h_sup 0 y.1 : Subgroup.zpowers g₀) : G) = x :=
          congrArg Subtype.val hy0
        rw [hproj_coe y.1] at hval
        exact hval ▸ y.2
      · have hzP : z ∈ (P : Subgroup G) := hg₀_eq ▸ hz
        refine ⟨⟨⟨z, hzP⟩, hPN hzP⟩, Subtype.ext ?_⟩
        exact hproj_coe ⟨z, hzP⟩
    rw [exists_isPerfectCode_biCayley_empty_iff_of_isCyclic_inf_sylow h_indep h_sup ha hm
        inferInstance inferInstance,
      hsurj_iff H, hsurj_iff K]

end CyclicSylowIntersection

end Papers.arxiv_2610_16235
