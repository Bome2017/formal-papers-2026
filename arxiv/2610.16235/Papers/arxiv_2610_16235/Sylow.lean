module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Nasrin Soltankhah,
and Mohsen Ghasemi, "Subgroup Perfect Codes in Bi-Cayley Graphs", arXiv:2610.16235 (v1),
https://arxiv.org/abs/2610.16235. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import Papers.arxiv_2610_16235.NormalSubgroups

import PaperLib.GroupTheory.Coset.Transversal
import PaperLib.GroupTheory.Finite.Hall.Solvable

/-!
# Hall $2'$-Subgroups and Sylow $2$-Subgroup Reduction for Abelian Bi-Cayley Perfect Codes

Internal direct-product decompositions of subgroups of finite abelian groups via Sylow
$2$-subgroups and Hall $2'$-subgroups, repaired coset-intersection laws, Sylow $2$-subgroup
restriction and lifting characterizations for subgroup perfect codes in bi-Cayley graphs,
concrete connected benchmarks and counterexamples, and nested-subgroup rigidity under nonempty
cross-connection sets.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2610_16235`.

- **Hall $2'$-subgroups and subgroup direct-product decomposition**:
  `coe_sylow_two_eq_piCore`, `isHallPiSubgroup_two_compl_iff`,
  `mem_piCore_two_compl_iff_odd_orderOf`,
  `odd_card_of_isHallPiSubgroup_two_compl`,
  `disjoint_and_sup_eq_of_sylow_two_and_hall_two_compl`,
  `infSylowProdInfHallEquiv`, `coe_infSylowProdInfHallEquiv_apply`,
  `card_eq_mul_inf_sylow_two_hall_two_compl`,
  `card_eq_iff_card_inf_sylow_two_and_hall_two_compl`.
- **Repaired Sylow coset-intersection law and counterexample**:
  `isLeftTransversalIn_inter_sylow_mul`,
  `inter_sylow_mul_eq`,
  `isLeftTransversalIn_inter_sylow_of_mul_inf_eq`,
  `not_subset_mul_inter_sylow_of_isPerfectCode_biCayley_zmod_four_prod_three`.
- **Cross-covered set criterion and Sylow $2$-subgroup necessity**:
  `isBiCayleyPerfectCode_normal_iff_exists_crossSet`,
  `isBiCayleyPerfectCode_subgroupOf_sylow`.
- **Order-$60$ connected Sylow benchmark and disconnectedness on $\mathbb{Z}_4 \times \mathbb{Z}_3
  \times \mathbb{Z}_5$**:
  `isPerfectCode_and_connected_biCayley_sylow_fig`,
  `eq_empty_and_not_connected_biCayley_zmod_four_three_five`.
- **Sylow $2$-subgroup equivalence repairs, counterexamples, and nested rigidity**:
  `not_isBiCayleyPerfectCode_of_sylow_le_zmod_twelve`,
  `not_isBiCayleyPerfectCode_of_connected_sylow_le`,
  `isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq`,
  `isBiCayleyPerfectCode_iff_sylow_of_le_of_inf_hall_eq`,
  `isBiCayleyPerfectCode_abelian_iff_sylow`,
  `eq_of_le_of_isPerfectCode_biCayley_normal_of_inv_eq_self`,
  `eq_of_le_of_isPerfectCode_biCayley_of_inv_eq_self`,
  `eq_of_le_of_isPerfectCode_biCayley_of_nonempty`.

## Source correspondence

Formalizes the Sylow $2$-subgroup portion of Subsection 3.1 (`\label{Abeli}`, lines 287–391) of
`arXiv:2610.16235v1`
(`subgroupPerfectCodesBi-CayleyGraphs.tex`):
- Claim 3.9 (`\label{P-Sylow-Intersection}`, lines 289–293):
  `disjoint_and_sup_eq_of_sylow_two_and_hall_two_compl`,
  `infSylowProdInfHallEquiv`,
  `card_eq_mul_inf_sylow_two_hall_two_compl`.
- Claim 3.10 (unlabelled, lines 294–301):
  `not_subset_mul_inter_sylow_of_isPerfectCode_biCayley_zmod_four_prod_three`,
  `isLeftTransversalIn_inter_sylow_mul`,
  `inter_sylow_mul_eq`,
  `isLeftTransversalIn_inter_sylow_of_mul_inf_eq`.
- Lemma 3.11 (`\label{SylowLem}`, lines 302–314):
  `isBiCayleyPerfectCode_subgroupOf_sylow`.
- Example 3.12 and Figure 2 (`\label{SylowFig}`, lines 316–361):
  `isPerfectCode_and_connected_biCayley_sylow_fig`,
  `eq_empty_and_not_connected_biCayley_zmod_four_three_five`.
- Theorem 3.13 (`\label{EquSyl}`, lines 363–380):
  `not_isBiCayleyPerfectCode_of_sylow_le_zmod_twelve`,
  `not_isBiCayleyPerfectCode_of_connected_sylow_le`,
  `isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq`,
  `isBiCayleyPerfectCode_iff_sylow_of_le_of_inf_hall_eq`,
  `isBiCayleyPerfectCode_abelian_iff_sylow`.
- Proposition 3.14 (unlabelled, lines 382–391):
  `eq_of_le_of_isPerfectCode_biCayley_normal_of_inv_eq_self`,
  `eq_of_le_of_isPerfectCode_biCayley_of_inv_eq_self`,
  `eq_of_le_of_isPerfectCode_biCayley_of_nonempty`.

## Formalization Notes

1. **Claim 3.10 (unlabelled, lines 294–301 of `arXiv:2610.16235v1`)**: The inclusion
   $P \cap (S * H) \subseteq (S \cap P) * (H \cap P)$ does not hold in general when $H$ has a
   nontrivial Hall $2'$-component: writing $s = s_p s_q \in S$ and $h = h_p h_q \in H$ with
   $s_q h_q = 1$ yields $s h_q = s_p \in P$, which lies in $(S \cdot (H \cap Q)) \cap P$ rather
   than $S \cap P$. A counterexample in a connected bi-Cayley graph over
   $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$ admitting $H_0 \cup H_1$ as a
   subgroup perfect code is given in
   `not_subset_mul_inter_sylow_of_isPerfectCode_biCayley_zmod_four_prod_three`, and the
   exact identity $P \cap (S * H) = ((S \cdot (H \cap Q)) \cap P) * (H \cap P)$ is proved in
   `isLeftTransversalIn_inter_sylow_mul` (Note: Lemma 3.11 itself holds unconditionally;
   see `isBiCayleyPerfectCode_subgroupOf_sylow`).
2. **Theorem 3.13 (`\label{EquSyl}`, lines 363–380 of `arXiv:2610.16235v1`)**: Under $H \le K$
   alone, sufficiency fails when $H \cap Q < K \cap Q$: in $\mathbb{Z}/12\mathbb{Z}$ with
   $P = \langle 3 \rangle$, $H = \langle 6 \rangle$, and $K = \langle 2 \rangle$ (and likewise in
   $(\mathbb{Z}/8\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$ with a connected bi-Cayley witness
   on $P$), $(H \cap P)_0 \cup (K \cap P)_1$ is a subgroup perfect code of $P$, yet $|H| \ne |K|$
   forces $S = \emptyset$ over $G$, where $H_0 \cup K_1$ admits no perfect code; see
   `not_isBiCayleyPerfectCode_of_sylow_le_zmod_twelve` and
   `not_isBiCayleyPerfectCode_of_connected_sylow_le`. Requiring $|H \cap Q| =
   |K \cap Q|$ (equivalently $K \cap Q \le H$ when $H \le K$) restores the equivalence
   (`isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq`,
   `isBiCayleyPerfectCode_iff_sylow_of_le_of_inf_hall_eq`), and the unconditional
   criterion for arbitrary $H, K \le G$ is proved in
   `isBiCayleyPerfectCode_abelian_iff_sylow`.
-/

public section

open scoped Pointwise

/-! ### 1. Hall $2'$-Subgroups and Direct-Product Decomposition of Subgroups -/

namespace Papers.arxiv_2610_16235

open SimpleGraph

section HallTwoCompl

variable {G : Type*} [CommGroup G] [Finite G]

/-- In a finite abelian group `G`, the underlying subgroup of any Sylow `2`-subgroup `P` equals the
`{2}`-core `Subgroup.piCore {2} G`. -/
theorem coe_sylow_two_eq_piCore (P : Sylow 2 G) :
    (P : Subgroup G) = Subgroup.piCore ({2} : Set ℕ) G := by
  have hhall : (P : Subgroup G).IsHallPiSubgroup ({2} : Set ℕ) :=
    Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩
  exact Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp hhall

/-- In a finite abelian group `G`, a subgroup `Q ≤ G` is a Hall `2'`-subgroup
(`Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ`) if and only if `Q = Subgroup.piCore ({2} : Set ℕ)ᶜ G`. -/
theorem isHallPiSubgroup_two_compl_iff {Q : Subgroup G} :
    Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ ↔ Q = Subgroup.piCore ({2} : Set ℕ)ᶜ G :=
  Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent

/-- An element `g` of a finite abelian group `G` belongs to the canonical Hall `2'`-subgroup
`Subgroup.piCore ({2} : Set ℕ)ᶜ G` if and only if `orderOf g` is odd. -/
theorem mem_piCore_two_compl_iff_odd_orderOf {g : G} :
    g ∈ Subgroup.piCore ({2} : Set ℕ)ᶜ G ↔ Odd (orderOf g) := by
  rw [Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent, isPiGroup_iff_prime_dvd_card,
    Nat.card_zpowers, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  refine ⟨fun h hdvd ↦ h 2 Nat.prime_two hdvd (Set.mem_singleton 2),
    fun hnot2 p hp hdvd hp2 ↦ hnot2 ((Set.mem_singleton_iff.mp hp2) ▸ hdvd)⟩

/-- Every Hall `2'`-subgroup `Q` of a finite abelian group `G` has odd cardinality. -/
theorem odd_card_of_isHallPiSubgroup_two_compl {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) : Odd (Nat.card Q) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hdvd
  exact (isPiGroup_iff_prime_dvd_card.mp hQ.1) 2 Nat.prime_two hdvd (Set.mem_singleton 2)

private lemma exists_mul_mem_inf_sylow_two_and_hall_two_compl (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G) {h : G} (hh : h ∈ H) :
    ∃ a ∈ H ⊓ (P : Subgroup G), ∃ b ∈ H ⊓ Q, a * b = h := by
  have hP_eq : (P : Subgroup G) = Subgroup.piCore ({2} : Set ℕ) G := coe_sylow_two_eq_piCore P
  have hQ_eq : Q = Subgroup.piCore ({2} : Set ℕ)ᶜ G := isHallPiSubgroup_two_compl_iff.mp hQ
  let p := (Subgroup.piCoreProdComplMulEquiv ({2} : Set ℕ) G).symm h
  have hp_mul : (p.1 : G) * (p.2 : G) = h :=
    (Subgroup.piCoreProdComplMulEquiv ({2} : Set ℕ) G).apply_symm_apply h
  have hp1P : (p.1 : G) ∈ (P : Subgroup G) := by rw [hP_eq]; exact p.1.2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p.1 : G) ^ (2 ^ k) = 1 := by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨p.1, hp1P⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hodd : Odd (orderOf (p.2 : G)) := mem_piCore_two_compl_iff_odd_orderOf.mp p.2.2
  obtain ⟨u, v, huv⟩ := (hodd.coprime_two_left.pow_left k).isCoprime
  have hp2_mem : (p.2 : G) ∈ H := by
    have hpow1 : h ^ (2 ^ k) = (p.2 : G) ^ (2 ^ k) := by rw [← hp_mul, mul_pow, hk, one_mul]
    have hz1 : (p.2 : G) ^ (u * ((2 ^ k : ℕ) : ℤ)) ∈ H := by
      rw [mul_comm, zpow_mul, zpow_natCast, ← hpow1]
      exact H.zpow_mem (H.pow_mem hh _) u
    have hz2 : (p.2 : G) ^ (v * (orderOf (p.2 : G) : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hsum : (p.2 : G) =
        (p.2 : G) ^ (u * ((2 ^ k : ℕ) : ℤ)) * (p.2 : G) ^ (v * (orderOf (p.2 : G) : ℤ)) := by
      rw [← zpow_add,
        show u * ((2 ^ k : ℕ) : ℤ) + v * (orderOf (p.2 : G) : ℤ) = 1 by simpa using huv,
        zpow_one]
    rw [hsum, hz2, mul_one]
    exact hz1
  have hp1_mem : (p.1 : G) ∈ H := by
    rw [eq_mul_inv_of_mul_eq hp_mul]
    exact H.mul_mem hh (H.inv_mem hp2_mem)
  have hp2Q : (p.2 : G) ∈ Q := by rw [hQ_eq]; exact p.2.2
  exact ⟨p.1, ⟨hp1_mem, hp1P⟩, p.2, ⟨hp2_mem, hp2Q⟩, hp_mul⟩

/-- **Abelian Sylow–Hall subgroup decomposition (lattice form)**: in a finite abelian group `G`
with Sylow `2`-subgroup `P` and Hall `2'`-subgroup `Q`, every subgroup `H ≤ G` satisfies
`Disjoint (H ⊓ P) (H ⊓ Q)` and `(H ⊓ P) ⊔ (H ⊓ Q) = H`. -/
theorem disjoint_and_sup_eq_of_sylow_two_and_hall_two_compl (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G) :
    Disjoint (H ⊓ (P : Subgroup G)) (H ⊓ Q) ∧ (H ⊓ (P : Subgroup G)) ⊔ (H ⊓ Q) = H := by
  have hdisj : Disjoint (P : Subgroup G) Q := by
    rw [coe_sylow_two_eq_piCore P, isHallPiSubgroup_two_compl_iff.mp hQ]
    exact (Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({2} : Set ℕ) G).disjoint
  refine ⟨hdisj.mono inf_le_right inf_le_right,
    le_antisymm (sup_le inf_le_left inf_le_left) fun h hh ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_mem_inf_sylow_two_and_hall_two_compl P hQ H hh
  exact Subgroup.mul_mem_sup ha hb

/-- **Canonical multiplicative isomorphism `(H ⊓ P) × (H ⊓ Q) ≃* H`** for any subgroup `H` of a
finite abelian group `G` with Sylow `2`-subgroup `P` and Hall `2'`-subgroup `Q`. -/
noncomputable def infSylowProdInfHallEquiv (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G) :
    (↥(H ⊓ (P : Subgroup G)) × ↥(H ⊓ Q)) ≃* ↥H := by
  obtain ⟨hdisj, _⟩ := disjoint_and_sup_eq_of_sylow_two_and_hall_two_compl P hQ H
  let φ : (↥(H ⊓ (P : Subgroup G)) × ↥(H ⊓ Q)) →* ↥H :=
    { toFun := fun x ↦ ⟨(x.1 : G) * (x.2 : G), H.mul_mem x.1.2.1 x.2.2.1⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun _ _ ↦ Subtype.ext (mul_mul_mul_comm _ _ _ _) }
  refine MulEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · have hmul : (x.1 : G) * (x.2 : G) = (y.1 : G) * (y.2 : G) := congrArg Subtype.val hxy
    have heq : (y.1 : G)⁻¹ * (x.1 : G) = (y.2 : G) * (x.2 : G)⁻¹ := by
      calc (y.1 : G)⁻¹ * (x.1 : G)
          = (y.1 : G)⁻¹ * ((x.1 : G) * (x.2 : G)) * (x.2 : G)⁻¹ := by group
        _ = (y.1 : G)⁻¹ * ((y.1 : G) * (y.2 : G)) * (x.2 : G)⁻¹ := by rw [hmul]
        _ = (y.2 : G) * (x.2 : G)⁻¹ := by group
    have hmemP : (y.1 : G)⁻¹ * (x.1 : G) ∈ H ⊓ (P : Subgroup G) :=
      (H ⊓ (P : Subgroup G)).mul_mem ((H ⊓ (P : Subgroup G)).inv_mem y.1.2) x.1.2
    have hmemQ : (y.1 : G)⁻¹ * (x.1 : G) ∈ H ⊓ Q :=
      heq.symm ▸ (H ⊓ Q).mul_mem y.2.2 ((H ⊓ Q).inv_mem x.2.2)
    have h1 : (y.1 : G)⁻¹ * (x.1 : G) = 1 := Subgroup.disjoint_def.mp hdisj hmemP hmemQ
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h1).symm)
      (Subtype.ext (mul_inv_eq_one.mp (heq.symm.trans h1)).symm)
  · obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_mem_inf_sylow_two_and_hall_two_compl P hQ H hh
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

@[simp]
theorem coe_infSylowProdInfHallEquiv_apply (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G)
    (x : ↥(H ⊓ (P : Subgroup G)) × ↥(H ⊓ Q)) :
    (infSylowProdInfHallEquiv P hQ H x : G) = (x.1 : G) * (x.2 : G) := by
  exact rfl

/-- Cardinality factorization `|H| = |H ∩ P| * |H ∩ Q|` for any subgroup `H ≤ G`. -/
theorem card_eq_mul_inf_sylow_two_hall_two_compl (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G) :
    Nat.card H = Nat.card ↥(H ⊓ (P : Subgroup G)) * Nat.card ↥(H ⊓ Q) := by
  rw [← Nat.card_prod, Nat.card_congr (infSylowProdInfHallEquiv P hQ H).toEquiv]

private lemma two_pow_and_odd_card_inf (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G) :
    (∃ r : ℕ, Nat.card ↥(H ⊓ (P : Subgroup G)) = 2 ^ r) ∧ Odd (Nat.card ↥(H ⊓ Q)) := by
  have h2 : IsPGroup 2 ↥(H ⊓ (P : Subgroup G)) :=
    P.isPGroup.of_injective
      ((Subgroup.inclusion (inf_le_right : H ⊓ (P : Subgroup G) ≤ P)))
      (Subgroup.inclusion_injective _)
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp h2
  have hoddQ : Odd (Nat.card Q) := odd_card_of_isHallPiSubgroup_two_compl hQ
  have hdvd : Nat.card ↥(H ⊓ Q) ∣ Nat.card Q := by
    rw [← Nat.card_congr (subgroupOfInfEquiv H Q).toEquiv]
    exact Subgroup.card_subgroup_dvd_card (H.subgroupOf Q)
  exact ⟨⟨r, hr⟩, Odd.of_dvd_nat hoddQ hdvd⟩

/-- Two subgroups `H, K ≤ G` of a finite abelian group have equal cardinality if and only if both
their Sylow `2`-intersections and their Hall `2'`-intersections have equal cardinality. -/
theorem card_eq_iff_card_inf_sylow_two_and_hall_two_compl (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H K : Subgroup G) :
    Nat.card H = Nat.card K ↔
      Nat.card ↥(H ⊓ (P : Subgroup G)) = Nat.card ↥(K ⊓ (P : Subgroup G)) ∧
        Nat.card ↥(H ⊓ Q) = Nat.card ↥(K ⊓ Q) := by
  rw [card_eq_mul_inf_sylow_two_hall_two_compl P hQ H,
    card_eq_mul_inf_sylow_two_hall_two_compl P hQ K]
  refine ⟨fun hmul ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  obtain ⟨⟨rH, hrH⟩, hoddH⟩ := two_pow_and_odd_card_inf P hQ H
  obtain ⟨⟨rK, hrK⟩, hoddK⟩ := two_pow_and_odd_card_inf P hQ K
  rw [hrH, hrK] at hmul ⊢
  have hcopH : Nat.Coprime (2 ^ rH) (Nat.card ↥(K ⊓ Q)) := hoddK.coprime_two_left.pow_left rH
  have hcopK : Nat.Coprime (2 ^ rK) (Nat.card ↥(H ⊓ Q)) := hoddH.coprime_two_left.pow_left rK
  have hdvd1 : 2 ^ rH ∣ 2 ^ rK := hcopH.dvd_of_dvd_mul_right ⟨Nat.card ↥(H ⊓ Q), hmul.symm⟩
  have hdvd2 : 2 ^ rK ∣ 2 ^ rH := hcopK.dvd_of_dvd_mul_right ⟨Nat.card ↥(K ⊓ Q), hmul⟩
  have hpow_eq : 2 ^ rH = 2 ^ rK := Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨hpow_eq, Nat.mul_left_cancel (by positivity) (hpow_eq ▸ hmul)⟩

end HallTwoCompl

/-! ### 2. Repaired Sylow Coset-Intersection Law -/

section SylowCosetIntersection

variable {G : Type*} [CommGroup G] [Finite G]

/-- Setwise product form `P ∩ (S * H) = ((S * (H ⊓ Q)) ∩ P) * (H ⊓ P)` of the Sylow
coset-intersection identity (holding for arbitrary `S ⊆ G` without transversality). -/
theorem inter_sylow_mul_eq (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (H : Subgroup G) (S : Set G) :
    (P : Set G) ∩ (S * (H : Set G)) =
      ((S * ((H ⊓ Q : Subgroup G) : Set G)) ∩ (P : Set G)) *
        ((H ⊓ (P : Subgroup G) : Subgroup G) : Set G) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨hxP, s, hs, h, hh, rfl⟩
    let pair := (infSylowProdInfHallEquiv P hQ H).symm ⟨h, hh⟩
    have hpair_mul : (pair.1 : G) * (pair.2 : G) = h :=
      congrArg Subtype.val ((infSylowProdInfHallEquiv P hQ H).apply_symm_apply ⟨h, hh⟩)
    have huP : s * (pair.2 : G) ∈ (P : Set G) := by
      have heq : s * (pair.2 : G) = (s * h) * (pair.1 : G)⁻¹ := by
        rw [← hpair_mul, mul_comm (pair.1 : G) (pair.2 : G), ← mul_assoc, mul_inv_cancel_right]
      rw [heq]
      exact (P : Subgroup G).mul_mem hxP ((P : Subgroup G).inv_mem pair.1.2.2)
    refine ⟨s * (pair.2 : G), ⟨⟨s, hs, pair.2.1, pair.2.2, rfl⟩, huP⟩,
      pair.1.1, pair.1.2, ?_⟩
    dsimp only
    rw [mul_assoc, mul_comm (pair.2 : G) (pair.1 : G), hpair_mul]
  · rintro ⟨u, ⟨⟨s, hs, q, hq, rfl⟩, huP⟩, p, hp, rfl⟩
    exact ⟨(P : Subgroup G).mul_mem huP hp.2, s, hs, q * p, H.mul_mem hq.1 hp.1,
      (mul_assoc s q p).symm⟩

/-- **Sharp Sylow coset-intersection decomposition**: if `S` is a left transversal of `H` in
`S * H` (`IsLeftTransversalIn H S (S * H)`), `P` is a Sylow `2`-subgroup of `G`, and `Q` is the
Hall `2'`-subgroup of `G`, then `(S * (H ⊓ Q)) ∩ P` is a left transversal of `H ⊓ P` in
`P ∩ (S * H)`. -/
theorem isLeftTransversalIn_inter_sylow_mul (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) {H : Subgroup G} {S : Set G}
    (hSH : IsLeftTransversalIn H S (S * (H : Set G))) :
    IsLeftTransversalIn (H ⊓ (P : Subgroup G))
      ((S * ((H ⊓ Q : Subgroup G) : Set G)) ∩ (P : Set G))
      ((P : Set G) ∩ (S * (H : Set G))) := by
  obtain ⟨hdisj, _⟩ := disjoint_and_sup_eq_of_sylow_two_and_hall_two_compl P hQ H
  rw [isLeftTransversalIn_iff_injOn_mul]
  refine ⟨?_, (inter_sylow_mul_eq P hQ H S).symm⟩
  rintro ⟨u₁, p₁⟩ ⟨⟨⟨s₁, hs₁, q₁, hq₁, rfl⟩, _⟩, hp₁⟩
    ⟨u₂, p₂⟩ ⟨⟨⟨s₂, hs₂, q₂, hq₂, rfl⟩, _⟩, hp₂⟩
    (hmul : (s₁ * q₁) * p₁ = (s₂ * q₂) * p₂)
  have hmul' : s₁ * (q₁ * p₁) = s₂ * (q₂ * p₂) := by simpa only [mul_assoc] using hmul
  have hqp₁ : q₁ * p₁ ∈ (H : Set G) := H.mul_mem hq₁.1 hp₁.1
  have hqp₂ : q₂ * p₂ ∈ (H : Set G) := H.mul_mem hq₂.1 hp₂.1
  have hpair :=
    hSH.injOn_mul (x₁ := (s₁, q₁ * p₁)) (x₂ := (s₂, q₂ * p₂)) ⟨hs₁, hqp₁⟩ ⟨hs₂, hqp₂⟩ hmul'
  have hs_eq : s₁ = s₂ := congrArg Prod.fst hpair
  have hqp_eq : q₁ * p₁ = q₂ * p₂ := congrArg Prod.snd hpair
  have heq_disj : p₁ * p₂⁻¹ = q₁⁻¹ * q₂ := by
    calc p₁ * p₂⁻¹ = q₁⁻¹ * (q₁ * p₁) * p₂⁻¹ := by group
      _ = q₁⁻¹ * (q₂ * p₂) * p₂⁻¹ := by rw [hqp_eq]
      _ = q₁⁻¹ * q₂ := by group
  have hmemP : p₁ * p₂⁻¹ ∈ H ⊓ (P : Subgroup G) :=
    (H ⊓ (P : Subgroup G)).mul_mem hp₁ ((H ⊓ (P : Subgroup G)).inv_mem hp₂)
  have hmemQ : p₁ * p₂⁻¹ ∈ H ⊓ Q :=
    heq_disj.symm ▸ (H ⊓ Q).mul_mem ((H ⊓ Q).inv_mem hq₁) hq₂
  have hp12 : p₁ * p₂⁻¹ = 1 := Subgroup.disjoint_def.mp hdisj hmemP hmemQ
  have hp_eq : p₁ = p₂ := mul_inv_eq_one.mp hp12
  have hq_eq : q₁ = q₂ := inv_mul_eq_one.mp (heq_disj.symm.trans hp12)
  subst hs_eq hp_eq hq_eq
  rfl

/-- When `S` is invariant under right multiplication by `H ⊓ Q` (for instance when `H ⊓ Q = ⊥`,
i.e. `H ≤ P`), `S ∩ P` is a left transversal of `H ⊓ P` in `P ∩ (S * H)`. -/
theorem isLeftTransversalIn_inter_sylow_of_mul_inf_eq (P : Sylow 2 G) {Q : Subgroup G}
    (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) {H : Subgroup G} {S : Set G}
    (hSH : IsLeftTransversalIn H S (S * (H : Set G)))
    (hS_inv : S * ((H ⊓ Q : Subgroup G) : Set G) = S) :
    IsLeftTransversalIn (H ⊓ (P : Subgroup G)) (S ∩ (P : Set G))
      ((P : Set G) ∩ (S * (H : Set G))) := by
  have h := isLeftTransversalIn_inter_sylow_mul P hQ hSH
  rwa [hS_inv] at h

end SylowCosetIntersection


/-! ### 3. Connected Counterexample to Naive Sylow Coset Intersection -/

section ClaimCounterexample

private lemma sylow_two_prod_odd_eq_ker_snd {A B : Type*} [CommGroup A]
    [CommGroup B] (hA : IsPGroup 2 A) (hB : Odd (Nat.card B))
    (P : Sylow 2 (A × B)) :
    (P : Subgroup (A × B)) = (MonoidHom.snd A B).ker := by
  have hp_ker : IsPGroup 2 (MonoidHom.snd A B).ker := fun ⟨⟨a, b⟩, hb⟩ ↦ by
    obtain ⟨k, hk⟩ := hA a
    have hb1 : b = 1 := hb
    exact ⟨k, Subtype.ext (Prod.ext hk (by simp [hb1]))⟩
  refine le_antisymm (fun x hxP ↦ ?_) (hp_ker.le_sylow_of_normal P)
  obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
  have hx2_pow : x.2 ^ (2 ^ k) = 1 := congrArg Prod.snd (congrArg Subtype.val hk)
  have hdvd1 : orderOf x.2 ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr hx2_pow
  have hdvd2 : orderOf x.2 ∣ Nat.card B := orderOf_dvd_natCard x.2
  have hcop : Nat.Coprime (2 ^ k) (Nat.card B) := hB.coprime_two_left.pow_left k
  have hdvd_one : orderOf x.2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_one)

/-- **Counterexample on $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$ to the
inclusion $P \cap (S * H) \subseteq (S \cap P) * (H \cap P)$**: for the subgroup
`H = ⟨(1, ofAdd 1)⟩` of order `3`, `R = L = {(ofAdd 1, ofAdd 1), (ofAdd 3, ofAdd 2)}`, and
`S = {(ofAdd 2, ofAdd 1)}`, `biCayleySum R L S` is a connected bi-Cayley graph admitting `H_0 ∪ H_1`
as a subgroup perfect code (with `S ∈ admissibleCrossSets H H`), yet
`P ∩ (S * H) = {(ofAdd 2, 1)}` is not contained in `(S ∩ P) * (H ∩ P) = ∅`. -/
theorem not_subset_mul_inter_sylow_of_isPerfectCode_biCayley_zmod_four_prod_three
    (P : Sylow 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 3))) :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 3)
    let H : Subgroup G := Subgroup.zpowers (1, Multiplicative.ofAdd 1)
    let R : Set G := {(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1),
      (Multiplicative.ofAdd 3, Multiplicative.ofAdd 2)}
    let S : Set G := {(Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)}
    R⁻¹ = R ∧ (1 : G) ∉ R ∪ R ∧ S ∈ admissibleCrossSets H H ∧
      (biCayleySum R R S).Connected ∧
      (biCayleySum R R S).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) ∧
      ¬ ((P : Set G) ∩ (S * (H : Set G)) ⊆
        (S ∩ (P : Set G)) * ((H : Set G) ∩ (P : Set G))) := by
  dsimp only
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 3)
  let H : Subgroup G := Subgroup.zpowers (1, Multiplicative.ofAdd 1)
  let R : Set G := {(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1),
    (Multiplicative.ofAdd 3, Multiplicative.ofAdd 2)}
  let S : Set G := {(Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)}
  have hH_le : H ≤ (MonoidHom.fst (Multiplicative (ZMod 4)) (Multiplicative (ZMod 3))).ker :=
    Subgroup.zpowers_le.mpr rfl
  have hH_mem : ∀ x : G, x ∈ H ↔ x.1 = 1 := fun ⟨u, v⟩ ↦
    ⟨fun hx ↦ hH_le hx, fun hu1 ↦ by
      subst hu1
      obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
      rw [Subgroup.mem_zpowers_iff]
      fin_cases va <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
  have hP_eq : (P : Subgroup G) =
      (MonoidHom.snd (Multiplicative (ZMod 4)) (Multiplicative (ZMod 3))).ker :=
    sylow_two_prod_odd_eq_ker_snd (IsPGroup.iff_card.mpr ⟨2, by simp⟩) ⟨1, by simp⟩ P
  have hP_mem : ∀ x : G, x ∈ (P : Set G) ↔ x.2 = 1 := fun x ↦ by
    change x ∈ (P : Subgroup G) ↔ x.2 = 1
    rw [hP_eq]; rfl
  have hR_inv : R⁻¹ = R := by
    ext ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    simp only [R, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases ua <;> fin_cases va <;> decide
  have h1_not : (1 : G) ∉ R ∪ R := by
    simp only [R, Set.union_self, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hcomp_of_fst : ∀ T : Set G,
      (∀ u : Multiplicative (ZMod 4), ∃! t : G, t ∈ T ∧ t.1 = u) →
      Subgroup.IsComplement T (H : Set G) := fun T hT ↦ by
    rw [← isLeftTransversalIn_univ_iff_isComplement,
      isLeftTransversalIn_iff_injOn_mul]
    refine ⟨?_, Set.eq_univ_of_forall fun ⟨u, v⟩ ↦ ?_⟩
    · rintro ⟨t₁, h₁⟩ ⟨ht₁, hh₁⟩ ⟨t₂, h₂⟩ ⟨ht₂, hh₂⟩ (hmul : t₁ * h₁ = t₂ * h₂)
      have hf1 : t₁.1 = t₂.1 := by
        have hf : t₁.1 * h₁.1 = t₂.1 * h₂.1 := congrArg Prod.fst hmul
        rwa [(hH_mem h₁).mp hh₁, (hH_mem h₂).mp hh₂, mul_one, mul_one] at hf
      have ht_eq : t₁ = t₂ :=
        ((hT t₁.1).unique ⟨ht₁, rfl⟩ ⟨ht₂, hf1.symm⟩)
      subst ht_eq
      exact Prod.ext rfl (mul_left_cancel hmul)
    · obtain ⟨t, ⟨htT, htu⟩, -⟩ := hT u
      refine ⟨t, htT, (1, t.2⁻¹ * v), (hH_mem _).mpr rfl, Prod.ext ?_ ?_⟩
      · change t.1 * 1 = u; rw [mul_one, htu]
      · change t.2 * (t.2⁻¹ * v) = v; exact mul_inv_cancel_left t.2 v
  have hperf : (biCayleySum R R S).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) := by
    rw [isPerfectCode_biCayley_diag_iff hR_inv hR_inv h1_not H]
    have hSinv_eq : S⁻¹ = {(.ofAdd 2, .ofAdd 2)} := by
      ext ⟨u, v⟩
      obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
      simp only [S, Set.mem_inv, Set.mem_singleton_iff]
      fin_cases ua <;> fin_cases va <;> decide
    refine ⟨by simp only [S, Set.mem_singleton_iff]; decide,
      ?_, ?_, hcomp_of_fst _ fun u ↦ ?_, hcomp_of_fst _ fun u ↦ ?_⟩
    · rw [hSinv_eq]
      refine Set.disjoint_left.mpr fun x hR hS ↦ ?_
      simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hR hS
      rcases hR with rfl | rfl <;> revert hS <;> decide
    · refine Set.disjoint_left.mpr fun x hR hS ↦ ?_
      simp only [R, S, Set.mem_insert_iff, Set.mem_singleton_iff] at hR hS
      rcases hR with rfl | rfl <;> revert hS <;> decide
    · rw [hSinv_eq]
      obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
      have hall : ∀ y ∈ R ∪ {(.ofAdd 2, .ofAdd 2)} ∪ {1},
          ∀ w ∈ R ∪ {(.ofAdd 2, .ofAdd 2)} ∪ {1}, y.1 = w.1 → y = w := by
        simp only [R, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro y (((rfl | rfl) | rfl) | rfl) w (((rfl | rfl) | rfl) | rfl) h <;>
          revert h <;> decide
      fin_cases ua
      exacts [⟨(1, 1), ⟨Or.inr rfl, rfl⟩, fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inr rfl) hyu⟩,
        ⟨(.ofAdd 1, .ofAdd 1), ⟨Or.inl (Or.inl (Or.inl rfl)), rfl⟩,
          fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inl (Or.inl (Or.inl rfl))) hyu⟩,
        ⟨(.ofAdd 2, .ofAdd 2), ⟨Or.inl (Or.inr rfl), rfl⟩,
          fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inl (Or.inr rfl)) hyu⟩,
        ⟨(.ofAdd 3, .ofAdd 2), ⟨Or.inl (Or.inl (Or.inr rfl)), rfl⟩,
          fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inl (Or.inl (Or.inr rfl))) hyu⟩]
    · obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
      have hall : ∀ y ∈ R ∪ S ∪ {1}, ∀ w ∈ R ∪ S ∪ {1}, y.1 = w.1 → y = w := by
        simp only [R, S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro y (((rfl | rfl) | rfl) | rfl) w (((rfl | rfl) | rfl) | rfl) h <;>
          revert h <;> decide
      fin_cases ua
      exacts [⟨(1, 1), ⟨Or.inr rfl, rfl⟩, fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inr rfl) hyu⟩,
        ⟨(.ofAdd 1, .ofAdd 1), ⟨Or.inl (Or.inl (Or.inl rfl)), rfl⟩,
          fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inl (Or.inl (Or.inl rfl))) hyu⟩,
        ⟨(.ofAdd 2, .ofAdd 1), ⟨Or.inl (Or.inr rfl), rfl⟩,
          fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inl (Or.inr rfl)) hyu⟩,
        ⟨(.ofAdd 3, .ofAdd 2), ⟨Or.inl (Or.inl (Or.inr rfl)), rfl⟩,
          fun y ⟨hy, hyu⟩ ↦ hall y hy _ (Or.inl (Or.inl (Or.inr rfl))) hyu⟩]
  have hS_adm : S ∈ admissibleCrossSets H H :=
    mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode hperf
  have hconn : (biCayleySum R R S).Connected := by
    let gen : G := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    have hgenR : gen ∈ R := Set.mem_insert _ _
    have hR1 : (1 : G) ∉ R := fun h ↦ h1_not (Set.mem_union_left _ h)
    have hreach_inl : ∀ n : ℕ, (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inl (gen ^ n)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        exact ih.trans (Adj.reachable
          ((biCayleySum_adj_inl_inl R S hR_inv hR1 _ _).mpr
            (by rw [pow_succ', mul_inv_cancel_right]; exact hgenR)))
    have hreach_inr : ∀ n : ℕ, (biCayleySum R R S).Reachable (Sum.inr 1) (Sum.inr (gen ^ n)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        exact ih.trans (Adj.reachable
          ((biCayleySum_adj_inr_inr R S hR_inv hR1 _ _).mpr
            (by rw [pow_succ', mul_inv_cancel_right]; exact hgenR)))
    have hsurj : ∀ g : G, ∃ n : ℕ, gen ^ n = g := by
      rintro ⟨u, v⟩
      obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
      obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
      fin_cases ua <;> fin_cases va
      exacts [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩,
        ⟨9, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩,
        ⟨6, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩,
        ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩]
    have hcross : (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inr 1) := by
      have hadj : (biCayleySum R R S).Adj (Sum.inl 1)
          (Sum.inr (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)) := by
        rw [biCayleySum_adj_inl_inr, inv_one, mul_one]; rfl
      obtain ⟨n, hn⟩ := hsurj (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)
      exact hadj.reachable.trans (hn ▸ (hreach_inr n).symm)
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 1, ?_⟩
    rintro (g | g)
    · obtain ⟨n, rfl⟩ := hsurj g; exact hreach_inl n
    · obtain ⟨n, rfl⟩ := hsurj g; exact hcross.trans (hreach_inr n)
  have hnot_sub : ¬ ((P : Set G) ∩ (S * (H : Set G)) ⊆
      (S ∩ (P : Set G)) * ((H : Set G) ∩ (P : Set G))) := by
    intro hsub
    have hS_inter_P : S ∩ (P : Set G) = ∅ := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_singleton_iff, hP_mem, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; decide
    rw [hS_inter_P, Set.empty_mul] at hsub
    exact hsub (show ((Multiplicative.ofAdd 2, 1) : G) ∈ _ from
      ⟨(hP_mem _).mpr rfl, ⟨(Multiplicative.ofAdd 2, Multiplicative.ofAdd 1), rfl,
        (1, Multiplicative.ofAdd 2), (hH_mem _).mpr rfl, by decide⟩⟩)
  exact ⟨hR_inv, h1_not, hS_adm, hconn, hperf, hnot_sub⟩

end ClaimCounterexample

/-! ### 4. Cross-Covered Set Characterization and Sylow $2$-Subgroup Necessity -/

section SylowNecessity

private lemma exists_admissibleCrossSet_of_crossSet {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [K.Normal] (A : Set G)
    (hAH : A * (H : Set G) = A) (hAK : A * (K : Set G) = A)
    (hA_inv : A⁻¹ = A) (hA_one : (1 : G) ∉ A)
    (hcard : A.Nonempty → Nat.card H = Nat.card K) :
    ∃ S ∈ admissibleCrossSets H K, S * (H : Set G) = A ∧ S⁻¹ * (K : Set G) = A := by
  by_cases hA : A.Nonempty
  · have hidx : H.index = K.index := by
      have hm : Nat.card H * H.index = Nat.card K * K.index :=
        H.card_mul_index.trans K.card_mul_index.symm
      rw [hcard hA] at hm
      exact Nat.mul_left_cancel Nat.card_pos hm
    obtain ⟨T, -, -, hT, -⟩ := Subgroup.exists_isCommonLeftTransversal_of_index_eq hidx
    have hTH : Subgroup.IsComplement T (H : Set G) := hT.isComplement_left
    have hTK : Subgroup.IsComplement T (K : Set G) := hT.isComplement_right
    have hTinvK : Subgroup.IsComplement T⁻¹ (K : Set G) :=
      Subgroup.isComplement_inv_left.mpr (Subgroup.isComplement_comm_of_normal.mp hTK)
    let S : Set G := T ∩ A
    have hSinv : S⁻¹ = T⁻¹ ∩ A := by
      ext x
      rw [Set.mem_inv, Set.mem_inter_iff, ← Set.mem_inv, ← Set.mem_inv, hA_inv, Set.mem_inter_iff]
    have htr_inter : ∀ (N : Subgroup G) (U : Set G),
        Subgroup.IsComplement U (N : Set G) → A * (N : Set G) = A →
        IsLeftTransversalIn N (U ∩ A) A := by
      intro N U hUN hAN
      have hUN' : IsLeftTransversalIn N U Set.univ :=
        (isLeftTransversalIn_univ_iff_isComplement N U).mpr hUN
      rw [isLeftTransversalIn_iff_injOn_mul]
      refine ⟨hUN'.injOn_mul.mono (Set.prod_mono Set.inter_subset_left Set.Subset.rfl), ?_⟩
      refine Set.Subset.antisymm ?_ fun a ha ↦ ?_
      · rintro _ ⟨u, ⟨_, huA⟩, n, hn, rfl⟩
        exact hAN ▸ Set.mul_mem_mul huA hn
      · obtain ⟨⟨u, n⟩, ⟨hu, hn, rfl⟩, -⟩ := hUN'.existsUnique (Set.mem_univ a)
        have huA : u ∈ A := by
          have heq : u = (u * n) * n⁻¹ := (mul_inv_cancel_right u n).symm
          rw [heq, ← hAN]
          exact Set.mul_mem_mul ha (N.inv_mem hn)
        exact ⟨u, ⟨hu, huA⟩, n, hn, rfl⟩
    have hSH : IsLeftTransversalIn H S A := htr_inter H T hTH hAH
    have hSK : IsLeftTransversalIn K S⁻¹ A := hSinv.symm ▸ htr_inter K T⁻¹ hTinvK hAK
    have hdS : Disjoint S ((K : Set G) * (H : Set G)) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨_, hsA⟩ ⟨k, hk, h, hh, rfl⟩
      have hkA : k ∈ A := by
        have heq : k = (k * h) * h⁻¹ := (mul_inv_cancel_right k h).symm
        rw [heq, ← hAH]
        exact Set.mul_mem_mul hsA (H.inv_mem hh)
      have h1A : (1 : G) ∈ A := by
        have heq : (1 : G) = k * k⁻¹ := (mul_inv_cancel k).symm
        rw [heq, ← hAK]
        exact Set.mul_mem_mul hkA (K.inv_mem hk)
      exact hA_one h1A
    refine ⟨S, ?_, hSH.mul_eq, hSK.mul_eq⟩
    rw [mem_admissibleCrossSets_iff, hSK.mul_eq, hSH.mul_eq]
    exact ⟨hdS, hSK, hSH⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    exact ⟨∅, empty_mem_admissibleCrossSets H K, Set.empty_mul,
      by rw [Set.inv_empty, Set.empty_mul]⟩

/-- **Cross-covered set criterion for finite normal subgroup perfect codes**: in a finite group
`G`, normal subgroups `H, K ⊴ G` form a bi-Cayley subgroup perfect code `H_0 ∪ K_1` of `G` if and
only if there exists an inverse-closed subset `A ⊆ G \ {1}` satisfying `A * H = A`, `A * K = A`,
`A.Nonempty → Nat.card H = Nat.card K`, and the involutive-coset square conditions on `G \ A`. -/
theorem isBiCayleyPerfectCode_normal_iff_exists_crossSet {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) ↔
      ∃ A : Set G, A * (H : Set G) = A ∧ A * (K : Set G) = A ∧
        A⁻¹ = A ∧ (1 : G) ∉ A ∧ (A.Nonempty → Nat.card H = Nat.card K) ∧
        (∀ g ∉ A, g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1) ∧
        (∀ g ∉ A, g ^ 2 ∈ K → ∃ k ∈ K, (g * k) ^ 2 = 1) := by
  refine ⟨?_, ?_⟩
  · intro hperfG
    obtain ⟨R, L, S, hR, hL, hRL, hperf⟩ := (isBiCayleyPerfectCode_iff _ _).mp hperfG
    obtain ⟨heq, hinv⟩ := inv_mul_eq_mul_of_isPerfectCode_biCayley_normal hR hL hRL hperf
    have hsq := NormalSquareProperty.of_isPerfectCode_biCayley hR hL hRL hperf
    rw [normalSquareProperty_iff, heq] at hsq
    have hdS := disjoint_mul_of_isPerfectCode_biCayleyCode hperf
    let A := S * (H : Set G)
    have hAH : A * (H : Set G) = A := by
      refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, H.one_mem, mul_one x⟩
      rintro _ ⟨_, ⟨s, hs, h₁, hh₁, rfl⟩, h₂, hh₂, rfl⟩
      exact ⟨s, hs, h₁ * h₂, H.mul_mem hh₁ hh₂, (mul_assoc s h₁ h₂).symm⟩
    have hAK : A * (K : Set G) = A := by
      change (S * (H : Set G)) * (K : Set G) = S * (H : Set G)
      rw [← heq]
      refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, K.one_mem, mul_one x⟩
      rintro _ ⟨_, ⟨t, ht, k₁, hk₁, rfl⟩, k₂, hk₂, rfl⟩
      exact ⟨t, ht, k₁ * k₂, K.mul_mem hk₁ hk₂, (mul_assoc t k₁ k₂).symm⟩
    have h1_not_A : (1 : G) ∉ A := by
      rintro ⟨s, hs, h, hh, hmul⟩
      have hs_eq : s = 1 * h⁻¹ := eq_mul_inv_of_mul_eq hmul
      exact Set.disjoint_left.mp hdS hs (hs_eq ▸ Set.mul_mem_mul K.one_mem (H.inv_mem hh))
    have hcard : A.Nonempty → Nat.card H = Nat.card K := by
      rintro ⟨_, s, hs, _, _, rfl⟩
      by_contra hne
      have hS0 := eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR hL hRL hperf hne
      exact Set.notMem_empty s (hS0 ▸ hs)
    exact ⟨A, hAH, hAK, hinv, h1_not_A, hcard, hsq.1, hsq.2⟩
  · rintro ⟨A, hAH, hAK, hA_inv, hA_one, hcard, hsqH, hsqK⟩
    obtain ⟨S, hS_adm, hSH, hSK⟩ :=
      exists_admissibleCrossSet_of_crossSet H K A hAH hAK hA_inv hA_one hcard
    rw [isBiCayleyPerfectCode_normal_iff]
    refine ⟨S, hS_adm, hSK.trans hSH.symm, hSH.symm ▸ hA_inv, ?_⟩
    rw [normalSquareProperty_iff, hSK, hSH]
    exact ⟨hsqH, hsqK⟩

private lemma mem_sylow_two_of_mul_sq_eq_one {G : Type*} [CommGroup G] (P : Sylow 2 G)
    {p : P} {x : G} (hsq : ((p : G) * x) ^ 2 = 1) : x ∈ P := by
  obtain ⟨r, hr⟩ := P.isPGroup p
  have hp_pow : (p : G) ^ (2 ^ r) = 1 := congrArg Subtype.val hr
  have hx2 : x ^ 2 = ((p : G) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rwa [mul_pow] at hsq)
  have hx_pow : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ', pow_mul, hx2, inv_pow, ← pow_mul, mul_comm, pow_mul, hp_pow, one_pow, inv_one]
  have hp_zpow : IsPGroup 2 (Subgroup.zpowers x) := fun ⟨_, ⟨m, rfl⟩⟩ ↦ ⟨r + 1, Subtype.ext <| by
    change (x ^ m) ^ (2 ^ (r + 1)) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx_pow, one_zpow]⟩
  exact hp_zpow.le_sylow_of_normal P (Subgroup.mem_zpowers x)

/-- **Sylow `2`-subgroup necessity for abelian bi-Cayley subgroup perfect codes**: in a finite
abelian group `G` with Sylow `2`-subgroup `P`, if `H_0 ∪ K_1` is a subgroup perfect code of `G`,
then `(H.subgroupOf P)_0 ∪ (K.subgroupOf P)_1` is a subgroup perfect code of `P`. -/
theorem isBiCayleyPerfectCode_subgroupOf_sylow {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) {H K : Subgroup G}
    (h : IsBiCayleyPerfectCode (H : Set G) (K : Set G)) :
    IsBiCayleyPerfectCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P) := by
  obtain ⟨A, hAH, hAK, hA_inv, hA_one, hcard, hsqH, hsqK⟩ :=
    (isBiCayleyPerfectCode_normal_iff_exists_crossSet H K).mp h
  let H_P : Subgroup P := H.subgroupOf P
  let K_P : Subgroup P := K.subgroupOf P
  let A_P : Set P := Subtype.val ⁻¹' A
  have hAP_H : A_P * (H_P : Set P) = A_P := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, H_P.one_mem, mul_one x⟩
    rintro _ ⟨a, ha, x, hx, rfl⟩
    change (a : G) * (x : G) ∈ A
    rw [← hAH]
    exact Set.mul_mem_mul ha hx
  have hAP_K : A_P * (K_P : Set P) = A_P := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, K_P.one_mem, mul_one x⟩
    rintro _ ⟨a, ha, x, hx, rfl⟩
    change (a : G) * (x : G) ∈ A
    rw [← hAK]
    exact Set.mul_mem_mul ha hx
  have hAP_inv : A_P⁻¹ = A_P := by
    ext x
    change (x : G)⁻¹ ∈ A ↔ (x : G) ∈ A
    rw [← Set.mem_inv, hA_inv]
  have hAP_one : (1 : P) ∉ A_P := hA_one
  have hcard_P : A_P.Nonempty → Nat.card H_P = Nat.card K_P := by
    rintro ⟨p, hp⟩
    have hcard_eq : Nat.card H = Nat.card K := hcard ⟨p.1, hp⟩
    have hQ : (Subgroup.piCore ({2} : Set ℕ)ᶜ G).IsHallPiSubgroup ({2} : Set ℕ)ᶜ :=
      isHallPiSubgroup_two_compl_iff.mpr rfl
    have hinf_eq :=
      ((card_eq_iff_card_inf_sylow_two_and_hall_two_compl P hQ H K).mp hcard_eq).1
    rw [Nat.card_congr (subgroupOfInfEquiv H P).toEquiv,
      Nat.card_congr (subgroupOfInfEquiv K P).toEquiv]
    exact hinf_eq
  refine (isBiCayleyPerfectCode_normal_iff_exists_crossSet H_P K_P).mpr
    ⟨A_P, hAP_H, hAP_K, hAP_inv, hAP_one, hcard_P, ?_, ?_⟩
  · intro p hp hp2
    obtain ⟨x, hxH, hsq⟩ := hsqH p.1 hp hp2
    exact ⟨⟨x, mem_sylow_two_of_mul_sq_eq_one P hsq⟩, hxH, Subtype.ext hsq⟩
  · intro p hp hp2
    obtain ⟨y, hyK, hsq⟩ := hsqK p.1 hp hp2
    exact ⟨⟨y, mem_sylow_two_of_mul_sq_eq_one P hsq⟩, hyK, Subtype.ext hsq⟩

end SylowNecessity

/-! ### 5. Order-$60$ Benchmark on $\mathbb{Z}_4 \times \mathbb{Z}_3 \times \mathbb{Z}_5$ -/

section OrderSixtyBenchmark

/-- **Connected Sylow `2`-subgroup benchmark on $\mathbb{Z}/4\mathbb{Z}$**: for `a = ofAdd 1` in
`Multiplicative (ZMod 4)`, `Γ = biCayleySum {a, a ^ 3} {a, a ^ 3} {a ^ 2}` is a connected bi-Cayley
graph in which `{1}_0 ∪ {1}_1` (`biCayleyCode (⊥ : Subgroup _) (⊥ : Subgroup _)`) is a perfect
code. -/
theorem isPerfectCode_and_connected_biCayley_sylow_fig :
    let P := Multiplicative (ZMod 4)
    let a : P := Multiplicative.ofAdd 1
    let R : Set P := {a, a ^ 3}
    let S : Set P := {a ^ 2}
    R⁻¹ = R ∧ (1 : P) ∉ R ∪ R ∧
      (biCayleySum R R S).Connected ∧
      (biCayleySum R R S).IsPerfectCode
        (biCayleyCode ((⊥ : Subgroup P) : Set P) ((⊥ : Subgroup P) : Set P)) := by
  dsimp only
  let P := Multiplicative (ZMod 4)
  let a : P := Multiplicative.ofAdd 1
  let R : Set P := {a, a ^ 3}
  let S : Set P := {a ^ 2}
  have hR_inv : R⁻¹ = R := by
    ext x
    obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [R, a, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases xa <;> decide
  have h1_not : (1 : P) ∉ R ∪ R := by
    simp only [R, a, Set.union_self, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hS_inv : S⁻¹ = S := by
    ext x
    obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [S, a, Set.mem_inv, Set.mem_singleton_iff]
    fin_cases xa <;> decide
  have hperf : (biCayleySum R R S).IsPerfectCode
      (biCayleyCode ((⊥ : Subgroup P) : Set P) ((⊥ : Subgroup P) : Set P)) := by
    rw [isPerfectCode_biCayley_diag_iff hR_inv hR_inv h1_not ⊥]
    have hRS_univ : R ∪ S ∪ {1} = Set.univ := by
      ext x
      obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
      simp only [R, S, a, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      fin_cases xa <;> decide
    have hcomp : Subgroup.IsComplement (R ∪ S ∪ {1}) ((⊥ : Subgroup P) : Set P) := by
      rw [hRS_univ, Subgroup.coe_bot]; exact Subgroup.isComplement_univ_singleton
    refine ⟨by simp only [S, a, Set.mem_singleton_iff]; decide, ?_, ?_, by rwa [hS_inv], hcomp⟩
    · rw [hS_inv]
      refine Set.disjoint_left.mpr fun x hR hS ↦ ?_
      simp only [R, S, a, Set.mem_insert_iff, Set.mem_singleton_iff] at hR hS
      rcases hR with rfl | rfl <;> revert hS <;> decide
    · refine Set.disjoint_left.mpr fun x hR hS ↦ ?_
      simp only [R, S, a, Set.mem_insert_iff, Set.mem_singleton_iff] at hR hS
      rcases hR with rfl | rfl <;> revert hS <;> decide
  have hconn : (biCayleySum R R S).Connected := by
    have hR1 : (1 : P) ∉ R := fun h ↦ h1_not (Set.mem_union_left _ h)
    have haR : a ∈ R := Set.mem_insert _ _
    have h2aR : Multiplicative.ofAdd 2 * a⁻¹ ∈ R := by
      simp only [R, a, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    have h3R : Multiplicative.ofAdd 3 * (1 : P)⁻¹ ∈ R := by
      simp only [R, a, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    have ha_inl : (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inl a) :=
      Adj.reachable ((biCayleySum_adj_inl_inl R S hR_inv hR1 1 a).mpr (by simpa using haR))
    have ha_inr : (biCayleySum R R S).Reachable (Sum.inr 1) (Sum.inr a) :=
      Adj.reachable ((biCayleySum_adj_inr_inr R S hR_inv hR1 1 a).mpr (by simpa using haR))
    have hreach_inl : ∀ x : P, (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inl x) := by
      intro x; obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases xa
      · exact Reachable.refl _
      · exact ha_inl
      · exact ha_inl.trans (Adj.reachable ((biCayleySum_adj_inl_inl R S hR_inv hR1 a _).mpr h2aR))
      · exact Adj.reachable ((biCayleySum_adj_inl_inl R S hR_inv hR1 1 (.ofAdd 3)).mpr h3R)
    have hreach_inr : ∀ x : P, (biCayleySum R R S).Reachable (Sum.inr 1) (Sum.inr x) := by
      intro x; obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases xa
      · exact Reachable.refl _
      · exact ha_inr
      · exact ha_inr.trans (Adj.reachable ((biCayleySum_adj_inr_inr R S hR_inv hR1 a _).mpr h2aR))
      · exact Adj.reachable ((biCayleySum_adj_inr_inr R S hR_inv hR1 1 (.ofAdd 3)).mpr h3R)
    have hcross : (biCayleySum R R S).Reachable (Sum.inl 1) (Sum.inr 1) :=
      (Adj.reachable (by rw [biCayleySum_adj_inl_inr, inv_one, mul_one]; rfl)).trans
        (hreach_inr (a ^ 2)).symm
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 1, ?_⟩
    rintro (x | x) <;> [exact hreach_inl x; exact hcross.trans (hreach_inr x)]
  exact ⟨hR_inv, h1_not, hconn, hperf⟩

/-- **Order-`60` disconnectedness obstruction on
$(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/5\mathbb{Z})$**: for
`a = (ofAdd 1, 1, 1)`, `b = (1, ofAdd 1, 1)`, `c = (1, 1, ofAdd 1)`, `H = ⟨b⟩`, and `K = ⟨c⟩`, the
Sylow `2`-restrictions `H.subgroupOf P` and `K.subgroupOf P` are trivial (hence form a perfect code
in a connected bi-Cayley graph on `P`), whereas every bi-Cayley graph over `G` admitting
`H_0 ∪ K_1` as a perfect code has `S = ∅` and is disconnected. -/
theorem eq_empty_and_not_connected_biCayley_zmod_four_three_five
    (P : Sylow 2
      (Multiplicative (ZMod 4) × Multiplicative (ZMod 3) × Multiplicative (ZMod 5))) :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 3) × Multiplicative (ZMod 5)
    let a : G := (Multiplicative.ofAdd 1, 1, 1)
    let b : G := (1, Multiplicative.ofAdd 1, 1)
    let c : G := (1, 1, Multiplicative.ofAdd 1)
    let H : Subgroup G := Subgroup.zpowers b
    let K : Subgroup G := Subgroup.zpowers c
    orderOf a = 4 ∧ orderOf b = 3 ∧ orderOf c = 5 ∧
      (P : Subgroup G) = Subgroup.zpowers a ∧
      H.subgroupOf P = ⊥ ∧ K.subgroupOf P = ⊥ ∧
      ∀ R L S : Set G, R⁻¹ = R → L⁻¹ = L → (1 : G) ∉ R ∪ L →
        (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) →
        S = ∅ ∧ ¬ (biCayleySum R L S).Connected := by
  dsimp only
  let B := Multiplicative (ZMod 3) × Multiplicative (ZMod 5)
  let G := Multiplicative (ZMod 4) × B
  let a : G := (Multiplicative.ofAdd 1, 1, 1)
  let b : G := (1, Multiplicative.ofAdd 1, 1)
  let c : G := (1, 1, Multiplicative.ofAdd 1)
  let H : Subgroup G := Subgroup.zpowers b
  let K : Subgroup G := Subgroup.zpowers c
  have hord_a : orderOf a = 4 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hord_b : orderOf b = 3 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hord_c : orderOf c = 5 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hP_ker : (P : Subgroup G) = (MonoidHom.snd (Multiplicative (ZMod 4)) B).ker :=
    sylow_two_prod_odd_eq_ker_snd (IsPGroup.iff_card.mpr ⟨2, by simp⟩) ⟨7, by simp⟩ P
  have hP_snd : ∀ p : P, p.1.2 = 1 := fun ⟨x, hxP⟩ ↦ by
    have hxP' : x ∈ (P : Subgroup G) := hxP
    rw [hP_ker] at hxP'; exact hxP'
  have hP_eq : (P : Subgroup G) = Subgroup.zpowers a := by
    rw [hP_ker]
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr rfl)
    rintro ⟨u, v⟩ (hv : v = 1); subst hv
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    rw [Subgroup.mem_zpowers_iff]; fin_cases ua
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  have hH_fst : H ≤ (MonoidHom.fst (Multiplicative (ZMod 4)) B).ker := Subgroup.zpowers_le.mpr rfl
  have hK_fst : K ≤ (MonoidHom.fst (Multiplicative (ZMod 4)) B).ker := Subgroup.zpowers_le.mpr rfl
  have hHP_bot : H.subgroupOf P = ⊥ :=
    eq_bot_iff.mpr fun p hpH ↦ Subtype.ext (Prod.ext (hH_fst hpH) (hP_snd p))
  have hKP_bot : K.subgroupOf P = ⊥ :=
    eq_bot_iff.mpr fun p hpK ↦ Subtype.ext (Prod.ext (hK_fst hpK) (hP_snd p))
  refine ⟨hord_a, hord_b, hord_c, hP_eq, hHP_bot, hKP_bot, fun R L S hR hL hRL hperf ↦ ?_⟩
  have hcard_ne : Nat.card H ≠ Nat.card K := by
    rw [Nat.card_zpowers, Nat.card_zpowers, hord_b, hord_c]; decide
  have hS0 : S = ∅ :=
    eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR hL hRL hperf hcard_ne
  exact ⟨hS0, hS0 ▸ not_connected_biCayleySum_empty R L⟩

end OrderSixtyBenchmark

/-! ### 6. Repaired Sylow $2$-Subgroup Equivalences, Counterexamples, and Nested Rigidity -/

section SylowEquivalenceAndRigidity

private lemma isBiCayleyPerfectCode_diag_of_finite {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) : IsBiCayleyPerfectCode (H : Set G) (H : Set G) := by
  obtain ⟨T, -, -, hT, h1T⟩ := Subgroup.exists_isTwoSidedTransversal H
  let S : Set G := T \ {1}
  have h1S : (1 : G) ∉ S := fun h ↦ h.2 rfl
  have hLS : (∅ : Set G) ∪ S ∪ {1} = T := by
    rw [Set.empty_union, Set.union_comm, ← Set.insert_eq, Set.insert_sdiff_self_of_mem h1T]
  have h1Tinv : (1 : G) ∈ T⁻¹ := by simpa using Set.inv_mem_inv.mpr h1T
  have hSinv : S⁻¹ = T⁻¹ \ {1} := by ext x; simp [S]
  have hRS : (∅ : Set G) ∪ S⁻¹ ∪ {1} = T⁻¹ := by
    rw [Set.empty_union, hSinv, Set.union_comm, ← Set.insert_eq,
      Set.insert_sdiff_self_of_mem h1Tinv]
  have hRL : (1 : G) ∉ (∅ : Set G) ∪ ∅ := by simp
  refine (isBiCayleyPerfectCode_iff _ _).mpr ⟨∅, ∅, S, Set.inv_empty, Set.inv_empty, hRL, ?_⟩
  rw [isPerfectCode_biCayley_diag_iff Set.inv_empty Set.inv_empty hRL H]
  exact ⟨h1S, by simp, by simp, hRS ▸ hT.inv.isComplement_left, hLS ▸ hT.isComplement_left⟩

/-- **Counterexample on $\mathbb{Z}/12\mathbb{Z}$ refuting sufficiency in the Sylow $2$-subgroup
reduction under `H ≤ K` alone**: for `H = ⟨ofAdd 6⟩ ≤ ⟨ofAdd 2⟩ = K` and Sylow `2`-subgroup `P` of
`Multiplicative (ZMod 12)`, `(H.subgroupOf P)_0 ∪ (K.subgroupOf P)_1` is a subgroup perfect code of
`P`, yet `H_0 ∪ K_1` is not a subgroup perfect code of `G`. -/
theorem not_isBiCayleyPerfectCode_of_sylow_le_zmod_twelve
    (P : Sylow 2 (Multiplicative (ZMod 12))) :
    let G := Multiplicative (ZMod 12)
    let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 6)
    let K : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 2)
    H ≤ K ∧
      IsBiCayleyPerfectCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P) ∧
      ¬ IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
  dsimp only
  let G := Multiplicative (ZMod 12)
  let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 6)
  let K : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 2)
  have hHK : H ≤ K := Subgroup.zpowers_le.mpr ⟨3, by decide⟩
  have hord2 : orderOf (Multiplicative.ofAdd 2 : G) = 6 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hord3 : orderOf (Multiplicative.ofAdd 3 : G) = 4 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m <;> decide⟩
  have hord6 : orderOf (Multiplicative.ofAdd 6 : G) = 2 :=
    (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m; decide⟩
  have hP_eq : (P : Subgroup G) = Subgroup.zpowers (Multiplicative.ofAdd 3) := by
    have hcardZ : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd 3 : G)) = 4 := by
      rw [Nat.card_zpowers, hord3]
    have hpZ : IsPGroup 2 (Subgroup.zpowers (Multiplicative.ofAdd 3 : G)) :=
      IsPGroup.iff_card.mpr ⟨2, hcardZ⟩
    refine le_antisymm (fun x hxP ↦ ?_) (hpZ.le_sylow_of_normal P)
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
    have hx_pow2 : x ^ (2 ^ k) = 1 := congrArg Subtype.val hk
    have hx4_pow2 : (x ^ 4) ^ (2 ^ k) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx_pow2, one_pow]
    have hx4_3 : (x ^ 4) ^ 3 = 1 := by
      obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases xa <;> decide
    have hd1 : orderOf (x ^ 4) ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr hx4_pow2
    have hd2 : orderOf (x ^ 4) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hx4_3
    have hcop : Nat.Coprime (2 ^ k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
    have hx4 : x ^ 4 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
      Nat.dvd_gcd hd1 hd2))
    obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [Subgroup.mem_zpowers_iff]
    fin_cases xa <;> first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
      | (exfalso; revert hx4; decide)
  have hHP_eq_KP : H.subgroupOf P = K.subgroupOf P := by
    refine le_antisymm (Subgroup.subgroupOf_mono P hHK) ?_
    rintro ⟨x, hxP⟩ hxK
    change x ∈ K at hxK; change x ∈ H; rw [hP_eq] at hxP
    have hx4 : x ^ 4 = 1 := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxP
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        (by decide : (Multiplicative.ofAdd 3 : G) ^ 4 = 1), one_zpow]
    have hx6 : x ^ 6 = 1 := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxK
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        (by decide : (Multiplicative.ofAdd 2 : G) ^ 6 = 1), one_zpow]
    have hx2 : x ^ 2 = 1 := by
      calc x ^ 2 = x ^ 6 * (x ^ 4)⁻¹ := by group
        _ = 1 := by rw [hx6, hx4, inv_one, mul_one]
    obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases xa
    · exact H.one_mem
    all_goals first | exact Subgroup.mem_zpowers (Multiplicative.ofAdd 6) |
      (exfalso; revert hx2; decide)
  have hperf_P : IsBiCayleyPerfectCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P) := by
    rw [hHP_eq_KP]; exact isBiCayleyPerfectCode_diag_of_finite (K.subgroupOf P)
  have hnot_G : ¬ IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
    intro hG
    obtain ⟨R, L, S, hR, hL, hRL, hperf⟩ := (isBiCayleyPerfectCode_iff _ _).mp hG
    have hcard_ne : Nat.card H ≠ Nat.card K := by
      rw [Nat.card_zpowers, Nat.card_zpowers, hord6, hord2]; decide
    have hS0 : S = ∅ :=
      eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR hL hRL hperf hcard_ne
    subst hS0
    have hsq := NormalSquareProperty.of_isPerfectCode_biCayley hR hL hRL hperf
    rw [normalSquareProperty_iff] at hsq
    obtain ⟨h, hh, hgh⟩ := hsq.1 (Multiplicative.ofAdd 3) (by simp)
      (by change (Multiplicative.ofAdd 3 : G) ^ 2 ∈ H; exact Subgroup.mem_zpowers _)
    have hh2 : h ^ 2 = 1 := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        (by decide : (Multiplicative.ofAdd 6 : G) ^ 2 = 1), one_zpow]
    rw [mul_pow, hh2, mul_one] at hgh
    revert hgh; decide
  exact ⟨hHK, hperf_P, hnot_G⟩

/-- **Connected-on-`P` counterexample on
$(\mathbb{Z}/8\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$**: for
`H = ⟨(ofAdd 4, 1)⟩ ≤ ⟨(ofAdd 4, 1), (1, ofAdd 1)⟩ = K`, `(H.subgroupOf P)_0 ∪ (K.subgroupOf P)_1`
is a perfect code in a **connected** bi-Cayley graph over `P`, yet `H_0 ∪ K_1` is not a perfect
code in any bi-Cayley graph over `G`. -/
theorem not_isBiCayleyPerfectCode_of_connected_sylow_le
    (P : Sylow 2 (Multiplicative (ZMod 8) × Multiplicative (ZMod 3))) :
    let G := Multiplicative (ZMod 8) × Multiplicative (ZMod 3)
    let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 4, 1)
    let K : Subgroup G := Subgroup.closure
      {(Multiplicative.ofAdd 4, 1), (1, Multiplicative.ofAdd 1)}
    H ≤ K ∧
      (∃ R_P L_P S_P : Set P, R_P⁻¹ = R_P ∧ L_P⁻¹ = L_P ∧ (1 : P) ∉ R_P ∪ L_P ∧
        (biCayleySum R_P L_P S_P).Connected ∧
        (biCayleySum R_P L_P S_P).IsPerfectCode
          (biCayleyCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P))) ∧
      ¬ IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
  dsimp only
  let P₀ := Multiplicative (ZMod 8)
  let G := P₀ × Multiplicative (ZMod 3)
  let u₀ : G := (Multiplicative.ofAdd 4, 1)
  let v₀ : G := (1, Multiplicative.ofAdd 1)
  let H : Subgroup G := Subgroup.zpowers u₀
  let K : Subgroup G := Subgroup.closure {u₀, v₀}
  have hHK : H ≤ K :=
    Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert u₀ _))
  have hP_eq : (P : Subgroup G) = (MonoidHom.snd P₀ (Multiplicative (ZMod 3))).ker :=
    sylow_two_prod_odd_eq_ker_snd (IsPGroup.iff_card.mpr ⟨3, by simp⟩) ⟨1, by simp⟩ P
  have hP_mem : ∀ g : G, g ∈ (P : Subgroup G) ↔ g.2 = 1 := fun g ↦ by rw [hP_eq]; rfl
  let eP : P₀ ≃* P :=
    { toFun := fun x ↦ ⟨(x, 1), (hP_mem (x, 1)).mpr rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl ((hP_mem p.1).mp p.2).symm)
      map_mul' := fun _ _ ↦ rfl }
  have hH_mem : ∀ g : G, g ∈ H ↔ (g.1 = 1 ∨ g.1 = Multiplicative.ofAdd 4) ∧ g.2 = 1 := by
    intro g; rw [Subgroup.mem_zpowers_iff]
    refine ⟨?_, fun ⟨hg1, hg2⟩ ↦ ?_⟩
    · rintro ⟨k, rfl⟩
      have hu2 : u₀ ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : u₀ ^ (m + m) = 1 := by rw [show m + m = 2 * m by ring, zpow_mul, hu2, one_zpow]
        rw [hm]; exact ⟨Or.inl rfl, rfl⟩
      · have hm : u₀ ^ (2 * m + 1) = u₀ := by
          rw [zpow_add, zpow_mul, hu2, one_zpow, one_mul, zpow_one]
        rw [hm]; exact ⟨Or.inr rfl, rfl⟩
    · rcases hg1 with h1 | h2
      · exact ⟨0, Prod.ext h1.symm hg2.symm⟩
      · exact ⟨1, by rw [zpow_one]; exact Prod.ext h2.symm hg2.symm⟩
  let K' : Subgroup G :=
    { carrier := {g : G | g.1 = 1 ∨ g.1 = Multiplicative.ofAdd 4}
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y).1 = 1 ∨ (x * y).1 = Multiplicative.ofAdd 4; rw [Prod.fst_mul]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := fun {x} hx ↦ by
        change x⁻¹.1 = 1 ∨ x⁻¹.1 = Multiplicative.ofAdd 4; rw [Prod.fst_inv]
        rcases hx with hx | hx <;> rw [hx] <;> decide }
  have hK_eq : K = K' := by
    refine le_antisymm ((Subgroup.closure_le K').mpr ?_) fun ⟨x₁, x₂⟩ hx ↦ ?_
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
    · change x₁ = 1 ∨ x₁ = Multiplicative.ofAdd 4 at hx
      have hx1_mem : (x₁, (1 : Multiplicative (ZMod 3))) ∈ K := by
        rcases hx with rfl | rfl
        · exact K.one_mem
        · exact Subgroup.subset_closure (Set.mem_insert u₀ _)
      have hx2_mem : ((1 : P₀), x₂) ∈ K := by
        obtain ⟨za, rfl⟩ := Multiplicative.ofAdd.surjective x₂
        have hv : v₀ ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have hv2 : ((1 : P₀), Multiplicative.ofAdd 2) ∈ K :=
          (by decide : v₀ ^ 2 = ((1 : P₀), Multiplicative.ofAdd 2)) ▸ K.pow_mem hv 2
        fin_cases za <;> [exact K.one_mem; exact hv; exact hv2]
      have hprod : (x₁, (1 : Multiplicative (ZMod 3))) * ((1 : P₀), x₂) = (x₁, x₂) :=
        Prod.ext (mul_one x₁) (one_mul x₂)
      exact hprod ▸ K.mul_mem hx1_mem hx2_mem
  have hHP_eq_KP : H.subgroupOf P = K.subgroupOf P := by
    refine le_antisymm (Subgroup.subgroupOf_mono P hHK) ?_
    rintro ⟨g, hgP⟩ hgK
    change g ∈ K at hgK; change g ∈ H; rw [hK_eq] at hgK
    exact (hH_mem g).mpr ⟨hgK, (hP_mem g).mp hgP⟩
  let H₀ : Subgroup P₀ := Subgroup.zpowers (Multiplicative.ofAdd 4)
  let S₀ : Set P₀ := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3}
  have hH₀_mem : ∀ x : P₀, x ∈ H₀ ↔ x = 1 ∨ x = Multiplicative.ofAdd 4 := by
    intro x; rw [Subgroup.mem_zpowers_iff]
    refine ⟨?_, fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) fun h ↦ ⟨1, by simpa using h.symm⟩⟩
    rintro ⟨k, rfl⟩
    have h42 : (Multiplicative.ofAdd 4 : P₀) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl (by rw [show m + m = 2 * m by ring, zpow_mul, h42, one_zpow])
    · exact Or.inr (by rw [zpow_add, zpow_mul, h42, one_zpow, one_mul, zpow_one])
  have hperf₀ : (biCayleySum (∅ : Set P₀) ∅ S₀).IsPerfectCode
      (biCayleyCode (H₀ : Set P₀) (H₀ : Set P₀)) := by
    have hRL0 : (1 : P₀) ∉ (∅ : Set P₀) ∪ ∅ := by simp
    have hcomp_LS : Subgroup.IsComplement ((∅ : Set P₀) ∪ S₀ ∪ {1}) (H₀ : Set P₀) := by
      rw [← isLeftTransversalIn_univ_iff_isComplement,
        isLeftTransversalIn_iff_injOn_mul]
      refine ⟨?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
      · rintro ⟨t₁, h₁⟩ ⟨ht₁, hh₁⟩ ⟨t₂, h₂⟩ ⟨ht₂, hh₂⟩ (hmul : t₁ * h₁ = t₂ * h₂)
        change h₁ ∈ H₀ at hh₁; change h₂ ∈ H₀ at hh₂
        rw [hH₀_mem] at hh₁ hh₂
        simp only [S₀, Set.mem_union, Set.mem_empty_iff_false, Set.mem_insert_iff,
          Set.mem_singleton_iff, false_or] at ht₁ ht₂
        rcases ht₁ with (rfl | rfl | rfl) | rfl <;>
          rcases ht₂ with (rfl | rfl | rfl) | rfl <;>
          rcases hh₁ with rfl | rfl <;> rcases hh₂ with rfl | rfl <;>
          revert hmul <;> decide
      · obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
        simp only [Set.mem_mul, S₀, Set.mem_union, Set.mem_empty_iff_false,
          Set.mem_insert_iff, Set.mem_singleton_iff, false_or, SetLike.mem_coe, hH₀_mem]
        fin_cases xa
        exacts [⟨1, Or.inr rfl, 1, Or.inl rfl, by decide⟩,
          ⟨.ofAdd 1, Or.inl (Or.inl rfl), 1, Or.inl rfl, by decide⟩,
          ⟨.ofAdd 2, Or.inl (Or.inr (Or.inl rfl)), 1, Or.inl rfl, by decide⟩,
          ⟨.ofAdd 3, Or.inl (Or.inr (Or.inr rfl)), 1, Or.inl rfl, by decide⟩,
          ⟨1, Or.inr rfl, .ofAdd 4, Or.inr rfl, by decide⟩,
          ⟨.ofAdd 1, Or.inl (Or.inl rfl), .ofAdd 4, Or.inr rfl, by decide⟩,
          ⟨.ofAdd 2, Or.inl (Or.inr (Or.inl rfl)), .ofAdd 4, Or.inr rfl, by decide⟩,
          ⟨.ofAdd 3, Or.inl (Or.inr (Or.inr rfl)), .ofAdd 4, Or.inr rfl, by decide⟩]
    have hinv_eq : ((∅ : Set P₀) ∪ S₀ ∪ {1})⁻¹ = (∅ : Set P₀) ∪ S₀⁻¹ ∪ {1} := by ext x; simp
    rw [isPerfectCode_biCayley_diag_iff Set.inv_empty Set.inv_empty hRL0 H₀]
    exact ⟨by simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff]; decide,
      by simp, by simp,
      hinv_eq ▸ Subgroup.isComplement_inv_left.mpr
        (Subgroup.isComplement_comm_of_normal.mp hcomp_LS),
      hcomp_LS⟩
  have hconn₀ : (biCayleySum (∅ : Set P₀) ∅ S₀).Connected := by
    let g₁ : P₀ := Multiplicative.ofAdd 1
    have hstep : ∀ x : P₀,
        (biCayleySum (∅ : Set P₀) ∅ S₀).Reachable (Sum.inl x) (Sum.inl (g₁ * x)) := fun x ↦ by
      have h1 : (biCayleySum (∅ : Set P₀) ∅ S₀).Adj (Sum.inl x)
          (Sum.inr (Multiplicative.ofAdd 2 * x)) := by
        rw [biCayleySum_adj_inl_inr, mul_inv_cancel_right]; simp [S₀]
      have h2 : (biCayleySum (∅ : Set P₀) ∅ S₀).Adj (Sum.inr (Multiplicative.ofAdd 2 * x))
          (Sum.inl (g₁ * x)) := by
        rw [biCayleySum_adj_inr_inl]
        have heq : Multiplicative.ofAdd 2 * x * (g₁ * x)⁻¹ = g₁ := by
          rw [mul_inv_rev, ← mul_assoc, mul_assoc _ x x⁻¹, mul_inv_cancel, mul_one]; decide
        rw [heq]; simp [S₀, g₁]
      exact h1.reachable.trans h2.reachable
    have hreach_pow : ∀ n : ℕ,
        (biCayleySum (∅ : Set P₀) ∅ S₀).Reachable (Sum.inl 1) (Sum.inl (g₁ ^ n)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ']; exact ih.trans (hstep (g₁ ^ n))
    have hreach_inl :
        ∀ x : P₀, (biCayleySum (∅ : Set P₀) ∅ S₀).Reachable (Sum.inl 1) (Sum.inl x) := by
      intro x; obtain ⟨xa, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases xa
      exacts [hreach_pow 0, hreach_pow 1, hreach_pow 2, hreach_pow 3,
        hreach_pow 4, hreach_pow 5, hreach_pow 6, hreach_pow 7]
    rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 1, ?_⟩
    rintro (x | x)
    · exact hreach_inl x
    · refine (hreach_inl (g₁⁻¹ * x)).trans (Adj.reachable ?_)
      rw [biCayleySum_adj_inl_inr, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      simp [S₀, g₁]
  let S_P : Set P := eP '' S₀
  let isoP : biCayleySum (∅ : Set P₀) ∅ S₀ ≃g biCayleySum (∅ : Set P) ∅ S_P :=
    { toEquiv := eP.toEquiv.sumCongr eP.toEquiv
      map_rel_iff' := by
        rintro (x | x) (y | y)
        · change (biCayleySum (∅ : Set P) ∅ S_P).Adj (Sum.inl (eP x)) (Sum.inl (eP y)) ↔
            (biCayleySum (∅ : Set P₀) ∅ S₀).Adj (Sum.inl x) (Sum.inl y)
          rw [biCayleySum_adj_inl_inl _ _ Set.inv_empty (Set.notMem_empty 1),
            biCayleySum_adj_inl_inl _ _ Set.inv_empty (Set.notMem_empty 1)]; simp
        · change (biCayleySum (∅ : Set P) ∅ S_P).Adj (Sum.inl (eP x)) (Sum.inr (eP y)) ↔ _
          rw [biCayleySum_adj_inl_inr, biCayleySum_adj_inl_inr, ← map_inv, ← map_mul]
          exact eP.injective.mem_set_image
        · change (biCayleySum (∅ : Set P) ∅ S_P).Adj (Sum.inr (eP x)) (Sum.inl (eP y)) ↔ _
          rw [biCayleySum_adj_inr_inl, biCayleySum_adj_inr_inl, ← map_inv, ← map_mul]
          exact eP.injective.mem_set_image
        · change (biCayleySum (∅ : Set P) ∅ S_P).Adj (Sum.inr (eP x)) (Sum.inr (eP y)) ↔
            (biCayleySum (∅ : Set P₀) ∅ S₀).Adj (Sum.inr x) (Sum.inr y)
          rw [biCayleySum_adj_inr_inr _ _ Set.inv_empty (Set.notMem_empty 1),
            biCayleySum_adj_inr_inr _ _ Set.inv_empty (Set.notMem_empty 1)]; simp }
  have himg_code : isoP '' biCayleyCode (H₀ : Set P₀) (H₀ : Set P₀) =
      biCayleyCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P) := by
    rw [hHP_eq_KP]
    ext (p | p)
    · simp only [inl_mem_biCayleyCode, Set.mem_image, Sum.exists]
      refine ⟨?_, fun hpK ↦ Or.inl ⟨eP.symm p, ?_, congrArg Sum.inl (eP.apply_symm_apply p)⟩⟩
      · rintro (⟨x, hx, heq⟩ | ⟨x, _, heq⟩)
        · have hp_eq : eP x = p := Sum.inl.inj heq
          subst hp_eq
          change (x, (1 : Multiplicative (ZMod 3))) ∈ K
          rw [hK_eq]; exact (hH₀_mem x).mp hx
        · cases heq
      · change p.1 ∈ K at hpK; rw [hK_eq] at hpK; exact (hH₀_mem p.1.1).mpr hpK
    · simp only [inr_mem_biCayleyCode, Set.mem_image, Sum.exists]
      refine ⟨?_, fun hpK ↦ Or.inr ⟨eP.symm p, ?_, congrArg Sum.inr (eP.apply_symm_apply p)⟩⟩
      · rintro (⟨x, _, heq⟩ | ⟨x, hx, heq⟩)
        · cases heq
        · have hp_eq : eP x = p := Sum.inr.inj heq
          subst hp_eq
          change (x, (1 : Multiplicative (ZMod 3))) ∈ K
          rw [hK_eq]; exact (hH₀_mem x).mp hx
      · change p.1 ∈ K at hpK; rw [hK_eq] at hpK; exact (hH₀_mem p.1.1).mpr hpK
  have hperf_P : (biCayleySum (∅ : Set P) ∅ S_P).IsPerfectCode
      (biCayleyCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P)) := by
    rw [← himg_code]; exact isoP.isPerfectCode_image_iff.mpr hperf₀
  have hconn_P : (biCayleySum (∅ : Set P) ∅ S_P).Connected := isoP.connected_iff.mp hconn₀
  have hnot_G : ¬ IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
    intro hG
    obtain ⟨R, L, S, hR, hL, hRL, hperf⟩ := (isBiCayleyPerfectCode_iff _ _).mp hG
    have hcardH : Nat.card H = 2 := by
      have hord : orderOf u₀ = 2 :=
        (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hmlt ↦ by interval_cases m; decide⟩
      rw [Nat.card_zpowers, hord]
    have hcardK : Nat.card K = 6 := by
      rw [hK_eq]
      let φ : Fin 2 × Multiplicative (ZMod 3) → K' := fun p ↦
        ⟨(if p.1 = 0 then 1 else .ofAdd 4, p.2),
          by obtain ⟨i, _⟩ := p; fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
      have hbij : Function.Bijective φ := ⟨by
          rintro ⟨i₁, z₁⟩ ⟨i₂, z₂⟩ heq
          have hv := Subtype.ext_iff.mp heq
          have hf : (if i₁ = 0 then (1 : P₀) else .ofAdd 4) =
              if i₂ = 0 then 1 else .ofAdd 4 := congrArg Prod.fst hv
          have hs : z₁ = z₂ := congrArg Prod.snd hv
          subst hs
          fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (exfalso; revert hf; decide),
        fun ⟨⟨x₁, x₂⟩, hx⟩ ↦ by
          change x₁ = 1 ∨ x₁ = .ofAdd 4 at hx
          rcases hx with rfl | rfl
          · exact ⟨(0, x₂), rfl⟩
          · exact ⟨(1, x₂), rfl⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod]; simp
    have hS0 : S = ∅ :=
      eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR hL hRL hperf
        (by rw [hcardH, hcardK]; decide)
    subst hS0
    have hsq := NormalSquareProperty.of_isPerfectCode_biCayley hR hL hRL hperf
    rw [normalSquareProperty_iff] at hsq
    obtain ⟨h, hh, hgh⟩ := hsq.1 (Multiplicative.ofAdd 2, 1) (by simp)
      ((hH_mem _).mpr ⟨Or.inr (by decide), rfl⟩)
    obtain ⟨hh1, _⟩ := (hH_mem h).mp hh
    have hf : (Multiplicative.ofAdd 2 * h.1) ^ 2 = 1 := congrArg Prod.fst hgh
    rcases hh1 with heq | heq <;> (rw [heq] at hf; revert hf; decide)
  exact ⟨hHK, ⟨∅, ∅, S_P, Set.inv_empty, Set.inv_empty, by simp, hconn_P, hperf_P⟩, hnot_G⟩

private noncomputable def sylowProjHom {G : Type*} [CommGroup G] [Finite G] (P : Sylow 2 G)
    {Q : Subgroup G} (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) : G →* P :=
  let eTop := infSylowProdInfHallEquiv P hQ ⊤
  let toTop : G ≃* ↥(⊤ : Subgroup G) := Subgroup.topEquiv.symm
  let toP : ↥((⊤ : Subgroup G) ⊓ (P : Subgroup G)) →* P :=
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  toP.comp ((MonoidHom.fst _ _).comp (eTop.symm.toMonoidHom.comp toTop.toMonoidHom))

private lemma sylowProjHom_coe {G : Type*} [CommGroup G] [Finite G] (P : Sylow 2 G)
    {Q : Subgroup G} (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (p : P) :
    sylowProjHom P hQ (p : G) = p := by
  let eTop := infSylowProdInfHallEquiv P hQ ⊤
  let x : ↥((⊤ : Subgroup G) ⊓ (P : Subgroup G)) × ↥((⊤ : Subgroup G) ⊓ Q) :=
    (⟨p.1, Subgroup.mem_top p.1, p.2⟩, 1)
  have hx : eTop x = ⟨p.1, Subgroup.mem_top p.1⟩ := Subtype.ext (mul_one (p : G))
  have hsymm : eTop.symm ⟨p.1, Subgroup.mem_top p.1⟩ = x :=
    eTop.injective (by rw [eTop.apply_symm_apply, hx])
  exact Subtype.ext (congrArg (fun z ↦ (z.1 : G)) hsymm)

private lemma inv_coe_sylowProjHom_mul_mem {G : Type*} [CommGroup G] [Finite G] (P : Sylow 2 G)
    {Q : Subgroup G} (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) (g : G) :
    ((sylowProjHom P hQ g : P) : G)⁻¹ * g ∈ Q := by
  let eTop := infSylowProdInfHallEquiv P hQ ⊤
  let pair := eTop.symm ⟨g, Subgroup.mem_top g⟩
  have hmul : (pair.1 : G) * (pair.2 : G) = g :=
    congrArg Subtype.val (eTop.apply_symm_apply ⟨g, Subgroup.mem_top g⟩)
  have hp_eq : ((sylowProjHom P hQ g : P) : G) = (pair.1 : G) := rfl
  rw [hp_eq, ← hmul, inv_mul_cancel_left]
  exact pair.2.2.2

private lemma sylowProjHom_mem_subgroupOf {G : Type*} [CommGroup G] [Finite G] (P : Sylow 2 G)
    {Q : Subgroup G} (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ) {N : Subgroup G} {x : G}
    (hx : x ∈ N) : sylowProjHom P hQ x ∈ N.subgroupOf P := by
  let pair := (infSylowProdInfHallEquiv P hQ N).symm ⟨x, hx⟩
  have hmul : (pair.1 : G) * (pair.2 : G) = x :=
    congrArg Subtype.val ((infSylowProdInfHallEquiv P hQ N).apply_symm_apply ⟨x, hx⟩)
  have hq0 : sylowProjHom P hQ (pair.2 : G) = 1 := by
    let eTop := infSylowProdInfHallEquiv P hQ ⊤
    let y : ↥((⊤ : Subgroup G) ⊓ (P : Subgroup G)) × ↥((⊤ : Subgroup G) ⊓ Q) :=
      (1, ⟨pair.2.1, Subgroup.mem_top _, pair.2.2.2⟩)
    have hy : eTop y = ⟨pair.2.1, Subgroup.mem_top _⟩ := Subtype.ext (one_mul _)
    have hsymm : eTop.symm ⟨pair.2.1, Subgroup.mem_top _⟩ = y :=
      eTop.injective (by rw [eTop.apply_symm_apply, hy])
    exact Subtype.ext (congrArg (fun z ↦ (z.1 : G)) hsymm)
  have hp_eq : sylowProjHom P hQ x = ⟨pair.1.1, pair.1.2.2⟩ := by
    rw [← hmul, map_mul, hq0, mul_one]
    exact sylowProjHom_coe P hQ ⟨pair.1.1, pair.1.2.2⟩
  rw [hp_eq]
  exact pair.1.2.1

/-- **Repaired Sylow `2`-subgroup reduction under equal Hall `2'`-intersection cardinalities**:
in a finite abelian group `G` with Sylow `2`-subgroup `P` and Hall `2'`-subgroup `Q`, if
`Nat.card ↥(H ⊓ Q) = Nat.card ↥(K ⊓ Q)`, then `H_0 ∪ K_1` is a subgroup perfect code of `G` if and
only if `(H.subgroupOf P)_0 ∪ (K.subgroupOf P)_1` is a subgroup perfect code of `P`. -/
theorem isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) {Q : Subgroup G} (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ)
    {H K : Subgroup G} (hcardQ : Nat.card ↥(H ⊓ Q) = Nat.card ↥(K ⊓ Q)) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) ↔
      IsBiCayleyPerfectCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P) := by
  refine ⟨isBiCayleyPerfectCode_subgroupOf_sylow P, fun hP ↦ ?_⟩
  let H_P : Subgroup P := H.subgroupOf P
  let K_P : Subgroup P := K.subgroupOf P
  obtain ⟨A_P, hAP_H, hAP_K, hAP_inv, hAP_one, hcardP, hsqHP, hsqKP⟩ :=
    (isBiCayleyPerfectCode_normal_iff_exists_crossSet H_P K_P).mp hP
  let π := sylowProjHom P hQ
  let A : Set G := π ⁻¹' A_P
  have hAH : A * (H : Set G) = A := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, H.one_mem, mul_one x⟩
    rintro _ ⟨a, ha, h, hh, rfl⟩
    change π (a * h) ∈ A_P
    rw [map_mul, ← hAP_H]
    exact Set.mul_mem_mul ha (sylowProjHom_mem_subgroupOf P hQ hh)
  have hAK : A * (K : Set G) = A := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, K.one_mem, mul_one x⟩
    rintro _ ⟨a, ha, k, hk, rfl⟩
    change π (a * k) ∈ A_P
    rw [map_mul, ← hAP_K]
    exact Set.mul_mem_mul ha (sylowProjHom_mem_subgroupOf P hQ hk)
  have hA_inv : A⁻¹ = A := by
    ext x; change π x⁻¹ ∈ A_P ↔ π x ∈ A_P; rw [map_inv, ← Set.mem_inv, hAP_inv]
  have hA_one : (1 : G) ∉ A := by change π 1 ∉ A_P; rw [map_one]; exact hAP_one
  have hcardG : A.Nonempty → Nat.card H = Nat.card K := by
    rintro ⟨a, ha⟩
    have hHP_KP : Nat.card H_P = Nat.card K_P := hcardP ⟨π a, ha⟩
    have hinfP : Nat.card ↥(H ⊓ (P : Subgroup G)) = Nat.card ↥(K ⊓ (P : Subgroup G)) := by
      rw [← Nat.card_congr (subgroupOfInfEquiv H P).toEquiv,
        ← Nat.card_congr (subgroupOfInfEquiv K P).toEquiv]
      exact hHP_KP
    exact (card_eq_iff_card_inf_sylow_two_and_hall_two_compl P hQ H K).mpr
      ⟨hinfP, hcardQ⟩
  have hlift_sq : ∀ (N : Subgroup G),
      (∀ p ∉ A_P, p ^ 2 ∈ N.subgroupOf P → ∃ n ∈ N.subgroupOf P, (p * n) ^ 2 = 1) →
      ∀ g ∉ A, g ^ 2 ∈ N → ∃ n ∈ N, (g * n) ^ 2 = 1 := by
    intro N hsqN g hgA hg2
    let p : P := π g
    let q : G := (p : G)⁻¹ * g
    have hpq : (p : G) * q = g := mul_inv_cancel_left (p : G) g
    have hqQ : q ∈ Q := inv_coe_sylowProjHom_mul_mem P hQ g
    have hp2_N : p ^ 2 ∈ N.subgroupOf P := by
      rw [(map_pow π g 2).symm]
      exact sylowProjHom_mem_subgroupOf P hQ hg2
    obtain ⟨np, hnpN, hp_sq⟩ := hsqN p hgA hp2_N
    have hq2_N : q ^ 2 ∈ N := by
      have hp2_mem : ((p : G) ^ 2) ∈ N := hp2_N
      have hq2_eq : q ^ 2 = ((p : G) ^ 2)⁻¹ * g ^ 2 :=
        eq_inv_mul_of_mul_eq (by rw [← mul_pow, hpq])
      rw [hq2_eq]
      exact N.mul_mem (N.inv_mem hp2_mem) hg2
    have hodd_q : Odd (orderOf q) := by
      have hQ_eq := isHallPiSubgroup_two_compl_iff.mp hQ
      exact mem_piCore_two_compl_iff_odd_orderOf.mp (hQ_eq ▸ hqQ)
    obtain ⟨m, hm⟩ := hodd_q
    have hq_inv_N : q⁻¹ ∈ N := by
      have hq_pow : (q ^ 2) ^ m * q = 1 := by
        rw [← pow_mul, ← pow_succ, ← hm, pow_orderOf_eq_one]
      rw [(eq_inv_of_mul_eq_one_left hq_pow).symm]
      exact N.pow_mem hq2_N m
    refine ⟨(np : G) * q⁻¹, N.mul_mem hnpN hq_inv_N, ?_⟩
    have hprod : g * ((np : G) * q⁻¹) = (p : G) * (np : G) := by
      calc g * ((np : G) * q⁻¹) = ((p : G) * q) * ((np : G) * q⁻¹) := by rw [hpq]
        _ = ((p : G) * (np : G)) * (q * q⁻¹) := mul_mul_mul_comm _ _ _ _
        _ = (p : G) * (np : G) := by rw [mul_inv_cancel, mul_one]
    rw [hprod]
    exact congrArg Subtype.val hp_sq
  exact (isBiCayleyPerfectCode_normal_iff_exists_crossSet H K).mpr
    ⟨A, hAH, hAK, hA_inv, hA_one, hcardG, hlift_sq H hsqHP, hlift_sq K hsqKP⟩

/-- **Repaired Sylow `2`-subgroup equivalence for nested subgroups `H ≤ K`**: in a finite abelian
group `G` with Sylow `2`-subgroup `P` and Hall `2'`-subgroup `Q`, when `H ≤ K` and `K ⊓ Q ≤ H`
(equivalently `H ⊓ Q = K ⊓ Q`), `H_0 ∪ K_1` is a subgroup perfect code of `G` if and only if
`(H.subgroupOf P)_0 ∪ (K.subgroupOf P)_1` is a subgroup perfect code of `P`. -/
theorem isBiCayleyPerfectCode_iff_sylow_of_le_of_inf_hall_eq {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) {Q : Subgroup G} (hQ : Q.IsHallPiSubgroup ({2} : Set ℕ)ᶜ)
    {H K : Subgroup G} (hHK : H ≤ K) (hKQ : K ⊓ Q ≤ H) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) ↔
      IsBiCayleyPerfectCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P) := by
  have hinfQ : H ⊓ Q = K ⊓ Q := le_antisymm (inf_le_inf_right Q hHK) (le_inf hKQ inf_le_right)
  exact isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq P hQ (by rw [hinfQ])

private lemma exists_isPerfectCode_biCayley_empty_iff_leftCayley {M : Type*} [Group M]
    (U V : Subgroup M) :
    (∃ R L : Set M, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : M) ∉ R ∪ L ∧
      (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (U : Set M) (V : Set M))) ↔
    (∃ R : Set M, R⁻¹ = R ∧ (1 : M) ∉ R ∧ (leftCayley R).IsPerfectCode (U : Set M)) ∧
      (∃ L : Set M, L⁻¹ = L ∧ (1 : M) ∉ L ∧ (leftCayley L).IsPerfectCode (V : Set M)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨R, L, hR, hL, hRL, hperf⟩
    rw [biCayleySum_empty, isPerfectCode_sum_iff, preimage_inl_biCayleyCode,
      preimage_inr_biCayleyCode] at hperf
    exact ⟨⟨R, hR, fun h ↦ hRL (Set.mem_union_left _ h), hperf.1⟩,
      ⟨L, hL, fun h ↦ hRL (Set.mem_union_right _ h), hperf.2⟩⟩
  · rintro ⟨⟨R, hR, h1R, hpU⟩, ⟨L, hL, h1L, hpV⟩⟩
    refine ⟨R, L, hR, hL, fun h ↦ h.elim h1R h1L, ?_⟩
    rw [biCayleySum_empty, isPerfectCode_sum_iff, preimage_inl_biCayleyCode,
      preimage_inr_biCayleyCode]
    exact ⟨hpU, hpV⟩

/-- **Unconditional Sylow `2`-subgroup characterization for arbitrary subgroups of a finite
abelian group**: for any subgroups `H, K ≤ G` of a finite abelian group `G` with Sylow
`2`-subgroup `P`, `H_0 ∪ K_1` is a subgroup perfect code of `G` if and only if either
`Nat.card ↥(H ⊓ Subgroup.piCore {2}ᶜ G) = Nat.card ↥(K ⊓ Subgroup.piCore {2}ᶜ G)` and
`(H.subgroupOf P)_0 ∪
(K.subgroupOf P)_1` is a subgroup perfect code of `P`, or `(H.subgroupOf P)_0 ∪
(K.subgroupOf P)_1` occurs as a perfect code in an empty-cross-set bi-Cayley graph
`biCayleySum R_P L_P ∅` over `P`. -/
theorem isBiCayleyPerfectCode_abelian_iff_sylow {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (H K : Subgroup G) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) ↔
      (Nat.card ↥(H ⊓ Subgroup.piCore ({2} : Set ℕ)ᶜ G) =
          Nat.card ↥(K ⊓ Subgroup.piCore ({2} : Set ℕ)ᶜ G) ∧
        IsBiCayleyPerfectCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P)) ∨
      (∃ R_P L_P : Set P, R_P⁻¹ = R_P ∧ L_P⁻¹ = L_P ∧ (1 : P) ∉ R_P ∪ L_P ∧
        (biCayleySum R_P L_P ∅).IsPerfectCode
          (biCayleyCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P))) := by
  have hQ : (Subgroup.piCore ({2} : Set ℕ)ᶜ G).IsHallPiSubgroup ({2} : Set ℕ)ᶜ :=
    isHallPiSubgroup_two_compl_iff.mpr rfl
  have hempty_iff :
      (∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) ↔
      (∃ R_P L_P : Set P, R_P⁻¹ = R_P ∧ L_P⁻¹ = L_P ∧ (1 : P) ∉ R_P ∪ L_P ∧
        (biCayleySum R_P L_P ∅).IsPerfectCode
          (biCayleyCode (H.subgroupOf P : Set P) (K.subgroupOf P : Set P))) := by
    rw [exists_isPerfectCode_biCayley_empty_iff_leftCayley H K,
      exists_isPerfectCode_biCayley_empty_iff_leftCayley (H.subgroupOf P) (K.subgroupOf P),
      exists_isPerfectCode_leftCayley_iff_sylow P H,
      exists_isPerfectCode_leftCayley_iff_sylow P K]
  refine ⟨fun hG ↦ ?_, fun hdisj ↦ ?_⟩
  · by_cases hcardQ :
        Nat.card ↥(H ⊓ Subgroup.piCore ({2} : Set ℕ)ᶜ G) =
          Nat.card ↥(K ⊓ Subgroup.piCore ({2} : Set ℕ)ᶜ G)
    · exact Or.inl ⟨hcardQ, isBiCayleyPerfectCode_subgroupOf_sylow P hG⟩
    · right
      have hcard_ne : Nat.card H ≠ Nat.card K := fun heq ↦
        hcardQ ((card_eq_iff_card_inf_sylow_two_and_hall_two_compl P hQ H K).mp heq).2
      obtain ⟨R, L, S, hR, hL, hRL, hperf⟩ := (isBiCayleyPerfectCode_iff _ _).mp hG
      have hS0 := eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR hL hRL hperf hcard_ne
      subst hS0
      exact hempty_iff.mp ⟨R, L, hR, hL, hRL, hperf⟩
  · rcases hdisj with ⟨hcardQ, hP⟩ | hemptyP
    · exact (isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq P hQ hcardQ).mpr hP
    · obtain ⟨R, L, hR, hL, hRL, hperf⟩ := hempty_iff.mpr hemptyP
      exact (isBiCayleyPerfectCode_iff _ _).mpr ⟨R, L, ∅, hR, hL, hRL, hperf⟩

/-- **Nested normal-subgroup rigidity under nonempty inverse-closed `S`**: in any group `G`, if
`H, K ⊴ G` are normal subgroups with `H ≤ K` and `H_0 ∪ K_1` is a perfect code in
`biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`) with `S.Nonempty` and `S⁻¹ = S`, then
`H = K`. -/
theorem eq_of_le_of_isPerfectCode_biCayley_normal_of_inv_eq_self {G : Type*} [Group G]
    {R L S : Set G} {H K : Subgroup G} [H.Normal] [K.Normal]
    (hHK : H ≤ K) (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    (hS_ne : S.Nonempty) (hS_inv : S⁻¹ = S)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    H = K := by
  have hS_adm := mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode hperf
  rw [mem_admissibleCrossSets_iff] at hS_adm
  obtain ⟨_, hSK, _⟩ := hS_adm
  obtain ⟨heq, _⟩ := inv_mul_eq_mul_of_isPerfectCode_biCayley_normal hR hL hRL hperf
  rw [hS_inv] at hSK heq
  obtain ⟨s, hs⟩ := hS_ne
  refine le_antisymm hHK fun k hk ↦ ?_
  have hmem : s * k ∈ S * (H : Set G) := heq ▸ Set.mul_mem_mul hs hk
  obtain ⟨s', hs', h, hh, hmul⟩ := Set.mem_mul.mp hmem
  have hpair := hSK.injOn_mul (x₁ := (s', h)) (x₂ := (s, k)) ⟨hs', hHK hh⟩ ⟨hs, hk⟩ hmul
  have hk_eq : h = k := congrArg Prod.snd hpair
  exact hk_eq ▸ hh

/-- **Abelian nested-subgroup rigidity under nonempty inverse-closed `S`**: in any abelian group
`G`, if `H ≤ K` and `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`,
`1 ∉ R ∪ L`) with `S.Nonempty` and `S⁻¹ = S`, then `H = K`. -/
theorem eq_of_le_of_isPerfectCode_biCayley_of_inv_eq_self {G : Type*} [CommGroup G]
    {R L S : Set G} {H K : Subgroup G}
    (hHK : H ≤ K) (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    (hS_ne : S.Nonempty) (hS_inv : S⁻¹ = S)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    H = K :=
  eq_of_le_of_isPerfectCode_biCayley_normal_of_inv_eq_self hHK hR hL hRL hS_ne hS_inv hperf

/-- **Finite-abelian nested-subgroup rigidity under arbitrary nonempty `S`** (dropping `S⁻¹ = S`):
in a finite abelian group `G`, if `H ≤ K` and `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S`
(`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`) with `S.Nonempty`, then `H = K`. -/
theorem eq_of_le_of_isPerfectCode_biCayley_of_nonempty {G : Type*} [CommGroup G] [Finite G]
    {R L S : Set G} {H K : Subgroup G}
    (hHK : H ≤ K) (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    (hS_ne : S.Nonempty)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    H = K := by
  have hcard_eq : Nat.card H = Nat.card K := by
    by_contra hne
    have hS0 := eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR hL hRL hperf hne
    obtain ⟨s, hs⟩ := hS_ne
    exact Set.notMem_empty s (hS0 ▸ hs)
  exact Subgroup.eq_of_le_of_card_ge hHK (le_of_eq hcard_eq.symm)

end SylowEquivalenceAndRigidity

end Papers.arxiv_2610_16235
