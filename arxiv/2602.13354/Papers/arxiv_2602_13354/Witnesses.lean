module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Wenhua Zhao, "An affirmative
   answer to a question on connectivity of p-subgroup posets with irreducible characters",
   arXiv:2602.13354v1, https://arxiv.org/abs/2602.13354. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13354.Connectivity
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Concrete $p$-Group Witnesses and Non-$p$-Group Counterexamples

This module instantiates the main results of `arXiv:2602.13354v1` on concrete non-abelian finite
$p$-groups and provides compiling counterexamples documenting the omitted `IsPGroup p G`
hypothesis in Theorems 2.1 (`An_affirmative_answer.tex:272-274`) and 2.2
(`An_affirmative_answer.tex:297-299`):

* **Connected non-abelian witness (`DihedralGroup 4`, $p = 2, e = 0$)**:
  `intersectionOrderSucc_dihedral4_two_zero_eq_bot` and `posetIsConnected_dihedral4_two_zero`
  verify that $I = \bigcap_{|H| = 2} H = 1$ in $D_4$ ($|D_4| = 8$), so $\Gamma_{2,0}(D_4)$ is
  connected by Theorem 2.3 (`posetIsConnected_iff_intersectionOrderSucc_eq_bot`).
* **Disconnected non-abelian witness (`DihedralGroup 4`, $p = 2, e = 1$)**:
  `r_two_mem_intersectionOrderSucc_dihedral4_two_one` and
  `not_posetIsConnected_dihedral4_two_one` verify that $r^2 \in I = \bigcap_{|H| = 4} H$ in $D_4$,
  so $I \ne 1$ and $\Gamma_{2,1}(D_4)$ is disconnected by Theorem 2.3.
* **Question 2 ($e \ge 2$) non-abelian witness (`DihedralGroup 8`, $p = 2, e = 2$)**:
  `not_posetIsConnected_dihedral8_two_two` verifies that $r^4 \in I = \bigcap_{|H| = 8} H$ in
  $D_8$ ($|D_8| = 16$), so $I \ne 1$ and $\Gamma_{2,2}(D_8)$ is disconnected by Theorem 2.3.
* **Direct witnesses for Lemma 2.1 and Theorems 2.1–2.2 (`DihedralGroup 4`)**:
  `piZero_dihedral4_witness_lemma_2_1`, `connectedInPoset_dihedral4_witness_theorem_2_1`, and
  `connectedInPoset_dihedral4_witness_theorem_2_2` instantiate all hypotheses of Lemma 2.1,
  Theorem 2.1, and Theorem 2.2 on distinct proper subgroups of the non-abelian $2$-group $D_4$.
* **Counterexamples without `IsPGroup p G` (`DihedralGroup 3`, $p = 2, e = 0$)**:
  `dihedral3_counterexample_theorems_2_1_and_2_2` and
  `dihedral3_counterexample_theorem_2_2_chain` construct $H = \langle sr_0 \rangle$ and
  $K = \langle sr_1 \rangle$ in $\mathcal{S}_{2,0}(D_3)$ ($|D_3| = 6$, not a $2$-group) with
  trivial characters $\alpha, \beta$ satisfying $[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0$,
  and prove that $(H, \alpha)$ and $(K, \beta)$ are **not** connected in $\Gamma_{2,0}(D_3)$.

## Source correspondence

* Lemma 2.1, Theorems 2.1, 2.2, and 2.3 in `An_affirmative_answer.tex`
  (Section 2, lines 263–407).

## Formalization notes

* Demonstrates on `DihedralGroup 3` why `IsPGroup p G` is required in Theorems 2.1
  (`An_affirmative_answer.tex:273`) and 2.2 (`An_affirmative_answer.tex:298`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_13354

open TauCeti

section IntendedDomainWitnesses

/-- `DihedralGroup 4` is a finite $2$-group of order $8 = 2^3$. -/
theorem isPGroup_dihedral4 : IsPGroup 2 (DihedralGroup 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.of_card (n := 3) ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- In `DihedralGroup 4`, the intersection of all subgroups of order $2$ is trivial (`⊥`). -/
theorem intersectionOrderSucc_dihedral4_two_zero_eq_bot :
    intersectionOrderSucc 2 0 (DihedralGroup 4) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hmem := mem_intersectionOrderSucc_iff.mp hg
  let H₀ := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))
  let H₁ := Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4))
  have hord₀ : orderOf (DihedralGroup.sr (0 : ZMod 4)) = 2 :=
    DihedralGroup.orderOf_sr 0
  have hord₁ : orderOf (DihedralGroup.sr (1 : ZMod 4)) = 2 :=
    DihedralGroup.orderOf_sr 1
  have hcard₀ : Nat.card H₀ = 2 ^ (0 + 1) := by
    rw [Nat.card_zpowers, hord₀]
    norm_num
  have hcard₁ : Nat.card H₁ = 2 ^ (0 + 1) := by
    rw [Nat.card_zpowers, hord₁]
    norm_num
  have hg₀ : g ∈ H₀ := hmem H₀ hcard₀
  have hg₁ : g ∈ H₁ := hmem H₁ hcard₁
  obtain ⟨k₀, hk₀⟩ := Subgroup.mem_zpowers_iff.mp hg₀
  obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp hg₁
  have hpow₀ : (DihedralGroup.sr (0 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
  have hpow₁ : (DihedralGroup.sr (1 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
  have hmod₀ : (DihedralGroup.sr (0 : ZMod 4)) ^ k₀ =
      (DihedralGroup.sr (0 : ZMod 4)) ^ (k₀ % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k₀ 2, zpow_add, zpow_mul, hpow₀, one_zpow, mul_one]
  have hmod₁ : (DihedralGroup.sr (1 : ZMod 4)) ^ k₁ =
      (DihedralGroup.sr (1 : ZMod 4)) ^ (k₁ % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k₁ 2, zpow_add, zpow_mul, hpow₁, one_zpow, mul_one]
  have hr₀ : k₀ % 2 = 0 ∨ k₀ % 2 = 1 := by omega
  have hr₁ : k₁ % 2 = 0 ∨ k₁ % 2 = 1 := by omega
  rcases hr₀ with h0 | h1 <;> rcases hr₁ with j0 | j1
  · rw [← hk₀, hmod₀, h0, zpow_zero]
  · rw [← hk₀, hmod₀, h0, zpow_zero]
  · rw [← hk₁, hmod₁, j0, zpow_zero]
  · exfalso
    have heq : (DihedralGroup.sr (0 : ZMod 4)) = (DihedralGroup.sr (1 : ZMod 4)) := by
      have a0 : g = DihedralGroup.sr (0 : ZMod 4) := by
        rw [← hk₀, hmod₀, h1, zpow_one]
      have a1 : g = DihedralGroup.sr (1 : ZMod 4) := by
        rw [← hk₁, hmod₁, j1, zpow_one]
      exact a0.symm.trans a1
    exact absurd (DihedralGroup.sr.inj heq) (by decide)

/-- **Connected non-abelian witness**: $\Gamma_{2,0}(D_4)$ is connected, verifying
Theorem 2.3 (`posetIsConnected_iff_intersectionOrderSucc_eq_bot`) on a non-abelian $2$-group. -/
theorem posetIsConnected_dihedral4_two_zero :
    PosetIsConnected 2 0 (DihedralGroup 4) := by
  have hdvd : 2 ^ (0 + 1) ∣ Nat.card (DihedralGroup 4) := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact (posetIsConnected_iff_intersectionOrderSucc_eq_bot
    Nat.prime_two isPGroup_dihedral4 hdvd).mpr
    intersectionOrderSucc_dihedral4_two_zero_eq_bot

/-- In `DihedralGroup 4`, the central involution `r 2` belongs to every subgroup of order $4$,
hence lies in `intersectionOrderSucc 2 1 (DihedralGroup 4)`. -/
theorem r_two_mem_intersectionOrderSucc_dihedral4_two_one :
    DihedralGroup.r (2 : ZMod 4) ∈ intersectionOrderSucc 2 1 (DihedralGroup 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_intersectionOrderSucc_iff]
  intro H hH
  have hidx : H.index = 2 := by
    have hmul := Subgroup.card_mul_index H
    rw [hH, Nat.card_eq_fintype_card] at hmul
    have hcard8 : Fintype.card (DihedralGroup 4) = 8 := by decide
    omega
  let _ : H.Normal := Subgroup.normal_of_index_eq_two hidx
  let π : DihedralGroup 4 →* DihedralGroup 4 ⧸ H := QuotientGroup.mk' H
  let _ : Fintype (DihedralGroup 4 ⧸ H) := Fintype.ofFinite _
  have hq_card : Fintype.card (DihedralGroup 4 ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hidx
  have hsq : (π (DihedralGroup.r (1 : ZMod 4))) ^ 2 = 1 := by
    rw [← hq_card, pow_card_eq_one]
  rw [← map_pow] at hsq
  have hr2 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = DihedralGroup.r (2 : ZMod 4) := by
    decide
  rw [hr2] at hsq
  exact (QuotientGroup.eq_one_iff _).mp hsq

/-- **Disconnected non-abelian witness**: $\Gamma_{2,1}(D_4)$ is disconnected,
verifying Theorem 2.3 (`posetIsConnected_iff_intersectionOrderSucc_eq_bot`) when $I \ne 1$. -/
theorem not_posetIsConnected_dihedral4_two_one :
    ¬ PosetIsConnected 2 1 (DihedralGroup 4) := by
  have hdvd : 2 ^ (1 + 1) ∣ Nat.card (DihedralGroup 4) := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [posetIsConnected_iff_intersectionOrderSucc_eq_bot
    Nat.prime_two isPGroup_dihedral4 hdvd]
  intro hbot
  have hmem := r_two_mem_intersectionOrderSucc_dihedral4_two_one
  rw [hbot, Subgroup.mem_bot] at hmem
  cases hmem

/-- `DihedralGroup 8` is a finite $2$-group of order $16 = 2^4$. -/
theorem isPGroup_dihedral8 : IsPGroup 2 (DihedralGroup 8) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.of_card (n := 4) ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- In `DihedralGroup 8`, the central involution `r 4` lies in every subgroup of order $8$,
hence in `intersectionOrderSucc 2 2 (DihedralGroup 8)`. -/
theorem r_four_mem_intersectionOrderSucc_dihedral8_two_two :
    DihedralGroup.r (4 : ZMod 8) ∈ intersectionOrderSucc 2 2 (DihedralGroup 8) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_intersectionOrderSucc_iff]
  intro H hH
  have hidx : H.index = 2 := by
    have hmul := Subgroup.card_mul_index H
    rw [hH, Nat.card_eq_fintype_card] at hmul
    have hcard16 : Fintype.card (DihedralGroup 8) = 16 := by decide
    omega
  let _ : H.Normal := Subgroup.normal_of_index_eq_two hidx
  let π : DihedralGroup 8 →* DihedralGroup 8 ⧸ H := QuotientGroup.mk' H
  let _ : Fintype (DihedralGroup 8 ⧸ H) := Fintype.ofFinite _
  have hq_card : Fintype.card (DihedralGroup 8 ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hidx
  have hsq : (π (DihedralGroup.r (2 : ZMod 8))) ^ 2 = 1 := by
    rw [← hq_card, pow_card_eq_one]
  rw [← map_pow] at hsq
  have hr4 : (DihedralGroup.r (2 : ZMod 8)) ^ 2 = DihedralGroup.r (4 : ZMod 8) := by
    decide
  rw [hr4] at hsq
  exact (QuotientGroup.eq_one_iff _).mp hsq

/-- **Question 2 ($e \ge 2$) witness**: $\Gamma_{2,2}(D_8)$ is disconnected,
instantiating Theorem 2.3 (`card_inf_center_le_card_piZero_le_card_irr` and
`posetIsConnected_iff_intersectionOrderSucc_eq_bot`) on a non-abelian $2$-group with $e = 2$. -/
theorem not_posetIsConnected_dihedral8_two_two :
    ¬ PosetIsConnected 2 2 (DihedralGroup 8) := by
  have hdvd : 2 ^ (2 + 1) ∣ Nat.card (DihedralGroup 8) := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [posetIsConnected_iff_intersectionOrderSucc_eq_bot
    Nat.prime_two isPGroup_dihedral8 hdvd]
  intro hbot
  have hmem := r_four_mem_intersectionOrderSucc_dihedral8_two_two
  rw [hbot, Subgroup.mem_bot] at hmem
  cases hmem

private theorem trivialChar_mem_irr {G : Type*} [Group G] :
    (fun _ : G ↦ (1 : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ G := by
  have h1 : (FDRep.ofLinearCharacter (1 : G →* ℂˣ)).character = (fun _ : G ↦ (1 : ℂ)) := by
    ext g
    exact FDRep.char_ofLinearCharacter (1 : G →* ℂˣ) g
  rw [← h1]
  exact FDRep.character_mem_irreducibleCharacters _

private theorem charInner_const_one_ne_zero {G : Type*} [Group G] [Finite G] :
    charInner (fun _ : G ↦ (1 : ℂ)) (fun _ : G ↦ (1 : ℂ)) ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite _
  rw [charInner_apply]
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hne0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hsum_pos :
      0 < ∑ _x : G, ((1 : ℂ) * starRingEnd ℂ (1 : ℂ)).re := by
    refine Finset.sum_pos (fun _ _ ↦ ?_) Finset.univ_nonempty
    simp
  intro hzero
  have hmul0 : (∑ _x : G, (1 : ℂ) * starRingEnd ℂ (1 : ℂ)) = 0 := by
    have h := congrArg ((Nat.card G : ℂ) * ·) hzero
    rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul, mul_zero] at h
    exact h
  have hre0 := congrArg Complex.re hmul0
  rw [Complex.re_sum, Complex.zero_re] at hre0
  linarith

private theorem dihedral4_zpowers_sr_mem_subgroupsAbove (i : ZMod 4) :
    Subgroup.zpowers (DihedralGroup.sr i) ∈ subgroupsAbove 2 0 (DihedralGroup 4) := by
  have hcard : Nat.card (Subgroup.zpowers (DihedralGroup.sr i)) = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  refine mem_subgroupsAbove_iff.mpr ⟨isPGroup_dihedral4.to_subgroup _, ?_⟩
  rw [hcard]
  norm_num

private theorem dihedral4_sr0_ne_sr1_subgroups :
    (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)) : Subgroup (DihedralGroup 4)) ≠
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) := by
  intro heq
  have hmem : DihedralGroup.sr (0 : ZMod 4) ∈
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) :=
    heq ▸ Subgroup.mem_zpowers _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpow : (DihedralGroup.sr (1 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
  have hmod : (DihedralGroup.sr (1 : ZMod 4)) ^ j =
      (DihedralGroup.sr (1 : ZMod 4)) ^ (j % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv j 2, zpow_add, zpow_mul, hpow, one_zpow, mul_one]
  have hr : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hr with j0 | j1
  · rw [hmod, j0, zpow_zero] at hj
    cases hj
  · rw [hmod, j1, zpow_one] at hj
    exact absurd (DihedralGroup.sr.inj hj) (by decide)

/-- **Lemma 2.1 witness (`DihedralGroup 4`, $p = 2, e = 0$)**: the proper subgroup
$H = \langle sr_0 \rangle$ of order $2$ in the non-abelian $2$-group $D_4$ satisfies all
hypotheses of `piZero_eq_range_of_le_card`. -/
theorem piZero_dihedral4_witness_lemma_2_1 :
    ∃ (H : Subgroup (DihedralGroup 4)) (hH_le : 2 ^ (0 + 1) ≤ Nat.card H),
      H ≠ ⊥ ∧ H ≠ ⊤ ∧
      Set.univ =
        Set.range (fun φ : TauCeti.irreducibleCharacters ℂ ↥H ↦
          piZeroMk (p := 2) (e := 0) (G := DihedralGroup 4)
            ⟨H, φ.1, mem_subgroupsAbove_iff.mpr ⟨isPGroup_dihedral4.to_subgroup H,
              lt_of_lt_of_le (Nat.pow_lt_pow_right Nat.prime_two.one_lt (Nat.lt_succ_self 0))
                hH_le⟩, φ.2⟩) := by
  let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))
  have hcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hH_le : 2 ^ (0 + 1) ≤ Nat.card H := by rw [hcard]; norm_num
  refine ⟨H, hH_le, ?_, ?_, piZero_eq_range_of_le_card Nat.prime_two isPGroup_dihedral4 hH_le⟩
  · intro hbot
    rw [hbot, Subgroup.card_bot] at hcard
    omega
  · intro htop
    rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card] at hcard
    have hcard8 : Fintype.card (DihedralGroup 4) = 8 := by decide
    omega

/-- **Theorem 2.1 witness (`DihedralGroup 4`, $p = 2, e = 0$)**: the distinct
subgroups $H = \langle sr_0 \rangle$ and $K = \langle sr_1 \rangle$ of order $2$ in $D_4$ with
trivial characters satisfy all hypotheses of `connectedInPoset_of_charInner_inf_ne_zero`. -/
theorem connectedInPoset_dihedral4_witness_theorem_2_1 :
    ∃ (H K : Subgroup (DihedralGroup 4))
      (hH : H ∈ subgroupsAbove 2 0 (DihedralGroup 4))
      (hK : K ∈ subgroupsAbove 2 0 (DihedralGroup 4))
      (α : ↥H → ℂ) (hα : α ∈ TauCeti.irreducibleCharacters ℂ ↥H)
      (β : ↥K → ℂ) (hβ : β ∈ TauCeti.irreducibleCharacters ℂ ↥K),
      H ≠ K ∧
      charInner (α ∘ Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H))
        (β ∘ Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K)) ≠ 0 ∧
      ConnectedInPoset ⟨H, α, hH, hα⟩ ⟨K, β, hK, hβ⟩ := by
  refine ⟨Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)),
    Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)),
    dihedral4_zpowers_sr_mem_subgroupsAbove 0,
    dihedral4_zpowers_sr_mem_subgroupsAbove 1,
    (fun _ ↦ 1), trivialChar_mem_irr,
    (fun _ ↦ 1), trivialChar_mem_irr,
    dihedral4_sr0_ne_sr1_subgroups,
    charInner_const_one_ne_zero, ?_⟩
  exact connectedInPoset_of_charInner_inf_ne_zero isPGroup_dihedral4
    (dihedral4_zpowers_sr_mem_subgroupsAbove 0) (dihedral4_zpowers_sr_mem_subgroupsAbove 1)
    trivialChar_mem_irr trivialChar_mem_irr charInner_const_one_ne_zero

/-- **Theorem 2.2 witness (`DihedralGroup 4`, $p = 2, e = 0, n = 1$)**: the chain
of three distinct reflection subgroups $(\langle sr_0 \rangle, \langle sr_2 \rangle,
\langle sr_1 \rangle)$ in $D_4$ instantiates
`connectedInPoset_of_chain_charInner_iInf_ne_zero`. -/
theorem connectedInPoset_dihedral4_witness_theorem_2_2 :
    ∃ (L : Fin (1 + 2) → Subgroup (DihedralGroup 4))
      (hL : ∀ j : Fin (1 + 2), L j ∈ subgroupsAbove 2 0 (DihedralGroup 4))
      (α₀ : ↥(L 0) → ℂ) (hα₀ : α₀ ∈ TauCeti.irreducibleCharacters ℂ ↥(L 0))
      (α_last : ↥(L (Fin.last (1 + 1))) → ℂ)
      (hα_last : α_last ∈ TauCeti.irreducibleCharacters ℂ ↥(L (Fin.last (1 + 1)))),
      L 0 ≠ L (Fin.last (1 + 1)) ∧
      charInner
        (α₀ ∘ Subgroup.inclusion (iInf_le L 0 : (⨅ i, L i) ≤ L 0))
        (α_last ∘ Subgroup.inclusion
          (iInf_le L (Fin.last (1 + 1)) : (⨅ i, L i) ≤ L (Fin.last (1 + 1)))) ≠ 0 ∧
      ConnectedInPoset ⟨L 0, α₀, hL 0, hα₀⟩
        ⟨L (Fin.last (1 + 1)), α_last, hL (Fin.last (1 + 1)), hα_last⟩ := by
  let L : Fin 3 → Subgroup (DihedralGroup 4)
    | ⟨0, _⟩ => Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))
    | ⟨1, _⟩ => Subgroup.zpowers (DihedralGroup.sr (2 : ZMod 4))
    | ⟨2, _⟩ => Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4))
  have hL : ∀ j : Fin 3, L j ∈ subgroupsAbove 2 0 (DihedralGroup 4)
    | ⟨0, _⟩ => dihedral4_zpowers_sr_mem_subgroupsAbove 0
    | ⟨1, _⟩ => dihedral4_zpowers_sr_mem_subgroupsAbove 2
    | ⟨2, _⟩ => dihedral4_zpowers_sr_mem_subgroupsAbove 1
  refine ⟨L, hL, (fun _ ↦ 1), trivialChar_mem_irr, (fun _ ↦ 1), trivialChar_mem_irr,
    dihedral4_sr0_ne_sr1_subgroups, charInner_const_one_ne_zero, ?_⟩
  exact connectedInPoset_of_chain_charInner_iInf_ne_zero isPGroup_dihedral4 1 L hL
    trivialChar_mem_irr trivialChar_mem_irr charInner_const_one_ne_zero

end IntendedDomainWitnesses

section NonPGroupCounterexamples

private theorem dihedral3_adj_eq (x y : SubgroupCharPoset 2 0 (DihedralGroup 3))
    (hadj : (comparabilityGraph 2 0 (DihedralGroup 3)).Adj x y) : x = y := by
  have hcard_all : ∀ M : Subgroup (DihedralGroup 3),
      M ∈ subgroupsAbove 2 0 (DihedralGroup 3) → Nat.card M = 2 := by
    intro M hM
    obtain ⟨hM_pg, hM_gt⟩ := mem_subgroupsAbove_iff.mp hM
    obtain ⟨k, hk⟩ := hM_pg.exists_card_eq
    have hgt : 1 < 2 ^ k := by
      rw [hk, pow_zero] at hM_gt
      exact hM_gt
    have hdvd : 2 ^ k ∣ 6 := by
      rw [← hk]
      have hd := Subgroup.card_subgroup_dvd_card M
      rw [Nat.card_eq_fintype_card (α := DihedralGroup 3)] at hd
      have hcard6 : Fintype.card (DihedralGroup 3) = 6 := by decide
      rwa [hcard6] at hd
    have hk_ne0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hgt
      exact lt_irrefl 1 hgt
    have hk_le1 : k ≤ 1 := by
      by_contra hgt1
      have h4 : 4 ∣ 2 ^ k := by
        have h22 : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        simpa using h22
      have h46 : 4 ∣ 6 := h4.trans hdvd
      omega
    have hk_eq1 : k = 1 := by omega
    rw [hk, hk_eq1, pow_one]
  rw [comparabilityGraph_adj] at hadj
  rcases hadj with ⟨_, hxy | hyx⟩
  · have hsub_eq : x.subgroup = y.subgroup :=
      Subgroup.eq_of_le_of_card_ge hxy.1
        (by rw [hcard_all x.subgroup x.mem_subgroupsAbove,
                hcard_all y.subgroup y.mem_subgroupsAbove])
    exact eq_of_le_of_subgroup_eq hxy hsub_eq
  · have hsub_eq : y.subgroup = x.subgroup :=
      Subgroup.eq_of_le_of_card_ge hyx.1
        (by rw [hcard_all y.subgroup y.mem_subgroupsAbove,
                hcard_all x.subgroup x.mem_subgroupsAbove])
    exact (eq_of_le_of_subgroup_eq hyx hsub_eq).symm

private theorem dihedral3_sr0_ne_sr1_subgroups :
    (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 3)) : Subgroup (DihedralGroup 3)) ≠
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 3)) := by
  intro heq
  have hmem : DihedralGroup.sr (0 : ZMod 3) ∈
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 3)) :=
    heq ▸ Subgroup.mem_zpowers _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpow : (DihedralGroup.sr (1 : ZMod 3)) ^ (2 : ℤ) = 1 := by decide
  have hmod : (DihedralGroup.sr (1 : ZMod 3)) ^ j =
      (DihedralGroup.sr (1 : ZMod 3)) ^ (j % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv j 2, zpow_add, zpow_mul, hpow, one_zpow, mul_one]
  have hr : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hr with j0 | j1
  · rw [hmod, j0, zpow_zero] at hj
    cases hj
  · rw [hmod, j1, zpow_one] at hj
    exact absurd (DihedralGroup.sr.inj hj) (by decide)

private theorem dihedral3_zpowers_sr_mem_subgroupsAbove (i : ZMod 3) :
    Subgroup.zpowers (DihedralGroup.sr i) ∈ subgroupsAbove 2 0 (DihedralGroup 3) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (Subgroup.zpowers (DihedralGroup.sr i)) = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  refine mem_subgroupsAbove_iff.mpr ⟨IsPGroup.of_card (n := 1) (by simpa using hcard), ?_⟩
  rw [hcard]
  norm_num

/-- **Counterexample for Theorem 2.1 without `IsPGroup p G` (`DihedralGroup 3`, $p = 2, e = 0$)**:
In $G = D_3$ ($|D_3| = 6$, a finite group satisfying Section 1 lines 225–228 that is not a
$2$-group), the subgroups $H = \langle sr_0 \rangle$ and $K = \langle sr_1 \rangle$ both belong to
$\mathcal{S}_{2,0}(D_3)$ and carry trivial irreducible characters $\alpha, \beta$ with
$[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0$, yet $(H, \alpha)$ and $(K, \beta)$ are **not**
connected in $\Gamma_{2,0}(D_3)$. This demonstrates that Theorem 2.1
(`An_affirmative_answer.tex:273`) in `arXiv:2602.13354v1` requires the omitted local hypothesis
`IsPGroup p G`. -/
theorem dihedral3_counterexample_theorems_2_1_and_2_2 :
    ∃ (H K : Subgroup (DihedralGroup 3))
      (hH : H ∈ subgroupsAbove 2 0 (DihedralGroup 3))
      (hK : K ∈ subgroupsAbove 2 0 (DihedralGroup 3))
      (α : ↥H → ℂ) (hα : α ∈ TauCeti.irreducibleCharacters ℂ ↥H)
      (β : ↥K → ℂ) (hβ : β ∈ TauCeti.irreducibleCharacters ℂ ↥K),
      charInner (α ∘ Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H))
        (β ∘ Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K)) ≠ 0 ∧
      ¬ ConnectedInPoset ⟨H, α, hH, hα⟩ ⟨K, β, hK, hβ⟩ := by
  refine ⟨Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 3)),
    Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 3)),
    dihedral3_zpowers_sr_mem_subgroupsAbove 0,
    dihedral3_zpowers_sr_mem_subgroupsAbove 1,
    (fun _ ↦ 1), trivialChar_mem_irr,
    (fun _ ↦ 1), trivialChar_mem_irr,
    charInner_const_one_ne_zero, ?_⟩
  intro hconn
  exact dihedral3_sr0_ne_sr1_subgroups
    (congrArg SubgroupCharPoset.subgroup
      (eq_of_connectedInPoset_of_adj_eq dihedral3_adj_eq hconn))

/-- **Counterexample for Theorem 2.2 without `IsPGroup p G` (`DihedralGroup 3`, $p = 2, e = 0, n
= 1$)**:
Instantiates Theorem 2.2's `Fin (n + 2)` chain hypotheses at $n = 1$ ($3$ subgroups
$L_0, L_1, L_2 \in \mathcal{S}_{2,0}(D_3)$) with $K_2 = \bigcap_{i=0}^2 L_i$ (`⨅ i, L i`) and
irreducible characters $\alpha_0 \in \mathrm{Irr}(L_0)$, $\alpha_2 \in \mathrm{Irr}(L_2)$
satisfying $[(\alpha_0)_{K_2}, (\alpha_2)_{K_2}] \ne 0$, yet $(L_0, \alpha_0)$ and
$(L_2, \alpha_2)$ are **not** connected in $\Gamma_{2,0}(D_3)$. This demonstrates that Theorem 2.2
(`An_affirmative_answer.tex:298`) in `arXiv:2602.13354v1` likewise requires the omitted local
hypothesis `IsPGroup p G`. -/
theorem dihedral3_counterexample_theorem_2_2_chain :
    ∃ (L : Fin (1 + 2) → Subgroup (DihedralGroup 3))
      (hL : ∀ j : Fin (1 + 2), L j ∈ subgroupsAbove 2 0 (DihedralGroup 3))
      (α₀ : ↥(L 0) → ℂ) (hα₀ : α₀ ∈ TauCeti.irreducibleCharacters ℂ ↥(L 0))
      (α_last : ↥(L (Fin.last (1 + 1))) → ℂ)
      (hα_last : α_last ∈ TauCeti.irreducibleCharacters ℂ ↥(L (Fin.last (1 + 1)))),
      charInner
        (α₀ ∘ Subgroup.inclusion (iInf_le L 0 : (⨅ i, L i) ≤ L 0))
        (α_last ∘ Subgroup.inclusion
          (iInf_le L (Fin.last (1 + 1)) : (⨅ i, L i) ≤ L (Fin.last (1 + 1)))) ≠ 0 ∧
      ¬ ConnectedInPoset ⟨L 0, α₀, hL 0, hα₀⟩
          ⟨L (Fin.last (1 + 1)), α_last, hL (Fin.last (1 + 1)), hα_last⟩ := by
  let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 3))
  let K : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 3))
  let L : Fin 3 → Subgroup (DihedralGroup 3)
    | ⟨0, _⟩ => H
    | ⟨1, _⟩ => H
    | ⟨2, _⟩ => K
  have hL : ∀ j : Fin 3, L j ∈ subgroupsAbove 2 0 (DihedralGroup 3)
    | ⟨0, _⟩ => dihedral3_zpowers_sr_mem_subgroupsAbove 0
    | ⟨1, _⟩ => dihedral3_zpowers_sr_mem_subgroupsAbove 0
    | ⟨2, _⟩ => dihedral3_zpowers_sr_mem_subgroupsAbove 1
  refine ⟨L, hL, (fun _ ↦ 1), trivialChar_mem_irr, (fun _ ↦ 1), trivialChar_mem_irr,
    charInner_const_one_ne_zero, ?_⟩
  intro hconn
  exact dihedral3_sr0_ne_sr1_subgroups
    (congrArg SubgroupCharPoset.subgroup
      (eq_of_connectedInPoset_of_adj_eq dihedral3_adj_eq hconn))

end NonPGroupCounterexamples

end Papers.arxiv_2602_13354
