module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Defs

import PaperLib.GroupTheory.ElementOrderSum.NonCyclicBound
import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_27846.ExceptionalCases
import Papers.arxiv_2610_27846.ExceptionalCasesLv
import Papers.arxiv_2610_27846.FirstSteps
import Papers.arxiv_2610_27846.NormalSylow
import Papers.arxiv_2610_27846.Prop3
import Papers.arxiv_2610_27846.Tables

/-!
# Main Classification Theorem and Value Remarks for `arXiv:2610.27846`

Completes the proof of the Main Theorem (`\label{main}`, Section 6) of Pálfy--Simonyi,
"Finite groups with large sum of element orders compared to cyclic groups" (`arXiv:2610.27846`),
together with its general finite-group reduction, Proposition 2 sharpness witness, parity and
omitted-value consequences (`\psi'(G) \neq 1/3, 4/7, 1/2`), explicit introductory formulas
(`C_p \times C_p`, `D_{2^a}`, `D_6`, `D_{12}`, `D_{14}`), and the three infinite pairs of groups
with identical element-order distributions.

## Main declarations

* `Papers.arxiv_2610_27846.main_theorem`: Main Theorem,
  $\psi'(G) \ge 1/3 \iff \mathrm{InTable1}\ G \lor \mathrm{InTable2}\ G$ under
  `NoCyclicSylowInCenter G` and `[Nontrivial G]`.
* `Papers.arxiv_2610_27846.main_theorem_strict`,
  `Papers.arxiv_2610_27846.exists_table_of_ge_one_div_three`: strictness $\psi'(G) > 1/3$ and
  general finite-group decomposition $G \simeq^* G_0 \times C_m$.
* `Papers.arxiv_2610_27846.prop2_sharpness_witness`: sharpness group
  $(C_3 \rtimes C_4) \times C_2$ attaining $\psi' = 97/301$ with no cyclic subgroup of index $2$.
* `Papers.arxiv_2610_27846.odd_elementOrderSum`,
  `Papers.arxiv_2610_27846.normalizedElementOrderSum_ne_one_div_three`,
  `Papers.arxiv_2610_27846.normalizedElementOrderSum_ne_four_div_seven`,
  `Papers.arxiv_2610_27846.normalizedElementOrderSum_ne_one_div_two`: $\psi(G)$ is odd and
  $\psi'(G) \notin \{1/3, 4/7, 1/2\}$ for every finite group $G$.
* `Papers.arxiv_2610_27846.normalizedElementOrderSum_zmod_prime_prod_explicit`,
  `Papers.arxiv_2610_27846.exists_prime_normalizedElementOrderSum_zmod_prod_lt`,
  `Papers.arxiv_2610_27846.dihedral_two_pow_normalizedElementOrderSum_alt`,
  `Papers.arxiv_2610_27846.normalizedElementOrderSum_dihedral_six_eq`,
  `Papers.arxiv_2610_27846.normalizedElementOrderSum_dihedral_twelve_eq`,
  `Papers.arxiv_2610_27846.normalizedElementOrderSum_dihedral_seven_eq`: introductory formulas
  and special values.
* `Papers.arxiv_2610_27846.elementOrder_distribution_eq_of_orderOf_equiv`,
  `Papers.arxiv_2610_27846.order_dist_prod_two_pow_vs_modular_two`,
  `Papers.arxiv_2610_27846.order_dist_prod_dihedral6_vs_c3SemidirectMod2`,
  `Papers.arxiv_2610_27846.order_dist_prod_odd_prime_pow_vs_modular`: equal element-order
  distributions for the three coinciding pairs of series.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 84--86 (`\psi'(C_p \times C_p)`): `normalizedElementOrderSum_zmod_prime_prod_explicit`,
  `exists_prime_normalizedElementOrderSum_zmod_prod_lt`.
* Line 108 (`\psi'(D_{2^a})`): `dihedral_two_pow_normalizedElementOrderSum_alt`.
* Lines 136--214, 580--587 (`Proof of the Theorem`): `main_theorem`,
  `main_theorem_strict`, `exists_table_of_ge_one_div_three`.
* Lines 238--240, 247: `odd_elementOrderSum`, `odd_cyclicElementOrderSum`,
  `normalizedElementOrderSum_ne_one_div_three`, `normalizedElementOrderSum_ne_four_div_seven`,
  `normalizedElementOrderSum_ne_one_div_two`, `normalizedElementOrderSum_dihedral_six_eq`,
  `normalizedElementOrderSum_dihedral_twelve_eq`, `normalizedElementOrderSum_dihedral_seven_eq`.
* Lines 242--246: `order_dist_prod_two_pow_vs_modular_two`,
  `order_dist_prod_dihedral6_vs_c3SemidirectMod2`, `order_dist_prod_odd_prime_pow_vs_modular`.
* Lines 357--359: `prop2_sharpness_witness`.

## Formalization Notes

None in this module (Table 1 Row 12 range bound erratum is documented in `Preliminaries.lean`
and `Tables.lean`).
-/

public section

namespace Papers.arxiv_2610_27846

open Multiplicative (toAdd ofAdd)

/-! ### Proof of the Main Theorem -/

section MainClassification

private lemma sylow_center_not_le {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G) (P : Sylow (Nat.card G).maxPrimeFac G) (hPcyc : IsCyclic P) :
    ¬ (P : Subgroup G) ≤ Subgroup.center G :=
  (noCyclicSylowInCenter_iff G).mp hZ (Nat.card G).maxPrimeFac
    (Nat.prime_maxPrimeFac_of_one_lt Finite.one_lt_card) Nat.maxPrimeFac_dvd P hPcyc

private lemma case_v_inTable1 {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G) (hle : 1 / 3 ≤ Group.normalizedElementOrderSum G)
    (hc4 : minCyclicIndex G = 4) (hpf : (Nat.card G).primeFactors = {2, 3}) : InTable1 G := by
  have hn1 : 1 < Nat.card G := Finite.one_lt_card
  have hp_mem : (Nat.card G).maxPrimeFac ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt hn1, Nat.maxPrimeFac_dvd,
      Nat.card_pos.ne'⟩
  have h3_dvd : 3 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have h3_le : 3 ≤ (Nat.card G).maxPrimeFac :=
    Nat.le_maxPrimeFac Nat.card_pos.ne' Nat.prime_three h3_dvd
  have hp_eq : (Nat.card G).maxPrimeFac = 3 := by
    rw [hpf] at hp_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime (Nat.card G).maxPrimeFac) :=
    ⟨Nat.prime_maxPrimeFac_of_one_lt hn1⟩
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  have hC4 : C.index = 4 := hCidx.trans hc4
  let Q₀ : Sylow 3 C := default
  let P₀ : Subgroup G := (Q₀ : Subgroup C).map C.subtype
  have hP₀_le : P₀ ≤ C := Subgroup.map_subtype_le (Q₀ : Subgroup C)
  have hcard_Q : Nat.card P₀ = Nat.card Q₀ := Nat.card_congr
    (Subgroup.equivMapOfInjective (Q₀ : Subgroup C) C.subtype C.subtype_injective).symm.toEquiv
  have hP₀_idx : P₀.index = Q₀.index * C.index := by
    have h1 := P₀.card_mul_index; have h2 := Q₀.card_mul_index; have h3 := C.card_mul_index
    have hpos : 0 < Nat.card P₀ := Nat.card_pos; nlinarith
  have hP₀_ndvd : ¬ 3 ∣ P₀.index :=
    hP₀_idx ▸ Nat.prime_three.not_dvd_mul Q₀.not_dvd_index (by rw [hC4]; decide)
  let P3 : Sylow 3 G := (Q₀.isPGroup.map C.subtype).toSylow hP₀_ndvd
  have hP3_le : (P3 : Subgroup G) ≤ C := hP₀_le
  have hP3_cyc : IsCyclic P3 :=
    isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hP3_le)
      (Subgroup.subgroupOfEquivOfLe hP3_le).surjective
  by_cases hPnorm : (P3 : Subgroup G).Normal
  · exfalso
    let Pmax : Sylow (Nat.card G).maxPrimeFac G :=
      Sylow.ofCard (P3 : Subgroup G) (by rw [P3.card_eq_multiplicity, hp_eq])
    have hPmax_eq : (Pmax : Subgroup G) = (P3 : Subgroup G) := Sylow.coe_ofCard _ _
    have hPmax_cyc : IsCyclic Pmax := by
      let eP : Pmax ≃* P3 :=
        ⟨⟨fun x ↦ ⟨x.1, by rw [← hPmax_eq]; exact x.2⟩,
          fun y ↦ ⟨y.1, by rw [hPmax_eq]; exact y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      exact isCyclic_of_surjective eP.symm eP.symm.surjective
    have hPmax_norm : (Pmax : Subgroup G).Normal := hPmax_eq.symm ▸ hPnorm
    have hPZ := sylow_center_not_le hZ Pmax hPmax_cyc
    obtain ⟨C', _, hC'⟩ := prop2_exists_isCyclic_index_two Pmax hPZ (by linarith)
    have hle4 := minCyclicIndex_le_index (C := C')
    omega
  · obtain ⟨b, hb, _, hstruct, _⟩ := lemma7_index_four_two_three hc4 hpf P3 hPnorm hle
    exact (inTable1_iff G).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, hstruct⟩)))))

/-- **Main Theorem** (`\label{main}`, `Largesum.tex:136-214`, `580-587`): if $G$ is a nontrivial
finite group with `NoCyclicSylowInCenter G`, then $\psi'(G) \ge 1/3$ if and only if $G$ belongs
to Table 1 or Table 2. -/
theorem main_theorem {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G) :
    1 / 3 ≤ Group.normalizedElementOrderSum G ↔ InTable1 G ∨ InTable2 G := by
  refine ⟨fun hle ↦ ?_, fun htab ↦ ?_⟩
  · rcases prop1_normal_sylow_or_cases hZ hle with
        ⟨P, hPcyc, hPnorm⟩ | ⟨hc2, _⟩ | ⟨hc3, hpf3⟩ | ⟨hc3, hpf23⟩ | ⟨hc4, hpf2⟩ | ⟨hc4, hpf23⟩
    · obtain ⟨C, hCcyc, hCidx⟩ := prop2_exists_isCyclic_index_two P
        (sylow_center_not_le hZ P hPcyc) (by linarith)
      exact prop3_inTable1_or_inTable2 hZ ⟨C, hCcyc, hCidx⟩ hle
    · obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
      exact prop3_inTable1_or_inTable2 hZ ⟨C, hCcyc, hCidx.trans hc2⟩ hle
    · have hcard : Nat.card G = 3 ^ ((Nat.card G).factorization 3) := by
        conv_lhs =>
          rw [Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne', hpf3, Finset.prod_singleton]
      obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
      obtain ⟨_, _, hcases⟩ := lemma4_noncyclic_three_group hcard
        (not_isCyclic_of_noCyclicSylowInCenter hZ) ⟨C, hCcyc, hCidx.trans hc3⟩
      rcases hcases with ⟨hb2, hiso⟩ | ⟨hb3, hiso | hiso⟩
      · exact Or.inl ((inTable1_iff G).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨(Nat.card G).factorization 3, hb2.ge, hiso⟩)))))))))))
      · exact Or.inl ((inTable1_iff G).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨(Nat.card G).factorization 3, by omega, hiso⟩)))))))))))
      · exact Or.inl ((inTable1_iff G).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨(Nat.card G).factorization 3, hb3, hiso⟩))))))))))))
    · obtain ⟨a, b, ha, hb, _, hiso, _⟩ := lemma5_index_three_two_three hc3 hpf23 hZ
      exact Or.inl ((inTable1_iff G).mpr (Or.inl ⟨a, b, ha, by omega, hiso⟩))
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hcard : Nat.card G = 2 ^ ((Nat.card G).factorization 2) := by
        conv_lhs =>
          rw [Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne', hpf2, Finset.prod_singleton]
      have hno2 : ∀ C : Subgroup G, IsCyclic C → C.index ≠ 2 := fun C _ hC2 ↦ by
        have hle4 := minCyclicIndex_le_index (C := C)
        omega
      rcases lemma6_two_group_no_index_two (IsPGroup.iff_card.mpr ⟨_, hcard⟩) hno2 with
        hlt | ⟨hiso, _⟩
      · linarith
      · exact Or.inr ((inTable2_iff G).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hiso))))))))
    · exact Or.inl (case_v_inTable1 hZ hle hc4 hpf23)
  · rcases htab with h1 | h2
    · exact (table1_noCyclicSylowInCenter_and_gt_one_div_three h1).2.le
    · exact (table2_noCyclicSylowInCenter_and_gt_one_div_three h2).2.le

/-- Strictness corollary of the Main Theorem (`Largesum.tex:43, 238`): under
`NoCyclicSylowInCenter G` and `[Nontrivial G]`, $\psi'(G) \ge 1/3$ implies $\psi'(G) > 1/3$. -/
theorem main_theorem_strict {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G) (hle : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    1 / 3 < Group.normalizedElementOrderSum G := by
  rcases (main_theorem hZ).mp hle with h1 | h2
  · exact (table1_noCyclicSylowInCenter_and_gt_one_div_three h1).2
  · exact (table2_noCyclicSylowInCenter_and_gt_one_div_three h2).2

/-- General finite-group classification (`Largesum.tex:103-104`): every finite group $G$ with
$\psi'(G) \ge 1/3$ is either cyclic or isomorphic to $G_0 \times C_m$ with
`NoCyclicSylowInCenter G_0`, $\gcd(|G_0|, m) = 1$, $G_0$ in Table 1 or Table 2, and
$\psi'(G) = \psi'(G_0)$. -/
theorem exists_table_of_ge_one_div_three.{u} (G : Type u) [Group G] [Finite G]
    (hle : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    IsCyclic G ∨ ∃ (G₀ : Type u) (_ : Group G₀) (_ : Finite G₀) (m : ℕ),
      m ≠ 0 ∧ (Nat.card G₀).Coprime m ∧ Nontrivial G₀ ∧ NoCyclicSylowInCenter G₀ ∧
      (InTable1 G₀ ∨ InTable2 G₀) ∧
      Nonempty (G ≃* G₀ × Multiplicative (ZMod m)) ∧
      Group.normalizedElementOrderSum G = Group.normalizedElementOrderSum G₀ := by
  obtain ⟨G₀, _, _, m, hm0, hcop, hZ, ⟨e⟩, hpsi⟩ :=
    exists_mulEquiv_prod_noCyclicSylowInCenter_zmod.{u} (Nat.card G) G rfl
  have : NeZero m := ⟨hm0⟩
  by_cases hnt : Nontrivial G₀
  · have hle0 : 1 / 3 ≤ Group.normalizedElementOrderSum G₀ := hpsi ▸ hle
    exact Or.inr ⟨G₀, inferInstance, inferInstance, m, hm0, hcop, hnt, hZ,
      (main_theorem hZ).mp hle0, ⟨e⟩, hpsi⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    left
    let e' : G ≃* Multiplicative (ZMod m) :=
      e.trans ⟨⟨Prod.snd, fun x ↦ (1, x), fun p ↦ Prod.ext (Subsingleton.elim 1 p.1) rfl,
        fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact isCyclic_of_surjective e'.symm e'.symm.surjective

end MainClassification

/-! ### Proposition 2 Sharpness Witness and Parity Consequences -/

section SharpnessAndParity

private lemma split_three_four_orderOf (u : Multiplicative (ZMod 3))
    (v : Multiplicative (ZMod 4)) :
    let S₁ := SplitMetacyclicGroup 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega))
    orderOf (⟨u, v⟩ : S₁) = if Even (toAdd v).val then orderOf u * orderOf v else 4 := by
  intro S₁
  let φ := SplitMetacyclicGroup.action 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega))
  let inlS₁ : Multiplicative (ZMod 3) →* S₁ := SemidirectProduct.inl
  let inrS₁ : Multiplicative (ZMod 4) →* S₁ := SemidirectProduct.inr
  have hact_even : ∀ z : ZMod 4, Even z.val → φ (ofAdd z) = 1 := fun z hz ↦
    MulEquiv.ext fun x ↦ toAdd.injective (by
      dsimp only [φ]
      rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, toAdd_ofAdd]
      have h1 : (((invUnit 3 : (ZMod 3)ˣ) ^ (z.val : ℤ) : (ZMod 3)ˣ) : ZMod 3) = 1 := by
        rcases hz with ⟨k, hk⟩
        rw [hk, ← two_mul, zpow_natCast, pow_mul, invUnit_sq, one_pow, Units.val_one]
      rw [h1, one_mul, MulAut.one_apply])
  have hact_odd : ∀ z : ZMod 4, Odd z.val → φ (ofAdd z) u = u⁻¹ := fun z hz ↦
    toAdd.injective (by
      dsimp only [φ]
      rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, toAdd_ofAdd]
      have h1 : (((invUnit 3 : (ZMod 3)ˣ) ^ (z.val : ℤ) : (ZMod 3)ˣ) : ZMod 3) = -1 := by
        rcases hz with ⟨k, hk⟩
        rw [hk, zpow_natCast, pow_add, pow_mul, invUnit_sq, one_pow, one_mul, pow_one, invUnit_def]
        simp
      rw [h1, neg_one_mul, toAdd_inv])
  rcases Nat.even_or_odd (toAdd v).val with hv | hv
  · simp only [hv, ↓reduceIte]
    have hact1 : φ v = 1 := by rw [← ofAdd_toAdd v]; exact hact_even _ hv
    have hsplit : (⟨u, v⟩ : S₁) = inlS₁ u * inrS₁ v :=
      SemidirectProduct.ext (by change u = u * φ 1 1; simp) (by change v = 1 * v; simp)
    have hcomm : Commute (inlS₁ u) (inrS₁ v) := by
      rw [Commute, SemiconjBy]
      refine SemidirectProduct.ext ?_ ?_
      · change u * φ 1 1 = 1 * φ v u; simp [hact1]
      · change 1 * v = v * 1; simp
    have hcop : Nat.Coprime (orderOf (inlS₁ u)) (orderOf (inrS₁ v)) := by
      rw [orderOf_injective inlS₁ SemidirectProduct.inl_injective,
        orderOf_injective inrS₁ SemidirectProduct.inr_injective]
      have hu : orderOf u ∣ 3 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard u
      have hv' : orderOf v ∣ 4 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard v
      exact ((by decide : Nat.Coprime 3 4).coprime_dvd_left hu).coprime_dvd_right hv'
    rw [hsplit, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
      orderOf_injective inlS₁ SemidirectProduct.inl_injective,
      orderOf_injective inrS₁ SemidirectProduct.inr_injective]
  · have hne : ¬ Even (toAdd v).val := Nat.not_even_iff_odd.mpr hv
    simp only [hne, ↓reduceIte]
    have hact1 : φ v u = u⁻¹ := by rw [← ofAdd_toAdd v]; exact hact_odd _ hv
    let g : S₁ := ⟨u, v⟩
    have hgsq : g ^ 2 = inrS₁ (v ^ 2) := by
      rw [sq]; apply SemidirectProduct.ext
      · change u * φ v u = 1; rw [hact1, mul_inv_cancel]
      · change v * v = v ^ 2; rw [sq]
    have hv13 : (toAdd v).val = 1 ∨ (toAdd v).val = 3 := by
      have hlt := (toAdd v).val_lt; obtain ⟨k, hk⟩ := hv; omega
    have hordv : orderOf v = 4 := by
      rcases hv13 with h1 | h3
      · have hv_eq : v = ofAdd (1 : ZMod 4) := toAdd.injective (ZMod.val_injective 4 h1)
        rw [hv_eq]; change addOrderOf (1 : ZMod 4) = 4; rw [ZMod.addOrderOf_one]
      · have hv_eq : v = ofAdd (3 : ZMod 4) := toAdd.injective (ZMod.val_injective 4 h3)
        rw [hv_eq]; change addOrderOf ((3 : ℕ) : ZMod 4) = 4
        rw [ZMod.addOrderOf_coe 3 (by decide)]; decide
    have hv4 : v ^ 4 = 1 := (congrArg (v ^ ·) hordv.symm).trans (pow_orderOf_eq_one v)
    have hg4 : g ^ 4 = 1 := calc
      g ^ 4 = g ^ (2 * 2) := rfl
      _ = (g ^ 2) ^ 2 := pow_mul g 2 2
      _ = (inrS₁ (v ^ 2)) ^ 2 := by rw [hgsq]
      _ = inrS₁ ((v ^ 2) ^ 2) := (map_pow inrS₁ (v ^ 2) 2).symm
      _ = inrS₁ (v ^ 4) := by rw [← pow_mul]
      _ = 1 := by rw [hv4, map_one]
    refine orderOf_eq_iff (by decide) |>.mpr ⟨hg4, fun m hm hm0 hpow ↦ ?_⟩
    have hvr := congrArg SemidirectProduct.rightHom hpow
    rw [map_pow, map_one] at hvr
    have hdvd := hordv ▸ orderOf_dvd_of_pow_eq_one hvr
    exact absurd (Nat.le_of_dvd hm0 hdvd) (by omega)

/-- **Proposition 2 sharpness witness** (`Largesum.tex:357-359`): the group
$S = (C_3 \rtimes C_4) \times C_2$ has order $24$, a cyclic normal non-central Sylow $3$-subgroup
(for the largest prime divisor $3 \mid 24$), satisfies $\psi'(S) = 97 / 301$, and contains no
cyclic subgroup of index $2$. -/
theorem prop2_sharpness_witness :
    let S₁ := SplitMetacyclicGroup 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega))
    let S := S₁ × Multiplicative (ZMod 2)
    Nat.card S = 24 ∧
    (∃ P : Sylow (Nat.card S).maxPrimeFac S, IsCyclic P ∧ (P : Subgroup S).Normal ∧
      ¬ (P : Subgroup S) ≤ Subgroup.center S) ∧
    Group.normalizedElementOrderSum S = 97 / 301 ∧
    ¬ ∃ C : Subgroup S, IsCyclic C ∧ C.index = 2 := by
  intro S₁ S
  have : Finite S₁ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hS₁_card : Nat.card S₁ = 12 := SplitMetacyclicGroup.nat_card 3 4 _ _
  have hS_card : Nat.card S = 24 := by
    rw [Nat.card_prod, hS₁_card, Nat.card_congr toAdd, Nat.card_zmod]
  have hmax3 : (Nat.card S).maxPrimeFac = 3 := by
    have hp := Nat.prime_maxPrimeFac_of_one_lt (by rw [hS_card]; decide : 1 < Nat.card S)
    have h3le : 3 ≤ (Nat.card S).maxPrimeFac :=
      Nat.le_maxPrimeFac (by rw [hS_card]; decide) Nat.prime_three (hS_card ▸ by decide)
    have hdvd : (Nat.card S).maxPrimeFac ∣ 2 ^ 3 * 3 := by
      rw [show 2 ^ 3 * 3 = 24 by decide, ← hS_card]; exact Nat.maxPrimeFac_dvd
    rcases hp.dvd_mul.mp hdvd with h2 | h3
    · have h2eq : (Nat.card S).maxPrimeFac = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one
      omega
    · exact ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime (Nat.card S).maxPrimeFac) := ⟨by rw [hmax3]; exact Nat.prime_three⟩
  let φ := SplitMetacyclicGroup.action 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega))
  let f : Multiplicative (ZMod 3) →* S :=
    (MonoidHom.inl S₁ (Multiplicative (ZMod 2))).comp SemidirectProduct.inl
  have hf_inj : Function.Injective f := fun _ _ h ↦
    SemidirectProduct.inl_injective (congrArg Prod.fst h)
  let P₀ : Subgroup S := f.range
  have eP₀ : P₀ ≃* Multiplicative (ZMod 3) :=
    (MulEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩).symm
  have hP₀_card : Nat.card P₀ = 3 := by
    rw [Nat.card_congr eP₀.toEquiv, Nat.card_congr toAdd, Nat.card_zmod]
  have hfact3 : (Nat.card S).factorization 3 = 1 := by
    rw [hS_card, show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 3), zero_add,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
  let P : Sylow (Nat.card S).maxPrimeFac S := Sylow.ofCard P₀ (by
    rw [hP₀_card, hmax3, hfact3, pow_one])
  have hP_eq : (P : Subgroup S) = P₀ := Sylow.coe_ofCard _ _
  have hP_cyc : IsCyclic P := by
    let eP : P ≃* P₀ := ⟨⟨fun x ↦ ⟨x.1, hP_eq ▸ x.2⟩, fun y ↦ ⟨y.1, hP_eq.symm ▸ y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have : IsCyclic P₀ := isCyclic_of_surjective eP₀.symm eP₀.symm.surjective
    exact isCyclic_of_surjective eP.symm eP.symm.surjective
  have hP_norm : (P : Subgroup S).Normal := by
    rw [hP_eq]; refine ⟨fun _ ⟨u, hu⟩ ⟨⟨a, b⟩, c⟩ ↦ ?_⟩
    subst hu
    have hconj : ⟨a, b⟩ * SemidirectProduct.inl (φ := φ) u * ⟨a, b⟩⁻¹ =
        SemidirectProduct.inl (φ := φ) (φ b u) := by
      have h1 : (⟨a, b⟩ : S₁) = SemidirectProduct.inl a * SemidirectProduct.inr b :=
        SemidirectProduct.ext (by simp) (by simp)
      calc (⟨a, b⟩ : S₁) * SemidirectProduct.inl u * ⟨a, b⟩⁻¹
          = SemidirectProduct.inl a * (SemidirectProduct.inr b * SemidirectProduct.inl u *
              (SemidirectProduct.inr b)⁻¹) * (SemidirectProduct.inl a)⁻¹ := by
            rw [h1, mul_inv_rev]; group
        _ = SemidirectProduct.inl a * SemidirectProduct.inl (φ b u) *
              (SemidirectProduct.inl a)⁻¹ := by
            rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut]
        _ = SemidirectProduct.inl (φ b u) := by
            rw [← map_mul, ← map_inv, ← map_mul, mul_comm a _, mul_inv_cancel_right]
    refine ⟨φ b u, Prod.ext hconj.symm ?_⟩
    change (1 : Multiplicative (ZMod 2)) = c * 1 * c⁻¹
    simp
  have hP_ncent : ¬ (P : Subgroup S) ≤ Subgroup.center S := fun hPZ ↦ by
    have hmem : f (ofAdd 1) ∈ (P : Subgroup S) := hP_eq ▸ ⟨ofAdd 1, rfl⟩
    have hc := Subgroup.mem_center_iff.mp (hPZ hmem)
      (SplitMetacyclicGroup.s 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega)), 1)
    have hc₁ := congrArg (fun g : S ↦ g.1) hc
    have hinv : SplitMetacyclicGroup.s 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega)) *
        SemidirectProduct.inl (ofAdd (1 : ZMod 3)) *
        (SplitMetacyclicGroup.s 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega)))⁻¹ =
        SemidirectProduct.inl (ofAdd (-1 : ZMod 3)) := by
      have h := SplitMetacyclicGroup.conj_s_inl 3 4 (invUnit 3)
        (invUnit_pow_two_pow 3 (a := 2) (by omega)) 1
      have hu : ((invUnit 3 : (ZMod 3)ˣ) : ZMod 3) = -1 := by rw [invUnit_def]; simp
      simpa [hu] using h
    have heq : SemidirectProduct.inl (φ := φ) (ofAdd (-1 : ZMod 3)) =
        SemidirectProduct.inl (ofAdd (1 : ZMod 3)) := by
      calc SemidirectProduct.inl (φ := φ) (ofAdd (-1 : ZMod 3))
          = SplitMetacyclicGroup.s 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega)) *
              SemidirectProduct.inl (ofAdd (1 : ZMod 3)) *
              (SplitMetacyclicGroup.s 3 4 (invUnit 3)
                (invUnit_pow_two_pow 3 (a := 2) (by omega)))⁻¹ := hinv.symm
        _ = ((SplitMetacyclicGroup.s 3 4 (invUnit 3) (invUnit_pow_two_pow 3 (a := 2) (by omega)),
              (1 : Multiplicative (ZMod 2))) * f (ofAdd 1)).1 *
            (SplitMetacyclicGroup.s 3 4 (invUnit 3)
              (invUnit_pow_two_pow 3 (a := 2) (by omega)))⁻¹ := rfl
        _ = (f (ofAdd 1) * (SplitMetacyclicGroup.s 3 4 (invUnit 3)
              (invUnit_pow_two_pow 3 (a := 2) (by omega)), (1 : Multiplicative (ZMod 2)))).1 *
            (SplitMetacyclicGroup.s 3 4 (invUnit 3)
              (invUnit_pow_two_pow 3 (a := 2) (by omega)))⁻¹ := by rw [hc₁]
        _ = (f (ofAdd 1)).1 := mul_inv_cancel_right _ _
    have h0 : ((2 : ℕ) : ZMod 3) = 0 := by
      have h := ofAdd.injective (SemidirectProduct.inl_injective heq)
      calc ((2 : ℕ) : ZMod 3) = (1 : ZMod 3) - (-1 : ZMod 3) := by norm_num
        _ = 0 := sub_eq_zero.mpr h.symm
    have h2 : ((2 : ℕ) : ZMod 3).val = 2 := ZMod.val_cast_of_lt (by decide)
    rw [h0, ZMod.val_zero] at h2
    omega
  have hord_elem : ∀ (u : Multiplicative (ZMod 3)) (v : Multiplicative (ZMod 4))
      (z : Multiplicative (ZMod 2)),
      orderOf ((⟨u, v⟩ : S₁), z) =
        if Even (toAdd v).val then orderOf u * Nat.lcm (orderOf v) (orderOf z) else 4 := by
    intro u v z
    rw [Prod.orderOf_mk, split_three_four_orderOf u v]
    split_ifs with hv
    · have hu3 : orderOf u ∣ 3 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard u
      have hv4 : orderOf v ∣ 4 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard v
      have hz2 : orderOf z ∣ 2 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard z
      have hcop : Nat.Coprime (orderOf u) (orderOf v) :=
        ((by decide : Nat.Coprime 3 4).coprime_dvd_left hu3).coprime_dvd_right hv4
      have hcop2 : Nat.Coprime (orderOf u) (orderOf z) :=
        ((by decide : Nat.Coprime 3 2).coprime_dvd_left hu3).coprime_dvd_right hz2
      rw [← hcop.lcm_eq_mul, Nat.lcm_assoc, (hcop.mul_right hcop2 |>.coprime_dvd_right
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).lcm_eq_mul]
    · have hz2 : orderOf z ∣ 2 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard z
      exact Nat.lcm_eq_left (hz2.trans (by decide))
  let _ := Fintype.ofFinite S₁
  have hsumS : Monoid.elementOrderSum S = 97 := by
    let eS₁ : S₁ ≃ Multiplicative (ZMod 3) × Multiplicative (ZMod 4) :=
      ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Monoid.elementOrderSum_eq_sum, Fintype.sum_prod_type,
      Fintype.sum_equiv eS₁ _
        (fun p ↦ ∑ z : Multiplicative (ZMod 2), orderOf ((⟨p.1, p.2⟩ : S₁), z))
        (fun g ↦ by dsimp [eS₁]),
      Fintype.sum_prod_type]
    simp_rw [hord_elem]
    have hs1 : (∑ u : Multiplicative (ZMod 3), orderOf u) = 7 := by
      rw [← Monoid.elementOrderSum_eq_sum,
        IsCyclic.elementOrderSum_eq (Multiplicative (ZMod 3)),
        Nat.card_congr toAdd, Nat.card_zmod, Nat.cyclicElementOrderSum_three]
    have hsvz : ∀ u : Multiplicative (ZMod 3),
        (∑ v : Multiplicative (ZMod 4), ∑ z : Multiplicative (ZMod 2),
          if Even (toAdd v).val then orderOf u * Nat.lcm (orderOf v) (orderOf z) else 4) =
        7 * orderOf u + 16 := fun u ↦ by
      have hv_split : ∀ f : Multiplicative (ZMod 4) → ℕ,
          ∑ v : Multiplicative (ZMod 4), f v =
            f (ofAdd 0) + f (ofAdd 1) + f (ofAdd 2) + f (ofAdd 3) := fun f ↦ by
        let e4 : Multiplicative (ZMod 4) ≃ Fin 4 :=
          ⟨fun v ↦ ⟨(toAdd v).val, (toAdd v).val_lt⟩, fun i ↦ ofAdd (i.1 : ZMod 4),
            fun v ↦ toAdd.injective (by simp),
            fun ⟨i, hi⟩ ↦ Fin.ext (by simp [ZMod.val_natCast_of_lt hi])⟩
        rw [Fintype.sum_equiv e4 _ (fun i ↦ f (ofAdd (i.1 : ZMod 4))) (fun v ↦ by simp [e4]),
          Fin.sum_univ_four]
        rfl
      have hz_split : ∀ g : Multiplicative (ZMod 2) → ℕ,
          ∑ z : Multiplicative (ZMod 2), g z = g (ofAdd 0) + g (ofAdd 1) := fun g ↦ by
        let e2 : Multiplicative (ZMod 2) ≃ Fin 2 :=
          ⟨fun z ↦ ⟨(toAdd z).val, (toAdd z).val_lt⟩, fun i ↦ ofAdd (i.1 : ZMod 2),
            fun z ↦ toAdd.injective (by simp),
            fun ⟨i, hi⟩ ↦ Fin.ext (by simp [ZMod.val_natCast_of_lt hi])⟩
        rw [Fintype.sum_equiv e2 _ (fun i ↦ g (ofAdd (i.1 : ZMod 2))) (fun z ↦ by simp [e2]),
          Fin.sum_univ_two]
        rfl
      have ho0 : orderOf (ofAdd (0 : ZMod 4)) = 1 := by simp
      have ho2 : orderOf (ofAdd (2 : ZMod 4)) = 2 := by
        change addOrderOf ((2 : ℕ) : ZMod 4) = 2
        rw [ZMod.addOrderOf_coe 2 (by decide)]; decide
      have hz0 : orderOf (ofAdd (0 : ZMod 2)) = 1 := by simp
      have hz1 : orderOf (ofAdd (1 : ZMod 2)) = 2 := by
        change addOrderOf (1 : ZMod 2) = 2; rw [ZMod.addOrderOf_one]
      simp only [hv_split, hz_split, toAdd_ofAdd, ZMod.val_zero,
        show (1 : ZMod 4).val = 1 by decide,
        show (2 : ZMod 4).val = 2 by decide, show (3 : ZMod 4).val = 3 by decide,
        Even.zero, ↓reduceIte, show ¬ Even 1 by decide, even_two,
        show ¬ Even 3 by decide, ho0, ho2, hz0, hz1]
      norm_num; ring
    simp_rw [hsvz, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, Finset.sum_const,
      Finset.card_univ, Fintype.card_multiplicative, ZMod.card, smul_eq_mul]
    norm_num
  have hpsi : Group.normalizedElementOrderSum S = 97 / 301 := by
    have hcyc24 : Nat.cyclicElementOrderSum 24 = 301 := by
      rw [show (24 : ℕ) = 3 * 2 ^ 3 by decide,
        ((by decide : Nat.Coprime 3 2).pow_right 3).cyclicElementOrderSum_mul,
        Nat.cyclicElementOrderSum_three, show Nat.cyclicElementOrderSum (2 ^ 3) = 43 by
          have h := Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow 3; omega]
    rw [Group.normalizedElementOrderSum_def, hS_card, hsumS, hcyc24]
    norm_num
  have hno2 : ¬ ∃ C : Subgroup S, IsCyclic C ∧ C.index = 2 := by
    rintro ⟨C, hCcyc, hCidx⟩
    have hC12 : Nat.card C = 12 := by
      have hm := C.card_mul_index; rw [hCidx, hS_card] at hm; omega
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hCcyc
    rw [hC12, ← Subgroup.orderOf_coe g] at hg
    have hord_le : orderOf (g : S) ≤ 6 := by
      rcases g with ⟨⟨⟨u, v⟩, z⟩, _⟩
      change orderOf ((⟨u, v⟩ : S₁), z) ≤ 6
      rw [hord_elem u v z]
      have hu3 : orderOf u ≤ 3 := Nat.le_of_dvd (by decide)
        (by simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard u)
      have hv4 : orderOf v ∣ 4 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard v
      have hz2 : orderOf z ∣ 2 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard z
      split_ifs with hev
      · rcases hev with ⟨k, hk⟩
        have hv2 : v ^ 2 = 1 := toAdd.injective (by
          have hlt : (toAdd v).val < 4 := (toAdd v).val_lt
          have hk01 : k = 0 ∨ k = 1 := by omega
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← ZMod.natCast_zmod_val (toAdd v), hk]
          rcases hk01 with rfl | rfl
          · simp
          · exact (by decide : (2 : ZMod 4) * (((1 + 1 : ℕ) : ℕ) : ZMod 4) = 0))
        have hvo := orderOf_dvd_of_pow_eq_one hv2
        have hlc : Nat.lcm (orderOf v) (orderOf z) ≤ 2 :=
          Nat.le_of_dvd (by decide) (Nat.lcm_dvd hvo hz2)
        nlinarith
      · decide
    omega
  exact ⟨hS_card, ⟨P, hP_cyc, hP_norm, hP_ncent⟩, hpsi, hno2⟩

/-- For every finite group $G$, $\psi(G) = \sum_{g \in G} \mathrm{ord}(g)$ is odd
(`Largesum.tex:239`). -/
theorem odd_elementOrderSum (G : Type*) [Group G] [Finite G] : Odd (Monoid.elementOrderSum G) := by
  classical
  let _ := Fintype.ofFinite G
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let S_eq := Finset.univ.filter fun g : G ↦ g = g⁻¹
  let S_lt := Finset.univ.filter fun g : G ↦ e g < e g⁻¹
  let S_gt := Finset.univ.filter fun g : G ↦ e g⁻¹ < e g
  have hpart1 : Monoid.elementOrderSum G =
      ∑ g ∈ S_eq, orderOf g + ∑ g ∈ S_eqᶜ, orderOf g := by
    rw [Monoid.elementOrderSum_eq_sum, Finset.sum_add_sum_compl]
  have hS_compl : S_eqᶜ = S_lt ∪ S_gt := by
    ext g; simp only [S_eq, S_lt, S_gt, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    rcases lt_trichotomy (e g) (e g⁻¹) with h | h | h
    · exact ⟨fun _ ↦ Or.inl h, fun _ heq ↦ (congrArg e heq ▸ h).ne rfl⟩
    · have heq : g = g⁻¹ := e.injective h
      exact ⟨fun hne ↦ absurd heq hne, by
        rintro (hlt | hgt)
        · exact absurd (congrArg e heq) hlt.ne
        · exact absurd (congrArg e heq).symm hgt.ne⟩
    · exact ⟨fun _ ↦ Or.inr h, fun _ heq ↦ (congrArg e heq ▸ h).ne rfl⟩
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun g _ h1 h2 ↦ lt_asymm h1 h2
  have hS_lt_gt : ∑ g ∈ S_gt, orderOf g = ∑ g ∈ S_lt, orderOf g :=
    Finset.sum_bij (fun g _ ↦ g⁻¹)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ h ↦ inv_inj.mp h)
      (fun g hg ↦ ⟨g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (Finset.mem_filter.mp hg).2⟩, inv_inv g⟩)
      (fun g _ ↦ (orderOf_inv g).symm)
  have h1_mem : (1 : G) ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_one.symm⟩
  have hS_eq_split : ∑ g ∈ S_eq, orderOf g = 1 + ∑ g ∈ S_eq.erase 1, orderOf g := by
    rw [← Finset.add_sum_erase S_eq orderOf h1_mem, orderOf_one]
  have hS_eq_even : Even (∑ g ∈ S_eq.erase 1, orderOf g) := by
    refine Finset.sum_induction (p := Even) _ (fun _ _ ↦ Even.add) Even.zero fun g hg ↦ ?_
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
    have hginv : g = g⁻¹ := (Finset.mem_filter.mp (Finset.mem_erase.mp hg).2).2
    have hsq : g ^ 2 = 1 := by rw [sq]; nth_rw 2 [hginv]; exact mul_inv_cancel g
    rw [orderOf_eq_prime hsq hg1]; exact even_two
  rcases hS_eq_even with ⟨k, hk⟩
  refine ⟨k + ∑ g ∈ S_lt, orderOf g, ?_⟩
  rw [hpart1, hS_compl, Finset.sum_union hdisj, hS_lt_gt, hS_eq_split, hk]
  ring

/-- For every $n \ge 1$, $\psi(n)$ is odd. -/
theorem odd_cyclicElementOrderSum {n : ℕ} (hn : 1 ≤ n) : Odd (Nat.cyclicElementOrderSum n) := by
  have : NeZero n := ⟨by omega⟩
  simpa [Nat.cyclicElementOrderSum_def] using odd_elementOrderSum (Multiplicative (ZMod n))

/-- No finite group $G$ satisfies $\psi'(G) = 1 / 3$ (`Largesum.tex:238`). -/
theorem normalizedElementOrderSum_ne_one_div_three (G : Type*) [Group G] [Finite G] :
    Group.normalizedElementOrderSum G ≠ 1 / 3 := by
  intro h
  rcases exists_table_of_ge_one_div_three G (h ▸ le_rfl) with
    hcyc | ⟨G₀, _, _, _, _, _, _, hZ, htab, _, hpsi⟩
  · let _ := hcyc
    have h1 := IsCyclic.normalizedElementOrderSum_eq_one (G := G)
    linarith
  · rcases htab with h1 | h2
    · linarith [(table1_noCyclicSylowInCenter_and_gt_one_div_three h1).2]
    · linarith [(table2_noCyclicSylowInCenter_and_gt_one_div_three h2).2]

private lemma odd_div_odd_ne_rat {a b p q : ℕ} (ha : Odd a) (hb : Odd b)
    (hpq : (Odd p ∧ Even q) ∨ (Even p ∧ Odd q)) :
    (a : ℚ) / (b : ℚ) ≠ (p : ℚ) / (q : ℚ) := by
  intro h
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.pos.ne'
  have hq0 : (q : ℚ) ≠ 0 := by
    rcases hpq with ⟨_, hq⟩ | ⟨_, hq⟩
    · intro hqz
      have h0 : q = 0 := Nat.cast_eq_zero.mp hqz
      subst h0
      simp only [Nat.cast_zero, div_zero] at h
      exact ha.pos.ne' (Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hb0))
    · exact Nat.cast_ne_zero.mpr hq.pos.ne'
  rw [div_eq_div_iff hb0 hq0] at h
  have hnat : a * q = p * b := by exact_mod_cast h
  rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hl : Even (a * q) := hq.mul_left a
    have hr : Odd (p * b) := hp.mul hb
    exact Nat.not_even_iff_odd.mpr hr (hnat ▸ hl)
  · have hl : Odd (a * q) := ha.mul hq
    have hr : Even (p * b) := hp.mul_right b
    exact Nat.not_even_iff_odd.mpr hl (hnat ▸ hr)

/-- No finite group $G$ satisfies $\psi'(G) = 4 / 7$ (`Largesum.tex:239`). -/
theorem normalizedElementOrderSum_ne_four_div_seven (G : Type*) [Group G] [Finite G] :
    Group.normalizedElementOrderSum G ≠ 4 / 7 := by
  rw [Group.normalizedElementOrderSum_def]
  exact_mod_cast odd_div_odd_ne_rat (odd_elementOrderSum G)
    (odd_cyclicElementOrderSum Nat.card_pos) (Or.inr ⟨⟨2, rfl⟩, ⟨3, rfl⟩⟩)

/-- No finite group $G$ satisfies $\psi'(G) = 1 / 2$ (`Largesum.tex:239`). -/
theorem normalizedElementOrderSum_ne_one_div_two (G : Type*) [Group G] [Finite G] :
    Group.normalizedElementOrderSum G ≠ 1 / 2 := by
  rw [Group.normalizedElementOrderSum_def]
  exact_mod_cast odd_div_odd_ne_rat (odd_elementOrderSum G)
    (odd_cyclicElementOrderSum Nat.card_pos) (Or.inl ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩)

end SharpnessAndParity

/-! ### Introductory Formulas and Equal Order-Distribution Pairs -/

section IntroductoryFormulasAndOrderDistributions

/-- Explicit formula for $\psi'(C_p \times C_p)$ (`Largesum.tex:84`): for every prime $p$,
$\psi'(C_p \times C_p) = \frac{p^3 - p + 1}{p^4 - p^3 + p^2 - p + 1}$. -/
theorem normalizedElementOrderSum_zmod_prime_prod_explicit {p : ℕ} (hp : p.Prime) :
    Group.normalizedElementOrderSum (Multiplicative (ZMod p) × Multiplicative (ZMod p)) =
      ((p : ℚ) ^ 3 - p + 1) / ((p : ℚ) ^ 4 - (p : ℚ) ^ 3 + (p : ℚ) ^ 2 - p + 1) := by
  rw [Group.normalizedElementOrderSum_zmod_prime_prod hp, Nat.nonCyclicElementOrderBound_def]
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  have hden : (p : ℚ) ^ 5 + 1 ≠ 0 := by positivity
  have hfac : (p : ℚ) ^ 5 + 1 =
      ((p : ℚ) + 1) * ((p : ℚ) ^ 4 - (p : ℚ) ^ 3 + (p : ℚ) ^ 2 - p + 1) := by ring
  have hden2 : (p : ℚ) ^ 4 - (p : ℚ) ^ 3 + (p : ℚ) ^ 2 - p + 1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hden hfac
  rw [div_eq_div_iff hden hden2]
  ring

/-- $\psi'(C_p \times C_p)$ can be arbitrarily small (`Largesum.tex:86`): for every
$\varepsilon > 0$, there exists a prime $p$ with $\psi'(C_p \times C_p) < \varepsilon$. -/
theorem exists_prime_normalizedElementOrderSum_zmod_prod_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, p.Prime ∧
      (Group.normalizedElementOrderSum
          (Multiplicative (ZMod p) × Multiplicative (ZMod p)) : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 2)
  have hreal :
      (Group.normalizedElementOrderSum
          (Multiplicative (ZMod p) × Multiplicative (ZMod p)) : ℝ) =
        Real.nonCyclicElementOrderBound (p : ℝ) := by
    rw [Group.normalizedElementOrderSum_zmod_prime_prod hp,
      ← Real.nonCyclicElementOrderBound_natCast]
  have hlt1 : Real.nonCyclicElementOrderBound (p : ℝ) < 1 / ((p : ℝ) - 1) :=
    Real.nonCyclicElementOrderBound_lt_one_div_sub_one (by exact_mod_cast hp.two_le)
  have hle_N : ((N : ℝ) + 1) ≤ (p : ℝ) - 1 := by
    linarith [show (N : ℝ) + 2 ≤ p by exact_mod_cast hNp]
  have hle_div : 1 / ((p : ℝ) - 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hle_N
  exact ⟨p, hp, hreal ▸ lt_trans (lt_of_lt_of_le hlt1 hle_div) hN⟩

/-- Alternative formula for $\psi'(D_{2^a})$ (`Largesum.tex:108`): for every $a \ge 1$,
$\psi'(D_{2^a}) = \frac{1}{4} + \frac{3}{4} \cdot \frac{2^{a+2} + 1}{2^{2a+1} + 1}$. -/
theorem dihedral_two_pow_normalizedElementOrderSum_alt {a : ℕ} (ha : 1 ≤ a) :
    Group.normalizedElementOrderSum (DihedralGroup (2 ^ (a - 1))) =
      1 / 4 + (3 / 4) * (((2 : ℚ) ^ (a + 2) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1)) := by
  rw [DihedralGroup.normalizedElementOrderSum_two_pow ha]
  have hden : (0 : ℚ) < (2 : ℚ) ^ (2 * a + 1) + 1 := by positivity
  have h1 : (2 : ℚ) ^ (2 * a + 1) = 4 * (2 : ℚ) ^ (2 * a - 1) := by
    rw [show 2 * a + 1 = (2 * a - 1) + 2 by omega, pow_add]; ring
  have h2 : (2 : ℚ) ^ (a + 2) = 4 * (2 : ℚ) ^ a := by
    rw [pow_add]; ring
  rw [h1, h2]
  field_simp [hden.ne']
  ring

/-- Special value $\psi'(D_6) = 13 / 21$ (`Largesum.tex:76`). -/
theorem normalizedElementOrderSum_dihedral_six_eq :
    Group.normalizedElementOrderSum (DihedralGroup 3) = 13 / 21 := by
  rw [dihedral_normalizedElementOrderSum_of_odd (by decide) (by decide),
    Nat.cyclicElementOrderSum_three]
  norm_num

/-- Special value $\psi'(D_{12}) = 3 / 7$ (`Largesum.tex:240`). -/
theorem normalizedElementOrderSum_dihedral_twelve_eq :
    Group.normalizedElementOrderSum (DihedralGroup 6) = 3 / 7 := by
  have hcard : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have hcyc6 : Nat.cyclicElementOrderSum 6 = 21 := Nat.cyclicElementOrderSum_six
  have hcyc12 : Nat.cyclicElementOrderSum 12 = 77 := by
    rw [show (12 : ℕ) = 4 * 3 by decide,
      (by decide : Nat.Coprime 4 3).cyclicElementOrderSum_mul,
      Nat.cyclicElementOrderSum_three, show Nat.cyclicElementOrderSum 4 = 11 by
        simpa using Nat.prime_two.cyclicElementOrderSum_pow 2]
  rw [Group.normalizedElementOrderSum_def, DihedralGroup.elementOrderSum 6, hcard, hcyc6, hcyc12]
  norm_num

/-- Special value $\psi'(D_{14}) = 19 / 43 = \psi'(D_8)$ (`Largesum.tex:247`). -/
theorem normalizedElementOrderSum_dihedral_seven_eq :
    Group.normalizedElementOrderSum (DihedralGroup 7) = 19 / 43 ∧
      Group.normalizedElementOrderSum (DihedralGroup 7) =
        Group.normalizedElementOrderSum (DihedralGroup 4) := by
  have h7cyc : (Nat.cyclicElementOrderSum 7 : ℚ) = 43 := by
    have h := (by decide : Nat.Prime 7).cast_cyclicElementOrderSum_pow 1
    rw [pow_one] at h; rw [h]; norm_num
  have h7 : Group.normalizedElementOrderSum (DihedralGroup 7) = 19 / 43 := by
    rw [dihedral_normalizedElementOrderSum_of_odd (by decide) (by decide), h7cyc]
    norm_num
  have h4 : Group.normalizedElementOrderSum (DihedralGroup 4) = 19 / 43 := by
    have h := DihedralGroup.normalizedElementOrderSum_two_pow (n := 3) (by decide)
    norm_num at h; exact h
  exact ⟨h7, h7.trans h4.symm⟩

/-- An order-preserving bijection between finite groups implies equal element-order slice counts
for every order $d$ and equal normalized element-order sums $\psi'$. -/
theorem elementOrder_distribution_eq_of_orderOf_equiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (e : G₁ ≃ G₂) (hord : ∀ g : G₁, orderOf (e g) = orderOf g) :
    (∀ d : ℕ, Nat.card {g : G₁ // orderOf g = d} = Nat.card {g : G₂ // orderOf g = d}) ∧
      Group.normalizedElementOrderSum G₁ = Group.normalizedElementOrderSum G₂ := by
  let _ := Fintype.ofFinite G₁; let _ := Fintype.ofFinite G₂
  have hdist : ∀ d : ℕ,
      Nat.card {g : G₁ // orderOf g = d} = Nat.card {g : G₂ // orderOf g = d} := fun d ↦ by
    refine Nat.card_congr ⟨fun g ↦ ⟨e g.1, (hord g.1).trans g.2⟩,
      fun y ↦ ⟨e.symm y.1, by rw [← hord (e.symm y.1), e.apply_symm_apply, y.2]⟩,
      fun g ↦ Subtype.ext (e.symm_apply_apply g.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  have hsum : Monoid.elementOrderSum G₁ = Monoid.elementOrderSum G₂ := by
    rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    exact Fintype.sum_equiv e _ _ fun g ↦ (hord g).symm
  have hpsi : Group.normalizedElementOrderSum G₁ = Group.normalizedElementOrderSum G₂ := by
    rw [Group.normalizedElementOrderSum_def, Group.normalizedElementOrderSum_def,
      Nat.card_congr e, hsum]
  exact ⟨hdist, hpsi⟩

private def zmodMulCongr {m n : ℕ} (h : m = n) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod n) := by
  subst h; exact MulEquiv.refl _

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private lemma mod2_coset_orderOf {k : ℕ} (hk : 1 ≤ k) (x : Multiplicative (ZMod (2 ^ (k + 2)))) :
    orderOf (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ : ModularMaximalCyclicGroup 2 k) =
      if x = 1 then 2 else orderOf x := by
  let g : ModularMaximalCyclicGroup 2 k := ⟨x, Multiplicative.ofAdd 1⟩
  have hg_ne : g ≠ 1 := fun h ↦ by
    have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
    exact absurd (ofAdd.injective hr) (by decide)
  have hcard : Nat.card (ModularMaximalCyclicGroup 2 k) = 2 ^ (k + 3) :=
    ModularMaximalCyclicGroup.nat_card 2 k
  have h2dvd : 2 ∣ orderOf g := by
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ orderOf_dvd_natCard g)
    have hr0 : r ≠ 0 := fun h0 ↦ hg_ne (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
    exact hr ▸ dvd_pow_self 2 hr0
  have hg_ord : orderOf g = 2 * orderOf (g ^ 2) := by
    rw [orderOf_pow, Nat.gcd_eq_right h2dvd, Nat.mul_div_cancel' h2dvd]
  let i : ZMod (2 ^ (k + 2)) := toAdd x
  have hg_sq : g ^ 2 = SemidirectProduct.inl (ofAdd
      (2 * i * (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
        (2 : ZMod (2 ^ (k + 2))) ^ k))) := by
    simpa only [g, i, ofAdd_toAdd] using ModularMaximalCyclicGroup.sq_mk_two k i 1
  have hu : IsUnit (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
      (2 : ZMod (2 ^ (k + 2))) ^ k) :=
    ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow hk 1
  have hord_sq : orderOf (g ^ 2) = addOrderOf i / Nat.gcd (addOrderOf i) 2 := by
    rw [hg_sq, orderOf_injective _ SemidirectProduct.inl_injective]
    change addOrderOf (2 * i * _) = _
    have hadd_u : addOrderOf (i * (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
        (2 : ZMod (2 ^ (k + 2))) ^ k)) = addOrderOf i :=
      addOrderOf_eq_addOrderOf_iff.mpr fun m ↦ by rw [← smul_mul_assoc, hu.mul_left_eq_zero]
    rw [show 2 * i * (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
        (2 : ZMod (2 ^ (k + 2))) ^ k) =
      (2 : ℕ) • (i * (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
        (2 : ZMod (2 ^ (k + 2))) ^ k)) by
        rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc],
      addOrderOf_nsmul, hadd_u]
  rw [hg_ord, hord_sq]
  split_ifs with hx
  · have hi0 : i = 0 := by simp [i, hx]
    rw [hi0, addOrderOf_zero]; norm_num
  · have hx_ord : orderOf x = addOrderOf i := rfl
    have h2i : 2 ∣ addOrderOf i := by
      have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
      have hcardH : Nat.card (Multiplicative (ZMod (2 ^ (k + 2)))) = 2 ^ (k + 2) := by
        rw [Nat.card_congr toAdd, Nat.card_zmod]
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hcardH ▸ orderOf_dvd_natCard x)
      have hr0 : r ≠ 0 := fun h0 ↦ hx (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
      rw [← hx_ord, hr]; exact dvd_pow_self 2 hr0
    rw [← hx_ord] at h2i
    rw [← hx_ord, Nat.gcd_eq_right h2i, Nat.mul_div_cancel' h2i]

private lemma zmod_two_pow_lcm_two {m : ℕ} (x : Multiplicative (ZMod (2 ^ m))) :
    Nat.lcm (orderOf x) 2 = if x = 1 then 2 else orderOf x := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero _ two_ne_zero⟩
  split_ifs with hx
  · rw [hx, orderOf_one, Nat.lcm_one_left]
  · have hcard : Nat.card (Multiplicative (ZMod (2 ^ m))) = 2 ^ m := by
      rw [Nat.card_congr toAdd, Nat.card_zmod]
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ orderOf_dvd_natCard x)
    have hr0 : r ≠ 0 := fun h0 ↦ hx (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
    exact Nat.lcm_eq_left (hr ▸ dvd_pow_self 2 hr0)

/-- **Equal order distributions, Pair 1** (`Largesum.tex:244`): for every $a \ge 4$,
$C_{2^{a-1}} \times C_2$ and $M_{2^a}$ have the same distribution of element orders and equal
$\psi'$ values. -/
theorem order_dist_prod_two_pow_vs_modular_two {a : ℕ} (ha : 4 ≤ a) :
    (∃ e : Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2) ≃
        ModularMaximalCyclicGroup 2 (a - 3), ∀ g, orderOf (e g) = orderOf g) ∧
      (∀ d : ℕ,
        Nat.card {g : Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2) //
          orderOf g = d} =
          Nat.card {g : ModularMaximalCyclicGroup 2 (a - 3) // orderOf g = d}) ∧
      Group.normalizedElementOrderSum
          (Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2)) =
        Group.normalizedElementOrderSum (ModularMaximalCyclicGroup 2 (a - 3)) := by
  have hk : 1 ≤ a - 3 := by omega
  have hpow : a - 1 = a - 3 + 2 := by omega
  let ez : Multiplicative (ZMod (2 ^ (a - 1))) ≃* Multiplicative (ZMod (2 ^ (a - 3 + 2))) :=
    zmodMulCongr (congrArg (2 ^ ·) hpow)
  let e : Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2) ≃
      ModularMaximalCyclicGroup 2 (a - 3) :=
    ⟨fun p ↦ ⟨ez p.1, p.2⟩, fun g ↦ (ez.symm g.left, g.right),
      fun ⟨_, _⟩ ↦ Prod.ext (ez.symm_apply_apply _) rfl,
      fun ⟨_, _⟩ ↦ SemidirectProduct.ext (ez.apply_symm_apply _) rfl⟩
  have hord : ∀ p, orderOf (e p) = orderOf p := fun ⟨x, y⟩ ↦ by
    have hy_cases : y = 1 ∨ y = ofAdd (1 : ZMod 2) :=
      (zmod2_cases (toAdd y)).imp (fun h0 ↦ toAdd.injective (by simpa using h0))
        (fun h1 ↦ toAdd.injective h1)
    rcases hy_cases with rfl | rfl
    · change orderOf (SemidirectProduct.inl (ez x) : ModularMaximalCyclicGroup 2 (a - 3)) = _
      rw [orderOf_injective _ SemidirectProduct.inl_injective, ez.orderOf_eq, Prod.orderOf_mk,
        orderOf_one, Nat.lcm_one_right]
    · change orderOf (⟨ez x, ofAdd (1 : ZMod 2)⟩ : ModularMaximalCyclicGroup 2 (a - 3)) = _
      rw [mod2_coset_orderOf hk, Prod.orderOf_mk,
        show orderOf (ofAdd (1 : ZMod 2)) = 2 by
          change addOrderOf (1 : ZMod 2) = 2; rw [ZMod.addOrderOf_one],
        zmod_two_pow_lcm_two]
      simp only [ez.orderOf_eq, map_eq_one_iff ez ez.injective]
  exact ⟨⟨e, hord⟩, elementOrder_distribution_eq_of_orderOf_equiv e hord⟩

/-- **Equal order distributions, Pair 2** (`Largesum.tex:245`): for every $a \ge 4$,
$C_{2^{a-1}} \times D_6$ and $C_3 \rtimes M_{2^a}$ have the same distribution of element orders
and equal $\psi'$ values. -/
theorem order_dist_prod_dihedral6_vs_c3SemidirectMod2 {a : ℕ} (ha : 4 ≤ a) :
    (∃ e : Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3 ≃ C3SemidirectMod2 (a - 3),
        ∀ g, orderOf (e g) = orderOf g) ∧
      (∀ d : ℕ,
        Nat.card {g : Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3 // orderOf g = d} =
          Nat.card {g : C3SemidirectMod2 (a - 3) // orderOf g = d}) ∧
      Group.normalizedElementOrderSum (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3) =
        Group.normalizedElementOrderSum (C3SemidirectMod2 (a - 3)) := by
  have hk : 1 ≤ a - 3 := by omega
  have hpow : a - 1 = a - 3 + 2 := by omega
  let ez : Multiplicative (ZMod (2 ^ (a - 1))) ≃* Multiplicative (ZMod (2 ^ (a - 3 + 2))) :=
    zmodMulCongr (congrArg (2 ^ ·) hpow)
  let e : Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3 ≃ C3SemidirectMod2 (a - 3) :=
    ⟨fun p ↦ match p.2 with
      | DihedralGroup.r i => ⟨ofAdd i, ⟨ez p.1, 1⟩⟩
      | DihedralGroup.sr i => ⟨ofAdd i, ⟨ez p.1, ofAdd 1⟩⟩,
     fun g ↦ if toAdd g.right.right = 0 then (ez.symm g.right.left, DihedralGroup.r (toAdd g.left))
       else (ez.symm g.right.left, DihedralGroup.sr (toAdd g.left)),
     fun p ↦ by
       rcases p with ⟨u, i | i⟩
       · simp [ez.symm_apply_apply]
       · simp [ez.symm_apply_apply, show (1 : ZMod 2) ≠ 0 by decide],
     fun g ↦ by
       rcases zmod2_cases (toAdd g.right.right) with h0 | h1
       · simp only [h0, ↓reduceIte]
         exact SemidirectProduct.ext (ofAdd_toAdd _) (SemidirectProduct.ext (ez.apply_symm_apply _)
           (toAdd.injective h0.symm))
       · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
         exact SemidirectProduct.ext (ofAdd_toAdd _) (SemidirectProduct.ext (ez.apply_symm_apply _)
           (toAdd.injective h1.symm))⟩
  have hord : ∀ p, orderOf (e p) = orderOf p := fun ⟨u, d⟩ ↦ by
    have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hu_dvd : orderOf u ∣ 2 ^ (a - 1) := by
      simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard u
    rcases d with i | i
    · have hsplit : (⟨ofAdd i, ⟨ez u, 1⟩⟩ : C3SemidirectMod2 (a - 3)) =
          SemidirectProduct.inl (ofAdd i) * SemidirectProduct.inr ⟨ez u, 1⟩ := by ext <;> simp
      have hcomm : Commute
          (SemidirectProduct.inl (φ := mod2InvAction (a - 3)) (ofAdd i))
          (SemidirectProduct.inr ⟨ez u, 1⟩) := by
        rw [Commute, SemiconjBy]; apply SemidirectProduct.ext <;> simp
      have hi3 : orderOf (ofAdd i : Multiplicative (ZMod 3)) ∣ 3 := by
        simpa [Nat.card_congr toAdd, Nat.card_zmod] using orderOf_dvd_natCard (ofAdd i)
      have hcop : Nat.Coprime
          (orderOf (SemidirectProduct.inl (φ := mod2InvAction (a - 3)) (ofAdd i)))
          (orderOf (SemidirectProduct.inr (φ := mod2InvAction (a - 3))
            (⟨ez u, 1⟩ : ModularMaximalCyclicGroup 2 (a - 3)))) := by
        have h1 : (⟨ez u, 1⟩ : ModularMaximalCyclicGroup 2 (a - 3)) =
            SemidirectProduct.inl (ez u) := rfl
        rw [orderOf_injective _ SemidirectProduct.inl_injective,
          orderOf_injective _ SemidirectProduct.inr_injective, h1,
          orderOf_injective _ SemidirectProduct.inl_injective, ez.orderOf_eq]
        exact ((by decide : Nat.Coprime 3 2).pow_right (a - 1)).coprime_dvd_left hi3
          |>.coprime_dvd_right hu_dvd
      have hord_r : orderOf (DihedralGroup.r i) = orderOf (ofAdd i : Multiplicative (ZMod 3)) := by
        let rHom : Multiplicative (ZMod 3) →* DihedralGroup 3 :=
          ⟨⟨fun x ↦ DihedralGroup.r (toAdd x), rfl⟩, fun _ _ ↦ by simp [DihedralGroup.r_mul_r]⟩
        have hrInj : Function.Injective rHom := fun _ _ h ↦ toAdd.injective (DihedralGroup.r.inj h)
        exact orderOf_injective rHom hrInj (ofAdd i)
      change orderOf (⟨ofAdd i, ⟨ez u, 1⟩⟩ : C3SemidirectMod2 (a - 3)) = _
      rw [hsplit, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
        orderOf_injective _ SemidirectProduct.inl_injective,
        orderOf_injective _ SemidirectProduct.inr_injective,
        show (⟨ez u, 1⟩ : ModularMaximalCyclicGroup 2 (a - 3)) = SemidirectProduct.inl (ez u) from
          rfl,
        orderOf_injective _ SemidirectProduct.inl_injective, ez.orderOf_eq, Prod.orderOf_mk,
        hord_r, (Nat.Coprime.symm (by
          exact ((by decide : Nat.Coprime 3 2).pow_right (a - 1)).coprime_dvd_left hi3
            |>.coprime_dvd_right hu_dvd)).lcm_eq_mul, mul_comm]
    · let h : ModularMaximalCyclicGroup 2 (a - 3) := ⟨ez u, ofAdd 1⟩
      let g : C3SemidirectMod2 (a - 3) := ⟨ofAdd i, h⟩
      have hact : mod2InvAction (a - 3) h (ofAdd i) = (ofAdd i)⁻¹ := by
        rw [mod2InvAction_apply]; simp [h, zmodTwoInvAction_ofAdd_one]
      have hgsq : g ^ 2 = SemidirectProduct.inr (h ^ 2) := by
        rw [sq]; apply SemidirectProduct.ext
        · change ofAdd i * mod2InvAction (a - 3) h (ofAdd i) = 1
          rw [hact, mul_inv_cancel]
        · change h * h = h ^ 2; rw [sq]
      have hord_h : orderOf h = if u = 1 then 2 else orderOf u := by
        dsimp only [h]; rw [mod2_coset_orderOf hk]
        simp only [ez.orderOf_eq, map_eq_one_iff ez ez.injective]
      have h2dvd : 2 ∣ orderOf h := by
        rw [hord_h]; split_ifs with hu1
        · exact dvd_refl 2
        · obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu_dvd
          have hr0 : r ≠ 0 := fun h0 ↦ hu1 (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
          exact hr ▸ dvd_pow_self 2 hr0
      have hord_g : orderOf g = orderOf h := by
        rw [orderOf_eq_orderOf_iff]; intro m
        constructor
        · intro hm
          have h1 := congrArg SemidirectProduct.rightHom hm; simpa [g, map_pow] using h1
        · intro hm
          obtain ⟨r, rfl⟩ := h2dvd.trans (orderOf_dvd_of_pow_eq_one hm)
          rw [pow_mul, hgsq, ← map_pow, ← pow_mul, hm, map_one]
      change orderOf g = _
      rw [hord_g, hord_h, Prod.orderOf_mk, DihedralGroup.orderOf_sr, zmod_two_pow_lcm_two]
  have : Finite (C3SemidirectMod2 (a - 3)) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact ⟨⟨e, hord⟩, elementOrder_distribution_eq_of_orderOf_equiv e hord⟩

private lemma modular_odd_orderOf_eq {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (g : ModularMaximalCyclicGroup p k) :
    orderOf g = orderOf (g.left, g.right) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpowp : g ^ p = SemidirectProduct.inl (g.left ^ p) := by
    rw [ModularMaximalCyclicGroup.pow_of_odd hodd g]; congr 1
    exact toAdd.injective (by simp [nsmul_eq_mul])
  rw [orderOf_eq_orderOf_iff]; intro m
  by_cases hy : g.right = 1
  · have hg : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hy
    conv_lhs => rw [hg]
    rw [← map_pow, map_eq_one_iff _ SemidirectProduct.inl_injective, Prod.pow_mk, Prod.mk_eq_one,
      hy, one_pow]; simp
  · have : NeZero p := ⟨hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    have hyp : g.right ^ p = 1 := toAdd.injective
      (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self p, zero_mul])
    have hy_ord : orderOf g.right = p := orderOf_eq_prime hyp hy
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hrm : g.right ^ m = 1 := by
        have h1 := congrArg SemidirectProduct.rightHom hm; rwa [map_pow, map_one] at h1
      obtain ⟨r, rfl⟩ := hy_ord ▸ orderOf_dvd_of_pow_eq_one hrm
      rw [pow_mul, hpowp, ← map_pow, map_eq_one_iff _ SemidirectProduct.inl_injective] at hm
      exact Prod.ext (by simpa [pow_mul] using hm) hrm
    · obtain ⟨r, rfl⟩ := hy_ord ▸ orderOf_dvd_of_pow_eq_one (congrArg Prod.snd hm)
      have hl : g.left ^ (p * r) = 1 := congrArg Prod.fst hm
      rw [pow_mul, hpowp, ← map_pow, ← pow_mul, hl, map_one]

/-- **Equal order distributions, Pair 3** (`Largesum.tex:246`): for every odd prime $p$ and every
$b \ge 3$ (in particular $p = 3$, Table 1 Rows 10 and 11), $C_{p^{b-1}} \times C_p$ and $M_{p^b}$
have the same distribution of element orders and equal $\psi'$ values. -/
theorem order_dist_prod_odd_prime_pow_vs_modular {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb : 3 ≤ b) :
    (∃ e : Multiplicative (ZMod (p ^ (b - 1))) × Multiplicative (ZMod p) ≃
        ModularMaximalCyclicGroup p (b - 3), ∀ g, orderOf (e g) = orderOf g) ∧
      (∀ d : ℕ,
        Nat.card {g : Multiplicative (ZMod (p ^ (b - 1))) × Multiplicative (ZMod p) //
          orderOf g = d} =
          Nat.card {g : ModularMaximalCyclicGroup p (b - 3) // orderOf g = d}) ∧
      Group.normalizedElementOrderSum
          (Multiplicative (ZMod (p ^ (b - 1))) × Multiplicative (ZMod p)) =
        Group.normalizedElementOrderSum (ModularMaximalCyclicGroup p (b - 3)) := by
  have : NeZero (p ^ (b - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (b - 3 + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite (ModularMaximalCyclicGroup p (b - 3)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hpow : b - 1 = b - 3 + 2 := by omega
  let ez : Multiplicative (ZMod (p ^ (b - 1))) ≃* Multiplicative (ZMod (p ^ (b - 3 + 2))) :=
    zmodMulCongr (congrArg (p ^ ·) hpow)
  let e : Multiplicative (ZMod (p ^ (b - 1))) × Multiplicative (ZMod p) ≃
      ModularMaximalCyclicGroup p (b - 3) :=
    ⟨fun x ↦ ⟨ez x.1, x.2⟩, fun g ↦ (ez.symm g.left, g.right),
      fun ⟨_, _⟩ ↦ Prod.ext (ez.symm_apply_apply _) rfl,
      fun ⟨_, _⟩ ↦ SemidirectProduct.ext (ez.apply_symm_apply _) rfl⟩
  have hord : ∀ x, orderOf (e x) = orderOf x := fun ⟨u, v⟩ ↦ by
    change orderOf (⟨ez u, v⟩ : ModularMaximalCyclicGroup p (b - 3)) = _
    rw [modular_odd_orderOf_eq hp hp2 ⟨ez u, v⟩, Prod.orderOf_mk, Prod.orderOf_mk, ez.orderOf_eq]
  exact ⟨⟨e, hord⟩, elementOrder_distribution_eq_of_orderOf_equiv e hord⟩

end IntroductoryFormulasAndOrderDistributions

end Papers.arxiv_2610_27846
