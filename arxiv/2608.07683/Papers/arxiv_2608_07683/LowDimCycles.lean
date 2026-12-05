module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07683.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Cycles in the Projective Incidence Complex

This module characterizes the $1$-cycles and $2$-cycles of the projective incidence complex over
$\mathbb{F}_q$ with coefficients in a commutative ring $K$, establishing their vanishing in low
ambient dimensions, the classification of $2$-cycles in dimension $3$, the $2(q+1)$ lower bound in
dimension at least $4$, the explicit $2(q+1)$ hyperbolic-quadric regulus $2$-cycle in
$\mathbb{F}_q^4$, and the resulting exact values of the cycle girth $\gamma_1$ and $\gamma_2$.

## Main declarations

- **Degree $1$ cycles and girth**: `mem_cycles_one_iff`, `cycles_one_eq_bot_of_finrank_le_one`,
  `two_le_support_card_of_mem_cycles_one`, `exists_cycle_one_support_card_eq_two`,
  `cycleGirth_one`.
- **Degree $2$ vanishing and dimension $3$**: `cycles_two_eq_bot_of_finrank_le_two`,
  `mem_cycles_two_finrank_three_eq_smul_boundary`, `support_card_eq_qInt_three_of_finrank_three`,
  `cycleGirth_two_finrank_three`.
- **Degree $2$ lower bound**: `two_mul_q_add_one_le_support_card_of_mem_cycles_two`.
- **Hyperbolic-quadric regulus cycle and girth in dimension $\ge 4$**: `regulusPlaneA`,
  `regulusPlaneAInf`, `regulusPlaneB`, `regulusPlaneBInf`, `regulusPlaneA_submodule`,
  `regulusPlaneAInf_submodule`, `regulusPlaneB_submodule`, `regulusPlaneBInf_submodule`,
  `mem_regulusPlaneA_iff`, `mem_regulusPlaneAInf_iff`, `mem_regulusPlaneB_iff`,
  `mem_regulusPlaneBInf_iff`, `regulusCycle`, `regulusCycle_eq_sum`, `regulusCycle_mem_cycles`,
  `regulusCycle_support_card`, `regulusCycle_ne_zero`,
  `exists_cycle_two_support_card_eq_two_mul_succ`, `cycleGirth_two_ge_four`.

## Source correspondence

- `support.tex`:
  - Item 1 ($d = 1$): `mem_cycles_one_iff`, `cycles_one_eq_bot_of_finrank_le_one`,
    `two_le_support_card_of_mem_cycles_one`, `exists_cycle_one_support_card_eq_two`,
    `cycleGirth_one`.
  - Item 2 ($d = 2$, $n \le 2$): `cycles_two_eq_bot_of_finrank_le_two`.
  - Item 2 ($d = 2$, $n = 3$): `mem_cycles_two_finrank_three_eq_smul_boundary`,
    `support_card_eq_qInt_three_of_finrank_three`, `cycleGirth_two_finrank_three`.
  - Item 2 ($d = 2$, $n \ge 4$, lower bound):
    `two_mul_q_add_one_le_support_card_of_mem_cycles_two`.
  - Item 2 ($d = 2$, $n \ge 4$, regulus construction and girth): `regulusPlaneA`,
    `regulusPlaneAInf`, `regulusPlaneB`, `regulusPlaneBInf`, `regulusCycle`,
    `regulusCycle_mem_cycles`, `regulusCycle_support_card`, `regulusCycle_ne_zero`,
    `exists_cycle_two_support_card_eq_two_mul_succ`, `cycleGirth_two_ge_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Subspace Intersection and Incidence Helpers -/

section SubspaceHelpers

variable {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V]

private lemma exists_nonzero_mem_of_grassmannian_one (L : Grassmannian Fq 1 V) :
    ∃ v : V, v ≠ 0 ∧ v ∈ L := by
  obtain ⟨v, hvL, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (L.submodule_ne_bot_of_one_le le_rfl)
  exact ⟨v, hv0, hvL⟩

private lemma grassmannian_one_le_iff_mem {L : Grassmannian Fq 1 V} {U : Submodule Fq V}
    {v : V} (hv0 : v ≠ 0) (hvL : v ∈ L) : L.submodule ≤ U ↔ v ∈ U := by
  have hle : Fq ∙ v ≤ L.submodule := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
  have heq : Fq ∙ v = L.submodule := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_singleton hv0, L.finrank_submodule]
  rw [← heq, Submodule.span_le, Set.singleton_subset_iff]
  rfl

private lemma finrank_inf_eq_one_of_ne_of_le [FiniteDimensional Fq V]
    {P Q : Grassmannian Fq 2 V} (hPQ : P ≠ Q)
    {H : Submodule Fq V} (hPH : P.submodule ≤ H) (hQH : Q.submodule ≤ H)
    (hH : Module.finrank Fq H = 3) :
    Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) = 1 := by
  have hsup_le : P.submodule ⊔ Q.submodule ≤ H := sup_le hPH hQH
  have hsup_dim : Module.finrank Fq ↥(P.submodule ⊔ Q.submodule) ≤ 3 :=
    (Submodule.finrank_mono hsup_le).trans_eq hH
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq P.submodule Q.submodule
  rw [P.finrank_submodule, Q.finrank_submodule] at hadd
  have hlt : Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) < 2 := by
    by_contra hge
    have hle2 : 2 ≤ Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) := Nat.le_of_not_lt hge
    have hleP : Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) ≤ 2 :=
      (Submodule.finrank_mono inf_le_left).trans_eq P.finrank_submodule
    have hinfP : P.submodule ⊓ Q.submodule = P.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [P.finrank_submodule]; omega)
    have heq : P.submodule = Q.submodule :=
      Submodule.eq_of_le_of_finrank_eq (hinfP ▸ inf_le_right)
        (by rw [P.finrank_submodule, Q.finrank_submodule])
    exact hPQ (Grassmannian.ext heq)
  omega

private lemma grassmannian_two_sup_inf_of_mem {P Q : Grassmannian Fq 2 V}
    {L : Grassmannian Fq 1 V} (hLP : L.submodule ≤ P.submodule)
    (hLQ : L.submodule ≤ Q.submodule) (hPQ : P ≠ Q) :
    Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) = 1 ∧
      Module.finrank Fq ↥(P.submodule ⊔ Q.submodule) = 3 := by
  have hLle : L.submodule ≤ P.submodule ⊓ Q.submodule := le_inf hLP hLQ
  have h1 : 1 ≤ Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) :=
    L.finrank_submodule ▸ Submodule.finrank_mono hLle
  have hle2 : Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans_eq P.finrank_submodule
  have hlt : Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) < 2 := by
    by_contra hge
    have heq2 : Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) = 2 := by omega
    have hinfP : P.submodule ⊓ Q.submodule = P.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [P.finrank_submodule, heq2])
    exact hPQ (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq (hinfP ▸ inf_le_right)
      (by rw [P.finrank_submodule, Q.finrank_submodule])))
  have hinf1 : Module.finrank Fq ↥(P.submodule ⊓ Q.submodule) = 1 := by omega
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq P.submodule Q.submodule
  rw [P.finrank_submodule, Q.finrank_submodule, hinf1] at hadd
  exact ⟨hinf1, by omega⟩

end SubspaceHelpers

section ArithmeticHelpers

private lemma two_le_natCard_field (Fq : Type*) [Field Fq] [Finite Fq] :
    2 ≤ Nat.card Fq := by
  cases nonempty_fintype Fq
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma two_mul_succ_le_qInt_three (q : ℕ) (hq : 2 ≤ q) :
    2 * (q + 1) ≤ qInt q 3 := by
  rw [qInt_succ, qInt_two]
  nlinarith

end ArithmeticHelpers

/-! ### 2. Degree-1 Cycles and Cycle Girth -/

section DegreeOne

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

/-- A $1$-chain $\alpha \in C_1(V; K)$ is a $1$-cycle if and only if the sum of its coefficients
vanishes: $\sum_{L \in \mathrm{supp}(\alpha)} \alpha_L = 0$. -/
theorem mem_cycles_one_iff {α : Chain Fq K V 1} :
    α ∈ cycles Fq K V 1 ↔ ∑ L ∈ α.support, α L = 0 := by
  rw [mem_cycles_iff]
  let pt₀ := Grassmannian.defaultZero Fq V
  have hpt₀ : boundaryMap 1 α pt₀ = ∑ L ∈ α.support, α L := by
    rw [boundaryMap_apply_coeff]
    have hsup : supFinset pt₀.submodule 1 = univGrFinset Fq V 1 := by
      ext L
      simp [pt₀, Grassmannian.defaultZero_submodule]
    rw [hsup]
    symm
    refine Finset.sum_subset (fun L _ ↦ mem_univGrFinset (Fq := Fq) (X := V) L) ?_
    intro L _ hL
    exact Finsupp.notMem_support_iff.mp hL
  constructor
  · intro h
    rw [← hpt₀, h, Finsupp.coe_zero, Pi.zero_apply]
  · intro h
    ext pt
    have hsub : Subsingleton (Grassmannian Fq 0 V) := Grassmannian.subsingleton_zero
    rw [Subsingleton.elim pt pt₀, hpt₀, h, Finsupp.coe_zero, Pi.zero_apply]

/-- When $\dim_{\mathbb{F}_q} V \le 1$, there are no nonzero $1$-cycles: $Z_1(V; K) = 0$. -/
theorem cycles_one_eq_bot_of_finrank_le_one (hV : Module.finrank Fq V ≤ 1) :
    cycles Fq K V 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro α hα
  by_contra h0
  obtain ⟨L, hL⟩ := Finsupp.support_nonempty_iff.mpr h0
  have hsub : Subsingleton (Grassmannian Fq 1 V) := Grassmannian.subsingleton_of_finrank_le hV
  have hsupp : α.support = {L} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hL, fun L' _ ↦ Subsingleton.elim L' L⟩
  have hsum := mem_cycles_one_iff.mp hα
  rw [hsupp, Finset.sum_singleton] at hsum
  exact Finsupp.mem_support_iff.mp hL hsum

/-- Every nonzero $1$-cycle has support of size at least $2$. -/
theorem two_le_support_card_of_mem_cycles_one {α : Chain Fq K V 1}
    (h0 : α ≠ 0) (hα : α ∈ cycles Fq K V 1) : 2 ≤ α.support.card := by
  have hpos : 0 < α.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr h0)
  by_contra hlt
  have hcard1 : α.support.card = 1 := by omega
  obtain ⟨L, hsupp⟩ := Finset.card_eq_one.mp hcard1
  have hL : L ∈ α.support := by rw [hsupp]; exact Finset.mem_singleton_self L
  have hsum := mem_cycles_one_iff.mp hα
  rw [hsupp, Finset.sum_singleton] at hsum
  exact Finsupp.mem_support_iff.mp hL hsum

/-- When $\dim_{\mathbb{F}_q} V \ge 2$ and $K$ is nontrivial, there exists a nonzero $1$-cycle of
support cardinality $2$. -/
theorem exists_cycle_one_support_card_eq_two [Nontrivial K] (hV : 2 ≤ Module.finrank Fq V) :
    ∃ α : Chain Fq K V 1, α ≠ 0 ∧ α ∈ cycles Fq K V 1 ∧ α.support.card = 2 := by
  classical
  have hcard : 1 < Nat.card (Grassmannian Fq 1 V) := by
    rw [natCard_grassmannian_eq, ← qInt_eq_qBinom]
    have hq : 2 ≤ Nat.card Fq := two_le_natCard_field Fq
    have hmono := qInt_mono (Nat.card Fq) hV
    rw [qInt_two] at hmono
    omega
  have hnontriv : Nontrivial (Grassmannian Fq 1 V) := Finite.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨L₁, L₂, hne⟩ := exists_pair_ne (Grassmannian Fq 1 V)
  let α : Chain Fq K V 1 := basisChain L₁ - basisChain L₂
  have hsupp : α.support = {L₁, L₂} := by
    ext L
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [α, Finsupp.sub_apply, basisChain_apply]
    by_cases h1 : L₁ = L <;> by_cases h2 : L₂ = L
    · exact False.elim (hne (h1.trans h2.symm))
    · simp [h1, h2, one_ne_zero]
    · simp [h1, h2, neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)]
    · simp [h1, h2, eq_comm]
  have hcard2 : α.support.card = 2 := by
    rw [hsupp, Finset.card_pair hne]
  have h0 : α ≠ 0 := Finsupp.support_nonempty_iff.mp (by rw [hsupp]; simp)
  have hcyc : α ∈ cycles Fq K V 1 := by
    rw [mem_cycles_one_iff, hsupp, Finset.sum_pair hne]
    simp only [α, Finsupp.sub_apply, basisChain_apply_self, basisChain_apply_of_ne hne,
      basisChain_apply_of_ne hne.symm, sub_zero, zero_sub, add_neg_cancel]
  exact ⟨α, h0, hcyc, hcard2⟩

/-- When $\dim_{\mathbb{F}_q} V \ge 2$ and $K$ is nontrivial, the degree-$1$ cycle girth equals
$2$. -/
theorem cycleGirth_one [Nontrivial K] (hV : 2 ≤ Module.finrank Fq V) :
    cycleGirth Fq K V 1 = 2 := by
  obtain ⟨α₀, h0, hcyc, hcard⟩ := exists_cycle_one_support_card_eq_two (K := K) hV
  refine le_antisymm ?_ ?_
  · rw [← hcard]; exact cycleGirth_le h0 hcyc
  · exact le_cycleGirth ⟨α₀, h0, hcyc⟩ fun α hα0 hαcyc ↦
      two_le_support_card_of_mem_cycles_one hα0 hαcyc

end DegreeOne

/-! ### 3. Degree-2 Vanishing for Ambient Dimension $\le 2$ and Classification in Dimension $3$ -/

section DegreeTwoLowDim

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

/-- When $\dim_{\mathbb{F}_q} V \le 2$, there are no nonzero $2$-cycles: $Z_2(V; K) = 0$. -/
theorem cycles_two_eq_bot_of_finrank_le_two (hV : Module.finrank Fq V ≤ 2) :
    cycles Fq K V 2 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro α hα
  by_contra h0
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr h0
  have hPdim : Module.finrank Fq P.submodule = 2 := P.finrank_submodule
  have hleV : Module.finrank Fq P.submodule ≤ Module.finrank Fq V := Submodule.finrank_le _
  have hV2 : Module.finrank Fq V = 2 := by omega
  have hsub : Subsingleton (Grassmannian Fq 2 V) := Grassmannian.subsingleton_of_finrank_le hV
  obtain ⟨Lsub, hLP, hLdim⟩ :=
    Submodule.exists_le_and_finrank_eq P.submodule (h := 1) (by rw [hPdim]; omega)
  let L : Grassmannian Fq 1 V := ⟨Lsub, inferInstance, hLdim⟩
  have hbd : boundaryMap 2 α L = 0 := by
    rw [mem_cycles_iff.mp hα, Finsupp.coe_zero, Pi.zero_apply]
  rw [boundaryMap_apply_coeff] at hbd
  have hsup : supFinset L.submodule 2 = {P} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨mem_supFinset.mpr hLP, fun U _ ↦ Subsingleton.elim U P⟩
  rw [hsup, Finset.sum_singleton] at hbd
  exact Finsupp.mem_support_iff.mp hP hbd

private lemma boundaryMap_three_ofFinrankEq_apply (hV : Module.finrank Fq V = 3)
    (P : Grassmannian Fq 2 V) :
    (boundaryMap 3 (basisChain (Grassmannian.ofFinrankEq hV)) : Chain Fq K V 2) P = 1 := by
  rw [boundaryMap_basisChain, Finset.sum_apply']
  classical
  have hsub : subFinset (Grassmannian.ofFinrankEq hV).submodule 2 = univGrFinset Fq V 2 := by
    ext W; simp [Grassmannian.ofFinrankEq_submodule]
  rw [hsub]
  simp [basisChain_apply]

/-- When $\dim_{\mathbb{F}_q} V = 3$ and $(q + 1) 1_K = 0$, every $2$-cycle is a scalar multiple
of $\partial_3 [V]$. -/
theorem mem_cycles_two_finrank_three_eq_smul_boundary (hV : Module.finrank Fq V = 3)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K V 2} (hα : α ∈ cycles Fq K V 2) :
    ∃ c : K, α = c • boundaryMap 3 (basisChain (Grassmannian.ofFinrankEq hV)) := by
  classical
  let s : K := ∑ P ∈ univGrFinset Fq V 2, α P
  refine ⟨s, ?_⟩
  ext P₀
  rw [Finsupp.smul_apply, boundaryMap_three_ofFinrankEq_apply hV P₀, smul_eq_mul, mul_one]
  have hsumL : ∑ L ∈ subFinset P₀.submodule 1, boundaryMap 2 α L = 0 := by
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    rw [mem_cycles_iff.mp hα, Finsupp.coe_zero, Pi.zero_apply]
  have hrewrite :
      ∑ L ∈ subFinset P₀.submodule 1, boundaryMap 2 α L =
        ∑ L ∈ subFinset P₀.submodule 1,
          ∑ P ∈ univGrFinset Fq V 2, if L.submodule ≤ P.submodule then α P else 0 := by
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [boundaryMap_apply_coeff, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext P; simp
  rw [hrewrite, Finset.sum_comm] at hsumL
  have hinner :
      ∑ P ∈ univGrFinset Fq V 2,
          ∑ L ∈ subFinset P₀.submodule 1, (if L.submodule ≤ P.submodule then α P else 0) =
        ((Nat.card Fq + 1 : ℕ) : K) * α P₀ +
          ∑ P ∈ (univGrFinset Fq V 2).erase P₀, α P := by
    have hsplit : ∀ P ∈ univGrFinset Fq V 2,
        (∑ L ∈ subFinset P₀.submodule 1, if L.submodule ≤ P.submodule then α P else 0) =
          if P = P₀ then ((Nat.card Fq + 1 : ℕ) : K) * α P₀ else α P := by
      intro P _
      split_ifs with hPP₀
      · subst hPP₀
        have htr : ∀ L ∈ subFinset P.submodule 1,
            (if L.submodule ≤ P.submodule then α P else 0) = α P := fun L hL ↦ by
          simp [mem_subFinset.mp hL]
        rw [Finset.sum_congr rfl htr, Finset.sum_const, nsmul_eq_mul, card_subFinset,
          P.finrank_submodule, ← qInt_eq_qBinom, qInt_two]
      · have hinf := finrank_inf_eq_one_of_ne_of_le hPP₀ (le_top : P.submodule ≤ ⊤)
          (le_top : P₀.submodule ≤ ⊤) (by rw [finrank_top, hV])
        let L₀ : Grassmannian Fq 1 V := ⟨P.submodule ⊓ P₀.submodule, inferInstance, hinf⟩
        have hfilt : (subFinset P₀.submodule 1).filter (fun L ↦ L.submodule ≤ P.submodule) =
            {L₀} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          refine ⟨Finset.mem_filter.mpr ⟨mem_subFinset.mpr inf_le_right, inf_le_left⟩, ?_⟩
          intro L hL
          have hL' := Finset.mem_filter.mp hL
          have hle : L.submodule ≤ P.submodule ⊓ P₀.submodule :=
            le_inf hL'.2 (mem_subFinset.mp hL'.1)
          exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
            (by rw [L.finrank_submodule, L₀.finrank_submodule]))
        rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
    rw [Finset.sum_congr rfl hsplit,
      ← Finset.add_sum_erase (univGrFinset Fq V 2)
        (fun P ↦ if P = P₀ then ((Nat.card Fq + 1 : ℕ) : K) * α P₀ else α P)
        (mem_univGrFinset P₀)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    split_ifs with h
    · exact False.elim (Finset.ne_of_mem_erase hP h)
    · rfl
  rw [hinner, Nat.cast_add, Nat.cast_one, hq, zero_mul, zero_add] at hsumL
  have hs : s = α P₀ + ∑ P ∈ (univGrFinset Fq V 2).erase P₀, α P :=
    (Finset.add_sum_erase (univGrFinset Fq V 2) (fun P ↦ α P) (mem_univGrFinset P₀)).symm
  rw [hs, hsumL, add_zero]

/-- When $\dim_{\mathbb{F}_q} V = 3$ and $(q + 1) 1_K = 0$, every nonzero $2$-cycle has support
cardinality $[3]_q$. -/
theorem support_card_eq_qInt_three_of_finrank_three (hV : Module.finrank Fq V = 3)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K V 2} (h0 : α ≠ 0)
    (hα : α ∈ cycles Fq K V 2) : α.support.card = qInt (Nat.card Fq) 3 := by
  obtain ⟨c, rfl⟩ := mem_cycles_two_finrank_three_eq_smul_boundary hV hq hα
  have hc : c ≠ 0 := by
    intro hc0
    apply h0
    rw [hc0, zero_smul]
  have hsupp :
      (c • boundaryMap 3 (basisChain (Grassmannian.ofFinrankEq hV)) : Chain Fq K V 2).support =
        univGrFinset Fq V 2 := by
    ext P
    rw [Finsupp.mem_support_iff, Finsupp.smul_apply, boundaryMap_three_ofFinrankEq_apply hV P,
      smul_eq_mul, mul_one]
    simp [hc]
  rw [hsupp, ← show subFinset (⊤ : Submodule Fq V) 2 = univGrFinset Fq V 2 by ext; simp,
    card_subFinset, finrank_top, hV, ← show 3 - 1 = 2 by rfl,
    qBinom_symm (Nat.card Fq) (by decide : 1 ≤ 3)]
  exact (qInt_eq_qBinom (Nat.card Fq) 3).symm

/-- When $\dim_{\mathbb{F}_q} V = 3$, $(q + 1) 1_K = 0$, and $K$ is nontrivial, the degree-$2$
cycle girth equals $[3]_q$. -/
theorem cycleGirth_two_finrank_three [Nontrivial K] (hV : Module.finrank Fq V = 3)
    (hq : (Nat.card Fq : K) + 1 = 0) : cycleGirth Fq K V 2 = qInt (Nat.card Fq) 3 := by
  let β : Chain Fq K V 2 := boundaryMap 3 (basisChain (Grassmannian.ofFinrankEq hV))
  have hβcyc : β ∈ cycles Fq K V 2 := by
    rw [mem_cycles_iff]; exact boundaryMap_comp_boundaryMap hq 2 _
  obtain ⟨Psub, -, hPdim⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq V) (h := 2)
      (by rw [finrank_top, hV]; omega)
  let P : Grassmannian Fq 2 V := ⟨Psub, inferInstance, hPdim⟩
  have hβ0 : β ≠ 0 := by
    intro h0
    have h1 : β P = 1 := boundaryMap_three_ofFinrankEq_apply hV P
    rw [h0, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hβcard : β.support.card = qInt (Nat.card Fq) 3 :=
    support_card_eq_qInt_three_of_finrank_three hV hq hβ0 hβcyc
  refine le_antisymm ?_ ?_
  · rw [← hβcard]; exact cycleGirth_le hβ0 hβcyc
  · exact le_cycleGirth ⟨β, hβ0, hβcyc⟩ fun α hα0 hαcyc ↦
      (support_card_eq_qInt_three_of_finrank_three hV hq hα0 hαcyc).ge

end DegreeTwoLowDim

/-! ### 4. Lower Bound on Support of Degree-2 Cycles -/

section DegreeTwoLowerBound

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

private noncomputable def slice3 (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V) :
    Chain Fq K V 2 :=
  ∑ P ∈ subFinset H.submodule 2, α P • basisChain P

private lemma slice3_apply_of_le (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V)
    {P : Grassmannian Fq 2 V} (hPH : P.submodule ≤ H.submodule) :
    slice3 α H P = α P := by
  classical
  rw [slice3, Finset.sum_apply']
  simp only [Finsupp.smul_apply, basisChain_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_subFinset, hPH, ↓reduceIte]

private lemma slice3_apply_of_not_le (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V)
    {P : Grassmannian Fq 2 V} (hPH : ¬ P.submodule ≤ H.submodule) :
    slice3 α H P = 0 := by
  classical
  rw [slice3, Finset.sum_apply']
  simp only [Finsupp.smul_apply, basisChain_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_subFinset, hPH, ↓reduceIte]

private lemma mem_support_slice3_iff (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V)
    (P : Grassmannian Fq 2 V) :
    P ∈ (slice3 α H).support ↔ P ∈ α.support ∧ P.submodule ≤ H.submodule := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases hPH : P.submodule ≤ H.submodule
  · rw [slice3_apply_of_le α H hPH]
    exact ⟨fun hne ↦ ⟨hne, hPH⟩, fun ⟨hne, _⟩ ↦ hne⟩
  · rw [slice3_apply_of_not_le α H hPH]
    exact ⟨fun h0 ↦ (h0 rfl).elim, fun ⟨_, h⟩ ↦ (hPH h).elim⟩

private lemma slice3_support_subset (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V) :
    (slice3 α H).support ⊆ α.support := fun P hP ↦ (mem_support_slice3_iff α H P).mp hP |>.1

private lemma slice3_support_le (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V)
    {P : Grassmannian Fq 2 V} (hP : P ∈ (slice3 α H).support) :
    P.submodule ≤ H.submodule :=
  (mem_support_slice3_iff α H P).mp hP |>.2

private lemma exists_outside_of_boundary_slice3_ne_zero {α : Chain Fq K V 2}
    (hα : α ∈ cycles Fq K V 2) {H : Grassmannian Fq 3 V} {L : Grassmannian Fq 1 V}
    (hL : boundaryMap 2 (slice3 α H) L ≠ 0) :
    ∃ P ∈ α.support, ¬ P.submodule ≤ H.submodule ∧ L.submodule ≤ P.submodule := by
  classical
  have hbdα : boundaryMap 2 α L = 0 := by
    rw [mem_cycles_iff.mp hα, Finsupp.coe_zero, Pi.zero_apply]
  rw [boundaryMap_apply_coeff] at hbdα hL
  by_contra hnone
  push Not at hnone
  have heq : ∑ P ∈ supFinset L.submodule 2, slice3 α H P =
      ∑ P ∈ supFinset L.submodule 2, α P := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    by_cases hPH : P.submodule ≤ H.submodule
    · exact slice3_apply_of_le α H hPH
    · by_contra hne
      rw [slice3_apply_of_not_le α H hPH] at hne
      exact hnone P (Finsupp.mem_support_iff.mpr (Ne.symm hne)) hPH (mem_supFinset.mp hP)
  exact hL (heq.trans hbdα)

private lemma exists_three_space_two_le_slice {α : Chain Fq K V 2}
    (h0 : α ≠ 0) (hα : α ∈ cycles Fq K V 2) :
    ∃ H : Grassmannian Fq 3 V, 2 ≤ (slice3 α H).support.card := by
  classical
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr h0
  obtain ⟨Lsub, hLP, hLdim⟩ :=
    Submodule.exists_le_and_finrank_eq P.submodule (h := 1) (by rw [P.finrank_submodule]; omega)
  let L : Grassmannian Fq 1 V := ⟨Lsub, inferInstance, hLdim⟩
  have hbd : boundaryMap 2 α L = 0 := by
    rw [mem_cycles_iff.mp hα, Finsupp.coe_zero, Pi.zero_apply]
  rw [boundaryMap_apply_coeff] at hbd
  have hPmem : P ∈ supFinset L.submodule 2 := mem_supFinset.mpr hLP
  have hex : ∃ P' ∈ supFinset L.submodule 2, P' ≠ P ∧ α P' ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsum : ∑ U ∈ supFinset L.submodule 2, α U = α P := by
      rw [← Finset.add_sum_erase _ _ hPmem]
      have hz : ∑ U ∈ (supFinset L.submodule 2).erase P, α U = 0 :=
        Finset.sum_eq_zero fun U hU ↦
          hnone U (Finset.mem_of_mem_erase hU) (Finset.ne_of_mem_erase hU)
      rw [hz, add_zero]
    exact Finsupp.mem_support_iff.mp hP (hsum.symm.trans hbd)
  obtain ⟨P', hP'mem, hP'ne, hP'0⟩ := hex
  have hdim3 := (grassmannian_two_sup_inf_of_mem hLP (mem_supFinset.mp hP'mem) hP'ne.symm).2
  let H : Grassmannian Fq 3 V := ⟨P.submodule ⊔ P'.submodule, inferInstance, hdim3⟩
  refine ⟨H, ?_⟩
  have hPin : P ∈ (slice3 α H).support :=
    (mem_support_slice3_iff α H P).mpr ⟨hP, le_sup_left⟩
  have hP'in : P' ∈ (slice3 α H).support :=
    (mem_support_slice3_iff α H P').mpr ⟨Finsupp.mem_support_iff.mpr hP'0, le_sup_right⟩
  have hsub : ({P, P'} : Finset (Grassmannian Fq 2 V)) ⊆ (slice3 α H).support := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU'
    · exact hPin
    · rw [Finset.mem_singleton.mp hU']; exact hP'in
  calc 2 = ({P, P'} : Finset (Grassmannian Fq 2 V)).card := (Finset.card_pair hP'ne.symm).symm
    _ ≤ (slice3 α H).support.card := Finset.card_le_card hsub

private lemma slice3_card_of_boundary_eq_zero (hq : (Nat.card Fq : K) + 1 = 0)
    {α : Chain Fq K V 2} {H : Grassmannian Fq 3 V} (hpos : 0 < (slice3 α H).support.card)
    (hbd : boundaryMap 2 (slice3 α H) = 0) :
    (slice3 α H).support.card = qInt (Nat.card Fq) 3 := by
  have hrange : slice3 α H ∈ LinearMap.range (subspaceChainIncl H.submodule 2) :=
    mem_range_subspaceChainIncl_iff.mpr fun P hP ↦ slice3_support_le α H hP
  obtain ⟨γ, hγ⟩ := hrange
  have hγcyc : γ ∈ cycles Fq K H.submodule 2 := by
    rw [← subspaceChainIncl_mem_cycles_iff, hγ, mem_cycles_iff]
    exact hbd
  have hγcard : γ.support.card = (slice3 α H).support.card := by
    rw [← hγ, subspaceChainIncl_support_card]
  have hγ0 : γ ≠ 0 :=
    Finsupp.support_nonempty_iff.mp (Finset.card_pos.mp (hγcard ▸ hpos))
  rw [← hγcard]
  exact support_card_eq_qInt_three_of_finrank_three H.finrank_submodule hq hγ0 hγcyc

private lemma slice3_incidences_sum_eq (α : Chain Fq K V 2) (H : Grassmannian Fq 3 V)
    [∀ L : Grassmannian Fq 1 V, DecidablePred fun P : Grassmannian Fq 2 V ↦
      L.submodule ≤ P.submodule] :
    let SH := (slice3 α H).support
    let LH := subFinset H.submodule 1
    let t := fun L : Grassmannian Fq 1 V ↦ (SH.filter (fun P ↦ L.submodule ≤ P.submodule)).card
    ∑ L ∈ LH, t L = SH.card * (Nat.card Fq + 1) ∧
      ∑ L ∈ LH, (t L * t L - t L) = SH.card * SH.card - SH.card := by
  classical
  intro SH LH t
  constructor
  · have hstep : ∀ L ∈ LH,
        t L = ∑ P ∈ SH, if L.submodule ≤ P.submodule then 1 else 0 := fun L _ ↦ by
      simp only [t, Finset.card_filter]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ P ∈ SH,
        (∑ L ∈ LH, if L.submodule ≤ P.submodule then 1 else 0) = Nat.card Fq + 1 := by
      intro P hP
      have hPH : P.submodule ≤ H.submodule := slice3_support_le α H hP
      have hfilt : LH.filter (fun L ↦ L.submodule ≤ P.submodule) = subFinset P.submodule 1 := by
        ext L
        simp only [LH, Finset.mem_filter, mem_subFinset, and_iff_right_iff_imp]
        exact fun hLP ↦ hLP.trans hPH
      rw [← Finset.card_filter, hfilt, card_subFinset, P.finrank_submodule,
        ← qInt_eq_qBinom, qInt_two]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  · have hstep : ∀ L ∈ LH,
        t L * t L - t L =
          ∑ x ∈ SH.offDiag,
            if L.submodule ≤ x.1.submodule ∧ L.submodule ≤ x.2.submodule then 1 else 0 := by
      intro L _
      have hfilt : (SH.filter (fun P ↦ L.submodule ≤ P.submodule)).offDiag =
          SH.offDiag.filter
            (fun x ↦ L.submodule ≤ x.1.submodule ∧ L.submodule ≤ x.2.submodule) := by
        ext x
        simp only [Finset.mem_offDiag, Finset.mem_filter]
        tauto
      rw [← Finset.offDiag_card, hfilt, Finset.card_filter]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ x ∈ SH.offDiag,
        (∑ L ∈ LH,
          if L.submodule ≤ x.1.submodule ∧ L.submodule ≤ x.2.submodule then 1 else 0) = 1 := by
      intro x hx
      rw [Finset.mem_offDiag] at hx
      have h1H : x.1.submodule ≤ H.submodule := slice3_support_le α H hx.1
      have h2H : x.2.submodule ≤ H.submodule := slice3_support_le α H hx.2.1
      have hinf := finrank_inf_eq_one_of_ne_of_le hx.2.2 h1H h2H H.finrank_submodule
      let L₀ : Grassmannian Fq 1 V := ⟨x.1.submodule ⊓ x.2.submodule, inferInstance, hinf⟩
      have hfilt : LH.filter (fun L ↦ L.submodule ≤ x.1.submodule ∧ L.submodule ≤ x.2.submodule) =
          {L₀} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨Finset.mem_filter.mpr
          ⟨mem_subFinset.mpr (inf_le_left.trans h1H), inf_le_left, inf_le_right⟩, ?_⟩
        intro L hL
        have hL' := Finset.mem_filter.mp hL
        have hle : L.submodule ≤ x.1.submodule ⊓ x.2.submodule := le_inf hL'.2.1 hL'.2.2
        exact Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
          (by rw [L.finrank_submodule, L₀.finrank_submodule]))
      rw [← Finset.card_filter, hfilt, Finset.card_singleton]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card]

/-- Over a field or commutative ring $K$ satisfying $(q + 1) 1_K = 0$, every nonzero $2$-cycle
$\alpha \in Z_2(V; K)$ has support size at least $2(q + 1)$. -/
theorem two_mul_q_add_one_le_support_card_of_mem_cycles_two
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K V 2} (h0 : α ≠ 0)
    (hα : α ∈ cycles Fq K V 2) : 2 * (Nat.card Fq + 1) ≤ α.support.card := by
  classical
  let q := Nat.card Fq
  have hq2 : 2 ≤ q := two_le_natCard_field Fq
  let S3 := (univGrFinset Fq V 3).filter (fun H ↦ 2 ≤ (slice3 α H).support.card)
  have hS3ne : S3.Nonempty := by
    obtain ⟨H₀, hH₀⟩ := exists_three_space_two_le_slice h0 hα
    exact ⟨H₀, Finset.mem_filter.mpr ⟨mem_univGrFinset H₀, hH₀⟩⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image S3 (fun H ↦ (slice3 α H).support.card) hS3ne
  have hHge2 : 2 ≤ (slice3 α H).support.card := (Finset.mem_filter.mp hHmem).2
  set f := (slice3 α H).support.card
  by_cases hf : q + 2 ≤ f
  · by_cases hbd : boundaryMap 2 (slice3 α H) = 0
    · have hcard : f = qInt q 3 := slice3_card_of_boundary_eq_zero hq (by omega) hbd
      have h1 : 2 * (q + 1) ≤ qInt q 3 := two_mul_succ_le_qInt_three q hq2
      have h2 : f ≤ α.support.card := Finset.card_le_card (slice3_support_subset α H)
      omega
    · obtain ⟨L, hL⟩ := Finsupp.support_nonempty_iff.mpr hbd
      have hLbd : boundaryMap 2 (slice3 α H) L ≠ 0 := Finsupp.mem_support_iff.mp hL
      obtain ⟨P, hPα, hPH, hLP⟩ := exists_outside_of_boundary_slice3_ne_zero hα hLbd
      have hLQ : ∃ Q ∈ (slice3 α H).support, L.submodule ≤ Q.submodule := by
        rw [boundaryMap_apply_coeff] at hLbd
        by_contra hnone
        push Not at hnone
        apply hLbd
        refine Finset.sum_eq_zero fun Q hQ ↦ ?_
        by_contra hQ0
        exact hnone Q (Finsupp.mem_support_iff.mpr hQ0) (mem_supFinset.mp hQ)
      obtain ⟨Q, hQsupp, hLQ⟩ := hLQ
      have hPQne : P ≠ Q := fun heq ↦ hPH (heq ▸ slice3_support_le α H hQsupp)
      have hdimH' := (grassmannian_two_sup_inf_of_mem hLP hLQ hPQne).2
      let H' : Grassmannian Fq 3 V := ⟨P.submodule ⊔ Q.submodule, inferInstance, hdimH'⟩
      have hPin : P ∈ (slice3 α H').support :=
        (mem_support_slice3_iff α H' P).mpr ⟨hPα, le_sup_left⟩
      have hQin : Q ∈ (slice3 α H').support :=
        (mem_support_slice3_iff α H' Q).mpr ⟨slice3_support_subset α H hQsupp, le_sup_right⟩
      have hH'ge2 : 2 ≤ (slice3 α H').support.card := by
        have hsub : ({P, Q} : Finset (Grassmannian Fq 2 V)) ⊆ (slice3 α H').support := by
          intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU'
          · exact hPin
          · rw [Finset.mem_singleton.mp hU']; exact hQin
        calc 2 = ({P, Q} : Finset (Grassmannian Fq 2 V)).card := (Finset.card_pair hPQne).symm
          _ ≤ (slice3 α H').support.card := Finset.card_le_card hsub
      have hfH' : f ≤ (slice3 α H').support.card :=
        hHmin H' (Finset.mem_filter.mpr ⟨mem_univGrFinset H', hH'ge2⟩)
      have hinter : (slice3 α H).support ∩ (slice3 α H').support ⊆ {Q} := by
        intro R hR
        rw [Finset.mem_inter] at hR
        have hRH : R.submodule ≤ H.submodule := slice3_support_le α H hR.1
        have hRH' : R.submodule ≤ H'.submodule := slice3_support_le α H' hR.2
        have hQH : Q.submodule ≤ H.submodule := slice3_support_le α H hQsupp
        have hQH' : Q.submodule ≤ H'.submodule := le_sup_right
        have hHH'ne : H.submodule ≠ H'.submodule := fun heq ↦ hPH (heq ▸ le_sup_left)
        have hinf_lt : Module.finrank Fq ↥(H.submodule ⊓ H'.submodule) < 3 := by
          by_contra hge
          have hle3 : Module.finrank Fq ↥(H.submodule ⊓ H'.submodule) ≤ 3 :=
            (Submodule.finrank_mono inf_le_left).trans_eq H.finrank_submodule
          have hinfH : H.submodule ⊓ H'.submodule = H.submodule :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [H.finrank_submodule]; omega)
          have heq : H.submodule = H'.submodule :=
            Submodule.eq_of_le_of_finrank_eq (hinfH ▸ inf_le_right)
              (by rw [H.finrank_submodule, H'.finrank_submodule])
          exact hHH'ne heq
        have hQinf : Q.submodule = H.submodule ⊓ H'.submodule :=
          Submodule.eq_of_le_of_finrank_eq (le_inf hQH hQH')
            (by
              have h2le : 2 ≤ Module.finrank Fq ↥(H.submodule ⊓ H'.submodule) :=
                Q.finrank_submodule ▸ Submodule.finrank_mono (le_inf hQH hQH')
              rw [Q.finrank_submodule]; omega)
        have hRQ : R.submodule ≤ Q.submodule := hQinf ▸ le_inf hRH hRH'
        exact Finset.mem_singleton.mpr (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hRQ
          (by rw [R.finrank_submodule, Q.finrank_submodule])))
      have hinter_card : ((slice3 α H).support ∩ (slice3 α H').support).card ≤ 1 :=
        (Finset.card_le_card hinter).trans_eq (Finset.card_singleton Q)
      have hunion_card : ((slice3 α H).support ∪ (slice3 α H').support).card ≤ α.support.card :=
        Finset.card_le_card (Finset.union_subset (slice3_support_subset α H)
          (slice3_support_subset α H'))
      have hie := Finset.card_union_add_card_inter (slice3 α H).support (slice3 α H').support
      omega
  · have hfle : f ≤ q + 1 := by omega
    let SH := (slice3 α H).support
    let LH := subFinset H.submodule 1
    let t := fun L : Grassmannian Fq 1 V ↦ (SH.filter (fun P ↦ L.submodule ≤ P.submodule)).card
    obtain ⟨hsum1, hsum2⟩ := slice3_incidences_sum_eq α H
    have hbd_ge : ∀ L ∈ LH, t L = 1 → L ∈ (boundaryMap 2 (slice3 α H)).support := by
      intro L _ ht1
      obtain ⟨P, hP⟩ := Finset.card_eq_one.mp ht1
      have hPin : P ∈ SH.filter (fun P ↦ L.submodule ≤ P.submodule) := by
        rw [hP]; exact Finset.mem_singleton_self P
      have hP' := Finset.mem_filter.mp hPin
      have hcoeff : boundaryMap 2 (slice3 α H) L = α P := by
        rw [boundaryMap_apply_coeff]
        have hsub_supp : ∀ Q ∈ supFinset L.submodule 2,
            slice3 α H Q = if Q = P then α P else 0 := by
          intro Q hQ
          by_cases hQH : Q.submodule ≤ H.submodule
          · rw [slice3_apply_of_le α H hQH]
            split_ifs with hQP
            · subst hQP; rfl
            · by_contra hαQ
              have hQmem : Q ∈ SH.filter (fun P ↦ L.submodule ≤ P.submodule) :=
                Finset.mem_filter.mpr ⟨(mem_support_slice3_iff α H Q).mpr
                  ⟨Finsupp.mem_support_iff.mpr hαQ, hQH⟩, mem_supFinset.mp hQ⟩
              rw [hP, Finset.mem_singleton] at hQmem
              exact hQP hQmem
          · rw [slice3_apply_of_not_le α H hQH]
            split_ifs with hQP
            · subst hQP; exact False.elim (hQH (slice3_support_le α H hP'.1))
            · rfl
        rw [Finset.sum_congr rfl hsub_supp]
        simp [mem_supFinset.mpr hP'.2]
      rw [Finsupp.mem_support_iff, hcoeff]
      exact Finsupp.mem_support_iff.mp (slice3_support_subset α H hP'.1)
    have hZ : ((f : ℤ) * ((q : ℤ) + 2 - (f : ℤ))) ≤
        ((boundaryMap 2 (slice3 α H)).support.card : ℤ) := by
      have hsumZ :
          ∑ L ∈ LH, ((2 : ℤ) * (t L : ℤ) - (t L : ℤ) * (t L : ℤ)) =
            (f : ℤ) * ((q : ℤ) + 2 - (f : ℤ)) := by
        have h1Z : ∑ L ∈ LH, (t L : ℤ) = (f : ℤ) * ((q : ℤ) + 1) := by
          rw [← Nat.cast_sum, hsum1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have h2Z : ∑ L ∈ LH, ((t L : ℤ) * (t L : ℤ) - (t L : ℤ)) = (f : ℤ) * (f : ℤ) - (f : ℤ) := by
          have hsub_nat : ∀ L ∈ LH,
              ((t L * t L - t L : ℕ) : ℤ) = (t L : ℤ) * (t L : ℤ) - (t L : ℤ) := fun L _ ↦
            Nat.cast_sub (Nat.le_mul_self (t L))
          rw [← Finset.sum_congr rfl hsub_nat, ← Nat.cast_sum, hsum2,
            Nat.cast_sub (Nat.le_mul_self f), Nat.cast_mul]
        have hsub_eq :
            ∑ L ∈ LH, ((2 : ℤ) * (t L : ℤ) - (t L : ℤ) * (t L : ℤ)) =
              ∑ L ∈ LH, (t L : ℤ) - ∑ L ∈ LH, ((t L : ℤ) * (t L : ℤ) - (t L : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          ring
        rw [hsub_eq, h1Z, h2Z]
        ring
      have hpoint :
          ∑ L ∈ LH, ((2 : ℤ) * (t L : ℤ) - (t L : ℤ) * (t L : ℤ)) ≤
            ∑ L ∈ LH, if t L = 1 then (1 : ℤ) else 0 := by
        refine Finset.sum_le_sum fun L _ ↦ ?_
        split_ifs with ht1
        · rw [ht1]; norm_num
        · rcases eq_or_ne (t L) 0 with ht0 | hne0
          · rw [ht0]; norm_num
          · have hge2 : 2 ≤ (t L : ℤ) := by omega
            nlinarith
      have hcard_filt :
          (∑ L ∈ LH, if t L = 1 then (1 : ℤ) else 0) =
            ((LH.filter (fun L ↦ t L = 1)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        split_ifs <;> simp
      have hfilt_sub : LH.filter (fun L ↦ t L = 1) ⊆ (boundaryMap 2 (slice3 α H)).support :=
        fun L hL ↦ hbd_ge L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
      have hle_bd : ((LH.filter (fun L ↦ t L = 1)).card : ℤ) ≤
          ((boundaryMap 2 (slice3 α H)).support.card : ℤ) :=
        Int.ofNat_le.mpr (Finset.card_le_card hfilt_sub)
      omega
    have hLsubH : ∀ L ∈ (boundaryMap 2 (slice3 α H)).support, L.submodule ≤ H.submodule := by
      intro L hL
      have hne : boundaryMap 2 (slice3 α H) L ≠ 0 := Finsupp.mem_support_iff.mp hL
      rw [boundaryMap_apply_coeff] at hne
      by_contra hnot
      apply hne
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      exact slice3_apply_of_not_le α H fun hPH ↦ hnot ((mem_supFinset.mp hP).trans hPH)
    have hexOut : ∀ L ∈ (boundaryMap 2 (slice3 α H)).support,
        ∃ P ∈ α.support \ SH, L.submodule ≤ P.submodule := by
      intro L hL
      obtain ⟨P, hPα, hPH, hLP⟩ :=
        exists_outside_of_boundary_slice3_ne_zero hα (Finsupp.mem_support_iff.mp hL)
      refine ⟨P, Finset.mem_sdiff.mpr ⟨hPα, fun hPSH ↦ hPH (slice3_support_le α H hPSH)⟩, hLP⟩
    obtain ⟨P₀, _⟩ := Finsupp.support_nonempty_iff.mpr h0
    let pickP : Grassmannian Fq 1 V → Grassmannian Fq 2 V := fun L ↦
      if hL : L ∈ (boundaryMap 2 (slice3 α H)).support then (hexOut L hL).choose else P₀
    have hpickP : ∀ (L : Grassmannian Fq 1 V) (hL : L ∈ (boundaryMap 2 (slice3 α H)).support),
        pickP L ∈ α.support \ SH ∧ L.submodule ≤ (pickP L).submodule := by
      intro L hL
      have hEq : pickP L = (hexOut L hL).choose := by
        dsimp only [pickP]
        split_ifs
        rfl
      rw [hEq]
      exact (hexOut L hL).choose_spec
    have hbd_le_sdiff :
        (boundaryMap 2 (slice3 α H)).support.card ≤ (α.support \ SH).card := by
      refine Finset.card_le_card_of_injOn pickP ?_ ?_
      · intro L hL
        rw [Finset.mem_coe]
        exact (hpickP L hL).1
      · intro L₁ hL₁ L₂ hL₂ hEq
        have hP₁ := hpickP L₁ hL₁
        have hP₂ := hpickP L₂ hL₂
        have hL₂P₁ : L₂.submodule ≤ (pickP L₁).submodule := hEq ▸ hP₂.2
        have hnotPH : ¬ (pickP L₁).submodule ≤ H.submodule := fun hPH ↦
          (Finset.mem_sdiff.mp hP₁.1).2
            ((mem_support_slice3_iff α H (pickP L₁)).mpr ⟨(Finset.mem_sdiff.mp hP₁.1).1, hPH⟩)
        have hinf_lt : Module.finrank Fq ↥((pickP L₁).submodule ⊓ H.submodule) < 2 := by
          by_contra hge
          have hle2 : Module.finrank Fq ↥((pickP L₁).submodule ⊓ H.submodule) ≤ 2 :=
            (Submodule.finrank_mono inf_le_left).trans_eq (pickP L₁).finrank_submodule
          have heqP : (pickP L₁).submodule ⊓ H.submodule = (pickP L₁).submodule :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left
              (by rw [(pickP L₁).finrank_submodule]; omega)
          exact hnotPH (heqP ▸ inf_le_right)
        have hinf_ge : 1 ≤ Module.finrank Fq ↥((pickP L₁).submodule ⊓ H.submodule) := by
          have hle := Submodule.finrank_mono (le_inf hP₁.2 (hLsubH L₁ hL₁))
          rw [L₁.finrank_submodule] at hle
          omega
        have hinf1 : Module.finrank Fq ↥((pickP L₁).submodule ⊓ H.submodule) = 1 := by omega
        have h1 : L₁.submodule = (pickP L₁).submodule ⊓ H.submodule :=
          Submodule.eq_of_le_of_finrank_eq (le_inf hP₁.2 (hLsubH L₁ hL₁))
            (by rw [L₁.finrank_submodule, hinf1])
        have h2 : L₂.submodule = (pickP L₁).submodule ⊓ H.submodule :=
          Submodule.eq_of_le_of_finrank_eq (le_inf hL₂P₁ (hLsubH L₂ hL₂))
            (by rw [L₂.finrank_submodule, hinf1])
        exact Grassmannian.ext (h1.trans h2.symm)
    have hsplit_card : SH.card + (α.support \ SH).card = α.support.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (slice3_support_subset α H)
    have hZ_total : (2 : ℤ) * ((q : ℤ) + 1) ≤ (α.support.card : ℤ) := by
      have hbdZ : ((boundaryMap 2 (slice3 α H)).support.card : ℤ) ≤ ((α.support \ SH).card : ℤ) :=
        Int.ofNat_le.mpr hbd_le_sdiff
      have hsplitZ : (f : ℤ) + ((α.support \ SH).card : ℤ) = (α.support.card : ℤ) := by
        exact_mod_cast hsplit_card
      have hf2Z : (2 : ℤ) ≤ (f : ℤ) := Int.ofNat_le.mpr hHge2
      have hfqZ : (f : ℤ) ≤ (q : ℤ) + 1 := Int.ofNat_le.mpr hfle
      have hquad : (2 : ℤ) * ((q : ℤ) + 1) ≤ (f : ℤ) + (f : ℤ) * ((q : ℤ) + 2 - (f : ℤ)) := by
        have hdiff :
            (f : ℤ) + (f : ℤ) * ((q : ℤ) + 2 - (f : ℤ)) - 2 * ((q : ℤ) + 1) =
              ((f : ℤ) - 2) * ((q : ℤ) + 1 - (f : ℤ)) := by ring
        have hnonneg : 0 ≤ ((f : ℤ) - 2) * ((q : ℤ) + 1 - (f : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        omega
      omega
    exact Int.ofNat_le.mp hZ_total

end DegreeTwoLowerBound

/-! ### 5. The Hyperbolic-Quadric Regulus $2$-Cycle in $\mathbb{F}_q^4$ -/

section RegulusCycle

private def vec4 {Fq : Type*} (a b c d : Fq) : Fin 4 → Fq
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma isGrassmannianSubspace_span_pair {Fq V : Type*} [Field Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] {v₁ v₂ : V}
    (hli : ∀ a b : Fq, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) :
    (Submodule.span Fq ({v₁, v₂} : Set V)).IsGrassmannianSubspace 2 := by
  refine ⟨inferInstance, ?_⟩
  let v : Fin 2 → V := fun i ↦ match i with
    | 0 => v₁
    | 1 => v₂
  have hlin : LinearIndependent Fq v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by
      simpa [v, Fin.sum_univ_two] using hc
    have h0 := hli (c 0) (c 1) hsum
    fin_cases i
    · exact h0.1
    · exact h0.2
  have hrange : Set.range v = {v₁, v₂} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hlin, Fintype.card_fin]

section RegulusPlanes

variable (Fq : Type*) [Field Fq]

/-- The regulus plane $A_\lambda = \langle e_0 + \lambda e_1, e_2 + \lambda e_3 \rangle$ in
$\mathbb{F}_q^4$. -/
def regulusPlaneA (lam : Fq) : Grassmannian Fq 2 (Fin 4 → Fq) :=
  ⟨Submodule.span Fq
      {Pi.single 0 (1 : Fq) + lam • Pi.single 1 1,
        Pi.single 2 (1 : Fq) + lam • Pi.single 3 1}, by
    refine isGrassmannianSubspace_span_pair fun a b h ↦ ⟨?_, ?_⟩
    · simpa using congr_fun h 0
    · simpa using congr_fun h 2⟩

/-- The regulus plane at infinity $A_\infty = \langle e_1, e_3 \rangle$ in $\mathbb{F}_q^4$. -/
def regulusPlaneAInf : Grassmannian Fq 2 (Fin 4 → Fq) :=
  ⟨Submodule.span Fq {Pi.single 1 (1 : Fq), Pi.single 3 (1 : Fq)}, by
    refine isGrassmannianSubspace_span_pair fun a b h ↦ ⟨?_, ?_⟩
    · simpa using congr_fun h 1
    · simpa using congr_fun h 3⟩

/-- The opposite regulus plane $B_\mu = \langle e_0 + \mu e_2, e_1 + \mu e_3 \rangle$ in
$\mathbb{F}_q^4$. -/
def regulusPlaneB (mu : Fq) : Grassmannian Fq 2 (Fin 4 → Fq) :=
  ⟨Submodule.span Fq
      {Pi.single 0 (1 : Fq) + mu • Pi.single 2 1,
        Pi.single 1 (1 : Fq) + mu • Pi.single 3 1}, by
    refine isGrassmannianSubspace_span_pair fun a b h ↦ ⟨?_, ?_⟩
    · simpa using congr_fun h 0
    · simpa using congr_fun h 1⟩

/-- The opposite regulus plane at infinity $B_\infty = \langle e_2, e_3 \rangle$ in
$\mathbb{F}_q^4$. -/
def regulusPlaneBInf : Grassmannian Fq 2 (Fin 4 → Fq) :=
  ⟨Submodule.span Fq {Pi.single 2 (1 : Fq), Pi.single 3 (1 : Fq)}, by
    refine isGrassmannianSubspace_span_pair fun a b h ↦ ⟨?_, ?_⟩
    · simpa using congr_fun h 2
    · simpa using congr_fun h 3⟩

end RegulusPlanes

section RegulusProperties

variable {Fq : Type*} [Field Fq]

/-- The underlying submodule of `regulusPlaneA Fq lam`. -/
@[simp]
theorem regulusPlaneA_submodule (lam : Fq) :
    (regulusPlaneA Fq lam).submodule =
      Submodule.span Fq
        {Pi.single 0 (1 : Fq) + lam • Pi.single 1 1,
          Pi.single 2 (1 : Fq) + lam • Pi.single 3 1} :=
  rfl

/-- The underlying submodule of `regulusPlaneAInf Fq`. -/
@[simp]
theorem regulusPlaneAInf_submodule :
    (regulusPlaneAInf Fq).submodule =
      Submodule.span Fq {Pi.single 1 (1 : Fq), Pi.single 3 (1 : Fq)} :=
  rfl

/-- The underlying submodule of `regulusPlaneB Fq mu`. -/
@[simp]
theorem regulusPlaneB_submodule (mu : Fq) :
    (regulusPlaneB Fq mu).submodule =
      Submodule.span Fq
        {Pi.single 0 (1 : Fq) + mu • Pi.single 2 1,
          Pi.single 1 (1 : Fq) + mu • Pi.single 3 1} :=
  rfl

/-- The underlying submodule of `regulusPlaneBInf Fq`. -/
@[simp]
theorem regulusPlaneBInf_submodule :
    (regulusPlaneBInf Fq).submodule =
      Submodule.span Fq {Pi.single 2 (1 : Fq), Pi.single 3 (1 : Fq)} :=
  rfl

/-- Coordinate characterization of $A_\lambda$: $x \in A_\lambda$ iff $x_1 = \lambda x_0$ and
$x_3 = \lambda x_2$. -/
theorem mem_regulusPlaneA_iff {lam : Fq} {x : Fin 4 → Fq} :
    x ∈ regulusPlaneA Fq lam ↔ x 1 = lam * x 0 ∧ x 3 = lam * x 2 := by
  rw [← Grassmannian.mem_submodule_iff, regulusPlaneA_submodule, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [mul_comm]
  · rintro ⟨h1, h3⟩
    refine ⟨x 0, x 2, ?_⟩
    ext i
    fin_cases i <;> simp [h1, h3, mul_comm]

/-- Coordinate characterization of $A_\infty$: $x \in A_\infty$ iff $x_0 = 0$ and $x_2 = 0$. -/
theorem mem_regulusPlaneAInf_iff {x : Fin 4 → Fq} :
    x ∈ regulusPlaneAInf Fq ↔ x 0 = 0 ∧ x 2 = 0 := by
  rw [← Grassmannian.mem_submodule_iff, regulusPlaneAInf_submodule, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h0, h2⟩
    refine ⟨x 1, x 3, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h2]

/-- Coordinate characterization of $B_\mu$: $x \in B_\mu$ iff $x_2 = \mu x_0$ and
$x_3 = \mu x_1$. -/
theorem mem_regulusPlaneB_iff {mu : Fq} {x : Fin 4 → Fq} :
    x ∈ regulusPlaneB Fq mu ↔ x 2 = mu * x 0 ∧ x 3 = mu * x 1 := by
  rw [← Grassmannian.mem_submodule_iff, regulusPlaneB_submodule, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [mul_comm]
  · rintro ⟨h2, h3⟩
    refine ⟨x 0, x 1, ?_⟩
    ext i
    fin_cases i <;> simp [h2, h3, mul_comm]

/-- Coordinate characterization of $B_\infty$: $x \in B_\infty$ iff $x_0 = 0$ and $x_1 = 0$. -/
theorem mem_regulusPlaneBInf_iff {x : Fin 4 → Fq} :
    x ∈ regulusPlaneBInf Fq ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [← Grassmannian.mem_submodule_iff, regulusPlaneBInf_submodule, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨x 2, x 3, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma regulusPlaneA_injective : Function.Injective (regulusPlaneA Fq) := by
  intro lam₁ lam₂ heq
  have hmem : vec4 1 lam₁ 0 0 ∈ regulusPlaneA Fq lam₂ := by
    rw [← heq, mem_regulusPlaneA_iff]
    simp [vec4]
  simpa [vec4] using (mem_regulusPlaneA_iff.mp hmem).1

private lemma regulusPlaneB_injective : Function.Injective (regulusPlaneB Fq) := by
  intro mu₁ mu₂ heq
  have hmem : vec4 1 0 mu₁ 0 ∈ regulusPlaneB Fq mu₂ := by
    rw [← heq, mem_regulusPlaneB_iff]
    simp [vec4]
  simpa [vec4] using (mem_regulusPlaneB_iff.mp hmem).1

private lemma regulusPlaneA_ne_AInf (lam : Fq) : regulusPlaneA Fq lam ≠ regulusPlaneAInf Fq := by
  intro heq
  have hmem : vec4 1 lam 0 0 ∈ regulusPlaneAInf Fq := by
    rw [← heq, mem_regulusPlaneA_iff]
    simp [vec4]
  have h0 : (1 : Fq) = 0 := by simpa [vec4] using (mem_regulusPlaneAInf_iff.mp hmem).1
  exact one_ne_zero h0

private lemma regulusPlaneB_ne_BInf (mu : Fq) : regulusPlaneB Fq mu ≠ regulusPlaneBInf Fq := by
  intro heq
  have hmem : vec4 1 0 mu 0 ∈ regulusPlaneBInf Fq := by
    rw [← heq, mem_regulusPlaneB_iff]
    simp [vec4]
  have h0 : (1 : Fq) = 0 := by simpa [vec4] using (mem_regulusPlaneBInf_iff.mp hmem).1
  exact one_ne_zero h0

private lemma regulusPlaneA_ne_B (lam mu : Fq) : regulusPlaneA Fq lam ≠ regulusPlaneB Fq mu := by
  intro heq
  have hmem : vec4 0 0 1 lam ∈ regulusPlaneB Fq mu := by
    rw [← heq, mem_regulusPlaneA_iff]
    simp [vec4]
  have h0 : (1 : Fq) = 0 := by simpa [vec4] using (mem_regulusPlaneB_iff.mp hmem).1
  exact one_ne_zero h0

private lemma regulusPlaneA_ne_BInf (lam : Fq) : regulusPlaneA Fq lam ≠ regulusPlaneBInf Fq := by
  intro heq
  have hmem : vec4 1 lam 0 0 ∈ regulusPlaneBInf Fq := by
    rw [← heq, mem_regulusPlaneA_iff]
    simp [vec4]
  have h0 : (1 : Fq) = 0 := by simpa [vec4] using (mem_regulusPlaneBInf_iff.mp hmem).1
  exact one_ne_zero h0

private lemma regulusPlaneAInf_ne_B (mu : Fq) : regulusPlaneAInf Fq ≠ regulusPlaneB Fq mu := by
  intro heq
  have hmem : vec4 0 0 0 1 ∈ regulusPlaneB Fq mu := by
    rw [← heq, mem_regulusPlaneAInf_iff]
    simp [vec4]
  have h0 : (1 : Fq) = 0 := by simpa [vec4] using (mem_regulusPlaneB_iff.mp hmem).2
  exact one_ne_zero h0

private lemma regulusPlaneAInf_ne_BInf :
    (regulusPlaneAInf Fq : Grassmannian Fq 2 (Fin 4 → Fq)) ≠ regulusPlaneBInf Fq := by
  intro heq
  have hmem : vec4 0 1 0 0 ∈ regulusPlaneBInf Fq := by
    rw [← heq, mem_regulusPlaneAInf_iff]
    simp [vec4]
  have h0 : (1 : Fq) = 0 := by simpa [vec4] using (mem_regulusPlaneBInf_iff.mp hmem).2
  exact one_ne_zero h0

private lemma unique_A_of_ne_zero {x : Fin 4 → Fq} (hx : x ≠ 0) :
    (∀ lam₁ lam₂ : Fq, x ∈ regulusPlaneA Fq lam₁ → x ∈ regulusPlaneA Fq lam₂ → lam₁ = lam₂) ∧
      (∀ lam : Fq, x ∈ regulusPlaneA Fq lam → ¬ x ∈ regulusPlaneAInf Fq) := by
  constructor
  · intro lam₁ lam₂ h1 h2
    rw [mem_regulusPlaneA_iff] at h1 h2
    by_contra hne
    have hx0 : x 0 = 0 := by
      have hmul : (lam₁ - lam₂) * x 0 = 0 :=
        calc (lam₁ - lam₂) * x 0 = lam₁ * x 0 - lam₂ * x 0 := by ring
          _ = x 1 - x 1 := by rw [← h1.1, ← h2.1]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have hx2 : x 2 = 0 := by
      have hmul : (lam₁ - lam₂) * x 2 = 0 :=
        calc (lam₁ - lam₂) * x 2 = lam₁ * x 2 - lam₂ * x 2 := by ring
          _ = x 3 - x 3 := by rw [← h1.2, ← h2.2]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · simp [h1.1, hx0]
    · exact hx2
    · simp [h1.2, hx2]
  · intro lam h1 h2
    rw [mem_regulusPlaneA_iff] at h1
    rw [mem_regulusPlaneAInf_iff] at h2
    apply hx
    ext i
    fin_cases i
    · exact h2.1
    · simp [h1.1, h2.1]
    · exact h2.2
    · simp [h1.2, h2.2]

private lemma unique_B_of_ne_zero {x : Fin 4 → Fq} (hx : x ≠ 0) :
    (∀ mu₁ mu₂ : Fq, x ∈ regulusPlaneB Fq mu₁ → x ∈ regulusPlaneB Fq mu₂ → mu₁ = mu₂) ∧
      (∀ mu : Fq, x ∈ regulusPlaneB Fq mu → ¬ x ∈ regulusPlaneBInf Fq) := by
  constructor
  · intro mu₁ mu₂ h1 h2
    rw [mem_regulusPlaneB_iff] at h1 h2
    by_contra hne
    have hx0 : x 0 = 0 := by
      have hmul : (mu₁ - mu₂) * x 0 = 0 :=
        calc (mu₁ - mu₂) * x 0 = mu₁ * x 0 - mu₂ * x 0 := by ring
          _ = x 2 - x 2 := by rw [← h1.1, ← h2.1]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have hx1 : x 1 = 0 := by
      have hmul : (mu₁ - mu₂) * x 1 = 0 :=
        calc (mu₁ - mu₂) * x 1 = mu₁ * x 1 - mu₂ * x 1 := by ring
          _ = x 3 - x 3 := by rw [← h1.2, ← h2.2]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · simp [h1.1, hx0]
    · simp [h1.2, hx1]
  · intro mu h1 h2
    rw [mem_regulusPlaneB_iff] at h1
    rw [mem_regulusPlaneBInf_iff] at h2
    apply hx
    ext i
    fin_cases i
    · exact h2.1
    · exact h2.2
    · simp [h1.1, h2.1]
    · simp [h1.2, h2.2]

private lemma exists_A_iff_quadric {x : Fin 4 → Fq} :
    ((∃ lam : Fq, x ∈ regulusPlaneA Fq lam) ∨ x ∈ regulusPlaneAInf Fq) ↔
      x 0 * x 3 = x 1 * x 2 := by
  constructor
  · rintro (⟨lam, h⟩ | h)
    · rw [mem_regulusPlaneA_iff] at h
      rw [h.1, h.2]; ring
    · rw [mem_regulusPlaneAInf_iff] at h
      rw [h.1, h.2]; ring
  · intro hq
    by_cases hx0 : x 0 = 0
    · by_cases hx2 : x 2 = 0
      · exact Or.inr (mem_regulusPlaneAInf_iff.mpr ⟨hx0, hx2⟩)
      · refine Or.inl ⟨x 3 / x 2, mem_regulusPlaneA_iff.mpr ⟨?_, ?_⟩⟩
        · rw [hx0, mul_zero]
          rw [hx0, zero_mul] at hq
          exact (mul_eq_zero.mp hq.symm).resolve_right hx2
        · exact (div_mul_cancel₀ (x 3) hx2).symm
    · refine Or.inl ⟨x 1 / x 0, mem_regulusPlaneA_iff.mpr ⟨?_, ?_⟩⟩
      · exact (div_mul_cancel₀ (x 1) hx0).symm
      · apply mul_left_cancel₀ hx0
        calc x 0 * x 3 = x 1 * x 2 := hq
          _ = (x 1 / x 0 * x 0) * x 2 := by rw [div_mul_cancel₀ _ hx0]
          _ = x 0 * (x 1 / x 0 * x 2) := by ring

private lemma exists_B_iff_quadric {x : Fin 4 → Fq} :
    ((∃ mu : Fq, x ∈ regulusPlaneB Fq mu) ∨ x ∈ regulusPlaneBInf Fq) ↔
      x 0 * x 3 = x 1 * x 2 := by
  constructor
  · rintro (⟨mu, h⟩ | h)
    · rw [mem_regulusPlaneB_iff] at h
      rw [h.1, h.2]; ring
    · rw [mem_regulusPlaneBInf_iff] at h
      rw [h.1, h.2]; ring
  · intro hq
    by_cases hx0 : x 0 = 0
    · by_cases hx1 : x 1 = 0
      · exact Or.inr (mem_regulusPlaneBInf_iff.mpr ⟨hx0, hx1⟩)
      · refine Or.inl ⟨x 3 / x 1, mem_regulusPlaneB_iff.mpr ⟨?_, ?_⟩⟩
        · rw [hx0, mul_zero]
          rw [hx0, zero_mul] at hq
          exact (mul_eq_zero.mp hq.symm).resolve_left hx1
        · exact (div_mul_cancel₀ (x 3) hx1).symm
    · refine Or.inl ⟨x 2 / x 0, mem_regulusPlaneB_iff.mpr ⟨?_, ?_⟩⟩
      · exact (div_mul_cancel₀ (x 2) hx0).symm
      · apply mul_left_cancel₀ hx0
        calc x 0 * x 3 = x 1 * x 2 := hq
          _ = x 1 * (x 2 / x 0 * x 0) := by rw [div_mul_cancel₀ _ hx0]
          _ = x 0 * (x 2 / x 0 * x 1) := by ring

end RegulusProperties

section RegulusCycleDefs

private lemma mem_finite_univ_toFinset {α : Type*} [Finite α] (x : α) :
    x ∈ (Set.finite_univ (α := α)).toFinset :=
  (Set.finite_univ (α := α)).mem_toFinset.mpr (Set.mem_univ x)

private lemma card_finite_univ_toFinset (α : Type*) [Finite α] :
    (Set.finite_univ (α := α)).toFinset.card = Nat.card α := by
  have hcoe : ((Set.finite_univ (α := α)).toFinset : Set α) = Set.univ :=
    (Set.finite_univ (α := α)).coe_toFinset
  calc (Set.finite_univ (α := α)).toFinset.card
      = Fintype.card ((Set.finite_univ (α := α)).toFinset) := (Fintype.card_coe _).symm
    _ = Nat.card ↥((Set.finite_univ (α := α)).toFinset : Set α) := Nat.card_eq_fintype_card.symm
    _ = Nat.card (Set.univ : Set α) := by rw [hcoe]
    _ = Nat.card α := Nat.card_congr (Equiv.Set.univ α)

section RegulusCycleDef

variable (Fq K : Type*) [Field Fq] [Finite Fq] [CommRing K]

/-- The signed hyperbolic-quadric regulus $2$-chain in $\mathbb{F}_q^4$:
$\sum_{\lambda \in \mathbb{F}_q \cup \{\infty\}} [A_\lambda] -
\sum_{\mu \in \mathbb{F}_q \cup \{\infty\}} [B_\mu]$. -/
noncomputable def regulusCycle : Chain Fq K (Fin 4 → Fq) 2 :=
  ((∑ lam ∈ (Set.finite_univ (α := Fq)).toFinset, basisChain (regulusPlaneA Fq lam)) +
      basisChain (regulusPlaneAInf Fq)) -
    ((∑ mu ∈ (Set.finite_univ (α := Fq)).toFinset, basisChain (regulusPlaneB Fq mu)) +
      basisChain (regulusPlaneBInf Fq))

end RegulusCycleDef

/-- Explicit `Finset.univ` expansion of `regulusCycle` whenever `[Fintype Fq]` is available. -/
theorem regulusCycle_eq_sum (Fq K : Type*) [Field Fq] [Fintype Fq] [CommRing K] :
    regulusCycle Fq K =
      ((∑ lam : Fq, basisChain (regulusPlaneA Fq lam)) +
          basisChain (regulusPlaneAInf Fq)) -
        ((∑ mu : Fq, basisChain (regulusPlaneB Fq mu)) +
          basisChain (regulusPlaneBInf Fq)) := by
  have huniv : (Set.finite_univ (α := Fq)).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr mem_finite_univ_toFinset
  rw [regulusCycle, huniv]

variable (Fq K : Type*) [Field Fq] [Finite Fq] [CommRing K]

private lemma boundaryMap_two_basisChain_apply {X : Type*} [AddCommGroup X] [Module Fq X]
    [FiniteDimensional Fq X] (P : Grassmannian Fq 2 X) (L : Grassmannian Fq 1 X)
    [Decidable (L.submodule ≤ P.submodule)] :
    (boundaryMap 2 (basisChain P) : Chain Fq K X 1) L =
      if L.submodule ≤ P.submodule then (1 : K) else 0 := by
  classical
  rw [boundaryMap_basisChain, Finset.sum_apply']
  by_cases hLP : L.submodule ≤ P.submodule
  · have hmem : L ∈ subFinset P.submodule 1 := mem_subFinset.mpr hLP
    have hsum : (∑ W ∈ subFinset P.submodule 1, (basisChain W : Chain Fq K X 1) L) = 1 := by
      rw [Finset.sum_eq_single L]
      · exact basisChain_apply_self L
      · intro W _ hne; exact basisChain_apply_of_ne hne
      · intro hnot; exact (hnot hmem).elim
    rw [hsum]
    simp [hLP]
  · have hsum : (∑ W ∈ subFinset P.submodule 1, (basisChain W : Chain Fq K X 1) L) = 0 :=
      Finset.sum_eq_zero fun W hW ↦
        basisChain_apply_of_ne fun heq ↦ hLP (heq ▸ mem_subFinset.mp hW)
    rw [hsum]
    simp [hLP]

private lemma sum_regulusFamily_boundary_apply
    (P : Fq → Grassmannian Fq 2 (Fin 4 → Fq)) (PInf : Grassmannian Fq 2 (Fin 4 → Fq))
    {L : Grassmannian Fq 1 (Fin 4 → Fq)} {v : Fin 4 → Fq} (hv0 : v ≠ 0) (hvL : v ∈ L)
    (huniq : ∀ t₁ t₂ : Fq, v ∈ P t₁ → v ∈ P t₂ → t₁ = t₂)
    (hdisj : ∀ t : Fq, v ∈ P t → ¬ v ∈ PInf)
    (hquad : ((∃ t : Fq, v ∈ P t) ∨ v ∈ PInf) ↔ v 0 * v 3 = v 1 * v 2)
    [Decidable (v 0 * v 3 = v 1 * v 2)] :
    boundaryMap 2
        ((∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
            (basisChain (P t) : Chain Fq K (Fin 4 → Fq) 2)) +
          basisChain PInf) L =
      if v 0 * v 3 = v 1 * v 2 then (1 : K) else 0 := by
  classical
  rw [map_add, map_sum, Finsupp.add_apply, Finset.sum_apply']
  simp_rw [boundaryMap_two_basisChain_apply, grassmannian_one_le_iff_mem hv0 hvL,
    Grassmannian.mem_submodule_iff]
  by_cases hq : v 0 * v 3 = v 1 * v 2
  · rw [show (if v 0 * v 3 = v 1 * v 2 then (1 : K) else 0) = 1 by simp [hq]]
    rcases hquad.mpr hq with ⟨t₀, ht₀⟩ | hinf
    · have hsum : (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
          if v ∈ P t then (1 : K) else 0) = 1 := by
        rw [Finset.sum_eq_single t₀]
        · simp [ht₀]
        · intro t _ hne
          have hnot : ¬ v ∈ P t := fun ht ↦ hne (huniq t t₀ ht ht₀)
          simp [hnot]
        · intro hnot; exact (hnot (mem_finite_univ_toFinset t₀)).elim
      rw [hsum, show (if v ∈ PInf then (1 : K) else 0) = 0 by simp [hdisj t₀ ht₀], add_zero]
    · have hsum : (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
          if v ∈ P t then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          have hnot : ¬ v ∈ P t := fun ht ↦ hdisj t ht hinf
          simp [hnot]
      rw [hsum, show (if v ∈ PInf then (1 : K) else 0) = 1 by simp [hinf], zero_add]
  · rw [show (if v 0 * v 3 = v 1 * v 2 then (1 : K) else 0) = 0 by simp [hq]]
    have hnotP : ∀ t, v ∉ P t := fun t h ↦ hq (hquad.mp (Or.inl ⟨t, h⟩))
    have hnotInf : v ∉ PInf := fun h ↦ hq (hquad.mp (Or.inr h))
    have hsum : (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
        if v ∈ P t then (1 : K) else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [hnotP t]
    rw [hsum, show (if v ∈ PInf then (1 : K) else 0) = 0 by simp [hnotInf], add_zero]

/-- The regulus $2$-chain `regulusCycle Fq K` is a $2$-cycle over every finite field $\mathbb{F}_q$
and every commutative ring $K$. -/
theorem regulusCycle_mem_cycles :
    regulusCycle Fq K ∈ cycles Fq K (Fin 4 → Fq) 2 := by
  classical
  rw [mem_cycles_iff]
  ext L
  rw [Finsupp.coe_zero, Pi.zero_apply]
  obtain ⟨v, hv0, hvL⟩ := exists_nonzero_mem_of_grassmannian_one L
  obtain ⟨hAinj, hAAInf⟩ := unique_A_of_ne_zero hv0
  obtain ⟨hBinj, hBBInf⟩ := unique_B_of_ne_zero hv0
  have hAeval := sum_regulusFamily_boundary_apply Fq K (regulusPlaneA Fq) (regulusPlaneAInf Fq)
    hv0 hvL hAinj hAAInf exists_A_iff_quadric
  have hBeval := sum_regulusFamily_boundary_apply Fq K (regulusPlaneB Fq) (regulusPlaneBInf Fq)
    hv0 hvL hBinj hBBInf exists_B_iff_quadric
  rw [regulusCycle, map_sub, Finsupp.sub_apply, hAeval, hBeval, sub_self]

private lemma family_chain_coeff
    (P : Fq → Grassmannian Fq 2 (Fin 4 → Fq)) (PInf : Grassmannian Fq 2 (Fin 4 → Fq))
    (hinj : Function.Injective P) (hne : ∀ t : Fq, P t ≠ PInf)
    [DecidableEq (Grassmannian Fq 2 (Fin 4 → Fq))] :
    let setP : Finset (Grassmannian Fq 2 (Fin 4 → Fq)) :=
      insert PInf ((Set.finite_univ (α := Fq)).toFinset.image P)
    let ch : Chain Fq K (Fin 4 → Fq) 2 :=
      (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset, basisChain (P t)) + basisChain PInf
    setP.card = Nat.card Fq + 1 ∧
      ∀ Q : Grassmannian Fq 2 (Fin 4 → Fq), ch Q = if Q ∈ setP then (1 : K) else 0 := by
  classical
  intro setP ch
  constructor
  · have hnot : PInf ∉ (Set.finite_univ (α := Fq)).toFinset.image P := by
      rw [Finset.mem_image]
      rintro ⟨t, _, heq⟩
      exact hne t heq
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
      card_finite_univ_toFinset]
  · intro Q
    simp only [ch, Finsupp.add_apply, Finset.sum_apply', basisChain_apply]
    by_cases hQP : Q ∈ setP
    · rw [show (if Q ∈ setP then (1 : K) else 0) = 1 by simp [hQP]]
      by_cases hinf : PInf = Q
      · have hsum0 : (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
            if P t = Q then (1 : K) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            have hne' : P t ≠ Q := fun h ↦ hne t (h.trans hinf.symm)
            simp [hne']
        rw [hsum0, zero_add]
        simp [hinf]
      · have hmem : Q ∈ (Set.finite_univ (α := Fq)).toFinset.image P :=
          (Finset.mem_insert.mp hQP).resolve_left (fun h ↦ hinf h.symm)
        obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hmem
        have hsum1 : (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
            if P t = P t₀ then (1 : K) else 0) = 1 := by
          rw [Finset.sum_eq_single t₀]
          · simp
          · intro t _ hne'
            have hne'' : P t ≠ P t₀ := fun h ↦ hne' (hinj h)
            simp [hne'']
          · intro hnot; exact (hnot (mem_finite_univ_toFinset t₀)).elim
        rw [hsum1, show (if PInf = P t₀ then (1 : K) else 0) = 0 by simp [hinf], add_zero]
    · rw [show (if Q ∈ setP then (1 : K) else 0) = 0 by simp [hQP]]
      have hnotInf : PInf ≠ Q := fun h ↦ hQP (h ▸ Finset.mem_insert_self _ _)
      have hnotP : ∀ t, P t ≠ Q := fun t h ↦
        hQP (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, mem_finite_univ_toFinset t, h⟩))
      have hsum0 : (∑ t ∈ (Set.finite_univ (α := Fq)).toFinset,
          if P t = Q then (1 : K) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [hnotP t]
      rw [hsum0, show (if PInf = Q then (1 : K) else 0) = 0 by simp [hnotInf], add_zero]

/-- Over any nontrivial commutative ring $K$, `regulusCycle Fq K` has support cardinality
$2(q + 1)$. -/
theorem regulusCycle_support_card [Nontrivial K] :
    (regulusCycle Fq K).support.card = 2 * (Nat.card Fq + 1) := by
  classical
  let setA : Finset (Grassmannian Fq 2 (Fin 4 → Fq)) :=
    insert (regulusPlaneAInf Fq) ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneA Fq))
  let setB : Finset (Grassmannian Fq 2 (Fin 4 → Fq)) :=
    insert (regulusPlaneBInf Fq) ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneB Fq))
  obtain ⟨hAcard, hAcoeff⟩ := family_chain_coeff Fq K (regulusPlaneA Fq) (regulusPlaneAInf Fq)
    regulusPlaneA_injective regulusPlaneA_ne_AInf
  obtain ⟨hBcard, hBcoeff⟩ := family_chain_coeff Fq K (regulusPlaneB Fq) (regulusPlaneBInf Fq)
    regulusPlaneB_injective regulusPlaneB_ne_BInf
  have hdisj : Disjoint setA setB := by
    rw [Finset.disjoint_left]
    intro P hPA hPB
    rcases Finset.mem_insert.mp hPA with rfl | hPA'
    · rcases Finset.mem_insert.mp hPB with hinf | hPB'
      · exact regulusPlaneAInf_ne_BInf hinf
      · obtain ⟨mu, _, hmu⟩ := Finset.mem_image.mp hPB'
        exact regulusPlaneAInf_ne_B mu hmu.symm
    · obtain ⟨lam, _, rfl⟩ := Finset.mem_image.mp hPA'
      rcases Finset.mem_insert.mp hPB with hinf | hPB'
      · exact regulusPlaneA_ne_BInf lam hinf
      · obtain ⟨mu, _, hmu⟩ := Finset.mem_image.mp hPB'
        exact regulusPlaneA_ne_B lam mu hmu.symm
  have hsupp : (regulusCycle Fq K).support = setA ∪ setB := by
    ext P
    rw [Finsupp.mem_support_iff, regulusCycle, Finsupp.sub_apply, hAcoeff P, hBcoeff P,
      Finset.mem_union]
    by_cases hPA : P ∈ setA
    · have hPB : P ∉ setB := Finset.disjoint_left.mp hdisj hPA
      have hPA' : P ∈ insert (regulusPlaneAInf Fq)
          ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneA Fq)) := hPA
      have hPB' : P ∉ insert (regulusPlaneBInf Fq)
          ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneB Fq)) := hPB
      simp only [hPA, hPA', hPB', ↓reduceIte, sub_zero, ne_eq, one_ne_zero, not_false_eq_true,
        true_or]
    · by_cases hPB : P ∈ setB
      · have hPA' : P ∉ insert (regulusPlaneAInf Fq)
            ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneA Fq)) := hPA
        have hPB' : P ∈ insert (regulusPlaneBInf Fq)
            ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneB Fq)) := hPB
        simp only [hPA, hPB, hPA', hPB', ↓reduceIte, zero_sub, ne_eq, neg_ne_zero, one_ne_zero,
          not_false_eq_true, or_true]
      · have hPA' : P ∉ insert (regulusPlaneAInf Fq)
            ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneA Fq)) := hPA
        have hPB' : P ∉ insert (regulusPlaneBInf Fq)
            ((Set.finite_univ (α := Fq)).toFinset.image (regulusPlaneB Fq)) := hPB
        simp only [hPA, hPB, hPA', hPB', ↓reduceIte, sub_self, ne_eq, not_true_eq_false, or_self]
  rw [hsupp, Finset.card_union_of_disjoint hdisj, hAcard, hBcard, two_mul]

/-- Over any nontrivial commutative ring $K$, `regulusCycle Fq K` is nonzero. -/
theorem regulusCycle_ne_zero [Nontrivial K] : regulusCycle Fq K ≠ 0 := by
  rw [← Finsupp.support_nonempty_iff, ← Finset.card_pos, regulusCycle_support_card]
  omega

end RegulusCycleDefs

section DegreeTwoGeFour

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K]
  [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

/-- When $\dim_{\mathbb{F}_q} V \ge 4$ and $K$ is nontrivial, there exists a nonzero $2$-cycle
of support cardinality $2(q + 1)$, obtained by pushing forward `regulusCycle` into a
$4$-dimensional subspace. -/
theorem exists_cycle_two_support_card_eq_two_mul_succ [Nontrivial K]
    (hV : 4 ≤ Module.finrank Fq V) :
    ∃ α : Chain Fq K V 2, α ≠ 0 ∧ α ∈ cycles Fq K V 2 ∧ α.support.card = 2 * (Nat.card Fq + 1) := by
  obtain ⟨W, -, hW⟩ :=
    Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq V) (h := 4)
      (by rw [finrank_top]; exact hV)
  let e : (Fin 4 → Fq) ≃ₗ[Fq] W :=
    LinearEquiv.ofFinrankEq (Fin 4 → Fq) W (by rw [Module.finrank_fin_fun, hW])
  let α : Chain Fq K V 2 := subspaceChainIncl W 2 (chainMapEquiv e 2 (regulusCycle Fq K))
  have hcyc : α ∈ cycles Fq K V 2 := by
    rw [subspaceChainIncl_mem_cycles_iff, chainMapEquiv_mem_cycles_iff]
    exact regulusCycle_mem_cycles Fq K
  have hcard : α.support.card = 2 * (Nat.card Fq + 1) := by
    rw [subspaceChainIncl_support_card, chainMapEquiv_support_card, regulusCycle_support_card]
  have h0 : α ≠ 0 := Finsupp.support_nonempty_iff.mp (Finset.card_pos.mp (by rw [hcard]; omega))
  exact ⟨α, h0, hcyc, hcard⟩

/-- When $\dim_{\mathbb{F}_q} V \ge 4$, $(q + 1) 1_K = 0$, and $K$ is nontrivial, the degree-$2$
cycle girth equals $2(q + 1)$. -/
theorem cycleGirth_two_ge_four [Nontrivial K] (hV : 4 ≤ Module.finrank Fq V)
    (hq : (Nat.card Fq : K) + 1 = 0) : cycleGirth Fq K V 2 = 2 * (Nat.card Fq + 1) := by
  obtain ⟨α₀, h0, hcyc, hcard⟩ := exists_cycle_two_support_card_eq_two_mul_succ (K := K) hV
  refine le_antisymm ?_ ?_
  · rw [← hcard]; exact cycleGirth_le h0 hcyc
  · exact le_cycleGirth ⟨α₀, h0, hcyc⟩ fun α hα0 hαcyc ↦
      two_mul_q_add_one_le_support_card_of_mem_cycles_two hq hα0 hαcyc

end DegreeTwoGeFour

end RegulusCycle

end Papers.arxiv_2608_07683

end
