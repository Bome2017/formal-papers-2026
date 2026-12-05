module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20516.Defs
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separating Witnesses for `P₁ < P₃` and `P₅ < P₆` (Lemma `lem:examp`)

Constructs the concrete separating pairs from Lemma `lem:examp` (`paper-FQRR-final.tex:461-472`):

1. **Infinite family for `P₁ < P₃`**: for any odd prime $p$, the abelian group
   $\mathcal{A}_p = (\mathbb{Z}/p\mathbb{Z})^3$ and the Heisenberg group
   $\mathcal{B}_p = \mathbb{H}_{p^3}$ (`TauCeti.HeisenbergGroup (ZMod p)`) are finite nilpotent
   $p$-groups of exponent $p$ satisfying $\mathcal{A}_p \sim_3 \mathcal{B}_p$ and
   $\mathcal{A}_p \not\sim_1 \mathcal{B}_p$.
2. **Order-$16$ witness for `P₅ < P₆`**: the finite $2$-groups (hence nilpotent)
   $A = \mathbb{Z}_4 \times \mathbb{Z}_4$ and $B = Q_8 \times \mathbb{Z}_2$ satisfy
   $A \sim_6 B$ and $A \not\sim_5 B$ (distinguished by the number of squares in $\Gamma_2$).
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

/-! ### 1. Infinite Family for `P₁ < P₃` (`paper-FQRR-final.tex:468`) -/

/-- For any odd prime `p`, `Multiplicative (ZMod p × ZMod p × ZMod p)` has exponent dividing `p`. -/
theorem pow_prime_eq_one_zmodCube {p : ℕ} [Fact p.Prime]
    (g : Multiplicative (ZMod p × ZMod p × ZMod p)) : g ^ p = 1 := by
  change Multiplicative.ofAdd (p • Multiplicative.toAdd g) = 1
  ext <;> simp

/-- For any odd prime `p`, `TauCeti.HeisenbergGroup (ZMod p)` has exponent dividing `p`. -/
theorem pow_prime_eq_one_heisenberg {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (g : TauCeti.HeisenbergGroup (ZMod p)) : g ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr hodd even_two
  have hexp : Monoid.exponent (TauCeti.HeisenbergGroup (ZMod p)) = p :=
    TauCeti.HeisenbergGroup.exponent_zmod hp2
  have h1 : g ^ Monoid.exponent (TauCeti.HeisenbergGroup (ZMod p)) = 1 :=
    Monoid.pow_exponent_eq_one g
  rw [hexp] at h1
  exact h1

/-- For any odd prime `p`, `TauCeti.HeisenbergGroup (ZMod p)` is a finite `p`-group, hence
nilpotent. -/
theorem isNilpotent_heisenberg_zmod {p : ℕ} (hp : p.Prime) :
    Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
    rw [Nat.card_eq_fintype_card]
    have e : TauCeti.HeisenbergGroup (ZMod p) ≃ ZMod p × ZMod p × ZMod p :=
      { toFun := fun g ↦ (g.x, g.y, g.z)
        invFun := fun t ↦ ⟨t.1, t.2.1, t.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  have hpg : IsPGroup p (TauCeti.HeisenbergGroup (ZMod p)) :=
    IsPGroup.of_card (n := 3) hcard
  exact hpg.isNilpotent

/-- For any odd prime `p`, `Multiplicative (ZMod p × ZMod p × ZMod p)` and
`TauCeti.HeisenbergGroup (ZMod p)` are not isomorphic (one is abelian, the other is not). -/
theorem not_rel₁_zmodCube_heisenberg {p : ℕ} (hp : p.Prime) :
    ¬ Rel₁ (Multiplicative (ZMod p × ZMod p × ZMod p)) (TauCeti.HeisenbergGroup (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rel₁_iff]
  rintro ⟨e⟩
  have hcomm : ∀ a b : TauCeti.HeisenbergGroup (ZMod p), a * b = b * a := by
    intro a b
    have h1 := mul_comm (e.symm a) (e.symm b)
    have h2 := congrArg e h1
    simpa using h2
  have hvu := hcomm (TauCeti.HeisenbergGroup.genV p) (TauCeti.HeisenbergGroup.genU p)
  have hz : (TauCeti.HeisenbergGroup.genV p * TauCeti.HeisenbergGroup.genU p).z =
      (TauCeti.HeisenbergGroup.genU p * TauCeti.HeisenbergGroup.genV p).z :=
    congrArg TauCeti.HeisenbergGroup.z hvu
  simp [TauCeti.HeisenbergGroup.genU_def, TauCeti.HeisenbergGroup.genV_def] at hz

private theorem natCard_cyclicSubgroup_of_pow_prime_eq_one {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (C : Group.cyclicSubgroups G) :
    C.1 = ⊥ ∨ Nat.card C.1 = p := by
  rcases eq_or_ne C.1 ⊥ with hbot | hne
  · exact Or.inl hbot
  · right
    have : IsCyclic C.1 := C.2
    obtain ⟨⟨g, hgC⟩, hgen⟩ := IsCyclic.exists_generator (α := C.1)
    have hCz : C.1 = Subgroup.zpowers g := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
        exact ⟨k, by simpa using congrArg Subtype.val hk⟩
      · rintro ⟨k, rfl⟩; exact C.1.zpow_mem hgC k
    have hgne : g ≠ 1 := by
      intro hg1; apply hne; rw [hCz, hg1]; simp
    have hdvd : orderOf g ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (hexp g)
    have hord : orderOf g = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 ↦ hgne (orderOf_eq_one_iff.mp h1))
    rw [hCz, Nat.card_zpowers, hord]

private theorem card_ne_bot_cyclicSubgroups_mul {K : Type*} [Group K] [Fintype K]
    {p : ℕ} (hp : p.Prime) (hK : ∀ x : K, x ^ p = 1) :
    Nat.card {C : Group.cyclicSubgroups K // C.1 ≠ ⊥} * (p - 1) = Fintype.card K - 1 := by
  classical
  let _ := Fintype.ofFinite {C : Group.cyclicSubgroups K // C.1 ≠ ⊥}
  rw [Nat.card_eq_fintype_card]
  have hpart : (Finset.univ.filter (fun x : K ↦ x ≠ 1)).card =
      ∑ C : {C : Group.cyclicSubgroups K // C.1 ≠ ⊥},
        (Finset.univ.filter (fun x : K ↦ x ∈ C.1.1 ∧ x ≠ 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        refine ⟨⟨⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩, ?_⟩,
          Subgroup.mem_zpowers x, hx⟩
        intro hbot
        exact hx (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers x))
      · rintro ⟨_, _, hx⟩; exact hx
    · intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply hne
      apply Subtype.ext; apply Subtype.ext
      have h1 : Nat.card C₁.1.1 = p :=
        (natCard_cyclicSubgroup_of_pow_prime_eq_one hp hK C₁.1).resolve_left C₁.2
      have h2 : Nat.card C₂.1.1 = p :=
        (natCard_cyclicSubgroup_of_pow_prime_eq_one hp hK C₂.1).resolve_left C₂.2
      have hxord : orderOf x = p :=
        (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr (hK x))).resolve_left
          (fun h ↦ hx₁.2 (orderOf_eq_one_iff.mp h))
      have hz1 : Subgroup.zpowers x = C₁.1.1 :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₁.1)
          (by rw [Nat.card_zpowers, hxord, h1])
      have hz2 : Subgroup.zpowers x = C₂.1.1 :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₂.1)
          (by rw [Nat.card_zpowers, hxord, h2])
      exact hz1.symm.trans hz2
  have heach : ∀ C : {C : Group.cyclicSubgroups K // C.1 ≠ ⊥},
      (Finset.univ.filter (fun x : K ↦ x ∈ C.1.1 ∧ x ≠ 1)).card = p - 1 := by
    intro C
    have hCp : Nat.card C.1.1 = p :=
      (natCard_cyclicSubgroup_of_pow_prime_eq_one hp hK C.1).resolve_left C.2
    have hcardC : (Finset.univ.filter (fun x : K ↦ x ∈ C.1.1)).card = p := by
      rw [← hCp, Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
    have h1mem : (1 : K) ∈ Finset.univ.filter (fun x : K ↦ x ∈ C.1.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.1.1.one_mem⟩
    have heq : Finset.univ.filter (fun x : K ↦ x ∈ C.1.1 ∧ x ≠ 1) =
        (Finset.univ.filter (fun x : K ↦ x ∈ C.1.1)).erase 1 := by
      ext x; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem h1mem, hcardC]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hpart
  have hKcard : (Finset.univ.filter (fun x : K ↦ x ≠ 1)).card = Fintype.card K - 1 := by
    have : Finset.univ.filter (fun x : K ↦ x ≠ 1) = Finset.univ.erase (1 : K) := by
      ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hKcard, hpart]

private theorem cyclicSubgroup_lt_iff_of_pow_prime_eq_one {K : Type*} [Group K] [Finite K]
    {p : ℕ} (hp : p.Prime) (hK : ∀ x : K, x ^ p = 1) (C₁ C₂ : Group.cyclicSubgroups K) :
    C₂.1 < C₁.1 ↔ C₂.1 = ⊥ ∧ C₁.1 ≠ ⊥ := by
  constructor
  · intro hlt
    rcases natCard_cyclicSubgroup_of_pow_prime_eq_one hp hK C₁ with h1 | h1
    · exact (not_lt_bot (h1 ▸ hlt)).elim
    · rcases natCard_cyclicSubgroup_of_pow_prime_eq_one hp hK C₂ with h2 | h2
      · exact ⟨h2, fun hbot ↦ by rw [hbot, Subgroup.card_bot] at h1; exact hp.ne_one h1.symm⟩
      · have heq := Subgroup.eq_of_le_of_card_ge hlt.le (by rw [h1, h2])
        exact (hlt.ne heq).elim
  · rintro ⟨h2, h1⟩
    rw [h2]
    exact bot_lt_iff_ne_bot.mpr h1

/-- Any two finite groups of the same cardinality and prime exponent `p` have isomorphic
cyclic-subgroup semi-lattice digraphs (`Rel₃`). -/
theorem rel₃_of_card_eq_of_pow_prime_eq_one {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = Fintype.card H)
    (hG : ∀ g : G, g ^ p = 1) (hH : ∀ h : H, h ^ p = 1) :
    Rel₃ G H := by
  classical
  have hne_card : Nat.card {C : Group.cyclicSubgroups G // C.1 ≠ ⊥} =
      Nat.card {C : Group.cyclicSubgroups H // C.1 ≠ ⊥} := by
    have h1 := card_ne_bot_cyclicSubgroups_mul hp hG
    have h2 := card_ne_bot_cyclicSubgroups_mul hp hH
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact Nat.eq_of_mul_eq_mul_right hp1 (by rw [h1, h2, hcard])
  let _ := Fintype.ofFinite {C : Group.cyclicSubgroups G // C.1 ≠ ⊥}
  let _ := Fintype.ofFinite {C : Group.cyclicSubgroups H // C.1 ≠ ⊥}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hne_card
  obtain ⟨e_ne⟩ : Nonempty ({C : Group.cyclicSubgroups G // C.1 ≠ ⊥} ≃
      {C : Group.cyclicSubgroups H // C.1 ≠ ⊥}) :=
    ⟨Fintype.equivOfCardEq hne_card⟩
  let botG : Group.cyclicSubgroups G := ⟨⊥, Group.bot_mem_cyclicSubgroups G⟩
  let botH : Group.cyclicSubgroups H := ⟨⊥, Group.bot_mem_cyclicSubgroups H⟩
  let e : Group.cyclicSubgroups G ≃ Group.cyclicSubgroups H :=
    { toFun := fun C ↦ if h : C.1 = ⊥ then botH else (e_ne ⟨C, h⟩).1
      invFun := fun D ↦ if h : D.1 = ⊥ then botG else (e_ne.symm ⟨D, h⟩).1
      left_inv := fun C ↦ by
        by_cases h : C.1 = ⊥
        · simp only [dite_eq_left, botH, botG, h]
          exact Subtype.ext h.symm
        · simp only [dite_eq_right, h, not_false_eq_true]
          have hne' : (e_ne ⟨C, h⟩).1.1 ≠ ⊥ := (e_ne ⟨C, h⟩).2
          rw [dite_eq_right_of_eq_false (eq_false hne')]
          exact congrArg Subtype.val (e_ne.symm_apply_apply ⟨C, h⟩)
      right_inv := fun D ↦ by
        by_cases h : D.1 = ⊥
        · simp only [dite_eq_left, botG, botH, h]
          exact Subtype.ext h.symm
        · simp only [dite_eq_right, h, not_false_eq_true]
          have hne' : (e_ne.symm ⟨D, h⟩).1.1 ≠ ⊥ := (e_ne.symm ⟨D, h⟩).2
          rw [dite_eq_right_of_eq_false (eq_false hne')]
          exact congrArg Subtype.val (e_ne.apply_symm_apply ⟨D, h⟩) }
  rw [rel₃_iff]
  refine ⟨⟨⟨e, fun {C₁ C₂} ↦ ?_⟩, fun C ↦ ?_⟩⟩
  · simp only [cyclicSubgroupDigraph_adj, cyclicSubgroup_lt_iff_of_pow_prime_eq_one hp hG,
      cyclicSubgroup_lt_iff_of_pow_prime_eq_one hp hH, e, Equiv.coe_fn_mk]
    by_cases h1 : C₁.1 = ⊥ <;> by_cases h2 : C₂.1 = ⊥
    · simp [h1, h2, botH]
    · simp [h1, h2, botH, (e_ne ⟨C₂, h2⟩).2]
    · simp [h1, h2, botH, (e_ne ⟨C₁, h1⟩).2]
    · simp [h1, h2, (e_ne ⟨C₁, h1⟩).2, (e_ne ⟨C₂, h2⟩).2]
  · simp only [cyclicSubgroupDigraph_weight, e, Equiv.coe_fn_mk]
    by_cases h : C.1 = ⊥
    · simp [h, botH]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      rw [(natCard_cyclicSubgroup_of_pow_prime_eq_one hp hG C).resolve_left h,
        (natCard_cyclicSubgroup_of_pow_prime_eq_one hp hH (e_ne ⟨C, h⟩).1).resolve_left
          (e_ne ⟨C, h⟩).2]

/-- Lemma `lem:examp` (i) (`paper-FQRR-final.tex:468`): for every odd prime `p`,
$\mathcal{A}_p = (\mathbb{Z}/p\mathbb{Z})^3$ and $\mathcal{B}_p = \mathbb{H}_{p^3}$ satisfy
$\mathcal{A}_p \sim_3 \mathcal{B}_p$ and $\mathcal{A}_p \not\sim_1 \mathcal{B}_p$. -/
theorem rel₃_zmodCube_heisenberg {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Rel₃ (Multiplicative (ZMod p × ZMod p × ZMod p)) (TauCeti.HeisenbergGroup (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Multiplicative (ZMod p × ZMod p × ZMod p)) =
      Fintype.card (TauCeti.HeisenbergGroup (ZMod p)) := by
    have e : TauCeti.HeisenbergGroup (ZMod p) ≃ Multiplicative (ZMod p × ZMod p × ZMod p) :=
      { toFun := fun g ↦ Multiplicative.ofAdd (g.x, g.y, g.z)
        invFun := fun t ↦
          let v := Multiplicative.toAdd t
          ⟨v.1, v.2.1, v.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr e).symm
  exact rel₃_of_card_eq_of_pow_prime_eq_one hp hcard
    pow_prime_eq_one_zmodCube (pow_prime_eq_one_heisenberg hp hodd)

/-! ### 2. Order-16 Witness for `P₅ < P₆` (`paper-FQRR-final.tex:470`) -/

/-- The finite $2$-group $A = \mathbb{Z}_4 \times \mathbb{Z}_4$ of Lemma `lem:examp` (ii). -/
abbrev GroupA16 := Multiplicative (ZMod 4 × ZMod 4)

/-- The finite $2$-group $B = Q_8 \times \mathbb{Z}_2$ of Lemma `lem:examp` (ii). -/
abbrev GroupB16 := QuaternionGroup 2 × Multiplicative (ZMod 2)

theorem isNilpotent_groupA16 : Group.IsNilpotent GroupA16 := inferInstance

theorem isNilpotent_groupB16 : Group.IsNilpotent GroupB16 := by
  have hcard : Nat.card GroupB16 = 2 ^ 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, QuaternionGroup.card,
      Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2), ZMod.card]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card (n := 4) hcard).isNilpotent

private def ordZ4 (k : ZMod 4) : ℕ :=
  match k.val with
  | 0 => 1
  | 2 => 2
  | _ => 4

private def ordZ2 (k : ZMod 2) : ℕ :=
  if k.val = 0 then 1 else 2

private def ordQ2 (q : QuaternionGroup 2) : ℕ :=
  match q with
  | .a k => ordZ4 k
  | .xa _ => 4

private theorem orderOf_quaternion2 (q : QuaternionGroup 2) :
    orderOf q = ordQ2 q := by
  cases q with
  | a k =>
    fin_cases k
    · change orderOf (1 : QuaternionGroup 2) = 1
      exact orderOf_one
    · change orderOf (QuaternionGroup.a (1 : ZMod (2 * 2))) = 4
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hm4 ↦ ?_⟩
      interval_cases m <;> decide
    · change orderOf (QuaternionGroup.a (2 : ZMod (2 * 2))) = 2
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hm2 ↦ ?_⟩
      interval_cases m; decide
    · change orderOf (QuaternionGroup.a (3 : ZMod (2 * 2))) = 4
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hm4 ↦ ?_⟩
      interval_cases m <;> decide
  | xa k =>
    fin_cases k <;>
    · change orderOf (QuaternionGroup.xa _) = 4
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm hm4 ↦ ?_⟩
      interval_cases m <;> decide

private theorem orderOf_zmod2 (k : ZMod 2) :
    orderOf (Multiplicative.ofAdd k) = ordZ2 k := by
  fin_cases k
  · change orderOf (1 : Multiplicative (ZMod 2)) = 1
    exact orderOf_one
  · change orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm2 ↦ ?_⟩
    interval_cases m; decide

private theorem orderOf_zmod4 (k : ZMod 4) :
    orderOf (Multiplicative.ofAdd k) = ordZ4 k := by
  fin_cases k
  · change orderOf (1 : Multiplicative (ZMod 4)) = 1
    exact orderOf_one
  · change orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm4 ↦ ?_⟩
    interval_cases m <;> decide
  · change orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm2 ↦ ?_⟩
    interval_cases m; decide
  · change orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm4 ↦ ?_⟩
    interval_cases m <;> decide

private theorem orderOf_groupA16 (x : GroupA16) :
    orderOf x = Nat.lcm (ordZ4 (Multiplicative.toAdd x).1)
      (ordZ4 (Multiplicative.toAdd x).2) := by
  let e : GroupA16 ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 4) :=
    { toFun := fun g ↦ (Multiplicative.ofAdd (Multiplicative.toAdd g).1,
        Multiplicative.ofAdd (Multiplicative.toAdd g).2)
      invFun := fun p ↦ Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [← e.orderOf_eq x, Prod.orderOf]
  exact congrArg₂ Nat.lcm (orderOf_zmod4 _) (orderOf_zmod4 _)

/-- Lemma `lem:examp` (ii) (`paper-FQRR-final.tex:470`): $\mathcal{O}(\mathbb{Z}_4 \times
\mathbb{Z}_4) = \mathcal{O}(Q_8 \times \mathbb{Z}_2)$, i.e., `Rel₆ GroupA16 GroupB16`. -/
theorem rel₆_groupA16_groupB16 : Rel₆ GroupA16 GroupB16 := by
  rw [rel₆_iff, orderMultiset_eq_iff_orderCount_eq]
  intro a
  rw [orderCount_eq_card_filter, orderCount_eq_card_filter]
  have hA : (Finset.univ.filter (fun g : GroupA16 ↦ orderOf g = a)).card =
      (Finset.univ.filter (fun p : ZMod 4 × ZMod 4 ↦
        Nat.lcm (ordZ4 p.1) (ordZ4 p.2) = a)).card := by
    refine Finset.card_bij (fun g _ ↦ Multiplicative.toAdd g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rwa [← orderOf_groupA16]
    · intro g₁ _ g₂ _ h; exact Multiplicative.toAdd.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨Multiplicative.ofAdd p, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [orderOf_groupA16]
      exact hp
  have hB : (Finset.univ.filter (fun g : GroupB16 ↦ orderOf g = a)).card =
      (Finset.univ.filter (fun p : QuaternionGroup 2 × ZMod 2 ↦
        Nat.lcm (ordQ2 p.1) (ordZ2 p.2) = a)).card := by
    refine Finset.card_bij (fun g _ ↦ (g.1, Multiplicative.toAdd g.2)) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [Prod.orderOf, orderOf_quaternion2] at hg
      rw [← orderOf_zmod2 (Multiplicative.toAdd g.2)]
      exact hg
    · intro g₁ _ g₂ _ h
      exact Prod.ext (congrArg Prod.fst h) (Multiplicative.toAdd.injective (congrArg Prod.snd h))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.1, Multiplicative.ofAdd p.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Prod.orderOf, orderOf_quaternion2, orderOf_zmod2]
      exact hp
  rw [hA, hB]
  rcases eq_or_ne a 1 with rfl | h1
  · decide
  rcases eq_or_ne a 2 with rfl | h2
  · decide
  rcases eq_or_ne a 4 with rfl | h4
  · decide
  have hzeroA : (Finset.univ.filter (fun p : ZMod 4 × ZMod 4 ↦
      Nat.lcm (ordZ4 p.1) (ordZ4 p.2) = a)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨x, y⟩ _
    fin_cases x <;> fin_cases y <;>
      first | exact h1.symm | exact h2.symm | exact h4.symm
  have hzeroB : (Finset.univ.filter (fun p : QuaternionGroup 2 × ZMod 2 ↦
      Nat.lcm (ordQ2 p.1) (ordZ2 p.2) = a)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨q, y⟩ _
    cases q with
    | a k =>
      fin_cases k <;> fin_cases y <;>
        first | exact h1.symm | exact h2.symm | exact h4.symm
    | xa k =>
      fin_cases k <;> fin_cases y <;> exact h4.symm
  rw [hzeroA, hzeroB]

/-- Lemma `lem:examp` (ii) (`paper-FQRR-final.tex:470`): $\Gamma_2(\mathbb{Z}_4 \times
\mathbb{Z}_4) \not\cong \Gamma_2(Q_8 \times \mathbb{Z}_2)$, hence `¬ Rel₅ GroupA16 GroupB16`. -/
theorem not_rel₅_groupA16_groupB16 : ¬ Rel₅ GroupA16 GroupB16 := by
  rw [rel₅_iff_forall_equiv_zpow]
  intro h
  obtain ⟨f, hf⟩ := h 2
  have hsq : ∀ g : GroupA16, f (g ^ (2 : ℕ)) = (f g) ^ (2 : ℕ) := fun g ↦ by
    simpa [zpow_natCast] using hf g
  -- The number of squares in GroupA16 is 4, whereas in GroupB16 it is 2!
  have himg : (Finset.univ.image (fun g : GroupA16 ↦ g ^ (2 : ℕ))).card =
      (Finset.univ.image (fun x : GroupB16 ↦ x ^ (2 : ℕ))).card := by
    refine Finset.card_bij (fun y _ ↦ f y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      rcases hy with ⟨g, rfl⟩
      exact ⟨f g, (hsq g).symm⟩
    · intro y₁ _ y₂ _ heq; exact f.injective heq
    · intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨x, rfl⟩
      refine ⟨(f.symm x) ^ (2 : ℕ), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨f.symm x, Finset.mem_univ _, rfl⟩
      · rw [hsq, f.apply_symm_apply]
  have hcardA : (Finset.univ.image (fun g : GroupA16 ↦ g ^ (2 : ℕ))).card = 4 := by decide
  have hcardB : (Finset.univ.image (fun x : GroupB16 ↦ x ^ (2 : ℕ))).card = 2 := by decide
  omega

end Papers.arxiv_2609_20516
