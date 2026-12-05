module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Zhang, Rulin Shen, "On Zappa's question
   in the case of alternating groups", arXiv:2603.09369, https://arxiv.org/abs/2603.09369.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09369.AlternatingCoset
public import Papers.arxiv_2603_09369.SymmetricGroup

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Main Theorems: Zappa's Question for Symmetric and Alternating Groups

This module combines the symmetric-group theorem (`SymmetricGroup.lean`, Theorem 3.9) and the
alternating-group coset extension (`AlternatingCoset.lean`, Lemma 4.3) to prove Theorem 4.4,
Theorem 1.1, Conder's conjecture (Conjecture 1.2) for alternating groups, and concrete
intended-domain non-vacuity benchmarks on `S_5` and `A_5`, from Ru Zhang and Rulin Shen,
*On Zappa's question in the case of alternating groups* (`arXiv:2603.09369`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2603_09369.mem_sylow_of_forall_coset_isPElement_alternating`: Theorem 4.4 — for
  any finite set `Ω`, prime `p`, `P ∈ \mathrm{Syl}_p(A_Ω)`, and `α ∈ A_Ω`, if every element of
  `P α` is a `p`-element, then `α ∈ P`.
* `Papers.arxiv_2603_09369.mem_sylow_of_forall_coset_isPElement_perm_and_alternating`:
  Theorem 1.1 — combined statement for both symmetric groups `Perm Ω` and alternating groups
  `alternatingGroup Ω`.
* `Papers.arxiv_2603_09369.conderConjectureFor_alternatingGroup`: every alternating group
  `alternatingGroup Ω` on a finite set `Ω` satisfies Conder's conjecture (Section 1,
  Conjecture 1.2) vacuously because no nontrivial Sylow coset consists solely of `p`-elements.
* `Papers.arxiv_2603_09369.exists_non_isPElement_in_nontrivial_sylow_coset_perm_fin_five`,
  `Papers.arxiv_2603_09369.alternatingGroup_fin_five_simple_and_conder`: concrete
  intended-domain benchmarks on `S_5` and `A_5`.

## Source correspondence

* Section 4, Theorem 4.4 (`sn12.05.tex`, lines 661–663):
  `mem_sylow_of_forall_coset_isPElement_alternating`.
* Section 1, Theorem 1.1 (`sn12.05.tex`, lines 121–123):
  `mem_sylow_of_forall_coset_isPElement_perm_and_alternating`.
* Section 1, Conjecture 1.2 (`sn12.05.tex`, lines 127–130) verified for alternating groups:
  `conderConjectureFor_alternatingGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09369

open Group

/-! ### Theorem 4.4: Sylow cosets of `p`-elements in alternating groups -/

/-- Every Sylow `p`-subgroup `P` of `alternatingGroup Ω` extends to a Sylow `p`-subgroup `Q` of
`Perm Ω` whose intersection with `alternatingGroup Ω` equals `P`. -/
private theorem exists_sylow_perm_inter_alternating_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p (alternatingGroup Ω)) :
    ∃ Q : Sylow p (Equiv.Perm Ω),
      (Q : Subgroup (Equiv.Perm Ω)) ⊓ alternatingGroup Ω =
        (P : Subgroup (alternatingGroup Ω)).map (alternatingGroup Ω).subtype := by
  let A : Subgroup (Equiv.Perm Ω) := alternatingGroup Ω
  let P' : Subgroup (Equiv.Perm Ω) := (P : Subgroup A).map A.subtype
  have hP'_p : IsPGroup p P' := P.isPGroup.map A.subtype
  obtain ⟨Q, hPQ⟩ := hP'_p.exists_le_sylow
  refine ⟨Q, le_antisymm ?_ (le_inf hPQ (Subgroup.map_subtype_le _))⟩
  let R : Subgroup A := (Q : Subgroup (Equiv.Perm Ω)).subgroupOf A
  have hPR : (P : Subgroup A) ≤ R := fun x hx ↦ hPQ ⟨x, hx, rfl⟩
  have hR_p : IsPGroup p R := by
    intro y
    obtain ⟨k, hk⟩ := Q.isPGroup ⟨(y.1 : Equiv.Perm Ω), y.2⟩
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    simpa using congrArg Subtype.val hk
  have hPR_eq : (P : Subgroup A) = R := by
    have hcard_le : Nat.card R ≤ Nat.card P := by
      obtain ⟨k, hk⟩ := hR_p.exists_card_eq
      have hdvd : p ^ k ∣ Nat.card A := hk ▸ Subgroup.card_subgroup_dvd_card R
      have hkle : k ≤ (Nat.card A).factorization p :=
        (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
      rw [hk, P.card_eq_multiplicity]
      exact Nat.pow_le_pow_right hp.out.pos hkle
    exact Subgroup.eq_of_le_of_card_ge hPR hcard_le
  have hmap_R : R.map A.subtype = (Q : Subgroup (Equiv.Perm Ω)) ⊓ A :=
    Subgroup.subgroupOf_map_subtype _ A
  rw [← hmap_R, ← hPR_eq]

/-- Let `Ω` be a finite set, `p` a prime, `P ∈ \mathrm{Syl}_p(A_Ω)`, and `α ∈ A_Ω`. If every
element in the coset `P α` is a `p`-element, then `α ∈ P`. -/
theorem mem_sylow_of_forall_coset_isPElement_alternating {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : ℕ} [Fact p.Prime] (P : Sylow p (alternatingGroup Ω)) (α : alternatingGroup Ω)
    (hcoset : ∀ g ∈ P, IsPElement p (g * α)) : α ∈ P := by
  obtain ⟨Q, hQ⟩ := exists_sylow_perm_inter_alternating_eq P
  have hcoset_inf :
      ∀ g ∈ (Q : Subgroup (Equiv.Perm Ω)) ⊓ alternatingGroup Ω,
        IsPElement p (g * (α : Equiv.Perm Ω)) :=
    fun g hg ↦ by
      rw [hQ] at hg
      obtain ⟨g₀, hg₀, rfl⟩ := hg
      exact (IsPElement.of_injective (alternatingGroup Ω).subtype_injective).mpr (hcoset g₀ hg₀)
  have hcoset_Q : ∀ g ∈ Q, IsPElement p (g * (α : Equiv.Perm Ω)) :=
    forall_coset_sylow_isPElement_of_inter_alternating Q (α : Equiv.Perm Ω) α.2 hcoset_inf
  have hαQ : (α : Equiv.Perm Ω) ∈ Q :=
    mem_sylow_of_forall_coset_isPElement_perm Q (α : Equiv.Perm Ω) hcoset_Q
  have hα_inf : (α : Equiv.Perm Ω) ∈ (Q : Subgroup (Equiv.Perm Ω)) ⊓ alternatingGroup Ω :=
    ⟨hαQ, α.2⟩
  rw [hQ] at hα_inf
  obtain ⟨β, hβP, hβα⟩ := hα_inf
  exact Subtype.ext hβα ▸ hβP

/-! ### Theorem 1.1 and Conder's Conjecture for alternating groups -/

/-- For any finite set `Ω` and prime `p`, both the symmetric group `Perm Ω` and the alternating
group `alternatingGroup Ω` have no nontrivial Sylow `p`-subgroup coset consisting entirely of
`p`-elements. -/
theorem mem_sylow_of_forall_coset_isPElement_perm_and_alternating {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {p : ℕ} [Fact p.Prime] :
    (∀ (P : Sylow p (Equiv.Perm Ω)) (α : Equiv.Perm Ω),
      (∀ g ∈ P, IsPElement p (g * α)) → α ∈ P) ∧
    (∀ (P : Sylow p (alternatingGroup Ω)) (α : alternatingGroup Ω),
      (∀ g ∈ P, IsPElement p (g * α)) → α ∈ P) :=
  ⟨mem_sylow_of_forall_coset_isPElement_perm, mem_sylow_of_forall_coset_isPElement_alternating⟩

/-- Every alternating group `alternatingGroup Ω` on a finite set `Ω` satisfies Conder's
conjecture (`Group.ConderConjectureFor`), because no nontrivial coset of a Sylow `p`-subgroup of
`alternatingGroup Ω` consists entirely of `p`-elements. -/
theorem conderConjectureFor_alternatingGroup (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    ConderConjectureFor (alternatingGroup Ω) := by
  rw [conderConjectureFor_iff]
  intro _ _ p _ P g hg hcoset
  exact (hg (mem_sylow_of_forall_coset_isPElement_alternating P g hcoset)).elim

/-! ### Intended-domain non-vacuity benchmarks on `S_5` and `A_5` -/

/-- Benchmark on `S_5` (`p = 2`): there exists a Sylow `2`-subgroup `P` of `Perm (Fin 5)` and an
element `α ∉ P` (explicitly the `3`-cycle `(0 1 2)`), and the main theorem witnesses that the
nontrivial coset `P α` contains a non-`2`-element. -/
theorem exists_non_isPElement_in_nontrivial_sylow_coset_perm_fin_five :
    ∃ (P : Sylow 2 (Equiv.Perm (Fin 5))) (α : Equiv.Perm (Fin 5)),
      α ∉ P ∧ ∃ g ∈ P, ¬ IsPElement 2 (g * α) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 (Equiv.Perm (Fin 5))) := inferInstance
  let α : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2
  have hord : orderOf α = 3 := by
    have hα3 : α ^ 3 = 1 := by decide
    have hα1 : α ≠ 1 := by decide
    exact orderOf_eq_prime hα3 hα1
  have hnot2 : ¬ IsPElement 2 α := fun h ↦ by
    obtain ⟨k, hk⟩ := (isPElement_def 2 α).mp h
    rw [hord] at hk
    have hdvd : 3 ∣ 2 ^ k := ⟨1, by omega⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)
  have hnotP : α ∉ P := fun hαP ↦ hnot2 (IsPGroup.isPElement P.isPGroup hαP)
  refine ⟨P, α, hnotP, ?_⟩
  by_contra h
  push Not at h
  exact hnotP (mem_sylow_of_forall_coset_isPElement_perm P α h)

/-- Benchmark on the simple alternating group `A_5` (`p = 5`): `alternatingGroup (Fin 5)` is a
finite simple group with a Sylow `5`-subgroup `P` of order `5`, an explicit nontrivial coset
`P α` (`α = (0 1 2) ∉ P`) contains a non-`5`-element, and `ConderConjectureFor` holds. -/
theorem alternatingGroup_fin_five_simple_and_conder :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    ConderConjectureFor (alternatingGroup (Fin 5)) ∧
    ∃ (P : Sylow 5 (alternatingGroup (Fin 5))) (α : alternatingGroup (Fin 5)),
      Nat.card P = 5 ∧ α ∉ P ∧ ∃ g ∈ P, ¬ IsPElement 5 (g * α) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  refine ⟨hsimp, conderConjectureFor_alternatingGroup (Fin 5), ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow 5 (alternatingGroup (Fin 5))) := inferInstance
  have hcardP : Nat.card P = 5 := by
    rw [P.card_eq_multiplicity, nat_card_alternatingGroup]
    have hcard : Nat.card (Fin 5) = 5 := Nat.card_fin 5
    rw [hcard]
    have hfact : ((5 : ℕ).factorial / 2).factorization 5 = 1 := by
      have h60 : (5 : ℕ).factorial / 2 = 5 ^ 1 * 12 := by decide
      rw [h60, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rw [hfact, pow_one]
  let α₀ : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2
  have hα₀A : α₀ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  let α : alternatingGroup (Fin 5) := ⟨α₀, hα₀A⟩
  have hord : orderOf α = 3 := by
    rw [← orderOf_injective (alternatingGroup (Fin 5)).subtype
      (alternatingGroup (Fin 5)).subtype_injective α]
    change orderOf α₀ = 3
    have hα3 : α₀ ^ 3 = 1 := by decide
    have hα1 : α₀ ≠ 1 := by decide
    exact orderOf_eq_prime hα3 hα1
  have hnot5 : ¬ IsPElement 5 α := fun h ↦ by
    obtain ⟨k, hk⟩ := (isPElement_def 5 α).mp h
    rw [hord] at hk
    have hdvd : 3 ∣ 5 ^ k := ⟨1, by omega⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)
  have hnotP : α ∉ P := fun hαP ↦ hnot5 (IsPGroup.isPElement P.isPGroup hαP)
  refine ⟨P, α, hcardP, hnotP, ?_⟩
  by_contra h
  push Not at h
  exact hnotP (mem_sylow_of_forall_coset_isPElement_alternating P α h)

end Papers.arxiv_2603_09369
