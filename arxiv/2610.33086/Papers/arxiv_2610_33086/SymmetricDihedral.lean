module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Dimmock, "Non-Induced Representations
   in Characteristic Zero", arXiv:2610.33086, https://arxiv.org/abs/2610.33086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2610_33086.GeneralGroup
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Character
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.SingletonSecondRow
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
public import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Non-Induced Representations of Symmetric and Dihedral Groups

This module formalizes Section 4 (Theorem 17 for symmetric groups `S_n`, `n ≥ 3`, and Theorem 18
for dihedral groups `D_{2n}`, `n ≥ 2`) of Sean Dimmock, *Non-Induced Representations in
Characteristic Zero* (`arXiv:2610.33086`).

## Main declarations

* `Papers.«arxiv-2610.33086».mulEquiv_isElementaryGroup`: cross-universe invariance of
  `IsElementaryGroup` under multiplicative group isomorphisms.
* `Papers.«arxiv-2610.33086».center_perm_eq_bot` and
  `Papers.«arxiv-2610.33086».not_isElementaryGroup_perm`: `Z(S_n) = ⊥` and `S_n` is not elementary
  for `n ≥ 3` (`main.tex:403`).
* `Papers.«arxiv-2610.33086».nonInducedRepRing_perm_subsingleton` and
  `Papers.«arxiv-2610.33086».nonInducedRepRing_of_mulEquiv_perm_subsingleton`: Theorem 17
  (`main.tex:404-408`) — `Q_k(S_n) = 0` for all `n ≥ 3`.
* `Papers.«arxiv-2610.33086».spechtFDRep`,
  `Papers.«arxiv-2610.33086».youngSubgroup_ne_top_of_ne_indiscrete`,
  `Papers.«arxiv-2610.33086».nonInducedMk_permutationModule_eq_zero`,
  `Papers.«arxiv-2610.33086».permutationModule_eq_sum_kostkaNumber_smul_specht`, and
  `Papers.«arxiv-2610.33086».nonInducedMk_one_add_specht_singletonSecondRow_eq_zero`: Young
  permutation and Specht module identities of Section 4.1 (`main.tex:412-425`).
* `Papers.«arxiv-2610.33086».dihedralAbelianizationPowTwoEquiv`:
  `D_{2 · 2^a} / D_{2 · 2^a}' ≃* C_2 × C_2` for `a ≥ 1` (`main.tex:444`).
* `Papers.«arxiv-2610.33086».nonInducedModTwoDimHom` and
  `Papers.«arxiv-2610.33086».nonInducedModTwoDimEquiv`: the mod-`2` dimension homomorphism
  `θ̄ : Q_k(D_{2 · 2^a}) →+* ZMod 2` is a ring isomorphism (`main.tex:506-515`).
* `Papers.«arxiv-2610.33086».nonInducedRepRing_dihedral_pow_two`,
  `Papers.«arxiv-2610.33086».nonInducedRepRing_dihedral_of_not_pow_two`,
  `Papers.«arxiv-2610.33086».nonInducedRepRing_of_mulEquiv_dihedral_pow_two`, and
  `Papers.«arxiv-2610.33086».nonInducedRepRing_of_mulEquiv_dihedral_of_not_pow_two`: Theorem 18
  (`main.tex:450-453`) — for `n ≥ 2`, `Q_k(D_{2n}) ≃+* 𝔽_2` if `n` is a power of `2` and
  `Q_k(D_{2n}) = 0` otherwise.

## Source correspondence

* Section 4.1 & Theorem 17 (`main.tex:402-429`): `center_perm_eq_bot`,
  `not_isElementaryGroup_perm`, `nonInducedRepRing_perm_subsingleton`,
  `nonInducedRepRing_of_mulEquiv_perm_subsingleton`,
  `nonInducedMk_permutationModule_eq_zero`, `permutationModule_eq_sum_kostkaNumber_smul_specht`,
  `nonInducedMk_one_add_specht_singletonSecondRow_eq_zero`.
* Section 4.2 & Theorem 18 (`main.tex:438-517`): `center_dihedral_eq_bot_of_odd`,
  `not_isElementaryGroup_dihedral_of_not_pow_two`, `dihedralAbelianizationPowTwoEquiv`,
  `nonInducedMk_indFDRep_dihedralRotations_eq_zero`, `nonInducedModTwoDimHom`,
  `nonInducedModTwoDimEquiv`, `nonInducedRepRing_dihedral_pow_two`,
  `nonInducedRepRing_dihedral_of_not_pow_two`,
  `nonInducedRepRing_of_mulEquiv_dihedral_pow_two`,
  `nonInducedRepRing_of_mulEquiv_dihedral_of_not_pow_two`.

-/

public section

open CategoryTheory

namespace Papers.arxiv_2610_33086

attribute [local instance] finite_abelianization

universe u v

section ElementaryCongr

/-- `IsElementaryGroup` is preserved under multiplicative isomorphism across arbitrary universes. -/
theorem isElementaryGroup_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (hG : IsElementaryGroup G) : IsElementaryGroup H := by
  rw [isElementaryGroup_iff, TauCeti.isElementary_def] at hG ⊢
  rcases hG with ⟨p, hp, hPElem⟩
  rw [TauCeti.isPElementary_def] at hPElem
  rcases hPElem with ⟨C, P, hCCyc, hCp, hP, hcomm, hcomp⟩
  refine ⟨p, hp, ?_⟩
  rw [TauCeti.isPElementary_def]
  let C' : Subgroup H := C.map e.toMonoidHom
  let P' : Subgroup H := P.map e.toMonoidHom
  let eC : C ≃* C' := Subgroup.equivMapOfInjective C e.toMonoidHom e.injective
  let eP : P ≃* P' := Subgroup.equivMapOfInjective P e.toMonoidHom e.injective
  refine ⟨C', P', isCyclic_of_surjective eC eC.surjective, ?_,
    hP.of_surjective eP eP.surjective, ?_, ?_⟩
  · rwa [← Nat.card_congr eC.toEquiv]
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨x, hx, rfl⟩
    change Commute (e c) (e x)
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (hcomm c hc x hx).eq]
  · refine ⟨fun ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hEq => ?_, fun h => ?_⟩
    · rcases c₁ with ⟨_, c₁, hc₁, rfl⟩
      rcases x₁ with ⟨_, x₁, hx₁, rfl⟩
      rcases c₂ with ⟨_, c₂, hc₂, rfl⟩
      rcases x₂ with ⟨_, x₂, hx₂, rfl⟩
      change e c₁ * e x₁ = e c₂ * e x₂ at hEq
      rw [← map_mul, ← map_mul] at hEq
      have hPair := Prod.mk.inj (hcomp.1
        (show (⟨c₁, hc₁⟩ : C).1 * (⟨x₁, hx₁⟩ : P).1 =
          (⟨c₂, hc₂⟩ : C).1 * (⟨x₂, hx₂⟩ : P).1 from e.injective hEq))
      have hcEq : c₁ = c₂ := congrArg Subtype.val hPair.1
      have hxEq : x₁ = x₂ := congrArg Subtype.val hPair.2
      subst hcEq
      subst hxEq
      rfl
    · obtain ⟨⟨c, x⟩, hcx⟩ := hcomp.2 (e.symm h)
      refine ⟨(⟨e c.1, ⟨c.1, c.2, rfl⟩⟩, ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩), ?_⟩
      have hcx' : (c : G) * (x : G) = e.symm h := hcx
      change e c.1 * e x.1 = h
      rw [← map_mul, hcx', e.apply_symm_apply]

theorem mulEquiv_isElementaryGroup {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : IsElementaryGroup G ↔ IsElementaryGroup H :=
  ⟨isElementaryGroup_of_mulEquiv e, isElementaryGroup_of_mulEquiv e.symm⟩

end ElementaryCongr

section SymmetricGroups

/-- For `n ≥ 3`, the symmetric group `S_n = Equiv.Perm (Fin n)` has trivial center
(`main.tex:403`). -/
theorem center_perm_eq_bot {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.center (Equiv.Perm (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  by_contra hne
  have hExMove : ∃ x : Fin n, σ x ≠ x := by
    by_contra hAllFix
    exact hne (Equiv.ext fun x => not_ne_iff.mp fun hx => hAllFix ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := hExMove
  have hCardPair : ({x, σ x} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_insert_le x {σ x}).trans (by simp)
  have hCardSdiff : 0 < (Finset.univ \ ({x, σ x} : Finset (Fin n))).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨y, hyMem⟩ := Finset.card_pos.mp hCardSdiff
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hyMem
  rcases hyMem with ⟨hyx, hyσx⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap (σ x) y
  have hComm : τ * σ = σ * τ := Subgroup.mem_center_iff.mp hσ τ
  have hApp := congrArg (fun f : Equiv.Perm (Fin n) => f x) hComm
  simp only [Equiv.Perm.mul_apply, τ] at hApp
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx.symm (Ne.symm hyx)] at hApp
  exact hyσx hApp

/-- For `n ≥ 3` and any prime `p`, `Equiv.Perm (Fin n)` is not a `p`-group (`main.tex:403`). -/
theorem not_isPGroup_perm {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) :
    ¬ IsPGroup p (Equiv.Perm (Fin n)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hP
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
  rw [Nat.card_perm, Nat.card_fin] at hm
  have h2 : 2 ∣ p ^ m := hm ▸ Nat.dvd_factorial (by decide) (by omega)
  have h3 : 3 ∣ p ^ m := hm ▸ Nat.dvd_factorial (by decide) hn
  have hp2 : p = 2 :=
    (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
  have hp3 : p = 3 :=
    (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
  omega

/-- For `n ≥ 3`, `Equiv.Perm (Fin n)` is not an elementary group (`main.tex:403`). -/
theorem not_isElementaryGroup_perm {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsElementaryGroup (Equiv.Perm (Fin n)) := by
  intro hElem
  obtain ⟨p, P, C, _, _, _, _, hp, hP, hCCyc, _, ⟨e⟩⟩ :=
    (isElementaryGroup_iff_exists_mulEquiv_prod (Equiv.Perm (Fin n))).mp hElem
  by_cases hSubC : Subsingleton C
  · have hFstBij : Function.Bijective (MonoidHom.fst P C) :=
      ⟨fun a b h => Prod.ext h (hSubC.elim a.2 b.2), fun x => ⟨(x, 1), rfl⟩⟩
    let eP : Equiv.Perm (Fin n) ≃* P := e.trans (MulEquiv.ofBijective (MonoidHom.fst P C) hFstBij)
    exact not_isPGroup_perm hp hn (hP.of_surjective eP.symm eP.symm.surjective)
  · have : Nontrivial C := not_subsingleton_iff_nontrivial.mp hSubC
    obtain ⟨c, hc1⟩ := exists_ne (1 : C)
    let _ : CommGroup C := IsCyclic.commGroup
    have hzCenter : e.symm (1, c) ∈ Subgroup.center (Equiv.Perm (Fin n)) := by
      rw [Subgroup.mem_center_iff]
      intro σ
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      ext
      · simp
      · simp [mul_comm]
    rw [center_perm_eq_bot hn, Subgroup.mem_bot] at hzCenter
    have hPair1 : ((1 : P), c) = 1 := e.symm.injective (hzCenter.trans (map_one e.symm).symm)
    exact hc1 (congrArg Prod.snd hPair1)

/-- **Theorem 17 (`main.tex:404-408`, universe-polymorphic form)**: Let `k` be an algebraically
closed field of characteristic `0` and `G ≃* Equiv.Perm (Fin n)` with `n ≥ 3`. Then `Q_k(G) = 0`. -/
theorem nonInducedRepRing_of_mulEquiv_perm_subsingleton (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {G : Type u} [Group G] [Finite G] (hn : 3 ≤ n)
    (eG : G ≃* Equiv.Perm (Fin n)) :
    Subsingleton (nonInducedRepRing k G) :=
  nonInducedRepRing_subsingleton_of_not_isElementaryGroup k fun hElem =>
    not_isElementaryGroup_perm hn ((mulEquiv_isElementaryGroup eG).mp hElem)

/-- **Theorem 17 (`main.tex:404-408`)**: Let `k` be an algebraically closed field of characteristic
`0`. Then `Q_k(S_n) = 0` for every integer `n ≥ 3`. -/
theorem nonInducedRepRing_perm_subsingleton (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (nonInducedRepRing k (Equiv.Perm (Fin n))) :=
  nonInducedRepRing_of_mulEquiv_perm_subsingleton k hn (MulEquiv.refl _)

/-- Scalar extension `k ⊗_ℚ S^μ` of the rational Specht module to any field `k` of characteristic
`0`, bundled in `FDRep k (Equiv.Perm (Fin n))` (`main.tex:416-417`). -/
noncomputable def spechtFDRep (k : Type) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    FDRep k (Equiv.Perm (Fin n)) :=
  FDRep.of (Representation.baseChange k (TauCeti.spechtModule (R := ℚ) μ).ρ)

theorem spechtFDRep_def (k : Type) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    spechtFDRep k μ =
      FDRep.of (Representation.baseChange k (TauCeti.spechtModule (R := ℚ) μ).ρ) := by
  rfl

@[simp]
theorem character_spechtFDRep (k : Type) [Field k] [CharZero k] {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    (spechtFDRep k μ).character σ = (TauCeti.spechtChar μ σ : k) := by
  rw [spechtFDRep_def, FDRep.character_baseChange, Function.comp_apply,
    ← TauCeti.spechtChar_cast, map_intCast]

/-- For every partition `μ ≠ (n)` of `n`, the Young subgroup `S_μ` is a proper subgroup of `S_n`
(`main.tex:412`). -/
theorem youngSubgroup_ne_top_of_ne_indiscrete {n : ℕ} {μ : n.Partition}
    (hμ : μ ≠ Nat.Partition.indiscrete n) :
    TauCeti.youngSubgroup μ ≠ ⊤ := by
  intro hTop
  have hCharOne : (TauCeti.permutationModule (R := ℚ) μ).ρ.character 1 = 1 := by
    rw [Representation.char_one, TauCeti.finrank_permutationModule_eq_index, hTop,
      Subgroup.index_top, Nat.cast_one]
  have hKostkaIndPos : 1 ≤ TauCeti.kostkaNumber (Nat.Partition.indiscrete n) μ := by
    have hPair := TauCeti.sum_spechtChar_mul_char_permutationModule (Nat.Partition.indiscrete n) μ
    have hNonneg : ∀ π : Equiv.Perm (Fin n),
        (0 : ℚ) ≤ (TauCeti.spechtChar (Nat.Partition.indiscrete n) π : ℚ) *
          (TauCeti.permutationModule (R := ℚ) μ).ρ.character π := by
      intro π
      rw [TauCeti.spechtChar_indiscrete, Int.cast_one, one_mul, TauCeti.char_permutationModule]
      exact Nat.cast_nonneg _
    have hTermOne : (TauCeti.spechtChar (Nat.Partition.indiscrete n) 1 : ℚ) *
        (TauCeti.permutationModule (R := ℚ) μ).ρ.character 1 = 1 := by
      rw [TauCeti.spechtChar_indiscrete, Int.cast_one, one_mul, hCharOne]
    have hSumGe1 : (1 : ℚ) ≤ ∑ π : Equiv.Perm (Fin n),
        (TauCeti.spechtChar (Nat.Partition.indiscrete n) π : ℚ) *
          (TauCeti.permutationModule (R := ℚ) μ).ρ.character π := by
      rw [← hTermOne]
      exact Finset.single_le_sum (fun π _ => hNonneg π) (Finset.mem_univ 1)
    rw [hPair] at hSumGe1
    by_contra h0
    have hk0 : TauCeti.kostkaNumber (Nat.Partition.indiscrete n) μ = 0 := by omega
    rw [hk0, Nat.cast_zero, mul_zero] at hSumGe1
    norm_num at hSumGe1
  rw [TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar] at hCharOne
  let pairSet : Finset n.Partition := {μ, Nat.Partition.indiscrete n}
  have hSubSum : ∑ l ∈ pairSet, (TauCeti.kostkaNumber l μ : ℚ) * TauCeti.spechtChar l 1 ≤
      ∑ l : n.Partition, (TauCeti.kostkaNumber l μ : ℚ) * TauCeti.spechtChar l 1 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (by exact_mod_cast (TauCeti.spechtChar_one_pos l).le)
  rw [Finset.sum_pair hμ, TauCeti.kostkaNumber_self, Nat.cast_one, one_mul,
    TauCeti.spechtChar_indiscrete, Int.cast_one, mul_one, hCharOne] at hSubSum
  have hSpechtGe1 : (1 : ℚ) ≤ (TauCeti.spechtChar μ 1 : ℚ) := by
    exact_mod_cast TauCeti.spechtChar_one_pos μ
  have hKostkaGe1 : (1 : ℚ) ≤ (TauCeti.kostkaNumber (Nat.Partition.indiscrete n) μ : ℚ) := by
    exact_mod_cast hKostkaIndPos
  linarith

/-- For every partition `μ ⊢ n`, the Young permutation module `M^μ` equals `Ind_{S_μ}^{S_n} 1` in
`R_k(S_n)` (`main.tex:414`). -/
theorem permutationModule_eq_repRingInd_one (k : Type) [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) :
    TauCeti.SplitK0.of (TauCeti.permutationModuleFDRep (R := k) μ) =
      TauCeti.repRingInd k (TauCeti.youngSubgroup μ) 1 := by
  have hOne : (1 : TauCeti.repRing k (TauCeti.youngSubgroup μ)) =
      TauCeti.SplitK0.of (FDRep.of (Representation.trivial k (TauCeti.youngSubgroup μ) k)) := by
    apply TauCeti.repRingCharacter_injective
    funext h
    rw [map_one, Pi.one_apply, TauCeti.repRingCharacter_of, FDRep.character_of_trivial]
  rw [hOne, TauCeti.repRingInd_of]
  apply TauCeti.repRingCharacter_injective
  funext σ
  rw [TauCeti.repRingCharacter_of, TauCeti.repRingCharacter_of, TauCeti.char_permutationModuleFDRep,
    ← FDRep.character_forget₂_obj,
    Representation.char_iso (TauCeti.indFDRepForgetEquiv
      (FDRep.of (Representation.trivial k (TauCeti.youngSubgroup μ) k)))]
  exact (TauCeti.char_ind_trivial k (TauCeti.youngSubgroup μ) σ).symm

/-- For every partition `μ ≠ (n)`, the Young permutation module `M^μ` vanishes in `Q_k(S_n)`
(`main.tex:414-415`). -/
theorem nonInducedMk_permutationModule_eq_zero (k : Type) [Field k] [CharZero k] {n : ℕ}
    {μ : n.Partition} (hμ : μ ≠ Nat.Partition.indiscrete n) :
    nonInducedMk k (Equiv.Perm (Fin n))
      (TauCeti.SplitK0.of (TauCeti.permutationModuleFDRep (R := k) μ)) = 0 := by
  rw [permutationModule_eq_repRingInd_one]
  exact nonInducedMk_repRingInd_eq_zero k (youngSubgroup_ne_top_of_ne_indiscrete hμ) 1

/-- Young's rule in `R_k(S_n)` (`main.tex:416`): `[M^λ] = ∑_{μ ⊢ n} K_{μ,λ} • [S^μ]`. -/
theorem permutationModule_eq_sum_kostkaNumber_smul_specht (k : Type) [Field k] [CharZero k]
    {n : ℕ} (lam : n.Partition) :
    TauCeti.SplitK0.of (TauCeti.permutationModuleFDRep (R := k) lam) =
      ∑ μ : n.Partition, TauCeti.kostkaNumber μ lam • TauCeti.SplitK0.of (spechtFDRep k μ) := by
  apply TauCeti.repRingCharacter_injective
  funext σ
  rw [TauCeti.repRingCharacter_of, TauCeti.char_permutationModuleFDRep, map_sum, Finset.sum_apply]
  have hRat := TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar lam σ
  rw [TauCeti.char_permutationModule] at hRat
  have hCast := congrArg (algebraMap ℚ k) hRat
  simp only [map_natCast, map_sum, map_mul, map_intCast] at hCast
  rw [hCast]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_nsmul, Pi.smul_apply, TauCeti.repRingCharacter_of, character_spechtFDRep, nsmul_eq_mul]

/-- The decomposition `Ind_{S_{n-1}}^{S_n} 1 = 1 ⊕ S^{(n-1, 1)}` gives `[1] + [S^{(m+1, 1)}] = 0`
in `Q_k(S_{m+2})` (`main.tex:423-425`). -/
theorem nonInducedMk_one_add_specht_singletonSecondRow_eq_zero (k : Type) [Field k] [CharZero k]
    (m : ℕ) :
    (1 : nonInducedRepRing k (Equiv.Perm (Fin (m + 2)))) +
      nonInducedMk k (Equiv.Perm (Fin (m + 2)))
        (TauCeti.SplitK0.of (spechtFDRep k (TauCeti.Nat.Partition.singletonSecondRow m))) = 0 := by
  have hDecomp :
      TauCeti.SplitK0.of
          (TauCeti.permutationModuleFDRep (R := k) (TauCeti.Nat.Partition.singletonSecondRow m)) =
        1 + TauCeti.SplitK0.of (spechtFDRep k (TauCeti.Nat.Partition.singletonSecondRow m)) := by
    apply TauCeti.repRingCharacter_injective
    funext σ
    rw [TauCeti.repRingCharacter_of, TauCeti.char_permutationModuleFDRep, map_add, map_one,
      Pi.add_apply, Pi.one_apply, TauCeti.repRingCharacter_of, character_spechtFDRep]
    have hRat :=
      TauCeti.char_permutationModule_singletonSecondRow_eq_one_add_char_standardRepresentation m σ
    rw [TauCeti.char_permutationModule,
      Representation.char_iso (TauCeti.standardRepresentationEquivSpechtModuleSingletonSecondRow m),
      FDRep.character_ρ, ← TauCeti.spechtChar_cast] at hRat
    have hCast := congrArg (algebraMap ℚ k) hRat
    simpa only [map_natCast, map_add, map_one, map_intCast] using hCast
  have hNeInd :
      TauCeti.Nat.Partition.singletonSecondRow m ≠ Nat.Partition.indiscrete (m + 2) := by
    intro hEq
    have hFin := congrArg (fun μ => Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ)) hEq
    rw [TauCeti.finrank_spechtModule_singletonSecondRow,
      TauCeti.finrank_spechtModule_indiscrete] at hFin
    by_cases hm0 : m = 0
    · subst hm0
      have hSort := congrArg (fun μ : (2 : ℕ).Partition => μ.parts.sort (· ≥ ·)) hEq
      rw [TauCeti.Nat.Partition.sort_parts_singletonSecondRow] at hSort
      have hInd2 : (Nat.Partition.indiscrete 2).parts = {2} :=
        Nat.Partition.indiscrete_parts (by decide)
      rw [hInd2] at hSort
      simp at hSort
    · omega
  have hZero := nonInducedMk_permutationModule_eq_zero k hNeInd
  rwa [hDecomp, map_add, map_one] at hZero

end SymmetricGroups

section DihedralGroups

/-- For `n ≥ 3`, the center of `DihedralGroup n` consists of rotations `r i` with `2 * i = 0`, so
its order divides `2` (`main.tex:440`). -/
theorem center_dihedral_card_dvd_two {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (Subgroup.center (DihedralGroup n)) ∣ 2 := by
  let : NeZero n := ⟨by omega⟩
  have hMemIff : ∀ g : DihedralGroup n,
      g ∈ Subgroup.center (DihedralGroup n) ↔ ∃ i : ZMod n, 2 * i = 0 ∧ g = DihedralGroup.r i := by
    intro g
    cases g with
    | r i =>
      constructor
      · intro hg
        refine ⟨i, ?_, rfl⟩
        have hComm := Subgroup.mem_center_iff.mp hg (DihedralGroup.sr 0)
        rw [DihedralGroup.sr_mul_r, zero_add, DihedralGroup.r_mul_sr, zero_sub] at hComm
        have hiEq : i = -i := DihedralGroup.sr.inj hComm
        calc 2 * i = i + i := two_mul i
          _ = -i + i := by rw [← hiEq]
          _ = 0 := neg_add_cancel i
      · rintro ⟨_, h2i, hEq⟩
        have hji : i = _ := DihedralGroup.r.inj hEq
        subst hji
        have hNeg : -i = i := by
          have hi2 : i + i = 0 := (two_mul i).symm.trans h2i
          exact neg_eq_iff_add_eq_zero.mpr hi2
        rw [Subgroup.mem_center_iff]
        rintro (j | j)
        · rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
        · rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, sub_eq_add_neg, hNeg]
    | sr i =>
      constructor
      · intro hg
        exfalso
        have hComm := Subgroup.mem_center_iff.mp hg (DihedralGroup.r 1)
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hComm
        have hSubEq : i - 1 = i + 1 := DihedralGroup.sr.inj hComm
        have hTwo0 : (2 : ZMod n) = 0 := by
          calc (2 : ZMod n) = (i + 1) - (i - 1) := by ring
            _ = (i - 1) - (i - 1) := by rw [hSubEq]
            _ = 0 := sub_self _
        have hnDvd2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp hTwo0
        have hnLe2 : n ≤ 2 := Nat.le_of_dvd (by decide) hnDvd2
        omega
      · rintro ⟨j, _, hEq⟩
        simp at hEq
  by_cases hEven : 2 ∣ n
  · rcases hEven with ⟨m, hm⟩
    have hmPos : 0 < m := by omega
    have hCenterCard : Nat.card (Subgroup.center (DihedralGroup n)) = 2 := by
      let rHalf : DihedralGroup n := DihedralGroup.r (m : ZMod n)
      have h2m : 2 * (m : ZMod n) = 0 := by
        have hCast : ((2 * m : ℕ) : ZMod n) = 0 := by
          rw [← hm, ZMod.natCast_self]
        simpa [Nat.cast_mul] using hCast
      have hrHalfNe1 : rHalf ≠ 1 := by
        intro h1
        have hm0 : (m : ZMod n) = 0 := DihedralGroup.r.inj h1
        have hnDvdM : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp hm0
        have hnLeM : n ≤ m := Nat.le_of_dvd hmPos hnDvdM
        omega
      have hTwoElems : ∀ z : Subgroup.center (DihedralGroup n),
          (z : DihedralGroup n) = 1 ∨ (z : DihedralGroup n) = rHalf := by
        rintro ⟨g, hg⟩
        obtain ⟨i, h2i, rfl⟩ := (hMemIff g).mp hg
        change DihedralGroup.r i = 1 ∨ DihedralGroup.r i = rHalf
        let iv : ℕ := i.val
        have hCast0 : ((2 * iv : ℕ) : ZMod n) = 0 := by
          simpa [iv, Nat.cast_mul] using h2i
        have hnDvd : n ∣ 2 * iv := (ZMod.natCast_eq_zero_iff _ _).mp hCast0
        rw [hm] at hnDvd
        have hmDvd : m ∣ iv := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hnDvd
        rcases hmDvd with ⟨c, hc⟩
        have hcLt2 : c < 2 := by
          have hiLt : iv < 2 * m := hm ▸ i.val_lt
          rw [hc] at hiLt
          exact (Nat.mul_lt_mul_left hmPos).mp (by linarith)
        interval_cases c
        · left
          rw [mul_zero] at hc
          have hi0 : i = 0 := by
            rw [← ZMod.natCast_zmod_val i]
            change ((iv : ℕ) : ZMod n) = 0
            rw [hc, Nat.cast_zero]
          rw [hi0, DihedralGroup.one_def]
        · right
          rw [mul_one] at hc
          have hiM : i = (m : ZMod n) := by
            rw [← ZMod.natCast_zmod_val i]
            change ((iv : ℕ) : ZMod n) = (m : ZMod n)
            rw [hc]
          rw [hiM]
      let toBool : Subgroup.center (DihedralGroup n) ≃ Bool :=
        { toFun := fun z => decide ((z : DihedralGroup n) = rHalf)
          invFun := fun b =>
            if b then ⟨rHalf, (hMemIff rHalf).mpr ⟨m, h2m, rfl⟩⟩ else 1
          left_inv := fun z => by
            rcases hTwoElems z with hz1 | hzr
            · apply Subtype.ext
              simp [hz1, hrHalfNe1.symm]
            · apply Subtype.ext
              simp [hzr]
          right_inv := fun b => by
            cases b <;> simp [hrHalfNe1.symm] }
      exact (Nat.card_congr toBool).trans (by simp)
    rw [hCenterCard]
  · have hSub : Subsingleton (Subgroup.center (DihedralGroup n)) := by
      refine ⟨fun a b => ?_⟩
      have h1 : ∀ z : Subgroup.center (DihedralGroup n), z = 1 := by
        rintro ⟨g, hg⟩
        obtain ⟨i, h2i, rfl⟩ := (hMemIff g).mp hg
        have hCop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr hEven
        have hCast0 : ((2 * i.val : ℕ) : ZMod n) = 0 := by
          simpa [Nat.cast_mul] using h2i
        have hnDvd2i : n ∣ 2 * i.val := (ZMod.natCast_eq_zero_iff _ _).mp hCast0
        have hnDvdI : n ∣ i.val := hCop.symm.dvd_of_dvd_mul_left hnDvd2i
        have hiVal0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hnDvdI i.val_lt
        have hi0 : i = 0 := by
          rw [← ZMod.natCast_zmod_val i, hiVal0, Nat.cast_zero]
        apply Subtype.ext
        change DihedralGroup.r i = 1
        rw [hi0, DihedralGroup.one_def]
      rw [h1 a, h1 b]
    rw [Nat.card_unique]
    exact one_dvd 2

/-- When `n ≥ 3` is odd, `Z(D_{2n}) = ⊥` (`main.tex:440`). -/
theorem center_dihedral_eq_bot_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    Subgroup.center (DihedralGroup n) = ⊥ := by
  let : NeZero n := ⟨by omega⟩
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  cases g with
  | r i =>
    have hComm := Subgroup.mem_center_iff.mp hg (DihedralGroup.sr 0)
    rw [DihedralGroup.sr_mul_r, zero_add, DihedralGroup.r_mul_sr, zero_sub] at hComm
    have hiEq : i = -i := DihedralGroup.sr.inj hComm
    have h2i : ((2 * i.val : ℕ) : ZMod n) = 0 := by
      have h : 2 * i = 0 := by
        calc 2 * i = i + i := two_mul i
          _ = -i + i := by rw [← hiEq]
          _ = 0 := neg_add_cancel i
      simpa [Nat.cast_mul] using h
    have hNotEven : ¬ 2 ∣ n := by
      rcases hOdd with ⟨k, rfl⟩
      omega
    have hCop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr hNotEven
    have hnDvd : n ∣ i.val :=
      hCop.symm.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff _ _).mp h2i)
    have hiVal0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hnDvd i.val_lt
    have hi0 : i = 0 := by
      rw [← ZMod.natCast_zmod_val i, hiVal0, Nat.cast_zero]
    rw [hi0, DihedralGroup.one_def]
  | sr i =>
    have hComm := Subgroup.mem_center_iff.mp hg (DihedralGroup.r 1)
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hComm
    have hSubEq : i - 1 = i + 1 := DihedralGroup.sr.inj hComm
    have hTwo0 : (2 : ZMod n) = 0 := by
      calc (2 : ZMod n) = (i + 1) - (i - 1) := by ring
        _ = (i - 1) - (i - 1) := by rw [hSubEq]
        _ = 0 := sub_self _
    have hnLe2 : n ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp hTwo0)
    omega

private theorem exists_odd_prime_dvd_of_not_pow_two :
    ∀ m : ℕ, 2 ≤ m → (¬ ∃ a : ℕ, m = 2 ^ a) → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm2 hNotPow
    by_cases hEven : 2 ∣ m
    · rcases hEven with ⟨d, rfl⟩
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 0 ∨ d = 1 := by omega
        rcases hd1 with rfl | rfl
        · omega
        · exact hNotPow ⟨1, rfl⟩
      have hdNotPow : ¬ ∃ a : ℕ, d = 2 ^ a := by
        rintro ⟨a, rfl⟩
        exact hNotPow ⟨a + 1, by rw [pow_succ']⟩
      obtain ⟨q, hq, hq2, hqd⟩ := ih d (by omega) hd2 hdNotPow
      exact ⟨q, hq, hq2, dvd_mul_of_dvd_right hqd 2⟩
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hqNe2 : q ≠ 2 := fun hEq => hEven (hEq ▸ hqm)
      exact ⟨q, hq, hqNe2, hqm⟩

/-- For `n ≥ 2` not a power of `2`, `DihedralGroup n` is not an elementary group
(`main.tex:441-443`). -/
theorem not_isElementaryGroup_dihedral_of_not_pow_two {n : ℕ} (hn : 2 ≤ n)
    (hNotPow2 : ¬ ∃ a : ℕ, n = 2 ^ a) :
    ¬ IsElementaryGroup (DihedralGroup n) := by
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hnEq2 : n = 2 := by omega
    exact hNotPow2 ⟨1, by rw [hnEq2, pow_one]⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨q, hq, hqNe2, hqn⟩ := exists_odd_prime_dvd_of_not_pow_two n hn hNotPow2
  intro hElem
  obtain ⟨p, P, C, _, _, _, _, hp, hP, hCCyc, hndvd, ⟨e⟩⟩ :=
    (isElementaryGroup_iff_exists_mulEquiv_prod (DihedralGroup n)).mp hElem
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup C := IsCyclic.commGroup
  have hCardEq : Nat.card P * Nat.card C = 2 * n := by
    rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have hCenterInl : ∀ z : Subgroup.center P,
      e.symm (z.1, 1) ∈ Subgroup.center (DihedralGroup n) := by
    intro z
    rw [Subgroup.mem_center_iff]
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    ext
    · exact Subgroup.mem_center_iff.mp z.2 (e g).1
    · simp
  have hCenterInr : ∀ c : C, e.symm (1, c) ∈ Subgroup.center (DihedralGroup n) := by
    intro c
    rw [Subgroup.mem_center_iff]
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    ext
    · simp
    · simp [mul_comm]
  let inrCenter : C →* Subgroup.center (DihedralGroup n) :=
    { toFun := fun c => ⟨e.symm (1, c), hCenterInr c⟩
      map_one' := Subtype.ext (map_one e.symm)
      map_mul' := fun a b => Subtype.ext (by
        change e.symm (1, a * b) = e.symm (1, a) * e.symm (1, b)
        rw [← map_mul]
        congr 1
        ext <;> simp) }
  have hInrInj : Function.Injective inrCenter := fun a b hab => by
    have h1 := e.symm.injective (congrArg Subtype.val hab)
    exact congrArg Prod.snd h1
  let cSub : Subgroup (Subgroup.center (DihedralGroup n)) := inrCenter.range
  have hCardCDvdCenter : Nat.card C ∣ Nat.card (Subgroup.center (DihedralGroup n)) := by
    have hEqC : Nat.card C = Nat.card cSub :=
      Nat.card_congr (MonoidHom.ofInjective hInrInj).toEquiv
    rw [hEqC]
    exact Subgroup.card_subgroup_dvd_card cSub
  have hCardCDvd2 : Nat.card C ∣ 2 :=
    dvd_trans hCardCDvdCenter (center_dihedral_card_dvd_two hn3)
  have hPCenterCardDvd2 : Nat.card (Subgroup.center P) ∣ 2 := by
    let inlCenter : Subgroup.center P →* Subgroup.center (DihedralGroup n) :=
      { toFun := fun z => ⟨e.symm (z.1, 1), hCenterInl z⟩
        map_one' := Subtype.ext (map_one e.symm)
        map_mul' := fun a b => Subtype.ext (by
          change e.symm (a.1 * b.1, 1) = e.symm (a.1, 1) * e.symm (b.1, 1)
          rw [← map_mul]
          congr 1
          ext <;> simp) }
    have hInlInj : Function.Injective inlCenter := fun a b hab => by
      have h1 := e.symm.injective (congrArg Subtype.val hab)
      exact Subtype.ext (congrArg Prod.fst h1)
    have hEqZP : Nat.card (Subgroup.center P) = Nat.card inlCenter.range :=
      Nat.card_congr (MonoidHom.ofInjective hInlInj).toEquiv
    rw [hEqZP]
    exact dvd_trans (Subgroup.card_subgroup_dvd_card inlCenter.range)
      (center_dihedral_card_dvd_two hn3)
  have hC1or2 : Nat.card C = 1 ∨ Nat.card C = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp hCardCDvd2
  obtain ⟨m, hmP⟩ := IsPGroup.iff_card.mp hP
  rcases hC1or2 with hC1 | hC2
  · rw [hC1, mul_one, hmP] at hCardEq
    have h2Dvd : 2 ∣ p ^ m := hCardEq ▸ dvd_mul_right 2 n
    have hqDvd : q ∣ p ^ m := hCardEq ▸ dvd_mul_of_dvd_right hqn 2
    have hp2 : p = 2 :=
      (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2Dvd)
    have hpq : p = q :=
      (hp.dvd_iff_eq hq.ne_one).mp (Nat.Prime.dvd_of_dvd_pow hq hqDvd)
    exact hqNe2 (hpq.symm.trans hp2)
  · have hpNe2 : p ≠ 2 := fun hp2 => hndvd (by rw [hp2, hC2])
    have hqDvd2P : q ∣ Nat.card P * 2 := by
      rw [← hC2, hCardEq]
      exact dvd_mul_of_dvd_right hqn 2
    have hqCop2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hd =>
      hqNe2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
    have hqDvdP : q ∣ Nat.card P := hqCop2.dvd_of_dvd_mul_right hqDvd2P
    have hCardPGt1 : 1 < Nat.card P :=
      lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd Nat.card_pos hqDvdP)
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hCardPGt1
    have : Group.IsNilpotent P := hP.isNilpotent
    have hZPNeBot : Subgroup.center P ≠ ⊥ := Group.IsNilpotent.center_ne_bot P
    have hPGt1ZP : 1 < Nat.card (Subgroup.center P) := by
      by_contra hle
      have hSubZP : Subsingleton (Subgroup.center P) :=
        Finite.card_le_one_iff_subsingleton.mp (not_lt.mp hle)
      apply hZPNeBot
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_bot]
      exact congrArg Subtype.val (hSubZP.elim ⟨z, hz⟩ 1)
    have hPZP : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
    obtain ⟨kZ, hkZ⟩ := IsPGroup.iff_card.mp hPZP
    have hkZPos : 1 ≤ kZ := by
      by_contra hk0
      have hkZero : kZ = 0 := by omega
      rw [hkZero, pow_zero] at hkZ
      omega
    have hpDvdZP : p ∣ Nat.card (Subgroup.center P) := by
      rw [hkZ]
      exact dvd_pow_self p (by omega)
    have hpDvd2 : p ∣ 2 := dvd_trans hpDvdZP hPCenterCardDvd2
    exact hpNe2 ((Nat.dvd_prime Nat.prime_two).mp hpDvd2 |>.resolve_left hp.ne_one)

/-- For `a ≥ 1`, the abelianization of `DihedralGroup (2 ^ a)` is isomorphic to `C_2 × C_2`
(`main.tex:444`). -/
noncomputable def dihedralAbelianizationPowTwoEquiv {a : ℕ} (ha : 1 ≤ a) :
    Group.Abelianization (DihedralGroup (2 ^ a)) ≃* (Fin 2 → Multiplicative (ZMod 2)) := by
  have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  let mod2 : ZMod (2 ^ a) →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
  let homFun : DihedralGroup (2 ^ a) → (Fin 2 → Multiplicative (ZMod 2))
    | DihedralGroup.r i =>
        fun j => if j = 0 then 1 else Multiplicative.ofAdd (mod2 i)
    | DihedralGroup.sr i =>
        fun j => if j = 0 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (mod2 i)
  have hNegZMod2 : ∀ x : ZMod 2, -x = x := by decide
  let hom : DihedralGroup (2 ^ a) →* (Fin 2 → Multiplicative (ZMod 2)) :=
    { toFun := homFun
      map_one' := by
        rw [← DihedralGroup.r_zero]
        dsimp only [homFun]
        funext j
        split_ifs
        · rfl
        · rw [map_zero, ofAdd_zero]
          rfl
      map_mul' := fun x y => by
        cases x with
        | r i =>
          cases y with
          | r k =>
            rw [DihedralGroup.r_mul_r]
            dsimp only [homFun]
            funext j
            rw [Pi.mul_apply]
            split_ifs
            · simp
            · rw [← ofAdd_add, map_add]
          | sr k =>
            rw [DihedralGroup.r_mul_sr]
            dsimp only [homFun]
            funext j
            rw [Pi.mul_apply]
            split_ifs
            · simp
            · rw [← ofAdd_add, map_sub, sub_eq_add_neg, hNegZMod2, add_comm]
        | sr i =>
          cases y with
          | r k =>
            rw [DihedralGroup.sr_mul_r]
            dsimp only [homFun]
            funext j
            rw [Pi.mul_apply]
            split_ifs
            · simp
            · rw [← ofAdd_add, map_add]
          | sr k =>
            rw [DihedralGroup.sr_mul_sr]
            dsimp only [homFun]
            funext j
            rw [Pi.mul_apply]
            split_ifs
            · rw [← ofAdd_add]
              decide
            · rw [← ofAdd_add, map_sub, sub_eq_add_neg, hNegZMod2, add_comm] }
  let abHom : Group.Abelianization (DihedralGroup (2 ^ a)) →*
      (Fin 2 → Multiplicative (ZMod 2)) :=
    Group.Abelianization.lift hom
  have hSurj : Function.Surjective abHom := by
    intro f
    have hCases : ∀ x : Multiplicative (ZMod 2),
        x = 1 ∨ x = Multiplicative.ofAdd 1 := by
      intro x
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd x) with hz0 | hz1
      · left
        exact Multiplicative.toAdd.injective hz0
      · right
        exact Multiplicative.toAdd.injective hz1
    rcases hCases (f 0) with h00 | h01 <;> rcases hCases (f 1) with h10 | h11
    · refine ⟨Group.Abelianization.of (DihedralGroup.r 0), ?_⟩
      rw [Group.Abelianization.lift_apply_of]
      change homFun (DihedralGroup.r 0) = f
      dsimp only [homFun]
      funext j
      fin_cases j
      · exact h00.symm
      · change Multiplicative.ofAdd (mod2 0) = f 1
        rw [map_zero, ofAdd_zero]
        exact h10.symm
    · refine ⟨Group.Abelianization.of (DihedralGroup.r 1), ?_⟩
      rw [Group.Abelianization.lift_apply_of]
      change homFun (DihedralGroup.r 1) = f
      dsimp only [homFun]
      funext j
      fin_cases j
      · exact h00.symm
      · change Multiplicative.ofAdd (mod2 1) = f 1
        rw [map_one]
        exact h11.symm
    · refine ⟨Group.Abelianization.of (DihedralGroup.sr 0), ?_⟩
      rw [Group.Abelianization.lift_apply_of]
      change homFun (DihedralGroup.sr 0) = f
      dsimp only [homFun]
      funext j
      fin_cases j
      · exact h01.symm
      · change Multiplicative.ofAdd (mod2 0) = f 1
        rw [map_zero, ofAdd_zero]
        exact h10.symm
    · refine ⟨Group.Abelianization.of (DihedralGroup.sr 1), ?_⟩
      rw [Group.Abelianization.lift_apply_of]
      change homFun (DihedralGroup.sr 1) = f
      dsimp only [homFun]
      funext j
      fin_cases j
      · exact h01.symm
      · change Multiplicative.ofAdd (mod2 1) = f 1
        rw [map_one]
        exact h11.symm
  have hInj : Function.Injective abHom := by
    rw [injective_iff_map_eq_one]
    intro z hz
    induction z using QuotientGroup.induction_on with
    | _ g =>
      change abHom (Group.Abelianization.of g) = 1 at hz
      change Group.Abelianization.of g = 1
      rw [Group.Abelianization.lift_apply_of] at hz
      cases g with
      | sr i =>
        have h0 := congrFun hz 0
        change (if (0 : Fin 2) = 0 then Multiplicative.ofAdd (1 : ZMod 2)
          else Multiplicative.ofAdd (mod2 i)) = 1 at h0
        simp only [↓reduceIte] at h0
        have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h0
        exact absurd h10 (by decide)
      | r i =>
        have h1 := congrFun hz 1
        change (if (1 : Fin 2) = 0 then 1 else Multiplicative.ofAdd (mod2 i)) = 1 at h1
        have h1Ne0 : (1 : Fin 2) ≠ 0 := by decide
        simp only [h1Ne0, ↓reduceIte] at h1
        have hMod0 : mod2 i = 0 := congrArg Multiplicative.toAdd h1
        have hVal0 : ((i.val : ℕ) : ZMod 2) = 0 := by
          have hEqI : ((i.val : ℕ) : ZMod (2 ^ a)) = i := ZMod.natCast_zmod_val i
          rw [← map_natCast mod2 i.val, hEqI]
          exact hMod0
        obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff i.val 2).mp hVal0
        have hi2c : i = 2 * (c : ZMod (2 ^ a)) := by
          rw [← ZMod.natCast_zmod_val i, hc, Nat.cast_mul, Nat.cast_ofNat]
        let s0 : DihedralGroup (2 ^ a) := DihedralGroup.sr 0
        let sc : DihedralGroup (2 ^ a) := DihedralGroup.sr (c : ZMod (2 ^ a))
        have hCommElem : DihedralGroup.r (2 * (c : ZMod (2 ^ a))) = s0 * sc * s0 * sc := by
          dsimp only [s0, sc]
          rw [DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_mul_sr, zero_sub,
            DihedralGroup.sr_mul_sr, sub_neg_eq_add, ← two_mul]
        have hs0Sq : s0 * s0 = 1 := by simp [s0]
        have hscSq : sc * sc = 1 := by simp [sc]
        rw [hi2c, hCommElem, map_mul, map_mul, map_mul,
          mul_assoc (Group.Abelianization.of s0 * Group.Abelianization.of sc), mul_mul_mul_comm,
          ← map_mul, ← map_mul, hs0Sq, hscSq, map_one, one_mul]
  exact MulEquiv.ofBijective abHom ⟨hInj, hSurj⟩

/-- Every two-dimensional representation `Ind_{C_n}^{D_{2n}} ψ` induced from the rotation subgroup
vanishes in `Q_k(D_{2n})` (`main.tex:471`). -/
theorem nonInducedMk_indFDRep_dihedralRotations_eq_zero (k : Type) [Field k] {n : ℕ} [NeZero n]
    (ψ : TauCeti.dihedralRotations n →* kˣ) :
    nonInducedMk k (DihedralGroup n)
      (TauCeti.SplitK0.of (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ))) = 0 := by
  have hProper : TauCeti.dihedralRotations n ≠ ⊤ := fun hTop =>
    TauCeti.sr_notMem_dihedralRotations (0 : ZMod n) (hTop ▸ Subgroup.mem_top _)
  rw [← TauCeti.repRingInd_of]
  exact nonInducedMk_repRingInd_eq_zero k hProper _

theorem isPGroup_two_dihedral_pow_two (a : ℕ) :
    IsPGroup 2 (DihedralGroup (2 ^ a)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : NeZero (2 ^ a) := ⟨(pow_pos (by decide) a).ne'⟩
  refine IsPGroup.iff_card.mpr ⟨a + 1, ?_⟩
  rw [DihedralGroup.nat_card, pow_succ']

/-- The mod-`2` dimension ring homomorphism `θ̄ : Q_k(D_{2 · 2^a}) →+* ZMod 2` of Section 4.2
(`main.tex:506-515`). -/
noncomputable def nonInducedModTwoDimHom (k : Type) [Field k] [CharZero k] (a : ℕ) :
    nonInducedRepRing k (DihedralGroup (2 ^ a)) →+* ZMod 2 :=
  let : NeZero (2 ^ a) := ⟨(pow_pos (by decide) a).ne'⟩
  nonInducedModPDimHom k Nat.prime_two (isPGroup_two_dihedral_pow_two a)

private theorem mem_idealOfVars_of_coeff_zero {f : MvPolynomial (Fin 2) (ZMod 2)}
    (h0 : f.coeff 0 = 0) :
    f ∈ MvPolynomial.idealOfVars (Fin 2) (ZMod 2) := by
  have hId := (scaledVarsPowIdeal_ones (ZMod 2) 2 1).symm.trans
    (scaledVarsPowIdeal_eq_span_monomial (ZMod 2) (b := fun _ : Fin 2 => 1)
      (fun _ => Nat.zero_lt_one) 1)
  rw [pow_one] at hId
  rw [hId, f.as_sum]
  refine Ideal.sum_mem _ fun s hs => ?_
  have hsNe0 : s ≠ 0 := by
    intro hEq
    subst hEq
    exact (MvPolynomial.mem_support_iff.mp hs) h0
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra hall
    apply hsNe0
    ext j
    exact not_ne_iff.mp fun hj => hall ⟨j, hj⟩
  have hGe1 : 1 ≤ ∑ j : Fin 2, s j / 1 := by
    have hPos : 1 ≤ s i / 1 := by omega
    exact hPos.trans
      (Finset.single_le_sum (f := fun j : Fin 2 => s j / 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have hMul : MvPolynomial.monomial s (f.coeff s) =
      MvPolynomial.C (f.coeff s) * MvPolynomial.monomial s 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hMul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hGe1, rfl⟩)

/-- First proof of `Q_k(D_{2 · 2^a}) ≃+* ZMod 2` for `a ≥ 1`, via Corollary 15 and Proposition 8
(`main.tex:444-447`). -/
noncomputable def nonInducedRepRing_dihedral_pow_two_equiv_via_abelianization (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] {a : ℕ} (ha : 1 ≤ a) :
    nonInducedRepRing k (DihedralGroup (2 ^ a)) ≃+* ZMod 2 := by
  let : NeZero (2 ^ a) := ⟨(pow_pos (by decide) a).ne'⟩
  have hP2 : IsPGroup 2 (DihedralGroup (2 ^ a)) := isPGroup_two_dihedral_pow_two a
  let eqvAb : nonInducedRepRing k (DihedralGroup (2 ^ a)) ≃+*
      nonInducedRepRing k (Group.Abelianization (DihedralGroup (2 ^ a))) :=
    nonInducedRepRing_pGroup_equiv_abelianization k Nat.prime_two hP2
  let eC2Sq := dihedralAbelianizationPowTwoEquiv ha
  let _ : Algebra (ZMod 2) (nonInducedRepRing k (Group.Abelianization (DihedralGroup (2 ^ a)))) :=
    zmodAlgebraOfNonCyclicPPrimary k
      (hasNonCyclicPPrimary_of_mulEquiv_elementaryAbelian Nat.prime_two (by decide) eC2Sq)
  let eqvPoly : nonInducedRepRing k (Group.Abelianization (DihedralGroup (2 ^ a))) ≃+*
      (MvPolynomial (Fin 2) (ZMod 2) ⧸ (MvPolynomial.idealOfVars (Fin 2) (ZMod 2)) ^ (2 - 1)) :=
    (nonInducedRepRing_elementaryAbelian_algEquiv k Nat.prime_two (by decide) eC2Sq).toRingEquiv
  let evalZero : MvPolynomial (Fin 2) (ZMod 2) →+* ZMod 2 :=
    (MvPolynomial.aeval (0 : Fin 2 → ZMod 2)).toRingHom
  have hEvalSurj : Function.Surjective evalZero := fun c =>
    ⟨MvPolynomial.C c, by simp [evalZero]⟩
  have hKerEval : RingHom.ker evalZero = (MvPolynomial.idealOfVars (Fin 2) (ZMod 2)) ^ (2 - 1) := by
    change RingHom.ker evalZero = (MvPolynomial.idealOfVars (Fin 2) (ZMod 2)) ^ 1
    rw [pow_one]
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hConst0 : f.coeff 0 = 0 := by
        have hEq : evalZero f = f.coeff 0 := by
          change MvPolynomial.aeval (0 : Fin 2 → ZMod 2) f = f.coeff 0
          rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs0 : s = 0
          · subst hs0
            simp
          · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
              by_contra hall
              apply hs0
              ext j
              exact not_ne_iff.mp fun hj => hall ⟨j, hj⟩
            simp only [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial, hs0, ↓reduceIte]
            rw [Finsupp.prod]
            have hiMem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
            rw [Finset.prod_eq_zero hiMem (by simp [hi]), mul_zero]
        exact hEq.symm.trans hf
      exact mem_idealOfVars_of_coeff_zero hConst0
    · rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [evalZero]
  let eqvZMod2 : (MvPolynomial (Fin 2) (ZMod 2) ⧸
      (MvPolynomial.idealOfVars (Fin 2) (ZMod 2)) ^ (2 - 1)) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hKerEval.symm).trans (RingHom.quotientKerEquivOfSurjective hEvalSurj)
  exact (eqvAb.trans eqvPoly).trans eqvZMod2

/-- Second proof of `Q_k(D_{2 · 2^a}) ≃+* ZMod 2` for `a ≥ 1`: the explicit mod-`2` dimension
homomorphism `θ̄ = nonInducedModTwoDimHom` (`main.tex:506-515`) is itself bijective and hence a ring
isomorphism. -/
noncomputable def nonInducedModTwoDimEquiv (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {a : ℕ} (ha : 1 ≤ a) :
    nonInducedRepRing k (DihedralGroup (2 ^ a)) ≃+* ZMod 2 := by
  let : NeZero (2 ^ a) := ⟨(pow_pos (by decide) a).ne'⟩
  let θ := nonInducedModTwoDimHom k a
  have hSub : Subsingleton (ZMod 2 ≃+* ZMod 2) := by
    refine ⟨fun e₁ e₂ => RingEquiv.ext fun x => ?_⟩
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
    · rw [map_zero, map_zero]
    · rw [map_one, map_one]
  let eqv1 := nonInducedRepRing_dihedral_pow_two_equiv_via_abelianization k ha
  have hCompEq : θ.comp eqv1.symm.toRingHom = RingHom.id (ZMod 2) := by
    ext x
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
    · simp
    · simp
  have hBij : Function.Bijective θ := by
    refine ⟨fun x y hxy => ?_, fun c => ⟨eqv1.symm c, congrFun (congrArg DFunLike.coe hCompEq) c⟩⟩
    have hx : eqv1.symm (θ x) = x := by
      obtain ⟨c, rfl⟩ := eqv1.symm.surjective x
      have hc := congrFun (congrArg DFunLike.coe hCompEq) c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.id_apply] at hc
      rw [hc]
    have hy : eqv1.symm (θ y) = y := by
      obtain ⟨c, rfl⟩ := eqv1.symm.surjective y
      have hc := congrFun (congrArg DFunLike.coe hCompEq) c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.id_apply] at hc
      rw [hc]
    rw [← hx, ← hy, hxy]
  exact RingEquiv.ofBijective θ hBij

/-- **Theorem 18, power-of-`2` case (`main.tex:450-453`, universe-polymorphic form)**: Let
`G ≃* DihedralGroup n` with `n ≥ 2` and `n = 2 ^ a`. Then `Q_k(G) ≃+* ZMod 2`. -/
theorem nonInducedRepRing_of_mulEquiv_dihedral_pow_two (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {G : Type u} [Group G] [Finite G] (hn : 2 ≤ n)
    (hPow2 : ∃ a : ℕ, n = 2 ^ a) (eG : G ≃* DihedralGroup n) :
    Nonempty (nonInducedRepRing k G ≃+* ZMod 2) := by
  obtain ⟨a, rfl⟩ := hPow2
  have ha : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0, pow_zero] at hn
    omega
  have hP2G : IsPGroup 2 G :=
    (isPGroup_two_dihedral_pow_two a).of_surjective eG.symm eG.symm.surjective
  let eqvAbG : nonInducedRepRing k G ≃+* nonInducedRepRing k (Group.Abelianization G) :=
    nonInducedRepRing_pGroup_equiv_abelianization k Nat.prime_two hP2G
  let eAb : Group.Abelianization G ≃* (Fin 2 → Multiplicative (ZMod 2)) :=
    eG.abelianizationCongr.trans (dihedralAbelianizationPowTwoEquiv ha)
  have hPAb : IsPGroup 2 (Group.Abelianization G) := isPGroup_abelianization hP2G
  have hNonCycAb : ¬ IsCyclic (Group.Abelianization G) := by
    intro hCyc
    have hCycC2Sq : IsCyclic (Fin 2 → Multiplicative (ZMod 2)) :=
      isCyclic_of_surjective eAb eAb.surjective
    obtain ⟨g, hg⟩ := hCycC2Sq.exists_zpow_surjective
    have hgPow2 : g ^ (2 : ℤ) = 1 := by
      funext i
      apply Multiplicative.toAdd.injective
      have h : ∀ z : ZMod 2, 2 • z = 0 := by decide
      simpa [toAdd_zpow] using h (Multiplicative.toAdd (g i))
    have hCardLe2 : Fintype.card (Fin 2 → Multiplicative (ZMod 2)) ≤ 2 := by
      let f : ZMod 2 → (Fin 2 → Multiplicative (ZMod 2)) := fun c => g ^ (c.val : ℤ)
      have hfSurj : Function.Surjective f := by
        intro y
        obtain ⟨m, rfl⟩ := hg y
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · refine ⟨0, ?_⟩
          have h2r : r + r = 2 * r := (two_mul r).symm
          simp only [f, ZMod.val_zero, Nat.cast_zero, zpow_zero, h2r, zpow_mul, hgPow2, one_zpow]
        · refine ⟨1, ?_⟩
          have hVal1 : (1 : ZMod 2).val = 1 := by decide
          simp only [f, hVal1, Nat.cast_one, zpow_one, zpow_add, zpow_mul, hgPow2, one_zpow,
            one_mul]
      exact (Fintype.card_le_of_surjective f hfSurj).trans (by simp)
    have hCardEq4 : Fintype.card (Fin 2 → Multiplicative (ZMod 2)) = 4 := by simp
    omega
  have hTypeAb : HasPPrimaryType 2 (Group.Abelianization G) (fun _ : Fin 2 => 1) := by
    refine ⟨Nat.prime_two, fun _ => Nat.zero_lt_one, ⟨?_⟩⟩
    let e1 : (Fin 2 → Multiplicative (ZMod 2)) ≃* ∀ _ : Fin 2, Multiplicative (ZMod (2 ^ 1)) :=
      MulEquiv.piCongrRight fun _ => multiplicativeZModCongr (pow_one 2).symm
    exact (MulEquiv.subgroupCongr (pPrimaryComponent_eq_top_of_isPGroup hPAb)).trans
      (Subgroup.topEquiv.trans (eAb.trans e1))
  let _ : Algebra (ZMod 2) (nonInducedRepRing k (Group.Abelianization G)) :=
    zmodAlgebraOfNonCyclicPPrimary k
      ⟨Nat.prime_two, by
        rw [pPrimaryComponent_eq_top_of_isPGroup hPAb]
        exact fun hTop =>
          hNonCycAb (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)⟩
  let eqvPoly : nonInducedRepRing k (Group.Abelianization G) ≃+*
      (MvPolynomial (Fin 2) (ZMod 2) ⧸
        scaledVarsPowIdeal (ZMod 2) (fun _ : Fin 2 => 2 ^ (1 - 1)) (2 - 1)) :=
    (nonInducedRepRing_abelianPGroup_algEquiv k hPAb hNonCycAb hTypeAb).toRingEquiv
  let evalZero : MvPolynomial (Fin 2) (ZMod 2) →+* ZMod 2 :=
    (MvPolynomial.aeval (0 : Fin 2 → ZMod 2)).toRingHom
  have hEvalSurj : Function.Surjective evalZero := fun c =>
    ⟨MvPolynomial.C c, by simp [evalZero]⟩
  have hKerEval : RingHom.ker evalZero =
      scaledVarsPowIdeal (ZMod 2) (fun _ : Fin 2 => 2 ^ (1 - 1)) (2 - 1) := by
    rw [scaledVarsPowIdeal_def]
    change RingHom.ker evalZero =
      (Ideal.span (Set.range fun i : Fin 2 => MvPolynomial.X i ^ (1 : ℕ))) ^ 1
    rw [pow_one]
    have hSpanEq : Ideal.span (Set.range fun i : Fin 2 =>
        (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) ^ (1 : ℕ)) =
        MvPolynomial.idealOfVars (Fin 2) (ZMod 2) := by
      simp [MvPolynomial.idealOfVars]
    rw [hSpanEq]
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hConst0 : f.coeff 0 = 0 := by
        have hEq : evalZero f = f.coeff 0 := by
          change MvPolynomial.aeval (0 : Fin 2 → ZMod 2) f = f.coeff 0
          rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs0 : s = 0
          · subst hs0
            simp
          · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
              by_contra hall
              apply hs0
              ext j
              exact not_ne_iff.mp fun hj => hall ⟨j, hj⟩
            simp only [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial, hs0, ↓reduceIte]
            rw [Finsupp.prod]
            have hiMem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
            rw [Finset.prod_eq_zero hiMem (by simp [hi]), mul_zero]
        exact hEq.symm.trans hf
      exact mem_idealOfVars_of_coeff_zero hConst0
    · rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [evalZero]
  let eqvZMod2 : (MvPolynomial (Fin 2) (ZMod 2) ⧸
      scaledVarsPowIdeal (ZMod 2) (fun _ : Fin 2 => 2 ^ (1 - 1)) (2 - 1)) ≃+* ZMod 2 :=
    (Ideal.quotEquivOfEq hKerEval.symm).trans (RingHom.quotientKerEquivOfSurjective hEvalSurj)
  exact ⟨(eqvAbG.trans eqvPoly).trans eqvZMod2⟩

/-- **Theorem 18, non-power-of-`2` case (`main.tex:450-453`, universe-polymorphic form)**: Let
`G ≃* DihedralGroup n` with `n ≥ 2` and `n` not a power of `2`. Then `Q_k(G) = 0`. -/
theorem nonInducedRepRing_of_mulEquiv_dihedral_of_not_pow_two (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} {G : Type u} [Group G] [Finite G] (hn : 2 ≤ n)
    (hNotPow2 : ¬ ∃ a : ℕ, n = 2 ^ a) (eG : G ≃* DihedralGroup n) :
    Subsingleton (nonInducedRepRing k G) :=
  nonInducedRepRing_subsingleton_of_not_isElementaryGroup k fun hElem =>
    not_isElementaryGroup_dihedral_of_not_pow_two hn hNotPow2
      ((mulEquiv_isElementaryGroup eG).mp hElem)

/-- **Theorem 18, power-of-`2` case (`main.tex:450-453`)**: For `n ≥ 2` a power of `2` and an
algebraically closed field `k` of characteristic `0`, `Q_k(DihedralGroup n) ≃+* ZMod 2`. -/
theorem nonInducedRepRing_dihedral_pow_two (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hPow2 : ∃ a : ℕ, n = 2 ^ a) :
    Nonempty (nonInducedRepRing k (DihedralGroup n) ≃+* ZMod 2) :=
  nonInducedRepRing_of_mulEquiv_dihedral_pow_two k hn hPow2 (MulEquiv.refl _)

/-- **Theorem 18, non-power-of-`2` case (`main.tex:450-453`)**: For `n ≥ 2` not a power of `2` and
an algebraically closed field `k` of characteristic `0`, `Q_k(DihedralGroup n) = 0`. -/
theorem nonInducedRepRing_dihedral_of_not_pow_two (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hNotPow2 : ¬ ∃ a : ℕ, n = 2 ^ a) :
    Subsingleton (nonInducedRepRing k (DihedralGroup n)) :=
  nonInducedRepRing_of_mulEquiv_dihedral_of_not_pow_two k hn hNotPow2 (MulEquiv.refl _)

end DihedralGroups

end Papers.arxiv_2610_33086
