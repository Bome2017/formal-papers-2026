module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_08385.ConstituentWords
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cyclic-Rotation Grid Factorization and `Fin` Embedding

Formalization of the cyclic-rotation grid construction and ambient `Fin`-embedding realization
from Sections 1 and 2 of Andrei Smolensky, *Cayley graph diameters for fixed cycle types are
eventually quasipolynomial* (`arXiv:2610.08385`):

1. **Cyclic-rotation grid factorization**: `cyclic_rotation_factorization`, converting a
   constituent word `w` on `Fin V` of target cycle type `r ^ S` whose resource vector decomposes
   into cycle-type profiles `types` into a factorization of length `K * types.length` on
   `Fin (K * V)` with generator cycle types in `types` and product cycle type `r ^ (K * S)`.
2. **Ambient embedding realization**: `exists_factorization_of_cycleType_replicate`, realizing a
   factorization of a permutation of cycle type `r ^ K` on `Fin N` as a factorization of any
   permutation `π` of cycle type `r ^ K` on `Fin n` whenever `N ≤ n`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».cyclic_rotation_factorization`
- `Papers.«arxiv-2610.08385».exists_factorization_of_cycleType_replicate`

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Proof of `\label{lemma:sharp-bound}` part 2 (`L293–L316`) and union extension (`L458–L459`).
  - Ambient-degree realization of bounded-support factorizations (`L405`).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. List Permutation Splitting and Cycle-Length Accounting -/

section ListSplitting

private lemma flatMap_eq_flatten_map {α β : Type*} (l : List α) (g : α → List β) :
    l.flatMap g = (l.map g).flatten := by
  induction l with
  | nil => simp
  | cons a ls ih => simp [List.flatMap_cons, List.flatten_cons, ih]

private lemma perm_map_append {α β : Type*} (f : α → β) {as : List α} {A B : List β}
    (h : (as.map f).Perm (A ++ B)) :
    ∃ as₁ as₂ : List α, (as₁ ++ as₂).Perm as ∧ as₁.map f = A ∧ as₂.map f = B := by
  have h' : Relation.Comp (fun l bs ↦ l = bs.map f) List.Perm (A ++ B) as := by
    rw [List.eq_map_comp_perm f]
    exact h.symm
  obtain ⟨bs, hbs_eq, hbs_perm⟩ := h'
  refine ⟨bs.take A.length, bs.drop A.length, ?_, ?_, ?_⟩
  · simpa [List.take_append_drop] using hbs_perm
  · rw [List.map_take, ← hbs_eq, List.take_left]
  · rw [List.map_drop, ← hbs_eq, List.drop_left]

private lemma perm_map_flatten {α β : Type*} (f : α → β) :
    ∀ {as : List α} {L : List (List β)}, (as.map f).Perm L.flatten →
      ∃ gs : List (List α), gs.flatten.Perm as ∧ gs.map (List.map f) = L
  | as, [], h => by
    have has : as = [] := List.map_eq_nil_iff.mp (List.Perm.eq_nil h)
    exact ⟨[], by simp [has], rfl⟩
  | as, A :: Ls, h => by
    rw [List.flatten_cons] at h
    obtain ⟨as₁, as₂, has, has₁, has₂⟩ := perm_map_append f h
    obtain ⟨gs', hflat, hmap⟩ := perm_map_flatten f (by rw [has₂])
    exact ⟨as₁ :: gs', (hflat.append_left as₁).trans has, by simp [has₁, hmap]⟩

private lemma count_flatten_toList (types : List (Multiset ℕ)) (ℓ : ℕ) :
    ((types.map Multiset.toList).flatten).count ℓ =
      (types.map fun lam ↦ lam.count ℓ).sum := by
  induction types with
  | nil => simp
  | cons lam ts ih =>
    rw [List.map_cons, List.flatten_cons, List.count_append, ← Multiset.coe_count,
      Multiset.coe_toList, ih, List.map_cons, List.sum_cons]

private lemma factor_lengths_perm_flatten {J : Finset ℕ} {V : ℕ}
    (w : ConstituentWord J (Fin V)) (types : List (Multiset ℕ))
    (htypes_J : ∀ lam ∈ types, ∀ ℓ ∈ lam, ℓ ∈ J)
    (hres : ∀ ℓ : J, w.resourceVec ℓ = (types.map fun lam ↦ lam.count ℓ.1).sum) :
    (w.factors.map fun a ↦ #a.support).Perm (types.map Multiset.toList).flatten := by
  rw [List.perm_iff_count]
  intro ℓ
  rw [← w.resource_eq_count ℓ, count_flatten_toList]
  by_cases hℓ : ℓ ∈ J
  · simpa [ConstituentWord.resourceVec_apply] using hres ⟨ℓ, hℓ⟩
  · have hlhs : w.resource ℓ = 0 := by
      rw [w.resource_eq_count, List.count_eq_zero]
      intro hmem
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
      exact hℓ (w.length_mem a ha)
    have hrhs : (types.map fun lam ↦ lam.count ℓ).sum = 0 := by
      have hzero : types.map (fun lam ↦ lam.count ℓ) = types.map (fun _ ↦ 0) :=
        List.map_congr_left fun lam hlam ↦
          Multiset.count_eq_zero.mpr fun hm ↦ hℓ (htypes_J lam hlam ℓ hm)
      rw [hzero, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero]
    rw [hlhs, hrhs]

end ListSplitting

/-! ### 2. Row Lifting, Cyclic Grid Indices, and Product Commutation -/

section GridHelpers

private def rowEquiv {K V : ℕ} (p : Fin K) :
    Fin V ≃ { x : Fin K × Fin V // x.1 = p } where
  toFun v := ⟨(p, v), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.2.symm rfl)

private def liftToRow {K V : ℕ} (p : Fin K) : Perm (Fin V) →* Perm (Fin K × Fin V) :=
  Equiv.Perm.extendDomainHom (rowEquiv p)

private lemma liftToRow_apply {K V : ℕ} (p : Fin K) (a : Perm (Fin V)) :
    liftToRow p a = a.extendDomain (rowEquiv p) :=
  rfl

private lemma disjoint_liftToRow {K V : ℕ} {p q : Fin K} (hpq : p ≠ q)
    (a b : Perm (Fin V)) : Disjoint (liftToRow p a) (liftToRow q b) := by
  intro x
  by_cases hx : x.1 = p
  · have hxq : x.1 ≠ q := fun h ↦ hpq (hx.symm.trans h)
    exact Or.inr (Perm.extendDomain_apply_not_subtype _ _ hxq)
  · exact Or.inl (Perm.extendDomain_apply_not_subtype _ _ hx)

private def rowOf {K : ℕ} (hK : 0 < K) (i j : Fin K) : Fin K :=
  ⟨(i.1 + (K - j.1)) % K, Nat.mod_lt _ hK⟩

private lemma add_rowOf_mod {K : ℕ} (hK : 0 < K) (i j : Fin K) :
    ((rowOf hK i j).1 + j.1) % K = i.1 := by
  dsimp only [rowOf]
  rw [Nat.mod_add_mod, show i.1 + (K - j.1) + j.1 = i.1 + K by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma rowOf_add_cancel {K : ℕ} (hK : 0 < K) (p j : Fin K) :
    rowOf hK ⟨(p.1 + j.1) % K, Nat.mod_lt _ hK⟩ j = p := by
  apply Fin.ext
  dsimp only [rowOf]
  rw [Nat.mod_add_mod, show p.1 + j.1 + (K - j.1) = p.1 + K by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt p.2]

private lemma rowOf_injective {K : ℕ} (hK : 0 < K) (j : Fin K) :
    Function.Injective (fun i ↦ rowOf hK i j) := by
  intro i₁ i₂ h
  dsimp only at h
  apply Fin.ext
  rw [← add_rowOf_mod hK i₁ j, ← add_rowOf_mod hK i₂ j, h]

private lemma map_rowOf_perm {K : ℕ} (hK : 0 < K) (j : Fin K) :
    ((List.finRange K).map fun i ↦ rowOf hK i j).Perm (List.finRange K) := by
  refine (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange K).map (rowOf_injective hK j))
    (List.nodup_finRange K)).mpr fun p ↦ ?_
  simp only [List.mem_map, List.mem_finRange, iff_true, true_and]
  exact ⟨⟨(p.1 + j.1) % K, Nat.mod_lt _ hK⟩, rowOf_add_cancel hK p j⟩

private lemma map_add_mod_finRange {α : Type*} (l : List α) (p : Fin l.length) :
    ((List.finRange l.length).map fun j ↦
      l[(p.1 + j.1) % l.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2))) =
      l.drop p.1 ++ l.take p.1 := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp
  · simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hK : i < l.length := by
      simpa [List.length_map, List.length_finRange] using hi₁
    by_cases h : i < (l.drop p.1).length
    · rw [List.getElem_append_left h, List.getElem_drop]
      simp only [List.length_drop] at h
      have hmod : (p.1 + i) % l.length = p.1 + i := Nat.mod_eq_of_lt (by omega)
      simp_rw [hmod]
    · rw [List.getElem_append_right (Nat.le_of_not_lt h), List.getElem_take]
      congr 1
      simp only [List.length_drop] at h ⊢
      have hge : l.length ≤ p.1 + i := by omega
      have hlt : p.1 + i - l.length < l.length := by omega
      have hmod : (p.1 + i) % l.length = p.1 + i - l.length := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      omega

private lemma cycleType_drop_append_take_prod {α : Type*} [Fintype α] [DecidableEq α]
    (l : List (Perm α)) (k : ℕ) :
    (l.drop k ++ l.take k).prod.cycleType = l.prod.cycleType := by
  have h1 : (l.drop k ++ l.take k).prod =
      (l.take k).prod⁻¹ * l.prod * (l.take k).prod := by
    have hl : l.prod = (l.take k).prod * (l.drop k).prod := by
      conv_lhs => rw [← List.take_append_drop k l, List.prod_append]
    rw [List.prod_append, hl]
    group
  rw [h1]
  simpa using Equiv.Perm.cycleType_conj (σ := l.prod) (τ := (l.take k).prod⁻¹)

private lemma pairwise_map_of_forall {α β : Type*} {R : β → β → Prop} {g : α → β}
    (hR : ∀ x y, R (g x) (g y)) : ∀ l : List α, (l.map g).Pairwise R
  | [] => List.Pairwise.nil
  | x :: xs => List.pairwise_cons.mpr ⟨fun _ hy ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hy
    exact hR x y, pairwise_map_of_forall hR xs⟩

private lemma prod_map_prod_eq_prod_flatMap {α M : Type*} [Monoid M]
    (L : List α) (groups : α → List M) :
    (L.map (fun t ↦ (groups t).prod)).prod = (L.flatMap groups).prod := by
  induction L with
  | nil => simp
  | cons a ls ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_prod_noncommProd_liftToRow {K V : ℕ}
    (entry : Fin K → Fin K → Perm (Fin V)) :
    ∀ js : List (Fin K),
      (js.map fun j ↦
        (Finset.univ : Finset (Fin K)).noncommProd
          (fun p ↦ liftToRow p (entry p j))
          (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute)).prod =
      (Finset.univ : Finset (Fin K)).noncommProd
        (fun p ↦ liftToRow p ((js.map (fun j ↦ entry p j)).prod))
        (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute)
  | [] => by
    simp only [List.map_nil, List.prod_nil, map_one]
    symm
    exact (Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ rfl)).trans (one_pow _)
  | j :: js => by
    have ih := list_prod_noncommProd_liftToRow entry js
    rw [List.map_cons, List.prod_cons, ih]
    have hdist := Finset.noncommProd_mul_distrib (s := (Finset.univ : Finset (Fin K)))
      (fun p ↦ liftToRow p (entry p j))
      (fun p ↦ liftToRow p ((js.map (fun j' ↦ entry p j')).prod))
      (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute)
      (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute)
      (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute)
    rw [← hdist]
    refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
    simp [List.map_cons, List.prod_cons, map_mul]

end GridHelpers

/-! ### 3. Main Theorems -/

section MainTheorems

/-- Cyclic-rotation grid construction: given a nonempty constituent word `w` on `Fin V` of target
cycle type `r ^ S` whose resource vector is the sum of the cycle-length counts of `types`, there
is a factorization of length `w.factors.length * types.length` on `Fin (w.factors.length * V)`
with generator cycle types in `types` whose product has cycle type `r ^ (w.factors.length * S)`.
-/
theorem cyclic_rotation_factorization {J : Finset ℕ} {V r S : ℕ}
    (w : ConstituentWord J (Fin V)) (hw_ne : w.factors ≠ [])
    (hw_tgt : w.HasTargetType r S) (types : List (Multiset ℕ))
    (htypes_J : ∀ lam ∈ types, ∀ ℓ ∈ lam, ℓ ∈ J)
    (hres : ∀ ℓ : J, w.resourceVec ℓ = (types.map fun lam ↦ lam.count ℓ.1).sum) :
    0 < w.factors.length * V ∧
    0 < w.factors.length * types.length ∧
    ∃ gs : List (Equiv.Perm (Fin (w.factors.length * V))),
      gs.length = w.factors.length * types.length ∧
      (∀ g ∈ gs, g.cycleType ∈ types) ∧
      gs.prod.cycleType = Multiset.replicate (w.factors.length * S) r := by
  set K := w.factors.length
  have hK_pos : 0 < K := List.length_pos_iff.mpr hw_ne
  have hV_pos : 0 < V := by
    have ha_mem : w.factors.head hw_ne ∈ w.factors := List.head_mem hw_ne
    obtain ⟨x, _, _⟩ := w.isCycle _ ha_mem
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hperm_lens :
      (w.factors.map fun a ↦ #a.support).Perm (types.map Multiset.toList).flatten :=
    factor_lengths_perm_flatten w types htypes_J hres
  have htypes_ne : types ≠ [] := by
    intro hnil
    have hlen := hperm_lens.length_eq
    rw [hnil, List.map_nil, List.flatten_nil, List.length_map, List.length_nil] at hlen
    exact hK_pos.ne' hlen
  have htypes_pos : 0 < types.length := List.length_pos_iff.mpr htypes_ne
  have hlen_map :
      ((List.finRange K).map fun i : Fin K ↦ #(w.factors[i.1]).support).Perm
        (types.map Multiset.toList).flatten := by
    have hmap :
        ((List.finRange K).map fun i : Fin K ↦ #(w.factors[i.1]).support) =
          w.factors.map fun a ↦ #a.support := by
      change ((List.finRange K).map ((fun a ↦ #a.support) ∘ fun i : Fin K ↦ w.factors[i.1])) = _
      rw [← List.map_map, List.map_getElem_finRange]
    rw [hmap]
    exact hperm_lens
  obtain ⟨groupsList, hflat_perm, hmap_groups⟩ :=
    perm_map_flatten (fun i : Fin K ↦ #(w.factors[i.1]).support) hlen_map
  have hlen_groups : groupsList.length = types.length := by
    simpa using congrArg List.length hmap_groups
  let groups : Fin types.length → List (Fin K) :=
    fun t ↦ groupsList[t.1]'(by omega)
  have hgroups_map : (List.finRange types.length).map groups = groupsList := by
    refine List.ext_getElem (by simp [hlen_groups]) fun t ht₁ ht₂ ↦ ?_
    simp [groups]
  have hgroups_flat : ((List.finRange types.length).flatMap groups).Perm (List.finRange K) := by
    rw [flatMap_eq_flatten_map, hgroups_map]
    exact hflat_perm
  have hgroups_nodup : ∀ t : Fin types.length, (groups t).Nodup := by
    intro t
    have hflat_nodup : groupsList.flatten.Nodup :=
      hflat_perm.nodup_iff.mpr (List.nodup_finRange K)
    exact (List.nodup_flatten.mp hflat_nodup).1 (groups t) (List.getElem_mem _)
  have hgroups_type :
      ∀ t : Fin types.length,
        ((groups t).map fun i : Fin K ↦ #(w.factors[i.1]).support) = types[t.1].toList := by
    intro t
    have ht1 :
        t.1 < (groupsList.map (List.map fun i : Fin K ↦ #(w.factors[i.1]).support)).length := by
      simp [hlen_groups, t.2]
    have ht2 : t.1 < (types.map Multiset.toList).length := by simp [t.2]
    have hget := congrArg (fun L : List (List ℕ) ↦ L[t.1]?) hmap_groups
    rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hget
    simpa [groups] using Option.some.inj hget
  let entry : Fin K → Fin K → Perm (Fin V) :=
    fun p j ↦ w.factors[(p.1 + j.1) % K]'(Nat.mod_lt _ hK_pos)
  let b : Fin K → Fin K → Perm (Fin K × Fin V) :=
    fun p j ↦ liftToRow p (entry p j)
  let f : Fin K → Fin types.length → Perm (Fin K × Fin V) :=
    fun j t ↦ ((groups t).map fun i ↦ b (rowOf hK_pos i j) j).prod
  have hf_ct : ∀ j : Fin K, ∀ t : Fin types.length, (f j t).cycleType = types[t.1] := by
    intro j t
    have hcyc :
        ∀ g ∈ (groups t).map (fun i ↦ b (rowOf hK_pos i j) j), g.IsCycle := by
      intro g hg
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      rw [show b (rowOf hK_pos i j) j = (entry (rowOf hK_pos i j) j).extendDomain
          (rowEquiv (rowOf hK_pos i j)) from rfl]
      exact (w.isCycle _ (List.getElem_mem _)).extendDomain (rowEquiv _)
    have hdisj :
        ((groups t).map fun i ↦ b (rowOf hK_pos i j) j).Pairwise Perm.Disjoint := by
      rw [List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.mp (hgroups_nodup t)).imp ?_
      intro i₁ i₂ hne
      exact disjoint_liftToRow ((rowOf_injective hK_pos j).ne hne) _ _
    rw [Equiv.Perm.cycleType_eq _ rfl hcyc hdisj]
    have hlens :
        ((groups t).map (fun i ↦ b (rowOf hK_pos i j) j)).map (Finset.card ∘ support) =
          (groups t).map (fun i : Fin K ↦ #(w.factors[i.1]).support) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_apply, b]
      rw [liftToRow_apply, Equiv.Perm.card_support_extend_domain]
      congr 1
      dsimp only [entry]
      simp_rw [add_rowOf_mod hK_pos i j]
    rw [hlens, hgroups_type t, Multiset.coe_toList]
  have hcol_prod :
      ∀ j : Fin K,
        ((List.finRange types.length).map (f j)).prod =
          (Finset.univ : Finset (Fin K)).noncommProd (fun p ↦ b p j)
            (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute) := by
    intro j
    have hcomm_entry :
        ∀ i₁ i₂ : Fin K, Commute (b (rowOf hK_pos i₁ j) j) (b (rowOf hK_pos i₂ j) j) := by
      intro i₁ i₂
      rcases eq_or_ne i₁ i₂ with rfl | hne
      · exact Commute.refl _
      · exact (disjoint_liftToRow ((rowOf_injective hK_pos j).ne hne) _ _).commute
    rw [prod_map_prod_eq_prod_flatMap (List.finRange types.length)
      (fun t ↦ (groups t).map (fun i ↦ b (rowOf hK_pos i j) j)), ← List.map_flatMap]
    have hperm1 :
        (((List.finRange types.length).flatMap groups).map (fun i ↦ b (rowOf hK_pos i j) j)).Perm
          ((List.finRange K).map (fun i ↦ b (rowOf hK_pos i j) j)) :=
      hgroups_flat.map _
    rw [hperm1.prod_eq' (pairwise_map_of_forall hcomm_entry _)]
    have hperm2 :
        ((List.finRange K).map (fun i ↦ b (rowOf hK_pos i j) j)).Perm
          ((List.finRange K).map (fun p ↦ b p j)) := by
      have hmap2 :
          ((List.finRange K).map (fun i ↦ b (rowOf hK_pos i j) j)) =
            ((List.finRange K).map (fun i ↦ rowOf hK_pos i j)).map (fun p ↦ b p j) := by
        rw [List.map_map]
        rfl
      rw [hmap2]
      exact (map_rowOf_perm hK_pos j).map _
    rw [hperm2.prod_eq' (pairwise_map_of_forall hcomm_entry _)]
    have hnp := Finset.noncommProd_toFinset (List.finRange K) (fun p ↦ b p j)
      (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute)
      (List.nodup_finRange K)
    rw [← hnp]
    exact Finset.noncommProd_congr (List.toFinset_finRange K) (fun _ _ ↦ rfl) _
  let gs₀ : List (Perm (Fin K × Fin V)) :=
    (List.finRange K).flatMap fun j ↦ (List.finRange types.length).map (f j)
  have hgs₀_prod :
      gs₀.prod =
        (Finset.univ : Finset (Fin K)).noncommProd
          (fun p ↦ liftToRow p (((List.finRange K).map (entry p)).prod))
          (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute) := by
    dsimp only [gs₀]
    rw [← prod_map_prod_eq_prod_flatMap (List.finRange K)
      (fun j ↦ (List.finRange types.length).map (f j))]
    have hmap_col :
        (List.finRange K).map (fun j ↦ ((List.finRange types.length).map (f j)).prod) =
          (List.finRange K).map fun j ↦
            (Finset.univ : Finset (Fin K)).noncommProd (fun p ↦ b p j)
              (fun _ _ _ _ hpq ↦ (disjoint_liftToRow hpq _ _).commute) :=
      List.map_congr_left fun j _ ↦ hcol_prod j
    rw [hmap_col]
    exact list_prod_noncommProd_liftToRow entry (List.finRange K)
  have hgs₀_ct : gs₀.prod.cycleType = Multiset.replicate (K * S) r := by
    rw [hgs₀_prod, Equiv.Perm.Disjoint.cycleType_noncommProd
      (fun _ _ _ _ hpq ↦ disjoint_liftToRow hpq _ _)]
    have hterm :
        ∀ p : Fin K,
          (liftToRow p (((List.finRange K).map (entry p)).prod)).cycleType =
            Multiset.replicate S r := by
      intro p
      rw [liftToRow_apply, Equiv.Perm.cycleType_extendDomain]
      have hrot : (List.finRange K).map (entry p) = w.factors.drop p.1 ++ w.factors.take p.1 :=
        map_add_mod_finRange w.factors p
      rw [hrot, cycleType_drop_append_take_prod, ← ConstituentWord.val_def,
        (w.hasTargetType_iff r S).mp hw_tgt]
    rw [Finset.sum_congr rfl (fun p _ ↦ hterm p), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Multiset.nsmul_replicate]
  let gs : List (Perm (Fin (K * V))) := gs₀.map (Equiv.permCongr finProdFinEquiv)
  refine ⟨Nat.mul_pos hK_pos hV_pos, Nat.mul_pos hK_pos htypes_pos, gs, ?_, ?_, ?_⟩
  · simp [gs, gs₀]
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    rw [Equiv.Perm.cycleType_permCongr]
    dsimp only [gs₀] at hg₀
    rw [List.mem_flatMap] at hg₀
    obtain ⟨j, _, hg₀'⟩ := hg₀
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg₀'
    rw [hf_ct j t]
    exact List.getElem_mem _
  · have hprod_congr : gs.prod = Equiv.permCongr finProdFinEquiv gs₀.prod := by
      simpa [gs] using (map_list_prod (Equiv.permCongrHom finProdFinEquiv) gs₀).symm
    rw [hprod_congr, Equiv.Perm.cycleType_permCongr, hgs₀_ct]

/-- Ambient-degree realization: a factorization on `Fin N` whose product has cycle type `r ^ K`
can be conjugated and embedded into `Perm (Fin n)` to factor any permutation `π` of cycle type
`r ^ K` whenever `N ≤ n`, preserving the factor count and every generator's cycle type. -/
theorem exists_factorization_of_cycleType_replicate {N n K r : ℕ} (hNn : N ≤ n)
    {gs₀ : List (Equiv.Perm (Fin N))}
    (hprod₀ : gs₀.prod.cycleType = Multiset.replicate K r)
    {π : Equiv.Perm (Fin n)} (hπ : π.cycleType = Multiset.replicate K r) :
    ∃ gs : List (Equiv.Perm (Fin n)),
      gs.length = gs₀.length ∧
      (∀ g ∈ gs, ∃ g₀ ∈ gs₀, g.cycleType = g₀.cycleType) ∧
      gs.prod = π := by
  let e : Fin N ≃ { i : Fin n // (i : ℕ) < N } := Fin.castLEquiv hNn
  let σ : Perm (Fin n) := gs₀.prod.extendDomain e
  have hconj : IsConj σ π := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq]
    dsimp only [σ]
    rw [Equiv.Perm.cycleType_extendDomain, hprod₀, hπ]
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  let φ : Perm (Fin N) →* Perm (Fin n) :=
    (MulAut.conj τ).toMonoidHom.comp (Equiv.Perm.extendDomainHom e)
  refine ⟨gs₀.map φ, by simp, ?_, ?_⟩
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    refine ⟨g₀, hg₀, ?_⟩
    change (τ * g₀.extendDomain e * τ⁻¹).cycleType = g₀.cycleType
    rw [Equiv.Perm.cycleType_conj, Equiv.Perm.cycleType_extendDomain]
  · rw [← map_list_prod φ gs₀]
    exact hτ

end MainTheorems

end Papers.arxiv_2610_08385
