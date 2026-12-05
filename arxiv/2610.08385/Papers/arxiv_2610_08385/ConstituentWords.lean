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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Papers.arxiv_2610_08385.Basic

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Constituent Words and Basic Combinators

Formalization of constituent words, their invariants, support graphs, and combinators from
Section 1 of Andrei Smolensky, *Cayley graph diameters for fixed cycle types are eventually
quasipolynomial* (`arXiv:2610.08385`):

1. **Constituent words and invariants**: `ConstituentWord`, permutation value `val`, cycle counts
   `resource` and `resourceVec`, transposition budget `delta`, target cycle type `HasTargetType`,
   support finset `support`, support graph `supportGraph`, and connectivity `IsConnected`.
2. **Combinators**: `empty`, `relabel`, `sum`, `append`, `append_disjoint`, `ofGeneratorList`,
   and `ofGeneratorList_cycleClass`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».ConstituentWord`, `Papers.«arxiv-2610.08385».delta`,
  `Papers.«arxiv-2610.08385».ConstituentWord.val`,
  `Papers.«arxiv-2610.08385».ConstituentWord.resource`,
  `Papers.«arxiv-2610.08385».ConstituentWord.resourceVec`,
  `Papers.«arxiv-2610.08385».ConstituentWord.HasTargetType`,
  `Papers.«arxiv-2610.08385».ConstituentWord.support`,
  `Papers.«arxiv-2610.08385».ConstituentWord.supportGraph`,
  `Papers.«arxiv-2610.08385».ConstituentWord.IsConnected`.
- `Papers.«arxiv-2610.08385».list_prod_apply_eq_self_of_forall_fixed`.
- `Papers.«arxiv-2610.08385».ConstituentWord.empty`,
  `Papers.«arxiv-2610.08385».ConstituentWord.relabel`,
  `Papers.«arxiv-2610.08385».ConstituentWord.sum`,
  `Papers.«arxiv-2610.08385».ConstituentWord.append`,
  `Papers.«arxiv-2610.08385».ConstituentWord.append_disjoint`,
  `Papers.«arxiv-2610.08385».ConstituentWord.ofGeneratorList`,
  `Papers.«arxiv-2610.08385».ConstituentWord.ofGeneratorList_cycleClass`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Constituent word definition, resource vector, and transposition budget (`L140–L146`).
  - Support graph and connectivity setup (`L177–L185`).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset SimpleGraph

/-! ### 1. Constituent Words and Basic Operations -/

section ConstituentWordDefs

/-- A *constituent word* with allowed cycle lengths `J : Finset ℕ` on a finite type `α` is an
ordered list of cycles whose support sizes all lie in `J`. -/
@[ext]
structure ConstituentWord (J : Finset ℕ) (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The ordered list of cycle factors in the word. -/
  factors : List (Perm α)
  /-- Every factor in the word is a single cycle. -/
  isCycle : ∀ a ∈ factors, a.IsCycle
  /-- Every factor has cycle length in `J`. -/
  length_mem : ∀ a ∈ factors, #a.support ∈ J

/-- If every permutation in `l` fixes `x`, then `l.prod` fixes `x`. -/
theorem list_prod_apply_eq_self_of_forall_fixed {α : Type*} (l : List (Perm α)) {x : α}
    (h : ∀ a ∈ l, a x = x) : l.prod x = x := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    rw [List.prod_cons, Perm.mul_apply, ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)),
      h a List.mem_cons_self]

variable {J : Finset ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutation value `a₁ ⋯ a_K` obtained by multiplying the factors of a constituent word. -/
def ConstituentWord.val (w : ConstituentWord J α) : Perm α :=
  w.factors.prod

/-- Unfolding lemma for `ConstituentWord.val`. -/
theorem ConstituentWord.val_def (w : ConstituentWord J α) : w.val = w.factors.prod :=
  by rfl

/-- The number of `ℓ`-cycles appearing among the factors of `w`. -/
def ConstituentWord.resource (w : ConstituentWord J α) (ℓ : ℕ) : ℕ :=
  w.factors.countP (fun a ↦ #a.support == ℓ)

/-- Unfolding lemma for `ConstituentWord.resource`. -/
theorem ConstituentWord.resource_def (w : ConstituentWord J α) (ℓ : ℕ) :
    w.resource ℓ = w.factors.countP (fun a ↦ #a.support == ℓ) :=
  by rfl

/-- `w.resource ℓ` equals the count of `ℓ` in the list of factor support sizes. -/
theorem ConstituentWord.resource_eq_count (w : ConstituentWord J α) (ℓ : ℕ) :
    w.resource ℓ = (w.factors.map fun a ↦ #a.support).count ℓ := by
  rw [resource_def, List.count_eq_countP, List.countP_map]
  rfl

/-- The resource vector `(c_ℓ(w))_{ℓ ∈ J}` of a constituent word `w`. -/
def ConstituentWord.resourceVec (w : ConstituentWord J α) : J → ℕ :=
  fun ℓ ↦ w.resource ℓ.1

/-- Unfolding lemma for `ConstituentWord.resourceVec`. -/
theorem ConstituentWord.resourceVec_def (w : ConstituentWord J α) :
    w.resourceVec = fun ℓ ↦ w.resource ℓ.1 :=
  by rfl

/-- Pointwise evaluation of `ConstituentWord.resourceVec`. -/
@[simp, grind =]
theorem ConstituentWord.resourceVec_apply (w : ConstituentWord J α) (ℓ : J) :
    w.resourceVec ℓ = w.resource ℓ.1 :=
  by rfl

private lemma sum_countP_eq_weighted_sum (J : Finset ℕ) (f : ℕ → ℕ) :
    ∀ (l : List (Perm α)), (∀ a ∈ l, #a.support ∈ J) →
      ∑ ℓ : J, f ℓ.1 * l.countP (fun a ↦ #a.support == ℓ.1) =
        (l.map fun a ↦ f #a.support).sum
  | [], _ => by simp
  | a :: ls, hl => by
    have ha : #a.support ∈ J := hl a List.mem_cons_self
    have ih := sum_countP_eq_weighted_sum J f ls (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    have hsplit : ∑ ℓ : J, f ℓ.1 * (a :: ls).countP (fun x ↦ #x.support == ℓ.1) =
        (∑ ℓ : J, f ℓ.1 * (if #a.support = ℓ.1 then 1 else 0)) +
          ∑ ℓ : J, f ℓ.1 * ls.countP (fun x ↦ #x.support == ℓ.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [List.countP_cons]
      by_cases h : #a.support = ℓ.1
      · simp [h, mul_add, add_comm]
      · simp [h]
    have hsingle : ∑ ℓ : J, f ℓ.1 * (if #a.support = ℓ.1 then 1 else 0) = f #a.support := by
      rw [Finset.sum_eq_single (⟨#a.support, ha⟩ : J)]
      · simp
      · intro ℓ _ hne
        have hval : #a.support ≠ ℓ.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        simp [hval]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsplit, hsingle, ih, List.map_cons, List.sum_cons]

/-- The entries of `w.resourceVec` sum to the number of factors of `w`. -/
theorem ConstituentWord.sum_resourceVec_eq_length (w : ConstituentWord J α) :
    ∑ ℓ : J, w.resourceVec ℓ = w.factors.length := by
  have h := sum_countP_eq_weighted_sum J (fun _ ↦ 1) w.factors w.length_mem
  simpa [resourceVec_apply, resource_def] using h

/-- A constituent word has zero resource vector iff its factor list is empty. -/
theorem ConstituentWord.resourceVec_eq_zero_iff (w : ConstituentWord J α) :
    w.resourceVec = 0 ↔ w.factors = [] := by
  constructor
  · intro h
    have hlen : w.factors.length = 0 := by
      rw [← w.sum_resourceVec_eq_length, h]
      simp
    exact List.eq_nil_of_length_eq_zero hlen
  · intro h
    ext ℓ
    simp [resourceVec_apply, resource_def, h]

/-- The transposition budget `δ(c) = ∑_{ℓ ∈ J} (ℓ - 1) c_ℓ` of a resource vector `c : J → ℕ`. -/
def delta (J : Finset ℕ) (c : J → ℕ) : ℕ :=
  ∑ ℓ : J, (ℓ.1 - 1) * c ℓ

/-- Unfolding lemma for `delta`. -/
theorem delta_def (J : Finset ℕ) (c : J → ℕ) :
    delta J c = ∑ ℓ : J, (ℓ.1 - 1) * c ℓ :=
  by rfl

/-- The transposition budget of the zero resource vector is `0`. -/
@[simp]
theorem delta_zero (J : Finset ℕ) : delta J 0 = 0 := by
  simp [delta_def]

/-- `delta` is additive in the resource vector. -/
theorem delta_add (J : Finset ℕ) (c₁ c₂ : J → ℕ) :
    delta J (c₁ + c₂) = delta J c₁ + delta J c₂ := by
  simp only [delta_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `delta` is homogeneous under scalar multiplication by `ℕ`. -/
theorem delta_smul (J : Finset ℕ) (k : ℕ) (c : J → ℕ) :
    delta J (k • c) = k * delta J c := by
  simp only [delta_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- `delta` evaluated on a coordinate multiple `Pi.single ℓ k`. -/
theorem delta_single (J : Finset ℕ) (ℓ : J) (k : ℕ) :
    delta J (Pi.single ℓ k) = (ℓ.1 - 1) * k := by
  rw [delta_def, Finset.sum_eq_single ℓ]
  · simp
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · intro h; exact (h (Finset.mem_univ ℓ)).elim

/-- `delta J w.resourceVec` equals the sum of `#a.support - 1` over all factors `a` of `w`. -/
theorem delta_resourceVec_eq_sum (w : ConstituentWord J α) :
    delta J w.resourceVec = (w.factors.map fun a ↦ #a.support - 1).sum := by
  simpa [delta_def, ConstituentWord.resourceVec_apply, ConstituentWord.resource_def] using
    sum_countP_eq_weighted_sum J (fun n ↦ n - 1) w.factors w.length_mem

/-- A constituent word `w` has target cycle type `r ^ s` if `w.val.cycleType` consists of `s`
copies of `r`. -/
def ConstituentWord.HasTargetType (w : ConstituentWord J α) (r s : ℕ) : Prop :=
  w.val.cycleType = Multiset.replicate s r

/-- Unfolding lemma for `ConstituentWord.HasTargetType`. -/
theorem ConstituentWord.hasTargetType_def (w : ConstituentWord J α) (r s : ℕ) :
    w.HasTargetType r s = (w.val.cycleType = Multiset.replicate s r) :=
  by rfl

/-- Characterization of `ConstituentWord.HasTargetType`. -/
@[simp, grind =]
theorem ConstituentWord.hasTargetType_iff (w : ConstituentWord J α) (r s : ℕ) :
    w.HasTargetType r s ↔ w.val.cycleType = Multiset.replicate s r :=
  by rfl

/-- The union of the supports of all cycle factors in `w`. -/
def ConstituentWord.support (w : ConstituentWord J α) : Finset α :=
  w.factors.foldr (fun a acc ↦ a.support ∪ acc) ∅

/-- Unfolding lemma for `ConstituentWord.support`. -/
theorem ConstituentWord.support_def (w : ConstituentWord J α) :
    w.support = w.factors.foldr (fun a acc ↦ a.support ∪ acc) ∅ :=
  by rfl

private lemma mem_foldr_support_iff (l : List (Perm α)) (x : α) :
    x ∈ l.foldr (fun a acc ↦ a.support ∪ acc) ∅ ↔ ∃ a ∈ l, x ∈ a.support := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- A point belongs to `w.support` iff it lies in the support of some factor of `w`. -/
@[simp, grind =]
theorem ConstituentWord.mem_support_iff (w : ConstituentWord J α) {x : α} :
    x ∈ w.support ↔ ∃ a ∈ w.factors, x ∈ a.support := by
  rw [support_def, mem_foldr_support_iff]

/-- The support of each factor of `w` is contained in `w.support`. -/
theorem ConstituentWord.subset_support_of_mem (w : ConstituentWord J α) {a : Perm α}
    (ha : a ∈ w.factors) : a.support ⊆ w.support := fun _ hx ↦
  w.mem_support_iff.mpr ⟨a, ha, hx⟩

/-- The support of `w.val` is contained in `w.support`. -/
theorem ConstituentWord.val_support_subset (w : ConstituentWord J α) :
    w.val.support ⊆ w.support := by
  intro x hx
  rw [Perm.mem_support, val_def] at hx
  by_contra hnot
  have hfix : ∀ a ∈ w.factors, a x = x := fun a ha ↦
    Perm.notMem_support.mp fun hxa ↦ hnot (w.mem_support_iff.mpr ⟨a, ha, hxa⟩)
  exact hx (list_prod_apply_eq_self_of_forall_fixed w.factors hfix)

/-- The support of `w` is empty iff `w` has no factors. -/
theorem ConstituentWord.support_eq_empty_iff (w : ConstituentWord J α) :
    w.support = ∅ ↔ w.factors = [] := by
  constructor
  · intro h
    cases hf : w.factors with
    | nil => rfl
    | cons a ls =>
      have hcyc : a.IsCycle := w.isCycle a (hf ▸ List.mem_cons_self)
      obtain ⟨x, hx, _⟩ := hcyc
      have hx_mem : x ∈ w.support := w.mem_support_iff.mpr
        ⟨a, hf ▸ List.mem_cons_self, Perm.mem_support.mpr hx⟩
      rw [h] at hx_mem
      exact (Finset.notMem_empty x hx_mem).elim
  · intro h
    ext x
    simp [mem_support_iff, h]

/-- The support graph of `w`, whose vertices are the letters in `w.support` and whose edges join
distinct letters appearing together in the support of some factor of `w`. -/
def ConstituentWord.supportGraph (w : ConstituentWord J α) : SimpleGraph w.support where
  Adj u v := u ≠ v ∧ ∃ a ∈ w.factors, (u : α) ∈ a.support ∧ (v : α) ∈ a.support
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨a, ha, hu, hv⟩ := h.2; ⟨a, ha, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `ConstituentWord.supportGraph`. -/
@[simp, grind =]
theorem ConstituentWord.supportGraph_adj (w : ConstituentWord J α) (u v : w.support) :
    w.supportGraph.Adj u v ↔
      u ≠ v ∧ ∃ a ∈ w.factors, (u : α) ∈ a.support ∧ (v : α) ∈ a.support :=
  by rfl

/-- A constituent word is *connected* if its support graph is connected (in particular
nonempty). -/
def ConstituentWord.IsConnected (w : ConstituentWord J α) : Prop :=
  w.supportGraph.Connected

/-- Unfolding lemma for `ConstituentWord.IsConnected`. -/
theorem ConstituentWord.isConnected_def (w : ConstituentWord J α) :
    w.IsConnected = w.supportGraph.Connected :=
  by rfl

/-- Characterization of `ConstituentWord.IsConnected`. -/
@[simp, grind =]
theorem ConstituentWord.isConnected_iff (w : ConstituentWord J α) :
    w.IsConnected ↔ w.supportGraph.Connected :=
  by rfl

end ConstituentWordDefs

/-! ### 2. Combinators on Constituent Words -/

section ConstituentWordCombinators

section Empty

/-- The empty constituent word with no factors. -/
def ConstituentWord.empty (J : Finset ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    ConstituentWord J α where
  factors := []
  isCycle := by simp
  length_mem := by simp

section

variable {J : Finset ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The factor list of `ConstituentWord.empty` is empty. -/
@[simp]
theorem ConstituentWord.empty_factors : (ConstituentWord.empty J α).factors = [] :=
  by rfl

/-- The value of `ConstituentWord.empty` is `1`. -/
@[simp]
theorem ConstituentWord.empty_val : (ConstituentWord.empty J α).val = 1 := by
  simp [val_def]

/-- The resource vector of `ConstituentWord.empty` is `0`. -/
@[simp]
theorem ConstituentWord.empty_resourceVec : (ConstituentWord.empty J α).resourceVec = 0 := by
  rw [resourceVec_eq_zero_iff]
  rfl

/-- `ConstituentWord.empty` has target cycle type `r ^ 0`. -/
theorem ConstituentWord.empty_hasTargetType (r : ℕ) :
    (ConstituentWord.empty J α).HasTargetType r 0 := by
  simp [hasTargetType_iff]

/-- The support of `ConstituentWord.empty` is empty. -/
@[simp]
theorem ConstituentWord.empty_support : (ConstituentWord.empty J α).support = ∅ := by
  rw [support_eq_empty_iff]
  rfl

end

end Empty

section RelabelAndSum

variable {J : Finset ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private lemma support_permCongr (e : α ≃ β) (a : Perm α) :
    (Equiv.permCongr e a).support = a.support.map e.toEmbedding := by
  ext y
  simp only [Perm.mem_support, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    intro hfix
    apply hy
    simpa [Equiv.permCongr_apply] using congrArg e hfix
  · rintro ⟨x, hx, rfl⟩
    simpa [Equiv.permCongr_apply] using hx

private lemma card_support_permCongr (e : α ≃ β) (a : Perm α) :
    #(Equiv.permCongr e a).support = #a.support := by
  rw [support_permCongr, Finset.card_map]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma isCycle_permCongr_of_isCycle (e : α ≃ β) {a : Perm α} (ha : a.IsCycle) :
    (Equiv.permCongr e a).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := ha
  refine ⟨e x, ?_, fun y hy ↦ ?_⟩
  · simpa [Equiv.permCongr_apply] using hx
  · have hy' : a (e.symm y) ≠ e.symm y := by
      intro hfix
      apply hy
      simpa [Equiv.permCongr_apply] using congrArg e hfix
    obtain ⟨k, hk⟩ := hsame hy'
    refine ⟨k, ?_⟩
    have hpow : (Equiv.permCongr e a ^ k) (e x) = e ((a ^ k) x) := by
      have hm := map_zpow (Equiv.permCongrHom e) a k
      have : Equiv.permCongr e a ^ k = Equiv.permCongr e (a ^ k) := hm.symm
      rw [this, Equiv.permCongr_apply, e.symm_apply_apply]
    rw [hpow, hk, e.apply_symm_apply]

/-- Relabel a constituent word along a bijection `e : α ≃ β`. -/
def ConstituentWord.relabel (e : α ≃ β) (w : ConstituentWord J α) : ConstituentWord J β where
  factors := w.factors.map (Equiv.permCongr e)
  isCycle := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact isCycle_permCongr_of_isCycle e (w.isCycle a ha)
  length_mem := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    rw [card_support_permCongr]
    exact w.length_mem a ha

/-- Relabelling preserves the number of factors. -/
@[simp]
theorem ConstituentWord.relabel_factors_length (e : α ≃ β) (w : ConstituentWord J α) :
    (w.relabel e).factors.length = w.factors.length := by
  simp [relabel]

/-- Relabelling conjugates the word value by `e`. -/
theorem ConstituentWord.relabel_val (e : α ≃ β) (w : ConstituentWord J α) :
    (w.relabel e).val = Equiv.permCongr e w.val := by
  rw [val_def, val_def]
  exact (map_list_prod (Equiv.permCongrHom e) w.factors).symm

/-- Relabelling preserves each cycle-length count. -/
@[simp]
theorem ConstituentWord.relabel_resource (e : α ≃ β) (w : ConstituentWord J α) (ℓ : ℕ) :
    (w.relabel e).resource ℓ = w.resource ℓ := by
  simp only [resource_def, relabel, List.countP_map]
  congr 1
  ext a
  simp

/-- Relabelling preserves the resource vector. -/
@[simp]
theorem ConstituentWord.relabel_resourceVec (e : α ≃ β) (w : ConstituentWord J α) :
    (w.relabel e).resourceVec = w.resourceVec := by
  ext ℓ
  simp [resourceVec_apply]

/-- Relabelling preserves the target cycle type property. -/
theorem ConstituentWord.relabel_hasTargetType_iff (e : α ≃ β) (w : ConstituentWord J α)
    (r s : ℕ) : (w.relabel e).HasTargetType r s ↔ w.HasTargetType r s := by
  rw [hasTargetType_iff, hasTargetType_iff, relabel_val, Equiv.Perm.cycleType_permCongr]

/-- The support of a relabelled word is the image of the original support under `e`. -/
theorem ConstituentWord.relabel_support (e : α ≃ β) (w : ConstituentWord J α) :
    (w.relabel e).support = w.support.map e.toEmbedding := by
  ext y
  simp only [mem_support_iff, Finset.mem_map, Equiv.coe_toEmbedding, relabel, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
    rw [support_permCongr, Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
  · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
    refine ⟨Equiv.permCongr e a, ⟨a, ha, rfl⟩, ?_⟩
    rw [support_permCongr, Finset.mem_map]
    exact ⟨x, hx, rfl⟩

/-- Relabelling preserves connectivity of the support graph. -/
theorem ConstituentWord.relabel_isConnected_iff (e : α ≃ β) (w : ConstituentWord J α) :
    (w.relabel e).IsConnected ↔ w.IsConnected := by
  have heq : ∀ x : α, x ∈ w.support ↔ e x ∈ (w.relabel e).support := fun x ↦ by
    rw [relabel_support, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ e.injective hzx ▸ hz⟩
  let iso : w.supportGraph ≃g (w.relabel e).supportGraph :=
    { toFun := fun u ↦ ⟨e u.1, (heq u.1).mp u.2⟩
      invFun := fun v ↦ ⟨e.symm v.1, (heq (e.symm v.1)).mpr (by simp)⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
      map_rel_iff' := by
        intro u v
        simp only [supportGraph_adj, ne_eq, relabel, List.mem_map]
        have hne : (⟨e u.1, (heq u.1).mp u.2⟩ : (w.relabel e).support) ≠
            ⟨e v.1, (heq v.1).mp v.2⟩ ↔ u ≠ v :=
          not_congr ⟨fun h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
            fun h ↦ Subtype.ext (congrArg e (congrArg Subtype.val h))⟩
        refine and_congr hne ⟨?_, ?_⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hu, hv⟩
          rw [support_permCongr, Finset.mem_map] at hu hv
          obtain ⟨x, hx, hxu⟩ := hu
          obtain ⟨y, hy, hyv⟩ := hv
          exact ⟨a, ha, e.injective hxu ▸ hx, e.injective hyv ▸ hy⟩
        · rintro ⟨a, ha, hu, hv⟩
          refine ⟨Equiv.permCongr e a, ⟨a, ha, rfl⟩, ?_, ?_⟩
          · rw [support_permCongr, Finset.mem_map]; exact ⟨u.1, hu, rfl⟩
          · rw [support_permCongr, Finset.mem_map]; exact ⟨v.1, hv, rfl⟩ }
  exact iso.connected_iff.symm

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma isCycle_sumCongr_one {a : Perm α} (ha : a.IsCycle) :
    (Equiv.Perm.sumCongr a (1 : Perm β)).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := ha
  refine ⟨Sum.inl x, by simpa using hx, fun z hz ↦ ?_⟩
  cases z with
  | inl y =>
    have hy : a y ≠ y := by simpa using hz
    exact Equiv.Perm.sameCycle_sumCongr_inl.mpr (hsame hy)
  | inr y => simp at hz

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma isCycle_one_sumCongr {b : Perm β} (hb : b.IsCycle) :
    (Equiv.Perm.sumCongr (1 : Perm α) b).IsCycle := by
  obtain ⟨y, hy, hsame⟩ := hb
  refine ⟨Sum.inr y, by simpa using hy, fun z hz ↦ ?_⟩
  cases z with
  | inl x => simp at hz
  | inr x =>
    have hx : b x ≠ x := by simpa using hz
    exact Equiv.Perm.sameCycle_sumCongr_inr.mpr (hsame hx)

/-- Disjoint union of two constituent words on `α ⊕ β`. -/
def ConstituentWord.sum (w₁ : ConstituentWord J α) (w₂ : ConstituentWord J β) :
    ConstituentWord J (α ⊕ β) where
  factors :=
    w₁.factors.map (fun a ↦ Equiv.Perm.sumCongr a (1 : Perm β)) ++
    w₂.factors.map (fun b ↦ Equiv.Perm.sumCongr (1 : Perm α) b)
  isCycle := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      exact isCycle_sumCongr_one (w₁.isCycle a ha)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      exact isCycle_one_sumCongr (w₂.isCycle b hb)
  length_mem := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      simpa [Equiv.Perm.card_support_sumCongr] using w₁.length_mem a ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      simpa [Equiv.Perm.card_support_sumCongr] using w₂.length_mem b hb

/-- The factor length of `w₁.sum w₂` is the sum of the factor lengths. -/
@[simp]
theorem ConstituentWord.sum_factors_length (w₁ : ConstituentWord J α) (w₂ : ConstituentWord J β) :
    (w₁.sum w₂).factors.length = w₁.factors.length + w₂.factors.length := by
  simp [sum]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma prod_map_sumCongr_one (l : List (Perm α)) :
    (l.map fun a ↦ Equiv.Perm.sumCongr a (1 : Perm β)).prod =
      Equiv.Perm.sumCongr l.prod (1 : Perm β) := by
  induction l with
  | nil => ext x; cases x <;> rfl
  | cons a ls ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    ext x; cases x <;> rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma prod_map_one_sumCongr (l : List (Perm β)) :
    (l.map fun b ↦ Equiv.Perm.sumCongr (1 : Perm α) b).prod =
      Equiv.Perm.sumCongr (1 : Perm α) l.prod := by
  induction l with
  | nil => ext x; cases x <;> rfl
  | cons b ls ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    ext x; cases x <;> rfl

/-- The value of `w₁.sum w₂` is `Equiv.Perm.sumCongr w₁.val w₂.val`. -/
theorem ConstituentWord.sum_val (w₁ : ConstituentWord J α) (w₂ : ConstituentWord J β) :
    (w₁.sum w₂).val = Equiv.Perm.sumCongr w₁.val w₂.val := by
  rw [val_def, sum, List.prod_append, prod_map_sumCongr_one, prod_map_one_sumCongr,
    val_def, val_def]
  ext x; cases x <;> simp

/-- Resource vectors add under `ConstituentWord.sum`. -/
@[simp]
theorem ConstituentWord.sum_resourceVec (w₁ : ConstituentWord J α) (w₂ : ConstituentWord J β) :
    (w₁.sum w₂).resourceVec = w₁.resourceVec + w₂.resourceVec := by
  ext ℓ
  simp only [resourceVec_apply, resource_def, sum, List.countP_append, List.countP_map,
    Pi.add_apply]
  congr 1 <;> · congr 1; ext x; simp [Equiv.Perm.card_support_sumCongr]

/-- Target-cycle counts add under `ConstituentWord.sum`. -/
theorem ConstituentWord.sum_hasTargetType {w₁ : ConstituentWord J α} {w₂ : ConstituentWord J β}
    {r s₁ s₂ : ℕ} (h₁ : w₁.HasTargetType r s₁) (h₂ : w₂.HasTargetType r s₂) :
    (w₁.sum w₂).HasTargetType r (s₁ + s₂) := by
  rw [hasTargetType_iff, sum_val, Equiv.Perm.cycleType_sumCongr,
    (w₁.hasTargetType_iff r s₁).mp h₁, (w₂.hasTargetType_iff r s₂).mp h₂,
    Multiset.replicate_add]

end RelabelAndSum

section AppendAndGenerators

variable {J : Finset ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- Concatenate two constituent words on the same finite type `α`. -/
def ConstituentWord.append (w₁ w₂ : ConstituentWord J α) : ConstituentWord J α where
  factors := w₁.factors ++ w₂.factors
  isCycle := fun a ha ↦
    (List.mem_append.mp ha).elim (w₁.isCycle a) (w₂.isCycle a)
  length_mem := fun a ha ↦
    (List.mem_append.mp ha).elim (w₁.length_mem a) (w₂.length_mem a)

/-- The value of `w₁.append w₂` is `w₁.val * w₂.val`. -/
@[simp]
theorem ConstituentWord.append_val (w₁ w₂ : ConstituentWord J α) :
    (w₁.append w₂).val = w₁.val * w₂.val := by
  simp [val_def, append]

/-- Resource vectors add under `ConstituentWord.append`. -/
@[simp]
theorem ConstituentWord.append_resourceVec (w₁ w₂ : ConstituentWord J α) :
    (w₁.append w₂).resourceVec = w₁.resourceVec + w₂.resourceVec := by
  ext ℓ
  simp [resourceVec_apply, resource_def, append, List.countP_append]

/-- Supports take unions under `ConstituentWord.append`. -/
theorem ConstituentWord.append_support (w₁ w₂ : ConstituentWord J α) :
    (w₁.append w₂).support = w₁.support ∪ w₂.support := by
  ext x
  simp only [mem_support_iff, append, List.mem_append, Finset.mem_union, or_and_right, exists_or]

/-- If `w₁` and `w₂` have disjoint supports and target types `r ^ s₁` and `r ^ s₂`, then
`w₁.append w₂` has target type `r ^ (s₁ + s₂)`. -/
theorem ConstituentWord.append_disjoint {w₁ w₂ : ConstituentWord J α}
    (hdisj : _root_.Disjoint w₁.support w₂.support) {r s₁ s₂ : ℕ}
    (h₁ : w₁.HasTargetType r s₁) (h₂ : w₂.HasTargetType r s₂) :
    (w₁.append w₂).HasTargetType r (s₁ + s₂) := by
  have hval_disj : Equiv.Perm.Disjoint w₁.val w₂.val :=
    Equiv.Perm.disjoint_iff_disjoint_support.mpr
      (hdisj.mono w₁.val_support_subset w₂.val_support_subset)
  rw [hasTargetType_iff, append_val, hval_disj.cycleType_mul,
    (w₁.hasTargetType_iff r s₁).mp h₁, (w₂.hasTargetType_iff r s₂).mp h₂,
    Multiset.replicate_add]

private lemma cycleFactorsFinset_toList_prod (g : Perm α) :
    g.cycleFactorsFinset.toList.prod = g := by
  have hcomm : (g.cycleFactorsFinset.toList.toFinset : Set (Perm α)).Pairwise
      (Function.onFun Commute id) :=
    fun x hx y hy hxy ↦ g.cycleFactorsFinset_mem_commute
      (Finset.mem_toList.mp (List.mem_toFinset.mp hx))
      (Finset.mem_toList.mp (List.mem_toFinset.mp hy)) hxy
  have hnp := Finset.noncommProd_toFinset g.cycleFactorsFinset.toList id hcomm
    g.cycleFactorsFinset.nodup_toList
  simp only [Finset.toList_toFinset, List.map_id] at hnp
  rw [← hnp, Equiv.Perm.cycleFactorsFinset_noncommProd]

private lemma cycleFactorsFinset_toList_countP (g : Perm α) (ℓ : ℕ) :
    g.cycleFactorsFinset.toList.countP (fun a ↦ #a.support == ℓ) = g.cycleType.count ℓ := by
  have h1 : g.cycleFactorsFinset.toList.countP (fun a ↦ #a.support == ℓ) =
      (g.cycleFactorsFinset.toList.map fun a ↦ #a.support).count ℓ := by
    rw [List.count_eq_countP, List.countP_map]; rfl
  rw [h1, ← Multiset.coe_count, ← Multiset.map_coe, Finset.coe_toList,
    Equiv.Perm.cycleType_def]
  rfl

/-- Expand a list of permutations `gs` into a constituent word by replacing each generator by its
disjoint cycle factors. -/
noncomputable def ConstituentWord.ofGeneratorList (J : Finset ℕ) (gs : List (Perm α))
    (hgs : ∀ g ∈ gs, ∀ ℓ ∈ g.cycleType, ℓ ∈ J) : ConstituentWord J α where
  factors := (gs.map fun g ↦ g.cycleFactorsFinset.toList).flatten
  isCycle := by
    intro a ha
    rw [List.mem_flatten] at ha
    obtain ⟨l, hl, hal⟩ := ha
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hl
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (Finset.mem_toList.mp hal)).1
  length_mem := by
    intro a ha
    rw [List.mem_flatten] at ha
    obtain ⟨l, hl, hal⟩ := ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    have hmem : a ∈ g.cycleFactorsFinset := Finset.mem_toList.mp hal
    have hct : #a.support ∈ g.cycleType := by
      rw [Equiv.Perm.cycleType_def]
      exact Multiset.mem_map.mpr ⟨a, hmem, rfl⟩
    exact hgs g hg #a.support hct

/-- The value of `ofGeneratorList J gs hgs` equals `gs.prod`. -/
theorem ConstituentWord.ofGeneratorList_val (J : Finset ℕ) (gs : List (Perm α))
    (hgs : ∀ g ∈ gs, ∀ ℓ ∈ g.cycleType, ℓ ∈ J) :
    (ConstituentWord.ofGeneratorList J gs hgs).val = gs.prod := by
  rw [val_def, ofGeneratorList, List.prod_flatten, List.map_map]
  have hfun : (List.prod ∘ fun g : Perm α ↦ g.cycleFactorsFinset.toList) = id := by
    funext g
    exact cycleFactorsFinset_toList_prod g
  rw [hfun, List.map_id]

private lemma countP_flatten {γ : Type*} (p : γ → Bool) :
    ∀ L : List (List γ), L.flatten.countP p = (L.map (List.countP p)).sum
  | [] => by simp
  | l :: ls => by simp [List.countP_append, countP_flatten p ls]

/-- The `ℓ`-th coordinate of `(ofGeneratorList J gs hgs).resourceVec` sums the multiplicity of `ℓ`
in the cycle types of the generators `g ∈ gs`. -/
theorem ConstituentWord.ofGeneratorList_resourceVec (J : Finset ℕ) (gs : List (Perm α))
    (hgs : ∀ g ∈ gs, ∀ ℓ ∈ g.cycleType, ℓ ∈ J) (ℓ : J) :
    (ConstituentWord.ofGeneratorList J gs hgs).resourceVec ℓ =
      (gs.map fun g ↦ g.cycleType.count ℓ.1).sum := by
  rw [resourceVec_apply, resource_def, ofGeneratorList, countP_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ ↦ ?_
  exact cycleFactorsFinset_toList_countP g ℓ.1

end AppendAndGenerators

/-- Expanding a list of generators from `cycleClass lam n` yields a constituent word whose value
is `gs.prod` and whose resource vector is `gs.length • (fun ℓ ↦ lam.count ℓ.1)`. -/
theorem ConstituentWord.ofGeneratorList_cycleClass {J : Finset ℕ} {lam : Multiset ℕ} {n : ℕ}
    (hlamJ : ∀ ℓ ∈ lam, ℓ ∈ J) (gs : List (Perm (Fin n)))
    (hgs : ∀ g ∈ gs, g ∈ cycleClass lam n) :
    ∃ w : ConstituentWord J (Fin n),
      w.val = gs.prod ∧ w.resourceVec = gs.length • (fun ℓ : J ↦ lam.count ℓ.1) := by
  have hmem : ∀ g ∈ gs, ∀ ℓ ∈ g.cycleType, ℓ ∈ J := fun g hg ℓ hℓ ↦
    hlamJ ℓ (mem_cycleClass_iff.mp (hgs g hg) ▸ hℓ)
  refine ⟨ConstituentWord.ofGeneratorList J gs hmem, ofGeneratorList_val J gs hmem, ?_⟩
  ext ℓ
  rw [ofGeneratorList_resourceVec, Pi.smul_apply, smul_eq_mul]
  have hmap : (gs.map fun g ↦ g.cycleType.count ℓ.1) = gs.map (fun _ ↦ lam.count ℓ.1) :=
    List.map_congr_left fun g hg ↦ by rw [mem_cycleClass_iff.mp (hgs g hg)]
  rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul]

end ConstituentWordCombinators

end Papers.arxiv_2610_08385
