module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import TauCeti.Data.Sym.Basic

/-!
# Symmetric Words, Links, Off-Diagonal Pairs, and Word Partitions

This module sets up the combinatorics of unordered $k$-words `Sym V k` over a finite ground type
`V` for Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Section 1.2 and auxiliary partitions used in Sections 2, 4, 5, and 6).

## Main declarations

- Word concatenation and single-letter extension: `symConcat`, `symSingleton`, `symPrepend`,
  `IsSubword`, `symOne`.
- Set operations and links: `symOn`, `symMul`, `symSlice`, `symLift`, `symLink`, `symLinkOne`,
  `suppSet`, `supp`.
- Off-diagonal pairs and diagonal identification for `k = 2`: `symPair`, `IsOffDiag`,
  `offDiagSet`, `diagSetSym`, `offDiagSym`, `diagEquiv`, `offDiagSymEquiv`.
- Cardinality and partition identities: `ncard_symOn`, `ncard_symSlice`, `symOn_insert_eq_union`,
  `symOn_compl_union_symLift`, `symLift_partition_three`, `symOn_three_partition`, and `binomDiff`
  Pascal/duality identities.
-/

@[expose] public section

open Set Function

namespace Papers.arxiv_2607_06228

section ConcatSubword

variable {V : Type*} {i j k : ℕ}

/-- Concatenation $\alpha \cdot \beta \in \mathrm{Sym}_k(V)$ of $\alpha \in \mathrm{Sym}_i(V)$
and $\beta \in \mathrm{Sym}_j(V)$ along `h : i + j = k`. -/
def symConcat (h : i + j = k) (α : Sym V i) (β : Sym V j) : Sym V k :=
  ⟨(α : Multiset V) + (β : Multiset V), by rw [Multiset.card_add, Sym.card_coe, Sym.card_coe, h]⟩

@[simp]
lemma coe_symConcat (h : i + j = k) (α : Sym V i) (β : Sym V j) :
    (symConcat h α β : Multiset V) = (α : Multiset V) + (β : Multiset V) := rfl

@[simp]
lemma mem_symConcat {h : i + j = k} {α : Sym V i} {β : Sym V j} {v : V} :
    v ∈ symConcat h α β ↔ v ∈ α ∨ v ∈ β := by
  change v ∈ (symConcat h α β : Multiset V) ↔ _
  simp [Sym.mem_coe]

@[simp]
lemma symConcat_inj_right (h : i + j = k) (α : Sym V i) {β₁ β₂ : Sym V j} :
    symConcat h α β₁ = symConcat h α β₂ ↔ β₁ = β₂ := by
  simp only [← Sym.coe_inj, coe_symConcat, add_right_inj]

@[simp]
lemma symConcat_inj_left (h : i + j = k) {α₁ α₂ : Sym V i} (β : Sym V j) :
    symConcat h α₁ β = symConcat h α₂ β ↔ α₁ = α₂ := by
  simp only [← Sym.coe_inj, coe_symConcat, add_left_inj]

lemma symConcat_comm (h₁ : i + j = k) (h₂ : j + i = k) (α : Sym V i) (β : Sym V j) :
    symConcat h₁ α β = symConcat h₂ β α :=
  Sym.ext (add_comm _ _)

lemma symConcat_assoc {a b c ab bc abc : ℕ} (hab : a + b = ab) (habc : ab + c = abc)
    (hbc : b + c = bc) (habc' : a + bc = abc) (α : Sym V a) (β : Sym V b) (γ : Sym V c) :
    symConcat habc (symConcat hab α β) γ = symConcat habc' α (symConcat hbc β γ) :=
  Sym.ext (add_assoc _ _ _)

@[simp]
lemma symConcat_zero_left (h : 0 + k = k) (α : Sym V 0) (β : Sym V k) :
    symConcat h α β = β := by
  ext
  simp [Sym.eq_nil_of_card_zero α]

@[simp]
lemma symConcat_zero_right (h : k + 0 = k) (α : Sym V k) (β : Sym V 0) :
    symConcat h α β = α := by
  ext
  simp [Sym.eq_nil_of_card_zero β]

lemma symConcat_eq_append (α : Sym V i) (β : Sym V j) :
    symConcat rfl α β = α.append β := rfl

/-- Computable singleton 1-word `{v} : Sym V 1`, coinciding with `Sym.oneEquiv v`. -/
def symSingleton (v : V) : Sym V 1 :=
  ⟨{v}, Multiset.card_singleton v⟩

lemma symSingleton_eq_oneEquiv (v : V) : symSingleton v = Sym.oneEquiv v := rfl

private lemma coe_oneEquiv_apply (v : V) : (Sym.oneEquiv v : Multiset V) = {v} := rfl

@[simp]
lemma coe_symSingleton (v : V) : (symSingleton v : Multiset V) = {v} := rfl

@[simp]
lemma mem_symSingleton {u v : V} : u ∈ symSingleton v ↔ u = v := by
  change u ∈ (symSingleton v : Multiset V) ↔ u = v
  rw [coe_symSingleton, Multiset.mem_singleton]

/-- Appends a single letter $v \in V$ to $\tau \in \mathrm{Sym}_{k-1}(V)$ to form
$\tau \cdot v \in \mathrm{Sym}_k(V)$ when $1 \le k$. -/
def symPrepend (hk : 1 ≤ k) (τ : Sym V (k - 1)) (v : V) : Sym V k :=
  symConcat (Nat.sub_add_cancel hk) τ (symSingleton v)

lemma symPrepend_eq_symConcat (hk : 1 ≤ k) (τ : Sym V (k - 1)) (v : V) :
    symPrepend hk τ v = symConcat (Nat.sub_add_cancel hk) τ (Sym.oneEquiv v) := rfl

@[simp]
lemma coe_symPrepend (hk : 1 ≤ k) (τ : Sym V (k - 1)) (v : V) :
    (symPrepend hk τ v : Multiset V) = v ::ₘ (τ : Multiset V) := by
  rw [symPrepend, coe_symConcat, coe_symSingleton, add_comm, Multiset.singleton_add]

@[simp]
lemma mem_symPrepend (hk : 1 ≤ k) {τ : Sym V (k - 1)} {u v : V} :
    u ∈ symPrepend hk τ v ↔ u = v ∨ u ∈ τ := by
  change u ∈ (symPrepend hk τ v : Multiset V) ↔ _
  simp

lemma symPrepend_injective (hk : 1 ≤ k) (τ : Sym V (k - 1)) :
    Injective (symPrepend hk τ) := fun _ _ h ↦ by
  simpa only [← Sym.coe_inj, coe_symPrepend, Multiset.cons_inj_left] using h

@[simp]
lemma symPrepend_inj (hk : 1 ≤ k) (τ : Sym V (k - 1)) {u v : V} :
    symPrepend hk τ u = symPrepend hk τ v ↔ u = v :=
  (symPrepend_injective hk τ).eq_iff

lemma symPrepend_comm_swap (hk : 1 ≤ k) (hk2 : 1 ≤ k - 1) (α : Sym V (k - 1 - 1)) (u v : V) :
    symPrepend hk (symPrepend hk2 α u) v = symPrepend hk (symPrepend hk2 α v) u := by
  ext
  simp [Multiset.cons_swap]

/-- `α` is a subword of `β` ($\alpha \mid \beta$) if `(α : Multiset V) ≤ (β : Multiset V)`. -/
def IsSubword (α : Sym V i) (β : Sym V k) : Prop :=
  (α : Multiset V) ≤ (β : Multiset V)

instance [DecidableEq V] (α : Sym V i) (β : Sym V k) : Decidable (IsSubword α β) :=
  inferInstanceAs (Decidable ((α : Multiset V) ≤ (β : Multiset V)))

lemma isSubword_def (α : Sym V i) (β : Sym V k) :
    IsSubword α β ↔ (α : Multiset V) ≤ (β : Multiset V) := Iff.rfl

@[simp]
lemma isSubword_refl (α : Sym V k) : IsSubword α α := le_rfl

lemma IsSubword.trans {a : Sym V i} {b : Sym V j} {c : Sym V k}
    (hab : IsSubword a b) (hbc : IsSubword b c) : IsSubword a c :=
  le_trans hab hbc

lemma IsSubword.mem {a : Sym V i} {b : Sym V k} {v : V} (hv : v ∈ a) (h : IsSubword a b) :
    v ∈ b :=
  Multiset.mem_of_le h hv

@[simp]
lemma isSubword_zero (α : Sym V 0) (β : Sym V k) : IsSubword α β := by
  rw [isSubword_def, Sym.eq_nil_of_card_zero α, Sym.coe_nil]
  exact Multiset.zero_le _

lemma isSubword_symConcat_left (h : i + j = k) (α : Sym V i) (β : Sym V j) :
    IsSubword α (symConcat h α β) := by
  rw [isSubword_def, coe_symConcat]
  exact Multiset.le_add_right _ _

lemma isSubword_symConcat_right (h : i + j = k) (α : Sym V i) (β : Sym V j) :
    IsSubword β (symConcat h α β) := by
  rw [isSubword_def, coe_symConcat]
  exact Multiset.le_add_left _ _

lemma isSubword_symPrepend_left (hk : 1 ≤ k) (τ : Sym V (k - 1)) (v : V) :
    IsSubword τ (symPrepend hk τ v) :=
  isSubword_symConcat_left _ τ (symSingleton v)

lemma isSubword_iff_exists_symConcat (hi : i ≤ k) {α : Sym V i} {β : Sym V k} :
    IsSubword α β ↔ ∃ γ : Sym V (k - i), symConcat (Nat.add_sub_of_le hi) α γ = β := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp h
    have hmcard : Multiset.card m = k - i := by
      have hcard := congrArg Multiset.card hm
      rw [Sym.card_coe, Multiset.card_add, Sym.card_coe] at hcard
      omega
    exact ⟨⟨m, hmcard⟩, Sym.ext hm.symm⟩
  · rintro ⟨γ, rfl⟩
    exact isSubword_symConcat_left _ α γ

lemma isSubword_iff_exists_symPrepend (hk : 1 ≤ k) {τ : Sym V (k - 1)} {e : Sym V k} :
    IsSubword τ e ↔ ∃ v : V, symPrepend hk τ v = e := by
  rw [isSubword_iff_exists_symConcat (Nat.sub_le k 1)]
  constructor
  · rintro ⟨γ, rfl⟩
    have hcard : k - (k - 1) = 1 := by omega
    refine ⟨Sym.oneEquiv.symm (Sym.cast hcard γ), Sym.ext ?_⟩
    rw [symPrepend, coe_symConcat, coe_symConcat, coe_symSingleton, ← coe_oneEquiv_apply,
      Equiv.apply_symm_apply, Sym.coe_cast]
  · rintro ⟨v, rfl⟩
    have hcard : 1 = k - (k - 1) := by omega
    refine ⟨Sym.cast hcard (symSingleton v), Sym.ext ?_⟩
    rw [coe_symConcat, Sym.coe_cast, symPrepend, coe_symConcat]

lemma IsSubword.eq_of_card_eq {α β : Sym V k} (h : IsSubword α β) : α = β :=
  Sym.ext (Multiset.eq_of_le_of_card_le h (by simp))

lemma IsSubword.count_le [DecidableEq V] {α : Sym V i} {β : Sym V k}
    (h : IsSubword α β) (v : V) :
    Multiset.count v (α : Multiset V) ≤ Multiset.count v (β : Multiset V) :=
  Multiset.count_le_of_le v h

end ConcatSubword

section SetsAndLinks

variable {V : Type*} {i j k : ℕ}

/-- The set $\mathrm{Sym}_k(X) \subseteq \mathrm{Sym}_k(V)$ of unordered $k$-words whose
letters lie in `X`. -/
def symOn (X : Set V) (k : ℕ) : Set (Sym V k) :=
  { s | ∀ v ∈ s, v ∈ X }

@[simp]
lemma mem_symOn {X : Set V} {s : Sym V k} : s ∈ symOn X k ↔ ∀ v ∈ s, v ∈ X := Iff.rfl

@[simp]
lemma symOn_univ (k : ℕ) : symOn (Set.univ : Set V) k = Set.univ := by
  ext; simp

@[simp]
lemma symOn_zero (X : Set V) : symOn X 0 = Set.univ := by
  ext s
  simp [Sym.eq_nil_of_card_zero s]

lemma symOn_empty (hk : 0 < k) : symOn (∅ : Set V) k = ∅ := by
  ext s
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨v, hv⟩ := Sym.exists_mem s
  simp only [mem_symOn, mem_empty_iff_false, imp_false, iff_false, not_forall, not_not]
  exact ⟨v, hv⟩

lemma symOn_mono {X Y : Set V} (h : X ⊆ Y) (k : ℕ) : symOn X k ⊆ symOn Y k :=
  fun _ hs v hv ↦ h (hs v hv)

lemma symOn_inter (X Y : Set V) (k : ℕ) : symOn (X ∩ Y) k = symOn X k ∩ symOn Y k := by
  ext s
  simp [forall_and]

/-- Lifting `X : Set V` to a subset of `Sym V 1`. -/
def symOne (X : Set V) : Set (Sym V 1) :=
  symSingleton '' X

@[simp]
lemma mem_symOne {X : Set V} {s : Sym V 1} :
    s ∈ symOne X ↔ ∃ v ∈ X, symSingleton v = s := Iff.rfl

@[simp]
lemma symOne_univ : symOne (Set.univ : Set V) = Set.univ :=
  Set.image_univ_of_surjective fun s ↦ ⟨Sym.oneEquiv.symm s, Sym.oneEquiv.apply_symm_apply s⟩

@[simp]
lemma symOn_one_eq (X : Set V) : symOn X 1 = symOne X := by
  ext s
  constructor
  · intro hs
    obtain ⟨v, rfl⟩ := Sym.oneEquiv.surjective s
    exact ⟨v, hs v (by simp), rfl⟩
  · rintro ⟨v, hv, rfl⟩ u hu
    simp_all

/-- Setwise word concatenation $A \cdot B \subseteq \mathrm{Sym}_k(V)$. -/
def symMul (h : i + j = k) (A : Set (Sym V i)) (B : Set (Sym V j)) : Set (Sym V k) :=
  { s | ∃ α ∈ A, ∃ β ∈ B, symConcat h α β = s }

lemma symMul_def (h : i + j = k) (A : Set (Sym V i)) (B : Set (Sym V j)) :
    symMul h A B = { s | ∃ α ∈ A, ∃ β ∈ B, symConcat h α β = s } := rfl

@[simp]
lemma mem_symMul {h : i + j = k} {A : Set (Sym V i)} {B : Set (Sym V j)} {s : Sym V k} :
    s ∈ symMul h A B ↔ ∃ α ∈ A, ∃ β ∈ B, symConcat h α β = s := Iff.rfl

lemma symMul_mono {h : i + j = k} {A₁ A₂ : Set (Sym V i)} {B₁ B₂ : Set (Sym V j)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : symMul h A₁ B₁ ⊆ symMul h A₂ B₂ :=
  fun _ ⟨α, hα, β, hβ, heq⟩ ↦ ⟨α, hA hα, β, hB hβ, heq⟩

lemma symMul_comm (h₁ : i + j = k) (h₂ : j + i = k) (A : Set (Sym V i)) (B : Set (Sym V j)) :
    symMul h₁ A B = symMul h₂ B A := by
  ext s
  simp only [mem_symMul]
  constructor <;> rintro ⟨α, hα, β, hβ, rfl⟩
  · exact ⟨β, hβ, α, hα, symConcat_comm h₂ h₁ β α⟩
  · exact ⟨β, hβ, α, hα, symConcat_comm h₁ h₂ β α⟩

/-- Slice $\tau \cdot X \subseteq \mathrm{Sym}_k(V)$ for $\tau \in \mathrm{Sym}_{k-1}(V)$
and $X \subseteq V$. -/
def symSlice (hk : 1 ≤ k) (τ : Sym V (k - 1)) (X : Set V) : Set (Sym V k) :=
  symPrepend hk τ '' X

lemma symSlice_def (hk : 1 ≤ k) (τ : Sym V (k - 1)) (X : Set V) :
    symSlice hk τ X = symPrepend hk τ '' X := rfl

@[simp]
lemma mem_symSlice (hk : 1 ≤ k) {τ : Sym V (k - 1)} {X : Set V} {e : Sym V k} :
    e ∈ symSlice hk τ X ↔ ∃ v ∈ X, symPrepend hk τ v = e := Iff.rfl

lemma symSlice_eq_symMul (hk : 1 ≤ k) (τ : Sym V (k - 1)) (X : Set V) :
    symSlice hk τ X = symMul (Nat.sub_add_cancel hk) {τ} (symOne X) := by
  ext e
  simp only [mem_symSlice, mem_symMul, mem_singleton_iff, mem_symOne]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨τ, rfl, symSingleton v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨α, rfl, β, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

lemma symSlice_univ_eq_symMul (hk : 1 ≤ k) (τ : Sym V (k - 1)) :
    symSlice hk τ Set.univ = symMul (Nat.sub_add_cancel hk) {τ} Set.univ := by
  rw [symSlice_eq_symMul, symOne_univ]

lemma symPrepend_mem_symSlice_iff (hk : 1 ≤ k) {τ : Sym V (k - 1)} {X : Set V} {v : V} :
    symPrepend hk τ v ∈ symSlice hk τ X ↔ v ∈ X :=
  (symPrepend_injective hk τ).mem_set_image

lemma mem_symSlice_univ_iff (hk : 1 ≤ k) {τ : Sym V (k - 1)} {e : Sym V k} :
    e ∈ symSlice hk τ Set.univ ↔ IsSubword τ e := by
  rw [isSubword_iff_exists_symPrepend hk]
  simp

/-- Ideal $X \cdot \mathrm{Sym}_{k-1}(V) \subseteq \mathrm{Sym}_k(V)$ of words containing
at least one letter in $X \subseteq V$. -/
def symLift (hk : 1 ≤ k) (X : Set V) : Set (Sym V k) :=
  symMul (Nat.add_sub_cancel' hk) (symOne X) Set.univ

@[simp]
lemma mem_symLift (hk : 1 ≤ k) {X : Set V} {s : Sym V k} :
    s ∈ symLift hk X ↔ ∃ v ∈ s, v ∈ X := by
  classical
  constructor
  · rintro ⟨α, ⟨v, hv, rfl⟩, β, -, rfl⟩
    exact ⟨v, mem_symConcat.mpr (Or.inl (by simp)), hv⟩
  · rintro ⟨v, hv, hvX⟩
    have hv' : v ∈ (s : Multiset V) := Sym.mem_coe.mpr hv
    have hcard : Multiset.card ((s : Multiset V).erase v) = k - 1 := by
      rw [Multiset.card_erase_of_mem hv', Sym.card_coe, Nat.pred_eq_sub_one]
    refine ⟨symSingleton v, ⟨v, hvX, rfl⟩, Sym.mk _ hcard, mem_univ _, Sym.ext ?_⟩
    rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
    exact Multiset.cons_erase hv'

lemma symLift_mono (hk : 1 ≤ k) {X Y : Set V} (h : X ⊆ Y) :
    symLift hk X ⊆ symLift hk Y := by
  intro s hs
  obtain ⟨v, hvs, hvX⟩ := (mem_symLift hk).mp hs
  exact (mem_symLift hk).mpr ⟨v, hvs, h hvX⟩

lemma symLift_singleton_eq_symMul (hk : 1 ≤ k) (v : V) (B : Set (Sym V (k - 1))) :
    symMul (Nat.add_sub_cancel' hk) (symOne {v}) B =
      (fun β ↦ symPrepend hk β v) '' B := by
  ext e
  simp only [mem_symMul, mem_symOne, mem_singleton_iff, mem_image]
  constructor
  · rintro ⟨α, ⟨u, rfl, rfl⟩, β, hβ, rfl⟩
    exact ⟨β, hβ, symConcat_comm _ _ _ _⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨symSingleton v, ⟨v, rfl, rfl⟩, β, hβ, symConcat_comm _ _ _ _⟩

/-- General link $\mathrm{lk}(\alpha, E) = \{\beta \in \mathrm{Sym}_{k-i}(V) \mid
\alpha \cdot \beta \in E\}$. -/
def symLink (h : i ≤ k) (α : Sym V i) (E : Set (Sym V k)) : Set (Sym V (k - i)) :=
  { β | symConcat (Nat.add_sub_of_le h) α β ∈ E }

@[simp]
lemma mem_symLink (h : i ≤ k) {α : Sym V i} {E : Set (Sym V k)} {β : Sym V (k - i)} :
    β ∈ symLink h α E ↔ symConcat (Nat.add_sub_of_le h) α β ∈ E := Iff.rfl

/-- Vertex link $\mathrm{lk}(\tau, E) = \{v \in V \mid \tau \cdot v \in E\}$ for
$\tau \in \mathrm{Sym}_{k-1}(V)$. -/
def symLinkOne (hk : 1 ≤ k) (τ : Sym V (k - 1)) (E : Set (Sym V k)) : Set V :=
  { v | symPrepend hk τ v ∈ E }

@[simp]
lemma mem_symLinkOne (hk : 1 ≤ k) {τ : Sym V (k - 1)} {E : Set (Sym V k)} {v : V} :
    v ∈ symLinkOne hk τ E ↔ symPrepend hk τ v ∈ E := Iff.rfl

@[simp]
lemma symLinkOne_empty (hk : 1 ≤ k) (τ : Sym V (k - 1)) :
    symLinkOne hk τ ∅ = ∅ := rfl

lemma symLinkOne_mono (hk : 1 ≤ k) (τ : Sym V (k - 1)) {E₁ E₂ : Set (Sym V k)}
    (h : E₁ ⊆ E₂) : symLinkOne hk τ E₁ ⊆ symLinkOne hk τ E₂ :=
  fun _ hv ↦ h hv

lemma symLinkOne_union (hk : 1 ≤ k) (τ : Sym V (k - 1)) (E₁ E₂ : Set (Sym V k)) :
    symLinkOne hk τ (E₁ ∪ E₂) = symLinkOne hk τ E₁ ∪ symLinkOne hk τ E₂ := rfl

lemma symLinkOne_inter (hk : 1 ≤ k) (τ : Sym V (k - 1)) (E₁ E₂ : Set (Sym V k)) :
    symLinkOne hk τ (E₁ ∩ E₂) = symLinkOne hk τ E₁ ∩ symLinkOne hk τ E₂ := rfl

@[simp]
lemma symLinkOne_insert (hk : 1 ≤ k) (τ : Sym V (k - 1)) (v : V) (E : Set (Sym V k)) :
    symLinkOne hk τ (insert (symPrepend hk τ v) E) = insert v (symLinkOne hk τ E) := by
  ext u
  simp [symPrepend_inj]

lemma symLinkOne_insert_of_not_isSubword (hk : 1 ≤ k) {τ : Sym V (k - 1)} {e : Sym V k}
    (he : ¬ IsSubword τ e) (E : Set (Sym V k)) :
    symLinkOne hk τ (insert e E) = symLinkOne hk τ E := by
  ext u
  simp only [mem_symLinkOne, mem_insert_iff]
  constructor
  · rintro (hu | hu)
    · exfalso
      exact he ((isSubword_iff_exists_symPrepend hk).mpr ⟨u, hu⟩)
    · exact hu
  · exact Or.inr

@[simp]
lemma symSlice_symLinkOne (hk : 1 ≤ k) (τ : Sym V (k - 1)) (E : Set (Sym V k)) :
    symSlice hk τ (symLinkOne hk τ E) = E ∩ symSlice hk τ Set.univ := by
  ext e
  simp only [mem_symSlice, mem_symLinkOne, mem_inter_iff, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, v, rfl⟩
  · rintro ⟨he, v, rfl⟩
    exact ⟨v, he, rfl⟩

@[simp]
lemma symLinkOne_symSlice (hk : 1 ≤ k) (τ : Sym V (k - 1)) (X : Set V) :
    symLinkOne hk τ (symSlice hk τ X) = X := by
  ext v
  simp

@[simp]
lemma symLinkOne_union_compl_symSlice (hk : 1 ≤ k) (τ : Sym V (k - 1)) (F : Set (Sym V k)) :
    symLinkOne hk τ (F ∪ (symSlice hk τ Set.univ)ᶜ) = symLinkOne hk τ F := by
  ext v
  simp

lemma symLinkOne_eq_empty_iff (hk : 1 ≤ k) {τ : Sym V (k - 1)} {E : Set (Sym V k)} :
    symLinkOne hk τ E = ∅ ↔ Disjoint E (symSlice hk τ Set.univ) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← symSlice_symLinkOne hk τ E]
  constructor
  · intro h
    rw [h]
    simp [symSlice]
  · intro h
    ext v
    have : symPrepend hk τ v ∈ symSlice hk τ (symLinkOne hk τ E) ↔
        symPrepend hk τ v ∈ (∅ : Set (Sym V k)) := by rw [h]
    simpa [symPrepend_mem_symSlice_iff] using this

lemma symLinkOne_eq_empty_iff_not_isSubword (hk : 1 ≤ k) {τ : Sym V (k - 1)} {E : Set (Sym V k)} :
    symLinkOne hk τ E = ∅ ↔ ∀ e ∈ E, ¬ IsSubword τ e := by
  rw [symLinkOne_eq_empty_iff hk, Set.disjoint_left]
  simp_rw [mem_symSlice_univ_iff hk]

lemma symLinkOne_eq_symLink (hk : 1 ≤ k) (τ : Sym V (k - 1)) (E : Set (Sym V k)) :
    symOne (symLinkOne hk τ E) =
      Sym.cast (by omega : k - (k - 1) = 1) '' symLink (Nat.sub_le k 1) τ E := by
  ext s
  have h1 : k - (k - 1) = 1 := by omega
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Sym.cast h1.symm (symSingleton v), ?_, Sym.ext rfl⟩
    have heq : symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ
        (Sym.cast h1.symm (symSingleton v)) = symPrepend hk τ v := by
      apply Sym.ext
      rw [coe_symConcat, Sym.coe_cast, symPrepend, coe_symConcat]
    change symConcat _ τ (Sym.cast h1.symm (symSingleton v)) ∈ E
    rw [heq]
    exact hv
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨Sym.oneEquiv.symm (Sym.cast h1 β), ?_, Sym.ext ?_⟩
    · have heq : symPrepend hk τ (Sym.oneEquiv.symm (Sym.cast h1 β)) =
          symConcat (Nat.add_sub_of_le (Nat.sub_le k 1)) τ β := by
        apply Sym.ext
        rw [symPrepend, coe_symConcat, coe_symConcat, coe_symSingleton, ← coe_oneEquiv_apply,
          Equiv.apply_symm_apply, Sym.coe_cast]
      change symPrepend hk τ (Sym.oneEquiv.symm (Sym.cast h1 β)) ∈ E
      rw [heq]
      exact hβ
    · rw [coe_symSingleton, ← coe_oneEquiv_apply, Equiv.apply_symm_apply, Sym.coe_cast]

/-- Support set $\mathrm{supp}(\alpha) \subseteq V$ of distinct letters appearing in $\alpha$. -/
def suppSet (s : Sym V k) : Set V := { v | v ∈ s }

@[simp]
lemma mem_suppSet {s : Sym V k} {v : V} : v ∈ suppSet s ↔ v ∈ s := Iff.rfl

/-- Support `Finset` of distinct letters appearing in `s`. -/
def supp [DecidableEq V] (s : Sym V k) : Finset V := s.1.toFinset

@[simp]
lemma mem_supp [DecidableEq V] {s : Sym V k} {v : V} : v ∈ supp s ↔ v ∈ s := by
  simp [supp, Sym.mem_coe]

@[simp]
lemma coe_supp [DecidableEq V] (s : Sym V k) : (supp s : Set V) = suppSet s := by
  ext; simp

lemma ncard_supp_le (s : Sym V k) : (suppSet s).ncard ≤ k := by
  classical
  rw [← coe_supp s, Set.ncard_coe_finset]
  calc
    (supp s).card ≤ Multiset.card (s : Multiset V) := Multiset.toFinset_card_le _
    _ = k := Sym.card_coe

@[simp]
lemma ncard_supp_replicate {v : V} (hk : 1 ≤ k) : (suppSet (Sym.replicate k v)).ncard = 1 := by
  have hsupp : suppSet (Sym.replicate k v) = {v} := by
    ext u
    simp [Nat.ne_of_gt hk]
  rw [hsupp, Set.ncard_singleton]

lemma ncard_supp_ge_two_iff (hk : 1 ≤ k) {s : Sym V k} :
    2 ≤ (suppSet s).ncard ↔ ¬ ∃ a : V, s = Sym.replicate k a := by
  classical
  have hfin : (suppSet s).Finite := by
    rw [← coe_supp s]
    exact Finset.finite_toSet _
  constructor
  · rintro h ⟨a, rfl⟩
    rw [ncard_supp_replicate hk] at h
    omega
  · intro h
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    subst hm
    obtain ⟨a, ha⟩ := Sym.exists_mem s
    have hpos : 0 < (suppSet s).ncard := (Set.ncard_pos hfin).mpr ⟨a, ha⟩
    by_contra hlt
    have hcard1 : (suppSet s).ncard = 1 := by omega
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hcard1
    refine h ⟨b, Sym.eq_replicate.mpr fun u hu ↦ ?_⟩
    have : u ∈ ({b} : Set V) := hb ▸ hu
    exact this

end SetsAndLinks

section OffDiag

variable {V : Type*}

/-- Canonical unordered 2-word `symPair u v = u ::ₛ v ::ₛ Sym.nil`. -/
def symPair (u v : V) : Sym V 2 :=
  u ::ₛ v ::ₛ Sym.nil

@[simp]
lemma coe_symPair (u v : V) : (symPair u v : Multiset V) = {u, v} := rfl

@[simp]
lemma mem_symPair {a u v : V} : a ∈ symPair u v ↔ a = u ∨ a = v := by
  simp [symPair]

lemma symPair_comm (u v : V) : symPair u v = symPair v u :=
  Sym.cons_swap u v Sym.nil

@[simp]
lemma symPair_self (u : V) : symPair u u = Sym.replicate 2 u := rfl

lemma sym2_equivSym_mk (u v : V) : Sym2.equivSym V s(u, v) = symPair u v := rfl

/-- Predicate selecting off-diagonal 2-words in $\binom{V}{2} \subset \mathrm{Sym}_2(V)$. -/
def IsOffDiag (e : Sym V 2) : Prop :=
  ¬ ∃ a : V, e = Sym.replicate 2 a

lemma isOffDiag_iff_exists_ne {e : Sym V 2} :
    IsOffDiag e ↔ ∃ u v : V, u ≠ v ∧ e = symPair u v := by
  obtain ⟨u, r, rfl⟩ := Sym.exists_eq_cons_of_succ e
  obtain ⟨v, t, rfl⟩ := Sym.exists_eq_cons_of_succ r
  rw [Sym.eq_nil_of_card_zero t]
  constructor
  · intro h
    have huv : u ≠ v := by
      rintro rfl
      exact h ⟨u, rfl⟩
    exact ⟨u, v, huv, rfl⟩
  · rintro ⟨u', v', huv', h⟩ ⟨a, ha⟩
    have ha1 : u' ∈ Sym.replicate 2 a := by rw [← ha, h]; exact Sym.mem_cons_self _ _
    have ha2 : v' ∈ Sym.replicate 2 a := by rw [← ha, h]; simp [symPair]
    exact huv' ((Sym.mem_replicate.mp ha1).2.trans (Sym.mem_replicate.mp ha2).2.symm)

@[simp]
lemma isOffDiag_symPair_iff {u v : V} : IsOffDiag (symPair u v) ↔ u ≠ v := by
  rw [isOffDiag_iff_exists_ne]
  constructor
  · rintro ⟨a, b, hab, h⟩ rfl
    have ha : a ∈ symPair u u := by rw [h]; exact Sym.mem_cons_self _ _
    have hb : b ∈ symPair u u := by rw [h]; simp [symPair]
    have hau : a = u := by simpa using ha
    have hbu : b = u := by simpa using hb
    exact hab (hau.trans hbu.symm)
  · intro huv
    exact ⟨u, v, huv, rfl⟩

lemma isOffDiag_iff_not_isDiag {e : Sym V 2} :
    IsOffDiag e ↔ ¬ ((Sym2.equivSym V).symm e).IsDiag := by
  obtain ⟨z, rfl⟩ := (Sym2.equivSym V).surjective e
  induction z using Sym2.ind with
  | _ u v =>
    rw [Equiv.symm_apply_apply, sym2_equivSym_mk, isOffDiag_symPair_iff, Sym2.mk_isDiag_iff]

lemma isOffDiag_iff_ncard_supp {e : Sym V 2} :
    IsOffDiag e ↔ (suppSet e).ncard = 2 := by
  have hle : (suppSet e).ncard ≤ 2 := ncard_supp_le e
  rw [IsOffDiag, ← ncard_supp_ge_two_iff (k := 2) (by omega)]
  omega

/-- Subset $\binom{V}{2} \subseteq \mathrm{Sym}_2(V)$ of off-diagonal 2-words. -/
def offDiagSet (V : Type*) : Set (Sym V 2) := { e | IsOffDiag e }

/-- Diagonal complement $\mathrm{Sym}_2(V) \setminus \binom{V}{2}$ of repeated 2-words. -/
def diagSetSym (V : Type*) : Set (Sym V 2) := { e | ∃ a : V, e = Sym.replicate 2 a }

lemma diagSetSym_eq_compl_offDiagSet (V : Type*) : diagSetSym V = (offDiagSet V)ᶜ := by
  ext e
  simp [diagSetSym, offDiagSet, IsOffDiag]

@[simp]
lemma mem_offDiagSet {e : Sym V 2} : e ∈ offDiagSet V ↔ IsOffDiag e := Iff.rfl

@[simp]
lemma mem_diagSetSym {e : Sym V 2} : e ∈ diagSetSym V ↔ ∃ a : V, e = Sym.replicate 2 a := Iff.rfl

/-- Subtype $\binom{V}{2}$ of unordered pairs of distinct elements of `V`. -/
def offDiagSym (V : Type*) : Type _ :=
  { e : Sym V 2 // IsOffDiag e }

instance [DecidableEq V] : DecidableEq (offDiagSym V) :=
  inferInstanceAs (DecidableEq { e : Sym V 2 // IsOffDiag e })

instance [Fintype V] [DecidableEq V] : Fintype (offDiagSym V) :=
  let instDec : DecidablePred (IsOffDiag : Sym V 2 → Prop) :=
    fun e ↦ decidable_of_iff (¬ ((Sym2.equivSym V).symm e).IsDiag) isOffDiag_iff_not_isDiag.symm
  @Subtype.fintype (Sym V 2) IsOffDiag instDec inferInstance

/-- Canonical equivalence between `V` and diagonal 2-words `diagSetSym V`. -/
noncomputable def diagEquiv (V : Type*) : V ≃ diagSetSym V where
  toFun v := ⟨Sym.replicate 2 v, v, rfl⟩
  invFun s := (Sym.exists_mem s.1).choose
  left_inv v := by
    have hv : (Sym.exists_mem (Sym.replicate 2 v)).choose ∈ Sym.replicate 2 v :=
      (Sym.exists_mem _).choose_spec
    exact (Sym.mem_replicate.mp hv).2
  right_inv s := by
    rcases s with ⟨e, a, rfl⟩
    have ha : (Sym.exists_mem (Sym.replicate 2 a)).choose ∈ Sym.replicate 2 a :=
      (Sym.exists_mem _).choose_spec
    have heq : (Sym.exists_mem (Sym.replicate 2 a)).choose = a := (Sym.mem_replicate.mp ha).2
    exact Subtype.ext (by simp [heq])

/-- Equivalence identifying `offDiagSym V` with Mathlib's non-diagonal `Sym2 V` subtype. -/
def offDiagSymEquiv (V : Type*) : offDiagSym V ≃ { e : Sym2 V // ¬ e.IsDiag } where
  toFun s := ⟨(Sym2.equivSym V).symm s.1, isOffDiag_iff_not_isDiag.mp s.2⟩
  invFun e := ⟨Sym2.equivSym V e.1, by simpa [isOffDiag_iff_not_isDiag] using e.2⟩
  left_inv s := Subtype.ext ((Sym2.equivSym V).apply_symm_apply s.1)
  right_inv e := Subtype.ext ((Sym2.equivSym V).symm_apply_apply e.1)

lemma offDiagSet_inter_symOn (X : Set V) :
    offDiagSet V ∩ symOn X 2 = Subtype.val '' (Subtype.val ⁻¹' symOn X 2 : Set (offDiagSym V)) := by
  ext e
  constructor
  · rintro ⟨he1, he2⟩
    exact ⟨⟨e, he1⟩, he2, rfl⟩
  · rintro ⟨⟨e, he1⟩, he2, rfl⟩
    exact ⟨he1, he2⟩

end OffDiag

section CardinalsAndPartitions

variable {V : Type*} {k : ℕ}

/-- Equivalence between `Sym X k` and `symOn X k`. -/
noncomputable def symOnEquiv (X : Set V) (k : ℕ) : Sym X k ≃ symOn X k where
  toFun s := ⟨Sym.map Subtype.val s, fun v hv ↦ by
    obtain ⟨u, -, rfl⟩ := Sym.mem_map.mp hv
    exact u.2⟩
  invFun s := Sym.map (fun u : { v // v ∈ s.1 } ↦ ⟨u.1, s.2 u.1 u.2⟩) s.1.attach
  left_inv s := by
    apply Sym.coe_injective
    apply Multiset.map_injective Subtype.coe_injective
    rw [← Sym.coe_map, ← Sym.coe_map]
    congr 1
    rw [Sym.map_map]
    exact (Sym.map_congr fun ⟨x, hx⟩ _ ↦ rfl).trans (Sym.attach_map_coe (Sym.map Subtype.val s))
  right_inv s := by
    apply Subtype.ext
    change Sym.map Subtype.val (Sym.map (fun u : { v // v ∈ s.1 } ↦ ⟨u.1, s.2 u.1 u.2⟩)
      s.1.attach) = s.1
    rw [Sym.map_map]
    exact (Sym.map_congr fun ⟨x, hx⟩ _ ↦ rfl).trans (Sym.attach_map_coe s.1)

/-- Cardinality of $\mathrm{Sym}_k(X)$ equals $\binom{|X|+k-1}{k}$. -/
lemma ncard_symOn (X : Set V) (k : ℕ) :
    (symOn X k).ncard = (X.ncard + k - 1).choose k := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq X, ← Nat.card_congr (symOnEquiv X k),
    Sym.natCard_sym_eq_choose]

/-- Cardinality of the slice $\tau \cdot V \subseteq \mathrm{Sym}_k(V)$ equals $|V|$. -/
lemma ncard_symSlice (hk : 1 ≤ k) (τ : Sym V (k - 1)) :
    (symSlice hk τ Set.univ).ncard = Nat.card V := by
  rw [symSlice, Set.ncard_image_of_injective _ (symPrepend_injective hk τ), Set.ncard_univ]

/-- Cardinality of $v \cdot \mathrm{Sym}_{k-1}(X)$ equals $\binom{|X|+k-2}{k-1}$. -/
lemma ncard_symMul_singleton_symOn (hk : 1 ≤ k) (v : V) (X : Set V) :
    (symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn X (k - 1))).ncard =
      (X.ncard + (k - 1) - 1).choose (k - 1) := by
  rw [symLift_singleton_eq_symMul hk v,
    Set.ncard_image_of_injective _ (fun a b h ↦ by
      have : (a : Multiset V) = (b : Multiset V) := by
        simpa only [← Sym.coe_inj, coe_symPrepend, Multiset.cons_inj_right] using h
      exact Sym.ext this),
    ncard_symOn]

/-- Rank-difference binomial quantity $\binom{n+k-1}{k} - \binom{n-r+k-1}{k}$. -/
def binomDiff (n k r : ℕ) : ℕ :=
  (n + k - 1).choose k - (n - r + k - 1).choose k

lemma binomDiff_def (n k r : ℕ) :
    binomDiff n k r = (n + k - 1).choose k - (n - r + k - 1).choose k := rfl

@[simp]
lemma binomDiff_zero_right (n k : ℕ) : binomDiff n k 0 = 0 := by
  simp [binomDiff]

@[simp]
lemma binomDiff_self (n : ℕ) (hk : 1 ≤ k) : binomDiff n k n = (n + k - 1).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [binomDiff]

@[simp]
lemma binomDiff_one_mid {n r : ℕ} (hr : r ≤ n) : binomDiff n 1 r = r := by
  simp only [binomDiff, add_tsub_cancel_right, Nat.choose_one_right]
  omega

/-- Monotonicity of `binomDiff n k r` in `r`. -/
lemma binomDiff_mono_right {n k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    binomDiff n k r₁ ≤ binomDiff n k r₂ :=
  Nat.sub_le_sub_left (Nat.choose_le_choose k (by omega)) _

private lemma choose_sub_add_le {n k r : ℕ} (hr : r ≤ n) :
    (n - r + k - 1).choose k ≤ (n + k - 1).choose k :=
  Nat.choose_le_choose k (by omega)

/-- Cancellation identity relating `binomDiff n k r` to $\binom{n+k-1}{k}$. -/
lemma binomDiff_add_choose {n k r : ℕ} (hr : r ≤ n) :
    binomDiff n k r + (n - r + k - 1).choose k = (n + k - 1).choose k :=
  Nat.sub_add_cancel (choose_sub_add_le hr)

/-- Pascal recurrence satisfied by `binomDiff` (`lem:canonical_size`). -/
lemma binomDiff_pascal {n k r : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hr : r ≤ n - 1) :
    binomDiff (n - 1) k r + binomDiff n (k - 1) r = binomDiff n k r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
  obtain rfl : k = j + 2 := by omega
  rw [Nat.succ_eq_add_one] at hr ⊢
  have ha : (m + (j + 1)).choose (j + 2) + (m + (j + 1)).choose (j + 1) =
      (m + 1 + (j + 1)).choose (j + 2) := by
    rw [show m + 1 + (j + 1) = (m + (j + 1)) + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (m + (j + 1)) (j + 1)).symm
  have hb : (m - r + (j + 1)).choose (j + 2) + (m - r + (j + 1)).choose (j + 1) =
      (m + 1 - r + (j + 1)).choose (j + 2) := by
    rw [show m + 1 - r + (j + 1) = (m - r + (j + 1)) + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (m - r + (j + 1)) (j + 1)).symm
  have hle1 : (m - r + (j + 1)).choose (j + 2) ≤ (m + (j + 1)).choose (j + 2) :=
    Nat.choose_le_choose _ (by omega)
  have hle2 : (m - r + (j + 1)).choose (j + 1) ≤ (m + (j + 1)).choose (j + 1) :=
    Nat.choose_le_choose _ (by omega)
  have hle3 : (m + 1 - r + (j + 1)).choose (j + 2) ≤ (m + 1 + (j + 1)).choose (j + 2) :=
    Nat.choose_le_choose _ (by omega)
  simp only [binomDiff]
  rw [show m + 1 - 1 + (j + 2) - 1 = m + (j + 1) by omega,
    show m + 1 - 1 - r + (j + 2) - 1 = m - r + (j + 1) by omega,
    show m + 1 + (j + 2 - 1) - 1 = m + (j + 1) by omega,
    show m + 1 - r + (j + 2 - 1) - 1 = m - r + (j + 1) by omega,
    show j + 2 - 1 = j + 1 by omega,
    show m + 1 + (j + 2) - 1 = m + 1 + (j + 1) by omega,
    show m + 1 - r + (j + 2) - 1 = m + 1 - r + (j + 1) by omega]
  omega

/-- Coning increment identity for `binomDiff` (`lem:coning`). -/
lemma binomDiff_add_coning {n k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ n) :
    binomDiff n k r + (n + k - 1).choose (k - 1) = binomDiff (n + 1) k (r + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [binomDiff, Nat.succ_eq_add_one]
  have h1 : (n + m).choose (m + 1) + (n + m).choose m = (n + 1 + m).choose (m + 1) := by
    rw [show n + 1 + m = n + m + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (n + m) m).symm
  have hle : (n - r + m).choose (m + 1) ≤ (n + m).choose (m + 1) :=
    Nat.choose_le_choose _ (by omega)
  rw [show n + (m + 1) - 1 = n + m by omega, show n - r + (m + 1) - 1 = n - r + m by omega,
    show m + 1 - 1 = m by omega, show n + 1 + (m + 1) - 1 = n + 1 + m by omega,
    show n + 1 - (r + 1) + (m + 1) - 1 = n - r + m by omega]
  omega

/-- Dual rank-difference identity linking `StrongRRP` and `StrongSPRankProp`. -/
lemma binomDiff_dual_sub {n m r s k : ℕ} (hm : m ≤ n) (hr : r ≤ n) (hs : s ≤ m)
    (hmrs : m - s ≤ n - r) :
    (n + k - 1).choose k - (m + k - 1).choose k + binomDiff m k s - binomDiff n k r =
      binomDiff (n - r) k (n - m + s - r) := by
  have heq : n - r - (n - m + s - r) = m - s := by omega
  have hc1 : (m + k - 1).choose k ≤ (n + k - 1).choose k := Nat.choose_le_choose k (by omega)
  have hc2 : (n - r + k - 1).choose k ≤ (n + k - 1).choose k := choose_sub_add_le hr
  have hc3 : (m - s + k - 1).choose k ≤ (m + k - 1).choose k := choose_sub_add_le hs
  have hc4 : (m - s + k - 1).choose k ≤ (n - r + k - 1).choose k :=
    Nat.choose_le_choose k (by omega)
  simp only [binomDiff, heq]
  omega

/-- Partition of `symOn (insert v X) k` into words avoiding `v` and words containing `v`. -/
lemma symOn_insert_eq_union (hk : 1 ≤ k) (v : V) (X : Set V) :
    symOn (insert v X) k =
      symOn X k ∪ symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1)) := by
  classical
  ext s
  constructor
  · intro hs
    by_cases hv : v ∈ s
    · right
      have hv' : v ∈ (s : Multiset V) := Sym.mem_coe.mpr hv
      have hcard : Multiset.card ((s : Multiset V).erase v) = k - 1 := by
        rw [Multiset.card_erase_of_mem hv', Sym.card_coe, Nat.pred_eq_sub_one]
      refine ⟨symSingleton v, ⟨v, rfl, rfl⟩, Sym.mk _ hcard, fun u hu ↦ hs u ?_, Sym.ext ?_⟩
      · exact Multiset.mem_of_le (Multiset.erase_le v (s : Multiset V)) hu
      · rw [coe_symConcat, coe_symSingleton, Sym.coe_mk, Multiset.singleton_add]
        exact Multiset.cons_erase hv'
    · left
      intro u hu
      exact (hs u hu).elim (fun huv ↦ (hv (huv ▸ hu)).elim) id
  · rintro (hs | ⟨α, ⟨u, huv, rfl⟩, β, hβ, rfl⟩) w hw
    · exact mem_insert_of_mem v (hs w hw)
    · rcases mem_symConcat.mp hw with hw1 | hw2
      · rw [mem_symSingleton.mp hw1, huv]
        exact mem_insert v X
      · exact hβ w hw2

/-- Disjointness of words avoiding `v` and words containing `v`. -/
lemma disjoint_symOn_insert_symMul (hk : 1 ≤ k) {v : V} {X : Set V} (hv : v ∉ X) :
    Disjoint (symOn X k)
      (symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1))) := by
  rw [Set.disjoint_left]
  rintro s hs ⟨α, ⟨u, rfl, rfl⟩, β, -, rfl⟩
  exact hv (hs u (mem_symConcat.mpr (Or.inl (by simp))))

/-- Partition of `univ : Set (Sym V k)` into `symOn Xᶜ k` and `symLift hk X`. -/
lemma disjoint_symOn_compl_symLift (hk : 1 ≤ k) (X : Set V) :
    Disjoint (symOn Xᶜ k) (symLift hk X) := by
  rw [Set.disjoint_left]
  rintro s hs hlift
  obtain ⟨v, hvs, hvX⟩ := (mem_symLift hk).mp hlift
  exact hs v hvs hvX

/-- Covering identity complementary to `disjoint_symOn_compl_symLift`. -/
lemma symOn_compl_union_symLift (hk : 1 ≤ k) (X : Set V) :
    symOn Xᶜ k ∪ symLift hk X = Set.univ := by
  ext s
  simp only [mem_union, mem_symOn, mem_compl_iff, mem_symLift, mem_univ, iff_true]
  by_cases h : ∃ v ∈ s, v ∈ X
  · exact Or.inr h
  · push Not at h
    exact Or.inl h

/-- Three-way partition of `Sym_k(V)` corresponding to a partition `V = X ⊔ Y ⊔ {v}`. -/
lemma symLift_partition_three (hk : 1 ≤ k) {X Y : Set V} {v : V}
    (hXY : Disjoint X Y) (hvX : v ∉ X) (hvY : v ∉ Y) (hcov : insert v (X ∪ Y) = Set.univ) :
    symOn X k ∪ symLift hk Y ∪
        symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1)) = Set.univ ∧
      Disjoint (symOn X k) (symLift hk Y) ∧
      Disjoint (symOn X k)
        (symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1))) ∧
      Disjoint (symLift hk Y)
        (symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1))) := by
  have hXc : Yᶜ = insert v X := by
    ext u
    have hu : u ∈ insert v (X ∪ Y) := hcov ▸ mem_univ u
    simp only [mem_compl_iff, mem_insert_iff]
    refine ⟨fun huY ↦ (mem_insert_iff.mp hu).elim Or.inl
        (fun h ↦ h.elim Or.inr (fun hY ↦ (huY hY).elim)), ?_⟩
    rintro (rfl | huX)
    · exact hvY
    · exact fun huY ↦ (Set.disjoint_left.mp hXY) huX huY
  refine ⟨?_, ?_, disjoint_symOn_insert_symMul hk hvX, ?_⟩
  · rw [union_assoc, union_comm (symLift hk Y), ← union_assoc, ← symOn_insert_eq_union hk v X,
      ← hXc, symOn_compl_union_symLift hk Y]
  · rw [Set.disjoint_left]
    rintro s hs hlift
    obtain ⟨u, hus, huY⟩ := (mem_symLift hk).mp hlift
    exact (Set.disjoint_left.mp hXY) (hs u hus) huY
  · rw [Set.disjoint_left]
    rintro s hlift ⟨α, ⟨w, rfl, rfl⟩, β, hβ, rfl⟩
    obtain ⟨u, hus, huY⟩ := (mem_symLift hk).mp hlift
    rcases mem_symConcat.mp hus with hu1 | hu2
    · exact hvY (mem_symSingleton.mp hu1 ▸ huY)
    · exact (hβ u hu2).elim (fun h ↦ hvY (h ▸ huY)) (fun huX ↦ hXY.notMem_of_mem_left huX huY)

/-- Four-way partition of $\mathrm{Sym}_3(X)$ determined by $v \in B \subseteq X$. -/
lemma symOn_three_partition {X B : Set V} {v : V} (hvB : v ∈ B) (hBX : B ⊆ X) :
    let P1 := symOn (X \ {v}) 3
    let P2 := { s : Sym V 3 | ∃ b ∈ B, ∃ x ∈ X, s = v ::ₛ b ::ₛ x ::ₛ Sym.nil }
    let P3 := { s : Sym V 3 | ∃ u ∈ X \ B, s = v ::ₛ u ::ₛ u ::ₛ Sym.nil }
    let P4 := { s : Sym V 3 | ∃ u₁ ∈ X \ B, ∃ u₂ ∈ X \ B, u₁ ≠ u₂ ∧
        s = v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil }
    P1 ∪ P2 ∪ P3 ∪ P4 = symOn X 3 ∧
      Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P1 P4 ∧
      Disjoint P2 P3 ∧ Disjoint P2 P4 ∧ Disjoint P3 P4 := by
  classical
  dsimp only
  have hP1 : ∀ s ∈ symOn (X \ {v}) 3, v ∉ s := fun s hs hvs ↦ (hs v hvs).2 rfl
  have hdisj2 : ∀ b ∈ B, ∀ x : V, ∀ u₁ ∈ X \ B, ∀ u₂ ∈ X \ B,
      (v ::ₛ b ::ₛ x ::ₛ Sym.nil : Sym V 3) ≠ v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil := by
    intro b hb x u₁ hu₁ u₂ hu₂ heq
    have hb_mem : b ∈ (v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil : Sym V 3) := by rw [← heq]; simp
    simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hb_mem
    rcases hb_mem with rfl | rfl | rfl
    · have hc := congrArg (fun s : Sym V 3 ↦ Multiset.count b (s : Multiset V)) heq
      have h1 : b ≠ u₁ := fun h ↦ hu₁.2 (h ▸ hb)
      have h2 : b ≠ u₂ := fun h ↦ hu₂.2 (h ▸ hb)
      simp only [Sym.coe_cons, Sym.coe_nil, Multiset.count_cons_self,
        Multiset.count_cons_of_ne h1, Multiset.count_cons_of_ne h2, Multiset.count_zero] at hc
      omega
    · exact hu₁.2 hb
    · exact hu₂.2 hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro (((hs | ⟨b, hb, x, hx, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u₁, hu₁, u₂, hu₂, _, rfl⟩) w hw
      · exact (hs w hw).1
      · rcases Sym.mem_cons.mp hw with rfl | hw
        · exact hBX hvB
        · exact (Sym.mem_cons.mp hw).elim (fun h ↦ h ▸ hBX hb) (by simp_all [Sym.mem_cons])
      · simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> first | exact hBX hvB | exact hu.1
      · simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact hBX hvB
        · exact hu₁.1
        · exact hu₂.1
    · intro hs
      by_cases hvs : v ∈ s
      · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hvs
        obtain ⟨u₁, r, hr⟩ := Sym.exists_eq_cons_of_succ t
        obtain ⟨u₂, z, hz⟩ := Sym.exists_eq_cons_of_succ r
        have hs_eq : s = v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil := by
          rw [ht, hr, hz, Sym.eq_nil_of_card_zero z]
        have hu₁ : u₁ ∈ X := hs u₁ (hs_eq ▸ by simp)
        have hu₂ : u₂ ∈ X := hs u₂ (hs_eq ▸ by simp)
        by_cases hB₁ : u₁ ∈ B
        · exact Or.inl <| Or.inl <| Or.inr ⟨u₁, hB₁, u₂, hu₂, hs_eq⟩
        · by_cases hB₂ : u₂ ∈ B
          · exact Or.inl <| Or.inl <| Or.inr ⟨u₂, hB₂, u₁, hu₁,
              hs_eq.trans (by rw [Sym.cons_inj_right, Sym.cons_swap])⟩
          · by_cases hu12 : u₁ = u₂
            · subst hu12; exact Or.inl <| Or.inr ⟨u₁, ⟨hu₁, hB₁⟩, hs_eq⟩
            · exact Or.inr ⟨u₁, ⟨hu₁, hB₁⟩, u₂, ⟨hu₂, hB₂⟩, hu12, hs_eq⟩
      · exact Or.inl <| Or.inl <| Or.inl fun w hw ↦ ⟨hs w hw, fun heq ↦ hvs (heq ▸ hw)⟩
  · rw [Set.disjoint_left]; rintro s hs ⟨b, _, x, _, rfl⟩; exact hP1 _ hs (Sym.mem_cons_self _ _)
  · rw [Set.disjoint_left]; rintro s hs ⟨u, _, rfl⟩; exact hP1 _ hs (Sym.mem_cons_self _ _)
  · rw [Set.disjoint_left]
    rintro s hs ⟨u₁, _, u₂, _, _, rfl⟩; exact hP1 _ hs (Sym.mem_cons_self _ _)
  · rw [Set.disjoint_left]; rintro s ⟨b, hb, x, _, rfl⟩ ⟨u, hu, heq⟩
    exact hdisj2 b hb x u hu u hu heq
  · rw [Set.disjoint_left]; rintro s ⟨b, hb, x, _, rfl⟩ ⟨u₁, hu₁, u₂, hu₂, _, heq⟩
    exact hdisj2 b hb x u₁ hu₁ u₂ hu₂ heq
  · rw [Set.disjoint_left]
    rintro s ⟨u, hu, rfl⟩ ⟨u₁, _, u₂, _, hu12, heq⟩
    have hvne : u ≠ v := fun h ↦ hu.2 (h ▸ hvB)
    have hc := congrArg (fun s : Sym V 3 ↦ Multiset.count u (s : Multiset V)) heq
    have hL : Multiset.count u ((v ::ₛ u ::ₛ u ::ₛ Sym.nil : Sym V 3) : Multiset V) = 2 := by
      simp [Sym.coe_cons, Sym.coe_nil, hvne]
    have hR : Multiset.count u ((v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil : Sym V 3) : Multiset V) ≤ 1 := by
      simp only [Sym.coe_cons, Sym.coe_nil, Multiset.count_cons_of_ne hvne]
      rcases eq_or_ne u u₁ with rfl | h1
      · simp [hu12]
      · rcases eq_or_ne u u₂ with rfl | h2
        · simp [h1]
        · simp [h1, h2]
    omega

end CardinalsAndPartitions

end Papers.arxiv_2607_06228
