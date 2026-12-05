module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva,
"Closed discrete bases in countable-dimensional topological vector spaces",
arXiv:2604.07948v3, https://arxiv.org/abs/2604.07948.
Original paper copyright (c) 2026 Ol'ga Sipacheva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.07948/README.md.
-/

public import PaperLib.Topology.Algebra.Group.ExtremallyDisconnected
public import Mathlib.Algebra.Module.ZMod

import Mathlib.Algebra.Field.ZMod

/-!
# Boolean Groups, $\mathbb{F}_2$-Bases, and Word Reduction

This module formalizes the algebraic setup of Ol'ga Sipacheva,
*Closed discrete bases in countable-dimensional topological vector spaces* (`arXiv:2604.07948v3`,
https://arxiv.org/abs/2604.07948, `base.tex` lines 54--76 and 148--150), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2604.07948».isBooleanAddGroup_of_module_zmod_two`,
  `Papers.«arxiv-2604.07948».isBooleanAddGroup_sub_eq_add`,
  `Papers.«arxiv-2604.07948».booleanToAddCommGroup`,
  `Papers.«arxiv-2604.07948».booleanToZModTwoModule`: equivalence between Boolean additive groups
  (`AddGroup.IsBooleanAddGroup`) and vector spaces over `ZMod 2`.
- `Papers.«arxiv-2604.07948».IsBooleanBasis`,
  `Papers.«arxiv-2604.07948».IsBooleanBasisMul`,
  `Papers.«arxiv-2604.07948».isBooleanBasis_iff_linearIndependent_and_span_eq_top`,
  `Papers.«arxiv-2604.07948».IsBooleanBasis.toBasis`,
  `Papers.«arxiv-2604.07948».isBooleanBasis_range`: Boolean bases as subsets whose finite subset
  sums uniquely represent every group element, and equivalence with `ZMod 2`-bases.
- `Papers.«arxiv-2604.07948».list_sum_cancel_dup_of_isBooleanAddGroup`,
  `Papers.«arxiv-2604.07948».exists_nodup_sublist_sum_eq_of_isBooleanAddGroup`,
  `Papers.«arxiv-2604.07948».exists_strictMono_sum_eq`,
  `Papers.«arxiv-2604.07948».existsUnique_strictMono_sum_eq`: word reduction by cancelling duplicate
  letters and unique strictly increasing basis expansions.

## Source correspondence

- `base.tex` lines 54--62 (`arXiv:2604.07948`):
  `Papers.«arxiv-2604.07948».isBooleanAddGroup_of_module_zmod_two`,
  `Papers.«arxiv-2604.07948».booleanToAddCommGroup`,
  `Papers.«arxiv-2604.07948».booleanToZModTwoModule`,
  `Papers.«arxiv-2604.07948».IsBooleanBasis`,
  `Papers.«arxiv-2604.07948».IsBooleanBasisMul`,
  `Papers.«arxiv-2604.07948».sum_symmDiff_of_isBooleanAddGroup`,
  `Papers.«arxiv-2604.07948».sum_coe_symmDiff_eq_add_of_isBooleanAddGroup`,
  `Papers.«arxiv-2604.07948».isBooleanBasis_iff_linearIndependent_and_span_eq_top`,
  `Papers.«arxiv-2604.07948».IsBooleanBasis.toBasis`,
  `Papers.«arxiv-2604.07948».isBooleanBasis_range`.
- `base.tex` lines 63--76 and 148--150 (`arXiv:2604.07948`):
  `Papers.«arxiv-2604.07948».list_sum_cancel_dup_of_isBooleanAddGroup`,
  `Papers.«arxiv-2604.07948».exists_nodup_sublist_sum_eq_of_isBooleanAddGroup`,
  `Papers.«arxiv-2604.07948».exists_strictMono_sum_eq`,
  `Papers.«arxiv-2604.07948».eq_of_strictMono_sum_eq`,
  `Papers.«arxiv-2604.07948».existsUnique_strictMono_sum_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2604_07948

open AddGroup Function Set

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmod_two_eq_zero_or_one a).resolve_left ha

private lemma finsupp_finset_sum_apply {α ι R : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → ι →₀ R) (j : ι) : (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-! ### 1. Boolean Groups and $\mathbb{F}_2$-Module Structures -/

/-- Every `ZMod 2`-module is a Boolean additive group. -/
theorem isBooleanAddGroup_of_module_zmod_two (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] :
    IsBooleanAddGroup G :=
  isBooleanAddGroup_iff.mpr (ZModModule.char_nsmul_eq_zero 2)

/-- In a Boolean additive group, subtraction coincides with addition. -/
theorem isBooleanAddGroup_sub_eq_add {G : Type*} [AddGroup G] (hG : IsBooleanAddGroup G)
    (g h : G) : g - h = g + h := by rw [sub_eq_add_neg, hG.neg_eq_self]

/-- Reinterpret an additive group satisfying `IsBooleanAddGroup` as an `AddCommGroup`. -/
@[instance_reducible]
def booleanToAddCommGroup {G : Type*} [AddGroup G] (hG : IsBooleanAddGroup G) :
    AddCommGroup G := { ‹AddGroup G› with add_comm := hG.add_comm }

/-- Equip an additive commutative group satisfying `IsBooleanAddGroup` with its canonical
`ZMod 2`-module structure. -/
@[instance_reducible]
def booleanToZModTwoModule {G : Type*} [AddCommGroup G] (hG : IsBooleanAddGroup G) :
    Module (ZMod 2) G := AddCommGroup.zmodModule hG

/-- In a Boolean additive commutative group, summing over the symmetric difference of two finite
sets equals the sum of the two finite-set sums. -/
theorem sum_symmDiff_of_isBooleanAddGroup {G ι : Type*} [AddCommGroup G] [DecidableEq ι]
    (hG : IsBooleanAddGroup G) (s₁ s₂ : Finset ι) (f : ι → G) :
    (∑ x ∈ symmDiff s₁ s₂, f x) = (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have hdisj : Disjoint (s₁ \ s₂) (s₂ \ s₁) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hs₁ : (∑ x ∈ s₁, f x) = (∑ x ∈ s₁ \ s₂, f x) + (∑ x ∈ s₁ ∩ s₂, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s₁ s₂), Finset.sdiff_union_inter]
  have hs₂ : (∑ x ∈ s₂, f x) = (∑ x ∈ s₂ \ s₁, f x) + (∑ x ∈ s₁ ∩ s₂, f x) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter s₂ s₁),
      Finset.sdiff_union_inter]
  rw [Finset.symmDiff_def, Finset.sum_union hdisj, hs₁, hs₂]
  calc (∑ x ∈ s₁ \ s₂, f x) + (∑ x ∈ s₂ \ s₁, f x)
      = (∑ x ∈ s₁ \ s₂, f x) + (∑ x ∈ s₂ \ s₁, f x) +
          ((∑ x ∈ s₁ ∩ s₂, f x) + (∑ x ∈ s₁ ∩ s₂, f x)) := by rw [hG.add_self, add_zero]
    _ = ((∑ x ∈ s₁ \ s₂, f x) + (∑ x ∈ s₁ ∩ s₂, f x)) +
          ((∑ x ∈ s₂ \ s₁, f x) + (∑ x ∈ s₁ ∩ s₂, f x)) := by abel

/-- Symmetric-difference addition law for subset sums in a Boolean group: if finite subsets
$s_1, s_2 \subseteq E$ sum to $g_1$ and $g_2$, then $s_1 \mathbin{\triangle} s_2$ sums to
$g_1 + g_2$. -/
theorem sum_coe_symmDiff_eq_add_of_isBooleanAddGroup {G : Type*} [AddCommGroup G] {E : Set G}
    [DecidableEq E] (hG : IsBooleanAddGroup G) {s₁ s₂ : Finset E} {g₁ g₂ : G}
    (h₁ : (∑ x ∈ s₁, (x : G)) = g₁) (h₂ : (∑ x ∈ s₂, (x : G)) = g₂) :
    (∑ x ∈ symmDiff s₁ s₂, (x : G)) = g₁ + g₂ := by
  rw [sum_symmDiff_of_isBooleanAddGroup hG, h₁, h₂]

/-! ### 2. Word Cancellation Reduction -/

/-- Cancelling two equal letters in a word over a Boolean additive group preserves its sum. -/
theorem list_sum_cancel_dup_of_isBooleanAddGroup {G : Type*} [AddGroup G] (hG : IsBooleanAddGroup G)
    (u v w : List G) (x : G) : (u ++ x :: v ++ x :: w).sum = (u ++ v ++ w).sum := by
  let _ : AddCommGroup G := booleanToAddCommGroup hG
  simp only [List.sum_append, List.sum_cons]
  calc u.sum + (x + v.sum) + (x + w.sum)
      = u.sum + v.sum + w.sum + (x + x) := by abel
    _ = u.sum + v.sum + w.sum := by rw [hG.add_self, add_zero]

/-- Every word $w$ in an alphabet $X \subseteq G$ of a Boolean additive group $G$ reduces by
cancelling pairs of equal letters to a duplicate-free subword $w'$ in $X$ with the same sum. -/
theorem exists_nodup_sublist_sum_eq_of_isBooleanAddGroup {G : Type*} [AddGroup G]
    (hG : IsBooleanAddGroup G) {X : Set G} (w : List G) (hw : ∀ x ∈ w, x ∈ X) :
    ∃ w' : List G, w'.Sublist w ∧ w'.Nodup ∧ (∀ x ∈ w', x ∈ X) ∧ w'.sum = w.sum := by
  induction w with
  | nil => exact ⟨[], List.Sublist.slnil, List.nodup_nil, by simp, rfl⟩
  | cons x tl ih =>
    classical
    obtain ⟨tl', hsub, hnodup, hX, hsum⟩ := ih (fun y hy ↦ hw y (List.mem_cons_of_mem x hy))
    by_cases hx : x ∈ tl'
    · obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
      have huv : (u ++ v).Sublist (u ++ x :: v) := ((List.Sublist.refl v).cons x).append_left u
      refine ⟨u ++ v, (huv.trans hsub).cons x, hnodup.sublist huv,
        fun y hy ↦ hX y (huv.subset hy), ?_⟩
      simpa [List.nil_append, ← hsum] using
        (list_sum_cancel_dup_of_isBooleanAddGroup hG [] u v x).symm
    · refine ⟨x :: tl', hsub.cons_cons x, List.nodup_cons.mpr ⟨hx, hnodup⟩, ?_, by simp [hsum]⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hw y List.mem_cons_self
      · exact hX y hy'

/-! ### 3. Boolean Bases and Equivalence with `ZMod 2`-Bases -/

/-- A subset $E \subseteq G$ of an additive commutative group $G$ is a *Boolean basis* if every
element $g \in G$ has a unique representation as the sum of a finite subset of $E$. -/
def IsBooleanBasis {G : Type*} [AddCommGroup G] (E : Set G) : Prop :=
  ∀ g : G, ∃! s : Finset E, (∑ x ∈ s, (x : G)) = g

/-- Definitional expansion of `IsBooleanBasis`. -/
lemma isBooleanBasis_def {G : Type*} [AddCommGroup G] (E : Set G) :
    IsBooleanBasis E = (∀ g : G, ∃! s : Finset E, (∑ x ∈ s, (x : G)) = g) := rfl

@[simp, grind =]
theorem isBooleanBasis_iff {G : Type*} [AddCommGroup G] {E : Set G} :
    IsBooleanBasis E ↔ ∀ g : G, ∃! s : Finset E, (∑ x ∈ s, (x : G)) = g := Iff.rfl

/-- Multiplicative counterpart of `IsBooleanBasis` for a commutative group `G`: a subset
$E \subseteq G$ is a Boolean basis if its image in `Additive G` is a Boolean additive basis. -/
def IsBooleanBasisMul {G : Type*} [CommGroup G] (E : Set G) : Prop :=
  IsBooleanBasis (Additive.ofMul '' E)

/-- Definitional expansion of `IsBooleanBasisMul`. -/
lemma isBooleanBasisMul_def {G : Type*} [CommGroup G] (E : Set G) :
    IsBooleanBasisMul E = IsBooleanBasis (Additive.ofMul '' E) := rfl

@[simp, grind =]
theorem isBooleanBasisMul_iff {G : Type*} [CommGroup G] {E : Set G} :
    IsBooleanBasisMul E ↔ IsBooleanBasis (Additive.ofMul '' E) := Iff.rfl

/-- No Boolean basis contains $0$. -/
theorem IsBooleanBasis.zero_notMem {G : Type*} [AddCommGroup G] {E : Set G}
    (hE : IsBooleanBasis E) : (0 : G) ∉ E := fun h0 ↦
  let z : E := ⟨0, h0⟩
  Finset.singleton_ne_empty z ((hE 0).unique (y₁ := {z}) (y₂ := ∅) (by simp [z]) (by simp))

private noncomputable def finsetEquivFinsuppZModTwo (α : Type*) : Finset α ≃ (α →₀ ZMod 2) where
  toFun s := by classical exact Finsupp.indicator s (fun _ _ ↦ (1 : ZMod 2))
  invFun f := f.support
  left_inv s := by
    classical ext x; simp only [Finsupp.mem_support_iff, Finsupp.indicator_apply]
    split_ifs with hx <;> simp [hx]
  right_inv f := by
    classical ext x; simp only [Finsupp.indicator_apply, Finsupp.mem_support_iff]
    rcases zmod_two_eq_zero_or_one (f x) with hf | hf <;> simp [hf]

private lemma linearCombination_finsetEquivFinsuppZModTwo {G α : Type*} [AddCommGroup G]
    [Module (ZMod 2) G] (v : α → G) (s : Finset α) :
    Finsupp.linearCombination (ZMod 2) v (finsetEquivFinsuppZModTwo α s) = ∑ x ∈ s, v x := by
  classical
  have hsupp : (finsetEquivFinsuppZModTwo α s).support = s :=
    (finsetEquivFinsuppZModTwo α).left_inv s
  rw [Finsupp.linearCombination_apply, Finsupp.sum, hsupp]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hval : finsetEquivFinsuppZModTwo α s x = 1 := by
    change Finsupp.indicator s (fun _ _ ↦ (1 : ZMod 2)) x = 1; rw [Finsupp.indicator_of_mem hx]
  rw [hval, one_smul]

/-- Over `ZMod 2`, a subset $E \subseteq G$ is a Boolean basis if and only if $E$ is
$\mathbb{F}_2$-linearly independent and spans $G$. -/
theorem isBooleanBasis_iff_linearIndependent_and_span_eq_top {G : Type*} [AddCommGroup G]
    [Module (ZMod 2) G] {E : Set G} :
    IsBooleanBasis E ↔
      LinearIndependent (ZMod 2) ((↑) : E → G) ∧ Submodule.span (ZMod 2) E = ⊤ := by
  rw [isBooleanBasis_iff,
    (Function.bijective_iff_existsUnique (fun s : Finset E ↦ ∑ x ∈ s, (x : G))).symm]
  have hcomp : (fun s : Finset E ↦ ∑ x ∈ s, (x : G)) =
      (Finsupp.linearCombination (ZMod 2) ((↑) : E → G)) ∘ finsetEquivFinsuppZModTwo E :=
    funext fun s ↦ (linearCombination_finsetEquivFinsuppZModTwo ((↑) : E → G) s).symm
  rw [hcomp, Equiv.bijective_comp]; unfold Bijective
  rw [← LinearIndependent, ← LinearMap.range_eq_top, Finsupp.range_linearCombination,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- Convert a Boolean basis $E \subseteq G$ of a `ZMod 2`-module into a bundled
`Module.Basis E (ZMod 2) G`. -/
noncomputable def IsBooleanBasis.toBasis {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {E : Set G} (hE : IsBooleanBasis E) : Module.Basis E (ZMod 2) G :=
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Module.Basis.mk (isBooleanBasis_iff_linearIndependent_and_span_eq_top.mp hE).1 <| by
    rw [Subtype.range_coe]; exact (isBooleanBasis_iff_linearIndependent_and_span_eq_top.mp hE).2.ge

@[simp]
theorem IsBooleanBasis.toBasis_apply {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {E : Set G} (hE : IsBooleanBasis E) (x : E) : hE.toBasis x = (x : G) := by
  simp [IsBooleanBasis.toBasis]

@[simp]
theorem IsBooleanBasis.range_toBasis {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {E : Set G} (hE : IsBooleanBasis E) : Set.range hE.toBasis = E := by ext y; simp

/-! ### 4. Strictly Increasing Basis Expansions over `ZMod 2` -/

section AlgebraicZModTwo

variable {ι G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- The range of any `ZMod 2`-basis of $G$ is a Boolean basis of $G$. -/
theorem isBooleanBasis_range (b : Module.Basis ι (ZMod 2) G) :
    IsBooleanBasis (Set.range b) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
  have hcomp : ((↑) : Set.range b → G) = b ∘ e.symm := funext fun x ↦ by
    change (x : G) = (e (e.symm x) : G); rw [e.apply_symm_apply]
  exact isBooleanBasis_iff_linearIndependent_and_span_eq_top.mpr
    ⟨hcomp ▸ b.linearIndependent.comp e.symm e.symm.injective, b.span_eq⟩

/-- Every element $g \in G$ equals the sum of `b' i` over the support of `b'.repr g`. -/
theorem sum_support_repr_zmod_two (b' : Module.Basis ι (ZMod 2) G) (g : G) :
    (∑ i ∈ (b'.repr g).support, b' i) = g := by
  conv_rhs => rw [← b'.linearCombination_repr g, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [zmod_two_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hi), one_smul]

/-- The representation support of a finite basis sum $\sum_{i \in s} b'(i)$ is $s$. -/
theorem support_repr_sum_finset (b' : Module.Basis ι (ZMod 2) G) (s : Finset ι) :
    (b'.repr (∑ i ∈ s, b' i)).support = s := by
  classical
  rw [map_sum]; ext j; rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply]
  simp only [Module.Basis.repr_self]
  by_cases hj : j ∈ s
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ Finsupp.single_eq_of_ne hij.symm)
      (fun hns ↦ absurd hj hns), Finsupp.single_eq_same]; simp [hj]
  · rw [Finset.sum_eq_zero fun i hi ↦ Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm]
    simp [hj]

/-- Over `ZMod 2`, the representation support of $g + h$ is the symmetric difference of the
representation supports of $g$ and $h$. -/
theorem support_repr_add_zmod_two [DecidableEq ι] (b' : Module.Basis ι (ZMod 2) G)
    (g h : G) : (b'.repr (g + h)).support = symmDiff (b'.repr g).support (b'.repr h).support := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [map_add]; ext i
  simp only [Finset.mem_symmDiff, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]
  rcases zmod_two_eq_zero_or_one (b'.repr g i) with hg | hg <;>
    rcases zmod_two_eq_zero_or_one (b'.repr h i) with hh | hh <;> simp [hg, hh, h11]

private lemma support_repr_sum_of_strictMono (b : Module.Basis ℕ (ZMod 2) G) {n : ℕ}
    {idx : Fin n → ℕ} (hidx : StrictMono idx) :
    (b.repr (∑ j : Fin n, b (idx j))).support = Finset.univ.image idx := by
  rw [← Finset.sum_image (f := b) (fun _ _ _ _ h ↦ hidx.injective h), support_repr_sum_finset]

/-- Every nonzero element $g \in G$ has a representation as a nonempty sum
$\sum_{j : \mathrm{Fin}\,n} b(\mathrm{idx}(j))$ with $\mathrm{idx}$ strictly monotone. -/
theorem exists_strictMono_sum_eq (b : Module.Basis ℕ (ZMod 2) G) {g : G} (hg : g ≠ 0) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (idx : Fin n → ℕ),
      StrictMono idx ∧ (∑ j : Fin n, b (idx j)) = g := by
  let s := (b.repr g).support
  have hs_ne : s.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty,
      EmbeddingLike.map_eq_zero_iff]
  refine ⟨s.card, Finset.one_le_card.mpr hs_ne, s.orderEmbOfFin rfl,
    (s.orderEmbOfFin rfl).strictMono, ?_⟩
  have hsum : (∑ j : Fin s.card, b (s.orderEmbOfFin rfl j)) = ∑ i ∈ s, b i := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.sum_map]
    rfl
  rw [hsum, sum_support_repr_zmod_two]

/-- Two strictly increasing basis representations of the same element have equal lengths and
indices. -/
theorem eq_of_strictMono_sum_eq (b : Module.Basis ℕ (ZMod 2) G) {n₁ n₂ : ℕ}
    {idx₁ : Fin n₁ → ℕ} {idx₂ : Fin n₂ → ℕ} (h₁ : StrictMono idx₁) (h₂ : StrictMono idx₂)
    (hsum : (∑ j : Fin n₁, b (idx₁ j)) = ∑ j : Fin n₂, b (idx₂ j)) :
    ∃ hn : n₁ = n₂, hn ▸ idx₁ = idx₂ := by
  have himg : Finset.univ.image idx₁ = Finset.univ.image idx₂ := by
    rw [← support_repr_sum_of_strictMono b h₁, ← support_repr_sum_of_strictMono b h₂, hsum]
  have hcard : n₁ = n₂ := by
    have hc := congrArg Finset.card himg
    rwa [Finset.card_image_of_injective _ h₁.injective,
      Finset.card_image_of_injective _ h₂.injective, Finset.card_fin, Finset.card_fin] at hc
  subst hcard
  refine ⟨rfl, (StrictMono.range_inj_of_wellFoundedLT h₁ h₂).mp ?_⟩
  simpa [Finset.coe_image] using congrArg (fun t : Finset ℕ ↦ (t : Set ℕ)) himg

/-- Every nonzero element $g \in G$ has a unique strictly increasing basis expansion of positive
length. -/
theorem existsUnique_strictMono_sum_eq (b : Module.Basis ℕ (ZMod 2) G) {g : G} (hg : g ≠ 0) :
    ∃! p : Σ n : ℕ, {idx : Fin n → ℕ // StrictMono idx},
      1 ≤ p.1 ∧ (∑ j : Fin p.1, b (p.2.1 j)) = g := by
  obtain ⟨n, hn, idx, hidx, hsum⟩ := exists_strictMono_sum_eq b hg
  refine ⟨⟨n, ⟨idx, hidx⟩⟩, ⟨hn, hsum⟩, fun ⟨n', ⟨idx', hidx'⟩⟩ ⟨_, hsum'⟩ ↦ ?_⟩
  obtain ⟨rfl, hfun⟩ := eq_of_strictMono_sum_eq b hidx' hidx (hsum'.trans hsum.symm)
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hfun))

end AlgebraicZModTwo

end Papers.arxiv_2604_07948
