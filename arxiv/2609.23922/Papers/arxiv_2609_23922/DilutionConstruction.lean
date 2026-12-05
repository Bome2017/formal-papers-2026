module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.Prelim
public import Papers.arxiv_2609_23922.MajorizationFloor
public import PaperLib.Combinatorics.Additive.ThickHigherSidon

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sym
import Mathlib.Data.ZMod.Basic

/-!
# Rényi Stability of $B_h$ Sets: Universal Ceiling and Dilution Construction

This module formalizes the universal deletion ceiling and the structural, deletion-cost, and
entropy-budget properties of the dusted-core dilution template from Jae Oh Woo's paper *"Rényi
stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*
(`arXiv:2609.23922`), proved under standard Lean axioms. The Rényi moment and deficit asymptotics,
the off-diagonal dilution limit, and its corollaries over $\mathbb{Z}$ and general abelian groups
are formalized in `Papers.arxiv_2609_23922.DilutionLimits`.

## Main declarations

* `Papers.arxiv_2609_23922.sidonDeletionCost_le_one_sub_apply`,
  `Papers.arxiv_2609_23922.sidonDeletionCost_le_one_sub_iSup`,
  `Papers.arxiv_2609_23922.extremalListStability_le_one_sub_leastMaxAtom`:
  universal deletion ceiling $\delta_{h,g}(X) \le 1 - \lVert p \rVert_\infty$ and
  $\Phi^{[g]}_{\alpha,\beta,D,h}(C) \le 1 - m_\beta(D)$.
* `Papers.arxiv_2609_23922.IsDustedCoreEmbedding`,
  `Papers.arxiv_2609_23922.powAddSidon`,
  `Papers.arxiv_2609_23922.dustedCoreBasePMF`,
  `Papers.arxiv_2609_23922.dustedCorePMF`,
  `Papers.arxiv_2609_23922.maxSidonMass`:
  abstract dusted-core embeddings, power $B_h$ dust sequences, the dusted-core distribution
  $X^{(q)}_{\rho,N}$ on $G_0 \times \mathbb{Z}$, and the maximal $B_h[g]$-subset mass
  $\mu_g(\rho)$ on $A_0 \subseteq G_0$.
* `Papers.arxiv_2609_23922.dustedCore_fibre_eq_iff`,
  `Papers.arxiv_2609_23922.dustedCore_fibre_singleton_of_card_le_one`,
  `Papers.arxiv_2609_23922.isAddSidonOfOrder_dustedCore_iff`,
  `Papers.arxiv_2609_23922.sidonDeletionCost_of_isDustedCoreEmbedding`,
  `Papers.arxiv_2609_23922.sidonDeletionCost_dustedCorePMF`,
  `Papers.arxiv_2609_23922.realPowerSum_of_injOn`,
  `Papers.arxiv_2609_23922.pmfShannonEntropy_of_injOn`,
  `Papers.arxiv_2609_23922.realPowerSum_dustedCorePMF`,
  `Papers.arxiv_2609_23922.pmfShannonEntropy_dustedCorePMF`:
  fibre structure, $B_h[g]$ characterization, deletion cost, and Rényi/Shannon budget formulas for
  dusted-core distributions.

## Source correspondence

* `\label{prop:ceiling}` (universal deletion ceiling) and `\label{sec:dilution}`
  (`\label{ex:dust}`, `\label{lem:dust}` parts (1)–(3)) of `arXiv:2609.23922`; see
  `DilutionLimits` for `\label{lem:dust}` part (4), and `\label{cor:dilexact}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Universal Deletion Ceiling -/

section UniversalCeiling

/-- Every singleton subset is $B_h[g]$ for $g \ge 1$, so $\delta_{h,g}(p) \le 1 - p(a)$ for
every point $a$. -/
theorem sidonDeletionCost_le_one_sub_apply {G : Type*} [AddCommMonoid G] {g : ℕ} (hg : 1 ≤ g)
    (h : ℕ) (p : PMF G) (a : G) :
    sidonDeletionCost g h p ≤ 1 - (p a).toReal := by
  classical
  rw [sidonDeletionCost_def]
  have hadm : IsAdmissible (symSum h) g (({a} : Finset G) : Set G) := by
    rw [isAdmissible_symSum_iff, Finset.coe_singleton]
    exact Set.subsingleton_singleton.isAddSidonOfOrder hg
  simpa using deletionCostOn_le_of_finset (symSum h) g p hadm

/-- Universal deletion ceiling for a single distribution: $\delta_{h,g}(p) \le 1 - \sup_a p(a)$
whenever $g \ge 1$. -/
theorem sidonDeletionCost_le_one_sub_iSup {G : Type*} [AddCommMonoid G] {g : ℕ} (hg : 1 ≤ g)
    (h : ℕ) (p : PMF G) :
    sidonDeletionCost g h p ≤ 1 - (⨆ a : G, p a).toReal := by
  have hle1 : sidonDeletionCost g h p ≤ 1 := by
    rw [sidonDeletionCost_def]
    exact deletionCostOn_le_one (symSum h) g p
  have hiSup_le : ⨆ a : G, p a ≤ ENNReal.ofReal (1 - sidonDeletionCost g h p) := iSup_le fun a ↦ by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top a)]
    exact ENNReal.ofReal_le_ofReal (by linarith [sidonDeletionCost_le_one_sub_apply hg h p a])
  linarith [ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hle1) hiSup_le]

/-- Universal deletion ceiling for the extremal stability modulus:
$\Phi^{[g]}_{\alpha,\beta,D,h}(C) \le 1 - m_\beta(D)$ for all $g \ge 1$, $\alpha, \beta, D > 0$,
and $C \in \mathbb{R}$. -/
theorem extremalListStability_le_one_sub_leastMaxAtom {g : ℕ} (hg : 1 ≤ g) {α β D : ℝ}
    (hβ : 0 < β) (hD : 0 < D) (h : ℕ) (C : ℝ) :
    extremalListStability g α β D h C ≤ 1 - leastMaxAtom β D := by
  rw [extremalListStability_def]
  set S := { r : ℝ | ∃ (G : Type) (_ : AddCommGroup G) (p : PMF G),
    RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }
  have hm_lt : leastMaxAtom β D < 1 := (leastMaxAtom_mem_Ioo hβ hD).2
  by_cases hne : S.Nonempty
  · refine csSup_le hne fun r ⟨G, _, p, _, _, hpD, hr⟩ ↦ ?_
    rw [renyiEntropy_def] at hpD
    obtain ⟨a, ha⟩ := exists_atom_ge_leastMaxAtom_of_pmfRenyiEntropy_le p hβ hD hpD
    rw [hr]
    exact (sidonDeletionCost_le_one_sub_apply hg h p a).trans (sub_le_sub_left ha 1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    linarith

end UniversalCeiling

/-! ### Sum-Type Multiset Decomposition and Dusted-Core Embeddings -/

section SumDecompositionAndDigits

/-- Core multiset of an $h$-multiset on `G₀ ⊕ Fin N`, collecting all `Sum.inl` entries. -/
def coreMultiset {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) : Multiset G₀ :=
  (v : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getLeft?

/-- Dust multiset of an $h$-multiset on `G₀ ⊕ Fin N`, collecting all `Sum.inr` entries. -/
def dustMultiset {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) : Multiset (Fin N) :=
  (v : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getRight?

lemma coreMultiset_def {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) :
    coreMultiset v = (v : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getLeft? :=
  rfl

lemma dustMultiset_def {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) :
    dustMultiset v = (v : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getRight? :=
  rfl

private lemma filterMap_inl_add_inr {G₀ : Type*} {N : ℕ} (m : Multiset (G₀ ⊕ Fin N)) :
    (m.filterMap Sum.getLeft?).map Sum.inl + (m.filterMap Sum.getRight?).map Sum.inr = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rcases x with a | k
    · simp [Multiset.filterMap_cons, ih]
    · simp [Multiset.filterMap_cons, ih]

private lemma filterMap_map_inl_left {G₀ : Type*} {N : ℕ} (m : Multiset G₀) :
    (m.map Sum.inl : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getLeft? = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

private lemma filterMap_map_inr_left {G₀ : Type*} {N : ℕ} (m : Multiset (Fin N)) :
    (m.map Sum.inr : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getLeft? = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons k m ih => simp [Multiset.filterMap_cons, ih]

private lemma filterMap_map_inl_right {G₀ : Type*} {N : ℕ} (m : Multiset G₀) :
    (m.map Sum.inl : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getRight? = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [Multiset.filterMap_cons, ih]

private lemma filterMap_map_inr_right {G₀ : Type*} {N : ℕ} (m : Multiset (Fin N)) :
    (m.map Sum.inr : Multiset (G₀ ⊕ Fin N)).filterMap Sum.getRight? = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons k m ih => simp [ih]

lemma coreMultiset_map_inl_add_dustMultiset_map_inr {G₀ : Type*} {N h : ℕ}
    (v : Sym (G₀ ⊕ Fin N) h) :
    (coreMultiset v).map Sum.inl + (dustMultiset v).map Sum.inr =
      (v : Multiset (G₀ ⊕ Fin N)) := by
  rw [coreMultiset_def, dustMultiset_def, filterMap_inl_add_inr]

lemma card_coreMultiset_add_card_dustMultiset {G₀ : Type*} {N h : ℕ}
    (v : Sym (G₀ ⊕ Fin N) h) :
    (coreMultiset v).card + (dustMultiset v).card = h := by
  have hcard := congrArg Multiset.card (coreMultiset_map_inl_add_dustMultiset_map_inr v)
  simpa using hcard

lemma card_coreMultiset_le {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) :
    (coreMultiset v).card ≤ h :=
  Nat.le.intro (card_coreMultiset_add_card_dustMultiset v)

lemma sym_ext_of_core_dust_eq {G₀ : Type*} {N h : ℕ} {v₁ v₂ : Sym (G₀ ⊕ Fin N) h}
    (hc : coreMultiset v₁ = coreMultiset v₂) (hd : dustMultiset v₁ = dustMultiset v₂) :
    v₁ = v₂ := by
  apply Sym.ext
  rw [← coreMultiset_map_inl_add_dustMultiset_map_inr v₁,
    ← coreMultiset_map_inl_add_dustMultiset_map_inr v₂, hc, hd]

lemma mem_coreMultiset_iff {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) (a : G₀) :
    a ∈ coreMultiset v ↔ Sum.inl a ∈ v := by
  rw [coreMultiset_def, Multiset.mem_filterMap, ← Sym.mem_coe]
  refine ⟨fun ⟨x, hx, hxl⟩ ↦ ?_, fun ha ↦ ⟨Sum.inl a, ha, rfl⟩⟩
  rcases x with a' | k
  · simp only [Sum.getLeft?, Option.some.injEq] at hxl
    exact hxl ▸ hx
  · simp at hxl

lemma mem_dustMultiset_iff {G₀ : Type*} {N h : ℕ} (v : Sym (G₀ ⊕ Fin N) h) (k : Fin N) :
    k ∈ dustMultiset v ↔ Sum.inr k ∈ v := by
  rw [dustMultiset_def, Multiset.mem_filterMap, ← Sym.mem_coe]
  refine ⟨fun ⟨x, hx, hxr⟩ ↦ ?_, fun hk ↦ ⟨Sum.inr k, hk, rfl⟩⟩
  rcases x with a | k'
  · simp at hxr
  · simp only [Sum.getRight?, Option.some.injEq] at hxr
    exact hxr ▸ hx

lemma symSum_map_emb {G₀ G : Type*} [AddCommMonoid G] {N h : ℕ}
    (emb : G₀ ⊕ Fin N → G) (v : Sym (G₀ ⊕ Fin N) h) :
    symSum h (v.map emb) =
      ((coreMultiset v).map (emb ∘ Sum.inl)).sum +
        ((dustMultiset v).map (emb ∘ Sum.inr)).sum := by
  rw [symSum_def, Sym.coe_map]
  conv_lhs => rw [← coreMultiset_map_inl_add_dustMultiset_map_inr v]
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]

lemma prod_map_emb {G₀ : Type*} {N h : ℕ} (f : G₀ ⊕ Fin N → ℝ≥0∞)
    (v : Sym (G₀ ⊕ Fin N) h) :
    ((v : Multiset (G₀ ⊕ Fin N)).map f).prod =
      ((coreMultiset v).map (f ∘ Sum.inl)).prod *
        ((dustMultiset v).map (f ∘ Sum.inr)).prod := by
  conv_lhs => rw [← coreMultiset_map_inl_add_dustMultiset_map_inr v]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]

/-- Joins a $j$-multiset of core elements and an $(h - j)$-multiset of dust indices into an
$h$-multiset on `G₀ ⊕ Fin N`. -/
def joinSym {G₀ : Type*} {N h : ℕ} (j : ℕ) (hjh : j ≤ h)
    (uL : Sym G₀ j) (uR : Sym (Fin N) (h - j)) : Sym (G₀ ⊕ Fin N) h :=
  ⟨(uL : Multiset G₀).map Sum.inl + (uR : Multiset (Fin N)).map Sum.inr, by
    simp [hjh]⟩

@[simp]
lemma coreMultiset_joinSym {G₀ : Type*} {N h : ℕ} (j : ℕ) (hjh : j ≤ h)
    (uL : Sym G₀ j) (uR : Sym (Fin N) (h - j)) :
    coreMultiset (joinSym j hjh uL uR) = (uL : Multiset G₀) := by
  rw [coreMultiset_def, joinSym]
  exact (Multiset.filterMap_add _ _ _).trans
    (by rw [filterMap_map_inl_left, filterMap_map_inr_left, add_zero])

@[simp]
lemma dustMultiset_joinSym {G₀ : Type*} {N h : ℕ} (j : ℕ) (hjh : j ≤ h)
    (uL : Sym G₀ j) (uR : Sym (Fin N) (h - j)) :
    dustMultiset (joinSym j hjh uL uR) = (uR : Multiset (Fin N)) := by
  rw [dustMultiset_def, joinSym]
  exact (Multiset.filterMap_add _ _ _).trans
    (by rw [filterMap_map_inl_right, filterMap_map_inr_right, zero_add])

private lemma sigma_sym_ext {G₀ : Type*} {N h j₁ j₂ : ℕ} (hj : j₁ = j₂)
    {h₁ : j₁ < h + 1} {h₂ : j₂ < h + 1}
    {uL₁ : Sym G₀ j₁} {uL₂ : Sym G₀ j₂}
    {uR₁ : Sym (Fin N) (h - j₁)} {uR₂ : Sym (Fin N) (h - j₂)}
    (hL : (uL₁ : Multiset G₀) = uL₂) (hR : (uR₁ : Multiset (Fin N)) = uR₂) :
    (⟨⟨j₁, h₁⟩, uL₁, uR₁⟩ : Σ k : Fin (h + 1), Sym G₀ k × Sym (Fin N) (h - k)) =
      ⟨⟨j₂, h₂⟩, uL₂, uR₂⟩ := by
  subst hj
  obtain rfl : uL₁ = uL₂ := Sym.ext hL
  obtain rfl : uR₁ = uR₂ := Sym.ext hR
  rfl

/-- Decomposition equivalence splitting `Sym (G₀ ⊕ Fin N) h` by the number $j \le h$ of core
elements. -/
def joinSymEquiv (G₀ : Type*) (N h : ℕ) :
    (Σ j : Fin (h + 1), Sym G₀ j × Sym (Fin N) (h - j)) ≃ Sym (G₀ ⊕ Fin N) h where
  toFun p := joinSym p.1.1 (Nat.lt_succ_iff.mp p.1.2) p.2.1 p.2.2
  invFun v :=
    ⟨⟨(coreMultiset v).card, Nat.lt_succ_of_le (card_coreMultiset_le v)⟩,
      ⟨coreMultiset v, rfl⟩,
      ⟨dustMultiset v, Nat.eq_sub_of_add_eq' (card_coreMultiset_add_card_dustMultiset v)⟩⟩
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, uL, uR⟩
    exact sigma_sym_ext (by rw [coreMultiset_joinSym, Sym.card_coe])
      (coreMultiset_joinSym _ _ _ _) (dustMultiset_joinSym _ _ _ _)
  right_inv v := by
    apply sym_ext_of_core_dust_eq
    · exact coreMultiset_joinSym _ _ _ _
    · exact dustMultiset_joinSym _ _ _ _

/-- Predicate capturing a valid realization of the dusted-core set inside an additive group `G`:
`emb` is injective on core+dust elements supported in `A₀`, and two $h$-multisets have equal sums
in `G` iff they have the same core multiplicity, the same dust multiset, and equal core sums in
`G₀`. -/
def IsDustedCoreEmbedding {G₀ G : Type*} [AddCommMonoid G₀] [AddCommMonoid G]
    (N h : ℕ) (A₀ : Set G₀) (emb : G₀ ⊕ Fin N → G) : Prop :=
  Set.InjOn emb (Sum.inl '' A₀ ∪ Sum.inr '' Set.univ) ∧
    ∀ v₁ v₂ : Sym (G₀ ⊕ Fin N) h,
      (∀ a ∈ coreMultiset v₁, a ∈ A₀) → (∀ a ∈ coreMultiset v₂, a ∈ A₀) →
      (symSum h (v₁.map emb) = symSum h (v₂.map emb) ↔
        (coreMultiset v₁).card = (coreMultiset v₂).card ∧
          dustMultiset v₁ = dustMultiset v₂ ∧
          (coreMultiset v₁).sum = (coreMultiset v₂).sum)

lemma isDustedCoreEmbedding_def {G₀ G : Type*} [AddCommMonoid G₀] [AddCommMonoid G]
    (N h : ℕ) (A₀ : Set G₀) (emb : G₀ ⊕ Fin N → G) :
    IsDustedCoreEmbedding N h A₀ emb =
      (Set.InjOn emb (Sum.inl '' A₀ ∪ Sum.inr '' Set.univ) ∧
        ∀ v₁ v₂ : Sym (G₀ ⊕ Fin N) h,
          (∀ a ∈ coreMultiset v₁, a ∈ A₀) → (∀ a ∈ coreMultiset v₂, a ∈ A₀) →
          (symSum h (v₁.map emb) = symSum h (v₂.map emb) ↔
            (coreMultiset v₁).card = (coreMultiset v₂).card ∧
              dustMultiset v₁ = dustMultiset v₂ ∧
              (coreMultiset v₁).sum = (coreMultiset v₂).sum)) :=
  rfl

lemma isAddSidonOfOrder_of_le {G : Type*} [AddCommMonoid G] {S : Set G} {j h g : ℕ}
    (hj : 1 ≤ j) (hjh : j ≤ h) (hS : Set.IsAddSidonOfOrder S h g) :
    Set.IsAddSidonOfOrder S j g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjh
  induction k with
  | zero => simpa using hS
  | succ k ih =>
    exact ih (by omega) (Set.IsAddSidonOfOrder.of_succ (by omega) hS)

private lemma multiset_count_sum_eq_card {M : ℕ} {f : Fin M → ℤ} (hf : Function.Injective f)
    (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ Set.range f) :
    ∑ j : Fin M, m.count (f j) = m.card := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    obtain ⟨j₀, rfl⟩ := hm x (Multiset.mem_cons_self x m)
    have ih' := ih fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.count_cons, hf.eq_iff, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Multiset.card_cons, ih']

private lemma multiset_count_sum_mul_eq_sum {M : ℕ} {f : Fin M → ℤ} (hf : Function.Injective f)
    (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ Set.range f) :
    ∑ j : Fin M, (m.count (f j) : ℤ) * f j = m.sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    obtain ⟨j₀, rfl⟩ := hm x (Multiset.mem_cons_self x m)
    have ih' := ih fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.count_cons, hf.eq_iff, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Multiset.sum_cons, ih', add_comm (f j₀)]

/-- Explicit $B_h$ sequence of positive integers given by $t_k = (h + 1)^k$. -/
def powAddSidon (h N : ℕ) (k : Fin N) : ℤ :=
  ((h + 1 : ℕ) : ℤ) ^ (k : ℕ)

lemma powAddSidon_def (h N : ℕ) (k : Fin N) :
    powAddSidon h N k = ((h + 1 : ℕ) : ℤ) ^ (k : ℕ) :=
  rfl

lemma strictMono_powAddSidon {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    StrictMono (powAddSidon h N) := by
  intro k₁ k₂ hk
  simp only [powAddSidon_def]
  exact pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < h + 1)) hk

lemma one_le_powAddSidon (h N : ℕ) (k : Fin N) :
    (1 : ℤ) ≤ powAddSidon h N k := by
  rw [powAddSidon_def]
  exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ h + 1))

lemma isAddSidonOfOrder_powAddSidon {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    Set.IsAddSidonOfOrder (Set.range (powAddSidon h N)) h 1 := by
  classical
  rw [Set.isAddSidonOfOrder_iff]
  intro z F hF
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
  have hinj := (strictMono_powAddSidon hh N).injective
  let c : Sym ℤ h → ℕ → ℕ := fun u j ↦
    if hj : j < N then (u : Multiset ℤ).count (powAddSidon h N ⟨j, hj⟩) else 0
  have hc_lt : ∀ u ∈ F, ∀ j < N, c u j < h + 1 := by
    intro u hu j hj
    dsimp only [c]
    rw [dite_eq_left hj]
    have hle : (u : Multiset ℤ).count (powAddSidon h N ⟨j, hj⟩) ≤
        ∑ i : Fin N, (u : Multiset ℤ).count (powAddSidon h N i) :=
      Finset.single_le_sum (f := fun i : Fin N ↦ (u : Multiset ℤ).count (powAddSidon h N i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨j, hj⟩ : Fin N))
    rw [multiset_count_sum_eq_card hinj u (fun x hx ↦ (hF u hu).1 x hx), Sym.card_coe] at hle
    omega
  have hsum_eq : ∑ j ∈ Finset.range N, c u₁ j * (h + 1) ^ j =
      ∑ j ∈ Finset.range N, c u₂ j * (h + 1) ^ j := by
    have hfin : ∀ u ∈ F, ((∑ j ∈ Finset.range N, c u j * (h + 1) ^ j : ℕ) : ℤ) = z := by
      intro u hu
      push_cast
      rw [← Finset.sum_coe_sort (Finset.range N) (fun j ↦ (c u j : ℤ) * ((h : ℤ) + 1) ^ j)]
      have hcongr : ∑ j : (Finset.range N), ((c u j.1 : ℤ) * ((h : ℤ) + 1) ^ (j.1 : ℕ)) =
          ∑ j : Fin N, ((u : Multiset ℤ).count (powAddSidon h N j) : ℤ) * powAddSidon h N j := by
        refine Finset.sum_nbij'
          (fun j : (Finset.range N) ↦ (⟨j.1, Finset.mem_range.mp j.2⟩ : Fin N))
          (fun j : Fin N ↦ (⟨j.1, Finset.mem_range.mpr j.2⟩ : (Finset.range N)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ by ext; rfl) (fun j _ ↦ by ext; rfl) (fun j _ ↦ ?_)
        have hj : j.1 < N := Finset.mem_range.mp j.2
        simp only [c, dite_eq_left hj, powAddSidon_def]
        norm_cast
      rw [hcongr, multiset_count_sum_mul_eq_sum hinj u (fun x hx ↦ (hF u hu).1 x hx)]
      exact (hF u hu).2
    exact Int.ofNat.inj ((hfin u₁ hu₁).trans (hfin u₂ hu₂).symm)
  have hcdig := Nat.eq_of_sum_range_mul_pow_eq (by omega : 2 ≤ h + 1)
    (hc_lt u₁ hu₁) (hc_lt u₂ hu₂) hsum_eq
  apply Sym.ext
  ext x
  by_cases hx : x ∈ Set.range (powAddSidon h N)
  · obtain ⟨⟨j, hj⟩, rfl⟩ := hx
    have h0 := hcdig j hj
    simpa [c, dite_eq_left hj] using h0
  · exact (Multiset.count_eq_zero.mpr fun hmem ↦ hx ((hF u₁ hu₁).1 x hmem)).trans
      (Multiset.count_eq_zero.mpr fun hmem ↦ hx ((hF u₂ hu₂).1 x hmem)).symm

end SumDecompositionAndDigits

/-! ### The Dusted-Core Template and Its Invariants -/

section DustedCoreTemplateAndInvariants

private lemma tsum_sum_ennreal {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' x : α ⊕ β, Sum.elim f g x) = (∑' a, f a) + (∑' b, g b) :=
  Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable

private lemma multiset_sum_mk {G₁ G₂ : Type*} [AddCommMonoid G₁] [AddCommMonoid G₂] {ι : Type*}
    (m : Multiset ι) (f : ι → G₁) (g : ι → G₂) :
    (m.map fun x ↦ (f x, g x)).sum = ((m.map f).sum, (m.map g).sum) := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons x m ih => simp [ih]

lemma sum_dustedCoreBase_weights {G₀ : Type*} (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑' x : G₀ ⊕ Fin N, Sum.elim (fun a ↦ ENNReal.ofReal (1 - q) * ρ a)
      (fun _ : Fin N ↦ ENNReal.ofReal (q / N)) x = 1 := by
  rw [tsum_sum_ennreal]
  have hL : (∑' a : G₀, ENNReal.ofReal (1 - q) * ρ a) = ENNReal.ofReal (1 - q) := by
    rw [ENNReal.tsum_mul_left, ρ.tsum_coe, mul_one]
  have hR : (∑' _ : Fin N, ENNReal.ofReal (q / N)) = ENNReal.ofReal q := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      mul_div_cancel₀ q (Nat.cast_ne_zero.mpr (by omega))]
  rw [hL, hR, ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0, sub_add_cancel, ENNReal.ofReal_one]

/-- Pre-embedding dusted-core distribution on `G₀ ⊕ Fin N` assigning mass $(1 - q)\rho(a)$ to
`Sum.inl a` and $q / N$ to `Sum.inr k`. -/
def dustedCoreBasePMF {G₀ : Type*} (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (G₀ ⊕ Fin N) :=
  ⟨Sum.elim (fun a ↦ ENNReal.ofReal (1 - q) * ρ a)
      (fun _ : Fin N ↦ ENNReal.ofReal (q / N)),
    CompleteLattice.summable.hasSum_iff.2 (sum_dustedCoreBase_weights ρ hN hq0 hq1)⟩

lemma dustedCoreBasePMF_def {G₀ : Type*} (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (dustedCoreBasePMF ρ hN hq0 hq1 : G₀ ⊕ Fin N → ℝ≥0∞) =
      Sum.elim (fun a ↦ ENNReal.ofReal (1 - q) * ρ a)
        (fun _ : Fin N ↦ ENNReal.ofReal (q / N)) :=
  rfl

@[simp, grind =]
lemma dustedCoreBasePMF_apply_inl {G₀ : Type*} (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : G₀) :
    dustedCoreBasePMF ρ hN hq0 hq1 (Sum.inl a) = ENNReal.ofReal (1 - q) * ρ a :=
  rfl

@[simp, grind =]
lemma dustedCoreBasePMF_apply_inr {G₀ : Type*} (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin N) :
    dustedCoreBasePMF ρ hN hq0 hq1 (Sum.inr k) = ENNReal.ofReal (q / N) :=
  rfl

lemma support_dustedCoreBasePMF_subset {G₀ : Type*} (ρ : PMF G₀) {A₀ : Set G₀}
    (hρ : ρ.support ⊆ A₀) {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (dustedCoreBasePMF ρ hN hq0 hq1).support ⊆ Sum.inl '' A₀ ∪ Sum.inr '' Set.univ := by
  rintro (a | k) hx
  · rw [PMF.mem_support_iff, dustedCoreBasePMF_apply_inl, mul_ne_zero_iff] at hx
    exact Or.inl ⟨a, hρ ((ρ.mem_support_iff a).mpr hx.2), rfl⟩
  · exact Or.inr ⟨k, Set.mem_univ k, rfl⟩

lemma mem_support_dustedCoreBasePMF_iff {G₀ : Type*} (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : G₀ ⊕ Fin N) :
    x ∈ (dustedCoreBasePMF ρ hN hq0.le hq1.le).support ↔
      (∃ a ∈ ρ.support, x = Sum.inl a) ∨ (∃ k : Fin N, x = Sum.inr k) := by
  rcases x with a | k
  · rw [PMF.mem_support_iff, dustedCoreBasePMF_apply_inl, mul_ne_zero_iff]
    have h1q : ENNReal.ofReal (1 - q) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq1)).ne'
    simp [h1q]
  · rw [PMF.mem_support_iff, dustedCoreBasePMF_apply_inr]
    have hqN : ENNReal.ofReal (q / N) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos hq0 (Nat.cast_pos.mpr hN))).ne'
    simp [hqN]

/-- Canonical embedding of `G₀ ⊕ Fin N` into `G₀ × ℤ` placing the core at height `1` and the
dust at `(0, B * t k)`. -/
def dustedCoreEmbed (G₀ : Type*) [Zero G₀] {N : ℕ} (B : ℤ) (t : Fin N → ℤ) :
    G₀ ⊕ Fin N → G₀ × ℤ :=
  Sum.elim (fun a ↦ (a, 1)) (fun k ↦ (0, B * t k))

lemma dustedCoreEmbed_def (G₀ : Type*) [Zero G₀] {N : ℕ} (B : ℤ) (t : Fin N → ℤ) :
    dustedCoreEmbed G₀ B t = Sum.elim (fun a ↦ (a, 1)) (fun k ↦ (0, B * t k)) :=
  rfl

@[simp, grind =]
lemma dustedCoreEmbed_inl (G₀ : Type*) [Zero G₀] {N : ℕ} (B : ℤ) (t : Fin N → ℤ) (a : G₀) :
    dustedCoreEmbed G₀ B t (Sum.inl a) = (a, 1) :=
  rfl

@[simp, grind =]
lemma dustedCoreEmbed_inr (G₀ : Type*) [Zero G₀] {N : ℕ} (B : ℤ) (t : Fin N → ℤ) (k : Fin N) :
    dustedCoreEmbed G₀ B t (Sum.inr k) = (0, B * t k) :=
  rfl

/-- The dusted-core probability mass function $X^{(q)}_{\rho,N}$ on $G_0 \times \mathbb{Z}$. -/
def dustedCorePMF {G₀ : Type*} [Zero G₀] (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    (B : ℤ) (t : Fin N → ℤ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (G₀ × ℤ) :=
  (dustedCoreBasePMF ρ hN hq0 hq1).map (dustedCoreEmbed G₀ B t)

lemma dustedCorePMF_def {G₀ : Type*} [Zero G₀] (ρ : PMF G₀) {N : ℕ} (hN : 1 ≤ N)
    (B : ℤ) (t : Fin N → ℤ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    dustedCorePMF ρ hN B t hq0 hq1 =
      (dustedCoreBasePMF ρ hN hq0 hq1).map (dustedCoreEmbed G₀ B t) :=
  rfl

lemma injective_dustedCoreEmbed (G₀ : Type*) [Zero G₀] {N : ℕ} {B : ℤ} (hB : (1 : ℤ) < B)
    {t : Fin N → ℤ} (ht_inj : Function.Injective t) (ht_pos : ∀ k, (1 : ℤ) ≤ t k) :
    Function.Injective (dustedCoreEmbed G₀ B t) := by
  rintro (a₁ | k₁) (a₂ | k₂) h
  · simpa using h
  · have h2 : (1 : ℤ) = B * t k₂ := (Prod.mk.inj h).2
    nlinarith [ht_pos k₂]
  · have h2 : B * t k₁ = (1 : ℤ) := (Prod.mk.inj h).2
    nlinarith [ht_pos k₁]
  · exact congrArg Sum.inr (ht_inj (mul_left_cancel₀ (by omega : B ≠ 0) (Prod.mk.inj h).2))

private lemma symSum_dustedCoreEmbed {G₀ : Type*} [AddCommMonoid G₀] {N h : ℕ}
    (B : ℤ) (t : Fin N → ℤ) (v : Sym (G₀ ⊕ Fin N) h) :
    symSum h (v.map (dustedCoreEmbed G₀ B t)) =
      ((coreMultiset v).sum,
        ((coreMultiset v).card : ℤ) + B * ((dustMultiset v).map t).sum) := by
  rw [symSum_map_emb]
  have h1 : ((coreMultiset v).map (dustedCoreEmbed G₀ B t ∘ Sum.inl)).sum =
      ((coreMultiset v).sum, ((coreMultiset v).card : ℤ)) := by
    change ((coreMultiset v).map fun a ↦ (a, (1 : ℤ))).sum = _
    rw [multiset_sum_mk, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul, mul_one]
  have h2 : ((dustMultiset v).map (dustedCoreEmbed G₀ B t ∘ Sum.inr)).sum =
      (0, B * ((dustMultiset v).map t).sum) := by
    change ((dustMultiset v).map fun k ↦ ((0 : G₀), B * t k)).sum = _
    rw [multiset_sum_mk, Multiset.map_const', Multiset.sum_replicate, smul_zero]
    have hmap : (dustMultiset v).map (fun k ↦ B * t k) =
        ((dustMultiset v).map t).map (fun x : ℤ ↦ B * x) := by
      rw [Multiset.map_map]; rfl
    rw [hmap, Multiset.sum_map_mul_left, Multiset.map_id']
  rw [h1, h2, Prod.mk_add_mk, add_zero]

lemma isDustedCoreEmbedding_dustedCoreEmbed (G₀ : Type*) [AddCommMonoid G₀] {N h : ℕ}
    (hh : 2 ≤ h) {B : ℤ} (hB : (h : ℤ) < B) {t : Fin N → ℤ}
    (ht_inj : Function.Injective t) (ht_pos : ∀ k, (1 : ℤ) ≤ t k)
    (ht_sidon : Set.IsAddSidonOfOrder (Set.range t) h 1) :
    IsDustedCoreEmbedding N h (Set.univ : Set G₀) (dustedCoreEmbed G₀ B t) := by
  refine ⟨(injective_dustedCoreEmbed G₀ (by omega) ht_inj ht_pos).injOn,
    fun v₁ v₂ _ _ ↦ ⟨fun hsum ↦ ?_, fun ⟨hcard, hdust, hcsum⟩ ↦ ?_⟩⟩
  · rw [symSum_dustedCoreEmbed, symSum_dustedCoreEmbed, Prod.mk.injEq] at hsum
    rcases hsum with ⟨hcore_sum, h2⟩
    have hj₁ : ((coreMultiset v₁).card : ℤ) ≤ h := Int.ofNat_le.mpr (card_coreMultiset_le v₁)
    have hj₂ : ((coreMultiset v₂).card : ℤ) ≤ h := Int.ofNat_le.mpr (card_coreMultiset_le v₂)
    have hdiff : ((coreMultiset v₁).card : ℤ) - (coreMultiset v₂).card =
        B * (((dustMultiset v₂).map t).sum - ((dustMultiset v₁).map t).sum) := by linarith
    have hq_zero : ((dustMultiset v₂).map t).sum - ((dustMultiset v₁).map t).sum = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : ((dustMultiset v₂).map t).sum - ((dustMultiset v₁).map t).sum ≤ -1 := by omega
        nlinarith
      · have hge1 : 1 ≤ ((dustMultiset v₂).map t).sum - ((dustMultiset v₁).map t).sum := by omega
        nlinarith
    have hcard_eq : (coreMultiset v₁).card = (coreMultiset v₂).card := by nlinarith
    have hdust_sum : ((dustMultiset v₁).map t).sum = ((dustMultiset v₂).map t).sum := by omega
    refine ⟨hcard_eq, ?_, hcore_sum⟩
    have hd_card : (dustMultiset v₁).card = (dustMultiset v₂).card := by
      have hc1 := card_coreMultiset_add_card_dustMultiset v₁
      have hc2 := card_coreMultiset_add_card_dustMultiset v₂
      omega
    rcases Nat.eq_zero_or_pos (dustMultiset v₁).card with hd0 | hdpos
    · exact (Multiset.card_eq_zero.mp hd0).trans (Multiset.card_eq_zero.mp (hd_card ▸ hd0)).symm
    · let m := (dustMultiset v₁).card
      have hm_le : m ≤ h := by
        have hc1 := card_coreMultiset_add_card_dustMultiset v₁
        omega
      have hsid_m : Set.IsAddSidonOfOrder (Set.range t) m 1 :=
        isAddSidonOfOrder_of_le hdpos hm_le ht_sidon
      let u₁ : Sym ℤ m := ⟨(dustMultiset v₁).map t, by simp [m]⟩
      let u₂ : Sym ℤ m := ⟨(dustMultiset v₂).map t, by simp [m, hd_card]⟩
      have hu₁ : (∀ x ∈ u₁, x ∈ Set.range t) ∧ (u₁ : Multiset ℤ).sum =
          ((dustMultiset v₁).map t).sum :=
        ⟨fun x hx ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨k, rfl⟩, rfl⟩
      have hu₂ : (∀ x ∈ u₂, x ∈ Set.range t) ∧ (u₂ : Multiset ℤ).sum =
          ((dustMultiset v₁).map t).sum :=
        ⟨fun x hx ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨k, rfl⟩,
          hdust_sum.symm⟩
      have hcard_pair := hsid_m ((dustMultiset v₁).map t).sum {u₁, u₂} fun u hu ↦
        (Finset.mem_insert.mp hu).elim (· ▸ hu₁) fun hu' ↦ (Finset.mem_singleton.mp hu') ▸ hu₂
      have hu_eq : u₁ = u₂ := by
        by_contra hune
        have h2 : ({u₁, u₂} : Finset (Sym ℤ m)).card = 2 := Finset.card_pair hune
        omega
      exact Multiset.map_injective ht_inj (congrArg Sym.toMultiset hu_eq)
  · rw [symSum_dustedCoreEmbed, symSum_dustedCoreEmbed, hcard, hdust, hcsum]

lemma isAddSidonOfOrder_empty_finset {G₀ : Type*} [AddCommMonoid G₀] {h g : ℕ}
    (hg : 1 ≤ g) :
    Set.IsAddSidonOfOrder ((∅ : Finset G₀) : Set G₀) h g := by
  rw [Finset.coe_empty]
  rcases eq_or_ne h 0 with rfl | hh
  · exact Set.isAddSidonOfOrder_zero hg
  · exact Set.isAddSidonOfOrder_empty (Nat.pos_of_ne_zero hh)

/-- Maximum $\rho$-mass of a $B_h[g]$ subset $S_0 \subseteq A_0$, denoted $\mu_g(\rho)$ in the
paper. -/
def maxSidonMass (g h : ℕ) {G₀ : Type*} [AddCommGroup G₀] (A₀ : Finset G₀) (ρ : PMF G₀) : ℝ :=
  if hg : 1 ≤ g then
    Finset.sup'
      (@Finset.filter (Finset G₀) (fun S₀ : Finset G₀ ↦
        Set.IsAddSidonOfOrder (S₀ : Set G₀) h g) (Classical.decPred _) A₀.powerset)
      ⟨∅, (@Finset.mem_filter (Finset G₀) (fun S₀ : Finset G₀ ↦
        Set.IsAddSidonOfOrder (S₀ : Set G₀) h g) (Classical.decPred _) A₀.powerset ∅).mpr
        ⟨Finset.empty_mem_powerset A₀, isAddSidonOfOrder_empty_finset hg⟩⟩
      (fun S₀ ↦ ∑ a ∈ S₀, (ρ a).toReal)
  else 0

lemma maxSidonMass_def (g h : ℕ) {G₀ : Type*} [AddCommGroup G₀] (A₀ : Finset G₀)
    (ρ : PMF G₀) :
    maxSidonMass g h A₀ ρ =
      if hg : 1 ≤ g then
        Finset.sup'
          (@Finset.filter (Finset G₀) (fun S₀ : Finset G₀ ↦
            Set.IsAddSidonOfOrder (S₀ : Set G₀) h g) (Classical.decPred _) A₀.powerset)
          ⟨∅, (@Finset.mem_filter (Finset G₀) (fun S₀ : Finset G₀ ↦
            Set.IsAddSidonOfOrder (S₀ : Set G₀) h g) (Classical.decPred _) A₀.powerset ∅).mpr
            ⟨Finset.empty_mem_powerset A₀, isAddSidonOfOrder_empty_finset hg⟩⟩
          (fun S₀ ↦ ∑ a ∈ S₀, (ρ a).toReal)
      else 0 :=
  rfl

lemma sum_toReal_le_maxSidonMass {g h : ℕ} (hg : 1 ≤ g) {G₀ : Type*} [AddCommGroup G₀]
    {A₀ S₀ : Finset G₀} (ρ : PMF G₀) (hsub : S₀ ⊆ A₀)
    (hsidon : Set.IsAddSidonOfOrder (S₀ : Set G₀) h g) :
    ∑ a ∈ S₀, (ρ a).toReal ≤ maxSidonMass g h A₀ ρ := by
  rw [maxSidonMass_def, dite_eq_left hg]
  exact Finset.le_sup' (fun S : Finset G₀ ↦ ∑ a ∈ S, (ρ a).toReal)
    ((@Finset.mem_filter (Finset G₀) _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_powerset.mpr hsub, hsidon⟩)

lemma exists_subset_isAddSidonOfOrder_mass_eq {g h : ℕ} (hg : 1 ≤ g) {G₀ : Type*}
    [AddCommGroup G₀] (A₀ : Finset G₀) (ρ : PMF G₀) :
    ∃ S₀ ⊆ A₀, Set.IsAddSidonOfOrder (S₀ : Set G₀) h g ∧
      ∑ a ∈ S₀, (ρ a).toReal = maxSidonMass g h A₀ ρ := by
  rw [maxSidonMass_def, dite_eq_left hg]
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨∅, (@Finset.mem_filter (Finset G₀) (fun S₀ : Finset G₀ ↦
      Set.IsAddSidonOfOrder (S₀ : Set G₀) h g) (Classical.decPred _) A₀.powerset ∅).mpr
      ⟨Finset.empty_mem_powerset A₀, isAddSidonOfOrder_empty_finset hg⟩⟩
    (fun S : Finset G₀ ↦ ∑ a ∈ S, (ρ a).toReal)
  rw [@Finset.mem_filter (Finset G₀) _ (Classical.decPred _) _ _] at hS₀_mem
  exact ⟨S₀, Finset.mem_powerset.mp hS₀_mem.1, hS₀_mem.2, hS₀_eq.symm⟩

lemma maxSidonMass_nonneg (g h : ℕ) {G₀ : Type*} [AddCommGroup G₀] (A₀ : Finset G₀)
    (ρ : PMF G₀) :
    0 ≤ maxSidonMass g h A₀ ρ := by
  by_cases hg : 1 ≤ g
  · obtain ⟨S₀, _, _, hS₀⟩ := exists_subset_isAddSidonOfOrder_mass_eq hg A₀ ρ
    rw [← hS₀]
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  · rw [maxSidonMass_def, dite_eq_right hg]

lemma maxSidonMass_le_one (g h : ℕ) {G₀ : Type*} [AddCommGroup G₀] (A₀ : Finset G₀)
    (ρ : PMF G₀) :
    maxSidonMass g h A₀ ρ ≤ 1 := by
  by_cases hg : 1 ≤ g
  · obtain ⟨S₀, _, _, hS₀⟩ := exists_subset_isAddSidonOfOrder_mass_eq hg A₀ ρ
    rw [← hS₀, ← ENNReal.toReal_sum (fun a _ ↦ ρ.apply_ne_top a), ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (ρ.tsum_coe ▸ sum_le_tsum S₀)
  · rw [maxSidonMass_def, dite_eq_right hg]
    exact zero_le_one

/-! #### `\label{lem:dust}` Part (1): Fibre Structure -/

/-- Fibre characterization for any dusted-core embedding: two $h$-multisets supported on
`Sum.inl '' A₀ ∪ Sum.inr '' univ` have equal sums in `G` iff they share the same core count, the
same dust multiset, and equal core sums in `G₀`. In particular, any fibre containing a multiset
with at most one core element is a singleton. -/
theorem dustedCore_fibre_eq_iff {G₀ G : Type*} [AddCommMonoid G₀] [AddCommMonoid G]
    {N h : ℕ} {A₀ : Set G₀} {emb : G₀ ⊕ Fin N → G} (hemb : IsDustedCoreEmbedding N h A₀ emb)
    (v₁ v₂ : Sym (G₀ ⊕ Fin N) h)
    (hv₁ : ∀ a ∈ coreMultiset v₁, a ∈ A₀) (hv₂ : ∀ a ∈ coreMultiset v₂, a ∈ A₀) :
    symSum h (v₁.map emb) = symSum h (v₂.map emb) ↔
      (coreMultiset v₁).card = (coreMultiset v₂).card ∧
        dustMultiset v₁ = dustMultiset v₂ ∧
        (coreMultiset v₁).sum = (coreMultiset v₂).sum :=
  hemb.2 v₁ v₂ hv₁ hv₂

theorem dustedCore_fibre_singleton_of_card_le_one {G₀ G : Type*} [AddCommMonoid G₀]
    [AddCommMonoid G] {N h : ℕ} {A₀ : Set G₀} {emb : G₀ ⊕ Fin N → G}
    (hemb : IsDustedCoreEmbedding N h A₀ emb) (v₁ v₂ : Sym (G₀ ⊕ Fin N) h)
    (hv₁ : ∀ a ∈ coreMultiset v₁, a ∈ A₀) (hv₂ : ∀ a ∈ coreMultiset v₂, a ∈ A₀)
    (hcard1 : (coreMultiset v₁).card ≤ 1) (hsum : symSum h (v₁.map emb) = symSum h (v₂.map emb)) :
    v₁ = v₂ := by
  obtain ⟨hcard_eq, hdust_eq, hcsum_eq⟩ := (hemb.2 v₁ v₂ hv₁ hv₂).mp hsum
  apply sym_ext_of_core_dust_eq _ hdust_eq
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard1 with h0 | h1
  · exact (Multiset.card_eq_zero.mp h0).trans (Multiset.card_eq_zero.mp (hcard_eq ▸ h0)).symm
  · obtain ⟨a₁, ha₁⟩ := Multiset.card_eq_one.mp h1
    obtain ⟨a₂, ha₂⟩ := Multiset.card_eq_one.mp (hcard_eq ▸ h1)
    rw [ha₁, ha₂, Multiset.sum_singleton, Multiset.sum_singleton] at hcsum_eq
    rw [ha₁, ha₂, hcsum_eq]

/-! #### `\label{lem:dust}` Part (2): $B_h[g]$ Subsets and Deletion Cost -/

/-- A subset $S \subseteq \mathrm{emb}(\mathrm{inl}(A_0) \cup \mathrm{inr}(\mathrm{Fin}\, N))$ is a
$B_h[g]$ set in `G` iff its core preimage $\{a \in A_0 : \mathrm{emb}(\mathrm{inl}\, a) \in S\}$
is a $B_h[g]$ set in `G₀`. -/
theorem isAddSidonOfOrder_dustedCore_iff {G₀ G : Type*} [AddCommMonoid G₀] [AddCommMonoid G]
    {N h g : ℕ} (hg : 1 ≤ g) {A₀ : Set G₀} {emb : G₀ ⊕ Fin N → G}
    (hemb : IsDustedCoreEmbedding N h A₀ emb)
    {S : Set G} (hS : S ⊆ emb '' (Sum.inl '' A₀ ∪ Sum.inr '' Set.univ)) :
    Set.IsAddSidonOfOrder S h g ↔
      Set.IsAddSidonOfOrder { a ∈ A₀ | emb (Sum.inl a) ∈ S } h g := by
  classical
  let S₀ : Set G₀ := { a ∈ A₀ | emb (Sum.inl a) ∈ S }
  refine ⟨fun hSidon ↦ ?_, fun hSidon₀ ↦ ?_⟩
  · rw [Set.isAddSidonOfOrder_iff]
    intro z₀ F₀ hF₀
    let f₀ : G₀ → G := fun a ↦ emb (Sum.inl a)
    have hf₀_inj : Set.InjOn f₀ S₀ := fun a₁ ha₁ a₂ ha₂ hfa ↦ by
      have hinj := hemb.1 (Or.inl ⟨a₁, ha₁.1, rfl⟩) (Or.inl ⟨a₂, ha₂.1, rfl⟩) hfa
      exact Sum.inl.inj hinj
    have hF_inj : Set.InjOn (Sym.map f₀ : Sym G₀ h → Sym G h)
        { u : Sym G₀ h | ∀ a ∈ u, a ∈ S₀ } :=
      sym_map_injOn hf₀_inj
    rw [← Finset.card_image_of_injOn (fun u₁ hu₁ u₂ hu₂ ↦
      hF_inj (hF₀ u₁ hu₁).1 (hF₀ u₂ hu₂).1)]
    have hconst : ∀ u₁ ∈ F₀, ∀ u₂ ∈ F₀, symSum h (u₁.map f₀) = symSum h (u₂.map f₀) := by
      intro u₁ hu₁ u₂ hu₂
      let v₁ : Sym (G₀ ⊕ Fin N) h :=
        ⟨(u₁ : Multiset G₀).map Sum.inl, by simp⟩
      let v₂ : Sym (G₀ ⊕ Fin N) h :=
        ⟨(u₂ : Multiset G₀).map Sum.inl, by simp⟩
      have hv₁_core : coreMultiset v₁ = u₁ := by
        rw [coreMultiset_def]; exact filterMap_map_inl_left _
      have hv₂_core : coreMultiset v₂ = u₂ := by
        rw [coreMultiset_def]; exact filterMap_map_inl_left _
      have hv₁_dust : dustMultiset v₁ = 0 := by
        rw [dustMultiset_def]; exact filterMap_map_inl_right _
      have hv₂_dust : dustMultiset v₂ = 0 := by
        rw [dustMultiset_def]; exact filterMap_map_inl_right _
      have hmap₁ : v₁.map emb = u₁.map f₀ := by
        apply Sym.ext; simp [v₁, f₀]
      have hmap₂ : v₂.map emb = u₂.map f₀ := by
        apply Sym.ext; simp [v₂, f₀]
      rw [← hmap₁, ← hmap₂]
      refine (hemb.2 v₁ v₂
        (fun a ha ↦ ((hF₀ u₁ hu₁).1 a (by rw [← Sym.mem_coe, ← hv₁_core]; exact ha)).1)
        (fun a ha ↦ ((hF₀ u₂ hu₂).1 a (by rw [← Sym.mem_coe, ← hv₂_core]; exact ha)).1)).mpr ?_
      rw [hv₁_core, hv₂_core, hv₁_dust, hv₂_dust, Sym.card_coe, Sym.card_coe,
        (hF₀ u₁ hu₁).2, (hF₀ u₂ hu₂).2]
      exact ⟨rfl, rfl, rfl⟩
    rcases F₀.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · refine hSidon (symSum h (u₀.map f₀)) (F₀.image (Sym.map f₀)) fun u' hu' ↦ ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
      refine ⟨fun x hx ↦ ?_, symSum_def h (u.map f₀) ▸ hconst u hu u₀ hu₀⟩
      obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hx
      exact ((hF₀ u hu).1 a ha).2
  · rw [Set.isAddSidonOfOrder_iff]
    intro z F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · have hpre : ∀ u ∈ F, ∃ v : Sym (G₀ ⊕ Fin N) h,
          (∀ x ∈ v, x ∈ Sum.inl '' A₀ ∪ Sum.inr '' Set.univ) ∧ v.map emb = u := by
        intro u hu
        have hex : ∀ y : G, y ∈ (u : Multiset G) →
            ∃ x ∈ Sum.inl '' A₀ ∪ Sum.inr '' Set.univ, emb x = y := fun y hy ↦
          hS ((hF u hu).1 y hy)
        choose g_inv hg_mem hg_eq using fun y : {y : G // y ∈ (u : Multiset G)} ↦ hex y.1 y.2
        let m_attach : Multiset {y : G // y ∈ (u : Multiset G)} := (u : Multiset G).attach
        let v₀ : Sym (G₀ ⊕ Fin N) h :=
          ⟨m_attach.map g_inv, by rw [Multiset.card_map, Multiset.card_attach, Sym.card_coe]⟩
        refine ⟨v₀, fun x hx ↦ ?_, Sym.ext ?_⟩
        · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
          exact hg_mem y
        · rw [Sym.coe_map]
          change (m_attach.map g_inv).map emb = u
          rw [Multiset.map_map]
          calc (m_attach.map (emb ∘ g_inv))
              = m_attach.map Subtype.val := Multiset.map_congr rfl fun y _ ↦ hg_eq y
            _ = (u : Multiset G) := Multiset.attach_map_val _
      choose v hv_mem hv_map using hpre
      have hv_core_A₀ : ∀ (u) (hu : u ∈ F), ∀ a ∈ coreMultiset (v u hu), a ∈ A₀ := by
        intro u hu a ha
        rcases hv_mem u hu (Sum.inl a) ((mem_coreMultiset_iff (v u hu) a).mp ha) with
          ⟨a', ha', ha_eq⟩ | ⟨k, _, hk_eq⟩
        · exact (Sum.inl.inj ha_eq) ▸ ha'
        · exact False.elim (Sum.inl_ne_inr hk_eq.symm)
      have hv_core_S₀ : ∀ (u) (hu : u ∈ F), ∀ a ∈ coreMultiset (v u hu), a ∈ S₀ := by
        intro u hu a ha
        refine ⟨hv_core_A₀ u hu a ha, ?_⟩
        have hmem_v : Sum.inl a ∈ v u hu := (mem_coreMultiset_iff (v u hu) a).mp ha
        have hmem_u : emb (Sum.inl a) ∈ (v u hu).map emb :=
          Sym.mem_map.mpr ⟨Sum.inl a, hmem_v, rfl⟩
        rw [hv_map u hu] at hmem_u
        exact (hF u hu).1 _ hmem_u
      have hsame : ∀ (u) (hu : u ∈ F),
          (coreMultiset (v u hu)).card = (coreMultiset (v u₀ hu₀)).card ∧
            dustMultiset (v u hu) = dustMultiset (v u₀ hu₀) ∧
            (coreMultiset (v u hu)).sum = (coreMultiset (v u₀ hu₀)).sum := by
        intro u hu
        refine (hemb.2 (v u hu) (v u₀ hu₀) (hv_core_A₀ u hu) (hv_core_A₀ u₀ hu₀)).mp ?_
        rw [hv_map u hu, hv_map u₀ hu₀, symSum_def, symSum_def, (hF u hu).2, (hF u₀ hu₀).2]
      let j : ℕ := (coreMultiset (v u₀ hu₀)).card
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · refine (Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_).trans hg
        rw [← hv_map u₁ hu₁, ← hv_map u₂ hu₂]
        congr 1
        apply sym_ext_of_core_dust_eq
        · have hc1 : (coreMultiset (v u₁ hu₁)).card = 0 := (hsame u₁ hu₁).1.trans hj0
          have hc2 : (coreMultiset (v u₂ hu₂)).card = 0 := (hsame u₂ hu₂).1.trans hj0
          exact (Multiset.card_eq_zero.mp hc1).trans (Multiset.card_eq_zero.mp hc2).symm
        · exact (hsame u₁ hu₁).2.1.trans (hsame u₂ hu₂).2.1.symm
      · have hjh : j ≤ h := card_coreMultiset_le (v u₀ hu₀)
        have hsid_j : Set.IsAddSidonOfOrder S₀ j g := isAddSidonOfOrder_of_le hjpos hjh hSidon₀
        let mkCore : { u : Sym G h // u ∈ F } → Sym G₀ j := fun u ↦
          ⟨coreMultiset (v u.1 u.2), (hsame u.1 u.2).1⟩
        have hmkCore_inj : Set.InjOn mkCore (Finset.attach F) := by
          rintro ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ _ heq
          have hc_eq : coreMultiset (v u₁ hu₁) = coreMultiset (v u₂ hu₂) :=
            congrArg Sym.toMultiset heq
          have hd_eq : dustMultiset (v u₁ hu₁) = dustMultiset (v u₂ hu₂) :=
            (hsame u₁ hu₁).2.1.trans (hsame u₂ hu₂).2.1.symm
          exact Subtype.ext ((hv_map u₁ hu₁).symm.trans
            ((congrArg (Sym.map emb) (sym_ext_of_core_dust_eq hc_eq hd_eq)).trans (hv_map u₂ hu₂)))
        let F_core : Finset (Sym G₀ j) := F.attach.image mkCore
        have hcard_eq : F.card = F_core.card :=
          (Finset.card_attach (s := F)).symm.trans (Finset.card_image_of_injOn hmkCore_inj).symm
        rw [hcard_eq]
        refine hsid_j (coreMultiset (v u₀ hu₀)).sum F_core fun u' hu' ↦ ?_
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hu'
        exact ⟨hv_core_S₀ u hu, (hsame u hu).2.2⟩

private lemma toOuterMeasure_map_image {X Y : Type*} (q : PMF X) {f : X → Y}
    (hinj : Set.InjOn f q.support) {s : Set X} (hs : s ⊆ q.support) :
    (q.map f).toOuterMeasure (f '' s) = q.toOuterMeasure s := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let f₀ : { x : X // x ∈ s } → Y := fun x ↦ f x.1
  have hf₀ : Function.Injective f₀ := fun x₁ x₂ h ↦ Subtype.ext (hinj (hs x₁.2) (hs x₂.2) h)
  have h1 : (∑' y : Y, (f '' s).indicator (q.map f) y) =
      ∑' x : { x : X // x ∈ s }, (q.map f) (f x.1) := by
    have hzero : Function.support ((f '' s).indicator (q.map f)) ⊆ Set.range f₀ := by
      intro y hy
      rw [Function.mem_support, ne_eq, Set.indicator_apply_eq_zero, not_forall] at hy
      obtain ⟨⟨x, hx, rfl⟩, _⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    rw [← Function.Injective.tsum_eq hf₀ hzero]
    exact tsum_congr fun x ↦ Set.indicator_of_mem (⟨x.1, x.2, rfl⟩ : f₀ x ∈ f '' s) _
  have h2 : (∑' x : { x : X // x ∈ s }, (q.map f) (f x.1)) =
      ∑' x : { x : X // x ∈ s }, q x.1 := by
    refine tsum_congr fun x ↦ ?_
    rw [PMF.map_apply]
    refine (tsum_eq_single x.1 fun x' hx' ↦ ?_).trans (ite_eq_left rfl)
    by_cases hx's : x' ∈ q.support
    · exact ite_eq_right fun hfx ↦ False.elim (hx' (hinj hx's (hs x.2) hfx.symm))
    · rw [(q.apply_eq_zero_iff x').mpr hx's, ite_self]
  have h3 : (∑' x : { x : X // x ∈ s }, q x.1) = ∑' x : X, s.indicator q x := by
    have hzero : Function.support (s.indicator q) ⊆
        Set.range (Subtype.val : { x : X // x ∈ s } → X) := by
      intro x hx
      rw [Function.mem_support, ne_eq, Set.indicator_apply_eq_zero, not_forall] at hx
      obtain ⟨hx_mem, _⟩ := hx
      exact ⟨⟨x, hx_mem⟩, rfl⟩
    rw [← Function.Injective.tsum_eq Subtype.coe_injective hzero]
    exact tsum_congr fun x ↦ (Set.indicator_of_mem x.2 q).symm
  exact h1.trans (h2.trans h3)

/-- Exact deletion cost of any embedded dusted-core distribution:
$\delta_{h,g}(X) = (1 - q)(1 - \mu_g(\rho))$. -/
theorem sidonDeletionCost_of_isDustedCoreEmbedding {G₀ G : Type*} [AddCommGroup G₀]
    [AddCommGroup G] {N h g : ℕ} (hg : 1 ≤ g) {A₀ : Finset G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {emb : G₀ ⊕ Fin N → G} (hemb : IsDustedCoreEmbedding N h (A₀ : Set G₀) emb) :
    sidonDeletionCost g h ((dustedCoreBasePMF ρ hN hq0.le hq1.le).map emb) =
      (1 - q) * (1 - maxSidonMass g h A₀ ρ) := by
  classical
  let qBase := dustedCoreBasePMF ρ hN hq0.le hq1.le
  let p := qBase.map emb
  have hinj : Set.InjOn emb qBase.support :=
    hemb.1.mono (support_dustedCoreBasePMF_subset ρ hρ hN hq0.le hq1.le)
  have hp_supp : p.support ⊆ emb '' (Sum.inl '' (A₀ : Set G₀) ∪ Sum.inr '' Set.univ) := by
    rw [PMF.support_map]
    exact Set.image_mono (support_dustedCoreBasePMF_subset ρ hρ hN hq0.le hq1.le)
  rw [sidonDeletionCost_def, deletionCostOn_def]
  set S_adm := { r : ℝ | ∃ B ⊆ p.support, IsAdmissible (symSum h) g B ∧
    r = (p.toOuterMeasure B).toReal }
  have hS_ne : S_adm.Nonempty := by
    refine ⟨0, ∅, Set.empty_subset _, isAdmissible_symSum_iff.mpr ?_, by simp⟩
    rcases eq_or_ne h 0 with rfl | hh
    · exact Set.isAddSidonOfOrder_zero hg
    · exact Set.isAddSidonOfOrder_empty (Nat.pos_of_ne_zero hh)
  have hS_bdd : BddAbove S_adm :=
    ⟨1, fun r ⟨B, _, _, hr⟩ ↦
      hr ▸ ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p B)⟩
  have hmass_base : ∀ S₀ : Finset G₀, S₀ ⊆ A₀ →
      (qBase.toOuterMeasure
        (qBase.support ∩ (Sum.inl '' (S₀ : Set G₀) ∪ Sum.inr '' Set.univ))).toReal =
        (1 - q) * (∑ a ∈ S₀, (ρ a).toReal) + q := by
    intro S₀ _
    let fS : Finset (G₀ ⊕ Fin N) :=
      (S₀.image Sum.inl) ∪ ((Finset.univ : Finset (Fin N)).image Sum.inr)
    have hdisj : Disjoint (S₀.image Sum.inl) ((Finset.univ : Finset (Fin N)).image Sum.inr) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx₂
        exact Sum.inl_ne_inr hk.symm
    have hset_eq : (qBase.support ∩ (Sum.inl '' (S₀ : Set G₀) ∪ Sum.inr '' Set.univ)) =
        (qBase.support ∩ (fS : Set (G₀ ⊕ Fin N))) := by
      ext x
      simp [fS]
    rw [hset_eq]
    have hmeas : qBase.toOuterMeasure (qBase.support ∩ (fS : Set (G₀ ⊕ Fin N))) =
        ∑ x ∈ fS, qBase x := by
      rw [PMF.toOuterMeasure_apply]
      simp_rw [Set.indicator_apply]
      rw [tsum_eq_sum (f := fun x ↦
        if x ∈ qBase.support ∩ (fS : Set (G₀ ⊕ Fin N)) then qBase x else 0) (fun x hx ↦ by
          have hx' : x ∉ qBase.support ∩ (fS : Set (G₀ ⊕ Fin N)) := fun h ↦ hx h.2
          simp [hx'])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hxs : x ∈ qBase.support
      · simp [hxs, hx]
      · simp [hxs, (qBase.apply_eq_zero_iff x).mpr hxs]
    rw [hmeas, Finset.sum_union hdisj,
      Finset.sum_image (g := fun a : G₀ ↦ Sum.inl a)
        (fun a₁ _ a₂ _ h ↦ Sum.inl.inj h),
      Finset.sum_image (g := fun k : Fin N ↦ Sum.inr k)
        (fun k₁ _ k₂ _ h ↦ Sum.inr.inj h)]
    dsimp only [qBase]
    simp only [dustedCoreBasePMF_apply_inl, dustedCoreBasePMF_apply_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsumL : (∑ a ∈ S₀, ENNReal.ofReal (1 - q) * ρ a) =
        ENNReal.ofReal ((1 - q) * ∑ a ∈ S₀, (ρ a).toReal) := by
      rw [← Finset.mul_sum, ENNReal.ofReal_mul (sub_nonneg.mpr hq1.le),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ (ENNReal.ofReal_toReal (ρ.apply_ne_top a)).symm
    have hsumR : (N : ℝ≥0∞) * ENNReal.ofReal (q / N) = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        mul_div_cancel₀ q (Nat.cast_ne_zero.mpr (by omega))]
    rw [hsumL, hsumR, ← ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr hq1.le) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
      hq0.le, ENNReal.toReal_ofReal (by
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le)
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) hq0.le)]
  have hsup_eq : sSup S_adm = (1 - q) * maxSidonMass g h A₀ ρ + q := by
    refine le_antisymm ?_ ?_
    · refine csSup_le hS_ne fun r ⟨B, hBsupp, hBadm, hr⟩ ↦ ?_
      rw [isAdmissible_symSum_iff] at hBadm
      have hB_sub : B ⊆ emb '' (Sum.inl '' (A₀ : Set G₀) ∪ Sum.inr '' Set.univ) :=
        hBsupp.trans hp_supp
      have hB₀_sidon : Set.IsAddSidonOfOrder { a ∈ A₀ | emb (Sum.inl a) ∈ B } h g :=
        (isAddSidonOfOrder_dustedCore_iff hg hemb hB_sub).mp hBadm
      let S₀ : Finset G₀ := A₀.filter fun a ↦ emb (Sum.inl a) ∈ B
      have hS₀_sub : S₀ ⊆ A₀ := Finset.filter_subset _ _
      have hS₀_sidon : Set.IsAddSidonOfOrder (S₀ : Set G₀) h g := by
        convert hB₀_sidon using 1
        ext a
        simp [S₀]
      let B_base : Set (G₀ ⊕ Fin N) :=
        qBase.support ∩ (Sum.inl '' (S₀ : Set G₀) ∪ Sum.inr '' Set.univ)
      have hB_sub_img : B ⊆ emb '' B_base := by
        intro y hy
        obtain ⟨x, hx_supp, rfl⟩ := (PMF.mem_support_map_iff emb qBase y).mp (hBsupp hy)
        refine ⟨x, ⟨hx_supp, ?_⟩, rfl⟩
        rcases support_dustedCoreBasePMF_subset ρ hρ hN hq0.le hq1.le hx_supp with
          ⟨a, ha, rfl⟩ | ⟨k, _, rfl⟩
        · exact Or.inl ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ha, hy⟩), rfl⟩
        · exact Or.inr ⟨k, Set.mem_univ k, rfl⟩
      have hmeas_le : (p.toOuterMeasure B).toReal ≤
          (qBase.toOuterMeasure B_base).toReal := by
        rw [← toOuterMeasure_map_image qBase hinj Set.inter_subset_left]
        exact ENNReal.toReal_mono ((toOuterMeasure_le_one p _).trans_lt ENNReal.one_lt_top).ne
          (OuterMeasure.mono _ hB_sub_img)
      rw [hr]
      refine hmeas_le.trans ?_
      rw [hmass_base S₀ hS₀_sub]
      have hle_mass := mul_le_mul_of_nonneg_left
        (sum_toReal_le_maxSidonMass hg ρ hS₀_sub hS₀_sidon) (sub_nonneg.mpr hq1.le)
      linarith
    · obtain ⟨S₀, hS₀_sub, hS₀_sidon, hS₀_mass⟩ :=
        exists_subset_isAddSidonOfOrder_mass_eq hg A₀ ρ
      let B_base : Set (G₀ ⊕ Fin N) :=
        qBase.support ∩ (Sum.inl '' (S₀ : Set G₀) ∪ Sum.inr '' Set.univ)
      let B : Set G := emb '' B_base
      have hB_supp : B ⊆ p.support := by
        rw [PMF.support_map]
        exact Set.image_mono Set.inter_subset_left
      have hB_sub : B ⊆ emb '' (Sum.inl '' (A₀ : Set G₀) ∪ Sum.inr '' Set.univ) :=
        hB_supp.trans hp_supp
      have hB_adm : IsAdmissible (symSum h) g B := by
        rw [isAdmissible_symSum_iff, isAddSidonOfOrder_dustedCore_iff hg hemb hB_sub]
        refine hS₀_sidon.mono fun a ⟨haA₀, haB⟩ ↦ ?_
        obtain ⟨x, hx_base, hx_eq⟩ := haB
        rcases hx_base.2 with ⟨a', ha', rfl⟩ | ⟨k, _, rfl⟩
        · have hinl := hemb.1 (Or.inl ⟨a', hS₀_sub ha', rfl⟩) (Or.inl ⟨a, haA₀, rfl⟩) hx_eq
          exact (Sum.inl.inj hinl) ▸ ha'
        · exact False.elim (Sum.inl_ne_inr
            (hemb.1 (Or.inl ⟨a, haA₀, rfl⟩) (Or.inr ⟨k, Set.mem_univ k, rfl⟩) hx_eq.symm))
      have hmem : (1 - q) * maxSidonMass g h A₀ ρ + q ∈ S_adm := by
        refine ⟨B, hB_supp, hB_adm, ?_⟩
        rw [toOuterMeasure_map_image qBase hinj Set.inter_subset_left, hmass_base S₀ hS₀_sub,
          hS₀_mass]
      exact le_csSup hS_bdd hmem
  rw [hsup_eq]
  ring

/-- Exact deletion cost of `dustedCorePMF`:
$\delta_{h,g}(X^{(q)}_{\rho,N}) = (1 - q)(1 - \mu_g(\rho))$. -/
theorem sidonDeletionCost_dustedCorePMF {G₀ : Type*} [AddCommGroup G₀] {N h g : ℕ}
    (hh : 2 ≤ h) (hg : 1 ≤ g) {A₀ : Finset G₀} {ρ : PMF G₀} (hρ : ρ.support ⊆ (A₀ : Set G₀))
    (hN : 1 ≤ N) {B : ℤ} (hB : (h : ℤ) < B) {t : Fin N → ℤ}
    (ht_inj : Function.Injective t) (ht_pos : ∀ k, (1 : ℤ) ≤ t k)
    (ht_sidon : Set.IsAddSidonOfOrder (Set.range t) h 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    sidonDeletionCost g h (dustedCorePMF ρ hN B t hq0.le hq1.le) =
      (1 - q) * (1 - maxSidonMass g h A₀ ρ) := by
  have hemb := isDustedCoreEmbedding_dustedCoreEmbed G₀ hh hB ht_inj ht_pos ht_sidon
  exact sidonDeletionCost_of_isDustedCoreEmbedding hg hρ hN hq0 hq1
    ⟨hemb.1.mono (Set.union_subset_union_left _ (Set.image_mono (Set.subset_univ (A₀ : Set G₀)))),
      fun v₁ v₂ _ _ ↦ hemb.2 v₁ v₂ (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)⟩

/-! #### `\label{lem:dust}` Part (3): Power-Sum and Shannon Entropy Formulas -/

/-- Exact power-sum identity for any injective embedding of `dustedCoreBasePMF`:
$P_\beta(X) = (1 - q)^\beta P_\beta(\rho) + N^{1 - \beta} q^\beta$ for $\beta > 0$. -/
theorem realPowerSum_of_injOn {G₀ G : Type*} {A₀ : Set G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ A₀) (hρ_fin : ρ.support.Finite) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {emb : G₀ ⊕ Fin N → G}
    (hinj : Set.InjOn emb (Sum.inl '' A₀ ∪ Sum.inr '' Set.univ)) {β : ℝ} (hβ : 0 < β) :
    realPowerSum β ((dustedCoreBasePMF ρ hN hq0 hq1).map emb) =
      (1 - q) ^ β * realPowerSum β ρ + (N : ℝ) ^ (1 - β) * q ^ β := by
  let qBase := dustedCoreBasePMF ρ hN hq0 hq1
  have hinj_supp : Set.InjOn emb qBase.support :=
    hinj.mono (support_dustedCoreBasePMF_subset ρ hρ hN hq0 hq1)
  have hmom : powerSum β (qBase.map emb) = powerSum β qBase := by
    change renyiMoment β (qBase.map emb) = renyiMoment β qBase
    exact renyiMoment_map_of_injOn qBase hinj_supp hβ
  have helim : (fun x : G₀ ⊕ Fin N ↦
      (Sum.elim (fun a ↦ ENNReal.ofReal (1 - q) * ρ a)
        (fun _ : Fin N ↦ ENNReal.ofReal (q / N)) x) ^ β) =
      Sum.elim (fun a ↦ (ENNReal.ofReal (1 - q) * ρ a) ^ β)
        (fun _ : Fin N ↦ ENNReal.ofReal (q / N) ^ β) := by
    ext (a | k) <;> rfl
  rw [realPowerSum_def, hmom, powerSum_def, dustedCoreBasePMF_def, helim,
    tsum_sum_ennreal (fun a ↦ (ENNReal.ofReal (1 - q) * ρ a) ^ β)
      (fun _ : Fin N ↦ ENNReal.ofReal (q / N) ^ β)]
  have hL : (∑' a : G₀, (ENNReal.ofReal (1 - q) * ρ a) ^ β) =
      ENNReal.ofReal ((1 - q) ^ β) * powerSum β ρ := by
    rw [powerSum_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le,
      ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hq1) hβ.le]
  have hR : (∑' _ : Fin N, ENNReal.ofReal (q / N) ^ β) =
      ENNReal.ofReal ((N : ℝ) ^ (1 - β) * q ^ β) := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hq0 (Nat.cast_nonneg N)) hβ.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    congr 1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [Real.div_rpow hq0 hNpos.le, Real.rpow_sub hNpos, Real.rpow_one]
    ring
  have hPρ_ne_top : powerSum β ρ ≠ ⊤ := by
    rw [powerSum_def, tsum_eq_sum (s := hρ_fin.toFinset) fun a ha ↦ by
      have ha' : a ∉ ρ.support := fun h ↦ ha (hρ_fin.mem_toFinset.mpr h)
      simp [(ρ.apply_eq_zero_iff a).mpr ha', ENNReal.zero_rpow_of_pos hβ]]
    exact ENNReal.sum_ne_top.mpr fun a _ ↦
      ENNReal.rpow_ne_top_of_nonneg hβ.le (ρ.apply_ne_top a)
  rw [hL, hR, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPρ_ne_top)
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hq1) β),
    ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (Real.rpow_nonneg hq0 β)),
    realPowerSum_def]

/-- Exact Shannon entropy identity for any injective embedding of `dustedCoreBasePMF`:
$H(X) = (1 - q) H(\rho) + H_2(q) + q \log N$. -/
theorem pmfShannonEntropy_of_injOn {G₀ G : Type*} {A₀ : Set G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ A₀) (hρ_fin : ρ.support.Finite) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {emb : G₀ ⊕ Fin N → G}
    (hinj : Set.InjOn emb (Sum.inl '' A₀ ∪ Sum.inr '' Set.univ)) :
    (InformationTheory.pmfShannonEntropy ((dustedCoreBasePMF ρ hN hq0.le hq1.le).map emb)).toReal =
      (1 - q) * (InformationTheory.pmfShannonEntropy ρ).toReal +
        Real.binEntropy q + q * Real.log N := by
  let qBase := dustedCoreBasePMF ρ hN hq0.le hq1.le
  have hinj_supp : Set.InjOn emb qBase.support :=
    hinj.mono (support_dustedCoreBasePMF_subset ρ hρ hN hq0.le hq1.le)
  have hent : InformationTheory.pmfShannonEntropy (qBase.map emb) =
      InformationTheory.pmfShannonEntropy qBase := by
    rw [← InformationTheory.pmfRenyiEntropy_one, ← InformationTheory.pmfRenyiEntropy_one]
    exact pmfRenyiEntropy_map_of_injOn qBase hinj_supp 1
  have helim : (fun x : G₀ ⊕ Fin N ↦
      ENNReal.ofReal (-(Sum.elim (fun a ↦ ENNReal.ofReal (1 - q) * ρ a)
        (fun _ : Fin N ↦ ENNReal.ofReal (q / N)) x).toReal *
        Real.log (Sum.elim (fun a ↦ ENNReal.ofReal (1 - q) * ρ a)
          (fun _ : Fin N ↦ ENNReal.ofReal (q / N)) x).toReal)) =
      Sum.elim
        (fun a ↦ ENNReal.ofReal (-(ENNReal.ofReal (1 - q) * ρ a).toReal *
          Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal))
        (fun _ : Fin N ↦ ENNReal.ofReal (-(ENNReal.ofReal (q / N)).toReal *
          Real.log (ENNReal.ofReal (q / N)).toReal)) := by
    ext (a | k) <;> rfl
  rw [hent, InformationTheory.pmfShannonEntropy_def, dustedCoreBasePMF_def, helim,
    tsum_sum_ennreal
      (fun a ↦ ENNReal.ofReal (-(ENNReal.ofReal (1 - q) * ρ a).toReal *
        Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal))
      (fun _ : Fin N ↦ ENNReal.ofReal (-(ENNReal.ofReal (q / N)).toReal *
        Real.log (ENNReal.ofReal (q / N)).toReal))]
  let S := hρ_fin.toFinset
  have hL : (∑' a : G₀, ENNReal.ofReal (-(ENNReal.ofReal (1 - q) * ρ a).toReal *
      Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal)) =
      ENNReal.ofReal ((1 - q) * (InformationTheory.pmfShannonEntropy ρ).toReal -
        (1 - q) * Real.log (1 - q)) := by
    have hsum_fin : (∑' a : G₀, ENNReal.ofReal (-(ENNReal.ofReal (1 - q) * ρ a).toReal *
        Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal)) =
        ∑ a ∈ S, ENNReal.ofReal (-(ENNReal.ofReal (1 - q) * ρ a).toReal *
          Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal) := by
      refine tsum_eq_sum fun a ha ↦ ?_
      have ha0 : ρ a = 0 := (ρ.apply_eq_zero_iff a).mpr (fun h ↦ ha (hρ_fin.mem_toFinset.mpr h))
      simp [ha0]
    have hρ_sum_S : ∑ a ∈ S, (ρ a).toReal = 1 := by
      have h1 : ∑ a ∈ S, ρ a = 1 := by
        rw [← ρ.tsum_coe]
        exact (tsum_eq_sum fun a ha ↦
          (ρ.apply_eq_zero_iff a).mpr (fun h ↦ ha (hρ_fin.mem_toFinset.mpr h))).symm
      rw [← ENNReal.toReal_sum (fun a _ ↦ ρ.apply_ne_top a), h1, ENNReal.toReal_one]
    have hH_S : (InformationTheory.pmfShannonEntropy ρ).toReal =
        ∑ a ∈ S, -(ρ a).toReal * Real.log (ρ a).toReal := by
      have hsum_ent : InformationTheory.pmfShannonEntropy ρ =
          ∑ a ∈ S, ENNReal.ofReal (-(ρ a).toReal * Real.log (ρ a).toReal) := by
        rw [InformationTheory.pmfShannonEntropy_def]
        refine tsum_eq_sum fun a ha ↦ ?_
        have ha0 : ρ a = 0 := (ρ.apply_eq_zero_iff a).mpr (fun h ↦ ha (hρ_fin.mem_toFinset.mpr h))
        simp [ha0]
      have hnn : ∀ a ∈ S, 0 ≤ -(ρ a).toReal * Real.log (ρ a).toReal := fun a _ ↦
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
          (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top
            (ρ.coe_le_one a)))
      rw [hsum_ent, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun a ha ↦ ENNReal.toReal_ofReal (hnn a ha)
    have hterm : ∀ a ∈ S, -(ENNReal.ofReal (1 - q) * ρ a).toReal *
        Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal =
        (1 - q) * (-(ρ a).toReal * Real.log (ρ a).toReal) +
          (ρ a).toReal * (-(1 - q) * Real.log (1 - q)) := by
      intro a _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1.le)]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ρ a)) with hpa0 | hpa_pos
      · simp [← hpa0]
      · rw [Real.log_mul (sub_pos.mpr hq1).ne' hpa_pos.ne']
        ring
    have hnn_term : ∀ a ∈ S, 0 ≤ -(ENNReal.ofReal (1 - q) * ρ a).toReal *
        Real.log (ENNReal.ofReal (1 - q) * ρ a).toReal := fun a _ ↦
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
        (Real.log_nonpos ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top
          (mul_le_one' (ENNReal.ofReal_le_one.mpr (by linarith)) (ρ.coe_le_one a))))
    rw [hsum_fin, ← ENNReal.ofReal_sum_of_nonneg hnn_term]
    congr 1
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hρ_sum_S, one_mul, ← hH_S]
    ring
  have hR : (∑' _ : Fin N, ENNReal.ofReal (-(ENNReal.ofReal (q / N)).toReal *
      Real.log (ENNReal.ofReal (q / N)).toReal)) =
      ENNReal.ofReal (-q * Real.log q + q * Real.log N) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm_R : -(ENNReal.ofReal (q / N)).toReal *
        Real.log (ENNReal.ofReal (q / N)).toReal =
        (N : ℝ)⁻¹ * (-q * Real.log q + q * Real.log N) := by
      rw [ENNReal.toReal_ofReal (div_nonneg hq0.le hNpos.le), Real.log_div hq0.ne' hNpos.ne']
      ring
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hterm_R,
      ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  rw [hL, hR, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by
      have h1 : 0 ≤ (1 - q) * (InformationTheory.pmfShannonEntropy ρ).toReal :=
        mul_nonneg (sub_nonneg.mpr hq1.le) ENNReal.toReal_nonneg
      have h2 : 0 ≤ -(1 - q) * Real.log (1 - q) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hq1.le))
          (Real.log_nonpos (sub_nonneg.mpr hq1.le) (by linarith))
      linarith),
    ENNReal.toReal_ofReal (by
      have h3 : 0 ≤ -q * Real.log q :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq0.le) (Real.log_nonpos hq0.le hq1.le)
      have h4 : 0 ≤ q * Real.log N :=
        mul_nonneg hq0.le (Real.log_nonneg (by exact_mod_cast hN))
      linarith),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  ring

theorem realPowerSum_dustedCorePMF {G₀ : Type*} [Zero G₀] {A₀ : Set G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ A₀) (hρ_fin : ρ.support.Finite) {N : ℕ} (hN : 1 ≤ N)
    (B : ℤ) (hB : (1 : ℤ) < B) {t : Fin N → ℤ} (ht_inj : Function.Injective t)
    (ht_pos : ∀ k, (1 : ℤ) ≤ t k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {β : ℝ} (hβ : 0 < β) :
    realPowerSum β (dustedCorePMF ρ hN B t hq0 hq1) =
      (1 - q) ^ β * realPowerSum β ρ + (N : ℝ) ^ (1 - β) * q ^ β :=
  realPowerSum_of_injOn hρ hρ_fin hN hq0 hq1
    (injective_dustedCoreEmbed G₀ hB ht_inj ht_pos).injOn hβ

theorem pmfShannonEntropy_dustedCorePMF {G₀ : Type*} [Zero G₀] {A₀ : Set G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ A₀) (hρ_fin : ρ.support.Finite) {N : ℕ} (hN : 1 ≤ N)
    (B : ℤ) (hB : (1 : ℤ) < B) {t : Fin N → ℤ} (ht_inj : Function.Injective t)
    (ht_pos : ∀ k, (1 : ℤ) ≤ t k) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (InformationTheory.pmfShannonEntropy (dustedCorePMF ρ hN B t hq0.le hq1.le)).toReal =
      (1 - q) * (InformationTheory.pmfShannonEntropy ρ).toReal +
        Real.binEntropy q + q * Real.log N :=
  pmfShannonEntropy_of_injOn hρ hρ_fin hN hq0 hq1
    (injective_dustedCoreEmbed G₀ hB ht_inj ht_pos).injOn

end DustedCoreTemplateAndInvariants

end Papers.arxiv_2609_23922
end
