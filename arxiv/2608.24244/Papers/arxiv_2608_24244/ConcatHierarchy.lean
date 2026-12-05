module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Matthias Wendlandt,
   "Subregular Expressions and Their Expressive Power", arXiv:2608.24244,
   https://arxiv.org/abs/2608.24244, DOI: https://doi.org/10.4204/EPTCS.451.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24244.Defs

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# The Class `ℒ_{(∪, *)}` and Its Concatenation Hierarchy (Theorems 1–3)

This module formalizes the `ℒ_{(∪, *)}` results in Section 3 (`main.tex:319-391`) of
Martin Kutrib and Matthias Wendlandt, *Subregular Expressions and Their Expressive Power*
(`arXiv:2608.24244`).

## Main results

* `mem_unionStar_iff`: sharp normal form for `ℒ_{(∪, *)}` (repairing Theorem 3 at
  `main.tex:382-390`): every language in `ℒ_{(∪, *)}` has the form `F₀ + ⨆ i : Fin k, (F i)∗`
  with `F₀` and all `F i` finite.
* `nil_mem_of_infinite_mem_unionStar`: every infinite language in `ℒ_{(∪, *)}` contains `[]`.
* `not_unionStar_normalForm_literal`: counterexample `{a} ∪ {aa}*` to the literal statement of
  Theorem 3 (`main.tex:382-390`), which omits the unstarred finite summand `F₀`.
* `b_aa_star_notMem_unionStar`: Theorem 1 (`main.tex:337-344`), `b(aa)* ∉ ℒ_{(∪, *)}`.
* `unionStar_ssubset_regular`: `ℒ_{(∪, *)} ⊂ REG` over finite nonempty alphabets.
* `concatBoundedClass_ssubset_succ`: Theorem 2 (`main.tex:366-371`), strict concatenation-count
  hierarchy inside `ℒ_{(∪, ·, *)}` over any alphabet with at least two symbols.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_24244

universe u

/-! ### `ℒ_{(∪, *)}` Normal Form (Theorem 3) and Theorem 1 -/

section UnionStar

variable {α : Type u}

/-- Finite indexed Kleene stars inside a Kleene star flatten:
`(A + ⨆ i, (B i)∗)∗ = (A + ⨆ i, B i)∗`. -/
theorem kstar_add_iSup_kstar {ι : Type*} (A : Language α) (B : ι → Language α) :
    (A + ⨆ i, (B i)∗)∗ = (A + ⨆ i, B i)∗ := by
  apply le_antisymm
  · refine kstar_le_kstar_iff.mpr (sup_le (le_trans le_sup_left le_kstar) ?_)
    refine iSup_le fun i => ?_
    exact kstar_le_kstar_iff.mpr (le_trans (le_trans (le_iSup B i) le_sup_right) le_kstar)
  · refine kstar_mono (sup_le_sup_left ?_ A)
    exact iSup_mono fun i => le_kstar

/-- **Sharp Normal Form for `ℒ_{(∪, *)}`** (repair of Theorem 3, `main.tex:382-390`):
every language in `ℒ_{(∪, *)}` can be represented as `F₀ + ⨆ i : Fin k, (F i)∗`, where `F₀`
and each `F i` are finite languages. -/
theorem mem_unionStar_iff {L : Language α} :
    L ∈ langClass α {Op.union, Op.star} ↔
      ∃ (F₀ : Language α) (k : ℕ) (F : Fin k → Language α),
        Set.Finite (F₀ : Set (List α)) ∧ (∀ i, Set.Finite (F i : Set (List α))) ∧
          L = F₀ + ⨆ i, (F i)∗ := by
  constructor
  · intro hL
    refine langClass_induction
      (P := fun M => ∃ (F₀ : Language α) (k : ℕ) (F : Fin k → Language α),
        Set.Finite (F₀ : Set (List α)) ∧ (∀ i, Set.Finite (F i : Set (List α))) ∧
          M = F₀ + ⨆ i, (F i)∗)
      (fun M hM => ⟨M, 0, Fin.elim0, hM, fun i => Fin.elim0 i, by
        ext x
        simp only [Language.mem_add, Language.mem_iSup, IsEmpty.exists_iff, or_false]⟩)
      (fun _ _ _ ⟨F₀, k₁, F, hF₀, hF, hM₁⟩ ⟨G₀, k₂, G, hG₀, hG, hM₂⟩ => by
        refine ⟨F₀ + G₀, k₁ + k₂, Fin.append F G, hF₀.union hG₀, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa only [Fin.append_left] using hF j
          · simpa only [Fin.append_right] using hG j
        · rw [hM₁, hM₂]
          ext x
          simp only [Language.mem_add, Language.mem_iSup]
          constructor
          · rintro ((h | ⟨i, hi⟩) | (h | ⟨j, hj⟩))
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨Fin.castAdd k₂ i, by simpa only [Fin.append_left] using hi⟩
            · exact Or.inl (Or.inr h)
            · exact Or.inr ⟨Fin.natAdd k₁ j, by simpa only [Fin.append_right] using hj⟩
          · rintro ((h | h) | ⟨i, hi⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i hi
              · exact Or.inl (Or.inr ⟨j, by simpa only [Fin.append_left] using hj⟩)
              · exact Or.inr (Or.inr ⟨j, by simpa only [Fin.append_right] using hj⟩))
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun _ _ ⟨F₀, k, F, hF₀, hF, hM⟩ => by
        refine ⟨0, 1, fun _ => F₀ + ⨆ i, F i, Set.finite_empty, ?_, ?_⟩
        · intro _
          exact hF₀.union (Set.finite_iUnion hF)
        · rw [hM, kstar_add_iSup_kstar, zero_add]
          ext x
          simp only [Language.mem_iSup, Unique.exists_iff])
      hL
  · rintro ⟨F₀, k, F, hF₀, hF, rfl⟩
    refine mem_langClass_union (by simp) (mem_langClass_of_finite hF₀) ?_
    exact mem_langClass_iSup (by simp) (fun i => (F i)∗)
      (fun i => mem_langClass_star (by simp) (mem_langClass_of_finite (hF i)))

/-- Every infinite language in `ℒ_{(∪, *)}` contains the empty word `[]`. -/
theorem nil_mem_of_infinite_mem_unionStar {L : Language α}
    (hL : L ∈ langClass α {Op.union, Op.star}) (hinf : ¬ Set.Finite (L : Set (List α))) :
    [] ∈ L := by
  obtain ⟨F₀, k, F, hF₀, _, rfl⟩ := mem_unionStar_iff.mp hL
  cases k with
  | zero =>
    exfalso
    apply hinf
    refine hF₀.subset ?_
    intro x hx
    rcases (Language.mem_add _ _ x).mp hx with hx | hx
    · exact hx
    · simp only [Language.mem_iSup, IsEmpty.exists_iff] at hx
  | succ k =>
    exact Or.inr (Language.mem_iSup.mpr ⟨0, Language.nil_mem_kstar (F 0)⟩)

/-- **Counterexample to the literal statement of Theorem 3 (`main.tex:382-390`)**:
over any nonempty alphabet (with letter `a`), the language `{a} ∪ {aa}*` belongs to `ℒ_{(∪, *)}`
and is infinite, yet cannot be written as `⨆ i : Fin k, (M i)∗` for any family of languages `M`. -/
theorem not_unionStar_normalForm_literal (a : α) :
    let L : Language α := {[a]} + {[a, a]}∗
    L ∈ langClass α {Op.union, Op.star} ∧
      ¬ Set.Finite (L : Set (List α)) ∧
      ¬ ∃ (k : ℕ) (M : Fin k → Language α), L = ⨆ i, (M i)∗ := by
  intro L
  have hmem : L ∈ langClass α {Op.union, Op.star} :=
    mem_langClass_union (by simp) (singleton_mem_langClass [a])
      (mem_langClass_star (by simp) (singleton_mem_langClass [a, a]))
  have hinf : ¬ Set.Finite (L : Set (List α)) := by
    intro hfin
    let f : ℕ → List α := fun n => List.replicate (2 * n) a
    have hinj : Function.Injective f := by
      intro m n h
      have := congrArg List.length h
      simp only [f, List.length_replicate] at this
      omega
    have hsub : Set.range f ⊆ (L : Set (List α)) := by
      rintro _ ⟨n, rfl⟩
      right
      change List.replicate (2 * n) a ∈ ({[a, a]} : Language α)∗
      have hrep : List.replicate (2 * n) a = (List.replicate n [a, a]).flatten := by
        simpa only [List.replicate_succ, List.replicate_zero] using
          replicate_mul_eq_flatten_replicate a 2 n
      rw [hrep]
      exact flatten_replicate_mem_kstar rfl n
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)
  refine ⟨hmem, hinf, ?_⟩
  rintro ⟨k, M, hEq⟩
  have ha : [a] ∈ (⨆ i, (M i)∗ : Language α) := by
    rw [← hEq]
    exact Or.inl rfl
  obtain ⟨i, hi⟩ := Language.mem_iSup.mp ha
  have haaa : [a, a, a] ∈ (M i)∗ := by
    have h3 : [a, a, a] = (List.replicate 3 [a]).flatten := rfl
    rw [h3]
    exact (kstar_idem (M i)) ▸ flatten_replicate_mem_kstar hi 3
  have haaaL : [a, a, a] ∈ L := by
    rw [hEq]
    exact Language.mem_iSup.mpr ⟨i, haaa⟩
  rcases haaaL with h1 | h2
  · have h1' : [a, a, a] = [a] := h1
    simp only [List.cons.injEq, reduceCtorEq, and_false] at h1'
  · obtain ⟨S, hS, hSmem⟩ := Language.mem_kstar.mp h2
    have hlen : [a, a, a].length = (S.map List.length).sum := by
      rw [hS, List.length_flatten]
    have heven : ∀ m ∈ S.map List.length, Even m := by
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      have hy' : y = [a, a] := hSmem y hy
      rw [hy']
      exact ⟨1, rfl⟩
    have hsumEven : Even (S.map List.length).sum := by
      clear hS hSmem hlen
      induction S with
      | nil => exact ⟨0, rfl⟩
      | cons y ys ih =>
        rw [List.map_cons, List.sum_cons]
        exact (heven y.length (List.mem_cons_self ..)).add
          (ih fun m hm => heven m (List.mem_cons_of_mem _ hm))
    rw [← hlen] at hsumEven
    obtain ⟨r, hr⟩ := hsumEven
    simp only [List.length_cons, List.length_nil] at hr
    omega

/-- **Theorem 1 (`main.tex:337-344`)**: the language `L = b(aa)*` is not contained in `ℒ_{(∪, *)}`.
-/
theorem b_aa_star_notMem_unionStar (a b : α) :
    ({[b]} * {[a, a]}∗ : Language α) ∉ langClass α {Op.union, Op.star} := by
  intro hmem
  have hinf : ¬ Set.Finite (({[b]} * {[a, a]}∗ : Language α) : Set (List α)) := by
    intro hfin
    let f : ℕ → List α := fun n => b :: List.replicate (2 * n) a
    have hinj : Function.Injective f := by
      intro m n h
      have := congrArg List.length h
      simp only [f, List.length_cons, List.length_replicate] at this
      omega
    have hsub : Set.range f ⊆ (({[b]} * {[a, a]}∗ : Language α) : Set (List α)) := by
      rintro _ ⟨n, rfl⟩
      refine Language.mem_mul.mpr ⟨[b], rfl, List.replicate (2 * n) a, ?_, rfl⟩
      have hrep : List.replicate (2 * n) a = (List.replicate n [a, a]).flatten := by
        simpa only [List.replicate_succ, List.replicate_zero] using
          replicate_mul_eq_flatten_replicate a 2 n
      rw [hrep]
      exact flatten_replicate_mem_kstar rfl n
    exact Set.infinite_range_of_injective hinj (hfin.subset hsub)
  have hnil : [] ∈ ({[b]} * {[a, a]}∗ : Language α) :=
    nil_mem_of_infinite_mem_unionStar hmem hinf
  obtain ⟨u, hu, _, _, huv⟩ := Language.mem_mul.mp hnil
  have hu' : u = [b] := hu
  rw [hu'] at huv
  simp only [List.cons_append, List.nil_append, reduceCtorEq] at huv

/-- Consequence of Theorem 1 (`main.tex:346-348`): `ℒ_{(∪, *)}` is a proper subclass of `REG`. -/
theorem unionStar_ssubset_regular [Nonempty α] :
    langClass α {Op.union, Op.star} ⊂ { L : Language α | L.IsRegular } := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h => mem_langClass_isRegular h, fun hEq => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  have hreg : ({[a]} * {[a, a]}∗ : Language α).IsRegular :=
    Cslib.Language.IsRegular.mul (isRegular_singleton [a])
      (Cslib.Language.IsRegular.kstar (isRegular_singleton [a, a]))
  have hmem : ({[a]} * {[a, a]}∗ : Language α) ∈ langClass α {Op.union, Op.star} := by
    rw [hEq]
    exact hreg
  exact b_aa_star_notMem_unionStar a a hmem

end UnionStar

/-! ### Section 3: Concatenation-Count Hierarchy in `ℒ_{(∪, *)}` (Theorem 2) -/

section ConcatHierarchy

variable {α : Type u}

/-- Block word `b a^(i+1) b` used to witness the strict concatenation hierarchy. -/
private def sepBlock (a b : α) (i : ℕ) : List α :=
  b :: List.replicate (i + 1) a ++ [b]

/-- Witness language `K_k = {u_0}* · {u_1}* · ... · {u_k}*` where `u_i = b a^(i+1) b`. -/
private def hierarchyLang (a b : α) : ℕ → Language α
  | 0 => {sepBlock a b 0}∗
  | k + 1 => hierarchyLang a b k * {sepBlock a b (k + 1)}∗

private lemma hierarchyLang_mem_concatBoundedClass (a b : α) (k : ℕ) :
    hierarchyLang a b k ∈ concatBoundedClass α k := by
  induction k with
  | zero =>
    refine mem_concatBoundedClass_iff.mpr
      ⟨SubregularExpr.star (by simp) (SubregularExpr.lit {sepBlock a b 0}), by simp, ?_⟩
    simp only [SubregularExpr.eval_star, SubregularExpr.eval_lit, Finset.coe_singleton,
      hierarchyLang]
    rfl
  | succ k ih =>
    obtain ⟨e, hcnt, heval⟩ := mem_concatBoundedClass_iff.mp ih
    let e' : SubregularExpr α {Op.union, Op.concat, Op.star} :=
      SubregularExpr.concat (by simp) e
        (SubregularExpr.star (by simp) (SubregularExpr.lit {sepBlock a b (k + 1)}))
    refine mem_concatBoundedClass_iff.mpr ⟨e', ?_, ?_⟩
    · simp only [e', SubregularExpr.concatCount_concat, SubregularExpr.concatCount_star,
        SubregularExpr.concatCount_lit]
      omega
    · simp only [e', SubregularExpr.eval_concat, SubregularExpr.eval_star,
        SubregularExpr.eval_lit, Finset.coe_singleton, heval, hierarchyLang]
      rfl

private lemma sepBlock_length (a b : α) (i : ℕ) : (sepBlock a b i).length = i + 3 := by
  simp only [sepBlock, List.length_append, List.length_cons, List.length_replicate,
    List.length_nil]

private lemma sepBlock_getElem_zero (a b : α) (i : ℕ) :
    (sepBlock a b i)[0]'(by rw [sepBlock_length]; omega) = b := rfl

private lemma sepBlock_getElem_last (a b : α) (i : ℕ) :
    (sepBlock a b i)[i + 2]'(by rw [sepBlock_length]; omega) = b := by
  simp only [sepBlock, List.cons_append]
  rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
  simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton]

private lemma sepBlock_getElem_interior (a b : α) (i t : ℕ) (ht₁ : 0 < t) (ht₂ : t < i + 2) :
    (sepBlock a b i)[t]'(by rw [sepBlock_length]; omega) = a := by
  cases t with
  | zero => omega
  | succ s =>
    simp only [sepBlock, List.cons_append]
    rw [List.getElem_cons_succ, List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_replicate]

private lemma mem_hierarchyLang_iff (a b : α) (k : ℕ) (w : List α) :
    w ∈ hierarchyLang a b k ↔
      ∃ L : List ℕ, L.Pairwise (· ≤ ·) ∧ (∀ j ∈ L, j ≤ k) ∧
        w = (L.map (sepBlock a b)).flatten := by
  induction k generalizing w with
  | zero =>
    simp only [hierarchyLang, Language.mem_kstar]
    constructor
    · rintro ⟨S, rfl, hS⟩
      refine ⟨List.replicate S.length 0, List.pairwise_replicate.mpr (Or.inr (le_refl 0)),
        fun j hj => by rw [List.eq_of_mem_replicate hj], ?_⟩
      congr 1
      rw [List.map_replicate]
      refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
      simp only [List.getElem_replicate]
      exact hS S[t] (List.getElem_mem ht₁)
    · rintro ⟨L, _, hle, rfl⟩
      refine ⟨L.map (sepBlock a b), rfl, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hle j hj)
      rw [hj0]
      rfl
  | succ k ih =>
    simp only [hierarchyLang, Language.mem_mul, ih, Language.mem_kstar]
    constructor
    · rintro ⟨u, ⟨L₁, hP₁, hle₁, rfl⟩, v, ⟨S, rfl, hS⟩, rfl⟩
      let L₂ := List.replicate S.length (k + 1)
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hP₁, List.pairwise_replicate.mpr (Or.inr (le_refl _)), fun x hx y hy => ?_⟩
        rw [List.eq_of_mem_replicate hy]
        exact Nat.le_succ_of_le (hle₁ x hx)
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact Nat.le_succ_of_le (hle₁ j hj)
        · rw [List.eq_of_mem_replicate hj]
      · rw [List.map_append, List.flatten_append]
        congr 2
        rw [List.map_replicate]
        refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
        simp only [List.getElem_replicate]
        exact hS S[t] (List.getElem_mem ht₁)
    · rintro ⟨L, hP, hle, rfl⟩
      let L₁ := L.filter (fun j => decide (j ≤ k))
      let L₂ := L.filter (fun j => decide (j = k + 1))
      have hsplit : L = L₁ ++ L₂ := by
        clear ih
        induction L with
        | nil => rfl
        | cons x xs ihL =>
          have hxle : x ≤ k + 1 := hle x (List.mem_cons_self ..)
          have hP' := List.pairwise_cons.mp hP
          by_cases hxk : x ≤ k
          · have hxne : ¬ x = k + 1 := by omega
            simp only [L₁, L₂, List.filter_cons, decide_eq_true hxk, decide_eq_false hxne]
            congr 1
            exact ihL hP'.2 (fun j hj => hle j (List.mem_cons_of_mem x hj))
          · have hxek : x = k + 1 := by omega
            have hxs_all : ∀ y ∈ xs, y = k + 1 := fun y hy => by
              have hxy : x ≤ y := hP'.1 y hy
              have hyle : y ≤ k + 1 := hle y (List.mem_cons_of_mem x hy)
              omega
            have hL1 : L₁ = [] := by
              simp only [L₁, List.filter_eq_nil_iff, decide_eq_true_eq]
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hxk
              · have := hxs_all y hy'; omega
            have hL2 : L₂ = x :: xs := by
              simp only [L₂, List.filter_eq_self, decide_eq_true_eq]
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hxek
              · exact hxs_all y hy'
            rw [hL1, hL2, List.nil_append]
      refine ⟨(L₁.map (sepBlock a b)).flatten,
        ⟨L₁, hP.filter _, fun j hj => by
          have := (List.mem_filter.mp hj).2
          simpa only [decide_eq_true_eq] using this, rfl⟩,
        (L₂.map (sepBlock a b)).flatten,
        ⟨L₂.map (sepBlock a b), rfl, fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          have hj' : j = k + 1 := by
            have := (List.mem_filter.mp hj).2
            simpa only [decide_eq_true_eq] using this
          rw [hj']; rfl⟩, ?_⟩
      rw [← List.flatten_append, ← List.map_append, ← hsplit]

/-- Number of starting positions `pos < w.length` where `p` is a prefix of `w.drop pos`. -/
private def countOcc [DecidableEq α] (p w : List α) : ℕ :=
  (List.range w.length).countP fun pos => decide (p <+: w.drop pos)

private lemma sepBlock_prefix_getElem {a b : α} {i pos : ℕ} {w : List α}
    (hp : sepBlock a b i <+: w.drop pos) :
    pos + (i + 3) ≤ w.length ∧
      ∀ (t : ℕ) (ht : t < i + 3),
        w[pos + t]'(by
          obtain ⟨rest, hrest⟩ := hp
          have h1 := congrArg List.length hrest
          rw [List.length_append, sepBlock_length, List.length_drop] at h1
          omega) = (sepBlock a b i)[t]'(by rw [sepBlock_length]; omega) := by
  obtain ⟨rest, hrest⟩ := hp
  have hlen : pos + (i + 3) ≤ w.length := by
    have h1 := congrArg List.length hrest
    rw [List.length_append, sepBlock_length, List.length_drop] at h1
    omega
  refine ⟨hlen, fun t ht => ?_⟩
  have h1 : (w.drop pos)[t]'(by rw [List.length_drop]; omega) =
      (sepBlock a b i ++ rest)[t]'(by rw [List.length_append, sepBlock_length]; omega) := by
    simp only [hrest]
  rw [List.getElem_drop] at h1
  rw [List.getElem_append_left (by rw [sepBlock_length]; exact ht)] at h1
  exact h1

/-- Subadditivity of `sepBlock` occurrences across concatenation: at most one occurrence can
straddle the cut between `x` and `y`. -/
private lemma countOcc_sepBlock_append_le [DecidableEq α] {a b : α} (hab : a ≠ b) (i : ℕ)
    (x y : List α) :
    countOcc (sepBlock a b i) (x ++ y) ≤
      countOcc (sepBlock a b i) x + countOcc (sepBlock a b i) y + 1 := by
  classical
  let p := sepBlock a b i
  let P : ℕ → Bool := fun pos => decide (p <+: (x ++ y).drop pos)
  let Px : ℕ → Bool := fun pos => decide (p <+: x.drop pos)
  have hsplit : (List.range (x ++ y).length).countP P =
      (List.range x.length).countP P +
        (List.range y.length).countP (fun q => P (x.length + q)) := by
    rw [List.length_append, List.range_add, List.countP_append, List.countP_map]
    rfl
  have hright : (List.range y.length).countP (fun q => P (x.length + q)) = countOcc p y := by
    unfold countOcc
    congr 1
    funext q
    simp only [P, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right x.length q),
      List.nil_append, Nat.add_sub_cancel_left]
  let cross : List ℕ :=
    (List.range x.length).filter (fun pos => P pos && decide (x.length < pos + (i + 3)))
  let inner : List ℕ :=
    (List.range x.length).filter (fun pos => P pos && decide (pos + (i + 3) ≤ x.length))
  have hleft_le : (List.range x.length).countP P ≤ inner.length + cross.length := by
    rw [List.countP_eq_length_filter]
    have hsub : ∀ l : List ℕ,
        (l.filter P).length ≤
          (l.filter (fun pos => P pos && decide (pos + (i + 3) ≤ x.length))).length +
          (l.filter (fun pos => P pos && decide (x.length < pos + (i + 3)))).length := by
      intro l
      induction l with
      | nil => simp
      | cons z zs ih =>
        simp only [List.filter_cons]
        by_cases hPz : P z = true
        · by_cases hle : z + (i + 3) ≤ x.length
          · have hgt : ¬ x.length < z + (i + 3) := by omega
            simp only [hPz, decide_eq_true hle, decide_eq_false hgt, Bool.and_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have hgt : x.length < z + (i + 3) := by omega
            simp only [hPz, decide_eq_false hle, decide_eq_true hgt, Bool.and_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
        · simp only [hPz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih
    exact hsub (List.range x.length)
  have hinner_le : inner.length ≤ countOcc p x := by
    rw [countOcc, List.countP_eq_length_filter]
    have hsub : ∀ l : List ℕ,
        (l.filter (fun pos => P pos && decide (pos + (i + 3) ≤ x.length))).length ≤
          (l.filter Px).length := by
      intro l
      induction l with
      | nil => simp
      | cons z zs ih =>
        simp only [List.filter_cons]
        by_cases h1 : (P z && decide (z + (i + 3) ≤ x.length)) = true
        · have hPz : p <+: (x ++ y).drop z := by
            simpa only [decide_eq_true_eq, P] using (Bool.and_eq_true _ _).mp h1 |>.1
          have hzle : z + (i + 3) ≤ x.length := by
            simpa only [decide_eq_true_eq] using (Bool.and_eq_true _ _).mp h1 |>.2
          have hPxz : Px z = true := by
            simp only [Px, decide_eq_true_eq]
            obtain ⟨rest, hrest⟩ := hPz
            have hdrop : (x ++ y).drop z = x.drop z ++ y :=
              List.drop_append_of_le_length (by omega)
            rw [hdrop] at hrest
            have hplen : p.length ≤ (x.drop z).length := by
              rw [sepBlock_length, List.length_drop]; omega
            refine ⟨(x.drop z).drop p.length, ?_⟩
            have htake : (x.drop z).take p.length = p := by
              have := congrArg (List.take p.length) hrest
              rw [List.take_left, List.take_append_of_le_length hplen] at this
              exact this.symm
            have htd := List.take_append_drop p.length (x.drop z)
            rw [htake] at htd
            exact htd
          simp only [h1, hPxz, ↓reduceIte, List.length_cons]
          omega
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · simp only [List.length_cons]; omega
          · exact ih
    exact hsub (List.range x.length)
  have hcross_le : cross.length ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ cross.length := by omega
    have hnodup : cross.Nodup := List.nodup_range.filter _
    obtain ⟨pos₁, pos₂, hne, hmem₁, hmem₂⟩ :
        ∃ pos₁ pos₂, pos₁ ≠ pos₂ ∧ pos₁ ∈ cross ∧ pos₂ ∈ cross := by
      cases hc : cross with
      | nil => rw [hc] at h2; simp at h2
      | cons u rest =>
        cases rest with
        | nil => rw [hc] at h2; simp at h2
        | cons v rest' =>
          rw [hc] at hnodup
          have huv : u ≠ v := fun h =>
            (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self ..)
          exact ⟨u, v, huv, by simp, by simp⟩
    have hprop : ∀ pos ∈ cross, pos < x.length ∧ x.length < pos + (i + 3) ∧
        p <+: (x ++ y).drop pos := by
      intro pos hpos
      simp only [cross, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        P] at hpos
      exact ⟨hpos.1, hpos.2.2, hpos.2.1⟩
    obtain ⟨hx₁, hlt₁, hp₁⟩ := hprop pos₁ hmem₁
    obtain ⟨hx₂, hlt₂, hp₂⟩ := hprop pos₂ hmem₂
    wlog hord : pos₁ < pos₂ generalizing pos₁ pos₂
    · exact this pos₂ pos₁ hne.symm hmem₂ hmem₁ hx₂ hlt₂ hp₂ hx₁ hlt₁ hp₁ (by omega)
    have hget₁ := (sepBlock_prefix_getElem hp₁).2 (pos₂ - pos₁) (by omega)
    have hget₂ := (sepBlock_prefix_getElem hp₂).2 0 (by omega)
    have hidx : pos₁ + (pos₂ - pos₁) = pos₂ := by omega
    have h1 : (x ++ y)[pos₂]'(by rw [List.length_append]; omega) = a := by
      have htmp : (x ++ y)[pos₁ + (pos₂ - pos₁)]'(by rw [List.length_append]; omega) =
          (sepBlock a b i)[pos₂ - pos₁]'(by rw [sepBlock_length]; omega) := hget₁
      simp only [hidx] at htmp
      rw [htmp, sepBlock_getElem_interior a b i (pos₂ - pos₁) (by omega) (by omega)]
    have h2 : (x ++ y)[pos₂]'(by rw [List.length_append]; omega) = b := by
      have htmp : (x ++ y)[pos₂ + 0]'(by rw [List.length_append]; omega) =
          (sepBlock a b i)[0]'(by rw [sepBlock_length]; omega) := hget₂
      simp only [Nat.add_zero] at htmp
      rw [htmp, sepBlock_getElem_zero]
    exact hab (h1.symm.trans h2)
  change (List.range (x ++ y).length).countP P ≤ countOcc p x + countOcc p y + 1
  omega

/-- Every occurrence of `sepBlock a b j` inside `(L.map (sepBlock a b)).flatten` starts at an
exact block boundary corresponding to an element equal to `j` in `L`. -/
private lemma sepBlock_prefix_flatten {a b : α} (hab : a ≠ b) (L : List ℕ) (pos j : ℕ)
    (hp : sepBlock a b j <+: (L.map (sepBlock a b)).flatten.drop pos) :
    ∃ idx : Fin L.length,
      L[idx] = j ∧ pos = ((L.take idx.1).map (sepBlock a b)).flatten.length := by
  induction L generalizing pos with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.drop_nil] at hp
    obtain ⟨_, hr⟩ := hp
    have := congrArg List.length hr
    simp only [List.length_append, sepBlock_length, List.length_nil] at this
    omega
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons] at hp
    by_cases hpos : pos < (sepBlock a b x).length
    · have hpos0 : pos = 0 := by
        by_contra hne
        have hgt : 0 < pos := by omega
        have hlenx : (sepBlock a b x).length = x + 3 := sepBlock_length a b x
        by_cases hlast : pos = x + 2
        · have h1 := (sepBlock_prefix_getElem hp).2 1 (by omega)
          have hlen_w := (sepBlock_prefix_getElem hp).1
          rw [List.length_append, hlenx] at hlen_w
          cases xs with
          | nil =>
            simp only [List.map_nil, List.flatten_nil, List.length_nil] at hlen_w
            omega
          | cons y ys =>
            simp only [List.map_cons, List.flatten_cons] at h1
            have hidx : pos + 1 = (sepBlock a b x).length := by omega
            have hlhs :
                (sepBlock a b x ++
                  (sepBlock a b y ++ (ys.map (sepBlock a b)).flatten))[pos + 1]'(by
                    simp only [List.length_append, sepBlock_length]; omega) = b := by
              rw [List.getElem_append_right (by omega)]
              simp only [hidx, Nat.sub_self]
              rw [List.getElem_append_left (by rw [sepBlock_length]; omega), sepBlock_getElem_zero]
            have hrhs : (sepBlock a b j)[1]'(by rw [sepBlock_length]; omega) = a :=
              sepBlock_getElem_interior a b j 1 (by omega) (by omega)
            exact hab (hrhs.symm.trans (h1.symm.trans hlhs))
        · have h0 := (sepBlock_prefix_getElem hp).2 0 (by omega)
          simp only [Nat.add_zero] at h0
          rw [List.getElem_append_left hpos, sepBlock_getElem_interior a b x pos hgt (by omega),
            sepBlock_getElem_zero] at h0
          exact hab h0
      subst hpos0
      have hxj : x = j := by
        by_contra hne
        by_cases hlt : x < j
        · have hget := (sepBlock_prefix_getElem hp).2 (x + 2) (by omega)
          have hxlt : x + 2 < (sepBlock a b x).length := by rw [sepBlock_length]; omega
          simp only [Nat.zero_add] at hget
          have hL : (sepBlock a b x ++ (xs.map (sepBlock a b)).flatten)[x + 2]'(by
              rw [List.length_append]; omega) = (sepBlock a b x)[x + 2]'hxlt :=
            List.getElem_append_left hxlt
          rw [hL, sepBlock_getElem_last,
            sepBlock_getElem_interior a b j (x + 2) (by omega) (by omega)] at hget
          exact hab hget.symm
        · have hlt' : j < x := by omega
          have hget := (sepBlock_prefix_getElem hp).2 (j + 2) (by omega)
          have hjlt : j + 2 < (sepBlock a b x).length := by rw [sepBlock_length]; omega
          simp only [Nat.zero_add] at hget
          have hL : (sepBlock a b x ++ (xs.map (sepBlock a b)).flatten)[j + 2]'(by
              rw [List.length_append]; omega) = (sepBlock a b x)[j + 2]'hjlt :=
            List.getElem_append_left hjlt
          rw [hL, sepBlock_getElem_interior a b x (j + 2) (by omega) (by omega),
            sepBlock_getElem_last] at hget
          exact hab hget
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, hxj, by simp⟩
    · have hge : (sepBlock a b x).length ≤ pos := by omega
      rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append] at hp
      obtain ⟨idx, hidxj, hidxpos⟩ := ih (pos - (sepBlock a b x).length) hp
      refine ⟨⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩, hidxj, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.flatten_cons, List.length_append]
      omega

/-- In any word of `hierarchyLang a b k`, occurrences of `sepBlock a b j` appear in nondecreasing
order of `j`. -/
private lemma hierarchyLang_occ_mono {a b : α} (hab : a ≠ b) {k j₁ j₂ pos₁ pos₂ : ℕ}
    {w : List α} (hw : w ∈ hierarchyLang a b k)
    (hp₁ : sepBlock a b j₁ <+: w.drop pos₁) (hp₂ : sepBlock a b j₂ <+: w.drop pos₂)
    (hord : pos₁ < pos₂) : j₁ ≤ j₂ := by
  obtain ⟨L, hP, _, rfl⟩ := (mem_hierarchyLang_iff a b k w).mp hw
  obtain ⟨idx₁, rfl, hpos₁⟩ := sepBlock_prefix_flatten hab L pos₁ j₁ hp₁
  obtain ⟨idx₂, rfl, hpos₂⟩ := sepBlock_prefix_flatten hab L pos₂ j₂ hp₂
  have hlt : idx₁.1 < idx₂.1 := by
    by_contra hge
    have hle : idx₂.1 ≤ idx₁.1 := by omega
    have hlen_le : ((L.take idx₂.1).map (sepBlock a b)).flatten.length ≤
        ((L.take idx₁.1).map (sepBlock a b)).flatten.length := by
      have htake : L.take idx₁.1 = L.take idx₂.1 ++ (L.drop idx₂.1).take (idx₁.1 - idx₂.1) := by
        rw [← List.take_append_drop idx₂.1 (L.take idx₁.1), List.take_take, Nat.min_eq_left hle,
          List.drop_take]
      rw [htake, List.map_append, List.flatten_append, List.length_append]
      omega
    omega
  exact List.pairwise_iff_getElem.mp hP idx₁.1 idx₂.1 idx₁.2 idx₂.2 hlt

/-- Exact count of `sepBlock a b j` in `(L.map (sepBlock a b)).flatten` equals `L.count j`. -/
private lemma countOcc_sepBlock_flatten [DecidableEq α] {a b : α} (hab : a ≠ b)
    (L : List ℕ) (j : ℕ) :
    countOcc (sepBlock a b j) (L.map (sepBlock a b)).flatten = L.count j := by
  classical
  let w := (L.map (sepBlock a b)).flatten
  let posOf : Fin L.length → ℕ := fun idx => ((L.take idx.1).map (sepBlock a b)).flatten.length
  have hposOf_strictMono : StrictMono posOf := by
    intro i₁ i₂ hlt
    have htake : L.take i₂.1 = L.take i₁.1 ++ (L.drop i₁.1).take (i₂.1 - i₁.1) := by
      rw [← List.take_append_drop i₁.1 (L.take i₂.1), List.take_take,
        Nat.min_eq_left (Nat.le_of_lt hlt), List.drop_take]
    have hne : (L.drop i₁.1).take (i₂.1 - i₁.1) ≠ [] := by
      intro hemp
      have hlen := congrArg List.length hemp
      rw [List.length_take, List.length_drop, List.length_nil] at hlen
      have hi₁ : i₁.1 < L.length := i₁.2
      have hi₂ : i₂.1 < L.length := i₂.2
      have hlt' : i₁.1 < i₂.1 := hlt
      have hmin : min (i₂.1 - i₁.1) (L.length - i₁.1) = i₂.1 - i₁.1 := Nat.min_eq_left (by omega)
      omega
    cases hrem : (L.drop i₁.1).take (i₂.1 - i₁.1) with
    | nil => exact absurd hrem hne
    | cons z zs =>
      simp only [posOf, htake, hrem, List.map_append, List.flatten_append, List.length_append,
        List.map_cons, List.flatten_cons, sepBlock_length]
      omega
  have hposOf_prefix : ∀ idx : Fin L.length,
      sepBlock a b L[idx] <+: w.drop (posOf idx) := by
    intro idx
    have hsplit : L = L.take idx.1 ++ L[idx] :: L.drop (idx.1 + 1) := by
      have h1 := List.take_append_drop idx.1 L
      have h2 : L.drop idx.1 = L[idx] :: L.drop (idx.1 + 1) := List.drop_eq_getElem_cons idx.2
      rw [← h2, h1]
    have hw : w = ((L.take idx.1).map (sepBlock a b)).flatten ++
        sepBlock a b L[idx] ++ ((L.drop (idx.1 + 1)).map (sepBlock a b)).flatten := by
      conv_lhs => rw [show w = (L.map (sepBlock a b)).flatten from rfl, hsplit]
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.append_assoc]
    rw [hw, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _
  have hposOf_lt : ∀ idx : Fin L.length, posOf idx < w.length := by
    intro idx
    have hp := (sepBlock_prefix_getElem (hposOf_prefix idx)).1
    omega
  let S_pos : Finset ℕ := (Finset.range w.length).filter (fun pos => sepBlock a b j <+: w.drop pos)
  let S_idx : Finset (Fin L.length) := Finset.univ.filter (fun idx => L[idx] = j)
  have hcard_pos : countOcc (sepBlock a b j) w = S_pos.card := by
    unfold countOcc
    rw [List.countP_eq_length_filter]
    have hnodup :
        ((List.range w.length).filter (fun pos => decide (sepBlock a b j <+: w.drop pos))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext pos
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, S_pos,
      Finset.mem_filter, Finset.mem_range]
  have hcard_idx : L.count j = S_idx.card := by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    have heq : S_idx.card = (List.finRange L.length).countP (fun idx => decide (L[idx] = j)) := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.nodup_finRange _ |>.filter _)]
      congr 1
      ext idx
      simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange, decide_eq_true_eq]
    rw [heq, List.countP_eq_length_filter]
    have hmap : L = (List.finRange L.length).map (fun idx => L[idx]) :=
      (List.map_getElem_finRange L).symm
    conv_lhs => rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [hcard_pos, hcard_idx]
  refine Finset.card_bij (fun pos hpos =>
      (sepBlock_prefix_flatten hab L pos j (Finset.mem_filter.mp hpos).2).choose) ?_ ?_ ?_
  · intro pos hpos
    have hspec := (sepBlock_prefix_flatten hab L pos j (Finset.mem_filter.mp hpos).2).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩
  · intro pos₁ hpos₁ pos₂ hpos₂ hEq
    have h₁ := (sepBlock_prefix_flatten hab L pos₁ j (Finset.mem_filter.mp hpos₁).2).choose_spec
    have h₂ := (sepBlock_prefix_flatten hab L pos₂ j (Finset.mem_filter.mp hpos₂).2).choose_spec
    rw [h₁.2, h₂.2, hEq]
  · intro idx hidx
    have hj : L[idx] = j := (Finset.mem_filter.mp hidx).2
    refine ⟨posOf idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hposOf_lt idx),
      hj ▸ hposOf_prefix idx⟩, ?_⟩
    have hspec :=
      (sepBlock_prefix_flatten hab L (posOf idx) j (hj ▸ hposOf_prefix idx)).choose_spec
    exact hposOf_strictMono.injective hspec.2.symm

/-- A language `S` is `d`-bounded for `sepBlock a b` on indices `{0, ..., k}` if there exist a
bound `B` and finitely many index subsets `I ⊆ Fin (k + 1)` of size `≤ d` such that every word
in `S` has at most `B` occurrences of `sepBlock a b i` for every `i ∉ I`. -/
private def IsDimBounded [DecidableEq α] (a b : α) (k d : ℕ) (S : Language α) : Prop :=
  ∃ (B : ℕ) (ℱ : Finset (Finset (Fin (k + 1)))),
    (∀ I ∈ ℱ, I.card ≤ d) ∧
    ∀ w ∈ S, ∃ I ∈ ℱ, ∀ i : Fin (k + 1), i ∉ I → countOcc (sepBlock a b i.1) w ≤ B

private lemma isDimBounded_mono [DecidableEq α] {a b : α} {k d₁ d₂ : ℕ} {S : Language α}
    (hd : d₁ ≤ d₂) (h : IsDimBounded a b k d₁ S) : IsDimBounded a b k d₂ S := by
  obtain ⟨B, ℱ, hcard, hmem⟩ := h
  exact ⟨B, ℱ, fun I hI => (hcard I hI).trans hd, hmem⟩

/-- Every `{∪, ·, *}`-expression `e` with `{p} * e.eval * {q} ≤ hierarchyLang a b k` is
`(e.concatCount + 1)`-bounded. -/
private lemma expr_isDimBounded [DecidableEq α] {a b : α} (hab : a ≠ b) (k : ℕ)
    (e : SubregularExpr α {Op.union, Op.concat, Op.star}) :
    ∀ p q : List α, {p} * e.eval * {q} ≤ hierarchyLang a b k →
      IsDimBounded a b k (e.concatCount + 1) e.eval := by
  induction e with
  | lit F =>
    intro p q _
    rw [SubregularExpr.eval_lit, SubregularExpr.concatCount_lit]
    let B := F.sup fun w => (Finset.univ : Finset (Fin (k + 1))).sup
      fun i => countOcc (sepBlock a b i.1) w
    refine ⟨B, {∅}, fun I hI => by simp [Finset.mem_singleton.mp hI], fun w hw => ?_⟩
    refine ⟨∅, Finset.mem_singleton_self _, fun i _ => ?_⟩
    have hwF : w ∈ F := hw
    exact le_trans
      (Finset.le_sup (f := fun j : Fin (k + 1) => countOcc (sepBlock a b j.1) w)
        (Finset.mem_univ i))
      (Finset.le_sup (f := fun u => (Finset.univ : Finset (Fin (k + 1))).sup
        fun j => countOcc (sepBlock a b j.1) u) hwF)
  | union _ e₁ e₂ ih₁ ih₂ =>
    intro p q hsub
    rw [SubregularExpr.eval_union] at hsub ⊢
    rw [SubregularExpr.concatCount_union]
    have h₁ : {p} * e₁.eval * {q} ≤ hierarchyLang a b k := fun w hw => by
      obtain ⟨u, hu, r, hr, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨p', hp', x, hx, rfl⟩ := Language.mem_mul.mp hu
      exact hsub (Language.append_mem_mul (Language.append_mem_mul hp' (Or.inl hx)) hr)
    have h₂ : {p} * e₂.eval * {q} ≤ hierarchyLang a b k := fun w hw => by
      obtain ⟨u, hu, r, hr, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨p', hp', x, hx, rfl⟩ := Language.mem_mul.mp hu
      exact hsub (Language.append_mem_mul (Language.append_mem_mul hp' (Or.inr hx)) hr)
    obtain ⟨B₁, ℱ₁, hc₁, hm₁⟩ := ih₁ p q h₁
    obtain ⟨B₂, ℱ₂, hc₂, hm₂⟩ := ih₂ p q h₂
    refine ⟨max B₁ B₂, ℱ₁ ∪ ℱ₂, fun I hI => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_union.mp hI with hI | hI
      · exact (hc₁ I hI).trans (by omega)
      · exact (hc₂ I hI).trans (by omega)
    · rcases hw with hw | hw
      · obtain ⟨I, hI, hB⟩ := hm₁ w hw
        exact ⟨I, Finset.mem_union_left _ hI, fun i hi => (hB i hi).trans (le_max_left _ _)⟩
      · obtain ⟨I, hI, hB⟩ := hm₂ w hw
        exact ⟨I, Finset.mem_union_right _ hI, fun i hi => (hB i hi).trans (le_max_right _ _)⟩
  | inter h => exact absurd h (by simp)
  | compl h => exact absurd h (by simp)
  | concat _ e₁ e₂ ih₁ ih₂ =>
    intro p q hsub
    rw [SubregularExpr.eval_concat] at hsub ⊢
    rw [SubregularExpr.concatCount_concat]
    by_cases hne₁ : ∃ w₁, w₁ ∈ e₁.eval
    · by_cases hne₂ : ∃ w₂, w₂ ∈ e₂.eval
      · obtain ⟨w₁, hw₁⟩ := hne₁
        obtain ⟨w₂, hw₂⟩ := hne₂
        have hsub₁ : {p} * e₁.eval * {w₂ ++ q} ≤ hierarchyLang a b k := by
          intro z hz
          obtain ⟨u, hu, r, hr, rfl⟩ := Language.mem_mul.mp hz
          obtain ⟨p', hp', x, hx, rfl⟩ := Language.mem_mul.mp hu
          have hp'' : p' = p := hp'
          have hr'' : r = w₂ ++ q := hr
          rw [hp'', hr'']
          apply hsub
          have heq : p ++ x ++ (w₂ ++ q) = p ++ (x ++ w₂) ++ q := by
            simp only [List.append_assoc]
          rw [heq]
          exact Language.append_mem_mul
            (Language.append_mem_mul (rfl : p ∈ ({p} : Language α))
              (Language.append_mem_mul hx hw₂))
            (rfl : q ∈ ({q} : Language α))
        have hsub₂ : {p ++ w₁} * e₂.eval * {q} ≤ hierarchyLang a b k := by
          intro z hz
          obtain ⟨u, hu, q', hq', rfl⟩ := Language.mem_mul.mp hz
          obtain ⟨r, hr, y, hy, rfl⟩ := Language.mem_mul.mp hu
          have hr'' : r = p ++ w₁ := hr
          have hq'' : q' = q := hq'
          rw [hr'', hq'']
          apply hsub
          have heq : p ++ w₁ ++ y ++ q = p ++ (w₁ ++ y) ++ q := by
            simp only [List.append_assoc]
          rw [heq]
          exact Language.append_mem_mul
            (Language.append_mem_mul (rfl : p ∈ ({p} : Language α))
              (Language.append_mem_mul hw₁ hy))
            (rfl : q ∈ ({q} : Language α))
        obtain ⟨B₁, ℱ₁, hc₁, hm₁⟩ := ih₁ p (w₂ ++ q) hsub₁
        obtain ⟨B₂, ℱ₂, hc₂, hm₂⟩ := ih₂ (p ++ w₁) q hsub₂
        let ℱ := ℱ₁.biUnion fun I => ℱ₂.image fun J => I ∪ J
        refine ⟨B₁ + B₂ + 1, ℱ, fun K hK => ?_, fun w hw => ?_⟩
        · obtain ⟨I, hI, hK'⟩ := Finset.mem_biUnion.mp hK
          obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK'
          have h1 := hc₁ I hI
          have h2 := hc₂ J hJ
          have h3 := Finset.card_union_le I J
          omega
        · obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
          obtain ⟨I, hI, hBx⟩ := hm₁ x hx
          obtain ⟨J, hJ, hBy⟩ := hm₂ y hy
          refine ⟨I ∪ J, Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_image.mpr ⟨J, hJ, rfl⟩⟩,
            fun i hi => ?_⟩
          have hiI : i ∉ I := fun h => hi (Finset.mem_union_left J h)
          have hiJ : i ∉ J := fun h => hi (Finset.mem_union_right I h)
          have hle := countOcc_sepBlock_append_le hab i.1 x y
          have hx' := hBx i hiI
          have hy' := hBy i hiJ
          omega
      · refine ⟨0, {∅}, fun I hI => by simp [Finset.mem_singleton.mp hI], fun w hw => ?_⟩
        obtain ⟨_, _, y, hy, _⟩ := Language.mem_mul.mp hw
        exact absurd ⟨y, hy⟩ hne₂
    · refine ⟨0, {∅}, fun I hI => by simp [Finset.mem_singleton.mp hI], fun w hw => ?_⟩
      obtain ⟨x, hx, _, _, _⟩ := Language.mem_mul.mp hw
      exact absurd ⟨x, hx⟩ hne₁
  | star _ e₁ _ =>
    intro p q hsub
    rw [SubregularExpr.eval_star] at hsub ⊢
    rw [SubregularExpr.concatCount_star]
    have huniq : ∀ x ∈ e₁.eval∗, ∀ y ∈ e₁.eval∗, ∀ i j : Fin (k + 1),
        0 < countOcc (sepBlock a b i.1) x → 0 < countOcc (sepBlock a b j.1) y → i = j := by
      intro x hx y hy i j hxi hyj
      have hpos : ∀ {u : List α} {m : ℕ}, 0 < countOcc (sepBlock a b m) u →
          ∃ pos < u.length, sepBlock a b m <+: u.drop pos := by
        intro u m hm
        unfold countOcc at hm
        rw [List.countP_pos_iff] at hm
        obtain ⟨pos, hpos, hdec⟩ := hm
        exact ⟨pos, List.mem_range.mp hpos, of_decide_eq_true hdec⟩
      obtain ⟨px, hpx_lt, hpx⟩ := hpos hxi
      obtain ⟨py, hpy_lt, hpy⟩ := hpos hyj
      have hmem_xy : p ++ x ++ y ++ q ∈ hierarchyLang a b k := by
        apply hsub
        rw [List.append_assoc p x y]
        exact Language.append_mem_mul
          (Language.append_mem_mul (rfl : p ∈ ({p} : Language α))
            ((kstar_eq_self_iff.mp (kstar_idem e₁.eval)).2 x hx y hy))
          (rfl : q ∈ ({q} : Language α))
      have hmem_yx : p ++ y ++ x ++ q ∈ hierarchyLang a b k := by
        apply hsub
        rw [List.append_assoc p y x]
        exact Language.append_mem_mul
          (Language.append_mem_mul (rfl : p ∈ ({p} : Language α))
            ((kstar_eq_self_iff.mp (kstar_idem e₁.eval)).2 y hy x hx))
          (rfl : q ∈ ({q} : Language α))
      have hpref_embed : ∀ (u₁ u₂ u₃ : List α) {m pos : ℕ},
          sepBlock a b m <+: u₂.drop pos →
          sepBlock a b m <+: (u₁ ++ u₂ ++ u₃).drop (u₁.length + pos) := by
        intro u₁ u₂ u₃ m pos hp
        rw [List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (Nat.le_add_right u₁.length pos), List.nil_append,
          Nat.add_sub_cancel_left]
        have hposle : pos ≤ u₂.length := by
          have := (sepBlock_prefix_getElem hp).1
          omega
        obtain ⟨r, hr⟩ := hp
        have hdrop : (u₂ ++ u₃).drop pos = u₂.drop pos ++ u₃ :=
          List.drop_append_of_le_length hposle
        rw [hdrop, ← hr, List.append_assoc]
        exact List.prefix_append _ _
      have hij : i.1 ≤ j.1 := by
        have hp₁ : sepBlock a b i.1 <+: (p ++ x ++ y ++ q).drop (p.length + px) := by
          rw [show p ++ x ++ y ++ q = p ++ x ++ (y ++ q) by simp [List.append_assoc]]
          exact hpref_embed p x (y ++ q) hpx
        have hp₂ : sepBlock a b j.1 <+: (p ++ x ++ y ++ q).drop ((p ++ x).length + py) :=
          hpref_embed (p ++ x) y q hpy
        refine hierarchyLang_occ_mono hab hmem_xy hp₁ hp₂ ?_
        rw [List.length_append]
        omega
      have hji : j.1 ≤ i.1 := by
        have hp₁ : sepBlock a b j.1 <+: (p ++ y ++ x ++ q).drop (p.length + py) := by
          rw [show p ++ y ++ x ++ q = p ++ y ++ (x ++ q) by simp [List.append_assoc]]
          exact hpref_embed p y (x ++ q) hpy
        have hp₂ : sepBlock a b i.1 <+: (p ++ y ++ x ++ q).drop ((p ++ y).length + px) :=
          hpref_embed (p ++ y) x q hpx
        refine hierarchyLang_occ_mono hab hmem_yx hp₁ hp₂ ?_
        rw [List.length_append]
        omega
      exact Fin.ext (le_antisymm hij hji)
    by_cases hex : ∃ i : Fin (k + 1), ∃ x ∈ e₁.eval∗, 0 < countOcc (sepBlock a b i.1) x
    · obtain ⟨i₀, x₀, hx₀, hpos₀⟩ := hex
      refine ⟨0, {{i₀}}, fun I hI => by
        rw [Finset.mem_singleton.mp hI, Finset.card_singleton]; omega, fun w hw => ?_⟩
      refine ⟨{i₀}, Finset.mem_singleton_self _, fun i hi => ?_⟩
      by_contra hgt
      have hpos : 0 < countOcc (sepBlock a b i.1) w := by omega
      exact hi (Finset.mem_singleton.mpr (huniq w hw x₀ hx₀ i i₀ hpos hpos₀))
    · refine ⟨0, {∅}, fun I hI => by simp [Finset.mem_singleton.mp hI], fun w hw => ?_⟩
      refine ⟨∅, Finset.mem_singleton_self _, fun i _ => ?_⟩
      by_contra hgt
      exact hex ⟨i, w, hw, by omega⟩

/-- **Theorem 2 (`main.tex:366-371`)**: over any alphabet with at least two letters, for every
integer `k ≥ 1`, the family of languages described by `{∪, ·, *}`-expressions using at most
`k - 1` concatenations is strictly contained in the family allowing at most `k` concatenations. -/
theorem concatBoundedClass_ssubset_succ [Nontrivial α] {k : ℕ} (hk : 1 ≤ k) :
    concatBoundedClass α (k - 1) ⊂ concatBoundedClass α k := by
  classical
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    obtain ⟨e, hcnt, heval⟩ := mem_concatBoundedClass_iff.mp hL
    exact mem_concatBoundedClass_iff.mpr ⟨e, le_trans hcnt (Nat.sub_le k 1), heval⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hmem : hierarchyLang a b k ∈ concatBoundedClass α (k - 1) := by
      rw [hEq]
      exact hierarchyLang_mem_concatBoundedClass a b k
    obtain ⟨e, hcnt, heval⟩ := mem_concatBoundedClass_iff.mp hmem
    have hsub : {[]} * e.eval * {[]} ≤ hierarchyLang a b k := by
      rw [heval]
      intro w hw
      obtain ⟨u, hu, q, hq, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨p, hp, x, hx, rfl⟩ := Language.mem_mul.mp hu
      have hp' : p = [] := hp
      have hq' : q = [] := hq
      rw [hp', hq', List.nil_append, List.append_nil]
      exact hx
    have hbd : IsDimBounded a b k k (hierarchyLang a b k) := by
      rw [← heval]
      exact isDimBounded_mono (by omega) (expr_isDimBounded hab k e [] [] hsub)
    obtain ⟨B, ℱ, hcard, hm⟩ := hbd
    let L : List ℕ := ((List.range (k + 1)).map (fun i => List.replicate (B + 1) i)).flatten
    have hLP : L.Pairwise (· ≤ ·) := by
      have haux : ∀ n : ℕ,
          (((List.range n).map (fun i => List.replicate (B + 1) i)).flatten).Pairwise (· ≤ ·) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.pairwise_append]
          refine ⟨ihn, List.pairwise_replicate.mpr (Or.inr (le_refl n)), fun x hx y hy => ?_⟩
          rw [List.eq_of_mem_replicate hy]
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
          rw [List.eq_of_mem_replicate hxl]
          exact Nat.le_of_lt (List.mem_range.mp hj)
      exact haux (k + 1)
    have hLle : ∀ j ∈ L, j ≤ k := by
      intro j hj
      obtain ⟨l, hl, hjl⟩ := List.mem_flatten.mp hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      rw [List.eq_of_mem_replicate hjl]
      exact Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    let w := (L.map (sepBlock a b)).flatten
    have hw : w ∈ hierarchyLang a b k :=
      (mem_hierarchyLang_iff a b k w).mpr ⟨L, hLP, hLle, rfl⟩
    obtain ⟨I, hI, hBI⟩ := hm w hw
    have hlt : I.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (hcard I hI)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hcnt_i : countOcc (sepBlock a b i.1) w = B + 1 := by
      rw [countOcc_sepBlock_flatten hab L i.1]
      have hcount_flat : ∀ n : ℕ, i.1 < n →
          (((List.range n).map (fun j => List.replicate (B + 1) j)).flatten).count i.1 = B + 1 := by
        intro n
        induction n with
        | zero => omega
        | succ n ihn =>
          intro hlt'
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.count_append]
          by_cases heq : i.1 = n
          · subst heq
            have hzero : (((List.range i.1).map
                (fun j => List.replicate (B + 1) j)).flatten).count i.1 = 0 := by
              rw [List.count_eq_zero]
              intro hmem
              obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hmem
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
              have hji : i.1 = j := List.eq_of_mem_replicate hil
              have := List.mem_range.mp hj
              omega
            rw [hzero, zero_add, List.count_replicate_self]
          · have hlt'' : i.1 < n := by omega
            have hbeq : (n == i.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
            rw [ihn hlt'', List.count_replicate, hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hcount_flat (k + 1) i.2
    have hle := hBI i hi
    omega

end ConcatHierarchy

end Papers.arxiv_2608_24244
