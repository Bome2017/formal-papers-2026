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

public import Papers.arxiv_2608_24244.ThreeOpUnary
public import Papers.arxiv_2608_24244.TwoOpComparison

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Three-Operation Comparisons, Table 2 Witness Audit, and Figure 2

This module formalizes Section 4.1 (`main.tex:1018-1292`) and the conclusion discussion
(`main.tex:1314-1346`) of Martin Kutrib and Matthias Wendlandt, *Subregular Expressions and Their
Expressive Power* (`arXiv:2608.24244`), establishing the inclusion and incomparability relations of
Figure 2, auditing every witness in Table 2, and resolving the general-alphabet comparison between
`ℒ_{(·, *, ∩)}` and `ℒ_{(·, *, ᶜ)}`.

## Main results

* `nil_mem_of_infinite_mem_unionStarInter`: over any alphabet, every infinite language in
  `ℒ_{(∪, *, ∩)}` contains `[]`.
* `unionStarInter_ssubset_unionStarCompl`: `ℒ_{(∪, *, ∩)} ⊂ ℒ_{(∪, *, ᶜ)}` (Fig. 2).
* `unary_starFree_ssubset_unionStarCompl`, `unary_starFree_ssubset_concatStarCompl`,
  `unary_starFree_ssubset_concatStarInter`: unary strict inclusions of Figure 2.
* `starFree_incomparable_concatStarCompl`, `starFree_incomparable_unionStarInter`,
  `concatStarInter_not_subset_starFree`, `concatStarInter_incomparable_unionStarInter`:
  general-alphabet incomparabilities of Figure 2 and Table 2.
* `empty_union_sameEndLang_mem_concatStarInter`,
  `len_one_or_even_mem_concatStarCompl_notMem_concatStarInter`,
  `concatStarInter_incomparable_concatStarCompl`: proves `1 + sameEndLang α ∈ ℒ_{(·, *, ∩)}`
  (refuting Table 2 Row 1 for `ℒ_{(·, *, ∩)}`) and resolves the paper's open problem
  (`main.tex:908-909, 1323-1331`) by showing `ℒ_{(·, *, ∩)}` and `ℒ_{(·, *, ᶜ)}` are incomparable
  over every finite alphabet with at least two symbols.
* `even_a_mem_concatStarCompl`, `unary_a_union_mult5_mem_concatStarCompl`,
  `aStar_mul_bStar_mem_starFree`, `a_bStar_notMem_unionStarInter`, `a_bStar_mem_unionStarCompl`:
  audit of all remaining Table 2 witnesses, including `{a b^n | n ≥ 0} ∈ ℒ_{(∪, *, ᶜ)}`.
-/

namespace Papers.arxiv_2608_24244

open scoped Computability

public section

variable {α : Type*}

/-! ### General-alphabet empty-word invariant for `ℒ_{(∪, *, ∩)}` -/

/-- Over any alphabet `α`, every infinite language in `ℒ_{(∪, *, ∩)}` contains the empty word `[]`.
-/
theorem nil_mem_of_infinite_mem_unionStarInter {L : Language α}
    (hL : L ∈ langClass α {Op.union, Op.star, Op.inter}) (hinf : ¬ Set.Finite (L : Set (List α))) :
    [] ∈ L := by
  have h : Set.Finite (L : Set (List α)) ∨ [] ∈ L :=
    langClass_induction (P := fun K => Set.Finite (K : Set (List α)) ∨ [] ∈ K)
      (fun _ hF => Or.inl hF)
      (fun _ A B ihA ihB => by
        rcases ihA with hA | hA0
        · rcases ihB with hB | hB0
          · exact Or.inl (hA.union hB)
          · exact Or.inr (Or.inr hB0)
        · exact Or.inr (Or.inl hA0))
      (fun _ A B ihA ihB => by
        rcases ihA with hA | hA0
        · exact Or.inl (hA.subset fun _ hw => hw.1)
        · rcases ihB with hB | hB0
          · exact Or.inl (hB.subset fun _ hw => hw.2)
          · exact Or.inr ⟨hA0, hB0⟩)
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun _ A _ => Or.inr (Language.nil_mem_kstar A))
      hL
  exact h.resolve_left hinf

/-! ### Solid Figure 2 inclusions and incomparabilities -/

/-- **Figure 2 (`main.tex:1221-1224`)**: over any nonempty alphabet,
`ℒ_{(∪, *, ∩)} ⊂ ℒ_{(∪, *, ᶜ)}`. -/
theorem unionStarInter_ssubset_unionStarCompl [Nonempty α] :
    langClass α {Op.union, Op.star, Op.inter} ⊂
      langClass α {Op.union, Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    refine langClass_induction
      (P := fun K => K ∈ langClass α {Op.union, Op.star, Op.compl})
      (fun _ hF => mem_langClass_of_finite hF)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_union (by simp) ih₁ ih₂)
      (fun _ A B ihA ihB => by
        have hdm : A ⊓ B = (Aᶜ + Bᶜ)ᶜ := by
          ext w
          change (w ∈ A ∧ w ∈ B) ↔ w ∈ (Aᶜ + Bᶜ)ᶜ
          rw [mem_lang_compl, Language.mem_add, mem_lang_compl, mem_lang_compl]
          tauto
        rw [hdm]
        exact mem_langClass_compl (by simp)
          (mem_langClass_union (by simp)
            (mem_langClass_compl (by simp) ihA)
            (mem_langClass_compl (by simp) ihB)))
      (fun h => by simp at h)
      (fun h => by simp at h)
      (fun _ _ ih => mem_langClass_star (by simp) ih)
      hL
  · obtain ⟨a⟩ := ‹Nonempty α›
    have hmem : ((1 : Language α)ᶜ) ∈ langClass α {Op.union, Op.star, Op.compl} :=
      mem_langClass_compl (by simp) one_mem_langClass
    rw [← hEq] at hmem
    have hinf : ¬ Set.Finite (((1 : Language α)ᶜ : Language α) : Set (List α)) := by
      intro hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 1) a) := by
        intro m n h; have := congrArg List.length h; simp only [List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩
      dsimp only
      change List.replicate (n + 1) a ∉ (1 : Language α)
      rw [Language.mem_one]
      simp
    have hnil := nil_mem_of_infinite_mem_unionStarInter hmem hinf
    exact hnil rfl

/-- **Figure 2 & Table 2 Row 1 (`main.tex:1065-1068, 1238-1241, 1339-1343`)**: over a unary
alphabet, `ℒ_{(∪, ·, ᶜ)} ⊂ ℒ_{(∪, *, ᶜ)}`. -/
theorem unary_starFree_ssubset_unionStarCompl [Unique α] :
    langClass α {Op.union, Op.concat, Op.compl} ⊂
      langClass α {Op.union, Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    rw [unary_starFree_eq_fin_union_cofin] at hL
    rw [mem_unionStarCompl_unary_iff]
    rcases hL with hfin | hcofin
    · rw [mem_finLangs_iff] at hfin
      exact Ukf.of_ufam (mem_ufam_iff.mpr (Or.inl hfin))
    · rw [mem_cofinLangs_iff] at hcofin
      have hcc : L = (Lᶜ)ᶜ := (compl_compl L).symm
      rw [hcc]
      exact Ukf.compl (Ukf.of_ufam (mem_ufam_iff.mpr (Or.inl hcofin)))
  · have hmem : ({List.replicate 2 (default : α)}∗ : Language α) ∈
        langClass α {Op.union, Op.star, Op.compl} :=
      mem_langClass_star (by simp) (singleton_mem_langClass _)
    rw [← hEq] at hmem
    exact pow_kstar_notMem_starFree default (by omega) hmem

/-- **Figure 2 (`main.tex:1243-1246`)**: over a unary alphabet,
`ℒ_{(∪, ·, ᶜ)} ⊂ ℒ_{(·, *, ᶜ)}`. -/
theorem unary_starFree_ssubset_concatStarCompl [Unique α] :
    langClass α {Op.union, Op.concat, Op.compl} ⊂
      langClass α {Op.concat, Op.star, Op.compl} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun L hL =>
    unary_isRegular_mem_concatStarCompl (mem_langClass_isRegular hL), fun hEq => ?_⟩
  have hmem : ({List.replicate 2 (default : α)}∗ : Language α) ∈
      langClass α {Op.concat, Op.star, Op.compl} :=
    mem_langClass_star (by simp) (singleton_mem_langClass _)
  rw [← hEq] at hmem
  exact pow_kstar_notMem_starFree default (by omega) hmem

/-- Over a unary alphabet, `ℒ_{(∪, ·, ᶜ)} ⊂ ℒ_{(·, *, ∩)}` (in fact `FIN ∪ COFIN ⊂ ℒ_{(·, *)}`). -/
theorem unary_starFree_ssubset_concatStarInter [Unique α] :
    langClass α {Op.union, Op.concat, Op.compl} ⊂
      langClass α {Op.concat, Op.star, Op.inter} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
  · intro L hL
    rw [unary_starFree_eq_fin_union_cofin] at hL
    rcases hL with hfin | hcofin
    · rw [mem_finLangs_iff] at hfin
      exact mem_langClass_of_finite hfin
    · exact langClass_mono (by intro x hx; simp at hx ⊢; tauto)
        (cofinLangs_subset_concatStar hcofin)
  · have hmem : ({List.replicate 2 (default : α)}∗ : Language α) ∈
        langClass α {Op.concat, Op.star, Op.inter} :=
      mem_langClass_star (by simp) (singleton_mem_langClass _)
    rw [← hEq] at hmem
    exact pow_kstar_notMem_starFree default (by omega) hmem

/-- **Figure 2 (`main.tex:1225-1226`)**: over any finite alphabet with at least two symbols,
`ℒ_{(∪, ·, ᶜ)}` and `ℒ_{(·, *, ᶜ)}` are incomparable. -/
theorem starFree_incomparable_concatStarCompl [Finite α] [Nontrivial α] :
    (¬ langClass α {Op.union, Op.concat, Op.compl} ⊆
        langClass α {Op.concat, Op.star, Op.compl}) ∧
    (¬ langClass α {Op.concat, Op.star, Op.compl} ⊆
        langClass α {Op.union, Op.concat, Op.compl}) := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  constructor
  · intro hsub
    have hsf : (1 + sameEndLang α : Language α) ∈ langClass α {Op.union, Op.concat, Op.compl} := by
      rw [langClass_union_concat_compl_eq_starFree]
      exact Cslib.Language.IsStarFree.one.add sameEndLang_mem_starFree
    exact empty_union_sameEndLang_notMem_concatStarCompl (hsub hsf)
  · intro hsub
    have hmem : ({List.replicate 2 a}∗ : Language α) ∈
        langClass α {Op.concat, Op.star, Op.compl} :=
      mem_langClass_star (by simp) (singleton_mem_langClass _)
    exact pow_kstar_notMem_starFree a (by omega) (hsub hmem)

/-- **Figure 2 (`main.tex:1229-1230`) & Table 2 Row 1 (`{a} · ∅ᶜ`, `main.tex:1051-1054`)**:
over any nonempty alphabet, `ℒ_{(∪, ·, ᶜ)}` and `ℒ_{(∪, *, ∩)}` are incomparable. -/
theorem starFree_incomparable_unionStarInter [Nonempty α] :
    (¬ langClass α {Op.union, Op.concat, Op.compl} ⊆
        langClass α {Op.union, Op.star, Op.inter}) ∧
    (¬ langClass α {Op.union, Op.star, Op.inter} ⊆
        langClass α {Op.union, Op.concat, Op.compl}) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  constructor
  · intro hsub
    have hsf : ({[a]} * ⊤ : Language α) ∈ langClass α {Op.union, Op.concat, Op.compl} :=
      mem_langClass_concat (by simp) (singleton_mem_langClass [a]) (top_mem_langClass (by simp))
    have hinf : ¬ Set.Finite (({[a]} * ⊤ : Language α) : Set (List α)) := by
      intro hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 1) a) := by
        intro m n h; have := congrArg List.length h; simp only [List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩
      dsimp only
      change [a] ++ List.replicate n a ∈ ({[a]} * ⊤ : Language α)
      exact Language.append_mem_mul rfl (mem_lang_top _)
    have hnil := nil_mem_of_infinite_mem_unionStarInter (hsub hsf) hinf
    obtain ⟨u, hu, _, _, huv⟩ := Language.mem_mul.mp hnil
    have hu' : u = [a] := hu
    rw [hu'] at huv
    simp at huv
  · intro hsub
    have hmem : ({List.replicate 2 a}∗ : Language α) ∈
        langClass α {Op.union, Op.star, Op.inter} :=
      mem_langClass_star (by simp) (singleton_mem_langClass _)
    exact pow_kstar_notMem_starFree a (by omega) (hsub hmem)

/-- **Figure 2 (`main.tex:1227-1228`, right-to-left direction)**: over any nonempty alphabet,
`ℒ_{(·, *, ∩)} ⊈ ℒ_{(∪, ·, ᶜ)}`, witnessed by `{aa}*`. -/
theorem concatStarInter_not_subset_starFree [Nonempty α] :
    ¬ langClass α {Op.concat, Op.star, Op.inter} ⊆
      langClass α {Op.union, Op.concat, Op.compl} := by
  obtain ⟨a⟩ := ‹Nonempty α›
  intro hsub
  have hmem : ({List.replicate 2 a}∗ : Language α) ∈
      langClass α {Op.concat, Op.star, Op.inter} :=
    mem_langClass_star (by simp) (singleton_mem_langClass _)
  exact pow_kstar_notMem_starFree a (by omega) (hsub hmem)

/-- **Table 2 Rows 2 & 4**: over any nonempty alphabet, `ℒ_{(·, *, ∩)}` and `ℒ_{(∪, *, ∩)}` are
incomparable. -/
theorem concatStarInter_incomparable_unionStarInter [Nonempty α] :
    (¬ langClass α {Op.concat, Op.star, Op.inter} ⊆
        langClass α {Op.union, Op.star, Op.inter}) ∧
    (¬ langClass α {Op.union, Op.star, Op.inter} ⊆
        langClass α {Op.concat, Op.star, Op.inter}) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  constructor
  · intro hsub
    have hmem : ({[a]} * {[a]}∗ : Language α) ∈ langClass α {Op.concat, Op.star, Op.inter} :=
      mem_langClass_concat (by simp) (singleton_mem_langClass [a])
        (mem_langClass_star (by simp) (singleton_mem_langClass [a]))
    have hinf : ¬ Set.Finite (({[a]} * {[a]}∗ : Language α) : Set (List α)) := by
      intro hfin
      have hinj : Function.Injective (fun n : ℕ => List.replicate (n + 1) a) := by
        intro m n h; have := congrArg List.length h; simp only [List.length_replicate] at this
        omega
      refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩
      dsimp only
      change [a] ++ List.replicate n a ∈ ({[a]} * {[a]}∗ : Language α)
      refine Language.append_mem_mul rfl ?_
      rw [show n = 1 * n by omega, replicate_mul_eq_flatten_replicate]
      exact flatten_replicate_mem_kstar rfl n
    have hnil := nil_mem_of_infinite_mem_unionStarInter (hsub hmem) hinf
    obtain ⟨u, hu, _, _, huv⟩ := Language.mem_mul.mp hnil
    have hu' : u = [a] := hu
    rw [hu'] at huv
    simp at huv
  · intro hsub
    let L : Language α := { w : List α | w = [a] ∨ ∃ n : ℕ, w = List.replicate (5 * n) a }
    have hEq : L = {[a]} + {List.replicate 5 a}∗ := by
      ext w
      change (w = [a] ∨ ∃ n, w = List.replicate (5 * n) a) ↔
        w ∈ ({[a]} : Language α) ∨ w ∈ ({List.replicate 5 a}∗ : Language α)
      refine or_congr_right ?_
      constructor
      · rintro ⟨n, rfl⟩
        rw [replicate_mul_eq_flatten_replicate]
        exact flatten_replicate_mem_kstar rfl n
      · intro hw
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
        refine ⟨S.length, ?_⟩
        clear hw
        induction S with
        | nil => simp
        | cons y ys ih =>
          have hy' : y = List.replicate 5 a := hS y (List.mem_cons_self ..)
          rw [List.flatten_cons, hy', ih fun z hz => hS z (List.mem_cons_of_mem y hz),
            ← List.replicate_add, List.length_cons]
          congr 1; ring
    have hmem : L ∈ langClass α {Op.union, Op.star, Op.inter} := by
      rw [hEq]
      exact mem_langClass_union (by simp) (singleton_mem_langClass [a])
        (mem_langClass_star (by simp) (singleton_mem_langClass _))
    exact singleton_a_union_mult_notMem_concatStarInter a (x := 5) (by omega) (hsub hmem)

/-! ### Table 2 Row 1 Discrepancy and Open Problem (`ℒ_{(·, *, ∩)}` vs `ℒ_{(·, *, ᶜ)}`) -/

private theorem top_mem_concatStar [Finite α] :
    (⊤ : Language α) ∈ langClass α {Op.concat, Op.star} := by
  classical
  cases nonempty_fintype α
  let S₁ : Language α := { w : List α | ∃ c : α, w = [c] }
  have hS₁_fin : Set.Finite (S₁ : Set (List α)) := by
    have hsub : Set.Subset (S₁ : Set (List α)) ((fun c : α => [c]) '' Set.univ) := by
      rintro _ ⟨c, rfl⟩; exact ⟨c, trivial, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  have htop : (⊤ : Language α) = S₁∗ := by
    ext w
    simp only [mem_lang_top, true_iff]
    induction w with
    | nil => exact Language.nil_mem_kstar _
    | cons c cs ih =>
      exact (kstar_eq_self_iff.mp (kstar_idem S₁)).2 [c] (mem_kstar_of_mem ⟨c, rfl⟩) cs ih
  rw [htop]
  exact mem_langClass_star (by simp) (mem_langClass_of_finite hS₁_fin)

private theorem prod_sameEnd_mem_bounds {S : α → Language α}
    (hS_end : ∀ c w, w ∈ S c → w ≠ [] → 2 ≤ w.length ∧ w.head? = some c ∧ w.getLast? = some c) :
    ∀ (xs : List α) (w : List α), w ∈ (xs.map S).prod → w ≠ [] →
      2 ≤ w.length ∧ ∃ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
        i ≤ j ∧ w.head? = some xs[i] ∧ w.getLast? = some xs[j] := by
  intro xs
  induction xs with
  | nil =>
    intro w hw hne
    simp only [List.map_nil, List.prod_nil, Language.mem_one] at hw
    exact absurd hw hne
  | cons x xs ih =>
    intro w hw hne
    simp only [List.map_cons, List.prod_cons] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    by_cases hu0 : u = []
    · subst hu0
      rw [List.nil_append] at hne ⊢
      obtain ⟨hlen, i, j, hi, hj, hij, hhd, htl⟩ := ih v hv hne
      exact ⟨hlen, i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
        Nat.succ_le_succ hij, hhd, htl⟩
    · by_cases hv0 : v = []
      · subst hv0
        rw [List.append_nil]
        obtain ⟨hlen, hhd, htl⟩ := hS_end x u hu hu0
        exact ⟨hlen, 0, 0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, le_refl 0, hhd, htl⟩
      · obtain ⟨hlen_u, hhd_u, _⟩ := hS_end x u hu hu0
        obtain ⟨_, _, j, _, hj, _, _, htl_v⟩ := ih v hv hv0
        refine ⟨by rw [List.length_append]; omega, 0, j + 1, Nat.zero_lt_succ _,
          Nat.succ_lt_succ hj, Nat.zero_le _, ?_, ?_⟩
        · cases u with
          | nil => exact absurd rfl hu0
          | cons _ _ => exact hhd_u
        · rw [List.getLast?_append_of_ne_nil _ hv0]
          exact htl_v

private theorem mem_prod_of_mem_list {S : α → Language α} (hS_nil : ∀ c, [] ∈ S c) :
    ∀ (xs : List α) {c : α} {w : List α}, c ∈ xs → w ∈ S c → w ∈ (xs.map S).prod := by
  intro xs
  induction xs with
  | nil => intro _ _ hc; exact absurd hc List.not_mem_nil
  | cons x xs ih =>
    intro c w hc hw
    simp only [List.map_cons, List.prod_cons]
    have hnil_prod : ∀ ys : List α, [] ∈ (ys.map S).prod := by
      intro ys
      induction ys with
      | nil => exact rfl
      | cons y ys' ihy =>
        simp only [List.map_cons, List.prod_cons]
        exact Language.mem_mul.mpr ⟨[], hS_nil y, [], ihy, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact Language.mem_mul.mpr ⟨w, hw, [], hnil_prod xs, List.append_nil w⟩
    · exact Language.mem_mul.mpr ⟨[], hS_nil x, w, ih hmem hw, List.nil_append w⟩

/-- **Table 2 Row 1 discrepancy (`main.tex:1038-1047`)**: over any finite alphabet `α`, the
witness language `L = 1 + sameEndLang α` (for `Bool`, `{λ} ∪ a {a, b}* a ∪ b {a, b}* b`) actually
belongs to `ℒ_{(·, *, ∩)}`. -/
theorem empty_union_sameEndLang_mem_concatStarInter [Finite α] :
    (1 + sameEndLang α : Language α) ∈ langClass α {Op.concat, Op.star, Op.inter} := by
  classical
  cases nonempty_fintype α
  let S : α → Language α := fun c => ({[c]} * ⊤ * {[c]})∗
  have hS_mem : ∀ c, S c ∈ langClass α {Op.concat, Op.star, Op.inter} := fun c =>
    mem_langClass_star (by simp)
      (mem_langClass_concat (by simp)
        (mem_langClass_concat (by simp) (singleton_mem_langClass [c])
          (langClass_mono (by intro x hx; simp at hx ⊢; tauto) top_mem_concatStar))
        (singleton_mem_langClass [c]))
  have hS_nil : ∀ c, [] ∈ S c := fun c => Language.nil_mem_kstar _
  have hS_end : ∀ c w, w ∈ S c → w ≠ [] →
      2 ≤ w.length ∧ w.head? = some c ∧ w.getLast? = some c := by
    intro c w hw hne
    obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hw
    clear hw
    induction T with
    | nil => exact absurd rfl hne
    | cons y ys ih =>
      obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp (hT y (List.mem_cons_self ..))
      obtain ⟨a1, ha1, mid, _, rfl⟩ := Language.mem_mul.mp hp
      have ha1' : a1 = [c] := ha1
      have hq' : q = [c] := hq
      rw [ha1', hq']
      rw [List.flatten_cons]
      have hhd : ((([c] ++ mid) ++ [c]) ++ ys.flatten).head? = some c := rfl
      by_cases hys0 : ys.flatten = []
      · rw [hys0, List.append_nil]
        refine ⟨by simp, rfl, ?_⟩
        rw [List.cons_append, List.nil_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]
        rfl
      · obtain ⟨_, _, htl_ys⟩ := ih (fun z hz => hT z (List.mem_cons_of_mem _ hz)) hys0
        refine ⟨by simp; omega, hhd, ?_⟩
        rw [List.getLast?_append_of_ne_nil _ hys0]
        exact htl_ys
  have hprod_mem : ∀ xs : List α, (xs.map S).prod ∈ langClass α {Op.concat, Op.star, Op.inter} := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact one_mem_langClass
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mem_langClass_concat (by simp) (hS_mem x) ih
  let xs : List α := Finset.univ.toList
  have hxs_nodup : xs.Nodup := Finset.nodup_toList Finset.univ
  have hxs_mem : ∀ c : α, c ∈ xs := fun c => Finset.mem_toList.mpr (Finset.mem_univ c)
  have hEq : (1 + sameEndLang α : Language α) = (xs.map S).prod ⊓ (xs.reverse.map S).prod := by
    ext w
    change w ∈ (1 + sameEndLang α : Language α) ↔
      w ∈ (xs.map S).prod ∧ w ∈ (xs.reverse.map S).prod
    constructor
    · rintro (h1 | hse)
      · have hw0 : w = [] := h1
        subst hw0
        have hnil_p : ∀ ys : List α, [] ∈ (ys.map S).prod := by
          intro ys
          induction ys with
          | nil => exact rfl
          | cons y ys' ihy =>
            simp only [List.map_cons, List.prod_cons]
            exact Language.mem_mul.mpr ⟨[], hS_nil y, [], ihy, rfl⟩
        exact ⟨hnil_p xs, hnil_p xs.reverse⟩
      · obtain ⟨c, u, rfl⟩ := mem_sameEndLang.mp hse
        have hcS : c :: (u ++ [c]) ∈ S c := by
          refine mem_kstar_of_mem ?_
          change ([c] ++ u) ++ [c] ∈ {[c]} * ⊤ * {[c]}
          exact Language.append_mem_mul (Language.append_mem_mul rfl (mem_lang_top u)) rfl
        exact ⟨mem_prod_of_mem_list hS_nil xs (hxs_mem c) hcS,
          mem_prod_of_mem_list hS_nil xs.reverse (List.mem_reverse.mpr (hxs_mem c)) hcS⟩
    · rintro ⟨hw1, hw2⟩
      by_cases hw0 : w = []
      · exact Or.inl hw0
      · right
        obtain ⟨hlen, i₁, j₁, hi₁, hj₁, hij₁, hhd₁, htl₁⟩ :=
          prod_sameEnd_mem_bounds hS_end xs w hw1 hw0
        obtain ⟨_, i₂, j₂, hi₂, hj₂, hij₂, hhd₂, htl₂⟩ :=
          prod_sameEnd_mem_bounds hS_end xs.reverse w hw2 hw0
        have hxi : xs.reverse[i₂]'hi₂ = xs[i₁]'hi₁ := Option.some.inj (hhd₂.symm.trans hhd₁)
        have hxj : xs.reverse[j₂]'hj₂ = xs[j₁]'hj₁ := Option.some.inj (htl₂.symm.trans htl₁)
        rw [List.getElem_reverse] at hxi hxj
        have hi_eq : xs.length - 1 - i₂ = i₁ :=
          (List.Nodup.getElem_inj_iff hxs_nodup).mp hxi
        have hj_eq : xs.length - 1 - j₂ = j₁ :=
          (List.Nodup.getElem_inj_iff hxs_nodup).mp hxj
        have hlen_rev : xs.reverse.length = xs.length := List.length_reverse
        have hi1_eq_j1 : i₁ = j₁ := by omega
        let c := xs[i₁]'hi₁
        have hhd_c : w.head? = some c := hhd₁
        have htl_c : w.getLast? = some c := by
          simp only [c, hi1_eq_j1]
          exact htl₁
        cases w with
        | nil => exact absurd rfl hw0
        | cons x t =>
          simp only [List.head?_cons, Option.some.injEq] at hhd_c
          subst hhd_c
          cases t with
          | nil => simp at hlen
          | cons y ys =>
            have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
            have hlast : (y :: ys).getLast hne = c := by
              have h1 : (c :: y :: ys).getLast? = (y :: ys).getLast? := by simp
              rw [h1, List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at htl_c
              exact htl_c
            refine mem_sameEndLang.mpr ⟨c, (y :: ys).dropLast, ?_⟩
            congr 1
            have := List.dropLast_append_getLast hne
            rw [hlast] at this
            exact this.symm
  rw [hEq]
  exact mem_langClass_inter (by simp) (hprod_mem xs) (hprod_mem xs.reverse)

/-- Over any finite nonempty alphabet `α`, the language `{ w | w.length = 1 ∨ 2 ∣ w.length }`
belongs to `ℒ_{(·, *, ᶜ)}` (as `(Σ³ · (Σ²)∗)ᶜ`) and does not belong to `ℒ_{(·, *, ∩)}`. -/
theorem len_one_or_even_mem_concatStarCompl_notMem_concatStarInter [Finite α] [Nonempty α] :
    let L : Language α := { w : List α | w.length = 1 ∨ 2 ∣ w.length }
    L ∈ langClass α {Op.concat, Op.star, Op.compl} ∧
      L ∉ langClass α {Op.concat, Op.star, Op.inter} := by
  classical
  cases nonempty_fintype α
  intro L
  let S₂ : Language α := { w : List α | w.length = 2 }
  let S₃ : Language α := { w : List α | w.length = 3 }
  have hS₂_fin : Set.Finite (S₂ : Set (List α)) := by
    have hsub : Set.Subset (S₂ : Set (List α))
        ((fun p : α × α => [p.1, p.2]) '' Set.univ) := by
      intro w hw
      match w with
      | [x, y] => exact ⟨(x, y), trivial, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp [S₂] at hw
    exact (Set.finite_univ.image _).subset hsub
  have hS₃_fin : Set.Finite (S₃ : Set (List α)) := by
    have hsub : Set.Subset (S₃ : Set (List α))
        ((fun p : α × α × α => [p.1, p.2.1, p.2.2]) '' Set.univ) := by
      intro w hw
      match w with
      | [x, y, z] => exact ⟨(x, y, z), trivial, rfl⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [S₃] at hw
    exact (Set.finite_univ.image _).subset hsub
  have hEq : L = (S₃ * S₂∗)ᶜ := by
    ext w
    rw [mem_lang_compl]
    change (w.length = 1 ∨ 2 ∣ w.length) ↔ w ∉ S₃ * S₂∗
    constructor
    · intro hw hmul
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hmul
      have hu3 : u.length = 3 := hu
      have hv2 : 2 ∣ v.length := by
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hv
        clear hv hw hmul
        induction S with
        | nil => exact dvd_zero 2
        | cons y ys ih =>
          have hy2 : y.length = 2 := hS y (List.mem_cons_self ..)
          rw [List.flatten_cons, List.length_append, hy2]
          exact dvd_add (dvd_refl 2) (ih fun z hz => hS z (List.mem_cons_of_mem y hz))
      rw [List.length_append, hu3] at hw
      obtain ⟨k, hk⟩ := hv2
      omega
    · intro hnot
      by_contra hbad
      push Not at hbad
      have hge3 : 3 ≤ w.length := by omega
      have hodd : w.length % 2 = 1 := by omega
      apply hnot
      have hsplit : w = w.take 3 ++ w.drop 3 := (List.take_append_drop 3 w).symm
      rw [hsplit]
      refine Language.append_mem_mul (by change (w.take 3).length = 3; simp; omega) ?_
      have hdrop_even : Even (w.drop 3).length := by
        rw [List.length_drop]
        exact ⟨(w.length - 3) / 2, by omega⟩
      have hpair : ∀ t : List α, Even t.length → t ∈ S₂∗ := by
        intro t
        induction hn : t.length using Nat.strong_induction_on generalizing t with
        | _ n ih =>
          intro hev
          cases t with
          | nil => exact Language.nil_mem_kstar _
          | cons x xs =>
            cases xs with
            | nil =>
              obtain ⟨r, hr⟩ := hev
              simp only [List.length_cons, List.length_nil] at hn
              omega
            | cons y ys =>
              have hys_ev : Even ys.length := by
                obtain ⟨r, hr⟩ := hev
                simp only [List.length_cons] at hn
                exact ⟨r - 1, by omega⟩
              have hys_mem : ys ∈ S₂∗ := ih ys.length (by simp at hn; omega) ys rfl hys_ev
              have hxy : [x, y] ∈ S₂∗ := mem_kstar_of_mem rfl
              exact (kstar_eq_self_iff.mp (kstar_idem S₂)).2 [x, y] hxy ys hys_mem
      exact hpair (w.drop 3) hdrop_even
  have hmem : L ∈ langClass α {Op.concat, Op.star, Op.compl} := by
    rw [hEq]
    exact mem_langClass_compl (by simp)
      (mem_langClass_concat (by simp) (mem_langClass_of_finite hS₃_fin)
        (mem_langClass_star (by simp) (mem_langClass_of_finite hS₂_fin)))
  have hnot : L ∉ langClass α {Op.concat, Op.star, Op.inter} := by
    intro hcsi
    obtain ⟨a⟩ := ‹Nonempty α›
    let f : Unit → α := fun _ => a
    have hpb : pullback f L ∈ langClass Unit {Op.concat, Op.star, Op.inter} :=
      pullback_mem_langClass (fun _ _ _ => rfl) hcsi
    have hpb_eq : pullback f L =
        ({ w : List Unit | w.length = 1 ∨ 2 ∣ w.length } : Language Unit) := by
      ext w
      rw [mem_pullback]
      change (List.map f w).length = 1 ∨ 2 ∣ (List.map f w).length ↔ w.length = 1 ∨ 2 ∣ w.length
      simp only [List.length_map]
    rw [hpb_eq] at hpb
    exact singleton_a_union_mult_notMem_concatStarInter_unary (by omega) hpb
  exact ⟨hmem, hnot⟩

/-- **Resolution of the paper's open problem (`main.tex:908-909, 1323-1331`)**: over any finite
alphabet with at least two symbols, `ℒ_{(·, *, ∩)}` and `ℒ_{(·, *, ᶜ)}` are incomparable. -/
theorem concatStarInter_incomparable_concatStarCompl [Finite α] [Nontrivial α] :
    (¬ langClass α {Op.concat, Op.star, Op.inter} ⊆
        langClass α {Op.concat, Op.star, Op.compl}) ∧
    (¬ langClass α {Op.concat, Op.star, Op.compl} ⊆
        langClass α {Op.concat, Op.star, Op.inter}) := by
  have h2 := len_one_or_even_mem_concatStarCompl_notMem_concatStarInter (α := α)
  exact ⟨fun hsub => empty_union_sameEndLang_notMem_concatStarCompl
      (hsub empty_union_sameEndLang_mem_concatStarInter),
    fun hsub => h2.2 (hsub h2.1)⟩

/-! ### Remaining Table 2 witness audits (`main.tex:1072-1131`) -/

/-- **Table 2 Rows 2 & 3 discrepancy (`main.tex:1072-1077, 1087-1092`)**: `{(aa)^n | n ≥ 0}`
belongs to `ℒ_{(·, *, ᶜ)}`; it separates `ℒ_{(∪, *, ∩)}` and `ℒ_{(∪, *, ᶜ)}` from `ℒ_{(∪, ·, ᶜ)}`,
not from `ℒ_{(·, *, ᶜ)}`. -/
theorem even_a_mem_concatStarCompl (a : α) :
    ({[a, a]}∗ : Language α) ∈ langClass α {Op.concat, Op.star, Op.compl} :=
  mem_langClass_star (by simp) (singleton_mem_langClass [a, a])

/-- **Table 2 Rows 2 & 3 discrepancy (`main.tex:1081-1084, 1096-1099`)**: over a unary alphabet,
`{a} ∪ {a^(5n) | n ≥ 0}` belongs to `ℒ_{(·, *, ᶜ)}` (by Werner's theorem); it separates
`ℒ_{(∪, *, ∩)}` and `ℒ_{(∪, *, ᶜ)}` from `ℒ_{(·, *, ∩)}` (Theorem 10), not from `ℒ_{(·, *, ᶜ)}`. -/
theorem unary_a_union_mult5_mem_concatStarCompl [Unique α] :
    ({ w : List α | w.length = 1 ∨ 5 ∣ w.length } : Language α) ∈
      langClass α {Op.concat, Op.star, Op.compl} := by
  let L : Language α := { w : List α | w.length = 1 ∨ 5 ∣ w.length }
  have hEq : L = {[default]} + {List.replicate 5 default}∗ := by
    ext w
    change (w.length = 1 ∨ 5 ∣ w.length) ↔ w ∈ ({[default]} : Language α) ∨
      w ∈ ({List.replicate 5 default}∗ : Language α)
    constructor
    · rintro (h1 | ⟨k, hk⟩)
      · left; rw [unary_eq_replicate w, h1]; rfl
      · right; rw [unary_eq_replicate w, hk, replicate_mul_eq_flatten_replicate]
        exact flatten_replicate_mem_kstar rfl k
    · rintro (h1 | hk)
      · left; have h1' : w = [default] := h1; rw [h1']; rfl
      · right
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hk
        clear hk
        induction S with
        | nil => simp
        | cons y ys ih =>
          have hy' : y = List.replicate 5 default := hS y (List.mem_cons_self ..)
          rw [List.flatten_cons, List.length_append, hy', List.length_replicate]
          exact dvd_add (dvd_refl 5) (ih fun z hz => hS z (List.mem_cons_of_mem y hz))
  have hreg : L.IsRegular := by
    rw [hEq]
    exact mem_langClass_isRegular
      (mem_langClass_union (Φ := {Op.union, Op.star}) (by simp) (singleton_mem_langClass [default])
        (mem_langClass_star (by simp) (singleton_mem_langClass _)))
  exact unary_isRegular_mem_concatStarCompl hreg

/-- **Table 2 Rows 4 & 5 discrepancy (`main.tex:1103-1108, 1119-1124`)**: over any finite alphabet,
`{a^m b^n | m, n ≥ 0} = {[a]}∗ * {[b]}∗` actually belongs to `ℒ_{(∪, ·, ᶜ)}` (star-free). -/
theorem aStar_mul_bStar_mem_starFree [Finite α] (a b : α) :
    ({[a]}∗ * {[b]}∗ : Language α) ∈ langClass α {Op.union, Op.concat, Op.compl} :=
  mem_langClass_concat (by simp)
    (langClass_mono (by intro x hx; simp at hx ⊢; tauto) (singleton_char_kstar_mem_concatCompl a))
    (langClass_mono (by intro x hx; simp at hx ⊢; tauto) (singleton_char_kstar_mem_concatCompl b))

/-- **Table 2 Rows 4 & 5 (`{a b^n | n ≥ 0} ∉ ℒ_{(∪, *, ∩)}`, `main.tex:1112-1115, 1128-1131`)**:
for any `a, b : α`, `{[a]} * {[b]}∗` does not belong to `ℒ_{(∪, *, ∩)}`. -/
theorem a_bStar_notMem_unionStarInter (a b : α) :
    ({[a]} * {[b]}∗ : Language α) ∉ langClass α {Op.union, Op.star, Op.inter} := by
  intro hmem
  have hinf : ¬ Set.Finite (({[a]} * {[b]}∗ : Language α) : Set (List α)) := by
    intro hfin
    have hinj : Function.Injective (fun n : ℕ => a :: List.replicate n b) := by
      intro m n h; have := congrArg List.length h; simp only [List.length_cons,
        List.length_replicate] at this; omega
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    dsimp only
    change [a] ++ List.replicate n b ∈ ({[a]} * {[b]}∗ : Language α)
    refine Language.append_mem_mul rfl ?_
    rw [show n = 1 * n by omega, replicate_mul_eq_flatten_replicate]
    exact flatten_replicate_mem_kstar rfl n
  have hnil := nil_mem_of_infinite_mem_unionStarInter hmem hinf
  obtain ⟨u, hu, _, _, huv⟩ := Language.mem_mul.mp hnil
  have hu' : u = [a] := hu
  rw [hu'] at huv
  simp at huv

/-! ### Table 2 Rows 4 & 5 Discrepancy: `{a b^n | n ≥ 0} ∈ ℒ_{(∪, *, ᶜ)}` -/

private theorem split_at_first_false : ∀ (L : List Bool), false ∈ L →
    ∃ (j : ℕ) (rest : List Bool), L = List.replicate j true ++ (false :: rest) := by
  intro L
  induction L with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons x xs ih =>
    intro h
    cases x with
    | false => exact ⟨0, xs, rfl⟩
    | true =>
      have hxs : false ∈ xs := by
        rcases List.mem_cons.mp h with h' | h'
        · simp at h'
        · exact h'
      obtain ⟨j, rest, rfl⟩ := ih hxs
      exact ⟨j + 1, rest, rfl⟩

private theorem block_submonoid_compl_pattern {X Y : List α} {F : Language α}
    (hF : F∗ = F)
    (hY : Y ∈ F)
    (hYX : Y ++ X ∈ F)
    (hXX : X ++ X ∈ F)
    (hXXX : X ++ X ++ X ∈ F)
    (hXYX : ∀ j : ℕ, X ++ (List.replicate (j + 1) Y).flatten ++ X ∈ F)
    (hXYXX : ∀ j : ℕ, X ++ (List.replicate (j + 1) Y).flatten ++ X ++ X ∈ F) :
    ∀ (S : List Bool), (¬ ∃ k : ℕ, S = false :: List.replicate k true) →
      (S.map fun b => bif b then Y else X).flatten ∈ F := by
  have hmul : ∀ u v, u ∈ F → v ∈ F → u ++ v ∈ F :=
    fun u v hu hv => (kstar_eq_self_iff.mp hF).2 u hu v hv
  have hYpow : ∀ k : ℕ, (List.replicate k Y).flatten ∈ F := by
    intro k
    rw [← hF]
    exact flatten_replicate_mem_kstar hY k
  have hmap_rep : ∀ k : ℕ,
      ((List.replicate k true).map fun b => bif b then Y else X).flatten =
        (List.replicate k Y).flatten := by
    intro k; rw [List.map_replicate]; rfl
  intro S
  induction hn : S.length using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hnot
    cases S with
    | nil => exact (kstar_eq_self_iff.mp hF).1
    | cons b bs =>
      cases b with
      | true =>
        by_cases hbs : ∃ k : ℕ, bs = false :: List.replicate k true
        · obtain ⟨k, rfl⟩ := hbs
          simp only [List.map_cons, List.flatten_cons, hmap_rep, Bool.cond_true, Bool.cond_false,
            ← List.append_assoc]
          exact hmul _ _ hYX (hYpow k)
        · simp only [List.map_cons, List.flatten_cons, Bool.cond_true]
          exact hmul _ _ hY (ih bs.length (by simp at hn; omega) bs rfl hbs)
      | false =>
        have hfalse_bs : false ∈ bs := by
          by_contra hno
          apply hnot
          refine ⟨bs.length, ?_⟩
          congr 1
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_replicate]
          cases hget : bs[i] with
          | true => rfl
          | false => exact absurd (hget ▸ List.getElem_mem hi) hno
        cases bs with
        | nil => exact absurd hfalse_bs List.not_mem_nil
        | cons b₂ rest =>
          cases b₂ with
          | false =>
            by_cases hr : ∃ k : ℕ, rest = false :: List.replicate k true
            · obtain ⟨k, rfl⟩ := hr
              simp only [List.map_cons, List.flatten_cons, hmap_rep, Bool.cond_false,
                ← List.append_assoc]
              exact hmul _ _ hXXX (hYpow k)
            · simp only [List.map_cons, List.flatten_cons, Bool.cond_false, ← List.append_assoc]
              exact hmul _ _ hXX (ih rest.length (by simp at hn; omega) rest rfl hr)
          | true =>
            have hfalse_rest : false ∈ rest := by
              rcases List.mem_cons.mp hfalse_bs with h' | h'
              · simp at h'
              · exact h'
            obtain ⟨j, rest', rfl⟩ := split_at_first_false rest hfalse_rest
            by_cases hr' : ∃ k : ℕ, rest' = false :: List.replicate k true
            · obtain ⟨k, rfl⟩ := hr'
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                hmap_rep, Bool.cond_false, Bool.cond_true]
              have hreassoc : X ++ (Y ++ ((List.replicate j Y).flatten ++
                  (X ++ (X ++ (List.replicate k Y).flatten)))) =
                  (X ++ (List.replicate (j + 1) Y).flatten ++ X ++ X) ++
                    (List.replicate k Y).flatten := by
                rw [List.replicate_succ, List.flatten_cons]
                simp [List.append_assoc]
              rw [hreassoc]
              exact hmul _ _ (hXYXX j) (hYpow k)
            · have hlt : rest'.length < n := by
                simp only [List.length_cons, List.length_append, List.length_replicate] at hn
                omega
              simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
                hmap_rep, Bool.cond_false, Bool.cond_true]
              have hreassoc : X ++ (Y ++ ((List.replicate j Y).flatten ++
                  (X ++ (rest'.map fun b => bif b then Y else X).flatten))) =
                  (X ++ (List.replicate (j + 1) Y).flatten ++ X) ++
                    (rest'.map fun b => bif b then Y else X).flatten := by
                rw [List.replicate_succ, List.flatten_cons]
                simp [List.append_assoc]
              rw [hreassoc]
              exact hmul _ _ (hXYX j) (ih rest'.length hlt rest' rfl hr')

private theorem kstar_two_blocks_eq_map {X Y : List α} {w : List α}
    (hw : w ∈ ({X} + {Y} : Language α)∗) :
    ∃ S : List Bool, w = (S.map fun b => bif b then Y else X).flatten := by
  obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hw
  clear hw
  induction T with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨S, hS⟩ := ih fun z hz => hT z (List.mem_cons_of_mem y hz)
    rcases hT y (List.mem_cons_self ..) with hy | hy
    · have hy' : y = X := hy
      exact ⟨false :: S, by simp [hy', hS]⟩
    · have hy' : y = Y := hy
      exact ⟨true :: S, by simp [hy', hS]⟩

/-- **Table 2 Rows 4 & 5 discrepancy (`main.tex:1112-1115, 1128-1131`)**: over any alphabet with
`a ≠ b`, the language `{a b^n | n ≥ 0} = {[a]} * {[b]}∗` actually belongs to `ℒ_{(∪, *, ᶜ)}`, via
splitting on the parity of `n`. -/
theorem a_bStar_mem_unionStarCompl {a b : α} (hab : a ≠ b) :
    ({[a]} * {[b]}∗ : Language α) ∈ langClass α {Op.union, Op.star, Op.compl} := by
  classical
  -- Even half: `{a b^(2k)} = {a, bb}* \ {bb, bba, aa, aaa, ab, ba, baa}*`.
  let G₀ : Language α := {[a]} + {[b, b]}
  let F₀ : Language α :=
    { w : List α | w = [b, b] ∨ w = [b, b, a] ∨ w = [a, a] ∨ w = [a, a, a] ∨
      w = [a, b] ∨ w = [b, a] ∨ w = [b, a, a] }
  have hG₀_fin : Set.Finite (G₀ : Set (List α)) :=
    (Set.finite_singleton [a]).union (Set.finite_singleton [b, b])
  have hF₀_fin : Set.Finite (F₀ : Set (List α)) := by
    have hsub : Set.Subset (F₀ : Set (List α))
        ({[b, b], [b, b, a], [a, a], [a, a, a], [a, b], [b, a], [b, a, a]} : Set (List α)) := by
      rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    exact (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
      _).subset hsub
  have hE₀_eq : G₀∗ ⊓ (F₀∗)ᶜ =
      ({ w : List α | ∃ k : ℕ, w = a :: List.replicate (2 * k) b } : Language α) := by
    ext w
    change (w ∈ G₀∗ ∧ w ∉ F₀∗) ↔ ∃ k : ℕ, w = a :: List.replicate (2 * k) b
    constructor
    · rintro ⟨hwG, hwF⟩
      obtain ⟨S, rfl⟩ := kstar_two_blocks_eq_map hwG
      by_contra hno
      apply hwF
      refine block_submonoid_compl_pattern (X := [a]) (Y := [b, b]) (kstar_idem F₀)
        (mem_kstar_of_mem (Or.inl rfl))
        (mem_kstar_of_mem (Or.inr (Or.inl rfl)))
        (mem_kstar_of_mem (Or.inr (Or.inr (Or.inl rfl))))
        (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (fun j => ?_) (fun j => ?_) S ?_
      · have hsplit : [a] ++ (List.replicate (j + 1) [b, b]).flatten ++ [a] =
            ([a, b] ++ (List.replicate j [b, b]).flatten) ++ [b, a] := by
          have h1 : (List.replicate (j + 1) [b, b]).flatten = List.replicate (2 * (j + 1)) b := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              (replicate_mul_eq_flatten_replicate b 2 (j + 1)).symm
          have h2 : (List.replicate j [b, b]).flatten = List.replicate (2 * j) b := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              (replicate_mul_eq_flatten_replicate b 2 j).symm
          rw [h1, h2]
          simp only [List.cons_append, List.nil_append]
          congr 1
          have hnum : 2 * (j + 1) = 1 + (2 * j + 1) := by omega
          rw [hnum, List.replicate_add, List.replicate_add]
          simp [List.append_assoc]
        rw [hsplit]
        exact (kstar_eq_self_iff.mp (kstar_idem F₀)).2 _
          ((kstar_eq_self_iff.mp (kstar_idem F₀)).2 _
            (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            _ (flatten_replicate_mem_kstar (Or.inl rfl) j))
          _ (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · have hsplit : [a] ++ (List.replicate (j + 1) [b, b]).flatten ++ [a] ++ [a] =
            ([a, b] ++ (List.replicate j [b, b]).flatten) ++ [b, a, a] := by
          have h1 : (List.replicate (j + 1) [b, b]).flatten = List.replicate (2 * (j + 1)) b := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              (replicate_mul_eq_flatten_replicate b 2 (j + 1)).symm
          have h2 : (List.replicate j [b, b]).flatten = List.replicate (2 * j) b := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              (replicate_mul_eq_flatten_replicate b 2 j).symm
          rw [h1, h2]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          congr 1
          have hnum : 2 * (j + 1) = 1 + (2 * j + 1) := by omega
          rw [hnum, List.replicate_add, List.replicate_add]
          simp [List.append_assoc]
        rw [hsplit]
        exact (kstar_eq_self_iff.mp (kstar_idem F₀)).2 _
          ((kstar_eq_self_iff.mp (kstar_idem F₀)).2 _
            (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            _ (flatten_replicate_mem_kstar (Or.inl rfl) j))
          _ (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · rintro ⟨k, rfl⟩
        apply hno
        refine ⟨k, ?_⟩
        simp only [List.map_cons, List.map_replicate, List.flatten_cons, Bool.cond_false,
          Bool.cond_true]
        have hrep : (List.replicate k [b, b]).flatten = List.replicate (2 * k) b := by
          simpa only [List.replicate_succ, List.replicate_zero] using
            (replicate_mul_eq_flatten_replicate b 2 k).symm
        rw [hrep]; rfl
    · rintro ⟨k, rfl⟩
      constructor
      · have hrep : List.replicate (2 * k) b = (List.replicate k [b, b]).flatten := by
          simpa only [List.replicate_succ, List.replicate_zero] using
            replicate_mul_eq_flatten_replicate b 2 k
        change [a] ++ List.replicate (2 * k) b ∈ G₀∗
        rw [hrep]
        exact (kstar_eq_self_iff.mp (kstar_idem G₀)).2 [a] (mem_kstar_of_mem (Or.inl rfl))
          _ (flatten_replicate_mem_kstar (Or.inr rfl) k)
      · intro hF
        obtain ⟨T, hT_eq, hT_mem⟩ := Language.mem_kstar.mp hF
        cases T with
        | nil => simp at hT_eq
        | cons u us =>
          rw [List.flatten_cons] at hT_eq
          have hcount_a : (a :: List.replicate (2 * k) b).count a = 1 := by
            rw [List.count_cons_self, List.count_eq_zero.mpr]
            intro ha; exact hab (List.eq_of_mem_replicate ha)
          rcases hT_mem u (List.mem_cons_self ..) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
          · have h2 : 2 ≤ (a :: List.replicate (2 * k) b).count a := by
              rw [hT_eq, List.count_append]; simp
            omega
          · have h3 : 3 ≤ (a :: List.replicate (2 * k) b).count a := by
              rw [hT_eq, List.count_append]; simp
            omega
          · -- `u = [a, b]`, so `us.flatten = List.replicate (2 * k - 1) b` (odd length, no `a`),
            -- impossible since every `a`-free generator of `F₀` has even length (`[b, b]`)!
            have hno_a : a ∉ us.flatten := by
              intro ha
              have h1 : 1 ≤ us.flatten.count a := List.count_pos_iff.mpr ha
              have hsum : (a :: List.replicate (2 * k) b).count a = 1 + us.flatten.count a := by
                rw [hT_eq, List.count_append]; simp [hab.symm]
              omega
            have hev_us : Even us.flatten.length := by
              have hus_mem : ∀ z ∈ us, z ∈ F₀ := fun z hz => hT_mem z (List.mem_cons_of_mem _ hz)
              clear hT_eq hT_mem hcount_a
              induction us with
              | nil => simp
              | cons z zs ih =>
                rw [List.flatten_cons, List.length_append]
                have hz_no_a : a ∉ z := fun ha => hno_a (List.mem_append_left _ ha)
                have hzs_no_a : a ∉ zs.flatten := fun ha => hno_a (List.mem_append_right _ ha)
                rcases hus_mem z (List.mem_cons_self ..) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact even_two.add (ih hzs_no_a fun t ht => hus_mem t (List.mem_cons_of_mem _ ht))
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
            have hlen := congrArg List.length hT_eq
            simp only [List.length_cons, List.length_replicate, List.length_append,
              List.length_nil] at hlen
            obtain ⟨r, hr⟩ := hev_us
            omega
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
  -- Odd half: `{a b^(2k+1)} = {ab, bb}* \ {bb, bbab, abab, ababab, a, bab, babab}*`.
  let G₁ : Language α := {[a, b]} + {[b, b]}
  let F₁ : Language α :=
    { w : List α | w = [b, b] ∨ w = [b, b, a, b] ∨ w = [a, b, a, b] ∨
      w = [a, b, a, b, a, b] ∨ w = [a] ∨ w = [b, a, b] ∨ w = [b, a, b, a, b] }
  have hG₁_fin : Set.Finite (G₁ : Set (List α)) :=
    (Set.finite_singleton [a, b]).union (Set.finite_singleton [b, b])
  have hF₁_fin : Set.Finite (F₁ : Set (List α)) := by
    have hsub : Set.Subset (F₁ : Set (List α))
        ({[b, b], [b, b, a, b], [a, b, a, b], [a, b, a, b, a, b], [a], [b, a, b],
          [b, a, b, a, b]} : Set (List α)) := by
      rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    exact (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
      _).subset hsub
  have hE₁_eq : G₁∗ ⊓ (F₁∗)ᶜ =
      ({ w : List α | ∃ k : ℕ, w = a :: List.replicate (2 * k + 1) b } : Language α) := by
    ext w
    change (w ∈ G₁∗ ∧ w ∉ F₁∗) ↔ ∃ k : ℕ, w = a :: List.replicate (2 * k + 1) b
    constructor
    · rintro ⟨hwG, hwF⟩
      obtain ⟨S, rfl⟩ := kstar_two_blocks_eq_map hwG
      by_contra hno
      apply hwF
      refine block_submonoid_compl_pattern (X := [a, b]) (Y := [b, b]) (kstar_idem F₁)
        (mem_kstar_of_mem (Or.inl rfl))
        (mem_kstar_of_mem (Or.inr (Or.inl rfl)))
        (mem_kstar_of_mem (Or.inr (Or.inr (Or.inl rfl))))
        (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (fun j => ?_) (fun j => ?_) S ?_
      · have hsplit : [a, b] ++ (List.replicate (j + 1) [b, b]).flatten ++ [a, b] =
            ([a] ++ (List.replicate (j + 1) [b, b]).flatten) ++ [b, a, b] := by
          have h1 : (List.replicate (j + 1) [b, b]).flatten = List.replicate (2 * (j + 1)) b := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              (replicate_mul_eq_flatten_replicate b 2 (j + 1)).symm
          rw [h1]
          simp only [List.cons_append, List.nil_append]
          congr 1
          have h2 : b :: (List.replicate (2 * (j + 1)) b ++ [a, b]) =
              (List.replicate 1 b ++ List.replicate (2 * (j + 1)) b) ++ [a, b] := by
            simp
          have h3 : List.replicate (2 * (j + 1)) b ++ [b, a, b] =
              (List.replicate (2 * (j + 1)) b ++ List.replicate 1 b) ++ [a, b] := by
            simp [List.append_assoc]
          rw [h2, h3, ← List.replicate_add, ← List.replicate_add]
          congr 2; omega
        rw [hsplit]
        exact (kstar_eq_self_iff.mp (kstar_idem F₁)).2 _
          ((kstar_eq_self_iff.mp (kstar_idem F₁)).2 _
            (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            _ (flatten_replicate_mem_kstar (Or.inl rfl) (j + 1)))
          _ (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · have hsplit : [a, b] ++ (List.replicate (j + 1) [b, b]).flatten ++ [a, b] ++ [a, b] =
            ([a] ++ (List.replicate (j + 1) [b, b]).flatten) ++ [b, a, b, a, b] := by
          have h1 : (List.replicate (j + 1) [b, b]).flatten = List.replicate (2 * (j + 1)) b := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              (replicate_mul_eq_flatten_replicate b 2 (j + 1)).symm
          rw [h1]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
          congr 1
          have h2 : b :: (List.replicate (2 * (j + 1)) b ++ [a, b, a, b]) =
              (List.replicate 1 b ++ List.replicate (2 * (j + 1)) b) ++ [a, b, a, b] := by
            simp
          have h3 : List.replicate (2 * (j + 1)) b ++ [b, a, b, a, b] =
              (List.replicate (2 * (j + 1)) b ++ List.replicate 1 b) ++ [a, b, a, b] := by
            simp [List.append_assoc]
          rw [h2, h3, ← List.replicate_add, ← List.replicate_add]
          congr 2; omega
        rw [hsplit]
        exact (kstar_eq_self_iff.mp (kstar_idem F₁)).2 _
          ((kstar_eq_self_iff.mp (kstar_idem F₁)).2 _
            (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            _ (flatten_replicate_mem_kstar (Or.inl rfl) (j + 1)))
          _ (mem_kstar_of_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · rintro ⟨k, rfl⟩
        apply hno
        refine ⟨k, ?_⟩
        simp only [List.map_cons, List.map_replicate, List.flatten_cons, Bool.cond_false,
          Bool.cond_true]
        have hrep : (List.replicate k [b, b]).flatten = List.replicate (2 * k) b := by
          simpa only [List.replicate_succ, List.replicate_zero] using
            (replicate_mul_eq_flatten_replicate b 2 k).symm
        rw [hrep, show 2 * k + 1 = 1 + 2 * k by omega, List.replicate_add]
        rfl
    · rintro ⟨k, rfl⟩
      constructor
      · have hrep : List.replicate (2 * k + 1) b = b :: (List.replicate k [b, b]).flatten := by
          rw [show 2 * k + 1 = 1 + 2 * k by omega, List.replicate_add]
          have h1 : List.replicate (2 * k) b = (List.replicate k [b, b]).flatten := by
            simpa only [List.replicate_succ, List.replicate_zero] using
              replicate_mul_eq_flatten_replicate b 2 k
          rw [h1]; rfl
        rw [hrep]
        change [a, b] ++ (List.replicate k [b, b]).flatten ∈ G₁∗
        exact (kstar_eq_self_iff.mp (kstar_idem G₁)).2 [a, b] (mem_kstar_of_mem (Or.inl rfl))
          _ (flatten_replicate_mem_kstar (Or.inr rfl) k)
      · intro hF
        obtain ⟨T, hT_eq, hT_mem⟩ := Language.mem_kstar.mp hF
        cases T with
        | nil => simp at hT_eq
        | cons u us =>
          rw [List.flatten_cons] at hT_eq
          have hcount_a : (a :: List.replicate (2 * k + 1) b).count a = 1 := by
            rw [List.count_cons_self, List.count_eq_zero.mpr]
            intro ha; exact hab (List.eq_of_mem_replicate ha)
          rcases hT_mem u (List.mem_cons_self ..) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
          · have h2 : 2 ≤ (a :: List.replicate (2 * k + 1) b).count a := by
              rw [hT_eq, List.count_append]; simp [hab.symm]
            omega
          · have h3 : 3 ≤ (a :: List.replicate (2 * k + 1) b).count a := by
              rw [hT_eq, List.count_append]; simp [hab.symm]
            omega
          · -- `u = [a]`, so `us.flatten = List.replicate (2 * k + 1) b` (odd length, no `a`),
            -- impossible since every `a`-free generator of `F₁` has even length (`[b, b]`)!
            have hno_a : a ∉ us.flatten := by
              intro ha
              have h1 : 1 ≤ us.flatten.count a := List.count_pos_iff.mpr ha
              have hsum : (a :: List.replicate (2 * k + 1) b).count a = 1 + us.flatten.count a := by
                rw [hT_eq, List.count_append]; simp
              omega
            have hev_us : Even us.flatten.length := by
              have hus_mem : ∀ z ∈ us, z ∈ F₁ := fun z hz => hT_mem z (List.mem_cons_of_mem _ hz)
              clear hT_eq hT_mem hcount_a
              induction us with
              | nil => simp
              | cons z zs ih =>
                rw [List.flatten_cons, List.length_append]
                have hz_no_a : a ∉ z := fun ha => hno_a (List.mem_append_left _ ha)
                have hzs_no_a : a ∉ zs.flatten := fun ha => hno_a (List.mem_append_right _ ha)
                rcases hus_mem z (List.mem_cons_self ..) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact even_two.add (ih hzs_no_a fun t ht => hus_mem t (List.mem_cons_of_mem _ ht))
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
                · exact absurd (by simp) hz_no_a
            have hlen := congrArg List.length hT_eq
            simp only [List.length_cons, List.length_replicate, List.length_append,
              List.length_nil] at hlen
            obtain ⟨r, hr⟩ := hev_us
            omega
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
          · exact hab (Option.some.inj (congrArg List.head? hT_eq))
  have hdiff_mem : ∀ A B : Language α,
      A ∈ langClass α {Op.union, Op.star, Op.compl} →
      B ∈ langClass α {Op.union, Op.star, Op.compl} →
      A ⊓ Bᶜ ∈ langClass α {Op.union, Op.star, Op.compl} := by
    intro A B hA hB
    have hdm : A ⊓ Bᶜ = (Aᶜ + B)ᶜ := by
      ext w
      change (w ∈ A ∧ w ∉ B) ↔ w ∈ (Aᶜ + B)ᶜ
      rw [mem_lang_compl, Language.mem_add, mem_lang_compl]
      tauto
    rw [hdm]
    exact mem_langClass_compl (by simp)
      (mem_langClass_union (by simp) (mem_langClass_compl (by simp) hA) hB)
  have hUnion : ({[a]} * {[b]}∗ : Language α) = (G₀∗ ⊓ (F₀∗)ᶜ) + (G₁∗ ⊓ (F₁∗)ᶜ) := by
    rw [hE₀_eq, hE₁_eq]
    ext w
    change w ∈ ({[a]} * {[b]}∗ : Language α) ↔
      (∃ k, w = a :: List.replicate (2 * k) b) ∨ (∃ k, w = a :: List.replicate (2 * k + 1) b)
    constructor
    · intro hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
      have hu' : u = [a] := hu
      rw [hu']
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hv
      have hv_rep : S.flatten = List.replicate S.length b := by
        clear hv hu hu' hw
        induction S with
        | nil => simp
        | cons y ys ih =>
          have hy' : y = [b] := hS y (List.mem_cons_self ..)
          rw [List.flatten_cons, hy', ih fun z hz => hS z (List.mem_cons_of_mem y hz),
            List.length_cons, List.replicate_succ]
          rfl
      rw [hv_rep]
      rcases Nat.even_or_odd S.length with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; exact ⟨k, by rw [show S.length = 2 * k by omega]; rfl⟩
      · right; exact ⟨k, by rw [hk]; rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · change [a] ++ List.replicate (2 * k) b ∈ {[a]} * {[b]}∗
        refine Language.append_mem_mul rfl ?_
        rw [show 2 * k = 1 * (2 * k) by omega, replicate_mul_eq_flatten_replicate]
        exact flatten_replicate_mem_kstar rfl (2 * k)
      · change [a] ++ List.replicate (2 * k + 1) b ∈ {[a]} * {[b]}∗
        refine Language.append_mem_mul rfl ?_
        rw [show 2 * k + 1 = 1 * (2 * k + 1) by omega, replicate_mul_eq_flatten_replicate]
        exact flatten_replicate_mem_kstar rfl (2 * k + 1)
  rw [hUnion]
  exact mem_langClass_union (by simp)
    (hdiff_mem _ _
      (mem_langClass_star (by simp) (mem_langClass_of_finite hG₀_fin))
      (mem_langClass_star (by simp) (mem_langClass_of_finite hF₀_fin)))
    (hdiff_mem _ _
      (mem_langClass_star (by simp) (mem_langClass_of_finite hG₁_fin))
      (mem_langClass_star (by simp) (mem_langClass_of_finite hF₁_fin)))

end

end Papers.arxiv_2608_24244
