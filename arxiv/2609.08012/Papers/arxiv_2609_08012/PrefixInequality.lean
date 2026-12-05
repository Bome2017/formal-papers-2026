module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Jacques Verstraete, "Kalai's
   Conjecture for Tight Trees", arXiv:2609.08012, https://arxiv.org/abs/2609.08012. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Permutation-Prefix Inequality for Rooted Gluing

This module formalizes the permutation-prefix counting inequality used to join rooted subtree
embeddings along a common root edge in the proof of Kalai's conjecture for tight trees.

For a finite vertex type $U$ of cardinality $m \ge 0$ (including $m = 0$), let
`KalaiTightTrees.permLists U` denote the finset of all duplicate-free words enumerating $U$,
`KalaiTightTrees.prefixSupport w s` the support of the length-$s$ prefix of $w$,
`KalaiTightTrees.prefixPairs U F` the pairs $(w, s)$ with $w \in \mathrm{permLists}(U)$,
$0 \le s \le m$, and $\mathrm{supp}(w_{\le s}) \in F$, and `KalaiTightTrees.prefixCount U F` its
cardinality $c_U(F)$.

Whenever $\mathcal{A}, \mathcal{B}, \mathcal{C} \subseteq 2^U$ satisfy
$\mathcal{C} \subseteq \mathcal{A}$ and
$R \in \mathcal{A}, X \in \mathcal{B}, R \cap X = \varnothing \implies R \cup X \in \mathcal{C}$,
the prefix-swap injection $(R X Y, |R| + |X|) \mapsto (X R Y, |X|)$ (taking $R$ to be the shortest
prefix of $w$ whose support lies in $\mathcal{A} \setminus \mathcal{C}$) proves
$$c_U(\mathcal{A}) + c_U(\mathcal{B}) \le (m + 1)! + c_U(\mathcal{C}).$$

## Main declarations

- `KalaiTightTrees.permLists`, `KalaiTightTrees.permLists_def`, `KalaiTightTrees.mem_permLists_iff`,
  `KalaiTightTrees.length_of_mem_permLists`, `KalaiTightTrees.card_permLists`,
  `KalaiTightTrees.permListEquiv`: finite permutation words of a finite type and their canonical
  equivalence with `Fin (Fintype.card U) ≃ U`.
- `KalaiTightTrees.prefixSupport`, `KalaiTightTrees.prefixSupport_def`,
  `KalaiTightTrees.prefixSupport_zero`, `KalaiTightTrees.prefixSupport_append_of_le`,
  `KalaiTightTrees.disjoint_toFinset_of_nodup_append`,
  `KalaiTightTrees.disjoint_prefixSupport_drop_of_nodup`: prefix support of a word and
  disjointness helpers for duplicate-free words.
- `KalaiTightTrees.prefixPairs`, `KalaiTightTrees.prefixPairs_def`,
  `KalaiTightTrees.mem_prefixPairs_iff`, `KalaiTightTrees.prefixCount`,
  `KalaiTightTrees.prefixCount_def`, `KalaiTightTrees.card_permLists_product_range`,
  `KalaiTightTrees.prefixCount_le_factorial_succ`, `KalaiTightTrees.prefixCount_mono`:
  permutation-prefix pairs and prefix counts.
- `KalaiTightTrees.prefixCount_add_le`: the permutation-prefix inequality.
- `KalaiTightTrees.prefixCount_add_le_finZero_witness`,
  `KalaiTightTrees.prefixCount_add_le_finTwo_eq_witness`,
  `KalaiTightTrees.prefixCount_add_le_finTwo_disjoint_sharpness`,
  `KalaiTightTrees.finTwo_not_prefixCount_add_le_without_gluing`: non-vacuity on empty and
  two-element domains, equality attainment, and sharpness of the gluing hypotheses.

## Source correspondence

- `TightTreesArxiv.tex` (Section 4.3, lines 431–498):
  - Definitions of $\mathrm{Perm}(U)$, $w_{\le s}$, $\mathrm{supp}$, $C_U(\mathcal{F})$, and
    $c_U(\mathcal{F})$ (`lines 431–446`): `KalaiTightTrees.permLists`,
    `KalaiTightTrees.prefixSupport`, `KalaiTightTrees.prefixPairs`,
    `KalaiTightTrees.prefixCount`, `KalaiTightTrees.card_permLists_product_range`.
  - Permutation-prefix inequality (, `lines 449–493`):
    `KalaiTightTrees.prefixCount_add_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KalaiTightTrees

open scoped Finset Nat

section PermLists

variable (U : Type*) [Fintype U] [DecidableEq U]

/-- The finset of all permutations of a finite type `U`, represented as lists of length
`Fintype.card U` enumerating `U` without duplicates. -/
def permLists : Finset (List U) :=
  (Finset.univ : Finset (Fin (Fintype.card U) ≃ U)).image
    fun (σ : Fin (Fintype.card U) ≃ U) ↦ List.ofFn σ

lemma permLists_def :
    permLists U =
      (Finset.univ : Finset (Fin (Fintype.card U) ≃ U)).image
        fun (σ : Fin (Fintype.card U) ≃ U) ↦ List.ofFn σ :=
  rfl

variable {U}

/-- A list belongs to `permLists U` iff it is duplicate-free and contains every element of `U`. -/
@[simp, grind =]
lemma mem_permLists_iff {w : List U} : w ∈ permLists U ↔ w.Nodup ∧ ∀ u : U, u ∈ w := by
  constructor
  · intro hw
    rw [permLists] at hw
    rcases Finset.mem_image.mp hw with ⟨σ, -, rfl⟩
    refine ⟨List.nodup_ofFn.mpr σ.injective, fun u ↦ ?_⟩
    exact List.mem_ofFn.mpr ⟨σ.symm u, σ.apply_symm_apply u⟩
  · rintro ⟨hnodup, hmem⟩
    have hto : w.toFinset = Finset.univ := by
      ext u
      simp [hmem u]
    have hlen : w.length = Fintype.card U := by
      have hcard := congrArg Finset.card hto
      rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ] at hcard
      exact hcard
    let f : Fin (Fintype.card U) → U := fun i ↦ w[i.val]'(by omega)
    have hf_inj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact hnodup.getElem_inj_iff.mp hij
    have hf_surj : Function.Surjective f := by
      intro u
      obtain ⟨k, hk, hku⟩ := List.getElem_of_mem (hmem u)
      exact ⟨⟨k, by omega⟩, hku⟩
    let σ : Fin (Fintype.card U) ≃ U := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    rw [permLists]
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn]
      rfl

/-- Every list in `permLists U` has length `Fintype.card U`. -/
lemma length_of_mem_permLists {w : List U} (hw : w ∈ permLists U) :
    w.length = Fintype.card U := by
  rw [permLists] at hw
  rcases Finset.mem_image.mp hw with ⟨σ, -, rfl⟩
  exact List.length_ofFn

variable (U)

/-- There are `(Fintype.card U)!` permutation lists in `permLists U`. -/
lemma card_permLists : #(permLists U) = (Fintype.card U)! := by
  have hinj : Function.Injective (fun σ : Fin (Fintype.card U) ≃ U ↦ List.ofFn σ) := by
    intro σ₁ σ₂ h
    exact DFunLike.coe_injective (List.ofFn_injective h)
  rw [permLists, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin U).symm, Fintype.card_fin]

/-- Canonical equivalence between bijections `Fin (Fintype.card U) ≃ U` and elements of
`permLists U`. -/
def permListEquiv : (Fin (Fintype.card U) ≃ U) ≃ {w : List U // w ∈ permLists U} where
  toFun σ := ⟨List.ofFn σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
  invFun w :=
    { toFun := fun i ↦ w.1[i.val]'(by rw [length_of_mem_permLists w.2]; exact i.isLt)
      invFun := fun u ↦ ⟨w.1.idxOf u, by
        rw [← length_of_mem_permLists w.2]
        exact List.idxOf_lt_length_of_mem ((mem_permLists_iff.mp w.2).2 u)⟩
      left_inv := fun i ↦ by
        ext
        exact (mem_permLists_iff.mp w.2).1.idxOf_getElem i.val
          (by rw [length_of_mem_permLists w.2]; exact i.isLt)
      right_inv := fun u ↦ by
        exact List.getElem_idxOf
          (List.idxOf_lt_length_of_mem ((mem_permLists_iff.mp w.2).2 u)) }
  left_inv σ := by
    ext i
    simp
  right_inv w := by
    ext : 1
    apply List.ext_getElem
    · simp [length_of_mem_permLists w.2]
    · intro i hi₁ hi₂
      simp

variable {U}

@[simp]
lemma permListEquiv_apply (σ : Fin (Fintype.card U) ≃ U) :
    (permListEquiv U σ : List U) = List.ofFn σ :=
  rfl

@[simp]
lemma permListEquiv_symm_apply (w : {w : List U // w ∈ permLists U}) (i : Fin (Fintype.card U)) :
    (permListEquiv U).symm w i =
      w.1[i.val]'(by rw [length_of_mem_permLists w.2]; exact i.isLt) :=
  rfl

@[simp]
lemma ofFn_permListEquiv_symm (w : {w : List U // w ∈ permLists U}) :
    List.ofFn ((permListEquiv U).symm w) = w.1 := by
  rw [← permListEquiv_apply]
  exact congrArg Subtype.val ((permListEquiv U).apply_symm_apply w)

end PermLists

section PrefixSupport

variable {U : Type*}

/-- The support of the length-`s` prefix of a list `w`, as a `Finset U`. -/
def prefixSupport [DecidableEq U] (w : List U) (s : ℕ) : Finset U :=
  (w.take s).toFinset

lemma prefixSupport_def [DecidableEq U] (w : List U) (s : ℕ) :
    prefixSupport w s = (w.take s).toFinset :=
  rfl

@[simp, grind =]
lemma mem_prefixSupport_iff [DecidableEq U] {w : List U} {s : ℕ} {u : U} :
    u ∈ prefixSupport w s ↔ u ∈ w.take s :=
  List.mem_toFinset

@[simp, grind =]
lemma prefixSupport_zero [DecidableEq U] (w : List U) : prefixSupport w 0 = ∅ := by
  simp [prefixSupport]

/-- The support of the full prefix `s = w.length` (or `w.length ≤ s`) equals `w.toFinset`. -/
@[simp]
lemma prefixSupport_of_length_le [DecidableEq U] {w : List U} {s : ℕ} (hs : w.length ≤ s) :
    prefixSupport w s = w.toFinset := by
  simp [prefixSupport, List.take_of_length_le hs]

/-- When `s ≤ w₁.length`, the prefix support of `w₁ ++ w₂` at `s` depends only on `w₁`. -/
lemma prefixSupport_append_of_le [DecidableEq U] {w₁ w₂ : List U} {s : ℕ} (hs : s ≤ w₁.length) :
    prefixSupport (w₁ ++ w₂) s = prefixSupport w₁ s := by
  simp [prefixSupport, List.take_append_of_le_length hs]

/-- The support of a prefix of length `w₁.length + s` in `w₁ ++ w₂` is the union of
`w₁.toFinset` and `prefixSupport w₂ s`. -/
lemma prefixSupport_append_add [DecidableEq U] (w₁ w₂ : List U) (s : ℕ) :
    prefixSupport (w₁ ++ w₂) (w₁.length + s) = w₁.toFinset ∪ prefixSupport w₂ s := by
  simp [prefixSupport, List.take_append, List.take_of_length_le]

/-- Prefix support is monotone in the prefix length `s`. -/
lemma prefixSupport_mono [DecidableEq U] (w : List U) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    prefixSupport w s₁ ⊆ prefixSupport w s₂ := by
  intro u hu
  rw [mem_prefixSupport_iff] at hu ⊢
  rw [← Nat.min_eq_left hs, ← List.take_take] at hu
  exact List.mem_of_mem_take hu

/-- If `w₁ ++ w₂` is duplicate-free, then `w₁.toFinset` and `w₂.toFinset` are disjoint. -/
lemma disjoint_toFinset_of_nodup_append [DecidableEq U] {w₁ w₂ : List U}
    (h : (w₁ ++ w₂).Nodup) : Disjoint w₁.toFinset w₂.toFinset := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [List.mem_toFinset] at hu₁ hu₂
  exact (List.nodup_append.mp h).2.2 u hu₁ u hu₂ rfl

/-- If `w` is duplicate-free, then `prefixSupport w s` is disjoint from `(w.drop s).toFinset`. -/
lemma disjoint_prefixSupport_drop_of_nodup [DecidableEq U] {w : List U} (hw : w.Nodup)
    (s : ℕ) : Disjoint (prefixSupport w s) (w.drop s).toFinset := by
  have htake : (w.take s ++ w.drop s).Nodup := by simpa [List.take_append_drop] using hw
  exact disjoint_toFinset_of_nodup_append htake

end PrefixSupport

section PrefixCount

variable (U : Type*) [Fintype U] [DecidableEq U]

/-- The finset of permutation-prefix pairs `(w, s)` with `w ∈ permLists U`, `0 ≤ s ≤ |U|`, and
`prefixSupport w s ∈ F`. -/
def prefixPairs (F : Finset (Finset U)) : Finset (List U × ℕ) :=
  (permLists U ×ˢ Finset.range (Fintype.card U + 1)).filter fun p ↦ prefixSupport p.1 p.2 ∈ F

lemma prefixPairs_def (F : Finset (Finset U)) :
    prefixPairs U F =
      (permLists U ×ˢ Finset.range (Fintype.card U + 1)).filter
        fun p ↦ prefixSupport p.1 p.2 ∈ F :=
  rfl

variable {U}

@[simp, grind =]
lemma mem_prefixPairs_iff {F : Finset (Finset U)} {p : List U × ℕ} :
    p ∈ prefixPairs U F ↔
      p.1 ∈ permLists U ∧ p.2 ≤ Fintype.card U ∧ prefixSupport p.1 p.2 ∈ F := by
  simp [prefixPairs, Nat.lt_succ_iff, and_assoc]

variable (U)

/-- The number `c_U(F)` of permutation-prefix pairs whose prefix support belongs to `F`. -/
def prefixCount (F : Finset (Finset U)) : ℕ :=
  #(prefixPairs U F)

lemma prefixCount_def (F : Finset (Finset U)) :
    prefixCount U F = #(prefixPairs U F) :=
  rfl

/-- The ambient set `permLists U ×ˢ Finset.range (Fintype.card U + 1)` of all permutation-prefix
pairs has cardinality `(Fintype.card U + 1)!`. -/
lemma card_permLists_product_range :
    #(permLists U ×ˢ Finset.range (Fintype.card U + 1)) = (Fintype.card U + 1)! := by
  rw [Finset.card_product, card_permLists, Finset.card_range, Nat.mul_comm, Nat.factorial_succ]

/-- Every family `F` has prefix count at most `(Fintype.card U + 1)!`. -/
lemma prefixCount_le_factorial_succ (F : Finset (Finset U)) :
    prefixCount U F ≤ (Fintype.card U + 1)! := by
  rw [prefixCount, ← card_permLists_product_range U]
  exact Finset.card_le_card (Finset.filter_subset _ _)

variable {U}

/-- Prefix counts are monotone with respect to inclusion of families. -/
@[gcongr]
lemma prefixCount_mono {F G : Finset (Finset U)} (hFG : F ⊆ G) :
    prefixCount U F ≤ prefixCount U G := by
  refine Finset.card_le_card ?_
  intro p hp
  rw [mem_prefixPairs_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hFG hp.2.2⟩

end PrefixCount

section PrefixInequality

private def prefixHitSet {U : Type*} [DecidableEq U] (F : Finset (Finset U)) (w : List U) :
    Finset ℕ :=
  (Finset.range (w.length + 1)).filter fun r ↦ prefixSupport w r ∈ F

private lemma mem_prefixHitSet {U : Type*} [DecidableEq U] {F : Finset (Finset U)}
    {w : List U} {r : ℕ} :
    r ∈ prefixHitSet F w ↔ r ≤ w.length ∧ prefixSupport w r ∈ F := by
  simp [prefixHitSet, Nat.lt_succ_iff]

private def shortestPrefixLen {U : Type*} [DecidableEq U] (F : Finset (Finset U))
    (w : List U) : ℕ :=
  if h : (prefixHitSet F w).Nonempty then (prefixHitSet F w).min' h else 0

private lemma shortestPrefixLen_spec {U : Type*} [DecidableEq U] {F : Finset (Finset U)}
    {w : List U} {s : ℕ} (hs_len : s ≤ w.length) (hs_mem : prefixSupport w s ∈ F) :
    shortestPrefixLen F w ≤ s ∧
      prefixSupport w (shortestPrefixLen F w) ∈ F ∧
      ∀ k, k < shortestPrefixLen F w → prefixSupport w k ∉ F := by
  have hne : (prefixHitSet F w).Nonempty := ⟨s, mem_prefixHitSet.mpr ⟨hs_len, hs_mem⟩⟩
  have hmin_mem : shortestPrefixLen F w ∈ prefixHitSet F w := by
    simp only [shortestPrefixLen, hne, ↓reduceDIte]
    exact Finset.min'_mem _ hne
  have hmin_le : shortestPrefixLen F w ≤ s := by
    simp only [shortestPrefixLen, hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (mem_prefixHitSet.mpr ⟨hs_len, hs_mem⟩)
  have hr_len : shortestPrefixLen F w ≤ w.length := (mem_prefixHitSet.mp hmin_mem).1
  refine ⟨hmin_le, (mem_prefixHitSet.mp hmin_mem).2, fun k hk hmem ↦ ?_⟩
  have hk_hit : k ∈ prefixHitSet F w := mem_prefixHitSet.mpr ⟨le_trans hk.le hr_len, hmem⟩
  have hle : shortestPrefixLen F w ≤ k := by
    simp only [shortestPrefixLen, hne, ↓reduceDIte]
    exact Finset.min'_le _ _ hk_hit
  omega

private lemma shortestPrefixLen_eq_of {U : Type*} [DecidableEq U] {F : Finset (Finset U)}
    {w : List U} {r : ℕ} (hr_len : r ≤ w.length) (hr_mem : prefixSupport w r ∈ F)
    (hr_min : ∀ k, k < r → prefixSupport w k ∉ F) :
    shortestPrefixLen F w = r := by
  obtain ⟨hle, hmem, _⟩ := shortestPrefixLen_spec hr_len hr_mem
  exact Nat.le_antisymm hle (not_lt.mp fun h ↦ hr_min _ h hmem)

private def swapPrefixPair {U : Type*} [DecidableEq U] (A C : Finset (Finset U))
    (p : List U × ℕ) : List U × ℕ :=
  let r := shortestPrefixLen (A \ C) p.1
  let R := p.1.take r
  let X := (p.1.take p.2).drop r
  let Y := p.1.drop p.2
  (X ++ R ++ Y, X.length)

private def unswapPrefixPair {U : Type*} [DecidableEq U] (A C : Finset (Finset U))
    (q : List U × ℕ) : List U × ℕ :=
  let X := q.1.take q.2
  let RY := q.1.drop q.2
  let r := shortestPrefixLen (A \ C) RY
  let R := RY.take r
  let Y := RY.drop r
  (R ++ X ++ Y, r + X.length)

private lemma unswapPrefixPair_swapPrefixPair {U : Type*} [Fintype U] [DecidableEq U]
    {A C : Finset (Finset U)} {p : List U × ℕ}
    (hp : p ∈ prefixPairs U A \ prefixPairs U C) :
    unswapPrefixPair A C (swapPrefixPair A C p) = p := by
  rcases p with ⟨w, s⟩
  rw [Finset.mem_sdiff, mem_prefixPairs_iff, mem_prefixPairs_iff] at hp
  rcases hp with ⟨⟨hw_perm, hs_card, hsA⟩, hpC⟩
  have hsC : prefixSupport w s ∉ C := fun h ↦ hpC ⟨hw_perm, hs_card, h⟩
  have hw_len : w.length = Fintype.card U := length_of_mem_permLists hw_perm
  have hs_w : s ≤ w.length := hs_card.trans_eq hw_len.symm
  have hsAC : prefixSupport w s ∈ A \ C := Finset.mem_sdiff.mpr ⟨hsA, hsC⟩
  obtain ⟨hr_le_s, hr_mem, hr_min⟩ := shortestPrefixLen_spec hs_w hsAC
  have hr_w : shortestPrefixLen (A \ C) w ≤ w.length := hr_le_s.trans hs_w
  set r := shortestPrefixLen (A \ C) w
  set R := w.take r
  set X := (w.take s).drop r
  set Y := w.drop s
  have hR_len : R.length = r := List.length_take_of_le hr_w
  have hX_len : X.length = s - r := by
    simp [X, List.length_drop, List.length_take_of_le hs_w]
  have hRX_eq : R ++ X = w.take s := by
    have htake : (w.take s).take r = R := by
      simp [R, List.take_take, Nat.min_eq_left hr_le_s]
    calc
      R ++ X = (w.take s).take r ++ (w.take s).drop r := by rw [htake]
      _ = w.take s := List.take_append_drop r (w.take s)
  have hw_eq : R ++ X ++ Y = w := by
    rw [hRX_eq]
    exact List.take_append_drop s w
  have htake_X : (X ++ (R ++ Y)).take X.length = X := List.take_left
  have hdrop_RY : (X ++ (R ++ Y)).drop X.length = R ++ Y := List.drop_left
  have hr_RY : shortestPrefixLen (A \ C) (R ++ Y) = r := by
    apply shortestPrefixLen_eq_of
    · simp [hR_len]
    · rw [prefixSupport_append_of_le hR_len.symm.le]
      simpa [prefixSupport, R, List.take_take, Nat.min_self] using hr_mem
    · intro k hk hmem
      have hk_R : k ≤ R.length := hk.le.trans_eq hR_len.symm
      rw [prefixSupport_append_of_le hk_R] at hmem
      have hk_eq : prefixSupport R k = prefixSupport w k := by
        simp [prefixSupport, R, List.take_take, Nat.min_eq_left hk.le]
      rw [hk_eq] at hmem
      exact hr_min k hk hmem
  have hRY_take : (R ++ Y).take r = R := by
    rw [← hR_len]
    exact List.take_left
  have hRY_drop : (R ++ Y).drop r = Y := by
    rw [← hR_len]
    exact List.drop_left
  have hswap : swapPrefixPair A C (w, s) = (X ++ (R ++ Y), X.length) := by
    simp [swapPrefixPair, r, R, X, Y, List.append_assoc]
  rw [hswap]
  dsimp only [unswapPrefixPair]
  rw [htake_X, hdrop_RY, hr_RY, hRY_take, hRY_drop, hw_eq, hX_len, Nat.add_sub_cancel' hr_le_s]

private lemma swapPrefixPair_mem_sdiff {U : Type*} [Fintype U] [DecidableEq U]
    {A B C : Finset (Finset U)}
    (hglue : ∀ R ∈ A, ∀ X ∈ B, Disjoint R X → R ∪ X ∈ C)
    {p : List U × ℕ} (hp : p ∈ prefixPairs U A \ prefixPairs U C) :
    swapPrefixPair A C p ∈
      (permLists U ×ˢ Finset.range (Fintype.card U + 1)) \ prefixPairs U B := by
  rcases p with ⟨w, s⟩
  rw [Finset.mem_sdiff, mem_prefixPairs_iff, mem_prefixPairs_iff] at hp
  rcases hp with ⟨⟨hw_perm, hs_card, hsA⟩, hpC⟩
  have hsC : prefixSupport w s ∉ C := fun h ↦ hpC ⟨hw_perm, hs_card, h⟩
  have hw_len : w.length = Fintype.card U := length_of_mem_permLists hw_perm
  have hs_w : s ≤ w.length := hs_card.trans_eq hw_len.symm
  have hsAC : prefixSupport w s ∈ A \ C := Finset.mem_sdiff.mpr ⟨hsA, hsC⟩
  obtain ⟨hr_le_s, hr_mem, -⟩ := shortestPrefixLen_spec hs_w hsAC
  set r := shortestPrefixLen (A \ C) w
  set R := w.take r
  set X := (w.take s).drop r
  set Y := w.drop s
  have hX_len : X.length = s - r := by
    simp [X, List.length_drop, List.length_take_of_le hs_w]
  have hRX_eq : R ++ X = w.take s := by
    have htake : (w.take s).take r = R := by
      simp [R, List.take_take, Nat.min_eq_left hr_le_s]
    calc
      R ++ X = (w.take s).take r ++ (w.take s).drop r := by rw [htake]
      _ = w.take s := List.take_append_drop r (w.take s)
  have hw_eq : R ++ X ++ Y = w := by
    rw [hRX_eq]
    exact List.take_append_drop s w
  have hperm_list : List.Perm (X ++ R ++ Y) w := by
    rw [← hw_eq]
    exact List.perm_append_comm.append_right Y
  have hw'_perm : X ++ R ++ Y ∈ permLists U := by
    rw [mem_permLists_iff] at hw_perm ⊢
    exact ⟨hperm_list.nodup_iff.mpr hw_perm.1, fun u ↦ hperm_list.mem_iff.mpr (hw_perm.2 u)⟩
  have hs'_lt : X.length < Fintype.card U + 1 := by omega
  have hw'_not_B : (X ++ R ++ Y, X.length) ∉ prefixPairs U B := by
    intro hB
    rw [mem_prefixPairs_iff] at hB
    have hX_supp : prefixSupport (X ++ R ++ Y) X.length = X.toFinset := by
      rw [List.append_assoc, prefixSupport_append_of_le le_rfl, prefixSupport_of_length_le le_rfl]
    rw [hX_supp] at hB
    have hw_nodup : w.Nodup := (mem_permLists_iff.mp hw_perm).1
    have hRX_nodup : (R ++ X).Nodup := by
      rw [← hw_eq] at hw_nodup
      exact hw_nodup.of_append_left
    have hdisj : Disjoint R.toFinset X.toFinset := disjoint_toFinset_of_nodup_append hRX_nodup
    have hRA : R.toFinset ∈ A := by
      simpa [prefixSupport, R] using (Finset.mem_sdiff.mp hr_mem).1
    have hglue_C := hglue R.toFinset hRA X.toFinset hB.2.2 hdisj
    have hRX_union : R.toFinset ∪ X.toFinset = prefixSupport w s := by
      rw [← List.toFinset_append, hRX_eq, prefixSupport_def]
    rw [hRX_union] at hglue_C
    exact hsC hglue_C
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_product.mpr ⟨hw'_perm, Finset.mem_range.mpr hs'_lt⟩, hw'_not_B⟩

/-- **Permutation-prefix inequality**: for any finite type `U` (including empty `U`) and any
families `A, B, C : Finset (Finset U)` with `C ⊆ A` and disjoint gluing
`R ∈ A → X ∈ B → Disjoint R X → R ∪ X ∈ C`,
`prefixCount U A + prefixCount U B ≤ (Fintype.card U + 1)! + prefixCount U C`. -/
theorem prefixCount_add_le {U : Type*} [Fintype U] [DecidableEq U]
    {A B C : Finset (Finset U)} (hCA : C ⊆ A)
    (hglue : ∀ R ∈ A, ∀ X ∈ B, Disjoint R X → R ∪ X ∈ C) :
    prefixCount U A + prefixCount U B ≤ (Fintype.card U + 1)! + prefixCount U C := by
  have hC_sub_A : prefixPairs U C ⊆ prefixPairs U A := by
    intro p hp
    rw [mem_prefixPairs_iff] at hp ⊢
    exact ⟨hp.1, hp.2.1, hCA hp.2.2⟩
  have hB_sub_all :
      prefixPairs U B ⊆ permLists U ×ˢ Finset.range (Fintype.card U + 1) :=
    Finset.filter_subset _ _
  have hinj : #(prefixPairs U A \ prefixPairs U C) ≤
      #((permLists U ×ˢ Finset.range (Fintype.card U + 1)) \ prefixPairs U B) := by
    refine Finset.card_le_card_of_injOn (swapPrefixPair A C) ?_ ?_
    · intro p hp
      exact swapPrefixPair_mem_sdiff hglue hp
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := unswapPrefixPair_swapPrefixPair hp₁
      have h2 := unswapPrefixPair_swapPrefixPair hp₂
      rw [heq] at h1
      exact h1.symm.trans h2
  have hA_split := Finset.card_sdiff_add_card_eq_card hC_sub_A
  have hB_split := Finset.card_sdiff_add_card_eq_card hB_sub_all
  rw [card_permLists_product_range U] at hB_split
  rw [prefixCount_def, prefixCount_def, prefixCount_def]
  omega

end PrefixInequality

section Witnesses

private lemma permLists_finZero : permLists (Fin 0) = {[]} := by
  ext w
  simp only [mem_permLists_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -⟩
    cases w with
    | nil => rfl
    | cons a _ => exact Fin.elim0 a
  · rintro rfl
    exact ⟨List.nodup_nil, fun a ↦ Fin.elim0 a⟩

private lemma permLists_finTwo : permLists (Fin 2) = {[0, 1], [1, 0]} := by
  ext w
  rw [mem_permLists_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hnodup, hmem⟩
    have h0 := hmem 0
    have h1 := hmem 1
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp at h0
    · simp only [List.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    · fin_cases a <;> fin_cases b
      · simp at hnodup
      · left; rfl
      · right; rfl
      · simp at hnodup
    · have hlen : (a :: b :: c :: l).length ≤ 2 := by
        have hsub : (a :: b :: c :: l).toFinset ⊆ (Finset.univ : Finset (Fin 2)) :=
          Finset.subset_univ _
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnodup, Finset.card_fin] at hcard
        exact hcard
      simp at hlen
  · rintro (rfl | rfl)
    · refine ⟨by decide, fun u ↦ ?_⟩
      fin_cases u <;> decide
    · refine ⟨by decide, fun u ↦ ?_⟩
      fin_cases u <;> decide

private lemma prefixCount_finZero_eq (F : Finset (Finset (Fin 0))) :
    prefixCount (Fin 0) F =
      #((({[]} : Finset (List (Fin 0))) ×ˢ Finset.range 1).filter
        fun p ↦ prefixSupport p.1 p.2 ∈ F) := by
  rw [prefixCount, prefixPairs, permLists_finZero, Fintype.card_fin]

private lemma prefixCount_finTwo_eq (F : Finset (Finset (Fin 2))) :
    prefixCount (Fin 2) F =
      #((({[0, 1], [1, 0]} : Finset (List (Fin 2))) ×ˢ Finset.range 3).filter
        fun p ↦ prefixSupport p.1 p.2 ∈ F) := by
  rw [prefixCount, prefixPairs, permLists_finTwo, Fintype.card_fin]

/-- Empty-domain (`Fin 0`) non-vacuity and equality witness for `prefixCount_add_le`:
all three families equal `{∅}`, achieving `1 + 1 = (0 + 1)! + 1`. -/
theorem prefixCount_add_le_finZero_witness :
    let A : Finset (Finset (Fin 0)) := {∅}
    let B : Finset (Finset (Fin 0)) := {∅}
    let C : Finset (Finset (Fin 0)) := {∅}
    C ⊆ A ∧
      (∀ R ∈ A, ∀ X ∈ B, Disjoint R X → R ∪ X ∈ C) ∧
      prefixCount (Fin 0) A + prefixCount (Fin 0) B =
        (Fintype.card (Fin 0) + 1)! + prefixCount (Fin 0) C := by
  refine ⟨Finset.Subset.rfl, ?_, ?_⟩
  · intro R hR X hX _
    simp only [Finset.mem_singleton] at hR hX ⊢
    simp [hR, hX]
  · simp only [prefixCount_finZero_eq, Fintype.card_fin]
    decide

/-- Two-element equality witness for `prefixCount_add_le` with `C ⊂ A` (`∅ ∈ A \ C`) and
non-vacuous disjoint gluing (`{0} ∪ {1} = {0, 1} ∈ C`), achieving `6 + 4 = 3! + 4`. -/
theorem prefixCount_add_le_finTwo_eq_witness :
    let A : Finset (Finset (Fin 2)) := {∅, {0}, {1}, {0, 1}}
    let B : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
    let C : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
    C ⊆ A ∧
      (∅ : Finset (Fin 2)) ∈ A \ C ∧
      (∀ R ∈ A, ∀ X ∈ B, Disjoint R X → R ∪ X ∈ C) ∧
      prefixCount (Fin 2) A + prefixCount (Fin 2) B =
        (Fintype.card (Fin 2) + 1)! + prefixCount (Fin 2) C := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · decide
  · simp only [prefixCount_finTwo_eq, Fintype.card_fin]
    decide

/-- Sharpness witness on `Fin 2` showing the `Disjoint` guard in the gluing hypothesis is
necessary for non-disjoint pairs: `A = B = {{0}, {0, 1}}` and `C = ∅` satisfy `C ⊆ A` and the
disjoint gluing condition, attain equality `3 + 3 = 3! + 0`, and fail the unguarded gluing
statement `∀ R ∈ A, ∀ X ∈ B, R ∪ X ∈ C`. -/
theorem prefixCount_add_le_finTwo_disjoint_sharpness :
    let A : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
    let B : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
    let C : Finset (Finset (Fin 2)) := ∅
    C ⊆ A ∧
      (∀ R ∈ A, ∀ X ∈ B, Disjoint R X → R ∪ X ∈ C) ∧
      ¬ (∀ R ∈ A, ∀ X ∈ B, R ∪ X ∈ C) ∧
      prefixCount (Fin 2) A + prefixCount (Fin 2) B =
        (Fintype.card (Fin 2) + 1)! + prefixCount (Fin 2) C := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [prefixCount_finTwo_eq, Fintype.card_fin]
  decide

/-- Counterexample on `Fin 2` showing that `C ⊆ A` alone without the disjoint gluing condition
does not imply `prefixCount U A + prefixCount U B ≤ (Fintype.card U + 1)! + prefixCount U C`:
for `A = B = {∅, {0}, {1}, {0, 1}}` and `C = ∅`, we have `6 + 6 > 3! + 0`. -/
theorem finTwo_not_prefixCount_add_le_without_gluing :
    let A : Finset (Finset (Fin 2)) := {∅, {0}, {1}, {0, 1}}
    let B : Finset (Finset (Fin 2)) := {∅, {0}, {1}, {0, 1}}
    let C : Finset (Finset (Fin 2)) := ∅
    C ⊆ A ∧
      ¬ (prefixCount (Fin 2) A + prefixCount (Fin 2) B ≤
        (Fintype.card (Fin 2) + 1)! + prefixCount (Fin 2) C) := by
  refine ⟨by decide, ?_⟩
  simp only [prefixCount_finTwo_eq, Fintype.card_fin]
  decide

end Witnesses

end KalaiTightTrees
