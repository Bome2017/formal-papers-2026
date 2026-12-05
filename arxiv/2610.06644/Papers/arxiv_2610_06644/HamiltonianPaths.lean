module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Harry Hylock, Karl Michael Schmidt, and Matthew C. Lettington, "Counts of Hamiltonian Paths and
Cycles for Complete Multipartite Graphs" (listed as "Enumerating Hamiltonian Paths and Cycles"
in source metadata), arXiv:2610.06644 (2026-10-05), https://arxiv.org/abs/2610.06644. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2610_06644.Defs

import Mathlib.Data.Fintype.Perm

/-!
# Hamiltonian Paths in Complete Multipartite Graphs

This module proves the canonical bijection between directed Hamiltonian paths in a complete
multipartite graph `completeMultipartiteGraph V` and pairs consisting of a Smirnov word over the
part-index set `ι` and a family of vertex orderings `Fin (Fintype.card (V i)) ≃ V i` for each
part `i : ι`, together with its boundary-distinct restriction and the resulting enumeration
formulas, all scoped inside `namespace Papers.arxiv_2610_06644`.

## Main declarations

- `Papers.arxiv_2610_06644.completeMultipartiteGraph.directedHamiltonianPathEquiv`: canonical
  equivalence between `DirectedHamiltonianPath (completeMultipartiteGraph V)` and
  `List.smirnovWords (fun i ↦ Fintype.card (V i)) × (Π i, Fin (Fintype.card (V i)) ≃ V i)`
  preserving start and end part colors.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.directedHamiltonianPathAdjEquiv`: induced
  equivalence between cycle-closing directed Hamiltonian paths `{p // Adj p.2.1 p.1}` and
  `circularSmirnovWords (fun i ↦ Fintype.card (V i)) ×
    (Π i, Fin (Fintype.card (V i)) ≃ V i)`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianPath`: exact
  natural-number count `#(List.smirnovWords n) * ∏ i, (n i)!`.
- `completeMultipartiteGraph.card_directedHamiltonianPath_eq_smirnovFormula`:
  integer closed-form count using `smirnovFormula`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianPath_fin`: `Fin m`
  specialization for `1 ≤ m` and nonempty parts.
- `Papers.arxiv_2610_06644.IsCompleteMultipartite.card_directedHamiltonianPath`: extension to any
  finite nonempty graph satisfying `SimpleGraph.IsCompleteMultipartite` via
  `IsCompleteMultipartite.iso`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianPathAdj`:
  natural-number count of cycle-closing directed Hamiltonian paths via `tildeSmirnov`.
- `Papers.arxiv_2610_06644.completeMultipartiteGraph.card_directedHamiltonianPath_witness_121`:
  concrete enumeration on the tripartite graph with part sizes `(1, 2, 1)`, yielding `12`.

## Source correspondence

Corresponds to `HPCwithCMG.tex` (`arXiv:2610.06644v1`):
- Section 1 (Eq. (1)) and Section 2 (Theorem 1, Eq. (2)):
  `completeMultipartiteGraph.directedHamiltonianPathEquiv`,
  `completeMultipartiteGraph.card_directedHamiltonianPath`,
  `completeMultipartiteGraph.card_directedHamiltonianPath_eq_smirnovFormula`,
  `completeMultipartiteGraph.card_directedHamiltonianPath_fin`,
  `IsCompleteMultipartite.card_directedHamiltonianPath`, and
  `completeMultipartiteGraph.card_directedHamiltonianPath_witness_121`.
- Section 3 (bridge to Theorem 3):
  `completeMultipartiteGraph.directedHamiltonianPathAdjEquiv`,
  `completeMultipartiteGraph.card_directedHamiltonianPathAdj`.
-/

open scoped Finset Nat
open SimpleGraph

@[expose] public section

namespace Papers.arxiv_2610_06644

namespace completeMultipartiteGraph

section PathBijection

private theorem count_map_fst_eq_card {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)]
    {l : List (Σ i, V i)} (hnodup : l.Nodup) (hmem : ∀ v, v ∈ l) (i : ι) :
    (l.map Sigma.fst).count i = Fintype.card (V i) := by
  classical
  have hcount : ∀ l' : List (Σ j, V j),
      (l'.map Sigma.fst).count i = (l'.filter (fun v ↦ v.1 == i)).length := by
    intro l'
    induction l' with
    | nil => simp
    | cons v t ih =>
      rw [List.map_cons, List.count_cons, List.filter_cons]
      by_cases hv : v.1 = i <;> simp [hv, ih]
  have hnodup_f : (l.filter (fun v ↦ v.1 == i)).Nodup := hnodup.filter _
  have hfin_f : (l.filter (fun v ↦ v.1 == i)).toFinset =
      l.toFinset.filter (fun v : Σ j, V j ↦ v.1 = i) := by
    ext v
    simp
  have hcard_f : #(l.toFinset.filter (fun v : Σ j, V j ↦ v.1 = i)) = Fintype.card (V i) := by
    let f : V i ↪ Σ j, V j := ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ by cases h; rfl⟩
    have himg : Finset.univ.map f = l.toFinset.filter (fun v : Σ j, V j ↦ v.1 = i) := by
      ext ⟨j, x⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
        List.mem_toFinset, f]
      constructor
      · rintro ⟨y, hy⟩
        cases hy
        exact ⟨hmem ⟨i, y⟩, rfl⟩
      · rintro ⟨_, hj⟩
        subst hj
        exact ⟨x, rfl⟩
    rw [← himg, Finset.card_map, Finset.card_univ]
  rw [hcount l, ← List.toFinset_card_of_nodup hnodup_f, hfin_f, hcard_f]

private theorem card_filter_fin_eq_count {ι : Type*} [DecidableEq ι] (c : List ι) (i : ι) :
    #{t : Fin c.length | c[t] = i} = c.count i := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [Finset.card_filter, List.count_cons]
    have hsum : (∑ t : Fin (a :: c).length, if (a :: c)[t] = i then 1 else 0) =
        (if a = i then 1 else 0) + ∑ t : Fin c.length, if c[t] = i then 1 else 0 := by
      change (∑ t : Fin (c.length + 1), if (a :: c)[t.1] = i then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum, ← Finset.card_filter, ih]
    by_cases ha : a = i <;> simp [ha, Nat.add_comm]

private def posSet {ι : Type*} [DecidableEq ι] (c : List ι) (i : ι) : Finset (Fin c.length) :=
  Finset.univ.filter fun t : Fin c.length ↦ c[t] = i

private def posOrderIso {ι : Type*} [DecidableEq ι] {n : ι → ℕ}
    (c : List ι) (hc : ∀ i, c.count i = n i) (i : ι) :
    Fin (n i) ≃o posSet c i :=
  have hcard : (posSet c i).card = n i := by rw [posSet, card_filter_fin_eq_count, hc i]
  (posSet c i).orderIsoOfFin hcard

private theorem posOrderIso_val_of_eq {ι : Type*} [DecidableEq ι] {n : ι → ℕ}
    {c₁ c₂ : List ι} (h : c₁ = c₂) (h₁ : ∀ i, c₁.count i = n i) (h₂ : ∀ i, c₂.count i = n i)
    (i : ι) (j : Fin (n i)) :
    ((posOrderIso c₁ h₁ i j).1 : ℕ) = ((posOrderIso c₂ h₂ i j).1 : ℕ) := by
  subst h
  rfl

private theorem posOrderIso_symm_cast {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    {n : ι → ℕ} {c : List ι} (hc : ∀ i, c.count i = n i)
    {i₁ i₂ : ι} (h : i₁ = i₂) (φ : Π i, Fin (n i) ≃ V i) (t : Fin c.length)
    (ht₁ : t ∈ posSet c i₁) (ht₂ : t ∈ posSet c i₂) :
    (h ▸ φ i₁ ((posOrderIso c hc i₁).symm ⟨t, ht₁⟩) : V i₂) =
      φ i₂ ((posOrderIso c hc i₂).symm ⟨t, ht₂⟩) := by
  subst h
  rfl

private theorem posSet_mem_col {ι : Type*} [DecidableEq ι] {c : List ι} {i : ι}
    {t : Fin c.length} (ht : t ∈ posSet c i) : c[t] = i :=
  (Finset.mem_filter.mp ht).2

private theorem mem_posSet_self {ι : Type*} [DecidableEq ι] (c : List ι) (t : Fin c.length) :
    t ∈ posSet c c[t] :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

private theorem sigma_mk_cast_snd {ι : Type*} {V : ι → Type*} {i : ι}
    (u : Σ j, V j) (hu : u.1 = i) :
    (⟨i, hu ▸ u.2⟩ : Σ j, V j) = u := by
  rcases u with ⟨j, x⟩
  dsimp only at hu
  subst hu
  rfl

private theorem list_getElem_cast_sigma {ι : Type*} {V : ι → Type*} (l : List (Σ j, V j))
    {k k' : ℕ} (hk : k < l.length) (hk' : k' < l.length) (heq : k' = k)
    {i : ι} (hcol : (l[k']'hk').1 = i) :
    (⟨i, hcol ▸ (l[k']'hk').2⟩ : Σ j, V j) = l[k]'hk := by
  subst heq
  exact sigma_mk_cast_snd _ hcol

private theorem sigma_ext_cast {ι : Type*} {V : ι → Type*} {i₁ i₂ : ι}
    {x₁ : V i₁} {x₂ : V i₂} (hcol : i₁ = i₂) (hx : (hcol ▸ x₁ : V i₂) = x₂) :
    (⟨i₁, x₁⟩ : Σ j, V j) = ⟨i₂, x₂⟩ := by
  cases hcol
  cases hx
  rfl

private theorem sigma_cast_eq_of_eq {ι : Type*} {V : ι → Type*} {u v : Σ j, V j}
    (huv : u = v) {i : ι} (hu : u.1 = i) (hv : v.1 = i) :
    (hu ▸ u.2 : V i) = hv ▸ v.2 := by
  subst huv
  rfl

private theorem getElem_cast_idx {α : Type*} (l : List α) {k₁ k₂ : ℕ} (hk₁ : k₁ < l.length)
    (hk₂ : k₂ < l.length) (h : k₁ = k₂) : l[k₁]'hk₁ = l[k₂]'hk₂ := by
  subst h
  rfl

private theorem sigma_mk_inj_cast {ι : Type*} {V : ι → Type*} {i₁ i₂ : ι}
    {x₁ : V i₁} {x₂ : V i₂} (h : (⟨i₁, x₁⟩ : Σ j, V j) = ⟨i₂, x₂⟩) :
    ∃ hcol : i₁ = i₂, (hcol ▸ x₁ : V i₂) = x₂ := by
  cases h
  exact ⟨rfl, rfl⟩

private noncomputable def pathPartPerm {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (l : List (Σ i, V i)) (hl_nd : l.Nodup) (hl_mem : ∀ v, v ∈ l)
    (i : ι) : Fin (Fintype.card (V i)) ≃ V i :=
  let c := l.map Sigma.fst
  have hlen : c.length = l.length := List.length_map _
  have hc_count : ∀ i', c.count i' = Fintype.card (V i') :=
    count_map_fst_eq_card hl_nd hl_mem
  let f : Fin (Fintype.card (V i)) → V i := fun j ↦
    let t := (posOrderIso c hc_count i j).1
    have htl : t.1 < l.length := hlen ▸ t.isLt
    have ht : (l[t.1]'htl).1 = i := by
      have hcol := (Finset.mem_filter.mp (posOrderIso c hc_count i j).2).2
      simpa [c] using hcol
    ht ▸ (l[t.1]'htl).2
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfeq
    let t₁ := (posOrderIso c hc_count i j₁).1
    let t₂ := (posOrderIso c hc_count i j₂).1
    have ht₁l : t₁.1 < l.length := hlen ▸ t₁.isLt
    have ht₂l : t₂.1 < l.length := hlen ▸ t₂.isLt
    have ht₁ : (l[t₁.1]'ht₁l).1 = i := by
      have hcol := (Finset.mem_filter.mp (posOrderIso c hc_count i j₁).2).2
      simpa [c] using hcol
    have ht₂ : (l[t₂.1]'ht₂l).1 = i := by
      have hcol := (Finset.mem_filter.mp (posOrderIso c hc_count i j₂).2).2
      simpa [c] using hcol
    have heq_vert : l[t₁.1]'ht₁l = l[t₂.1]'ht₂l := by
      calc
        l[t₁.1]'ht₁l = ⟨i, ht₁ ▸ (l[t₁.1]'ht₁l).2⟩ := (sigma_mk_cast_snd _ ht₁).symm
        _ = ⟨i, ht₂ ▸ (l[t₂.1]'ht₂l).2⟩ := congrArg (Sigma.mk i) hfeq
        _ = l[t₂.1]'ht₂l := sigma_mk_cast_snd _ ht₂
    have ht_val : t₁.1 = t₂.1 := hl_nd.getElem_inj_iff.mp heq_vert
    exact (posOrderIso c hc_count i).injective (Subtype.ext (Fin.ext ht_val))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩)

private theorem pathPartPerm_apply {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (l : List (Σ i, V i)) (hl_nd : l.Nodup) (hl_mem : ∀ v, v ∈ l)
    (i : ι) (j : Fin (Fintype.card (V i))) :
    let hc_count := count_map_fst_eq_card hl_nd hl_mem
    let t := (posOrderIso (l.map Sigma.fst) hc_count i j).1
    let htl : t.1 < l.length := (List.length_map (f := Sigma.fst)) ▸ t.isLt
    have ht : (l[t.1]'htl).1 = i := by
      have hcol := (Finset.mem_filter.mp (posOrderIso (l.map Sigma.fst) hc_count i j).2).2
      simpa using hcol
    pathPartPerm V l hl_nd hl_mem i j = ht ▸ (l[t.1]'htl).2 :=
  rfl

private def wordPermToList {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (c : List ι) (hc_count : ∀ i, c.count i = Fintype.card (V i))
    (φ : Π i, Fin (Fintype.card (V i)) ≃ V i) : List (Σ i, V i) :=
  List.ofFn fun t : Fin c.length ↦
    ⟨c[t], φ c[t] ((posOrderIso c hc_count c[t]).symm (⟨t, mem_posSet_self c t⟩))⟩

private theorem wordPermToList_length {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (c : List ι) (hc_count : ∀ i, c.count i = Fintype.card (V i))
    (φ : Π i, Fin (Fintype.card (V i)) ≃ V i) :
    (wordPermToList V c hc_count φ).length = c.length := by
  simp [wordPermToList]

private theorem wordPermToList_getElem {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (c : List ι) (hc_count : ∀ i, c.count i = Fintype.card (V i))
    (φ : Π i, Fin (Fintype.card (V i)) ≃ V i) (t : Fin c.length) :
    (wordPermToList V c hc_count φ)[t.1]'(by simp [wordPermToList]) =
      ⟨c[t], φ c[t] ((posOrderIso c hc_count c[t]).symm ⟨t, mem_posSet_self c t⟩)⟩ := by
  simp [wordPermToList]

private theorem wordPermToList_map_fst {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (c : List ι) (hc_count : ∀ i, c.count i = Fintype.card (V i))
    (φ : Π i, Fin (Fintype.card (V i)) ≃ V i) :
    (wordPermToList V c hc_count φ).map Sigma.fst = c := by
  simp only [wordPermToList, List.map_ofFn]
  exact List.ofFn_getElem

private theorem wordPermToList_nodup {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (c : List ι) (hc_count : ∀ i, c.count i = Fintype.card (V i))
    (φ : Π i, Fin (Fintype.card (V i)) ≃ V i) :
    (wordPermToList V c hc_count φ).Nodup := by
  refine List.nodup_ofFn.mpr fun t₁ t₂ hteq ↦ ?_
  obtain ⟨hcol, hsnd⟩ := sigma_mk_inj_cast hteq
  let i := c[t₂]
  rw [posOrderIso_symm_cast hc_count hcol φ t₁ (mem_posSet_self c t₁)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩)] at hsnd
  exact congrArg Subtype.val ((posOrderIso c hc_count i).symm.injective ((φ i).injective hsnd))

private theorem wordPermToList_mem {ι : Type*} [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (c : List ι) (hc_count : ∀ i, c.count i = Fintype.card (V i))
    (φ : Π i, Fin (Fintype.card (V i)) ≃ V i) (v : Σ i, V i) :
    v ∈ wordPermToList V c hc_count φ := by
  rcases v with ⟨i, y⟩
  let j := (φ i).symm y
  let t := (posOrderIso c hc_count i j).1
  have hcol : c[t] = i := posSet_mem_col (posOrderIso c hc_count i j).2
  have hcast : (hcol ▸ φ c[t] ((posOrderIso c hc_count c[t]).symm
      ⟨t, mem_posSet_self c t⟩) : V i) = y := by
    rw [posOrderIso_symm_cast hc_count hcol φ t (mem_posSet_self c t)
      (posOrderIso c hc_count i j).2]
    change φ i ((posOrderIso c hc_count i).symm (posOrderIso c hc_count i j)) = y
    rw [(posOrderIso c hc_count i).symm_apply_apply]
    exact (φ i).apply_symm_apply y
  have hlt : (wordPermToList V c hc_count φ)[t.1]'(by simp [wordPermToList]) = ⟨i, y⟩ :=
    (wordPermToList_getElem V c hc_count φ t).trans (sigma_ext_cast hcol hcast)
  exact hlt ▸ List.getElem_mem _

private noncomputable def chainEquivSmirnovProdPerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] :
    {l : List (Σ i, V i) // l.IsChain (completeMultipartiteGraph V).Adj ∧ l.Nodup ∧ ∀ v, v ∈ l} ≃
      (List.smirnovWords (fun i ↦ Fintype.card (V i))) ×
        (Π i, Fin (Fintype.card (V i)) ≃ V i) where
  toFun l :=
    let c := l.1.map Sigma.fst
    have hc_count : ∀ i, c.count i = Fintype.card (V i) :=
      count_map_fst_eq_card l.2.2.1 l.2.2.2
    have hc_chain : c.IsChain (· ≠ ·) := by
      rw [List.isChain_map]
      exact l.2.1
    (⟨c, (List.mem_smirnovWords_iff _ _).mpr ⟨hc_count, hc_chain⟩⟩,
      pathPartPerm V l.1 l.2.2.1 l.2.2.2)
  invFun x :=
    let c := x.1.1
    have hc_sm := (List.mem_smirnovWords_iff _ _).mp x.1.2
    let l := wordPermToList V c hc_sm.1 x.2
    have hl_chain : l.IsChain (completeMultipartiteGraph V).Adj := by
      change l.IsChain (fun u v ↦ u.1 ≠ v.1)
      rw [← List.isChain_map (f := Sigma.fst), wordPermToList_map_fst]
      exact hc_sm.2
    ⟨l, hl_chain, wordPermToList_nodup V c hc_sm.1 x.2, wordPermToList_mem V c hc_sm.1 x.2⟩
  left_inv l := by
    apply Subtype.ext
    dsimp only
    let c := l.1.map Sigma.fst
    have hc_count : ∀ i, c.count i = Fintype.card (V i) :=
      count_map_fst_eq_card l.2.2.1 l.2.2.2
    have hlen : c.length = l.1.length := List.length_map _
    refine List.ext_getElem (by rw [wordPermToList_length, hlen]) fun k hk₁ hk₂ ↦ ?_
    let t : Fin c.length := ⟨k, hk₂.trans_eq hlen.symm⟩
    rw [wordPermToList_getElem V c hc_count _ t]
    let i := c[t]
    let j := (posOrderIso c hc_count i).symm ⟨t, mem_posSet_self c t⟩
    rw [pathPartPerm_apply]
    have ht_eq : (posOrderIso c hc_count i j).1 = t :=
      congrArg Subtype.val ((posOrderIso c hc_count i).apply_symm_apply _)
    have hidx : ((posOrderIso c hc_count i j).1 : ℕ) = k := congrArg Fin.val ht_eq
    have htl : ((posOrderIso c hc_count i j).1 : ℕ) < l.1.length :=
      hlen ▸ (posOrderIso c hc_count i j).1.isLt
    have hcol : (l.1[((posOrderIso c hc_count i j).1 : ℕ)]'htl).1 = i := by
      have hm := posSet_mem_col (posOrderIso c hc_count i j).2
      simpa [c] using hm
    exact list_getElem_cast_sigma l.1 hk₂ htl hidx hcol
  right_inv x := by
    rcases x with ⟨⟨c, hc⟩, φ⟩
    have hc_count : ∀ i, c.count i = Fintype.card (V i) :=
      ((List.mem_smirnovWords_iff _ _).mp hc).1
    let l := wordPermToList V c hc_count φ
    have hl_map : l.map Sigma.fst = c := wordPermToList_map_fst V c hc_count φ
    refine Prod.ext (Subtype.ext hl_map) (funext fun i ↦ Equiv.ext fun j ↦ ?_)
    dsimp only
    rw [pathPartPerm_apply]
    have hl_count : ∀ i', (l.map Sigma.fst).count i' = Fintype.card (V i') :=
      count_map_fst_eq_card (wordPermToList_nodup V c hc_count φ)
        (wordPermToList_mem V c hc_count φ)
    let t := (posOrderIso c hc_count i j).1
    have hidx : ((posOrderIso (l.map Sigma.fst) hl_count i j).1 : ℕ) = t.1 :=
      posOrderIso_val_of_eq hl_map hl_count hc_count i j
    have ht_l : ((posOrderIso (l.map Sigma.fst) hl_count i j).1 : ℕ) < l.length := by
      rw [hidx, wordPermToList_length]
      exact t.isLt
    have ht_c : t.1 < l.length := by
      rw [wordPermToList_length]
      exact t.isLt
    have hget : l[((posOrderIso (l.map Sigma.fst) hl_count i j).1 : ℕ)]'ht_l =
        ⟨c[t], φ c[t] ((posOrderIso c hc_count c[t]).symm ⟨t, mem_posSet_self c t⟩)⟩ :=
      (getElem_cast_idx l ht_l ht_c hidx).trans (wordPermToList_getElem V c hc_count φ t)
    have hcol_t : c[t] = i := posSet_mem_col (posOrderIso c hc_count i j).2
    have hcol_l : (l[((posOrderIso (l.map Sigma.fst) hl_count i j).1 : ℕ)]'ht_l).1 = i :=
      (congrArg Sigma.fst hget).trans hcol_t
    calc
      (hcol_l ▸ (l[((posOrderIso (l.map Sigma.fst) hl_count i j).1 : ℕ)]'ht_l).2 : V i)
          = hcol_t ▸ φ c[t] ((posOrderIso c hc_count c[t]).symm ⟨t, mem_posSet_self c t⟩) :=
            sigma_cast_eq_of_eq hget _ hcol_t
      _ = φ i ((posOrderIso c hc_count i).symm ⟨t, (posOrderIso c hc_count i j).2⟩) :=
            posOrderIso_symm_cast hc_count hcol_t φ t (mem_posSet_self c t)
              (posOrderIso c hc_count i j).2
      _ = φ i j := by
            change φ i ((posOrderIso c hc_count i).symm (posOrderIso c hc_count i j)) = φ i j
            rw [(posOrderIso c hc_count i).symm_apply_apply]

end PathBijection

end completeMultipartiteGraph

end Papers.arxiv_2610_06644

end

public section

namespace Papers.arxiv_2610_06644

namespace completeMultipartiteGraph

section PathBijection

/-- Canonical equivalence between directed Hamiltonian paths in `completeMultipartiteGraph V` and
pairs consisting of a Smirnov word recording the sequence of partite colors and a family of
vertex labelings `Fin (Fintype.card (V i)) ≃ V i` for each part `i : ι`. -/
noncomputable def directedHamiltonianPathEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    DirectedHamiltonianPath (completeMultipartiteGraph V) ≃
      (List.smirnovWords (fun i ↦ Fintype.card (V i))) ×
        (Π i, Fin (Fintype.card (V i)) ≃ V i) :=
  have : Nonempty (Σ i, V i) :=
    Nonempty.elim ‹Nonempty ι› fun i ↦ Nonempty.elim (‹∀ i, Nonempty (V i)› i) fun v ↦ ⟨⟨i, v⟩⟩
  (directedHamiltonianPathEquivChain (completeMultipartiteGraph V)).trans
    (chainEquivSmirnovProdPerm V)

@[simp]
theorem directedHamiltonianPathEquiv_apply_fst_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)]
    (p : DirectedHamiltonianPath (completeMultipartiteGraph V)) :
    (directedHamiltonianPathEquiv V p).1.1 = p.2.2.1.support.map Sigma.fst := by
  simp [directedHamiltonianPathEquiv, chainEquivSmirnovProdPerm]

/-- The first letter of the Smirnov word associated to `p` is the partite color `p.1.1` of its
start vertex. -/
theorem directedHamiltonianPathEquiv_fst_head? {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)]
    (p : DirectedHamiltonianPath (completeMultipartiteGraph V)) :
    (directedHamiltonianPathEquiv V p).1.1.head? = some p.1.1 := by
  rw [directedHamiltonianPathEquiv_apply_fst_val, List.head?_map,
    List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
  rfl

/-- The last letter of the Smirnov word associated to `p` is the partite color `p.2.1.1` of its
end vertex. -/
theorem directedHamiltonianPathEquiv_fst_getLast? {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)]
    (p : DirectedHamiltonianPath (completeMultipartiteGraph V)) :
    (directedHamiltonianPathEquiv V p).1.1.getLast? = some p.2.1.1 := by
  rw [directedHamiltonianPathEquiv_apply_fst_val, List.getLast?_map,
    List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
  rfl

/-- Canonical equivalence between cycle-closing directed Hamiltonian paths in
`completeMultipartiteGraph V` and pairs consisting of a circular Smirnov word and a family of
vertex labelings `Fin (Fintype.card (V i)) ≃ V i`. -/
noncomputable def directedHamiltonianPathAdjEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    {p : DirectedHamiltonianPath (completeMultipartiteGraph V) //
        (completeMultipartiteGraph V).Adj p.2.1 p.1} ≃
      (circularSmirnovWords (fun i ↦ Fintype.card (V i))) ×
        (Π i, Fin (Fintype.card (V i)) ≃ V i) :=
  let n : ι → ℕ := fun i ↦ Fintype.card (V i)
  let e1 :
      {p : DirectedHamiltonianPath (completeMultipartiteGraph V) //
          (completeMultipartiteGraph V).Adj p.2.1 p.1} ≃
        {x : (List.smirnovWords n) × (Π i, Fin (n i) ≃ V i) //
          x.1.1.head? ≠ x.1.1.getLast?} :=
    Equiv.subtypeEquiv (directedHamiltonianPathEquiv V) fun p ↦ by
      rw [directedHamiltonianPathEquiv_fst_head? V p,
        directedHamiltonianPathEquiv_fst_getLast? V p]
      simp [comap_adj, top_adj, eq_comm]
  let e2 :
      {x : (List.smirnovWords n) × (Π i, Fin (n i) ≃ V i) //
          x.1.1.head? ≠ x.1.1.getLast?} ≃
        (circularSmirnovWords n) × (Π i, Fin (n i) ≃ V i) :=
    { toFun := fun ⟨⟨c, φ⟩, hc⟩ ↦
        (⟨c.1, (mem_circularSmirnovWords_iff n c.1).mpr
          ⟨((List.mem_smirnovWords_iff n c.1).mp c.2).1,
            ((List.mem_smirnovWords_iff n c.1).mp c.2).2, hc⟩⟩, φ)
      invFun := fun ⟨c, φ⟩ ↦
        ⟨(⟨c.1, (List.mem_smirnovWords_iff n c.1).mpr
          ⟨((mem_circularSmirnovWords_iff n c.1).mp c.2).1,
            ((mem_circularSmirnovWords_iff n c.1).mp c.2).2.1⟩⟩, φ),
          ((mem_circularSmirnovWords_iff n c.1).mp c.2).2.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  e1.trans e2

@[simp]
theorem directedHamiltonianPathAdjEquiv_apply_fst_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)]
    (p : {p : DirectedHamiltonianPath (completeMultipartiteGraph V) //
      (completeMultipartiteGraph V).Adj p.2.1 p.1}) :
    (directedHamiltonianPathAdjEquiv V p).1.1 = p.1.2.2.1.support.map Sigma.fst := by
  simp [directedHamiltonianPathAdjEquiv]

end PathBijection

end completeMultipartiteGraph

end Papers.arxiv_2610_06644

end

@[expose] public section

namespace Papers.arxiv_2610_06644

namespace completeMultipartiteGraph

section Enumeration

private theorem card_pi_equiv_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] :
    Fintype.card (Π i, Fin (Fintype.card (V i)) ≃ V i) = ∏ i, (Fintype.card (V i))! := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_equiv (Fintype.equivFin (V i)).symm, Fintype.card_fin]

/-- Exact natural-number count of directed Hamiltonian paths in `completeMultipartiteGraph V`:
the product of the Smirnov word count and the factorials of the part sizes. -/
theorem card_directedHamiltonianPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    Fintype.card (DirectedHamiltonianPath (completeMultipartiteGraph V)) =
      #(List.smirnovWords (fun i ↦ Fintype.card (V i))) * ∏ i, (Fintype.card (V i))! := by
  rw [Fintype.card_congr (directedHamiltonianPathEquiv V), Fintype.card_prod, Fintype.card_coe,
    card_pi_equiv_fin V]

/-- Integer closed-form count of directed Hamiltonian paths in `completeMultipartiteGraph V` in
terms of `smirnovFormula`. -/
theorem card_directedHamiltonianPath_eq_smirnovFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    (Fintype.card (DirectedHamiltonianPath (completeMultipartiteGraph V)) : ℤ) =
      smirnovFormula (fun i ↦ Fintype.card (V i)) *
        ∏ i, ((Fintype.card (V i))! : ℤ) := by
  have hn : ∀ i, 1 ≤ Fintype.card (V i) := fun i ↦ Fintype.card_pos
  have hcard := congrArg (Nat.cast (R := ℤ)) (card_directedHamiltonianPath V)
  rw [Nat.cast_mul, card_smirnovWords_eq_smirnovFormula hn, Nat.cast_prod] at hcard
  exact hcard

/-- Specialization of `card_directedHamiltonianPath_eq_smirnovFormula` to `m` nonempty partite
sets indexed by `Fin m` with `1 ≤ m`. -/
theorem card_directedHamiltonianPath_fin {m : ℕ} (hm : 1 ≤ m)
    (V : Fin m → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] :
    (Fintype.card (DirectedHamiltonianPath (completeMultipartiteGraph V)) : ℤ) =
      smirnovFormula (fun i ↦ Fintype.card (V i)) *
        ∏ i, ((Fintype.card (V i))! : ℤ) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact card_directedHamiltonianPath_eq_smirnovFormula V

/-- Exact natural-number count of cycle-closing directed Hamiltonian paths in
`completeMultipartiteGraph V` via `tildeSmirnov`. -/
theorem card_directedHamiltonianPathAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Nonempty ι] [∀ i, Nonempty (V i)] :
    Fintype.card {p : DirectedHamiltonianPath (completeMultipartiteGraph V) //
        (completeMultipartiteGraph V).Adj p.2.1 p.1} =
      tildeSmirnov (fun i ↦ Fintype.card (V i)) *
        ∏ i, (Fintype.card (V i))! := by
  rw [Fintype.card_congr (directedHamiltonianPathAdjEquiv V), Fintype.card_prod, Fintype.card_coe,
    tildeSmirnov_def, card_pi_equiv_fin V]

end Enumeration

section Witness

/-- Concrete enumeration on the tripartite graph `K_{1, 2, 1}` with part sizes `(1, 2, 1)`:
there are `12` directed Hamiltonian paths. -/
theorem card_directedHamiltonianPath_witness_121 :
    let V : Fin 3 → Type := ![Fin 1, Fin 2, Fin 1]
    let _ := (Fin.cases (inferInstance : Fintype (Fin 1))
      (Fin.cases (inferInstance : Fintype (Fin 2))
        (Fin.cases (inferInstance : Fintype (Fin 1)) fun i ↦ i.elim0)) :
      ∀ i, Fintype (V i))
    let _ := (Fin.cases (inferInstance : DecidableEq (Fin 1))
      (Fin.cases (inferInstance : DecidableEq (Fin 2))
        (Fin.cases (inferInstance : DecidableEq (Fin 1)) fun i ↦ i.elim0)) :
      ∀ i, DecidableEq (V i))
    Fintype.card (DirectedHamiltonianPath (completeMultipartiteGraph V)) = 12 := by
  intro V _ _
  have hne : ∀ i : Fin 3, Nonempty (V i) :=
    Fin.cases ⟨(0 : Fin 1)⟩ (Fin.cases ⟨(0 : Fin 2)⟩ (Fin.cases ⟨(0 : Fin 1)⟩ fun i ↦ i.elim0))
  have hcard_eq : (fun i : Fin 3 ↦ Fintype.card (V i)) = ![1, 2, 1] := by
    ext i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0)) i
  rw [card_directedHamiltonianPath V, hcard_eq, List.card_smirnovWords_witness_one_two_one,
    Fin.prod_univ_three]
  decide

end Witness

end completeMultipartiteGraph

/-- Directed Hamiltonian path count for any finite nonempty graph satisfying
`SimpleGraph.IsCompleteMultipartite`, expressed in terms of its canonical partite quotient. -/
theorem IsCompleteMultipartite.card_directedHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite)
    [Fintype (Quotient hG.setoid)] [DecidableEq (Quotient hG.setoid)]
    [∀ c : Quotient hG.setoid, Fintype {x // hG.setoid.r c.out x}] :
    Fintype.card (DirectedHamiltonianPath G) =
      #(List.smirnovWords (fun c : Quotient hG.setoid ↦
        Fintype.card {x // hG.setoid.r c.out x})) *
        ∏ c : Quotient hG.setoid, (Fintype.card {x // hG.setoid.r c.out x})! := by
  classical
  let V : Quotient hG.setoid → Type _ := fun c ↦ {x // hG.setoid.r c.out x}
  have : Nonempty (Quotient hG.setoid) := Nonempty.map (Quotient.mk hG.setoid) ‹Nonempty α›
  have : ∀ c : Quotient hG.setoid, Nonempty (V c) := fun c ↦ ⟨⟨c.out, hG.setoid.refl _⟩⟩
  rw [card_directedHamiltonianPath_iso hG.iso]
  exact completeMultipartiteGraph.card_directedHamiltonianPath V

end Papers.arxiv_2610_06644
