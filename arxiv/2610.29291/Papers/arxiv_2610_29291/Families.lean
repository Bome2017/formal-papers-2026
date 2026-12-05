module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.WideStructure
public import PaperLib.Combinatorics.Young.NearBalanced
public import PaperLib.Combinatorics.Young.RowLens

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring

/-!
# Latin Fillings on Families of Wide Partitions

Constructive and list-coloring proofs that three large families of wide partitions are Latin,
together with the symmetric Latin tableau odd-part obstruction and non-sufficiency witness from
Section 3 of Daugherty et al. (`arXiv:2610.29291`).

## Main declarations

- `Papers.arxiv_2610_29291.isLatin_of_colLen_le_rowLen_last`: **Theorem 3.1** (`thm:fat`),
  every squarish partition (`lam.colLen 0 ≤ lam.rowLen (lam.colLen 0 - 1)`) is Latin via
  Borodin–Kostochka–Woodall edge list coloring.
- `Papers.arxiv_2610_29291.isLatin_of_repeated_part_exists_gap`: **Theorem 3.2**
  (`thm:wide-strict-rep`), partitions with one repeated part `p` and a gap `m < p` avoiding
  `m` and `m + p` are Latin and wide.
- `Papers.arxiv_2610_29291.isLatin_of_gcd_ge_maxMult`: **Theorem 3.4** (`thm:gcd-mult`),
  partitions whose gcd `w` is at least the maximum part multiplicity are Latin and wide.
- `Papers.arxiv_2610_29291.scaleDiagram`,
  `Papers.arxiv_2610_29291.isLatin_scaleDiagram_of_maxMult_le`: **Corollary 3.6**, scaling
  any diagram `μ` by `w ≥ maxMult μ` yields a Latin wide partition.
- `Papers.arxiv_2610_29291.IsSymmetricLatinTableau`,
  `Papers.arxiv_2610_29291.card_odd_parts_le_durfeeLen_of_symmetric`: **Proposition 3.7**
  (`prop:symfill`), the number of odd parts of a self-conjugate diagram with a symmetric Latin
  filling is at most its Durfee size, with non-sufficiency witness `(7, 7, 5, 5, 4, 2, 2)`.

## Source correspondence

Corresponds to Section 3 of Daugherty et al. (`arXiv:2610.29291`).
-/

@[expose] public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsWide IsLatin LatinTableau IsLowerSubpartition
  isLowerSubpartition_iff_eraseFirstRow_iterate)

/-! ### Theorem 3.1: Squarish Partitions via Borodin–Kostochka–Woodall -/

/-- Every squarish Young diagram `lam` satisfying `lam.colLen 0 ≤ lam.rowLen (lam.colLen 0 - 1)`
is Latin. -/
theorem isLatin_of_colLen_le_rowLen_last {lam : YoungDiagram}
    (h : lam.colLen 0 ≤ lam.rowLen (lam.colLen 0 - 1)) : IsLatin lam := by
  classical
  rcases Nat.eq_zero_or_pos (lam.colLen 0) with hcol0 | hcol_pos
  · have hbot : lam = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [YoungDiagram.rowLen_bot, YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)])
    subst hbot
    exact YoungDiagram.isLatin_iff.mpr ⟨LatinTableau.mkOfRowIcc (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
      (fun _ _ hij ↦ absurd hij (YoungDiagram.notMem_bot _))
      (fun _ _ h₁ ↦ absurd h₁ (YoungDiagram.notMem_bot _))
      (fun _ _ h₁ ↦ absurd h₁ (YoungDiagram.notMem_bot _))⟩
  set ℓ := lam.colLen 0
  set m := lam.rowLen 0
  let V := Fin ℓ ⊕ Fin m
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl i, Sum.inr j => (i.val, j.val) ∈ lam
        | Sum.inr j, Sum.inl i => (i.val, j.val) ∈ lam
        | _, _ => False
      symm := ⟨fun u v huv ↦ by cases u <;> cases v <;> simp_all⟩
      loopless := ⟨fun u hu ↦ by cases u <;> simp at hu⟩ }
  have hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := Set.disjoint_left.mpr fun x ⟨i, hi⟩ ⟨j, hj⟩ ↦ nomatch hi.trans hj.symm
      mem_of_adj := fun {u v} huv ↦ by
        rcases u with i | j <;> rcases v with i' | j'
        · simp [G] at huv
        · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
        · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
        · simp [G] at huv }
  have hdeg_inl : ∀ i : Fin ℓ, G.degree (Sum.inl i) = lam.rowLen i.val := fun i ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_range (lam.rowLen i.val)]
    refine Finset.card_bij (fun v _ ↦ Sum.elim (fun _ ↦ 0) Fin.val v)
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hv
      rcases v with i' | j
      · simp [G] at hv
      · exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp hv)
    · rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
      rcases v₁ with _ | j₁
      · simp [G] at hv₁
      · rcases v₂ with _ | j₂
        · simp [G] at hv₂
        · exact congrArg Sum.inr (Fin.ext heq)
    · have hj_lt : j < lam.rowLen i.val := Finset.mem_range.mp hj
      have hj_m : j < m := hj_lt.trans_le (lam.rowLen_anti 0 i.val i.val.zero_le)
      exact ⟨Sum.inr ⟨j, hj_m⟩,
        (SimpleGraph.mem_neighborFinset G _ _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj_lt),
        rfl⟩
  have hdeg_inr : ∀ j : Fin m, G.degree (Sum.inr j) = lam.colLen j.val := fun j ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_range (lam.colLen j.val)]
    refine Finset.card_bij (fun v _ ↦ Sum.elim Fin.val (fun _ ↦ 0) v)
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun i hi ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hv
      rcases v with i | j'
      · exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hv)
      · simp [G] at hv
    · rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
      rcases v₁ with i₁ | _
      · rcases v₂ with i₂ | _
        · exact congrArg Sum.inl (Fin.ext heq)
        · simp [G] at hv₂
      · simp [G] at hv₁
    · have hi_lt : i < lam.colLen j.val := Finset.mem_range.mp hi
      have hi_l : i < ℓ := hi_lt.trans_le (lam.colLen_anti 0 j.val j.val.zero_le)
      exact ⟨Sum.inl ⟨i, hi_l⟩,
        (SimpleGraph.mem_neighborFinset G _ _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hi_lt),
        rfl⟩
  let rowOf : G.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun u v ↦ match u, v with
      | Sum.inl i, Sum.inr _ => i.val
      | Sum.inr _, Sum.inl i => i.val
      | _, _ => 0,
      fun u v ↦ by cases u <;> cases v <;> rfl⟩ e.val
  have hrowOf_eq : ∀ (i : Fin ℓ) (j : Fin m) (he : G.Adj (Sum.inl i) (Sum.inr j)),
      rowOf ⟨s(Sum.inl i, Sum.inr j), he⟩ = i.val := fun _ _ _ ↦ rfl
  let L : G.edgeSet → Finset ℕ := fun e ↦ Finset.Icc 1 (lam.rowLen (rowOf e))
  have hL : ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
      max (G.degree u) (G.degree v) ≤ (L e).card := fun e u v heq ↦ by
    have hadj : G.Adj u v := by
      have hm : (e : Sym2 V) ∈ G.edgeSet := e.2
      rwa [heq] at hm
    have hcard_L : (L e).card = lam.rowLen (rowOf e) := by
      simp only [L, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hcard_L]
    rcases u with i | j <;> rcases v with i' | j'
    · simp [G] at hadj
    · have hrow_eq : rowOf e = i.val := by simp [rowOf, heq]
      rw [hrow_eq, hdeg_inl i, hdeg_inr j']
      have hle_col : lam.colLen j'.val ≤ ℓ := lam.colLen_anti 0 j'.val j'.val.zero_le
      have hle_row : lam.rowLen (ℓ - 1) ≤ lam.rowLen i.val :=
        lam.rowLen_anti i.val (ℓ - 1) (by omega)
      exact max_le le_rfl (hle_col.trans (h.trans hle_row))
    · have hrow_eq : rowOf e = i'.val := by simp [rowOf, heq]
      rw [hrow_eq, hdeg_inr j, hdeg_inl i']
      have hle_col : lam.colLen j.val ≤ ℓ := lam.colLen_anti 0 j.val j.val.zero_le
      have hle_row : lam.rowLen (ℓ - 1) ≤ lam.rowLen i'.val :=
        lam.rowLen_anti i'.val (ℓ - 1) (by omega)
      exact max_le (hle_col.trans (h.trans hle_row)) le_rfl
    · simp [G] at hadj
  obtain ⟨c, hcL, hcprop⟩ := hbip.exists_edge_list_coloring_of_max_degree_le L hL
  let val : ℕ → ℕ → ℕ := fun i j ↦
    if hmem : (i, j) ∈ lam then
      let i' : Fin ℓ := ⟨i, YoungDiagram.lt_colLen_zero_of_mem hmem⟩
      let j' : Fin m := ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
        (lam.rowLen_anti 0 i i.zero_le)⟩
      c ⟨s(Sum.inl i', Sum.inr j'), hmem⟩
    else 0
  rw [YoungDiagram.isLatin_iff]
  refine ⟨LatinTableau.mkOfRowIcc val
    (fun i j hij ↦ by simp only [val, hij, ↓reduceDIte])
    (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)⟩
  · simp only [val, hij, ↓reduceDIte]
    have hmem_L := hcL ⟨s(Sum.inl ⟨i, YoungDiagram.lt_colLen_zero_of_mem hij⟩,
      Sum.inr ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hij).trans_le
        (lam.rowLen_anti 0 i i.zero_le)⟩), hij⟩
    simpa only [L, hrowOf_eq] using hmem_L
  · change (i, j₁) ∈ lam at hj₁
    change (i, j₂) ∈ lam at hj₂
    simp only [val, hj₁, hj₂, ↓reduceDIte] at heq
    by_contra hne
    let i' : Fin ℓ := ⟨i, YoungDiagram.lt_colLen_zero_of_mem hj₁⟩
    let j₁' : Fin m := ⟨j₁, (YoungDiagram.mem_iff_lt_rowLen.mp hj₁).trans_le
      (lam.rowLen_anti 0 i i.zero_le)⟩
    let j₂' : Fin m := ⟨j₂, (YoungDiagram.mem_iff_lt_rowLen.mp hj₂).trans_le
      (lam.rowLen_anti 0 i i.zero_le)⟩
    let e₁ : G.edgeSet := ⟨s(Sum.inl i', Sum.inr j₁'), hj₁⟩
    let e₂ : G.edgeSet := ⟨s(Sum.inl i', Sum.inr j₂'), hj₂⟩
    have he_ne : e₁ ≠ e₂ := by
      intro hEq
      have hsym : s(Sum.inl i', Sum.inr j₁') = s(Sum.inl i', Sum.inr j₂') :=
        congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne (congrArg Fin.val (Sum.inr.inj h2))
      · exact absurd h1 (by simp)
    have hline : G.lineGraph.Adj e₁ e₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he_ne, Sum.inl i', by simp [e₁], by simp [e₂]⟩
    exact (SimpleGraph.isProperEdgeColoring_iff.mp hcprop hline) heq
  · change (i₁, j) ∈ lam at hi₁
    change (i₂, j) ∈ lam at hi₂
    simp only [val, hi₁, hi₂, ↓reduceDIte] at heq
    by_contra hne
    let j' : Fin m := ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hi₁).trans_le
      (lam.rowLen_anti 0 i₁ i₁.zero_le)⟩
    let i₁' : Fin ℓ := ⟨i₁, YoungDiagram.lt_colLen_zero_of_mem hi₁⟩
    let i₂' : Fin ℓ := ⟨i₂, YoungDiagram.lt_colLen_zero_of_mem hi₂⟩
    let e₁ : G.edgeSet := ⟨s(Sum.inl i₁', Sum.inr j'), hi₁⟩
    let e₂ : G.edgeSet := ⟨s(Sum.inl i₂', Sum.inr j'), hi₂⟩
    have he_ne : e₁ ≠ e₂ := by
      intro hEq
      have hsym : s(Sum.inl i₁', Sum.inr j') = s(Sum.inl i₂', Sum.inr j') :=
        congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Fin.val (Sum.inl.inj h1))
      · exact absurd h1 (by simp)
    have hline : G.lineGraph.Adj e₁ e₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he_ne, Sum.inr j', by simp [e₁], by simp [e₂]⟩
    exact (SimpleGraph.isProperEdgeColoring_iff.mp hcprop hline) heq

/-! ### Theorem 3.2: Nearly-Strict Partitions with One Repeated Part -/

/-- Suppose `lam` has a repeated positive part `lam.rowLen r = lam.rowLen (r + 1) = p` with
`r + 1 < lam.colLen 0` and all other positive row lengths strictly decreasing. If some
`0 < m < p` is such that neither `m` nor `m + p` is a row length of `lam`, then `lam` is Latin.
-/
theorem isLatin_of_repeated_part_exists_gap {lam : YoungDiagram} {r p m : ℕ}
    (hr : r + 1 < lam.colLen 0) (hp0 : lam.rowLen r = p) (hp1 : lam.rowLen (r + 1) = p)
    (hstrict : ∀ i₁ i₂ : ℕ, i₁ < i₂ → (i₂, 0) ∈ lam → ¬ (i₁ = r ∧ i₂ = r + 1) →
      lam.rowLen i₂ < lam.rowLen i₁)
    (hm_pos : 0 < m) (hm_lt : m < p)
    (hm_miss : ∀ j : ℕ, lam.rowLen j ≠ m) (hmp_miss : ∀ j : ℕ, lam.rowLen j ≠ m + p) :
    IsLatin lam := by
  have hdiff_ne : ∀ x₁ x₂ : ℕ, x₁ < x₂ → (x₂, 0) ∈ lam → x₁ ≠ r → x₂ ≠ r →
      lam.rowLen x₂ < lam.rowLen x₁ := fun x₁ x₂ h12 hx₂ hne1 _ ↦
    hstrict x₁ x₂ h12 hx₂ (fun ⟨h, _⟩ ↦ hne1 h)
  let val : ℕ → ℕ → ℕ := fun i j ↦
    if (i, j) ∈ lam then
      if i = r then (if j < m then m - j else p + m - j) else lam.rowLen i - j
    else 0
  rw [YoungDiagram.isLatin_iff]
  refine ⟨LatinTableau.mkOfRowIcc val
    (fun i j hij ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hij)
    (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)⟩
  · simp only [val, hij, ↓reduceIte]
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte, hp0, Finset.mem_Icc] at hlt ⊢
      split_ifs <;> omega
    · simp only [hir, ↓reduceIte, Finset.mem_Icc]
      omega
  · change (i, j₁) ∈ lam at hj₁
    change (i, j₂) ∈ lam at hj₂
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
    simp only [val, hj₁, hj₂, ↓reduceIte] at heq
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte] at heq
      rw [hp0] at h1 h2
      split_ifs at heq <;> omega
    · simp only [hir, ↓reduceIte] at heq
      omega
  · change (i₁, j) ∈ lam at hi₁
    change (i₂, j) ∈ lam at hi₂
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hi₁
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
    simp only [val, hi₁, hi₂, ↓reduceIte] at heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · by_cases h1r : i₁ = r
      · have hi₂_ne : i₂ ≠ r := by omega
        simp only [h1r, ↓reduceIte, hi₂_ne] at heq
        by_cases hj : j < m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h] at heq
          exact absurd (by omega : lam.rowLen i₂ = m) (hm_miss i₂)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at heq
          exact absurd (by omega : lam.rowLen i₂ = m + p) (hmp_miss i₂)
      · by_cases h2r : i₂ = r
        · simp only [h1r, h2r, ↓reduceIte] at heq
          by_cases hj : j < m
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h] at heq
            exact absurd (by omega : lam.rowLen i₁ = m) (hm_miss i₁)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at heq
            exact absurd (by omega : lam.rowLen i₁ = m + p) (hmp_miss i₁)
        · simp only [h1r, h2r, ↓reduceIte] at heq
          have hmem2 : (i₂, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          have := hdiff_ne i₁ i₂ hlt hmem2 h1r h2r
          omega
    · rfl
    · by_cases h2r : i₂ = r
      · have hi₁_ne : i₁ ≠ r := by omega
        simp only [h2r, ↓reduceIte, hi₁_ne] at heq
        by_cases hj : j < m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h] at heq
          exact absurd (by omega : lam.rowLen i₁ = m) (hm_miss i₁)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at heq
          exact absurd (by omega : lam.rowLen i₁ = m + p) (hmp_miss i₁)
      · by_cases h1r : i₁ = r
        · simp only [h1r, h2r, ↓reduceIte] at heq
          by_cases hj : j < m
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h] at heq
            exact absurd (by omega : lam.rowLen i₂ = m) (hm_miss i₂)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at heq
            exact absurd (by omega : lam.rowLen i₂ = m + p) (hmp_miss i₂)
        · simp only [h1r, h2r, ↓reduceIte] at heq
          have hmem1 : (i₁, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          have := hdiff_ne i₂ i₁ hgt hmem1 h2r h1r
          omega

/-- If `lam` satisfies the repeated-part and gap-avoidance hypotheses of
`isLatin_of_repeated_part_exists_gap`, then `lam` is wide. -/
theorem isWide_of_repeated_part_exists_gap {lam : YoungDiagram} {r p m : ℕ}
    (hr : r + 1 < lam.colLen 0) (hp0 : lam.rowLen r = p) (hp1 : lam.rowLen (r + 1) = p)
    (hstrict : ∀ i₁ i₂ : ℕ, i₁ < i₂ → (i₂, 0) ∈ lam → ¬ (i₁ = r ∧ i₂ = r + 1) →
      lam.rowLen i₂ < lam.rowLen i₁)
    (hm_pos : 0 < m) (hm_lt : m < p)
    (hm_miss : ∀ j : ℕ, lam.rowLen j ≠ m) (hmp_miss : ∀ j : ℕ, lam.rowLen j ≠ m + p) :
    IsWide lam :=
  (isLatin_of_repeated_part_exists_gap hr hp0 hp1 hstrict hm_pos hm_lt hm_miss hmp_miss).isWide

/-- If `lam` is wide and has a repeated positive part `lam.rowLen r = lam.rowLen (r + 1) = p`,
then there exists `0 < m < p` not occurring as a row length of `lam`. -/
theorem exists_gap_lt_of_isWide_repeated {lam : YoungDiagram} (hwide : IsWide lam)
    {r p : ℕ} (hr : r + 1 < lam.colLen 0) (hp0 : lam.rowLen r = p) (hp1 : lam.rowLen (r + 1) = p) :
    ∃ m : ℕ, 0 < m ∧ m < p ∧ ∀ j : ℕ, lam.rowLen j ≠ m := by
  by_contra! hall
  have hp_pos : 0 < p := by
    rw [← hp1]
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr)
  let ν : YoungDiagram := (YoungDiagram.eraseFirstRow^[r]) lam
  have hν_lower : IsLowerSubpartition ν lam :=
    isLowerSubpartition_iff_eraseFirstRow_iterate.mpr ⟨r, rfl⟩
  have hν_row : ∀ i, ν.rowLen i = lam.rowLen (i + r) := fun i ↦ by
    change ((YoungDiagram.eraseFirstRow^[r]) lam).rowLen i = lam.rowLen (i + r)
    clear hν_lower hr hp0 hp1
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', YoungDiagram.rowLen_eraseFirstRow, ih]
      congr 1
      omega
  have hν_wide : IsWide ν := hwide.isLowerSubpartition hν_lower
  have hle := hν_wide.colLen_zero_le_rowLen_zero
  have hν_row0 : ν.rowLen 0 = p := by rw [hν_row, zero_add, hp0]
  have hmaps : ∀ m ∈ Finset.Ico 1 p,
      ∃ j : ℕ, r + 1 < j ∧ lam.rowLen j = m := fun m hm ↦ by
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hmp⟩
    obtain ⟨j, hj⟩ := hall m hm1 hmp
    refine ⟨j, ?_, hj⟩
    by_contra! hj_le
    have hge : p ≤ lam.rowLen j := by
      rcases Nat.lt_trichotomy j r with hlt | rfl | hgt
      · exact hp0 ▸ lam.rowLen_anti j r hlt.le
      · omega
      · have hj1 : j = r + 1 := by omega
        rw [hj1, hp1]
    omega
  have hcard_ge : p - 1 ≤ ν.colLen 0 - 2 := by
    let g : ℕ → ℕ :=
      fun m ↦ if hm : m ∈ Finset.Ico 1 p then Classical.choose (hmaps m hm) - r else 0
    have hinj : Set.InjOn g (Finset.Ico 1 p : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe] at hm₁ hm₂
      have h1 := Classical.choose_spec (hmaps m₁ hm₁)
      have h2 := Classical.choose_spec (hmaps m₂ hm₂)
      simp only [g, hm₁, hm₂, ↓reduceDIte] at heq
      have hjeq : Classical.choose (hmaps m₁ hm₁) = Classical.choose (hmaps m₂ hm₂) := by omega
      rw [← h1.2, ← h2.2, hjeq]
    have hsub : (Finset.Ico 1 p).image g ⊆ Finset.Ico 2 (ν.colLen 0) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      have hspec := Classical.choose_spec (hmaps m hm)
      have hm1 := (Finset.mem_Ico.mp hm).1
      simp only [g, hm, ↓reduceDIte]
      have hpos : 0 < ν.rowLen (Classical.choose (hmaps m hm) - r) := by
        rw [hν_row, Nat.sub_add_cancel (by omega), hspec.2]
        exact hm1
      have hcol := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      exact Finset.mem_Ico.mpr ⟨by omega, hcol⟩
    have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
    simpa using hcard
  have h2_le : 2 ≤ ν.colLen 0 := by
    have hpos : 0 < ν.rowLen 1 := by rw [hν_row, add_comm 1 r, hp1]; exact hp_pos
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
    omega
  omega

/-! ### Theorem 3.4 & Corollary 3.6: GCD ≥ Maximum Multiplicity -/

/-- If `w > 0` divides every row length `lam.rowLen i` and every positive part `k > 0` has
multiplicity `lam.rowMult k ≤ w`, then `lam` is Latin. -/
theorem isLatin_of_gcd_ge_maxMult {lam : YoungDiagram} {w : ℕ} (hw : 0 < w)
    (hdvd : ∀ i : ℕ, w ∣ lam.rowLen i)
    (hmult : ∀ k : ℕ, 0 < k → lam.rowMult k ≤ w) : IsLatin lam := by
  classical
  let belowCount : ℕ → ℕ := fun i ↦
    ((Finset.Ico (i + 1) (lam.colLen 0)).filter fun h ↦ lam.rowLen h = lam.rowLen i).card
  have hbelow_lt : ∀ i : ℕ, i < lam.colLen 0 → belowCount i < w := fun i hi ↦ by
    have hlen_pos : 0 < lam.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have hsub : insert i ((Finset.Ico (i + 1) (lam.colLen 0)).filter
        fun h ↦ lam.rowLen h = lam.rowLen i) ⊆
        (Finset.range (lam.colLen 0)).filter fun h ↦ lam.rowLen h = lam.rowLen i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩
      · rcases Finset.mem_filter.mp hx' with ⟨hxIco, hxeq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hxIco).2, hxeq⟩
    have hnot : i ∉ (Finset.Ico (i + 1) (lam.colLen 0)).filter
        fun h ↦ lam.rowLen h = lam.rowLen i := fun hmem ↦ by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, ← YoungDiagram.rowMult_def] at hcard
    have hcard' : belowCount i + 1 ≤ w := hcard.trans (hmult (lam.rowLen i) hlen_pos)
    omega
  have hbelow_strict : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < lam.colLen 0 →
      lam.rowLen i₁ = lam.rowLen i₂ → belowCount i₂ < belowCount i₁ := fun i₁ i₂ h12 hi₂ heq ↦ by
    have hsub : insert i₂ ((Finset.Ico (i₂ + 1) (lam.colLen 0)).filter
        fun h ↦ lam.rowLen h = lam.rowLen i₂) ⊆
        (Finset.Ico (i₁ + 1) (lam.colLen 0)).filter fun h ↦ lam.rowLen h = lam.rowLen i₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h12, hi₂⟩, heq.symm⟩
      · rcases Finset.mem_filter.mp hx' with ⟨hxIco, hxeq⟩
        rcases Finset.mem_Ico.mp hxIco with ⟨hx1, hx2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hx2⟩, hxeq.trans heq.symm⟩
    have hnot : i₂ ∉ (Finset.Ico (i₂ + 1) (lam.colLen 0)).filter
        fun h ↦ lam.rowLen h = lam.rowLen i₂ := fun hmem ↦ by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    exact hcard
  have add_mod_inj_left : ∀ c a b : ℕ, a < w → b < w →
      (c + a) % w = (c + b) % w → a = b := fun c a b ha hb heqm ↦ by
    rw [Nat.add_mod c a w, Nat.add_mod c b w, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heqm
    have hc := Nat.mod_lt c hw
    have mod_lt2 : ∀ x : ℕ, x < 2 * w → x % w = if x < w then x else x - w := fun x hx ↦ by
      split_ifs with hxw
      · exact Nat.mod_eq_of_lt hxw
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha' : (c % w + a) % w = if c % w + a < w then c % w + a else c % w + a - w :=
      mod_lt2 (c % w + a) (by omega)
    have hb' : (c % w + b) % w = if c % w + b < w then c % w + b else c % w + b - w :=
      mod_lt2 (c % w + b) (by omega)
    rw [ha', hb'] at heqm
    split_ifs at heqm <;> omega
  let val : ℕ → ℕ → ℕ := fun i j ↦
    if (i, j) ∈ lam then
      lam.rowLen i - w * (j / w + 1) + 1 + (belowCount i + j % w) % w
    else 0
  rw [YoungDiagram.isLatin_iff]
  refine ⟨LatinTableau.mkOfRowIcc val
    (fun i j hij ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm hij)
    (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)⟩
  · have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
    obtain ⟨q, hq⟩ := hdvd i
    have hdiv_lt : j / w < q := by
      rw [hq] at hlt
      exact (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact hlt)
    have hw_le : w * (j / w + 1) ≤ lam.rowLen i := by
      rw [hq]
      exact Nat.mul_le_mul_left w hdiv_lt
    have hw_ge : w ≤ w * (j / w + 1) := Nat.le_mul_of_pos_right w (Nat.succ_pos _)
    have hmod_lt : (belowCount i + j % w) % w < w := Nat.mod_lt _ hw
    simp only [val, hij, ↓reduceIte, Finset.mem_Icc]
    omega
  · change (i, j₁) ∈ lam at hj₁
    change (i, j₂) ∈ lam at hj₂
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
    obtain ⟨q, hq⟩ := hdvd i
    have hw1 : w * (j₁ / w + 1) ≤ lam.rowLen i := by
      rw [hq] at h1 ⊢
      exact Nat.mul_le_mul_left w ((Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact h1))
    have hw2 : w * (j₂ / w + 1) ≤ lam.rowLen i := by
      rw [hq] at h2 ⊢
      exact Nat.mul_le_mul_left w ((Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact h2))
    have hm1 : (belowCount i + j₁ % w) % w < w := Nat.mod_lt _ hw
    have hm2 : (belowCount i + j₂ % w) % w < w := Nat.mod_lt _ hw
    simp only [val, hj₁, hj₂, ↓reduceIte] at heq
    rcases lt_trichotomy (j₁ / w) (j₂ / w) with hlt | hdiv_eq | hgt
    · have hmul : w * (j₁ / w + 1) + w ≤ w * (j₂ / w + 1) := by
        calc w * (j₁ / w + 1) + w = w * (j₁ / w + 2) := by ring
          _ ≤ w * (j₂ / w + 1) := Nat.mul_le_mul_left w (by omega)
      omega
    · have hmod_eq : (belowCount i + j₁ % w) % w = (belowCount i + j₂ % w) % w := by
        rw [hdiv_eq] at heq
        omega
      have hs_eq : j₁ % w = j₂ % w :=
        add_mod_inj_left (belowCount i) (j₁ % w) (j₂ % w) (Nat.mod_lt j₁ hw) (Nat.mod_lt j₂ hw)
          hmod_eq
      rw [← Nat.div_add_mod j₁ w, ← Nat.div_add_mod j₂ w, hdiv_eq, hs_eq]
    · have hmul : w * (j₂ / w + 1) + w ≤ w * (j₁ / w + 1) := by
        calc w * (j₂ / w + 1) + w = w * (j₂ / w + 2) := by ring
          _ ≤ w * (j₁ / w + 1) := Nat.mul_le_mul_left w (by omega)
      omega
  · change (i₁, j) ∈ lam at hi₁
    change (i₂, j) ∈ lam at hi₂
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hi₁
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
    obtain ⟨q₁, hq₁⟩ := hdvd i₁
    obtain ⟨q₂, hq₂⟩ := hdvd i₂
    have hw1 : w * (j / w + 1) ≤ lam.rowLen i₁ := by
      rw [hq₁] at h1 ⊢
      exact Nat.mul_le_mul_left w ((Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact h1))
    have hw2 : w * (j / w + 1) ≤ lam.rowLen i₂ := by
      rw [hq₂] at h2 ⊢
      exact Nat.mul_le_mul_left w ((Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact h2))
    have hm1 : (belowCount i₁ + j % w) % w < w := Nat.mod_lt _ hw
    have hm2 : (belowCount i₂ + j % w) % w < w := Nat.mod_lt _ hw
    simp only [val, hi₁, hi₂, ↓reduceIte] at heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · rcases eq_or_lt_of_le (lam.rowLen_anti i₁ i₂ hlt.le) with hrow_eq | hrow_lt
      · have hc₁ := YoungDiagram.lt_colLen_zero_of_mem hi₁
        have hc₂ := YoungDiagram.lt_colLen_zero_of_mem hi₂
        have hb_lt := hbelow_strict i₁ i₂ hlt hc₂ hrow_eq.symm
        have ha_w := hbelow_lt i₂ hc₂
        have hb_w := hbelow_lt i₁ hc₁
        have hmeq : (j % w + belowCount i₁) % w = (j % w + belowCount i₂) % w := by
          rw [hrow_eq] at heq
          rw [add_comm (j % w) (belowCount i₁), add_comm (j % w) (belowCount i₂)]
          omega
        have := add_mod_inj_left (j % w) (belowCount i₁) (belowCount i₂) hb_w ha_w hmeq
        omega
      · have hq_lt : q₂ < q₁ := by
          rw [hq₁, hq₂] at hrow_lt
          exact (Nat.mul_lt_mul_left hw).mp hrow_lt
        have hgap : lam.rowLen i₂ + w ≤ lam.rowLen i₁ := by
          rw [hq₁, hq₂]
          calc w * q₂ + w = w * (q₂ + 1) := by ring
            _ ≤ w * q₁ := Nat.mul_le_mul_left w hq_lt
        omega
    · rfl
    · rcases eq_or_lt_of_le (lam.rowLen_anti i₂ i₁ hgt.le) with hrow_eq | hrow_lt
      · have hc₁ := YoungDiagram.lt_colLen_zero_of_mem hi₁
        have hc₂ := YoungDiagram.lt_colLen_zero_of_mem hi₂
        have hb_lt := hbelow_strict i₂ i₁ hgt hc₁ hrow_eq.symm
        have ha_w := hbelow_lt i₁ hc₁
        have hb_w := hbelow_lt i₂ hc₂
        have hmeq : (j % w + belowCount i₂) % w = (j % w + belowCount i₁) % w := by
          rw [hrow_eq] at heq
          rw [add_comm (j % w) (belowCount i₂), add_comm (j % w) (belowCount i₁)]
          omega
        have := add_mod_inj_left (j % w) (belowCount i₂) (belowCount i₁) hb_w ha_w hmeq
        omega
      · have hq_lt : q₁ < q₂ := by
          rw [hq₁, hq₂] at hrow_lt
          exact (Nat.mul_lt_mul_left hw).mp hrow_lt
        have hgap : lam.rowLen i₁ + w ≤ lam.rowLen i₂ := by
          rw [hq₁, hq₂]
          calc w * q₁ + w = w * (q₁ + 1) := by ring
            _ ≤ w * q₂ := Nat.mul_le_mul_left w hq_lt
        omega

/-- If `w > 0` divides every row length of `lam` and every positive part has multiplicity at
most `w`, then `lam` is wide. -/
theorem isWide_of_gcd_ge_maxMult {lam : YoungDiagram} {w : ℕ} (hw : 0 < w)
    (hdvd : ∀ i : ℕ, w ∣ lam.rowLen i)
    (hmult : ∀ k : ℕ, 0 < k → lam.rowMult k ≤ w) : IsWide lam :=
  (isLatin_of_gcd_ge_maxMult hw hdvd hmult).isWide

/-- Monotonicity helper for `scaleDiagram`. -/
theorem scaleDiagram_anti (w : ℕ) (μ : YoungDiagram) :
    Antitone (fun i : Fin (μ.colLen 0) ↦ w * μ.rowLen i.val) := fun a b hab ↦
  Nat.mul_le_mul_left w (μ.rowLen_anti a.val b.val (Fin.le_def.mp hab))

/-- Horizontal scaling `w * μ` of a Young diagram `μ` by a factor `w`. -/
def scaleDiagram (w : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (μ.colLen 0) ↦ w * μ.rowLen i.val)
    (scaleDiagram_anti w μ)

/-- Row `i` of `scaleDiagram w μ` has length `w * μ.rowLen i`. -/
theorem rowLen_scaleDiagram (w : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (scaleDiagram w μ).rowLen i = w * μ.rowLen i := by
  by_cases hi : i < μ.colLen 0
  · rw [scaleDiagram, YoungDiagram.rowLen_ofRowLensFin _ (scaleDiagram_anti w μ) ⟨i, hi⟩]
  · rw [scaleDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (scaleDiagram_anti w μ)
      (Nat.not_lt.mp hi), YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi), mul_zero]

/-- If `w > 0` is at least the multiplicity `μ.rowMult k` of every positive part `k > 0`, then
`scaleDiagram w μ` is Latin. -/
theorem isLatin_scaleDiagram_of_maxMult_le {μ : YoungDiagram} {w : ℕ} (hw : 0 < w)
    (hmult : ∀ k : ℕ, 0 < k → μ.rowMult k ≤ w) : IsLatin (scaleDiagram w μ) := by
  refine isLatin_of_gcd_ge_maxMult hw (fun i ↦ ⟨μ.rowLen i, rowLen_scaleDiagram w μ i⟩) ?_
  intro k hk
  by_cases hdvd : w ∣ k
  · obtain ⟨q, rfl⟩ := hdvd
    have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hk
    have hcol : (scaleDiagram w μ).colLen 0 = μ.colLen 0 := by
      refine eq_of_forall_lt_iff fun i ↦ ?_
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_scaleDiagram,
        ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      exact ⟨fun h ↦ Nat.pos_of_mul_pos_left h, fun h ↦ Nat.mul_pos hw h⟩
    have hq_le := hmult q hq_pos
    rw [YoungDiagram.rowMult_def] at hq_le ⊢
    rw [hcol]
    have hcongr : ((Finset.range (μ.colLen 0)).filter fun i ↦
        (scaleDiagram w μ).rowLen i = w * q) =
        (Finset.range (μ.colLen 0)).filter fun i ↦ μ.rowLen i = q := by
      ext i
      simp only [Finset.mem_filter, rowLen_scaleDiagram]
      exact and_congr_right fun _ ↦ Nat.mul_right_inj hw.ne'
    rw [hcongr]
    exact hq_le
  · have hzero : (scaleDiagram w μ).rowMult k = 0 := by
      rw [YoungDiagram.rowMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hrow⟩
      rw [rowLen_scaleDiagram] at hrow
      exact hdvd ⟨μ.rowLen i, hrow.symm⟩
    omega

/-- If `w > 0` is at least the multiplicity `μ.rowMult k` of every positive part `k > 0`, then
`scaleDiagram w μ` is wide. -/
theorem isWide_scaleDiagram_of_maxMult_le {μ : YoungDiagram} {w : ℕ} (hw : 0 < w)
    (hmult : ∀ k : ℕ, 0 < k → μ.rowMult k ≤ w) : IsWide (scaleDiagram w μ) :=
  (isLatin_scaleDiagram_of_maxMult_le hw hmult).isWide

/-! ### Proposition 3.7: Symmetric Latin Tableaux and Odd Parts -/

/-- A `LatinTableau lam` is **symmetric** if `T.val i j = T.val j i` for all `i, j`. -/
def IsSymmetricLatinTableau {lam : YoungDiagram} (T : LatinTableau lam) : Prop :=
  ∀ i j : ℕ, T.val i j = T.val j i

/-- If a self-conjugate Young diagram `lam` admits a symmetric Latin tableau `T`, then the number
of odd parts of `lam` is at most `lam.durfeeLen`. -/
theorem card_odd_parts_le_durfeeLen_of_symmetric {lam : YoungDiagram}
    (hself : lam.transpose = lam) {T : LatinTableau lam}
    (hsym : IsSymmetricLatinTableau T) :
    ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)).card ≤
      lam.durfeeLen := by
  have hodd_diag : ∀ i ∈ (Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i),
      ∃ d < lam.durfeeLen, T.val d d = i + 1 := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_col, hodd⟩
    have hcount := T.count_eq (i + 1) (Nat.succ_pos i)
    rw [Nat.add_sub_cancel, YoungDiagram.rowLen_transpose] at hcount
    have hcol_eq : lam.colLen i = lam.rowLen i := by
      rw [← YoungDiagram.rowLen_transpose, hself]
    rw [hcol_eq] at hcount
    let S := lam.cells.filter fun c ↦ T.val c.1 c.2 = i + 1
    let S_off := S.filter fun c ↦ c.1 ≠ c.2
    let S_diag := S.filter fun c ↦ c.1 = c.2
    have hS_split : S.card = S_off.card + S_diag.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun c ↦ c.1 = c.2)]
      rw [add_comm]
    have heven_off : Even S_off.card := by
      let S_lt := S_off.filter fun c ↦ c.1 < c.2
      let S_gt := S_off.filter fun c ↦ c.2 < c.1
      have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun c _ h1 h2 ↦ by omega
      have hunion : S_off = S_lt ∪ S_gt := by
        ext c
        simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, S_off]
        constructor
        · rintro ⟨hc, hne⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨⟨hc, hne⟩, h⟩
          · exact Or.inr ⟨⟨hc, hne⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hcard_eq : S_lt.card = S_gt.card := by
        refine Finset.card_bij (fun c _ ↦ (c.2, c.1)) (fun c hc ↦ ?_)
          (fun c₁ _ c₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
          (fun c hc ↦ ?_)
        · rcases Finset.mem_filter.mp hc with ⟨hc_off, h12⟩
          rcases Finset.mem_filter.mp hc_off with ⟨hcS, hne⟩
          rcases Finset.mem_filter.mp hcS with ⟨hc_lam, hc_val⟩
          rw [YoungDiagram.mem_cells] at hc_lam
          have hc_tr : (c.2, c.1) ∈ lam := by
            rw [← hself, YoungDiagram.mem_transpose]
            exact hc_lam
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hc_tr,
              by rw [hsym, hc_val]⟩, hne.symm⟩, h12⟩
        · rcases Finset.mem_filter.mp hc with ⟨hc_off, h21⟩
          rcases Finset.mem_filter.mp hc_off with ⟨hcS, hne⟩
          rcases Finset.mem_filter.mp hcS with ⟨hc_lam, hc_val⟩
          rw [YoungDiagram.mem_cells] at hc_lam
          have hc_tr : (c.2, c.1) ∈ lam := by
            rw [← hself, YoungDiagram.mem_transpose]
            exact hc_lam
          exact ⟨(c.2, c.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hc_tr,
              by rw [hsym, hc_val]⟩, hne.symm⟩, h21⟩, by ext <;> rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul]
      exact even_two_mul S_gt.card
    have hdiag_pos : 0 < S_diag.card := by
      by_contra h0
      have hdz : S_diag.card = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
      rw [hcount] at hS_split
      rw [hdz, add_zero] at hS_split
      rw [hS_split] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven_off
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hdiag_pos
    rcases Finset.mem_filter.mp hc with ⟨hcS, hceq⟩
    rcases Finset.mem_filter.mp hcS with ⟨hc_lam, hc_val⟩
    rw [YoungDiagram.mem_cells] at hc_lam
    have hdd : (c.1, c.1) ∈ lam := by
      rcases c with ⟨a, b⟩
      dsimp at hceq ⊢
      subst hceq
      exact hc_lam
    refine ⟨c.1, YoungDiagram.diag_mem_iff_lt_durfeeLen.mp hdd, ?_⟩
    rcases c with ⟨a, b⟩
    dsimp at hceq hc_val ⊢
    subst hceq
    exact hc_val
  let f : ℕ → ℕ := fun i ↦
    if h : i ∈ (Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i) then
      Classical.choose (hodd_diag i h)
    else 0
  have hinj : Set.InjOn f ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe] at hi₁ hi₂
    have h1 := Classical.choose_spec (hodd_diag i₁ hi₁)
    have h2 := Classical.choose_spec (hodd_diag i₂ hi₂)
    simp only [f, hi₁, hi₂, ↓reduceDIte] at heq
    have heq' := congrArg (fun d ↦ T.val d d) heq
    rw [h1.2, h2.2] at heq'
    omega
  have hsub : ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)).image f ⊆
      Finset.range lam.durfeeLen := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    simp only [f, hi, ↓reduceDIte]
    exact Finset.mem_range.mpr (Classical.choose_spec (hodd_diag i hi)).1
  have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  simpa using hcard

end Papers.arxiv_2610_29291
