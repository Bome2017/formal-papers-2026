module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Yang, Hong Bian, Xueliang Li, Zhixia
   Yang, Haizheng Yu, "The local antimagic (total) chromatic numbers of firecracker graphs and
   edge-corona product graphs", arXiv:2602.01562 (v1), https://arxiv.org/abs/2602.01562.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01562.FirecrackerDefs

/-!
# Local Antimagic Chromatic Number of Firecracker Graphs

This module formalizes the tree leaf lower bound and the exact determination of the local
antimagic chromatic number $\chi_{\mathrm{la}}(F_{n, k}) = n k - n + 1$ for every $(n, k)$-
firecracker graph $F_{n, k}$ with $2 \le n$ and $2 \le k$, together with the $n = 1$ star
boundary $\chi_{\mathrm{la}}(F_{1, k}) = k + 1$ ($2 \le k$).

## Main declarations

- `Papers.arxiv_2602_01562.tree_leafSet_ncard_add_one_le_localAntimagicChromaticNumber`:
  unconditional leaf lower bound $\ell(T) + 1 \le \chi_{\mathrm{la}}(T)$ in $\mathbb{N}_\infty$
  for every finite tree $T$ (covering $|V(T)| = 1$, $|V(T)| = 2$ where $\chi_{\mathrm{la}}(T) =
  \top$, and $3 \le |V(T)|$).
- `Papers.arxiv_2602_01562.tree_leaf_add_one_le_localAntimagicChromaticNumber`:
  finite-tree leaf lower bound on trees with $3 \le |V(T)|$.
- `Papers.arxiv_2602_01562.localAntimagicChromaticNumber_firecrackerGraph_one_left`:
  $\chi_{\mathrm{la}}(F_{1, k}) = k + 1$ for $2 \le k$.
- `Papers.arxiv_2602_01562.isLocalAntimagic_firecrackerGraph`:
  $F_{n, k}$ admits a local antimagic labeling whenever $2 \le n$ and $2 \le k$.
- `Papers.arxiv_2602_01562.localAntimagicChromaticNumber_firecrackerGraph`:
  $\chi_{\mathrm{la}}(F_{n, k}) = n k - n + 1$ for all $2 \le n$ and $2 \le k$.

## Source correspondence

Corresponds to `Antimagic.tex` (`arXiv:2602.01562v1`):
- Lines 125--126: leaf lower bound $\chi_{\mathrm{la}}(T) \ge \ell + 1$ for trees.
- Lines 137--138: boundary case $F_{1, k} \cong S_k$ with $\chi_{\mathrm{la}}(F_{1, k}) = k + 1$.
- Lines 141--464: proof of
  $\chi_{\mathrm{la}}(F_{n, k}) = n k - n + 1$ for $2 \le n$ and $2 \le k$ across all parity
  subcases of $(n, k)$.

## Formalization Notes

Minor typographical slips in proof display formulas of `Antimagic.tex` repaired from the
accompanying figures and adjacent-column parity patterns (with zero effect on the theorem
statement):
- Line 262 ($n = 2$, $k \ge 3$ odd): $f(u_2 v_{2, 1}) = 6$ is a typo for $f(u_2 v_{2, 3}) = 6$
  (matching `Figure4.eps`).
- Line 304 ($n \ge 4$ even, $k \ge 3$ odd): for $n = 4$, $\omega(v_{2, 1}) = 11$ (using the
  special spine label $f(v_{1, 1} v_{2, 1}) = (3n - 2)/2 = 5$), which still lies in
  $[2n, 4n - 1] = [8, 15]$ and differs from adjacent spine weights $\omega(v_{1, 1}) = 8$ and
  $\omega(v_{3, 1}) = 9$.
- Line 359 ($n = 3$, $k \ge 4$ even): $f(u_3 v_{3, 2}) = 12$ is a typo for $f(u_3 v_{3, 4}) = 12$.
- Line 457 ($n \ge 6$ even, $k \ge 2$ even, $3 \le j \le k$ even): $j n + n + 1 - i$ is a typo
  for $(j + 1) n + 1 - 2 i$ (matching Line 390 and yielding odd labels complementary to the even
  labels $j n - 2 + 2 i$ in $[j n, (j + 2) n - 1]$).
-/

public section

namespace Papers.arxiv_2602_01562

open SimpleGraph

/-! ### 1. Tree Leaf Lower Bound and Star Boundary -/

private lemma iso_pathGraph_two_of_isTree_card_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Nat.card V = 2) : Nonempty (T ≃g pathGraph 2) := by
  have : Fintype V := Fintype.ofFinite V
  have hfc : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hfc
  have h01_ne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  obtain ⟨p⟩ := hT.connected.preconnected (e.symm 0) (e.symm 1)
  have hwalk_adj : ∀ {a b : V}, T.Walk a b → a ≠ b → ∃ w, T.Adj a w := fun q hab ↦ by
    cases q with
    | nil => exact absurd rfl hab
    | @cons _ w _ hvw _ => exact ⟨w, hvw⟩
  obtain ⟨w, hvw⟩ := hwalk_adj p h01_ne
  have hadj01 : T.Adj (e.symm 0) (e.symm 1) := by
    have hw : e w = 0 ∨ e w = 1 := by have := (e w).isLt; omega
    rcases hw with hw0 | hw1
    · have hweq : w = e.symm 0 := e.injective (by simpa using hw0)
      subst hweq
      exact absurd hvw (T.loopless.irrefl _)
    · have hweq : w = e.symm 1 := e.injective (by simpa using hw1)
      rwa [← hweq]
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have hx : e x = 0 ∨ e x = 1 := by have := (e x).isLt; omega
  have hy : e y = 0 ∨ e y = 1 := by have := (e y).isLt; omega
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · have hxy : x = y := e.injective (hx0.trans hy0.symm)
    subst hxy; simp [hx0]
  · have hx' : x = e.symm 0 := e.injective (by simpa using hx0)
    have hy' : y = e.symm 1 := e.injective (by simpa using hy1)
    subst hx' hy'
    simpa [hx0, hy1] using iff_of_true (by decide : (pathGraph 2).Adj 0 1) hadj01
  · have hx' : x = e.symm 1 := e.injective (by simpa using hx1)
    have hy' : y = e.symm 0 := e.injective (by simpa using hy0)
    subst hx' hy'
    simpa [hx1, hy0] using iff_of_true (by decide : (pathGraph 2).Adj 1 0) hadj01.symm
  · have hxy : x = y := e.injective (hx1.trans hy1.symm)
    subst hxy; simp [hx1]

/-- For every finite tree `T` (of any positive order, including `|V| = 1` and `|V| = 2`), the
local antimagic chromatic number satisfies `(T.leafSet.ncard + 1 : ℕ∞) ≤ χ_{la}(T)` (where
`χ_{la}(T) = ⊤` when `|V| = 2`). -/
theorem tree_leafSet_ncard_add_one_le_localAntimagicChromaticNumber {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ((T.leafSet.ncard + 1 : ℕ) : ℕ∞) ≤ T.localAntimagicChromaticNumber := by
  have hne : Nonempty V := hT.connected.nonempty
  have hpos : 0 < Nat.card V := Nat.card_pos
  rcases (by omega : Nat.card V = 1 ∨ Nat.card V = 2 ∨ 3 ≤ Nat.card V) with h1 | h2 | h3
  · have hss : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : T.leafSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v ⟨w, hvw, _⟩ ↦
      T.ne_of_adj hvw (Subsingleton.elim v w)
    rw [hempty, Set.ncard_empty, zero_add, Nat.cast_one, le_localAntimagicChromaticNumber_iff]
    intro f _
    exact Nat.cast_le.mpr
      ((Set.ncard_pos (Set.finite_range _)).mpr ⟨T.inducedWeight f hne.some, hne.some, rfl⟩)
  · obtain ⟨φ⟩ := iso_pathGraph_two_of_isTree_card_two hT h2
    rw [φ.localAntimagicChromaticNumber_eq, localAntimagicChromaticNumber_pathGraph_two]
    exact le_top
  · exact hT.leafSet_ncard_add_one_le_localAntimagicChromaticNumber h3

/-- For every finite tree `T` on at least `3` vertices, the local antimagic chromatic number is
at least `T.leafSet.ncard + 1`. -/
theorem tree_leaf_add_one_le_localAntimagicChromaticNumber {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ Nat.card V) :
    ((T.leafSet.ncard + 1 : ℕ) : ℕ∞) ≤ T.localAntimagicChromaticNumber :=
  hT.leafSet_ncard_add_one_le_localAntimagicChromaticNumber hcard

/-- For $n = 1$ and $2 \le k$, the firecracker graph $F_{1, k} \cong S_k$ has local antimagic
chromatic number $k + 1$. -/
theorem localAntimagicChromaticNumber_firecrackerGraph_one_left {k : ℕ} (hk : 2 ≤ k) :
    (firecrackerGraph 1 k).localAntimagicChromaticNumber = (k + 1 : ℕ) :=
  (firecrackerGraphOneIsoStarGraph k).localAntimagicChromaticNumber_eq.trans
    (localAntimagicChromaticNumber_starGraph hk)

/-! ### 2. Master Upper-Bound Criterion and Column-Pair Extensions -/

/-- Explicit induced weight expression for spine vertex `(i, some ⟨0, hk⟩)`. -/
private def spineFormula {n k : ℕ} (hk : 1 ≤ k) (fStar : Fin n → Fin k → ℕ)
    (fSpine : Fin (n - 1) → ℕ) (i : Fin n) : ℕ :=
  fStar i ⟨0, hk⟩ +
    (if hi0 : 0 < i.val then fSpine ⟨i.val - 1, by omega⟩ else 0) +
    (if hi1 : i.val + 1 < n then fSpine ⟨i.val, by omega⟩ else 0)

private lemma inducedWeight_spine_eq_spineFormula {n k : ℕ} (hk : 1 ≤ k)
    (fStar : Fin n → Fin k → ℕ) (fSpine : Fin (n - 1) → ℕ) (i : Fin n) :
    (firecrackerGraph n k).inducedWeight
        (firecrackerEdgeLabeling hk fStar fSpine) (i, some ⟨0, hk⟩) =
      spineFormula hk fStar fSpine i :=
  inducedWeight_firecracker_spine hk fStar fSpine i

private lemma card_firecracker_edge_domain {n k : ℕ} (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    Fintype.card ((Fin n × Fin k) ⊕ Fin (n - 1)) = n * k + n - 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.add_sub_assoc hn]

/-- Surjectivity onto `[1, m]` from a finite type of cardinality `m` implies `Set.BijOn`. -/
private lemma bijOn_Icc_of_mapsTo_of_surj {α : Type*} [Fintype α] {m : ℕ}
    (hcard : Fintype.card α = m) {φ : α → ℕ}
    (hmap : ∀ a, 1 ≤ φ a ∧ φ a ≤ m)
    (hsurj : ∀ y, 1 ≤ y → y ≤ m → ∃ a, φ a = y) :
    Set.BijOn φ Set.univ (Set.Icc 1 m) := by
  refine bijOn_Icc_of_mapsTo_of_inj hcard hmap ?_
  let φ' : α → Finset.Icc 1 m := fun a ↦ ⟨φ a, Finset.mem_Icc.mpr (hmap a)⟩
  have hsurj' : ∀ z : Finset.Icc 1 m, ∃ a, φ' a = z := fun ⟨y, hy⟩ ↦
    let ⟨a, ha⟩ := hsurj y (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2
    ⟨a, Subtype.ext ha⟩
  let ψ : Finset.Icc 1 m → α := fun z ↦ (hsurj' z).choose
  have hφψ : ∀ z, φ' (ψ z) = z := fun z ↦ (hsurj' z).choose_spec
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ h ↦ by
    rw [← hφψ z₁, ← hφψ z₂, h]
  have hcard_eq : Fintype.card (Finset.Icc 1 m) = Fintype.card α := by
    rw [Fintype.card_coe, Nat.card_Icc, hcard]; omega
  have hψ_surj := ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩).2
  intro a₁ a₂ heq
  obtain ⟨z₁, rfl⟩ := hψ_surj a₁
  obtain ⟨z₂, rfl⟩ := hψ_surj a₂
  have hz : z₁ = z₂ := by rw [← hφψ z₁, ← hφψ z₂]; exact Subtype.ext heq
  rw [hz]

/-- Structured witness packaging a bijective edge labeling of `F_{n, k}` with constant center
weight `W_u > n * k + n - 1` and spine weights absorbed into non-spine leaf weights. -/
private structure IsBaseFirecrackerWitness (n k : ℕ) (fStar : Fin n → Fin k → ℕ)
    (fSpine : Fin (n - 1) → ℕ) (W_u : ℕ) : Prop where
  hn : 2 ≤ n
  hk : 2 ≤ k
  bijOn : Set.BijOn (Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine)
    Set.univ (Set.Icc 1 (n * k + n - 1))
  center_gt : n * k + n - 1 < W_u
  row_sum : ∀ i : Fin n, ∑ j : Fin k, fStar i j = W_u
  spine_mem : ∀ i : Fin n, ∃ (i' : Fin n) (j' : Fin k),
    j'.val ≠ 0 ∧ fStar i' j' = spineFormula (by omega) fStar fSpine i
  spine_adj : ∀ s : Fin (n - 1),
    spineFormula (by omega) fStar fSpine ⟨s.val, by omega⟩ ≠
      spineFormula (by omega) fStar fSpine ⟨s.val + 1, by omega⟩

/-- When all spine labels and column-`0` star labels are strictly below `2 * n`, every integer
`y ∈ [2 * n, n * k + n - 1]` is realized by `fStar i' j'` with `j'.val ≠ 0`. -/
private lemma exists_fStar_ne_zero_of_bijOn {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {fStar : Fin n → Fin k → ℕ} {fSpine : Fin (n - 1) → ℕ}
    (hbij : Set.BijOn (Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine)
      Set.univ (Set.Icc 1 (n * k + n - 1)))
    (hsp_lt : ∀ s : Fin (n - 1), fSpine s < 2 * n)
    (hc0_lt : ∀ i : Fin n, fStar i ⟨0, hk⟩ < 2 * n)
    {y : ℕ} (hy1 : 2 * n ≤ y) (hy2 : y ≤ n * k + n - 1) :
    ∃ (i' : Fin n) (j' : Fin k), j'.val ≠ 0 ∧ fStar i' j' = y := by
  obtain ⟨a, _, ha⟩ := hbij.2.2 ⟨by omega, hy2⟩
  rcases a with ⟨i', j'⟩ | s
  · refine ⟨i', j', fun hj0 ↦ ?_, ha⟩
    have hj_eq : j' = ⟨0, hk⟩ := Fin.ext hj0
    subst hj_eq
    have := hc0_lt i'
    dsimp at ha; omega
  · have := hsp_lt s
    dsimp at ha; omega

/-- Master upper-bound lemma: any `IsBaseFirecrackerWitness` yields a local antimagic labeling
of `F_{n, k}` with at most `n * k - n + 1` vertex weights. -/
private lemma localAntimagicChromaticNumber_le_of_witness {n k : ℕ}
    {fStar : Fin n → Fin k → ℕ} {fSpine : Fin (n - 1) → ℕ} {W_u : ℕ}
    (hw : IsBaseFirecrackerWitness n k fStar fSpine W_u) :
    (firecrackerGraph n k).IsLocalAntimagic ∧
      (firecrackerGraph n k).localAntimagicChromaticNumber ≤ (n * k - n + 1 : ℕ) := by
  have hn1 : 1 ≤ n := by have := hw.hn; omega
  have hk1 : 1 ≤ k := by have := hw.hk; omega
  let G := firecrackerGraph n k
  let f := firecrackerEdgeLabeling hk1 fStar fSpine
  have hf_bij : G.IsBijectiveEdgeLabeling f :=
    (isBijectiveEdgeLabeling_firecrackerEdgeLabeling_iff hn1 hk1 fStar fSpine).mpr hw.bijOn
  have hfStar_le : ∀ (i : Fin n) (j : Fin k), fStar i j ≤ n * k + n - 1 := fun i j ↦
    (hw.bijOn.1 (Set.mem_univ (Sum.inl (i, j)))).2
  have hsome_le : ∀ (i : Fin n) (j : Fin k), G.inducedWeight f (i, some j) ≤ n * k + n - 1 := by
    intro i j
    by_cases hj : j.val = 0
    · have hjeq : j = ⟨0, hk1⟩ := Fin.ext hj
      subst hjeq
      rw [inducedWeight_spine_eq_spineFormula]
      obtain ⟨i', j', _, heq⟩ := hw.spine_mem i
      rw [← heq]
      exact hfStar_le i' j'
    · rw [inducedWeight_firecracker_leaf hk1 fStar fSpine i hj]
      exact hfStar_le i j
  have hf_loc : G.IsLocalAntimagicLabeling f := by
    refine ⟨hf_bij, fun u v huv ↦ ?_⟩
    rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩
    · exact absurd huv firecrackerGraph_adj_none_none
    · rw [inducedWeight_firecracker_none hk1 fStar fSpine i₁, hw.row_sum i₁]
      have := hsome_le i₂ j₂
      have := hw.center_gt
      omega
    · rw [inducedWeight_firecracker_none hk1 fStar fSpine i₂, hw.row_sum i₂]
      have := hsome_le i₁ j₁
      have := hw.center_gt
      omega
    · obtain ⟨hj₁, hj₂, hp⟩ := firecrackerGraph_adj_some_some.mp huv
      have hj₁' : j₁ = ⟨0, hk1⟩ := Fin.ext hj₁
      have hj₂' : j₂ = ⟨0, hk1⟩ := Fin.ext hj₂
      subst hj₁' hj₂'
      rw [inducedWeight_spine_eq_spineFormula, inducedWeight_spine_eq_spineFormula]
      rcases pathGraph_adj.mp hp with h12 | h21
      · have hi1 : (⟨i₁.val, by omega⟩ : Fin n) = i₁ := Fin.ext rfl
        have hi2 : (⟨i₁.val + 1, by omega⟩ : Fin n) = i₂ := Fin.ext h12
        simpa [hi1, hi2] using hw.spine_adj ⟨i₁.val, by omega⟩
      · have hi2 : (⟨i₂.val, by omega⟩ : Fin n) = i₂ := Fin.ext rfl
        have hi1 : (⟨i₂.val + 1, by omega⟩ : Fin n) = i₁ := Fin.ext h21
        simpa [hi2, hi1] using (hw.spine_adj ⟨i₂.val, by omega⟩).symm
  let leafMap : Fin n × Fin (k - 1) → ℕ := fun p ↦ fStar p.1 ⟨p.2.val + 1, by omega⟩
  have hsub : G.weightSet f ⊆ insert W_u (leafMap '' Set.univ) := by
    rintro c ⟨⟨i, _ | j⟩, rfl⟩
    · rw [inducedWeight_firecracker_none hk1 fStar fSpine i, hw.row_sum i]
      exact Set.mem_insert _ _
    · by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, hk1⟩ := Fin.ext hj
        subst hjeq
        rw [inducedWeight_spine_eq_spineFormula]
        obtain ⟨i', j', hj', heq⟩ := hw.spine_mem i
        refine Set.mem_insert_of_mem _ ⟨(i', ⟨j'.val - 1, by omega⟩), Set.mem_univ _, ?_⟩
        have hfin : (⟨j'.val - 1 + 1, by omega⟩ : Fin k) = j' :=
          Fin.ext (by dsimp; omega)
        dsimp [leafMap]
        rw [hfin, heq]
      · rw [inducedWeight_firecracker_leaf hk1 fStar fSpine i hj]
        refine Set.mem_insert_of_mem _ ⟨(i, ⟨j.val - 1, by omega⟩), Set.mem_univ _, ?_⟩
        have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp; omega)
        dsimp [leafMap]
        rw [hfin]
  have hncard_le : (G.weightSet f).ncard ≤ n * k - n + 1 := by
    have h1 : (G.weightSet f).ncard ≤ (insert W_u (leafMap '' Set.univ)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : (insert W_u (leafMap '' Set.univ)).ncard ≤ (leafMap '' Set.univ).ncard + 1 :=
      Set.ncard_insert_le _ _
    have h3 : (leafMap '' Set.univ).ncard ≤ n * (k - 1) := by
      calc (leafMap '' Set.univ).ncard ≤ (Set.univ : Set (Fin n × Fin (k - 1))).ncard :=
            Set.ncard_image_le (Set.toFinite _)
        _ = n * (k - 1) := by
            rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin]
    have hmul : n * (k - 1) + 1 = n * k - n + 1 := by
      have := hw.hn; have := hw.hk
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  exact ⟨⟨f, hf_loc⟩,
    (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf_loc).trans
      (Nat.cast_le.mpr hncard_le)⟩

/-- Closed-form odd-$k$ star-edge extension (`4 ≤ J ≤ k`: `J n - 1 + I` for even `J`,
`J n + n - I` for odd `J`). -/
private def oddKTailStar {n k₀ k : ℕ} (base : Fin n → Fin k₀ → ℕ)
    (i : Fin n) (j : Fin k) : ℕ :=
  if hj : j.val < k₀ then base i ⟨j.val, hj⟩
  else if (j.val + 1) % 2 = 0 then (j.val + 1) * n + i.val
  else (j.val + 1) * n + (n - 1 - i.val)

/-- Closed-form even-$k$ star-edge extension (`J` odd: `J n - 2 + 2 I`; `J` even:
`(J + 1) n + 1 - 2 I`). -/
private def evenKTailStar {n k₀ k : ℕ} (base : Fin n → Fin k₀ → ℕ)
    (i : Fin n) (j : Fin k) : ℕ :=
  if hj : j.val < k₀ then base i ⟨j.val, hj⟩
  else if (j.val + 1) % 2 = 1 then (j.val + 1) * n + 2 * i.val
  else (j.val + 2) * n - 1 - 2 * i.val

private lemma extend_oddKTail_step {n k₀ k' : ℕ} {base : Fin n → Fin k₀ → ℕ}
    {fSpine : Fin (n - 1) → ℕ} {W_u : ℕ} (hk₀ : k₀ ≤ k') (hodd : k' % 2 = 1)
    (hw : IsBaseFirecrackerWitness n k' (oddKTailStar (k := k') base) fSpine W_u) :
    IsBaseFirecrackerWitness n (k' + 2) (oddKTailStar (k := k' + 2) base) fSpine
      (W_u + (2 * k' + 4) * n - 1) := by
  have hn2 := hw.hn
  have hk2 := hw.hk
  have hnk_ge : 4 ≤ n * k' := by nlinarith
  have hm1 : (k' + 1) * n = n * k' + n := by ring
  have hm2 : (k' + 2) * n = n * k' + 2 * n := by ring
  have hm3 : (k' + 3) * n = n * k' + 3 * n := by ring
  have hm4 : n * (k' + 2) = n * k' + 2 * n := by ring
  have hm5 : (2 * k' + 4) * n = 2 * (n * k') + 4 * n := by ring
  have hagree : ∀ (i : Fin n) (j : Fin k'),
      oddKTailStar (k := k' + 2) base i ⟨j.val, by omega⟩ =
        oddKTailStar (k := k') base i j := fun i j ↦ by
    simp only [oddKTailStar]
  have hcolA : ∀ i : Fin n,
      oddKTailStar (k := k' + 2) base i ⟨k', by omega⟩ = (k' + 1) * n + i.val := fun i ↦ by
    have hnot : ¬ k' < k₀ := by omega
    have hev : (k' + 1) % 2 = 0 := by omega
    simp [oddKTailStar, hnot, hev]
  have hcolB : ∀ i : Fin n,
      oddKTailStar (k := k' + 2) base i ⟨k' + 1, by omega⟩ =
        (k' + 2) * n + (n - 1 - i.val) := fun i ↦ by
    have hnot : ¬ k' + 1 < k₀ := by omega
    have hnev : ¬ (k' + 1 + 1) % 2 = 0 := by omega
    simp [oddKTailStar, hnot, hnev]
  have hsp_eq : ∀ i : Fin n,
      spineFormula (by omega) (oddKTailStar (k := k' + 2) base) fSpine i =
        spineFormula (by omega) (oddKTailStar (k := k') base) fSpine i := fun i ↦ by
    simp only [spineFormula]
    rw [hagree i ⟨0, by omega⟩]
  refine
    { hn := hn2
      hk := by omega
      bijOn := ?_
      center_gt := by have := hw.center_gt; omega
      row_sum := fun i ↦ ?_
      spine_mem := fun i ↦ ?_
      spine_adj := fun s ↦ ?_ }
  · refine bijOn_Icc_of_mapsTo_of_surj (card_firecracker_edge_domain (by omega) (by omega))
      (fun a ↦ ?_) (fun y hy1 hy2 ↦ ?_)
    · rcases a with ⟨i, j⟩ | s
      · dsimp
        by_cases hj : j.val < k'
        · rw [show j = ⟨(⟨j.val, hj⟩ : Fin k').val, by omega⟩ from rfl, hagree]
          have hm := hw.bijOn.1 (Set.mem_univ (Sum.inl (i, ⟨j.val, hj⟩)))
          exact ⟨hm.1, hm.2.trans (by omega)⟩
        · rcases (by have := j.isLt; omega : j.val = k' ∨ j.val = k' + 1) with hjk | hjk1
          · rw [show j = ⟨k', by omega⟩ from Fin.ext hjk, hcolA]
            have := i.isLt
            omega
          · rw [show j = ⟨k' + 1, by omega⟩ from Fin.ext hjk1, hcolB]
            have := i.isLt
            omega
      · dsimp
        have hm := hw.bijOn.1 (Set.mem_univ (Sum.inr s))
        exact ⟨hm.1, hm.2.trans (by omega)⟩
    · by_cases hy_old : y ≤ n * k' + n - 1
      · obtain ⟨a, _, ha⟩ := hw.bijOn.2.2 ⟨hy1, hy_old⟩
        rcases a with ⟨i, j⟩ | s
        · exact ⟨Sum.inl (i, ⟨j.val, by omega⟩), (hagree i j).trans ha⟩
        · exact ⟨Sum.inr s, ha⟩
      · by_cases hy_mid : y < (k' + 2) * n
        · let i : Fin n := ⟨y - (k' + 1) * n, by omega⟩
          refine ⟨Sum.inl (i, ⟨k', by omega⟩), ?_⟩
          dsimp; rw [hcolA]; dsimp [i]; omega
        · let i : Fin n := ⟨(k' + 3) * n - 1 - y, by omega⟩
          refine ⟨Sum.inl (i, ⟨k' + 1, by omega⟩), ?_⟩
          dsimp; rw [hcolB]; dsimp [i]; omega
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum_old : (∑ j : Fin k',
        oddKTailStar (k := k' + 2) base i j.castSucc.castSucc) = W_u := by
      rw [← hw.row_sum i]
      exact Finset.sum_congr rfl fun j _ ↦ hagree i j
    have h1 : (Fin.last k').castSucc = (⟨k', by omega⟩ : Fin (k' + 2)) := Fin.ext rfl
    have h2 : Fin.last (k' + 1) = (⟨k' + 1, by omega⟩ : Fin (k' + 2)) := Fin.ext rfl
    rw [hsum_old, h1, h2, hcolA, hcolB]
    have := i.isLt
    omega
  · rw [hsp_eq]
    obtain ⟨i', j', hj', heq⟩ := hw.spine_mem i
    exact ⟨i', ⟨j'.val, by omega⟩, hj', (hagree i' j').trans heq⟩
  · rw [hsp_eq, hsp_eq]
    exact hw.spine_adj s

/-- Extending any base witness on `F_{n, 3}` (`k₀ = 3`) to `F_{n, 3 + 2 * m}` for all `m : ℕ`. -/
private lemma witness_oddKTailStar {n : ℕ} {base : Fin n → Fin 3 → ℕ}
    {fSpine : Fin (n - 1) → ℕ} {B₀ : ℕ}
    (hw₀ : IsBaseFirecrackerWitness n 3 base fSpine B₀) (m : ℕ) :
    ∃ W_u, IsBaseFirecrackerWitness n (3 + 2 * m)
      (oddKTailStar (k := 3 + 2 * m) base) fSpine W_u := by
  induction m with
  | zero =>
    have heq : oddKTailStar (k := 3) base = base := by
      ext i j; simp [oddKTailStar, j.isLt]
    exact ⟨B₀, by simpa [heq] using hw₀⟩
  | succ m ih =>
    obtain ⟨W_u, hw⟩ := ih
    have hstep_eq : 3 + 2 * (m + 1) = (3 + 2 * m) + 2 := by omega
    rw [hstep_eq]
    exact ⟨W_u + (2 * (3 + 2 * m) + 4) * n - 1,
      extend_oddKTail_step (k₀ := 3) (k' := 3 + 2 * m) (by omega) (by omega) hw⟩

private lemma extend_evenKTail_step {n k₀ k' : ℕ} {base : Fin n → Fin k₀ → ℕ}
    {fSpine : Fin (n - 1) → ℕ} {W_u : ℕ} (hk₀ : k₀ ≤ k') (heven : k' % 2 = 0)
    (hw : IsBaseFirecrackerWitness n k' (evenKTailStar (k := k') base) fSpine W_u) :
    IsBaseFirecrackerWitness n (k' + 2) (evenKTailStar (k := k' + 2) base) fSpine
      (W_u + (2 * k' + 4) * n - 1) := by
  have hn2 := hw.hn
  have hk2 := hw.hk
  have hnk_ge : 4 ≤ n * k' := by nlinarith
  have hm1 : (k' + 1) * n = n * k' + n := by ring
  have hm3 : (k' + 3) * n = n * k' + 3 * n := by ring
  have hm4 : n * (k' + 2) = n * k' + 2 * n := by ring
  have hm5 : (2 * k' + 4) * n = 2 * (n * k') + 4 * n := by ring
  have hagree : ∀ (i : Fin n) (j : Fin k'),
      evenKTailStar (k := k' + 2) base i ⟨j.val, by omega⟩ =
        evenKTailStar (k := k') base i j := fun i j ↦ by
    simp only [evenKTailStar]
  have hcolA : ∀ i : Fin n,
      evenKTailStar (k := k' + 2) base i ⟨k', by omega⟩ =
        (k' + 1) * n + 2 * i.val := fun i ↦ by
    have hnot : ¬ k' < k₀ := by omega
    have hodd : (k' + 1) % 2 = 1 := by omega
    simp [evenKTailStar, hnot, hodd]
  have hcolB : ∀ i : Fin n,
      evenKTailStar (k := k' + 2) base i ⟨k' + 1, by omega⟩ =
        (k' + 3) * n - 1 - 2 * i.val := fun i ↦ by
    have hnot : ¬ k' + 1 < k₀ := by omega
    have hnodd : ¬ (k' + 1 + 1) % 2 = 1 := by omega
    have hadd : k' + 1 + 2 = k' + 3 := by omega
    simp [evenKTailStar, hnot, hnodd, hadd]
  have hsp_eq : ∀ i : Fin n,
      spineFormula (by omega) (evenKTailStar (k := k' + 2) base) fSpine i =
        spineFormula (by omega) (evenKTailStar (k := k') base) fSpine i := fun i ↦ by
    simp only [spineFormula]
    rw [hagree i ⟨0, by omega⟩]
  refine
    { hn := hn2
      hk := by omega
      bijOn := ?_
      center_gt := by have := hw.center_gt; omega
      row_sum := fun i ↦ ?_
      spine_mem := fun i ↦ ?_
      spine_adj := fun s ↦ ?_ }
  · refine bijOn_Icc_of_mapsTo_of_surj (card_firecracker_edge_domain (by omega) (by omega))
      (fun a ↦ ?_) (fun y hy1 hy2 ↦ ?_)
    · rcases a with ⟨i, j⟩ | s
      · dsimp
        by_cases hj : j.val < k'
        · rw [show j = ⟨(⟨j.val, hj⟩ : Fin k').val, by omega⟩ from rfl, hagree]
          have hm := hw.bijOn.1 (Set.mem_univ (Sum.inl (i, ⟨j.val, hj⟩)))
          exact ⟨hm.1, hm.2.trans (by omega)⟩
        · rcases (by have := j.isLt; omega : j.val = k' ∨ j.val = k' + 1) with hjk | hjk1
          · rw [show j = ⟨k', by omega⟩ from Fin.ext hjk, hcolA]
            have := i.isLt
            omega
          · rw [show j = ⟨k' + 1, by omega⟩ from Fin.ext hjk1, hcolB]
            have := i.isLt
            omega
      · dsimp
        have hm := hw.bijOn.1 (Set.mem_univ (Sum.inr s))
        exact ⟨hm.1, hm.2.trans (by omega)⟩
    · by_cases hy_old : y ≤ n * k' + n - 1
      · obtain ⟨a, _, ha⟩ := hw.bijOn.2.2 ⟨hy1, hy_old⟩
        rcases a with ⟨i, j⟩ | s
        · exact ⟨Sum.inl (i, ⟨j.val, by omega⟩), (hagree i j).trans ha⟩
        · exact ⟨Sum.inr s, ha⟩
      · let r : ℕ := y - (k' + 1) * n
        by_cases hr : r % 2 = 0
        · let i : Fin n := ⟨r / 2, by omega⟩
          refine ⟨Sum.inl (i, ⟨k', by omega⟩), ?_⟩
          dsimp; rw [hcolA]; dsimp [i, r]; omega
        · let i : Fin n := ⟨n - 1 - r / 2, by omega⟩
          refine ⟨Sum.inl (i, ⟨k' + 1, by omega⟩), ?_⟩
          dsimp; rw [hcolB]; dsimp [i, r]; omega
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum_old : (∑ j : Fin k',
        evenKTailStar (k := k' + 2) base i j.castSucc.castSucc) = W_u := by
      rw [← hw.row_sum i]
      exact Finset.sum_congr rfl fun j _ ↦ hagree i j
    have h1 : (Fin.last k').castSucc = (⟨k', by omega⟩ : Fin (k' + 2)) := Fin.ext rfl
    have h2 : Fin.last (k' + 1) = (⟨k' + 1, by omega⟩ : Fin (k' + 2)) := Fin.ext rfl
    rw [hsum_old, h1, h2, hcolA, hcolB]
    have := i.isLt
    omega
  · rw [hsp_eq]
    obtain ⟨i', j', hj', heq⟩ := hw.spine_mem i
    exact ⟨i', ⟨j'.val, by omega⟩, hj', (hagree i' j').trans heq⟩
  · rw [hsp_eq, hsp_eq]
    exact hw.spine_adj s

/-- Extending any base witness on `F_{n, k₀}` (`k₀` even) to `F_{n, k₀ + 2 * m}` for all `m`. -/
private lemma witness_evenKTailStar {n k₀ : ℕ} (heven : k₀ % 2 = 0)
    {base : Fin n → Fin k₀ → ℕ} {fSpine : Fin (n - 1) → ℕ} {B₀ : ℕ}
    (hw₀ : IsBaseFirecrackerWitness n k₀ base fSpine B₀) (m : ℕ) :
    ∃ W_u, IsBaseFirecrackerWitness n (k₀ + 2 * m)
      (evenKTailStar (k := k₀ + 2 * m) base) fSpine W_u := by
  induction m with
  | zero =>
    have heq : evenKTailStar (k := k₀) base = base := by
      ext i j; simp [evenKTailStar, j.isLt]
    exact ⟨B₀, by simpa [heq] using hw₀⟩
  | succ m ih =>
    obtain ⟨W_u, hw⟩ := ih
    have hstep_eq : k₀ + 2 * (m + 1) = (k₀ + 2 * m) + 2 := by omega
    rw [hstep_eq]
    exact ⟨W_u + (2 * (k₀ + 2 * m) + 4) * n - 1,
      extend_evenKTail_step (k₀ := k₀) (k' := k₀ + 2 * m) (by omega) (by omega) hw⟩

/-! ### 3. Fixed Small-$n$ Base Cases ($F_{3,2}$, $F_{3,3}$, $F_{2,3}$, $F_{3,4}$, $F_{2,2}$,
$F_{4,2}$) -/

private def fStar32 (i : Fin 3) (j : Fin 2) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 4 | 0, _ => 8
  | 1, 0 => 1 | 1, _ => 6
  | _, 0 => 5 | _, _ => 7

private def fSpine32 (s : Fin 2) : ℕ :=
  if s.val = 0 then 3 else 2

private def weight32 (v : Fin 3 × Option (Fin 2)) : ℕ :=
  match v.2 with
  | none => if v.1.val = 1 then 7 else 12
  | some j =>
    if v.1.val = 0 then (if j.val = 0 then 7 else 8)
    else if v.1.val = 1 then 6
    else 7

/-- Upper bound for the sporadic small graph $F_{3, 2}$ (`figure2.eps`): $\chi_{\mathrm{la}}(F_{3,
2}) \le 4$. -/
private lemma localAntimagicChromaticNumber_firecracker_three_two_le :
    (firecrackerGraph 3 2).IsLocalAntimagic ∧
      (firecrackerGraph 3 2).localAntimagicChromaticNumber ≤ 4 := by
  let G := firecrackerGraph 3 2
  let f := firecrackerEdgeLabeling (by decide : 1 ≤ 2) fStar32 fSpine32
  have hf_bij : G.IsBijectiveEdgeLabeling f := by
    rw [isBijectiveEdgeLabeling_firecrackerEdgeLabeling_iff (by decide) (by decide)]
    exact bijOn_Icc_of_mapsTo_of_inj (by decide) (by decide) (by decide)
  have hw_eq : ∀ v : Fin 3 × Option (Fin 2), G.inducedWeight f v = weight32 v := by
    rintro ⟨i, _ | j⟩
    · rw [inducedWeight_firecracker_none (by decide) fStar32 fSpine32 i]
      fin_cases i <;> decide
    · fin_cases j
      · change G.inducedWeight f (i, some ⟨0, by decide⟩) = weight32 (i, some 0)
        rw [inducedWeight_spine_eq_spineFormula]
        fin_cases i <;> decide
      · rw [inducedWeight_firecracker_leaf (by decide) fStar32 fSpine32 i (by decide)]
        fin_cases i <;> decide
  have hf_loc : G.IsLocalAntimagicLabeling f := by
    refine ⟨hf_bij, fun u v huv ↦ ?_⟩
    rw [hw_eq u, hw_eq v]
    rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩
    · exact absurd huv firecrackerGraph_adj_none_none
    · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_none_some.mp huv
      fin_cases i₁ <;> fin_cases j₂ <;> decide
    · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_some_none.mp huv
      fin_cases i₁ <;> fin_cases j₁ <;> decide
    · obtain ⟨hj₁, hj₂, hp⟩ := firecrackerGraph_adj_some_some.mp huv
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp_all [pathGraph_adj, weight32]
  have hsub : G.weightSet f ⊆ ({6, 7, 8, 12} : Set ℕ) := by
    rintro c ⟨v, rfl⟩
    rw [hw_eq v]
    rcases v with ⟨i, _ | j⟩
    · fin_cases i <;> simp [weight32]
    · fin_cases i <;> fin_cases j <;> simp [weight32]
  have hncard : (G.weightSet f).ncard ≤ 4 := by
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (by simp)))))
  exact ⟨⟨f, hf_loc⟩,
    (localAntimagicChromaticNumber_le_of_isLocalAntimagicLabeling hf_loc).trans
      (by exact_mod_cast hncard)⟩

private lemma mk_baseFirecrackerWitness {n k : ℕ} {fStar : Fin n → Fin k → ℕ}
    {fSpine : Fin (n - 1) → ℕ} {W_u : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hmap : ∀ a : (Fin n × Fin k) ⊕ Fin (n - 1),
      1 ≤ Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine a ∧
        Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine a ≤ n * k + n - 1)
    (hinj : Function.Injective (Sum.elim (fun p : Fin n × Fin k ↦ fStar p.1 p.2) fSpine))
    (hgt : n * k + n - 1 < W_u)
    (hrow : ∀ i : Fin n, ∑ j : Fin k, fStar i j = W_u)
    (hmem : ∀ i : Fin n, ∃ (i' : Fin n) (j' : Fin k),
      j'.val ≠ 0 ∧ fStar i' j' = spineFormula (by omega) fStar fSpine i)
    (hadj : ∀ s : Fin (n - 1),
      spineFormula (by omega) fStar fSpine ⟨s.val, by omega⟩ ≠
        spineFormula (by omega) fStar fSpine ⟨s.val + 1, by omega⟩) :
    IsBaseFirecrackerWitness n k fStar fSpine W_u :=
  ⟨hn, hk,
    bijOn_Icc_of_mapsTo_of_inj (card_firecracker_edge_domain (by omega) (by omega)) hmap hinj,
    hgt, hrow, hmem, hadj⟩

private def baseStar33 (i : Fin 3) (j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 7 | 0, _ => 11
  | 1, 0 => 6 | 1, 1 => 5 | 1, _ => 10
  | _, 0 => 4 | _, 1 => 8 | _, _ => 9

private def spine33 (s : Fin 2) : ℕ := if s.val = 0 then 2 else 1

private lemma witness_base33 : IsBaseFirecrackerWitness 3 3 baseStar33 spine33 21 :=
  mk_baseFirecrackerWitness (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private def baseStar23 (i : Fin 2) (j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 5 | 0, _ => 7
  | _, 0 => 4 | _, 1 => 3 | _, _ => 6

private def spine23 (_ : Fin 1) : ℕ := 2

private lemma witness_base23 : IsBaseFirecrackerWitness 2 3 baseStar23 spine23 13 :=
  mk_baseFirecrackerWitness (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private def baseStar34 (i : Fin 3) (j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 6 | 0, 2 => 11 | 0, _ => 14
  | 1, 0 => 4 | 1, 1 => 7 | 1, 2 => 10 | 1, _ => 13
  | _, 0 => 8 | _, 1 => 5 | _, 2 => 9  | _, _ => 12

private lemma witness_base34 : IsBaseFirecrackerWitness 3 4 baseStar34 spine33 34 :=
  mk_baseFirecrackerWitness (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private def baseStar22 (i : Fin 2) (j : Fin 2) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 2 | 0, _ => 5
  | _, 0 => 4 | _, _ => 3

private def spine22 (_ : Fin 1) : ℕ := 1

private lemma witness_base22 : IsBaseFirecrackerWitness 2 2 baseStar22 spine22 7 :=
  mk_baseFirecrackerWitness (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

private def baseStar42 (i : Fin 4) (j : Fin 2) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 7  | 0, _ => 8
  | 1, 0 => 6  | 1, _ => 9
  | 2, 0 => 4  | 2, _ => 11
  | _, 0 => 10 | _, _ => 5

private def spine42 (s : Fin 3) : ℕ :=
  match s.val with
  | 0 => 2 | 1 => 3 | _ => 1

private lemma witness_base42 : IsBaseFirecrackerWitness 4 2 baseStar42 spine42 15 :=
  mk_baseFirecrackerWitness (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-! ### 4. Parametric Odd-$n$ Base Cases ($n \ge 5$ Odd, $k_0 \in \{2, 3\}$) -/

private def spineOdd (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S % 2 = 1 then (n - S) / 2 else n - S / 2

private def col0Odd (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then 2 * n - 1
  else if I % 2 = 0 then n - 1 + I
  else n - 3 + I

private lemma spineOdd_bounds {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) (s : Fin (n - 1)) :
    1 ≤ spineOdd n s ∧ spineOdd n s ≤ n - 1 := by
  have hs := s.isLt
  simp only [spineOdd]
  split_ifs <;> omega

private lemma spineOdd_surj {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {y : ℕ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ n - 1) : ∃ s : Fin (n - 1), spineOdd n s = y := by
  by_cases hle : y ≤ (n - 1) / 2
  · refine ⟨⟨n - 2 * y - 1, by omega⟩, ?_⟩
    simp only [spineOdd]
    split_ifs <;> omega
  · refine ⟨⟨2 * (n - y) - 1, by omega⟩, ?_⟩
    simp only [spineOdd]
    split_ifs <;> omega

private lemma col0Odd_bounds {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) (i : Fin n) :
    n ≤ col0Odd n i ∧ col0Odd n i ≤ 2 * n - 1 := by
  have hi := i.isLt
  simp only [col0Odd]
  split_ifs <;> omega

private lemma col0Odd_surj {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) {y : ℕ}
    (hy1 : n ≤ y) (hy2 : y ≤ 2 * n - 1) : ∃ i : Fin n, col0Odd n i = y := by
  by_cases hy_top : y = 2 * n - 1
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [col0Odd, hy_top]
  · by_cases hpar : y % 2 = 0
    · refine ⟨⟨y - n, by omega⟩, ?_⟩
      simp only [col0Odd]
      split_ifs <;> omega
    · refine ⟨⟨y - n + 2, by omega⟩, ?_⟩
      simp only [col0Odd]
      split_ifs <;> omega

private lemma spineFormula_odd_val {n k : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) (hk : 1 ≤ k)
    {fStar : Fin n → Fin k → ℕ} (hf0 : ∀ i, fStar i ⟨0, hk⟩ = col0Odd n i) (i : Fin n) :
    spineFormula hk fStar (spineOdd n) i =
      if i.val = 0 then (5 * n - 3) / 2
      else if (i.val + 1) % 2 = 0 then (5 * n - 1) / 2
      else (5 * n - 5) / 2 := by
  have hi := i.isLt
  simp only [spineFormula, hf0 i, col0Odd, spineOdd]
  split_ifs <;> omega

private lemma spineFormula_odd_bounds_and_adj {n k : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hk : 1 ≤ k) {fStar : Fin n → Fin k → ℕ} (hf0 : ∀ i, fStar i ⟨0, hk⟩ = col0Odd n i) :
    (∀ i : Fin n, 2 * n ≤ spineFormula hk fStar (spineOdd n) i ∧
        spineFormula hk fStar (spineOdd n) i ≤ 3 * n - 1) ∧
      (∀ s : Fin (n - 1),
        spineFormula hk fStar (spineOdd n) ⟨s.val, by omega⟩ ≠
          spineFormula hk fStar (spineOdd n) ⟨s.val + 1, by omega⟩) := by
  refine ⟨fun i ↦ ?_, fun s ↦ ?_⟩
  · rw [spineFormula_odd_val hn hodd hk hf0 i]
    split_ifs <;> omega
  · have hs := s.isLt
    rw [spineFormula_odd_val hn hodd hk hf0 ⟨s.val, by omega⟩,
      spineFormula_odd_val hn hodd hk hf0 ⟨s.val + 1, by omega⟩]
    change (if s.val = 0 then (5 * n - 3) / 2
        else if (s.val + 1) % 2 = 0 then (5 * n - 1) / 2
        else (5 * n - 5) / 2) ≠
      (if s.val + 1 = 0 then (5 * n - 3) / 2
        else if (s.val + 1 + 1) % 2 = 0 then (5 * n - 1) / 2
        else (5 * n - 5) / 2)
    by_cases hs0 : s.val = 0
    · simp [hs0]; omega
    · by_cases hpar : (s.val + 1) % 2 = 0
      · have hpar2 : ¬ (s.val + 1 + 1) % 2 = 0 := by omega
        have hs1 : ¬ s.val + 1 = 0 := by omega
        simp only [hs0, hpar, hs1, hpar2, ↓reduceIte]
        omega
      · have hpar2 : (s.val + 1 + 1) % 2 = 0 := by omega
        have hs1 : ¬ s.val + 1 = 0 := by omega
        simp only [hs0, hpar, hs1, hpar2, ↓reduceIte]
        omega

private def baseOddOdd (n : ℕ) (i : Fin n) (j : Fin 3) : ℕ :=
  let x := col0Odd n i
  let mid := (3 * n - 3) / 2
  if j.val = 0 then x
  else if j.val = 1 then
    if x ≤ mid then 5 * n - 2 - 2 * x else 6 * n - 2 - 2 * x
  else
    if x ≤ mid then (5 * n + 1) / 2 + x else (3 * n + 1) / 2 + x

private lemma witness_baseOddOdd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    IsBaseFirecrackerWitness n 3 (baseOddOdd n) (spineOdd n) ((15 * n - 3) / 2) := by
  have hf0 : ∀ i : Fin n, baseOddOdd n i ⟨0, by decide⟩ = col0Odd n i := fun _ ↦ rfl
  obtain ⟨hsp_bds, hsp_adj⟩ :=
    spineFormula_odd_bounds_and_adj hn hodd (by decide) hf0
  have hbij : Set.BijOn (Sum.elim (fun p : Fin n × Fin 3 ↦ baseOddOdd n p.1 p.2) (spineOdd n))
      Set.univ (Set.Icc 1 (n * 3 + n - 1)) := by
    refine bijOn_Icc_of_mapsTo_of_surj (card_firecracker_edge_domain (by omega) (by decide))
      (fun a ↦ ?_) (fun y hy1 hy2 ↦ ?_)
    · rcases a with ⟨i, j⟩ | s
      · dsimp [baseOddOdd]
        have hx := col0Odd_bounds hn hodd i
        split_ifs <;> omega
      · dsimp
        have hs := spineOdd_bounds hn hodd s
        omega
    · by_cases hy_sp : y ≤ n - 1
      · obtain ⟨s, hs⟩ := spineOdd_surj hn hodd hy1 hy_sp
        exact ⟨Sum.inr s, hs⟩
      · by_cases hy_c0 : y ≤ 2 * n - 1
        · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (by omega) hy_c0
          exact ⟨Sum.inl (i, 0), hi⟩
        · by_cases hy_c1 : y ≤ 3 * n - 1
          · by_cases hpar : y % 2 = 1
            · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (y := (5 * n - 2 - y) / 2)
                (by omega) (by omega)
              refine ⟨Sum.inl (i, 1), ?_⟩
              simp only [Sum.elim_inl, baseOddOdd, Fin.val_one, one_ne_zero, ↓reduceIte, hi]
              split_ifs <;> omega
            · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (y := (6 * n - 2 - y) / 2)
                (by omega) (by omega)
              refine ⟨Sum.inl (i, 1), ?_⟩
              simp only [Sum.elim_inl, baseOddOdd, Fin.val_one, one_ne_zero, ↓reduceIte, hi]
              split_ifs <;> omega
          · by_cases hhi : (7 * n + 1) / 2 ≤ y
            · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (y := y - (5 * n + 1) / 2)
                (by omega) (by omega)
              refine ⟨Sum.inl (i, 2), ?_⟩
              simp only [Sum.elim_inl, baseOddOdd, Fin.val_two, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, hi]
              split_ifs <;> omega
            · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (y := y - (3 * n + 1) / 2)
                (by omega) (by omega)
              refine ⟨Sum.inl (i, 2), ?_⟩
              simp only [Sum.elim_inl, baseOddOdd, Fin.val_two, OfNat.ofNat_ne_zero,
                OfNat.ofNat_ne_one, ↓reduceIte, hi]
              split_ifs <;> omega
  refine ⟨by omega, by decide, hbij, by omega, fun i ↦ ?_, fun i ↦ ?_, hsp_adj⟩
  · rw [Fin.sum_univ_three]
    have hx := col0Odd_bounds hn hodd i
    simp only [baseOddOdd, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    split_ifs <;> omega
  · exact exists_fStar_ne_zero_of_bijOn (by omega) (by decide) hbij
      (fun s ↦ by have := spineOdd_bounds hn hodd s; omega)
      (fun i₀ ↦ by have := col0Odd_bounds hn hodd i₀; simpa [baseOddOdd] using by omega)
      (hsp_bds i).1 (by have := (hsp_bds i).2; omega)

private def baseOddEven (n : ℕ) (i : Fin n) (j : Fin 2) : ℕ :=
  if j.val = 0 then col0Odd n i else 4 * n - 1 - col0Odd n i

private lemma witness_baseOddEven {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    IsBaseFirecrackerWitness n 2 (baseOddEven n) (spineOdd n) (4 * n - 1) := by
  have hf0 : ∀ i : Fin n, baseOddEven n i ⟨0, by decide⟩ = col0Odd n i := fun _ ↦ rfl
  obtain ⟨hsp_bds, hsp_adj⟩ :=
    spineFormula_odd_bounds_and_adj hn hodd (by decide) hf0
  have hbij : Set.BijOn (Sum.elim (fun p : Fin n × Fin 2 ↦ baseOddEven n p.1 p.2) (spineOdd n))
      Set.univ (Set.Icc 1 (n * 2 + n - 1)) := by
    refine bijOn_Icc_of_mapsTo_of_surj (card_firecracker_edge_domain (by omega) (by decide))
      (fun a ↦ ?_) (fun y hy1 hy2 ↦ ?_)
    · rcases a with ⟨i, j⟩ | s
      · dsimp [baseOddEven]
        have hx := col0Odd_bounds hn hodd i
        split_ifs <;> omega
      · dsimp
        have hs := spineOdd_bounds hn hodd s
        omega
    · by_cases hy_sp : y ≤ n - 1
      · obtain ⟨s, hs⟩ := spineOdd_surj hn hodd hy1 hy_sp
        exact ⟨Sum.inr s, hs⟩
      · by_cases hy_c0 : y ≤ 2 * n - 1
        · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (by omega) hy_c0
          exact ⟨Sum.inl (i, 0), hi⟩
        · obtain ⟨i, hi⟩ := col0Odd_surj hn hodd (y := 4 * n - 1 - y) (by omega) (by omega)
          refine ⟨Sum.inl (i, 1), ?_⟩
          dsimp [baseOddEven]; rw [hi]; omega
  refine ⟨by omega, by decide, hbij, by omega, fun i ↦ ?_, fun i ↦ ?_, hsp_adj⟩
  · rw [Fin.sum_univ_two]
    have hx := col0Odd_bounds hn hodd i
    dsimp [baseOddEven]; omega
  · exact exists_fStar_ne_zero_of_bijOn (by omega) (by decide) hbij
      (fun s ↦ by have := spineOdd_bounds hn hodd s; omega)
      (fun i₀ ↦ by have := col0Odd_bounds hn hodd i₀; exact (by dsimp [baseOddEven]; omega))
      (hsp_bds i).1 (by have := (hsp_bds i).2; omega)

/-! ### 5. Parametric Even-$n$ Base Cases ($n \ge 4$ Even for $k_0 = 3$; $n \ge 6$ Even for
$k_0 = 2$) -/

private def spineEvenOdd (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S = 1 then (3 * n - 2) / 2
  else if S % 2 = 0 then (2 * n - 2 - S) / 2
  else (n - S + 1) / 2

private def baseEvenOdd (n : ℕ) (i : Fin n) (j : Fin 3) : ℕ :=
  let I := i.val + 1
  if j.val = 0 then
    if I < n / 2 then (3 * n - 4 - 2 * I) / 2
    else if I = n / 2 then (3 * n - 4) / 2
    else if I < n then (5 * n - 2 - 2 * I) / 2
    else 2 * n - 1
  else if j.val = 1 then
    if I < n / 2 then 2 * n + 1 + 2 * I
    else if I = n / 2 then 2 * n + 1
    else if I < n then n + 2 * I
    else 2 * n
  else
    if I = n / 2 then 4 * n - 1
    else if I < n then 4 * n - 1 - I
    else (7 * n - 2) / 2

private def spineWeightEvenOdd (n I : ℕ) : ℕ :=
  if I = 1 then 3 * n - 4
  else if n = 4 ∧ I = 2 then 11
  else if I = 2 then 4 * n - 7
  else if I < n / 2 then 3 * n - 2 - 2 * I
  else if I = n / 2 then (5 * n - 4) / 2
  else if I < n then 4 * n - 1 - 2 * I
  else 2 * n

private lemma spineFormula_evenOdd_val {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0) (i : Fin n) :
    spineFormula (by decide) (baseEvenOdd n) (spineEvenOdd n) i =
      spineWeightEvenOdd n (i.val + 1) := by
  have hi := i.isLt
  simp only [spineFormula, baseEvenOdd, spineEvenOdd, spineWeightEvenOdd, ↓reduceIte]
  split_ifs <;> omega

private lemma spineWeightEvenOdd_adj {n m : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0)
    (hm1 : 1 ≤ m) (hmn : m < n) :
    spineWeightEvenOdd n m ≠ spineWeightEvenOdd n (m + 1) := by
  by_cases hn4 : n = 4
  · subst hn4
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> decide
  · have hn6 : 6 ≤ n := by omega
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      simp only [spineWeightEvenOdd, hn4, false_and, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hm_eq2 : m = 2
      · subst hm_eq2
        simp only [spineWeightEvenOdd, hn4, false_and, ↓reduceIte]
        split_ifs <;> omega
      · have hm3 : 3 ≤ m := by omega
        have hnot1 : m ≠ 1 ∧ m ≠ 2 ∧ m + 1 ≠ 1 ∧ m + 1 ≠ 2 := by omega
        rcases hnot1 with ⟨hne1, hne2, hne3, hne4⟩
        simp only [spineWeightEvenOdd, hn4, hne1, hne2, hne3, hne4, false_and, ↓reduceIte]
        split_ifs <;> omega

private lemma witness_baseEvenOdd {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0) :
    IsBaseFirecrackerWitness n 3 (baseEvenOdd n) (spineEvenOdd n) ((15 * n - 4) / 2) := by
  have hbij : Set.BijOn (Sum.elim (fun p : Fin n × Fin 3 ↦ baseEvenOdd n p.1 p.2)
      (spineEvenOdd n)) Set.univ (Set.Icc 1 (n * 3 + n - 1)) := by
    refine bijOn_Icc_of_mapsTo_of_surj (card_firecracker_edge_domain (by omega) (by decide))
      (fun a ↦ ?_) (fun y hy1 hy2 ↦ ?_)
    · rcases a with ⟨i, j⟩ | s
      · have hi := i.isLt
        dsimp [baseEvenOdd]
        split_ifs <;> omega
      · have hs := s.isLt
        dsimp [spineEvenOdd]
        split_ifs <;> omega
    · by_cases hy1' : y ≤ n / 2 - 1
      · refine ⟨Sum.inr ⟨n - 2 * y, by omega⟩, ?_⟩
        dsimp [spineEvenOdd]; split_ifs <;> omega
      · by_cases hy2' : y ≤ n - 2
        · refine ⟨Sum.inr ⟨2 * (n - 1 - y) - 1, by omega⟩, ?_⟩
          dsimp [spineEvenOdd]; split_ifs <;> omega
        · by_cases hy3' : y ≤ (3 * n - 6) / 2
          · refine ⟨Sum.inl (⟨(3 * n - 4) / 2 - y - 1, by omega⟩, 0), ?_⟩
            simp only [Sum.elim_inl, baseEvenOdd, Fin.val_zero, ↓reduceIte]
            split_ifs <;> omega
          · by_cases hy4' : y = (3 * n - 4) / 2
            · refine ⟨Sum.inl (⟨n / 2 - 1, by omega⟩, 0), ?_⟩
              simp only [Sum.elim_inl, baseEvenOdd, Fin.val_zero, ↓reduceIte]
              split_ifs <;> omega
            · by_cases hy5' : y = (3 * n - 2) / 2
              · refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
                dsimp [spineEvenOdd]; omega
              · by_cases hy6' : y ≤ 2 * n - 2
                · refine ⟨Sum.inl (⟨(5 * n - 2) / 2 - y - 1, by omega⟩, 0), ?_⟩
                  simp only [Sum.elim_inl, baseEvenOdd, Fin.val_zero, ↓reduceIte]
                  split_ifs <;> omega
                · by_cases hy7' : y = 2 * n - 1
                  · refine ⟨Sum.inl (⟨n - 1, by omega⟩, 0), ?_⟩
                    simp only [Sum.elim_inl, baseEvenOdd, Fin.val_zero, ↓reduceIte]
                    split_ifs <;> omega
                  · by_cases hy8' : y = 2 * n
                    · refine ⟨Sum.inl (⟨n - 1, by omega⟩, 1), ?_⟩
                      simp only [Sum.elim_inl, baseEvenOdd, Fin.val_one, one_ne_zero, ↓reduceIte]
                      split_ifs <;> omega
                    · by_cases hy9' : y = 2 * n + 1
                      · refine ⟨Sum.inl (⟨n / 2 - 1, by omega⟩, 1), ?_⟩
                        simp only [Sum.elim_inl, baseEvenOdd, Fin.val_one, one_ne_zero, ↓reduceIte]
                        split_ifs <;> omega
                      · by_cases hy10' : y ≤ 3 * n - 1
                        · by_cases hpar : y % 2 = 1
                          · refine ⟨Sum.inl (⟨(y - 2 * n - 1) / 2 - 1, by omega⟩, 1), ?_⟩
                            simp only [Sum.elim_inl, baseEvenOdd, Fin.val_one, one_ne_zero,
                              ↓reduceIte]
                            split_ifs <;> omega
                          · refine ⟨Sum.inl (⟨(y - n) / 2 - 1, by omega⟩, 1), ?_⟩
                            simp only [Sum.elim_inl, baseEvenOdd, Fin.val_one, one_ne_zero,
                              ↓reduceIte]
                            split_ifs <;> omega
                        · by_cases hy11' : y ≤ (7 * n - 4) / 2
                          · refine ⟨Sum.inl (⟨4 * n - 2 - y, by omega⟩, 2), ?_⟩
                            simp only [Sum.elim_inl, baseEvenOdd, Fin.val_two,
                              OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
                            split_ifs <;> omega
                          · by_cases hy12' : y = (7 * n - 2) / 2
                            · refine ⟨Sum.inl (⟨n - 1, by omega⟩, 2), ?_⟩
                              simp only [Sum.elim_inl, baseEvenOdd, Fin.val_two,
                                OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
                              split_ifs <;> omega
                            · by_cases hy13' : y ≤ 4 * n - 2
                              · refine ⟨Sum.inl (⟨4 * n - 2 - y, by omega⟩, 2), ?_⟩
                                simp only [Sum.elim_inl, baseEvenOdd, Fin.val_two,
                                  OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
                                split_ifs <;> omega
                              · refine ⟨Sum.inl (⟨n / 2 - 1, by omega⟩, 2), ?_⟩
                                simp only [Sum.elim_inl, baseEvenOdd, Fin.val_two,
                                  OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
                                split_ifs <;> omega
  refine ⟨by omega, by decide, hbij, by omega, fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩
  · rw [Fin.sum_univ_three]
    have hi := i.isLt
    simp only [baseEvenOdd, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    split_ifs <;> omega
  · have hi := i.isLt
    have hsp_bds : 2 * n ≤ spineFormula (by decide) (baseEvenOdd n) (spineEvenOdd n) i ∧
        spineFormula (by decide) (baseEvenOdd n) (spineEvenOdd n) i ≤ 4 * n - 1 := by
      rw [spineFormula_evenOdd_val hn heven i]
      dsimp only [spineWeightEvenOdd]
      split_ifs <;> omega
    exact exists_fStar_ne_zero_of_bijOn (by omega) (by decide) hbij
      (fun s ↦ by have hs := s.isLt; dsimp [spineEvenOdd]; split_ifs <;> omega)
      (fun i₀ ↦ by
        have hi₀ := i₀.isLt
        simp only [baseEvenOdd, ↓reduceIte]
        split_ifs <;> omega)
      hsp_bds.1 (by omega)
  · have hs := s.isLt
    rw [spineFormula_evenOdd_val hn heven ⟨s.val, by omega⟩,
      spineFormula_evenOdd_val hn heven ⟨s.val + 1, by omega⟩]
    change spineWeightEvenOdd n (s.val + 1) ≠ spineWeightEvenOdd n ((s.val + 1) + 1)
    exact spineWeightEvenOdd_adj hn heven (by omega) (by omega)

private def spineEvenEven (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S % 2 = 1 then (n + 1 - S) / 2 else n - S / 2

private def col0EvenEven (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then 2 * n - 2
  else if I % 2 = 1 then n - 3 + I
  else n - 1 + I

private def baseEvenEven (n : ℕ) (i : Fin n) (j : Fin 2) : ℕ :=
  if j.val = 0 then col0EvenEven n i else 4 * n - 1 - col0EvenEven n i

private lemma col0EvenEven_bounds {n : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0) (i : Fin n) :
    n ≤ col0EvenEven n i ∧ col0EvenEven n i ≤ 2 * n - 1 := by
  have hi := i.isLt
  simp only [col0EvenEven]
  split_ifs <;> omega

private lemma col0EvenEven_surj {n : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0) {y : ℕ}
    (hy1 : n ≤ y) (hy2 : y ≤ 2 * n - 1) : ∃ i : Fin n, col0EvenEven n i = y := by
  by_cases hy_sp : y = 2 * n - 2
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [col0EvenEven, hy_sp]
  · by_cases hpar : y % 2 = 0
    · refine ⟨⟨y - n + 2, by omega⟩, ?_⟩
      simp only [col0EvenEven]
      split_ifs <;> omega
    · refine ⟨⟨y - n, by omega⟩, ?_⟩
      simp only [col0EvenEven]
      split_ifs <;> omega

private lemma spineFormula_evenEven_val {n : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0) (i : Fin n) :
    spineFormula (by decide) (baseEvenEven n) (spineEvenEven n) i =
      let I := i.val + 1
      if I % 2 = 1 then (5 * n - 4) / 2
      else if I < n then (5 * n) / 2
      else 2 * n := by
  have hi := i.isLt
  simp only [spineFormula, baseEvenEven, col0EvenEven, spineEvenEven]
  split_ifs <;> omega

private lemma witness_baseEvenEven {n : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0) :
    IsBaseFirecrackerWitness n 2 (baseEvenEven n) (spineEvenEven n) (4 * n - 1) := by
  have hsp_bds_raw : ∀ s : Fin (n - 1),
      1 ≤ spineEvenEven n s ∧ spineEvenEven n s ≤ n - 1 := fun s ↦ by
    have hs := s.isLt
    simp only [spineEvenEven]; split_ifs <;> omega
  have hsp_surj : ∀ {y : ℕ}, 1 ≤ y → y ≤ n - 1 → ∃ s : Fin (n - 1), spineEvenEven n s = y := by
    intro y hy1 hy2
    by_cases hle : y ≤ n / 2
    · refine ⟨⟨n - 2 * y, by omega⟩, ?_⟩
      simp only [spineEvenEven]; split_ifs <;> omega
    · refine ⟨⟨2 * (n - y) - 1, by omega⟩, ?_⟩
      simp only [spineEvenEven]; split_ifs <;> omega
  have hbij : Set.BijOn (Sum.elim (fun p : Fin n × Fin 2 ↦ baseEvenEven n p.1 p.2)
      (spineEvenEven n)) Set.univ (Set.Icc 1 (n * 2 + n - 1)) := by
    refine bijOn_Icc_of_mapsTo_of_surj (card_firecracker_edge_domain (by omega) (by decide))
      (fun a ↦ ?_) (fun y hy1 hy2 ↦ ?_)
    · rcases a with ⟨i, j⟩ | s
      · dsimp [baseEvenEven]
        have hx := col0EvenEven_bounds hn heven i
        split_ifs <;> omega
      · dsimp
        have hs := hsp_bds_raw s
        omega
    · by_cases hy_sp : y ≤ n - 1
      · obtain ⟨s, hs⟩ := hsp_surj hy1 hy_sp
        exact ⟨Sum.inr s, hs⟩
      · by_cases hy_c0 : y ≤ 2 * n - 1
        · obtain ⟨i, hi⟩ := col0EvenEven_surj hn heven (by omega) hy_c0
          exact ⟨Sum.inl (i, 0), hi⟩
        · obtain ⟨i, hi⟩ := col0EvenEven_surj hn heven (y := 4 * n - 1 - y) (by omega) (by omega)
          refine ⟨Sum.inl (i, 1), ?_⟩
          dsimp [baseEvenEven]; rw [hi]; omega
  refine ⟨by omega, by decide, hbij, by omega, fun i ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩
  · rw [Fin.sum_univ_two]
    have hx := col0EvenEven_bounds hn heven i
    dsimp [baseEvenEven]; omega
  · have hi := i.isLt
    have hsp_bds : 2 * n ≤ spineFormula (by decide) (baseEvenEven n) (spineEvenEven n) i ∧
        spineFormula (by decide) (baseEvenEven n) (spineEvenEven n) i ≤ 3 * n - 1 := by
      rw [spineFormula_evenEven_val hn heven i]
      dsimp only; split_ifs <;> omega
    exact exists_fStar_ne_zero_of_bijOn (by omega) (by decide) hbij
      (fun s ↦ by have := hsp_bds_raw s; omega)
      (fun i₀ ↦ by have := col0EvenEven_bounds hn heven i₀; exact (by dsimp [baseEvenEven]; omega))
      hsp_bds.1 (by omega)
  · have hs := s.isLt
    rw [spineFormula_evenEven_val hn heven ⟨s.val, by omega⟩,
      spineFormula_evenEven_val hn heven ⟨s.val + 1, by omega⟩]
    dsimp only; split_ifs <;> omega

/-! ### 6. Main Theorem: $\chi_{\mathrm{la}}(F_{n, k}) = n k - n + 1$ for $2 \le n, 2 \le k$ -/

private lemma firecracker_upper_all {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (firecrackerGraph n k).IsLocalAntimagic ∧
      (firecrackerGraph n k).localAntimagicChromaticNumber ≤ (n * k - n + 1 : ℕ) := by
  by_cases hko : k % 2 = 1
  · have hk_eq : k = 3 + 2 * ((k - 3) / 2) := by omega
    rw [hk_eq]
    by_cases hno : n % 2 = 1
    · by_cases hn3 : n = 3
      · subst hn3
        obtain ⟨W_u, hw⟩ := witness_oddKTailStar witness_base33 ((k - 3) / 2)
        exact localAntimagicChromaticNumber_le_of_witness hw
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨W_u, hw⟩ :=
          witness_oddKTailStar (witness_baseOddOdd hn5 hno) ((k - 3) / 2)
        exact localAntimagicChromaticNumber_le_of_witness hw
    · by_cases hn2 : n = 2
      · subst hn2
        obtain ⟨W_u, hw⟩ := witness_oddKTailStar witness_base23 ((k - 3) / 2)
        exact localAntimagicChromaticNumber_le_of_witness hw
      · have hn4 : 4 ≤ n := by omega
        have hneven : n % 2 = 0 := by omega
        obtain ⟨W_u, hw⟩ :=
          witness_oddKTailStar (witness_baseEvenOdd hn4 hneven) ((k - 3) / 2)
        exact localAntimagicChromaticNumber_le_of_witness hw
  · by_cases hno : n % 2 = 1
    · by_cases hn3 : n = 3
      · subst hn3
        by_cases hk2 : k = 2
        · subst hk2
          exact localAntimagicChromaticNumber_firecracker_three_two_le
        · have hk_eq : k = 4 + 2 * ((k - 4) / 2) := by omega
          rw [hk_eq]
          obtain ⟨W_u, hw⟩ := witness_evenKTailStar (by decide) witness_base34 ((k - 4) / 2)
          exact localAntimagicChromaticNumber_le_of_witness hw
      · have hn5 : 5 ≤ n := by omega
        have hk_eq : k = 2 + 2 * ((k - 2) / 2) := by omega
        rw [hk_eq]
        obtain ⟨W_u, hw⟩ := witness_evenKTailStar (by decide)
          (witness_baseOddEven hn5 hno) ((k - 2) / 2)
        exact localAntimagicChromaticNumber_le_of_witness hw
    · have hk_eq : k = 2 + 2 * ((k - 2) / 2) := by omega
      rw [hk_eq]
      by_cases hn2 : n = 2
      · subst hn2
        obtain ⟨W_u, hw⟩ := witness_evenKTailStar (by decide) witness_base22 ((k - 2) / 2)
        exact localAntimagicChromaticNumber_le_of_witness hw
      · by_cases hn4 : n = 4
        · subst hn4
          obtain ⟨W_u, hw⟩ := witness_evenKTailStar (by decide) witness_base42 ((k - 2) / 2)
          exact localAntimagicChromaticNumber_le_of_witness hw
        · have hn6 : 6 ≤ n := by omega
          have hneven : n % 2 = 0 := by omega
          obtain ⟨W_u, hw⟩ := witness_evenKTailStar (by decide)
            (witness_baseEvenEven hn6 hneven) ((k - 2) / 2)
          exact localAntimagicChromaticNumber_le_of_witness hw

/-- Every firecracker graph $F_{n, k}$ with $2 \le n$ and $2 \le k$ admits a local antimagic
edge labeling. -/
theorem isLocalAntimagic_firecrackerGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (firecrackerGraph n k).IsLocalAntimagic :=
  (firecracker_upper_all hn hk).1

/-- For every $(n, k)$-firecracker graph $F_{n, k}$ with $2 \le n$ and $2 \le k$, the local
antimagic chromatic number equals $n k - n + 1$. -/
theorem localAntimagicChromaticNumber_firecrackerGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (firecrackerGraph n k).localAntimagicChromaticNumber = (n * k - n + 1 : ℕ) := by
  refine le_antisymm (firecracker_upper_all hn hk).2 ?_
  have htree : (firecrackerGraph n k).IsTree := isTree_firecrackerGraph (by omega) (by omega)
  have hcard : 3 ≤ Nat.card (Fin n × Option (Fin k)) := by
    rw [natCard_vertex_firecrackerGraph]
    nlinarith
  have hlow := htree.leafSet_ncard_add_one_le_localAntimagicChromaticNumber hcard
  rw [ncard_leafSet_firecrackerGraph hn hk] at hlow
  have hmul : n * (k - 1) + 1 = n * k - n + 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rwa [hmul] at hlow

end Papers.arxiv_2602_01562
