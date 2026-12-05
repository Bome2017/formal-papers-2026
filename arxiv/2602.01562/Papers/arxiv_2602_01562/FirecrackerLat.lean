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
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagicTotal

/-!
# Local Antimagic Total Chromatic Number of Firecracker Graphs

This module formalizes the local antimagic total chromatic number results on $(n, k)$-firecracker
graphs $F_{n, k}$ (`firecrackerGraph n k`) and their join with $K_1$ from
`Antimagic.tex` (`arXiv:2602.01562v1`, lines 466--826) under
standard Lean axioms:

- `Papers.arxiv_2602_01562.two_le_localAntimagicTotalChromaticNumber_firecrackerGraph` and
  `Papers.arxiv_2602_01562.two_le_localAntimagicTotalChromaticNumber_firecrackerGraph'`
  (lines 468--475): $\chi(F_{n, k}) = 2 \le \chi_{\mathrm{lat}}(F_{n, k})$ for $1 \le n, 1 \le k$.
- `Papers.arxiv_2602_01562.localAntimagicTotalChromaticNumber_firecrackerGraph_one_left`
  (lines 475, 576): $\chi_{\mathrm{lat}}(F_{1, k}) = 2$ for $1 \le k$ ($F_{1, k} \cong S_k$).
- `Papers.arxiv_2602_01562.localAntimagicTotalChromaticNumber_firecrackerGraph_one_right`
  (lines 476--568): $\chi_{\mathrm{lat}}(F_{n, 1}) = 2$ for $3 \le n$.
- `Papers.arxiv_2602_01562.localAntimagicChromaticNumber_join_firecrackerGraph_one_right`
  (lines 570--574): $\chi_{\mathrm{la}}(F_{n, 1} \vee K_1) = 3$ for $3 \le n$.
- `Papers.arxiv_2602_01562.localAntimagicTotalChromaticNumber_firecrackerGraph_two_left_bounds`
  (lines 578--602): $2 \le \chi_{\mathrm{lat}}(F_{2, k}) \le 3$ for $3 \le k$.
- `Papers.arxiv_2602_01562.localAntimagicTotalChromaticNumber_firecrackerGraph_bounds`
  (lines 604--826): $2 \le \chi_{\mathrm{lat}}(F_{n, k}) \le 3$ for $3 \le n$ and $2 \le k$.

## Formalization Notes

Minor typographical slips in proof display formulas of `Antimagic.tex` (`arXiv:2602.01562v1`)
repaired in the constructive witnesses (with zero effect on any theorem statement):
- Lines 500, 502, 506, 515 ($F_{n, 1}$, $n \ge 5$ odd): even spine formula $i / 2$, star-edge
  left-hand side $g(u_i v_{i, 1})$ with $(5 n - 1 - i) / 2$ at $i = n - 3, n - 1$, and
  $g(u_1) = 4 n - 2$.
- Lines 538--564 ($F_{n, 1}$, $n \ge 6$ even): explicit $2$-color witness onto $[1, 23]$ at
  $n = 6$ (where $n - 5 = 1$); for $n \ge 8$ even, star-edge left-hand side $g(u_i v_{i, 1})$
  includes $i = n - 3, n$, $g(v_{i, 1})$ excludes $i = n - 5$ on the odd branch, and $g(u_i)$
  includes $i = 1$.
- Lines 642--643 ($F_{3, k}$, $k$ even): $g(v_{3, 1}) = 3 k$ and $g(v_{3, 2}) = 6 k + 3$.
- Line 718 ($F_{n, k}$, $k$ even and $n$ even, $1 < i \le n - 2$ odd):
  $g(v_{i, 1}) = n k - 1 + (3 n + 1 - i) / 2$.
-/

public section

namespace Papers.arxiv_2602_01562

open SimpleGraph

/-! ### 1. Reusable Firecracker Total Labeling API -/

private noncomputable def firecrackerTotalLabeling {n k : ℕ} {M : Type*} (hk : 1 ≤ k)
    (gU : Fin n → M) (gV : Fin n → Fin k → M)
    (gStar : Fin n → Fin k → M) (gSpine : Fin (n - 1) → M) :
    (Fin n × Option (Fin k)) ⊕ (firecrackerGraph n k).edgeSet → M :=
  Sum.elim (fun x ↦ match x.2 with | none => gU x.1 | some j => gV x.1 j)
    (firecrackerEdgeLabeling hk gStar gSpine)

private def firecrackerFlatFn {n k : ℕ} {M : Type*}
    (gU : Fin n → M) (gV : Fin n → Fin k → M)
    (gStar : Fin n → Fin k → M) (gSpine : Fin (n - 1) → M) :
    (Fin n × Option (Fin k)) ⊕ ((Fin n × Fin k) ⊕ Fin (n - 1)) → M
  | .inl (i, none) => gU i
  | .inl (i, some j) => gV i j
  | .inr (.inl (i, j)) => gStar i j
  | .inr (.inr s) => gSpine s

private lemma card_firecrackerFlatDom {n k : ℕ} (hn : 1 ≤ n) :
    Fintype.card ((Fin n × Option (Fin k)) ⊕ ((Fin n × Fin k) ⊕ Fin (n - 1))) =
      2 * n * k + 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  rw [show n * (k + 1) + (n * k + (n - 1)) = 2 * (n * k) + n + (n - 1) from by ring, ← mul_assoc]
  omega

private lemma bijOn_Icc_of_mapsTo_of_surj {α : Type*} [Fintype α] {m : ℕ}
    (hcard : Fintype.card α = m) {φ : α → ℕ}
    (hmap : ∀ a, 1 ≤ φ a ∧ φ a ≤ m) (hsurj : ∀ y, 1 ≤ y → y ≤ m → ∃ a, φ a = y) :
    Set.BijOn φ Set.univ (Set.Icc 1 m) := by
  let φ' : α → Finset.Icc 1 m := fun a ↦ ⟨φ a, Finset.mem_Icc.mpr (hmap a)⟩
  have hcard_eq : Fintype.card α = Fintype.card (Finset.Icc 1 m) := by
    rw [Fintype.card_coe, Nat.card_Icc]; omega
  have hφ'_surj : Function.Surjective φ' := fun ⟨y, hy⟩ ↦ by
    obtain ⟨h1, hm⟩ := Finset.mem_Icc.mp hy
    obtain ⟨a, ha⟩ := hsurj y h1 hm; exact ⟨a, Subtype.ext ha⟩
  have hφ'_bij : Function.Bijective φ' :=
    (Fintype.bijective_iff_surjective_and_card φ').mpr ⟨hφ'_surj, hcard_eq⟩
  exact bijOn_Icc_of_mapsTo_of_inj hcard hmap fun a b hab ↦ hφ'_bij.1 (Subtype.ext hab)

private lemma isBijectiveTotalLabeling_firecracker_of_bijOn {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {gU : Fin n → ℕ} {gV gStar : Fin n → Fin k → ℕ} {gSpine : Fin (n - 1) → ℕ}
    (hbij : Set.BijOn (firecrackerFlatFn gU gV gStar gSpine) Set.univ
      (Set.Icc 1 (2 * n * k + 2 * n - 1))) :
    (firecrackerGraph n k).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling hk gU gV gStar gSpine) := by
  rw [isBijectiveTotalLabeling_iff, natCard_vertex_firecrackerGraph,
    ncard_edgeSet_firecrackerGraph hn hk]
  have htot : n * (k + 1) + (n * k + n - 1) = 2 * n * k + 2 * n - 1 := by
    have : n * (k + 1) = n * k + n := by ring
    have : 2 * n * k = n * k + n * k := by ring
    omega
  rw [htot]
  let eqv := (Equiv.refl (Fin n × Option (Fin k))).sumCongr (firecrackerEdgeEquiv (n := n) hk).symm
  have hcomp : firecrackerTotalLabeling hk gU gV gStar gSpine =
      firecrackerFlatFn gU gV gStar gSpine ∘ eqv := by
    funext x; rcases x with ⟨i, _ | j⟩ | e
    · rfl
    · rfl
    · change (firecrackerEdgeLabeling hk gStar gSpine : (firecrackerGraph n k).edgeSet → ℕ) e =
        firecrackerFlatFn gU gV gStar gSpine (Sum.inr ((firecrackerEdgeEquiv (n := n) hk).symm e))
      rw [firecrackerEdgeLabeling_def, Function.comp_apply]
      rcases (firecrackerEdgeEquiv (n := n) hk).symm e with ⟨i, j⟩ | s <;> rfl
  rw [hcomp]; exact hbij.comp eqv.bijective.bijOn_univ

private lemma isBijectiveTotalLabeling_firecracker_of_surj {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {gU : Fin n → ℕ} {gV gStar : Fin n → Fin k → ℕ} {gSpine : Fin (n - 1) → ℕ}
    (hU : ∀ i, 1 ≤ gU i ∧ gU i ≤ 2 * n * k + 2 * n - 1)
    (hV : ∀ i j, 1 ≤ gV i j ∧ gV i j ≤ 2 * n * k + 2 * n - 1)
    (hStar : ∀ i j, 1 ≤ gStar i j ∧ gStar i j ≤ 2 * n * k + 2 * n - 1)
    (hSpine : ∀ s, 1 ≤ gSpine s ∧ gSpine s ≤ 2 * n * k + 2 * n - 1)
    (hsurj : ∀ y, 1 ≤ y → y ≤ 2 * n * k + 2 * n - 1 →
      (∃ i, gU i = y) ∨ (∃ i j, gV i j = y) ∨
        (∃ i j, gStar i j = y) ∨ (∃ s, gSpine s = y)) :
    (firecrackerGraph n k).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling hk gU gV gStar gSpine) := by
  refine isBijectiveTotalLabeling_firecracker_of_bijOn hn hk
    (bijOn_Icc_of_mapsTo_of_surj (card_firecrackerFlatDom hn) ?_ ?_)
  · rintro (⟨i, _ | j⟩ | ⟨i, j⟩ | s)
    · exact hU i
    · exact hV i j
    · exact hStar i j
    · exact hSpine s
  · intro y h1 hm
    rcases hsurj y h1 hm with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨.inl (i, none), rfl⟩
    · exact ⟨.inl (i, some j), rfl⟩
    · exact ⟨.inr (.inl (i, j)), rfl⟩
    · exact ⟨.inr (.inr s), rfl⟩

private lemma hitU {P₂ P₃ P₄ : Prop} {α : Type*} {Q : α → Prop} (i : α) (h : Q i) :
    (∃ x, Q x) ∨ P₂ ∨ P₃ ∨ P₄ := Or.inl ⟨i, h⟩

private lemma hitV {P₁ P₃ P₄ : Prop} {α β : Type*} {Q : α → β → Prop} (i : α) (j : β) (h : Q i j) :
    P₁ ∨ (∃ x z, Q x z) ∨ P₃ ∨ P₄ := Or.inr (Or.inl ⟨i, j, h⟩)

private lemma hitStar {P₁ P₂ P₄ : Prop} {α β : Type*} {Q : α → β → Prop}
    (i : α) (j : β) (h : Q i j) : P₁ ∨ P₂ ∨ (∃ x z, Q x z) ∨ P₄ :=
  Or.inr (Or.inr (Or.inl ⟨i, j, h⟩))

private lemma hitSpine {P₁ P₂ P₃ : Prop} {α : Type*} {Q : α → Prop} (s : α) (h : Q s) :
    P₁ ∨ P₂ ∨ P₃ ∨ (∃ x, Q x) := Or.inr (Or.inr (Or.inr ⟨s, h⟩))

private lemma isBijectiveTotalLabeling_firecracker_of_finset {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {gU : Fin n → ℕ} {gV gStar : Fin n → Fin k → ℕ} {gSpine : Fin (n - 1) → ℕ}
    (himg : Finset.univ.image (firecrackerFlatFn gU gV gStar gSpine) =
      Finset.Icc 1 (2 * n * k + 2 * n - 1)) :
    (firecrackerGraph n k).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling hk gU gV gStar gSpine) := by
  refine isBijectiveTotalLabeling_firecracker_of_bijOn hn hk
    (bijOn_Icc_of_mapsTo_of_surj (card_firecrackerFlatDom hn) ?_ ?_)
  · intro a
    have ha : firecrackerFlatFn gU gV gStar gSpine a ∈ Finset.Icc 1 (2 * n * k + 2 * n - 1) := by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact Finset.mem_Icc.mp ha
  · intro y h1 hm
    have hy : y ∈ Finset.univ.image (firecrackerFlatFn gU gV gStar gSpine) := by
      rw [himg]; exact Finset.mem_Icc.mpr ⟨h1, hm⟩
    exact Finset.mem_image.mp hy |>.imp fun _ h ↦ h.2

private lemma inducedTotalWeight_firecrackerTotalLabeling_none {n k : ℕ} (hk : 1 ≤ k)
    (gU : Fin n → ℕ) (gV gStar : Fin n → Fin k → ℕ) (gSpine : Fin (n - 1) → ℕ) (i : Fin n) :
    (firecrackerGraph n k).inducedTotalWeight
        (firecrackerTotalLabeling hk gU gV gStar gSpine) (i, none) =
      gU i + ∑ j : Fin k, gStar i j := by
  rw [inducedTotalWeight_apply]
  exact congrArg (gU i + ·) (inducedWeight_firecracker_none hk gStar gSpine i)

private lemma inducedTotalWeight_firecrackerTotalLabeling_leaf {n k : ℕ} (hk : 1 ≤ k)
    (gU : Fin n → ℕ) (gV gStar : Fin n → Fin k → ℕ) (gSpine : Fin (n - 1) → ℕ)
    (i : Fin n) {j : Fin k} (hj : j.val ≠ 0) :
    (firecrackerGraph n k).inducedTotalWeight
        (firecrackerTotalLabeling hk gU gV gStar gSpine) (i, some j) =
      gV i j + gStar i j := by
  rw [inducedTotalWeight_apply]
  exact congrArg (gV i j + ·) (inducedWeight_firecracker_leaf hk gStar gSpine i hj)

private lemma inducedTotalWeight_firecrackerTotalLabeling_spine {n k : ℕ} (hk : 1 ≤ k)
    (gU : Fin n → ℕ) (gV gStar : Fin n → Fin k → ℕ) (gSpine : Fin (n - 1) → ℕ) (i : Fin n) :
    (firecrackerGraph n k).inducedTotalWeight
        (firecrackerTotalLabeling hk gU gV gStar gSpine) (i, some ⟨0, hk⟩) =
      gV i ⟨0, hk⟩ + gStar i ⟨0, hk⟩ +
        (if hi0 : 0 < i.val then gSpine ⟨i.val - 1, by omega⟩ else 0) +
        (if hi1 : i.val + 1 < n then gSpine ⟨i.val, by omega⟩ else 0) := by
  rw [inducedTotalWeight_apply]
  have hw := inducedWeight_firecracker_spine hk gStar gSpine i
  change gV i ⟨0, hk⟩ + (firecrackerGraph n k).inducedWeight
    (firecrackerEdgeLabeling hk gStar gSpine) (i, some ⟨0, hk⟩) = _
  rw [hw]; omega

private lemma sum_inl_firecrackerTotalLabeling {n k : ℕ} (hk : 1 ≤ k)
    (gU : Fin n → ℕ) (gV gStar : Fin n → Fin k → ℕ) (gSpine : Fin (n - 1) → ℕ) :
    ∑ x : Fin n × Option (Fin k),
        firecrackerTotalLabeling hk gU gV gStar gSpine (Sum.inl x) =
      (∑ i : Fin n, gU i) + ∑ i : Fin n, ∑ j : Fin k, gV i j := by
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_option, Finset.sum_add_distrib]; rfl

private lemma exists_two_color_firecracker_one_right {n : ℕ}
    {gU gV1 gStar1 : Fin n → ℕ} {gSpine : Fin (n - 1) → ℕ} {c₀ c₁ : ℕ} (hc : c₀ ≠ c₁)
    (hbij : (firecrackerGraph n 1).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling (le_rfl : 1 ≤ 1) gU (fun i _ ↦ gV1 i)
        (fun i _ ↦ gStar1 i) gSpine))
    (hwU : ∀ i : Fin n, gU i + gStar1 i = if Even i.val then c₀ else c₁)
    (hwV : ∀ i : Fin n,
      gV1 i + gStar1 i +
        (if hi0 : 0 < i.val then gSpine ⟨i.val - 1, by omega⟩ else 0) +
        (if hi1 : i.val + 1 < n then gSpine ⟨i.val, by omega⟩ else 0) =
      if Even i.val then c₁ else c₀)
    (hsum : c₀ < (∑ i : Fin n, gU i) + (∑ i : Fin n, gV1 i) ∧
      c₁ < (∑ i : Fin n, gU i) + (∑ i : Fin n, gV1 i)) :
    ∃ g : (Fin n × Option (Fin 1)) ⊕ (firecrackerGraph n 1).edgeSet → ℕ,
      (firecrackerGraph n 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph n 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin n × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph n 1).totalWeightSet g := by
  let g := firecrackerTotalLabeling (le_rfl : 1 ≤ 1) gU (fun i _ ↦ gV1 i)
    (fun i _ ↦ gStar1 i) gSpine
  have hwtU : ∀ i : Fin n, (firecrackerGraph n 1).inducedTotalWeight g (i, none) =
      if Even i.val then c₀ else c₁ := fun i ↦ by
    rw [inducedTotalWeight_firecrackerTotalLabeling_none, Fin.sum_univ_one]; exact hwU i
  have hwtV : ∀ (i : Fin n) (j : Fin 1),
      (firecrackerGraph n 1).inducedTotalWeight g (i, some j) =
        if Even i.val then c₁ else c₀ := fun i j ↦ by
    rw [Subsingleton.elim j ⟨0, Nat.one_pos⟩,
      inducedTotalWeight_firecrackerTotalLabeling_spine (le_rfl : 1 ≤ 1)]; exact hwV i
  have hloc : (firecrackerGraph n 1).IsLocalAntimagicTotalLabeling g := by
    rw [isLocalAntimagicTotalLabeling_iff]; refine ⟨hbij, fun u v huv ↦ ?_⟩
    rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩
    · exact absurd huv firecrackerGraph_adj_none_none
    · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_none_some.mp huv
      rw [hwtU, hwtV]; split_ifs <;> [exact hc; exact hc.symm]
    · obtain rfl : i₁ = i₂ := firecrackerGraph_adj_some_none.mp huv
      rw [hwtV, hwtU]; split_ifs <;> [exact hc.symm; exact hc]
    · obtain ⟨_, _, hp⟩ := firecrackerGraph_adj_some_some.mp huv
      rw [hwtV, hwtV]; have := pathGraph_adj.mp hp; simp only [Nat.even_iff]; split_ifs <;> omega
  have hsub : (firecrackerGraph n 1).totalWeightSet g ⊆ {c₀, c₁} := by
    intro c hc_mem; obtain ⟨⟨i, _ | j⟩, rfl⟩ := mem_totalWeightSet_iff.mp hc_mem
    · rw [hwtU]; split_ifs <;> simp
    · rw [hwtV]; split_ifs <;> simp
  have hncard : ((firecrackerGraph n 1).totalWeightSet g).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
  have hnotmem : (∑ x : Fin n × Option (Fin 1), g (Sum.inl x)) ∉
      (firecrackerGraph n 1).totalWeightSet g := fun hmem ↦ by
    have hmem' := hsub hmem; rw [sum_inl_firecrackerTotalLabeling] at hmem'
    simp only [Fin.sum_univ_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'; omega
  exact ⟨g, hloc, hncard, hnotmem⟩

private lemma localAntimagicTotalChromaticNumber_firecracker_le_three {n k : ℕ} (hk : 1 ≤ k)
    {gU : Fin n → ℕ} {gV gStar : Fin n → Fin k → ℕ} {gSpine : Fin (n - 1) → ℕ}
    {cU cEven cOdd : ℕ} (hEO : cEven ≠ cOdd) (hUE : cU ≠ cEven) (hUO : cU ≠ cOdd)
    (hbij : (firecrackerGraph n k).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling hk gU gV gStar gSpine))
    (hwU : ∀ i : Fin n, gU i + ∑ j : Fin k, gStar i j = cU)
    (hwLeaf : ∀ (i : Fin n) (j : Fin k), j.val ≠ 0 →
      gV i j + gStar i j = cEven ∨ gV i j + gStar i j = cOdd)
    (hwSpine : ∀ i : Fin n,
      gV i ⟨0, hk⟩ + gStar i ⟨0, hk⟩ +
        (if hi0 : 0 < i.val then gSpine ⟨i.val - 1, by omega⟩ else 0) +
        (if hi1 : i.val + 1 < n then gSpine ⟨i.val, by omega⟩ else 0) =
      if Even i.val then cEven else cOdd) :
    (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  let g := firecrackerTotalLabeling hk gU gV gStar gSpine
  have hwtU : ∀ i : Fin n, (firecrackerGraph n k).inducedTotalWeight g (i, none) = cU := fun i ↦ by
    rw [inducedTotalWeight_firecrackerTotalLabeling_none, hwU]
  have hwtSome : ∀ (i : Fin n) (j : Fin k),
      (firecrackerGraph n k).inducedTotalWeight g (i, some j) = cEven ∨
        (firecrackerGraph n k).inducedTotalWeight g (i, some j) = cOdd := fun i j ↦ by
    by_cases hj : j.val = 0
    · rw [(Fin.ext hj : j = ⟨0, hk⟩), inducedTotalWeight_firecrackerTotalLabeling_spine, hwSpine]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rw [inducedTotalWeight_firecrackerTotalLabeling_leaf hk _ _ _ _ i hj]; exact hwLeaf i j hj
  have hloc : (firecrackerGraph n k).IsLocalAntimagicTotalLabeling g := by
    rw [isLocalAntimagicTotalLabeling_iff]; refine ⟨hbij, fun u v huv ↦ ?_⟩
    rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩
    · exact absurd huv firecrackerGraph_adj_none_none
    · rw [hwtU]; rcases hwtSome i₂ j₂ with h | h <;> rw [h] <;> [exact hUE; exact hUO]
    · rw [hwtU]; rcases hwtSome i₁ j₁ with h | h <;> rw [h] <;> [exact hUE.symm; exact hUO.symm]
    · obtain ⟨hj₁, hj₂, hp⟩ := firecrackerGraph_adj_some_some.mp huv
      rw [(Fin.ext hj₁ : j₁ = ⟨0, hk⟩), (Fin.ext hj₂ : j₂ = ⟨0, hk⟩),
        inducedTotalWeight_firecrackerTotalLabeling_spine,
        inducedTotalWeight_firecrackerTotalLabeling_spine, hwSpine, hwSpine]
      have := pathGraph_adj.mp hp; simp only [Nat.even_iff]; split_ifs <;> omega
  have hsub : (firecrackerGraph n k).totalWeightSet g ⊆ {cU, cEven, cOdd} := by
    intro c hc_mem; obtain ⟨⟨i, _ | j⟩, rfl⟩ := mem_totalWeightSet_iff.mp hc_mem
    · rw [hwtU]; simp
    · rcases hwtSome i j with h | h <;> rw [h] <;> simp
  have hncard : ((firecrackerGraph n k).totalWeightSet g).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp))))
  exact (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hloc).trans
    (by exact_mod_cast hncard)

/-! ### 2. Chromatic Lower Bound and $n = 1$ Star Boundary -/

/-- For every $(n, k)$-firecracker graph $F_{n, k}$ with $1 \le n$ and $1 \le k$, the proper vertex
chromatic number equals $2$ and bounds the local antimagic total chromatic number from below:
$\chi(F_{n, k}) = 2 \le \chi_{\mathrm{lat}}(F_{n, k})$. -/
theorem two_le_localAntimagicTotalChromaticNumber_firecrackerGraph {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (firecrackerGraph n k).chromaticNumber = 2 ∧
      (firecrackerGraph n k).chromaticNumber ≤
        (firecrackerGraph n k).localAntimagicTotalChromaticNumber :=
  ⟨chromaticNumber_firecrackerGraph hn hk,
    chromaticNumber_le_localAntimagicTotalChromaticNumber⟩

/-- For every $(n, k)$-firecracker graph $F_{n, k}$ with $1 \le n$ and $1 \le k$,
$2 \le \chi_{\mathrm{lat}}(F_{n, k})$. -/
theorem two_le_localAntimagicTotalChromaticNumber_firecrackerGraph' {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 ≤ (firecrackerGraph n k).localAntimagicTotalChromaticNumber := by
  obtain ⟨hchi, hle⟩ := two_le_localAntimagicTotalChromaticNumber_firecrackerGraph hn hk
  rwa [← hchi]

/-- For $n = 1$ and $1 \le k$, the firecracker graph $F_{1, k} \cong S_k$ (including
$F_{1, 1} \cong K_2$) has local antimagic total chromatic number $2$. -/
theorem localAntimagicTotalChromaticNumber_firecrackerGraph_one_left {k : ℕ} (hk : 1 ≤ k) :
    (firecrackerGraph 1 k).localAntimagicTotalChromaticNumber = 2 :=
  (firecrackerGraphOneIsoStarGraph k).localAntimagicTotalChromaticNumber_eq.trans
    (localAntimagicTotalChromaticNumber_starGraph hk)

/-! ### 3. Exact Determination $\chi_{\mathrm{lat}}(F_{n, 1}) = 2$ and Join Corollary -/

private lemma exists_witness_firecracker_three_one :
    ∃ g : (Fin 3 × Option (Fin 1)) ⊕ (firecrackerGraph 3 1).edgeSet → ℕ,
      (firecrackerGraph 3 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph 3 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin 3 × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph 3 1).totalWeightSet g :=
  exists_two_color_firecracker_one_right (gU := ![8, 10, 7]) (gV1 := ![11, 3, 9])
    (gStar1 := ![4, 6, 5]) (gSpine := ![1, 2]) (c₀ := 12) (c₁ := 16) (by decide)
    (isBijectiveTotalLabeling_firecracker_of_finset (by decide) le_rfl (by decide))
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide)

private lemma exists_witness_firecracker_four_one :
    ∃ g : (Fin 4 × Option (Fin 1)) ⊕ (firecrackerGraph 4 1).edgeSet → ℕ,
      (firecrackerGraph 4 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph 4 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin 4 × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph 4 1).totalWeightSet g :=
  exists_two_color_firecracker_one_right (gU := ![14, 12, 13, 11]) (gV1 := ![15, 6, 10, 7])
    (gStar1 := ![4, 8, 5, 9]) (gSpine := ![1, 3, 2]) (c₀ := 18) (c₁ := 20) (by decide)
    (isBijectiveTotalLabeling_firecracker_of_finset (by decide) le_rfl (by decide))
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide)

private lemma exists_witness_firecracker_six_one :
    ∃ g : (Fin 6 × Option (Fin 1)) ⊕ (firecrackerGraph 6 1).edgeSet → ℕ,
      (firecrackerGraph 6 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph 6 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin 6 × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph 6 1).totalWeightSet g :=
  exists_two_color_firecracker_one_right (gU := ![17, 20, 16, 21, 19, 23])
    (gV1 := ![12, 10, 5, 18, 15, 22]) (gStar1 := ![13, 9, 14, 8, 11, 6])
    (gSpine := ![4, 7, 3, 1, 2]) (c₀ := 30) (c₁ := 29) (by decide)
    (isBijectiveTotalLabeling_firecracker_of_finset (by decide) le_rfl (by decide))
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide)

private def fn1OddSpine (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S = n - 1 then (3 * n + 1) / 2 else if S % 2 = 1 then (n + S) / 2 else S / 2

private def fn1OddStar (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then n + 1 else if I = n then n else if I % 2 = 1 then (3 * n + 2 - I) / 2
  else if I = n - 3 ∨ I = n - 1 then (5 * n - 1 - I) / 2 else (4 * n - I) / 2

private def fn1OddV (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then (7 * n - 3) / 2 else if I % 2 = 1 then (6 * n - 1 - I) / 2
  else if I = n - 3 then (3 * n + 3) / 2 else if I = n - 1 then (n - 1) / 2
  else (5 * n - 1 - I) / 2

private def fn1OddU (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then 4 * n - 2 else if I = n then 4 * n - 1 else if I % 2 = 1 then (7 * n - 4 + I) / 2
  else if I = n - 3 ∨ I = n - 1 then (5 * n + 1 + I) / 2 else (6 * n + I) / 2

private lemma fn1Odd_isBijective {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    (firecrackerGraph n 1).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling (le_rfl : 1 ≤ 1) (fn1OddU n)
        (fun i _ ↦ fn1OddV n i) (fun i _ ↦ fn1OddStar n i) (fn1OddSpine n)) := by
  refine isBijectiveTotalLabeling_firecracker_of_surj (by omega) le_rfl
    (fun i ↦ by have := i.isLt; dsimp only [fn1OddU]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp only [fn1OddV]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp only [fn1OddStar]; split_ifs <;> omega)
    (fun s ↦ by have := s.isLt; dsimp only [fn1OddSpine]; split_ifs <;> omega)
    fun y hy1 hym ↦ ?_
  by_cases hb1 : y ≤ n + 1
  · by_cases h1 : y ≤ (n - 3) / 2
    · refine hitSpine ⟨2 * y - 1, by omega⟩ ?_; dsimp only [fn1OddSpine]; split_ifs <;> omega
    by_cases h2 : y = (n - 1) / 2
    · refine hitV ⟨n - 2, by omega⟩ 0 ?_; dsimp only [fn1OddV]; split_ifs <;> omega
    by_cases h3 : y ≤ n - 1
    · refine hitSpine ⟨2 * y - n - 1, by omega⟩ ?_; dsimp only [fn1OddSpine]; split_ifs <;> omega
    by_cases h4 : y = n
    · refine hitStar ⟨n - 1, by omega⟩ 0 ?_; dsimp only [fn1OddStar]; split_ifs <;> omega
    refine hitStar ⟨0, by omega⟩ 0 ?_; dsimp only [fn1OddStar]; split_ifs <;> omega
  by_cases hb2 : y ≤ 2 * n + 1
  · by_cases h6 : y ≤ (3 * n - 1) / 2
    · refine hitStar ⟨3 * n + 1 - 2 * y, by omega⟩ 0 ?_
      dsimp only [fn1OddStar]; split_ifs <;> omega
    by_cases h7 : y = (3 * n + 1) / 2
    · refine hitSpine ⟨n - 2, by omega⟩ ?_; dsimp only [fn1OddSpine]; split_ifs <;> omega
    by_cases h8 : y = (3 * n + 3) / 2
    · refine hitV ⟨n - 4, by omega⟩ 0 ?_; dsimp only [fn1OddV]; split_ifs <;> omega
    by_cases h9 : y ≤ 2 * n - 1
    · refine hitStar ⟨4 * n - 2 * y - 1, by omega⟩ 0 ?_
      dsimp only [fn1OddStar]; split_ifs <;> omega
    by_cases h10 : y = 2 * n
    · refine hitStar ⟨n - 2, by omega⟩ 0 ?_; dsimp only [fn1OddStar]; split_ifs <;> omega
    refine hitStar ⟨n - 4, by omega⟩ 0 ?_; dsimp only [fn1OddStar]; split_ifs <;> omega
  by_cases hb3 : y ≤ 3 * n
  · by_cases h12 : y ≤ (5 * n - 3) / 2
    · refine hitV ⟨5 * n - 2 - 2 * y, by omega⟩ 0 ?_; dsimp only [fn1OddV]; split_ifs <;> omega
    by_cases h13 : y ≤ 3 * n - 2
    · refine hitV ⟨6 * n - 2 - 2 * y, by omega⟩ 0 ?_; dsimp only [fn1OddV]; split_ifs <;> omega
    by_cases h14 : y = 3 * n - 1
    · refine hitU ⟨n - 4, by omega⟩ ?_; dsimp only [fn1OddU]; split_ifs <;> omega
    refine hitU ⟨n - 2, by omega⟩ ?_; dsimp only [fn1OddU]; split_ifs <;> omega
  by_cases h16 : y ≤ (7 * n - 5) / 2
  · refine hitU ⟨2 * y - 6 * n - 1, by omega⟩ ?_; dsimp only [fn1OddU]; split_ifs <;> omega
  by_cases h17 : y = (7 * n - 3) / 2
  · refine hitV ⟨0, by omega⟩ 0 ?_; dsimp only [fn1OddV]; split_ifs <;> omega
  by_cases h18 : y ≤ 4 * n - 3
  · refine hitU ⟨2 * y + 3 - 7 * n, by omega⟩ ?_; dsimp only [fn1OddU]; split_ifs <;> omega
  by_cases h19 : y = 4 * n - 2
  · refine hitU ⟨0, by omega⟩ ?_; dsimp only [fn1OddU]; split_ifs <;> omega
  refine hitU ⟨n - 1, by omega⟩ ?_; dsimp only [fn1OddU]; split_ifs <;> omega

private lemma fn1Odd_spine_wt {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) (i : Fin n) :
    fn1OddV n i + fn1OddStar n i +
      (if hi0 : 0 < i.val then fn1OddSpine n ⟨i.val - 1, by omega⟩ else 0) +
      (if hi1 : i.val + 1 < n then fn1OddSpine n ⟨i.val, by omega⟩ else 0) =
    if Even i.val then 5 * n else 5 * n - 1 := by
  have hi := i.isLt
  simp only [Nat.even_iff]
  by_cases c1 : i.val + 1 = 1
  · split_ifs <;> first | omega |
      (dsimp only [fn1OddV, fn1OddStar, fn1OddSpine]; split_ifs <;> omega)
  by_cases c2 : i.val + 1 = n
  · split_ifs <;> first | omega |
      (dsimp only [fn1OddV, fn1OddStar, fn1OddSpine]; split_ifs <;> omega)
  by_cases c3 : (i.val + 1) % 2 = 1
  · split_ifs <;> first | omega |
      (dsimp only [fn1OddV, fn1OddStar, fn1OddSpine]; split_ifs <;> omega)
  by_cases c4 : i.val + 1 = n - 3
  · have hc45 : i.val + 1 = n - 3 ∨ i.val + 1 = n - 1 := Or.inl c4
    split_ifs <;> first | omega |
      (dsimp only [fn1OddV, fn1OddStar, fn1OddSpine]; split_ifs <;> omega)
  by_cases c5 : i.val + 1 = n - 1
  · have hc45 : i.val + 1 = n - 3 ∨ i.val + 1 = n - 1 := Or.inr c5
    split_ifs <;> first | omega |
      (dsimp only [fn1OddV, fn1OddStar, fn1OddSpine]; split_ifs <;> omega)
  · have hc45 : ¬ (i.val + 1 = n - 3 ∨ i.val + 1 = n - 1) := by omega
    split_ifs <;> first | omega |
      (dsimp only [fn1OddV, fn1OddStar, fn1OddSpine]; split_ifs <;> omega)

private lemma exists_witness_firecracker_odd_one {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    ∃ g : (Fin n × Option (Fin 1)) ⊕ (firecrackerGraph n 1).edgeSet → ℕ,
      (firecrackerGraph n 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph n 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin n × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph n 1).totalWeightSet g := by
  have hsum_gt : 5 * n < (∑ i : Fin n, fn1OddU n i) + ∑ i : Fin n, fn1OddV n i := by
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨n - 1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by have := Fin.mk.inj h; omega
    have hpair : fn1OddU n i₀ + fn1OddU n i₁ ≤ ∑ i : Fin n, fn1OddU n i := by
      rw [← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hv₀ : fn1OddU n i₀ = 4 * n - 2 := by dsimp only [fn1OddU, i₀]; split_ifs <;> omega
    have hv₁ : fn1OddU n i₁ = 4 * n - 1 := by dsimp only [fn1OddU, i₁]; split_ifs <;> omega
    omega
  refine exists_two_color_firecracker_one_right (c₀ := 5 * n - 1) (c₁ := 5 * n)
    (by omega) (fn1Odd_isBijective hn hodd) (fun i ↦ ?_) (fn1Odd_spine_wt hn hodd)
    ⟨by omega, hsum_gt⟩
  have := i.isLt
  by_cases hp : (i.val + 1) % 2 = 1 <;>
    simp only [fn1OddU, fn1OddStar, Nat.even_iff] <;> split_ifs <;> omega

private def fn1EvenSpine (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S = n - 1 then (3 * n) / 2 else if S % 2 = 1 then (S + 1) / 2 else (n + S) / 2

private def fn1EvenStar (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 2 then n else if I = n - 5 then 2 * n + 2 else if I = n - 1 then 2 * n
  else if I % 2 = 1 then (4 * n - 1 - I) / 2 else (3 * n + 2 - I) / 2

private def fn1EvenV (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then 3 * n - 1 else if I = 2 then (7 * n - 4) / 2
  else if I = n - 5 then (3 * n + 4) / 2 else if I = n - 1 then n / 2
  else if I % 2 = 1 then (5 * n - 1 - I) / 2 else (6 * n - 2 - I) / 2

private def fn1EvenU (n : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 2 then 4 * n - 1 else if I = n - 5 then 3 * n - 2 else if I = n - 1 then 3 * n
  else if I % 2 = 1 then (6 * n + 1 + I) / 2 else (7 * n - 4 + I) / 2

private lemma fn1Even_isBijective {n : ℕ} (hn : 8 ≤ n) (heven : n % 2 = 0) :
    (firecrackerGraph n 1).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling (le_rfl : 1 ≤ 1) (fn1EvenU n)
        (fun i _ ↦ fn1EvenV n i) (fun i _ ↦ fn1EvenStar n i) (fn1EvenSpine n)) := by
  refine isBijectiveTotalLabeling_firecracker_of_surj (by omega) le_rfl
    (fun i ↦ by have := i.isLt; dsimp only [fn1EvenU]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp only [fn1EvenV]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp only [fn1EvenStar]; split_ifs <;> omega)
    (fun s ↦ by have := s.isLt; dsimp only [fn1EvenSpine]; split_ifs <;> omega)
    fun y hy1 hym ↦ ?_
  by_cases hb1 : y ≤ (3 * n) / 2
  · by_cases h1 : y ≤ n / 2 - 1
    · refine hitSpine ⟨2 * y - 2, by omega⟩ ?_; dsimp only [fn1EvenSpine]; split_ifs <;> omega
    by_cases h2 : y = n / 2
    · refine hitV ⟨n - 2, by omega⟩ 0 ?_; dsimp only [fn1EvenV]; split_ifs <;> omega
    by_cases h3 : y ≤ n - 1
    · refine hitSpine ⟨2 * y - n - 1, by omega⟩ ?_; dsimp only [fn1EvenSpine]; split_ifs <;> omega
    by_cases h4 : y = n
    · refine hitStar ⟨1, by omega⟩ 0 ?_; dsimp only [fn1EvenStar]; split_ifs <;> omega
    by_cases h5 : y ≤ (3 * n) / 2 - 1
    · refine hitStar ⟨3 * n + 1 - 2 * y, by omega⟩ 0 ?_
      dsimp only [fn1EvenStar]; split_ifs <;> omega
    refine hitSpine ⟨n - 2, by omega⟩ ?_; dsimp only [fn1EvenSpine]; split_ifs <;> omega
  by_cases hb2 : y ≤ 3 * n - 3
  · by_cases h7 : y = (3 * n + 4) / 2
    · refine hitV ⟨n - 6, by omega⟩ 0 ?_; dsimp only [fn1EvenV]; split_ifs <;> omega
    by_cases h8 : y ≤ 2 * n - 1
    · refine hitStar ⟨4 * n - 2 - 2 * y, by omega⟩ 0 ?_
      dsimp only [fn1EvenStar]; split_ifs <;> omega
    by_cases h9 : y = 2 * n
    · refine hitStar ⟨n - 2, by omega⟩ 0 ?_; dsimp only [fn1EvenStar]; split_ifs <;> omega
    by_cases h10 : y = 2 * n + 2
    · refine hitStar ⟨n - 6, by omega⟩ 0 ?_; dsimp only [fn1EvenStar]; split_ifs <;> omega
    by_cases h11 : y ≤ (5 * n) / 2 - 2
    · refine hitV ⟨5 * n - 2 - 2 * y, by omega⟩ 0 ?_; dsimp only [fn1EvenV]; split_ifs <;> omega
    refine hitV ⟨6 * n - 3 - 2 * y, by omega⟩ 0 ?_; dsimp only [fn1EvenV]; split_ifs <;> omega
  by_cases h13 : y = 3 * n - 2
  · refine hitU ⟨n - 6, by omega⟩ ?_; dsimp only [fn1EvenU]; split_ifs <;> omega
  by_cases h14 : y = 3 * n - 1
  · refine hitV ⟨0, by omega⟩ 0 ?_; dsimp only [fn1EvenV]; split_ifs <;> omega
  by_cases h15 : y = 3 * n
  · refine hitU ⟨n - 2, by omega⟩ ?_; dsimp only [fn1EvenU]; split_ifs <;> omega
  by_cases h16 : y = (7 * n - 4) / 2
  · refine hitV ⟨1, by omega⟩ 0 ?_; dsimp only [fn1EvenV]; split_ifs <;> omega
  by_cases h17 : y ≤ (7 * n) / 2 - 1
  · refine hitU ⟨2 * y - 6 * n - 2, by omega⟩ ?_; dsimp only [fn1EvenU]; split_ifs <;> omega
  by_cases h18 : y ≤ 4 * n - 2
  · refine hitU ⟨2 * y + 3 - 7 * n, by omega⟩ ?_; dsimp only [fn1EvenU]; split_ifs <;> omega
  refine hitU ⟨1, by omega⟩ ?_; dsimp only [fn1EvenU]; split_ifs <;> omega

private lemma fn1Even_spine_wt {n : ℕ} (hn : 8 ≤ n) (heven : n % 2 = 0) (i : Fin n) :
    fn1EvenV n i + fn1EvenStar n i +
      (if hi0 : 0 < i.val then fn1EvenSpine n ⟨i.val - 1, by omega⟩ else 0) +
      (if hi1 : i.val + 1 < n then fn1EvenSpine n ⟨i.val, by omega⟩ else 0) =
    if Even i.val then 5 * n - 1 else 5 * n := by
  have hi := i.isLt
  simp only [Nat.even_iff]
  by_cases c1 : i.val + 1 = 1
  · split_ifs <;> dsimp only [fn1EvenV, fn1EvenStar, fn1EvenSpine] <;> split_ifs <;> omega
  by_cases c2 : i.val + 1 = 2
  · split_ifs <;> dsimp only [fn1EvenV, fn1EvenStar, fn1EvenSpine] <;> split_ifs <;> omega
  by_cases c3 : i.val + 1 = n - 5
  · split_ifs <;> dsimp only [fn1EvenV, fn1EvenStar, fn1EvenSpine] <;> split_ifs <;> omega
  by_cases c4 : i.val + 1 = n - 1
  · split_ifs <;> dsimp only [fn1EvenV, fn1EvenStar, fn1EvenSpine] <;> split_ifs <;> omega
  by_cases c5 : (i.val + 1) % 2 = 1
  · split_ifs <;> dsimp only [fn1EvenV, fn1EvenStar, fn1EvenSpine] <;> split_ifs <;> omega
  · split_ifs <;> dsimp only [fn1EvenV, fn1EvenStar, fn1EvenSpine] <;> split_ifs <;> omega

private lemma exists_witness_firecracker_even_one {n : ℕ} (hn : 8 ≤ n) (heven : n % 2 = 0) :
    ∃ g : (Fin n × Option (Fin 1)) ⊕ (firecrackerGraph n 1).edgeSet → ℕ,
      (firecrackerGraph n 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph n 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin n × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph n 1).totalWeightSet g := by
  have hsum_gt : 5 * n < (∑ i : Fin n, fn1EvenU n i) + ∑ i : Fin n, fn1EvenV n i := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by have := Fin.mk.inj h; omega
    have hpair : fn1EvenU n i₀ + fn1EvenU n i₁ ≤ ∑ i : Fin n, fn1EvenU n i := by
      rw [← Finset.sum_pair hne]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hv₀ : fn1EvenU n i₀ = 3 * n + 1 := by dsimp only [fn1EvenU, i₀]; split_ifs <;> omega
    have hv₁ : fn1EvenU n i₁ = 4 * n - 1 := by dsimp only [fn1EvenU, i₁]; split_ifs <;> omega
    omega
  refine exists_two_color_firecracker_one_right (c₀ := 5 * n) (c₁ := 5 * n - 1)
    (by omega) (fn1Even_isBijective hn heven) (fun i ↦ ?_) (fn1Even_spine_wt hn heven)
    ⟨hsum_gt, by omega⟩
  have := i.isLt
  by_cases hp : (i.val + 1) % 2 = 1 <;>
    simp only [fn1EvenU, fn1EvenStar, Nat.even_iff] <;> split_ifs <;> omega

private lemma exists_witness_firecracker_one_right {n : ℕ} (hn : 3 ≤ n) :
    ∃ g : (Fin n × Option (Fin 1)) ⊕ (firecrackerGraph n 1).edgeSet → ℕ,
      (firecrackerGraph n 1).IsLocalAntimagicTotalLabeling g ∧
        ((firecrackerGraph n 1).totalWeightSet g).ncard ≤ 2 ∧
        (∑ x : Fin n × Option (Fin 1), g (Sum.inl x)) ∉
          (firecrackerGraph n 1).totalWeightSet g := by
  by_cases hpar : n % 2 = 1
  · by_cases hn3 : n = 3
    · subst hn3; exact exists_witness_firecracker_three_one
    · exact exists_witness_firecracker_odd_one (by omega) hpar
  · by_cases hn4 : n = 4
    · subst hn4; exact exists_witness_firecracker_four_one
    · by_cases hn6 : n = 6
      · subst hn6; exact exists_witness_firecracker_six_one
      · exact exists_witness_firecracker_even_one (by omega) (by omega)

/-- For every $3 \le n$, the firecracker graph $F_{n, 1}$ has local antimagic total chromatic
number $2$. -/
theorem localAntimagicTotalChromaticNumber_firecrackerGraph_one_right {n : ℕ} (hn : 3 ≤ n) :
    (firecrackerGraph n 1).localAntimagicTotalChromaticNumber = 2 := by
  obtain ⟨g, hg, hcard, _⟩ := exists_witness_firecracker_one_right hn
  refine le_antisymm ?_
    (two_le_localAntimagicTotalChromaticNumber_firecrackerGraph' (by omega) le_rfl)
  exact (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hg).trans
    (by exact_mod_cast hcard)

/-- For every $3 \le n$, joining the firecracker graph $F_{n, 1}$ with $K_1$ yields local
antimagic chromatic number $3$. -/
theorem localAntimagicChromaticNumber_join_firecrackerGraph_one_right {n : ℕ} (hn : 3 ≤ n) :
    ((firecrackerGraph n 1).join (⊤ : SimpleGraph Unit)).localAntimagicChromaticNumber = 3 := by
  obtain ⟨g, hg, hcard, hnotmem⟩ := exists_witness_firecracker_one_right hn
  have hlat := localAntimagicTotalChromaticNumber_firecrackerGraph_one_right hn
  have hcard_eq : (((firecrackerGraph n 1).totalWeightSet g).ncard : ℕ∞) =
      (firecrackerGraph n 1).localAntimagicTotalChromaticNumber :=
    le_antisymm (by rw [hlat]; exact_mod_cast hcard)
      (localAntimagicTotalChromaticNumber_le_of_isLocalAntimagicTotalLabeling hg)
  rw [localAntimagicChromaticNumber_join_top_unit_eq_of_exists ⟨g, hg, hcard_eq, hnotmem⟩, hlat]
  rfl

/-! ### 4. Two-Star Bounds ($2 \le \chi_{\mathrm{lat}}(F_{2, k}) \le 3$ for $3 \le k$) -/

private def tailStarTerm (n j₀ : ℕ) (i : Fin n) (t : ℕ) : ℕ :=
  if t % 2 = 0 then n * (j₀ + t) + i.val else n * (j₀ + t) + (n - 1 - i.val)

private lemma tailStarTerm_pair {n j₀ : ℕ} (hn : 1 ≤ n) (i : Fin n) (p : ℕ) :
    tailStarTerm n j₀ i (2 * p) + tailStarTerm n j₀ i (2 * p + 1) =
      n * (j₀ + 2 * p) + n * (j₀ + 2 * p + 1) + (n - 1) := by
  have := i.isLt
  dsimp only [tailStarTerm]
  rw [show j₀ + (2 * p + 1) = j₀ + 2 * p + 1 from by omega]
  split_ifs <;> omega

private lemma sum_tailStarTerm_const {n j₀ : ℕ} (hn : 1 ≤ n) (m : ℕ) (i₁ i₂ : Fin n) :
    (∑ b : Fin (2 * m), tailStarTerm n j₀ i₁ b.val) =
      ∑ b : Fin (2 * m), tailStarTerm n j₀ i₂ b.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let e : Fin (2 * m + 1 + 1) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
    have hstep : ∀ i : Fin n,
        (∑ b : Fin (2 * (m + 1)), tailStarTerm n j₀ i b.val) =
          (∑ b : Fin (2 * m), tailStarTerm n j₀ i b.val) +
            (n * (j₀ + 2 * m) + n * (j₀ + 2 * m + 1) + (n - 1)) := fun i ↦ by
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      exact congrArg₂ (· + ·) rfl (tailStarTerm_pair hn i m)
    rw [hstep, hstep, ih]

private lemma sum_tailStarTerm_ge {n j₀ m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (i : Fin n) :
    2 * n * j₀ + 2 * n - 1 ≤ ∑ b : Fin (2 * m), tailStarTerm n j₀ i b.val := by
  let b₀ : Fin (2 * m) := ⟨0, by omega⟩
  let b₁ : Fin (2 * m) := ⟨1, by omega⟩
  have hne : b₀ ≠ b₁ := fun h ↦ by simp [b₀, b₁, Fin.ext_iff] at h
  have hpair := Finset.sum_le_sum_of_subset
    (f := fun b : Fin (2 * m) ↦ tailStarTerm n j₀ i b.val) (Finset.subset_univ {b₀, b₁})
  rw [Finset.sum_pair hne] at hpair
  have h01 := tailStarTerm_pair (j₀ := j₀) hn i 0
  change tailStarTerm n j₀ i 0 + tailStarTerm n j₀ i 1 ≤ _ at hpair
  change tailStarTerm n j₀ i 0 + tailStarTerm n j₀ i 1 = n * j₀ + n * (j₀ + 1) + (n - 1) at h01
  rw [show n * j₀ + n * (j₀ + 1) = 2 * n * j₀ + n from by ring] at h01
  omega

private def f2kStar (k : ℕ) (i : Fin 2) (j : Fin k) : ℕ :=
  if j.val = 0 then 2 * k + i.val
  else if j.val % 2 = 1 then 2 * j.val + i.val else 2 * j.val + (1 - i.val)

private def f2kV (k : ℕ) (i : Fin 2) (j : Fin k) : ℕ :=
  if j.val = 0 then if k % 2 = 1 then 2 * k + 4 + i.val else 2 * k + 4 - 2 * i.val
  else if j.val % 2 = 1 then 4 * k + 5 - 2 * j.val - i.val else 4 * k + 4 - 2 * j.val + i.val

private def f2kU (k : ℕ) (i : Fin 2) : ℕ :=
  if k % 2 = 1 then 2 * k + 3 - i.val else 2 * k + 5 - 2 * i.val

private lemma sum_f2kStar_eq {k : ℕ} (hk : 3 ≤ k) (i : Fin 2) :
    f2kU k i + ∑ j : Fin k, f2kStar k i j =
      f2kU k (0 : Fin 2) + ∑ j : Fin k, f2kStar k (0 : Fin 2) j := by
  by_cases hko : k % 2 = 1
  · let m := (k - 1) / 2
    let e : Fin (1 + 2 * m) ≃ Fin k := finCongr (by omega)
    have hexp : ∀ x : Fin 2, ∑ j : Fin k, f2kStar k x j =
        f2kStar k x ⟨0, by omega⟩ + ∑ b : Fin (2 * m), tailStarTerm 2 1 x b.val := fun x ↦ by
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_one]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have := x.isLt
      change f2kStar k x ⟨1 + b.val, by omega⟩ = tailStarTerm 2 1 x b.val
      dsimp only [f2kStar, tailStarTerm]; split_ifs <;> omega
    rw [hexp i, hexp (0 : Fin 2), sum_tailStarTerm_const (by decide) m i (0 : Fin 2)]
    rcases i with ⟨iv, hiv⟩; interval_cases iv
    · rfl
    · simp only [f2kU, f2kStar, hko, ↓reduceIte, Fin.val_zero]; omega
  · let m := (k - 2) / 2
    let e : Fin (2 + 2 * m) ≃ Fin k := finCongr (by omega)
    have hexp : ∀ x : Fin 2, ∑ j : Fin k, f2kStar k x j =
        f2kStar k x ⟨0, by omega⟩ + f2kStar k x ⟨1, by omega⟩ +
          ∑ b : Fin (2 * m), tailStarTerm 2 2 ⟨1 - x.val, by omega⟩ b.val := fun x ↦ by
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_one]
      congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have := x.isLt
      change f2kStar k x ⟨2 + b.val, by omega⟩ = tailStarTerm 2 2 ⟨1 - x.val, by omega⟩ b.val
      dsimp only [f2kStar, tailStarTerm]; split_ifs <;> omega
    rw [hexp i, hexp (0 : Fin 2), sum_tailStarTerm_const (by decide) m
      ⟨1 - i.val, by have := i.isLt; omega⟩ ⟨1 - (0 : Fin 2).val, by decide⟩]
    rcases i with ⟨iv, hiv⟩; interval_cases iv
    · rfl
    · simp only [f2kU, f2kStar, hko, ↓reduceIte, Fin.val_zero, one_ne_zero]; omega

/-- For every $3 \le k$, the local antimagic total chromatic number of $F_{2, k}$ satisfies
$2 \le \chi_{\mathrm{lat}}(F_{2, k}) \le 3$. -/
theorem localAntimagicTotalChromaticNumber_firecrackerGraph_two_left_bounds {k : ℕ}
    (hk : 3 ≤ k) :
    2 ≤ (firecrackerGraph 2 k).localAntimagicTotalChromaticNumber ∧
      (firecrackerGraph 2 k).localAntimagicTotalChromaticNumber ≤ 3 := by
  refine ⟨two_le_localAntimagicTotalChromaticNumber_firecrackerGraph' (by decide) (by omega), ?_⟩
  let gSpine : Fin (2 - 1) → ℕ := fun _ ↦ 1
  have hbij : (firecrackerGraph 2 k).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling (by omega) (f2kU k) (f2kV k) (f2kStar k) gSpine) := by
    refine isBijectiveTotalLabeling_firecracker_of_surj (by decide) (by omega)
      (fun i ↦ by have := i.isLt; dsimp only [f2kU]; split_ifs <;> omega)
      (fun i j ↦ by have := i.isLt; have := j.isLt; dsimp only [f2kV]; split_ifs <;> omega)
      (fun i j ↦ by have := i.isLt; have := j.isLt; dsimp only [f2kStar]; split_ifs <;> omega)
      (fun _ ↦ by dsimp only [gSpine]; omega)
      fun y hy1 hym ↦ ?_
    by_cases h1 : y = 1
    · exact Or.inr (Or.inr (Or.inr ⟨0, by dsimp only [gSpine]; omega⟩))
    by_cases h2 : y ≤ 2 * k - 1
    · let q := y / 2; let r := y % 2
      by_cases hq : q % 2 = 1
      · refine Or.inr (Or.inr (Or.inl ⟨⟨r, by omega⟩, ⟨q, by omega⟩, ?_⟩))
        dsimp only [f2kStar, q, r]; split_ifs <;> omega
      · refine Or.inr (Or.inr (Or.inl ⟨⟨1 - r, by omega⟩, ⟨q, by omega⟩, ?_⟩))
        dsimp only [f2kStar, q, r]; split_ifs <;> omega
    by_cases h3 : y ≤ 2 * k + 1
    · refine Or.inr (Or.inr (Or.inl ⟨⟨y - 2 * k, by omega⟩, ⟨0, by omega⟩, ?_⟩))
      dsimp only [f2kStar]; split_ifs <;> omega
    by_cases h4 : y ≤ 2 * k + 5
    · by_cases hko : k % 2 = 1
      · by_cases hy2 : y ≤ 2 * k + 3
        · refine Or.inl ⟨⟨2 * k + 3 - y, by omega⟩, ?_⟩; dsimp only [f2kU]; split_ifs; omega
        · refine Or.inr (Or.inl ⟨⟨y - (2 * k + 4), by omega⟩, ⟨0, by omega⟩, ?_⟩)
          dsimp only [f2kV]; split_ifs <;> omega
      · by_cases hy_ev : y % 2 = 0
        · refine Or.inr (Or.inl ⟨⟨(2 * k + 4 - y) / 2, by omega⟩, ⟨0, by omega⟩, ?_⟩)
          dsimp only [f2kV]; split_ifs <;> omega
        · refine Or.inl ⟨⟨(2 * k + 5 - y) / 2, by omega⟩, ?_⟩
          dsimp only [f2kU]; split_ifs; omega
    let q := 2 * k + 2 - y / 2; let r := y % 2
    by_cases hq : q % 2 = 1
    · refine Or.inr (Or.inl ⟨⟨1 - r, by omega⟩, ⟨q, by omega⟩, ?_⟩)
      dsimp only [f2kV, q, r]; split_ifs <;> omega
    · refine Or.inr (Or.inl ⟨⟨r, by omega⟩, ⟨q, by omega⟩, ?_⟩)
      dsimp only [f2kV, q, r]; split_ifs <;> omega
  let cU := f2kU k (0 : Fin 2) + ∑ j : Fin k, f2kStar k (0 : Fin 2) j
  let cEven := 4 * k + 5
  let cOdd := if k % 2 = 1 then 4 * k + 7 else 4 * k + 4
  have hcU_gt : 4 * k + 8 ≤ cU := by
    let j₀ : Fin k := ⟨0, by omega⟩; let j₁ : Fin k := ⟨1, by omega⟩
    let j₂ : Fin k := ⟨2, by omega⟩
    have h01 : j₀ ≠ j₁ := fun h ↦ by simp [j₀, j₁, Fin.ext_iff] at h
    have h02 : j₀ ≠ j₂ := fun h ↦ by simp [j₀, j₂, Fin.ext_iff] at h
    have h12 : j₁ ≠ j₂ := fun h ↦ by simp [j₁, j₂, Fin.ext_iff] at h
    have hle := Finset.sum_le_sum_of_subset (f := f2kStar k (0 : Fin 2))
      (Finset.subset_univ {j₀, j₁, j₂})
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hle
    have v0 : f2kStar k (0 : Fin 2) j₀ = 2 * k := by simp [f2kStar, j₀]
    have v1 : f2kStar k (0 : Fin 2) j₁ = 2 := by simp [f2kStar, j₁]
    have v2 : f2kStar k (0 : Fin 2) j₂ = 5 := by simp [f2kStar, j₂]
    have vu : 2 * k + 3 ≤ f2kU k (0 : Fin 2) := by
      simp only [f2kU, Fin.val_zero]; split_ifs <;> omega
    dsimp only [cU]; omega
  have hcOdd_le : cOdd ≤ 4 * k + 7 := by dsimp only [cOdd]; split_ifs <;> omega
  refine localAntimagicTotalChromaticNumber_firecracker_le_three (by omega)
    (cU := cU) (cEven := cEven) (cOdd := cOdd)
    (by dsimp only [cEven, cOdd]; split_ifs <;> omega)
    (by dsimp only [cU, cEven] at *; omega)
    (by dsimp only [cU, cOdd] at *; omega)
    hbij (fun i ↦ sum_f2kStar_eq hk i) (fun i j hj ↦ Or.inl ?_) (fun i ↦ ?_)
  · have := i.isLt; have := j.isLt
    dsimp only [f2kV, f2kStar, cEven]; split_ifs <;> omega
  · simp only [Nat.even_iff, f2kV, f2kStar, gSpine, cEven, cOdd, ↓reduceIte]
    rcases i with ⟨iv, hiv⟩; interval_cases iv <;> (split_ifs <;> omega)

/-! ### 5. General Bounds ($2 \le \chi_{\mathrm{lat}}(F_{n, k}) \le 3$ for $3 \le n, 2 \le k$) -/

private def extendStar {n j₀ : ℕ} (k : ℕ) (bStar : Fin n → Fin j₀ → ℕ)
    (i : Fin n) (j : Fin k) : ℕ :=
  if hj : j.val < j₀ then bStar i ⟨j.val, hj⟩ else tailStarTerm n j₀ i (j.val - j₀)

private def extendV {n j₀ : ℕ} (k : ℕ) (bV : Fin n → Fin j₀ → ℕ)
    (i : Fin n) (j : Fin k) : ℕ :=
  if hj : j.val < j₀ then bV i ⟨j.val, hj⟩
  else if (j.val - j₀) % 2 = 0 then n * (2 * k + 2 - j.val) + (n - 1 - i.val)
  else n * (2 * k + 2 - j.val) + i.val

private def inBaseSet (n nk j₀ y : ℕ) : Prop :=
  (1 ≤ y ∧ y < n * j₀) ∨
    (nk ≤ y ∧ y < nk + 3 * n) ∨
    (2 * nk + (3 - j₀) * n ≤ y ∧ y ≤ 2 * nk + 2 * n - 1)

private lemma sum_extendStar_eq {n k j₀ : ℕ} (hn : 1 ≤ n) (hj₀ : j₀ ≤ k)
    (heven : (k - j₀) % 2 = 0) (bStar : Fin n → Fin j₀ → ℕ) (i : Fin n) :
    (∑ j : Fin k, extendStar k bStar i j) =
      (∑ j : Fin j₀, bStar i j) +
        ∑ b : Fin (2 * ((k - j₀) / 2)), tailStarTerm n j₀ ⟨0, hn⟩ b.val := by
  let m := (k - j₀) / 2
  let e : Fin (j₀ + 2 * m) ≃ Fin k := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, ← sum_tailStarTerm_const hn m i ⟨0, hn⟩]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [extendStar]; split_ifs with h
    · exact congrArg (bStar i) (Fin.ext rfl)
    · exact absurd a.isLt h
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [extendStar]; split_ifs with h
    · exfalso; change j₀ + b.val < j₀ at h; omega
    · exact congrArg (tailStarTerm n j₀ i) (show j₀ + b.val - j₀ = b.val from by omega)

private lemma isBijective_extend {n k j₀ : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hj₀_lo : 1 ≤ j₀) (hj₀_hi : j₀ ≤ 2)
    {bU : Fin n → ℕ} {bV bStar : Fin n → Fin j₀ → ℕ} {gSpine : Fin (n - 1) → ℕ}
    (hbU : ∀ i, 1 ≤ bU i ∧ bU i ≤ 2 * (n * k) + 2 * n - 1)
    (hbV : ∀ i j, 1 ≤ bV i j ∧ bV i j ≤ 2 * (n * k) + 2 * n - 1)
    (hbStar : ∀ i j, 1 ≤ bStar i j ∧ bStar i j ≤ 2 * (n * k) + 2 * n - 1)
    (hSpine : ∀ s, 1 ≤ gSpine s ∧ gSpine s ≤ 2 * (n * k) + 2 * n - 1)
    (hbase_surj : ∀ y, inBaseSet n (n * k) j₀ y →
      (∃ i, bU i = y) ∨ (∃ i j, bV i j = y) ∨
        (∃ i j, bStar i j = y) ∨ (∃ s, gSpine s = y)) :
    (firecrackerGraph n k).IsBijectiveTotalLabeling
      (firecrackerTotalLabeling (by omega) bU (extendV k bV) (extendStar k bStar) gSpine) := by
  have htop : 2 * n * k + 2 * n - 1 = 2 * (n * k) + 2 * n - 1 := by rw [mul_assoc]
  have hcut : n * (2 * k + 3 - j₀) = 2 * (n * k) + (3 - j₀) * n := by
    interval_cases j₀
    · rw [show 2 * k + 3 - 1 = 2 * k + 2 from by omega]; ring
    · rw [show 2 * k + 3 - 2 = 2 * k + 1 from by omega]; ring
  have hmul_bnd : ∀ c r, 1 ≤ c → c ≤ 2 * k + 1 → r < n →
      1 ≤ n * c + r ∧ n * c + r ≤ 2 * (n * k) + 2 * n - 1 := fun c r hc1 hc2 hr ↦ by
    have h2k1 : n * (2 * k + 1) = 2 * (n * k) + n := by ring
    have hlo := (show 1 ≤ 3 * 1 by decide).trans (Nat.mul_le_mul hn hc1)
    have hhi := Nat.add_le_add (Nat.mul_le_mul_left n hc2) (show r ≤ n - 1 by omega)
    omega
  have push_base : ∀ {y}, inBaseSet n (n * k) j₀ y →
      (∃ i, bU i = y) ∨ (∃ i j, extendV k bV i j = y) ∨
        (∃ i j, extendStar k bStar i j = y) ∨ (∃ s, gSpine s = y) := fun hy ↦ by
    rcases hbase_surj _ hy with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨s, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr (Or.inl ⟨i, ⟨j.val, by have := j.isLt; omega⟩, ?_⟩)
      dsimp only [extendV]; split_ifs with h
      · exact congrArg (bV i) (Fin.ext rfl)
      · exact absurd j.isLt h
      · exact absurd j.isLt h
    · refine Or.inr (Or.inr (Or.inl ⟨i, ⟨j.val, by have := j.isLt; omega⟩, ?_⟩))
      dsimp only [extendStar]; split_ifs with h
      · exact congrArg (bStar i) (Fin.ext rfl)
      · exact absurd j.isLt h
    · exact Or.inr (Or.inr (Or.inr ⟨s, rfl⟩))
  refine isBijectiveTotalLabeling_firecracker_of_surj (by omega) (by omega)
    (fun i ↦ by rw [htop]; exact hbU i) (fun i j ↦ ?_) (fun i j ↦ ?_)
    (fun s ↦ by rw [htop]; exact hSpine s) fun y hy1 hym ↦ ?_
  · rw [htop]; have := i.isLt; have := j.isLt
    dsimp only [extendV]; split_ifs with hj hp
    · exact hbV i ⟨j.val, hj⟩
    · exact hmul_bnd _ _ (by omega) (by omega) (by omega)
    · exact hmul_bnd _ _ (by omega) (by omega) (by omega)
  · rw [htop]; have := i.isLt; have := j.isLt
    dsimp only [extendStar, tailStarTerm]; split_ifs with hj hp
    · exact hbStar i ⟨j.val, hj⟩
    · rw [show j₀ + (j.val - j₀) = j.val from by omega]
      exact hmul_bnd _ _ (by omega) (by omega) (by omega)
    · rw [show j₀ + (j.val - j₀) = j.val from by omega]
      exact hmul_bnd _ _ (by omega) (by omega) (by omega)
  · rw [htop] at hym
    by_cases hyA : y < n * j₀
    · exact push_base (Or.inl ⟨hy1, hyA⟩)
    by_cases hyB : y < n * k
    · let q := y / n; let r := y % n
      have hr : r < n := Nat.mod_lt y (by omega)
      have hdiv : n * q + r = y := Nat.div_add_mod y n
      have hq_lo : j₀ ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      have hq_hi : q < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
      by_cases hp : (q - j₀) % 2 = 0
      · refine Or.inr (Or.inr (Or.inl ⟨⟨r, hr⟩, ⟨q, hq_hi⟩, ?_⟩))
        dsimp only [extendStar]; split_ifs with h1
        · exfalso; change q < j₀ at h1; omega
        · dsimp only [tailStarTerm]; split_ifs
          rw [show j₀ + (q - j₀) = q from by omega]; exact hdiv
      · refine Or.inr (Or.inr (Or.inl ⟨⟨n - 1 - r, by omega⟩, ⟨q, hq_hi⟩, ?_⟩))
        dsimp only [extendStar]; split_ifs with h1
        · exfalso; change q < j₀ at h1; omega
        · dsimp only [tailStarTerm]; split_ifs
          rw [show j₀ + (q - j₀) = q from by omega,
            show n - 1 - (n - 1 - r) = r from by omega]; exact hdiv
    by_cases hyC : y < n * k + 3 * n
    · exact push_base (Or.inr (Or.inl ⟨by omega, hyC⟩))
    by_cases hyD : y < 2 * (n * k) + (3 - j₀) * n
    · let q' := y / n; let r := y % n
      have hr : r < n := Nat.mod_lt y (by omega)
      have hdiv : n * q' + r = y := Nat.div_add_mod y n
      have hmid : n * (k + 3) = n * k + 3 * n := by ring
      have hq'_lo : k + 3 ≤ q' :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmid]; omega)
      have hq'_hi : q' < 2 * k + 3 - j₀ :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm, hcut]; omega)
      let q := 2 * k + 2 - q'
      have hq_lo : j₀ ≤ q := by omega
      have hq_hi : q < k := by omega
      have hqq' : 2 * k + 2 - q = q' := by omega
      by_cases hp : (q - j₀) % 2 = 0
      · refine Or.inr (Or.inl ⟨⟨n - 1 - r, by omega⟩, ⟨q, hq_hi⟩, ?_⟩)
        dsimp only [extendV]; split_ifs with h1
        · exfalso; change q < j₀ at h1; omega
        · rw [hqq', show n - 1 - (n - 1 - r) = r from by omega]; exact hdiv
      · refine Or.inr (Or.inl ⟨⟨r, hr⟩, ⟨q, hq_hi⟩, ?_⟩)
        dsimp only [extendV]; split_ifs with h1
        · exfalso; change q < j₀ at h1; omega
        · rw [hqq']; exact hdiv
    exact push_base (Or.inr (Or.inr ⟨by omega, hym⟩))

private lemma firecracker_le_three_of_base {n k j₀ : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hj₀_lo : 1 ≤ j₀) (hj₀_hi : j₀ ≤ 2) (heven : (k - j₀) % 2 = 0)
    {bU : Fin n → ℕ} {bV bStar : Fin n → Fin j₀ → ℕ} {gSpine : Fin (n - 1) → ℕ}
    {baseU cEven cOdd : ℕ} (hEO : cEven ≠ cOdd)
    (hleaf_col : 2 * (n * k) + 3 * n - 1 = cEven ∨ 2 * (n * k) + 3 * n - 1 = cOdd)
    (hcU_gt : cEven < baseU + ∑ b : Fin (2 * ((k - j₀) / 2)),
        tailStarTerm n j₀ ⟨0, by omega⟩ b.val ∧
      cOdd < baseU + ∑ b : Fin (2 * ((k - j₀) / 2)),
        tailStarTerm n j₀ ⟨0, by omega⟩ b.val)
    (hbU : ∀ i, 1 ≤ bU i ∧ bU i ≤ 2 * (n * k) + 2 * n - 1)
    (hbV : ∀ i j, 1 ≤ bV i j ∧ bV i j ≤ 2 * (n * k) + 2 * n - 1)
    (hbStar : ∀ i j, 1 ≤ bStar i j ∧ bStar i j ≤ 2 * (n * k) + 2 * n - 1)
    (hSpine : ∀ s, 1 ≤ gSpine s ∧ gSpine s ≤ 2 * (n * k) + 2 * n - 1)
    (hbase_surj : ∀ y, inBaseSet n (n * k) j₀ y →
      (∃ i, bU i = y) ∨ (∃ i j, bV i j = y) ∨
        (∃ i j, bStar i j = y) ∨ (∃ s, gSpine s = y))
    (hbaseU : ∀ i : Fin n, bU i + ∑ j : Fin j₀, bStar i j = baseU)
    (hbLeaf : ∀ (i : Fin n) (j : Fin j₀), j.val ≠ 0 →
      bV i j + bStar i j = 2 * (n * k) + 3 * n - 1)
    (hwSpine : ∀ i : Fin n,
      bV i ⟨0, hj₀_lo⟩ + bStar i ⟨0, hj₀_lo⟩ +
        (if hi0 : 0 < i.val then gSpine ⟨i.val - 1, by omega⟩ else 0) +
        (if hi1 : i.val + 1 < n then gSpine ⟨i.val, by omega⟩ else 0) =
      if Even i.val then cEven else cOdd) :
    (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  refine localAntimagicTotalChromaticNumber_firecracker_le_three (by omega)
    (gU := bU) (gV := extendV k bV) (gStar := extendStar k bStar) (gSpine := gSpine)
    (cU := baseU + ∑ b : Fin (2 * ((k - j₀) / 2)), tailStarTerm n j₀ ⟨0, by omega⟩ b.val)
    (cEven := cEven) (cOdd := cOdd) hEO (by omega) (by omega)
    (isBijective_extend hn hk hj₀_lo hj₀_hi hbU hbV hbStar hSpine hbase_surj)
    (fun i ↦ by rw [sum_extendStar_eq (by omega) (by omega) heven, ← add_assoc, hbaseU])
    (fun i j hj ↦ ?_) (fun i ↦ ?_)
  · have hsum : extendV k bV i j + extendStar k bStar i j = 2 * (n * k) + 3 * n - 1 := by
      have := i.isLt; have := j.isLt
      have hmul : n * (2 * k + 2 - j.val) + n * j.val = 2 * (n * k) + 2 * n := by
        calc n * (2 * k + 2 - j.val) + n * j.val
            = n * (2 * k + 2 - j.val + j.val) := by ring
          _ = n * (2 * k + 2) := congrArg (n * ·) (by omega)
          _ = 2 * (n * k) + 2 * n := by ring
      dsimp only [extendV, extendStar, tailStarTerm]; split_ifs with hlt hp
      · exact hbLeaf i ⟨j.val, hlt⟩ hj
      · rw [show j₀ + (j.val - j₀) = j.val from by omega]; omega
      · rw [show j₀ + (j.val - j₀) = j.val from by omega]; omega
    rwa [hsum]
  · have hv : extendV k bV i ⟨0, by omega⟩ = bV i ⟨0, hj₀_lo⟩ := by
      dsimp only [extendV]; split_ifs with h <;> [rfl; exact absurd hj₀_lo h; exact absurd hj₀_lo h]
    have hs : extendStar k bStar i ⟨0, by omega⟩ = bStar i ⟨0, hj₀_lo⟩ := by
      dsimp only [extendStar]; split_ifs with h <;> [rfl; exact absurd hj₀_lo h]
    rw [hv, hs]; exact hwSpine i

private lemma firecracker_three_even_le {k : ℕ} (hk : 2 ≤ k) (hke : k % 2 = 0) :
    (firecrackerGraph 3 k).localAntimagicTotalChromaticNumber ≤ 3 := by
  let bU : Fin 3 → ℕ := ![3 * k + 7, 3 * k + 8, 3 * k + 4]
  let bV : Fin 3 → Fin 2 → ℕ := fun i j ↦
    if j.val = 0 then (![3 * k + 2, 3 * k + 1, 3 * k] : Fin 3 → ℕ) i
    else (![6 * k + 5, 6 * k + 4, 6 * k + 3] : Fin 3 → ℕ) i
  let bStar : Fin 3 → Fin 2 → ℕ := fun i j ↦
    if j.val = 0 then (![3 * k + 5, 3 * k + 3, 3 * k + 6] : Fin 3 → ℕ) i
    else (![3, 4, 5] : Fin 3 → ℕ) i
  let gSpine : Fin (3 - 1) → ℕ := ![1, 2]
  refine firecracker_le_three_of_base (by decide) hk (j₀ := 2) (by decide) le_rfl (by omega)
    (bU := bU) (bV := bV) (bStar := bStar) (gSpine := gSpine)
    (baseU := 6 * k + 15) (cEven := 6 * k + 8) (cOdd := 6 * k + 7)
    (by omega) (Or.inl (by omega)) ⟨by omega, by omega⟩
    (fun i ↦ by fin_cases i <;> simp [bU] <;> omega)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [bV] <;> omega)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [bStar] <;> omega)
    (fun s ↦ by fin_cases s <;> dsimp [gSpine] <;> omega)
    (fun y hy ↦ ?_)
    (fun i ↦ by fin_cases i <;> simp [bU, bStar, Fin.sum_univ_two] <;> omega)
    (fun i j hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [bV, bStar] <;> omega)
    (fun i ↦ by
      simp only [Nat.even_iff]
      rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simp [bV, bStar, gSpine] <;> omega)
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · interval_cases y <;> [exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩));
      exact Or.inr (Or.inr (Or.inr ⟨1, rfl⟩)); exact Or.inr (Or.inr (Or.inl ⟨0, 1, rfl⟩));
      exact Or.inr (Or.inr (Or.inl ⟨1, 1, rfl⟩)); exact Or.inr (Or.inr (Or.inl ⟨2, 1, rfl⟩))]
  · obtain ⟨d, hd, rfl⟩ : ∃ d < 9, y = 3 * k + d := ⟨y - 3 * k, by omega, by omega⟩
    interval_cases d <;> [exact Or.inr (Or.inl ⟨2, 0, by simp [bV]⟩);
      exact Or.inr (Or.inl ⟨1, 0, by simp [bV]⟩); exact Or.inr (Or.inl ⟨0, 0, by simp [bV]⟩);
      exact Or.inr (Or.inr (Or.inl ⟨1, 0, by simp [bStar]⟩)); exact Or.inl ⟨2, by simp [bU]⟩;
      exact Or.inr (Or.inr (Or.inl ⟨0, 0, by simp [bStar]⟩));
      exact Or.inr (Or.inr (Or.inl ⟨2, 0, by simp [bStar]⟩));
      exact Or.inl ⟨0, by simp [bU]⟩; exact Or.inl ⟨1, by simp [bU]⟩]
  · obtain ⟨d, hd, rfl⟩ : ∃ d < 3, y = 6 * k + 3 + d := ⟨y - (6 * k + 3), by omega, by omega⟩
    interval_cases d <;> [exact Or.inr (Or.inl ⟨2, 1, by simp [bV]⟩);
      exact Or.inr (Or.inl ⟨1, 1, by simp [bV]⟩); exact Or.inr (Or.inl ⟨0, 1, by simp [bV]⟩)]

private lemma firecracker_three_odd_le {k : ℕ} (hk : 3 ≤ k) (hko : k % 2 = 1) :
    (firecrackerGraph 3 k).localAntimagicTotalChromaticNumber ≤ 3 := by
  let bU : Fin 3 → ℕ := ![3 * k + 4, 3 * k + 3, 3 * k + 6]
  let bV : Fin 3 → Fin 1 → ℕ := fun i _ ↦ (![3 * k, 3 * k + 2, 3 * k + 1] : Fin 3 → ℕ) i
  let bStar : Fin 3 → Fin 1 → ℕ := fun i _ ↦
    (![3 * k + 7, 3 * k + 8, 3 * k + 5] : Fin 3 → ℕ) i
  let gSpine : Fin (3 - 1) → ℕ := ![1, 2]
  have htail_ge := sum_tailStarTerm_ge (n := 3) (j₀ := 1) (m := (k - 1) / 2)
    (by decide) (by omega) ⟨0, by decide⟩
  refine firecracker_le_three_of_base (by decide) (by omega) (j₀ := 1) le_rfl (by decide) (by omega)
    (bU := bU) (bV := bV) (bStar := bStar) (gSpine := gSpine)
    (baseU := 6 * k + 11) (cEven := 6 * k + 8) (cOdd := 6 * k + 13)
    (by omega) (Or.inl (by omega)) ⟨by omega, by omega⟩
    (fun i ↦ by fin_cases i <;> simp [bU] <;> omega)
    (fun i _ ↦ by fin_cases i <;> simp [bV] <;> omega)
    (fun i _ ↦ by fin_cases i <;> simp [bStar] <;> omega)
    (fun s ↦ by fin_cases s <;> dsimp [gSpine] <;> omega)
    (fun y hy ↦ ?_)
    (fun i ↦ by fin_cases i <;> simp [bU, bStar] <;> omega)
    (fun _ j hj ↦ absurd (Subsingleton.elim j 0 ▸ rfl) hj)
    (fun i ↦ by
      simp only [Nat.even_iff]
      rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simp [bV, bStar, gSpine] <;> omega)
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · interval_cases y <;> [exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩));
      exact Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))]
  · obtain ⟨d, hd, rfl⟩ : ∃ d < 9, y = 3 * k + d := ⟨y - 3 * k, by omega, by omega⟩
    interval_cases d <;> [exact Or.inr (Or.inl ⟨0, 0, by simp [bV]⟩);
      exact Or.inr (Or.inl ⟨2, 0, by simp [bV]⟩); exact Or.inr (Or.inl ⟨1, 0, by simp [bV]⟩);
      exact Or.inl ⟨1, by simp [bU]⟩; exact Or.inl ⟨0, by simp [bU]⟩;
      exact Or.inr (Or.inr (Or.inl ⟨2, 0, by simp [bStar]⟩)); exact Or.inl ⟨2, by simp [bU]⟩;
      exact Or.inr (Or.inr (Or.inl ⟨0, 0, by simp [bStar]⟩));
      exact Or.inr (Or.inr (Or.inl ⟨1, 0, by simp [bStar]⟩))]
  · omega

private def oeSpine (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S % 2 = 1 then S else n + 1 - S

private def oeStar (n nk : ℕ) (i : Fin n) (j : Fin 2) : ℕ :=
  let I := i.val + 1
  if j.val = 0 then
    if I = 1 then nk + 2 * n - 1 else if I = n then (2 * nk + 5 * n - 3) / 2
    else if I % 2 = 1 then (2 * nk + 4 * n - 3 - I) / 2 else (2 * nk + 3 * n - 1 - I) / 2
  else
    if I = 1 then n else if I = n then n + 2 else if I % 2 = 1 then n + 1 + I else n - 1 + I

private def oeU (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = 1 then (2 * nk + 5 * n - 1) / 2 else if I = n then nk + 2 * n - 2
  else if I % 2 = 1 then (2 * nk + 5 * n - 2 - I) / 2 else (2 * nk + 6 * n - I) / 2

private def oeV (n nk : ℕ) (i : Fin n) (j : Fin 2) : ℕ :=
  let I := i.val + 1
  if j.val = 0 then
    if I = 1 then nk + n - 1 else if I % 2 = 1 then (2 * nk - 3 + I) / 2
    else (2 * nk + n - 3 + I) / 2
  else
    if I = 1 then 2 * nk + 2 * n - 1 else if I = n then 2 * nk + 2 * n - 3
    else if I % 2 = 1 then 2 * nk + 2 * n - 2 - I else 2 * nk + 2 * n - I

private lemma oe_surj {n k : ℕ} (hn : 5 ≤ n) (hno : n % 2 = 1) (hk : 2 ≤ k) (y : ℕ)
    (hy : inBaseSet n (n * k) 2 y) :
    (∃ i, oeU n (n * k) i = y) ∨ (∃ i j, oeV n (n * k) i j = y) ∨
      (∃ i j, oeStar n (n * k) i j = y) ∨ (∃ s, oeSpine n s = y) := by
  have hnk : 2 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases ha1 : y < n
    · by_cases hp : y % 2 = 1
      · refine hitSpine ⟨y - 1, by omega⟩ ?_; dsimp only [oeSpine]; split_ifs <;> omega
      · refine hitSpine ⟨n - y, by omega⟩ ?_; dsimp only [oeSpine]; split_ifs <;> omega
    by_cases ha2 : y = n
    · refine hitStar ⟨0, by omega⟩ 1 ?_; dsimp only [oeStar]; split_ifs <;> omega
    by_cases ha3 : y = n + 2
    · refine hitStar ⟨n - 1, by omega⟩ 1 ?_; dsimp only [oeStar]; split_ifs <;> omega
    by_cases ha4 : y % 2 = 0
    · refine hitStar ⟨y - n, by omega⟩ 1 ?_; dsimp only [oeStar]; split_ifs <;> omega
    refine hitStar ⟨y - n - 2, by omega⟩ 1 ?_; dsimp only [oeStar]; split_ifs <;> omega
  · by_cases hm : y < n * k + 2 * n
    · by_cases hb1 : y ≤ n * k + (n - 3) / 2
      · refine hitV ⟨2 * (y - n * k) + 2, by omega⟩ 0 ?_; dsimp only [oeV]; split_ifs <;> omega
      by_cases hb2 : y ≤ n * k + n - 2
      · refine hitV ⟨2 * (y - n * k) + 2 - n, by omega⟩ 0 ?_
        dsimp only [oeV]; split_ifs <;> omega
      by_cases hb3 : y = n * k + n - 1
      · refine hitV ⟨0, by omega⟩ 0 ?_; dsimp only [oeV]; split_ifs <;> omega
      by_cases hb4 : y ≤ n * k + (3 * n - 3) / 2
      · refine hitStar ⟨3 * n - 2 - 2 * (y - n * k), by omega⟩ 0 ?_
        dsimp only [oeStar]; split_ifs <;> omega
      by_cases hb5 : y ≤ n * k + 2 * n - 3
      · refine hitStar ⟨4 * n - 4 - 2 * (y - n * k), by omega⟩ 0 ?_
        dsimp only [oeStar]; split_ifs <;> omega
      by_cases hb6 : y = n * k + 2 * n - 2
      · refine hitU ⟨n - 1, by omega⟩ ?_; dsimp only [oeU]; split_ifs <;> omega
      refine hitStar ⟨0, by omega⟩ 0 ?_; dsimp only [oeStar]; split_ifs <;> omega
    by_cases hb7 : y ≤ n * k + (5 * n - 5) / 2
    · refine hitU ⟨5 * n - 3 - 2 * (y - n * k), by omega⟩ ?_
      dsimp only [oeU]; split_ifs <;> omega
    by_cases hb8 : y = n * k + (5 * n - 3) / 2
    · refine hitStar ⟨n - 1, by omega⟩ 0 ?_; dsimp only [oeStar]; split_ifs <;> omega
    by_cases hb9 : y = n * k + (5 * n - 1) / 2
    · refine hitU ⟨0, by omega⟩ ?_; dsimp only [oeU]; split_ifs <;> omega
    refine hitU ⟨6 * n - 1 - 2 * (y - n * k), by omega⟩ ?_; dsimp only [oeU]; split_ifs <;> omega
  · by_cases hc1 : y = 2 * (n * k) + 2 * n - 1
    · refine hitV ⟨0, by omega⟩ 1 ?_; dsimp only [oeV]; split_ifs <;> omega
    by_cases hc2 : y = 2 * (n * k) + 2 * n - 3
    · refine hitV ⟨n - 1, by omega⟩ 1 ?_; dsimp only [oeV]; split_ifs <;> omega
    by_cases hc3 : y % 2 = 0
    · refine hitV ⟨2 * (n * k) + 2 * n - 1 - y, by omega⟩ 1 ?_
      dsimp only [oeV]; split_ifs <;> omega
    refine hitV ⟨2 * (n * k) + 2 * n - 3 - y, by omega⟩ 1 ?_; dsimp only [oeV]; split_ifs <;> omega

private lemma oe_spine_wt {n k : ℕ} (hn : 5 ≤ n) (hno : n % 2 = 1) (hk : 2 ≤ k) (i : Fin n) :
    oeV n (n * k) i ⟨0, by decide⟩ + oeStar n (n * k) i ⟨0, by decide⟩ +
      (if hi0 : 0 < i.val then oeSpine n ⟨i.val - 1, by omega⟩ else 0) +
      (if hi1 : i.val + 1 < n then oeSpine n ⟨i.val, by omega⟩ else 0) =
    if Even i.val then 2 * (n * k) + 3 * n - 1 else 2 * (n * k) + 3 * n - 2 := by
  have := i.isLt
  have hnk : 2 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  simp only [Nat.even_iff, oeV, oeStar, oeSpine, ↓reduceIte]
  by_cases hp : (i.val + 1) % 2 = 1 <;> (split_ifs <;> omega)

private lemma firecracker_odd_even_le {n k : ℕ} (hn : 5 ≤ n) (hno : n % 2 = 1)
    (hk : 2 ≤ k) (hke : k % 2 = 0) :
    (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  have hnk : 2 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  refine firecracker_le_three_of_base (by omega) hk (j₀ := 2) (by decide) le_rfl (by omega)
    (bU := oeU n (n * k)) (bV := oeV n (n * k)) (bStar := oeStar n (n * k)) (gSpine := oeSpine n)
    (baseU := (4 * (n * k) + 11 * n - 3) / 2)
    (cEven := 2 * (n * k) + 3 * n - 1) (cOdd := 2 * (n * k) + 3 * n - 2)
    (by omega) (Or.inl rfl) ⟨by omega, by omega⟩
    (fun i ↦ by have := i.isLt; dsimp only [oeU]; split_ifs <;> omega)
    (fun i j ↦ by
      have := i.isLt; rcases j with ⟨jv, hjv⟩; interval_cases jv <;>
        (dsimp [oeV]; split_ifs <;> omega))
    (fun i j ↦ by
      have := i.isLt; rcases j with ⟨jv, hjv⟩; interval_cases jv <;>
        (dsimp [oeStar]; split_ifs <;> omega))
    (fun s ↦ by have := s.isLt; dsimp only [oeSpine]; split_ifs <;> omega)
    (oe_surj hn hno hk)
    (fun i ↦ by
      have := i.isLt; rw [Fin.sum_univ_two]; dsimp [oeU, oeStar]
      split_ifs <;> omega)
    (fun i j hj ↦ by
      have := i.isLt; rcases j with ⟨jv, hjv⟩; interval_cases jv
      · exact absurd rfl hj
      · dsimp [oeV, oeStar]; split_ifs <;> omega)
    (oe_spine_wt hn hno hk)

private def eeSpine (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S % 2 = 1 then (S + 1) / 2 else (n + S) / 2

private def eeStar (n nk : ℕ) (i : Fin n) (j : Fin 2) : ℕ :=
  let I := i.val + 1
  if j.val = 0 then
    if I = n - 1 then nk + n else if I = n then nk - 1 + n / 2
    else if I % 2 = 1 then nk + n - (I + 1) / 2 else nk - 1 + (n - I) / 2
  else
    if I = n - 1 then (3 * n - 2) / 2 else if I = n then 2 * n - 1
    else if I % 2 = 1 then (3 * n - 3 - I) / 2 else (4 * n - 2 - I) / 2

private def eeU (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = n - 1 ∨ I = n then nk + n + 1 + I else nk + 2 * n + 1 + I

private def eeV (n nk : ℕ) (i : Fin n) (j : Fin 2) : ℕ :=
  let I := i.val + 1
  if j.val = 0 then
    if I = 1 then nk + 2 * n - 1 else if I = n - 1 then nk + n / 2
    else if I = n then nk + 2 * n - 2
    else if I % 2 = 1 then nk - 1 + (3 * n + 1 - I) / 2 else nk + 2 * n - 2 - I / 2
  else
    if I = n - 1 then 2 * nk + (3 * n) / 2 else if I = n then 2 * nk + n
    else if I % 2 = 1 then 2 * nk + (3 * n + 1 + I) / 2 else 2 * nk + n + I / 2

private lemma ee_surj {n k : ℕ} (hn : 4 ≤ n) (hne : n % 2 = 0) (hk : 2 ≤ k) (y : ℕ)
    (hy : inBaseSet n (n * k) 2 y) :
    (∃ i, eeU n (n * k) i = y) ∨ (∃ i j, eeV n (n * k) i j = y) ∨
      (∃ i j, eeStar n (n * k) i j = y) ∨ (∃ s, eeSpine n s = y) := by
  have hnk : 2 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases ha1 : y ≤ n / 2
    · refine hitSpine ⟨2 * y - 2, by omega⟩ ?_; dsimp only [eeSpine]; split_ifs <;> omega
    by_cases ha2 : y ≤ n - 1
    · refine hitSpine ⟨2 * y - n - 1, by omega⟩ ?_; dsimp only [eeSpine]; split_ifs <;> omega
    by_cases ha3 : y ≤ (3 * n - 4) / 2
    · refine hitStar ⟨3 * n - 4 - 2 * y, by omega⟩ 1 ?_; dsimp only [eeStar]; split_ifs <;> omega
    by_cases ha4 : y = (3 * n - 2) / 2
    · refine hitStar ⟨n - 2, by omega⟩ 1 ?_; dsimp only [eeStar]; split_ifs <;> omega
    by_cases ha5 : y ≤ 2 * n - 2
    · refine hitStar ⟨4 * n - 3 - 2 * y, by omega⟩ 1 ?_; dsimp only [eeStar]; split_ifs <;> omega
    refine hitStar ⟨n - 1, by omega⟩ 1 ?_; dsimp only [eeStar]; split_ifs <;> omega
  · by_cases hm : y ≤ n * k + n
    · by_cases hb1 : y + 2 ≤ n * k + n / 2
      · refine hitStar ⟨n - 3 - 2 * (y - n * k), by omega⟩ 0 ?_
        dsimp only [eeStar]; split_ifs <;> omega
      by_cases hb2 : y + 1 = n * k + n / 2
      · refine hitStar ⟨n - 1, by omega⟩ 0 ?_; dsimp only [eeStar]; split_ifs <;> omega
      by_cases hb3 : y = n * k + n / 2
      · refine hitV ⟨n - 2, by omega⟩ 0 ?_; dsimp only [eeV]; split_ifs <;> omega
      by_cases hb4 : y ≤ n * k + n - 1
      · refine hitStar ⟨2 * n - 2 - 2 * (y - n * k), by omega⟩ 0 ?_
        dsimp only [eeStar]; split_ifs <;> omega
      refine hitStar ⟨n - 2, by omega⟩ 0 ?_; dsimp only [eeStar]; split_ifs <;> omega
    by_cases hm2 : y ≤ n * k + 2 * n - 1
    · by_cases hb6 : y + 2 ≤ n * k + (3 * n) / 2
      · refine hitV ⟨3 * n - 2 - 2 * (y - n * k), by omega⟩ 0 ?_
        dsimp only [eeV]; split_ifs <;> omega
      by_cases hb7 : y ≤ n * k + 2 * n - 3
      · refine hitV ⟨4 * n - 5 - 2 * (y - n * k), by omega⟩ 0 ?_
        dsimp only [eeV]; split_ifs <;> omega
      by_cases hb8 : y = n * k + 2 * n - 2
      · refine hitV ⟨n - 1, by omega⟩ 0 ?_; dsimp only [eeV]; split_ifs <;> omega
      refine hitV ⟨0, by omega⟩ 0 ?_; dsimp only [eeV]; split_ifs <;> omega
    by_cases hb10 : y = n * k + 2 * n
    · refine hitU ⟨n - 2, by omega⟩ ?_; dsimp only [eeU]; split_ifs <;> omega
    by_cases hb11 : y = n * k + 2 * n + 1
    · refine hitU ⟨n - 1, by omega⟩ ?_; dsimp only [eeU]; split_ifs <;> omega
    refine hitU ⟨y - n * k - 2 * n - 2, by omega⟩ ?_; dsimp only [eeU]; split_ifs <;> omega
  · by_cases hc1 : y = 2 * (n * k) + n
    · refine hitV ⟨n - 1, by omega⟩ 1 ?_; dsimp only [eeV]; split_ifs <;> omega
    by_cases hc2 : y + 1 ≤ 2 * (n * k) + n + n / 2
    · refine hitV ⟨2 * (y - 2 * (n * k) - n) - 1, by omega⟩ 1 ?_
      dsimp only [eeV]; split_ifs <;> omega
    by_cases hc3 : y = 2 * (n * k) + n + n / 2
    · refine hitV ⟨n - 2, by omega⟩ 1 ?_; dsimp only [eeV]; split_ifs <;> omega
    refine hitV ⟨2 * (y - 2 * (n * k) - n) - n - 2, by omega⟩ 1 ?_
    dsimp only [eeV]; split_ifs <;> omega

private lemma ee_spine_wt {n k : ℕ} (hn : 4 ≤ n) (hne : n % 2 = 0) (hk : 2 ≤ k) (i : Fin n) :
    eeV n (n * k) i ⟨0, by decide⟩ + eeStar n (n * k) i ⟨0, by decide⟩ +
      (if hi0 : 0 < i.val then eeSpine n ⟨i.val - 1, by omega⟩ else 0) +
      (if hi1 : i.val + 1 < n then eeSpine n ⟨i.val, by omega⟩ else 0) =
    if Even i.val then 2 * (n * k) + 3 * n - 1 else 2 * (n * k) + 3 * n - 3 := by
  have := i.isLt
  have hnk : 2 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  simp only [Nat.even_iff, eeV, eeStar, eeSpine, ↓reduceIte]
  by_cases hp : (i.val + 1) % 2 = 1 <;> (split_ifs <;> omega)

private lemma firecracker_even_even_le {n k : ℕ} (hn : 4 ≤ n) (hne : n % 2 = 0)
    (hk : 2 ≤ k) (hke : k % 2 = 0) :
    (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  have hnk : 2 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  refine firecracker_le_three_of_base (by omega) hk (j₀ := 2) (by decide) le_rfl (by omega)
    (bU := eeU n (n * k)) (bV := eeV n (n * k)) (bStar := eeStar n (n * k)) (gSpine := eeSpine n)
    (baseU := 2 * (n * k) + (9 * n - 2) / 2)
    (cEven := 2 * (n * k) + 3 * n - 1) (cOdd := 2 * (n * k) + 3 * n - 3)
    (by omega) (Or.inl rfl) ⟨by omega, by omega⟩
    (fun i ↦ by have := i.isLt; dsimp only [eeU]; split_ifs <;> omega)
    (fun i j ↦ by
      have := i.isLt; rcases j with ⟨jv, hjv⟩; interval_cases jv <;>
        (dsimp [eeV]; split_ifs <;> omega))
    (fun i j ↦ by
      have := i.isLt; rcases j with ⟨jv, hjv⟩; interval_cases jv <;>
        (dsimp [eeStar]; split_ifs <;> omega))
    (fun s ↦ by have := s.isLt; dsimp only [eeSpine]; split_ifs <;> omega)
    (ee_surj hn hne hk)
    (fun i ↦ by
      have := i.isLt; rw [Fin.sum_univ_two]; dsimp [eeU, eeStar]
      split_ifs <;> omega)
    (fun i j hj ↦ by
      have := i.isLt; rcases j with ⟨jv, hjv⟩; interval_cases jv
      · exact absurd rfl hj
      · dsimp [eeV, eeStar]; split_ifs <;> omega)
    (ee_spine_wt hn hne hk)

private def okSpine (n : ℕ) (s : Fin (n - 1)) : ℕ :=
  let S := s.val + 1
  if S % 2 = 1 then (2 * n - 1 - S) / 2 else S / 2

private def ooStar (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = n then (2 * nk + 5 * n - 1) / 2
  else if I % 2 = 1 then (2 * nk + 4 * n - 1 - I) / 2 else (2 * nk + 6 * n - I) / 2

private def ooV (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = n then nk else if I % 2 = 1 then (2 * nk + 1 + I) / 2 else (2 * nk + n - 1 + I) / 2

private def ooU (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = n then (2 * nk + 3 * n - 1) / 2
  else if I % 2 = 1 then (2 * nk + 4 * n - 1 + I) / 2 else (2 * nk + 2 * n - 2 + I) / 2

private lemma oo_surj {n k : ℕ} (hn : 5 ≤ n) (hno : n % 2 = 1) (hk : 3 ≤ k) (y : ℕ)
    (hy : inBaseSet n (n * k) 1 y) :
    (∃ i, ooU n (n * k) i = y) ∨ (∃ i, ∃ _ : Fin 1, ooV n (n * k) i = y) ∨
      (∃ i, ∃ _ : Fin 1, ooStar n (n * k) i = y) ∨ (∃ s, okSpine n s = y) := by
  have hnk : 3 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases ha1 : y ≤ (n - 1) / 2
    · refine Or.inr (Or.inr (Or.inr ⟨⟨2 * y - 1, by omega⟩, ?_⟩))
      dsimp only [okSpine]; split_ifs <;> omega
    refine Or.inr (Or.inr (Or.inr ⟨⟨2 * n - 2 - 2 * y, by omega⟩, ?_⟩))
    dsimp only [okSpine]; split_ifs <;> omega
  · by_cases hm : y ≤ n * k + (3 * n - 1) / 2
    · by_cases hb1 : y = n * k
      · refine Or.inr (Or.inl ⟨⟨n - 1, by omega⟩, 0, ?_⟩); dsimp only [ooV]; split_ifs <;> omega
      by_cases hb2 : y ≤ n * k + (n - 1) / 2
      · refine Or.inr (Or.inl ⟨⟨2 * (y - n * k) - 2, by omega⟩, 0, ?_⟩)
        dsimp only [ooV]; split_ifs <;> omega
      by_cases hb3 : y ≤ n * k + n - 1
      · refine Or.inr (Or.inl ⟨⟨2 * (y - n * k) - n, by omega⟩, 0, ?_⟩)
        dsimp only [ooV]; split_ifs <;> omega
      by_cases hb4 : y ≤ n * k + (3 * n - 3) / 2
      · refine Or.inl ⟨⟨2 * (y - n * k) - 2 * n + 1, by omega⟩, ?_⟩
        dsimp only [ooU]; split_ifs <;> omega
      refine Or.inl ⟨⟨n - 1, by omega⟩, ?_⟩; dsimp only [ooU]; split_ifs <;> omega
    by_cases hb6 : y ≤ n * k + 2 * n - 1
    · refine Or.inr (Or.inr (Or.inl ⟨⟨4 * n - 2 - 2 * (y - n * k), by omega⟩, 0, ?_⟩))
      dsimp only [ooStar]; split_ifs <;> omega
    by_cases hb7 : y ≤ n * k + (5 * n - 3) / 2
    · refine Or.inl ⟨⟨2 * (y - n * k) - 4 * n, by omega⟩, ?_⟩; dsimp only [ooU]; split_ifs <;> omega
    by_cases hb8 : y = n * k + (5 * n - 1) / 2
    · refine Or.inr (Or.inr (Or.inl ⟨⟨n - 1, by omega⟩, 0, ?_⟩))
      dsimp only [ooStar]; split_ifs <;> omega
    refine Or.inr (Or.inr (Or.inl ⟨⟨6 * n - 1 - 2 * (y - n * k), by omega⟩, 0, ?_⟩))
    dsimp only [ooStar]; split_ifs <;> omega
  · omega

private lemma oo_spine_wt {n k : ℕ} (hn : 5 ≤ n) (hno : n % 2 = 1) (hk : 3 ≤ k) (i : Fin n) :
    ooV n (n * k) i + ooStar n (n * k) i +
      (if hi0 : 0 < i.val then okSpine n ⟨i.val - 1, by omega⟩ else 0) +
      (if hi1 : i.val + 1 < n then okSpine n ⟨i.val, by omega⟩ else 0) =
    if Even i.val then 2 * (n * k) + 3 * n - 1 else (4 * (n * k) + 9 * n - 1) / 2 := by
  have := i.isLt
  have hnk : 3 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  simp only [Nat.even_iff]
  split_ifs <;> dsimp only [ooV, ooStar, okSpine] <;> split_ifs <;> omega

private lemma firecracker_odd_odd_le {n k : ℕ} (hn : 5 ≤ n) (hno : n % 2 = 1)
    (hk : 3 ≤ k) (hko : k % 2 = 1) :
    (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  have hnk : 3 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  have htail_ge := sum_tailStarTerm_ge (n := n) (j₀ := 1) (m := (k - 1) / 2)
    (by omega) (by omega) ⟨0, by omega⟩
  refine firecracker_le_three_of_base (by omega) (by omega) (j₀ := 1) le_rfl (by decide) (by omega)
    (bU := ooU n (n * k)) (bV := fun i _ ↦ ooV n (n * k) i)
    (bStar := fun i _ ↦ ooStar n (n * k) i) (gSpine := okSpine n)
    (baseU := 2 * (n * k) + 4 * n - 1)
    (cEven := 2 * (n * k) + 3 * n - 1) (cOdd := (4 * (n * k) + 9 * n - 1) / 2)
    (by omega) (Or.inl rfl) ⟨by omega, by omega⟩
    (fun i ↦ by have := i.isLt; dsimp [ooU]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp [ooV]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp [ooStar]; split_ifs <;> omega)
    (fun s ↦ by have := s.isLt; dsimp [okSpine]; split_ifs <;> omega)
    (oo_surj hn hno hk)
    (fun i ↦ by have := i.isLt; rw [Fin.sum_univ_one]; dsimp [ooU, ooStar]; split_ifs <;> omega)
    (fun _ j hj ↦ absurd (Subsingleton.elim j 0 ▸ rfl) hj)
    (oo_spine_wt hn hno hk)

private def eoStar (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I % 2 = 1 then (2 * nk + 3 * n - 1 - I) / 2 else (2 * nk + 4 * n - I) / 2

private def eoU (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I % 2 = 1 then (2 * nk + 5 * n - 1 + I) / 2 else (2 * nk + 4 * n - 2 + I) / 2

private def eoV (n nk : ℕ) (i : Fin n) : ℕ :=
  let I := i.val + 1
  if I = n then nk + n - 1
  else if I % 2 = 1 then (2 * nk + n - 3 + I) / 2 else (2 * nk - 2 + I) / 2

private lemma eo_surj {n k : ℕ} (hn : 4 ≤ n) (hne : n % 2 = 0) (hk : 3 ≤ k) (y : ℕ)
    (hy : inBaseSet n (n * k) 1 y) :
    (∃ i, eoU n (n * k) i = y) ∨ (∃ i, ∃ _ : Fin 1, eoV n (n * k) i = y) ∨
      (∃ i, ∃ _ : Fin 1, eoStar n (n * k) i = y) ∨ (∃ s, okSpine n s = y) := by
  have hnk : 3 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases ha1 : y + 1 ≤ n / 2
    · refine Or.inr (Or.inr (Or.inr ⟨⟨2 * y - 1, by omega⟩, ?_⟩))
      dsimp only [okSpine]; split_ifs <;> omega
    refine Or.inr (Or.inr (Or.inr ⟨⟨2 * n - 2 - 2 * y, by omega⟩, ?_⟩))
    dsimp only [okSpine]; split_ifs <;> omega
  · by_cases hm : y < n * k + n
    · by_cases hb1 : y + 2 ≤ n * k + n / 2
      · refine Or.inr (Or.inl ⟨⟨2 * (y - n * k) + 1, by omega⟩, 0, ?_⟩)
        dsimp only [eoV]; split_ifs <;> omega
      by_cases hb2 : y ≤ n * k + n - 2
      · refine Or.inr (Or.inl ⟨⟨2 * (y - n * k) + 2 - n, by omega⟩, 0, ?_⟩)
        dsimp only [eoV]; split_ifs <;> omega
      refine Or.inr (Or.inl ⟨⟨n - 1, by omega⟩, 0, ?_⟩); dsimp only [eoV]; split_ifs <;> omega
    by_cases hb4 : y + 1 ≤ n * k + (3 * n) / 2
    · refine Or.inr (Or.inr (Or.inl ⟨⟨3 * n - 2 - 2 * (y - n * k), by omega⟩, 0, ?_⟩))
      dsimp only [eoStar]; split_ifs <;> omega
    by_cases hb5 : y ≤ n * k + 2 * n - 1
    · refine Or.inr (Or.inr (Or.inl ⟨⟨4 * n - 1 - 2 * (y - n * k), by omega⟩, 0, ?_⟩))
      dsimp only [eoStar]; split_ifs <;> omega
    by_cases hb6 : y + 1 ≤ n * k + (5 * n) / 2
    · refine Or.inl ⟨⟨2 * (y - n * k) + 1 - 4 * n, by omega⟩, ?_⟩
      dsimp only [eoU]; split_ifs <;> omega
    refine Or.inl ⟨⟨2 * (y - n * k) - 5 * n, by omega⟩, ?_⟩; dsimp only [eoU]; split_ifs <;> omega
  · omega

private lemma eo_spine_wt {n k : ℕ} (hn : 4 ≤ n) (hne : n % 2 = 0) (hk : 3 ≤ k) (i : Fin n) :
    eoV n (n * k) i + eoStar n (n * k) i +
      (if hi0 : 0 < i.val then okSpine n ⟨i.val - 1, by omega⟩ else 0) +
      (if hi1 : i.val + 1 < n then okSpine n ⟨i.val, by omega⟩ else 0) =
    if Even i.val then 2 * (n * k) + 3 * n - 3 else 2 * (n * k) + 3 * n - 1 := by
  have := i.isLt
  have hnk : 3 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  simp only [Nat.even_iff]
  split_ifs <;> dsimp only [eoV, eoStar, okSpine] <;> split_ifs <;> omega

private lemma firecracker_even_odd_le {n k : ℕ} (hn : 4 ≤ n) (hne : n % 2 = 0)
    (hk : 3 ≤ k) (hko : k % 2 = 1) :
    (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  have hnk : 3 * n ≤ n * k := by rw [mul_comm]; exact Nat.mul_le_mul_left n hk
  refine firecracker_le_three_of_base (by omega) (by omega) (j₀ := 1) le_rfl (by decide) (by omega)
    (bU := eoU n (n * k)) (bV := fun i _ ↦ eoV n (n * k) i)
    (bStar := fun i _ ↦ eoStar n (n * k) i) (gSpine := okSpine n)
    (baseU := 2 * (n * k) + 4 * n - 1)
    (cEven := 2 * (n * k) + 3 * n - 3) (cOdd := 2 * (n * k) + 3 * n - 1)
    (by omega) (Or.inr rfl) ⟨by omega, by omega⟩
    (fun i ↦ by have := i.isLt; dsimp [eoU]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp [eoV]; split_ifs <;> omega)
    (fun i _ ↦ by have := i.isLt; dsimp [eoStar]; split_ifs <;> omega)
    (fun s ↦ by have := s.isLt; dsimp [okSpine]; split_ifs <;> omega)
    (eo_surj hn hne hk)
    (fun i ↦ by have := i.isLt; rw [Fin.sum_univ_one]; dsimp [eoU, eoStar]; split_ifs <;> omega)
    (fun _ j hj ↦ absurd (Subsingleton.elim j 0 ▸ rfl) hj)
    (eo_spine_wt hn hne hk)

/-- For every $3 \le n$ and $2 \le k$, the local antimagic total chromatic number of the
firecracker graph $F_{n, k}$ satisfies $2 \le \chi_{\mathrm{lat}}(F_{n, k}) \le 3$. -/
theorem localAntimagicTotalChromaticNumber_firecrackerGraph_bounds {n k : ℕ}
    (hn : 3 ≤ n) (hk : 2 ≤ k) :
    2 ≤ (firecrackerGraph n k).localAntimagicTotalChromaticNumber ∧
      (firecrackerGraph n k).localAntimagicTotalChromaticNumber ≤ 3 := by
  refine ⟨two_le_localAntimagicTotalChromaticNumber_firecrackerGraph' (by omega) (by omega), ?_⟩
  by_cases hke : k % 2 = 0
  · by_cases hno : n % 2 = 1
    · by_cases hn3 : n = 3
      · subst hn3; exact firecracker_three_even_le hk hke
      · exact firecracker_odd_even_le (by omega) hno hk hke
    · exact firecracker_even_even_le (by omega) (by omega) hk hke
  · by_cases hno : n % 2 = 1
    · by_cases hn3 : n = 3
      · subst hn3; exact firecracker_three_odd_le (by omega) (by omega)
      · exact firecracker_odd_odd_le (by omega) hno (by omega) (by omega)
    · exact firecracker_even_odd_le (by omega) (by omega) (by omega) (by omega)

end Papers.arxiv_2602_01562
