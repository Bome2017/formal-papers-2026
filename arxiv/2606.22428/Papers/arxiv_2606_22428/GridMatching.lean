module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2606_22428.GridComponents

/-!
# Parity-Controlled Matching of Outside Components in Grid Graphs

Formalization under standard Lean axioms of Lemma 9 of Aleksandra
Tepeh, *On $k$-limited domination: complexity and Cartesian products*
(`k-limited-CP-1102026.tex`, `arXiv:2606.22428v2`): for every
$1$-limited dominating set $D$ of a grid graph $G_{m,n} = P_m \square P_n$ with $m, n \ge 3$ such
that no connected component of $G_{m,n} - D$ meets all $n$ rows, there exists a matching $M$
between $D$ and $\overline{D}$ saturating $\overline{D}$ such that for every
$i \in \{0, \dots, m - 2\}$, the number of edges of $M$ joining column $i$ and column $i + 1$ is
even.

## Main declarations

- `Papers.arxiv_2606_22428.lemma_grid_matching`: existence of a saturating matching between
  `D` and `Dᶜ` with an even number of edges crossing between every consecutive pair of columns.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 4.3,
lines 846–943):
- Lemma 9 (`\label{grid-matching}`, lines 854–943):
  `Papers.arxiv_2606_22428.lemma_grid_matching`.
-/

public section

namespace Papers.arxiv_2606_22428

open SimpleGraph

/-! ### 1. Grid Interval and Adjacency Helpers -/

section Helpers

private lemma not_two_nonMem_neighbors_set {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hD : G.IsKLimitedDominatingSet 1 D) {u v₁ v₂ : V} (hu : u ∈ D)
    (hv₁ : v₁ ∉ D) (hv₂ : v₂ ∉ D) (hadj₁ : G.Adj u v₁) (hadj₂ : G.Adj u v₂) :
    v₁ = v₂ := by
  have hlim : (G.neighborSet u \ D).encard ≤ 1 := by
    simpa using ((isKLimitedDominatingSet_iff G 1 D).mp hD).2 u hu
  exact Set.encard_le_one_iff.mp hlim v₁ v₂ ⟨hadj₁, hv₁⟩ ⟨hadj₂, hv₂⟩

private lemma exists_adj_fin_ne {k : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    ∃ a' : Fin k, a' ≠ a ∧ (pathGraph k).Adj a a' := by
  by_cases ha : 0 < a.1
  · refine ⟨⟨a.1 - 1, by omega⟩, fun h ↦ ?_, pathGraph_adj.mpr (Or.inr ?_)⟩
    · have := congrArg Fin.val h
      dsimp at this
      omega
    · dsimp
      omega
  · refine ⟨⟨a.1 + 1, by omega⟩, fun h ↦ ?_, pathGraph_adj.mpr (Or.inl rfl)⟩
    have := congrArg Fin.val h
    dsimp at this
    omega

private lemma exists_out_row_adj {n : ℕ} {a₂ b₂ : Fin n} (ha₂b₂ : a₂ ≤ b₂)
    (hopen : 0 < a₂.1 ∨ b₂.1 + 1 < n) :
    ∃ r_end ∈ Finset.Icc a₂ b₂, ∃ r_out ∉ Finset.Icc a₂ b₂, (pathGraph n).Adj r_end r_out := by
  rcases hopen with ha₂ | hb₂
  · refine ⟨a₂, Finset.mem_Icc.mpr ⟨le_rfl, ha₂b₂⟩, ⟨a₂.1 - 1, by omega⟩, ?_,
      pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
    rw [Finset.mem_Icc, Fin.le_def]
    dsimp
    omega
  · refine ⟨b₂, Finset.mem_Icc.mpr ⟨ha₂b₂, le_rfl⟩, ⟨b₂.1 + 1, hb₂⟩, ?_,
      pathGraph_adj.mpr (Or.inl rfl)⟩
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
    dsimp
    omega

private lemma adj_mem_Icc_of_two_boundary {k : ℕ} {a b x : Fin k}
    (h2 : b.1 = a.1 + 1) (hbnd : a.1 = 0 ∨ b.1 + 1 = k)
    (hadj : (pathGraph k).Adj (if a.1 = 0 then a else b) x) :
    x ∈ Finset.Icc a b := by
  rw [pathGraph_adj] at hadj
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
  have hx := x.2
  split_ifs at hadj with ha0 <;> omega

private lemma adj_mem_Icc_of_three_le {k : ℕ} {a b x : Fin k}
    (h3 : 3 ≤ (Finset.Icc a b).card) (hab : a ≤ b)
    (hadj : (pathGraph k).Adj
      ⟨a.1 + 1, by have := b.2; rw [Fin.card_Icc] at h3; omega⟩ x) :
    x ∈ Finset.Icc a b := by
  rw [Fin.card_Icc] at h3
  rw [pathGraph_adj] at hadj
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
  dsimp at hadj
  have := Fin.le_def.mp hab
  omega

private lemma not_mem_Icc_of_col_adj_mem_D {m n : ℕ} {D : Set (Fin m × Fin n)}
    {Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent}
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n}
    (hsupp : Subtype.val '' Q.supp =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)))
    {i i' : Fin m} {j : Fin n}
    (hi : i ∈ Finset.Icc a₁ b₁) (hi' : i' ∉ Finset.Icc a₁ b₁)
    (hj : j ∈ Finset.Icc a₂ b₂) (hadj : (pathGraph m).Adj i i') :
    (i', j) ∈ D := by
  refine mem_of_mem_induce_component_adj_notMem (Q := Q) ?_ ?_ (boxProd_adj_left.mpr hadj)
  · rw [hsupp]
    exact ⟨Finset.mem_coe.mpr hi, Finset.mem_coe.mpr hj⟩
  · rw [hsupp]
    intro hmem
    exact hi' (Finset.mem_coe.mp hmem.1)

private lemma not_mem_Icc_of_row_adj_mem_D {m n : ℕ} {D : Set (Fin m × Fin n)}
    {Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent}
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n}
    (hsupp : Subtype.val '' Q.supp =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)))
    {i : Fin m} {j j' : Fin n}
    (hi : i ∈ Finset.Icc a₁ b₁) (hj : j ∈ Finset.Icc a₂ b₂)
    (hj' : j' ∉ Finset.Icc a₂ b₂) (hadj : (pathGraph n).Adj j j') :
    (i, j') ∈ D := by
  refine mem_of_mem_induce_component_adj_notMem (Q := Q) ?_ ?_ (boxProd_adj_right.mpr hadj)
  · rw [hsupp]
    exact ⟨Finset.mem_coe.mpr hi, Finset.mem_coe.mpr hj⟩
  · rw [hsupp]
    intro hmem
    exact hj' (Finset.mem_coe.mp hmem.2)

private lemma even_sub_one_of_not_even {b : ℕ} (hb_pos : 1 ≤ b) (hb_not : ¬ Even b) :
    Even (b - 1) := by
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hb_not
  exact ⟨k, by omega⟩

end Helpers

/-! ### 2. Per-Component Parity-Controlled Mate Assignment -/

section ComponentCases

private def crossPred {m n : ℕ} (i : ℕ) (y z : Fin m × Fin n) : Prop :=
  (y.1.1 = i ∧ z.1.1 = i + 1) ∨ (y.1.1 = i + 1 ∧ z.1.1 = i)

private lemma mate_case_col_one {m n : ℕ} (hm : 3 ≤ m)
    {D : Set (Fin m × Fin n)}
    {Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent}
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsupp : Subtype.val '' Q.supp =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)))
    (ha1 : (Finset.Icc a₁ b₁).card = 1)
    (hopen : 0 < a₂.1 ∨ b₂.1 + 1 < n) :
    ∃ mateQ : Fin m × Fin n → Fin m × Fin n,
      (∀ y ∈ Subtype.val '' Q.supp,
        mateQ y ∈ D ∧ (pathGraph m □ pathGraph n).Adj y (mateQ y)) ∧
      (∀ i : ℕ, i + 1 < m →
        Even {y : Fin m × Fin n |
          y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)}.ncard) := by
  have ha₁_eq : a₁ = b₁ := by
    rw [Fin.card_Icc] at ha1
    have := Fin.le_def.mp ha₁b₁
    exact Fin.ext (by omega)
  obtain ⟨c', hc'_ne, hc'_adj⟩ := exists_adj_fin_ne (by omega : 2 ≤ m) a₁
  have hc'_not : c' ∉ Finset.Icc a₁ b₁ := by
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
    subst ha₁_eq
    intro h
    exact hc'_ne (Fin.ext (by omega))
  set b := (Finset.Icc a₂ b₂).card
  have hS_eq : ∀ y : Fin m × Fin n,
      y ∈ Subtype.val '' Q.supp ↔ y ∈ Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂ := by
    intro y
    rw [hsupp]
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_product]
  have hfst_eq : ∀ {y : Fin m × Fin n}, y.1 ∈ Finset.Icc a₁ b₁ → y.1 = a₁ := by
    intro y hy1
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy1
    subst ha₁_eq
    exact Fin.ext (by omega)
  by_cases hb_even : Even b
  · refine ⟨fun y ↦ (c', y.2), fun y hy ↦ ?_, fun i _ ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp ((hS_eq y).mp hy)
      have hy1_eq : y.1 = a₁ := hfst_eq hy1
      exact ⟨not_mem_Icc_of_col_adj_mem_D hsupp hy1 hc'_not hy2 (hy1_eq ▸ hc'_adj),
        boxProd_adj_left.mpr (hy1_eq ▸ hc'_adj)⟩
    · by_cases hcross : (a₁.1 = i ∧ c'.1 = i + 1) ∨ (a₁.1 = i + 1 ∧ c'.1 = i)
      · have hset_eq :
            {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (c', y.2)} =
              ((Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂ : Finset (Fin m × Fin n)) :
                Set (Fin m × Fin n)) := by
          ext y
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS_eq]
          refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
          have hy1_eq : y.1 = a₁ := hfst_eq (Finset.mem_product.mp hy).1
          simpa [crossPred, hy1_eq] using hcross
        rw [hset_eq, Set.ncard_coe_finset, Finset.card_product, ha1, one_mul]
        exact hb_even
      · have hset_eq :
            {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (c', y.2)} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hS_eq]
          intro hy hc
          have hy1_eq : y.1 = a₁ := hfst_eq (Finset.mem_product.mp hy).1
          exact hcross (by simpa [crossPred, hy1_eq] using hc)
        rw [hset_eq, Set.ncard_empty]
        simp
  · obtain ⟨r_end, hr_end, r_out, hr_out, hadj_r⟩ := exists_out_row_adj ha₂b₂ hopen
    let mateQ : Fin m × Fin n → Fin m × Fin n :=
      fun y ↦ if y.2 = r_end then (a₁, r_out) else (c', y.2)
    refine ⟨mateQ, fun y hy ↦ ?_, fun i _ ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp ((hS_eq y).mp hy)
      have hy1_eq : y.1 = a₁ := hfst_eq hy1
      dsimp only [mateQ]
      split_ifs with hyr
      · refine ⟨not_mem_Icc_of_row_adj_mem_D hsupp (hy1_eq ▸ hy1) (hyr ▸ hy2) hr_out hadj_r, ?_⟩
        rw [show y = (a₁, r_end) from Prod.ext hy1_eq hyr]
        exact boxProd_adj_right.mpr hadj_r
      · exact ⟨not_mem_Icc_of_col_adj_mem_D hsupp hy1 hc'_not hy2 (hy1_eq ▸ hc'_adj),
          boxProd_adj_left.mpr (hy1_eq ▸ hc'_adj)⟩
    · by_cases hcross : (a₁.1 = i ∧ c'.1 = i + 1) ∨ (a₁.1 = i + 1 ∧ c'.1 = i)
      · have hset_eq :
            {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} =
              (((Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂).erase (a₁, r_end) :
                Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
          ext y
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, hS_eq]
          constructor
          · rintro ⟨hy, hc⟩
            have hy1_eq : y.1 = a₁ := hfst_eq (Finset.mem_product.mp hy).1
            refine ⟨fun heq ↦ ?_, hy⟩
            have hy2 : y.2 = r_end := congrArg Prod.snd heq
            simp only [mateQ, hy2, ↓reduceIte, crossPred, hy1_eq] at hc
            omega
          · rintro ⟨hne, hy⟩
            have hy1_eq : y.1 = a₁ := hfst_eq (Finset.mem_product.mp hy).1
            have hy2_ne : y.2 ≠ r_end := fun h ↦ hne (Prod.ext hy1_eq h)
            refine ⟨hy, ?_⟩
            simp only [mateQ, hy2_ne, ↓reduceIte]
            simpa [crossPred, hy1_eq] using hcross
        have hmem_erase : (a₁, r_end) ∈ Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂ :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩, hr_end⟩
        rw [hset_eq, Set.ncard_coe_finset, Finset.card_erase_of_mem hmem_erase,
          Finset.card_product, ha1, one_mul]
        exact even_sub_one_of_not_even (Finset.card_pos.mpr ⟨r_end, hr_end⟩) hb_even
      · have hset_eq :
            {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hS_eq]
          intro hy hc
          have hy1_eq : y.1 = a₁ := hfst_eq (Finset.mem_product.mp hy).1
          dsimp only [mateQ] at hc
          split_ifs at hc
          · simp only [crossPred, hy1_eq] at hc
            omega
          · exact hcross (by simpa [crossPred, hy1_eq] using hc)
        rw [hset_eq, Set.ncard_empty]
        simp

private lemma mate_case_col_two_interior {m n : ℕ}
    {D : Set (Fin m × Fin n)}
    {Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent}
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsupp : Subtype.val '' Q.supp =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)))
    (ha2 : (Finset.Icc a₁ b₁).card = 2)
    (ha₁_pos : 0 < a₁.1) (hb₁_lt : b₁.1 + 1 < m)
    (hopen : 0 < a₂.1 ∨ b₂.1 + 1 < n) :
    ∃ mateQ : Fin m × Fin n → Fin m × Fin n,
      (∀ y ∈ Subtype.val '' Q.supp,
        mateQ y ∈ D ∧ (pathGraph m □ pathGraph n).Adj y (mateQ y)) ∧
      (∀ i : ℕ, i + 1 < m →
        Even {y : Fin m × Fin n |
          y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)}.ncard) := by
  have hb₁_eq : b₁.1 = a₁.1 + 1 := by
    rw [Fin.card_Icc] at ha2
    have := Fin.le_def.mp ha₁b₁
    omega
  let cL : Fin m := ⟨a₁.1 - 1, by omega⟩
  let cR : Fin m := ⟨b₁.1 + 1, hb₁_lt⟩
  have hcL_not : cL ∉ Finset.Icc a₁ b₁ := by
    rw [Finset.mem_Icc, Fin.le_def]
    dsimp [cL]
    omega
  have hcR_not : cR ∉ Finset.Icc a₁ b₁ := by
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
    dsimp [cR]
    omega
  have hcL_adj : (pathGraph m).Adj a₁ cL := pathGraph_adj.mpr (Or.inr (by dsimp [cL]; omega))
  have hcR_adj : (pathGraph m).Adj b₁ cR := pathGraph_adj.mpr (Or.inl rfl)
  have hS_eq : ∀ y : Fin m × Fin n,
      y ∈ Subtype.val '' Q.supp ↔ y ∈ Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂ := by
    intro y
    rw [hsupp]
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_product]
  have hba : b₁ ≠ a₁ := fun h ↦ by
    have := congrArg Fin.val h
    omega
  set b := (Finset.Icc a₂ b₂).card
  by_cases hb_even : Even b
  · let mateQ : Fin m × Fin n → Fin m × Fin n :=
      fun y ↦ if y.1 = a₁ then (cL, y.2) else (cR, y.2)
    refine ⟨mateQ, fun y hy ↦ ?_, fun i _ ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp ((hS_eq y).mp hy)
      dsimp only [mateQ]
      split_ifs with hy1a
      · exact ⟨not_mem_Icc_of_col_adj_mem_D hsupp hy1 hcL_not hy2 (hy1a ▸ hcL_adj),
          boxProd_adj_left.mpr (hy1a ▸ hcL_adj)⟩
      · have hy1b : y.1 = b₁ := by
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy1
          exact Fin.ext (by have : y.1.1 ≠ a₁.1 := fun h ↦ hy1a (Fin.ext h); omega)
        exact ⟨not_mem_Icc_of_col_adj_mem_D hsupp hy1 hcR_not hy2 (hy1b ▸ hcR_adj),
          boxProd_adj_left.mpr (hy1b ▸ hcR_adj)⟩
    · by_cases hiL : i = cL.1
      · have hset_eq :
            {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} =
              ((({a₁} ×ˢ Finset.Icc a₂ b₂ : Finset (Fin m × Fin n))) :
                Set (Fin m × Fin n)) := by
          ext ⟨x, j⟩
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS_eq, Finset.mem_product,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hx, hj⟩, hcross⟩
            refine ⟨?_, hj⟩
            by_contra hxa
            rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
            simp only [mateQ, hxa, ↓reduceIte, crossPred] at hcross
            dsimp [cL, cR] at hiL hcross
            omega
          · rintro ⟨rfl, hj⟩
            refine ⟨⟨Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩, hj⟩, ?_⟩
            simp only [mateQ, ↓reduceIte, crossPred]
            dsimp [cL] at hiL ⊢
            right
            omega
        rw [hset_eq, Set.ncard_coe_finset, Finset.card_product, Finset.card_singleton, one_mul]
        exact hb_even
      · by_cases hiR : i = b₁.1
        · have hset_eq :
              {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} =
                ((({b₁} ×ˢ Finset.Icc a₂ b₂ : Finset (Fin m × Fin n))) :
                  Set (Fin m × Fin n)) := by
            ext ⟨x, j⟩
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS_eq, Finset.mem_product,
              Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hx, hj⟩, hcross⟩
              refine ⟨?_, hj⟩
              rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
              dsimp only [mateQ] at hcross
              split_ifs at hcross with hxa
              · simp only [crossPred, hxa] at hcross
                dsimp [cL] at hcross
                omega
              · have : x.1 ≠ a₁.1 := fun h ↦ hxa (Fin.ext h)
                exact Fin.ext (by omega)
            · rintro ⟨rfl, hj⟩
              refine ⟨⟨Finset.mem_Icc.mpr ⟨ha₁b₁, le_rfl⟩, hj⟩, ?_⟩
              simp only [mateQ, hba, ↓reduceIte, crossPred]
              dsimp [cR]
              left
              omega
          rw [hset_eq, Set.ncard_coe_finset, Finset.card_product, Finset.card_singleton, one_mul]
          exact hb_even
        · have hset_eq :
              {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} = ∅ := by
            ext ⟨x, j⟩
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hS_eq,
              Finset.mem_product]
            intro ⟨hx, _⟩ hcross
            rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
            dsimp only [mateQ] at hcross
            split_ifs at hcross with hxa
            · simp only [crossPred, hxa] at hcross
              dsimp [cL] at hiL hcross
              omega
            · have : x.1 ≠ a₁.1 := fun h ↦ hxa (Fin.ext h)
              simp only [crossPred] at hcross
              dsimp [cR] at hcross
              omega
          rw [hset_eq, Set.ncard_empty]
          simp
  · obtain ⟨r_end, hr_end, r_out, hr_out, hadj_r⟩ := exists_out_row_adj ha₂b₂ hopen
    let mateQ : Fin m × Fin n → Fin m × Fin n :=
      fun y ↦ if y.2 = r_end then (y.1, r_out) else if y.1 = a₁ then (cL, y.2) else (cR, y.2)
    refine ⟨mateQ, fun y hy ↦ ?_, fun i _ ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp ((hS_eq y).mp hy)
      dsimp only [mateQ]
      split_ifs with hyr hy1a
      · exact ⟨not_mem_Icc_of_row_adj_mem_D hsupp hy1 (hyr ▸ hy2) hr_out hadj_r,
          boxProd_adj_right.mpr (hyr ▸ hadj_r)⟩
      · exact ⟨not_mem_Icc_of_col_adj_mem_D hsupp hy1 hcL_not hy2 (hy1a ▸ hcL_adj),
          boxProd_adj_left.mpr (hy1a ▸ hcL_adj)⟩
      · have hy1b : y.1 = b₁ := by
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy1
          exact Fin.ext (by have : y.1.1 ≠ a₁.1 := fun h ↦ hy1a (Fin.ext h); omega)
        exact ⟨not_mem_Icc_of_col_adj_mem_D hsupp hy1 hcR_not hy2 (hy1b ▸ hcR_adj),
          boxProd_adj_left.mpr (hy1b ▸ hcR_adj)⟩
    · by_cases hiL : i = cL.1
      · have hset_eq :
            {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} =
              ((({a₁} ×ˢ ((Finset.Icc a₂ b₂).erase r_end) : Finset (Fin m × Fin n))) :
                Set (Fin m × Fin n)) := by
          ext ⟨x, j⟩
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS_eq, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hx, hj⟩, hcross⟩
            dsimp only [mateQ] at hcross
            split_ifs at hcross with hjr hxa
            · simp only [crossPred] at hcross
              omega
            · exact ⟨hxa, hjr, hj⟩
            · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
              have : x.1 ≠ a₁.1 := fun h ↦ hxa (Fin.ext h)
              simp only [crossPred] at hcross
              dsimp [cL, cR] at hiL hcross
              omega
          · rintro ⟨rfl, hjne, hj⟩
            refine ⟨⟨Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩, hj⟩, ?_⟩
            simp only [mateQ, hjne, ↓reduceIte, crossPred]
            dsimp [cL] at hiL ⊢
            right
            omega
        rw [hset_eq, Set.ncard_coe_finset, Finset.card_product, Finset.card_singleton, one_mul,
          Finset.card_erase_of_mem hr_end]
        exact even_sub_one_of_not_even (Finset.card_pos.mpr ⟨r_end, hr_end⟩) hb_even
      · by_cases hiR : i = b₁.1
        · have hset_eq :
              {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} =
                ((({b₁} ×ˢ ((Finset.Icc a₂ b₂).erase r_end) : Finset (Fin m × Fin n))) :
                  Set (Fin m × Fin n)) := by
            ext ⟨x, j⟩
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS_eq, Finset.mem_product,
              Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hx, hj⟩, hcross⟩
              dsimp only [mateQ] at hcross
              split_ifs at hcross with hjr hxa
              · simp only [crossPred] at hcross
                omega
              · simp only [crossPred, hxa] at hcross
                dsimp [cL] at hcross
                omega
              · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
                have : x.1 ≠ a₁.1 := fun h ↦ hxa (Fin.ext h)
                exact ⟨Fin.ext (by omega), hjr, hj⟩
            · rintro ⟨rfl, hjne, hj⟩
              refine ⟨⟨Finset.mem_Icc.mpr ⟨ha₁b₁, le_rfl⟩, hj⟩, ?_⟩
              simp only [mateQ, hjne, hba, ↓reduceIte, crossPred]
              dsimp [cR]
              left
              omega
          rw [hset_eq, Set.ncard_coe_finset, Finset.card_product, Finset.card_singleton, one_mul,
            Finset.card_erase_of_mem hr_end]
          exact even_sub_one_of_not_even (Finset.card_pos.mpr ⟨r_end, hr_end⟩) hb_even
        · have hset_eq :
              {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} = ∅ := by
            ext ⟨x, j⟩
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, hS_eq,
              Finset.mem_product]
            intro ⟨hx, _⟩ hcross
            rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
            dsimp only [mateQ] at hcross
            split_ifs at hcross with hjr hxa
            · simp only [crossPred] at hcross
              omega
            · simp only [crossPred, hxa] at hcross
              dsimp [cL] at hiL hcross
              omega
            · have : x.1 ≠ a₁.1 := fun h ↦ hxa (Fin.ext h)
              simp only [crossPred] at hcross
              dsimp [cR] at hcross
              omega
          rw [hset_eq, Set.ncard_empty]
          simp

private lemma card_row_le_two_of_col_ge_two_boundary {m n : ℕ}
    {D : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    {Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent}
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsupp : Subtype.val '' Q.supp =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)))
    (hmin : min (Finset.Icc a₁ b₁).card (Finset.Icc a₂ b₂).card ≤ 2)
    (ha_ne1 : (Finset.Icc a₁ b₁).card ≠ 1)
    (ha_not_int : ¬ ((Finset.Icc a₁ b₁).card = 2 ∧ 0 < a₁.1 ∧ b₁.1 + 1 < m)) :
    (Finset.Icc a₂ b₂).card ≤ 2 := by
  by_contra hgt
  have hb3 : 3 ≤ (Finset.Icc a₂ b₂).card := by omega
  have ha_le2 : (Finset.Icc a₁ b₁).card ≤ 2 := by omega
  have ha_pos : 1 ≤ (Finset.Icc a₁ b₁).card :=
    Finset.card_pos.mpr ⟨a₁, Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩⟩
  have ha2 : (Finset.Icc a₁ b₁).card = 2 := by omega
  have hb₁_eq : b₁.1 = a₁.1 + 1 := by
    rw [Fin.card_Icc] at ha2
    have := Fin.le_def.mp ha₁b₁
    omega
  have hbnd : a₁.1 = 0 ∨ b₁.1 + 1 = m := by
    have := b₁.2
    omega
  have ha₂_lt : a₂.1 + 1 < n := by
    rw [Fin.card_Icc] at hb3
    have := b₂.2
    omega
  let z : Fin m × Fin n := (if a₁.1 = 0 then a₁ else b₁, ⟨a₂.1 + 1, ha₂_lt⟩)
  have hz_supp : z ∈ Subtype.val '' Q.supp := by
    rw [hsupp]
    refine ⟨Finset.mem_coe.mpr ?_, Finset.mem_coe.mpr ?_⟩
    · dsimp [z]
      split_ifs
      · exact Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩
      · exact Finset.mem_Icc.mpr ⟨ha₁b₁, le_rfl⟩
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      rw [Fin.card_Icc] at hb3
      dsimp [z]
      omega
  have hz_nD : z ∉ D := by
    obtain ⟨qz, _, hqz⟩ := hz_supp
    exact hqz ▸ qz.2
  obtain ⟨w, hwD, hzw⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet z hz_nD
  have hw_supp : w ∈ Subtype.val '' Q.supp := by
    rw [hsupp]
    rw [boxProd_adj] at hzw
    rcases hzw with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
    · refine ⟨Finset.mem_coe.mpr (adj_mem_Icc_of_two_boundary hb₁_eq hbnd hw1),
        Finset.mem_coe.mpr ?_⟩
      rw [← hw2, Finset.mem_Icc, Fin.le_def, Fin.le_def]
      rw [Fin.card_Icc] at hb3
      dsimp [z]
      omega
    · refine ⟨Finset.mem_coe.mpr ?_,
        Finset.mem_coe.mpr (adj_mem_Icc_of_three_le hb3 ha₂b₂ hw2)⟩
      rw [← hw1]
      dsimp [z]
      split_ifs
      · exact Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩
      · exact Finset.mem_Icc.mpr ⟨ha₁b₁, le_rfl⟩
  obtain ⟨qw, _, hqw⟩ := hw_supp
  exact qw.2 (hqw.symm ▸ hwD)

private lemma mate_case_row_le_two {m n : ℕ} (hn : 3 ≤ n)
    {D : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    {Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent}
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsupp : Subtype.val '' Q.supp =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)))
    (ha_ne1 : (Finset.Icc a₁ b₁).card ≠ 1)
    (ha_not_int : ¬ ((Finset.Icc a₁ b₁).card = 2 ∧ 0 < a₁.1 ∧ b₁.1 + 1 < m))
    (hb_le : (Finset.Icc a₂ b₂).card ≤ 2) :
    ∃ mateQ : Fin m × Fin n → Fin m × Fin n,
      (∀ y ∈ Subtype.val '' Q.supp,
        mateQ y ∈ D ∧ (pathGraph m □ pathGraph n).Adj y (mateQ y)) ∧
      (∀ i : ℕ, i + 1 < m →
        Even {y : Fin m × Fin n |
          y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)}.ncard) := by
  have hS_eq : ∀ y : Fin m × Fin n,
      y ∈ Subtype.val '' Q.supp ↔ y ∈ Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂ := by
    intro y
    rw [hsupp]
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_product]
  by_cases hb1 : (Finset.Icc a₂ b₂).card = 1
  · have ha₂_eq : a₂ = b₂ := by
      rw [Fin.card_Icc] at hb1
      have := Fin.le_def.mp ha₂b₂
      exact Fin.ext (by omega)
    obtain ⟨r', hr'_ne, hr'_adj⟩ := exists_adj_fin_ne (by omega : 2 ≤ n) a₂
    have hr'_not : r' ∉ Finset.Icc a₂ b₂ := by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      subst ha₂_eq
      intro h
      exact hr'_ne (Fin.ext (by omega))
    refine ⟨fun y ↦ (y.1, r'), fun y hy ↦ ?_, fun i _ ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp ((hS_eq y).mp hy)
      have hy2_eq : y.2 = a₂ := by
        rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy2
        subst ha₂_eq
        exact Fin.ext (by omega)
      exact ⟨not_mem_Icc_of_row_adj_mem_D hsupp hy1 hy2 hr'_not (hy2_eq ▸ hr'_adj),
        boxProd_adj_right.mpr (hy2_eq ▸ hr'_adj)⟩
    · have hset_eq :
          {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (y.1, r')} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hc
        simp only [crossPred] at hc
        omega
      rw [hset_eq, Set.ncard_empty]
      simp
  · have hb_pos : 1 ≤ (Finset.Icc a₂ b₂).card :=
      Finset.card_pos.mpr ⟨a₂, Finset.mem_Icc.mpr ⟨le_rfl, ha₂b₂⟩⟩
    have hb2 : (Finset.Icc a₂ b₂).card = 2 := by omega
    have hb₂_eq : b₂.1 = a₂.1 + 1 := by
      rw [Fin.card_Icc] at hb2
      have := Fin.le_def.mp ha₂b₂
      omega
    have hopen_both : 0 < a₂.1 ∧ b₂.1 + 1 < n := by
      by_contra hnot
      have hbnd_row : a₂.1 = 0 ∨ b₂.1 + 1 = n := by
        have := b₂.2
        omega
      let r_bnd : Fin n := if a₂.1 = 0 then a₂ else b₂
      have hr_mem : r_bnd ∈ Finset.Icc a₂ b₂ := by
        dsimp [r_bnd]
        split_ifs
        · exact Finset.mem_Icc.mpr ⟨le_rfl, ha₂b₂⟩
        · exact Finset.mem_Icc.mpr ⟨ha₂b₂, le_rfl⟩
      have ha_pos : 1 ≤ (Finset.Icc a₁ b₁).card :=
        Finset.card_pos.mpr ⟨a₁, Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩⟩
      by_cases ha3 : 3 ≤ (Finset.Icc a₁ b₁).card
      · have ha₁_lt : a₁.1 + 1 < m := by
          rw [Fin.card_Icc] at ha3
          have := b₁.2
          omega
        let c_in : Fin m := ⟨a₁.1 + 1, ha₁_lt⟩
        let z : Fin m × Fin n := (c_in, r_bnd)
        have hz_supp : z ∈ Subtype.val '' Q.supp := by
          rw [hsupp]
          refine ⟨Finset.mem_coe.mpr ?_, Finset.mem_coe.mpr hr_mem⟩
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
          rw [Fin.card_Icc] at ha3
          dsimp [z, c_in]
          omega
        have hz_nD : z ∉ D := by
          obtain ⟨qz, _, hqz⟩ := hz_supp
          exact hqz ▸ qz.2
        obtain ⟨w, hwD, hzw⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet z hz_nD
        have hw_supp : w ∈ Subtype.val '' Q.supp := by
          rw [hsupp]
          rw [boxProd_adj] at hzw
          rcases hzw with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
          · exact ⟨Finset.mem_coe.mpr (adj_mem_Icc_of_three_le ha3 ha₁b₁ hw1),
              Finset.mem_coe.mpr (hw2 ▸ hr_mem)⟩
          · refine ⟨Finset.mem_coe.mpr ?_,
              Finset.mem_coe.mpr (adj_mem_Icc_of_two_boundary hb₂_eq hbnd_row hw2)⟩
            rw [← hw1, Finset.mem_Icc, Fin.le_def, Fin.le_def]
            rw [Fin.card_Icc] at ha3
            dsimp [z, c_in]
            omega
        obtain ⟨qw, _, hqw⟩ := hw_supp
        exact qw.2 (hqw.symm ▸ hwD)
      · have ha2 : (Finset.Icc a₁ b₁).card = 2 := by omega
        have hb₁_eq : b₁.1 = a₁.1 + 1 := by
          rw [Fin.card_Icc] at ha2
          have := Fin.le_def.mp ha₁b₁
          omega
        have hbnd_col : a₁.1 = 0 ∨ b₁.1 + 1 = m := by
          have := b₁.2
          omega
        let c_bnd : Fin m := if a₁.1 = 0 then a₁ else b₁
        have hc_mem : c_bnd ∈ Finset.Icc a₁ b₁ := by
          dsimp [c_bnd]
          split_ifs
          · exact Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩
          · exact Finset.mem_Icc.mpr ⟨ha₁b₁, le_rfl⟩
        let z : Fin m × Fin n := (c_bnd, r_bnd)
        have hz_supp : z ∈ Subtype.val '' Q.supp := by
          rw [hsupp]
          exact ⟨Finset.mem_coe.mpr hc_mem, Finset.mem_coe.mpr hr_mem⟩
        have hz_nD : z ∉ D := by
          obtain ⟨qz, _, hqz⟩ := hz_supp
          exact hqz ▸ qz.2
        obtain ⟨w, hwD, hzw⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet z hz_nD
        have hw_supp : w ∈ Subtype.val '' Q.supp := by
          rw [hsupp]
          rw [boxProd_adj] at hzw
          rcases hzw with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
          · exact ⟨Finset.mem_coe.mpr (adj_mem_Icc_of_two_boundary hb₁_eq hbnd_col hw1),
              Finset.mem_coe.mpr (hw2 ▸ hr_mem)⟩
          · exact ⟨Finset.mem_coe.mpr (hw1 ▸ hc_mem),
              Finset.mem_coe.mpr (adj_mem_Icc_of_two_boundary hb₂_eq hbnd_row hw2)⟩
        obtain ⟨qw, _, hqw⟩ := hw_supp
        exact qw.2 (hqw.symm ▸ hwD)
    let rL : Fin n := ⟨a₂.1 - 1, by omega⟩
    let rR : Fin n := ⟨b₂.1 + 1, hopen_both.2⟩
    have hrL_not : rL ∉ Finset.Icc a₂ b₂ := by
      rw [Finset.mem_Icc, Fin.le_def]
      dsimp [rL]
      omega
    have hrR_not : rR ∉ Finset.Icc a₂ b₂ := by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      dsimp [rR]
      omega
    have hrL_adj : (pathGraph n).Adj a₂ rL := pathGraph_adj.mpr (Or.inr (by dsimp [rL]; omega))
    have hrR_adj : (pathGraph n).Adj b₂ rR := pathGraph_adj.mpr (Or.inl rfl)
    let mateQ : Fin m × Fin n → Fin m × Fin n :=
      fun y ↦ if y.2 = a₂ then (y.1, rL) else (y.1, rR)
    refine ⟨mateQ, fun y hy ↦ ?_, fun i _ ↦ ?_⟩
    · obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp ((hS_eq y).mp hy)
      dsimp only [mateQ]
      split_ifs with hy2a
      · exact ⟨not_mem_Icc_of_row_adj_mem_D hsupp hy1 hy2 hrL_not (hy2a ▸ hrL_adj),
          boxProd_adj_right.mpr (hy2a ▸ hrL_adj)⟩
      · have hy2b : y.2 = b₂ := by
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy2
          exact Fin.ext (by have : y.2.1 ≠ a₂.1 := fun h ↦ hy2a (Fin.ext h); omega)
        exact ⟨not_mem_Icc_of_row_adj_mem_D hsupp hy1 hy2 hrR_not (hy2b ▸ hrR_adj),
          boxProd_adj_right.mpr (hy2b ▸ hrR_adj)⟩
    · have hset_eq :
          {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hc
        dsimp only [mateQ] at hc
        split_ifs at hc <;>
        · simp only [crossPred] at hc
          omega
      rw [hset_eq, Set.ncard_empty]
      simp

private lemma exists_mate_component {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {D : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    (Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent)
    (hQ_no_row : ¬ ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ Subtype.val '' Q.supp) :
    ∃ mateQ : Fin m × Fin n → Fin m × Fin n,
      (∀ y ∈ Subtype.val '' Q.supp,
        mateQ y ∈ D ∧ (pathGraph m □ pathGraph n).Adj y (mateQ y)) ∧
      (∀ i : ℕ, i + 1 < m →
        Even {y : Fin m × Fin n |
          y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ y)}.ncard) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁b₁, ha₂b₂, hsupp, hmin⟩ := lemma_grid_components hD Q
  have hopen : 0 < a₂.1 ∨ b₂.1 + 1 < n := by
    by_contra hnot
    have ha₂0 : a₂.1 = 0 := by omega
    have hb₂n : b₂.1 + 1 = n := by
      have := b₂.2
      omega
    apply hQ_no_row
    intro j
    refine ⟨a₁, ?_⟩
    rw [hsupp]
    refine ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩), Finset.mem_coe.mpr ?_⟩
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
    have := j.2
    omega
  by_cases ha1 : (Finset.Icc a₁ b₁).card = 1
  · exact mate_case_col_one hm ha₁b₁ ha₂b₂ hsupp ha1 hopen
  · by_cases ha_int : (Finset.Icc a₁ b₁).card = 2 ∧ 0 < a₁.1 ∧ b₁.1 + 1 < m
    · exact mate_case_col_two_interior ha₁b₁ ha₂b₂ hsupp ha_int.1 ha_int.2.1 ha_int.2.2 hopen
    · have hb_le : (Finset.Icc a₂ b₂).card ≤ 2 :=
        card_row_le_two_of_col_ge_two_boundary hD ha₁b₁ ha₂b₂ hsupp hmin ha1 ha_int
      exact mate_case_row_le_two hn hD ha₁b₁ ha₂b₂ hsupp ha1 ha_int hb_le

end ComponentCases

/-! ### 3. Global Matching Assembly -/

section GridMatching

private lemma matching_of_global_mate {m n : ℕ}
    {D : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    (mate : Fin m × Fin n → Fin m × Fin n)
    (hmate : ∀ y ∉ D, mate y ∈ D ∧ (pathGraph m □ pathGraph n).Adj y (mate y))
    (heven : ∀ i : ℕ, i + 1 < m →
      Even {y : Fin m × Fin n | y ∉ D ∧ crossPred i y (mate y)}.ncard) :
    ∃ M : (pathGraph m □ pathGraph n).Subgraph,
      M.IsMatching ∧
      Dᶜ ⊆ M.verts ∧
      (∀ ⦃u v : Fin m × Fin n⦄, M.Adj u v → (u ∈ D ∧ v ∉ D) ∨ (u ∉ D ∧ v ∈ D)) ∧
      (∀ (i : ℕ), i + 1 < m →
        Even ({e ∈ M.edgeSet |
          ∃ u v : Fin m × Fin n, u.1.1 = i ∧ v.1.1 = i + 1 ∧ e = s(u, v)}).ncard) := by
  have hmate_inj : Set.InjOn mate Dᶜ := by
    intro y₁ hy₁ y₂ hy₂ heq
    exact not_two_nonMem_neighbors_set hD (hmate y₁ hy₁).1 hy₁ hy₂
      (hmate y₁ hy₁).2.symm (heq ▸ (hmate y₂ hy₂).2.symm)
  let M : (pathGraph m □ pathGraph n).Subgraph :=
    { verts := Dᶜ ∪ mate '' Dᶜ
      Adj := fun u v ↦ (u ∉ D ∧ mate u = v) ∨ (v ∉ D ∧ mate v = u)
      adj_sub := by
        rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
        · exact (hmate u hu).2
        · exact (hmate v hv).2.symm
      edge_vert := by
        rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨v, hv, rfl⟩
      symm := ⟨by
        rintro u v (h | h)
        · exact Or.inr h
        · exact Or.inl h⟩ }
  refine ⟨M, ?_, fun _ hv ↦ Or.inl hv, ?_, ?_⟩
  · intro v hv
    rcases hv with hv_nD | ⟨u, hu_nD, rfl⟩
    · refine ⟨mate v, Or.inl ⟨hv_nD, rfl⟩, ?_⟩
      rintro w (⟨_, rfl⟩ | ⟨hw_nD, hmw⟩)
      · rfl
      · exact (hv_nD (hmw ▸ (hmate w hw_nD).1)).elim
    · refine ⟨u, Or.inr ⟨hu_nD, rfl⟩, ?_⟩
      rintro w (⟨hm_nD, _⟩ | ⟨hw_nD, hmw⟩)
      · exact (hm_nD (hmate u hu_nD).1).elim
      · exact hmate_inj hw_nD hu_nD hmw
  · rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact Or.inr ⟨hu, (hmate u hu).1⟩
    · exact Or.inl ⟨(hmate v hv).1, hv⟩
  · intro i hi
    let C : Set (Fin m × Fin n) := {y : Fin m × Fin n | y ∉ D ∧ crossPred i y (mate y)}
    let f : Fin m × Fin n → Sym2 (Fin m × Fin n) := fun y ↦ s(y, mate y)
    have hE_eq :
        {e ∈ M.edgeSet | ∃ u v : Fin m × Fin n, u.1.1 = i ∧ v.1.1 = i + 1 ∧ e = s(u, v)} =
          f '' C := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image, C, f]
      constructor
      · rintro ⟨he_mem, u, v, hu1, hv1, rfl⟩
        have hadj : M.Adj u v := M.mem_edgeSet.mp he_mem
        rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact ⟨u, ⟨hu, Or.inl ⟨hu1, hv1⟩⟩, rfl⟩
        · exact ⟨v, ⟨hv, Or.inr ⟨hv1, hu1⟩⟩, Sym2.eq_swap⟩
      · rintro ⟨y, ⟨hy_nD, hcross⟩, rfl⟩
        have hadj : M.Adj y (mate y) := Or.inl ⟨hy_nD, rfl⟩
        refine ⟨M.mem_edgeSet.mpr hadj, ?_⟩
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨y, mate y, h1, h2, rfl⟩
        · exact ⟨mate y, y, h2, h1, Sym2.eq_swap⟩
    have hf_inj : Set.InjOn f C := by
      intro y₁ hy₁ y₂ hy₂ hfeq
      rcases Sym2.eq_iff.mp hfeq with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq
      · exact (hy₁.1 (heq ▸ (hmate y₂ hy₂.1).1)).elim
    rw [hE_eq, hf_inj.ncard_image]
    exact heven i hi

/-- **Lemma 9**: Let `m, n ≥ 3`, and let `D` be a `1`-limited
dominating set of `pathGraph m □ pathGraph n` such that no connected component of
`(pathGraph m □ pathGraph n).induce Dᶜ` meets all `n` rows. Then there exists a matching `M`
between `D` and `Dᶜ` that saturates `Dᶜ` and has an even number of edges joining columns `i`
and `i + 1` for every `i + 1 < m`. -/
theorem lemma_grid_matching {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {D : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    (hno_row : ∀ Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent,
      ¬ ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ Subtype.val '' Q.supp) :
    ∃ M : (pathGraph m □ pathGraph n).Subgraph,
      M.IsMatching ∧
      Dᶜ ⊆ M.verts ∧
      (∀ ⦃u v : Fin m × Fin n⦄, M.Adj u v → (u ∈ D ∧ v ∉ D) ∨ (u ∉ D ∧ v ∈ D)) ∧
      (∀ (i : ℕ), i + 1 < m →
        Even ({e ∈ M.edgeSet |
          ∃ u v : Fin m × Fin n, u.1.1 = i ∧ v.1.1 = i + 1 ∧ e = s(u, v)}).ncard) := by
  classical
  let H := (pathGraph m □ pathGraph n).induce Dᶜ
  let chooseMateQ := fun Q : H.ConnectedComponent ↦
    exists_mate_component hm hn hD Q (hno_row Q)
  let mateQ : H.ConnectedComponent → Fin m × Fin n → Fin m × Fin n :=
    fun Q ↦ (chooseMateQ Q).choose
  have hmateQ_spec : ∀ Q : H.ConnectedComponent,
      (∀ y ∈ Subtype.val '' Q.supp,
        mateQ Q y ∈ D ∧ (pathGraph m □ pathGraph n).Adj y (mateQ Q y)) ∧
      (∀ i : ℕ, i + 1 < m →
        Even {y : Fin m × Fin n |
          y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ Q y)}.ncard) :=
    fun Q ↦ (chooseMateQ Q).choose_spec
  let mate : Fin m × Fin n → Fin m × Fin n := fun y ↦
    if hy : y ∈ Dᶜ then mateQ (H.connectedComponentMk ⟨y, hy⟩) y else y
  have hmate_eq : ∀ {Q : H.ConnectedComponent} {y : Fin m × Fin n},
      y ∈ Subtype.val '' Q.supp → mate y = mateQ Q y := by
    intro Q y hy
    obtain ⟨⟨qy, hqy_nD⟩, hqy_supp, rfl⟩ := hy
    have hQ_eq : H.connectedComponentMk ⟨qy, hqy_nD⟩ = Q := by
      rw [ConnectedComponent.mem_supp_iff] at hqy_supp
      exact hqy_supp
    simp only [mate, hqy_nD, ↓reduceDIte, hQ_eq]
  refine matching_of_global_mate hD mate ?_ ?_
  · intro y hy
    have hyc : y ∈ Dᶜ := hy
    let Q := H.connectedComponentMk ⟨y, hyc⟩
    have hy_supp : y ∈ Subtype.val '' Q.supp :=
      ⟨⟨y, hyc⟩, by rw [ConnectedComponent.mem_supp_iff], rfl⟩
    rw [hmate_eq hy_supp]
    exact (hmateQ_spec Q).1 y hy_supp
  · intro i hi
    let C : Finset (Fin m × Fin n) :=
      Finset.univ.filter fun y : Fin m × Fin n ↦ y ∉ D ∧ crossPred i y (mate y)
    let F : H.ConnectedComponent → Finset (Fin m × Fin n) := fun Q ↦
      Finset.univ.filter fun y : Fin m × Fin n ↦
        y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ Q y)
    have hC_set :
        {y : Fin m × Fin n | y ∉ D ∧ crossPred i y (mate y)} = (C : Set (Fin m × Fin n)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        C]
    have hC_eq : C = (Finset.univ : Finset H.ConnectedComponent).biUnion F := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, C, F]
      constructor
      · rintro ⟨hy_nD, hcross⟩
        have hyc : y ∈ Dᶜ := hy_nD
        let Q := H.connectedComponentMk ⟨y, hyc⟩
        have hy_supp : y ∈ Subtype.val '' Q.supp :=
          ⟨⟨y, hyc⟩, by rw [ConnectedComponent.mem_supp_iff], rfl⟩
        refine ⟨Q, hy_supp, ?_⟩
        rwa [← hmate_eq hy_supp]
      · rintro ⟨Q, hy_supp, hcross⟩
        have hy_nD : y ∉ D := by
          obtain ⟨qy, _, hqy⟩ := hy_supp
          exact hqy ▸ qy.2
        refine ⟨hy_nD, ?_⟩
        rwa [hmate_eq hy_supp]
    have hdisj :
        ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint
          F := by
      intro Q₁ _ Q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      have h1 : y ∈ Subtype.val '' Q₁.supp := (Finset.mem_filter.mp hy₁).2.1
      have h2 : y ∈ Subtype.val '' Q₂.supp := (Finset.mem_filter.mp hy₂).2.1
      obtain ⟨⟨q₁, hq₁_nD⟩, hq₁_supp, rfl⟩ := h1
      obtain ⟨⟨q₂, hq₂_nD⟩, hq₂_supp, heq⟩ := h2
      have hsub : (⟨q₁, hq₁_nD⟩ : ↥Dᶜ) = ⟨q₂, hq₂_nD⟩ := Subtype.ext heq.symm
      rw [ConnectedComponent.mem_supp_iff] at hq₁_supp hq₂_supp
      exact hne (hq₁_supp.symm.trans (hsub ▸ hq₂_supp))
    rw [hC_set, Set.ncard_coe_finset, hC_eq, Finset.card_biUnion hdisj]
    refine Finset.even_sum _ fun Q _ ↦ ?_
    have hFQ :
        (F Q : Set (Fin m × Fin n)) =
          {y : Fin m × Fin n | y ∈ Subtype.val '' Q.supp ∧ crossPred i y (mateQ Q y)} := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        F]
    rw [← Set.ncard_coe_finset, hFQ]
    exact (hmateQ_spec Q).2 i hi

/- Non-vacuity witness on `P_3 □ P_3`: taking the two outer rows `D = Fin 3 × {0, 2}` leaves a
single horizontal component `Fin 3 × {1}` of `Dᶜ` that meets no row `0` or `2` and yields a
matching satisfying `lemma_grid_matching`. -/
example :
    let D : Set (Fin 3 × Fin 3) := {p : Fin 3 × Fin 3 | p.2 = 0 ∨ p.2 = 2}
    (pathGraph 3 □ pathGraph 3).IsKLimitedDominatingSet 1 D ∧
      (∀ Q : ((pathGraph 3 □ pathGraph 3).induce Dᶜ).ConnectedComponent,
        ¬ ∀ j : Fin 3, ∃ i : Fin 3, (i, j) ∈ Subtype.val '' Q.supp) ∧
      ∃ M : (pathGraph 3 □ pathGraph 3).Subgraph,
        M.IsMatching ∧
        Dᶜ ⊆ M.verts ∧
        (∀ ⦃u v : Fin 3 × Fin 3⦄, M.Adj u v → (u ∈ D ∧ v ∉ D) ∨ (u ∉ D ∧ v ∈ D)) ∧
        (∀ (i : ℕ), i + 1 < 3 →
          Even ({e ∈ M.edgeSet |
            ∃ u v : Fin 3 × Fin 3, u.1.1 = i ∧ v.1.1 = i + 1 ∧ e = s(u, v)}).ncard) := by
  classical
  let D : Set (Fin 3 × Fin 3) := {p : Fin 3 × Fin 3 | p.2 = 0 ∨ p.2 = 2}
  have hD : (pathGraph 3 □ pathGraph 3).IsKLimitedDominatingSet 1 D := by
    rw [isKLimitedDominatingSet_iff, isDominatingSet_iff]
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · fin_cases u <;> simp [D] at hu
      all_goals
        refine ⟨(_, 0), by simp [D], boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inr rfl))⟩
    · have hsub : (pathGraph 3 □ pathGraph 3).neighborSet u \ D ⊆ {(u.1, 1)} := by
        intro v hv
        rcases hv with ⟨hadj, hv_nD⟩
        have hv2 : v.2 = 1 := by
          fin_cases v <;> simp_all [D]
        rw [Set.mem_singleton_iff]
        rw [mem_neighborSet, boxProd_adj] at hadj
        rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · exfalso
          have hu2 : u.2 = 1 := h2.trans hv2
          rcases hu with hu0 | hu0 <;> simp [hu2] at hu0
        · exact Prod.ext h1.symm hv2
      exact (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton _)
  have hno_row : ∀ Q : ((pathGraph 3 □ pathGraph 3).induce Dᶜ).ConnectedComponent,
      ¬ ∀ j : Fin 3, ∃ i : Fin 3, (i, j) ∈ Subtype.val '' Q.supp := by
    intro Q hall
    obtain ⟨i, qi, _, hqi⟩ := hall 0
    have hD_mem : (i, (0 : Fin 3)) ∈ D := by simp [D]
    exact qi.2 (hqi.symm ▸ hD_mem)
  exact ⟨hD, hno_row, lemma_grid_matching (by omega) (by omega) hD hno_row⟩

end GridMatching

end Papers.arxiv_2606_22428
