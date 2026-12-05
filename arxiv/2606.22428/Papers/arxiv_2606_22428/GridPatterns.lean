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

public import Papers.arxiv_2606_22428.CartesianBounds

/-!
# Even-Order Grid Domination and Column-Weight Patterns on `P_n □ P_3`

Formalization under standard Lean axioms of the even-factor grid evaluation
$\gamma_1^{\mathrm{L}}(P_m \square P_n) = mn / 2$ and the local column-weight pattern analysis and
private full-column matching on $G_n = P_n \square P_3$.

For any subset $D$ of $G_n = P_n \square P_3$, we define the column-weight sequence
$t_i = |D \cap T_i| \in \{0, 1, 2, 3\}$, prove that all 14 consecutive patterns (`01`, `10`, `12`,
`21`, `20`, `02`, `000`, `111`, `230`, `032`, `030`, `130`, `031`, `131`) are forbidden whenever
$D$ is a `1`-limited dominating set, and construct an injective map from columns of weight `0` or
`1` into adjacent full columns of weight `3`.

## Main declarations

- **Even-order grid graphs**:
  `Papers.arxiv_2606_22428.lemma_grid_even`.
- **Column weight sequence on $G_n = P_n \square P_3$**:
  `Papers.arxiv_2606_22428.columnWeight`,
  `Papers.arxiv_2606_22428.columnWeight_def`,
  `Papers.arxiv_2606_22428.columnWeight_apply`,
  `Papers.arxiv_2606_22428.columnWeight_empty`,
  `Papers.arxiv_2606_22428.columnWeight_univ`,
  `Papers.arxiv_2606_22428.columnWeight_le_three`,
  `Papers.arxiv_2606_22428.sum_columnWeight_eq_card`.
- **Forbidden local patterns and private full-column matching**:
  `Papers.arxiv_2606_22428.not_adj_columnWeight_two_zero`,
  `Papers.arxiv_2606_22428.not_adj_columnWeight_one_two`,
  `Papers.arxiv_2606_22428.lemma_patterns_forbidden`,
  `Papers.arxiv_2606_22428.lemma_patterns_matching`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 4):
- Even-factor case of Theorem `\label{nxm}` (lines 948–964):
  `Papers.arxiv_2606_22428.lemma_grid_even`.
- Auxiliary column-weight pattern analysis on $P_n \square P_3$:
  `Papers.arxiv_2606_22428.columnWeight`,
  `Papers.arxiv_2606_22428.columnWeight_le_three`,
  `Papers.arxiv_2606_22428.sum_columnWeight_eq_card`,
  `Papers.arxiv_2606_22428.lemma_patterns_forbidden`,
  `Papers.arxiv_2606_22428.lemma_patterns_matching`.
-/

public section

namespace Papers.arxiv_2606_22428

open SimpleGraph

/-! ### 1. Grids with an Even Factor -/

section EvenGrid

private lemma kLimitedDominationNumber_grid_of_even_left {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (heven : Even m) :
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = (m * n) / 2 := by
  obtain ⟨k, rfl⟩ := heven
  have hkn : k * n ≠ 0 := by nlinarith
  have hm_eq : (k + k) * n = 2 * (k * n) := by ring
  have hdiv : ((k + k) * n) / 2 = k * n := by rw [hm_eq, Nat.mul_div_cancel_left _ (by omega)]
  refine le_antisymm ?_ ?_
  · have hle := kLimitedDominationNumber_boxProd_le_left (pathGraph (k + k)) (pathGraph n) 1
    rw [kLimitedDominationNumber_pathGraph_one, Fintype.card_fin] at hle
    have hceil : ⌈((k + k : ℕ) : ℝ) / 2⌉₊ = k := by
      have hhalf : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
      rw [hhalf, Nat.ceil_natCast]
    rw [hceil] at hle
    rwa [hdiv]
  · have hlb := ceil_card_mul_le_kLimitedDominationNumber_boxProd (pathGraph (k + k))
      (pathGraph n) 1
    rw [Fintype.card_fin, Fintype.card_fin] at hlb
    push_cast at hlb
    have hceil : ⌈(((k : ℝ) + (k : ℝ)) * (n : ℝ)) / (1 + 1)⌉₊ = k * n := by
      refine (Nat.ceil_eq_iff hkn).mpr ⟨?_, ?_⟩
      · have hpos : 1 ≤ k * n := Nat.pos_of_ne_zero hkn
        rw [Nat.cast_sub hpos]
        push_cast
        linarith
      · push_cast
        linarith
    rwa [hdiv, ← hceil]

/-- For integers `m, n ≥ 1` where at least one of `m` or `n` is even, the `1`-limited domination
number of the grid graph `pathGraph m □ pathGraph n` equals `(m * n) / 2`. -/
theorem lemma_grid_even {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (heven : Even m ∨ Even n) :
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = (m * n) / 2 := by
  rcases heven with hme | hne
  · exact kLimitedDominationNumber_grid_of_even_left hm hn hme
  · rw [(boxProdComm (pathGraph m) (pathGraph n)).kLimitedDominationNumber_eq 1, mul_comm m n]
    exact kLimitedDominationNumber_grid_of_even_left hn hm hne

end EvenGrid

/-! ### 2. Column Weight Sequence on `P_n □ P_3` -/

section ColumnWeight

/-- For a vertex subset `D` of the `n × 3` grid `pathGraph n □ pathGraph 3` and a column index
`i : Fin n`, `columnWeight n D i` is the number $t_i = |D \cap T_i| \in \{0, 1, 2, 3\}$ of
vertices of `D` lying in the `i`-th column $T_i = \{i\} \times \mathrm{Fin}\, 3$. -/
def columnWeight (n : ℕ) (D : Finset (Fin n × Fin 3)) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter fun j ↦ (i, j) ∈ D).card

/-- Unapplied definitional equation for `columnWeight`. -/
theorem columnWeight_def :
    columnWeight = fun (n : ℕ) (D : Finset (Fin n × Fin 3)) (i : Fin n) ↦
      ((Finset.univ : Finset (Fin 3)).filter fun j ↦ (i, j) ∈ D).card := by
  rfl

/-- Evaluation of `columnWeight n D i` as the cardinality of row indices `j : Fin 3` with
`(i, j) ∈ D`. -/
@[grind =]
theorem columnWeight_apply (n : ℕ) (D : Finset (Fin n × Fin 3)) (i : Fin n) :
    columnWeight n D i = ((Finset.univ : Finset (Fin 3)).filter fun j ↦ (i, j) ∈ D).card := by
  rfl

/-- Every column has weight `0` with respect to the empty vertex set. -/
@[simp, grind =]
theorem columnWeight_empty (n : ℕ) (i : Fin n) :
    columnWeight n ∅ i = 0 := by
  simp [columnWeight_apply]

/-- Every column has weight `3` with respect to the full vertex set `Finset.univ`. -/
@[simp, grind =]
theorem columnWeight_univ (n : ℕ) (i : Fin n) :
    columnWeight n Finset.univ i = 3 := by
  simp [columnWeight_apply]

private lemma univ_fin_three : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
  ext j
  fin_cases j <;> simp

private lemma columnWeight_eq_ite_add (n : ℕ) (D : Finset (Fin n × Fin 3)) (i : Fin n) :
    columnWeight n D i =
      (if (i, 0) ∈ D then 1 else 0) +
      (if (i, 1) ∈ D then 1 else 0) +
      (if (i, 2) ∈ D then 1 else 0) := by
  rw [columnWeight_apply, Finset.card_filter, univ_fin_three]
  have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]

/-- Every column of `pathGraph n □ pathGraph 3` contains at most `3` vertices of `D`. -/
theorem columnWeight_le_three (n : ℕ) (D : Finset (Fin n × Fin 3)) (i : Fin n) :
    columnWeight n D i ≤ 3 :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The sum of the column weights across all `n` columns equals the cardinality of `D`. -/
theorem sum_columnWeight_eq_card (n : ℕ) (D : Finset (Fin n × Fin 3)) :
    ∑ i : Fin n, columnWeight n D i = D.card := by
  let fiber : Fin n → Finset (Fin n × Fin 3) := fun i ↦
    ((Finset.univ : Finset (Fin 3)).filter fun j ↦ (i, j) ∈ D).map
      ⟨Prod.mk i, Prod.mk_right_injective i⟩
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fiber := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨j₂, _, heq⟩ := Finset.mem_map.mp hp₂
    exact (congrArg Prod.fst heq).symm
  have hbiUnion : (Finset.univ : Finset (Fin n)).biUnion fiber = D := by
    ext ⟨i, j⟩
    simp [fiber]
  calc
    ∑ i : Fin n, columnWeight n D i = ∑ i : Fin n, (fiber i).card :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.card_map _).symm
    _ = ((Finset.univ : Finset (Fin n)).biUnion fiber).card :=
      (Finset.card_biUnion hdisj).symm
    _ = D.card := congrArg Finset.card hbiUnion

end ColumnWeight

/-! ### 3. Forbidden Column-Weight Patterns and Private Full-Column Matching -/

section Patterns

private lemma not_two_nonMem_neighbors {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {x y₁ y₂ : Fin n × Fin 3} (hx : x ∈ D) (hy₁ : y₁ ∉ D) (hy₂ : y₂ ∉ D)
    (hadj₁ : (pathGraph n □ pathGraph 3).Adj x y₁)
    (hadj₂ : (pathGraph n □ pathGraph 3).Adj x y₂) : y₁ = y₂ := by
  have hlim :
      ((pathGraph n □ pathGraph 3).neighborSet x \ (D : Set (Fin n × Fin 3))).encard ≤ 1 := by
    simpa using ((isKLimitedDominatingSet_iff _ 1 _).mp hD).2 x hx
  exact Set.encard_le_one_iff.mp hlim y₁ y₂
    ⟨hadj₁, fun h ↦ hy₁ (Finset.mem_coe.mp h)⟩
    ⟨hadj₂, fun h ↦ hy₂ (Finset.mem_coe.mp h)⟩

private lemma mem_horiz_of_mem_of_vert_notMem {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {i k : Fin n} (hik : (pathGraph n).Adj i k) {j j' : Fin 3} (hjj' : (pathGraph 3).Adj j j')
    (hij : (i, j) ∈ D) (hij' : (i, j') ∉ D) : (k, j) ∈ D := by
  by_contra hkj
  have heq := not_two_nonMem_neighbors hD hij hij' hkj
    (boxProd_adj_right.mpr hjj') (boxProd_adj_left.mpr hik)
  have hik_eq : i = k := congrArg Prod.fst heq
  exact (pathGraph n).loopless.irrefl i (hik_eq ▸ hik)

private lemma notMem_of_columnWeight_eq_zero {n : ℕ} {D : Finset (Fin n × Fin 3)} {i : Fin n}
    (h : columnWeight n D i = 0) (j : Fin 3) : (i, j) ∉ D := by
  intro hmem
  have hemp : ((Finset.univ : Finset (Fin 3)).filter fun r ↦ (i, r) ∈ D) = ∅ :=
    Finset.card_eq_zero.mp h
  have hj : j ∈ (∅ : Finset (Fin 3)) :=
    hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
  exact Finset.notMem_empty j hj

private lemma mem_of_columnWeight_eq_three {n : ℕ} {D : Finset (Fin n × Fin 3)} {i : Fin n}
    (h : columnWeight n D i = 3) (j : Fin 3) : (i, j) ∈ D := by
  have heq : ((Finset.univ : Finset (Fin 3)).filter fun r ↦ (i, r) ∈ D) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [← h, columnWeight_apply])
  have hj : j ∈ (Finset.univ : Finset (Fin 3)).filter (fun r ↦ (i, r) ∈ D) :=
    heq.symm ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

private lemma exists_notMem_of_columnWeight_lt_three {n : ℕ} {D : Finset (Fin n × Fin 3)}
    {i : Fin n} (h : columnWeight n D i < 3) : ∃ j : Fin 3, (i, j) ∉ D := by
  by_contra hall
  push Not at hall
  have h3 : columnWeight n D i = 3 := by simp [columnWeight_apply, hall]
  omega

private lemma notMem_other_of_columnWeight_le_one {n : ℕ} {D : Finset (Fin n × Fin 3)}
    {u : Fin n} (hu : columnWeight n D u ≤ 1) {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂)
    (hmem : (u, r₁) ∈ D) : (u, r₂) ∉ D := fun hmem₂ ↦
  hne <| Finset.card_le_one.mp hu r₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hmem⟩) r₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hmem₂⟩)

private lemma center_notMem_of_columnWeight_le_one {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {i : Fin n} (hi : columnWeight n D i ≤ 1) : (i, 1) ∉ D := by
  intro h1
  have h0 : (i, 0) ∉ D := notMem_other_of_columnWeight_le_one hi (by decide) h1
  have h2 : (i, 2) ∉ D := notMem_other_of_columnWeight_le_one hi (by decide) h1
  have heq := not_two_nonMem_neighbors hD h1 h0 h2
    (boxProd_adj_right.mpr (by simp [pathGraph_adj]))
    (boxProd_adj_right.mpr (by simp [pathGraph_adj]))
  have h02 : (0 : Fin 3) = 2 := congrArg Prod.snd heq
  exact absurd h02 (by decide)

private lemma columnWeight_eq_one_cases {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {i : Fin n} (hi : columnWeight n D i = 1) :
    ((i, 0) ∈ D ∧ (i, 1) ∉ D ∧ (i, 2) ∉ D) ∨
      ((i, 0) ∉ D ∧ (i, 1) ∉ D ∧ (i, 2) ∈ D) := by
  have h1 : (i, 1) ∉ D := center_notMem_of_columnWeight_le_one hD hi.le
  rw [columnWeight_eq_ite_add] at hi
  by_cases h0 : (i, 0) ∈ D <;> by_cases h2 : (i, 2) ∈ D <;> simp_all

private lemma horiz_of_columnWeight_eq_two {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {u v : Fin n} (huv : (pathGraph n).Adj u v) (hu : columnWeight n D u = 2) :
    (v, 1) ∈ D ∨ ((v, 0) ∈ D ∧ (v, 2) ∈ D) := by
  rw [columnWeight_eq_ite_add] at hu
  by_cases h0 : (u, 0) ∈ D <;> by_cases h1 : (u, 1) ∈ D <;> by_cases h2 : (u, 2) ∈ D
  · simp only [h0, h1, h2, ↓reduceIte] at hu; omega
  · exact Or.inl (mem_horiz_of_mem_of_vert_notMem hD huv (by simp [pathGraph_adj]) h1 h2)
  · exact Or.inr ⟨mem_horiz_of_mem_of_vert_notMem hD huv (by simp [pathGraph_adj]) h0 h1,
      mem_horiz_of_mem_of_vert_notMem hD huv (by simp [pathGraph_adj]) h2 h1⟩
  · simp only [h0, h1, h2, ↓reduceIte] at hu; omega
  · exact Or.inl (mem_horiz_of_mem_of_vert_notMem hD huv (by simp [pathGraph_adj]) h1 h0)
  · simp only [h0, h1, h2, ↓reduceIte] at hu; omega
  · simp only [h0, h1, h2, ↓reduceIte] at hu; omega
  · simp only [h0, h1, h2, ↓reduceIte] at hu; omega

private lemma not_adj_columnWeight_one_zero {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {u v : Fin n} (huv : (pathGraph n).Adj u v)
    (hu : columnWeight n D u = 1) (hv : columnWeight n D v = 0) : False := by
  rcases columnWeight_eq_one_cases hD hu with ⟨h0, h1, _⟩ | ⟨_, h1, h2⟩
  · exact notMem_of_columnWeight_eq_zero hv 0
      (mem_horiz_of_mem_of_vert_notMem hD huv (by simp [pathGraph_adj]) h0 h1)
  · exact notMem_of_columnWeight_eq_zero hv 2
      (mem_horiz_of_mem_of_vert_notMem hD huv (by simp [pathGraph_adj]) h2 h1)

/-- For any `1`-limited dominating set `D` of `pathGraph n □ pathGraph 3`, adjacent columns `u`
and `v` cannot have column weights `2` and `0`. -/
theorem not_adj_columnWeight_two_zero {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {u v : Fin n} (huv : (pathGraph n).Adj u v)
    (hu : columnWeight n D u = 2) (hv : columnWeight n D v = 0) : False := by
  rcases horiz_of_columnWeight_eq_two hD huv hu with hv1 | ⟨hv0, _⟩
  · exact notMem_of_columnWeight_eq_zero hv 1 hv1
  · exact notMem_of_columnWeight_eq_zero hv 0 hv0

/-- For any `1`-limited dominating set `D` of `pathGraph n □ pathGraph 3`, adjacent columns `u`
and `v` cannot have column weights `1` and `2`. -/
theorem not_adj_columnWeight_one_two {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {u v : Fin n} (huv : (pathGraph n).Adj u v)
    (hu : columnWeight n D u = 1) (hv : columnWeight n D v = 2) : False := by
  rcases horiz_of_columnWeight_eq_two hD huv.symm hv with hu1 | ⟨hu0, hu2⟩
  · exact center_notMem_of_columnWeight_le_one hD hu.le hu1
  · rcases columnWeight_eq_one_cases hD hu with ⟨_, _, hnu2⟩ | ⟨hnu0, _, _⟩
    · exact hnu2 hu2
    · exact hnu0 hu0

private lemma not_lt_three_three_zero {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {u v w : Fin n} (huv : (pathGraph n).Adj v u) (hvw : (pathGraph n).Adj v w) (hne : u ≠ w)
    (hu : columnWeight n D u < 3) (hv : columnWeight n D v = 3)
    (hw : columnWeight n D w = 0) : False := by
  obtain ⟨j, huj⟩ := exists_notMem_of_columnWeight_lt_three hu
  have heq := not_two_nonMem_neighbors hD (mem_of_columnWeight_eq_three hv j)
    huj (notMem_of_columnWeight_eq_zero hw j)
    (boxProd_adj_left.mpr huv) (boxProd_adj_left.mpr hvw)
  exact hne (congrArg Prod.fst heq)

private lemma not_le_one_three_le_one {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {u v w : Fin n} (huv : (pathGraph n).Adj v u) (hvw : (pathGraph n).Adj v w) (hne : u ≠ w)
    (hu : columnWeight n D u ≤ 1) (hv : columnWeight n D v = 3)
    (hw : columnWeight n D w ≤ 1) : False := by
  have heq := not_two_nonMem_neighbors hD (mem_of_columnWeight_eq_three hv 1)
    (center_notMem_of_columnWeight_le_one hD hu) (center_notMem_of_columnWeight_le_one hD hw)
    (boxProd_adj_left.mpr huv) (boxProd_adj_left.mpr hvw)
  exact hne (congrArg Prod.fst heq)

private lemma exists_adj_mem_of_notMem {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {x : Fin n × Fin 3} (hx : x ∉ D) :
    ∃ y ∈ D, (pathGraph n □ pathGraph 3).Adj x y := by
  have hdom := (isDominatingSet_iff _ _).mp hD.isDominatingSet
  obtain ⟨y, hy, hadj⟩ := hdom x hx
  exact ⟨y, Finset.mem_coe.mp hy, hadj⟩

private lemma not_three_consecutive_zero {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {i : ℕ} (hi : i + 2 < n)
    (h0 : columnWeight n D ⟨i, by omega⟩ = 0)
    (h1 : columnWeight n D ⟨i + 1, by omega⟩ = 0)
    (h2 : columnWeight n D ⟨i + 2, hi⟩ = 0) : False := by
  obtain ⟨⟨y, r⟩, hyD, hadj⟩ := exists_adj_mem_of_notMem hD (notMem_of_columnWeight_eq_zero h1 0)
  rcases boxProd_adj.mp hadj with ⟨hvy, _⟩ | ⟨_, hveq⟩
  · dsimp only at hvy
    rcases pathGraph_adj.mp hvy with hstep | hstep
    · have hy2 : y = ⟨i + 2, hi⟩ := Fin.ext (by dsimp at hstep ⊢; omega)
      exact notMem_of_columnWeight_eq_zero h2 r (hy2 ▸ hyD)
    · have hy0 : y = ⟨i, by omega⟩ := Fin.ext (by dsimp at hstep ⊢; omega)
      exact notMem_of_columnWeight_eq_zero h0 r (hy0 ▸ hyD)
  · have hyeq : (⟨i + 1, by omega⟩ : Fin n) = y := hveq
    exact notMem_of_columnWeight_eq_zero h1 r (hyeq ▸ hyD)

private lemma not_endpoint_undominated_of_neighbors {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {v : Fin n} {r_in r_out : Fin 3} (hr_adj : ¬ (pathGraph 3).Adj r_out r_in)
    (hne_r : r_out ≠ r_in) (hv_out : (v, r_out) ∉ D) (hv_mid : (v, 1) ∉ D)
    (hhoriz : ∀ y : Fin n, (pathGraph n).Adj v y → (y, r_out) ∉ D) : False := by
  obtain ⟨⟨y, s⟩, hyD, hadj⟩ := exists_adj_mem_of_notMem hD hv_out
  rcases boxProd_adj.mp hadj with ⟨hvy, hrs⟩ | ⟨hrs, hvy⟩
  · dsimp only at hvy hrs
    exact hhoriz y hvy (hrs ▸ hyD)
  · dsimp only at hrs hvy
    have hs1 : s = 1 := by
      fin_cases r_out <;> fin_cases r_in <;> fin_cases s <;> simp_all [pathGraph_adj]
    exact hv_mid (hvy ▸ hs1 ▸ hyD)

private lemma not_three_consecutive_one {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {i : ℕ} (hi : i + 2 < n)
    (h0 : columnWeight n D ⟨i, by omega⟩ = 1)
    (h1 : columnWeight n D ⟨i + 1, by omega⟩ = 1)
    (h2 : columnWeight n D ⟨i + 2, hi⟩ = 1) : False := by
  let u : Fin n := ⟨i, by omega⟩
  let v : Fin n := ⟨i + 1, by omega⟩
  let w : Fin n := ⟨i + 2, hi⟩
  have hvu : (pathGraph n).Adj v u := pathGraph_adj.mpr (Or.inr rfl)
  have hvw : (pathGraph n).Adj v w := pathGraph_adj.mpr (Or.inl rfl)
  have hhoriz : ∀ y : Fin n, (pathGraph n).Adj v y → y = u ∨ y = w := by
    intro y hvy
    rcases pathGraph_adj.mp hvy with hs | hs
    · exact Or.inr (Fin.ext (by dsimp [v, w] at hs ⊢; omega))
    · exact Or.inl (Fin.ext (by dsimp [u, v] at hs ⊢; omega))
  rcases columnWeight_eq_one_cases hD h1 with ⟨hv0, hv1, hv2⟩ | ⟨hv0, hv1, hv2⟩
  · have hu0 : (u, 0) ∈ D :=
      mem_horiz_of_mem_of_vert_notMem hD hvu (by simp [pathGraph_adj]) hv0 hv1
    have hw0 : (w, 0) ∈ D :=
      mem_horiz_of_mem_of_vert_notMem hD hvw (by simp [pathGraph_adj]) hv0 hv1
    refine not_endpoint_undominated_of_neighbors hD (r_in := 0) (r_out := 2)
      (by simp [pathGraph_adj]) (by decide) hv2 hv1 fun y hvy ↦ ?_
    rcases hhoriz y hvy with rfl | rfl
    · exact notMem_other_of_columnWeight_le_one h0.le (by decide) hu0
    · exact notMem_other_of_columnWeight_le_one h2.le (by decide) hw0
  · have hu2 : (u, 2) ∈ D :=
      mem_horiz_of_mem_of_vert_notMem hD hvu (by simp [pathGraph_adj]) hv2 hv1
    have hw2 : (w, 2) ∈ D :=
      mem_horiz_of_mem_of_vert_notMem hD hvw (by simp [pathGraph_adj]) hv2 hv1
    refine not_endpoint_undominated_of_neighbors hD (r_in := 2) (r_out := 0)
      (by simp [pathGraph_adj]) (by decide) hv0 hv1 fun y hvy ↦ ?_
    rcases hhoriz y hvy with rfl | rfl
    · exact notMem_other_of_columnWeight_le_one h0.le (by decide) hu2
    · exact notMem_other_of_columnWeight_le_one h2.le (by decide) hw2

/-- For every `1`-limited dominating set `D` of `pathGraph n □ pathGraph 3`, none of the 14
forbidden consecutive patterns (`01`, `10`, `12`, `21`, `20`, `02`, `000`, `111`, `230`, `032`,
`030`, `130`, `031`, `131`) occurs in the column-weight sequence `columnWeight n D`. -/
theorem lemma_patterns_forbidden {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3))) :
    (∀ i j : Fin n, i.1 + 1 = j.1 →
      ¬ (columnWeight n D i = 0 ∧ columnWeight n D j = 1) ∧
      ¬ (columnWeight n D i = 1 ∧ columnWeight n D j = 0) ∧
      ¬ (columnWeight n D i = 1 ∧ columnWeight n D j = 2) ∧
      ¬ (columnWeight n D i = 2 ∧ columnWeight n D j = 1) ∧
      ¬ (columnWeight n D i = 2 ∧ columnWeight n D j = 0) ∧
      ¬ (columnWeight n D i = 0 ∧ columnWeight n D j = 2)) ∧
    (∀ (i : ℕ) (hi : i + 2 < n),
      let i₀ : Fin n := ⟨i, by omega⟩
      let i₁ : Fin n := ⟨i + 1, by omega⟩
      let i₂ : Fin n := ⟨i + 2, hi⟩
      ¬ (columnWeight n D i₀ = 0 ∧ columnWeight n D i₁ = 0 ∧ columnWeight n D i₂ = 0) ∧
      ¬ (columnWeight n D i₀ = 1 ∧ columnWeight n D i₁ = 1 ∧ columnWeight n D i₂ = 1) ∧
      ¬ (columnWeight n D i₀ = 2 ∧ columnWeight n D i₁ = 3 ∧ columnWeight n D i₂ = 0) ∧
      ¬ (columnWeight n D i₀ = 0 ∧ columnWeight n D i₁ = 3 ∧ columnWeight n D i₂ = 2) ∧
      ¬ (columnWeight n D i₀ = 0 ∧ columnWeight n D i₁ = 3 ∧ columnWeight n D i₂ = 0) ∧
      ¬ (columnWeight n D i₀ = 1 ∧ columnWeight n D i₁ = 3 ∧ columnWeight n D i₂ = 0) ∧
      ¬ (columnWeight n D i₀ = 0 ∧ columnWeight n D i₁ = 3 ∧ columnWeight n D i₂ = 1) ∧
      ¬ (columnWeight n D i₀ = 1 ∧ columnWeight n D i₁ = 3 ∧ columnWeight n D i₂ = 1)) := by
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · have hadj : (pathGraph n).Adj i j := pathGraph_adj.mpr (Or.inl hij)
    exact ⟨fun ⟨h0, h1⟩ ↦ not_adj_columnWeight_one_zero hD hadj.symm h1 h0,
      fun ⟨h1, h0⟩ ↦ not_adj_columnWeight_one_zero hD hadj h1 h0,
      fun ⟨h1, h2⟩ ↦ not_adj_columnWeight_one_two hD hadj h1 h2,
      fun ⟨h2, h1⟩ ↦ not_adj_columnWeight_one_two hD hadj.symm h1 h2,
      fun ⟨h2, h0⟩ ↦ not_adj_columnWeight_two_zero hD hadj h2 h0,
      fun ⟨h0, h2⟩ ↦ not_adj_columnWeight_two_zero hD hadj.symm h2 h0⟩
  · dsimp only
    have h10 : (pathGraph n).Adj ⟨i + 1, by omega⟩ ⟨i, by omega⟩ := pathGraph_adj.mpr (Or.inr rfl)
    have h12 : (pathGraph n).Adj ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ := pathGraph_adj.mpr (Or.inl rfl)
    have hne02 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 2, hi⟩ := fun h ↦ by
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    exact ⟨fun ⟨a, b, c⟩ ↦ not_three_consecutive_zero hD hi a b c,
      fun ⟨a, b, c⟩ ↦ not_three_consecutive_one hD hi a b c,
      fun ⟨a, b, c⟩ ↦ not_lt_three_three_zero hD h10 h12 hne02 (by rw [a]; decide) b c,
      fun ⟨a, b, c⟩ ↦ not_lt_three_three_zero hD h12 h10 hne02.symm (by rw [c]; decide) b a,
      fun ⟨a, b, c⟩ ↦ not_le_one_three_le_one hD h10 h12 hne02
        (by simp [a]) b (by simp [c]),
      fun ⟨a, b, c⟩ ↦ not_le_one_three_le_one hD h10 h12 hne02
        a.le b (by simp [c]),
      fun ⟨a, b, c⟩ ↦ not_le_one_three_le_one hD h10 h12 hne02
        (by simp [a]) b c.le,
      fun ⟨a, b, c⟩ ↦ not_le_one_three_le_one hD h10 h12 hne02
        a.le b c.le⟩

private lemma columnWeight_eq_three_of_unique_neighbor {n : ℕ} {D : Finset (Fin n × Fin 3)}
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3)))
    {i j : Fin n} (huniq : ∀ y : Fin n, (pathGraph n).Adj i y ↔ y = j)
    (hi : columnWeight n D i = 0 ∨ columnWeight n D i = 1) :
    columnWeight n D j = 3 := by
  have hadj : (pathGraph n).Adj i j := (huniq j).mpr rfl
  have hle : columnWeight n D j ≤ 3 := columnWeight_le_three n D j
  rcases hi with hi0 | hi1
  · have hj1 : columnWeight n D j ≠ 1 := fun h ↦ not_adj_columnWeight_one_zero hD hadj.symm h hi0
    have hj2 : columnWeight n D j ≠ 2 := fun h ↦ not_adj_columnWeight_two_zero hD hadj.symm h hi0
    have hj0 : columnWeight n D j ≠ 0 := by
      intro hj0
      obtain ⟨⟨y, r⟩, hyD, hadj_grid⟩ :=
        exists_adj_mem_of_notMem hD (notMem_of_columnWeight_eq_zero hi0 0)
      rcases boxProd_adj.mp hadj_grid with ⟨hiy, _⟩ | ⟨_, hiyeq⟩
      · exact notMem_of_columnWeight_eq_zero hj0 r (((huniq y).mp hiy) ▸ hyD)
      · have hiy_eq : i = y := hiyeq
        exact notMem_of_columnWeight_eq_zero hi0 r (hiy_eq ▸ hyD)
    omega
  · have hj0 : columnWeight n D j ≠ 0 := fun h ↦ not_adj_columnWeight_one_zero hD hadj hi1 h
    have hj2 : columnWeight n D j ≠ 2 := fun h ↦ not_adj_columnWeight_one_two hD hadj hi1 h
    have hj1 : columnWeight n D j ≠ 1 := by
      intro hj1
      rcases columnWeight_eq_one_cases hD hi1 with ⟨hi0', hi1', hi2'⟩ | ⟨hi0', hi1', hi2'⟩
      · have hj0' : (j, 0) ∈ D :=
          mem_horiz_of_mem_of_vert_notMem hD hadj (by simp [pathGraph_adj]) hi0' hi1'
        exact not_endpoint_undominated_of_neighbors hD (r_in := 0) (r_out := 2)
          (by simp [pathGraph_adj]) (by decide) hi2' hi1' fun y hiy ↦
          ((huniq y).mp hiy) ▸ notMem_other_of_columnWeight_le_one hj1.le (by decide) hj0'
      · have hj2' : (j, 2) ∈ D :=
          mem_horiz_of_mem_of_vert_notMem hD hadj (by simp [pathGraph_adj]) hi2' hi1'
        exact not_endpoint_undominated_of_neighbors hD (r_in := 2) (r_out := 0)
          (by simp [pathGraph_adj]) (by decide) hi0' hi1' fun y hiy ↦
          ((huniq y).mp hiy) ▸ notMem_other_of_columnWeight_le_one hj1.le (by decide) hj2'
    omega

/-- For `n ≥ 3` and any `1`-limited dominating set `D` of `pathGraph n □ pathGraph 3`, let `S` be
the set of column indices of weight `0` or `1`. Every column in `S` is adjacent to a full column of
weight `3`, and moreover there is a map `p : Fin n → Fin n` injective on `S` sending each `i ∈ S`
to an adjacent full column of weight `3`. -/
theorem lemma_patterns_matching {n : ℕ} {D : Finset (Fin n × Fin 3)} (hn : 3 ≤ n)
    (hD : (pathGraph n □ pathGraph 3).IsKLimitedDominatingSet 1 (D : Set (Fin n × Fin 3))) :
    let S : Finset (Fin n) :=
      Finset.univ.filter fun i ↦ columnWeight n D i = 0 ∨ columnWeight n D i = 1
    (∀ i ∈ S, ∃ j : Fin n, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧ columnWeight n D j = 3) ∧
      (∃ p : Fin n → Fin n, Set.InjOn p (S : Set (Fin n)) ∧
        ∀ i ∈ S, (i.1 + 1 = (p i).1 ∨ (p i).1 + 1 = i.1) ∧ columnWeight n D (p i) = 3) := by
  classical
  dsimp only
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ columnWeight n D i = 0 ∨ columnWeight n D i = 1
  have hex : ∀ i ∈ S, ∃ j : Fin n, (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧ columnWeight n D j = 3 := by
    intro i hiS
    have hi : columnWeight n D i = 0 ∨ columnWeight n D i = 1 := (Finset.mem_filter.mp hiS).2
    by_cases hi0 : i.1 = 0
    · let j : Fin n := ⟨1, by omega⟩
      refine ⟨j, Or.inl (by dsimp [j]; omega), columnWeight_eq_three_of_unique_neighbor hD ?_ hi⟩
      intro y
      rw [pathGraph_adj]
      exact ⟨fun h ↦ Fin.ext (by dsimp [j]; omega), fun h ↦ by subst h; left; dsimp [j]; omega⟩
    · by_cases hin : i.1 + 1 = n
      · let j : Fin n := ⟨n - 2, by omega⟩
        refine ⟨j, Or.inr (by dsimp [j]; omega), columnWeight_eq_three_of_unique_neighbor hD ?_ hi⟩
        intro y
        have hy := y.2
        rw [pathGraph_adj]
        exact ⟨fun h ↦ Fin.ext (by dsimp [j]; omega), fun h ↦ by subst h; right; dsimp [j]; omega⟩
      · have hlt : (i.1 - 1) + 2 < n := by have := i.2; omega
        have hui : (pathGraph n).Adj ⟨i.1 - 1, by omega⟩ i :=
          pathGraph_adj.mpr (Or.inl (by dsimp; omega))
        have hiw : (pathGraph n).Adj i ⟨(i.1 - 1) + 2, hlt⟩ :=
          pathGraph_adj.mpr (Or.inl (by dsimp; omega))
        have hiu_eq : (⟨(i.1 - 1) + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        by_cases hu3 : columnWeight n D ⟨i.1 - 1, by omega⟩ = 3
        · exact ⟨⟨i.1 - 1, by omega⟩, Or.inr (by dsimp; omega), hu3⟩
        · refine ⟨⟨(i.1 - 1) + 2, hlt⟩, Or.inl (by dsimp; omega), ?_⟩
          have hule := columnWeight_le_three n D ⟨i.1 - 1, by omega⟩
          have hwle := columnWeight_le_three n D ⟨(i.1 - 1) + 2, hlt⟩
          by_contra hw3
          rcases hi with hiz | hio
          · have hu1 : columnWeight n D ⟨i.1 - 1, by omega⟩ ≠ 1 :=
              fun h ↦ not_adj_columnWeight_one_zero hD hui h hiz
            have hu2 : columnWeight n D ⟨i.1 - 1, by omega⟩ ≠ 2 :=
              fun h ↦ not_adj_columnWeight_two_zero hD hui h hiz
            have hw1 : columnWeight n D ⟨(i.1 - 1) + 2, hlt⟩ ≠ 1 :=
              fun h ↦ not_adj_columnWeight_one_zero hD hiw.symm h hiz
            have hw2 : columnWeight n D ⟨(i.1 - 1) + 2, hlt⟩ ≠ 2 :=
              fun h ↦ not_adj_columnWeight_two_zero hD hiw.symm h hiz
            exact not_three_consecutive_zero hD hlt (by omega)
              ((congrArg (columnWeight n D) hiu_eq).trans hiz) (by omega)
          · have hu0 : columnWeight n D ⟨i.1 - 1, by omega⟩ ≠ 0 :=
              fun h ↦ not_adj_columnWeight_one_zero hD hui.symm hio h
            have hu2 : columnWeight n D ⟨i.1 - 1, by omega⟩ ≠ 2 :=
              fun h ↦ not_adj_columnWeight_one_two hD hui.symm hio h
            have hw0 : columnWeight n D ⟨(i.1 - 1) + 2, hlt⟩ ≠ 0 :=
              fun h ↦ not_adj_columnWeight_one_zero hD hiw hio h
            have hw2 : columnWeight n D ⟨(i.1 - 1) + 2, hlt⟩ ≠ 2 :=
              fun h ↦ not_adj_columnWeight_one_two hD hiw hio h
            exact not_three_consecutive_one hD hlt (by omega)
              ((congrArg (columnWeight n D) hiu_eq).trans hio) (by omega)
  refine ⟨hex, ?_⟩
  let p : Fin n → Fin n := fun i ↦ if hi : i ∈ S then Classical.choose (hex i hi) else i
  have hp_spec : ∀ i ∈ S,
      (i.1 + 1 = (p i).1 ∨ (p i).1 + 1 = i.1) ∧ columnWeight n D (p i) = 3 := by
    intro i hi
    simpa only [p, hi, ↓reduceDIte] using Classical.choose_spec (hex i hi)
  refine ⟨p, ?_, hp_spec⟩
  intro i₁ hi₁ i₂ hi₂ heq
  by_contra hne
  have hi₁S : i₁ ∈ S := Finset.mem_coe.mp hi₁
  have hi₂S : i₂ ∈ S := Finset.mem_coe.mp hi₂
  obtain ⟨hadj₁, h3⟩ := hp_spec i₁ hi₁S
  obtain ⟨hadj₂, _⟩ := hp_spec i₂ hi₂S
  have hle₁ : columnWeight n D i₁ ≤ 1 := by
    rcases (Finset.mem_filter.mp hi₁S).2 with h | h <;> omega
  have hle₂ : columnWeight n D i₂ ≤ 1 := by
    rcases (Finset.mem_filter.mp hi₂S).2 with h | h <;> omega
  exact not_le_one_three_le_one hD
    (pathGraph_adj.mpr hadj₁.symm)
    (heq ▸ pathGraph_adj.mpr hadj₂.symm)
    hne hle₁ h3 hle₂

end Patterns

end Papers.arxiv_2606_22428
