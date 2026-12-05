module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "On facet gaps of
   order and chain polytopes", arXiv:2608.19989 (v1), https://arxiv.org/abs/2608.19989v1.
   Original paper copyright (c) 2026 Ghislain Fourier, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19989.FacetGap

/-!
# Product Grid Facet Gaps and the $4 \times 4$ Grid Example

This module formalizes the local chain and cover invariants on finite product grids
`Fin (m + 1) × Fin (n + 1)` and evaluates all facet counts, star elements, local types
`(d(q), r(q))`, and star weights `w(q)` on the $4 \times 4$ grid `Fin 4 × Fin 4`
(Example 2.3 and Figure 1 of Ghislain Fourier, *On facet gaps of order and chain polytopes*,
`arXiv:2608.19989v1`), in `namespace Papers.arxiv_2608_19989`.

## Main declarations

- `Papers.arxiv_2608_19989.covBy_fin_prod_iff`,
  `Papers.arxiv_2608_19989.isMin_fin_prod_iff`,
  `Papers.arxiv_2608_19989.isMax_fin_prod_iff`: cover relations and extremal elements in
  `Fin (m + 1) × Fin (n + 1)`.
- `Papers.arxiv_2608_19989.downMaxChainCount_fin_prod`,
  `Papers.arxiv_2608_19989.upCoverCount_fin_prod`,
  `Papers.arxiv_2608_19989.card_maxChain_fin_prod`,
  `Papers.arxiv_2608_19989.card_covBy_fin_prod`: closed formulas for $d(p)$, $r(p)$,
  maximal chains, and cover edges on `Fin (m + 1) × Fin (n + 1)`.
- `Papers.arxiv_2608_19989.card_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.card_isMin_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.card_isMax_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.card_covBy_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.faceCount_orderPolytope_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.card_maxChain_fin4_prod_fin4_eq_choose`,
  `Papers.arxiv_2608_19989.card_maxChain_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.faceCount_chainPolytope_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.posetFacetGap_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.starElements_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.starType_fin4_prod_fin4`,
  `Papers.arxiv_2608_19989.starWeight_fin4_prod_fin4`: exact evaluation on `Fin 4 × Fin 4`.

## Source correspondence

From `main__1_.tex` (`arXiv:2608.19989v1`):
- Example 2.3 and Figure 1:
  `Papers.arxiv_2608_19989.covBy_fin_prod_iff` through
  `Papers.arxiv_2608_19989.starWeight_fin4_prod_fin4`.

## Formalization Notes

None. -/

public section

namespace Papers.arxiv_2608_19989

open Order Set Finset

section ProductGrid

private lemma covBy_fin_iff {k : ℕ} {i j : Fin (k + 1)} : i ⋖ j ↔ i.1 + 1 = j.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨Fin.lt_def.mpr (by omega), fun c hic hcj ↦ ?_⟩⟩
  · have hlt : i.1 < j.1 := Fin.lt_def.mp h.lt
    by_contra hne
    exact h.2 (c := ⟨i.1 + 1, by omega⟩)
      (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
  · have := Fin.lt_def.mp hic
    have := Fin.lt_def.mp hcj
    omega

/-- Cover characterization in `Fin (m + 1) × Fin (n + 1)`: `p ⋖ q` iff one coordinate increases by
`1` and the other stays equal. -/
theorem covBy_fin_prod_iff {m n : ℕ} {p q : Fin (m + 1) × Fin (n + 1)} :
    p ⋖ q ↔ (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) := by
  rw [Prod.covBy_iff, covBy_fin_iff, covBy_fin_iff]
  exact or_congr_right and_comm

/-- An element `p` of `Fin (m + 1) × Fin (n + 1)` is minimal if and only if `p = (0, 0)`. -/
theorem isMin_fin_prod_iff {m n : ℕ} {p : Fin (m + 1) × Fin (n + 1)} :
    IsMin p ↔ p = (0, 0) :=
  ⟨fun hp ↦ le_antisymm (hp (Prod.mk_le_mk.mpr ⟨Fin.zero_le _, Fin.zero_le _⟩))
    (Prod.mk_le_mk.mpr ⟨Fin.zero_le _, Fin.zero_le _⟩),
   fun hp _ _ ↦ hp ▸ Prod.mk_le_mk.mpr ⟨Fin.zero_le _, Fin.zero_le _⟩⟩

/-- An element `p` of `Fin (m + 1) × Fin (n + 1)` is maximal iff
`p = (Fin.last m, Fin.last n)`. -/
theorem isMax_fin_prod_iff {m n : ℕ} {p : Fin (m + 1) × Fin (n + 1)} :
    IsMax p ↔ p = (Fin.last m, Fin.last n) :=
  ⟨fun hp ↦ le_antisymm (Prod.mk_le_mk.mpr ⟨Fin.le_last _, Fin.le_last _⟩)
    (hp (Prod.mk_le_mk.mpr ⟨Fin.le_last _, Fin.le_last _⟩)),
   fun hp _ _ ↦ hp ▸ Prod.mk_le_mk.mpr ⟨Fin.le_last _, Fin.le_last _⟩⟩

/-- On `Fin (m + 1) × Fin (n + 1)`, $d(p) = \binom{p_1 + p_2}{p_1}$. -/
theorem downMaxChainCount_fin_prod (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    downMaxChainCount (Fin (m + 1) × Fin (n + 1)) p = (p.1.1 + p.2.1).choose p.1.1 := by
  classical
  let Q := Fin (m + 1) × Fin (n + 1)
  have hcov_sum {q : Q} (hq : ¬ IsMin q) :
      downMaxChainCount Q q = ∑ r ∈ Finset.univ.filter (· ⋖ q), downMaxChainCount Q r := by
    rw [downMaxChainCount_eq_sum_covBy_of_not_isMin hq, finsum_eq_sum_of_fintype]
    exact Finset.sum_bij (fun (r : {r : Q // r ⋖ q}) _ ↦ r.1)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  suffices ∀ s : ℕ, ∀ q : Q, q.1.1 + q.2.1 = s →
      downMaxChainCount Q q = (q.1.1 + q.2.1).choose q.1.1 from this _ p rfl
  intro s
  refine Nat.strongRecOn s fun s ih ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hqs ↦ ?_
  dsimp at hqs ⊢
  rcases i with _ | i <;> rcases j with _ | j
  · exact downMaxChainCount_eq_one_of_isMin
      (isMin_fin_prod_iff.mpr (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
  · have hnot : ¬ IsMin ((⟨0, hi⟩, ⟨j + 1, hj⟩) : Q) := fun h ↦
      Nat.succ_ne_zero j (congrArg (fun x : Q ↦ x.2.1) (isMin_fin_prod_iff.mp h))
    have hfilt : Finset.univ.filter (· ⋖ ((⟨0, hi⟩, ⟨j + 1, hj⟩) : Q)) =
        {(⟨0, hi⟩, ⟨j, by omega⟩)} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        covBy_fin_prod_iff, Prod.ext_iff, Fin.ext_iff]
      omega
    rw [hcov_sum hnot, hfilt, Finset.sum_singleton,
      ih (0 + j) (by omega) (⟨0, hi⟩, ⟨j, by omega⟩) rfl]
    simp
  · have hnot : ¬ IsMin ((⟨i + 1, hi⟩, ⟨0, hj⟩) : Q) := fun h ↦
      Nat.succ_ne_zero i (congrArg (fun x : Q ↦ x.1.1) (isMin_fin_prod_iff.mp h))
    have hfilt : Finset.univ.filter (· ⋖ ((⟨i + 1, hi⟩, ⟨0, hj⟩) : Q)) =
        {(⟨i, by omega⟩, ⟨0, hj⟩)} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        covBy_fin_prod_iff, Prod.ext_iff, Fin.ext_iff]
      omega
    rw [hcov_sum hnot, hfilt, Finset.sum_singleton,
      ih (i + 0) (by omega) (⟨i, by omega⟩, ⟨0, hj⟩) rfl]
    simp
  · have hnot : ¬ IsMin ((⟨i + 1, hi⟩, ⟨j + 1, hj⟩) : Q) := fun h ↦
      Nat.succ_ne_zero i (congrArg (fun x : Q ↦ x.1.1) (isMin_fin_prod_iff.mp h))
    let q₁ : Q := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
    let q₂ : Q := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
    have hne : q₁ ≠ q₂ := fun h ↦ by
      have := congrArg (fun x : Q ↦ x.1.1) h
      dsimp [q₁, q₂] at this
      omega
    have hfilt : Finset.univ.filter (· ⋖ ((⟨i + 1, hi⟩, ⟨j + 1, hj⟩) : Q)) = {q₁, q₂} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, covBy_fin_prod_iff, Prod.ext_iff, Fin.ext_iff, q₁, q₂]
      omega
    rw [hcov_sum hnot, hfilt, Finset.sum_pair hne,
      ih (i + (j + 1)) (by omega) q₁ rfl, ih ((i + 1) + j) (by omega) q₂ rfl]
    dsimp [q₁, q₂]
    rw [show i + (j + 1) = i + j + 1 by omega, show i + 1 + j = i + j + 1 by omega,
      show i + 1 + (j + 1) = (i + j + 1) + 1 by omega, ← Nat.choose_succ_succ]

/-- On `Fin (m + 1) × Fin (n + 1)`, $r(p) = 2$ if $p_1 < m \wedge p_2 < n$ and `1` otherwise. -/
theorem upCoverCount_fin_prod (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    upCoverCount (Fin (m + 1) × Fin (n + 1)) p =
      if p.1.1 < m ∧ p.2.1 < n then 2 else 1 := by
  classical
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  let Q := Fin (m + 1) × Fin (n + 1)
  by_cases htop : i = m ∧ j = n
  · have hmax : IsMax ((⟨i, hi⟩, ⟨j, hj⟩) : Q) := by
      rw [isMax_fin_prod_iff]
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last]
      omega
    rw [upCoverCount_eq_one_of_isMax hmax]
    simp [htop.1, htop.2]
  · have hnot : ¬ IsMax ((⟨i, hi⟩, ⟨j, hj⟩) : Q) := by
      rw [isMax_fin_prod_iff]
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_last]
      omega
    rw [upCoverCount_eq_card_covBy_of_not_isMax hnot, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    by_cases him : i < m <;> by_cases hjn : j < n
    · let q₁ : Q := (⟨i + 1, by omega⟩, ⟨j, hj⟩)
      let q₂ : Q := (⟨i, hi⟩, ⟨j + 1, by omega⟩)
      have hne : q₁ ≠ q₂ := fun h ↦ by
        have := congrArg (fun x : Q ↦ x.1.1) h
        dsimp [q₁, q₂] at this
        omega
      have hfilt : Finset.univ.filter (((⟨i, hi⟩, ⟨j, hj⟩) : Q) ⋖ ·) = {q₁, q₂} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, covBy_fin_prod_iff, Prod.ext_iff, Fin.ext_iff, q₁, q₂]
        omega
      simp [him, hjn, hfilt, Finset.card_pair hne]
    · have hfilt : Finset.univ.filter (((⟨i, hi⟩, ⟨j, hj⟩) : Q) ⋖ ·) =
          {((⟨i + 1, by omega⟩, ⟨j, hj⟩) : Q)} := by
        ext ⟨⟨ri, _⟩, ⟨rj, _⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          covBy_fin_prod_iff, Prod.ext_iff, Fin.ext_iff]
        omega
      simp [him, hjn, hfilt]
    · have hfilt : Finset.univ.filter (((⟨i, hi⟩, ⟨j, hj⟩) : Q) ⋖ ·) =
          {((⟨i, hi⟩, ⟨j + 1, by omega⟩) : Q)} := by
        ext ⟨⟨ri, _⟩, ⟨rj, _⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          covBy_fin_prod_iff, Prod.ext_iff, Fin.ext_iff]
        omega
      simp [him, hjn, hfilt]
    · omega

/-- The product grid `Fin (m + 1) × Fin (n + 1)` has $\binom{m + n}{m}$ maximal chains. -/
theorem card_maxChain_fin_prod (m n : ℕ) :
    Nat.card {K : Finset (Fin (m + 1) × Fin (n + 1)) //
      IsMaxChain (· ≤ ·) (K : Set (Fin (m + 1) × Fin (n + 1)))} = (m + n).choose m := by
  let Q := Fin (m + 1) × Fin (n + 1)
  let top : Q := (Fin.last m, Fin.last n)
  let e : {p : Q // p ≤ top} ≃o Q :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, Prod.mk_le_mk.mpr ⟨Fin.le_last _, Fin.le_last _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hcard : downMaxChainCount Q top =
      Nat.card {K : Finset Q // IsMaxChain (· ≤ ·) (K : Set Q)} := by
    rw [downMaxChainCount_eq_card_maxChain_Iic]
    exact Nat.card_congr
      { toFun := fun C ↦ ⟨C.1.map e.toEquiv.toEmbedding,
          by simpa [Finset.coe_map] using C.2.image e⟩
        invFun := fun D ↦ ⟨D.1.map e.symm.toEquiv.toEmbedding,
          by simpa [Finset.coe_map] using D.2.image e.symm⟩
        left_inv := fun _ ↦ Subtype.ext (by ext; simp)
        right_inv := fun _ ↦ Subtype.ext (by ext; simp) }
  rw [← hcard, downMaxChainCount_fin_prod, Fin.val_last, Fin.val_last]

/-- The product grid `Fin (m + 1) × Fin (n + 1)` has `2 * m * n + m + n` cover relations. -/
theorem card_covBy_fin_prod (m n : ℕ) :
    Nat.card {pq : (Fin (m + 1) × Fin (n + 1)) × (Fin (m + 1) × Fin (n + 1)) // pq.1 ⋖ pq.2} =
      2 * m * n + m + n := by
  have hmax_card : Nat.card {p : Fin (m + 1) × Fin (n + 1) // IsMax p} = 1 := by
    have : Unique {p : Fin (m + 1) × Fin (n + 1) // IsMax p} :=
      ⟨⟨(Fin.last m, Fin.last n), isMax_fin_prod_iff.mpr rfl⟩,
       fun ⟨_, hp⟩ ↦ Subtype.ext (isMax_fin_prod_iff.mp hp)⟩
    exact Nat.card_unique
  have hsum := sum_upCoverCount (Fin (m + 1) × Fin (n + 1))
  rw [hmax_card] at hsum
  have h1 : ∀ k : ℕ, (∑ i : Fin (k + 1), if i.1 < k then (1 : ℕ) else 0) = k := fun k ↦ by
    have hEq : (Finset.univ.filter fun i : Fin (k + 1) ↦ i.1 < k) =
        Finset.univ.erase (Fin.last k) := by
      ext ⟨v, hv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, Fin.val_last, and_true]
      omega
    rw [← Finset.card_filter, hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  have hlhs : ∑ p : Fin (m + 1) × Fin (n + 1), upCoverCount (Fin (m + 1) × Fin (n + 1)) p =
      2 * m * n + m + n + 1 := by
    have hite : ∀ p : Fin (m + 1) × Fin (n + 1), upCoverCount (Fin (m + 1) × Fin (n + 1)) p =
        1 + (if p.1.1 < m then 1 else 0) * (if p.2.1 < n then 1 else 0) := fun p ↦ by
      rw [upCoverCount_fin_prod]
      split_ifs <;> omega
    simp_rw [hite]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_one, Fintype.sum_prod_type]
    have hprod : (∑ x : Fin (m + 1), ∑ y : Fin (n + 1),
        (if x.1 < m then 1 else 0) * (if y.1 < n then 1 else 0)) = m * n := by
      simp_rw [← Finset.mul_sum, h1 n, ← Finset.sum_mul, h1 m]
    rw [hprod]
    ring
  rw [hlhs] at hsum
  omega

/-- The `4 × 4` product grid `Fin 4 × Fin 4` has `16` elements. -/
theorem card_fin4_prod_fin4 : Fintype.card (Fin 4 × Fin 4) = 16 := by
  rw [Fintype.card_prod, Fintype.card_fin]

/-- The `4 × 4` product grid `Fin 4 × Fin 4` has `1` minimal element. -/
theorem card_isMin_fin4_prod_fin4 : Nat.card {p : Fin 4 × Fin 4 // IsMin p} = 1 := by
  have : Unique {p : Fin 4 × Fin 4 // IsMin p} :=
    ⟨⟨(0, 0), isMin_fin_prod_iff.mpr rfl⟩, fun ⟨_, hp⟩ ↦ Subtype.ext (isMin_fin_prod_iff.mp hp)⟩
  exact Nat.card_unique

/-- The `4 × 4` product grid `Fin 4 × Fin 4` has `1` maximal element. -/
theorem card_isMax_fin4_prod_fin4 : Nat.card {p : Fin 4 × Fin 4 // IsMax p} = 1 := by
  have : Unique {p : Fin 4 × Fin 4 // IsMax p} :=
    ⟨⟨(Fin.last 3, Fin.last 3), isMax_fin_prod_iff.mpr rfl⟩,
     fun ⟨_, hp⟩ ↦ Subtype.ext (isMax_fin_prod_iff.mp hp)⟩
  exact Nat.card_unique

/-- The `4 × 4` product grid `Fin 4 × Fin 4` has `24` cover relations. -/
theorem card_covBy_fin4_prod_fin4 :
    Nat.card {pq : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) // pq.1 ⋖ pq.2} = 24 :=
  card_covBy_fin_prod 3 3

/-- The order polytope $\mathcal{O}(\mathrm{Fin}\,4 \times \mathrm{Fin}\,4)$ has `26` facets. -/
theorem faceCount_orderPolytope_fin4_prod_fin4 :
    Convex.faceCount (orderPolytope (Fin 4 × Fin 4)) 15 = 26 := by
  have h := faceCount_orderPolytope_facets (Fin 4 × Fin 4)
  rw [card_fin4_prod_fin4, show 16 - 1 = 15 from rfl, card_isMin_fin4_prod_fin4,
    card_isMax_fin4_prod_fin4, card_covBy_fin4_prod_fin4] at h
  exact h

/-- The number of maximal chains of `Fin 4 × Fin 4` equals $\binom{6}{3}$. -/
theorem card_maxChain_fin4_prod_fin4_eq_choose :
    Nat.card {K : Finset (Fin 4 × Fin 4) // IsMaxChain (· ≤ ·) (K : Set (Fin 4 × Fin 4))} =
      Nat.choose 6 3 :=
  card_maxChain_fin_prod 3 3

/-- The `4 × 4` product grid `Fin 4 × Fin 4` has `20` maximal chains. -/
theorem card_maxChain_fin4_prod_fin4 :
    Nat.card {K : Finset (Fin 4 × Fin 4) //
      IsMaxChain (· ≤ ·) (K : Set (Fin 4 × Fin 4))} = 20 := by
  rw [card_maxChain_fin4_prod_fin4_eq_choose]
  decide

/-- The chain polytope $\mathcal{C}(\mathrm{Fin}\,4 \times \mathrm{Fin}\,4)$ has `36` facets. -/
theorem faceCount_chainPolytope_fin4_prod_fin4 :
    Convex.faceCount (chainPolytope (Fin 4 × Fin 4)) 15 = 36 := by
  have h := faceCount_chainPolytope_facets (Fin 4 × Fin 4)
  rw [card_fin4_prod_fin4, show 16 - 1 = 15 from rfl, card_maxChain_fin4_prod_fin4] at h
  exact h

/-- The facet gap of `Fin 4 × Fin 4` equals `10`. -/
theorem posetFacetGap_fin4_prod_fin4 : posetFacetGap (Fin 4 × Fin 4) = 10 := by
  rw [posetFacetGap_def, card_fin4_prod_fin4, show 16 - 1 = 15 from rfl,
    faceCount_chainPolytope_fin4_prod_fin4, faceCount_orderPolytope_fin4_prod_fin4]
  norm_num

/-- The star elements of `Fin 4 × Fin 4` are `{(1, 1), (1, 2), (2, 1), (2, 2)}`. -/
theorem starElements_fin4_prod_fin4 :
    starElements (Fin 4 × Fin 4) = {(1, 1), (1, 2), (2, 1), (2, 2)} := by
  ext p
  rw [mem_starElements, isStarElement_iff, downMaxChainCount_fin_prod 3 3 p,
    upCoverCount_fin_prod 3 3 p]
  revert p
  decide

/-- Local `(d(q), r(q))` pairs on `(1, 1), (1, 2), (2, 1), (2, 2)` in `Fin 4 × Fin 4` equal
`(2, 2)`, `(3, 2)`, `(3, 2)`, and `(6, 2)`. -/
theorem starType_fin4_prod_fin4 :
    (downMaxChainCount (Fin 4 × Fin 4) (1, 1), upCoverCount (Fin 4 × Fin 4) (1, 1)) = (2, 2) ∧
    (downMaxChainCount (Fin 4 × Fin 4) (1, 2), upCoverCount (Fin 4 × Fin 4) (1, 2)) = (3, 2) ∧
    (downMaxChainCount (Fin 4 × Fin 4) (2, 1), upCoverCount (Fin 4 × Fin 4) (2, 1)) = (3, 2) ∧
    (downMaxChainCount (Fin 4 × Fin 4) (2, 2), upCoverCount (Fin 4 × Fin 4) (2, 2)) = (6, 2) := by
  simp only [downMaxChainCount_fin_prod 3 3, upCoverCount_fin_prod 3 3]
  decide

/-- The four star weights on `Fin 4 × Fin 4` are `1, 2, 2, 5` and sum to `10`. -/
theorem starWeight_fin4_prod_fin4 :
    starWeight (Fin 4 × Fin 4) (1, 1) = 1 ∧ starWeight (Fin 4 × Fin 4) (1, 2) = 2 ∧
    starWeight (Fin 4 × Fin 4) (2, 1) = 2 ∧ starWeight (Fin 4 × Fin 4) (2, 2) = 5 ∧
    ∑ q ∈ starElements (Fin 4 × Fin 4), starWeight (Fin 4 × Fin 4) q = 10 := by
  simp only [starElements_fin4_prod_fin4, starWeight_def, downMaxChainCount_fin_prod 3 3,
    upCoverCount_fin_prod 3 3]
  decide

end ProductGrid

end Papers.arxiv_2608_19989
