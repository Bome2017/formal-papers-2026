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

public import Papers.arxiv_2606_22428.GridMatching
public import Papers.arxiv_2606_22428.GridPatterns

/-!
# Odd Grid Bounds, `n × 3` Grid Domination, and Exact `1`-Limited Domination for Grid Graphs

Formalization under standard Lean axioms of the odd-order grid bounds, the odd-$n$ lower bound
$\gamma_1^{\mathrm{L}}(P_n \square P_3) \ge \frac{3}{2} n + \frac{3}{2}$, the exact evaluation
$\gamma_1^{\mathrm{L}}(P_n \square P_3) = 3 \lceil n / 2 \rceil$ for all $n \ge 2$, and
Theorem 10 determining $\gamma_1^{\mathrm{L}}(P_m \square P_n)$ for all
integers $1 \le m \le n$ in `k-limited-CP-1102026.tex`
(`arXiv:2606.22428v2`).

## Main declarations

- **Odd-order grid bounds**:
  `Papers.arxiv_2606_22428.bounds_grid_odd`.
- **Odd-$n$ lower bound and exact $n \times 3$ grid evaluation**:
  `Papers.arxiv_2606_22428.proposition_grid_three_odd`,
  `Papers.arxiv_2606_22428.proposition_grid_three_odd_real`,
  `Papers.arxiv_2606_22428.theorem_grid_three`.
- **Exact $1$-limited domination number of general grid graphs and boundary cases**:
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_grid_eq_mul_ceil_of_even_right`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_pathGraph_one_boxProd`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_pathGraph_three_boxProd`,
  `Papers.arxiv_2606_22428.theorem_nxm_odd`,
  `Papers.arxiv_2606_22428.theorem_nxm_eq_mul_ceil_of_odd`,
  `Papers.arxiv_2606_22428.theorem_nxm`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 4.3,
lines 945–1023):
- Theorem 10 (`\label{nxm}`, lines 948–1023):
  `Papers.arxiv_2606_22428.theorem_nxm`,
  `Papers.arxiv_2606_22428.theorem_nxm_odd`,
  `Papers.arxiv_2606_22428.theorem_nxm_eq_mul_ceil_of_odd`.
- Auxiliary odd-order grid bounds and $n \times 3$ specializations:
  `Papers.arxiv_2606_22428.bounds_grid_odd`,
  `Papers.arxiv_2606_22428.proposition_grid_three_odd`,
  `Papers.arxiv_2606_22428.proposition_grid_three_odd_real`,
  `Papers.arxiv_2606_22428.theorem_grid_three`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_grid_eq_mul_ceil_of_even_right`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_pathGraph_one_boxProd`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_pathGraph_three_boxProd`.
-/

public section

namespace Papers.arxiv_2606_22428

open SimpleGraph

/-! ### 1. General Bounds for Odd-Order Grid Graphs -/

section OddGridBounds

private lemma ceil_half_odd {k : ℕ} : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := by
  refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    push_cast
    linarith
  · push_cast
    linarith

/-- For odd integers `m` and `n` with `2 ≤ m ≤ n`, the general Cartesian product bounds yield
`(m * n + 1) / 2 ≤ γ_1^L(P_m □ P_n) ≤ min (((m + 1) * n) / 2) (((n + 1) * m) / 2) =
(m * n + m) / 2 = m * ⌈n / 2⌉₊`, with strict separation `(m * n + 1) / 2 < (m * n + m) / 2`
between the counting lower bound and the fiber-replication upper bound. -/
theorem bounds_grid_odd {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hm_odd : Odd m)
    (hn_odd : Odd n) :
    (m * n + 1) / 2 ≤ (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 ∧
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 ≤
      min (((m + 1) * n) / 2) (((n + 1) * m) / 2) ∧
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 ≤ (m * n + m) / 2 ∧
    min (((m + 1) * n) / 2) (((n + 1) * m) / 2) = (m * n + m) / 2 ∧
    (m * n + m) / 2 = m * ⌈(n : ℝ) / 2⌉₊ ∧
    (m * n + 1) / 2 < (m * n + m) / 2 := by
  obtain ⟨a, rfl⟩ := hm_odd
  obtain ⟨b, rfl⟩ := hn_odd
  have ha : 1 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hcp := theorem_cp_bounds (pathGraph (2 * a + 1)) (pathGraph (2 * b + 1)) le_rfl
  rw [Fintype.card_fin, Fintype.card_fin, kLimitedDominationNumber_pathGraph_one,
    kLimitedDominationNumber_pathGraph_one] at hcp
  have hcm : ⌈((2 * a + 1 : ℕ) : ℝ) / 2⌉₊ = a + 1 := ceil_half_odd
  have hcn : ⌈((2 * b + 1 : ℕ) : ℝ) / 2⌉₊ = b + 1 := ceil_half_odd
  have hprod_eq : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
  have hcp_lb : (2 * a * b + a + b) + 1 ≤
      (pathGraph (2 * a + 1) □ pathGraph (2 * b + 1)).kLimitedDominationNumber 1 := by
    have h1 := hcp.1
    rw [hprod_eq] at h1
    have hcprod :
        ⌈((2 * (2 * a * b + a + b) + 1 : ℕ) : ℝ) / ((1 : ℕ) + 1)⌉₊ =
          (2 * a * b + a + b) + 1 := by
      simpa [ one_add_one_eq_two ] using (ceil_half_odd (k := 2 * a * b + a + b))
    rwa [hcprod] at h1
  have hdiv_lb : ((2 * a + 1) * (2 * b + 1) + 1) / 2 = (2 * a * b + a + b) + 1 := by
    rw [show (2 * a + 1) * (2 * b + 1) + 1 = 2 * ((2 * a * b + a + b) + 1) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have hdiv_left : ((2 * a + 1 + 1) * (2 * b + 1)) / 2 = (a + 1) * (2 * b + 1) := by
    rw [show (2 * a + 1 + 1) * (2 * b + 1) = 2 * ((a + 1) * (2 * b + 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have hdiv_right : ((2 * b + 1 + 1) * (2 * a + 1)) / 2 = (b + 1) * (2 * a + 1) := by
    rw [show (2 * b + 1 + 1) * (2 * a + 1) = 2 * ((b + 1) * (2 * a + 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have hdiv_ub : ((2 * a + 1) * (2 * b + 1) + (2 * a + 1)) / 2 = (2 * a + 1) * (b + 1) := by
    rw [show (2 * a + 1) * (2 * b + 1) + (2 * a + 1) = 2 * ((2 * a + 1) * (b + 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have hcp_ub :
      (pathGraph (2 * a + 1) □ pathGraph (2 * b + 1)).kLimitedDominationNumber 1 ≤
        min (((2 * a + 1 + 1) * (2 * b + 1)) / 2) (((2 * b + 1 + 1) * (2 * a + 1)) / 2) := by
    have h2 := hcp.2
    rwa [hcm, hcn, ← hdiv_left, ← hdiv_right] at h2
  have hmin_eq :
      min (((2 * a + 1 + 1) * (2 * b + 1)) / 2) (((2 * b + 1 + 1) * (2 * a + 1)) / 2) =
        ((2 * a + 1) * (2 * b + 1) + (2 * a + 1)) / 2 := by
    rw [hdiv_left, hdiv_right, hdiv_ub, min_eq_right (by nlinarith)]
    ring
  refine ⟨hdiv_lb ▸ hcp_lb, hcp_ub, hmin_eq ▸ hcp_ub, hmin_eq, ?_, ?_⟩
  · rw [hdiv_ub, hcn]
  · rw [hdiv_lb, hdiv_ub]
    nlinarith

end OddGridBounds

/-! ### 2. Odd `n × 3` Lower Bound and Exact `n × 3` Grid Formula -/

section GridThree

/-- For every odd integer `n ≥ 3`, the `1`-limited domination number of `pathGraph n □ pathGraph 3`
satisfies `3 * n + 3 ≤ 2 * (pathGraph n □ pathGraph 3).kLimitedDominationNumber 1`. -/
theorem proposition_grid_three_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    3 * n + 3 ≤ 2 * (pathGraph n □ pathGraph 3).kLimitedDominationNumber 1 := by
  classical
  obtain ⟨D, hD, hcard⟩ :=
    (pathGraph n □ pathGraph 3).exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber 1
  rw [← hcard]
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ columnWeight n D i = 0 ∨ columnWeight n D i = 1
  let O : Finset (Fin n) := Finset.univ.filter fun i ↦ columnWeight n D i = 1
  let T : Finset (Fin n) := Finset.univ.filter fun i ↦ columnWeight n D i = 2
  let H : Finset (Fin n) := Finset.univ.filter fun i ↦ columnWeight n D i = 3
  have hpart : S.card + T.card + H.card = n := by
    calc
      S.card + T.card + H.card = ∑ i : Fin n,
          ((if columnWeight n D i = 0 ∨ columnWeight n D i = 1 then 1 else 0) +
           (if columnWeight n D i = 2 then 1 else 0) +
           (if columnWeight n D i = 3 then 1 else 0)) := by
        simp only [S, T, H, Finset.card_filter, ← Finset.sum_add_distrib]
      _ = ∑ _i : Fin n, 1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle := columnWeight_le_three n D i
        by_cases h0 : columnWeight n D i = 0 <;>
          by_cases h1 : columnWeight n D i = 1 <;>
          by_cases h2 : columnWeight n D i = 2 <;>
          by_cases h3 : columnWeight n D i = 3 <;> simp_all; omega
      _ = n := by simp
  have hweight : O.card + 2 * T.card + 3 * H.card = D.card := by
    rw [← sum_columnWeight_eq_card n D]
    simp only [O, T, H, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := columnWeight_le_three n D i
    by_cases h1 : columnWeight n D i = 1 <;>
      by_cases h2 : columnWeight n D i = 2 <;>
      by_cases h3 : columnWeight n D i = 3 <;> simp_all; omega
  obtain ⟨_, p, hinj, hp⟩ := lemma_patterns_matching hn hD
  have himg_sub : S.image p ⊆ H := by
    intro m hm
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp i hiS).2⟩
  let R : Finset (Fin n) := H \ S.image p
  have hH_card : H.card = R.card + S.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_sdiff_add_card_eq_card himg_sub).symm
  suffices hgoal : 3 ≤ 2 * O.card + T.card + 3 * R.card by omega
  by_cases hR : 1 ≤ R.card
  · omega
  have hR0 : R.card = 0 := by omega
  obtain ⟨k, hnk⟩ := hodd
  by_cases hT3 : 3 ≤ T.card
  · omega
  have hT1 : T.card = 1 := by omega
  by_cases hO : 1 ≤ O.card
  · omega
  have hO0 : O = ∅ := Finset.card_eq_zero.mp (by omega)
  have hR_empty : R = ∅ := Finset.card_eq_zero.mp hR0
  have hH_eq : H = S.image p :=
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hR_empty) himg_sub
  obtain ⟨r, hrT⟩ := Finset.card_eq_one.mp hT1
  have hr_mem : r ∈ T := hrT ▸ Finset.mem_singleton_self r
  have htr : columnWeight n D r = 2 := (Finset.mem_filter.mp hr_mem).2
  have hadj_full : ∀ m : Fin n, (pathGraph n).Adj r m → m ∈ H := by
    intro m hrm
    have hmne : m ≠ r := fun heq ↦ (pathGraph n).loopless.irrefl r (heq ▸ hrm)
    have hm0 : columnWeight n D m ≠ 0 := fun h0 ↦ not_adj_columnWeight_two_zero hD hrm htr h0
    have hm1 : columnWeight n D m ≠ 1 := fun h1 ↦ not_adj_columnWeight_one_two hD hrm.symm h1 htr
    have hm2 : columnWeight n D m ≠ 2 := fun h2 ↦ hmne <| Finset.mem_singleton.mp <|
      hrT ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, h2⟩
    have hmle := columnWeight_le_three n D m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, by omega⟩
  have hs_zero : ∀ s ∈ S, columnWeight n D s = 0 := by
    intro s hsS
    rcases (Finset.mem_filter.mp hsS).2 with h0 | h1
    · exact h0
    · have hsO : s ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1⟩
      rw [hO0] at hsO
      exact absurd hsO (Finset.notMem_empty s)
  have hforb := (lemma_patterns_forbidden hD).2
  by_cases hr1 : 1 ≤ r.1
  · let m : Fin n := ⟨r.1 - 1, by omega⟩
    have hmH : m ∈ H := hadj_full m (pathGraph_adj.mpr (Or.inr (by dsimp [m]; omega)))
    obtain ⟨s, hsS, hps⟩ := Finset.mem_image.mp (hH_eq ▸ hmH)
    have hts : columnWeight n D s = 0 := hs_zero s hsS
    have hadj_sm : s.1 + 1 = m.1 ∨ m.1 + 1 = s.1 := hps ▸ (hp s hsS).1
    have hsr : s ≠ r := fun heq ↦ by rw [heq, htr] at hts; omega
    have hsm : s.1 + 1 = r.1 - 1 := by
      rcases hadj_sm with h | h
      · simpa [m] using h
      · exact absurd (Fin.ext (by dsimp [m] at h; omega)) hsr.symm
    have hlt : s.1 + 2 < n := by have := r.2; omega
    have hs_eq : (⟨s.1, by omega⟩ : Fin n) = s := Fin.ext rfl
    have hm_eq : (⟨s.1 + 1, by omega⟩ : Fin n) = m := Fin.ext (by dsimp [m]; omega)
    have hr_eq : (⟨s.1 + 2, hlt⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
    have htm : columnWeight n D m = 3 := (Finset.mem_filter.mp hmH).2
    exact absurd ⟨(congrArg (columnWeight n D) hs_eq).trans hts,
      (congrArg (columnWeight n D) hm_eq).trans htm,
      (congrArg (columnWeight n D) hr_eq).trans htr⟩ (hforb s.1 hlt).2.2.2.1
  · have hr0 : r.1 = 0 := by omega
    let m : Fin n := ⟨1, by omega⟩
    have hmH : m ∈ H := hadj_full m (pathGraph_adj.mpr (Or.inl (by dsimp [m]; omega)))
    obtain ⟨s, hsS, hps⟩ := Finset.mem_image.mp (hH_eq ▸ hmH)
    have hts : columnWeight n D s = 0 := hs_zero s hsS
    have hadj_sm : s.1 + 1 = m.1 ∨ m.1 + 1 = s.1 := hps ▸ (hp s hsS).1
    have hsr : s ≠ r := fun heq ↦ by rw [heq, htr] at hts; omega
    have hs2 : s.1 = 2 := by
      rcases hadj_sm with h | h
      · exact absurd (Fin.ext (by dsimp [m] at h; omega)) hsr
      · dsimp [m] at h; omega
    have hlt : 0 + 2 < n := by omega
    have hr_eq : (⟨0, by omega⟩ : Fin n) = r := Fin.ext hr0.symm
    have hm_eq : (⟨0 + 1, by omega⟩ : Fin n) = m := Fin.ext rfl
    have hs_eq : (⟨0 + 2, hlt⟩ : Fin n) = s := Fin.ext hs2.symm
    have htm : columnWeight n D m = 3 := (Finset.mem_filter.mp hmH).2
    exact absurd ⟨(congrArg (columnWeight n D) hr_eq).trans htr,
      (congrArg (columnWeight n D) hm_eq).trans htm,
      (congrArg (columnWeight n D) hs_eq).trans hts⟩ (hforb 0 hlt).2.2.1

/-- Real-valued lower bound for odd `n × 3` grids: for every odd integer `n ≥ 3`,
`(3 / 2) * n + 3 / 2 ≤ ((pathGraph n □ pathGraph 3).kLimitedDominationNumber 1 : ℝ)`. -/
theorem proposition_grid_three_odd_real {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (3 : ℝ) / 2 * n + 3 / 2 ≤ ((pathGraph n □ pathGraph 3).kLimitedDominationNumber 1 : ℝ) := by
  have hnat : (3 * n + 3 : ℝ) ≤
      (2 * (pathGraph n □ pathGraph 3).kLimitedDominationNumber 1 : ℕ) := by
    exact_mod_cast proposition_grid_three_odd hn hodd
  push_cast at hnat
  linarith

/-- For every integer `n ≥ 2`, the `1`-limited domination number of the `n × 3` grid graph equals
`3 * ⌈(n : ℝ) / 2⌉₊`. -/
theorem theorem_grid_three {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n □ pathGraph 3).kLimitedDominationNumber 1 = 3 * ⌈(n : ℝ) / 2⌉₊ := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have heven : Even (2 * k) := ⟨k, by ring⟩
    rw [lemma_grid_even (by omega) (by omega) (Or.inl heven)]
    have hceil : ⌈((2 * k : ℕ) : ℝ) / 2⌉₊ = k := by
      have hhalf : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
      rw [hhalf, Nat.ceil_natCast]
    rw [hceil]
    omega
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hn3 : 3 ≤ 2 * k + 1 := by omega
    have hceil : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := ceil_half_odd
    refine le_antisymm ?_ ?_
    · have hle := kLimitedDominationNumber_boxProd_le_left (pathGraph (2 * k + 1)) (pathGraph 3) 1
      rw [kLimitedDominationNumber_pathGraph_one, Fintype.card_fin, mul_comm _ 3] at hle
      exact hle
    · have hlb := proposition_grid_three_odd hn3 hodd
      rw [hceil]
      omega

end GridThree

/-! ### 3. General Grid Graph Theorem -/

section GeneralGrid

/-- Whenever `1 ≤ m`, `1 ≤ n`, and `n` is even, the grid formula
`(pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = m * ⌈n / 2⌉₊` holds unconditionally. -/
theorem kLimitedDominationNumber_grid_eq_mul_ceil_of_even_right {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (heven : Even n) :
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = m * ⌈(n : ℝ) / 2⌉₊ := by
  rw [lemma_grid_even hm hn (Or.inr heven)]
  rcases heven with ⟨q, rfl⟩
  have hdiv : (m * (q + q)) / 2 = m * q := by
    rw [show m * (q + q) = 2 * (m * q) by ring, Nat.mul_div_cancel_left _ (by omega)]
  have hceil : ⌈((q + q : ℕ) : ℝ) / 2⌉₊ = q := by
    have hhalf : ((q + q : ℕ) : ℝ) / 2 = (q : ℝ) := by push_cast; ring
    rw [hhalf, Nat.ceil_natCast]
  rw [hdiv, hceil]

private def pathGraphOneBoxProdIso (n : ℕ) : pathGraph 1 □ pathGraph n ≃g pathGraph n where
  toEquiv :=
    { toFun := Prod.snd
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {p q} := by
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
    subst hi
    simp

/-- Exact `1`-limited domination number of the `1 × n` grid (used in the `m = 1` base case of
`theorem_nxm`): for every `n : ℕ`,
`(pathGraph 1 □ pathGraph n).kLimitedDominationNumber 1 = 1 * ⌈(n : ℝ) / 2⌉₊`. -/
theorem kLimitedDominationNumber_pathGraph_one_boxProd (n : ℕ) :
    (pathGraph 1 □ pathGraph n).kLimitedDominationNumber 1 = 1 * ⌈(n : ℝ) / 2⌉₊ := by
  rw [(pathGraphOneBoxProdIso n).kLimitedDominationNumber_eq 1,
    kLimitedDominationNumber_pathGraph_one, one_mul]

/-- Special case `m = 3` of `theorem_nxm`: for every `2 ≤ n` (and in particular `3 ≤ n`),
`(pathGraph 3 □ pathGraph n).kLimitedDominationNumber 1 = 3 * ⌈(n : ℝ) / 2⌉₊`. -/
theorem kLimitedDominationNumber_pathGraph_three_boxProd {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph 3 □ pathGraph n).kLimitedDominationNumber 1 = 3 * ⌈(n : ℝ) / 2⌉₊ := by
  rw [(boxProdComm (pathGraph 3) (pathGraph n)).kLimitedDominationNumber_eq 1]
  exact theorem_grid_three hn

private lemma even_card_of_involution {α : Type*} (S : Finset α)
    (f : α → α) (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_invol : ∀ x ∈ S, f (f x) = x)
    (hf_ne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  suffices h : ∀ k (T : Finset α), T.card = k →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even T.card from
    h S.card S rfl hf_mem hf_invol hf_ne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hk hmem hinvol hne
    by_cases hT : T = ∅
    · simp [hT]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hfx : f x ∈ T := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let T' : Finset α := (T.erase x).erase (f x)
      have hfx_erase : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have h1 : T'.card = (T.erase x).card - 1 := Finset.card_erase_of_mem hfx_erase
      have h2 : (T.erase x).card = T.card - 1 := Finset.card_erase_of_mem hx
      have hpos1 : 0 < (T.erase x).card := Finset.card_pos.mpr ⟨f x, hfx_erase⟩
      have hpos2 : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
      have hcard_T' : T'.card + 2 = T.card := by omega
      have hEven : Even T'.card := by
        refine ih T'.card (by omega) T' rfl ?_ ?_ ?_
        · intro y hy
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr
            ⟨fun hfy ↦ ?_, Finset.mem_erase.mpr ⟨fun hfy ↦ ?_, hmem y hy2.2⟩⟩
          · exact hy2.1 (by rw [← hinvol y hy2.2, hfy, hinvol x hx])
          · exact hy1.1 (by rw [← hinvol y hy2.2, hfy])
        · intro y hy
          exact hinvol y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        · intro y hy
          exact hne y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      obtain ⟨r, hr⟩ := hEven
      exact ⟨r + 1, by omega⟩

private lemma card_ge_of_no_component_meets_all_rows {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hn_odd : Odd n) {D : Finset (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 (D : Set (Fin m × Fin n)))
    (hno_row : ∀ Q : ((pathGraph m □ pathGraph n).induce
        (D : Set (Fin m × Fin n))ᶜ).ConnectedComponent,
      ¬ ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ Subtype.val '' Q.supp) :
    m * n + m ≤ 2 * D.card := by
  classical
  obtain ⟨M, hM, hDc_sub, hM_bip, hM_even⟩ := lemma_grid_matching hm hn hD hno_row
  let mateM : Fin m × Fin n → Fin m × Fin n :=
    fun x ↦ if hx : x ∈ M.verts then (hM hx).choose else x
  have hmate_adj : ∀ {x}, x ∈ M.verts → M.Adj x (mateM x) := by
    intro x hx
    simp only [mateM, hx, ↓reduceDIte]
    exact (hM hx).choose_spec.1
  have hmate_unique : ∀ {x y}, M.Adj x y → mateM x = y := by
    intro x y hxy
    have hx : x ∈ M.verts := M.edge_vert hxy
    simp only [mateM, hx, ↓reduceDIte]
    exact ((hM hx).choose_spec.2 y hxy).symm
  have hmate_mem : ∀ {x}, x ∈ M.verts → mateM x ∈ M.verts :=
    fun hx ↦ M.edge_vert (hmate_adj hx).symm
  have hmate_ne : ∀ {x}, x ∈ M.verts → mateM x ≠ x := by
    intro x hx heq
    have hadj := M.adj_sub (hmate_adj hx)
    rw [heq] at hadj
    exact (pathGraph m □ pathGraph n).loopless.irrefl x hadj
  have hmate_invol : ∀ x, mateM (mateM x) = x := by
    intro x
    by_cases hx : x ∈ M.verts
    · exact hmate_unique (hmate_adj hx).symm
    · simp only [mateM, hx, ↓reduceDIte]
  let Q : Fin m → Finset (Fin n) :=
    fun i ↦ Finset.univ.filter fun j ↦ (i, j) ∈ M.verts
  have heven_cross : ∀ (c : ℕ), c + 1 < m → ∀ (i : Fin m), i.1 = c ∨ i.1 = c + 1 →
      Even ((Q i).filter fun j ↦
        (mateM (i, j)).1.1 = if i.1 = c then c + 1 else c).card := by
    intro c hc i hi
    let other : ℕ := if i.1 = c then c + 1 else c
    have hne_other : i.1 ≠ other := by
      dsimp [other]
      rcases hi with hic | hic <;> simp [hic]
    let S : Finset (Fin n) :=
      (Q i).filter fun j ↦ (mateM (i, j)).1.1 = other
    let E : Set (Sym2 (Fin m × Fin n)) :=
      {e ∈ M.edgeSet |
        ∃ u v : Fin m × Fin n, u.1.1 = c ∧ v.1.1 = c + 1 ∧ e = s(u, v)}
    let f : Fin n → Sym2 (Fin m × Fin n) := fun j ↦ s((i, j), mateM (i, j))
    have hImg : f '' (S : Set (Fin n)) = E := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Q, S, E, f]
      constructor
      · rintro ⟨j, ⟨hij_mem, hmate_fst⟩, rfl⟩
        have hadj : M.Adj (i, j) (mateM (i, j)) := hmate_adj hij_mem
        refine ⟨M.mem_edgeSet.mpr hadj, ?_⟩
        rcases hi with hic | hic
        · refine ⟨(i, j), mateM (i, j), hic, ?_, rfl⟩
          simpa [other, hic] using hmate_fst
        · have hic_ne : i.1 ≠ c := by omega
          refine ⟨mateM (i, j), (i, j), ?_, hic, Sym2.eq_swap⟩
          simpa [other, hic_ne] using hmate_fst
      · rintro ⟨he_mem, u, v, hu1, hv1, rfl⟩
        have hadj : M.Adj u v := M.mem_edgeSet.mp he_mem
        rcases hi with hic | hic
        · have hui : u.1 = i := Fin.ext (by omega)
          let j : Fin n := u.2
          have huj : (i, j) = u := Prod.ext hui.symm rfl
          have hij_mem : (i, j) ∈ M.verts := huj ▸ M.edge_vert hadj
          have hmuv : mateM (i, j) = v := hmate_unique (huj ▸ hadj)
          refine ⟨j, ⟨hij_mem, ?_⟩, ?_⟩
          · simp [hmuv, hv1, other, hic]
          · rw [hmuv, huj]
        · have hvi : v.1 = i := Fin.ext (by omega)
          let j : Fin n := v.2
          have hvj : (i, j) = v := Prod.ext hvi.symm rfl
          have hij_mem : (i, j) ∈ M.verts := hvj ▸ M.edge_vert hadj.symm
          have hmvu : mateM (i, j) = u := hmate_unique (hvj ▸ hadj.symm)
          have hic_ne : i.1 ≠ c := by omega
          refine ⟨j, ⟨hij_mem, ?_⟩, ?_⟩
          · simp [hmvu, hu1, other, hic_ne]
          · rw [hmvu, hvj, Sym2.eq_swap]
    have hinj : Set.InjOn f (S : Set (Fin n)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Q, S] at hj₁ hj₂
      rcases Sym2.eq_iff.mp heq with ⟨heq1, _⟩ | ⟨heq1, _⟩
      · exact congrArg Prod.snd heq1
      · have hcontra : i.1 = other := by
          calc
            i.1 = (i, j₁).1.1 := rfl
            _ = (mateM (i, j₂)).1.1 := by rw [heq1]
            _ = other := hj₂.2
        exact absurd hcontra hne_other
    change Even S.card
    rw [← Set.ncard_coe_finset, ← hinj.ncard_image, hImg]
    exact hM_even c hc
  have hQ_even : ∀ i : Fin m, Even (Q i).card := by
    intro i
    let Qv : Finset (Fin n) := (Q i).filter fun j ↦ (mateM (i, j)).1 = i
    let Ql : Finset (Fin n) := (Q i).filter fun j ↦ (mateM (i, j)).1.1 + 1 = i.1
    let Qr : Finset (Fin n) := (Q i).filter fun j ↦ i.1 + 1 = (mateM (i, j)).1.1
    have hQv_even : Even Qv.card := by
      refine even_card_of_involution Qv (fun j ↦ (mateM (i, j)).2) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hjQ, hfst⟩ := Finset.mem_filter.mp hj
        have hij_mem : (i, j) ∈ M.verts := (Finset.mem_filter.mp hjQ).2
        have hij_eq : (i, (mateM (i, j)).2) = mateM (i, j) := Prod.ext hfst.symm rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact hij_eq ▸ hmate_mem hij_mem
        · rw [hij_eq, hmate_invol]
      · intro j hj
        have hfst := (Finset.mem_filter.mp hj).2
        have hij_eq : (i, (mateM (i, j)).2) = mateM (i, j) := Prod.ext hfst.symm rfl
        rw [hij_eq, hmate_invol]
      · intro j hj heq
        obtain ⟨hjQ, hfst⟩ := Finset.mem_filter.mp hj
        have hij_mem : (i, j) ∈ M.verts := (Finset.mem_filter.mp hjQ).2
        exact hmate_ne hij_mem (Prod.ext hfst heq)
    have hQl_even : Even Ql.card := by
      by_cases hi0 : i.1 = 0
      · have hQl_empty : Ql = ∅ := by
          ext j
          simp only [Ql, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          omega
        simp [hQl_empty]
      · have hQl_eq : Ql = (Q i).filter fun j ↦
            (mateM (i, j)).1.1 = if i.1 = i.1 - 1 then (i.1 - 1) + 1 else i.1 - 1 := by
          ext j
          simp only [Ql, Finset.mem_filter]
          have hne : i.1 ≠ i.1 - 1 := by omega
          simp only [hne, ↓reduceIte]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        rw [hQl_eq]
        exact heven_cross (i.1 - 1) (by omega) i (Or.inr (by omega))
    have hQr_even : Even Qr.card := by
      by_cases him : i.1 + 1 < m
      · have hQr_eq : Qr = (Q i).filter fun j ↦
            (mateM (i, j)).1.1 = if i.1 = i.1 then i.1 + 1 else i.1 := by
          ext j
          simp only [Qr, Finset.mem_filter, ↓reduceIte]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩
        rw [hQr_eq]
        exact heven_cross i.1 him i (Or.inl rfl)
      · have hQr_empty : Qr = ∅ := by
          ext j
          simp only [Qr, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h2
          have hlt := (mateM (i, j)).1.2
          omega
        simp [hQr_empty]
    have hQ_union : Q i = (Qv ∪ Ql) ∪ Qr := by
      ext j
      simp only [Qv, Ql, Qr, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hjQ
        have hij_mem : (i, j) ∈ M.verts := (Finset.mem_filter.mp hjQ).2
        have hadj := M.adj_sub (hmate_adj hij_mem)
        rw [boxProd_adj] at hadj
        rcases hadj with ⟨hadj_col, _⟩ | ⟨_, hfst⟩
        · rcases pathGraph_adj.mp hadj_col with hstep | hstep
          · exact Or.inr ⟨hjQ, hstep⟩
          · exact Or.inl (Or.inr ⟨hjQ, hstep⟩)
        · exact Or.inl (Or.inl ⟨hjQ, hfst.symm⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hdisj1 : Disjoint Qv Ql := by
      rw [Finset.disjoint_left]
      intro j hjv hjl
      have h1 := (Finset.mem_filter.mp hjv).2
      have h2 := (Finset.mem_filter.mp hjl).2
      rw [h1] at h2
      omega
    have hdisj2 : Disjoint (Qv ∪ Ql) Qr := by
      rw [Finset.disjoint_left]
      intro j hjvl hjr
      have h2 := (Finset.mem_filter.mp hjr).2
      rcases Finset.mem_union.mp hjvl with hjv | hjl
      · have h1 := (Finset.mem_filter.mp hjv).2
        rw [h1] at h2
        omega
      · have h1 := (Finset.mem_filter.mp hjl).2
        omega
    have hQ_card : (Q i).card = Qv.card + Ql.card + Qr.card := by
      rw [hQ_union, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    rw [hQ_card]
    obtain ⟨a, ha⟩ := hQv_even
    obtain ⟨b, hb⟩ := hQl_even
    obtain ⟨c, hc⟩ := hQr_even
    exact ⟨a + b + c, by omega⟩
  have hex_uncov : ∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ D.filter (· ∉ M.verts) := by
    intro i
    have hnot_univ : Q i ≠ Finset.univ := by
      intro heq
      have hcard_Q : (Q i).card = n := by rw [heq, Finset.card_univ, Fintype.card_fin]
      have hQe := hQ_even i
      rw [hcard_Q] at hQe
      exact (Nat.not_even_iff_odd.mpr hn_odd) hQe
    have hex_j : ∃ j : Fin n, j ∉ Q i := by
      by_contra hall
      push Not at hall
      apply hnot_univ
      ext j
      simp [hall j]
    obtain ⟨j, hjQ⟩ := hex_j
    have hj_not_verts : (i, j) ∉ M.verts := by
      intro hmem
      exact hjQ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
    have hj_D : (i, j) ∈ D := by
      by_contra hnD
      exact hj_not_verts (hDc_sub hnD)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj_D, hj_not_verts⟩⟩
  let g : Fin m → Fin m × Fin n := fun i ↦ (i, (hex_uncov i).choose)
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ congrArg Prod.fst h
  have hnot_verts_ge : m ≤ (D.filter (· ∉ M.verts)).card := by
    calc
      m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
      _ = ((Finset.univ : Finset (Fin m)).image g).card :=
        (Finset.card_image_of_injective Finset.univ hg_inj).symm
      _ ≤ (D.filter (· ∉ M.verts)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ (hex_uncov i).choose_spec)
  have hverts_eq : (D.filter (· ∈ M.verts)).card = (Finset.univ \ D).card := by
    refine Finset.card_bij (fun x _ ↦ mateM x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxD, hxM⟩ := Finset.mem_filter.mp hx
      have hbip := hM_bip (hmate_adj hxM)
      have hnD : mateM x ∉ D := by
        rcases hbip with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd (Finset.mem_coe.mpr hxD) h1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnD⟩
    · intro x₁ _ x₂ _ heq
      rw [← hmate_invol x₁, ← hmate_invol x₂, heq]
    · intro y hy
      have hy_nD : y ∉ D := (Finset.mem_sdiff.mp hy).2
      have hyM : y ∈ M.verts := hDc_sub hy_nD
      have hbip := hM_bip (hmate_adj hyM)
      have hmD : mateM y ∈ D := by
        rcases hbip with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (Finset.mem_coe.mp h1) hy_nD
        · exact Finset.mem_coe.mp h2
      exact ⟨mateM y, Finset.mem_filter.mpr ⟨hmD, hmate_mem hyM⟩, hmate_invol y⟩
  have hsdiff_card : (Finset.univ \ D).card = m * n - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hD_le : D.card ≤ m * n :=
    (Finset.card_le_univ D).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  have hD_split : (D.filter (· ∈ M.verts)).card + (D.filter (· ∉ M.verts)).card = D.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      ∑ x ∈ D, ((if x ∈ M.verts then 1 else 0) + if x ∉ M.verts then 1 else 0) =
          ∑ _x ∈ D, 1 := Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ M.verts <;> simp [hx]
      _ = D.card := by simp
  omega

/-- Odd-order case of Theorem 10: for odd integers `1 ≤ m ≤ n`,
`(pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = (m * (n + 1)) / 2`. -/
theorem theorem_nxm_odd {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hm_odd : Odd m)
    (hn_odd : Odd n) :
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = (m * (n + 1)) / 2 := by
  classical
  obtain ⟨k, rfl⟩ := hn_odd
  have hceil : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := ceil_half_odd
  have hdiv : (m * (2 * k + 1 + 1)) / 2 = m * (k + 1) := by
    rw [show m * (2 * k + 1 + 1) = 2 * (m * (k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  by_cases hm1 : m = 1
  · subst hm1
    rw [kLimitedDominationNumber_pathGraph_one_boxProd, hceil]
  have hm3 : 3 ≤ m := by
    obtain ⟨a, rfl⟩ := hm_odd
    omega
  have hn3 : 3 ≤ 2 * k + 1 := by omega
  refine le_antisymm ?_ ?_
  · have hle := kLimitedDominationNumber_boxProd_le_right (pathGraph m) (pathGraph (2 * k + 1)) 1
    rw [kLimitedDominationNumber_pathGraph_one, Fintype.card_fin, hceil,
      mul_comm (k + 1) m] at hle
    exact hle
  · obtain ⟨D, hD, hcard⟩ :=
      (pathGraph m □ pathGraph (2 * k +
        1)).exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber 1
    suffices hlb : m * (2 * k + 1) + m ≤ 2 * D.card by
      have hm_eq : m * (2 * k + 1) + m = 2 * (m * (k + 1)) := by ring
      rw [← hcard]
      omega
    by_cases hno_row : ∀ Q : ((pathGraph m □ pathGraph (2 * k + 1)).induce
        (D : Set (Fin m × Fin (2 * k + 1)))ᶜ).ConnectedComponent,
        ¬ ∀ j : Fin (2 * k + 1), ∃ i : Fin m, (i, j) ∈ Subtype.val '' Q.supp
    · exact card_ge_of_no_component_meets_all_rows hm3 hn3 ⟨k, rfl⟩ hD hno_row
    · push Not at hno_row
      obtain ⟨Q₀, hQ₀_all⟩ := hno_row
      obtain ⟨a₁, b₁, a₂, b₂, ha₁b₁, _, hsupp₀, hmin₀⟩ := lemma_grid_components hD Q₀
      have hIcc₂_univ : Finset.Icc a₂ b₂ = Finset.univ := by
        ext j
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := hQ₀_all j
        rw [hsupp₀] at hi
        exact Finset.mem_coe.mp hi.2
      have hIcc₂_card : (Finset.Icc a₂ b₂).card = 2 * k + 1 := by
        rw [hIcc₂_univ, Finset.card_univ, Fintype.card_fin]
      have hIcc₁_le : (Finset.Icc a₁ b₁).card ≤ 2 := by
        rw [hIcc₂_card] at hmin₀
        omega
      let e := boxProdComm (pathGraph m) (pathGraph (2 * k + 1))
      let D' : Finset (Fin (2 * k + 1) × Fin m) := D.image e
      have hD'_coe : (D' : Set (Fin (2 * k + 1) × Fin m)) =
          e '' (D : Set (Fin m × Fin (2 * k + 1))) := by
        simp [D']
      have hD' : (pathGraph (2 * k + 1) □ pathGraph m).IsKLimitedDominatingSet 1
          (D' : Set (Fin (2 * k + 1) × Fin m)) := by
        rw [hD'_coe]
        exact (e.isKLimitedDominatingSet_image_iff 1 _).mpr hD
      have hno_col' : ∀ Q' : ((pathGraph (2 * k + 1) □ pathGraph m).induce
          (D' : Set (Fin (2 * k + 1) × Fin m))ᶜ).ConnectedComponent,
          ¬ ∀ i : Fin m, ∃ j : Fin (2 * k + 1), (j, i) ∈ Subtype.val '' Q'.supp := by
        intro Q' hQ'_all
        obtain ⟨c₁, d₁, c₂, d₂, hc₁d₁, _, hsupp', _⟩ := lemma_grid_components hD' Q'
        have hIcc'₂_univ : Finset.Icc c₂ d₂ = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨j, hj⟩ := hQ'_all i
          rw [hsupp'] at hj
          exact Finset.mem_coe.mp hj.2
        have hx_not : ∃ x : Fin m, x ∉ Finset.Icc a₁ b₁ := by
          by_contra hall
          push Not at hall
          have huniv : Finset.Icc a₁ b₁ = Finset.univ := by
            ext x
            simp [hall x]
          have hm_le2 : m ≤ 2 := by
            simpa [huniv, Finset.card_univ, Fintype.card_fin] using hIcc₁_le
          omega
        obtain ⟨x, hx_not⟩ := hx_not
        have hp_supp₀ : (a₁, c₁) ∈ Subtype.val '' Q₀.supp := by
          rw [hsupp₀, hIcc₂_univ]
          exact ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩),
            Finset.mem_coe.mpr (Finset.mem_univ c₁)⟩
        have hp_supp' : (c₁, a₁) ∈ Subtype.val '' Q'.supp := by
          rw [hsupp', hIcc'₂_univ]
          exact ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hc₁d₁⟩),
            Finset.mem_coe.mpr (Finset.mem_univ a₁)⟩
        have hx_supp' : (c₁, x) ∈ Subtype.val '' Q'.supp := by
          rw [hsupp', hIcc'₂_univ]
          exact ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hc₁d₁⟩),
            Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        obtain ⟨qp', hqp'_supp, hqp'_val⟩ := hp_supp'
        obtain ⟨qx', hqx'_supp, hqx'_val⟩ := hx_supp'
        have hreach' : ((pathGraph (2 * k + 1) □ pathGraph m).induce
            (D' : Set (Fin (2 * k + 1) × Fin m))ᶜ).Reachable qp' qx' := by
          rw [← ConnectedComponent.eq]
          rw [ConnectedComponent.mem_supp_iff] at hqp'_supp hqx'_supp
          exact hqp'_supp.trans hqx'_supp.symm
        let f_hom : ((pathGraph (2 * k + 1) □ pathGraph m).induce
              (D' : Set (Fin (2 * k + 1) × Fin m))ᶜ) →g
            ((pathGraph m □ pathGraph (2 * k + 1)).induce
              (D : Set (Fin m × Fin (2 * k + 1)))ᶜ) :=
          { toFun := fun q ↦ ⟨e.symm q.1, fun hmemD ↦
              q.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨e.symm q.1, Finset.mem_coe.mp hmemD, e.apply_symm_apply q.1⟩))⟩
            map_rel' := fun huv ↦ e.symm.map_rel_iff.mpr huv }
        have hreach : ((pathGraph m □ pathGraph (2 * k + 1)).induce
            (D : Set (Fin m × Fin (2 * k + 1)))ᶜ).Reachable (f_hom qp') (f_hom qx') := by
          obtain ⟨w'⟩ := hreach'
          exact ⟨w'.map f_hom⟩
        obtain ⟨qp₀, hqp₀_supp, hqp₀_val⟩ := hp_supp₀
        have hqp₀_eq : qp₀ = f_hom qp' := Subtype.ext (by
          change qp₀.1 = e.symm qp'.1
          rw [hqp₀_val, hqp'_val]
          rfl)
        have hqx_supp₀ : f_hom qx' ∈ Q₀.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hqp₀_supp ⊢
          exact (ConnectedComponent.sound hreach).symm.trans (hqp₀_eq ▸ hqp₀_supp)
        have hx_supp₀ : (x, c₁) ∈ Subtype.val '' Q₀.supp := by
          refine ⟨f_hom qx', hqx_supp₀, ?_⟩
          change e.symm qx'.1 = (x, c₁)
          rw [hqx'_val]
          rfl
        rw [hsupp₀] at hx_supp₀
        exact hx_not (Finset.mem_coe.mp hx_supp₀.1)
      have hlb' := card_ge_of_no_component_meets_all_rows hn3 hm3 hm_odd hD' hno_col'
      have hD'_card : D'.card = D.card := Finset.card_image_of_injective D e.injective
      rw [hD'_card] at hlb'
      nlinarith

/-- Ceiling form of the odd-order case of Theorem 10: for odd integers
`1 ≤ m ≤ n`, `(pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = m * ⌈(n : ℝ) / 2⌉₊`. -/
theorem theorem_nxm_eq_mul_ceil_of_odd {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hm_odd : Odd m)
    (hn_odd : Odd n) :
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 = m * ⌈(n : ℝ) / 2⌉₊ := by
  rw [theorem_nxm_odd hm hmn hm_odd hn_odd]
  obtain ⟨k, rfl⟩ := hn_odd
  rw [ceil_half_odd, show m * (2 * k + 1 + 1) = 2 * (m * (k + 1)) by ring,
    Nat.mul_div_cancel_left _ (by omega)]

/-- **Theorem 10**: For all integers `1 ≤ m ≤ n`,
`(pathGraph m □ pathGraph n).kLimitedDominationNumber 1` equals `(m * n) / 2` if `m` or `n` is
even, and `(m * (n + 1)) / 2` if `m` and `n` are both odd. -/
theorem theorem_nxm {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (pathGraph m □ pathGraph n).kLimitedDominationNumber 1 =
      if Even m ∨ Even n then (m * n) / 2 else (m * (n + 1)) / 2 := by
  split_ifs with heven
  · exact lemma_grid_even hm (by omega) heven
  · rw [not_or] at heven
    exact theorem_nxm_odd hm hmn (Nat.not_even_iff_odd.mp heven.1)
      (Nat.not_even_iff_odd.mp heven.2)

/- Non-vacuity witness for `theorem_nxm` on the odd-by-odd `5 × 5` grid graph:
`(pathGraph 5 □ pathGraph 5).kLimitedDominationNumber 1 = 15`. -/
example : (pathGraph 5 □ pathGraph 5).kLimitedDominationNumber 1 = 15 := by
  exact (theorem_nxm_odd (by decide) (by decide) ⟨2, rfl⟩ ⟨2, rfl⟩).trans (by decide)

end GeneralGrid

end Papers.arxiv_2606_22428
