module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gabriel Gutierrez Alva, Jorge Luis
   Neira Riveros, "Distance-k Domination Number in Triangular Matchstick Graphs",
   arXiv:2605.30655, https://arxiv.org/abs/2605.30655. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30655.Defs

/-!
# Refutation of the Literal Pattern Formula and Harris et al. Upper Bounds

Formalizes the discussion and refutation of the classical and distance-$2$ domination upper
bounds of Harris et al., together with the erratum in the printed periodic pattern formula
$P_{k+1,1}$, the ball-packing lower bound, explicit $T_7$ ($9$-vertex) and $T_{21}$
($46$-vertex) dominating covers, and the degree-$6$ tiling junction vertices in $T_{21}$ and
$T_{57}$.

## Main declarations

- `Papers.arxiv_2605_30655.seven_zero_not_mem_literalPattern_one`,
  `Papers.arxiv_2605_30655.not_isDistDominatingSet_literalPattern`: disproof of the literal
  printed formula for $P_{k+1,1}$.
- `Papers.arxiv_2605_30655.harris_lemma_3_1_mul_le`,
  `Papers.arxiv_2605_30655.harris_lemma_3_1_div_ceil_le`,
  `Papers.arxiv_2605_30655.harris_lemma_3_1_nat_ceil_le`: ball-packing lower bound on
  $\gamma_k(T_d)$.
- `Papers.arxiv_2605_30655.harris_thm_4_2_counterexample_63`,
  `Papers.arxiv_2605_30655.not_harris_thm_4_2`,
  `Papers.arxiv_2605_30655.harris_thm_4_2_lt_of_nine_le`,
  `Papers.arxiv_2605_30655.exists_harris_thm_4_2_asymptotic_contradiction`: concrete ($d = 63$)
  and asymptotic ($q \ge 9$) refutations of Harris et al.'s classical domination upper bound.
- `Papers.arxiv_2605_30655.harris_thm_4_3_counterexample_285`,
  `Papers.arxiv_2605_30655.not_harris_thm_4_3`,
  `Papers.arxiv_2605_30655.harris_thm_4_3_lt_of_fifteen_le`,
  `Papers.arxiv_2605_30655.exists_harris_thm_4_3_asymptotic_contradiction`: concrete ($d = 285$)
  and asymptotic ($q \ge 15$) refutations of Harris et al.'s distance-$2$ domination upper bound.
- `Papers.arxiv_2605_30655.patternCover7`,
  `Papers.arxiv_2605_30655.dominationNumber_triangularGridGraph_seven_le`,
  `Papers.arxiv_2605_30655.patternCover21`,
  `Papers.arxiv_2605_30655.dominationNumber_triangularGridGraph_twentyOne_le`,
  `Papers.arxiv_2605_30655.fourteen_seven_interior_twentyOne`,
  `Papers.arxiv_2605_30655.thirtyEight_nineteen_interior_fiftySeven`: explicit pattern covers
  for $T_7$ ($9$ vertices) and $T_{21}$ ($46$ vertices) and the degree-$6$ junction vertices.

## Source correspondence

- `sections/intro.tex` (lines 52–79): cited Harris et al.
  Theorems 4.2 and 4.3.
- `sections/1_correction/reason.tex`: printed $P_{k+1,1}$
  formula, $T_7$ and $T_{21}$ covers, degree-$6$ junction at $T_{21}$ and $T_{57}$, and
  concrete/asymptotic contradiction via Harris et al. Lemma 3.1.

## Formalization Notes

In `sections/1_correction/reason.tex:12`, $P_{k+1,1}$ is printed with coefficient $ky$ instead of
$(k+1)y$ in the first coordinate (`literalPattern`). Here we prove that `literalPattern k` is
not distance-$k$ dominating for any $k \ge 1$, while `domPattern k` in `Defs.lean` repairs this
coefficient. We also formally refute the two cited Harris et al. upper bounds.
-/

public section

namespace Papers.arxiv_2605_30655

open Combinatorics.Grid

/-! ### 1. Refutation of the Literal Pattern Formula $P_{k+1, 1}$ -/

/-- The point $(7, 0)$ does not belong to the literal printed pattern `literalPattern 1`. -/
theorem seven_zero_not_mem_literalPattern_one :
    ((7 : ℤ), (0 : ℤ)) ∉ literalPattern 1 := by
  rw [mem_literalPattern]
  rintro ⟨x, y, h1, h2⟩
  omega

/-- For every $k \ge 1$, the literal printed pattern `literalPattern k` fails to be a
distance-$k$ dominating set of the infinite triangular lattice $T_\infty$. -/
theorem not_isDistDominatingSet_literalPattern (k : ℕ) (hk : 1 ≤ k) :
    ¬ SimpleGraph.triangularLatticeGraph.IsDistDominatingSet k (literalPattern k) := by
  intro h
  obtain ⟨p, hp, hdist⟩ := h ((k : ℤ) + 1, (k : ℤ) + 1)
  rw [mem_literalPattern] at hp
  obtain ⟨x, y, hp1, hp2⟩ := hp
  have hr : SimpleGraph.triangularLatticeGraph.Reachable ((k : ℤ) + 1, (k : ℤ) + 1) p :=
    SimpleGraph.connected_triangularLatticeGraph.preconnected _ _
  rw [← hr.coe_dist_eq_edist, SimpleGraph.triangularLatticeGraph_dist_eq_triangularDist] at hdist
  have hd : triangularDist p ((k : ℤ) + 1, (k : ℤ) + 1) ≤ k := by
    rw [triangularDist_comm]
    exact Nat.cast_le.mp hdist
  rw [triangularDist_def, Prod.mk_sub_mk, triangularNorm_le_iff] at hd
  dsimp only at hd
  have hsum : p.1 + p.2 = (3 * (k : ℤ) + 1) * (x + y) := by rw [hp1, hp2]; ring
  have hdiff : p.1 - p.2 = ((k : ℤ) + 1) * (x - y) := by rw [hp1, hp2]; ring
  have hsum_bd : 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 4 * (k : ℤ) + 2 := by omega
  have hxy_pos : 0 < x + y := by nlinarith
  have hxy_lt : x + y < 2 := by nlinarith
  have hxy : x + y = 1 := by omega
  have hne : x - y ≠ 0 := by omega
  have habs_ge : 1 ≤ (x - y).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
  have hdiff_abs : (p.1 - p.2).natAbs = (k + 1) * (x - y).natAbs := by
    rw [hdiff]
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hk1, Int.natAbs_mul, Int.natAbs_natCast]
  have hbd3 : (p.1 - p.2).natAbs ≤ k := by omega
  nlinarith

/-! ### 2. Ball-Packing Lower Bound -/

/-- Ball-packing lower bound on $\gamma_k(T_d)$: $(d + 1)(d + 2) \le 2 D_k \gamma_k(T_d)$. -/
theorem harris_lemma_3_1_mul_le (d k : ℕ) :
    (d + 1) * (d + 2) ≤ 2 * domRadiusSize k * (triangularGridGraph d).distDomNum k := by
  classical
  obtain ⟨S, hS, hcard⟩ := (triangularGridGraph d).exists_isDistDominatingSet_card_eq_distDomNum k
  have hcov : (Finset.univ : Finset (TriangularVertex d)).image toLat ⊆
      S.biUnion fun u ↦ triangularBall (toLat u) k := by
    intro q hq
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u, huS, hvu⟩ := hS v
    rw [triangularGridGraph_edist_eq_triangularDist, Nat.cast_le, triangularDist_comm] at hvu
    exact Finset.mem_biUnion.mpr ⟨u, huS, mem_triangularBall.mpr hvu⟩
  have hcard_le : Fintype.card (TriangularVertex d) ≤
      domRadiusSize k * (triangularGridGraph d).distDomNum k := by
    calc Fintype.card (TriangularVertex d)
        = (Finset.univ : Finset (TriangularVertex d)).card := Finset.card_univ.symm
      _ = ((Finset.univ : Finset (TriangularVertex d)).image toLat).card :=
          (Finset.card_image_of_injective Finset.univ (toLat_injective d)).symm
      _ ≤ (S.biUnion fun u ↦ triangularBall (toLat u) k).card := Finset.card_le_card hcov
      _ ≤ ∑ u ∈ S, (triangularBall (toLat u) k).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ S, domRadiusSize k :=
          Finset.sum_congr rfl fun u _ ↦ card_triangularBall (toLat u) k
      _ = S.card * domRadiusSize k := by simp
      _ = domRadiusSize k * (triangularGridGraph d).distDomNum k := by rw [hcard, mul_comm]
  calc (d + 1) * (d + 2)
      = 2 * Fintype.card (TriangularVertex d) := (two_mul_card_triangularVertex d).symm
    _ ≤ 2 * (domRadiusSize k * (triangularGridGraph d).distDomNum k) :=
        Nat.mul_le_mul_left 2 hcard_le
    _ = 2 * domRadiusSize k * (triangularGridGraph d).distDomNum k := (mul_assoc _ _ _).symm

/-- Integer-division ceiling form of the ball-packing lower bound on $\gamma_k(T_d)$. -/
theorem harris_lemma_3_1_div_ceil_le (d k : ℕ) :
    ((d + 1) * (d + 2) + (2 * domRadiusSize k - 1)) / (2 * domRadiusSize k) ≤
      (triangularGridGraph d).distDomNum k := by
  have hpos : 0 < domRadiusSize k := domRadiusSize_pos k
  have hmul := harris_lemma_3_1_mul_le d k
  have hlt : (d + 1) * (d + 2) + (2 * domRadiusSize k - 1) <
      2 * domRadiusSize k * ((triangularGridGraph d).distDomNum k + 1) := by
    have heq : 2 * domRadiusSize k * ((triangularGridGraph d).distDomNum k + 1) =
        2 * domRadiusSize k * (triangularGridGraph d).distDomNum k + 2 * domRadiusSize k := by
      ring
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- Real ceiling form of the ball-packing lower bound:
$\lceil (d + 1)(d + 2) / (2 D_k) \rceil \le \gamma_k(T_d)$. -/
theorem harris_lemma_3_1_nat_ceil_le (d k : ℕ) :
    Nat.ceil (((d + 1 : ℝ) * (d + 2)) / (2 * (domRadiusSize k : ℝ))) ≤
      (triangularGridGraph d).distDomNum k := by
  rw [Nat.ceil_le]
  have hpos : (0 : ℝ) < 2 * (domRadiusSize k : ℝ) := by
    have hk : (0 : ℝ) < (domRadiusSize k : ℝ) := by exact_mod_cast domRadiusSize_pos k
    positivity
  rw [div_le_iff₀ hpos]
  have hmul : (((d + 1) * (d + 2) : ℕ) : ℝ) ≤
      ((2 * domRadiusSize k * (triangularGridGraph d).distDomNum k : ℕ) : ℝ) := by
    exact_mod_cast harris_lemma_3_1_mul_le d k
  push_cast at hmul
  linarith

/-! ### 3. Refutations of Harris et al.'s Classical and Distance-$2$ Upper Bounds -/

/-- Counterexample at $d = 63$ ($q = 9$, $\beta = 0$): $\gamma(T_{63}) \ge 298 > 297 =
3 \cdot 9 \cdot 11$. -/
theorem harris_thm_4_2_counterexample_63 :
    298 ≤ (triangularGridGraph 63).dominationNumber ∧
      3 * 9 * (9 + 2) < (triangularGridGraph 63).dominationNumber := by
  have h := harris_lemma_3_1_mul_le 63 1
  rw [domRadiusSize_one, SimpleGraph.distDomNum_one] at h
  omega

/-- Refutation of Harris et al.'s claimed classical domination upper bound for
$T_{7q + \beta}$. -/
theorem not_harris_thm_4_2 :
    ¬ (∀ q : ℕ, 1 ≤ q → ∀ β : ℕ, β ≤ 6 →
      (triangularGridGraph (7 * q + β)).dominationNumber ≤
        if β = 0 then 3 * q * (q + 2) else 3 * (q + 1) * (q + 3)) := by
  intro h
  have h63 := h 9 (by omega) 0 (by omega)
  change (triangularGridGraph 63).dominationNumber ≤ 3 * 9 * (9 + 2) at h63
  have hce := harris_thm_4_2_counterexample_63.2
  omega

/-- For every $q \ge 9$, the ball-packing lower bound on $\gamma(T_{7q})$ strictly exceeds
$3q(q + 2)$. -/
theorem harris_thm_4_2_lt_of_nine_le (q : ℕ) (hq : 9 ≤ q) :
    3 * q * (q + 2) < (triangularGridGraph (7 * q)).dominationNumber := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := harris_lemma_3_1_mul_le (7 * (9 + m)) 1
  rw [domRadiusSize_one, SimpleGraph.distDomNum_one] at h
  have hlt : 14 * (3 * (9 + m) * (9 + m + 2)) < (7 * (9 + m) + 1) * (7 * (9 + m) + 2) := by
    have hid : (7 * (9 + m) + 1) * (7 * (9 + m) + 2) =
        14 * (3 * (9 + m) * (9 + m + 2)) + 7 * m ^ 2 + 63 * m + 2 := by ring
    omega
  nlinarith only [h, hlt]

/-- Asymptotic contradiction for Harris et al.'s classical domination upper bound: for all
sufficiently large $q$ (indeed all $q \ge 9$), $\gamma(T_{7q}) > 3q(q + 2)$. -/
theorem exists_harris_thm_4_2_asymptotic_contradiction :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      3 * q * (q + 2) < (triangularGridGraph (7 * q)).dominationNumber :=
  ⟨9, by omega, harris_thm_4_2_lt_of_nine_le⟩

/-- Counterexample at $d = 285$ ($q = 15$, $\beta = 0$): $\gamma_2(T_{285}) \ge 2161 > 2160 =
9 \cdot 15 \cdot 16$. -/
theorem harris_thm_4_3_counterexample_285 :
    2161 ≤ (triangularGridGraph 285).distDomNum 2 ∧
      9 * 15 * (15 + 1) < (triangularGridGraph 285).distDomNum 2 := by
  have h := harris_lemma_3_1_mul_le 285 2
  rw [domRadiusSize_two] at h
  omega

/-- Refutation of Harris et al.'s claimed distance-$2$ domination upper bound for
$T_{19q + \beta}$. -/
theorem not_harris_thm_4_3 :
    ¬ (∀ q : ℕ, 1 ≤ q → ∀ β : ℕ, β ≤ 18 →
      (triangularGridGraph (19 * q + β)).distDomNum 2 ≤
        if β = 0 then 9 * q * (q + 1) else 9 * (q + 1) * (q + 2)) := by
  intro h
  have h285 := h 15 (by omega) 0 (by omega)
  change (triangularGridGraph 285).distDomNum 2 ≤ 9 * 15 * (15 + 1) at h285
  have hce := harris_thm_4_3_counterexample_285.2
  omega

/-- For every $q \ge 15$, the ball-packing lower bound on $\gamma_2(T_{19q})$ strictly exceeds
$9q(q + 1)$. -/
theorem harris_thm_4_3_lt_of_fifteen_le (q : ℕ) (hq : 15 ≤ q) :
    9 * q * (q + 1) < (triangularGridGraph (19 * q)).distDomNum 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := harris_lemma_3_1_mul_le (19 * (15 + m)) 2
  rw [domRadiusSize_two] at h
  have hlt : 38 * (9 * (15 + m) * (15 + m + 1)) <
      (19 * (15 + m) + 1) * (19 * (15 + m) + 2) := by
    have hid : (19 * (15 + m) + 1) * (19 * (15 + m) + 2) =
        38 * (9 * (15 + m) * (15 + m + 1)) + 19 * m ^ 2 + 285 * m + 2 := by ring
    omega
  nlinarith only [h, hlt]

/-- Asymptotic contradiction for Harris et al.'s distance-$2$ domination upper bound: for all
sufficiently large $q$ (indeed all $q \ge 15$), $\gamma_2(T_{19q}) > 9q(q + 1)$. -/
theorem exists_harris_thm_4_3_asymptotic_contradiction :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      9 * q * (q + 1) < (triangularGridGraph (19 * q)).distDomNum 2 :=
  ⟨15, by omega, harris_thm_4_3_lt_of_fifteen_le⟩

/-! ### 4. Explicit $T_7$ and $T_{21}$ Pattern Covers and Degree-$6$ Junctions -/

/-- Explicit $9$-vertex subset of `domPattern 1` covering $T_7$. -/
@[expose] def patternCover7 : Finset (ℤ × ℤ) :=
  {(4, -1), (0, 0), (7, 0), (3, 1), (6, 2), (2, 3), (5, 4), (8, 5), (7, 7)}

/-- Definitional unfolding of `patternCover7`. -/
lemma patternCover7_def :
    patternCover7 =
      {(4, -1), (0, 0), (7, 0), (3, 1), (6, 2), (2, 3), (5, 4), (8, 5), (7, 7)} := rfl

/-- The explicit pattern cover `patternCover7` has cardinality $9$. -/
theorem patternCover7_card : patternCover7.card = 9 := by
  rw [patternCover7_def]
  decide

/-- Every lattice point in `patternCover7` belongs to `domPattern 1`. -/
theorem patternCover7_subset_domPattern :
    (patternCover7 : Set (ℤ × ℤ)) ⊆ domPattern 1 := by
  intro p hp
  rw [Finset.mem_coe, patternCover7_def] at hp
  rw [mem_domPattern_iff_dvd, domRadiusSize_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mem_domPattern_one_near_bound {d : ℕ} (hd : (7 : ℤ) ∣ (d : ℤ))
    {u : TriangularVertex d} {p : ℤ × ℤ} (hp : p ∈ domPattern 1)
    (hdist : triangularDist (toLat u) p ≤ 1) :
    -1 ≤ p.2 ∧ p.2 ≤ (d : ℤ) ∧ -1 ≤ p.1 ∧ p.1 ≤ (d : ℤ) + 1 ∧ p.2 - 1 ≤ p.1 ∧
      (7 : ℤ) ∣ p.1 - 3 * p.2 := by
  rw [mem_domPattern_iff_dvd, domRadiusSize_one] at hp
  have hu := u.sum_le
  rw [triangularDist_def, Prod.mk_sub_mk, triangularNorm_le_iff] at hdist
  simp only [toLat_fst, toLat_snd] at hdist
  have hp2_ne : p.2 ≠ (d : ℤ) + 1 := by
    intro heq
    have h1 : p.1 = (d : ℤ) ∨ p.1 = (d : ℤ) + 1 := by omega
    obtain ⟨q, hq⟩ := hd
    rcases h1 with h1 | h1 <;> rw [h1, heq, hq] at hp <;> omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  simpa using hp

/-- Every vertex of $T_7$ lies within hexagonal distance $1$ of `patternCover7`. -/
theorem patternCover7_covers (u : TriangularVertex 7) :
    ∃ p ∈ patternCover7, triangularDist (toLat u) p ≤ 1 := by
  obtain ⟨p, hp_dom, hdist⟩ := exists_mem_domPattern_triangularDist_le 1 (toLat u)
  have hbd := mem_domPattern_one_near_bound (d := 7) (by decide) hp_dom hdist
  refine ⟨p, ?_, hdist⟩
  rw [patternCover7_def]
  rcases p with ⟨a, b⟩
  dsimp only at hbd
  rcases hbd with ⟨hb0, hb1, ha0, ha1, hba, ⟨m, hm⟩⟩
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The classical domination number of $T_7$ is at most $9$. -/
theorem dominationNumber_triangularGridGraph_seven_le :
    (triangularGridGraph 7).dominationNumber ≤ 9 := by
  rw [← SimpleGraph.distDomNum_one, ← patternCover7_card]
  exact distDomNum_triangularGridGraph_le_card_of_cover patternCover7 patternCover7_covers

private def t21RowList : ℤ → List ℤ
  | -1 => [4, 11, 18]
  | 0 => [0, 7, 14, 21]
  | 1 => [3, 10, 17]
  | 2 => [6, 13, 20]
  | 3 => [2, 9, 16]
  | 4 => [5, 12, 19]
  | 5 => [8, 15, 22]
  | 6 => [11, 18]
  | 7 => [7, 14, 21]
  | 8 => [10, 17]
  | 9 => [13, 20]
  | 10 => [9, 16]
  | 11 => [12, 19]
  | 12 => [15, 22]
  | 13 => [18]
  | 14 => [14, 21]
  | 15 => [17]
  | 16 => [20]
  | 17 => [16]
  | 18 => [19]
  | 19 => [22]
  | 21 => [21]
  | _ => []

private def mkRowEmb (b : ℤ) : ℤ ↪ ℤ × ℤ :=
  ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩

private lemma mkRowEmb_apply (b a : ℤ) : mkRowEmb b a = (a, b) := rfl

/-- Explicit $46$-vertex subset of `domPattern 1` covering $T_{21}$ (built row-wise from
$-1 \le b \le 21$). -/
def patternCover21 : Finset (ℤ × ℤ) :=
  (Finset.Icc (-1 : ℤ) 21).biUnion fun b ↦ (t21RowList b).toFinset.map (mkRowEmb b)

private lemma patternCover21_row_disjoint :
    (Finset.Icc (-1 : ℤ) 21 : Set ℤ).PairwiseDisjoint
      fun b ↦ (t21RowList b).toFinset.map (mkRowEmb b) := by
  intro b₁ _ b₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_map, List.mem_toFinset, mkRowEmb_apply] at hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := hp₁
  obtain ⟨_, _, heq⟩ := hp₂
  exact hne (congrArg Prod.snd heq).symm

/-- The explicit pattern cover `patternCover21` has cardinality $46$. -/
theorem patternCover21_card : patternCover21.card = 46 := by
  dsimp only [patternCover21]
  rw [Finset.card_biUnion patternCover21_row_disjoint]
  simp_rw [Finset.card_map]
  decide

/-- Membership characterization for `patternCover21`. -/
@[simp]
theorem mem_patternCover21_iff (p : ℤ × ℤ) :
    p ∈ patternCover21 ↔
      -1 ≤ p.2 ∧ p.2 ≤ 21 ∧ -1 ≤ p.1 ∧ p.1 ≤ 22 ∧ p.2 - 1 ≤ p.1 ∧
        (7 : ℤ) ∣ p.1 - 3 * p.2 := by
  dsimp only [patternCover21]
  rw [Finset.mem_biUnion]
  rcases p with ⟨a, b⟩
  dsimp only
  constructor
  · rintro ⟨y, hy, hp_row⟩
    simp only [Finset.mem_Icc] at hy
    simp only [Finset.mem_map, List.mem_toFinset, mkRowEmb_apply, Prod.mk.injEq] at hp_row
    obtain ⟨x, hx, hxa, hyb⟩ := hp_row
    have hall : ∀ y' ∈ Finset.Icc (-1 : ℤ) 21, ∀ x' ∈ t21RowList y',
        -1 ≤ x' ∧ x' ≤ 22 ∧ y' - 1 ≤ x' ∧ (7 : ℤ) ∣ x' - 3 * y' := by decide
    obtain ⟨h1, h2, h3, h4⟩ := hall y (Finset.mem_Icc.mpr hy) x hx
    rw [← hxa, ← hyb]
    exact ⟨hy.1, hy.2, h1, h2, h3, h4⟩
  · rintro ⟨hb0, hb1, ha0, ha1, hba, ⟨m, hm⟩⟩
    refine ⟨b, Finset.mem_Icc.mpr ⟨hb0, hb1⟩, ?_⟩
    simp only [Finset.mem_map, List.mem_toFinset, mkRowEmb_apply, Prod.mk.injEq]
    refine ⟨a, ?_, rfl, trivial⟩
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨
        b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨
        b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 ∨ b = 21 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [t21RowList, List.mem_cons, List.not_mem_nil, or_false]
        omega

/-- Every lattice point in `patternCover21` belongs to `domPattern 1`. -/
theorem patternCover21_subset_domPattern :
    (patternCover21 : Set (ℤ × ℤ)) ⊆ domPattern 1 := by
  intro p hp
  rw [Finset.mem_coe, mem_patternCover21_iff] at hp
  rw [mem_domPattern_iff_dvd, domRadiusSize_one]
  simpa using hp.2.2.2.2.2

/-- Every vertex of $T_{21}$ lies within hexagonal distance $1$ of `patternCover21`. -/
theorem patternCover21_covers (u : TriangularVertex 21) :
    ∃ p ∈ patternCover21, triangularDist (toLat u) p ≤ 1 := by
  obtain ⟨p, hp_dom, hdist⟩ := exists_mem_domPattern_triangularDist_le 1 (toLat u)
  have hbd := mem_domPattern_one_near_bound (d := 21) (by decide) hp_dom hdist
  exact ⟨p, (mem_patternCover21_iff p).mpr hbd, hdist⟩

/-- The classical domination number of $T_{21}$ is at most $46$ (induced by the corrected
pattern $P_{2,1}$, contrasting with Harris et al.'s claimed bound of $45$). -/
theorem dominationNumber_triangularGridGraph_twentyOne_le :
    (triangularGridGraph 21).dominationNumber ≤ 46 := by
  rw [← SimpleGraph.distDomNum_one, ← patternCover21_card]
  exact distDomNum_triangularGridGraph_le_card_of_cover patternCover21 patternCover21_covers

/-- The degree-$6$ tiling junction vertex $(14, 7)$ lies in `domPattern 1` and in
`patternCover21`. -/
theorem fourteen_seven_mem_domPattern_one :
    ((14 : ℤ), (7 : ℤ)) ∈ domPattern 1 ∧ ((14 : ℤ), (7 : ℤ)) ∈ patternCover21 := by
  refine ⟨?_, ?_⟩
  · rw [mem_domPattern_iff_dvd, domRadiusSize_one]
    decide
  · rw [mem_patternCover21_iff]
    decide

/-- The point $(14, 7) \in P_{2,1}$ is a strictly interior vertex of $T_{21}$ ($0 < 7 < 14 < 21$)
whose six grid neighbors at step $7$ all lie in $T_{21}$ and in `domPattern 1`. -/
theorem fourteen_seven_interior_twentyOne :
    (0 < (7 : ℕ) ∧ 7 < 14 ∧ 14 < 21) ∧
      ((14 : ℤ), (7 : ℤ)) ∈ Set.range (@toLat 21) ∧
      (∀ δ ∈ ({(7, 0), (-7, 0), (0, 7), (0, -7), (7, 7), (-7, -7)} : Finset (ℤ × ℤ)),
        ((14, 7) + δ) ∈ Set.range (@toLat 21) ∧ ((14, 7) + δ) ∈ domPattern 1) := by
  refine ⟨⟨by omega, by omega, by omega⟩, mem_range_toLat_iff.mpr (by omega), ?_⟩
  intro δ hδ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨mem_range_toLat_iff.mpr (by decide), ?_⟩ <;>
    · rw [mem_domPattern_iff_dvd, domRadiusSize_one]
      decide

/-- The degree-$6$ tiling junction vertex $(38, 19)$ lies in `domPattern 2` and is a strictly
interior vertex of $T_{57}$ ($0 < 19 < 38 < 57$) whose six grid neighbors at step $19$ all lie
in $T_{57}$ and in `domPattern 2`. -/
theorem thirtyEight_nineteen_interior_fiftySeven :
    ((38 : ℤ), (19 : ℤ)) ∈ domPattern 2 ∧
      (0 < (19 : ℕ) ∧ 19 < 38 ∧ 38 < 57) ∧
      ((38 : ℤ), (19 : ℤ)) ∈ Set.range (@toLat 57) ∧
      (∀ δ ∈ ({(19, 0), (-19, 0), (0, 19), (0, -19), (19, 19), (-19, -19)} : Finset (ℤ × ℤ)),
        ((38, 19) + δ) ∈ Set.range (@toLat 57) ∧ ((38, 19) + δ) ∈ domPattern 2) := by
  refine ⟨?_, ⟨by omega, by omega, by omega⟩, mem_range_toLat_iff.mpr (by omega), ?_⟩
  · rw [mem_domPattern_iff_dvd, domRadiusSize_two]
    decide
  · intro δ hδ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
    rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨mem_range_toLat_iff.mpr (by decide), ?_⟩ <;>
      · rw [mem_domPattern_iff_dvd, domRadiusSize_two]
        decide

end Papers.arxiv_2605_30655
