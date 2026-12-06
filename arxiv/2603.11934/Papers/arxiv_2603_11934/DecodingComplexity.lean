module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gabric, Wazed Imam, Lukas Janik
   Jones, Joe Sawada, "Decoding universal cycles for t-subsets and t-multisets by decoding
   bounded-weight de Bruijn sequences", arXiv:2603.11934 (v1), https://arxiv.org/abs/2603.11934v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11934.CountTDP
public import Papers.arxiv_2603_11934.FastNecklace
public import Papers.arxiv_2603_11934.BoundedUnranking

/-!
# Polynomial-Time and Polynomial-Space DP Decoding for $\mathcal{G}_k(n, w^\uparrow)$

Formalizes the polynomial-time and polynomial-space dynamic programming ranking and unranking
algorithms for the bounded-weight Granddaddy universal cycle $\mathcal{G}_k(n, w^\uparrow)$ from
Section 4 (`subset.tex`, lines 492 and 528) and Section 4.1 (`subset.tex`, lines 603–609) of
Gabric, Imam, Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean axioms.

All ranking and unranking routines are fully computable and avoid enumerating `karyStrings` or
`necklaces`, combining `dpCardLowerWeight` (`PrefixEnumeration`), `dpCountT` (`CountTDP`),
`isNecklaceFast`/`splitPFast`/`beta2Fast` (`DuvalNecklace`, `FastNecklace`), and binary search
over symbols (`BoundedUnranking`).

## Main declarations

- Fast first necklace and wraparound matching:
  `Papers.arxiv_2603_11934.firstActualNecklaceFast`,
  `Papers.arxiv_2603_11934.firstActualNecklaceFast_eq_firstActualNecklace`,
  `Papers.arxiv_2603_11934.boundedWraparoundFast`,
  `Papers.arxiv_2603_11934.boundedWraparoundFast_eq_boundedWraparound`,
  `Papers.arxiv_2603_11934.matchBoundedWraparoundFast`,
  `Papers.arxiv_2603_11934.matchBoundedWraparoundFast_eq`.
- DP ranking and complexity:
  `Papers.arxiv_2603_11934.boundedRankDP`,
  `Papers.arxiv_2603_11934.boundedRankDP_eq_boundedRank`,
  `Papers.arxiv_2603_11934.boundedRankDP_spec`,
  `Papers.arxiv_2603_11934.boundedRankDP_unique`,
  `Papers.arxiv_2603_11934.dpSpaceRank`,
  `Papers.arxiv_2603_11934.dpSpaceRank_le`,
  `Papers.arxiv_2603_11934.dpStepsRank`,
  `Papers.arxiv_2603_11934.dpStepsRank_le`,
  `Papers.arxiv_2603_11934.boundedRankDPSteps`,
  `Papers.arxiv_2603_11934.boundedRankDPSteps_le`,
  `Papers.arxiv_2603_11934.boundedRank_complexity`.
- DP unranking and complexity:
  `Papers.arxiv_2603_11934.smallestNeckCondDP`,
  `Papers.arxiv_2603_11934.smallestNeckCondDP_eq_smallestNeckCond`,
  `Papers.arxiv_2603_11934.smallestNeckDP`,
  `Papers.arxiv_2603_11934.smallestNeckDPQueries`,
  `Papers.arxiv_2603_11934.smallestNeckDP_eq_smallestNeckAlgo`,
  `Papers.arxiv_2603_11934.smallestNeckDP_eq_smallestNeck`,
  `Papers.arxiv_2603_11934.smallestNeckDPQueries_eq_smallestNeckAlgoQueries`,
  `Papers.arxiv_2603_11934.smallestNeckDPQueries_le`,
  `Papers.arxiv_2603_11934.smallestNeckDPQueries_le_clog`,
  `Papers.arxiv_2603_11934.boundedUnrankDP`,
  `Papers.arxiv_2603_11934.boundedUnrankDP_eq_boundedUnrank`,
  `Papers.arxiv_2603_11934.boundedUnrankDP_spec`,
  `Papers.arxiv_2603_11934.boundedRankDP_boundedUnrankDP`,
  `Papers.arxiv_2603_11934.boundedUnrankDP_boundedRankDP`,
  `Papers.arxiv_2603_11934.dpSpaceUnrank`,
  `Papers.arxiv_2603_11934.dpSpaceUnrank_le`,
  `Papers.arxiv_2603_11934.dpStepsUnrank`,
  `Papers.arxiv_2603_11934.dpStepsUnrank_le`,
  `Papers.arxiv_2603_11934.dpStepsUnrank_le_max`,
  `Papers.arxiv_2603_11934.boundedUnrankDPSteps`,
  `Papers.arxiv_2603_11934.boundedUnrankDPSteps_le`,
  `Papers.arxiv_2603_11934.boundedUnrankDPSteps_le_max`,
  `Papers.arxiv_2603_11934.boundedUnrank_complexity`,
  `Papers.arxiv_2603_11934.boundedUnrank_complexity_all`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`):
  - Section 4, Theorem (line 528): `boundedRankDP`, `dpSpaceRank_le`, `dpStepsRank_le`,
    `boundedRankDPSteps_le`, `boundedRank_complexity`.
  - Section 4.1, Theorem (lines 603–609): `boundedUnrankDP`, `dpSpaceUnrank_le`,
    `dpStepsUnrank_le`, `boundedUnrankDPSteps_le`, `boundedUnrank_complexity`.

## Formalization Notes

None in this module; see `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`) for compiled
statement notes.
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Fast first necklace and wraparound detection -/

/-- Direct linear-time construction of the lexicographically smallest necklace in
$\mathbf{N}_k(n, w^\uparrow)$ without enumerating necklaces: returns $\mathtt{1}^n$ when
$w \le n$, and `firstNecklace k n w` otherwise. -/
def firstActualNecklaceFast (k n w : ℕ) : List ℕ :=
  if w ≤ n then List.replicate n 1 else firstNecklace k n w

/-- Definitional unfolding of `firstActualNecklaceFast`. -/
theorem firstActualNecklaceFast_def (k n w : ℕ) :
    firstActualNecklaceFast k n w =
      if w ≤ n then List.replicate n 1 else firstNecklace k n w := by rfl

/-- For $1 < k$, $1 < n$, and $w < kn$, `firstActualNecklaceFast k n w` equals
`firstActualNecklace k n w`. -/
theorem firstActualNecklaceFast_eq_firstActualNecklace {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) :
    firstActualNecklaceFast k n w = firstActualNecklace k n w := by
  rw [firstActualNecklaceFast_def]
  by_cases hwn : w ≤ n
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hwn nh]
    exact (firstActualNecklace_eq_replicate_one hk.le hn.le hwn).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwn]
    exact (firstActualNecklace_eq_firstNecklace hn hk (by omega) hw).symm

/-- Direct linear-time construction of the $j$-th bounded wraparound string
$\mathtt{k}^{n-j} \mathtt{a}_1 \cdots \mathtt{a}_j$ using `firstActualNecklaceFast`. -/
def boundedWraparoundFast (k n w j : ℕ) : List ℕ :=
  List.replicate (n - j) k ++ (firstActualNecklaceFast k n w).take j

/-- Definitional unfolding of `boundedWraparoundFast`. -/
theorem boundedWraparoundFast_def (k n w j : ℕ) :
    boundedWraparoundFast k n w j =
      List.replicate (n - j) k ++ (firstActualNecklaceFast k n w).take j := by rfl

/-- For $1 < k$, $1 < n$, and $w < kn$, `boundedWraparoundFast k n w j` equals
`boundedWraparound k n w j`. -/
theorem boundedWraparoundFast_eq_boundedWraparound {k n w j : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) :
    boundedWraparoundFast k n w j = boundedWraparound k n w j := by
  rw [boundedWraparoundFast_def, boundedWraparound_def,
    firstActualNecklaceFast_eq_firstActualNecklace hk hn hw]

/-- Linear scan over $j \in \{0, \dots, n - 1\}$ testing whether $\mathbf{s}$ equals the $j$-th
bounded wraparound string `boundedWraparoundFast k n w j`. -/
def matchBoundedWraparoundFast (k n w : ℕ) (s : List ℕ) : Option ℕ :=
  (List.range n).find? (fun j ↦ decide (s = boundedWraparoundFast k n w j))

/-- Definitional unfolding of `matchBoundedWraparoundFast`. -/
theorem matchBoundedWraparoundFast_def (k n w : ℕ) (s : List ℕ) :
    matchBoundedWraparoundFast k n w s =
      (List.range n).find? (fun j ↦ decide (s = boundedWraparoundFast k n w j)) := by rfl

/-- For $1 < k$, $1 < n$, and $w < kn$, `matchBoundedWraparoundFast k n w s` matches the
wraparound search used in `boundedRank`. -/
theorem matchBoundedWraparoundFast_eq {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (s : List ℕ) :
    matchBoundedWraparoundFast k n w s =
      (List.range n).find? (fun j ↦ decide (s = boundedWraparound k n w j)) := by
  simp only [matchBoundedWraparoundFast_def, boundedWraparoundFast_eq_boundedWraparound hk hn hw]

/-! ### DP ranking and complexity bounds -/

/-- Dynamic-programming ranking function for $\mathcal{G}_k(n, w^\uparrow)$: computes the
$1$-based cyclic position of $\mathbf{s}$ without enumerating `karyStrings` or `necklaces`. -/
def boundedRankDP (k n w : ℕ) (s : List ℕ) : ℕ :=
  if k ≤ 1 ∨ k * n ≤ w then 1
  else if n ≤ 1 then s.headD 0 - max 1 w + 1
  else
    let S := dpCardLowerWeight k n w
    match matchBoundedWraparoundFast k n w s with
    | some j => S - (n - j) + 1
    | none =>
      let idx := splitIdxFast s
      dpCountT k n w (beta2FastOfIdx k n s idx) - (s.take idx).length + 1

/-- Definitional unfolding of `boundedRankDP`. -/
theorem boundedRankDP_def (k n w : ℕ) (s : List ℕ) :
    boundedRankDP k n w s =
      if k ≤ 1 ∨ k * n ≤ w then 1
      else if n ≤ 1 then s.headD 0 - max 1 w + 1
      else
        let S := dpCardLowerWeight k n w
        match matchBoundedWraparoundFast k n w s with
        | some j => S - (n - j) + 1
        | none =>
          let idx := splitIdxFast s
          dpCountT k n w (beta2FastOfIdx k n s idx) - (s.take idx).length + 1 := by rfl

private theorem cardLowerWeightStrings_one_eq {n w : ℕ} (hw : w ≤ n) :
    cardLowerWeightStrings 1 n w = 1 := by
  rw [cardLowerWeightStrings_def, lowerWeightStrings_eq_karyStrings_of_le hw,
    ← lowerWeightStrings_eq_karyStrings_of_le (show 1 * n ≤ n by omega),
    lowerWeightStrings_eq_singleton_of_eq le_rfl n, Finset.card_singleton]

private theorem le_cardLowerWeightStrings_of_n_eq_one (k w : ℕ) :
    k + 1 - max 1 w ≤ cardLowerWeightStrings k 1 w := by
  have hsub : (Finset.Icc (max 1 w) k).image (fun a ↦ [a]) ⊆ lowerWeightStrings k 1 w := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc] at ha
    rw [mem_lowerWeightStrings_iff]
    refine ⟨⟨rfl, fun y hy ↦ ?_⟩, ?_⟩
    · rw [List.mem_singleton.mp hy]; omega
    · simp only [weight_cons, weight_nil, Nat.add_zero]; omega
  calc k + 1 - max 1 w
      = (Finset.Icc (max 1 w) k).card := (Nat.card_Icc (max 1 w) k).symm
    _ = ((Finset.Icc (max 1 w) k).image (fun a ↦ [a])).card :=
        (Finset.card_image_of_injective _ (fun a b h ↦ (List.cons.inj h).1)).symm
    _ ≤ (lowerWeightStrings k 1 w).card := Finset.card_le_card hsub
    _ = cardLowerWeightStrings k 1 w := (cardLowerWeightStrings_def k 1 w).symm

/-- Exact agreement of `boundedRankDP` with `boundedRank` on all $\mathbf{s} \in
\mathbf{S}_k(n, w^\uparrow)$ ($1 \le k$, $1 \le n$). -/
theorem boundedRankDP_eq_boundedRank {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    boundedRankDP k n w s = boundedRank k n w s := by
  have hw : w ≤ k * n := by
    by_contra hgt
    rw [lowerWeightStrings_eq_empty_of_gt (by omega)] at hs
    simp at hs
  by_cases hkn : k * n ≤ w
  · rw [boundedRankDP_def, ite_eq_left_iff.mpr fun nh ↦ absurd (Or.inr hkn) nh,
      boundedRank_of_ge hkn]
  · have hw_lt : w < k * n := lt_of_not_ge hkn
    by_cases hk1 : k ≤ 1
    · have hkeq : k = 1 := by omega
      subst hkeq
      rw [Nat.one_mul] at hw hw_lt
      rw [boundedRankDP_def, ite_eq_left_iff.mpr fun nh ↦ absurd (Or.inl le_rfl) nh]
      rcases boundedRank_spec hk hn hs with ⟨hr1, hr2, _⟩
      rw [cardLowerWeightStrings_one_eq hw] at hr2
      omega
    · have hk_gt : 1 < k := by omega
      by_cases hn1 : n ≤ 1
      · have hneq : n = 1 := by omega
        subst hneq
        rw [Nat.mul_one] at hw hw_lt hkn
        rw [boundedRankDP_def, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_left_iff.mpr fun nh ↦ absurd le_rfl nh]
        rcases mem_lowerWeightStrings_iff.mp hs with ⟨⟨hslen, hssym⟩, hswt⟩
        rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.length)) with
          ⟨a, t, rfl⟩
        have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hslen)
        subst ht
        have ha_bounds := hssym a List.mem_cons_self
        have ha_wt : w ≤ a := by simpa [weight_cons, weight_nil] using hswt
        set r := a - max 1 w + 1
        have hr1 : 1 ≤ r := by omega
        have hr2 : r ≤ cardLowerWeightStrings k 1 w := by
          have hcard := le_cardLowerWeightStrings_of_n_eq_one k w
          omega
        have hun : boundedUnrank k 1 w r = [a] := by
          rw [boundedUnrank_def, ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
          congr 1
          omega
        have hinv := boundedRank_boundedUnrank hk hn (by omega : w ≤ k * 1) hr1 hr2
        rw [hun] at hinv
        simpa [r] using hinv.symm
      · have hn_gt : 1 < n := by omega
        rw [boundedRankDP_def, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ by omega]
        dsimp only
        rw [boundedRank_def, ite_eq_right_iff.mpr fun h ↦ absurd h hkn,
          matchBoundedWraparoundFast_eq hk_gt hn_gt hw_lt,
          dpCardLowerWeight_eq_cardLowerWeightStrings]
        cases (List.range n).find? (fun j ↦ decide (s = boundedWraparound k n w j)) with
        | some j => rfl
        | none =>
          have hs_kary : s ∈ karyStrings k n :=
            mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hs).1
          have hb2 : beta2FastOfIdx k n s (splitIdxFast s) = beta2Fast k n s := by
            rw [beta2FastOfIdx_def, beta2Fast_def]
          dsimp only
          rw [hb2, ← splitPFast_def, beta2Fast_eq_beta2 hk_gt hn_gt hs_kary,
            dpCountT_eq_countT hn (beta2_mem_necklaces hk_gt hn_gt hs_kary),
            splitPFast_eq_splitP]

/-- Full specification of `boundedRankDP` for all $1 \le k$, $1 \le n$, and
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$. -/
theorem boundedRankDP_spec {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    1 ≤ boundedRankDP k n w s ∧
      boundedRankDP k n w s ≤ cardLowerWeightStrings k n w ∧
      cyclicSubstring (boundedGranddaddy k n w) n (boundedRankDP k n w s) = s := by
  rw [boundedRankDP_eq_boundedRank hk hn hs]
  exact boundedRank_spec hk hn hs

/-- Uniqueness of `boundedRankDP` ($1 \le k$, $1 \le n$,
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$). -/
theorem boundedRankDP_unique {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ cardLowerWeightStrings k n w)
    (hcs : cyclicSubstring (boundedGranddaddy k n w) n r = s) :
    r = boundedRankDP k n w s := by
  rw [boundedRankDP_eq_boundedRank hk hn hs]
  exact boundedRank_unique hk hn hs hr1 hr2 hcs

/-- Space bound (number of scalar cells) for `boundedRankDP k n w s`. -/
def dpSpaceRank (k n : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then n else dpSpaceS k n + spaceBeta2Fast n + dpSpaceT k n + 4 * n

/-- Definitional unfolding of `dpSpaceRank`. -/
theorem dpSpaceRank_def (k n : ℕ) :
    dpSpaceRank k n =
      if k ≤ 1 ∨ n ≤ 1 then n else dpSpaceS k n + spaceBeta2Fast n + dpSpaceT k n + 4 * n := by rfl

/-- Polynomial space bound for DP ranking: for all $1 \le k$ and $1 \le n$,
`dpSpaceRank k n ≤ 20 * n ^ 3 * k`, establishing $\mathcal{O}(n^3 k)$ space. -/
theorem dpSpaceRank_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceRank k n ≤ 20 * n ^ 3 * k := by
  rw [dpSpaceRank_def]
  by_cases hbase : k ≤ 1 ∨ n ≤ 1
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hbase nh]
    calc n = 1 * (n * 1 * 1) * 1 := by ring
      _ ≤ 20 * (n * n * n) * k := by gcongr; omega
      _ = 20 * n ^ 3 * k := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbase]
    have hk_gt : 1 < k := by omega
    have hn_gt : 1 < n := by omega
    set B := n ^ 3 * k
    have hS : dpSpaceS k n ≤ 2 * B := by
      calc dpSpaceS k n ≤ 4 * n ^ 2 * k := dpSpaceS_le hk hn
        _ = 2 * (2 * n ^ 2 * k) := by ring
        _ ≤ 2 * (n * n ^ 2 * k) := by gcongr; omega
        _ = 2 * B := by simp only [B]; ring
    have hT : dpSpaceT k n ≤ 12 * B := by
      simpa only [B, Nat.mul_assoc] using dpSpaceT_le hk_gt hn_gt
    have hlin : spaceBeta2Fast n + 4 * n ≤ 6 * B := by
      have hb2 := spaceBeta2Fast_le n
      have hnk : 4 ≤ n ^ 2 * k := by
        calc 4 = 2 * 2 * 1 := by norm_num
          _ ≤ n * n * k := by gcongr <;> omega
          _ = n ^ 2 * k := by ring
      calc spaceBeta2Fast n + 4 * n
          ≤ (6 * n + 2) + 4 * n := Nat.add_le_add_right hb2 _
        _ ≤ 12 * n := by omega
        _ = 3 * (4 * n) := by ring
        _ ≤ 3 * (n ^ 2 * k * n) := by gcongr
        _ ≤ 6 * (n ^ 2 * k * n) := by gcongr; omega
        _ = 6 * B := by simp only [B]; ring
    have hsum : dpSpaceS k n + spaceBeta2Fast n + dpSpaceT k n + 4 * n ≤ 20 * B := by omega
    simpa only [B, Nat.mul_assoc] using hsum

/-- Time bound (number of elementary operations) for `boundedRankDP k n w s`. -/
def dpStepsRank (k n : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then n else dpStepsS k n + stepsBeta2Fast n + dpStepsT k n + 4 * n ^ 2

/-- Definitional unfolding of `dpStepsRank`. -/
theorem dpStepsRank_def (k n : ℕ) :
    dpStepsRank k n =
      if k ≤ 1 ∨ n ≤ 1 then n else dpStepsS k n + stepsBeta2Fast n + dpStepsT k n + 4 * n ^ 2 := by
  rfl

/-- Polynomial running-time bound for DP ranking: for all $1 \le k$ and $1 \le n$,
`dpStepsRank k n ≤ 65 * n ^ 3 * k ^ 2`, establishing $\mathcal{O}(n^3 k^2)$ running time. -/
theorem dpStepsRank_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpStepsRank k n ≤ 65 * n ^ 3 * k ^ 2 := by
  rw [dpStepsRank_def]
  by_cases hbase : k ≤ 1 ∨ n ≤ 1
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hbase nh]
    calc n = 1 * (n * 1 * 1) * (1 * 1) := by ring
      _ ≤ 65 * (n * n * n) * (k * k) := by gcongr; omega
      _ = 65 * n ^ 3 * k ^ 2 := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbase]
    have hk_gt : 1 < k := by omega
    have hn_gt : 1 < n := by omega
    set B := n ^ 3 * k ^ 2
    have hS : dpStepsS k n ≤ 2 * B := by
      calc dpStepsS k n ≤ 4 * n ^ 2 * k ^ 2 := dpStepsS_le hk hn
        _ = 2 * (2 * n ^ 2 * k ^ 2) := by ring
        _ ≤ 2 * (n * n ^ 2 * k ^ 2) := by gcongr; omega
        _ = 2 * B := by simp only [B]; ring
    have hT : dpStepsT k n ≤ 40 * B := by
      simpa only [B, Nat.mul_assoc] using dpStepsT_le hk_gt hn_gt
    have hnk2 : 8 ≤ n * k ^ 2 := by
      calc 8 = 2 * (2 * 2) := by norm_num
        _ ≤ n * (k * k) := by gcongr <;> omega
        _ = n * k ^ 2 := by ring
    have hquad : stepsBeta2Fast n + 4 * n ^ 2 ≤ 3 * B := by
      have hb2 := stepsBeta2Fast_le n
      calc stepsBeta2Fast n + 4 * n ^ 2
          ≤ 17 * n ^ 2 + 4 * n ^ 2 := Nat.add_le_add_right hb2 _
        _ = 21 * n ^ 2 := by ring
        _ ≤ 3 * (8 * n ^ 2) := by omega
        _ ≤ 3 * (n * k ^ 2 * n ^ 2) := by gcongr
        _ = 3 * B := by simp only [B]; ring
    have hsum : dpStepsS k n + stepsBeta2Fast n + dpStepsT k n + 4 * n ^ 2 ≤ 65 * B := by omega
    simpa only [B, Nat.mul_assoc] using hsum

/-- Exact instrumented operation count executed by `boundedRankDP k n w s`. -/
def boundedRankDPSteps (k n w : ℕ) (s : List ℕ) : ℕ :=
  if k ≤ 1 ∨ k * n ≤ w then 1
  else if n ≤ 1 then 1
  else
    let SSteps := dpCardLowerWeightSteps k n w
    let wrapSteps := n * (2 * n)
    match matchBoundedWraparoundFast k n w s with
    | some _ => SSteps + wrapSteps + 1
    | none =>
      let b2 := beta2Fast k n s
      SSteps + wrapSteps + beta2FastSteps k n s + dpCountTSteps k n w b2 + 2 * n

private theorem beta2Fast_all_le {k n : ℕ} (hk : 1 < k) (hn : 1 < n) {s : List ℕ}
    (hs : s ∈ karyStrings k n) : ∀ x ∈ beta2Fast k n s, x ≤ k := by
  rw [beta2Fast_eq_beta2 hk hn hs]
  have hmem := (mem_karyStrings_iff.mp (mem_necklaces_iff.mp (beta2_mem_necklaces hk hn hs)).1).2
  exact fun x hx ↦ (hmem x hx).2

/-- Coupled step bound for `boundedRankDP`: for all $1 \le k$, $1 \le n$, and
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$, `boundedRankDPSteps k n w s ≤ dpStepsRank k n`. -/
theorem boundedRankDPSteps_le_dpStepsRank {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    boundedRankDPSteps k n w s ≤ dpStepsRank k n := by
  have hs_kary : s ∈ karyStrings k n :=
    mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hs).1
  have hslen : s.length = n := (mem_karyStrings_iff.mp hs_kary).1
  unfold boundedRankDPSteps
  rw [dpStepsRank_def]
  by_cases h1 : k ≤ 1 ∨ k * n ≤ w
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    by_cases hkn1 : k ≤ 1 ∨ n ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn1 h]; exact hn
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn1]
      have hn2_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
      omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h2 : n ≤ 1
    · have hkn1 : k ≤ 1 ∨ n ≤ 1 := Or.inr h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hkn1 h]
      exact hn
    · have hkn1 : ¬ (k ≤ 1 ∨ n ≤ 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkn1]
      dsimp only
      have hk2 : 1 < k := lt_of_le_of_ne hk fun h ↦ h1 (Or.inl h.symm.le)
      have hn2 : 1 < n := lt_of_le_of_ne hn fun h ↦ h2 h.symm.le
      have hS := dpCardLowerWeightSteps_le_dpStepsS k n w
      have hwrap : n * (2 * n) = 2 * n ^ 2 := by ring
      cases matchBoundedWraparoundFast k n w s with
      | some j =>
        dsimp only
        have hn2_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
        rw [hwrap]
        omega
      | none =>
        dsimp only
        have hn1 : n ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self n
        have hb2 := beta2FastSteps_le_stepsBeta2Fast k n hslen
        have hT :=
          dpCountTSteps_le_dpStepsT (n := n) (w := w) (beta2Fast_all_le hk2 hn2 hs_kary)
        rw [hwrap]
        omega

/-- Coupled $\mathcal{O}(n^3 k^2)$ running-time bound on the actual execution steps of
`boundedRankDP`. -/
theorem boundedRankDPSteps_le {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    boundedRankDPSteps k n w s ≤ 65 * n ^ 3 * k ^ 2 :=
  (boundedRankDPSteps_le_dpStepsRank hk hn hs).trans (dpStepsRank_le hk hn)

/-- Ranking complexity theorem for $\mathcal{G}_k(n, w^\uparrow)$: for all $1 \le k$ and
$1 \le n$, `boundedRankDP` ranks every $\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$ faithfully in
$\mathcal{O}(n^3 k)$ space and $\mathcal{O}(n^3 k^2)$ time (both `dpStepsRank` and the actual
step counter `boundedRankDPSteps`). -/
theorem boundedRank_complexity {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceRank k n ≤ 20 * n ^ 3 * k ∧
      dpStepsRank k n ≤ 65 * n ^ 3 * k ^ 2 ∧
      ∀ w s, s ∈ lowerWeightStrings k n w →
        boundedRankDPSteps k n w s ≤ 65 * n ^ 3 * k ^ 2 ∧
          boundedRankDP k n w s = boundedRank k n w s ∧
          1 ≤ boundedRankDP k n w s ∧
          boundedRankDP k n w s ≤ cardLowerWeightStrings k n w ∧
          cyclicSubstring (boundedGranddaddy k n w) n (boundedRankDP k n w s) = s := by
  refine ⟨dpSpaceRank_le hk hn, dpStepsRank_le hk hn, fun w s hs ↦ ?_⟩
  rcases boundedRankDP_spec hk hn hs with ⟨h1, h2, h3⟩
  exact ⟨boundedRankDPSteps_le hk hn hs, boundedRankDP_eq_boundedRank hk hn hs, h1, h2, h3⟩

/-! ### DP unranking and complexity bounds -/

/-- DP-backed threshold predicate for binary-search symbol selection: checks in $\mathcal{O}(n)$
overhead plus one call to `boundedRankDP` whether `pref ++ [v] ++ k^m` lies in
$\mathbf{N}_k(n, w^\uparrow)$ and has DP rank at least `r`. -/
def smallestNeckCondDP (k n w r : ℕ) (pref : List ℕ) (m v : ℕ) : Bool :=
  let cand := pref ++ [v] ++ List.replicate m k
  decide (cand.length = n) &&
    cand.all (fun x ↦ decide (1 ≤ x ∧ x ≤ k)) &&
    isNecklaceFast cand &&
    decide (w ≤ weight cand ∧ r ≤ boundedRankDP k n w cand)

/-- Definitional unfolding of `smallestNeckCondDP`. -/
theorem smallestNeckCondDP_def (k n w r : ℕ) (pref : List ℕ) (m v : ℕ) :
    smallestNeckCondDP k n w r pref m v =
      let cand := pref ++ [v] ++ List.replicate m k
      decide (cand.length = n) &&
        cand.all (fun x ↦ decide (1 ≤ x ∧ x ≤ k)) &&
        isNecklaceFast cand &&
        decide (w ≤ weight cand ∧ r ≤ boundedRankDP k n w cand) := by rfl

/-- For all $1 \le k$ and $1 \le n$, `smallestNeckCondDP` agrees pointwise with
`smallestNeckCond`. -/
theorem smallestNeckCondDP_eq_smallestNeckCond {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (pref : List ℕ) (m v : ℕ) :
    smallestNeckCondDP k n w r pref m v = smallestNeckCond k n w r pref m v := by
  refine Bool.eq_iff_iff.mpr ?_
  set cand := pref ++ [v] ++ List.replicate m k
  rw [smallestNeckCondDP_def, smallestNeckCond_def]
  dsimp only [cand]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, isNecklaceFast_eq_decide,
    mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff]
  constructor
  · rintro ⟨⟨⟨hlen, hsym⟩, hneck⟩, hwt, hr⟩
    have hmem : cand ∈ lowerWeightStrings k n w :=
      mem_lowerWeightStrings_iff.mpr ⟨⟨hlen, hsym⟩, hwt⟩
    rw [boundedRankDP_eq_boundedRank hk hn hmem] at hr
    exact ⟨⟨⟨⟨hlen, hsym⟩, hwt⟩, hneck⟩, hr⟩
  · rintro ⟨⟨⟨⟨hlen, hsym⟩, hwt⟩, hneck⟩, hr⟩
    have hmem : cand ∈ lowerWeightStrings k n w :=
      mem_lowerWeightStrings_iff.mpr ⟨⟨hlen, hsym⟩, hwt⟩
    rw [← boundedRankDP_eq_boundedRank hk hn hmem] at hr
    exact ⟨⟨⟨hlen, hsym⟩, hneck⟩, hwt, hr⟩

/-- DP-backed binary-search computation of `smallestNeck k n w r`. -/
def smallestNeckDP (k n w r : ℕ) : List ℕ :=
  (smallestNeckLoop (smallestNeckCondDP k n w r) k n []).1

/-- Definitional unfolding of `smallestNeckDP`. -/
theorem smallestNeckDP_def (k n w r : ℕ) :
    smallestNeckDP k n w r =
      (smallestNeckLoop (smallestNeckCondDP k n w r) k n []).1 := by rfl

/-- Actual number of rank queries made by `smallestNeckDP k n w r`. -/
def smallestNeckDPQueries (k n w r : ℕ) : ℕ :=
  (smallestNeckLoop (smallestNeckCondDP k n w r) k n []).2

/-- Definitional unfolding of `smallestNeckDPQueries`. -/
theorem smallestNeckDPQueries_def (k n w r : ℕ) :
    smallestNeckDPQueries k n w r =
      (smallestNeckLoop (smallestNeckCondDP k n w r) k n []).2 := by rfl

private theorem smallestNeckLoop_DP_eq {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    smallestNeckLoop (smallestNeckCondDP k n w r) k n [] =
      smallestNeckLoop (smallestNeckCond k n w r) k n [] :=
  smallestNeckLoop_congr n [] fun p q v _ _ _ _ ↦
    smallestNeckCondDP_eq_smallestNeckCond hk hn p q v

/-- For all $1 \le k$ and $1 \le n$, `smallestNeckDP k n w r = smallestNeckAlgo k n w r`. -/
theorem smallestNeckDP_eq_smallestNeckAlgo {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    smallestNeckDP k n w r = smallestNeckAlgo k n w r := by
  rw [smallestNeckDP_def, smallestNeckAlgo_def, smallestNeckLoop_DP_eq hk hn]

/-- For $1 < k$, $1 < n$, $w < kn$, and $1 \le r \le S_k(n, w^\uparrow) - n + 1$,
`smallestNeckDP k n w r` equals `smallestNeck k n w r`. -/
theorem smallestNeckDP_eq_smallestNeck {k n w r : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w - n + 1) :
    smallestNeckDP k n w r = smallestNeck k n w r := by
  rw [smallestNeckDP_eq_smallestNeckAlgo hk.le hn.le,
    smallestNeckAlgo_eq_smallestNeck hk hn hw hr1 hr2]

/-- For all $1 \le k$ and $1 \le n$, `smallestNeckDPQueries` equals `smallestNeckAlgoQueries`. -/
theorem smallestNeckDPQueries_eq_smallestNeckAlgoQueries {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    smallestNeckDPQueries k n w r = smallestNeckAlgoQueries k n w r := by
  rw [smallestNeckDPQueries_def, smallestNeckAlgoQueries_def, smallestNeckLoop_DP_eq hk hn]

private theorem smallestNeckLoop_zero_k_queries (cond : List ℕ → ℕ → ℕ → Bool) :
    ∀ m pref, (smallestNeckLoop cond 0 m pref).2 = 0
  | 0, _ => by rw [smallestNeckLoop_zero]
  | m + 1, pref => by
    rw [smallestNeckLoop_succ]
    dsimp only
    have hbin : (smallestNeckBin (cond pref m) 1 0).2 = 0 := by
      rw [smallestNeckBin_def]
      simp
    rw [hbin, Nat.zero_add]
    exact smallestNeckLoop_zero_k_queries cond m _

/-- Query count bound for `smallestNeckDP`: at most `queriesSmallestNeckAlgo k n`. -/
theorem smallestNeckDPQueries_le (k n w r : ℕ) :
    smallestNeckDPQueries k n w r ≤ queriesSmallestNeckAlgo k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [smallestNeckDPQueries_def, smallestNeckLoop_zero_k_queries]
    exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [smallestNeckDPQueries_def, smallestNeckLoop_zero]
      exact Nat.zero_le _
    · rw [smallestNeckDPQueries_eq_smallestNeckAlgoQueries hk hn]
      exact smallestNeckAlgoQueries_le k n w r

/-- Explicit $\mathcal{O}(n \log k)$ query bound for `smallestNeckDP`: at most
$n \lceil \log_2 k \rceil$ rank queries. -/
theorem smallestNeckDPQueries_le_clog (k n w r : ℕ) :
    smallestNeckDPQueries k n w r ≤ n * Nat.clog 2 k :=
  (smallestNeckDPQueries_le k n w r).trans (queriesSmallestNeckAlgo_le k n)

/-- Dynamic-programming unranking function for $\mathcal{G}_k(n, w^\uparrow)$: returns the
length-$n$ string at $1$-based cyclic position $r$ without enumerating `karyStrings` or
`necklaces`. -/
def boundedUnrankDP (k n w r : ℕ) : List ℕ :=
  if k * n ≤ w then List.replicate n k
  else if k ≤ 1 then List.replicate n 1
  else if n ≤ 1 then [max 1 w + r - 1]
  else
    let S := dpCardLowerWeight k n w
    if S - n + 1 < r then
      boundedWraparoundFast k n w (r - (S - n + 1))
    else
      let γ₁ := smallestNeckDP k n w r
      let r' := boundedRankDP k n w γ₁
      if r = r' then γ₁
      else
        let γ₂ := smallestNeckDP k n w (r' - n)
        γ₂.drop (n - (r' - r)) ++ γ₁.take (n - (r' - r))

/-- Definitional unfolding of `boundedUnrankDP`. -/
theorem boundedUnrankDP_def (k n w r : ℕ) :
    boundedUnrankDP k n w r =
      if k * n ≤ w then List.replicate n k
      else if k ≤ 1 then List.replicate n 1
      else if n ≤ 1 then [max 1 w + r - 1]
      else
        let S := dpCardLowerWeight k n w
        if S - n + 1 < r then
          boundedWraparoundFast k n w (r - (S - n + 1))
        else
          let γ₁ := smallestNeckDP k n w r
          let r' := boundedRankDP k n w γ₁
          if r = r' then γ₁
          else
            let γ₂ := smallestNeckDP k n w (r' - n)
            γ₂.drop (n - (r' - r)) ++ γ₁.take (n - (r' - r)) := by rfl

/-- Exact agreement of `boundedUnrankDP` with `boundedUnrank` for all $1 \le k$, $1 \le n$,
$w \le kn$, and $1 \le r \le S_k(n, w^\uparrow)$. -/
theorem boundedUnrankDP_eq_boundedUnrank {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n)
    (hr1 : 1 ≤ r) (_hr2 : r ≤ cardLowerWeightStrings k n w) :
    boundedUnrankDP k n w r = boundedUnrank k n w r := by
  by_cases hkn : k * n ≤ w
  · simp only [boundedUnrankDP_def, boundedUnrank_def, hkn, ↓reduceIte]
  · have hw_lt : w < k * n := lt_of_not_ge hkn
    by_cases hk1 : k ≤ 1
    · have hkeq : k = 1 := by omega
      subst hkeq
      rw [boundedUnrankDP_def, boundedUnrank_def, ite_eq_right hkn, ite_eq_right hkn,
        ite_eq_left le_rfl, ite_eq_left rfl]
    · have hk_gt : 1 < k := by omega
      have hk_ne1 : k ≠ 1 := by omega
      by_cases hn1 : n ≤ 1
      · have hneq : n = 1 := by omega
        subst hneq
        rw [boundedUnrankDP_def, boundedUnrank_def, ite_eq_right hkn, ite_eq_right hkn,
          ite_eq_right hk1, ite_eq_right hk_ne1, ite_eq_left le_rfl, ite_eq_left rfl]
        congr 1
        omega
      · have hn_gt : 1 < n := by omega
        have hn_ne1 : n ≠ 1 := by omega
        rw [boundedUnrankDP_def, boundedUnrank_def, ite_eq_right hkn, ite_eq_right hkn,
          ite_eq_right hk1, ite_eq_right hk_ne1, ite_eq_right hn1, ite_eq_right hn_ne1]
        dsimp only
        rw [dpCardLowerWeight_eq_cardLowerWeightStrings]
        set S := cardLowerWeightStrings k n w
        by_cases hwrap : S - n + 1 < r
        · rw [ite_eq_left hwrap, ite_eq_left hwrap]
          exact boundedWraparoundFast_eq_boundedWraparound hk_gt hn_gt hw_lt
        · rw [ite_eq_right hwrap, ite_eq_right hwrap]
          have hr2' : r ≤ S - n + 1 := by omega
          have hsn1 : smallestNeckDP k n w r = smallestNeckAlgo k n w r :=
            smallestNeckDP_eq_smallestNeckAlgo hk hn
          have hγ₁_mem : smallestNeckAlgo k n w r ∈ lowerWeightStrings k n w := by
            rw [smallestNeckAlgo_eq_smallestNeck hk_gt hn_gt hw_lt hr1 hr2']
            exact (mem_lowerWeightNecklaces_iff.mp
              (smallestNeck_spec hk_gt hn_gt hw_lt hr1 hr2').1).1
          rw [hsn1, boundedRankDP_eq_boundedRank hk hn hγ₁_mem]
          by_cases heq : r = boundedRank k n w (smallestNeckAlgo k n w r)
          · rw [ite_eq_left heq, ite_eq_left heq]
          · rw [ite_eq_right heq, ite_eq_right heq, smallestNeckDP_eq_smallestNeckAlgo hk hn]

/-- Full specification of `boundedUnrankDP` for all $1 \le k$, $1 \le n$, $w \le kn$, and
$1 \le r \le S_k(n, w^\uparrow)$. -/
theorem boundedUnrankDP_spec {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w) :
    boundedUnrankDP k n w r ∈ lowerWeightStrings k n w ∧
      cyclicSubstring (boundedGranddaddy k n w) n r = boundedUnrankDP k n w r := by
  rw [boundedUnrankDP_eq_boundedUnrank hk hn hw hr1 hr2]
  exact boundedUnrank_spec hk hn hw hr1 hr2

/-- Left inverse identity: `boundedRankDP k n w (boundedUnrankDP k n w r) = r`. -/
theorem boundedRankDP_boundedUnrankDP {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : w ≤ k * n)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardLowerWeightStrings k n w) :
    boundedRankDP k n w (boundedUnrankDP k n w r) = r := by
  have hmem := (boundedUnrankDP_spec hk hn hw hr1 hr2).1
  rw [boundedRankDP_eq_boundedRank hk hn hmem, boundedUnrankDP_eq_boundedUnrank hk hn hw hr1 hr2]
  exact boundedRank_boundedUnrank hk hn hw hr1 hr2

/-- Right inverse identity: `boundedUnrankDP k n w (boundedRankDP k n w s) = s` for every
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$. -/
theorem boundedUnrankDP_boundedRankDP {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w) :
    boundedUnrankDP k n w (boundedRankDP k n w s) = s := by
  have hw : w ≤ k * n := by
    by_contra hgt
    rw [lowerWeightStrings_eq_empty_of_gt (by omega)] at hs
    simp at hs
  rcases boundedRankDP_spec hk hn hs with ⟨hr1, hr2, _⟩
  rw [boundedUnrankDP_eq_boundedUnrank hk hn hw hr1 hr2, boundedRankDP_eq_boundedRank hk hn hs]
  exact boundedUnrank_boundedRank hk hn hs

/-- Space bound (number of scalar cells) for `boundedUnrankDP k n w r`. -/
def dpSpaceUnrank (k n : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then n else dpSpaceRank k n + spaceIsNecklaceFast n + 4 * n

/-- Definitional unfolding of `dpSpaceUnrank`. -/
theorem dpSpaceUnrank_def (k n : ℕ) :
    dpSpaceUnrank k n =
      if k ≤ 1 ∨ n ≤ 1 then n else dpSpaceRank k n + spaceIsNecklaceFast n + 4 * n := by rfl

/-- Polynomial space bound for DP unranking: for all $1 \le k$ and $1 \le n$,
`dpSpaceUnrank k n ≤ 25 * n ^ 3 * k`, establishing $\mathcal{O}(n^3 k)$ space. -/
theorem dpSpaceUnrank_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceUnrank k n ≤ 25 * n ^ 3 * k := by
  rw [dpSpaceUnrank_def]
  by_cases hbase : k ≤ 1 ∨ n ≤ 1
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hbase nh]
    calc n = 1 * (n * 1 * 1) * 1 := by ring
      _ ≤ 25 * (n * n * n) * k := by gcongr; omega
      _ = 25 * n ^ 3 * k := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbase]
    have hk_gt : 1 < k := by omega
    have hn_gt : 1 < n := by omega
    set B := n ^ 3 * k
    have hR : dpSpaceRank k n ≤ 20 * B := by
      simpa only [B, Nat.mul_assoc] using dpSpaceRank_le hk hn
    have hlin : spaceIsNecklaceFast n + 4 * n ≤ 5 * B := by
      rw [spaceIsNecklaceFast_def]
      have hnk : 4 ≤ n ^ 2 * k := by
        calc 4 = 2 * 2 * 1 := by norm_num
          _ ≤ n * n * k := by gcongr <;> omega
          _ = n ^ 2 * k := by ring
      calc (n + 2) + 4 * n
          ≤ 6 * n := by omega
        _ ≤ 5 * (4 * n) := by omega
        _ ≤ 5 * (n ^ 2 * k * n) := by gcongr
        _ = 5 * B := by simp only [B]; ring
    have hsum : dpSpaceRank k n + spaceIsNecklaceFast n + 4 * n ≤ 25 * B := by omega
    simpa only [B, Nat.mul_assoc] using hsum

/-- Time bound (number of elementary operations) for `boundedUnrankDP k n w r`. -/
def dpStepsUnrank (k n : ℕ) : ℕ :=
  if k ≤ 1 ∨ n ≤ 1 then n
  else
    dpStepsS k n +
      (2 * queriesSmallestNeckAlgo k n + 1) *
        (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n) + 4 * n

/-- Definitional unfolding of `dpStepsUnrank`. -/
theorem dpStepsUnrank_def (k n : ℕ) :
    dpStepsUnrank k n =
      if k ≤ 1 ∨ n ≤ 1 then n
      else
        dpStepsS k n +
          (2 * queriesSmallestNeckAlgo k n + 1) *
            (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n) + 4 * n := by rfl

/-- Exact instrumented operation count executed by `boundedUnrankDP k n w r`. -/
def boundedUnrankDPSteps (k n w r : ℕ) : ℕ :=
  if k * n ≤ w ∨ k ≤ 1 ∨ n ≤ 1 then n
  else
    let S := dpCardLowerWeight k n w
    let SSteps := dpCardLowerWeightSteps k n w
    if S - n + 1 < r then
      SSteps + 4 * n
    else
      let γ₁ := smallestNeckDP k n w r
      let q₁ := smallestNeckDPQueries k n w r
      let r' := boundedRankDP k n w γ₁
      let perCall := stepsIsNecklaceFast n + dpStepsRank k n + 4 * n
      let q₂ := if r = r' then 0 else smallestNeckDPQueries k n w (r' - n)
      SSteps + (q₁ + 1 + q₂) * perCall + 4 * n

/-- Coupled step bound for `boundedUnrankDP`: for all $1 \le k$ and $1 \le n$,
`boundedUnrankDPSteps k n w r ≤ dpStepsUnrank k n`. -/
theorem boundedUnrankDPSteps_le_dpStepsUnrank (k n w r : ℕ) :
    boundedUnrankDPSteps k n w r ≤ dpStepsUnrank k n := by
  unfold boundedUnrankDPSteps
  rw [dpStepsUnrank_def]
  by_cases h1 : k * n ≤ w ∨ k ≤ 1 ∨ n ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    by_cases hkn1 : k ≤ 1 ∨ n ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn1 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn1]; omega
  · have hkn1 : ¬ (k ≤ 1 ∨ n ≤ 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkn1]
    dsimp only
    by_cases hwrap : dpCardLowerWeight k n w - n + 1 < r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwrap h]
      have hS := dpCardLowerWeightSteps_le_dpStepsS k n w
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwrap]
      have hS := dpCardLowerWeightSteps_le_dpStepsS k n w
      have hq₁ := smallestNeckDPQueries_le k n w r
      by_cases heq : r = boundedRankDP k n w (smallestNeckDP k n w r)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
        have hmul :
            smallestNeckDPQueries k n w r + 1 + 0 ≤ 2 * queriesSmallestNeckAlgo k n + 1 := by
          omega
        have hprod := Nat.mul_le_mul_right (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n) hmul
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        have hq₂ :=
          smallestNeckDPQueries_le k n w (boundedRankDP k n w (smallestNeckDP k n w r) - n)
        have hmul :
            smallestNeckDPQueries k n w r + 1 +
                smallestNeckDPQueries k n w (boundedRankDP k n w (smallestNeckDP k n w r) - n) ≤
              2 * queriesSmallestNeckAlgo k n + 1 := by
          omega
        have hprod := Nat.mul_le_mul_right (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n) hmul
        omega

/-- Polynomial running-time bound for DP unranking: for $1 < k$ and $1 \le n$,
`dpStepsUnrank k n ≤ 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k`, establishing
$\mathcal{O}(n^4 k^2 \log k)$ running time. -/
theorem dpStepsUnrank_le {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) :
    dpStepsUnrank k n ≤ 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k := by
  have hlog : 1 ≤ Nat.clog 2 k := by
    rw [Nat.clog_of_two_le (by omega) hk]
    omega
  rw [dpStepsUnrank_def]
  by_cases hbase : k ≤ 1 ∨ n ≤ 1
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd hbase nh]
    calc n = 1 * (n * 1 * 1 * 1) * (1 * 1) * 1 := by ring
      _ ≤ 250 * (n * n * n * n) * (k * k) * Nat.clog 2 k := by gcongr; omega
      _ = 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbase]
    have hn_gt : 1 < n := by omega
    set L := Nat.clog 2 k
    set B := n ^ 4 * k ^ 2 * L
    have h4n2 : 4 ≤ n ^ 2 := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ n * n := by gcongr <;> omega
        _ = n ^ 2 := by ring
    have hS : dpStepsS k n ≤ B := by
      calc dpStepsS k n ≤ 4 * n ^ 2 * k ^ 2 := dpStepsS_le hk.le hn
        _ ≤ n ^ 2 * n ^ 2 * k ^ 2 := by gcongr
        _ = n ^ 4 * k ^ 2 * 1 := by ring
        _ ≤ n ^ 4 * k ^ 2 * L := by gcongr
    have h4n : 4 * n ≤ B := by
      calc 4 * n ≤ n ^ 2 * n := by gcongr
        _ = n ^ 3 * 1 * 1 * 1 := by ring
        _ ≤ n ^ 3 * n * k ^ 2 * L := by
            have hk2 : 1 ≤ k ^ 2 := by
              calc 1 = 1 * 1 := by norm_num
                _ ≤ k * k := by gcongr
                _ = k ^ 2 := by ring
            gcongr
        _ = B := by simp only [B]; ring
    have hq : 2 * queriesSmallestNeckAlgo k n + 1 ≤ 3 * n * L := by
      have hq1 : queriesSmallestNeckAlgo k n ≤ n * L := queriesSmallestNeckAlgo_le k n
      have h1nL : 1 ≤ n * L := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ n * L := by gcongr
      calc 2 * queriesSmallestNeckAlgo k n + 1
          ≤ 2 * (n * L) + 1 := by omega
        _ ≤ 2 * (n * L) + n * L := Nat.add_le_add_left h1nL _
        _ = 3 * n * L := by ring
    have hper : stepsIsNecklaceFast n + dpStepsRank k n + 4 * n ≤ 66 * n ^ 3 * k ^ 2 := by
      rw [stepsIsNecklaceFast_def]
      have hR := dpStepsRank_le hk.le hn
      have h5n : 5 * n ≤ n ^ 3 * k ^ 2 := by
        have h16 : 5 ≤ n ^ 2 * k ^ 2 := by
          calc 5 ≤ 4 * 4 := by norm_num
            _ ≤ n ^ 2 * k ^ 2 := by
                have hk4 : 4 ≤ k ^ 2 := by
                  calc 4 = 2 * 2 := by norm_num
                    _ ≤ k * k := by gcongr <;> omega
                    _ = k ^ 2 := by ring
                exact Nat.mul_le_mul h4n2 hk4
        calc 5 * n ≤ (n ^ 2 * k ^ 2) * n := Nat.mul_le_mul_right n h16
          _ = n ^ 3 * k ^ 2 := by ring
      have hgoal : n + dpStepsRank k n + 4 * n ≤ 66 * n ^ 3 * k ^ 2 := by
        calc n + dpStepsRank k n + 4 * n
            = 5 * n + dpStepsRank k n := by ring
          _ ≤ n ^ 3 * k ^ 2 + 65 * n ^ 3 * k ^ 2 := Nat.add_le_add h5n hR
          _ = 66 * n ^ 3 * k ^ 2 := by ring
      exact hgoal
    have hprod :
        (2 * queriesSmallestNeckAlgo k n + 1) *
          (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n) ≤ 198 * B := by
      calc (2 * queriesSmallestNeckAlgo k n + 1) *
              (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n)
          ≤ (3 * n * L) * (66 * n ^ 3 * k ^ 2) := Nat.mul_le_mul hq hper
        _ = 198 * B := by simp only [B]; ring
    have hsum :
        dpStepsS k n +
          (2 * queriesSmallestNeckAlgo k n + 1) *
            (stepsIsNecklaceFast n + dpStepsRank k n + 4 * n) + 4 * n ≤ 250 * B := by
      omega
    simpa only [B, L, Nat.mul_assoc] using hsum

/-- Uniform polynomial running-time bound for DP unranking valid for all $1 \le k$ and $1 \le n$,
using `max 1 (Nat.clog 2 k)` to cover the degenerate $k = 1$ case. -/
theorem dpStepsUnrank_le_max {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpStepsUnrank k n ≤ 250 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) := by
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · rw [dpStepsUnrank_def, ite_eq_left_iff.mpr fun nh ↦ absurd (Or.inl le_rfl) nh]
    calc n = 1 * (n * 1 * 1 * 1) * 1 ^ 2 * 1 := by ring
      _ ≤ 250 * (n * n * n * n) * 1 ^ 2 * max 1 (Nat.clog 2 1) := by
          gcongr
          · omega
          · exact le_max_left 1 _
      _ = 250 * n ^ 4 * 1 ^ 2 * max 1 (Nat.clog 2 1) := by ring
  · exact (dpStepsUnrank_le hk_gt hn).trans
      (Nat.mul_le_mul_left _ (le_max_right 1 (Nat.clog 2 k)))

/-- Coupled $\mathcal{O}(n^4 k^2 \log k)$ bound on the actual execution steps of
`boundedUnrankDP` ($1 < k$, $1 \le n$). -/
theorem boundedUnrankDPSteps_le {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) (w r : ℕ) :
    boundedUnrankDPSteps k n w r ≤ 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k :=
  (boundedUnrankDPSteps_le_dpStepsUnrank k n w r).trans (dpStepsUnrank_le hk hn)

/-- Uniform coupled bound on the actual execution steps of `boundedUnrankDP`
($1 \le k$, $1 \le n$). -/
theorem boundedUnrankDPSteps_le_max {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (w r : ℕ) :
    boundedUnrankDPSteps k n w r ≤ 250 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) :=
  (boundedUnrankDPSteps_le_dpStepsUnrank k n w r).trans (dpStepsUnrank_le_max hk hn)

/-- Unranking complexity theorem for $\mathcal{G}_k(n, w^\uparrow)$ ($1 < k$, $1 \le n$):
`boundedUnrankDP` unranks every valid rank $1 \le r \le S_k(n, w^\uparrow)$ faithfully in
$\mathcal{O}(n^3 k)$ space and $\mathcal{O}(n^4 k^2 \log k)$ time (both `dpStepsUnrank` and the
actual step counter `boundedUnrankDPSteps`). -/
theorem boundedUnrank_complexity {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) :
    dpSpaceUnrank k n ≤ 25 * n ^ 3 * k ∧
      dpStepsUnrank k n ≤ 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k ∧
      ∀ w r, w ≤ k * n → 1 ≤ r → r ≤ cardLowerWeightStrings k n w →
        boundedUnrankDPSteps k n w r ≤ 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k ∧
          boundedUnrankDP k n w r = boundedUnrank k n w r ∧
          boundedUnrankDP k n w r ∈ lowerWeightStrings k n w ∧
          cyclicSubstring (boundedGranddaddy k n w) n r = boundedUnrankDP k n w r ∧
          boundedRankDP k n w (boundedUnrankDP k n w r) = r := by
  refine ⟨dpSpaceUnrank_le hk.le hn, dpStepsUnrank_le hk hn, fun w r hw hr1 hr2 ↦ ?_⟩
  rcases boundedUnrankDP_spec hk.le hn hw hr1 hr2 with ⟨hmem, hcs⟩
  exact ⟨boundedUnrankDPSteps_le hk hn w r, boundedUnrankDP_eq_boundedUnrank hk.le hn hw hr1 hr2,
    hmem, hcs, boundedRankDP_boundedUnrankDP hk.le hn hw hr1 hr2⟩

/-- Uniform unranking complexity theorem for $\mathcal{G}_k(n, w^\uparrow)$ covering all
$1 \le k$ and $1 \le n$ via `max 1 (Nat.clog 2 k)`. -/
theorem boundedUnrank_complexity_all {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceUnrank k n ≤ 25 * n ^ 3 * k ∧
      dpStepsUnrank k n ≤ 250 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) ∧
      ∀ w r, w ≤ k * n → 1 ≤ r → r ≤ cardLowerWeightStrings k n w →
        boundedUnrankDPSteps k n w r ≤ 250 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) ∧
          boundedUnrankDP k n w r = boundedUnrank k n w r ∧
          boundedUnrankDP k n w r ∈ lowerWeightStrings k n w ∧
          cyclicSubstring (boundedGranddaddy k n w) n r = boundedUnrankDP k n w r ∧
          boundedRankDP k n w (boundedUnrankDP k n w r) = r := by
  refine ⟨dpSpaceUnrank_le hk hn, dpStepsUnrank_le_max hk hn, fun w r hw hr1 hr2 ↦ ?_⟩
  rcases boundedUnrankDP_spec hk hn hw hr1 hr2 with ⟨hmem, hcs⟩
  exact ⟨boundedUnrankDPSteps_le_max hk hn w r, boundedUnrankDP_eq_boundedUnrank hk hn hw hr1 hr2,
    hmem, hcs, boundedRankDP_boundedUnrankDP hk hn hw hr1 hr2⟩

/-- Concrete DP decoding verification at $k = 4, n = 3, w = 9, r = 3$: `boundedUnrankDP`
produces $\mathtt{423}$ and `boundedRankDP` recovers rank $3$. -/
theorem boundedUnrankDP_example_four_three_nine :
    boundedUnrankDP 4 3 9 3 = [4, 2, 3] ∧
      boundedRankDP 4 3 9 [4, 2, 3] = 3 := by
  have hS : 3 ≤ cardLowerWeightStrings 4 3 9 :=
    le_cardLowerWeightStrings (by omega) (by omega) (by omega : 9 < 4 * 3)
  have hun : boundedUnrankDP 4 3 9 3 = [4, 2, 3] := by
    rw [boundedUnrankDP_eq_boundedUnrank (by omega) (by omega) (by omega) (by omega) hS]
    exact boundedUnrank_example_four_three_nine.2.2.2.1
  have hrk : boundedRankDP 4 3 9 [4, 2, 3] = 3 := by
    rw [← hun]
    exact boundedRankDP_boundedUnrankDP (by omega) (by omega) (by omega) (by omega) hS
  exact ⟨hun, hrk⟩

end Papers.arxiv_2603_11934
