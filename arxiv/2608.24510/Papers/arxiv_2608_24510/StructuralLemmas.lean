module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.Caterpillar
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spine-Degree-Lemma and Embedding Stars into Paths

Formalizes the two structural lemmas of Section 3 (`main.tex:1562-1602`) and the exact
star-in-path excess stretch `\sigma(n)`:

- **Spine-Degree-Lemma** (`lm:degree_lemma`, `main.tex:1566-1577`): `spine_degree_lemma`,
  `spine_degree_lemma_degree`, and `spine_degree_lemma_legged`.
- **Embedding Stars into Paths** (`lm:star_into_path`, `main.tex:1581-1601`): `starPathCost`,
  `optimal_starPathCost_iff`, `isOptimalMLA_starGraph_iff`, and `sum_dist_injective_ge_and_eq`.
- **Case-1 Formalization Note** (`sigma_literal_even_counterexample`): disproves the literal
  even-case formula `(n - 1)^2 / 4` at `main.tex:1082` and provides the sharp integer formula
  `sigma n = ((n - 1) / 2) * ((n - 2) / 2)`.
-/

public section

namespace Papers.arxiv_2608_24510

/-! ### Spine-Degree-Lemma (`lm:degree_lemma`, `main.tex:1566-1577`) -/

/-- Exact cost identity for swapping a spine vertex `s = L.spineVert i` with one of its legs
`u ∈ L.legs i`: `\cost(G, C') + \deg_G(u) = \cost(G, C) + \deg_G(s)`. -/
theorem graphCost_swap_spine_leg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : CaterpillarLayout V) (i : Fin L.spine.length)
    {u : V} (hu : u ∈ L.legs i) :
    graphCost G (L.swapVerts (L.spineVert i) u).toSimpleGraph + G.degree u =
      graphCost G L.toSimpleGraph + G.degree (L.spineVert i) := by
  classical
  set s := L.spineVert i
  set C := L.toSimpleGraph
  set C' := (L.swapVerts s u).toSimpleGraph
  have hsu : s ≠ u := ((L.mem_legs i u).mp hu).2.symm
  have hseg_u : L.segIdx u = i := ((L.mem_legs i u).mp hu).1
  have hseg_s : L.segIdx s = i := L.segIdx_spineVert i
  have hleg_u : L.IsLeg u := ((L.mem_legs_iff_isLeg i u).mp hu).2
  have hnotleg_s : ¬L.IsLeg s := L.not_isLeg_spineVert i
  have hdist_swap : ∀ a b : V, C'.dist a b = C.dist (Equiv.swap s u a) (Equiv.swap s u b) :=
    fun a b ↦ L.dist_swapVerts s u a b
  have hdist_su : C.dist s u = 1 := by
    rw [L.dist_toSimpleGraph hsu, hseg_s, hseg_u]
    simp [hnotleg_s, hleg_u]
  have hdist_diff : ∀ w : V, w ≠ s → w ≠ u → C.dist u w = C.dist s w + 1 := by
    intro w hws hwu
    rw [L.dist_toSimpleGraph hwu.symm, L.dist_toSimpleGraph hws.symm, hseg_u, hseg_s]
    simp only [hleg_u, hnotleg_s, ↓reduceIte]
    omega
  have h2 : 2 * (graphCost G C' + G.degree u) = 2 * (graphCost G C + G.degree s) := by
    have hdeg_eq : ∀ v : V, G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      congr 1
      ext w
      simp
    rw [mul_add, mul_add, two_mul_graphCost, two_mul_graphCost]
    have hpt : ∀ a b : V, G.Adj a b →
        C'.dist a b + (if a = u then 1 else 0) + (if b = u then 1 else 0) =
          C.dist a b + (if a = s then 1 else 0) + (if b = s then 1 else 0) := by
      intro a b hab
      have hne : a ≠ b := G.ne_of_adj hab
      rw [hdist_swap]
      by_cases has : a = s
      · subst has
        by_cases hbu : b = u
        · subst hbu
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hsu, hsu.symm,
            SimpleGraph.dist_comm]
        · have hbs : b ≠ s := hne.symm
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbs hbu,
            hsu, hbu, hbs, ↓reduceIte, add_zero]
          exact hdist_diff b hbs hbu
      · by_cases hau : a = u
        · rw [hau] at hne ⊢
          by_cases hbs : b = s
          · rw [hbs]
            simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hsu, hsu.symm,
              SimpleGraph.dist_comm]
          · have hbu : b ≠ u := hne.symm
            simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbs hbu,
              hsu.symm, hbu, hbs, ↓reduceIte, add_zero]
            have := hdist_diff b hbs hbu
            omega
        · by_cases hbs : b = s
          · rw [hbs]
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne has hau,
              hsu, hau, has, ↓reduceIte, add_zero]
            rw [show C.dist a u = C.dist u a from SimpleGraph.dist_comm,
              show C.dist a s = C.dist s a from SimpleGraph.dist_comm]
            exact hdist_diff a has hau
          · by_cases hbu : b = u
            · rw [hbu]
              simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne has hau,
                hsu.symm, hau, has, ↓reduceIte, add_zero]
              rw [show C.dist a s = C.dist s a from SimpleGraph.dist_comm,
                show C.dist a u = C.dist u a from SimpleGraph.dist_comm]
              have := hdist_diff a has hau
              omega
            · simp [Equiv.swap_apply_of_ne_of_ne has hau,
                Equiv.swap_apply_of_ne_of_ne hbs hbu, has, hau, hbs, hbu]
    have hsum_eq :
        ∑ a : V, ∑ b : V, (if G.Adj a b then
            C'.dist a b + (if a = u then 1 else 0) + (if b = u then 1 else 0) else 0) =
        ∑ a : V, ∑ b : V, (if G.Adj a b then
            C.dist a b + (if a = s then 1 else 0) + (if b = s then 1 else 0) else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : G.Adj a b
      · simp only [hab, ↓reduceIte]
        exact hpt a b hab
      · simp only [hab, ↓reduceIte]
    have hexpand : ∀ (H : SimpleGraph V) (x : V),
        ∑ a : V, ∑ b : V, (if G.Adj a b then
            H.dist a b + (if a = x then 1 else 0) + (if b = x then 1 else 0) else 0) =
          (∑ a : V, ∑ b : V, if G.Adj a b then H.dist a b else 0) + 2 * G.degree x := by
      intro H x
      have hsplit : ∀ a b : V,
          (if G.Adj a b then H.dist a b + (if a = x then 1 else 0) + (if b = x then 1 else 0)
            else 0) =
          (if G.Adj a b then H.dist a b else 0) +
          (if G.Adj a b then (if a = x then 1 else 0) else 0) +
          (if G.Adj a b then (if b = x then 1 else 0) else 0) := by
        intro a b; split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hA : ∑ a : V, ∑ b : V, (if G.Adj a b then (if a = x then 1 else 0) else 0) =
          G.degree x := by
        rw [hdeg_eq x]
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun b _ ↦ by simp
        · intro a _ hax
          exact Finset.sum_eq_zero fun b _ ↦ by simp [hax]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hB : ∑ a : V, ∑ b : V, (if G.Adj a b then (if b = x then 1 else 0) else 0) =
          G.degree x := by
        rw [Finset.sum_comm, hdeg_eq x]
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun a _ ↦ by simp [G.adj_comm]
        · intro b _ hbx
          exact Finset.sum_eq_zero fun a _ ↦ by simp [hbx]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hA, hB]; omega
    rw [hexpand C' u, hexpand C s] at hsum_eq
    exact hsum_eq
  omega

/-- **Spine-Degree-Lemma (`lm:degree_lemma`, `main.tex:1566-1577`)**: for any graph class `ℋ`
closed under graph isomorphism (in particular degree-`Δ` or `Δ`-legged caterpillars), if
`L.toSimpleGraph` is optimal for `G` in `ℋ`, then every spine vertex `L.spineVert i` achieves
maximum `G`-degree in its segment `L.segVerts i`, and swapping it with any equal-degree vertex
in `L.segVerts i` preserves optimality. -/
theorem spine_degree_lemma {V : Type*} [Fintype V] {ℋ : Set (SimpleGraph V)}
    (hiso : ∀ {C D : SimpleGraph V}, Nonempty (C ≃g D) → C ∈ ℋ → D ∈ ℋ)
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : CaterpillarLayout V}
    (hopt : IsOptimalFor ℋ G L.toSimpleGraph) (i : Fin L.spine.length) :
    (∀ v ∈ L.segVerts i, G.degree v ≤ G.degree (L.spineVert i)) ∧
    (∀ v ∈ L.segVerts i, G.degree v = G.degree (L.spineVert i) →
      IsOptimalFor ℋ G (L.swapVerts (L.spineVert i) v).toSimpleGraph) := by
  classical
  have hopt' := isOptimalFor_iff.mp hopt
  constructor
  · intro v hv
    by_cases hvs : v = L.spineVert i
    · rw [hvs]
    · have hvleg : v ∈ L.legs i := (L.mem_legs i v).mpr ⟨(L.mem_segVerts i v).mp hv, hvs⟩
      have hmem : (L.swapVerts (L.spineVert i) v).toSimpleGraph ∈ ℋ :=
        hiso ⟨L.swapVertsIso (L.spineVert i) v⟩ hopt'.1
      have hle := hopt'.2 _ hmem
      have heq := graphCost_swap_spine_leg G L i hvleg
      omega
  · intro v hv hdeg
    have hmem : (L.swapVerts (L.spineVert i) v).toSimpleGraph ∈ ℋ :=
      hiso ⟨L.swapVertsIso (L.spineVert i) v⟩ hopt'.1
    refine isOptimalFor_iff.mpr ⟨hmem, fun H' hH' ↦ ?_⟩
    by_cases hvs : v = L.spineVert i
    · subst hvs
      have hEq : (L.swapVerts (L.spineVert i) (L.spineVert i)).toSimpleGraph =
          L.toSimpleGraph :=
        L.swapVerts_self_toSimpleGraph (L.spineVert i)
      rw [hEq]
      exact hopt'.2 H' hH'
    · have hvleg : v ∈ L.legs i := (L.mem_legs i v).mpr ⟨(L.mem_segVerts i v).mp hv, hvs⟩
      have heq := graphCost_swap_spine_leg G L i hvleg
      have hle := hopt'.2 H' hH'
      omega

/-- Specialization of `spine_degree_lemma` to degree-`Δ` caterpillars. -/
theorem spine_degree_lemma_degree {V : Type*} [Fintype V] {Δ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : CaterpillarLayout V}
    (hopt : IsOptimalFor (degreeCaterpillars V Δ) G L.toSimpleGraph)
    (i : Fin L.spine.length) :
    (∀ v ∈ L.segVerts i, G.degree v ≤ G.degree (L.spineVert i)) ∧
    (∀ v ∈ L.segVerts i, G.degree v = G.degree (L.spineVert i) →
      IsOptimalFor (degreeCaterpillars V Δ) G (L.swapVerts (L.spineVert i) v).toSimpleGraph) :=
  spine_degree_lemma (fun ⟨e⟩ h ↦ mem_degreeCaterpillars.mpr <|
    (isDegreeCaterpillar_iso e).mp (mem_degreeCaterpillars.mp h)) hopt i

/-- Specialization of `spine_degree_lemma` to `Δ`-legged caterpillars. -/
theorem spine_degree_lemma_legged {V : Type*} [Fintype V] {Δ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : CaterpillarLayout V}
    (hopt : IsOptimalFor (leggedCaterpillars V Δ) G L.toSimpleGraph)
    (i : Fin L.spine.length) :
    (∀ v ∈ L.segVerts i, G.degree v ≤ G.degree (L.spineVert i)) ∧
    (∀ v ∈ L.segVerts i, G.degree v = G.degree (L.spineVert i) →
      IsOptimalFor (leggedCaterpillars V Δ) G (L.swapVerts (L.spineVert i) v).toSimpleGraph) :=
  spine_degree_lemma (fun ⟨e⟩ h ↦ mem_leggedCaterpillars.mpr <|
    (isLeggedCaterpillar_iso e).mp (mem_leggedCaterpillars.mp h)) hopt i

/-! ### `sigma`, Case-1 counterexample, and Embedding Stars into Paths (`lm:star_into_path`) -/

/-- Exact excess stretch `\sigma(n)` of an optimal embedding of the star `K_{1, n-1}` into `P_n`:
`((n - 1) / 2) * ((n - 2) / 2)`, which equals `(n - 1)^2 / 4 - (n - 1) / 2` for odd `n` and
`(n - 2)^2 / 4` for even `n` (sharp repair of the even-case typo at `main.tex:1082`). -/
def sigma (n : ℕ) : ℕ :=
  ((n - 1) / 2) * ((n - 2) / 2)

theorem sigma_eq (n : ℕ) : sigma n = ((n - 1) / 2) * ((n - 2) / 2) := by
  rfl

theorem sigma_odd {m : ℕ} : sigma (2 * m + 1) = m * (m - 1) := by
  unfold sigma
  have h1 : (2 * m + 1 - 1) / 2 = m := by omega
  have h2 : (2 * m + 1 - 2) / 2 = m - 1 := by omega
  rw [h1, h2]

theorem sigma_even {m : ℕ} : sigma (2 * m) = (m - 1) * (m - 1) := by
  unfold sigma
  have h1 : (2 * m - 1) / 2 = m - 1 := by omega
  have h2 : (2 * m - 2) / 2 = m - 1 := by omega
  rw [h1, h2]

theorem sigma_succ (n : ℕ) (hn : 1 ≤ n) :
    sigma (n + 1) = sigma n + (n + 1) / 2 - 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h1 : m + m = 2 * m := by omega
    rw [h1, sigma_odd, sigma_even]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
  · have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h1, sigma_even, sigma_odd]
    have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
    rw [hdiv]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega

/-- The literal formula for `\sigma(n)` printed in `main.tex:1079-1083` evaluated over `ℚ`. -/
def sigmaLiteralRat (n : ℕ) : ℚ :=
  if Odd n then ((n : ℚ) - 1) ^ 2 / 4 - ((n : ℚ) - 1) / 2
  else ((n : ℚ) - 1) ^ 2 / 4

/-- **Formalization Note (Case 1 counterexample, `main.tex:1082`)**: for every even `n`, the
literal even-case formula `(n - 1)^2 / 4` at `main.tex:1082` differs from the true star-in-path
excess stretch `\sigma(n)` (and is not even an integer; e.g. `1/4 ≠ 0` at `n = 2` and
`9/4 ≠ 1` at `n = 4`). -/
theorem sigma_literal_even_counterexample :
    sigmaLiteralRat 2 = 1 / 4 ∧ sigma 2 = 0 ∧ sigmaLiteralRat 4 = 9 / 4 ∧ sigma 4 = 1 ∧
    ∀ m : ℕ, sigmaLiteralRat (2 * m) ≠ (sigma (2 * m) : ℚ) := by
  have hno2 : ¬Odd 2 := by decide
  have hno4 : ¬Odd 4 := by decide
  refine ⟨by simp [sigmaLiteralRat, hno2]; norm_num, rfl,
    by simp [sigmaLiteralRat, hno4]; norm_num, rfl, fun m ↦ ?_⟩
  have hev : ¬Odd (2 * m) := by simp
  simp only [sigmaLiteralRat, hev, ↓reduceIte, sigma_even]
  intro heq
  cases m with
  | zero => norm_num at heq
  | succ k =>
    simp only [Nat.add_sub_cancel] at heq
    have h1 : (((2 * (k + 1) : ℕ) : ℚ) - 1) ^ 2 = 4 * ((k : ℚ) ^ 2) := by
      push_cast at heq ⊢
      linarith
    have h2 : (4 * (k : ℚ) + 1) = 0 := by
      push_cast at h1
      nlinarith
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith

/-- Cost of embedding the star `K_{1, n-1}` into `P_n` when the center is placed at 0-indexed
position `j < n`. -/
def starPathCost (n j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Int.natAbs ((j : ℤ) - (k : ℤ))

theorem two_mul_starPathCost {n j : ℕ} (hj : j < n) :
    2 * starPathCost n j = j * (j + 1) + (n - 1 - j) * (n - j) := by
  unfold starPathCost
  have hsplit : Finset.range n = Finset.range (j + 1) ∪ Finset.Ico (j + 1) n := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hL : 2 * ∑ k ∈ Finset.range (j + 1), Int.natAbs ((j : ℤ) - (k : ℤ)) = j * (j + 1) := by
    have hrew : ∑ k ∈ Finset.range (j + 1), Int.natAbs ((j : ℤ) - (k : ℤ)) =
        ∑ k ∈ Finset.range (j + 1), (j - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; omega
    rw [hrew]
    have hbij : ∑ k ∈ Finset.range (j + 1), (j - k) = ∑ d ∈ Finset.range (j + 1), d := by
      refine Finset.sum_bij (fun k _ ↦ j - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro d hd; rw [Finset.mem_range] at hd
        exact ⟨j - d, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have htri := Finset.sum_range_id (j + 1)
    simp only [Nat.add_sub_cancel] at htri
    rw [htri]
    have hev := Nat.even_mul_succ_self j
    rcases hev with ⟨t, ht⟩
    have : (j + 1) * j = 2 * t := by linarith
    omega
  have hR : 2 * ∑ k ∈ Finset.Ico (j + 1) n, Int.natAbs ((j : ℤ) - (k : ℤ)) =
      (n - 1 - j) * (n - j) := by
    have hbij : ∑ k ∈ Finset.Ico (j + 1) n, Int.natAbs ((j : ℤ) - (k : ℤ)) =
        ∑ d ∈ Finset.range (n - j), d := by
      have h0 : ∑ d ∈ Finset.range (n - j), d = ∑ d ∈ Finset.Ico 1 (n - j), d := by
        cases hnj : n - j with
        | zero => omega
        | succ m =>
          rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 1)]
          simp
      rw [h0]
      refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro d hd; rw [Finset.mem_Ico] at hd
        exact ⟨j + d, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
    rw [hbij]
    have htri := Finset.sum_range_id (n - j)
    have hev := Nat.even_mul_succ_self (n - 1 - j)
    rcases hev with ⟨t, ht⟩
    have hprod : (n - j) * (n - j - 1) = 2 * t := by
      have : n - j - 1 = n - 1 - j := by omega
      have : n - 1 - j + 1 = n - j := by omega
      nlinarith
    have hprod2 : (n - 1 - j) * (n - j) = 2 * t := by
      have : n - 1 - j + 1 = n - j := by omega
      nlinarith
    omega
  rw [hL, hR]

theorem starPathCost_ge {n j : ℕ} (hj : j < n) :
    n - 1 + sigma n ≤ starPathCost n j := by
  have h2 := two_mul_starPathCost hj
  suffices 2 * (n - 1 + sigma n) ≤ j * (j + 1) + (n - 1 - j) * (n - j) by omega
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h1 : m + m = 2 * m := by omega
    rw [h1] at hj ⊢
    rw [sigma_even]
    have hsq : (0 : ℤ) ≤ (2 * (j : ℤ) - 2 * m + 1) ^ 2 - 1 := by
      have hne : 2 * (j : ℤ) - 2 * m + 1 ≠ 0 := by omega
      have habs : 1 ≤ |2 * (j : ℤ) - 2 * m + 1| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      nlinarith [sq_abs (2 * (j : ℤ) - 2 * m + 1)]
    have hcast : (((j * (j + 1) + (2 * m - 1 - j) * (2 * m - j) : ℕ) : ℤ)) =
        (j : ℤ) * (j + 1) + (2 * m - 1 - j) * (2 * m - j) := by
      push_cast; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]; push_cast; ring
    have hcastL : (((2 * (2 * m - 1 + (m - 1) * (m - 1)) : ℕ) : ℤ)) =
        2 * ((2 * m - 1 : ℤ) + (m - 1) * (m - 1)) := by
      push_cast; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hz : (((2 * (2 * m - 1 + (m - 1) * (m - 1)) : ℕ) : ℤ)) ≤
        (((j * (j + 1) + (2 * m - 1 - j) * (2 * m - j) : ℕ) : ℤ)) := by
      rw [hcast, hcastL]; nlinarith
    exact_mod_cast hz
  · rw [sigma_odd]
    cases m with
    | zero =>
      have : j = 0 := by omega
      subst this; simp
    | succ k =>
      have hcast :
          (((j * (j + 1) + (2 * (k + 1) + 1 - 1 - j) * (2 * (k + 1) + 1 - j) : ℕ) : ℤ)) =
          (j : ℤ) * (j + 1) + (2 * (k + 1) - j) * (2 * (k + 1) + 1 - j) := by
        push_cast
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      have hcastL : (((2 * (2 * (k + 1) + 1 - 1 + (k + 1) * (k + 1 - 1)) : ℕ) : ℤ)) =
          2 * (2 * ((k : ℤ) + 1) + ((k : ℤ) + 1) * k) := by
        simp only [Nat.add_sub_cancel]
        push_cast; ring
      have hz : (((2 * (2 * (k + 1) + 1 - 1 + (k + 1) * (k + 1 - 1)) : ℕ) : ℤ)) ≤
          (((j * (j + 1) + (2 * (k + 1) + 1 - 1 - j) * (2 * (k + 1) + 1 - j) : ℕ) : ℤ)) := by
        rw [hcast, hcastL]
        nlinarith [sq_nonneg ((j : ℤ) - (k + 1))]
      exact_mod_cast hz

/-- **Embedding Stars into Paths (`lm:star_into_path`, `main.tex:1581-1601`)**:
the center `c` at 0-indexed position `j < n` achieves the minimum embedding cost
`(n - 1) + sigma n` in `P_n` if and only if `j = n / 2` (for odd `n`, corresponding to
1-indexed `\lceil n/2 \rceil`) or `j = n / 2 - 1` or `j = n / 2` (for even `n`, corresponding
to 1-indexed `n/2` or `n/2 + 1`). -/
theorem optimal_starPathCost_iff {n j : ℕ} (hj : j < n) :
    starPathCost n j = n - 1 + sigma n ↔
      (Odd n ∧ j = n / 2) ∨ (Even n ∧ (j = n / 2 - 1 ∨ j = n / 2)) := by
  have h2 := two_mul_starPathCost hj
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h1 : m + m = 2 * m := by omega
    rw [h1] at hj h2 ⊢
    have hnotodd : ¬Odd (2 * m) := by simp
    have heven : Even (2 * m) := ⟨m, by omega⟩
    have hdiv : 2 * m / 2 = m := by omega
    simp only [hnotodd, false_and, heven, true_and, false_or, hdiv, sigma_even]
    constructor
    · intro heq
      have hmul : j * (j + 1) + (2 * m - 1 - j) * (2 * m - j) =
          2 * (2 * m - 1 + (m - 1) * (m - 1)) := by omega
      have hz : ((j : ℤ) * (j + 1) + (2 * m - 1 - j) * (2 * m - j)) =
          2 * (2 * (m : ℤ) - 1 + (m - 1) * (m - 1)) := by
        have hL : (((j * (j + 1) + (2 * m - 1 - j) * (2 * m - j) : ℕ) : ℤ)) =
            (j : ℤ) * (j + 1) + (2 * m - 1 - j) * (2 * m - j) := by
          push_cast; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),
            Nat.cast_sub (by omega)]; push_cast; ring
        have hR : (((2 * (2 * m - 1 + (m - 1) * (m - 1)) : ℕ) : ℤ)) =
            2 * (2 * (m : ℤ) - 1 + (m - 1) * (m - 1)) := by
          push_cast; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← hL, ← hR]; exact_mod_cast hmul
      have hsq : (2 * (j : ℤ) - 2 * m + 1) ^ 2 = 1 := by nlinarith
      have hor : 2 * (j : ℤ) - 2 * m + 1 = 1 ∨ 2 * (j : ℤ) - 2 * m + 1 = -1 :=
        sq_eq_one_iff.mp hsq
      rcases hor with h | h <;> omega
    · rintro (hj_eq | hj_eq)
      · rw [hj_eq] at h2 ⊢
        have : (m - 1) * (m - 1 + 1) + (2 * m - 1 - (m - 1)) * (2 * m - (m - 1)) =
            2 * (2 * m - 1 + (m - 1) * (m - 1)) := by
          cases m with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            have h1 : 2 * (k + 1) - 1 - k = k + 1 := by omega
            have h2 : 2 * (k + 1) - k = k + 2 := by omega
            have h3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [h1, h2, h3]; ring
        omega
      · rw [hj_eq] at h2 ⊢
        have : m * (m + 1) + (2 * m - 1 - m) * (2 * m - m) =
            2 * (2 * m - 1 + (m - 1) * (m - 1)) := by
          cases m with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            have h1 : 2 * (k + 1) - 1 - (k + 1) = k := by omega
            have h2 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
            have h3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [h1, h2, h3]; ring
        omega
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hnoteven : ¬Even (2 * m + 1) := by simp
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [hodd, true_and, hnoteven, false_and, or_false, hdiv, sigma_odd]
    constructor
    · intro heq
      cases m with
      | zero => omega
      | succ k =>
        have hmul : j * (j + 1) + (2 * (k + 1) + 1 - 1 - j) * (2 * (k + 1) + 1 - j) =
            2 * (2 * (k + 1) + 1 - 1 + (k + 1) * (k + 1 - 1)) := by omega
        have hz : ((j : ℤ) * (j + 1) + (2 * (k + 1) - j) * (2 * (k + 1) + 1 - j)) =
            2 * (2 * ((k : ℤ) + 1) + ((k : ℤ) + 1) * k) := by
          have hL :
              (((j * (j + 1) + (2 * (k + 1) + 1 - 1 - j) * (2 * (k + 1) + 1 - j) : ℕ) : ℤ)) =
              (j : ℤ) * (j + 1) + (2 * (k + 1) - j) * (2 * (k + 1) + 1 - j) := by
            push_cast; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hR : (((2 * (2 * (k + 1) + 1 - 1 + (k + 1) * (k + 1 - 1)) : ℕ) : ℤ)) =
              2 * (2 * ((k : ℤ) + 1) + ((k : ℤ) + 1) * k) := by
            simp only [Nat.add_sub_cancel]; push_cast; ring
          rw [← hL, ← hR]; exact_mod_cast hmul
        have hsq : ((j : ℤ) - (k + 1)) ^ 2 = 0 := by nlinarith
        have h0 : (j : ℤ) - (k + 1) = 0 := sq_eq_zero_iff.mp hsq
        omega
    · intro hj_eq
      rw [hj_eq] at h2 ⊢
      cases m with
      | zero => simp at h2; omega
      | succ k =>
        have : (k + 1) * (k + 1 + 1) +
            (2 * (k + 1) + 1 - 1 - (k + 1)) * (2 * (k + 1) + 1 - (k + 1)) =
            2 * (2 * (k + 1) + 1 - 1 + (k + 1) * (k + 1 - 1)) := by
          simp only [Nat.add_sub_cancel]
          have h1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
          have h2 : 2 * (k + 1) + 1 - (k + 1) = k + 2 := by omega
          rw [h1, h2]; ring
        omega

/-- Graph-level statement of **Embedding Stars into Paths** (`lm:star_into_path`,
`main.tex:1581-1601`): for the star graph `starGraph c` on `n` vertices and any linear
arrangement `π : LinearArrangement (Fin n)`, `mlaCost (starGraph c) π = starPathCost n (π c)`,
so `π` is optimal iff `π c` is a median position of `Fin n`. -/
theorem mlaCost_starGraph {n : ℕ} (c : Fin n) (π : LinearArrangement (Fin n)) :
    mlaCost (SimpleGraph.starGraph c) π = starPathCost n (π c).val := by
  classical
  have h2 : 2 * mlaCost (SimpleGraph.starGraph c) π = 2 * starPathCost n (π c).val := by
    rw [mlaCost_eq_graphCost_pathOfArrangement, two_mul_graphCost]
    have hsum : ∑ u : Fin n, ∑ v : Fin n,
        (if (SimpleGraph.starGraph c).Adj u v then (pathOfArrangement π).dist u v else 0) =
        2 * ∑ v : Fin n, Int.natAbs (((π c).val : ℤ) - ((π v).val : ℤ)) := by
      have hsplit : ∀ u v : Fin n,
          (if (SimpleGraph.starGraph c).Adj u v then (pathOfArrangement π).dist u v else 0) =
          (if u = c then Int.natAbs (((π c).val : ℤ) - ((π v).val : ℤ)) else 0) +
          (if v = c then Int.natAbs (((π c).val : ℤ) - ((π u).val : ℤ)) else 0) := by
        intro u v
        by_cases huc : u = c <;> by_cases hvc : v = c
        · subst huc; subst hvc; simp
        · subst huc
          rw [ite_eq_left (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hvc, Or.inl rfl⟩),
            ite_eq_left rfl, ite_eq_right hvc, add_zero, dist_pathOfArrangement]
        · subst hvc
          rw [ite_eq_left (SimpleGraph.starGraph_adj.mpr ⟨huc, Or.inr rfl⟩),
            ite_eq_right huc, ite_eq_left rfl, zero_add, dist_pathOfArrangement]
          omega
        · simp [SimpleGraph.starGraph_adj, huc, hvc]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hA : ∑ u : Fin n, ∑ v : Fin n,
          (if u = c then Int.natAbs (((π c).val : ℤ) - ((π v).val : ℤ)) else 0) =
          ∑ v : Fin n, Int.natAbs (((π c).val : ℤ) - ((π v).val : ℤ)) := by
        rw [Finset.sum_eq_single c]
        · simp
        · intro u _ huc; simp [huc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      have hB : ∑ u : Fin n, ∑ v : Fin n,
          (if v = c then Int.natAbs (((π c).val : ℤ) - ((π u).val : ℤ)) else 0) =
          ∑ v : Fin n, Int.natAbs (((π c).val : ℤ) - ((π v).val : ℤ)) := by
        rw [Finset.sum_comm, Finset.sum_eq_single c]
        · simp
        · intro v _ hvc; simp [hvc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [hA, hB]; omega
    rw [hsum]
    congr 1
    unfold starPathCost
    let π' : Fin n ≃ Fin n := π.trans (finCongr (Fintype.card_fin n))
    have heq : ∑ v : Fin n, Int.natAbs (((π c).val : ℤ) - ((π v).val : ℤ)) =
        ∑ k : Fin n, Int.natAbs (((π c).val : ℤ) - (k.val : ℤ)) := by
      refine Fintype.sum_equiv π' _ _ fun x ↦ ?_
      simp [π']
    rw [heq, Fin.sum_univ_eq_sum_range (fun k ↦ Int.natAbs (((π c).val : ℤ) - (k : ℤ)))]
  omega

/-- **Embedding Stars into Paths** (`lm:star_into_path`, `main.tex:1581-1601`):
a linear arrangement `π` of `starGraph c` on `Fin n` is optimal if and only if `π c` is at the
middle position (`n / 2` for odd `n`, or `n / 2 - 1` / `n / 2` for even `n`). -/
theorem isOptimalMLA_starGraph_iff {n : ℕ} (c : Fin n) (π : LinearArrangement (Fin n)) :
    IsOptimalMLA (SimpleGraph.starGraph c) π ↔
      (Odd n ∧ (π c).val = n / 2) ∨
        (Even n ∧ ((π c).val = n / 2 - 1 ∨ (π c).val = n / 2)) := by
  have hn : 0 < n := Fin.pos c
  let j0 : Fin n := ⟨n / 2, by omega⟩
  let π0 : LinearArrangement (Fin n) :=
    (Equiv.swap c j0).trans (finCongr (Fintype.card_fin n).symm)
  have hπ0 : (π0 c).val = n / 2 := by simp [π0, j0]
  have hcost0 : mlaCost (SimpleGraph.starGraph c) π0 = n - 1 + sigma n := by
    rw [mlaCost_starGraph, hπ0]
    exact (optimal_starPathCost_iff (by omega : n / 2 < n)).mpr (by
      rcases Nat.even_or_odd n with hev | hodd
      · exact Or.inr ⟨hev, Or.inr rfl⟩
      · exact Or.inl ⟨hodd, rfl⟩)
  have hlt_c : (π c).val < n := lt_of_lt_of_eq (π c).isLt (Fintype.card_fin n)
  have hopt_iff : IsOptimalMLA (SimpleGraph.starGraph c) π ↔
      starPathCost n (π c).val = n - 1 + sigma n := by
    rw [isOptimalMLA_iff]
    constructor
    · intro hopt
      have h1 : mlaCost (SimpleGraph.starGraph c) π ≤ mlaCost (SimpleGraph.starGraph c) π0 :=
        hopt π0
      rw [mlaCost_starGraph, hcost0] at h1
      have h2 := starPathCost_ge hlt_c
      omega
    · intro heq π'
      rw [mlaCost_starGraph, mlaCost_starGraph, heq]
      exact starPathCost_ge (lt_of_lt_of_eq (π' c).isLt (Fintype.card_fin n))
  rw [hopt_iff]
  exact optimal_starPathCost_iff hlt_c

/-- For any injective placement `f : Fin m → ℕ` of `m` distinct vertices along a line and any
center `c : Fin m`, the sum of distances from `f c` to all `f i` is at least
`(m - 1) + sigma m`, with equality only if the image of `f` is a contiguous interval of length
`m` and `f c` sits at a median position of that interval. -/
theorem sum_dist_injective_ge_and_eq {m : ℕ} (f : Fin m → ℕ) (hf : Function.Injective f)
    (c : Fin m) :
    (m - 1) + sigma m ≤ ∑ i : Fin m, Int.natAbs ((f c : ℤ) - (f i : ℤ)) ∧
    (∑ i : Fin m, Int.natAbs ((f c : ℤ) - (f i : ℤ)) = (m - 1) + sigma m →
      ∃ base : ℕ, (∀ i : Fin m, base ≤ f i ∧ f i < base + m) ∧
        ((Odd m ∧ f c = base + m / 2) ∨
          (Even m ∧ (f c = base + (m / 2 - 1) ∨ f c = base + m / 2)))) := by
  classical
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin m ≃o S := S.orderIsoOfFin hScard
  let pos : Fin m → ℕ := fun k ↦ (g k).1
  have hpos_strict : StrictMono pos := fun a b hab ↦ g.strictMono hab
  have hpos_gap : ∀ a b : Fin m,
      Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ Int.natAbs ((pos a : ℤ) - (pos b : ℤ)) := by
    intro a b
    have hmono : ∀ x y : Fin m, x ≤ y → y.val - x.val ≤ pos y - pos x := by
      intro x y hxy
      suffices ∀ d (u v : Fin m), u.val + d = v.val → d ≤ pos v - pos u by
        exact this (y.val - x.val) x y (Nat.add_sub_of_le hxy)
      intro d
      induction d with
      | zero => intro _ _ _; omega
      | succ d ih =>
        intro u v huv
        let u' : Fin m := ⟨u.val + 1, by omega⟩
        have hlt : pos u < pos u' := hpos_strict (show u < u' by simp [Fin.lt_def, u'])
        have hih := ih u' v (by simp [u']; omega)
        have hle' : pos u' ≤ pos v :=
          hpos_strict.monotone (show u' ≤ v by simp [Fin.le_def, u']; omega)
        omega
    rcases le_total a b with hab | hba
    · have h1 := hmono a b hab
      have h2 := hpos_strict.monotone hab
      omega
    · have h1 := hmono b a hba
      have h2 := hpos_strict.monotone hba
      omega
  have hc_mem : f c ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ c)
  let kc : Fin m := g.symm ⟨f c, hc_mem⟩
  have hpos_kc : pos kc = f c := by simp [pos, kc]
  have hsum_eq : ∑ i : Fin m, Int.natAbs ((f c : ℤ) - (f i : ℤ)) =
      ∑ k : Fin m, Int.natAbs ((pos kc : ℤ) - (pos k : ℤ)) := by
    rw [hpos_kc]
    have h1 : ∑ i : Fin m, Int.natAbs ((f c : ℤ) - (f i : ℤ)) =
        ∑ x ∈ S, Int.natAbs ((f c : ℤ) - (x : ℤ)) := by
      dsimp only [S]
      exact (Finset.sum_image (f := fun x : ℕ ↦ Int.natAbs ((f c : ℤ) - (x : ℤ)))
        (g := f) fun _ _ _ _ h ↦ hf h).symm
    rw [h1]
    refine (Finset.sum_bij (fun (k : Fin m) _ ↦ pos k) ?_ ?_ ?_ ?_).symm
    · intro k _; exact (g k).2
    · intro k₁ _ k₂ _ h; exact g.injective (Subtype.ext h)
    · intro x hx; exact ⟨g.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [pos]⟩
    · intro _ _; rfl
  have hstar_le : starPathCost m kc.val ≤
      ∑ k : Fin m, Int.natAbs ((pos kc : ℤ) - (pos k : ℤ)) := by
    unfold starPathCost
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Int.natAbs ((kc.val : ℤ) - (k : ℤ)))]
    exact Finset.sum_le_sum fun k _ ↦ hpos_gap kc k
  have hge : (m - 1) + sigma m ≤ ∑ i : Fin m, Int.natAbs ((f c : ℤ) - (f i : ℤ)) := by
    rw [hsum_eq]
    exact (starPathCost_ge kc.isLt).trans hstar_le
  refine ⟨hge, fun heq ↦ ?_⟩
  have hstar_eq : starPathCost m kc.val = (m - 1) + sigma m := by
    have := starPathCost_ge kc.isLt
    omega
  have hsum_tight : ∑ k : Fin m, Int.natAbs ((pos kc : ℤ) - (pos k : ℤ)) =
      ∑ k : Fin m, Int.natAbs ((kc.val : ℤ) - (k.val : ℤ)) := by
    have h1 : starPathCost m kc.val = ∑ k : Fin m, Int.natAbs ((kc.val : ℤ) - (k.val : ℤ)) := by
      unfold starPathCost
      rw [← Fin.sum_univ_eq_sum_range]
    omega
  have hpt_eq : ∀ k : Fin m,
      Int.natAbs ((pos kc : ℤ) - (pos k : ℤ)) = Int.natAbs ((kc.val : ℤ) - (k.val : ℤ)) := by
    intro k
    by_contra hne
    have hlt : Int.natAbs ((kc.val : ℤ) - (k.val : ℤ)) <
        Int.natAbs ((pos kc : ℤ) - (pos k : ℤ)) :=
      lt_of_le_of_ne (hpos_gap kc k) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun j _ ↦ hpos_gap kc j) ⟨k, Finset.mem_univ k, hlt⟩
    omega
  let base := pos ⟨0, Fin.pos c⟩
  have hpos_eq : ∀ k : Fin m, pos k = base + k.val := by
    intro k
    have h0 := hpt_eq ⟨0, Fin.pos c⟩
    have hkc0 : pos kc = base + kc.val := by
      have hle0 : pos ⟨0, Fin.pos c⟩ ≤ pos kc :=
        hpos_strict.monotone (show (⟨0, Fin.pos c⟩ : Fin m) ≤ kc by simp [Fin.le_def])
      dsimp only [base] at *
      omega
    have hk := hpt_eq k
    rcases le_total kc k with hle | hle
    · have hple := hpos_strict.monotone hle
      omega
    · have hple := hpos_strict.monotone hle
      omega
  refine ⟨base, fun i ↦ ?_, ?_⟩
  · let ki : Fin m := g.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    have hfi : f i = pos ki := by simp [pos, ki]
    rw [hfi, hpos_eq ki]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  · rw [← hpos_kc, hpos_eq kc]
    rcases (optimal_starPathCost_iff kc.isLt).mp hstar_eq with ⟨hodd, hkc⟩ | ⟨hev, hkc | hkc⟩
    · exact Or.inl ⟨hodd, by rw [hkc]⟩
    · exact Or.inr ⟨hev, Or.inl (by rw [hkc])⟩
    · exact Or.inr ⟨hev, Or.inr (by rw [hkc])⟩

end Papers.arxiv_2608_24510
