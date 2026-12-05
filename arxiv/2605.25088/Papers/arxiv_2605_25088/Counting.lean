/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, "The size of the
   spanning-tree spectrum of simple graphs", arXiv:2605.25088 (v1),
   https://arxiv.org/abs/2605.25088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25088.SimpleGraphFamily

/-!
# Counting Distinct Spanning-Tree Counts and Proof of the Main Theorem (`arXiv:2605.25088`)

Formalizes Section 1 (`\label{sec:introduction}`, lines 62–82) and Section 5
(`\label{sec:counting}`, lines 987–1123) of Vishesh Jain's *The Size of the Spanning-Tree Spectrum
of Simple Graphs* (`main.tex`):

1. **Family spanning-tree spectrum and asymptotic Cayley upper bound (`SimpleGraph`)**:
   `SimpleGraph.familySpanningTreeSpectrum` (`\mathcal{T}(\mathcal{G}) = \{\tau(G) : G \in
   \mathcal{G}\}`), its specialization to `Set.univ`, and the asymptotic Cayley upper bound
   `SimpleGraph.ncard_spanningTreeSpectrum_le_exp_one_add_mul_log`.
2. **Bounded-weight word alphabet and value sets (`SpanningTreeSpectrum`)**:
   `weightWords m q` (`\mathcal{W}_{m,q} = \{2, \dots, q + 1\}^m`) with `(weightWords m q).ncard =
   q ^ m` (`ncard_weightWords`), `continuantDivisorValues m q` (`\{D_{\boldsymbol w}\}`),
   `twinAnchorTreeCounts m q` (`\{\tau(G_{\boldsymbol w})\}`), and the spectrum inclusion and
   cardinality bound `twinAnchorTreeCounts_subset_spanningTreeSpectrum` and
   `ncard_twinAnchorTreeCounts_le_spanningTreeSpectrum`.
3. **Fiber bounds and two-stage divisor counting (`SpanningTreeSpectrum`)**:
   The factorization-fiber bound `ncard_fiber_continuantDivisor_le`, the distinct-divisor lower
   bound `ncard_continuantDivisorValues_ge` (`\eqref{eq:number-distinct-D}`), and Proposition
   `ncard_twinAnchorTreeCounts_ge` (`\label{prop:tree-count-lower-mq}`).
4. **Asymptotic specialization at `q = ⌊ε * m⌋₊` and parameter inversion (`SpanningTreeSpectrum`)**:
   Logarithmic lower bound `log_ncard_twinAnchorTreeCounts_ge` (`\eqref{eq:asymptotic-m}`),
   parameter choice `maximalTwinAnchorParam` with `log_mul_ge_of_maximalTwinAnchorParam` and
   `mlogm_vs_nlogn` (`\eqref{eq:mlogm-vs-nlogn}`), and the superexponential spanning-tree spectrum
   lower bound `SimpleGraph.exp_mul_log_le_ncard_spanningTreeSpectrum` and
   `SimpleGraph.eventually_exp_mul_log_le_ncard_spanningTreeSpectrum` (`\label{thm:main}`).
5. **Intended-domain non-vacuity witness (`SpanningTreeSpectrum`)**:
   `witness_weightWords_and_main_bound`, combining concrete verification at `m = 3`, `q = 2`
   (`|𝒲_{3,2}| = 8`, `![2, 3, 2] ∈ 𝒲_{3,2}`, `40 ∈ continuantDivisorValues 3 2`,
   `1 ≤ (twinAnchorTreeCounts 3 2).ncard`, `twinAnchorTreeCounts 3 2 ⊆ spanningTreeSpectrum 15`)
   with joint non-vacuity of the main theorem at `c = 1 / 8 ∈ (0, 1 / 4)` and `15 ≤ n`.

## Main declarations

- **Family spectrum & Cayley asymptotics (`SimpleGraph`)**:
  `SimpleGraph.familySpanningTreeSpectrum`, `SimpleGraph.familySpanningTreeSpectrum_def`,
  `SimpleGraph.mem_familySpanningTreeSpectrum_iff`, `SimpleGraph.familySpanningTreeSpectrum_univ`,
  `SimpleGraph.ncard_spanningTreeSpectrum_le_exp_one_add_mul_log`.
- **Word alphabet and value sets (`SpanningTreeSpectrum`)**:
  `weightWords`, `weightWords_def`, `mem_weightWords_iff`, `finite_weightWords`,
  `ncard_weightWords`, `continuantDivisorValues`, `continuantDivisorValues_def`,
  `mem_continuantDivisorValues_iff`, `finite_continuantDivisorValues`,
  `twinAnchorTreeCounts`, `twinAnchorTreeCounts_def`, `mem_twinAnchorTreeCounts_iff`,
  `finite_twinAnchorTreeCounts`, `twinAnchorTreeCounts_subset_spanningTreeSpectrum`,
  `ncard_twinAnchorTreeCounts_le_spanningTreeSpectrum`.
- **Counting bounds (`SpanningTreeSpectrum`)**:
  `ncard_fiber_continuantDivisor_le`, `ncard_continuantDivisorValues_ge`,
  `ncard_twinAnchorTreeCounts_ge`.
- **Asymptotic specialization & parameter inversion (`SpanningTreeSpectrum`)**:
  `log_ncard_twinAnchorTreeCounts_ge`, `maximalTwinAnchorParam`,
  `maximalTwinAnchorParam_def`, `twinAnchorVertexCount_maximalTwinAnchorParam_le`,
  `lt_maximalTwinAnchorParam_succ`, `log_mul_ge_of_maximalTwinAnchorParam`, `mlogm_vs_nlogn`.
- **Main theorem (`SimpleGraph`)**:
  `SimpleGraph.exp_mul_log_le_ncard_spanningTreeSpectrum`,
  `SimpleGraph.eventually_exp_mul_log_le_ncard_spanningTreeSpectrum`.
- **Witness (`SpanningTreeSpectrum`)**:
  `witness_weightWords_and_main_bound`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{sec:introduction}`):
    - `\mathcal{T}(\mathcal{G})` (lines 64–66): `SimpleGraph.familySpanningTreeSpectrum*`.
    - `|\mathcal{T}_n| \le n^{n-2} + 1 = \exp((1+o(1))n\log n)` (lines 71–73):
      `SimpleGraph.ncard_spanningTreeSpectrum_le_exp_one_add_mul_log`.
    - `\label{thm:main}` (lines 76–82):
      `SimpleGraph.exp_mul_log_le_ncard_spanningTreeSpectrum`,
      `SimpleGraph.eventually_exp_mul_log_le_ncard_spanningTreeSpectrum`.
  - Section 5 (`\label{sec:counting}`, lines 987–1123):
    - `\mathcal{W}_{m,q}` (line 990): `weightWords*`, `ncard_weightWords`.
    - Spectrum inclusion: `twinAnchorTreeCounts_subset_spanningTreeSpectrum`,
      `ncard_twinAnchorTreeCounts_le_spanningTreeSpectrum`.
    - Factorization fiber bound (lines 1018–1025): `ncard_fiber_continuantDivisor_le`
      (generalized from `1 ≤ D` to all `D : ℤ`).
    - `\eqref{eq:number-distinct-D}` (lines 1042–1046): `ncard_continuantDivisorValues_ge`.
    - `\label{prop:tree-count-lower-mq}` (lines 1002–1075): `ncard_twinAnchorTreeCounts_ge`.
    - `\eqref{eq:asymptotic-m}` (lines 1077–1088): `log_ncard_twinAnchorTreeCounts_ge`.
    - `\eqref{eq:mlogm-vs-nlogn}` (lines 1098–1109): `maximalTwinAnchorParam*`,
      `log_mul_ge_of_maximalTwinAnchorParam`, `mlogm_vs_nlogn`.
    - Proof of `\cref{thm:main}` (lines 1092–1122):
      `SimpleGraph.exp_mul_log_le_ncard_spanningTreeSpectrum`.

-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2605_25088

/-! ### 1. Family Spanning-Tree Spectrum and Asymptotic Cayley Upper Bound -/

section FamilySpectrum

/-- The spanning-tree spectrum `\mathcal{T}(\mathcal{G}) = \{\tau(G) : G \in \mathcal{G}\}` of
a family `𝓖` of simple graphs on vertex type `V`. -/
noncomputable def familySpanningTreeSpectrum {V : Type*} (𝓖 : Set (SimpleGraph V)) : Set ℕ :=
  spanningTreeCount '' 𝓖

/-- Definitional expansion of `familySpanningTreeSpectrum`. -/
theorem familySpanningTreeSpectrum_def {V : Type*} (𝓖 : Set (SimpleGraph V)) :
    familySpanningTreeSpectrum 𝓖 = spanningTreeCount '' 𝓖 := rfl

/-- Membership characterization for `familySpanningTreeSpectrum`. -/
@[simp, grind =]
theorem mem_familySpanningTreeSpectrum_iff {V : Type*} {𝓖 : Set (SimpleGraph V)} {k : ℕ} :
    k ∈ familySpanningTreeSpectrum 𝓖 ↔ ∃ G ∈ 𝓖, spanningTreeCount G = k :=
  Iff.rfl

/-- The spanning-tree spectrum of the full family `(Set.univ : Set (SimpleGraph (Fin n)))`
coincides with `SimpleGraph.spanningTreeSpectrum n`. -/
@[simp, grind =]
theorem familySpanningTreeSpectrum_univ (n : ℕ) :
    familySpanningTreeSpectrum (Set.univ : Set (SimpleGraph (Fin n))) =
      spanningTreeSpectrum n := by
  ext k
  simp [eq_comm]

/-- **Asymptotic Cayley upper bound**: for every `ε > 0`, there exists `N₀ : ℕ` such that for all
`n ≥ N₀`, `|(SimpleGraph.spanningTreeSpectrum n)| ≤ Real.exp ((1 + ε) * n * Real.log n)`. -/
theorem ncard_spanningTreeSpectrum_le_exp_one_add_mul_log {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ((spanningTreeSpectrum n).ncard : ℝ) ≤
        Real.exp ((1 + ε) * (n : ℝ) * Real.log (n : ℝ)) := by
  let N₀ : ℕ := max 3 (⌈Real.exp (Real.log 2 / ε)⌉₊ + 1)
  refine ⟨N₀, fun {n} hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn_log : ⌈Real.exp (Real.log 2 / ε)⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hncard_nat : (spanningTreeSpectrum n).ncard ≤ 2 * n ^ n := by
    have hcay := ncard_spanningTreeSpectrum_le_cayley_add_one n
    have hpow_le : n ^ (n - 2) ≤ n ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 2)
    have hpow_ge1 : 1 ≤ n ^ n := Nat.one_le_pow n n (by omega)
    omega
  have htwo_pow : (2 : ℝ) * (n : ℝ) ^ n =
      Real.exp (Real.log 2 + (n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_natCast (n : ℝ) n,
      Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (n : ℝ)]
  have hexp_le : Real.exp (Real.log 2 / ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast hn_log : (⌈Real.exp (Real.log 2 / ε)⌉₊ : ℝ) < (n : ℝ)).le
  have hlog2_le : Real.log 2 ≤ ε * Real.log (n : ℝ) := by
    have hlog_ge : Real.log 2 / ε ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (Real.log 2 / ε)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hlog_ge
  have hmul_n : ε * Real.log (n : ℝ) ≤ ε * (n : ℝ) * Real.log (n : ℝ) := by
    have h1 := le_mul_of_one_le_left (mul_nonneg hε.le (Real.log_nonneg hn_ge1)) hn_ge1
    linarith
  have hexp_mono : Real.exp (Real.log 2 + (n : ℝ) * Real.log (n : ℝ)) ≤
      Real.exp ((1 + ε) * (n : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact (by exact_mod_cast hncard_nat : ((spanningTreeSpectrum n).ncard : ℝ) ≤
    2 * (n : ℝ) ^ n).trans (htwo_pow.symm ▸ hexp_mono)

end FamilySpectrum

/-! ### 2. Bounded-Weight Word Alphabet and Value Sets -/

section WeightWords

/-- The word alphabet `𝒲_{m,q} = {2, …, q + 1}^m` of integer weight vectors
`w : Fin m → ℤ` with `2 ≤ w i ≤ q + 1`. -/
def weightWords (m q : ℕ) : Set (Fin m → ℤ) :=
  {w : Fin m → ℤ | ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1}

/-- Definitional expansion of `SpanningTreeSpectrum.weightWords`. -/
theorem weightWords_def (m q : ℕ) :
    weightWords m q = {w : Fin m → ℤ | ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1} := rfl

/-- Membership characterization for `SpanningTreeSpectrum.weightWords`. -/
@[simp, grind =]
theorem mem_weightWords_iff {m q : ℕ} {w : Fin m → ℤ} :
    w ∈ weightWords m q ↔ ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1 := Iff.rfl

private def weightWordsEquiv (m q : ℕ) : (Fin m → Fin q) ≃ weightWords m q where
  toFun f := ⟨fun i ↦ ((f i).1 : ℤ) + 2, fun i ↦ by
    dsimp only
    have hi := (f i).isLt
    omega⟩
  invFun w := fun i ↦
    ⟨(w.1 i - 2).toNat, by
      have hw := w.2 i
      omega⟩
  left_inv f := by
    ext i
    dsimp only
    omega
  right_inv w := by
    ext i
    have hw := (w.2 i).1
    dsimp only
    omega

/-- The set `weightWords m q` is finite for all `m` and `q`. -/
theorem finite_weightWords (m q : ℕ) : (weightWords m q).Finite := by
  let _ : Fintype (weightWords m q) := Fintype.ofEquiv (Fin m → Fin q) (weightWordsEquiv m q)
  exact Set.toFinite (weightWords m q)

/-- The alphabet `weightWords m q` has cardinality `q ^ m`. -/
@[simp, grind =]
theorem ncard_weightWords (m q : ℕ) : (weightWords m q).ncard = q ^ m := by
  let _ : Fintype (weightWords m q) := Fintype.ofEquiv (Fin m → Fin q) (weightWordsEquiv m q)
  rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr (weightWordsEquiv m q).symm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The set of integer continuant divisors
`{continuantDivisor w : w ∈ weightWords m q}`. -/
def continuantDivisorValues (m q : ℕ) : Set ℤ :=
  continuantDivisor '' weightWords m q

/-- Definitional expansion of `SpanningTreeSpectrum.continuantDivisorValues`. -/
theorem continuantDivisorValues_def (m q : ℕ) :
    continuantDivisorValues m q = continuantDivisor '' weightWords m q := rfl

/-- Membership characterization for `SpanningTreeSpectrum.continuantDivisorValues`. -/
@[simp, grind =]
theorem mem_continuantDivisorValues_iff {m q : ℕ} {D : ℤ} :
    D ∈ continuantDivisorValues m q ↔ ∃ w ∈ weightWords m q, continuantDivisor w = D :=
  Iff.rfl

/-- The set `continuantDivisorValues m q` is finite for all `m` and `q`. -/
theorem finite_continuantDivisorValues (m q : ℕ) : (continuantDivisorValues m q).Finite :=
  (finite_weightWords m q).image continuantDivisor

/-- The set of spanning-tree counts
`{spanningTreeCount (twinAnchorGraph q w) : w ∈ weightWords m q}`. -/
noncomputable def twinAnchorTreeCounts (m q : ℕ) : Set ℕ :=
  (fun w : Fin m → ℤ ↦ spanningTreeCount (twinAnchorGraph q w)) '' weightWords m q

/-- Definitional expansion of `twinAnchorTreeCounts`. -/
theorem twinAnchorTreeCounts_def (m q : ℕ) :
    twinAnchorTreeCounts m q =
      (fun w : Fin m → ℤ ↦ spanningTreeCount (twinAnchorGraph q w)) '' weightWords m q := rfl

/-- Membership characterization for `twinAnchorTreeCounts`. -/
@[simp, grind =]
theorem mem_twinAnchorTreeCounts_iff {m q : ℕ} {T : ℕ} :
    T ∈ twinAnchorTreeCounts m q ↔
      ∃ w ∈ weightWords m q, spanningTreeCount (twinAnchorGraph q w) = T := Iff.rfl

/-- The set `twinAnchorTreeCounts m q` is finite for all `m` and `q`. -/
theorem finite_twinAnchorTreeCounts (m q : ℕ) : (twinAnchorTreeCounts m q).Finite :=
  (finite_weightWords m q).image _

/-- Whenever `1 ≤ m`, `1 ≤ q`, and `twinAnchorVertexCount m q ≤ n`, every spanning-tree count in
`twinAnchorTreeCounts m q` belongs to `spanningTreeSpectrum n`. -/
theorem twinAnchorTreeCounts_subset_spanningTreeSpectrum {m q n : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hn : twinAnchorVertexCount m q ≤ n) :
    twinAnchorTreeCounts m q ⊆ spanningTreeSpectrum n := by
  rintro T ⟨w, -, rfl⟩
  exact spanningTreeCount_twinAnchorGraph_mem_spectrum hm hq w hn

/-- Whenever `1 ≤ m`, `1 ≤ q`, and `twinAnchorVertexCount m q ≤ n`,
`(twinAnchorTreeCounts m q).ncard ≤ (spanningTreeSpectrum n).ncard`. -/
theorem ncard_twinAnchorTreeCounts_le_spanningTreeSpectrum {m q n : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hn : twinAnchorVertexCount m q ≤ n) :
    (twinAnchorTreeCounts m q).ncard ≤ (spanningTreeSpectrum n).ncard :=
  Set.ncard_le_ncard (twinAnchorTreeCounts_subset_spanningTreeSpectrum hm hq hn)
    (finite_spanningTreeSpectrum n)

end WeightWords

/-! ### 3. Fiber Bounds and Two-Stage Divisor Counting -/

section FiberCounting

/-- Reusable pigeonhole lower bound via fiber multiplicities on finite sets: if every nonempty
fiber of `f` on `s` has cardinality at most `B`, then `s.ncard ≤ B * (f '' s).ncard`. -/
private lemma ncard_le_mul_ncard_image_of_fiber_le {α β : Type*} {s : Set α} (hs : s.Finite)
    (f : α → β) {B : ℝ}
    (hfib : ∀ y ∈ f '' s, ({x ∈ s | f x = y}.ncard : ℝ) ≤ B) :
    (s.ncard : ℝ) ≤ B * ((f '' s).ncard : ℝ) := by
  classical
  let fs := hs.toFinset
  have hcard_s : s.ncard = fs.card := Set.ncard_eq_toFinset_card s hs
  have himg_eq : (hs.image f).toFinset = fs.image f := by
    ext y
    simp [fs]
  have hcard_img : (f '' s).ncard = (fs.image f).card := by
    rw [Set.ncard_eq_toFinset_card (f '' s) (hs.image f), himg_eq]
  have hsum := Finset.card_eq_sum_card_image f fs
  have hfib_eq : ∀ y, (fs.filter fun x ↦ f x = y).card = {x ∈ s | f x = y}.ncard := by
    intro y
    have hsub : {x ∈ s | f x = y}.Finite := hs.subset fun x hx ↦ hx.1
    rw [Set.ncard_eq_toFinset_card _ hsub]
    congr 1
    ext x
    simp [fs]
  rw [hcard_s, hcard_img, hsum, Nat.cast_sum]
  calc
    (∑ y ∈ fs.image f, ((fs.filter fun x ↦ f x = y).card : ℝ))
        ≤ ∑ _y ∈ fs.image f, B := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          rw [hfib_eq y]
          have hy' : y ∈ f '' s := by
            rw [← Set.Finite.mem_toFinset (hs.image f), himg_eq]
            exact hy
          exact hfib y hy'
    _ = ((fs.image f).card : ℝ) * B := by simp
    _ = B * ((fs.image f).card : ℝ) := mul_comm _ _

private lemma injOn_continuantPrefixNatPair {m q : ℕ} (hm : 1 ≤ m) (D : ℤ) :
    Set.InjOn
      (fun w : Fin m → ℤ ↦ ((continuantPrefix w m).natAbs, (continuantPrefix w (m - 1)).natAbs))
      {w ∈ weightWords m q | continuantDivisor w = D} := by
  rintro w₁ ⟨hw₁, _⟩ w₂ ⟨hw₂, _⟩ heq
  have hw₁2 : ∀ i, 2 ≤ w₁ i := fun i ↦ (hw₁ i).1
  have hw₂2 : ∀ i, 2 ≤ w₂ i := fun i ↦ (hw₂ i).1
  have hA₁ : 0 < continuantPrefix w₁ m := continuantPrefix_pos le_rfl hw₁2
  have hB₁ : 0 < continuantPrefix w₁ (m - 1) := continuantPrefix_pos (Nat.sub_le m 1) hw₁2
  have hA₂ : 0 < continuantPrefix w₂ m := continuantPrefix_pos le_rfl hw₂2
  have hB₂ : 0 < continuantPrefix w₂ (m - 1) := continuantPrefix_pos (Nat.sub_le m 1) hw₂2
  have hfst : continuantPrefix w₁ m = continuantPrefix w₂ m := by
    have h1 : (continuantPrefix w₁ m).natAbs = (continuantPrefix w₂ m).natAbs :=
      (Prod.ext_iff.mp heq).1
    omega
  have hsnd : continuantPrefix w₁ (m - 1) = continuantPrefix w₂ (m - 1) := by
    have h2 : (continuantPrefix w₁ (m - 1)).natAbs = (continuantPrefix w₂ (m - 1)).natAbs :=
      (Prod.ext_iff.mp heq).2
    omega
  exact continuantPrefixPair_injOn hm hw₁2 hw₂2 (Prod.ext hfst hsnd)

/-- **Continuant-divisor fiber bound**: for `1 ≤ m` and any integer `D`, the number of words
`w ∈ weightWords m q` with `continuantDivisor w = D` is at most the divisor count
`D.natAbs.divisors.card`. -/
theorem ncard_fiber_continuantDivisor_le {m q : ℕ} (hm : 1 ≤ m) (D : ℤ) :
    {w ∈ weightWords m q | continuantDivisor w = D}.ncard ≤ D.natAbs.divisors.card := by
  by_cases hne : {w ∈ weightWords m q | continuantDivisor w = D}.Nonempty
  · obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hne
    have hD_pos : 0 < D := hw₀_eq ▸ continuantDivisor_pos fun i ↦ (hw₀_mem i).1
    have hD_natAbs : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hD_pos.le
    have hD1 : 1 ≤ D.natAbs := by omega
    let pairMap : (Fin m → ℤ) → ℕ × ℕ := fun w ↦
      ((continuantPrefix w m).natAbs, (continuantPrefix w (m - 1)).natAbs)
    have hmaps : ∀ w ∈ {w ∈ weightWords m q | continuantDivisor w = D},
        pairMap w ∈ {p : ℕ × ℕ | p.1 * p.2 = D.natAbs} := by
      rintro w ⟨hw, hwD⟩
      have hw2 : ∀ i, 2 ≤ w i := fun i ↦ (hw i).1
      have hA_pos : 0 < continuantPrefix w m := continuantPrefix_pos le_rfl hw2
      have hB_pos : 0 < continuantPrefix w (m - 1) := continuantPrefix_pos (Nat.sub_le m 1) hw2
      have hprod_int : ((pairMap w).1 * (pairMap w).2 : ℤ) = D := by
        dsimp only [pairMap]
        rw [Int.natAbs_of_nonneg hA_pos.le, Int.natAbs_of_nonneg hB_pos.le,
          continuantPrefix_eq_continuantVec_self, ← continuantDivisor_def, hwD]
      change (pairMap w).1 * (pairMap w).2 = D.natAbs
      exact_mod_cast hprod_int.trans hD_natAbs.symm
    exact (Set.ncard_le_ncard_of_injOn pairMap hmaps
      (injOn_continuantPrefixNatPair hm D) (finite_mul_eq hD1)).trans
      (ncard_mul_eq_le_card_divisors hD1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

private lemma add_le_pow_two_mul {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    m + q ≤ (q + 1) ^ (2 * m) := by
  have hk : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
    induction k with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ]
      omega
  have h1 : m + q ≤ (q + 1) * (2 * m) := by nlinarith
  have h2m : 2 * m ≤ (q + 1) ^ (2 * m - 1) := by
    have hsub : 2 * m = (2 * m - 1) + 1 := by omega
    calc
      2 * m = (2 * m - 1) + 1 := hsub
      _ ≤ 2 ^ (2 * m - 1) := hk (2 * m - 1)
      _ ≤ (q + 1) ^ (2 * m - 1) := Nat.pow_le_pow_left (by omega) _
  have hmul : (q + 1) * (2 * m) ≤ (q + 1) ^ (2 * m) := by
    calc
      (q + 1) * (2 * m) ≤ (q + 1) * (q + 1) ^ (2 * m - 1) := Nat.mul_le_mul_left _ h2m
      _ = (q + 1) ^ ((2 * m - 1) + 1) := (pow_succ' (q + 1) (2 * m - 1)).symm
      _ = (q + 1) ^ (2 * m) := by congr 1; omega
  exact h1.trans hmul

/-- **Distinct continuant divisors lower bound**: for every `η > 0`, there exists `M₀ : ℕ` such
that whenever `M₀ ≤ m + q`, `1 ≤ m`, and `1 ≤ q`,
`((continuantDivisorValues m q).ncard : ℝ) ≥ (q : ℝ) ^ m / ((q : ℝ) + 1) ^ (2 * η * m)`. -/
theorem ncard_continuantDivisorValues_ge {η : ℝ} (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ {m q : ℕ}, M₀ ≤ m + q → 1 ≤ m → 1 ≤ q →
      ((q : ℝ) ^ m) / (((q : ℝ) + 1) ^ (2 * η * (m : ℝ))) ≤
        ((continuantDivisorValues m q).ncard : ℝ) := by
  obtain ⟨X₀, -, hdiv⟩ := card_divisors_le_rpow_of_le hη
  refine ⟨X₀, fun {m q} hmq hm hq ↦ ?_⟩
  let B : ℝ := ((q : ℝ) + 1) ^ (2 * η * (m : ℝ))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hX_ge : X₀ ≤ (q + 1) ^ (2 * m) := hmq.trans (add_le_pow_two_mul hm hq)
  have hfib : ∀ D ∈ continuantDivisor '' weightWords m q,
      ({w ∈ weightWords m q | continuantDivisor w = D}.ncard : ℝ) ≤ B := by
    rintro D ⟨w₀, hw₀, rfl⟩
    have hD_pos : 0 < continuantDivisor w₀ := continuantDivisor_pos fun i ↦ (hw₀ i).1
    have hD_le : continuantDivisor w₀ ≤ ((q : ℤ) + 1) ^ (2 * m) :=
      continuantDivisor_le_pow_two_mul hw₀
    have hM1 : 1 ≤ (continuantDivisor w₀).natAbs := by omega
    have hMX : (continuantDivisor w₀).natAbs ≤ (q + 1) ^ (2 * m) := by
      have hcast : ((continuantDivisor w₀).natAbs : ℤ) ≤ ((q + 1) ^ (2 * m) : ℕ) := by
        rw [Int.natAbs_of_nonneg hD_pos.le]
        simpa using hD_le
      exact_mod_cast hcast
    have hcard_le :
        (((continuantDivisor w₀).natAbs.divisors.card : ℕ) : ℝ) ≤
          (((q + 1) ^ (2 * m) : ℕ) : ℝ) ^ η :=
      hdiv hX_ge hM1 hMX
    have hrpow_eq : (((q + 1) ^ (2 * m) : ℕ) : ℝ) ^ η = B := by
      dsimp only [B]
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast ((q : ℝ) + 1) (2 * m),
        ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    exact (Nat.cast_le.mpr (ncard_fiber_continuantDivisor_le hm _)).trans
      (hcard_le.trans_eq hrpow_eq)
  have hpig := ncard_le_mul_ncard_image_of_fiber_le (finite_weightWords m q) continuantDivisor hfib
  rw [ncard_weightWords, Nat.cast_pow, ← continuantDivisorValues_def] at hpig
  rw [div_le_iff₀ hB_pos]
  linarith

private noncomputable def repWordOfDivisor (m q : ℕ) (D : ℤ) : Fin m → ℤ := by
  classical
  exact if h : D ∈ continuantDivisorValues m q then
    (mem_continuantDivisorValues_iff.mp h).choose
  else fun _ ↦ 2

private lemma repWordOfDivisor_mem {m q : ℕ} {D : ℤ} (hD : D ∈ continuantDivisorValues m q) :
    repWordOfDivisor m q D ∈ weightWords m q := by
  classical
  rw [repWordOfDivisor, dite_eq_left hD]
  exact (mem_continuantDivisorValues_iff.mp hD).choose_spec.1

private lemma continuantDivisor_repWordOfDivisor {m q : ℕ} {D : ℤ}
    (hD : D ∈ continuantDivisorValues m q) :
    continuantDivisor (repWordOfDivisor m q D) = D := by
  classical
  rw [repWordOfDivisor, dite_eq_left hD]
  exact (mem_continuantDivisorValues_iff.mp hD).choose_spec.2

private lemma fiber_treeOfDiv_le {m q X₀ : ℕ} {η : ℝ} (hm : 3 ≤ m) (hq : 1 ≤ q)
    (hNN : X₀ ≤ (twinAnchorVertexCount m q) ^ (twinAnchorVertexCount m q))
    (hdiv : ∀ {X M : ℕ}, X₀ ≤ X → 1 ≤ M → M ≤ X → (M.divisors.card : ℝ) ≤ (X : ℝ) ^ η)
    {D₀ : ℤ} (hD₀ : D₀ ∈ continuantDivisorValues m q) :
    let treeOfDiv : ℤ → ℕ := fun D ↦ spanningTreeCount (twinAnchorGraph q (repWordOfDivisor m q D))
    let N := twinAnchorVertexCount m q
    ({D ∈ continuantDivisorValues m q | treeOfDiv D = treeOfDiv D₀}.ncard : ℝ) ≤
      (N : ℝ) ^ (η * (N : ℝ)) := by
  intro treeOfDiv N
  have hN_eq : N = 4 * m + q - 1 := twinAnchorVertexCount_def m q
  have hN_pos : 1 ≤ N := by omega
  have hrep₀ := repWordOfDivisor_mem hD₀
  have hconn₀ : (twinAnchorGraph q (repWordOfDivisor m q D₀)).Connected :=
    connected_twinAnchorGraph hm hq fun i ↦ (hrep₀ i).1
  have hT_pos : 1 ≤ treeOfDiv D₀ := spanningTreeCount_pos hconn₀
  have hT_le_NN : treeOfDiv D₀ ≤ N ^ N := by
    have hcay := spanningTreeCount_le_cayley (twinAnchorGraph q (repWordOfDivisor m q D₀))
    rw [card_twinAnchorVertex (by omega : 1 ≤ m)] at hcay
    exact hcay.trans (Nat.pow_le_pow_right hN_pos (Nat.sub_le N 2))
  have hmaps : ∀ D ∈ {D ∈ continuantDivisorValues m q | treeOfDiv D = treeOfDiv D₀},
      D.natAbs ∈ ((treeOfDiv D₀).divisors : Set ℕ) := by
    rintro D ⟨hD, hTD⟩
    have hdvd : (continuantDivisor (repWordOfDivisor m q D)).natAbs ∣ treeOfDiv D :=
      natAbs_continuantDivisor_dvd_spanningTreeCount hm (repWordOfDivisor_mem hD)
    rw [continuantDivisor_repWordOfDivisor hD, hTD] at hdvd
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨hdvd, by omega⟩
  have hinj : Set.InjOn Int.natAbs
      {D ∈ continuantDivisorValues m q | treeOfDiv D = treeOfDiv D₀} := by
    rintro D₁ ⟨hD₁, _⟩ D₂ ⟨hD₂, _⟩ hnat
    have hpos₁ : 0 < D₁ :=
      continuantDivisor_repWordOfDivisor hD₁ ▸
        continuantDivisor_pos fun i ↦ (repWordOfDivisor_mem hD₁ i).1
    have hpos₂ : 0 < D₂ :=
      continuantDivisor_repWordOfDivisor hD₂ ▸
        continuantDivisor_pos fun i ↦ (repWordOfDivisor_mem hD₂ i).1
    omega
  have hncard_le : {D ∈ continuantDivisorValues m q | treeOfDiv D = treeOfDiv D₀}.ncard ≤
      (treeOfDiv D₀).divisors.card := by
    have hle := Set.ncard_le_ncard_of_injOn Int.natAbs hmaps hinj
      (treeOfDiv D₀).divisors.finite_toSet
    simpa [Set.ncard_coe_finset] using hle
  have hrpow_eq : ((N ^ N : ℕ) : ℝ) ^ η = (N : ℝ) ^ (η * (N : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (N : ℝ) N, ← Real.rpow_mul (Nat.cast_nonneg N),
      mul_comm]
  exact (Nat.cast_le.mpr hncard_le).trans ((hdiv hNN hT_pos hT_le_NN).trans_eq hrpow_eq)

/-- **Distinct spanning-tree counts lower bound**:
for every `η > 0`, there exists `M₀ : ℕ` such that whenever `M₀ ≤ m + q`, `3 ≤ m`, and `1 ≤ q`,
`((twinAnchorTreeCounts m q).ncard : ℝ) ≥ q ^ m / ((q + 1) ^ (2 * η * m) * N ^ (η * N))`,
where `N = twinAnchorVertexCount m q = 4 * m + q - 1`. -/
theorem ncard_twinAnchorTreeCounts_ge {η : ℝ} (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ {m q : ℕ}, M₀ ≤ m + q → 3 ≤ m → 1 ≤ q →
      ((q : ℝ) ^ m) /
          (((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) *
            (twinAnchorVertexCount m q : ℝ) ^ (η * (twinAnchorVertexCount m q : ℝ))) ≤
        ((twinAnchorTreeCounts m q).ncard : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := ncard_continuantDivisorValues_ge hη
  obtain ⟨X₀, -, hdiv⟩ := card_divisors_le_rpow_of_le hη
  refine ⟨max K₁ X₀, fun {m q} hmq hm hq ↦ ?_⟩
  have hD_bound := hK₁ ((le_max_left K₁ X₀).trans hmq) (by omega) hq
  let N := twinAnchorVertexCount m q
  have hN_eq : N = 4 * m + q - 1 := twinAnchorVertexCount_def m q
  have hN_pos : 1 ≤ N := by omega
  have hNN_ge : X₀ ≤ N ^ N :=
    ((le_max_right K₁ X₀).trans hmq).trans
      ((by omega : m + q ≤ N).trans (le_self_pow₀ hN_pos (by omega : N ≠ 0)))
  let treeOfDiv : ℤ → ℕ := fun D ↦ spanningTreeCount (twinAnchorGraph q (repWordOfDivisor m q D))
  have himg_sub : treeOfDiv '' continuantDivisorValues m q ⊆ twinAnchorTreeCounts m q := by
    rintro T ⟨D, hD, rfl⟩
    exact ⟨repWordOfDivisor m q D, repWordOfDivisor_mem hD, rfl⟩
  let B₂ : ℝ := (N : ℝ) ^ (η * (N : ℝ))
  have hB₂_pos : 0 < B₂ := Real.rpow_pos_of_pos (by positivity) _
  have hpig₂ := ncard_le_mul_ncard_image_of_fiber_le (finite_continuantDivisorValues m q) treeOfDiv
    (by rintro T ⟨D₀, hD₀, rfl⟩; exact fiber_treeOfDiv_le hm hq hNN_ge hdiv hD₀)
  have himg_le : ((treeOfDiv '' continuantDivisorValues m q).ncard : ℝ) ≤
      ((twinAnchorTreeCounts m q).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard himg_sub (finite_twinAnchorTreeCounts m q))
  have hB₁_pos : 0 < ((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [div_le_iff₀ (mul_pos hB₁_pos hB₂_pos)]
  have h1 := (div_le_iff₀ hB₁_pos).mp hD_bound
  have h2 := hpig₂.trans (mul_le_mul_of_nonneg_left himg_le hB₂_pos.le)
  calc
    (q : ℝ) ^ m ≤ ((continuantDivisorValues m q).ncard : ℝ) *
        ((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) := h1
    _ ≤ (B₂ * ((twinAnchorTreeCounts m q).ncard : ℝ)) *
        ((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) := mul_le_mul_of_nonneg_right h2 hB₁_pos.le
    _ = ((twinAnchorTreeCounts m q).ncard : ℝ) *
        (((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) * B₂) := by ring

end FiberCounting

/-! ### 4. Asymptotic Specialization at `q = ⌊ε * m⌋₊` and Parameter Inversion -/

section Asymptotics

private lemma floor_mul_param_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {m : ℕ}
    (hm : max 3 (⌈2 / ε⌉₊ + 1) ≤ m) :
    let q := ⌊ε * (m : ℝ)⌋₊
    let N := twinAnchorVertexCount m q
    1 ≤ q ∧ (ε / 2) * (m : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) + 1 ≤ 2 * (m : ℝ) ∧
      1 ≤ N ∧ (N : ℝ) ≤ (4 + ε) * (m : ℝ) ∧ (N : ℝ) ≤ 5 * (m : ℝ) := by
  intro q N
  have hm3 : 3 ≤ m := (le_max_left _ _).trans hm
  have hm_eps : ⌈2 / ε⌉₊ + 1 ≤ m := (le_max_right _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2_le_em : 2 ≤ ε * (m : ℝ) := by
    have hdiv : 2 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast hm_eps : (⌈2 / ε⌉₊ : ℝ) < (m : ℝ)).le
    rwa [div_le_iff₀ hε₀, mul_comm] at hdiv
  have hq_le_em : (q : ℝ) ≤ ε * (m : ℝ) := Nat.floor_le (by positivity)
  have hem_lt_q1 : ε * (m : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one (ε * (m : ℝ))
  have hq_ge1 : 1 ≤ q := by
    have h2 : 2 ≤ q := (Nat.le_floor_iff (by positivity)).mpr h2_le_em
    omega
  have hq1_le_2m : (q : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have hem_le_m : ε * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hε₁.le hm_pos.le
    linarith
  have hN_eq : N = 4 * m + q - 1 := twinAnchorVertexCount_def m q
  have hN_pos_nat : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ (4 + ε) * (m : ℝ) := by
    have hcast : (N : ℝ) = 4 * (m : ℝ) + (q : ℝ) - 1 := by
      have h1 : 1 ≤ 4 * m + q := by omega
      rw [hN_eq, Nat.cast_sub h1]
      push_cast
      ring
    linarith
  have hN_le_5m : (N : ℝ) ≤ 5 * (m : ℝ) := by nlinarith
  exact ⟨hq_ge1, by linarith, hq1_le_2m, hN_pos_nat, hN_le, hN_le_5m⟩

private lemma log_twinAnchor_lower_calc {ε η : ℝ} (hε₀ : 0 < ε) (hη : 0 < η) {m q : ℕ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hq_ge1 : 1 ≤ q)
    (hq_ge_half : (ε / 2) * (m : ℝ) ≤ (q : ℝ)) (hq1_le_2m : (q : ℝ) + 1 ≤ 2 * (m : ℝ))
    (hN_pos_nat : 1 ≤ twinAnchorVertexCount m q)
    (hN_le : (twinAnchorVertexCount m q : ℝ) ≤ (4 + ε) * (m : ℝ))
    (hN_le_5m : (twinAnchorVertexCount m q : ℝ) ≤ 5 * (m : ℝ))
    (hprop : (q : ℝ) ^ m /
      (((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) *
        (twinAnchorVertexCount m q : ℝ) ^ (η * (twinAnchorVertexCount m q : ℝ))) ≤
      ((twinAnchorTreeCounts m q).ncard : ℝ)) :
    (1 - (6 + ε) * η) * (m : ℝ) * Real.log (m : ℝ) -
        (|Real.log (ε / 2)| + 2 * η * Real.log 2 + η * (4 + ε) * Real.log 5) * (m : ℝ) ≤
      Real.log ((twinAnchorTreeCounts m q).ncard : ℝ) := by
  let N : ℕ := twinAnchorVertexCount m q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hp1_pos : 0 < ((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hp2_pos : 0 < (N : ℝ) ^ (η * (N : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hlhs_pos : 0 < (q : ℝ) ^ m /
      (((q : ℝ) + 1) ^ (2 * η * (m : ℝ)) * (N : ℝ) ^ (η * (N : ℝ))) :=
    div_pos (pow_pos hq_pos m) (mul_pos hp1_pos hp2_pos)
  have hlog_prop := Real.log_le_log hlhs_pos hprop
  rw [Real.log_div (pow_pos hq_pos m).ne' (mul_ne_zero hp1_pos.ne' hp2_pos.ne'),
    Real.log_pow, Real.log_mul hp1_pos.ne' hp2_pos.ne',
    Real.log_rpow (by positivity : (0 : ℝ) < (q : ℝ) + 1),
    Real.log_rpow hN_pos] at hlog_prop
  have hlog_q : Real.log (ε / 2) + Real.log (m : ℝ) ≤ Real.log (q : ℝ) := by
    rw [← Real.log_mul (by positivity : ε / 2 ≠ 0) hm_pos.ne']
    exact Real.log_le_log (by positivity) hq_ge_half
  have hterm1 : (m : ℝ) * Real.log (m : ℝ) - |Real.log (ε / 2)| * (m : ℝ) ≤
      (m : ℝ) * Real.log (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_q hm_pos.le
    have habs := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (ε / 2))) hm_pos.le
    linarith
  have hterm2 : 2 * η * (m : ℝ) * Real.log ((q : ℝ) + 1) ≤
      2 * η * (m : ℝ) * (Real.log 2 + Real.log (m : ℝ)) := by
    have hlog_q1 : Real.log ((q : ℝ) + 1) ≤ Real.log 2 + Real.log (m : ℝ) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm_pos.ne']
      exact Real.log_le_log (by positivity) hq1_le_2m
    exact mul_le_mul_of_nonneg_left hlog_q1 (by positivity)
  have hlog_N_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos_nat)
  have hterm3 : η * (N : ℝ) * Real.log (N : ℝ) ≤
      η * ((4 + ε) * (m : ℝ)) * (Real.log 5 + Real.log (m : ℝ)) := by
    have hlog_N : Real.log (N : ℝ) ≤ Real.log 5 + Real.log (m : ℝ) := by
      rw [← Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hm_pos.ne']
      exact Real.log_le_log hN_pos hN_le_5m
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le hη.le) hlog_N_nonneg).trans
      (mul_le_mul_of_nonneg_left hlog_N (by positivity))
  linarith

/-- **Logarithmic lower bound at `q = ⌊ε * m⌋₊`**: for every `0 < ε < 1` and `η > 0`, there exist
`C ≥ 0` and `M₁ : ℕ` such that for all `m ≥ M₁`,
`(1 - (6 + ε) * η) * (m : ℝ) * Real.log (m : ℝ) - C * (m : ℝ) ≤
  Real.log ((twinAnchorTreeCounts m ⌊ε * (m : ℝ)⌋₊).ncard : ℝ)`. -/
theorem log_ncard_twinAnchorTreeCounts_ge {ε η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) :
    ∃ (C : ℝ) (M₁ : ℕ), 0 ≤ C ∧ ∀ {m : ℕ}, M₁ ≤ m →
      (1 - (6 + ε) * η) * (m : ℝ) * Real.log (m : ℝ) - C * (m : ℝ) ≤
        Real.log ((twinAnchorTreeCounts m ⌊ε * (m : ℝ)⌋₊).ncard : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := ncard_twinAnchorTreeCounts_ge hη
  let M₁ : ℕ := max K₀ (max 3 (⌈2 / ε⌉₊ + 1))
  let C : ℝ := |Real.log (ε / 2)| + 2 * η * Real.log 2 + η * (4 + ε) * Real.log 5
  have hC_nonneg : 0 ≤ C := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    dsimp only [C]
    positivity
  refine ⟨C, M₁, hC_nonneg, fun {m} hmM ↦ ?_⟩
  have hm_bounds : max 3 (⌈2 / ε⌉₊ + 1) ≤ m := (le_max_right _ _).trans hmM
  have hm3 : 3 ≤ m := (le_max_left _ _).trans hm_bounds
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hq1, hq_half, hq1_2m, hN_pos, hN_le, hN_5m⟩ :=
    floor_mul_param_bounds hε₀ hε₁ hm_bounds
  have hmq_ge : K₀ ≤ m + ⌊ε * (m : ℝ)⌋₊ :=
    ((le_max_left _ _).trans hmM).trans (Nat.le_add_right m _)
  exact log_twinAnchor_lower_calc hε₀ hη hm_pos hq1 hq_half hq1_2m hN_pos hN_le hN_5m
    (hK₀ hmq_ge hm3 hq1)

/-- The floor parameter `m = ⌊((n : ℝ) + 1) / (4 + ε)⌋₊` satisfying `(4 + ε) * m - 1 ≤ n`. -/
noncomputable def maximalTwinAnchorParam (ε : ℝ) (n : ℕ) : ℕ :=
  ⌊((n : ℝ) + 1) / (4 + ε)⌋₊

/-- Definitional expansion of `SpanningTreeSpectrum.maximalTwinAnchorParam`. -/
theorem maximalTwinAnchorParam_def (ε : ℝ) (n : ℕ) :
    maximalTwinAnchorParam ε n = ⌊((n : ℝ) + 1) / (4 + ε)⌋₊ := rfl

/-- For `0 < ε` and `m = maximalTwinAnchorParam ε n` with `1 ≤ m`, the vertex count
`twinAnchorVertexCount m ⌊ε * m⌋₊` is at most `n`. -/
theorem twinAnchorVertexCount_maximalTwinAnchorParam_le {ε : ℝ} (hε₀ : 0 < ε) {n : ℕ}
    (hm1 : 1 ≤ maximalTwinAnchorParam ε n) :
    twinAnchorVertexCount (maximalTwinAnchorParam ε n)
      ⌊ε * (maximalTwinAnchorParam ε n : ℝ)⌋₊ ≤ n := by
  let m := maximalTwinAnchorParam ε n
  have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) / (4 + ε) := Nat.floor_le (by positivity)
  have hm_mul : (4 + ε) * (m : ℝ) ≤ (n : ℝ) + 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hm_le
  have hq_le : (⌊ε * (m : ℝ)⌋₊ : ℝ) ≤ ε * (m : ℝ) := Nat.floor_le (by positivity)
  have hcast : ((4 * m + ⌊ε * (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    push_cast
    linarith
  have hnat : 4 * m + ⌊ε * (m : ℝ)⌋₊ ≤ n + 1 := by exact_mod_cast hcast
  dsimp only [m] at hnat
  rw [twinAnchorVertexCount_def]
  omega

/-- Strict upper bound `n < (4 + ε) * (maximalTwinAnchorParam ε n + 1) - 1` for `0 < ε`. -/
theorem lt_maximalTwinAnchorParam_succ {ε : ℝ} (hε₀ : 0 < ε) (n : ℕ) :
    (n : ℝ) < (4 + ε) * ((maximalTwinAnchorParam ε n : ℝ) + 1) - 1 := by
  have hlt : ((n : ℝ) + 1) / (4 + ε) < (maximalTwinAnchorParam ε n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : (n : ℝ) + 1 < (maximalTwinAnchorParam ε n + 1) * (4 + ε) :=
    (div_lt_iff₀ (by positivity)).mp hlt
  linarith

private lemma maximalTwinAnchorParam_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {n : ℕ}
    (hn : 30 ≤ n) :
    let m := maximalTwinAnchorParam ε n
    3 ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) / (4 + ε) - 1 ≤ (m : ℝ) ∧
      Real.log (n : ℝ) - Real.log 10 ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ (n : ℝ) := by
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn30 : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm3 : 3 ≤ m := by
    dsimp only [m]
    rw [maximalTwinAnchorParam_def, Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
    push_cast
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have hm_le_div : (m : ℝ) ≤ ((n : ℝ) + 1) / (4 + ε) := Nat.floor_le (by positivity)
    have hdiv_le_n : ((n : ℝ) + 1) / (4 + ε) ≤ (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hm_le_div.trans hdiv_le_n
  have hm_ge_div : (n : ℝ) / (4 + ε) - 1 ≤ (m : ℝ) := by
    have hm1_lt : ((n : ℝ) + 1) / (4 + ε) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (n : ℝ) / (4 + ε) < ((n : ℝ) + 1) / (4 + ε) := by
      gcongr
      linarith
    linarith
  have hlog_m : Real.log (n : ℝ) - Real.log 10 ≤ Real.log (m : ℝ) := by
    have hm_ge_tenth : (n : ℝ) / 10 ≤ (m : ℝ) := by
      have hdenom : (n : ℝ) / 5 ≤ (n : ℝ) / (4 + ε) := by
        gcongr
        linarith
      linarith
    have hle := Real.log_le_log (by positivity : 0 < (n : ℝ) / 10) hm_ge_tenth
    rwa [Real.log_div hn_pos.ne' (by norm_num)] at hle
  have hlog_m_le_n : Real.log (m : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_log hm_pos hm_le_n).trans (Real.log_le_self hn_pos.le)
  exact ⟨hm3, hm_le_n, hm_ge_div, hlog_m, hlog_m_le_n⟩

/-- **Parameter inversion inequality**: for `0 < ε < 1`, there exist `D > 0` and `N₀ : ℕ` such that
for all `n ≥ N₀`, `m = maximalTwinAnchorParam ε n` satisfies `3 ≤ m` and
`(m : ℝ) * Real.log (m : ℝ) ≥ (1 / (4 + ε)) * (n : ℝ) * Real.log (n : ℝ) - D * (n : ℝ)`. -/
theorem log_mul_ge_of_maximalTwinAnchorParam {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (D : ℝ) (N₀ : ℕ), 0 < D ∧ ∀ {n : ℕ}, N₀ ≤ n →
      let m := maximalTwinAnchorParam ε n
      3 ≤ m ∧
        (1 / (4 + ε)) * (n : ℝ) * Real.log (n : ℝ) - D * (n : ℝ) ≤
          (m : ℝ) * Real.log (m : ℝ) := by
  let D : ℝ := Real.log 10 + 2
  have hD_pos : 0 < D := by
    have : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    dsimp only [D]
    linarith
  refine ⟨D, 30, hD_pos, fun {n} hn ↦ ?_⟩
  intro m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hm3, _, hm_ge_div, hlog_m, hlog_m_le_n⟩ :=
    maximalTwinAnchorParam_bounds hε₀ hε₁ hn
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  refine ⟨hm3, ?_⟩
  calc
    (1 / (4 + ε)) * (n : ℝ) * Real.log (n : ℝ) - D * (n : ℝ)
        = ((n : ℝ) / (4 + ε)) * Real.log (n : ℝ) - Real.log 10 * (n : ℝ) - 2 * (n : ℝ) := by
          dsimp only [D]; ring
    _ ≤ ((n : ℝ) / (4 + ε)) * (Real.log (m : ℝ) + Real.log 10) -
          Real.log 10 * (n : ℝ) - 2 * (n : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_left (by linarith : Real.log (n : ℝ) ≤ Real.log (m : ℝ) +
            Real.log 10) (by positivity : 0 ≤ (n : ℝ) / (4 + ε))
          linarith
    _ = ((n : ℝ) / (4 + ε) - 1) * Real.log (m : ℝ) + Real.log (m : ℝ) +
          (1 / (4 + ε) - 1) * Real.log 10 * (n : ℝ) - 2 * (n : ℝ) := by ring
    _ ≤ (m : ℝ) * Real.log (m : ℝ) + (n : ℝ) + 0 - 2 * (n : ℝ) := by
          have hmul1 : ((n : ℝ) / (4 + ε) - 1) * Real.log (m : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right hm_ge_div hlog_m_nonneg
          have hfrac : 1 / (4 + ε) - 1 ≤ 0 := by
            rw [sub_nonpos, div_le_one (by positivity)]; linarith
          have hneg : (1 / (4 + ε) - 1) * Real.log 10 * (n : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hfrac (Real.log_nonneg (by norm_num))) hn_pos.le
          linarith
    _ ≤ (m : ℝ) * Real.log (m : ℝ) := by linarith

/-- **Asymptotic parameter inversion** (`\eqref{eq:mlogm-vs-nlogn}`): for every `0 < ε < 1` and
lower threshold `M₁ : ℕ`, there exist `C ≥ 0` and `N₀ : ℕ` such that every `n ≥ N₀` admits
`m : ℕ` with `M₁ ≤ m`, `1 ≤ ⌊ε * (m : ℝ)⌋₊`, `twinAnchorVertexCount m ⌊ε * (m : ℝ)⌋₊ ≤ n`,
`m ≤ n`, and `(1 / (4 + ε)) * (n : ℝ) * Real.log (n : ℝ) - C * (n : ℝ) ≤
  (m : ℝ) * Real.log (m : ℝ)`. -/
theorem mlogm_vs_nlogn {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (M₁ : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {n : ℕ}, N₀ ≤ n →
      ∃ m : ℕ, M₁ ≤ m ∧ 1 ≤ ⌊ε * (m : ℝ)⌋₊ ∧
        twinAnchorVertexCount m ⌊ε * (m : ℝ)⌋₊ ≤ n ∧ m ≤ n ∧
        (1 / (4 + ε)) * (n : ℝ) * Real.log (n : ℝ) - C * (n : ℝ) ≤
          (m : ℝ) * Real.log (m : ℝ) := by
  obtain ⟨D, N₁, hD_pos, hinv⟩ := log_mul_ge_of_maximalTwinAnchorParam hε₀ hε₁
  let M_req : ℕ := max M₁ ⌈1 / ε⌉₊
  let N₀ : ℕ := max 30 (max N₁ ⌈(4 + ε) * (M_req : ℝ)⌉₊)
  refine ⟨D, N₀, hD_pos.le, fun {n} hn ↦ ?_⟩
  have hn30 : 30 ≤ n := (le_max_left _ _).trans hn
  have hn_N₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_req : ⌈(4 + ε) * (M_req : ℝ)⌉₊ ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  let m : ℕ := maximalTwinAnchorParam ε n
  have hm_req : M_req ≤ m := by
    dsimp only [m]
    rw [maximalTwinAnchorParam_def, Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
    have hceil : (4 + ε) * (M_req : ℝ) ≤ (⌈(4 + ε) * (M_req : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hcn : (⌈(4 + ε) * (M_req : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_req
    linarith
  have hM₁_le : M₁ ≤ m := (le_max_left M₁ _).trans hm_req
  have hq1 : 1 ≤ ⌊ε * (m : ℝ)⌋₊ := by
    have hceil_m : ⌈1 / ε⌉₊ ≤ m := (le_max_right M₁ _).trans hm_req
    have h1 : 1 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hceil_m : (⌈1 / ε⌉₊ : ℝ) ≤ (m : ℝ))
    have h2 : 1 ≤ ε * (m : ℝ) := by
      rwa [div_le_iff₀ hε₀, mul_comm] at h1
    exact (Nat.le_floor_iff (by positivity)).mpr (by simpa using h2)
  obtain ⟨hm3, hmlogm⟩ := hinv hn_N₁
  obtain ⟨_, hm_le_n, _, _, _⟩ := maximalTwinAnchorParam_bounds hε₀ hε₁ hn30
  have hN_le_n : twinAnchorVertexCount m ⌊ε * (m : ℝ)⌋₊ ≤ n :=
    twinAnchorVertexCount_maximalTwinAnchorParam_le hε₀ (by omega)
  exact ⟨m, hM₁_le, hq1, hN_le_n, by exact_mod_cast hm_le_n, hmlogm⟩

end Asymptotics

/-! ### 5. Main Theorem: Superexponential Lower Bound on `spanningTreeSpectrum` -/

section MainTheorem

private lemma exists_param_gap {c : ℝ} (hc0 : 0 < c) (hc4 : c < 1 / 4) :
    ∃ ε η : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < η ∧ 0 < 1 - (6 + ε) * η ∧
      c < (1 - (6 + ε) * η) / (4 + ε) := by
  let ε : ℝ := min (1 / 2) ((1 - 4 * c) / (2 * c))
  have h1_sub_4c : 0 < 1 - 4 * c := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos h1_sub_4c (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ (1 - 4 * c) / (2 * c) := min_le_right _ _
  have hc_lt_inv : c < 1 / (4 + ε) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : 2 * c * ε ≤ 1 - 4 * c := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * c)).mp hε_le
      linarith
    nlinarith
  have hgap : 0 < 1 - c * (4 + ε) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4 + ε)).mp hc_lt_inv
    linarith
  let η : ℝ := (1 - c * (4 + ε)) / (2 * (6 + ε))
  have hη : 0 < η := div_pos hgap (by positivity)
  have hα_gt_c : c < (1 - (6 + ε) * η) / (4 + ε) := by
    dsimp only [η]
    have h6 : (6 + ε) ≠ 0 := by positivity
    have hnum : 1 - (6 + ε) * ((1 - c * (4 + ε)) / (2 * (6 + ε))) = (1 + c * (4 + ε)) / 2 := by
      field_simp
      ring
    rw [hnum, lt_div_iff₀ (by positivity)]
    linarith
  have h1_coeff_pos : 0 < 1 - (6 + ε) * η := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4 + ε)).mp (hc0.trans hα_gt_c)
    linarith
  exact ⟨ε, η, hε0, hε1, hη, h1_coeff_pos, hα_gt_c⟩

private lemma exp_le_ncard_of_log_ge {m q n : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hN : twinAnchorVertexCount m q ≤ n) {x : ℝ}
    (hx : x ≤ Real.log ((twinAnchorTreeCounts m q).ncard : ℝ)) :
    Real.exp x ≤ ((spanningTreeSpectrum n).ncard : ℝ) := by
  have hncard_mono :
      (twinAnchorTreeCounts m q).ncard ≤ (spanningTreeSpectrum n).ncard :=
    ncard_twinAnchorTreeCounts_le_spanningTreeSpectrum hm hq hN
  have hw₀_mem : (fun _ : Fin m ↦ (2 : ℤ)) ∈ weightWords m q :=
    fun _ ↦ ⟨le_rfl, by dsimp only; omega⟩
  have htau_pos_nat : 0 < (twinAnchorTreeCounts m q).ncard :=
    (Set.ncard_pos (finite_twinAnchorTreeCounts m q)).mpr
      ⟨_, ⟨fun _ ↦ 2, hw₀_mem, rfl⟩⟩
  have htau_pos : (0 : ℝ) < ((twinAnchorTreeCounts m q).ncard : ℝ) := by
    exact_mod_cast htau_pos_nat
  have hexp_tau :
      Real.exp x ≤ ((twinAnchorTreeCounts m q).ncard : ℝ) := by
    rw [← Real.exp_log htau_pos]
    exact Real.exp_le_exp.mpr hx
  exact hexp_tau.trans (Nat.cast_le.mpr hncard_mono)

/-- **Superexponential lower bound on the spanning-tree spectrum of simple graphs**: for every
fixed `0 < c < 1 / 4`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, the spanning-tree spectrum
`spanningTreeSpectrum n` of simple graphs on `n` vertices satisfies
`Real.exp (c * (n : ℝ) * Real.log (n : ℝ)) ≤ ((spanningTreeSpectrum n).ncard : ℝ)`. -/
theorem exp_mul_log_le_ncard_spanningTreeSpectrum {c : ℝ} (hc0 : 0 < c) (hc4 : c < 1 / 4) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      Real.exp (c * (n : ℝ) * Real.log (n : ℝ)) ≤ ((spanningTreeSpectrum n).ncard : ℝ) := by
  obtain ⟨ε, η, hε0, hε1, hη, h1_coeff_pos, hα_gt_c⟩ := exists_param_gap hc0 hc4
  let α : ℝ := (1 - (6 + ε) * η) / (4 + ε)
  obtain ⟨C, M₁, hC_nonneg, hlog_m⟩ :=
    log_ncard_twinAnchorTreeCounts_ge hε0 hε1 hη
  obtain ⟨D, N₁, hD_nonneg, hinv⟩ := mlogm_vs_nlogn hε0 hε1 M₁
  let B : ℝ := (1 - (6 + ε) * η) * D + C
  let K_log : ℕ := ⌈Real.exp (B / (α - c))⌉₊ + 1
  refine ⟨max N₁ K_log, fun {n} hn ↦ ?_⟩
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_log : K_log ≤ n := (le_max_right _ _).trans hn
  obtain ⟨m, hm_M₁, hq1, hN_le_n, hm_le_n, hmlogm⟩ := hinv hn_N₁
  let q := ⌊ε * (m : ℝ)⌋₊
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hle : (1 : ℝ) ≤ ε * (m : ℝ) := h1.trans (Nat.floor_le (by positivity))
    exact_mod_cast (by nlinarith : (1 : ℝ) < (m : ℝ)).le
  have hlog_combined :
      α * (n : ℝ) * Real.log (n : ℝ) - B * (n : ℝ) ≤
        Real.log ((twinAnchorTreeCounts m q).ncard : ℝ) := by
    have hmul_inv := mul_le_mul_of_nonneg_left hmlogm h1_coeff_pos.le
    have hCm : C * (m : ℝ) ≤ C * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm_le_n) hC_nonneg
    have hlog_tau := hlog_m hm_M₁
    have hid : (1 - (6 + ε) * η) * ((1 / (4 + ε)) * (n : ℝ) * Real.log (n : ℝ) - D * (n : ℝ)) -
        C * (n : ℝ) = α * (n : ℝ) * Real.log (n : ℝ) - B * (n : ℝ) := by
      dsimp only [α, B]; ring
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_le_n : Real.exp (B / (α - c)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn_log : (⌈Real.exp (B / (α - c))⌉₊ : ℝ) < (n : ℝ)).le
  have hgap_log : B ≤ (α - c) * Real.log (n : ℝ) := by
    have hlog_ge : B / (α - c) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (B / (α - c))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le_n
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hα_gt_c)).mp hlog_ge
  have hcn_le : c * (n : ℝ) * Real.log (n : ℝ) ≤ α * (n : ℝ) * Real.log (n : ℝ) - B * (n : ℝ) := by
    have hmul_n := mul_le_mul_of_nonneg_right hgap_log hn_pos.le
    linarith
  exact exp_le_ncard_of_log_ge hm_ge1 hq1 hN_le_n (hcn_le.trans hlog_combined)

/-- Filter `∀ᶠ n in Filter.atTop` formulation of the superexponential lower bound on the
spanning-tree spectrum: for every `0 < c < 1 / 4`, eventually for large `n`,
`Real.exp (c * (n : ℝ) * Real.log (n : ℝ)) ≤ ((spanningTreeSpectrum n).ncard : ℝ)`. -/
theorem eventually_exp_mul_log_le_ncard_spanningTreeSpectrum {c : ℝ} (hc0 : 0 < c)
    (hc4 : c < 1 / 4) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (c * (n : ℝ) * Real.log (n : ℝ)) ≤ ((spanningTreeSpectrum n).ncard : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exp_mul_log_le_ncard_spanningTreeSpectrum hc0 hc4
  exact Filter.eventually_atTop.mpr ⟨N₀, fun _ hn ↦ hN₀ hn⟩

end MainTheorem

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete intended-domain witness combining `m = 3`, `q = 2` (`n = 15`) with joint
non-vacuity of `exp_mul_log_le_ncard_spanningTreeSpectrum` at `c = 1 / 8 ∈ (0, 1 / 4)`:
verifies `(weightWords 3 2).ncard = 8`, `![2, 3, 2] ∈ weightWords 3 2`,
`40 ∈ continuantDivisorValues 3 2`, `1 ≤ (twinAnchorTreeCounts 3 2).ncard`,
`twinAnchorTreeCounts 3 2 ⊆ spanningTreeSpectrum 15`, and exhibits `n ≥ 15` where
`1 < Real.exp ((1 / 8 : ℝ) * n * Real.log n) ≤ ((spanningTreeSpectrum n).ncard : ℝ)`. -/
theorem witness_weightWords_and_main_bound :
    ((weightWords 3 2).ncard = 8 ∧
      (![2, 3, 2] : Fin 3 → ℤ) ∈ weightWords 3 2 ∧
      (40 : ℤ) ∈ continuantDivisorValues 3 2 ∧
      1 ≤ (twinAnchorTreeCounts 3 2).ncard ∧
      twinAnchorTreeCounts 3 2 ⊆ spanningTreeSpectrum 15) ∧
    (∃ n : ℕ, 15 ≤ n ∧
      1 < Real.exp ((1 / 8 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ∧
      Real.exp ((1 / 8 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤
        ((spanningTreeSpectrum n).ncard : ℝ)) := by
  have hw : (![2, 3, 2] : Fin 3 → ℤ) ∈ weightWords 3 2 := by
    intro i
    fin_cases i <;> decide
  obtain ⟨-, -, -, hdiv, -, -⟩ := witness_twinAnchorGraph_fin_three
  have htau_nonempty : (twinAnchorTreeCounts 3 2).Nonempty := ⟨_, ⟨![2, 3, 2], hw, rfl⟩⟩
  have htau_one : 1 ≤ (twinAnchorTreeCounts 3 2).ncard :=
    (Set.ncard_pos (finite_twinAnchorTreeCounts 3 2)).mpr htau_nonempty
  have hpart1 :
      (weightWords 3 2).ncard = 8 ∧
      (![2, 3, 2] : Fin 3 → ℤ) ∈ weightWords 3 2 ∧
      (40 : ℤ) ∈ continuantDivisorValues 3 2 ∧
      1 ≤ (twinAnchorTreeCounts 3 2).ncard ∧
      twinAnchorTreeCounts 3 2 ⊆ spanningTreeSpectrum 15 :=
    ⟨by simp, hw, ⟨![2, 3, 2], hw, hdiv⟩, htau_one,
      twinAnchorTreeCounts_subset_spanningTreeSpectrum (by decide) (by decide) (by decide)⟩
  obtain ⟨N₀, hN₀⟩ := exp_mul_log_le_ncard_spanningTreeSpectrum
    (c := 1 / 8) (by norm_num) (by norm_num)
  have hn15 : (15 : ℝ) ≤ (max 15 N₀ : ℕ) := by exact_mod_cast le_max_left 15 N₀
  have hlog_pos : 0 < Real.log ((max 15 N₀ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hexp_gt_one :
      1 < Real.exp ((1 / 8 : ℝ) * ((max 15 N₀ : ℕ) : ℝ) * Real.log ((max 15 N₀ : ℕ) : ℝ)) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  exact ⟨hpart1, ⟨max 15 N₀, le_max_left 15 N₀, hexp_gt_one, hN₀ (le_max_right 15 N₀)⟩⟩

end Witnesses

end Papers.arxiv_2605_25088
