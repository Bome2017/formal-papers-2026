module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, Xiao-Hui Yan,
   "A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385,
   https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan,
"A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385 (v1),
https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 Shuang-Shuang Li, Ya-Ting Xu,
and Xiao-Hui Yan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2609_20385/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2609_20385.BinomialBounds
public import Papers.arxiv_2609_20385.CoreAndBlocks
public import Papers.arxiv_2609_20385.Defs

/-!
# Asymptotic Order of Weighted Representation Difference Families

This module completes the proof of the main counting theorem and all consequences for weighted
representation functions from Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan,
*"A problem of Yang and Chen on weighted representation functions"* (`arXiv:2609.20385v1`,
`BAMS_preview.tex`, Sections 1 and 3).

Combining the prefix-sign reduction, the core-and-residue-block decomposition of the $k$ boundary
equations, the exact combinatorial fiber-sum identity over core sign assignments, and uniform
Wallis and near-central binomial bounds on the residue blocks, we establish that for every fixed
integer $k > 1$ and $c \in \mathbb{Z}$,
$$\#\{A \subseteq \mathbb{N} : R_{1, k}(A, n) - R_{1, k}(\mathbb{N} \setminus A, n) = c
  \text{ for all } n \ge T\} = \Theta_{k, c}\!\left(\frac{2^T}{T^{k / 2}}\right)$$
as $T \to \infty$. Specializing to $c = 0$ yields the exact asymptotic order of the Yang–Chen
counting function $f_k(t)$, recovers $\lim_{t \to \infty} (\log f_k(t)) / t = \log 2$, proves
$f_k(t) > f_l(t)$ eventually whenever $1 < k < l$, and resolves the Yang–Chen problem in the
negative. Specializing to $c = m + 1$ and $T = m k + t$ determines the asymptotic order and
logarithmic limit of the Yan–Shan counting function $g_{k, m}(t)$.

## Main declarations

- `NumberTheory.weightedRepDiff_boundaryRep_eq_iff`: core-and-residue-block reformulation of the
  $s$-th boundary equation $D_A(n_s) = c$.
- `NumberTheory.repDiffTailCount_eq_sum_prod_ncard_signSumSet`: exact combinatorial fiber-sum
  identity expressing `repDiffTailCount k c T` as a sum over $\pm 1$ core sign vectors of products
  of block sign-sum cardinalities.
- `NumberTheory.isTheta_repDiffTailCount`, `NumberTheory.isTheta_ncard_weightedRepDiff_eq`,
  `NumberTheory.eventually_repDiffTailSet_nonempty`: $\Theta(2^T / T^{k / 2})$ asymptotics and
  eventual nonemptiness for the family of subsets with $R_{1, k}(A, n) - R_{1, k}(A^{\mathrm{c}}, n)
  = c$ for all $n \ge T$.
- `NumberTheory.isTheta_yangChenCount`, `NumberTheory.tendsto_log_yangChenCount_div`:
  $\Theta(2^t / t^{k / 2})$ asymptotics and logarithmic growth rate $\log 2$ for the Yang–Chen
  counting function $f_k(t)$.
- `NumberTheory.eventually_yangChenCount_gt`, `NumberTheory.not_eventually_yangChenCount_eq`,
  `NumberTheory.not_yangChenProblem`: strict eventual separation $f_k(t) > f_l(t)$ for $1 < k < l$
  and negative resolution of the problem of Yang and Chen.
- `NumberTheory.isTheta_yanShanCount_shifted`, `NumberTheory.isTheta_yanShanCount`,
  `NumberTheory.tendsto_log_yanShanCount_div`: $\Theta$-asymptotics and logarithmic limit for the
  Yan–Shan counting function $g_{k, m}(t)$.

## Source correspondence

Source file: `BAMS_preview.tex` (`arXiv:2609.20385v1`):

- `\eqref{eq:boundaryeq}` (`lines 446–467`) and Section 3 fiber decomposition (`lines 549–586`):
  `NumberTheory.weightedRepDiff_boundaryRep_eq_iff`,
  `NumberTheory.repDiffTailCount_eq_sum_prod_ncard_signSumSet`.
- `\label{thm:main}` (`lines 77–85`, proved in Section 3 `lines 542–679`):
  `NumberTheory.isTheta_repDiffTailCount`, `NumberTheory.isTheta_ncard_weightedRepDiff_eq`,
  `NumberTheory.eventually_repDiffTailSet_nonempty`.
- `\label{cor:f}` (`lines 89–96`) and Yang–Chen logarithmic limit (`lines 60–62`):
  `NumberTheory.isTheta_yangChenCount`, `NumberTheory.tendsto_log_yangChenCount_div`.
- `\label{cor:problem}` (`lines 110–112`) and negative answer to `\label{prob:YC}`
  (`lines 65–71, 114`): `NumberTheory.eventually_yangChenCount_gt`,
  `NumberTheory.not_eventually_yangChenCount_eq`, `NumberTheory.not_yangChenProblem`.
- `\label{rem:g}` (`lines 116–132`): `NumberTheory.isTheta_yanShanCount_shifted`,
  `NumberTheory.isTheta_yanShanCount`, `NumberTheory.tendsto_log_yanShanCount_div`.

## Formalization Notes

None.
-/

open scoped Asymptotics

namespace NumberTheory

@[expose] public section

/-! ### Boundary equation and combinatorial fiber-sum formula -/

/-- For `1 < k` and `s < k`, the weighted representation difference at the boundary representative
`boundaryRep k T s` equals `c` if and only if the core linear form plus the `s`-th residue-block
sign sum equals `2 * c`. -/
theorem weightedRepDiff_boundaryRep_eq_iff (A : Set ℕ) {k T s : ℕ} (hk : 1 < k)
    (hs : s < k) (c : ℤ) :
    weightedRepDiff k A (boundaryRep k T s) = c ↔
      (∑ x ∈ coreSet k T, coreCoeff k T s x * memSign A x) +
        (∑ x ∈ residueBlock k T s, memSign A x) = 2 * c := by
  have htwo := two_mul_weightedRepDiff_eq_sum A hs (mul_boundaryQuot_add (T := T) hs).symm
  rw [sum_boundaryQuot_eq_coreSet_add_residueBlock hk hs (memSign A)] at htwo
  omega

private lemma mem_boundarySignSet_iff_core_and_blocks {k : ℕ} (hk : 1 < k) (c : ℤ) (T : ℕ)
    (ε : ℕ → ℤ) :
    ε ∈ boundarySignSet k c T ↔
      (∀ x ≤ T + k - 1, ε x = 1 ∨ ε x = -1) ∧
        (∀ x ≥ T + k, ε x = 0) ∧
        ∀ s < k,
          ∑ x ∈ residueBlock k T s, ε x =
            2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x.1 := by
  rw [mem_boundarySignSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsum_coe : ∀ s, ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x.1 =
      ∑ x ∈ coreSet k T, coreCoeff k T s x * ε x := fun s ↦ by
    rw [← Finset.sum_attach (coreSet k T)]
    rfl
  constructor
  · intro hbd s hs
    have hmem : boundaryRep k T s ∈ Finset.Icc T (T + k - 1) := by
      rw [← image_boundaryRep_eq_Icc hk]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    rw [Finset.mem_Icc] at hmem
    have heq := hbd (boundaryRep k T s) hmem.1 hmem.2
    rw [boundaryRep_mod T hs, ← boundaryQuot_eq_div hs,
      sum_boundaryQuot_eq_coreSet_add_residueBlock hk hs ε, ← hsum_coe s] at heq
    linarith
  · intro hblk n hTn hnle
    have hmem : n ∈ (Finset.range k).image (boundaryRep k T) := by
      rw [image_boundaryRep_eq_Icc hk]
      exact Finset.mem_Icc.mpr ⟨hTn, hnle⟩
    obtain ⟨s, hs_range, rfl⟩ := Finset.mem_image.mp hmem
    have hs : s < k := Finset.mem_range.mp hs_range
    rw [boundaryRep_mod T hs, ← boundaryQuot_eq_div hs,
      sum_boundaryQuot_eq_coreSet_add_residueBlock hk hs ε, ← hsum_coe s, hblk s hs]
    ring

private def splitBoundarySign (k T : ℕ) (ε : ℕ → ℤ) :
    Σ _ : coreSet k T → ℤ, ∀ _ : Finset.range k, ℕ → ℤ :=
  ⟨fun x ↦ ε x.1, fun s x ↦ if x ∈ residueBlock k T s.1 then ε x else 0⟩

private def mergeBoundarySign (k T : ℕ)
    (p : Σ _ : coreSet k T → ℤ, ∀ _ : Finset.range k, ℕ → ℤ) (x : ℕ) : ℤ :=
  if hx : x ∈ coreSet k T then p.1 ⟨x, hx⟩ else ∑ s : Finset.range k, p.2 s x

private lemma sum_other_blocks_eq_zero {k T : ℕ}
    {δ : ∀ _ : Finset.range k, ℕ → ℤ}
    (hsupp : ∀ (s : Finset.range k) (x : ℕ), x ∉ residueBlock k T s.1 → δ s x = 0)
    (s₀ : Finset.range k) {x : ℕ} (hx : x ∈ residueBlock k T s₀.1) :
    ∑ s : Finset.range k, δ s x = δ s₀ x := by
  classical
  refine Finset.sum_eq_single s₀ (fun s _ hsne ↦ ?_) (fun habs ↦ absurd (Finset.mem_univ s₀) habs)
  apply hsupp s x
  intro hxs
  have hdisj := pairwiseDisjoint_residueBlock k T s₀.2 s.2 (fun hval ↦ hsne (Subtype.ext hval.symm))
  exact Finset.disjoint_left.mp hdisj hx hxs

/-- Exact combinatorial fiber-sum formula for `repDiffTailCount k c T`: for `1 < k`, the number of
subsets `A ⊆ ℕ` satisfying `weightedRepDiff k A n = c` for all `n ≥ T` equals the sum over all
`±1` core sign assignments `ε : coreSet k T → ℤ` of the product over `0 ≤ s < k` of the block
sign-sum cardinalities `(signSumSet (residueBlockCard k T s) (2 * c - ∑_{x ∈ C} a_{s, x} ε_x))`. -/
theorem repDiffTailCount_eq_sum_prod_ncard_signSumSet {k : ℕ} (hk : 1 < k) (c : ℤ) (T : ℕ) :
    repDiffTailCount k c T =
      ∑ ε ∈ Fintype.piFinset (fun _ : coreSet k T ↦ ({1, -1} : Finset ℤ)),
        ∏ s ∈ Finset.range k,
          (signSumSet (residueBlockCard k T s)
            (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard := by
  classical
  rw [repDiffTailCount_eq_ncard_boundarySignSet hk c T]
  let coreFinset : Finset (coreSet k T → ℤ) :=
    Fintype.piFinset (fun _ : coreSet k T ↦ ({1, -1} : Finset ℤ))
  let targetSum (ε : coreSet k T → ℤ) (s : ℕ) : ℤ :=
    2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x
  let blockFinset (ε : coreSet k T → ℤ) : Finset (∀ _ : Finset.range k, ℕ → ℤ) :=
    Fintype.piFinset fun s : Finset.range k ↦
      (finite_finsetSignSumSet (residueBlock k T s.1) (targetSum ε s.1)).toFinset
  let sigmaFinset := coreFinset.sigma blockFinset
  have hpart := coreSet_union_biUnion_residueBlock (T := T) hk
  have hdisj_core := disjoint_coreSet_biUnion_residueBlock k T
  have hbij : Set.BijOn (splitBoundarySign k T) (boundarySignSet k c T) (sigmaFinset : Set _) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ε hε
      rw [mem_boundarySignSet_iff_core_and_blocks hk c T] at hε
      rcases hε with ⟨hpm, hzero, hblk⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro x
        have hx_mem : x.1 ∈ Finset.Icc 0 (T + k - 1) := by
          rw [← hpart]
          exact Finset.mem_union_left _ x.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hpm x.1 (Finset.mem_Icc.mp hx_mem).2
      · rw [Fintype.mem_piFinset]
        intro s
        rw [Set.Finite.mem_toFinset, mem_finsetSignSumSet_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          have hx_mem : x ∈ Finset.Icc 0 (T + k - 1) := by
            rw [← hpart]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s.1, s.2, hx⟩)
          simp only [splitBoundarySign, hx, ↓reduceIte]
          exact hpm x (Finset.mem_Icc.mp hx_mem).2
        · intro x hx
          simp only [splitBoundarySign, hx, ↓reduceIte]
        · have hcongr : ∑ x ∈ residueBlock k T s.1,
              (if x ∈ residueBlock k T s.1 then ε x else 0) =
              ∑ x ∈ residueBlock k T s.1, ε x :=
            Finset.sum_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte]
          simpa only [splitBoundarySign, hcongr, targetSum] using
            hblk s.1 (Finset.mem_range.mp s.2)
    · intro ε₁ hε₁ ε₂ hε₂ heq
      rw [mem_boundarySignSet_iff_core_and_blocks hk c T] at hε₁ hε₂
      have hfst : (fun x : coreSet k T ↦ ε₁ x.1) = fun x : coreSet k T ↦ ε₂ x.1 :=
        congrArg Sigma.fst heq
      have hsnd : (splitBoundarySign k T ε₁).2 = (splitBoundarySign k T ε₂).2 :=
        eq_of_heq (Sigma.ext_iff.mp heq).2
      ext x
      by_cases hx_le : x ≤ T + k - 1
      · have hx_mem : x ∈ coreSet k T ∪ (Finset.range k).biUnion (residueBlock k T) := by
          rw [hpart]
          exact Finset.mem_Icc.mpr ⟨Nat.zero_le x, hx_le⟩
        rcases Finset.mem_union.mp hx_mem with hxc | hxb
        · exact congrFun hfst ⟨x, hxc⟩
        · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hxb
          have hval := congrFun (congrFun hsnd ⟨s, hs⟩) x
          simpa only [splitBoundarySign, hxs, ↓reduceIte] using hval
      · have hx_ge : x ≥ T + k := by omega
        rw [hε₁.2.1 x hx_ge, hε₂.2.1 x hx_ge]
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      rcases hp with ⟨hp1, hp2⟩
      rw [Fintype.mem_piFinset] at hp1 hp2
      have hδ : ∀ s : Finset.range k,
          p.2 s ∈ finsetSignSumSet (residueBlock k T s.1) (targetSum p.1 s.1) :=
        fun s ↦ (Set.Finite.mem_toFinset _).mp (hp2 s)
      have hsupp : ∀ (s : Finset.range k) (x : ℕ), x ∉ residueBlock k T s.1 → p.2 s x = 0 :=
        fun s x hx ↦ (mem_finsetSignSumSet_iff.mp (hδ s)).2.1 x hx
      refine ⟨mergeBoundarySign k T p, ?_, ?_⟩
      · rw [mem_boundarySignSet_iff_core_and_blocks hk c T]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx_le
          have hx_mem : x ∈ coreSet k T ∪ (Finset.range k).biUnion (residueBlock k T) := by
            rw [hpart]
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le x, hx_le⟩
          by_cases hxc : x ∈ coreSet k T
          · simp only [mergeBoundarySign, hxc, ↓reduceDIte]
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hp1 ⟨x, hxc⟩
          · have hxb : x ∈ (Finset.range k).biUnion (residueBlock k T) := by
              rcases Finset.mem_union.mp hx_mem with h1 | h2
              · exact absurd h1 hxc
              · exact h2
            obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hxb
            simp only [mergeBoundarySign, hxc, ↓reduceDIte,
              sum_other_blocks_eq_zero hsupp ⟨s, hs⟩ hxs]
            exact (mem_finsetSignSumSet_iff.mp (hδ ⟨s, hs⟩)).1 x hxs
        · intro x hx_ge
          have hnot_mem : x ∉ coreSet k T ∪ (Finset.range k).biUnion (residueBlock k T) := by
            rw [hpart, Finset.mem_Icc]
            omega
          have hxc : x ∉ coreSet k T := fun h ↦ hnot_mem (Finset.mem_union_left _ h)
          simp only [mergeBoundarySign, hxc, ↓reduceDIte]
          refine Finset.sum_eq_zero fun s _ ↦ hsupp s x fun hxs ↦ hnot_mem ?_
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s.1, s.2, hxs⟩)
        · intro s hs
          have hsum_blk : ∑ x ∈ residueBlock k T s, mergeBoundarySign k T p x =
              ∑ x ∈ residueBlock k T s, p.2 ⟨s, Finset.mem_range.mpr hs⟩ x := by
            refine Finset.sum_congr rfl fun x hxs ↦ ?_
            have hxc : x ∉ coreSet k T := fun hc ↦
              Finset.disjoint_left.mp hdisj_core hc
                (Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs, hxs⟩)
            simp only [mergeBoundarySign, hxc, ↓reduceDIte]
            exact sum_other_blocks_eq_zero hsupp ⟨s, Finset.mem_range.mpr hs⟩ hxs
          have hsum_core :
              (∑ x : coreSet k T, coreCoeff k T s x.1 * mergeBoundarySign k T p x.1) =
                ∑ x : coreSet k T, coreCoeff k T s x.1 * p.1 x :=
            Finset.sum_congr rfl fun x _ ↦ by simp [mergeBoundarySign, x.2]
          rw [hsum_blk, hsum_core,
            (mem_finsetSignSumSet_iff.mp (hδ ⟨s, Finset.mem_range.mpr hs⟩)).2.2]
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext x
          simp only [splitBoundarySign, mergeBoundarySign, Finset.coe_mem, ↓reduceDIte]
        · ext s x
          by_cases hxs : x ∈ residueBlock k T s.1
          · have hxc : x ∉ coreSet k T := fun hc ↦
              Finset.disjoint_left.mp hdisj_core hc (Finset.mem_biUnion.mpr ⟨s.1, s.2, hxs⟩)
            simp only [splitBoundarySign, hxs, ↓reduceIte, mergeBoundarySign, hxc, ↓reduceDIte]
            exact sum_other_blocks_eq_zero hsupp s hxs
          · simp only [splitBoundarySign, hxs, ↓reduceIte, hsupp s x hxs]
  rw [hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_sigma]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Fintype.card_piFinset, Finset.prod_coe_sort (Finset.range k) fun s ↦
    (finite_finsetSignSumSet (residueBlock k T s) (targetSum ε s)).toFinset.card]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_finsetSignSumSet_eq,
    ← residueBlockCard_def]

/-! ### Main asymptotic counting theorem -/

private lemma residueBlockCard_bounds {k T s : ℕ} (hk : 1 < k) (hT : 8 * k ^ 2 ≤ T)
    (hs : s < k) :
    1 ≤ residueBlockCard k T s ∧
      Real.sqrt T / (2 * (k : ℝ)) ≤ Real.sqrt (residueBlockCard k T s) ∧
      Real.sqrt (residueBlockCard k T s) ≤ 2 * Real.sqrt T := by
  have hT1 : 1 ≤ T := by nlinarith
  have herr := abs_residueBlockCard_sub_le hk hT1 hs
  rw [abs_le] at herr
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hT_r : 8 * (k : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hmain_ge : (T : ℝ) / (k : ℝ) ^ 2 ≤ ((k : ℝ) - 1) / (k : ℝ) ^ 2 * (T : ℝ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hk2_pos.le
    nlinarith
  have hlo : (T : ℝ) / (4 * (k : ℝ) ^ 2) ≤ (residueBlockCard k T s : ℝ) := by
    have hsub : (T : ℝ) / (4 * (k : ℝ) ^ 2) + 3 ≤ (T : ℝ) / (k : ℝ) ^ 2 := by
      have h1 : (T : ℝ) + 12 * (k : ℝ) ^ 2 ≤ 4 * (T : ℝ) := by nlinarith
      rw [le_div_iff₀ hk2_pos]
      have hrew : ((T : ℝ) / (4 * (k : ℝ) ^ 2) + 3) * (k : ℝ) ^ 2 =
          (T : ℝ) / 4 + 3 * (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']
      linarith
    linarith [herr.1]
  have hhi : (residueBlockCard k T s : ℝ) ≤ 4 * (T : ℝ) := by
    have hmain_le : ((k : ℝ) - 1) / (k : ℝ) ^ 2 * (T : ℝ) ≤ (T : ℝ) := by
      have hnum : (k : ℝ) - 1 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hdiv_le : ((k : ℝ) - 1) / (k : ℝ) ^ 2 ≤ 1 := (div_le_one hk2_pos).mpr hnum
      nlinarith
    have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by nlinarith
    linarith [herr.2]
  have hM_ge2 : (2 : ℝ) ≤ (residueBlockCard k T s : ℝ) := by
    have h2 : (2 : ℝ) ≤ (T : ℝ) / (4 * (k : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ (residueBlockCard k T s : ℝ)), ?_, ?_⟩
  · have hsq : Real.sqrt ((T : ℝ) / (4 * (k : ℝ) ^ 2)) = Real.sqrt T / (2 * (k : ℝ)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg T),
        show (4 * (k : ℝ) ^ 2 : ℝ) = (2 * (k : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [← hsq]
    exact Real.sqrt_le_sqrt hlo
  · have hsq : Real.sqrt (4 * (T : ℝ)) = 2 * Real.sqrt T := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    rw [← hsq]
    exact Real.sqrt_le_sqrt hhi

private lemma sqrt_pow_eq_rpow_half (T k : ℕ) :
    (Real.sqrt (T : ℝ)) ^ k = (T : ℝ) ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]
  congr 1
  ring

private lemma isBigO_repDiffTailCount {k : ℕ} (hk : 1 < k) (c : ℤ) :
    (fun T : ℕ ↦ (repDiffTailCount k c T : ℝ)) =O[Filter.atTop]
      (fun T : ℕ ↦ (2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by
  classical
  refine Asymptotics.IsBigO.of_bound ((4 * (k : ℝ)) ^ k) ?_
  filter_upwards [Filter.eventually_ge_atTop (8 * k ^ 2)] with T hT
  have hT_pos : (0 : ℝ) < T := by
    have : 0 < 8 * k ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le this hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let coreFinset : Finset (coreSet k T → ℤ) :=
    Fintype.piFinset (fun _ : coreSet k T ↦ ({1, -1} : Finset ℤ))
  have hcard_core : (coreFinset.card : ℝ) = (2 : ℝ) ^ (coreSet k T).card := by
    have hpair : ({1, -1} : Finset ℤ).card = 2 := by decide
    have hc : coreFinset.card = 2 ^ (coreSet k T).card := by
      rw [Fintype.card_piFinset, Finset.prod_const, hpair, Finset.card_univ, Fintype.card_coe]
    exact_mod_cast hc
  have hprod_le : ∀ ε ∈ coreFinset,
      (∏ s ∈ Finset.range k,
        ((signSumSet (residueBlockCard k T s)
          (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ)) ≤
        (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
          (T : ℝ) ^ ((k : ℝ) / 2) := by
    intro ε _
    have hterm : ∀ s ∈ Finset.range k,
        ((signSumSet (residueBlockCard k T s)
          (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) ≤
          (2 * (k : ℝ)) * (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt T := by
      intro s hs
      obtain ⟨hM1, hsqrt_lo, _⟩ := residueBlockCard_bounds hk hT (Finset.mem_range.mp hs)
      have hwallis := ncard_signSumSet_le_two_pow_div_sqrt hM1
        (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)
      have hdiv : (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt (residueBlockCard k T s) ≤
          (2 : ℝ) ^ (residueBlockCard k T s) / (Real.sqrt T / (2 * (k : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_lo
      have hrew : (2 : ℝ) ^ (residueBlockCard k T s) / (Real.sqrt T / (2 * (k : ℝ))) =
          (2 * (k : ℝ)) * (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt T := by
        field_simp [hk_pos.ne', hsqrtT_pos.ne']
      linarith
    calc ∏ s ∈ Finset.range k,
          ((signSumSet (residueBlockCard k T s)
            (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ)
        ≤ ∏ s ∈ Finset.range k,
            ((2 * (k : ℝ)) * (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt T) := by
          gcongr with s hs
          exact hterm s hs
      _ = (∏ s ∈ Finset.range k, ((2 * (k : ℝ)) * (2 : ℝ) ^ (residueBlockCard k T s))) /
            (∏ _s ∈ Finset.range k, Real.sqrt T) := by rw [Finset.prod_div_distrib]
      _ = (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
            (T : ℝ) ^ ((k : ℝ) / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum, sqrt_pow_eq_rpow_half]
  have hrep : (repDiffTailCount k c T : ℝ) =
      ∑ ε ∈ coreFinset, ∏ s ∈ Finset.range k,
        ((signSumSet (residueBlockCard k T s)
          (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) := by
    rw [repDiffTailCount_eq_sum_prod_ncard_signSumSet hk c T]
    push_cast
    rfl
  have htot := card_coreSet_add_sum_residueBlockCard (T := T) hk
  have hbound : (repDiffTailCount k c T : ℝ) ≤
      (4 * (k : ℝ)) ^ k * ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by
    calc (repDiffTailCount k c T : ℝ)
        ≤ ∑ _ε ∈ coreFinset,
            ((2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
              (T : ℝ) ^ ((k : ℝ) / 2)) := by
          rw [hrep]
          exact Finset.sum_le_sum hprod_le
      _ = (2 : ℝ) ^ (coreSet k T).card *
            ((2 * (k : ℝ)) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
              (T : ℝ) ^ ((k : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_core]
      _ = ((2 : ℝ) ^ k * (2 * (k : ℝ)) ^ k) *
            ((2 : ℝ) ^ (coreSet k T).card *
              (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
              ((2 : ℝ) ^ k * (T : ℝ) ^ ((k : ℝ) / 2))) := by
          field_simp
      _ = (4 * (k : ℝ)) ^ k * ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by
          rw [← mul_pow, show (2 : ℝ) * (2 * (k : ℝ)) = 4 * (k : ℝ) by ring, ← pow_add, htot,
            add_comm T k, pow_add, mul_div_mul_left _ _ (by positivity)]
  have hpos1 : (0 : ℝ) ≤ (repDiffTailCount k c T : ℝ) := Nat.cast_nonneg _
  have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2) := by positivity
  rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
  exact hbound

private lemma goodCoreSign_block_ncard_ge {k T s M₀ : ℕ} {c : ℤ} {H c₁ : ℝ}
    (hk : 1 < k) (hH_pos : 0 < H) (hc₁ : 0 < c₁)
    (hH_def : H = (2 * |(c : ℝ)| + 4 * Real.sqrt k + 1) * (2 * (k : ℝ)))
    (hasymp : ∀ ⦃M : ℕ⦄, M₀ ≤ M → ∀ ⦃h : ℤ⦄,
      h ≡ (M : ℤ) [ZMOD 2] → |(h : ℝ)| ≤ H * Real.sqrt M →
        c₁ * ((2 : ℝ) ^ M / Real.sqrt M) ≤ (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ))
    (hT_8k2 : 8 * k ^ 2 ≤ T) (hT_req : 4 * k ^ 2 * max M₀ ⌈H ^ 2⌉₊ ≤ T)
    (hs : s < k) {ε : coreSet k T → ℤ} (hε : ε ∈ goodCoreSignSet k T) :
    (c₁ / 2) * (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt T ≤
      ((signSumSet (residueBlockCard k T s)
        (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) := by
  rw [mem_goodCoreSignSet_iff] at hε
  rcases hε with ⟨hpm, hgood⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hT_ge1 : 1 ≤ T := by nlinarith
  have hsqrtT_ge1 : (1 : ℝ) ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT_ge1)
  obtain ⟨hM1, hsqrt_lo, hsqrt_hi⟩ := residueBlockCard_bounds hk hT_8k2 hs
  set M := residueBlockCard k T s
  set h : ℤ := 2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x
  let M_req : ℕ := max M₀ ⌈H ^ 2⌉₊
  have hM_req : M_req ≤ M := by
    have h1 : 4 * (k : ℝ) ^ 2 * (M_req : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_req
    have h2 : (Real.sqrt T / (2 * (k : ℝ))) ^ 2 ≤ (Real.sqrt M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsqrt_lo 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg T), Real.sq_sqrt (Nat.cast_nonneg M)] at h2
    have h3 : (M_req : ℝ) ≤ (T : ℝ) / (2 * (k : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact_mod_cast h3.trans h2
  have hM_M0 : M₀ ≤ M := le_trans (le_max_left _ _) hM_req
  have hM_H2 : ⌈H ^ 2⌉₊ ≤ M := le_trans (le_max_right _ _) hM_req
  have hH_le_sqrtM : H ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq hH_pos.le]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil (H ^ 2)).trans (by exact_mod_cast hM_H2))
  let εExt : ℕ → ℤ := fun x ↦ if hx : x ∈ coreSet k T then ε ⟨x, hx⟩ else 1
  have hεExt_pm : ∀ x ∈ coreSet k T, εExt x = 1 ∨ εExt x = -1 := fun x hx ↦ by
    simp only [εExt, hx, ↓reduceDIte]
    exact hpm ⟨x, hx⟩
  have hsum_ext : ∑ x ∈ coreSet k T, coreCoeff k T s x * εExt x =
      ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x := by
    rw [← Finset.sum_attach (coreSet k T)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [εExt, x.2]
  have hpar : h ≡ (M : ℤ) [ZMOD 2] := by
    simpa only [h, M, hsum_ext] using two_mul_sub_sum_coreCoeff_modEq hk hs c hεExt_pm
  have hbd_sqrtT : |(h : ℝ)| ≤ (2 * |(c : ℝ)| + 4 * Real.sqrt k + 1) * Real.sqrt T := by
    have hcast : (h : ℝ) =
        2 * (c : ℝ) - ((∑ x : coreSet k T, coreCoeff k T s x.1 * ε x : ℤ) : ℝ) := by
      push_cast [h]
      ring
    have habs_sub : |(h : ℝ)| ≤
        |2 * (c : ℝ)| + |((∑ x : coreSet k T, coreCoeff k T s x.1 * ε x : ℤ) : ℝ)| := by
      rw [hcast]
      exact abs_sub _ _
    have habs_2c : |2 * (c : ℝ)| = 2 * |(c : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt_kT : Real.sqrt ((k : ℝ) * T) = Real.sqrt k * Real.sqrt T :=
      Real.sqrt_mul (Nat.cast_nonneg k) T
    have hc_nonneg : 0 ≤ |(c : ℝ)| := abs_nonneg _
    have hg := hgood s hs
    rw [hsqrt_kT] at hg
    nlinarith
  have hbd : |(h : ℝ)| ≤ H * Real.sqrt M := by
    have hsqrtT_le : Real.sqrt T ≤ (2 * (k : ℝ)) * Real.sqrt M := by
      linarith [(div_le_iff₀ (by positivity)).mp hsqrt_lo]
    calc |(h : ℝ)|
        ≤ (2 * |(c : ℝ)| + 4 * Real.sqrt k + 1) * Real.sqrt T := hbd_sqrtT
      _ ≤ (2 * |(c : ℝ)| + 4 * Real.sqrt k + 1) * ((2 * (k : ℝ)) * Real.sqrt M) :=
          mul_le_mul_of_nonneg_left hsqrtT_le (by positivity)
      _ = H * Real.sqrt M := by rw [hH_def]; ring
  have habs_le_M : |h| ≤ (M : ℤ) := by
    have hr : |(h : ℝ)| ≤ (M : ℝ) := by
      calc |(h : ℝ)| ≤ H * Real.sqrt M := hbd
        _ ≤ Real.sqrt M * Real.sqrt M :=
            mul_le_mul_of_nonneg_right hH_le_sqrtM (Real.sqrt_nonneg M)
        _ = (M : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg M)
    exact_mod_cast hr
  have hncard : (signSumSet M h).ncard = M.choose (((M : ℤ) + h).natAbs / 2) := by
    rw [ncard_signSumSet hM1 h, ite_eq_left_of_eq_true _ _ (eq_true ⟨hpar, habs_le_M⟩)]
  have hlow := hasymp hM_M0 hpar hbd
  have hdiv_ge : (2 : ℝ) ^ M / (2 * Real.sqrt T) ≤ (2 : ℝ) ^ M / Real.sqrt M := by
    have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM1)
    exact div_le_div_of_nonneg_left (by positivity) hsqrtM_pos hsqrt_hi
  rw [hncard]
  calc (c₁ / 2) * (2 : ℝ) ^ M / Real.sqrt T
      = c₁ * ((2 : ℝ) ^ M / (2 * Real.sqrt T)) := by ring
    _ ≤ c₁ * ((2 : ℝ) ^ M / Real.sqrt M) := mul_le_mul_of_nonneg_left hdiv_ge hc₁.le
    _ ≤ (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) := hlow

private lemma exists_lower_bound_repDiffTailCount {k : ℕ} (hk : 1 < k) (c : ℤ) :
    ∃ c₀ > 0, ∀ᶠ T : ℕ in Filter.atTop,
      c₀ * ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) ≤ (repDiffTailCount k c T : ℝ) := by
  classical
  let H : ℝ := (2 * |(c : ℝ)| + 4 * Real.sqrt k + 1) * (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hH_pos : 0 < H := by positivity
  obtain ⟨c₁, hc₁, _, _, M₀, _, hasymp⟩ := nearCentralChoose_asymp hH_pos
  let T₀ : ℕ := max (8 * k ^ 2) (4 * k ^ 2 * max M₀ ⌈H ^ 2⌉₊)
  refine ⟨(1 / 2) * c₁ ^ k, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop T₀] with T hT
  have hT_8k2 : 8 * k ^ 2 ≤ T := le_trans (le_max_left _ _) hT
  have hT_req : 4 * k ^ 2 * max M₀ ⌈H ^ 2⌉₊ ≤ T := le_trans (le_max_right _ _) hT
  have hT_ge_k : k ≤ T := by nlinarith
  let coreFinset : Finset (coreSet k T → ℤ) :=
    Fintype.piFinset (fun _ : coreSet k T ↦ ({1, -1} : Finset ℤ))
  let goodFinset : Finset (coreSet k T → ℤ) := (finite_goodCoreSignSet k T).toFinset
  have hgood_sub : goodFinset ⊆ coreFinset := by
    intro ε hε
    rw [Set.Finite.mem_toFinset, mem_goodCoreSignSet_iff] at hε
    rw [Fintype.mem_piFinset]
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hε.1 x
  have hprod_ge : ∀ ε ∈ goodFinset,
      (c₁ / 2) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
        (T : ℝ) ^ ((k : ℝ) / 2) ≤
      (∏ s ∈ Finset.range k,
        ((signSumSet (residueBlockCard k T s)
          (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ)) := by
    intro ε hε
    have hε_good : ε ∈ goodCoreSignSet k T := (Set.Finite.mem_toFinset _).mp hε
    have hterm : ∀ s ∈ Finset.range k,
        (c₁ / 2) * (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt T ≤
        ((signSumSet (residueBlockCard k T s)
          (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) := fun s hs ↦
      goodCoreSign_block_ncard_ge hk hH_pos hc₁ rfl
        (fun _ hM _ hp hb ↦ (hasymp hM hp hb).1) hT_8k2 hT_req (Finset.mem_range.mp hs) hε_good
    calc (c₁ / 2) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
          (T : ℝ) ^ ((k : ℝ) / 2)
        = (∏ s ∈ Finset.range k, ((c₁ / 2) * (2 : ℝ) ^ (residueBlockCard k T s))) /
            (∏ _s ∈ Finset.range k, Real.sqrt T) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum, sqrt_pow_eq_rpow_half]
      _ = ∏ s ∈ Finset.range k, ((c₁ / 2) * (2 : ℝ) ^ (residueBlockCard k T s) / Real.sqrt T) := by
          rw [← Finset.prod_div_distrib]
      _ ≤ ∏ s ∈ Finset.range k,
            ((signSumSet (residueBlockCard k T s)
              (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) := by
          gcongr with s hs
          exact hterm s hs
  have hrep : (repDiffTailCount k c T : ℝ) =
      ∑ ε ∈ coreFinset, ∏ s ∈ Finset.range k,
        ((signSumSet (residueBlockCard k T s)
          (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) := by
    rw [repDiffTailCount_eq_sum_prod_ncard_signSumSet hk c T]
    push_cast
    rfl
  have hgood_card : (2 : ℝ) ^ ((coreSet k T).card - 1) ≤ (goodFinset.card : ℝ) := by
    have hnat : 2 ^ ((coreSet k T).card - 1) ≤ goodFinset.card := by
      have h1 := two_pow_pred_le_ncard_goodCoreSignSet hk hT_ge_k
      rwa [← Set.Finite.coe_toFinset (finite_goodCoreSignSet k T), Set.ncard_coe_finset] at h1
    exact_mod_cast hnat
  have hC1 : 1 ≤ (coreSet k T).card := one_le_card_coreSet hk T
  have hpow_pred : (2 : ℝ) ^ (coreSet k T).card = 2 * (2 : ℝ) ^ ((coreSet k T).card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hC1, pow_succ']
  have htot := card_coreSet_add_sum_residueBlockCard (T := T) hk
  calc (1 / 2) * c₁ ^ k * ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2))
      = (2 : ℝ) ^ ((coreSet k T).card - 1) *
          ((c₁ / 2) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
            (T : ℝ) ^ ((k : ℝ) / 2)) := by
        have hsum_pow : (2 : ℝ) ^ (coreSet k T).card *
            (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) =
            (2 : ℝ) ^ k * (2 : ℝ) ^ T := by
          rw [← pow_add, htot, add_comm T k, pow_add]
        have hc1_pow : (2 : ℝ) ^ k * (c₁ / 2) ^ k = c₁ ^ k := by
          rw [← mul_pow]
          ring
        calc (1 / 2) * c₁ ^ k * ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2))
            = (1 / 2) * ((2 : ℝ) ^ k * (c₁ / 2) ^ k) *
                ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by rw [hc1_pow]
          _ = (1 / 2) * (c₁ / 2) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ T) /
                (T : ℝ) ^ ((k : ℝ) / 2) := by ring
          _ = (1 / 2) * (c₁ / 2) ^ k *
                ((2 : ℝ) ^ (coreSet k T).card *
                  (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s)) /
                (T : ℝ) ^ ((k : ℝ) / 2) := by rw [hsum_pow]
          _ = (2 : ℝ) ^ ((coreSet k T).card - 1) *
                ((c₁ / 2) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
                  (T : ℝ) ^ ((k : ℝ) / 2)) := by rw [hpow_pred]; ring
    _ ≤ (goodFinset.card : ℝ) *
          ((c₁ / 2) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
            (T : ℝ) ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hgood_card (by positivity)
    _ = ∑ _ε ∈ goodFinset,
          ((c₁ / 2) ^ k * (2 : ℝ) ^ (∑ s ∈ Finset.range k, residueBlockCard k T s) /
            (T : ℝ) ^ ((k : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ε ∈ goodFinset, ∏ s ∈ Finset.range k,
          ((signSumSet (residueBlockCard k T s)
            (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) :=
        Finset.sum_le_sum hprod_ge
    _ ≤ ∑ ε ∈ coreFinset, ∏ s ∈ Finset.range k,
          ((signSumSet (residueBlockCard k T s)
            (2 * c - ∑ x : coreSet k T, coreCoeff k T s x.1 * ε x)).ncard : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hgood_sub
          (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = (repDiffTailCount k c T : ℝ) := hrep.symm

/-- For every fixed integer `k > 1` and `c : ℤ`, the number `repDiffTailCount k c T` of subsets
`A ⊆ ℕ` satisfying `weightedRepDiff k A n = c` for all `n ≥ T` grows as
`Θ(2 ^ T / T ^ (k / 2))` as `T → ∞`. -/
theorem isTheta_repDiffTailCount {k : ℕ} (hk : 1 < k) (c : ℤ) :
    (fun T : ℕ ↦ (repDiffTailCount k c T : ℝ)) =Θ[Filter.atTop]
      (fun T : ℕ ↦ (2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_bound_repDiffTailCount hk c
  refine ⟨isBigO_repDiffTailCount hk c, Asymptotics.IsBigO.of_bound c₀⁻¹ ?_⟩
  filter_upwards [hlow] with T hT
  have hpos1 : (0 : ℝ) ≤ (repDiffTailCount k c T : ℝ) := Nat.cast_nonneg _
  have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2) := by positivity
  rw [Real.norm_of_nonneg hpos2, Real.norm_of_nonneg hpos1]
  exact (le_inv_mul_iff₀ hc₀).mpr (by linarith)

/-- For every fixed integer `k > 1` and `c : ℤ`, the cardinality of the family of subsets
`A ⊆ ℕ` satisfying `R_{1, k}(A, n) - R_{1, k}(Aᶜ, n) = c` for all `n ≥ T` grows as
`Θ(2 ^ T / T ^ (k / 2))` as `T → ∞`. -/
theorem isTheta_ncard_weightedRepDiff_eq {k : ℕ} (hk : 1 < k) (c : ℤ) :
    (fun T : ℕ ↦
      ({A : Set ℕ | ∀ n ≥ T,
        (weightedAddRep 1 k A n : ℤ) - (weightedAddRep 1 k Aᶜ n : ℤ) = c}.ncard : ℝ))
      =Θ[Filter.atTop]
      (fun T : ℕ ↦ (2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by
  have heq : (fun T : ℕ ↦
      ({A : Set ℕ | ∀ n ≥ T,
        (weightedAddRep 1 k A n : ℤ) - (weightedAddRep 1 k Aᶜ n : ℤ) = c}.ncard : ℝ)) =
      fun T : ℕ ↦ (repDiffTailCount k c T : ℝ) := by
    ext T
    simp only [← weightedRepDiff_def, ← repDiffTailSet_def, ← repDiffTailCount_def]
  rw [heq]
  exact isTheta_repDiffTailCount hk c

/-- For every fixed integer `k > 1` and `c : ℤ`, the family `repDiffTailSet k c T` of subsets
`A ⊆ ℕ` satisfying `weightedRepDiff k A n = c` for all `n ≥ T` is nonempty for all sufficiently
large `T`. -/
theorem eventually_repDiffTailSet_nonempty {k : ℕ} (hk : 1 < k) (c : ℤ) :
    ∀ᶠ T in Filter.atTop, (repDiffTailSet k c T).Nonempty := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_bound_repDiffTailCount hk c
  filter_upwards [Filter.eventually_ge_atTop 1, hlow] with T hT1 hT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hrpow_pos : 0 < (T : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hT_pos _
  have hpos_rhs : 0 < c₀ * ((2 : ℝ) ^ T / (T : ℝ) ^ ((k : ℝ) / 2)) := by positivity
  have hpos_cnt : 0 < repDiffTailCount k c T := by exact_mod_cast lt_of_lt_of_le hpos_rhs hT
  rw [repDiffTailCount_def] at hpos_cnt
  exact Set.nonempty_of_ncard_ne_zero hpos_cnt.ne'

/-! ### Yang–Chen counting function, logarithmic limit, and negative resolution -/

private lemma tendsto_log_natCast_div_atTop :
    Filter.Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt_inv : Filter.Tendsto (fun t : ℕ ↦ (2 : ℝ) / Real.sqrt (t : ℝ))
      Filter.atTop (nhds 0) := by
    have hsqrt_top : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (t : ℝ))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨⌈(max b 0) ^ 2⌉₊, fun t ht ↦ ?_⟩
      have hm0 : 0 ≤ max b 0 := le_max_right b 0
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq hm0).symm
        _ ≤ Real.sqrt (t : ℝ) :=
            Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast ht))
    exact tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    exact div_nonneg (Real.log_nonneg ht1) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hlog_sqrt : Real.log (t : ℝ) ≤ 2 * Real.sqrt t := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 := Real.log_sqrt ht_pos.le
      linarith
    calc Real.log (t : ℝ) / (t : ℝ)
        ≤ (2 * Real.sqrt t) / (t : ℝ) := div_le_div_of_nonneg_right hlog_sqrt ht_pos.le
      _ = 2 / Real.sqrt t := (div_eq_div_iff ht_pos.ne' hsqrt_pos.ne').mpr
            (by rw [mul_assoc, Real.mul_self_sqrt ht_pos.le])

private lemma tendsto_log_div_of_isTheta {F : ℕ → ℝ} {r : ℝ}
    (hnonneg : ∀ t, 0 ≤ F t)
    (hTheta : F =Θ[Filter.atTop] (fun t : ℕ ↦ (2 : ℝ) ^ t / (t : ℝ) ^ r)) :
    Filter.Tendsto (fun t : ℕ ↦ Real.log (F t) / (t : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  obtain ⟨C₂, hC₂, hup⟩ := hTheta.1.exists_pos
  obtain ⟨C₁, hC₁, hlo⟩ := hTheta.2.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hup hlo
  have hlim : ∀ C > (0 : ℝ),
      Filter.Tendsto
        (fun t : ℕ ↦ Real.log 2 + Real.log C / (t : ℝ) - r * (Real.log (t : ℝ) / (t : ℝ)))
        Filter.atTop (nhds (Real.log 2)) := by
    intro C _
    have h1 : Filter.Tendsto (fun t : ℕ ↦ Real.log C / (t : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun t : ℕ ↦ r * (Real.log (t : ℝ) / (t : ℝ)))
        Filter.atTop (nhds (r * 0)) := tendsto_log_natCast_div_atTop.const_mul r
    rw [mul_zero] at h2
    simpa using (tendsto_const_nhds.add h1).sub h2
  have hexpand : ∀ {C : ℝ}, 0 < C → ∀ {t : ℕ}, 1 ≤ t →
      Real.log (C * ((2 : ℝ) ^ t / (t : ℝ) ^ r)) / (t : ℝ) =
        Real.log 2 + Real.log C / (t : ℝ) - r * (Real.log (t : ℝ) / (t : ℝ)) := by
    intro C hC t ht
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hrpow_pos : 0 < (t : ℝ) ^ r := Real.rpow_pos_of_pos ht_pos r
    have hdiv_pos : 0 < (2 : ℝ) ^ t / (t : ℝ) ^ r := by positivity
    rw [Real.log_mul hC.ne' hdiv_pos.ne', Real.log_div (by positivity) hrpow_pos.ne',
      Real.log_pow, Real.log_rpow ht_pos]
    field_simp [ht_pos.ne']
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim C₁⁻¹ (inv_pos.mpr hC₁)) (hlim C₂ hC₂) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hlo] with t ht hlot
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hg_pos : 0 < (2 : ℝ) ^ t / (t : ℝ) ^ r := div_pos (by positivity)
      (Real.rpow_pos_of_pos ht_pos r)
    rw [Real.norm_of_nonneg hg_pos.le, Real.norm_of_nonneg (hnonneg t)] at hlot
    have hle : C₁⁻¹ * ((2 : ℝ) ^ t / (t : ℝ) ^ r) ≤ F t := (inv_mul_le_iff₀ hC₁).mpr hlot
    rw [← hexpand (inv_pos.mpr hC₁) ht]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle) ht_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1, hlo, hup] with t ht hlot hupt
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hg_pos : 0 < (2 : ℝ) ^ t / (t : ℝ) ^ r := div_pos (by positivity)
      (Real.rpow_pos_of_pos ht_pos r)
    rw [Real.norm_of_nonneg hg_pos.le, Real.norm_of_nonneg (hnonneg t)] at hlot
    rw [Real.norm_of_nonneg (hnonneg t), Real.norm_of_nonneg hg_pos.le] at hupt
    have hFt_pos : 0 < F t := lt_of_lt_of_le (by positivity) ((inv_mul_le_iff₀ hC₁).mpr hlot)
    rw [← hexpand hC₂ ht]
    exact div_le_div_of_nonneg_right (Real.log_le_log hFt_pos hupt) ht_pos.le

/-- For every fixed integer `k > 1`, the Yang–Chen counting function `yangChenCount k t` satisfies
`yangChenCount k t = Θ(2 ^ t / t ^ (k / 2))` as `t → ∞`. -/
theorem isTheta_yangChenCount {k : ℕ} (hk : 1 < k) :
    (fun t : ℕ ↦ (yangChenCount k t : ℝ)) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2)) := by
  simpa only [yangChenCount_eq_repDiffTailCount_zero] using isTheta_repDiffTailCount hk 0

/-- For every fixed integer `k > 1`, `(log (yangChenCount k t)) / t` converges to `log 2` as
`t → ∞`. -/
theorem tendsto_log_yangChenCount_div {k : ℕ} (hk : 1 < k) :
    Filter.Tendsto (fun t : ℕ ↦ Real.log (yangChenCount k t : ℝ) / (t : ℝ))
      Filter.atTop (nhds (Real.log 2)) :=
  tendsto_log_div_of_isTheta (fun _ ↦ Nat.cast_nonneg _) (isTheta_yangChenCount hk)

/-- Whenever `1 < k < l`, the Yang–Chen counting functions satisfy
`yangChenCount l t < yangChenCount k t` for all sufficiently large `t`. -/
theorem eventually_yangChenCount_gt {k l : ℕ} (hk : 1 < k) (hkl : k < l) :
    ∀ᶠ t in Filter.atTop, yangChenCount l t < yangChenCount k t := by
  have hl : 1 < l := hk.trans hkl
  obtain ⟨C_l, hCl, hup_l⟩ := (isTheta_yangChenCount hl).1.exists_pos
  obtain ⟨C_k, hCk, hlo_k⟩ := (isTheta_yangChenCount hk).2.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hup_l hlo_k
  let N : ℕ := ⌈(C_l * C_k) ^ 2⌉₊ + 1
  filter_upwards [Filter.eventually_ge_atTop (max 1 N), hup_l, hlo_k] with t ht hupl hlok
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htN : N ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hrk_pos : 0 < (t : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
  have hrl_pos : 0 < (t : ℝ) ^ ((l : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
  have hgk_pos : 0 < (2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2) := by positivity
  have hgl_pos : 0 < (2 : ℝ) ^ t / (t : ℝ) ^ ((l : ℝ) / 2) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hgl_pos.le] at hupl
  rw [Real.norm_of_nonneg hgk_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hlok
  have hsqrt_gt : C_l * C_k < Real.sqrt t := by
    have hlt : (C_l * C_k) ^ 2 < (t : ℝ) := by
      have hceil : (C_l * C_k) ^ 2 ≤ (⌈(C_l * C_k) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hN_le : ((⌈(C_l * C_k) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast htN
      push_cast at hN_le
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C_l * C_k)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hexp_le : (k : ℝ) / 2 + 1 / 2 ≤ (l : ℝ) / 2 := by
    have hkl_r : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hkl
    linarith
  have hrpow_le : (t : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt t ≤ (t : ℝ) ^ ((l : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
    exact Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_le
  have hstrict : C_l * ((2 : ℝ) ^ t / (t : ℝ) ^ ((l : ℝ) / 2)) <
      C_k⁻¹ * ((2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hrl_pos hrk_pos]
    have hmul1 : C_l * (2 : ℝ) ^ t * (t : ℝ) ^ ((k : ℝ) / 2) <
        C_k⁻¹ * (2 : ℝ) ^ t * ((t : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt t) := by
      have hck : C_l < C_k⁻¹ * Real.sqrt t := by
        rw [ inv_mul_eq_div, lt_div_iff₀ hCk]
        linarith
      have hfac_pos : 0 < (2 : ℝ) ^ t * (t : ℝ) ^ ((k : ℝ) / 2) := by positivity
      calc C_l * (2 : ℝ) ^ t * (t : ℝ) ^ ((k : ℝ) / 2)
          = C_l * ((2 : ℝ) ^ t * (t : ℝ) ^ ((k : ℝ) / 2)) := by ring
        _ < (C_k⁻¹ * Real.sqrt t) * ((2 : ℝ) ^ t * (t : ℝ) ^ ((k : ℝ) / 2)) :=
            mul_lt_mul_of_pos_right hck hfac_pos
        _ = C_k⁻¹ * (2 : ℝ) ^ t * ((t : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt t) := by ring
    have hmul2 : C_k⁻¹ * (2 : ℝ) ^ t * ((t : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt t) ≤
        C_k⁻¹ * (2 : ℝ) ^ t * (t : ℝ) ^ ((l : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    exact lt_of_lt_of_le hmul1 hmul2
  have hfk_ge : C_k⁻¹ * ((2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2)) ≤ (yangChenCount k t : ℝ) :=
    (inv_mul_le_iff₀ hCk).mpr hlok
  have hlt_r : (yangChenCount l t : ℝ) < (yangChenCount k t : ℝ) :=
    lt_of_le_of_lt hupl (lt_of_lt_of_le hstrict hfk_ge)
  exact_mod_cast hlt_r

/-- For any distinct integers `k, l > 1`, the Yang–Chen counting functions `yangChenCount k` and
`yangChenCount l` are not eventually equal. -/
theorem not_eventually_yangChenCount_eq {k l : ℕ} (hk : 1 < k) (hl : 1 < l) (hne : k ≠ l) :
    ¬ ∃ t₀ ≥ 1, ∀ t ≥ t₀, yangChenCount k t = yangChenCount l t := by
  rintro ⟨t₀, _, heq⟩
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (eventually_yangChenCount_gt hk hkl)
    have hlt := ht₁ (max t₀ t₁) (le_max_right _ _)
    have heqt := heq (max t₀ t₁) (le_max_left _ _)
    omega
  · obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (eventually_yangChenCount_gt hl hlk)
    have hlt := ht₁ (max t₀ t₁) (le_max_right _ _)
    have heqt := heq (max t₀ t₁) (le_max_left _ _)
    omega

/-- Negative answer to the problem of Yang and Chen: it is false that `yangChenCount k` and
`yangChenCount l` are eventually equal for all integers `k, l > 1`. -/
theorem not_yangChenProblem : ¬ yangChenProblem := by
  intro h
  rw [yangChenProblem_iff] at h
  exact not_eventually_yangChenCount_eq (by decide : 1 < 2) (by decide : 1 < 3)
    (by decide : 2 ≠ 3) (h 2 (by decide) 3 (by decide))

/-! ### Yan–Shan counting function -/

/-- For every fixed integer `k > 1` and `m : ℕ`, the Yan–Shan counting function `yanShanCount k m t`
satisfies `yanShanCount k m t = Θ(2 ^ (m * k + t) / (m * k + t) ^ (k / 2))` as `t → ∞`. -/
theorem isTheta_yanShanCount_shifted {k : ℕ} (hk : 1 < k) (m : ℕ) :
    (fun t : ℕ ↦ (yanShanCount k m t : ℝ)) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (2 : ℝ) ^ (m * k + t) / ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2)) := by
  have hshift : Filter.Tendsto (fun t : ℕ ↦ m * k + t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ Nat.le_add_left t (m * k)) Filter.tendsto_id
  simpa only [Function.comp_def, yanShanCount_eq_repDiffTailCount] using
    (isTheta_repDiffTailCount hk ((m : ℤ) + 1)).comp_tendsto hshift

/-- For every fixed integer `k > 1` and `m : ℕ`, the Yan–Shan counting function `yanShanCount k m t`
satisfies `yanShanCount k m t = Θ(2 ^ t / t ^ (k / 2))` as `t → ∞`. -/
theorem isTheta_yanShanCount {k : ℕ} (hk : 1 < k) (m : ℕ) :
    (fun t : ℕ ↦ (yanShanCount k m t : ℝ)) =Θ[Filter.atTop]
      (fun t : ℕ ↦ (2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2)) := by
  refine (isTheta_yanShanCount_shifted hk m).trans
    ⟨Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (m * k)) ?_,
      Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ (m * k)) ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hle_sum : (t : ℝ) ≤ ((m * k + t : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left t (m * k)
    have hrpow_le : (t : ℝ) ^ ((k : ℝ) / 2) ≤ ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow ht_pos.le hle_sum (by positivity)
    have hrpow_pos : 0 < (t : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
    have hpos1 : 0 ≤ (2 : ℝ) ^ (m * k + t) / ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) := by
      positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2) := by positivity
    rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2, pow_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (m * k))] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_mk : m * k ≤ t := le_trans (le_max_right _ _) ht
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have hsum_pos : (0 : ℝ) < (m * k + t : ℕ) := by exact_mod_cast (by omega : 0 < m * k + t)
    have hsum_le : ((m * k + t : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
      have : m * k + t ≤ 2 * t := by omega
      exact_mod_cast this
    have hrpow_le : ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) ≤
        (2 : ℝ) ^ ((k : ℝ) / 2) * (t : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) ht_pos.le]
      exact Real.rpow_le_rpow hsum_pos.le hsum_le (by positivity)
    have hrpow_sum_pos : 0 < ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) :=
      Real.rpow_pos_of_pos hsum_pos _
    have hpos1 : 0 ≤ (2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2) := by positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ (m * k + t) / ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) := by
      positivity
    rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
    have hdiv : (2 : ℝ) ^ t / ((2 : ℝ) ^ ((k : ℝ) / 2) * (t : ℝ) ^ ((k : ℝ) / 2)) ≤
        (2 : ℝ) ^ t / ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) hrpow_sum_pos hrpow_le
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (2 : ℝ) ^ (m * k))
    have hrew1 : ((2 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ (m * k)) *
        ((2 : ℝ) ^ (m * k) *
          ((2 : ℝ) ^ t / ((2 : ℝ) ^ ((k : ℝ) / 2) * (t : ℝ) ^ ((k : ℝ) / 2)))) =
        (2 : ℝ) ^ t / (t : ℝ) ^ ((k : ℝ) / 2) := by
      have h2mk : (2 : ℝ) ^ (m * k) ≠ 0 := by positivity
      have h2rk : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      field_simp [h2mk, h2rk]
    have hrew2 : (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ t / ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2)) =
        (2 : ℝ) ^ (m * k + t) / ((m * k + t : ℕ) : ℝ) ^ ((k : ℝ) / 2) := by
      rw [pow_add, mul_div_assoc]
    rw [← hrew1, ← hrew2]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)

/-- For every fixed integer `k > 1` and `m : ℕ`, `(log (yanShanCount k m t)) / t` converges to
`log 2` as `t → ∞`. -/
theorem tendsto_log_yanShanCount_div {k : ℕ} (hk : 1 < k) (m : ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ Real.log (yanShanCount k m t : ℝ) / (t : ℝ))
      Filter.atTop (nhds (Real.log 2)) :=
  tendsto_log_div_of_isTheta (fun _ ↦ Nat.cast_nonneg _) (isTheta_yanShanCount hk m)

end

end NumberTheory
