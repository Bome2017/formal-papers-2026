module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.HigherOrderRadical
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Higher-Order Decoder Comparison, Example 6.7, Figure 3, and Corollary 6.8

This module formalizes Subsection 6.3 (`\label{sec:Generalisation}`, lines 1654–1680) and
Appendix Figure 3 (`\label{fig:ParticularErrors}`, lines 1754–1882) of Eimear Byrne, Alain
Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Higher-Order Tensor-Rank Weight Bounds (line 1669)**:
   - `higherFibreWeight_le_arrayTensorRank` ($w_{\mathrm{fs}_{m+1}}(T) \le \mathrm{trank}_F(T)$).
   - `higherSliceWeight_le_arrayTensorRank` ($w_{\mathrm{ss}_j}(T) \le \mathrm{trank}_F(T)$).
   - `higherSumSliceWeight_le_two_mul_arrayTensorRank`
     ($w_{\Sigma\mathrm{ss}}(T) \le 2\,\mathrm{trank}_F(T)$).

2. **Comparison Between Radical and Fibre-Wise Decoding (lines 1654–1655)**:
   - `higherSumSliceWeight_imp_exists_fibreRank_le`: Equation (23) implies Equation (20) for at
     least one coordinate $j \in \mathrm{Fin}\,m$.
   - Boundary cases `higherComparison_part1_counterexample` ($\mu \in \{n - 2, n - 1\}$) and
     `higherComparison_part2_counterexample` ($\mu = n - 3$).

3. **Example 6.7 and Figure 3 ($m = 3$) Witnesses (lines 1656–1667, 1754–1882)**:
   - $\widetilde{E_1}$ (`tildeE1`): satisfies Equation (20) for every $j$ while failing
     Equation (23) when $\mu + 3 \le n$ (`tildeE1_spec`).
   - $\widetilde{E_2}$ (`tildeE2`): satisfies Equation (23), satisfies Equation (20) for all
     $j \ne 0$, and fails Equation (20) for $j = 0$ when $\mu + 4 \le n$ (`tildeE2_spec`).
   - $\widetilde{E_3}$ (`tildeE3`): for $m \ge 3$ and $\mu + 4 \le n$, satisfies Equation (23),
     satisfies Equation (20) for the unique coordinate $j = m - 1$, and fails Equation (20) for
     every $j < m - 1$ (`tildeE3_spec`).
   - Figure 3 slice realizations (`tildeE1_m3_slice`, `tildeE2_m3_slice`, `tildeE3_m3_slice`).

4. **Corollary 6.8 and Diagonal-Sum Asymptotic Cardinality (lines 1671–1680)**:
   - Dimension $n(\mu + 1)^m$ (`finrank_F_evalMultiRothCode_box`,
     `finrank_F_associatedHigherTensorCode_box`), minimum tensor-rank distance
     $d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^m)) \ge n - \mu$
     (`le_minHigherTensorRankDist_evalMultiRothCode_box`), unique decoding radius
     (`cor6_7_unique_decoding`), and simultaneous correction by Algorithms $5^{[j]}$, $6$, and $7$
     (`cor6_7_decoders`).
   - Line 1679 support shell union (`boxFinset_sdiff_strictBoxFinset_eq_biUnion`), exact counts
     `card_diagSetAddHigher_boxFinset` and `card_diagSetAddFinHigher_boxSupport`, and little-$o$
     bound `shell_boxFinset_isLittleO` ($(\mu + 1)^m - \mu^m = o(\mu^m)$).

## Main declarations

- `Papers.arxiv_2604_16105.higherFibreWeight_le_arrayTensorRank`,
  `Papers.arxiv_2604_16105.higherSliceWeight_le_arrayTensorRank`,
  `Papers.arxiv_2604_16105.higherSumSliceWeight_le_two_mul_arrayTensorRank`
- `Papers.arxiv_2604_16105.higherSumSliceWeight_imp_exists_fibreRank_le`
- `Papers.arxiv_2604_16105.tildeE1`, `Papers.arxiv_2604_16105.tildeE1_spec`,
  `Papers.arxiv_2604_16105.tildeE2`, `Papers.arxiv_2604_16105.tildeE2_spec`,
  `Papers.arxiv_2604_16105.tildeE3`, `Papers.arxiv_2604_16105.tildeE3_spec`
- `Papers.arxiv_2604_16105.tildeE1_m3_slice`, `Papers.arxiv_2604_16105.tildeE2_m3_slice`,
  `Papers.arxiv_2604_16105.tildeE3_m3_slice`
- `Papers.arxiv_2604_16105.finrank_F_evalMultiRothCode_box`,
  `Papers.arxiv_2604_16105.le_minHigherTensorRankDist_evalMultiRothCode_box`,
  `Papers.arxiv_2604_16105.cor6_7_unique_decoding`,
  `Papers.arxiv_2604_16105.cor6_7_decoders`
- `Papers.arxiv_2604_16105.card_diagSetAddHigher_boxFinset`,
  `Papers.arxiv_2604_16105.shell_boxFinset_isLittleO`

## Source correspondence

- Subsection 6.3 (`\label{sec:Generalisation}`, lines 1654–1680): comparison, Example 6.7,
  tensor-rank bounds, Corollary 6.8, and line 1679 support cardinality.
- Appendix Figure 3 (`\label{fig:ParticularErrors}`, lines 1754–1882): 3D slice forms of
  $\widetilde{E_1}$, $\widetilde{E_2}$, and $\widetilde{E_3}$ for $m = 3$.

## Formalization Notes

- Line 1655 cites Equation (22) (`\ref{eq:linearisedProblemHOT}`) where Equation (23)
  (`\ref{eq:RadicalCriterionHOT}`) is intended, and requires $\mu + 3 \le n$ (for
  $\widetilde{E_1}$) and $\mu + 4 \le n$ (for $\widetilde{E_2}, \widetilde{E_3}$), mirroring the
  Proposition 5.5 boundary cases (`higherComparison_part1_counterexample`,
  `higherComparison_part2_counterexample`).
- Line 1669 prints $\mathbb{F}_{q^n}^{n \times n}$ for $\mathbb{F}_{q^n} \otimes
  (\mathbb{F}_q^n)^{\otimes m}$, and line 1679 omits "[sets of]" in "$t$ points" for the $t$
  shifted shells of cardinality $(\mu + 1)^m - \mu^m$ (silently normalized).
-/

public section

open Filter Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2604_16105

/-! ### Shared Basis-Span Helpers -/

section Helpers

private lemma vecRankWeight_eq_card_basis_image {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n m : ℕ} (α : Module.Basis (Fin n) F L) (w : Fin m → L) (S : Finset (Fin n))
    (h1 : ∀ i : Fin m, w i = 0 ∨ ∃ j ∈ S, w i = α j)
    (h2 : ∀ j ∈ S, ∃ i : Fin m, w i = α j) :
    vecRankWeight F w = S.card := by
  have hspan : Submodule.span F (Set.range w) = Submodule.span F (α '' (S : Set (Fin n))) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      rcases h1 i with h0 | ⟨j, hj, hij⟩
      · rw [h0]; exact Submodule.zero_mem _
      · exact hij ▸ Submodule.subset_span ⟨j, hj, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := h2 j hj
      exact hi ▸ Submodule.subset_span ⟨i, rfl⟩
  rw [vecRankWeight_def, hspan, Set.image_eq_range]
  exact (finrank_span_eq_card (α.linearIndependent.comp Subtype.val Subtype.val_injective)).trans
    (Fintype.card_coe S)

private lemma vecRankWeight_prefix_basis {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) {a : ℕ} (ha : a ≤ n) :
    vecRankWeight F (fun i₁ : Fin n ↦ if i₁.1 < a then α i₁ else 0) = a := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < a
  have hScard : S.card = a := by
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_).trans (Finset.card_range a)
    exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  have hcard := vecRankWeight_eq_card_basis_image α
    (fun i₁ : Fin n ↦ if i₁.1 < a then α i₁ else 0) S
    (fun i ↦ by
      by_cases hi : i.1 < a
      · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, by simp [hi]⟩
      · exact Or.inl (by simp [hi]))
    (fun j hj ↦ ⟨j, by simp [(Finset.mem_filter.mp hj).2]⟩)
  exact hcard.trans hScard

private lemma finsupp_sum_apply_comp {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom (M := M) a) f s

end Helpers

/-! ### Tensor-Rank Bounds on Higher-Order Weights (line 1669) -/

section TensorRankWeightBounds

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Subsection 6.3 (line 1669)**: $w_{\mathrm{fs}_{m+1}}(T) \le \mathrm{trank}_F(T)$. -/
theorem higherFibreWeight_le_arrayTensorRank {m n : ℕ} (T : ArrayM m n L) :
    higherFibreWeight F T ≤ arrayTensorRank F T := by
  classical
  obtain ⟨u, γ, hT⟩ :=
    (hasArrayTensorRankLe_iff F T _).mp (hasArrayTensorRankLe_arrayTensorRank (F := F) T)
  rw [higherFibreWeight_def]
  have hsub : higherEntrySpan F T ≤ Submodule.span F (Set.range γ) := by
    rw [higherEntrySpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hTi : T i = ∑ r : Fin (arrayTensorRank F T), (∏ j : Fin m, u r j (i j)) • γ r := by
      simpa using congr_fun hT i
    change T i ∈ Submodule.span F (Set.range γ)
    rw [hTi]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have _ : Module.Finite F (Submodule.span F (Set.range γ)) :=
    Module.Finite.span_of_finite F (Set.finite_range γ)
  calc Module.finrank F (higherEntrySpan F T)
      ≤ Module.finrank F (Submodule.span F (Set.range γ)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range γ).toFinset.card := finrank_span_le_card (Set.range γ)
    _ ≤ arrayTensorRank F T := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)

/-- **Subsection 6.3 (line 1669)**: $w_{\mathrm{ss}_j}(T) \le \mathrm{trank}_F(T)$ for all
$j \in \mathrm{Fin}\,m$. -/
theorem higherSliceWeight_le_arrayTensorRank {m n : ℕ} (j : Fin m) (T : ArrayM m n L) :
    higherSliceWeight j F T ≤ arrayTensorRank F T := by
  classical
  obtain ⟨u, γ, hT⟩ :=
    (hasArrayTensorRankLe_iff F T _).mp (hasArrayTensorRankLe_arrayTensorRank (F := F) T)
  let g : Fin (arrayTensorRank F T) → ArrayM (m - 1) n L := fun r p ↦
    (∏ a : Fin (m - 1), u r (skipCoord j a) (p a)) • γ r
  rw [higherSliceWeight_def]
  have hsub : higherSliceSpace j F T ≤ Submodule.span F (Set.range g) := by
    rw [higherSliceSpace_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hslice : higherSlice j T x = ∑ r : Fin (arrayTensorRank F T), u r j x • g r := by
      ext p
      rw [higherSlice_apply]
      have hTp : T (insertCoord j x p) =
          ∑ r : Fin (arrayTensorRank F T),
            (∏ k : Fin m, u r k (insertCoord j x p k)) • γ r := by
        simpa using congr_fun hT (insertCoord j x p)
      rw [hTp, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Pi.smul_apply, prod_insertCoord j x p (fun k a ↦ u r k a), smul_smul]
    change higherSlice j T x ∈ Submodule.span F (Set.range g)
    rw [hslice]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have _ : Module.Finite F (Submodule.span F (Set.range g)) :=
    Module.Finite.span_of_finite F (Set.finite_range g)
  calc Module.finrank F (higherSliceSpace j F T)
      ≤ Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range g).toFinset.card := finrank_span_le_card (Set.range g)
    _ ≤ arrayTensorRank F T := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)

/-- **Subsection 6.3 (line 1669)**: $w_{\Sigma\mathrm{ss}}(T) \le 2\,\mathrm{trank}_F(T)$. -/
theorem higherSumSliceWeight_le_two_mul_arrayTensorRank {m n : ℕ} [NeZero m]
    (T : ArrayM m n L) :
    higherSumSliceWeight F T ≤ 2 * arrayTensorRank F T := by
  rw [higherSumSliceWeight_def]
  have h1 := higherFibreWeight_le_arrayTensorRank (F := F) T
  have h2 := (higherMinSliceWeight_le (F := F) T 0).trans
    (higherSliceWeight_le_arrayTensorRank (F := F) 0 T)
  omega

end TensorRankWeightBounds

/-! ### Comparison Between Radical and Fibre-Wise Decoding (lines 1654–1667, Fig 3) -/

section HigherComparisonAndExamples

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Subsection 6.3 (lines 1654–1655)**: Any error $E \in L^{n^{\times m}}$ satisfying
Equation (23) ($w_{\Sigma\mathrm{ss}}(E) \le n - \mu - 1$) satisfies Equation (20) for at least
one coordinate $j \in \mathrm{Fin}\,m$. -/
theorem higherSumSliceWeight_imp_exists_fibreRank_le {m n μ : ℕ} [NeZero m]
    [FiniteDimensional F L] {E : ArrayM m n L}
    (hsum : higherSumSliceWeight F E ≤ n - μ - 1) :
    ∃ j : Fin m, ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre j E p) ≤ (n - μ - 1) / 2 := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_higherMinSliceWeight (F := F) E
  rw [higherSumSliceWeight_def] at hsum
  refine ⟨j₀, fun p ↦ ?_⟩
  rcases le_or_gt (higherFibreWeight F E) ((n - μ - 1) / 2) with hfw | hfw
  · exact (vecRankWeight_higherFibre_le_higherFibreWeight j₀ E p).trans hfw
  · have hsw : higherSliceWeight j₀ F E ≤ (n - μ - 1) / 2 := by omega
    exact (vecRankWeight_higherFibre_le_higherSliceWeight j₀ E p).trans hsw

/-- Boundary case of Subsection 6.3 (line 1655): for $\mu \in \{n - 2, n - 1\}$,
the fibre decoding radius $\lfloor (n - \mu - 1)/2 \rfloor$ is $0$, so any tensor satisfying
Equation (20) for some $j$ is $0$ and therefore also satisfies Equation (23). -/
theorem higherComparison_part1_counterexample {m n μ : ℕ} [NeZero m]
    (hμ : μ = n - 2 ∨ μ = n - 1) (E : ArrayM m n L)
    (h17 : ∃ j : Fin m, ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre j E p) ≤ (n - μ - 1) / 2) :
    higherSumSliceWeight F E ≤ n - μ - 1 := by
  have hrad : (n - μ - 1) / 2 = 0 := by rcases hμ with rfl | rfl <;> omega
  rcases h17 with ⟨j, hj⟩
  have hE0 : E = 0 := by
    ext i
    have hfib0 : higherFibre j E (deleteCoord j i) = 0 := by
      have hle := hj (deleteCoord j i)
      rw [hrad] at hle
      exact (vecRankWeight_eq_zero_iff (F := F) _).mp (Nat.eq_zero_of_le_zero hle)
    have hval := congr_fun hfib0 (i j)
    simpa [higherFibre_apply] using hval
  subst hE0
  simp

/-- Boundary case of Subsection 6.3 (line 1655): for $n \ge 3$ and $\mu = n - 3$, any tensor
satisfying Equation (23) ($w_{\Sigma\mathrm{ss}}(E) \le 2$) satisfies Equation (20) for EVERY
$j \in \mathrm{Fin}\,m$, not just one. -/
theorem higherComparison_part2_counterexample {m n : ℕ} [NeZero m] [FiniteDimensional F L]
    (hn : 3 ≤ n) (E : ArrayM m n L) (hsum : higherSumSliceWeight F E ≤ n - (n - 3) - 1) :
    ∀ j : Fin m, ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre j E p) ≤ (n - (n - 3) - 1) / 2 := by
  have harith : n - (n - 3) - 1 = 2 := by omega
  have hrad : (n - (n - 3) - 1) / 2 = 1 := by omega
  rw [harith, higherSumSliceWeight_def] at hsum
  rw [hrad]
  intro j p
  by_cases hE : E = 0
  · subst hE
    have h0 : higherFibre j (0 : ArrayM m n L) p = 0 := by ext x; simp [higherFibre_apply]
    rw [h0, vecRankWeight_zero]
    exact Nat.zero_le _
  · have hmin : 1 ≤ higherMinSliceWeight F E :=
      Nat.pos_of_ne_zero (mt (higherMinSliceWeight_eq_zero_iff E).mp hE)
    have hfw : higherFibreWeight F E ≤ 1 := by omega
    exact (vecRankWeight_higherFibre_le_higherFibreWeight j E p).trans hfw

/-! #### Example 6.7 and Figure 3 Error Tensors
($\widetilde{E_1}, \widetilde{E_2}, \widetilde{E_3}$) -/

/-- Great-diagonal tensor $\widetilde{E_1} = (\mathbf{1}_{\{i_1 = \cdots = i_m\}})$ from
Example 6.7 (line 1657) and Figure 3(a). -/
def tildeE1 (m n : ℕ) (L : Type*) [Zero L] [One L] : ArrayM m n L :=
  fun i ↦ if ∀ j k : Fin m, i j = i k then 1 else 0

@[simp] lemma tildeE1_apply (m n : ℕ) (L : Type*) [Zero L] [One L] (i : Fin m → Fin n) :
    tildeE1 m n L i = if ∀ j k : Fin m, i j = i k then 1 else 0 := by rfl

/-- **Example 6.7 ($\widetilde{E_1}$, lines 1655–1657)**: For $m \ge 2$ and $n \ge 1$,
$\widetilde{E_1}$ has $w_{\mathrm{fs}_{m+1}}(\widetilde{E_1}) = 1$,
$w_{\mathrm{ss}_j}(\widetilde{E_1}) = n$ for all $j$, $w_{\Sigma\mathrm{ss}}(\widetilde{E_1}) =
n + 1$, and all $j$-fibres of $F$-rank $\le 1$. In particular, for $\mu + 3 \le n$,
$\widetilde{E_1}$ satisfies Equation (20) for all $j$ while failing Equation (23). -/
theorem tildeE1_spec [FiniteDimensional F L] {m n μ : ℕ} (hm : 2 ≤ m) [NeZero n] :
    let E₁ := tildeE1 m n L
    higherFibreWeight F E₁ = 1 ∧
      (∀ j : Fin m, higherSliceWeight j F E₁ = n) ∧
      higherMinSliceWeight F E₁ = n ∧
      higherSumSliceWeight F E₁ = n + 1 ∧
      (∀ (j : Fin m) (p : Fin (m - 1) → Fin n), vecRankWeight F (higherFibre j E₁ p) ≤ 1) ∧
      (μ + 3 ≤ n →
        (∀ (j : Fin m) (p : Fin (m - 1) → Fin n),
          vecRankWeight F (higherFibre j E₁ p) ≤ (n - μ - 1) / 2) ∧
        n - μ - 1 < higherSumSliceWeight F E₁) := by
  classical
  have : NeZero m := ⟨by omega⟩
  intro E₁
  have hsp1 : higherEntrySpan F E₁ = Submodule.span F ({(1 : L)} : Set L) := by
    apply le_antisymm <;> rw [higherEntrySpan_def, Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      dsimp only [E₁]
      rw [tildeE1_apply]
      split_ifs
      · exact Submodule.subset_span rfl
      · exact Submodule.zero_mem _
    · rintro _ rfl
      refine Submodule.subset_span ⟨0, ?_⟩
      simp [E₁]
  have hfw : higherFibreWeight F E₁ = 1 := by
    rw [higherFibreWeight_def, hsp1, finrank_span_singleton one_ne_zero]
  have hsl : ∀ j : Fin m, higherSliceWeight j F E₁ = n := fun j ↦ by
    rw [higherSliceWeight_def, higherSliceSpace_def]
    have hli : LinearIndependent F (higherSlice j E₁) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc x
      let p₀ : Fin (m - 1) → Fin n := fun _ ↦ x
      have hcx := congr_fun hc p₀
      rw [Finset.sum_apply] at hcx
      have hm1 : 0 < m - 1 := by omega
      let a₀ : Fin (m - 1) := ⟨0, hm1⟩
      rw [Finset.sum_eq_single x] at hcx
      · have hdiag : ∀ j' k' : Fin m, insertCoord j x p₀ j' = insertCoord j x p₀ k' := by
          intro j' k'
          have hj' : insertCoord j x p₀ j' = x := by
            by_cases h1 : j' = j
            · subst h1; simp
            · obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne h1; simp [p₀]
          have hk' : insertCoord j x p₀ k' = x := by
            by_cases h1 : k' = j
            · subst h1; simp
            · obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne h1; simp [p₀]
          rw [hj', hk']
        simp only [Pi.smul_apply, higherSlice_apply, E₁, tildeE1_apply,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hdiag), Algebra.smul_def, mul_one,
          Pi.zero_apply] at hcx
        exact (algebraMap F L).injective (by simpa using hcx)
      · intro y _ hyx
        have hne : ¬ (∀ j' k' : Fin m, insertCoord j y p₀ j' = insertCoord j y p₀ k') := fun h ↦ by
          have heq := h j (skipCoord j a₀)
          rw [insertCoord_self, insertCoord_skipCoord] at heq
          exact hyx heq
        simp [E₁, higherSlice_apply, hne]
      · intro hnot; exact (hnot (Finset.mem_univ x)).elim
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin n)
  have hmin : higherMinSliceWeight F E₁ = n := by
    obtain ⟨j₀, hj₀⟩ := exists_eq_higherMinSliceWeight (F := F) E₁
    rw [← hj₀, hsl j₀]
  have hsum : higherSumSliceWeight F E₁ = n + 1 := by
    rw [higherSumSliceWeight_def, hfw, hmin]
    omega
  have hfib : ∀ (j : Fin m) (p : Fin (m - 1) → Fin n),
      vecRankWeight F (higherFibre j E₁ p) ≤ 1 := fun j p ↦
    (vecRankWeight_higherFibre_le_higherFibreWeight j E₁ p).trans_eq hfw
  refine ⟨hfw, hsl, hmin, hsum, hfib, fun hμ ↦ ⟨fun j p ↦ (hfib j p).trans (by omega), ?_⟩⟩
  rw [hsum]; omega

/-- Second counterexample tensor $\widetilde{E_2} = (\mathbf{1}_{\{i_1 < a\}} \alpha_{i_1})$
from Example 6.7 (line 1657) and Figure 3(b). -/
def tildeE2 (m n : ℕ) (α : Fin n → L) (a : ℕ) : ArrayM m n L :=
  fun i ↦ if h : 0 < m then if (i ⟨0, h⟩).1 < a then α (i ⟨0, h⟩) else 0 else 0

@[simp] lemma tildeE2_apply {m n : ℕ} [NeZero m] (α : Fin n → L) (a : ℕ) (i : Fin m → Fin n) :
    tildeE2 m n α a i = if (i 0).1 < a then α (i 0) else 0 := by
  dsimp only [tildeE2]
  have hm : 0 < m := NeZero.pos m
  rw [dite_eq_left hm]
  rfl

/-- **Example 6.7 ($\widetilde{E_2}$, line 1657)**: For $m \ge 2$ and $1 \le a \le n$,
$\widetilde{E_2}$ has $w_{\mathrm{fs}_{m+1}}(\widetilde{E_2}) = a$,
$w_{\mathrm{ss}_0}(\widetilde{E_2}) = a$, $w_{\mathrm{ss}_j}(\widetilde{E_2}) = 1$ for $j \ne 0$,
and $w_{\Sigma\mathrm{ss}}(\widetilde{E_2}) = a + 1$. When $a = n - \mu - 2$ and $\mu + 4 \le n$,
$\widetilde{E_2}$ satisfies Equation (23) and Equation (20) for all $j \ne 0$, while failing
Equation (20) for $j = 0$. -/
theorem tildeE2_spec {m n a : ℕ} (hm : 2 ≤ m) (ha1 : 1 ≤ a) (han : a ≤ n)
    (α : Module.Basis (Fin n) F L) :
    let E₂ := tildeE2 m n (α : Fin n → L) a
    higherFibreWeight F E₂ = a ∧
      higherSliceWeight ⟨0, by omega⟩ F E₂ = a ∧
      (∀ j : Fin m, j ≠ ⟨0, by omega⟩ → higherSliceWeight j F E₂ = 1) ∧
      higherMinSliceWeight F E₂ = 1 ∧
      higherSumSliceWeight F E₂ = a + 1 ∧
      (∀ p : Fin (m - 1) → Fin n,
        vecRankWeight F (higherFibre ⟨0, by omega⟩ E₂ p) = a) ∧
      (∀ (j : Fin m), j ≠ ⟨0, by omega⟩ → ∀ p : Fin (m - 1) → Fin n,
        vecRankWeight F (higherFibre j E₂ p) ≤ 1) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro E₂
  let c : Fin n → L := fun i₁ ↦ if i₁.1 < a then α i₁ else 0
  have hwc : vecRankWeight F c = a := vecRankWeight_prefix_basis α han
  have hfib0 : ∀ p : Fin (m - 1) → Fin n, higherFibre (0 : Fin m) E₂ p = c := fun p ↦ by
    ext x
    simp [E₂, c, higherFibre_apply]
  have hfib0_rk : ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre ⟨0, by omega⟩ E₂ p) = a := fun p ↦ by
    change vecRankWeight F (higherFibre (0 : Fin m) E₂ p) = a
    rw [hfib0 p, hwc]
  have hfw : higherFibreWeight F E₂ = a := by
    refine le_antisymm ?_ (hfib0_rk 0 ▸ vecRankWeight_higherFibre_le_higherFibreWeight 0 E₂ 0)
    have hsub : higherEntrySpan F E₂ ≤ Submodule.span F (Set.range c) := by
      rw [higherEntrySpan_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i 0, (tildeE2_apply (α : Fin n → L) a i).symm⟩
    rw [higherFibreWeight_def, ← hwc, vecRankWeight_def]
    exact Submodule.finrank_mono hsub
  have hsl0 : higherSliceWeight ⟨0, by omega⟩ F E₂ = a := by
    refine le_antisymm ?_ (hfib0_rk 0 ▸ vecRankWeight_higherFibre_le_higherSliceWeight 0 E₂ 0)
    rw [higherSliceWeight_def, higherSliceSpace_def]
    let f : Fin a → ArrayM (m - 1) n L := fun k ↦ higherSlice 0 E₂ ⟨k.1, lt_of_lt_of_le k.2 han⟩
    have hsub : Submodule.span F (Set.range (higherSlice 0 E₂)) ≤
        Submodule.span F (Set.range f) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      by_cases hx : x.1 < a
      · exact Submodule.subset_span ⟨⟨x.1, hx⟩, rfl⟩
      · have hz : higherSlice 0 E₂ x = 0 := by ext p; simp [E₂, higherSlice_apply, hx]
        change higherSlice 0 E₂ x ∈ Submodule.span F (Set.range f)
        rw [hz]; exact Submodule.zero_mem _
    have _ : Module.Finite F (Submodule.span F (Set.range f)) :=
      Module.Finite.span_of_finite F (Set.finite_range f)
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (Set.range f)).trans
      (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)))
  have hsl_ne0 : ∀ j : Fin m, j ≠ ⟨0, by omega⟩ → higherSliceWeight j F E₂ = 1 := fun j hj ↦ by
    let S₀ : ArrayM (m - 1) n L := fun p ↦
      if (p ⟨0, by omega⟩).1 < a then α (p ⟨0, by omega⟩) else 0
    have hslice_eq : ∀ x : Fin n, higherSlice j E₂ x = S₀ := fun x ↦ by
      ext p
      have hskip : skipCoord j ⟨0, by omega⟩ = (0 : Fin m) := by
        have hne : (⟨0, by omega⟩ : Fin (m - 1)).1 < j.1 := by
          dsimp; exact Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
        apply Fin.ext
        rw [skipCoord_lt hne]
        rfl
      have hcoord : insertCoord j x p 0 = p ⟨0, by omega⟩ := by
        rw [← hskip, insertCoord_skipCoord]
      simp [E₂, higherSlice_apply, hcoord, S₀]
    have hS0_ne : S₀ ≠ 0 := fun h0 ↦ by
      have hv : S₀ (fun _ ↦ (0 : Fin n)) = 0 := congr_fun h0 (fun _ ↦ 0)
      dsimp only [S₀] at hv
      rw [Fin.val_zero, ite_eq_left (by omega : 0 < a)] at hv
      exact α.ne_zero 0 hv
    have hsp : higherSliceSpace j F E₂ = Submodule.span F ({S₀} : Set (ArrayM (m - 1) n L)) := by
      apply le_antisymm <;> rw [higherSliceSpace_def, Submodule.span_le]
      · rintro _ ⟨x, rfl⟩; rw [hslice_eq x]; exact Submodule.subset_span rfl
      · rintro _ rfl; rw [← hslice_eq 0]; exact Submodule.subset_span ⟨0, rfl⟩
    rw [higherSliceWeight_def, hsp, finrank_span_singleton hS0_ne]
  have hmin : higherMinSliceWeight F E₂ = 1 := by
    refine le_antisymm ?_ ((le_higherMinSliceWeight_iff E₂ 1).mpr fun j ↦ ?_)
    · exact (higherMinSliceWeight_le E₂ ⟨1, by omega⟩).trans_eq
        (hsl_ne0 ⟨1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; simp at this))
    · by_cases hj : j = ⟨0, by omega⟩
      · rw [hj, hsl0]; exact ha1
      · rw [hsl_ne0 j hj]
  have hsum : higherSumSliceWeight F E₂ = a + 1 := by
    rw [higherSumSliceWeight_def, hfw, hmin]
  have hfib_ne0 : ∀ (j : Fin m), j ≠ ⟨0, by omega⟩ → ∀ p : Fin (m - 1) → Fin n,
      vecRankWeight F (higherFibre j E₂ p) ≤ 1 := fun j hj p ↦
    (vecRankWeight_higherFibre_le_higherSliceWeight j E₂ p).trans_eq (hsl_ne0 j hj)
  exact ⟨hfw, hsl0, hsl_ne0, hmin, hsum, hfib0_rk, hfib_ne0⟩

/-- Hook-shaped counterexample tensor $\widetilde{E_3}$ from Example 6.7 (lines 1658–1667) and
Figure 3(c) (0-indexed): $\widetilde{E_3}[i] = \alpha_0$ if $i_k = 0$ for all $k < m - 1$ and
$a > 0$; $\alpha_{i_t}$ if $t < m - 1$ is the unique coordinate $< m - 1$ with $1 \le i_t < a$; and
$0$ otherwise. -/
noncomputable def tildeE3 (m n : ℕ) [NeZero n] (α : Fin n → L) (a : ℕ) : ArrayM m n L := fun i ↦
  let _ := Classical.propDecidable
  if (∀ k : Fin m, k.1 < m - 1 → i k = 0) ∧ 0 < a then α 0
  else if h : ∃ t : Fin m, t.1 < m - 1 ∧ 1 ≤ (i t).1 ∧ (i t).1 < a ∧
      (∀ k : Fin m, k.1 < m - 1 → k ≠ t → i k = 0) then
    α (i h.choose)
  else 0

section TildeE3Lemmas

private lemma tildeE3_apply_zero {m n : ℕ} [NeZero n] (α : Fin n → L) (a : ℕ)
    {i : Fin m → Fin n} (h0 : ∀ k : Fin m, k.1 < m - 1 → i k = 0) (ha : 0 < a) :
    tildeE3 m n α a i = α 0 := by
  classical
  dsimp only [tildeE3]
  rw [ite_eq_left ⟨h0, ha⟩]

private lemma tildeE3_apply_unique {m n : ℕ} [NeZero n] (α : Fin n → L) (a : ℕ)
    {i : Fin m → Fin n} {t : Fin m} (ht : t.1 < m - 1) (h1 : 1 ≤ (i t).1) (ha : (i t).1 < a)
    (hrest : ∀ k : Fin m, k.1 < m - 1 → k ≠ t → i k = 0) :
    tildeE3 m n α a i = α (i t) := by
  classical
  dsimp only [tildeE3]
  have hnot0 : ¬ ((∀ k : Fin m, k.1 < m - 1 → i k = 0) ∧ 0 < a) := by
    intro ⟨h0, _⟩
    have ht0 : (i t).1 = 0 := by rw [h0 t ht, Fin.val_zero]
    omega
  have hex : ∃ t' : Fin m, t'.1 < m - 1 ∧ 1 ≤ (i t').1 ∧ (i t').1 < a ∧
      (∀ k : Fin m, k.1 < m - 1 → k ≠ t' → i k = 0) :=
    ⟨t, ht, h1, ha, hrest⟩
  rw [ite_eq_right hnot0, dite_eq_left hex]
  have hchoose : hex.choose = t := by
    by_contra hne
    have ht0 : (i t).1 = 0 := by rw [hex.choose_spec.2.2.2 t ht (Ne.symm hne), Fin.val_zero]
    omega
  rw [hchoose]

private lemma tildeE3_apply_eq_zero {m n : ℕ} [NeZero n] (α : Fin n → L) (a : ℕ)
    {i : Fin m → Fin n}
    (hnot0 : ¬ ((∀ k : Fin m, k.1 < m - 1 → i k = 0) ∧ 0 < a))
    (hnotex : ¬ ∃ t : Fin m, t.1 < m - 1 ∧ 1 ≤ (i t).1 ∧ (i t).1 < a ∧
      (∀ k : Fin m, k.1 < m - 1 → k ≠ t → i k = 0)) :
    tildeE3 m n α a i = 0 := by
  classical
  dsimp only [tildeE3]
  rw [ite_eq_right hnot0, dite_eq_right hnotex]

private lemma tildeE3_eq_zero_or_alpha_lt {m n : ℕ} [NeZero n] (α : Fin n → L) (a : ℕ)
    (i : Fin m → Fin n) :
    tildeE3 m n α a i = 0 ∨ ∃ r : Fin n, r.1 < a ∧ tildeE3 m n α a i = α r := by
  classical
  dsimp only [tildeE3]
  by_cases h0 : (∀ k : Fin m, k.1 < m - 1 → i k = 0) ∧ 0 < a
  · rw [ite_eq_left h0]
    exact Or.inr ⟨0, h0.2, rfl⟩
  · rw [ite_eq_right h0]
    by_cases hex : ∃ t : Fin m, t.1 < m - 1 ∧ 1 ≤ (i t).1 ∧ (i t).1 < a ∧
        (∀ k : Fin m, k.1 < m - 1 → k ≠ t → i k = 0)
    · rw [dite_eq_left hex]
      exact Or.inr ⟨i hex.choose, hex.choose_spec.2.2.1, rfl⟩
    · rw [dite_eq_right hex]
      exact Or.inl rfl

private lemma tildeE3_higherFibre_zero {m n : ℕ} [NeZero n] (α : Fin n → L)
    (a : ℕ) {j : Fin m} (hj : j.1 < m - 1) :
    higherFibre j (tildeE3 m n α a) 0 = fun x : Fin n ↦ if x.1 < a then α x else 0 := by
  ext x
  rw [higherFibre_apply]
  by_cases hx : x.1 < a
  · rw [ite_eq_left hx]
    by_cases hx0 : x = 0
    · rw [hx0]
      refine tildeE3_apply_zero α a (fun k _ ↦ ?_) (by rw [hx0, Fin.val_zero] at hx; exact hx)
      by_cases hkj : k = j
      · rw [hkj, insertCoord_self]
      · obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne hkj
        simp
    · have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
      have hval : tildeE3 m n α a (insertCoord j x 0) = α (insertCoord j x 0 j) := by
        refine tildeE3_apply_unique α a hj (by simp [hx1]) (by simp [hx]) fun k _ hkj ↦ ?_
        obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne hkj
        simp
      simpa using hval
  · rw [ite_eq_right hx]
    refine tildeE3_apply_eq_zero α a ?_ ?_
    · intro ⟨h0, ha⟩
      have hxj := h0 j hj
      rw [insertCoord_self] at hxj
      have hx0 : x.1 = 0 := by rw [hxj, Fin.val_zero]
      omega
    · rintro ⟨t, ht, h1, hta, hrest⟩
      by_cases htj : t = j
      · subst htj
        rw [insertCoord_self] at hta
        omega
      · obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne htj
        simp only [insertCoord_skipCoord, Pi.zero_apply, Fin.val_zero] at h1
        omega

private lemma tildeE3_higherSlice_eq_zero_of_ge {m n : ℕ} [NeZero n] (α : Fin n → L)
    (a : ℕ) {j : Fin m} (hj : j.1 < m - 1) {x : Fin n} (hx : a ≤ x.1) :
    higherSlice j (tildeE3 m n α a) x = 0 := by
  ext p
  rw [higherSlice_apply, Pi.zero_apply]
  refine tildeE3_apply_eq_zero α a ?_ ?_
  · intro ⟨h0, ha⟩
    have hxj := h0 j hj
    rw [insertCoord_self] at hxj
    have hx0 : x.1 = 0 := by rw [hxj, Fin.val_zero]
    omega
  · rintro ⟨t, ht, h1, hta, hrest⟩
    by_cases htj : t = j
    · subst htj
      rw [insertCoord_self] at hta
      omega
    · have hxj := hrest j hj (Ne.symm htj)
      rw [insertCoord_self] at hxj
      have hx0 : x.1 = 0 := by rw [hxj, Fin.val_zero]
      have hta' : 1 ≤ a := by omega
      omega

private lemma tildeE3_independent_last {m n : ℕ} [NeZero n] (hm : 1 ≤ m) (α : Fin n → L) (a : ℕ)
    (x₁ x₂ : Fin n) (p : Fin (m - 1) → Fin n) :
    tildeE3 m n α a (insertCoord ⟨m - 1, by omega⟩ x₁ p) =
      tildeE3 m n α a (insertCoord ⟨m - 1, by omega⟩ x₂ p) := by
  have heq : ∀ k : Fin m, k.1 < m - 1 →
      insertCoord ⟨m - 1, by omega⟩ x₁ p k = insertCoord ⟨m - 1, by omega⟩ x₂ p k := fun k hk ↦ by
    have hne : k ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨b, hb⟩ := exists_skipCoord_of_ne hne
    rw [← hb]
    simp
  classical
  dsimp only [tildeE3]
  have h1 : ((∀ k : Fin m, k.1 < m - 1 → insertCoord ⟨m - 1, by omega⟩ x₁ p k = 0) ∧ 0 < a) ↔
      ((∀ k : Fin m, k.1 < m - 1 → insertCoord ⟨m - 1, by omega⟩ x₂ p k = 0) ∧ 0 < a) := by
    constructor <;> rintro ⟨h, ha⟩ <;> refine ⟨fun k hk ↦ ?_, ha⟩
    · rw [← heq k hk]; exact h k hk
    · rw [heq k hk]; exact h k hk
  by_cases hc1 : (∀ k : Fin m, k.1 < m - 1 → insertCoord ⟨m - 1, by omega⟩ x₁ p k = 0) ∧ 0 < a
  · rw [ite_eq_left hc1, ite_eq_left (h1.mp hc1)]
  · rw [ite_eq_right hc1, ite_eq_right (mt h1.mpr hc1)]
    have h2 : (∃ t : Fin m, t.1 < m - 1 ∧
        1 ≤ (insertCoord ⟨m - 1, by omega⟩ x₁ p t).1 ∧
        (insertCoord ⟨m - 1, by omega⟩ x₁ p t).1 < a ∧
        (∀ k : Fin m, k.1 < m - 1 → k ≠ t → insertCoord ⟨m - 1, by omega⟩ x₁ p k = 0)) ↔
        (∃ t : Fin m, t.1 < m - 1 ∧
        1 ≤ (insertCoord ⟨m - 1, by omega⟩ x₂ p t).1 ∧
        (insertCoord ⟨m - 1, by omega⟩ x₂ p t).1 < a ∧
        (∀ k : Fin m, k.1 < m - 1 → k ≠ t → insertCoord ⟨m - 1, by omega⟩ x₂ p k = 0)) := by
      constructor <;> rintro ⟨t, ht, h1', ha', hrest⟩ <;> refine ⟨t, ht, ?_, ?_, fun k hk hkt ↦ ?_⟩
      · rwa [← heq t ht]
      · rwa [← heq t ht]
      · rw [← heq k hk]; exact hrest k hk hkt
      · rwa [heq t ht]
      · rwa [heq t ht]
      · rw [heq k hk]; exact hrest k hk hkt
    by_cases hc2 : ∃ t : Fin m, t.1 < m - 1 ∧
        1 ≤ (insertCoord ⟨m - 1, by omega⟩ x₁ p t).1 ∧
        (insertCoord ⟨m - 1, by omega⟩ x₁ p t).1 < a ∧
        (∀ k : Fin m, k.1 < m - 1 → k ≠ t → insertCoord ⟨m - 1, by omega⟩ x₁ p k = 0)
    · have hc2' := h2.mp hc2
      rw [dite_eq_left hc2, dite_eq_left hc2']
      have hch : hc2.choose = hc2'.choose := by
        by_contra hne
        have h1' := hc2'.choose_spec.2.2.2 hc2.choose hc2.choose_spec.1 hne
        rw [← heq hc2.choose hc2.choose_spec.1] at h1'
        have hpos := hc2.choose_spec.2.1
        rw [h1', Fin.val_zero] at hpos
        omega
      rw [hch, heq hc2'.choose hc2'.choose_spec.1]
    · rw [dite_eq_right hc2, dite_eq_right (mt h2.mpr hc2)]

end TildeE3Lemmas

/-- **Example 6.7 ($\widetilde{E_3}$, lines 1658–1667)**: For $m \ge 3$ and $1 \le a \le n$,
$\widetilde{E_3}$ satisfies:
- $w_{\mathrm{fs}_{m+1}}(\widetilde{E_3}) = a$;
- $w_{\mathrm{ss}_{m-1}}(\widetilde{E_3}) = 1$ and $w_{\mathrm{ss}_j}(\widetilde{E_3}) = a$ for
  every $j < m - 1$;
- $w_{\Sigma\mathrm{ss}}(\widetilde{E_3}) = a + 1$;
- $\max_p \mathrm{rank}_F(\widetilde{E_3}[\dots, :, \dots]) = 1$ for $j = m - 1$ and $= a$ for
  every $j < m - 1$.
In particular, when $a = n - \mu - 2$ and $\mu + 4 \le n$, $\widetilde{E_3}$ satisfies
Equation (23) ($w_{\Sigma\mathrm{ss}} = n - \mu - 1$) and satisfies Equation (20) for the unique
coordinate $j = m - 1$, while failing Equation (20) for every $j < m - 1$. -/
theorem tildeE3_spec {m n a : ℕ} [NeZero n] (hm : 3 ≤ m) (ha1 : 1 ≤ a) (han : a ≤ n)
    (α : Module.Basis (Fin n) F L) :
    let E₃ := tildeE3 m n (α : Fin n → L) a
    let jLast : Fin m := ⟨m - 1, by omega⟩
    higherFibreWeight F E₃ = a ∧
      higherSliceWeight jLast F E₃ = 1 ∧
      (∀ j : Fin m, j.1 < m - 1 → higherSliceWeight j F E₃ = a) ∧
      higherMinSliceWeight F E₃ = 1 ∧
      higherSumSliceWeight F E₃ = a + 1 ∧
      Finset.univ.sup (fun p : Fin (m - 1) → Fin n ↦
        vecRankWeight F (higherFibre jLast E₃ p)) = 1 ∧
      (∀ j : Fin m, j.1 < m - 1 →
        Finset.univ.sup (fun p : Fin (m - 1) → Fin n ↦
          vecRankWeight F (higherFibre j E₃ p)) = a) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : FiniteDimensional F L := Module.Finite.of_basis α
  intro E₃ jLast
  have hfib0_rk : vecRankWeight F (higherFibre ⟨0, by omega⟩ E₃ 0) = a := by
    rw [tildeE3_higherFibre_zero α a (by dsimp; omega)]
    exact vecRankWeight_prefix_basis α han
  have hfw : higherFibreWeight F E₃ = a := by
    refine le_antisymm ?_ (hfib0_rk ▸ vecRankWeight_higherFibre_le_higherFibreWeight 0 E₃ 0)
    let c : Fin n → L := fun i₁ ↦ if i₁.1 < a then α i₁ else 0
    have hwc : vecRankWeight F c = a := vecRankWeight_prefix_basis α han
    have hsub : higherEntrySpan F E₃ ≤ Submodule.span F (Set.range c) := by
      rw [higherEntrySpan_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases tildeE3_eq_zero_or_alpha_lt (α : Fin n → L) a i with h0 | ⟨r, hra, hr⟩
      · rw [show E₃ i = 0 from h0]
        exact Submodule.zero_mem _
      · rw [show E₃ i = α r from hr]
        exact Submodule.subset_span ⟨r, by simp [c, hra]⟩
    rw [higherFibreWeight_def, ← hwc, vecRankWeight_def]
    exact Submodule.finrank_mono hsub
  have hsl_last : higherSliceWeight jLast F E₃ = 1 := by
    let S₀ : ArrayM (m - 1) n L := higherSlice jLast E₃ 0
    have hslice_eq : ∀ x : Fin n, higherSlice jLast E₃ x = S₀ := fun x ↦ by
      ext p
      dsimp only [S₀]
      rw [higherSlice_apply, higherSlice_apply]
      exact tildeE3_independent_last (by omega) (α : Fin n → L) a x 0 p
    have hS0_ne : S₀ ≠ 0 := fun h0 ↦ by
      have hv : S₀ 0 = 0 := congr_fun h0 0
      have h0val : S₀ 0 = α 0 := by
        simp only [S₀, higherSlice_apply, E₃]
        refine tildeE3_apply_zero α a (fun k hk ↦ ?_) ha1
        have hne : k ≠ jLast := fun h ↦ by
          have := congrArg Fin.val h; dsimp [jLast] at this; omega
        obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne hne
        simp
      rw [h0val] at hv
      exact α.ne_zero 0 hv
    have hsp : higherSliceSpace jLast F E₃ =
        Submodule.span F ({S₀} : Set (ArrayM (m - 1) n L)) := by
      apply le_antisymm <;> rw [higherSliceSpace_def, Submodule.span_le]
      · rintro _ ⟨x, rfl⟩; rw [hslice_eq x]; exact Submodule.subset_span rfl
      · rintro _ rfl; exact Submodule.subset_span ⟨0, rfl⟩
    rw [higherSliceWeight_def, hsp, finrank_span_singleton hS0_ne]
  have hsl_lt : ∀ j : Fin m, j.1 < m - 1 → higherSliceWeight j F E₃ = a := fun j hj ↦ by
    refine le_antisymm ?_ ?_
    · rw [higherSliceWeight_def, higherSliceSpace_def]
      let f : Fin a → ArrayM (m - 1) n L := fun k ↦ higherSlice j E₃ ⟨k.1, lt_of_lt_of_le k.2 han⟩
      have hsub : Submodule.span F (Set.range (higherSlice j E₃)) ≤
          Submodule.span F (Set.range f) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        by_cases hx : x.1 < a
        · exact Submodule.subset_span ⟨⟨x.1, hx⟩, rfl⟩
        · have hz := tildeE3_higherSlice_eq_zero_of_ge (α : Fin n → L) a hj (Nat.le_of_not_lt hx)
          change higherSlice j E₃ x ∈ Submodule.span F (Set.range f)
          rw [hz]; exact Submodule.zero_mem _
      have _ : Module.Finite F (Submodule.span F (Set.range f)) :=
        Module.Finite.span_of_finite F (Set.finite_range f)
      exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (Set.range f)).trans
        (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)))
    · have hfib : vecRankWeight F (higherFibre j E₃ 0) = a := by
        rw [tildeE3_higherFibre_zero α a hj]
        exact vecRankWeight_prefix_basis α han
      exact hfib ▸ vecRankWeight_higherFibre_le_higherSliceWeight j E₃ 0
  have hmin : higherMinSliceWeight F E₃ = 1 := by
    refine le_antisymm ((higherMinSliceWeight_le E₃ jLast).trans_eq hsl_last)
      ((le_higherMinSliceWeight_iff E₃ 1).mpr fun j ↦ ?_)
    by_cases hj : j.1 < m - 1
    · rw [hsl_lt j hj]; exact ha1
    · have hj_eq : j = jLast := Fin.ext (by have := j.isLt; dsimp [jLast]; omega)
      rw [hj_eq, hsl_last]
  have hsum : higherSumSliceWeight F E₃ = a + 1 := by
    rw [higherSumSliceWeight_def, hfw, hmin]
  have hfib_last : Finset.univ.sup (fun p : Fin (m - 1) → Fin n ↦
      vecRankWeight F (higherFibre jLast E₃ p)) = 1 := by
    refine le_antisymm
      (Finset.sup_le fun p _ ↦
        (vecRankWeight_higherFibre_le_higherSliceWeight jLast E₃ p).trans_eq hsl_last) ?_
    have h0 := Finset.le_sup (f := fun p : Fin (m - 1) → Fin n ↦
      vecRankWeight F (higherFibre jLast E₃ p)) (Finset.mem_univ (0 : Fin (m - 1) → Fin n))
    have hconst : higherFibre jLast E₃ 0 = fun _ : Fin n ↦ α 0 := by
      ext x
      rw [higherFibre_apply]
      refine tildeE3_apply_zero α a (fun k hk ↦ ?_) ha1
      have hne : k ≠ jLast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jLast] at this; omega
      obtain ⟨b, rfl⟩ := exists_skipCoord_of_ne hne
      simp
    have hrk : vecRankWeight F (fun _ : Fin n ↦ α 0) = 1 := by
      have hsp : Submodule.span F (Set.range fun _ : Fin n ↦ α 0) =
          Submodule.span F ({α 0} : Set L) := by
        apply le_antisymm <;> rw [Submodule.span_le]
        · rintro _ ⟨_, rfl⟩; exact Submodule.subset_span rfl
        · rintro _ rfl; exact Submodule.subset_span ⟨0, rfl⟩
      rw [vecRankWeight_def, hsp, finrank_span_singleton (α.ne_zero 0)]
    rw [hconst, hrk] at h0
    exact h0
  have hfib_lt : ∀ j : Fin m, j.1 < m - 1 →
      Finset.univ.sup (fun p : Fin (m - 1) → Fin n ↦
        vecRankWeight F (higherFibre j E₃ p)) = a := fun j hj ↦ by
    refine le_antisymm
      (Finset.sup_le fun p _ ↦
        (vecRankWeight_higherFibre_le_higherSliceWeight j E₃ p).trans_eq (hsl_lt j hj)) ?_
    have h0 := Finset.le_sup (f := fun p : Fin (m - 1) → Fin n ↦
      vecRankWeight F (higherFibre j E₃ p)) (Finset.mem_univ (0 : Fin (m - 1) → Fin n))
    have hrk : vecRankWeight F (higherFibre j E₃ 0) = a := by
      rw [tildeE3_higherFibre_zero α a hj]
      exact vecRankWeight_prefix_basis α han
    exact hrk ▸ h0
  exact ⟨hfw, hsl_last, hsl_lt, hmin, hsum, hfib_last, hfib_lt⟩

/-- **Example 6.7 ($\widetilde{E_3}$ decoder separation, lines 1655–1667)**: When $m \ge 3$ and
$\mu + 4 \le n$, taking $a = n - \mu - 2$ gives $\widetilde{E_3}$ satisfying Equation (23) and
Equation (20) at the unique coordinate $j = m - 1$, while failing Equation (20) for all
$j < m - 1$. -/
theorem tildeE3_unique_eq17_witness {m n μ : ℕ} [NeZero n] (hm : 3 ≤ m) (hμ : μ + 4 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    let E₃ := tildeE3 m n (α : Fin n → L) (n - μ - 2)
    higherSumSliceWeight F E₃ = n - μ - 1 ∧
      (∀ p : Fin (m - 1) → Fin n,
        vecRankWeight F (higherFibre ⟨m - 1, by omega⟩ E₃ p) ≤ (n - μ - 1) / 2) ∧
      (∀ j : Fin m, j.1 < m - 1 →
        (n - μ - 1) / 2 < Finset.univ.sup (fun p : Fin (m - 1) → Fin n ↦
          vecRankWeight F (higherFibre j E₃ p))) := by
  have ha1 : 1 ≤ n - μ - 2 := by omega
  have han : n - μ - 2 ≤ n := by omega
  obtain ⟨_, _, _, _, hsum, hlast, hlt⟩ := tildeE3_spec (F := F) hm ha1 han α
  intro E₃
  refine ⟨by rw [hsum]; omega, fun p ↦ ?_, fun j hj ↦ ?_⟩
  · have hle := Finset.le_sup (f := fun q : Fin (m - 1) → Fin n ↦
      vecRankWeight F (higherFibre ⟨m - 1, by omega⟩ E₃ q)) (Finset.mem_univ p)
    rw [hlast] at hle
    omega
  · rw [hlt j hj]
    omega

/-! #### Figure 3 ($m = 3$) Slice Realizations (lines 1754–1882) -/

/-- **Figure 3(a) (`\label{fig:ParticularErrors}`, lines 1756–1796)**: For $m = 3$, every
$3$-slice $x \in \mathrm{Fin}\,n$ of $\widetilde{E_1}$ is the matrix with entry $1$ at $(x, x)$
and $0$ elsewhere. -/
theorem tildeE1_m3_slice {n : ℕ} (x : Fin n) (p : Fin 2 → Fin n) :
    higherSlice (2 : Fin 3) (tildeE1 3 n L) x p =
      if p 0 = x ∧ p 1 = x then 1 else 0 := by
  rw [higherSlice_apply, tildeE1_apply]
  have hiff : (∀ j k : Fin 3, insertCoord (2 : Fin 3) x p j =
      insertCoord (2 : Fin 3) x p k) ↔ (p 0 = x ∧ p 1 = x) := by
    constructor
    · intro h
      have h0 := h 0 2
      have h1 := h 1 2
      have hs0 : skipCoord (2 : Fin 3) 0 = 0 := skipCoord_lt (by decide)
      have hs1 : skipCoord (2 : Fin 3) 1 = 1 := skipCoord_lt (by decide)
      rw [← hs0, insertCoord_skipCoord, insertCoord_self] at h0
      rw [← hs1, insertCoord_skipCoord, insertCoord_self] at h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ j k
      have hs0 : skipCoord (2 : Fin 3) 0 = 0 := skipCoord_lt (by decide)
      have hs1 : skipCoord (2 : Fin 3) 1 = 1 := skipCoord_lt (by decide)
      have hval : ∀ z : Fin 3, insertCoord (2 : Fin 3) x p z = x := fun z ↦ by
        fin_cases z
        · change insertCoord (2 : Fin 3) x p 0 = x
          rw [← hs0, insertCoord_skipCoord]; exact h0
        · change insertCoord (2 : Fin 3) x p 1 = x
          rw [← hs1, insertCoord_skipCoord]; exact h1
        · exact insertCoord_self (2 : Fin 3) x p
      rw [hval j, hval k]
  by_cases hp : p 0 = x ∧ p 1 = x
  · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]

/-- **Figure 3(b) (`\label{fig:ParticularErrors}`, lines 1797–1836)**: For $m = 3$, every
$3$-slice $x \in \mathrm{Fin}\,n$ of $\widetilde{E_2}$ is the matrix with entry $\alpha_{p_0}$
when $p_0 < a$ and $0$ otherwise. -/
theorem tildeE2_m3_slice {n : ℕ} (α : Fin n → L) (a : ℕ) (x : Fin n) (p : Fin 2 → Fin n) :
    higherSlice (2 : Fin 3) (tildeE2 3 n α a) x p =
      if (p 0).1 < a then α (p 0) else 0 := by
  have hs0 : skipCoord (2 : Fin 3) 0 = 0 := skipCoord_lt (by decide)
  rw [higherSlice_apply, tildeE2_apply, ← hs0, insertCoord_skipCoord]

/-- **Figure 3(c) (`\label{fig:ParticularErrors}`, lines 1837–1879)**: For $m = 3$, every
$3$-slice $x \in \mathrm{Fin}\,n$ of $\widetilde{E_3}$ has the hook matrix entries: $\alpha_{p_0}$
for $p_0 < a, p_1 = 0$; $\alpha_{p_1}$ for $p_0 = 0, 1 \le p_1 < a$; and $0$ otherwise. -/
theorem tildeE3_m3_slice {n : ℕ} [NeZero n] (α : Fin n → L) (a : ℕ)
    (x : Fin n) (p : Fin 2 → Fin n) :
    higherSlice (2 : Fin 3) (tildeE3 3 n α a) x p =
      if (p 0).1 < a ∧ p 1 = 0 then α (p 0)
      else if p 0 = 0 ∧ 1 ≤ (p 1).1 ∧ (p 1).1 < a then α (p 1)
      else 0 := by
  have hs0 : skipCoord (2 : Fin 3) 0 = 0 := skipCoord_lt (by decide)
  have hs1 : skipCoord (2 : Fin 3) 1 = 1 := skipCoord_lt (by decide)
  let i : Fin 3 → Fin n := insertCoord (2 : Fin 3) x p
  have h0 : i 0 = p 0 := by
    dsimp only [i]; rw [← hs0, insertCoord_skipCoord]
  have h1 : i 1 = p 1 := by
    dsimp only [i]; rw [← hs1, insertCoord_skipCoord]
  rw [higherSlice_apply]
  change tildeE3 3 n α a i = _
  by_cases hc1 : (p 0).1 < a ∧ p 1 = 0
  · rw [ite_eq_left hc1]
    by_cases hp0 : p 0 = 0
    · rw [tildeE3_apply_zero α a]
      · simp [hp0]
      · intro k hk
        fin_cases k
        · exact h0.trans hp0
        · exact h1.trans hc1.2
        · simp at hk
      · rw [hp0, Fin.val_zero] at hc1; exact hc1.1
    · have hp0_pos : 1 ≤ (p 0).1 := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
      have hval := tildeE3_apply_unique (i := i) α a (t := (0 : Fin 3)) (by decide)
        (by rw [h0]; exact hp0_pos) (by rw [h0]; exact hc1.1) fun k hk hne ↦ by
          fin_cases k
          · exact absurd rfl hne
          · exact h1.trans hc1.2
          · simp at hk
      rwa [h0] at hval
  · rw [ite_eq_right hc1]
    by_cases hc2 : p 0 = 0 ∧ 1 ≤ (p 1).1 ∧ (p 1).1 < a
    · rw [ite_eq_left hc2]
      have hval := tildeE3_apply_unique (i := i) α a (t := (1 : Fin 3)) (by decide)
        (by rw [h1]; exact hc2.2.1) (by rw [h1]; exact hc2.2.2) fun k hk hne ↦ by
          fin_cases k
          · exact h0.trans hc2.1
          · exact absurd rfl hne
          · simp at hk
      rwa [h1] at hval
    · rw [ite_eq_right hc2]
      refine tildeE3_apply_eq_zero α a ?_ ?_
      · intro ⟨hz, ha⟩
        apply hc1
        have hp00 : p 0 = 0 := h0.symm.trans (hz 0 (by decide))
        have hp10 : p 1 = 0 := h1.symm.trans (hz 1 (by decide))
        exact ⟨by simp [hp00, ha], hp10⟩
      · rintro ⟨t, ht, hge1, hlta, hrest⟩
        fin_cases t
        · apply hc1
          have hp10 : p 1 = 0 := h1.symm.trans (hrest 1 (by decide) (by decide))
          change 1 ≤ (i 0).1 at hge1
          change (i 0).1 < a at hlta
          rw [h0] at hlta
          exact ⟨hlta, hp10⟩
        · apply hc2
          have hp00 : p 0 = 0 := h0.symm.trans (hrest 0 (by decide) (by decide))
          change 1 ≤ (i 1).1 at hge1
          change (i 1).1 < a at hlta
          rw [h1] at hge1 hlta
          exact ⟨hp00, hge1, hlta⟩
        · simp at ht

end HigherComparisonAndExamples

/-! ### Dimension, Minimum Tensor-Rank Distance, and Corollary 6.8 (lines 1671–1673) -/

section Corollary6_7

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- **Corollary 6.8 (dimension, line 1672)**: Over $F = \mathbb{F}_q$,
$\dim_F \mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^m) = n(\mu + 1)^m$. -/
theorem finrank_F_evalMultiRothCode_box {m n μ : ℕ} [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) :
    Module.finrank F
        ((evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ))).restrictScalars F) =
      n * (μ + 1) ^ m := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let Cbox := evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ))
  let e : Cbox.restrictScalars F ≃ₗ[F] Cbox :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmul := Module.finrank_mul_finrank F L Cbox
  have hFL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  have hL : Module.finrank L Cbox = (μ + 1) ^ m := by
    rw [finrank_evalMultiRothCode, card_boxSupport (fun _ ↦ hμ)]
    simp
  rw [e.finrank_eq, ← hmul, hFL, hL]

/-- **Corollary 6.8 (associated tensor code dimension, line 1672)**: The associated
$(m+1)$-tensor code $\mathfrak{s}_\alpha^{-1}(\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^m))
\le (F^n)^{\otimes (m+1)}$ has $F$-dimension $n(\mu + 1)^m$. -/
theorem finrank_F_associatedHigherTensorCode_box {m n μ : ℕ} [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) :
    Module.finrank F
        (((evalMultiRothCode α (boxSupport (n := n)
          (fun _ : Fin m ↦ μ))).restrictScalars F).comap
          (tensorHigherToArrayEquiv α).toLinearMap) =
      n * (μ + 1) ^ m := by
  let Csub : Submodule F (ArrayM m n L) :=
    (evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ))).restrictScalars F
  have hmap : (Csub.comap (tensorHigherToArrayEquiv α).toLinearMap).map
        (tensorHigherToArrayEquiv α).toLinearMap = Csub :=
    Submodule.map_comap_eq_of_surjective (tensorHigherToArrayEquiv α).surjective Csub
  have hfin := ((tensorHigherToArrayEquiv α).submoduleMap
    (Csub.comap (tensorHigherToArrayEquiv α).toLinearMap)).finrank_eq
  rw [hmap] at hfin
  rw [hfin]
  exact finrank_F_evalMultiRothCode_box hμ α

private lemma omitCoordSupport_boxSupport_const {m n μ : ℕ} [NeZero n] :
    omitCoordSupport (0 : Fin (m + 2)) (boxSupport (n := n) (fun _ : Fin (m + 2) ↦ μ)) =
      boxSupport (n := n) (fun _ : Fin (m + 1) ↦ μ) := by
  ext p
  simp only [mem_omitCoordSupport, mem_boxSupport]
  constructor
  · rintro ⟨s, hs, rfl⟩ a
    rw [deleteCoord_apply]
    exact hs (skipCoord 0 a)
  · intro hp
    refine ⟨insertCoord 0 (0 : Fin n) p, fun k ↦ ?_, by simp⟩
    by_cases hk : k = 0
    · subst hk; simp
    · obtain ⟨a, rfl⟩ := exists_skipCoord_of_ne hk
      simpa using hp a

private lemma le_minHigherTensorRankDist_evalMultiRothCode_box_succ {k n μ : ℕ} [NeZero n]
    (hμ : μ < n) (α : Module.Basis (Fin n) F L) :
    n - μ ≤ minHigherTensorRankDist F
      (evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin (k + 1) ↦ μ))) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  induction k with
  | zero =>
    have hS : (boxSupport (n := n) (fun _ : Fin 1 ↦ μ)).Nonempty :=
      ⟨0, (mem_boxSupport _ _).mpr fun _ ↦ Nat.zero_le _⟩
    rw [le_minHigherTensorRankDist_iff _ (exists_ne_zero_mem_evalMultiRothCode α hS)]
    intro C hC hCne
    rw [arrayTensorRank_eq_vecRankWeight]
    let c : Fin n → L := fun x ↦ C (fun _ ↦ x)
    have hc_mem : c ∈ gabidulinCode F (μ + 1) α := by
      have hfib := higherFibre_mem_gabidulinCode_of_mem_evalMultiRothCode α (0 : Fin 1)
        (boxSupport (n := n) (fun _ : Fin 1 ↦ μ)) hC Fin.elim0
      have hproj : higherMaxProj (0 : Fin 1) (boxSupport (n := n) (fun _ : Fin 1 ↦ μ)) = μ :=
        higherMaxProj_boxSupport (fun _ ↦ hμ) 0
      rw [hproj] at hfib
      have heq : c = higherFibre (0 : Fin 1) C Fin.elim0 := by
        ext x
        rw [higherFibre_apply]
        have hi : (fun _ : Fin 1 ↦ x) = insertCoord (0 : Fin 1) x Fin.elim0 :=
          funext fun j ↦ by rw [Fin.fin_one_eq_zero j, insertCoord_self]
        rw [← hi]
      rwa [heq]
    have hc_ne : c ≠ 0 := fun h0 ↦ hCne <| funext fun i ↦ by
      have hi : i = (fun _ ↦ i 0) := funext fun j ↦ by rw [Fin.fin_one_eq_zero j]
      rw [hi]
      exact congr_fun h0 (i 0)
    have hle := le_vecRankWeight_of_mem_gabidulinCode (Nat.succ_le_of_lt hμ) α hc_mem hc_ne
    change n - (μ + 1) + 1 ≤ vecRankWeight F c at hle
    change n - μ ≤ vecRankWeight F c
    omega
  | succ k ih =>
    have hS : (boxSupport (n := n) (fun _ : Fin (k + 2) ↦ μ)).Nonempty :=
      ⟨0, (mem_boxSupport _ _).mpr fun _ ↦ Nat.zero_le _⟩
    have hmono := minHigherTensorRankDist_omitCoordSupport_le α (0 : Fin (k + 2)) hS
    rw [omitCoordSupport_boxSupport_const] at hmono
    exact ih.trans hmono

/-- **Corollary 6.8 (minimum tensor-rank distance, lines 1671–1673)**: For $m \ge 1$ and
$\mu < n$, $d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^m)) \ge n - \mu$.
-/
theorem le_minHigherTensorRankDist_evalMultiRothCode_box {m n μ : ℕ} [NeZero m] [NeZero n]
    (hμ : μ < n) (α : Module.Basis (Fin n) F L) :
    n - μ ≤ minHigherTensorRankDist F
      (evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ))) := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => exact le_minHigherTensorRankDist_evalMultiRothCode_box_succ hμ α

/-- **Corollary 6.8 (unique decoding radius, line 1672)**: Errors of tensor-rank at most
$\lfloor \frac{n - \mu - 1}{2} \rfloor$ are uniquely identifiable in
$\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^m)$. -/
theorem cor6_7_unique_decoding {m n μ : ℕ} [NeZero m] [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) {C₁ C₂ : ArrayM m n L} {E₁ E₂ : ArrayM m n L}
    (hC1 : C₁ ∈ evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    (hC2 : C₂ ∈ evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    (hE1 : arrayTensorRank F E₁ ≤ (n - μ - 1) / 2)
    (hE2 : arrayTensorRank F E₂ ≤ (n - μ - 1) / 2)
    (heq : C₁ + E₁ = C₂ + E₂) : C₁ = C₂ ∧ E₁ = E₂ := by
  have hC : C₁ = C₂ := by
    by_contra hne
    have hS : (boxSupport (n := n) (fun _ : Fin m ↦ μ)).Nonempty :=
      ⟨0, (mem_boxSupport _ _).mpr fun _ ↦ Nat.zero_le _⟩
    have hdist := (le_minHigherTensorRankDist_iff _
      (exists_ne_zero_mem_evalMultiRothCode α hS) (n - μ)).mp
      (le_minHigherTensorRankDist_evalMultiRothCode_box hμ α)
      (C₁ - C₂) ((evalMultiRothCode α _).sub_mem hC1 hC2) (sub_ne_zero.mpr hne)
    have hdiff : C₁ - C₂ = E₂ + (-E₁) := by
      rw [← add_sub_cancel_right C₁ E₁, heq]; abel
    have htri : arrayTensorRank F (C₁ - C₂) ≤ arrayTensorRank F E₂ + arrayTensorRank F E₁ := by
      rw [hdiff]
      exact (arrayTensorRank_add_le _ _).trans_eq (by rw [arrayTensorRank_neg])
    omega
  subst hC
  exact ⟨rfl, add_left_cancel heq⟩

private lemma exists_evalMultilinear_of_mem_evalMultiRothCode {m n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) (S : Finset (Fin m → Fin n)) {C : ArrayM m n L}
    (hC : C ∈ evalMultiRothCode α S) :
    ∃ f : MultilinearizedPoly m L,
      f.support ⊆ embedNatHigher S ∧
      C = fun i : Fin m → Fin n ↦ evalMultilinear F f (fun j ↦ α (i j)) := by
  classical
  rw [evalMultiRothCode_def, Submodule.mem_map] at hC
  obtain ⟨q, hq, hqC⟩ := hC
  change quotEvalEquivHigher α q = C at hqC
  let f : MultilinearizedPoly m L := ∑ p ∈ quotSuppHigher q,
    Finsupp.single (fun j ↦ (p j).1) ((quotBasisHigher L m n).repr q p)
  have hf_supp : f.support ⊆ embedNatHigher S := by
    have hq_supp := (mem_polyMultiRothCode S q).mp hq
    intro s hs
    have hs' : s ∈ (quotSuppHigher q).image (fun p j ↦ (p j).1) := by
      by_contra hnot
      apply Finsupp.mem_support_iff.mp hs
      dsimp only [f]
      rw [finsupp_sum_apply_comp]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finsupp.single_apply, ite_eq_right_iff]
      intro hEq
      exact False.elim (hnot (Finset.mem_image.mpr ⟨p, hp, hEq⟩))
    rcases Finset.mem_image.mp hs' with ⟨p, hp, rfl⟩
    exact (mem_embedNatHigher S _).mpr ⟨p, hq_supp hp, rfl⟩
  have hq_eq : q = Submodule.Quotient.mk f := by
    conv_lhs => rw [← (quotBasisHigher L m n).sum_repr q]
    change _ = (subspaceUXBullet L m n).mkQ f
    dsimp only [f]
    rw [map_sum]
    symm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ by
      rw [quotSuppHigher_def] at hp
      rw [Finsupp.notMem_support_iff.mp hp, Finsupp.single_zero, map_zero])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change Submodule.Quotient.mk (Finsupp.single (fun j ↦ (p j).1)
      ((quotBasisHigher L m n).repr q p)) = _
    conv_rhs =>
      rw [quotBasisHigher_apply, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  refine ⟨f, hf_supp, ?_⟩
  ext i
  rw [← hqC, hq_eq, quotEvalEquivHigher_mk_apply]

/-- **Corollary 6.8 (simultaneous decoder soundness, lines 1671–1673)**: For $m \ge 1$, any
$\mu \in \mathbb{N}$, any codeword $C \in \mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^m)$,
and any error $E$ with $\mathrm{trank}_F(E) \le \lfloor \frac{n - \mu - 1}{2} \rfloor$,
Algorithms $5^{[j]}$ (for all $j \in \mathrm{Fin}\,m$), $6$, and (when $\mu + 1 < n$) $7$ all
recover $C$ from $C + E$. -/
theorem cor6_7_decoders {m n μ : ℕ} [NeZero m] [NeZero n]
    (α : Module.Basis (Fin n) F L) {C E : ArrayM m n L}
    (hC : C ∈ evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ)))
    (hE : arrayTensorRank F E ≤ (n - μ - 1) / 2) :
    (∀ j : Fin m, alg6HigherDirDec α (fun _ ↦ μ) j (C + E) = C) ∧
      alg7HigherMultiDirDec α (fun _ ↦ μ) (C + E) = C ∧
      (μ + 1 < n → algHigherRadicalDec F α μ (C + E) = some C) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfib : ∀ (j : Fin m) (p : Fin (m - 1) → Fin n),
      vecRankWeight F (higherFibre j E p) ≤ (n - μ - 1) / 2 := fun j p ↦
    ((vecRankWeight_higherFibre_le_higherFibreWeight j E p).trans
      (higherFibreWeight_le_arrayTensorRank E)).trans hE
  refine ⟨fun j ↦ alg6HigherDirDec_add_eq α (fun _ ↦ μ) j hC (hfib j),
    alg7HigherMultiDirDec_eq_of_first_coord α (fun _ ↦ μ) hC (hfib 0), fun hμ1 ↦ ?_⟩
  obtain ⟨f, hf, hCf⟩ :=
    exists_evalMultilinear_of_mem_evalMultiRothCode α (boxSupport (n := n) (fun _ : Fin m ↦ μ)) hC
  have hsum : higherSumSliceWeight F E ≤ n - μ - 1 :=
    (higherSumSliceWeight_le_two_mul_arrayTensorRank E).trans (by omega)
  rw [hCf]
  exact algHigherRadicalDec_eq_some hμ1 α hf hsum

end Corollary6_7

/-! ### Support Cardinality and Asymptotics (line 1679) -/

section SupportCardinalityLine1679

/-- The strict interior box $\llbracket 0, \mu - 1 \rrbracket^m \subseteq
\mathrm{Fin}\,m \to \mathbb{N}$. -/
def strictBoxFinset (m μ : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.range μ

lemma strictBoxFinset_def (m μ : ℕ) :
    strictBoxFinset m μ = Fintype.piFinset (fun _ : Fin m ↦ Finset.range μ) := by rfl

@[simp, grind =] lemma mem_strictBoxFinset {m μ : ℕ} (s : Fin m → ℕ) :
    s ∈ strictBoxFinset m μ ↔ ∀ j : Fin m, s j < μ := by
  simp [strictBoxFinset_def]

lemma card_strictBoxFinset (m μ : ℕ) : (strictBoxFinset m μ).card = μ ^ m := by
  rw [strictBoxFinset_def, Fintype.card_piFinset]
  simp

lemma strictBoxFinset_subset_boxFinset (m μ : ℕ) : strictBoxFinset m μ ⊆ boxFinset m μ := by
  intro s hs
  rw [mem_boxFinset]
  intro j
  exact Nat.le_of_lt ((mem_strictBoxFinset s).mp hs j)

/-- **Subsection 6.3 (line 1679)**: The outer shell
$\llbracket 0, \mu \rrbracket^m \setminus \llbracket 0, \mu - 1 \rrbracket^m$ is the union of the
$m$ coordinate faces $\{x \in \llbracket 0, \mu \rrbracket^m \mid x_j = \mu\}$. -/
theorem boxFinset_sdiff_strictBoxFinset_eq_biUnion (m μ : ℕ) :
    boxFinset m μ \ strictBoxFinset m μ =
      Finset.univ.biUnion fun j : Fin m ↦ (boxFinset m μ).filter fun s ↦ s j = μ := by
  ext s
  simp only [Finset.mem_sdiff, mem_boxFinset, mem_strictBoxFinset, Finset.mem_biUnion,
    Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨hs, hnot⟩
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    exact ⟨j, hs, Nat.le_antisymm (hs j) hj⟩
  · rintro ⟨j, hs, hEq⟩
    refine ⟨hs, fun hlt ↦ ?_⟩
    have := hlt j
    omega

/-- Cardinality of the outer shell
$\llbracket 0, \mu \rrbracket^m \setminus \llbracket 0, \mu - 1 \rrbracket^m$:
$(\mu + 1)^m - \mu^m$. -/
lemma card_boxFinset_sdiff_strictBoxFinset (m μ : ℕ) :
    (boxFinset m μ \ strictBoxFinset m μ).card = (μ + 1) ^ m - μ ^ m := by
  rw [Finset.card_sdiff_of_subset (strictBoxFinset_subset_boxFinset m μ),
    card_boxFinset, card_strictBoxFinset]

/-- **Subsection 6.3 (line 1679)**: For $m \ge 1$,
$\left|\llbracket 0, \mu \rrbracket^m + \llbracket 0, t \rrbracket\right| =
(\mu + 1)^m + t\bigl((\mu + 1)^m - \mu^m\bigr)$. -/
theorem card_diagSetAddHigher_boxFinset (m μ t : ℕ) [NeZero m] :
    (diagSetAddHigher (boxFinset m μ) (Finset.Iic t)).card =
      (μ + 1) ^ m + t * ((μ + 1) ^ m - μ ^ m) := by
  let D : Finset (Fin m → ℕ) := diagSetAddHigher (boxFinset m μ) (Finset.Iic t)
  let B : Finset (Fin m → ℕ) := boxFinset m μ
  let Shell : Finset (Fin m → ℕ) := boxFinset m μ \ strictBoxFinset m μ
  have hBD : B ⊆ D := fun s hs ↦
    mem_diagSetAddHigher.mpr ⟨s, hs, 0, Finset.mem_Iic.mpr (Nat.zero_le t), diagShiftHigher_zero s⟩
  have hsplit : D.card = B.card + (D \ B).card := by
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hBD).symm
  have hsup_shell : ∀ (r : ℕ) (y : Fin m → ℕ), y ∈ Shell →
      Finset.univ.sup (diagShiftHigher y r) = μ + r := by
    intro r y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hyB, hyS⟩
    rw [mem_boxFinset] at hyB
    rw [mem_strictBoxFinset] at hyS
    push Not at hyS
    obtain ⟨j₀, hj₀⟩ := hyS
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · rw [diagShiftHigher_apply]; have := hyB j; omega
    · have hj_eq : y j₀ = μ := Nat.le_antisymm (hyB j₀) hj₀
      have hle := Finset.le_sup (f := diagShiftHigher y r) (Finset.mem_univ j₀)
      rwa [diagShiftHigher_apply, hj_eq] at hle
  have hbij : (Finset.Icc 1 t ×ˢ Shell).card = (D \ B).card := by
    refine Finset.card_bij (fun p _ ↦ diagShiftHigher p.2 p.1) ?_ ?_ ?_
    · rintro ⟨r, y⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hr, hy⟩
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrt⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyB, hyS⟩
      rw [mem_strictBoxFinset] at hyS
      push Not at hyS
      obtain ⟨j₀, hj₀⟩ := hyS
      refine Finset.mem_sdiff.mpr
        ⟨mem_diagSetAddHigher.mpr ⟨y, hyB, r, Finset.mem_Iic.mpr hrt, rfl⟩, fun hxB ↦ ?_⟩
      have hx_le := (mem_boxFinset _).mp hxB j₀
      rw [diagShiftHigher_apply] at hx_le
      omega
    · rintro ⟨r₁, y₁⟩ hp₁ ⟨r₂, y₂⟩ hp₂ hEq
      have hy₁ := (Finset.mem_product.mp hp₁).2
      have hy₂ := (Finset.mem_product.mp hp₂).2
      have h1 := hsup_shell r₁ y₁ hy₁
      have h2 := hsup_shell r₂ y₂ hy₂
      have h12 : μ + r₁ = μ + r₂ := h1.symm.trans (by rw [hEq]; exact h2)
      have hr : r₁ = r₂ := by omega
      subst hr
      exact Prod.ext rfl (diagShiftHigher_injective r₁ hEq)
    · intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxD, hxB⟩
      rcases mem_diagSetAddHigher.mp hxD with ⟨s, hsB, r', hr', hshift⟩
      have hs_le := (mem_boxFinset s).mp hsB
      have hr'_le : r' ≤ t := Finset.mem_Iic.mp hr'
      rw [mem_boxFinset] at hxB
      push Not at hxB
      obtain ⟨j₀, hj₀⟩ := hxB
      have hμ_lt : μ < Finset.univ.sup x := lt_of_lt_of_le hj₀ (Finset.le_sup (Finset.mem_univ j₀))
      have hsup_le : Finset.univ.sup x ≤ μ + r' := by
        refine Finset.sup_le fun j _ ↦ ?_
        have hj : x j = s j + r' := by rw [← hshift, diagShiftHigher_apply]
        have := hs_le j
        omega
      let r : ℕ := Finset.univ.sup x - μ
      have hr_mem : r ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hr_le_x : ∀ j : Fin m, r ≤ x j := fun j ↦ by
        have hj : x j = s j + r' := by rw [← hshift, diagShiftHigher_apply]
        omega
      let y : Fin m → ℕ := fun j ↦ x j - r
      have hyB : y ∈ B := (mem_boxFinset y).mpr fun j ↦ by
        have hle := Finset.le_sup (f := x) (Finset.mem_univ j)
        dsimp only [y, r]
        omega
      have hyS : y ∉ strictBoxFinset m μ := by
        obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty x
        intro hlt
        have hj₁_lt := (mem_strictBoxFinset y).mp hlt j₁
        dsimp only [y, r] at hj₁_lt
        omega
      refine ⟨(r, y), Finset.mem_product.mpr ⟨hr_mem, Finset.mem_sdiff.mpr ⟨hyB, hyS⟩⟩, ?_⟩
      ext j
      rw [diagShiftHigher_apply]
      dsimp only [y]
      exact Nat.sub_add_cancel (hr_le_x j)
  rw [hsplit, ← hbij, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel,
    card_boxFinset, card_boxFinset_sdiff_strictBoxFinset]

/-- **Subsection 6.3 (line 1679)**: `Fin n` support cardinality when $\mu + t < n$:
$|\mathcal{S} + \llbracket 0, t \rrbracket| = (\mu + 1)^m + t\bigl((\mu + 1)^m - \mu^m\bigr)$. -/
theorem card_diagSetAddFinHigher_boxSupport {m n μ t : ℕ} [NeZero m] (hμt : μ + t < n) :
    (diagSetAddFinHigher m n (boxSupport (n := n) (fun _ : Fin m ↦ μ)) t).card =
      (μ + 1) ^ m + t * ((μ + 1) ^ m - μ ^ m) := by
  let S := boxSupport (n := n) (fun _ : Fin m ↦ μ)
  have hbound : ∀ s ∈ S, ∀ j : Fin m, (s j).1 + t < n := fun s hs j ↦ by
    have hle := (mem_boxSupport _ _).mp hs j
    omega
  have heq : (diagSetAddFinHigher m n S t).card =
      (embedNatHigher (diagSetAddFinHigher m n S t)).card := by
    rw [embedNatHigher_def]
    refine (Finset.card_image_of_injective _ fun a b hab ↦ ?_).symm
    ext j
    exact congr_fun hab j
  rw [heq, embedNatHigher_diagSetAddFinHigher_eq hbound,
    embedNatHigher_boxSupport (by omega : μ < n), card_diagSetAddHigher_boxFinset]

/-- **Subsection 6.3 (line 1679)**: For fixed $m \in \mathbb{N}$, the shell size satisfies
$(\mu + 1)^m - \mu^m = o(\mu^m)$ as $\mu \to \infty$, so
$|\llbracket 0, \mu \rrbracket^m + \llbracket 0, t \rrbracket| = (\mu + 1)^m + t\,o(\mu^m)$. -/
theorem shell_boxFinset_isLittleO (m : ℕ) :
    (fun μ : ℕ ↦ (((μ + 1) ^ m - μ ^ m : ℕ) : ℝ)) =o[atTop] (fun μ : ℕ ↦ (μ : ℝ) ^ m) := by
  have htend_inv : Tendsto (fun μ : ℕ ↦ (μ : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun μ : ℕ ↦ (1 + (μ : ℝ)⁻¹) ^ m - 1) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add htend_inv).pow m |>.sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [add_zero, one_pow, sub_self] using h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine ((htend.eventually (Metric.ball_mem_nhds 0 hc)).and
    (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)).mono fun μ ⟨hball, hμ1⟩ ↦ ?_
  have hdist : |(1 + (μ : ℝ)⁻¹) ^ m - 1| < c := by
    simpa [Real.dist_eq, sub_zero] using hball
  have hμ_pos : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
  have hμ_ne : (μ : ℝ) ≠ 0 := hμ_pos.ne'
  have hpow_le : μ ^ m ≤ (μ + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ μ) m
  have hcast : (((μ + 1) ^ m - μ ^ m : ℕ) : ℝ) =
      ((1 + (μ : ℝ)⁻¹) ^ m - 1) * (μ : ℝ) ^ m := by
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hdiv : ((μ : ℝ) + 1) / (μ : ℝ) = 1 + (μ : ℝ)⁻¹ := by field_simp
    rw [sub_mul, one_mul, ← mul_pow, ← hdiv, div_mul_cancel₀ _ hμ_ne]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), hcast]
  have hnonneg : 0 ≤ (1 + (μ : ℝ)⁻¹) ^ m - 1 := by
    have h1 : (1 : ℝ) ≤ 1 + (μ : ℝ)⁻¹ := by linarith [inv_nonneg.mpr hμ_pos.le]
    have h2 : (1 : ℝ) ≤ (1 + (μ : ℝ)⁻¹) ^ m := one_le_pow₀ h1
    linarith
  rw [abs_of_nonneg hnonneg] at hdist
  exact mul_le_mul_of_nonneg_right hdist.le (by positivity)

end SupportCardinalityLine1679

end Papers.arxiv_2604_16105
