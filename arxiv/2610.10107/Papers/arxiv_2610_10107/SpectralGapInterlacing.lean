module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik,
   "A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
   Trees", arXiv:2610.10107 (v1), https://arxiv.org/abs/2610.10107. Original paper copyright (c)
   2026 Metrose Metsidik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_10107.Charpoly

import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Spectral Gaps and Layer/Branching Interlacing for Dendrimer and Bethe Trees

This module formalizes Section 5 ("Spectral Gaps and Interlacing") of `arXiv:2610.10107v1`:

1. **Ordered signless Laplacian eigenvalues and characteristic-root criteria**:
   `SimpleGraph.signlessLapEigenvalues` together with root-counting criteria reading sorted
   Hermitian eigenvalues directly from `Matrix.charpoly`.
2. **Spectral gaps between the two largest eigenvalues (Section 5.1)**:
   top two adjacency eigenvalues, product-of-sines spectral gaps, positivity, and $O(n^{-3})$ /
   $O(n^{-2})$ asymptotic bounds on $B_{n,k}$ ($k \ge 3$ and $k = 2$); Chebyshev boundary
   characterization of $\lambda_{\max}(A(D_{n,k}))$; and strict Perron–Frobenius positivity
   $\lambda_1(L^+(G)) > \lambda_2(L^+(G))$ specialized to $D_{n,k}$ and $B_{n,k}$.
3. **Layer-deletion interlacing and statement repair (Section 5.2)**:
   canonical layer-deletion embeddings `SimpleGraph.dendrimerLayerEmb` and
   `SimpleGraph.betheLayerEmb`, principal submatrix identities for degree-independent $A_{fg}$ and
   $A$, sharp Cauchy interlacing with exact lower-index shifts $N_0 = k (k - 1)^{n - 1}$ and
   $N'_0 = (k - 1)^n$, a counterexample on $D_{3,3} \to D_{2,3}$ to the unshifted $i + 1$ lower
   bound when $N_0 > 1$, and non-submatrix verification for $L^+(D_{2,2})$.
4. **Non-interlacing under changing the branching parameter (Section 5.3)**:
   $\lambda_1(L^+(D_{2,3})) = 5$, $\lambda_2(L^+(D_{2,3})) = 2 + \sqrt{3}$, and
   $\lambda_1(L^+(D_{2,2})) = (5 + \sqrt{5}) / 2 < \lambda_2(L^+(D_{2,3}))$.

## Main declarations

- `Matrix.IsHermitian.eigenvalues₀_eq_of_card_lt_roots`,
  `Matrix.IsHermitian.eigenvalues₀_zero_eq_of_isRoot_of_le`,
  `Matrix.IsHermitian.eigenvalues₀_one_eq_of_unique_max_root`,
  `SimpleGraph.signlessLapEigenvalues`, `SimpleGraph.signlessLapEigenvalues_antitone`,
  `SimpleGraph.roots_charpoly_signlessLapMatrix_eq_signlessLapEigenvalues`,
  `SimpleGraph.signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius`.
- `SimpleGraph.two_le_card_betheVertex`, `SimpleGraph.two_le_card_dendrimerVertex`,
  `SimpleGraph.three_le_card_dendrimerVertex`, `SimpleGraph.adjEigenvalues_betheTree_zero`,
  `SimpleGraph.adjEigenvalues_betheTree_one`, `SimpleGraph.adjSpectralGap_betheTree_of_three_le`,
  `SimpleGraph.adjSpectralGap_betheTree_pos_of_three_le`,
  `SimpleGraph.isBigO_adjSpectralGap_betheTree_of_three_le`,
  `SimpleGraph.adjEigenvalues_betheTree_two_zero`, `SimpleGraph.adjEigenvalues_betheTree_two_one`,
  `SimpleGraph.adjSpectralGap_betheTree_two`, `SimpleGraph.adjSpectralGap_betheTree_two_pos`,
  `SimpleGraph.isBigO_adjSpectralGap_betheTree_two`,
  `SimpleGraph.adjEigenvalues_dendrimerTree_zero_isMaxRoot`,
  `SimpleGraph.Connected.signlessLapEigenvalues_one_lt_zero`,
  `SimpleGraph.signlessLapSpectralGap_dendrimerTree_pos`,
  `SimpleGraph.signlessLapSpectralGap_betheTree_pos`.
- `SimpleGraph.dendrimerLayerEmb`, `SimpleGraph.betheLayerEmb`,
  `SimpleGraph.submatrix_weightedAdjDegMatrix_dendrimerLayerEmb`,
  `SimpleGraph.submatrix_adjMatrix_dendrimerLayerEmb`,
  `SimpleGraph.submatrix_weightedAdjDegMatrix_betheLayerEmb`,
  `SimpleGraph.submatrix_adjMatrix_betheLayerEmb`, `SimpleGraph.card_dendrimerVertex_sub_pred`,
  `SimpleGraph.card_betheVertex_sub_pred`,
  `SimpleGraph.interlaces_weightedAdjDegMatrix_dendrimerLayerEmb`,
  `SimpleGraph.adjEigenvalues_dendrimerTree_pred_le`,
  `SimpleGraph.le_adjEigenvalues_dendrimerTree_pred`,
  `SimpleGraph.adjEigenvalues_betheTree_pred_le`, `SimpleGraph.le_adjEigenvalues_betheTree_pred`,
  `SimpleGraph.adjEigenvalues_betheTree_two_interlace`,
  `SimpleGraph.adjEigenvalues_dendrimerTree_two_three_one`,
  `SimpleGraph.adjEigenvalues_dendrimerTree_three_three_two`,
  `SimpleGraph.erratum_layer_interlace_shift_one_counterexample`,
  `SimpleGraph.submatrix_signlessLapMatrix_dendrimerLayerEmb_two_two_ne`.
- `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_three_zero`,
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_three_one`,
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_two_zero`,
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_two_zero_lt_two_three_one`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2610.10107v1`:
- Section 5.1 ("Spectral gap between the two largest eigenvalues"):
  `SimpleGraph.adjEigenvalues_betheTree_zero`, `SimpleGraph.adjEigenvalues_betheTree_one`,
  `SimpleGraph.adjSpectralGap_betheTree_of_three_le`,
  `SimpleGraph.adjSpectralGap_betheTree_pos_of_three_le`,
  `SimpleGraph.isBigO_adjSpectralGap_betheTree_of_three_le`,
  `SimpleGraph.adjEigenvalues_betheTree_two_zero`, `SimpleGraph.adjEigenvalues_betheTree_two_one`,
  `SimpleGraph.adjSpectralGap_betheTree_two`, `SimpleGraph.adjSpectralGap_betheTree_two_pos`,
  `SimpleGraph.isBigO_adjSpectralGap_betheTree_two`,
  `SimpleGraph.adjEigenvalues_dendrimerTree_zero_isMaxRoot`,
  `SimpleGraph.Connected.signlessLapEigenvalues_one_lt_zero`,
  `SimpleGraph.signlessLapSpectralGap_dendrimerTree_pos`,
  `SimpleGraph.signlessLapSpectralGap_betheTree_pos`.
- Section 5.2 ("Interlacing under changing the number of layers"):
  `SimpleGraph.dendrimerLayerEmb`, `SimpleGraph.betheLayerEmb`,
  `SimpleGraph.submatrix_weightedAdjDegMatrix_dendrimerLayerEmb`,
  `SimpleGraph.submatrix_adjMatrix_dendrimerLayerEmb`,
  `SimpleGraph.submatrix_weightedAdjDegMatrix_betheLayerEmb`,
  `SimpleGraph.submatrix_adjMatrix_betheLayerEmb`,
  `SimpleGraph.interlaces_weightedAdjDegMatrix_dendrimerLayerEmb`,
  `SimpleGraph.adjEigenvalues_dendrimerTree_pred_le`,
  `SimpleGraph.le_adjEigenvalues_dendrimerTree_pred`,
  `SimpleGraph.adjEigenvalues_betheTree_pred_le`, `SimpleGraph.le_adjEigenvalues_betheTree_pred`,
  `SimpleGraph.adjEigenvalues_betheTree_two_interlace`,
  `SimpleGraph.erratum_layer_interlace_shift_one_counterexample`,
  `SimpleGraph.submatrix_signlessLapMatrix_dendrimerLayerEmb_two_two_ne`.
- Section 5.3 ("Interlacing under changing the branching parameter"):
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_three_zero`,
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_three_one`,
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_two_zero`,
  `SimpleGraph.signlessLapEigenvalues_dendrimerTree_two_two_zero_lt_two_three_one`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_10107

open _root_.Matrix _root_.SimpleGraph

/-! ### Ordered Eigenvalue Criteria from Characteristic Polynomial Roots -/

namespace Matrix

section EigenvaluesFromRoots

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

private lemma card_filter_roots_charpoly (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    (M.charpoly.roots.filter p).card =
      (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ p (hM.eigenvalues₀ j))).card := by
  have hroots : M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
    simpa using hM.roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.filter_map, Multiset.card_map]; rfl

/-- If `M` is a real Hermitian matrix such that `M.charpoly.roots` has at most `m` roots (counted
with multiplicity) strictly greater than `r` and more than `m` roots greater than or equal to `r`,
then the `m`-th decreasing eigenvalue `hM.eigenvalues₀ ⟨m, hm⟩` equals `r`. -/
theorem IsHermitian.eigenvalues₀_eq_of_card_lt_roots (hM : M.IsHermitian) {m : ℕ}
    (hm : m < Fintype.card V) {r : ℝ}
    (hgt : (M.charpoly.roots.filter (r < ·)).card ≤ m)
    (hge : m < (M.charpoly.roots.filter (r ≤ ·)).card) :
    hM.eigenvalues₀ ⟨m, hm⟩ = r := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    let emb : Fin (m + 1) ↪ Fin (Fintype.card V) :=
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hle := Finset.card_le_card (s := Finset.univ.map emb)
      (t := Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ r < hM.eigenvalues₀ j)) fun j hj ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans_le
        (hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.isLt)))⟩
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,
      ← card_filter_roots_charpoly hM (r < ·)] at hle; omega
  · by_contra! hlt
    let f : {j : Fin (Fintype.card V) //
        j ∈ Finset.univ.filter (fun j ↦ r ≤ hM.eigenvalues₀ j)} → Fin m :=
      fun j ↦ ⟨j.1.val, by
        have hrj : r ≤ hM.eigenvalues₀ j.1 := (Finset.mem_filter.mp j.2).2
        by_contra! hmj; linarith [hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hmj : ⟨m, hm⟩ ≤ j.1)]⟩
    have hle : (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ r ≤ hM.eigenvalues₀ j)).card ≤
        m := by
      rw [← Fintype.card_coe, ← Fintype.card_fin m]
      exact Fintype.card_le_of_injective f fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
    rw [← card_filter_roots_charpoly hM (r ≤ ·)] at hle; omega

/-- If `r₀` is a root of `M.charpoly` and every root of `M.charpoly` is at most `r₀`, then the
largest eigenvalue `hM.eigenvalues₀ ⟨0, h0⟩` equals `r₀`. -/
theorem IsHermitian.eigenvalues₀_zero_eq_of_isRoot_of_le (hM : M.IsHermitian)
    (h0 : 0 < Fintype.card V) {r₀ : ℝ} (hr₀ : M.charpoly.IsRoot r₀)
    (hmax : ∀ x, M.charpoly.IsRoot x → x ≤ r₀) : hM.eigenvalues₀ ⟨0, h0⟩ = r₀ := by
  refine IsHermitian.eigenvalues₀_eq_of_card_lt_roots hM h0 ?_ ?_
  · simp [Multiset.filter_eq_nil.mpr fun x hx ↦
      not_lt.mpr (hmax x (Polynomial.isRoot_of_mem_roots hx))]
  · exact Multiset.card_pos_iff_exists_mem.mpr ⟨r₀, Multiset.mem_filter.mpr
      ⟨(Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hr₀, le_rfl⟩⟩

/-- If `r₀` is the unique root of `M.charpoly` strictly above `r₁`, has root multiplicity `1`, and
`r₁` is itself a root of `M.charpoly`, then the second largest eigenvalue `hM.eigenvalues₀ ⟨1, h1⟩`
equals `r₁`. -/
theorem IsHermitian.eigenvalues₀_one_eq_of_unique_max_root (hM : M.IsHermitian)
    (h1 : 1 < Fintype.card V) {r₀ r₁ : ℝ} (hlt : r₁ < r₀)
    (hmult : M.charpoly.rootMultiplicity r₀ = 1) (hr₁ : M.charpoly.IsRoot r₁)
    (hbound : ∀ x, M.charpoly.IsRoot x → x = r₀ ∨ x ≤ r₁) : hM.eigenvalues₀ ⟨1, h1⟩ = r₁ := by
  have hfilt_gt : M.charpoly.roots.filter (r₁ < ·) = M.charpoly.roots.filter (r₀ = ·) := by
    refine Multiset.filter_congr fun x hx ↦ ?_
    rcases hbound x (Polynomial.isRoot_of_mem_roots hx) with rfl | hle
    · simp [hlt]
    · exact ⟨fun h ↦ absurd h (not_lt.mpr hle), fun h ↦ absurd h.symm (by linarith)⟩
  have hcard_r₀ : (M.charpoly.roots.filter (r₀ = ·)).card = 1 := by
    rw [← Multiset.count_eq_card_filter_eq, Polynomial.count_roots, hmult]
  refine IsHermitian.eigenvalues₀_eq_of_card_lt_roots hM h1 (by rw [hfilt_gt, hcard_r₀]) ?_
  have hr₀_mem : r₀ ∈ M.charpoly.roots :=
    Multiset.count_pos.mp (by rw [Polynomial.count_roots, hmult]; exact Nat.zero_lt_one)
  have hr₁_mem : r₁ ∈ M.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hr₁
  let S := M.charpoly.roots.filter (r₁ ≤ ·)
  have hpos : 0 < (S.erase r₀).card := Multiset.card_pos_iff_exists_mem.mpr
    ⟨r₁, (Multiset.mem_erase_of_ne hlt.ne).mpr (Multiset.mem_filter.mpr ⟨hr₁_mem, le_rfl⟩)⟩
  have hcardS : (S.erase r₀).card + 1 = S.card :=
    Multiset.card_erase_add_one (Multiset.mem_filter.mpr ⟨hr₀_mem, hlt.le⟩)
  change 1 < S.card; omega

private lemma eigenvalues₀_eq_of_charpoly_eq_mul_pow (hM : M.IsHermitian) {r₀ r₁ : ℝ} {m₁ : ℕ}
    {R : ℝ[X]} (hlt : r₁ < r₀) (hR0 : R ≠ 0)
    (hchar : M.charpoly = (Polynomial.X - Polynomial.C r₀) *
      ((Polynomial.X - Polynomial.C r₁) ^ m₁ * R))
    (hR_lt : ∀ x, R.IsRoot x → x < r₁) :
    (∀ h0 : 0 < Fintype.card V, hM.eigenvalues₀ ⟨0, h0⟩ = r₀) ∧
      (∀ (idx : ℕ) (hidx : idx < Fintype.card V), 1 ≤ idx → idx ≤ m₁ →
        hM.eigenvalues₀ ⟨idx, hidx⟩ = r₁) := by
  have hne0 := Polynomial.X_sub_C_ne_zero r₀
  have hne1 := pow_ne_zero m₁ (Polynomial.X_sub_C_ne_zero r₁)
  have hroots : M.charpoly.roots = {r₀} + Multiset.replicate m₁ r₁ + R.roots := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hne0 (mul_ne_zero hne1 hR0)),
      Polynomial.roots_mul (mul_ne_zero hne1 hR0), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, add_assoc]
  refine ⟨fun h0 ↦ IsHermitian.eigenvalues₀_zero_eq_of_isRoot_of_le hM h0
      (by rw [Polynomial.IsRoot.def, hchar]; simp) fun x hx ↦ ?_,
    fun idx hidx h1 hle ↦ IsHermitian.eigenvalues₀_eq_of_card_lt_roots hM hidx ?_ ?_⟩
  · have hmem := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hx
    rw [hroots, Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton] at hmem
    rcases hmem with (rfl | hx1) | hxR
    · exact le_rfl
    · rw [(Multiset.mem_replicate.mp hx1).2]; exact hlt.le
    · exact ((hR_lt x (Polynomial.isRoot_of_mem_roots hxR)).trans hlt).le
  · rw [hroots, Multiset.filter_add, Multiset.filter_add]
    have hf0 : ({r₀} : Multiset ℝ).filter (r₁ < ·) = {r₀} := by simp [hlt]
    have hf1 : (Multiset.replicate m₁ r₁).filter (r₁ < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        rw [(Multiset.mem_replicate.mp hx).2]; exact lt_irrefl _
    have hfR : R.roots.filter (r₁ < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦
        not_lt.mpr (hR_lt x (Polynomial.isRoot_of_mem_roots hx)).le
    rw [hf0, hf1, hfR]; simpa using h1
  · rw [hroots, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add]
    have hf0 : ({r₀} : Multiset ℝ).filter (r₁ ≤ ·) = {r₀} := by simp [hlt.le]
    have hf1 : (Multiset.replicate m₁ r₁).filter (r₁ ≤ ·) = Multiset.replicate m₁ r₁ :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]
    rw [hf0, hf1, Multiset.card_singleton, Multiset.card_replicate]; omega

end EigenvaluesFromRoots

end Matrix

namespace SimpleGraph

/-! ### Ordered Signless Laplacian Eigenvalues -/

section SignlessLapEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real signless Laplacian eigenvalues of a finite simple graph `G`, indexed in nonincreasing
order by `Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def signlessLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_signlessLapMatrix (R := ℝ)).eigenvalues₀

theorem signlessLapEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessLapEigenvalues G = (G.isHermitian_signlessLapMatrix (R := ℝ)).eigenvalues₀ := rfl

/-- The ordered signless Laplacian eigenvalue tuple `signlessLapEigenvalues G` is antitone. -/
theorem signlessLapEigenvalues_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (signlessLapEigenvalues G) :=
  (G.isHermitian_signlessLapMatrix (R := ℝ)).eigenvalues₀_antitone

/-- The multiset of real roots of `(G.signlessLapMatrix ℝ).charpoly` coincides with the multiset of
entries of `signlessLapEigenvalues G`. -/
theorem roots_charpoly_signlessLapMatrix_eq_signlessLapEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((G.signlessLapMatrix ℝ).charpoly).roots =
      Multiset.map (signlessLapEigenvalues G) Finset.univ.val := by
  simpa [signlessLapEigenvalues_def] using
    (G.isHermitian_signlessLapMatrix (R := ℝ)).roots_charpoly_eq_eigenvalues₀

@[simp, grind =]
theorem eval_charpoly_signlessLapMatrix_signlessLapEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    ((G.signlessLapMatrix ℝ).charpoly).eval (signlessLapEigenvalues G i) = 0 :=
  Polynomial.isRoot_of_mem_roots <| by
    rw [roots_charpoly_signlessLapMatrix_eq_signlessLapEigenvalues]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩

/-- On any finite simple graph with `0 < Fintype.card V`, the leading signless Laplacian eigenvalue
`signlessLapEigenvalues G ⟨0, h0⟩` equals `G.signlessLapSpectralRadius`. -/
theorem signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] (h0 : 0 < Fintype.card V) :
    signlessLapEigenvalues G ⟨0, h0⟩ = G.signlessLapSpectralRadius := by
  have : Nonempty V := Fintype.card_pos_iff.mp h0
  rw [signlessLapEigenvalues_def, G.signlessLapSpectralRadius_eq_eigenvalues₀_zero]

end SignlessLapEigenvalues

/-! ### Section 5.1: Spectral Gap Between the Two Largest Eigenvalues -/

section SpectralGap

/-- For `1 ≤ n` and `2 ≤ k`, `BetheVertex n k` has at least `2` vertices. -/
theorem two_le_card_betheVertex {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    2 ≤ Fintype.card (BetheVertex n k) := by
  rw [card_betheVertex]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun j ↦ (k - 1) ^ j)
  rw [Finset.sum_pair (by decide), pow_zero, pow_one] at hle; omega

private lemma one_add_le_card_dendrimerVertex {n k : ℕ} (hn : 1 ≤ n) :
    1 + k ≤ Fintype.card (DendrimerVertex n k) := by
  rw [card_dendrimerVertex]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset hsub (f := dendrimerLevelCard n k)
  rwa [Finset.sum_pair (by decide), dendrimerLevelCard_zero,
    dendrimerLevelCard_eq_mul_pow hn le_rfl hn, Nat.sub_self, pow_zero, mul_one] at hle

/-- For `1 ≤ n` and `1 ≤ k`, `DendrimerVertex n k` has at least `2` vertices. -/
theorem two_le_card_dendrimerVertex {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 ≤ Fintype.card (DendrimerVertex n k) :=
  (by omega : 2 ≤ 1 + k).trans (one_add_le_card_dendrimerVertex hn)

/-- For `1 ≤ n` and `2 ≤ k`, `DendrimerVertex n k` has at least `3` vertices. -/
theorem three_le_card_dendrimerVertex {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    3 ≤ Fintype.card (DendrimerVertex n k) :=
  (by omega : 3 ≤ 1 + k).trans (one_add_le_card_dendrimerVertex hn)

/-! #### Private Chebyshev-II Root Helpers for `adjTreeRecPoly` -/

private lemma eval_adjTreeRecPoly_chebyshev {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (lam : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    (adjTreeRecPoly k m).eval lam =
      s ^ (m + 1) * (Polynomial.Chebyshev.U ℝ (m + 1 : ℤ)).eval (lam / (2 * s)) := by
  intro s
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 0 < adjWeight (k : ℝ) (k : ℝ) ^ 2 * ((k : ℝ) - 1) := by
    rw [adjWeight_self, one_pow, one_mul]; linarith
  have hpoly := congrArg (Polynomial.eval lam)
    (treeRecPoly_eq_chebyshevU adjWeight 0 k m (by rw [adjWeight_def, adjWeight_def]) hr)
  simp only [Pi.zero_apply, map_zero, sub_zero, zero_div, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, zero_mul, add_zero] at hpoly
  have hs_eq : Real.sqrt (adjWeight (k : ℝ) (k : ℝ) ^ 2 * ((k : ℝ) - 1)) = s := by
    dsimp only [s]; rw [adjWeight_self, one_pow, one_mul]
  rw [adjTreeRecPoly_def, hpoly, hs_eq, ← div_eq_mul_one_div]

private lemma adjCosRoot_injOn {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Set.InjOn
      (fun ℓ : ℕ ↦ 2 * Real.sqrt ((k : ℝ) - 1) *
        Real.cos (((ℓ : ℝ) + 1) * Real.pi / ((m : ℝ) + 2)))
      (Finset.range (m + 1)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < 2 * Real.sqrt ((k : ℝ) - 1) :=
    mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))
  have hinjU :=
    (Finset.range (m + 1)).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_U_real_nodup (m + 1))
  intro a ha b hb hab
  refine hinjU ha hb ?_
  simpa [show ((m : ℝ) + 2) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring] using
    mul_left_cancel₀ hs.ne' hab

private lemma roots_adjTreeRecPoly {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (adjTreeRecPoly k m).roots =
      ((Finset.range (m + 1)).image
        (fun ℓ : ℕ ↦ 2 * Real.sqrt ((k : ℝ) - 1) *
          Real.cos (((ℓ : ℝ) + 1) * Real.pi / ((m : ℝ) + 2)))).val := by
  let s := Real.sqrt ((k : ℝ) - 1)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  refine Polynomial.roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
  · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_adjTreeRecPoly_chebyshev hk m]
    have hdiv : 2 * s * Real.cos (((ℓ : ℝ) + 1) * Real.pi / ((m : ℝ) + 2)) / (2 * s) =
        Real.cos (((ℓ : ℝ) + 1) * Real.pi / ((m + 1 : ℕ) + 1)) := by
      rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hs.ne')]; congr 2; push_cast; ring
    change s ^ (m + 1) * (Polynomial.Chebyshev.U ℝ (m + 1 : ℤ)).eval _ = 0
    rw [hdiv]
    have hmemU : Real.cos (((ℓ : ℝ) + 1) * Real.pi / ((m + 1 : ℕ) + 1)) ∈
        (Polynomial.Chebyshev.U ℝ (m + 1 : ℕ)).roots := by
      rw [Polynomial.Chebyshev.roots_U_real (m + 1), Finset.mem_val]
      exact Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩
    have hrootU := Polynomial.isRoot_of_mem_roots hmemU
    rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring] at hrootU
    rw [hrootU.eq_zero, mul_zero]
  · rw [Finset.card_image_of_injOn (adjCosRoot_injOn hk m), Finset.card_range,
      adjTreeRecPoly_def, Polynomial.degree_eq_natDegree (treeRecPoly_ne_zero _ _ k m),
      natDegree_treeRecPoly]

private lemma isRoot_adjTreeRecPoly_iff_cos {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (x : ℝ) :
    (adjTreeRecPoly k m).IsRoot x ↔
      ∃ ℓ < m + 1,
        x = 2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (((ℓ : ℝ) + 1) * Real.pi / ((m : ℝ) + 2)) := by
  have hne : adjTreeRecPoly k m ≠ 0 := by rw [adjTreeRecPoly_def]; exact treeRecPoly_ne_zero _ _ k m
  rw [← Polynomial.mem_roots hne, roots_adjTreeRecPoly hk m, Finset.mem_val, Finset.mem_image]
  simp only [Finset.mem_range]
  exact ⟨fun ⟨ℓ, hℓ, hx⟩ ↦ ⟨ℓ, hℓ, hx.symm⟩, fun ⟨ℓ, hℓ, hx⟩ ↦ ⟨ℓ, hℓ, hx.symm⟩⟩

private lemma le_max_of_isRoot_adjTreeRecPoly {k : ℕ} (hk : 2 ≤ k) {m : ℕ} {x : ℝ}
    (hx : (adjTreeRecPoly k m).IsRoot x) :
    x ≤ 2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((m : ℝ) + 2)) := by
  obtain ⟨ℓ, hℓ, rfl⟩ := (isRoot_adjTreeRecPoly_iff_cos hk m x).mp hx
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hℓ_pos
  · simp
  · refine (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_).le
    · rw [div_le_iff₀ hm_pos, mul_comm Real.pi]
      have hℓm : (ℓ : ℝ) + 1 ≤ (m : ℝ) + 2 := by exact_mod_cast (by omega : ℓ + 1 ≤ m + 2)
      exact mul_le_mul_of_nonneg_right hℓm Real.pi_pos.le
    · rw [div_lt_div_iff_of_pos_right hm_pos]
      have h1ℓ : (1 : ℝ) < (ℓ : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hℓ_pos
      nlinarith [Real.pi_pos]

private lemma cos_pi_div_strictMono {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    Real.cos (Real.pi / a) < Real.cos (Real.pi / b) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_
    (div_lt_div_of_pos_left Real.pi_pos ha_pos hab)
  rw [div_le_iff₀ ha_pos]; exact le_mul_of_one_le_right Real.pi_pos.le (by linarith)

private lemma cos_pi_div_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.cos (Real.pi / a) ≤ Real.cos (Real.pi / b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (cos_pi_div_strictMono ha hlt).le

private lemma le_of_isRoot_prod_adjTreeRecPoly {k M : ℕ} (hk : 2 ≤ k) (e : ℕ → ℕ) {x : ℝ}
    (hx : (∏ j ∈ Finset.range M, adjTreeRecPoly k j ^ e j).IsRoot x) :
    x ≤ 2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((M : ℝ) + 1)) := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨j, hj, hxj⟩ := hx
  rw [Polynomial.eval_pow] at hxj
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj_le : (j : ℝ) + 2 ≤ (M : ℝ) + 1 := by
    have := Finset.mem_range.mp hj
    exact_mod_cast (by omega : j + 2 ≤ M + 1)
  exact (le_max_of_isRoot_adjTreeRecPoly hk (eq_zero_of_pow_eq_zero hxj)).trans
    (mul_le_mul_of_nonneg_left (cos_pi_div_mono hj2 hj_le) (by positivity))

private lemma rootMultiplicity_adjTreeRecPoly_max {k m : ℕ} (hk : 2 ≤ k) :
    (adjTreeRecPoly k m).rootMultiplicity
      (2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((m : ℝ) + 2))) = 1 := by
  rw [← Polynomial.count_roots, roots_adjTreeRecPoly hk m]
  refine Multiset.count_eq_one_of_mem (Finset.nodup _) ?_
  rw [Finset.mem_val, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), by simp⟩

/-! #### Bethe Tree $B_{n,k}$ for $k \ge 3$ -/

/-- Largest adjacency eigenvalue of `betheTree n k` (`2 ≤ n`, `3 ≤ k`):
`λ_1(A(B_{n,k})) = 2 √(k - 1) cos (π / (n + 2))`. -/
theorem adjEigenvalues_betheTree_zero {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (betheTree n k).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ =
      2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  have hk2 : 2 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let r₀ := 2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((n : ℝ) + 2))
  rw [adjEigenvalues_def]
  refine Matrix.IsHermitian.eigenvalues₀_zero_eq_of_isRoot_of_le
    (betheTree n k).isHermitian_adjMatrix_real _ ?_ ?_
  · rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2,
      Polynomial.eval_mul]
    have hr := (isRoot_adjTreeRecPoly_iff_cos hk2 n r₀).mpr ⟨0, Nat.zero_lt_succ n, by simp [r₀]⟩
    rw [hr.eq_zero, zero_mul]
  · intro x hx
    rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2,
      Polynomial.eval_mul, mul_eq_zero] at hx
    rcases hx with hxn | hxprod
    · exact le_max_of_isRoot_adjTreeRecPoly hk2 hxn
    · exact (le_of_isRoot_prod_adjTreeRecPoly hk2 _ hxprod).trans
        (mul_le_mul_of_nonneg_left (cos_pi_div_mono (by linarith) (by linarith)) (by positivity))

/-- Second largest adjacency eigenvalue of `betheTree n k` (`2 ≤ n`, `3 ≤ k`):
`λ_2(A(B_{n,k})) = 2 √(k - 1) cos (π / (n + 1))`. -/
theorem adjEigenvalues_betheTree_one {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (betheTree n k).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ =
      2 * Real.sqrt ((k : ℝ) - 1) * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  have hk2 : 2 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let s := Real.sqrt ((k : ℝ) - 1)
  have hs_pos : 0 < 2 * s := mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))
  let r₀ := 2 * s * Real.cos (Real.pi / ((n : ℝ) + 2))
  let r₁ := 2 * s * Real.cos (Real.pi / ((n : ℝ) + 1))
  have hlt : r₁ < r₀ :=
    mul_lt_mul_of_pos_left (cos_pi_div_strictMono (by linarith) (by linarith)) hs_pos
  let Pprod : ℝ[X] := ∏ j ∈ Finset.range n, adjTreeRecPoly k j ^ ((k - 1) ^ (n - j - 1) * (k - 2))
  have hPprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero _ (by rw [adjTreeRecPoly_def]; exact treeRecPoly_ne_zero _ _ k j)
  rw [adjEigenvalues_def]
  refine Matrix.IsHermitian.eigenvalues₀_one_eq_of_unique_max_root
    (betheTree n k).isHermitian_adjMatrix_real _ hlt ?_ ?_ ?_
  · rw [charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2]
    change (adjTreeRecPoly k n * Pprod).rootMultiplicity r₀ = 1
    have hne_n : adjTreeRecPoly k n ≠ 0 := by
      rw [adjTreeRecPoly_def]; exact treeRecPoly_ne_zero _ _ k n
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne_n hPprod_ne),
      rootMultiplicity_adjTreeRecPoly_max hk2,
      Polynomial.rootMultiplicity_eq_zero fun hr ↦
        not_le.mpr hlt (le_of_isRoot_prod_adjTreeRecPoly hk2 _ hr)]
  · rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2,
      Polynomial.eval_mul, Polynomial.eval_prod]
    suffices (∏ j ∈ Finset.range n,
        (adjTreeRecPoly k j).eval r₁ ^ ((k - 1) ^ (n - j - 1) * (k - 2))) = 0 by
      simpa [Polynomial.eval_pow] using Or.inr this
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - 1 < n)) ?_
    have hr₁_pred : (adjTreeRecPoly k (n - 1)).IsRoot r₁ := by
      refine (isRoot_adjTreeRecPoly_iff_cos hk2 (n - 1) r₁).mpr ⟨0, Nat.zero_lt_succ _, ?_⟩
      dsimp only [r₁, s]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; congr 2; ring
    have hexp : (k - 1) ^ (n - (n - 1) - 1) * (k - 2) ≠ 0 := by
      rw [show n - (n - 1) - 1 = 0 by omega, pow_zero, one_mul]; omega
    rw [hr₁_pred.eq_zero, zero_pow hexp]
  · intro x hx
    rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn hk2,
      Polynomial.eval_mul, mul_eq_zero] at hx
    rcases hx with hxn | hxP
    · obtain ⟨ℓ, hℓ, rfl⟩ := (isRoot_adjTreeRecPoly_iff_cos hk2 n x).mp hxn
      rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hℓ_pos
      · exact Or.inl (by simp [r₀, s])
      · refine Or.inr (mul_le_mul_of_nonneg_left ?_ hs_pos.le)
        have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_).le
        · rw [div_le_iff₀ hn2_pos]
          have hℓn : (ℓ : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : ℓ + 1 ≤ n + 2)
          nlinarith [Real.pi_pos]
        · rw [div_lt_div_iff₀ hn1_pos hn2_pos]
          have h2ℓ : (2 : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hℓ_pos
          have hquad : (n : ℝ) + 2 < ((ℓ : ℝ) + 1) * ((n : ℝ) + 1) := by nlinarith
          have hpi : Real.pi * ((n : ℝ) + 2) <
              Real.pi * (((ℓ : ℝ) + 1) * ((n : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hquad Real.pi_pos
          nlinarith
    · exact Or.inr (le_of_isRoot_prod_adjTreeRecPoly hk2 _ hxP)

/-- Exact product-of-sines formula for the adjacency spectral gap
`λ_1(A(B_{n,k})) - λ_2(A(B_{n,k}))` of `betheTree n k` (`2 ≤ n`, `3 ≤ k`). -/
theorem adjSpectralGap_betheTree_of_three_le {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (betheTree n k).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ -
    (betheTree n k).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ =
      4 * Real.sqrt ((k : ℝ) - 1) *
        Real.sin (Real.pi * (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) *
        Real.sin (Real.pi / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  rw [adjEigenvalues_betheTree_zero hn hk, adjEigenvalues_betheTree_one hn hk, ← mul_sub,
    Real.cos_sub_cos]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hsum : (Real.pi / ((n : ℝ) + 2) + Real.pi / ((n : ℝ) + 1)) / 2 =
      Real.pi * (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp [hn1, hn2]; ring
  have hdiff : (Real.pi / ((n : ℝ) + 2) - Real.pi / ((n : ℝ) + 1)) / 2 =
      -(Real.pi / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    field_simp [hn1, hn2]; ring
  rw [hsum, hdiff, Real.sin_neg]; ring

/-- Strict positivity of the adjacency spectral gap of `betheTree n k` (`2 ≤ n`, `3 ≤ k`). -/
theorem adjSpectralGap_betheTree_pos_of_three_le {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    0 < (betheTree n k).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ -
    (betheTree n k).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ := by
  rw [adjSpectralGap_betheTree_of_three_le hn hk]
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < 4 * Real.sqrt ((k : ℝ) - 1) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hden : 0 < 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have hsin1 : 0 < Real.sin (Real.pi * (2 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hden).mpr (mul_lt_mul_of_pos_left (by nlinarith) Real.pi_pos))
  have hsin2 : 0 < Real.sin (Real.pi / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hden).mpr (lt_mul_of_one_lt_right Real.pi_pos (by nlinarith)))
  exact mul_pos (mul_pos hs hsin1) hsin2

/-- Cubic decay `O(((n + 2) ^ 3)⁻¹)` of the adjacency spectral gap of `betheTree (n + 2) k` for
fixed `3 ≤ k` as `n → ∞`. -/
theorem isBigO_adjSpectralGap_betheTree_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦
        (betheTree (n + 2) k).adjEigenvalues
          ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩ -
        (betheTree (n + 2) k).adjEigenvalues
          ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) (by omega))⟩)
      (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 3)⁻¹) := by
  let s := Real.sqrt ((k : ℝ) - 1)
  refine Asymptotics.IsBigO.of_bound (4 * s * Real.pi ^ 2) (Filter.Eventually.of_forall fun n ↦ ?_)
  let m : ℝ := ((n + 2 : ℕ) : ℝ)
  have hm : 2 ≤ m := by dsimp only [m]; exact_mod_cast Nat.le_add_left 2 n
  have hm_pos : 0 < m := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (adjSpectralGap_betheTree_pos_of_three_le (n := n + 2) (by omega) hk).le,
    Real.norm_of_nonneg (by positivity),
    adjSpectralGap_betheTree_of_three_le (n := n + 2) (by omega) hk]
  change 4 * s * Real.sin (Real.pi * (2 * m + 3) / (2 * (m + 1) * (m + 2))) *
      Real.sin (Real.pi / (2 * (m + 1) * (m + 2))) ≤ 4 * s * Real.pi ^ 2 * (m ^ 3)⁻¹
  have hden : 0 < 2 * (m + 1) * (m + 2) := by positivity
  have hsin2_nn : 0 ≤ Real.sin (Real.pi / (2 * (m + 1) * (m + 2))) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hden).mpr (lt_mul_of_one_lt_right Real.pi_pos (by nlinarith)))).le
  have h1 : Real.sin (Real.pi * (2 * m + 3) / (2 * (m + 1) * (m + 2))) ≤ 2 * Real.pi / m :=
    (Real.sin_le (by positivity)).trans ((div_le_div_iff₀ hden hm_pos).mpr <| by
      nlinarith [mul_le_mul_of_nonneg_left
        (by nlinarith : m * (2 * m + 3) ≤ 2 * (2 * (m + 1) * (m + 2))) Real.pi_pos.le])
  have h2 : Real.sin (Real.pi / (2 * (m + 1) * (m + 2))) ≤ Real.pi / (2 * m ^ 2) :=
    (Real.sin_le (by positivity)).trans ((div_le_div_iff₀ hden (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le))
  calc
    4 * s * Real.sin (Real.pi * (2 * m + 3) / (2 * (m + 1) * (m + 2))) *
        Real.sin (Real.pi / (2 * (m + 1) * (m + 2)))
      = 4 * s * (Real.sin (Real.pi * (2 * m + 3) / (2 * (m + 1) * (m + 2))) *
          Real.sin (Real.pi / (2 * (m + 1) * (m + 2)))) := by ring
    _ ≤ 4 * s * ((2 * Real.pi / m) * (Real.pi / (2 * m ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hsin2_nn (by positivity)) (by positivity)
    _ = 4 * s * Real.pi ^ 2 * (m ^ 3)⁻¹ := by field_simp [hm_pos.ne']

/-! #### Bethe Tree $B_{n,2}$ ($k = 2$, Path $P_{n+1}$) -/

private lemma charpoly_adjMatrix_betheTree_two {n : ℕ} (hn : 2 ≤ n) :
    ((betheTree n 2).adjMatrix ℝ).charpoly = adjTreeRecPoly 2 n := by
  rw [charpoly_adjMatrix_betheTree_eq_adjTreeRecPoly_mul_prod hn le_rfl]; simp

/-- Largest adjacency eigenvalue of `betheTree n 2` (`2 ≤ n`):
`λ_1(A(B_{n,2})) = 2 cos (π / (n + 2))`. -/
theorem adjEigenvalues_betheTree_two_zero {n : ℕ} (hn : 2 ≤ n) :
    (betheTree n 2).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ =
      2 * Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  have hs1 : Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
  rw [adjEigenvalues_def]
  refine Matrix.IsHermitian.eigenvalues₀_zero_eq_of_isRoot_of_le
    (betheTree n 2).isHermitian_adjMatrix_real _ ?_ ?_
  · rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_two hn]
    refine (isRoot_adjTreeRecPoly_iff_cos le_rfl n _).mpr ⟨0, Nat.zero_lt_succ n, ?_⟩
    simp [Nat.cast_ofNat, hs1]
  · intro x hx
    rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_two hn] at hx
    simpa [Nat.cast_ofNat, hs1] using le_max_of_isRoot_adjTreeRecPoly le_rfl hx

/-- Second largest adjacency eigenvalue of `betheTree n 2` (`2 ≤ n`):
`λ_2(A(B_{n,2})) = 2 cos (2 π / (n + 2))`. -/
theorem adjEigenvalues_betheTree_two_one {n : ℕ} (hn : 2 ≤ n) :
    (betheTree n 2).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ =
      2 * Real.cos (2 * Real.pi / ((n : ℝ) + 2)) := by
  have hs1 : Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
  let r₀ := 2 * Real.cos (Real.pi / ((n : ℝ) + 2))
  let r₁ := 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 2))
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : r₁ < r₀ := by
    refine mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
      zero_lt_two
    · rw [div_le_iff₀ hn2_pos]; nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_right hn2_pos]; linarith [Real.pi_pos]
  rw [adjEigenvalues_def]
  refine Matrix.IsHermitian.eigenvalues₀_one_eq_of_unique_max_root
    (betheTree n 2).isHermitian_adjMatrix_real _ hlt ?_ ?_ ?_
  · rw [charpoly_adjMatrix_betheTree_two hn]
    have hm := rootMultiplicity_adjTreeRecPoly_max (k := 2) (m := n) le_rfl
    simpa [r₀, Nat.cast_ofNat, hs1] using hm
  · rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_two hn]
    refine (isRoot_adjTreeRecPoly_iff_cos le_rfl n r₁).mpr ⟨1, by omega, ?_⟩
    simp only [r₁, Nat.cast_ofNat, Nat.cast_one, hs1, mul_one]; congr 2; ring
  · intro x hx
    rw [Polynomial.IsRoot.def, charpoly_adjMatrix_betheTree_two hn] at hx
    obtain ⟨ℓ, hℓ, rfl⟩ := (isRoot_adjTreeRecPoly_iff_cos le_rfl n x).mp hx
    simp only [Nat.cast_ofNat, hs1, mul_one]
    rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hℓ1
    · exact Or.inl (by simp [r₀])
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hℓ1) with h1 | hℓ2
      · rw [← h1, Nat.cast_one, one_add_one_eq_two]; exact Or.inr le_rfl
      · refine Or.inr (mul_le_mul_of_nonneg_left ?_ zero_lt_two.le)
        refine (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_).le
        · rw [div_le_iff₀ hn2_pos]
          have hℓn : (ℓ : ℝ) + 1 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : ℓ + 1 ≤ n + 2)
          nlinarith [Real.pi_pos]
        · rw [div_lt_div_iff_of_pos_right hn2_pos]
          have h2ℓ : (2 : ℝ) < (ℓ : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hℓ2
          nlinarith [Real.pi_pos]

/-- Exact product-of-sines formula for the adjacency spectral gap
`λ_1(A(B_{n,2})) - λ_2(A(B_{n,2}))` (`2 ≤ n`). -/
theorem adjSpectralGap_betheTree_two {n : ℕ} (hn : 2 ≤ n) :
    (betheTree n 2).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ -
    (betheTree n 2).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ =
      4 * Real.sin (3 * Real.pi / (2 * ((n : ℝ) + 2))) *
        Real.sin (Real.pi / (2 * ((n : ℝ) + 2))) := by
  rw [adjEigenvalues_betheTree_two_zero hn, adjEigenvalues_betheTree_two_one hn, ← mul_sub,
    Real.cos_sub_cos]
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hsum : (Real.pi / ((n : ℝ) + 2) + 2 * Real.pi / ((n : ℝ) + 2)) / 2 =
      3 * Real.pi / (2 * ((n : ℝ) + 2)) := by field_simp [hn2]; ring
  have hdiff : (Real.pi / ((n : ℝ) + 2) - 2 * Real.pi / ((n : ℝ) + 2)) / 2 =
      -(Real.pi / (2 * ((n : ℝ) + 2))) := by field_simp [hn2]; ring
  rw [hsum, hdiff, Real.sin_neg]; ring

/-- Strict positivity of the adjacency spectral gap of `betheTree n 2` (`2 ≤ n`). -/
theorem adjSpectralGap_betheTree_two_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (betheTree n 2).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ -
    (betheTree n 2).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ := by
  rw [adjSpectralGap_betheTree_two hn]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) + 2) := by positivity
  have hsin1 : 0 < Real.sin (3 * Real.pi / (2 * ((n : ℝ) + 2))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hden).mpr <| by
      linarith [mul_lt_mul_of_pos_left (by linarith : (3 : ℝ) < 2 * ((n : ℝ) + 2)) Real.pi_pos])
  have hsin2 : 0 < Real.sin (Real.pi / (2 * ((n : ℝ) + 2))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hden).mpr (lt_mul_of_one_lt_right Real.pi_pos (by linarith)))
  positivity

/-- Quadratic decay `O(((n + 2) ^ 2)⁻¹)` of the adjacency spectral gap of `betheTree (n + 2) 2` as
`n → ∞`. -/
theorem isBigO_adjSpectralGap_betheTree_two :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦
        (betheTree (n + 2) 2).adjEigenvalues
          ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩ -
        (betheTree (n + 2) 2).adjEigenvalues
          ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex (by omega) le_rfl)⟩)
      (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (3 * Real.pi ^ 2) (Filter.Eventually.of_forall fun n ↦ ?_)
  let m : ℝ := ((n + 2 : ℕ) : ℝ)
  have hm : 2 ≤ m := by dsimp only [m]; exact_mod_cast Nat.le_add_left 2 n
  have hm_pos : 0 < m := by linarith
  have hgap_pos := adjSpectralGap_betheTree_two_pos (n := n + 2) (by omega)
  rw [Real.norm_of_nonneg hgap_pos.le, Real.norm_of_nonneg (by positivity),
    adjSpectralGap_betheTree_two (n := n + 2) (by omega)]
  change 4 * Real.sin (3 * Real.pi / (2 * (m + 2))) * Real.sin (Real.pi / (2 * (m + 2))) ≤
    3 * Real.pi ^ 2 * (m ^ 2)⁻¹
  have hden : 0 < 2 * (m + 2) := by positivity
  have hsin2_nn : 0 ≤ Real.sin (Real.pi / (2 * (m + 2))) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hden).mpr (lt_mul_of_one_lt_right Real.pi_pos (by linarith)))).le
  have h1 : Real.sin (3 * Real.pi / (2 * (m + 2))) ≤ 3 * Real.pi / (2 * m) :=
    (Real.sin_le (by positivity)).trans ((div_le_div_iff₀ hden (by positivity)).mpr
      (by nlinarith [Real.pi_pos]))
  have h2 : Real.sin (Real.pi / (2 * (m + 2))) ≤ Real.pi / (2 * m) :=
    (Real.sin_le (by positivity)).trans ((div_le_div_iff₀ hden (by positivity)).mpr
      (by nlinarith [Real.pi_pos]))
  have hprod := mul_le_mul h1 h2 hsin2_nn (by positivity)
  calc
    4 * Real.sin (3 * Real.pi / (2 * (m + 2))) * Real.sin (Real.pi / (2 * (m + 2)))
      = 4 * (Real.sin (3 * Real.pi / (2 * (m + 2))) * Real.sin (Real.pi / (2 * (m + 2)))) := by ring
    _ ≤ 4 * ((3 * Real.pi / (2 * m)) * (Real.pi / (2 * m))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 3 * Real.pi ^ 2 * (m ^ 2)⁻¹ := by field_simp [hm_pos.ne']; ring

/-! #### Dendrimer Tree $D_{n,k}$ Adjacency Largest Eigenvalue -/

private lemma eval_dendrimerAdjEnd_chebyshev {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (μ : ℝ) :
    let s := Real.sqrt ((k : ℝ) - 1)
    (adjTreeRecPoly k n - adjTreeRecPoly k (n - 2)).eval μ =
      s ^ (n - 1) * (((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (μ / (2 * s)) -
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (μ / (2 * s))) := by
  intro s
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_sq : s ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  rw [Polynomial.eval_sub, eval_adjTreeRecPoly_chebyshev hk n μ,
    eval_adjTreeRecPoly_chebyshev hk (n - 2) μ]
  have hexp1 : s ^ (n + 1) = s ^ (n - 1) * s ^ 2 := by
    rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
  have hexp2 : n - 2 + 1 = n - 1 := by omega
  have hcast : ((n - 2 : ℕ) + 1 : ℤ) = (n : ℤ) - 1 := by omega
  change s ^ (n + 1) * _ - s ^ (n - 2 + 1) * _ = _
  rw [hexp1, hs_sq, hexp2, hcast]; ring

/-- For `2 ≤ n` and `2 ≤ k`, the largest adjacency eigenvalue
`lam₀ = (dendrimerTree n k).adjEigenvalues 0` of `dendrimerTree n k` is the largest real root of
`(k - 1) U_{n+1}(μ / (2 √(k - 1))) = U_{n-1}(μ / (2 √(k - 1)))`. -/
theorem adjEigenvalues_dendrimerTree_zero_isMaxRoot {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    let s := Real.sqrt ((k : ℝ) - 1)
    let lam₀ := (dendrimerTree n k).adjEigenvalues
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩
    ((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (lam₀ / (2 * s)) =
      (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (lam₀ / (2 * s)) ∧
    ∀ μ : ℝ,
      ((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (μ / (2 * s)) =
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (μ / (2 * s)) → μ ≤ lam₀ := by
  intro s lam₀
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  let Q : ℝ[X] := adjTreeRecPoly k n - adjTreeRecPoly k (n - 2)
  have hQ_iff : ∀ μ : ℝ, Q.IsRoot μ ↔
      ((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (μ / (2 * s)) =
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (μ / (2 * s)) := fun μ ↦ by
    rw [Polynomial.IsRoot.def, eval_dendrimerAdjEnd_chebyshev hn hk μ,
      mul_eq_zero, or_iff_right (pow_ne_zero _ hs_pos.ne'), sub_eq_zero]
  have hQ_le_lam₀ : ∀ μ : ℝ, Q.IsRoot μ → μ ≤ lam₀ := fun μ hμ ↦ by
    have hroot : ((dendrimerTree n k).adjMatrix ℝ).charpoly.IsRoot μ := by
      rw [Polynomial.IsRoot.def, charpoly_adjMatrix_dendrimerTree hn hk, Polynomial.eval_mul,
        Polynomial.eval_mul, hμ.eq_zero, zero_mul, zero_mul]
    have hmem := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
    rw [roots_charpoly_adjMatrix_real] at hmem
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hmem
    exact (dendrimerTree n k).adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  refine ⟨(hQ_iff lam₀).mp ?_, fun μ hμ ↦ hQ_le_lam₀ μ ((hQ_iff μ).mpr hμ)⟩
  let θ := Real.pi / ((n : ℝ) + 1)
  let B := 2 * s * Real.cos θ
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hn1_pos
  have hθ_lt_pi : θ < Real.pi :=
    (div_lt_iff₀ hn1_pos).mpr (lt_mul_of_one_lt_right Real.pi_pos (by linarith))
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hQB_neg : Q.eval B < 0 := by
    rw [eval_dendrimerAdjEnd_chebyshev hn hk B]
    have hdiv : B / (2 * s) = Real.cos θ :=
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hs_pos.ne')
    change s ^ (n - 1) * (((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (B / (2 * s))
      - (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (B / (2 * s))) < 0
    rw [hdiv]
    have hUn1 : (Polynomial.Chebyshev.U ℝ (n + 1 : ℤ)).eval (Real.cos θ) = -1 := by
      have h := Polynomial.Chebyshev.U_real_cos θ (n + 1 : ℤ)
      have harg : (((n + 1 : ℤ) : ℝ) + 1) * θ = Real.pi + θ := by
        dsimp only [θ]; push_cast; field_simp [hn1_pos.ne']
      rw [harg, add_comm Real.pi θ, Real.sin_add_pi] at h
      exact mul_right_cancel₀ hsin_pos.ne' (by linear_combination h)
    have hUn_1 : (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cos θ) = 1 := by
      have h := Polynomial.Chebyshev.U_real_cos θ ((n : ℤ) - 1)
      have harg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = Real.pi - θ := by
        dsimp only [θ]; push_cast; field_simp [hn1_pos.ne']; ring
      rw [harg, Real.sin_pi_sub] at h
      exact mul_right_cancel₀ hsin_pos.ne' (by linear_combination h)
    rw [hUn1, hUn_1, show ((k : ℝ) - 1) * (-1) - 1 = -(k : ℝ) by ring]
    have hs_pow : 0 < s ^ (n - 1) := pow_pos hs_pos _
    nlinarith
  have hQ_monic : Q.Monic := by
    have hm1 : (adjTreeRecPoly k n).Monic := adjTreeRecPoly_def k n ▸ monic_treeRecPoly _ _ k n
    have hm2 : (adjTreeRecPoly k (n - 2)).Monic :=
      adjTreeRecPoly_def k (n - 2) ▸ monic_treeRecPoly _ _ k (n - 2)
    refine hm1.sub_of_left ?_
    rw [Polynomial.degree_eq_natDegree hm2.ne_zero, Polynomial.degree_eq_natDegree hm1.ne_zero,
      adjTreeRecPoly_def, adjTreeRecPoly_def, natDegree_treeRecPoly, natDegree_treeRecPoly]
    norm_cast; omega
  have hex_gt_B : ∃ y, Q.IsRoot y ∧ B < y := by
    by_contra! hall
    linarith [Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (fun y hy ↦ lt_of_le_of_ne (hall y hy) fun heq ↦ by rw [heq] at hy; linarith [hy.eq_zero])
      (by rw [hQ_monic.leadingCoeff]; exact zero_le_one)]
  obtain ⟨y, hyQ, hBy⟩ := hex_gt_B
  have hB_lt_lam₀ : B < lam₀ := hBy.trans_le (hQ_le_lam₀ y hyQ)
  have hlam₀_char : ((dendrimerTree n k).adjMatrix ℝ).charpoly.eval lam₀ = 0 :=
    eval_charpoly_adjMatrix_adjEigenvalues (dendrimerTree n k) _
  rw [charpoly_adjMatrix_dendrimerTree hn hk, Polynomial.eval_mul, Polynomial.eval_mul,
    mul_eq_zero, mul_eq_zero] at hlam₀_char
  rcases hlam₀_char with (hQ0 | hpred) | hprod
  · exact hQ0
  · rw [Polynomial.eval_pow] at hpred
    have hle := le_max_of_isRoot_adjTreeRecPoly hk (eq_zero_of_pow_eq_zero hpred)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show (n : ℝ) - 1 + 2 = (n : ℝ) + 1 by ring] at hle
    exact absurd hle (not_le.mpr hB_lt_lam₀)
  · have hprod_le : lam₀ ≤ B := by
      refine (le_of_isRoot_prod_adjTreeRecPoly hk _ hprod).trans
        (mul_le_mul_of_nonneg_left (cos_pi_div_mono ?_ ?_) (by positivity))
      · rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
      · rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
    exact absurd hprod_le (not_le.mpr hB_lt_lam₀)

/-! #### Perron–Frobenius Strict Spectral Gap for the Signless Laplacian -/

private lemma pow_apply_le_of_nonneg_le {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ∀ (m : ℕ) (i j : V), (A ^ m) i j ≤ (B ^ m) i j
  | 0, _, _ => le_rfl
  | m + 1, i, j => by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_mul (pow_apply_le_of_nonneg_le hA hAB m i u)
        (hAB u j) (hA u j)
        ((Matrix.pow_apply_nonneg hA m i u).trans (pow_apply_le_of_nonneg_le hA hAB m i u))

private lemma isIrreducible_signlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.signlessLapMatrix ℝ).IsIrreducible := by
  have hA := hG.isIrreducible_adjMatrix
  have hle : ∀ i j : V, G.adjMatrix ℝ i j ≤ G.signlessLapMatrix ℝ i j := fun i j ↦ by
    rw [signlessLapMatrix_def, Matrix.add_apply]
    by_cases hij : i = j <;> simp [degMatrix, hij]
  rw [Matrix.isIrreducible_iff_exists_pow_pos G.signlessLapMatrix_nonneg]
  intro i j
  obtain ⟨m, hm_pos, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j
  exact ⟨m, hm_pos, hm.trans_le (pow_apply_le_of_nonneg_le hA.nonneg hle m i j)⟩

/-- **Perron–Frobenius strict spectral gap** for the signless Laplacian of any connected finite
simple graph `G` with `2 ≤ Fintype.card V`:
`G.signlessLapEigenvalues ⟨1, _⟩ < G.signlessLapEigenvalues ⟨0, _⟩`. -/
theorem Connected.signlessLapEigenvalues_one_lt_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    signlessLapEigenvalues G ⟨1, lt_of_lt_of_le Nat.one_lt_two hcard⟩ <
      signlessLapEigenvalues G ⟨0, lt_of_lt_of_le Nat.zero_lt_two hcard⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le Nat.one_lt_two hcard)
  have : Nonempty V := inferInstance
  let i₀ : Fin (Fintype.card V) := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hcard⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, lt_of_lt_of_le Nat.one_lt_two hcard⟩
  have hIrr : (G.signlessLapMatrix ℝ).IsIrreducible := isIrreducible_signlessLapMatrix hG
  obtain ⟨r, -, v, hv, hQv⟩ := hIrr.exists_mulVec_eq_smul
  have hmult : (G.signlessLapMatrix ℝ).charpoly.rootMultiplicity r = 1 :=
    hIrr.rootMultiplicity_charpoly_eq_one hv hQv
  obtain ⟨w, hw_nn, hw1, hQw⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  have h0_eq : signlessLapEigenvalues G i₀ = r := by
    rw [signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius G i₀.isLt,
      hIrr.eq_of_mulVec_eq_smul_of_nonneg hv hQv hw_nn hw0 hQw]
  refine lt_of_le_of_ne (signlessLapEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.le_succ 0)))
    fun heq ↦ ?_
  have h1_eq : signlessLapEigenvalues G i₁ = r := heq.trans h0_eq
  have hcount : 2 ≤ Multiset.count r ((G.signlessLapMatrix ℝ).charpoly).roots := by
    have hcard_eq : Multiset.count r ((G.signlessLapMatrix ℝ).charpoly).roots =
        (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦
          r = signlessLapEigenvalues G j)).card := by
      rw [roots_charpoly_signlessLapMatrix_eq_signlessLapEigenvalues,
        Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl
    rw [hcard_eq]
    have h2 : ({i₀, i₁} : Finset (Fin (Fintype.card V))).card = 2 :=
      Finset.card_pair (by simp [i₀, i₁])
    exact h2 ▸ Finset.card_le_card fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · simp [h0_eq]
      · simp [Finset.mem_singleton.mp hj1, h1_eq]
  rw [Polynomial.count_roots, hmult] at hcount; omega

/-- Strict positivity of the signless Laplacian spectral gap on `dendrimerTree n k`
(`1 ≤ n`, `2 ≤ k`). -/
theorem signlessLapSpectralGap_dendrimerTree_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    0 < signlessLapEigenvalues (dendrimerTree n k)
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_dendrimerVertex hn (by omega))⟩ -
    signlessLapEigenvalues (dendrimerTree n k)
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_dendrimerVertex hn (by omega))⟩ :=
  sub_pos.mpr <| Connected.signlessLapEigenvalues_one_lt_zero
    (isTree_dendrimerTree n k).connected (two_le_card_dendrimerVertex hn (by omega))

/-- Strict positivity of the signless Laplacian spectral gap on `betheTree n k`
(`1 ≤ n`, `2 ≤ k`). -/
theorem signlessLapSpectralGap_betheTree_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    0 < signlessLapEigenvalues (betheTree n k)
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_betheVertex hn hk)⟩ -
    signlessLapEigenvalues (betheTree n k)
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_betheVertex hn hk)⟩ :=
  sub_pos.mpr <| Connected.signlessLapEigenvalues_one_lt_zero
    (isTree_betheTree n k).connected (two_le_card_betheVertex hn hk)

end SpectralGap

/-! ### Section 5.2: Layer-Deletion Interlacing and Statement Repair -/

section LayerInterlacing

private lemma dendrimerBranching_pred_eq {n k j : ℕ} (hn : 2 ≤ n) (hj : j < n - 1) :
    dendrimerBranching (n - 1) k j = dendrimerBranching n k j := by
  rw [dendrimerBranching_def, dendrimerBranching_def]
  simp only [show n - 1 ≠ 0 by omega, show n ≠ 0 by omega, ↓reduceIte]
  split_ifs <;> omega

private lemma betheBranching_pred_eq {n k j : ℕ} (hn : 1 ≤ n) (hj : j < n - 1) :
    betheBranching (n - 1) k j = betheBranching n k j := by
  rw [betheBranching_def, betheBranching_def]; simp [hj, show j < n by omega]

/-- Canonical vertex embedding `DendrimerVertex (n - 1) k ↪ DendrimerVertex n k` (`2 ≤ n`) realizing
`dendrimerTree (n - 1) k` by deleting the `n`-th layer of `dendrimerTree n k`. -/
def dendrimerLayerEmb {n k : ℕ} (hn : 2 ≤ n) :
    DendrimerVertex (n - 1) k ↪ DendrimerVertex n k where
  toFun v := ⟨v.1, fun i hi ↦ by
    have hlen := DendrimerVertex.length_le (n - 1) k v
    rw [← dendrimerBranching_pred_eq hn (by omega)]; exact v.2 i hi⟩
  inj' _ _ huv := Subtype.ext (Subtype.mk.inj huv)

theorem dendrimerLayerEmb_def {n k : ℕ} (hn : 2 ≤ n) (v : DendrimerVertex (n - 1) k) :
    (dendrimerLayerEmb hn v).1 = v.1 := rfl

@[simp, grind =]
theorem dendrimerLayerEmb_val {n k : ℕ} (hn : 2 ≤ n) (v : DendrimerVertex (n - 1) k) :
    (dendrimerLayerEmb hn v).1 = v.1 := rfl

/-- Canonical vertex embedding `BetheVertex (n - 1) k ↪ BetheVertex n k` (`1 ≤ n`) realizing
`betheTree (n - 1) k` by deleting the `n`-th layer of `betheTree n k`. -/
def betheLayerEmb {n k : ℕ} (hn : 1 ≤ n) :
    BetheVertex (n - 1) k ↪ BetheVertex n k where
  toFun v := ⟨v.1, fun i hi ↦ by
    have hlen := BetheVertex.length_le (n - 1) k v
    rw [← betheBranching_pred_eq hn (by omega)]; exact v.2 i hi⟩
  inj' _ _ huv := Subtype.ext (Subtype.mk.inj huv)

theorem betheLayerEmb_def {n k : ℕ} (hn : 1 ≤ n) (v : BetheVertex (n - 1) k) :
    (betheLayerEmb hn v).1 = v.1 := rfl

@[simp, grind =]
theorem betheLayerEmb_val {n k : ℕ} (hn : 1 ≤ n) (v : BetheVertex (n - 1) k) :
    (betheLayerEmb hn v).1 = v.1 := rfl

private lemma adj_sphericallySymmetric_emb_iff {deg₁ deg₂ : ℕ → ℕ} {m : ℕ}
    (hlen : ∀ v : SphericallySymmetricVertex deg₁, v.1.length ≤ m)
    (hdeg : ∀ j < m, deg₁ j = deg₂ j)
    (emb : SphericallySymmetricVertex deg₁ ↪ SphericallySymmetricVertex deg₂)
    (hemb : ∀ v, (emb v).1 = v.1) (u v : SphericallySymmetricVertex deg₁) :
    (sphericallySymmetricTree deg₂).Adj (emb u) (emb v) ↔
      (sphericallySymmetricTree deg₁).Adj u v := by
  rw [sphericallySymmetricTree_adj, sphericallySymmetricTree_adj]
  constructor
  · rintro (⟨c, hc, hval⟩ | ⟨c, hc, hval⟩)
    · have hv_eq : v.1 = u.1 ++ [c] := by simpa [hemb] using congrArg Subtype.val hval
      have hlt : u.1.length < m := by
        have := hlen v; rw [hv_eq, List.length_append, List.length_singleton] at this; omega
      exact Or.inl ⟨c, by rwa [hdeg _ hlt, ← hemb], Subtype.ext hv_eq⟩
    · have hu_eq : u.1 = v.1 ++ [c] := by simpa [hemb] using congrArg Subtype.val hval
      have hlt : v.1.length < m := by
        have := hlen u; rw [hu_eq, List.length_append, List.length_singleton] at this; omega
      exact Or.inr ⟨c, by rwa [hdeg _ hlt, ← hemb], Subtype.ext hu_eq⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · have hlt : u.1.length < m := by have := hlen (u.snoc c hc); simp at this; omega
      exact Or.inl ⟨c, by rwa [hemb, ← hdeg _ hlt], Subtype.ext (by simp [hemb])⟩
    · have hlt : v.1.length < m := by have := hlen (v.snoc c hc); simp at this; omega
      exact Or.inr ⟨c, by rwa [hemb, ← hdeg _ hlt], Subtype.ext (by simp [hemb])⟩

private lemma adj_dendrimerTree_dendrimerLayerEmb_iff {n k : ℕ} (hn : 2 ≤ n)
    (u v : DendrimerVertex (n - 1) k) :
    (dendrimerTree n k).Adj (dendrimerLayerEmb hn u) (dendrimerLayerEmb hn v) ↔
      (dendrimerTree (n - 1) k).Adj u v :=
  adj_sphericallySymmetric_emb_iff (DendrimerVertex.length_le (n - 1) k)
    (fun _ hj ↦ dendrimerBranching_pred_eq hn hj) (dendrimerLayerEmb hn)
    (dendrimerLayerEmb_val hn) u v

private lemma adj_betheTree_betheLayerEmb_iff {n k : ℕ} (hn : 1 ≤ n)
    (u v : BetheVertex (n - 1) k) :
    (betheTree n k).Adj (betheLayerEmb hn u) (betheLayerEmb hn v) ↔
      (betheTree (n - 1) k).Adj u v :=
  adj_sphericallySymmetric_emb_iff (BetheVertex.length_le (n - 1) k)
    (fun _ hj ↦ betheBranching_pred_eq hn hj) (betheLayerEmb hn)
    (betheLayerEmb_val hn) u v

/-- For any degree-independent edge and vertex weights `f = fun _ _ ↦ c'` and `g = fun _ ↦ c`
(`2 ≤ n`), restricting `weightedAdjDegMatrix (dendrimerTree n k)` along `dendrimerLayerEmb hn`
recovers `weightedAdjDegMatrix (dendrimerTree (n - 1) k)`. -/
theorem submatrix_weightedAdjDegMatrix_dendrimerLayerEmb {n k : ℕ} (hn : 2 ≤ n) (c' c : ℝ) :
    (weightedAdjDegMatrix (dendrimerTree n k) (fun _ _ ↦ c') (fun _ ↦ c)).submatrix
      (dendrimerLayerEmb hn) (dendrimerLayerEmb hn) =
      weightedAdjDegMatrix (dendrimerTree (n - 1) k) (fun _ _ ↦ c') (fun _ ↦ c) := by
  ext u v
  rw [Matrix.submatrix_apply, weightedAdjDegMatrix_def (dendrimerTree n k),
    weightedAdjDegMatrix_def (dendrimerTree (n - 1) k), Matrix.of_apply, Matrix.of_apply]
  simp only [(dendrimerLayerEmb hn).injective.eq_iff, adj_dendrimerTree_dendrimerLayerEmb_iff hn]

/-- Restricting `(dendrimerTree n k).adjMatrix ℝ` (`2 ≤ n`) along `dendrimerLayerEmb hn` recovers
`(dendrimerTree (n - 1) k).adjMatrix ℝ`. -/
theorem submatrix_adjMatrix_dendrimerLayerEmb {n k : ℕ} (hn : 2 ≤ n) :
    ((dendrimerTree n k).adjMatrix ℝ).submatrix (dendrimerLayerEmb hn) (dendrimerLayerEmb hn) =
      (dendrimerTree (n - 1) k).adjMatrix ℝ := by
  rw [← weightedAdjDegMatrix_const_one_zero, ← weightedAdjDegMatrix_const_one_zero,
    submatrix_weightedAdjDegMatrix_dendrimerLayerEmb hn 1 0]

/-- For any degree-independent edge and vertex weights `f = fun _ _ ↦ c'` and `g = fun _ ↦ c`
(`1 ≤ n`), restricting `weightedAdjDegMatrix (betheTree n k)` along `betheLayerEmb hn` recovers
`weightedAdjDegMatrix (betheTree (n - 1) k)`. -/
theorem submatrix_weightedAdjDegMatrix_betheLayerEmb {n k : ℕ} (hn : 1 ≤ n) (c' c : ℝ) :
    (weightedAdjDegMatrix (betheTree n k) (fun _ _ ↦ c') (fun _ ↦ c)).submatrix
      (betheLayerEmb hn) (betheLayerEmb hn) =
      weightedAdjDegMatrix (betheTree (n - 1) k) (fun _ _ ↦ c') (fun _ ↦ c) := by
  ext u v
  rw [Matrix.submatrix_apply, weightedAdjDegMatrix_def (betheTree n k),
    weightedAdjDegMatrix_def (betheTree (n - 1) k), Matrix.of_apply, Matrix.of_apply]
  simp only [(betheLayerEmb hn).injective.eq_iff, adj_betheTree_betheLayerEmb_iff hn]

/-- Restricting `(betheTree n k).adjMatrix ℝ` (`1 ≤ n`) along `betheLayerEmb hn` recovers
`(betheTree (n - 1) k).adjMatrix ℝ`. -/
theorem submatrix_adjMatrix_betheLayerEmb {n k : ℕ} (hn : 1 ≤ n) :
    ((betheTree n k).adjMatrix ℝ).submatrix (betheLayerEmb hn) (betheLayerEmb hn) =
      (betheTree (n - 1) k).adjMatrix ℝ := by
  rw [← weightedAdjDegMatrix_const_one_zero, ← weightedAdjDegMatrix_const_one_zero,
    submatrix_weightedAdjDegMatrix_betheLayerEmb hn 1 0]

private lemma card_dendrimerVertex_eq_pred_add {n k : ℕ} (hn : 2 ≤ n) :
    Fintype.card (DendrimerVertex n k) =
      Fintype.card (DendrimerVertex (n - 1) k) + k * (k - 1) ^ (n - 1) := by
  rw [card_dendrimerVertex n k, Finset.sum_range_succ, card_dendrimerVertex (n - 1) k,
    show n - 1 + 1 = n by omega, dendrimerLevelCard_eq_mul_pow (by omega) (by omega) le_rfl]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · simp
  · rw [dendrimerLevelCard_eq_mul_pow (by omega) hj_pos hj_lt.le,
      dendrimerLevelCard_eq_mul_pow (by omega) hj_pos (by omega)]

/-- Deleting the `n`-th layer of `dendrimerTree n k` (`2 ≤ n`) removes exactly
`N_0 = k * (k - 1) ^ (n - 1)` pendant vertices. -/
theorem card_dendrimerVertex_sub_pred {n k : ℕ} (hn : 2 ≤ n) :
    Fintype.card (DendrimerVertex n k) - Fintype.card (DendrimerVertex (n - 1) k) =
      k * (k - 1) ^ (n - 1) := by
  rw [card_dendrimerVertex_eq_pred_add hn, Nat.add_sub_cancel_left]

private lemma card_betheVertex_eq_pred_add {n k : ℕ} (hn : 1 ≤ n) :
    Fintype.card (BetheVertex n k) = Fintype.card (BetheVertex (n - 1) k) + (k - 1) ^ n := by
  rw [card_betheVertex n k, Finset.sum_range_succ, card_betheVertex (n - 1) k,
    show n - 1 + 1 = n by omega]

/-- Deleting the `n`-th layer of `betheTree n k` (`1 ≤ n`) removes exactly `N'_0 = (k - 1) ^ n`
pendant vertices. -/
theorem card_betheVertex_sub_pred {n k : ℕ} (hn : 1 ≤ n) :
    Fintype.card (BetheVertex n k) - Fintype.card (BetheVertex (n - 1) k) = (k - 1) ^ n := by
  rw [card_betheVertex_eq_pred_add hn, Nat.add_sub_cancel_left]

private lemma eigenvalues₀_congr {α : Type*} [Fintype α] [DecidableEq α] {M₁ M₂ : Matrix α α ℝ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (hM : M₁ = M₂) :
    h₁.eigenvalues₀ = h₂.eigenvalues₀ := by subst hM; rfl

/-- **Cauchy interlacing** for degree-independent `weightedAdjDegMatrix (fun _ _ ↦ c') (fun _ ↦ c)`
under deleting the `n`-th layer of `dendrimerTree n k` (`2 ≤ n`), with exact lower-index shift
`k * (k - 1) ^ (n - 1)`. -/
theorem interlaces_weightedAdjDegMatrix_dendrimerLayerEmb {n k : ℕ} (hn : 2 ≤ n) (c' c : ℝ)
    (i : Fin (Fintype.card (DendrimerVertex (n - 1) k))) :
    let hFull := isHermitian_weightedAdjDegMatrix (dendrimerTree n k)
      (f := fun _ _ ↦ c') (fun _ ↦ c) (fun _ _ ↦ rfl)
    let hSub := isHermitian_weightedAdjDegMatrix (dendrimerTree (n - 1) k)
      (f := fun _ _ ↦ c') (fun _ ↦ c) (fun _ _ ↦ rfl)
    hFull.eigenvalues₀ ⟨i.val + k * (k - 1) ^ (n - 1), by
      rw [card_dendrimerVertex_eq_pred_add hn]; exact Nat.add_lt_add_right i.isLt _⟩ ≤
      hSub.eigenvalues₀ i ∧
    hSub.eigenvalues₀ i ≤ hFull.eigenvalues₀
      ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_embedding (dendrimerLayerEmb hn))⟩ := by
  intro hFull hSub
  rw [eigenvalues₀_congr hSub (hFull.submatrix (dendrimerLayerEmb hn))
    (submatrix_weightedAdjDegMatrix_dendrimerLayerEmb hn c' c).symm]
  refine ⟨le_trans (le_of_eq ?_)
    (hFull.eigenvalues₀_le_eigenvalues₀_submatrix (dendrimerLayerEmb hn) i),
    hFull.eigenvalues₀_submatrix_le (dendrimerLayerEmb hn) i⟩
  congr 1; ext; simp [card_dendrimerVertex_sub_pred hn]

/-- Upper Cauchy interlacing inequality `λ_i(A(D_{n-1,k})) ≤ λ_i(A(D_{n,k}))` (`2 ≤ n`). -/
theorem adjEigenvalues_dendrimerTree_pred_le {n k : ℕ} (hn : 2 ≤ n)
    (i : Fin (Fintype.card (DendrimerVertex (n - 1) k))) :
    (dendrimerTree (n - 1) k).adjEigenvalues i ≤ (dendrimerTree n k).adjEigenvalues
      ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_embedding (dendrimerLayerEmb hn))⟩ := by
  simpa [adjEigenvalues_def, weightedAdjDegMatrix_const_one_zero] using
    (interlaces_weightedAdjDegMatrix_dendrimerLayerEmb hn 1 0 i).2

/-- Sharp lower Cauchy interlacing inequality
`λ_{i + k (k - 1)^(n - 1)}(A(D_{n,k})) ≤ λ_i(A(D_{n-1,k}))` (`2 ≤ n`). -/
theorem le_adjEigenvalues_dendrimerTree_pred {n k : ℕ} (hn : 2 ≤ n)
    (i : Fin (Fintype.card (DendrimerVertex (n - 1) k))) :
    (dendrimerTree n k).adjEigenvalues ⟨i.val + k * (k - 1) ^ (n - 1), by
      rw [card_dendrimerVertex_eq_pred_add hn]; exact Nat.add_lt_add_right i.isLt _⟩ ≤
      (dendrimerTree (n - 1) k).adjEigenvalues i := by
  simpa [adjEigenvalues_def, weightedAdjDegMatrix_const_one_zero] using
    (interlaces_weightedAdjDegMatrix_dendrimerLayerEmb hn 1 0 i).1

/-- Upper Cauchy interlacing inequality `λ_i(A(B_{n-1,k})) ≤ λ_i(A(B_{n,k}))` (`1 ≤ n`). -/
theorem adjEigenvalues_betheTree_pred_le {n k : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (BetheVertex (n - 1) k))) :
    (betheTree (n - 1) k).adjEigenvalues i ≤ (betheTree n k).adjEigenvalues
      ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_embedding (betheLayerEmb hn))⟩ := by
  rw [adjEigenvalues_def, adjEigenvalues_def,
    eigenvalues₀_congr (betheTree (n - 1) k).isHermitian_adjMatrix_real
      ((betheTree n k).isHermitian_adjMatrix_real.submatrix (betheLayerEmb hn))
      (submatrix_adjMatrix_betheLayerEmb hn).symm]
  exact (betheTree n k).isHermitian_adjMatrix_real.eigenvalues₀_submatrix_le (betheLayerEmb hn) i

/-- Sharp lower Cauchy interlacing inequality
`λ_{i + (k - 1)^n}(A(B_{n,k})) ≤ λ_i(A(B_{n-1,k}))` (`1 ≤ n`). -/
theorem le_adjEigenvalues_betheTree_pred {n k : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (BetheVertex (n - 1) k))) :
    (betheTree n k).adjEigenvalues ⟨i.val + (k - 1) ^ n, by
      rw [card_betheVertex_eq_pred_add hn]; exact Nat.add_lt_add_right i.isLt _⟩ ≤
      (betheTree (n - 1) k).adjEigenvalues i := by
  rw [adjEigenvalues_def, adjEigenvalues_def,
    eigenvalues₀_congr (betheTree (n - 1) k).isHermitian_adjMatrix_real
      ((betheTree n k).isHermitian_adjMatrix_real.submatrix (betheLayerEmb hn))
      (submatrix_adjMatrix_betheLayerEmb hn).symm]
  refine le_trans (le_of_eq ?_)
    ((betheTree n k).isHermitian_adjMatrix_real.eigenvalues₀_le_eigenvalues₀_submatrix
      (betheLayerEmb hn) i)
  congr 1; ext; simp [card_betheVertex_sub_pred hn]

/-- At `k = 2` (`1 ≤ n`), deleting the outermost layer of `betheTree n 2` deletes `(2 - 1) ^ n = 1`
vertex, recovering single-step `i + 1` Cauchy interlacing. -/
theorem adjEigenvalues_betheTree_two_interlace {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (BetheVertex (n - 1) 2))) :
    (betheTree n 2).adjEigenvalues ⟨i.val + 1, by
      have h := card_betheVertex_eq_pred_add (k := 2) hn
      simp only [Nat.reduceSub, one_pow] at h; omega⟩ ≤ (betheTree (n - 1) 2).adjEigenvalues i ∧
    (betheTree (n - 1) 2).adjEigenvalues i ≤ (betheTree n 2).adjEigenvalues
      ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_embedding (betheLayerEmb hn))⟩ :=
  ⟨by simpa using le_adjEigenvalues_betheTree_pred (k := 2) hn i,
    adjEigenvalues_betheTree_pred_le hn i⟩

/-! #### Section 5.2 Counterexamples: Shift-One Refutation and $L^+(D_{2,2})$ -/

private lemma poly_X_add_C_ne_zero (a : ℝ) : (Polynomial.X + Polynomial.C a : ℝ[X]) ≠ 0 := by
  have h := Polynomial.X_sub_C_ne_zero (-a); rwa [map_neg, sub_neg_eq_add] at h

private lemma poly_X_sub_mul_add_sqrt {c : ℝ} (hc : 0 ≤ c) :
    (Polynomial.X - Polynomial.C (Real.sqrt c)) *
      (Polynomial.X + Polynomial.C (Real.sqrt c)) = Polynomial.X ^ 2 - Polynomial.C c := by
  rw [show (Polynomial.X - Polynomial.C (Real.sqrt c)) *
    (Polynomial.X + Polynomial.C (Real.sqrt c)) =
    Polynomial.X ^ 2 - Polynomial.C (Real.sqrt c) ^ 2 by ring, ← map_pow, Real.sq_sqrt hc]

private lemma adjTreeRecPoly_three_zero : adjTreeRecPoly 3 0 = Polynomial.X := by
  rw [adjTreeRecPoly_def, treeRecPoly_zero]; simp
private lemma adjTreeRecPoly_three_one : adjTreeRecPoly 3 1 = Polynomial.X ^ 2 - 2 := by
  rw [adjTreeRecPoly_def, treeRecPoly_one, adjWeight_def]; norm_num; simp only [map_ofNat]; ring
private lemma adjTreeRecPoly_three_two :
    adjTreeRecPoly 3 2 = Polynomial.X ^ 3 - 4 * Polynomial.X := by
  rw [adjTreeRecPoly_def, treeRecPoly_add_two, ← adjTreeRecPoly_def, ← adjTreeRecPoly_def,
    adjTreeRecPoly_three_one, adjTreeRecPoly_three_zero, adjWeight_def]
  norm_num; simp only [map_ofNat]; ring
private lemma adjTreeRecPoly_three_three :
    adjTreeRecPoly 3 3 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 4 := by
  rw [adjTreeRecPoly_def]; change treeRecPoly adjWeight 0 3 (1 + 2) = _
  rw [treeRecPoly_add_two, ← adjTreeRecPoly_def, ← adjTreeRecPoly_def,
    adjTreeRecPoly_three_two, adjTreeRecPoly_three_one, adjWeight_def]
  norm_num; simp only [map_ofNat]; ring

/-- Second largest adjacency eigenvalue of `dendrimerTree 2 3`: `λ_2(A(D_{2,3})) = √2`. -/
theorem adjEigenvalues_dendrimerTree_two_three_one :
    (dendrimerTree 2 3).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ =
      Real.sqrt 2 := by
  let R : ℝ[X] := (Polynomial.X + Polynomial.C (Real.sqrt 5)) *
    (Polynomial.X + Polynomial.C (Real.sqrt 2)) ^ 2 * Polynomial.X ^ 4
  have hchar : ((dendrimerTree 2 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
        ((Polynomial.X - Polynomial.C (Real.sqrt 2)) ^ 2 * R) := by
    rw [charpoly_adjMatrix_dendrimerTree (by omega) (by omega), Finset.prod_range_one]
    simp only [Nat.reduceSub, pow_zero, mul_one, adjTreeRecPoly_three_two,
      adjTreeRecPoly_three_one, adjTreeRecPoly_three_zero]; dsimp only [R]
    have hrearr : (Polynomial.X - Polynomial.C (Real.sqrt 5)) *
        ((Polynomial.X - Polynomial.C (Real.sqrt 2)) ^ 2 *
          ((Polynomial.X + Polynomial.C (Real.sqrt 5)) *
            (Polynomial.X + Polynomial.C (Real.sqrt 2)) ^ 2 * Polynomial.X ^ 4)) =
        ((Polynomial.X - Polynomial.C (Real.sqrt 5)) *
          (Polynomial.X + Polynomial.C (Real.sqrt 5))) *
          ((Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X + Polynomial.C (Real.sqrt 2))) ^ 2 * Polynomial.X ^ 4 := by ring
    rw [hrearr, poly_X_sub_mul_add_sqrt (by norm_num), poly_X_sub_mul_add_sqrt (by norm_num)]
    simp only [map_ofNat]; ring
  have hlt : Real.sqrt 2 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR0 : R ≠ 0 := mul_ne_zero (mul_ne_zero (poly_X_add_C_ne_zero _)
    (pow_ne_zero 2 (poly_X_add_C_ne_zero _))) (pow_ne_zero 4 Polynomial.X_ne_zero)
  have hR_lt : ∀ x, R.IsRoot x → x < Real.sqrt 2 := fun x hx ↦ by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Polynomial.IsRoot.def, R, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hx
    rcases hx with (hx5 | hx2) | rfl <;> linarith
  rw [adjEigenvalues_def]
  exact (Matrix.eigenvalues₀_eq_of_charpoly_eq_mul_pow
    (dendrimerTree 2 3).isHermitian_adjMatrix_real hlt hR0 hchar hR_lt).2 1 _ le_rfl (by omega)

/-- Third largest adjacency eigenvalue of `dendrimerTree 3 3`: `λ_3(A(D_{3,3})) = 2`. -/
theorem adjEigenvalues_dendrimerTree_three_three_two :
    (dendrimerTree 3 3).adjEigenvalues
      ⟨2, lt_of_lt_of_le (by decide : 2 < 3)
        (three_le_card_dendrimerVertex (by omega) (by omega))⟩ = 2 := by
  let R : ℝ[X] :=
    (Polynomial.X + Polynomial.C (Real.sqrt 6)) * (Polynomial.X ^ 2 - 1) *
      (Polynomial.X + Polynomial.C 2) ^ 2 * Polynomial.X ^ 8 *
      (Polynomial.X ^ 2 - Polynomial.C 2) ^ 3
  have hchar : ((dendrimerTree 3 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 6)) *
        ((Polynomial.X - Polynomial.C 2) ^ 2 * R) := by
    rw [charpoly_adjMatrix_dendrimerTree (by omega) (by omega), Finset.prod_range_succ,
      Finset.prod_range_one]
    simp only [Nat.reduceSub, pow_one, mul_one, pow_zero, adjTreeRecPoly_three_zero,
      adjTreeRecPoly_three_one, adjTreeRecPoly_three_two, adjTreeRecPoly_three_three]
    dsimp only [R]
    have hexpand : (Polynomial.X - Polynomial.C (Real.sqrt 6)) *
        ((Polynomial.X - Polynomial.C 2) ^ 2 *
          ((Polynomial.X + Polynomial.C (Real.sqrt 6)) * (Polynomial.X ^ 2 - 1) *
            (Polynomial.X + Polynomial.C 2) ^ 2 * Polynomial.X ^ 8 *
            (Polynomial.X ^ 2 - Polynomial.C 2) ^ 3)) =
        ((Polynomial.X - Polynomial.C (Real.sqrt 6)) *
          (Polynomial.X + Polynomial.C (Real.sqrt 6))) *
          (Polynomial.X ^ 2 - 1) * (Polynomial.X - Polynomial.C 2) ^ 2 *
          (Polynomial.X + Polynomial.C 2) ^ 2 * Polynomial.X ^ 8 *
          (Polynomial.X ^ 2 - Polynomial.C 2) ^ 3 := by ring
    rw [hexpand, poly_X_sub_mul_add_sqrt (by norm_num)]; simp only [map_ofNat]; ring
  have hlt : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR0 : R ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (poly_X_add_C_ne_zero _)
    (fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; norm_num at this))
    (pow_ne_zero 2 (poly_X_add_C_ne_zero 2))) (pow_ne_zero 8 Polynomial.X_ne_zero))
    (pow_ne_zero 3 (fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; norm_num at this))
  have hR_lt : ∀ x, R.IsRoot x → x < 2 := fun x hx ↦ by
    have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Polynomial.IsRoot.def, R, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hx
    rcases hx with (((hx6 | hx1) | hx2) | rfl) | hsq2 <;> nlinarith
  rw [adjEigenvalues_def]
  exact (Matrix.eigenvalues₀_eq_of_charpoly_eq_mul_pow
    (dendrimerTree 3 3).isHermitian_adjMatrix_real hlt hR0 hchar hR_lt).2 2 _ (by omega) le_rfl

/-- **Layer-deletion shift-one counterexample** on `D_{3,3} → D_{2,3}` (`N_0 = 12`):
`λ_2(A(D_{2,3})) = √2 < 2 = λ_3(A(D_{3,3}))` (in 0-based indexing `⟨1, _⟩` vs `⟨2, _⟩`),
confirming that the Cauchy interlacing lower index shifts by `N_0 = k * (k - 1) ^ (n - 1)` rather
than `1` when `N_0 > 1`. -/
theorem erratum_layer_interlace_shift_one_counterexample :
    (dendrimerTree 2 3).adjEigenvalues
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ <
    (dendrimerTree 3 3).adjEigenvalues
      ⟨2, lt_of_lt_of_le (by decide : 2 < 3)
        (three_le_card_dendrimerVertex (by omega) (by omega))⟩ := by
  rw [adjEigenvalues_dendrimerTree_two_three_one, adjEigenvalues_dendrimerTree_three_three_two,
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Non-principal-submatrix witness for degree-dependent matrices under layer deletion: restricting
`(dendrimerTree 2 2).signlessLapMatrix ℝ` to the vertices of `dendrimerTree 1 2` does not equal
`(dendrimerTree 1 2).signlessLapMatrix ℝ`, because depth-`1` vertices have degree `2` in `D_{2,2}`
and degree `1` in `D_{1,2}`. -/
theorem submatrix_signlessLapMatrix_dendrimerLayerEmb_two_two_ne :
    ((dendrimerTree 2 2).signlessLapMatrix ℝ).submatrix
      (dendrimerLayerEmb (n := 2) (k := 2) le_rfl) (dendrimerLayerEmb le_rfl) ≠
      (dendrimerTree 1 2).signlessLapMatrix ℝ := by
  intro heq
  let v : DendrimerVertex 1 2 :=
    (SphericallySymmetricVertex.root _).snoc 0 (by simp [dendrimerBranching_def])
  have hv_entry := congrArg (fun M ↦ M v v) heq
  rw [Matrix.submatrix_apply, signlessLapMatrix_apply_eq, signlessLapMatrix_apply_eq,
    degree_dendrimerTree_of_lt (n := 2) (k := 2) (by omega) le_rfl (by simp [v]),
    degree_dendrimerTree_of_eq (n := 1) le_rfl (by simp [v])] at hv_entry
  norm_num at hv_entry

end LayerInterlacing

/-! ### Section 5.3: Non-Interlacing Under Changing the Branching Parameter -/

section BranchingNonInterlacing

private lemma charpoly_signlessLapMatrix_dendrimerTree_two_three_factored :
    let R : ℝ[X] := Polynomial.X * (Polynomial.X - Polynomial.C 2) *
      (Polynomial.X - Polynomial.C (2 - Real.sqrt 3)) ^ 2 * (Polynomial.X - Polynomial.C 1) ^ 3
    ((dendrimerTree 2 3).signlessLapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 5) *
        ((Polynomial.X - Polynomial.C (2 + Real.sqrt 3)) ^ 2 * R) ∧
      R ≠ 0 ∧ ∀ x, R.IsRoot x → x < 2 + Real.sqrt 3 := by
  intro R
  have hP0 : lapTreeRecPoly 3 0 = Polynomial.X - 1 := by
    rw [lapTreeRecPoly_def, treeRecPoly_zero]; norm_num
  have hP1 : lapTreeRecPoly 3 1 = Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
    rw [lapTreeRecPoly_def, treeRecPoly_one]
    simp only [id_eq, Nat.cast_ofNat]; norm_num; simp only [map_ofNat]; ring
  have hP2 : lapTreeRecPoly 3 2 =
      Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 11 * Polynomial.X - 1 := by
    rw [lapTreeRecPoly_def, treeRecPoly_add_two, ← lapTreeRecPoly_def, ← lapTreeRecPoly_def,
      hP1, hP0]; simp only [id_eq, Nat.cast_ofNat]; norm_num; simp only [map_ofNat]; ring
  have hquad : (Polynomial.X - Polynomial.C (2 + Real.sqrt 3)) *
      (Polynomial.X - Polynomial.C (2 - Real.sqrt 3)) =
      Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
    rw [map_add, map_sub, map_ofNat, show (Polynomial.X - (2 + Polynomial.C (Real.sqrt 3))) *
      (Polynomial.X - (2 - Polynomial.C (Real.sqrt 3))) =
      Polynomial.X ^ 2 - 4 * Polynomial.X + 4 - Polynomial.C (Real.sqrt 3) ^ 2 by ring,
      ← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]; ring
  refine ⟨?_, mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
    (Polynomial.X_sub_C_ne_zero 2)) (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (2 - Real.sqrt 3))))
    (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero 1)), fun x hx ↦ ?_⟩
  · rw [charpoly_signlessLapMatrix_dendrimerTree (by omega) (by omega), Finset.prod_range_one]
    simp only [Nat.reduceSub, pow_zero, mul_one, hP0, hP1, hP2]; dsimp only [R]
    have hrearr : (Polynomial.X - Polynomial.C 5) *
        ((Polynomial.X - Polynomial.C (2 + Real.sqrt 3)) ^ 2 *
          (Polynomial.X * (Polynomial.X - Polynomial.C 2) *
            (Polynomial.X - Polynomial.C (2 - Real.sqrt 3)) ^ 2 *
            (Polynomial.X - Polynomial.C 1) ^ 3)) =
        (Polynomial.X * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5)) *
          ((Polynomial.X - Polynomial.C (2 + Real.sqrt 3)) *
            (Polynomial.X - Polynomial.C (2 - Real.sqrt 3))) ^ 2 *
          (Polynomial.X - Polynomial.C 1) ^ 3 := by ring
    rw [hrearr, hquad]; simp only [map_ofNat, map_one]; ring
  · have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Polynomial.IsRoot.def, R, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hx
    rcases hx with ((rfl | hx2) | hx3) | hx1 <;> linarith

private lemma two_add_sqrt_three_lt_five : 2 + Real.sqrt 3 < 5 := by
  have h : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Largest signless Laplacian eigenvalue of `dendrimerTree 2 3`: `λ_1(L^+(D_{2,3})) = 5`. -/
theorem signlessLapEigenvalues_dendrimerTree_two_three_zero :
    signlessLapEigenvalues (dendrimerTree 2 3)
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ =
      5 := by
  obtain ⟨hchar, hR0, hR_lt⟩ := charpoly_signlessLapMatrix_dendrimerTree_two_three_factored
  rw [signlessLapEigenvalues_def]
  exact (Matrix.eigenvalues₀_eq_of_charpoly_eq_mul_pow
    ((dendrimerTree 2 3).isHermitian_signlessLapMatrix ℝ)
    two_add_sqrt_three_lt_five hR0 hchar hR_lt).1 _

/-- Second largest signless Laplacian eigenvalue of `dendrimerTree 2 3`:
`λ_2(L^+(D_{2,3})) = 2 + √3`. -/
theorem signlessLapEigenvalues_dendrimerTree_two_three_one :
    signlessLapEigenvalues (dendrimerTree 2 3)
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ =
      2 + Real.sqrt 3 := by
  obtain ⟨hchar, hR0, hR_lt⟩ := charpoly_signlessLapMatrix_dendrimerTree_two_three_factored
  rw [signlessLapEigenvalues_def]
  exact (Matrix.eigenvalues₀_eq_of_charpoly_eq_mul_pow
    ((dendrimerTree 2 3).isHermitian_signlessLapMatrix ℝ)
    two_add_sqrt_three_lt_five hR0 hchar hR_lt).2 1 _ le_rfl (by omega)

/-- Largest signless Laplacian eigenvalue of `dendrimerTree 2 2`:
`λ_1(L^+(D_{2,2})) = (5 + √5) / 2`. -/
theorem signlessLapEigenvalues_dendrimerTree_two_two_zero :
    signlessLapEigenvalues (dendrimerTree 2 2)
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ =
      (5 + Real.sqrt 5) / 2 := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hP0 : lapTreeRecPoly 2 0 = Polynomial.X - 1 := by
    rw [lapTreeRecPoly_def, treeRecPoly_zero]; norm_num
  have hP1 : lapTreeRecPoly 2 1 = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by
    rw [lapTreeRecPoly_def, treeRecPoly_one]
    simp only [id_eq, Nat.cast_ofNat]; norm_num; simp only [map_ofNat]; ring
  have hP2 : lapTreeRecPoly 2 2 =
      Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1 := by
    rw [lapTreeRecPoly_def, treeRecPoly_add_two, ← lapTreeRecPoly_def, ← lapTreeRecPoly_def,
      hP1, hP0]; simp only [id_eq, Nat.cast_ofNat]; norm_num; simp only [map_ofNat]; ring
  have hchar : ((dendrimerTree 2 2).signlessLapMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - 5 * Polynomial.X + 5) *
        (Polynomial.X ^ 2 - 3 * Polynomial.X + 1) := by
    rw [charpoly_signlessLapMatrix_dendrimerTree (by omega) (by omega), Finset.prod_range_one]
    simp only [Nat.reduceSub, mul_zero, pow_zero, mul_one, pow_one, hP0, hP1, hP2]; ring
  rw [signlessLapEigenvalues_def]
  refine Matrix.IsHermitian.eigenvalues₀_zero_eq_of_isRoot_of_le
    ((dendrimerTree 2 2).isHermitian_signlessLapMatrix ℝ) _ ?_ fun x hx ↦ ?_
  · rw [Polynomial.IsRoot.def, hchar]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    rw [show ((5 + Real.sqrt 5) / 2) ^ 2 - 5 * ((5 + Real.sqrt 5) / 2) + 5 = 0 by
      nlinarith [hs5_sq], mul_zero, zero_mul]
  · rw [Polynomial.IsRoot.def, hchar] at hx
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one, mul_eq_zero] at hx
    rcases hx with (rfl | hx5) | hx3
    · linarith
    · rcases mul_eq_zero.mp (show (x - (5 + Real.sqrt 5) / 2) * (x - (5 - Real.sqrt 5) / 2) = 0 by
        nlinarith [hs5_sq, hx5]) with h1 | h2 <;> linarith
    · rcases mul_eq_zero.mp (show (x - (3 + Real.sqrt 5) / 2) * (x - (3 - Real.sqrt 5) / 2) = 0 by
        nlinarith [hs5_sq, hx3]) with h1 | h2 <;> linarith

/-- **Branching-parameter non-interlacing** on `D_{2,3}` and `D_{2,2}`:
`λ_1(L^+(D_{2,2})) = (5 + √5) / 2 < 2 + √3 = λ_2(L^+(D_{2,3}))`, refuting
`λ_2(L^+(D_{2,3})) ≤ λ_1(L^+(D_{2,2}))`. -/
theorem signlessLapEigenvalues_dendrimerTree_two_two_zero_lt_two_three_one :
    signlessLapEigenvalues (dendrimerTree 2 2)
      ⟨0, lt_of_lt_of_le Nat.zero_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ <
    signlessLapEigenvalues (dendrimerTree 2 3)
      ⟨1, lt_of_lt_of_le Nat.one_lt_two (two_le_card_dendrimerVertex (by omega) (by omega))⟩ := by
  rw [signlessLapEigenvalues_dendrimerTree_two_two_zero,
    signlessLapEigenvalues_dendrimerTree_two_three_one]
  have hs5_lt_3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (1 + Real.sqrt 5) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      hs5_lt_3]
  nlinarith [hsq, Real.sqrt_nonneg 3, Real.sqrt_nonneg 5]

end BranchingNonInterlacing

end SimpleGraph

end Papers.arxiv_2610_10107
