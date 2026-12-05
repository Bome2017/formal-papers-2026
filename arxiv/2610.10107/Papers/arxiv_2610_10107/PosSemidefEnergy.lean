module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik,
   "A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
   Trees", arXiv:2610.10107 (v1), https://arxiv.org/abs/2610.10107. Original paper copyright (c)
   2026 Metrose Metsidik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Papers.arxiv_2610_10107.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Positive Semidefiniteness, Gershgorin Criteria, and Energy Equalities

This module formalizes Section 4.1 ("Positive semidefiniteness and energy equalities") of
`arXiv:2610.10107v1`:

1. **Gershgorin's theorem (`Matrix`)**: packages `Matrix.gershgorin_union_and_isolated` and
   `Matrix.gershgorin_union_and_isolated_with_multiplicity` from
   `PaperLib.LinearAlgebra.Matrix.GershgorinDisc`.
2. **Trace-energy inequality and equality criterion (`Matrix`)**: proves
   `Matrix.IsHermitian.abs_trace_le_energy`, `Matrix.IsHermitian.energy_eq_abs_trace_iff`,
   `Matrix.PosSemidef.energy_eq_trace`, and `Matrix.PosSemidef.charpolyEnergy_eq_trace`.
3. **Gershgorin positive-semidefiniteness criterion (`SimpleGraph`)**: proves
   `SimpleGraph.posSemidef_weightedAdjDegMatrix_of_gershgorin`,
   `SimpleGraph.energy_weightedAdjDegMatrix_eq_trace_of_gershgorin`,
   `SimpleGraph.energy_weightedAdjDegMatrix_eq_sum_of_gershgorin`, and
   `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_eq_sum_of_gershgorin`.
4. **Explicit trace formulas for $D_{n,k}$ and $B_{n,k}$ (`SimpleGraph`)**: proves closed-form
   traces of `weightedAdjDegMatrix f g` on `dendrimerTree n k` and `betheTree n k` for `3 ≤ k`
   and for `k = 2` (`1 ≤ n`).
5. **Energy equalities, bipartite cospectrality, tree specializations, and zero-trace matrices
   (`SimpleGraph`)**: proves `energy` and `charpolyEnergy` formulas for `signlessLapMatrix`,
   `lapMatrix`, and `aAlphaMatrix` (`1 / 2 ≤ α`), bipartite `L` / `L⁺` cospectrality
   `SimpleGraph.IsBipartite.charpoly_lapMatrix_eq_signlessLapMatrix` and
   `SimpleGraph.IsBipartite.energy_lapMatrix_eq_signlessLapMatrix`, closed-form tree energies on
   `dendrimerTree n k` and `betheTree n k`, and zero-trace identities for the adjacency, Randić,
   ABC, and Sombor matrices.

## Main declarations

- `Matrix.gershgorin_union_and_isolated`,
  `Matrix.gershgorin_union_and_isolated_with_multiplicity`.
- `Matrix.IsHermitian.abs_trace_le_energy`, `Matrix.IsHermitian.energy_eq_abs_trace_iff`,
  `Matrix.PosSemidef.energy_eq_trace`, `Matrix.PosSemidef.charpolyEnergy_eq_trace`.
- `SimpleGraph.posSemidef_weightedAdjDegMatrix_of_gershgorin`,
  `SimpleGraph.energy_weightedAdjDegMatrix_eq_trace_of_gershgorin`,
  `SimpleGraph.energy_weightedAdjDegMatrix_eq_sum_of_gershgorin`,
  `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_eq_sum_of_gershgorin`.
- `SimpleGraph.trace_weightedAdjDegMatrix_dendrimerTree`,
  `SimpleGraph.trace_weightedAdjDegMatrix_betheTree`,
  `SimpleGraph.trace_weightedAdjDegMatrix_dendrimerTree_two`,
  `SimpleGraph.trace_weightedAdjDegMatrix_betheTree_two`.
- `SimpleGraph.energy_signlessLapMatrix`, `SimpleGraph.charpolyEnergy_signlessLapMatrix`,
  `SimpleGraph.energy_lapMatrix`, `SimpleGraph.charpolyEnergy_lapMatrix`,
  `SimpleGraph.IsBipartite.charpoly_lapMatrix_eq_signlessLapMatrix`,
  `SimpleGraph.IsBipartite.energy_lapMatrix_eq_signlessLapMatrix`,
  `SimpleGraph.posSemidef_aAlphaMatrix`, `SimpleGraph.energy_aAlphaMatrix`,
  `SimpleGraph.charpolyEnergy_aAlphaMatrix`, `SimpleGraph.energy_aAlphaMatrix_eq_trace`,
  `SimpleGraph.energy_aAlphaMatrix_eq_alpha_mul_sum_degree`,
  `SimpleGraph.energy_aAlphaMatrix_half`.
- `SimpleGraph.energy_signlessLapMatrix_dendrimerTree`,
  `SimpleGraph.energy_lapMatrix_dendrimerTree`, `SimpleGraph.energy_aAlphaMatrix_dendrimerTree`,
  `SimpleGraph.energy_signlessLapMatrix_betheTree`, `SimpleGraph.energy_lapMatrix_betheTree`,
  `SimpleGraph.energy_aAlphaMatrix_betheTree`, `SimpleGraph.trace_weightedAdjDegMatrix_adjMatrix`,
  `SimpleGraph.trace_weightedAdjDegMatrix_randic`, `SimpleGraph.trace_weightedAdjDegMatrix_abc`,
  `SimpleGraph.trace_weightedAdjDegMatrix_sombor`.

## Source correspondence

Corresponds to Section 4.1 ("Positive semidefiniteness and energy equalities") of
`arXiv:2610.10107v1`:
- `\label{thm:gershgorin}`: `Matrix.gershgorin_union_and_isolated`,
  `Matrix.gershgorin_union_and_isolated_with_multiplicity`.
- Trace-energy inequality (`|tr(A)| ≤ E(A)` and same-sign equality criterion):
  `Matrix.IsHermitian.abs_trace_le_energy`, `Matrix.IsHermitian.energy_eq_abs_trace_iff`,
  `Matrix.PosSemidef.energy_eq_trace`, `Matrix.PosSemidef.charpolyEnergy_eq_trace`.
- `\label{prop:psd}`: `SimpleGraph.posSemidef_weightedAdjDegMatrix_of_gershgorin`,
  `SimpleGraph.energy_weightedAdjDegMatrix_eq_trace_of_gershgorin`,
  `SimpleGraph.energy_weightedAdjDegMatrix_eq_sum_of_gershgorin`,
  `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_eq_sum_of_gershgorin`.
- Explicit trace formulas for $D_{n,k}$ and $B_{n,k}$ (`k ≥ 3` and `k = 2`):
  `SimpleGraph.trace_weightedAdjDegMatrix_dendrimerTree`,
  `SimpleGraph.trace_weightedAdjDegMatrix_betheTree`,
  `SimpleGraph.trace_weightedAdjDegMatrix_dendrimerTree_two`,
  `SimpleGraph.trace_weightedAdjDegMatrix_betheTree_two`.
- `\label{cor:energy-eq}`: `SimpleGraph.energy_signlessLapMatrix`,
  `SimpleGraph.charpolyEnergy_signlessLapMatrix`, `SimpleGraph.energy_lapMatrix`,
  `SimpleGraph.charpolyEnergy_lapMatrix`,
  `SimpleGraph.IsBipartite.charpoly_lapMatrix_eq_signlessLapMatrix`,
  `SimpleGraph.IsBipartite.energy_lapMatrix_eq_signlessLapMatrix`,
  `SimpleGraph.posSemidef_aAlphaMatrix`, `SimpleGraph.energy_aAlphaMatrix`,
  `SimpleGraph.charpolyEnergy_aAlphaMatrix`, `SimpleGraph.energy_aAlphaMatrix_eq_trace`,
  `SimpleGraph.energy_aAlphaMatrix_eq_alpha_mul_sum_degree`,
  `SimpleGraph.energy_aAlphaMatrix_half`.
- Tree specializations (`|E| = |V| - 1`) and zero-trace `g = 0` matrices:
  `SimpleGraph.energy_signlessLapMatrix_dendrimerTree`,
  `SimpleGraph.energy_lapMatrix_dendrimerTree`, `SimpleGraph.energy_aAlphaMatrix_dendrimerTree`,
  `SimpleGraph.energy_signlessLapMatrix_betheTree`, `SimpleGraph.energy_lapMatrix_betheTree`,
  `SimpleGraph.energy_aAlphaMatrix_betheTree`, `SimpleGraph.trace_weightedAdjDegMatrix_adjMatrix`,
  `SimpleGraph.trace_weightedAdjDegMatrix_randic`, `SimpleGraph.trace_weightedAdjDegMatrix_abc`,
  `SimpleGraph.trace_weightedAdjDegMatrix_sombor`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_10107

open _root_.Matrix _root_.SimpleGraph

/-! ### 1. Gershgorin Disc Theorem and Trace-Energy Equality -/

namespace Matrix

section Gershgorin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gershgorin disc theorem**: every eigenvalue of `Matrix.toLin' A` over `ℂ` lies in the union
`⋃ i : n, A.gershgorinDisc i`, and any row Gershgorin disc disjoint from all other row Gershgorin
discs contains a unique eigenvalue of `Matrix.toLin' A`. -/
theorem gershgorin_union_and_isolated (A : Matrix n n ℂ) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ ∈ ⋃ i : n, A.gershgorinDisc i) ∧
      (∀ i : n, (∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) →
        ∃! μ : ℂ, μ ∈ A.gershgorinDisc i ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ) :=
  ⟨fun _ hμ ↦ eigenvalue_mem_iUnion_gershgorinDisc hμ,
    fun _ hdisj ↦ existsUnique_eigenvalue_mem_gershgorinDisc_of_disjoint hdisj⟩

/-- **Gershgorin disc theorem with isolated-disc multiplicity**: extends
`Matrix.gershgorin_union_and_isolated` with algebraic multiplicity `1` for any isolated row disc's
characteristic-polynomial root. -/
theorem gershgorin_union_and_isolated_with_multiplicity (A : Matrix n n ℂ) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' A) μ → μ ∈ ⋃ i : n, A.gershgorinDisc i) ∧
      (∀ i : n, (∀ j : n, j ≠ i → Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) →
        (∃! μ : ℂ, μ ∈ A.gershgorinDisc i ∧ Module.End.HasEigenvalue (Matrix.toLin' A) μ) ∧
          ∀ μ ∈ A.gershgorinDisc i, A.charpoly.IsRoot μ → A.charpoly.rootMultiplicity μ = 1) :=
  ⟨fun _ hμ ↦ eigenvalue_mem_iUnion_gershgorinDisc hμ,
    fun _ hdisj ↦ ⟨existsUnique_eigenvalue_mem_gershgorinDisc_of_disjoint hdisj,
      fun _ hμ hroot ↦ rootMultiplicity_charpoly_eq_one_of_disjoint_gershgorinDisc hdisj hμ hroot⟩⟩

end Gershgorin

section TraceEnergy

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- For every real Hermitian matrix `A`, `|A.trace| ≤ hA.energy`. -/
theorem IsHermitian.abs_trace_le_energy (hA : A.IsHermitian) : |A.trace| ≤ hA.energy := by
  have htr : A.trace = ∑ i : n, hA.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues
  rw [htr, IsHermitian.energy_def]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma abs_sum_lt_sum_abs_of_pos_neg {α : Type*} {s : Finset α} {f : α → ℝ}
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hfa : 0 < f a) (hfb : f b < 0) :
    |∑ i ∈ s, f i| < ∑ i ∈ s, |f i| := by
  classical
  have hne : a ≠ b := fun h ↦ lt_asymm (h ▸ hfa) hfb
  have hmem : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  let r := (s.erase a).erase b
  have hsum : ∑ i ∈ s, f i = (f a + f b) + ∑ i ∈ r, f i := by
    rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hmem, add_assoc]
  have habs : ∑ i ∈ s, |f i| = (|f a| + |f b|) + ∑ i ∈ r, |f i| := by
    rw [← Finset.add_sum_erase s (fun i ↦ |f i|) ha,
      ← Finset.add_sum_erase (s.erase a) (fun i ↦ |f i|) hmem, add_assoc]
  have hpair : |f a + f b| < |f a| + |f b| := by
    rw [abs_of_pos hfa, abs_of_neg hfb]
    rcases le_total (f a + f b) 0 with hle | hge
    · rw [abs_of_nonpos hle]; linarith
    · rw [abs_of_nonneg hge]; linarith
  calc |∑ i ∈ s, f i|
      = |(f a + f b) + ∑ i ∈ r, f i| := by rw [hsum]
    _ ≤ |f a + f b| + |∑ i ∈ r, f i| := abs_add_le _ _
    _ < (|f a| + |f b|) + ∑ i ∈ r, |f i| :=
        add_lt_add_of_lt_of_le hpair (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ s, |f i| := habs.symm

/-- Equality `hA.energy = |A.trace|` holds for a real Hermitian matrix `A` if and only if all
eigenvalues of `A` are nonnegative or all eigenvalues of `A` are nonpositive. -/
theorem IsHermitian.energy_eq_abs_trace_iff (hA : A.IsHermitian) :
    hA.energy = |A.trace| ↔ (∀ i : n, 0 ≤ hA.eigenvalues i) ∨ (∀ i : n, hA.eigenvalues i ≤ 0) := by
  have htr : A.trace = ∑ i : n, hA.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_eq_sum_eigenvalues
  rw [htr, IsHermitian.energy_def, eq_comm]
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨b, hfb⟩, ⟨a, hfa⟩⟩ := hnot
    exact (abs_sum_lt_sum_abs_of_pos_neg (Finset.mem_univ a) (Finset.mem_univ b) hfa hfb).ne heq
  · rintro (hpos | hneg)
    · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hpos i)]
      exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hpos i)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ ↦ hneg i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonpos (hneg i)).symm

/-- For a real positive semidefinite matrix `A`, its Hermitian energy equals its trace. -/
theorem PosSemidef.energy_eq_trace (hpsd : A.PosSemidef) : hpsd.isHermitian.energy = A.trace := by
  have hnn : ∀ i : n, 0 ≤ hpsd.isHermitian.eigenvalues i := hpsd.eigenvalues_nonneg
  have htr_nn : 0 ≤ A.trace := by
    have htr : A.trace = ∑ i : n, hpsd.isHermitian.eigenvalues i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hpsd.isHermitian.trace_eq_sum_eigenvalues
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ hnn i
  rw [(IsHermitian.energy_eq_abs_trace_iff hpsd.isHermitian).mpr (Or.inl hnn),
    abs_of_nonneg htr_nn]

/-- For a real positive semidefinite matrix `A`, its characteristic-polynomial energy equals its
trace. -/
theorem PosSemidef.charpolyEnergy_eq_trace (hpsd : A.PosSemidef) : A.charpolyEnergy = A.trace := by
  rw [← hpsd.isHermitian.energy_eq_charpolyEnergy, PosSemidef.energy_eq_trace hpsd]

end TraceEnergy

end Matrix

/-! ### 2. Gershgorin Positive-Semidefiniteness Criterion and Energy Equalities -/

namespace SimpleGraph

section GershgorinPsd

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma offDiagRowSum_weightedAdjDegMatrix [DecidableEq V] (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (v : V) :
    (weightedAdjDegMatrix G f g).offDiagRowSum v =
      ∑ u ∈ G.neighborFinset v, |f (G.degree v) (G.degree u)| := by
  rw [Matrix.offDiagRowSum_def]
  have hsupp :
      ∑ u ∈ Finset.univ.erase v, ‖weightedAdjDegMatrix G f g v u‖ =
        ∑ u ∈ Finset.univ.erase v,
          if u ∈ G.neighborFinset v then |f (G.degree v) (G.degree u)| else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    by_cases hadj : G.Adj v u
    · simp only [mem_neighborFinset, hadj, ↓reduceIte,
        weightedAdjDegMatrix_apply_of_adj f g hadj, Real.norm_eq_abs]
    · simp only [mem_neighborFinset, hadj, ↓reduceIte,
        weightedAdjDegMatrix_apply_of_ne_of_not_adj f g huv hadj, norm_zero]
  rw [hsupp, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- **Gershgorin criterion for positive semidefiniteness**: if `f` is symmetric and every vertex
`v` satisfies `∑ u ∈ G.neighborFinset v, |f (G.degree v) (G.degree u)| ≤ g (G.degree v)`, then
`weightedAdjDegMatrix G f g` is positive semidefinite. -/
theorem posSemidef_weightedAdjDegMatrix_of_gershgorin {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ)
    (hdom : ∀ v : V, ∑ u ∈ G.neighborFinset v, |f (G.degree v) (G.degree u)| ≤ g (G.degree v)) :
    (weightedAdjDegMatrix G f g).PosSemidef := by
  classical
  have hH : (weightedAdjDegMatrix G f g).IsHermitian := isHermitian_weightedAdjDegMatrix G g hf
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro j
  have hmem : hH.eigenvalues j ∈ spectrum ℝ (weightedAdjDegMatrix G f g) :=
    hH.eigenvalues_mem_spectrum_real j
  rw [← Matrix.spectrum_toLin'] at hmem
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (weightedAdjDegMatrix G f g))
      (hH.eigenvalues j) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmem
  obtain ⟨v, hv⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue heig
  rw [Matrix.mem_gershgorinDisc_iff, weightedAdjDegMatrix_apply_self G,
    offDiagRowSum_weightedAdjDegMatrix G, Real.norm_eq_abs] at hv
  have hlow : g (G.degree v) - hH.eigenvalues j ≤ |hH.eigenvalues j - g (G.degree v)| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hzero : (0 : ℝ) ≤ hH.eigenvalues j := by linarith [hdom v]
  exact hzero

/-- Under the Gershgorin diagonal-dominance condition of
`SimpleGraph.posSemidef_weightedAdjDegMatrix_of_gershgorin`, the Hermitian energy of
`weightedAdjDegMatrix G f g` equals `(weightedAdjDegMatrix G f g).trace`. -/
theorem energy_weightedAdjDegMatrix_eq_trace_of_gershgorin [DecidableEq V] {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ)
    (hdom : ∀ v : V, ∑ u ∈ G.neighborFinset v, |f (G.degree v) (G.degree u)| ≤ g (G.degree v)) :
    (isHermitian_weightedAdjDegMatrix G g hf).energy = (weightedAdjDegMatrix G f g).trace :=
  Matrix.PosSemidef.energy_eq_trace (posSemidef_weightedAdjDegMatrix_of_gershgorin G hf g hdom)

/-- Under the Gershgorin diagonal-dominance condition of
`SimpleGraph.posSemidef_weightedAdjDegMatrix_of_gershgorin`, the Hermitian energy of
`weightedAdjDegMatrix G f g` equals `∑ v : V, g (G.degree v)`. -/
theorem energy_weightedAdjDegMatrix_eq_sum_of_gershgorin [DecidableEq V] {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ)
    (hdom : ∀ v : V, ∑ u ∈ G.neighborFinset v, |f (G.degree v) (G.degree u)| ≤ g (G.degree v)) :
    (isHermitian_weightedAdjDegMatrix G g hf).energy = ∑ v : V, g (G.degree v) := by
  rw [energy_weightedAdjDegMatrix_eq_trace_of_gershgorin G hf g hdom, trace_weightedAdjDegMatrix G]

/-- Under the Gershgorin diagonal-dominance condition of
`SimpleGraph.posSemidef_weightedAdjDegMatrix_of_gershgorin`, the characteristic-polynomial energy
of `weightedAdjDegMatrix G f g` equals `∑ v : V, g (G.degree v)`. -/
theorem charpolyEnergy_weightedAdjDegMatrix_eq_sum_of_gershgorin [DecidableEq V] {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ)
    (hdom : ∀ v : V, ∑ u ∈ G.neighborFinset v, |f (G.degree v) (G.degree u)| ≤ g (G.degree v)) :
    (weightedAdjDegMatrix G f g).charpolyEnergy = ∑ v : V, g (G.degree v) := by
  rw [Matrix.PosSemidef.charpolyEnergy_eq_trace
      (posSemidef_weightedAdjDegMatrix_of_gershgorin G hf g hdom),
    trace_weightedAdjDegMatrix G]

end GershgorinPsd

/-! ### 3. Explicit Trace Formulas for Dendrimer and Bethe Trees -/

section TreeTraces

private lemma geom_sum_real_of_ne_one {q : ℝ} (hq : q ≠ 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j = (q ^ m - 1) / (q - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq)]
  exact geom_sum_mul q m

private lemma sum_dendrimerTree_deg_weights {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (g : ℝ → ℝ) :
    ∑ v : DendrimerVertex n k, g ((dendrimerTree n k).degree v) =
      g k * (∑ j ∈ Finset.range n, (dendrimerLevelCard n k j : ℝ)) +
        g 1 * (dendrimerLevelCard n k n : ℝ) := by
  classical
  have huniv :
      (Finset.univ : Finset (DendrimerVertex n k)) =
        (Finset.range (n + 1)).biUnion
          ((isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, IsTree.mem_levelFinset_iff,
      dist_root_dendrimerTree, true_iff]
    exact ⟨v.1.length, Nat.lt_succ_of_le (DendrimerVertex.length_le n k v), rfl⟩
  have hsum_levels :
      ∑ v : DendrimerVertex n k, g ((dendrimerTree n k).degree v) =
        ∑ j ∈ Finset.range (n + 1),
          ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((dendrimerTree n k).degree v) := by
    rw [huniv]
    exact Finset.sum_biUnion fun _ _ _ _ hij ↦
      (isTree_dendrimerTree n k).disjoint_levelFinset_of_ne (SphericallySymmetricVertex.root _) hij
  have hsum_levels' :
      ∑ v : DendrimerVertex n k, g ((dendrimerTree n k).degree v) =
        (∑ j ∈ Finset.range n,
          ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((dendrimerTree n k).degree v)) +
        ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
          g ((dendrimerTree n k).degree v) := by
    rw [hsum_levels, Finset.sum_range_succ]
  have hlt_sum :
      ∑ j ∈ Finset.range n,
          ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((dendrimerTree n k).degree v) =
        g k * (∑ j ∈ Finset.range n, (dendrimerLevelCard n k j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hconst :
        ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((dendrimerTree n k).degree v) =
          ∑ _v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g (k : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlen : v.1.length = j := by
        simpa [dist_root_dendrimerTree] using
          (isTree_dendrimerTree n k).mem_levelFinset_iff.mp hv
      rw [degree_dendrimerTree_of_lt hn hk (hlen ▸ hjn)]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, dendrimerLevelCard_def]
  have heq_sum :
      ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
          g ((dendrimerTree n k).degree v) =
        g 1 * (dendrimerLevelCard n k n : ℝ) := by
    have hconst :
        ∑ v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
            g ((dendrimerTree n k).degree v) =
          ∑ _v ∈ (isTree_dendrimerTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
            g 1 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlen : v.1.length = n := by
        simpa [dist_root_dendrimerTree] using
          (isTree_dendrimerTree n k).mem_levelFinset_iff.mp hv
      rw [degree_dendrimerTree_of_eq hn hlen]
      simp
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, dendrimerLevelCard_def]
  rw [hsum_levels', hlt_sum, heq_sum]

private lemma sum_betheTree_deg_weights {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (g : ℝ → ℝ) :
    ∑ v : BetheVertex n k, g ((betheTree n k).degree v) =
      g (k - 1 : ℕ) +
        g k * (∑ j ∈ Finset.Ico 1 n, (betheLevelCard n k j : ℝ)) +
        g 1 * (betheLevelCard n k n : ℝ) := by
  classical
  have huniv :
      (Finset.univ : Finset (BetheVertex n k)) =
        (Finset.range (n + 1)).biUnion
          ((isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, IsTree.mem_levelFinset_iff,
      dist_root_betheTree, true_iff]
    exact ⟨v.1.length, Nat.lt_succ_of_le (BetheVertex.length_le n k v), rfl⟩
  have hsum_levels :
      ∑ v : BetheVertex n k, g ((betheTree n k).degree v) =
        ∑ j ∈ Finset.range (n + 1),
          ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((betheTree n k).degree v) := by
    rw [huniv]
    exact Finset.sum_biUnion fun _ _ _ _ hij ↦
      (isTree_betheTree n k).disjoint_levelFinset_of_ne (SphericallySymmetricVertex.root _) hij
  have hsplit_top :
      ∑ j ∈ Finset.range (n + 1),
          ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((betheTree n k).degree v) =
        (∑ j ∈ Finset.range n,
          ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((betheTree n k).degree v)) +
        ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
          g ((betheTree n k).degree v) := Finset.sum_range_succ _ n
  have hsplit_zero :
      ∑ j ∈ Finset.range n,
          ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((betheTree n k).degree v) =
        (∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) 0,
            g ((betheTree n k).degree v)) +
          ∑ j ∈ Finset.Ico 1 n,
            ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
              g ((betheTree n k).degree v) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
  have hzero :
      ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) 0,
          g ((betheTree n k).degree v) = g (k - 1 : ℕ) := by
    rw [(isTree_betheTree n k).levelFinset_zero, Finset.sum_singleton]
    have hlen : (SphericallySymmetricVertex.root (betheBranching n k)).1.length = 0 := by simp
    rw [degree_betheTree_of_eq_zero hn hlen]
  have hmid :
      ∑ j ∈ Finset.Ico 1 n,
          ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((betheTree n k).degree v) =
        g k * (∑ j ∈ Finset.Ico 1 n, (betheLevelCard n k j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
    have hconst :
        ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g ((betheTree n k).degree v) =
          ∑ _v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) j,
            g (k : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlen : v.1.length = j := by
        simpa [dist_root_betheTree] using (isTree_betheTree n k).mem_levelFinset_iff.mp hv
      rw [degree_betheTree_of_pos_of_lt hk (hlen ▸ hj1) (hlen ▸ hjn)]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, betheLevelCard_def]
  have htop :
      ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
          g ((betheTree n k).degree v) =
        g 1 * (betheLevelCard n k n : ℝ) := by
    have hconst :
        ∑ v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
            g ((betheTree n k).degree v) =
          ∑ _v ∈ (isTree_betheTree n k).levelFinset (SphericallySymmetricVertex.root _) n,
            g 1 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlen : v.1.length = n := by
        simpa [dist_root_betheTree] using (isTree_betheTree n k).mem_levelFinset_iff.mp hv
      rw [degree_betheTree_of_eq hn hlen]
      simp
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, betheLevelCard_def]
  rw [hsum_levels, hsplit_top, hsplit_zero, hzero, hmid, htop]

/-- Explicit trace formula for `A_{fg}(D_{n,k})` when `1 ≤ n` and `3 ≤ k`. -/
theorem trace_weightedAdjDegMatrix_dendrimerTree {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix (dendrimerTree n k) f g).trace =
      g k * (1 + (k : ℝ) * (((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2)) +
        g 1 * ((k : ℝ) * ((k : ℝ) - 1) ^ (n - 1)) := by
  have hk2 : 2 ≤ k := by omega
  have hq_ne : ((k : ℝ) - 1) ≠ 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum_range :
      ∑ j ∈ Finset.range n, (dendrimerLevelCard n k j : ℝ) =
        1 + (k : ℝ) * (((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn, dendrimerLevelCard_zero,
      Nat.cast_one]
    congr 1
    have hshift :
        ∑ j ∈ Finset.Ico 1 n, (dendrimerLevelCard n k j : ℝ) =
          ∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i := by
      rw [show Finset.Ico 1 n = (Finset.range (n - 1)).map ⟨(· + 1), Nat.succ_injective⟩ by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨i, hi, hx⟩ ↦ by omega⟩,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      change (dendrimerLevelCard n k (i + 1) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) ^ i
      rw [dendrimerLevelCard_eq_mul_pow hn (by omega) hi1, Nat.add_sub_cancel, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hshift, ← Finset.mul_sum, geom_sum_real_of_ne_one hq_ne (n - 1),
      show ((k : ℝ) - 1) - 1 = (k : ℝ) - 2 by ring, mul_div_assoc']
  have hleaf : (dendrimerLevelCard n k n : ℝ) = (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) := by
    rw [dendrimerLevelCard_eq_mul_pow hn hn le_rfl, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [trace_weightedAdjDegMatrix, sum_dendrimerTree_deg_weights hn hk2 g, hsum_range, hleaf]

/-- Explicit trace formula for `A_{fg}(B_{n,k})` when `1 ≤ n` and `3 ≤ k`. -/
theorem trace_weightedAdjDegMatrix_betheTree {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix (betheTree n k) f g).trace =
      g (k - 1 : ℕ) +
        g k * (((k : ℝ) - 1) * (((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2)) +
        g 1 * ((k : ℝ) - 1) ^ n := by
  have hk2 : 2 ≤ k := by omega
  have hq_ne : ((k : ℝ) - 1) ≠ 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hmid :
      ∑ j ∈ Finset.Ico 1 n, (betheLevelCard n k j : ℝ) =
        ((k : ℝ) - 1) * (((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2) := by
    have hshift :
        ∑ j ∈ Finset.Ico 1 n, (betheLevelCard n k j : ℝ) =
          ∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ i := by
      rw [show Finset.Ico 1 n = (Finset.range (n - 1)).map ⟨(· + 1), Nat.succ_injective⟩ by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨i, hi, hx⟩ ↦ by omega⟩,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
      change (betheLevelCard n k (i + 1) : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ i
      rw [betheLevelCard_eq_pow hi1, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
        pow_succ']
    rw [hshift, ← Finset.mul_sum, geom_sum_real_of_ne_one hq_ne (n - 1),
      show ((k : ℝ) - 1) - 1 = (k : ℝ) - 2 by ring, mul_div_assoc']
  have hleaf : (betheLevelCard n k n : ℝ) = ((k : ℝ) - 1) ^ n := by
    rw [betheLevelCard_eq_pow le_rfl, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  rw [trace_weightedAdjDegMatrix, sum_betheTree_deg_weights hn hk2 g, hmid, hleaf]

/-- Explicit trace formula for `A_{fg}(D_{n,2})` when `1 ≤ n`. -/
theorem trace_weightedAdjDegMatrix_dendrimerTree_two {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix (dendrimerTree n 2) f g).trace = g 2 * (2 * (n : ℝ) - 1) + 2 * g 1 := by
  have hsum_range : ∑ j ∈ Finset.range n, (dendrimerLevelCard n 2 j : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn, dendrimerLevelCard_zero,
      Nat.cast_one]
    have hconst :
        ∑ j ∈ Finset.Ico 1 n, (dendrimerLevelCard n 2 j : ℝ) =
          ∑ _j ∈ Finset.Ico 1 n, (2 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
      rw [dendrimerLevelCard_eq_mul_pow hn hj1 hjn.le]
      norm_num
    rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hleaf : (dendrimerLevelCard n 2 n : ℝ) = 2 := by
    rw [dendrimerLevelCard_eq_mul_pow hn hn le_rfl]
    norm_num
  rw [trace_weightedAdjDegMatrix, sum_dendrimerTree_deg_weights hn le_rfl g, hsum_range, hleaf]
  norm_num
  ring

/-- Explicit trace formula for `A_{fg}(B_{n,2})` when `1 ≤ n`. -/
theorem trace_weightedAdjDegMatrix_betheTree_two {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix (betheTree n 2) f g).trace = g 2 * ((n : ℝ) - 1) + 2 * g 1 := by
  have hmid : ∑ j ∈ Finset.Ico 1 n, (betheLevelCard n 2 j : ℝ) = (n : ℝ) - 1 := by
    have hconst :
        ∑ j ∈ Finset.Ico 1 n, (betheLevelCard n 2 j : ℝ) = ∑ _j ∈ Finset.Ico 1 n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨_, hjn⟩ := Finset.mem_Ico.mp hj
      rw [betheLevelCard_eq_pow hjn.le]
      norm_num
    rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one,
      mul_one]
  have hleaf : (betheLevelCard n 2 n : ℝ) = 1 := by
    rw [betheLevelCard_eq_pow le_rfl]
    norm_num
  rw [trace_weightedAdjDegMatrix, sum_betheTree_deg_weights hn le_rfl g, hmid, hleaf]
  norm_num
  ring

end TreeTraces

/-! ### 4. Energy Equalities, Bipartite Cospectrality, Tree Specializations, and Zero-Trace Cases
-/

section EnergyEqualities

variable {V : Type*} [Fintype V]

private lemma sum_degree_cast_eq_two_mul_card_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- The Hermitian energy of the real signless Laplacian matrix `G.signlessLapMatrix ℝ` equals
`2 * #G.edgeFinset`. -/
theorem energy_signlessLapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isHermitian_signlessLapMatrix (R := ℝ)).energy = 2 * (G.edgeFinset.card : ℝ) := by
  have hpsd : (G.signlessLapMatrix ℝ).PosSemidef := by
    rw [← weightedAdjDegMatrix_signlessLapMatrix G]
    refine posSemidef_weightedAdjDegMatrix_of_gershgorin G (fun _ _ ↦ rfl) id fun v ↦ ?_
    simp [G.card_neighborFinset_eq_degree]
  have htr : (G.signlessLapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
    rw [← weightedAdjDegMatrix_signlessLapMatrix G, trace_weightedAdjDegMatrix G]
    exact sum_degree_cast_eq_two_mul_card_edgeFinset G
  rw [Matrix.PosSemidef.energy_eq_trace hpsd, htr]

/-- The characteristic-polynomial energy of `G.signlessLapMatrix ℝ` equals `2 * #G.edgeFinset`. -/
theorem charpolyEnergy_signlessLapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℝ).charpolyEnergy = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← (G.isHermitian_signlessLapMatrix (R := ℝ)).energy_eq_charpolyEnergy,
    energy_signlessLapMatrix G]

/-- The Hermitian energy of the real Laplacian matrix `G.lapMatrix ℝ` equals `2 * #G.edgeFinset`. -/
theorem energy_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isHermitian_lapMatrix (R := ℝ)).energy = 2 * (G.edgeFinset.card : ℝ) := by
  have hpsd : (G.lapMatrix ℝ).PosSemidef := by
    rw [← weightedAdjDegMatrix_lapMatrix G]
    refine posSemidef_weightedAdjDegMatrix_of_gershgorin G (fun _ _ ↦ rfl) id fun v ↦ ?_
    simp [G.card_neighborFinset_eq_degree]
  have htr : (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
    rw [← weightedAdjDegMatrix_lapMatrix G, trace_weightedAdjDegMatrix G]
    exact sum_degree_cast_eq_two_mul_card_edgeFinset G
  rw [Matrix.PosSemidef.energy_eq_trace hpsd, htr]

/-- The characteristic-polynomial energy of `G.lapMatrix ℝ` equals `2 * #G.edgeFinset`. -/
theorem charpolyEnergy_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).charpolyEnergy = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← (G.isHermitian_lapMatrix (R := ℝ)).energy_eq_charpolyEnergy, energy_lapMatrix G]

/-- For every bipartite finite simple graph `G`, the Laplacian `G.lapMatrix ℝ` and the signless
Laplacian `G.signlessLapMatrix ℝ` are cospectral (`charpoly` equal), since they are conjugate by
a `±1` diagonal sign matrix. -/
theorem IsBipartite.charpoly_lapMatrix_eq_signlessLapMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    (G.lapMatrix ℝ).charpoly = (G.signlessLapMatrix ℝ).charpoly := by
  obtain ⟨c⟩ := hbip
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  let D : Matrix V V ℝ := Matrix.diagonal s
  have hs_sq : ∀ v : V, s v * s v = 1 := fun v ↦ by
    dsimp [s]
    split_ifs <;> norm_num
  have hs_adj : ∀ u v : V, G.Adj u v → s u * s v = -1 := fun u v huv ↦ by
    have hne : c u ≠ c v := c.valid huv
    dsimp [s]
    rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (by omega : c u = c v) hne
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext v
    exact hs_sq v
  have hconj : D * G.lapMatrix ℝ * D = G.signlessLapMatrix ℝ := by
    ext u v
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases huv : u = v
    · subst huv
      simp only [lapMatrix, degMatrix, adjMatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        G.loopless.irrefl u, ↓reduceIte, sub_zero, signlessLapMatrix_apply_eq]
      calc s u * (G.degree u : ℝ) * s u = (s u * s u) * (G.degree u : ℝ) := by ring
        _ = (G.degree u : ℝ) := by rw [hs_sq u, one_mul]
    · by_cases hadj : G.Adj u v
      · simp [lapMatrix, degMatrix, adjMatrix_apply, huv, hadj, hs_adj u v hadj]
      · simp [lapMatrix, degMatrix, adjMatrix_apply, huv, hadj]
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]

/-- For every bipartite finite simple graph `G`, the Laplacian Hermitian energy equals the
signless Laplacian Hermitian energy. -/
theorem IsBipartite.energy_lapMatrix_eq_signlessLapMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    (G.isHermitian_lapMatrix (R := ℝ)).energy =
      (G.isHermitian_signlessLapMatrix (R := ℝ)).energy := by
  rw [(G.isHermitian_lapMatrix (R := ℝ)).energy_eq_charpolyEnergy,
    (G.isHermitian_signlessLapMatrix (R := ℝ)).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_of_charpoly_eq
      (IsBipartite.charpoly_lapMatrix_eq_signlessLapMatrix hbip)]

/-- For `1 / 2 ≤ α`, Nikiforov's $A_\alpha$ matrix `aAlphaMatrix G α` is positive semidefinite. -/
theorem posSemidef_aAlphaMatrix (G : SimpleGraph V) {α : ℝ} (hα : 1 / 2 ≤ α) :
    (aAlphaMatrix G α).PosSemidef := by
  classical
  rw [aAlphaMatrix_def]
  refine posSemidef_weightedAdjDegMatrix_of_gershgorin G (fun _ _ ↦ rfl) (fun d ↦ α * d) ?_
  intro v
  have habs : |1 - α| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ∑ _u ∈ G.neighborFinset v, |1 - α|
      = (G.degree v : ℝ) * |1 - α| := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ (G.degree v : ℝ) * α := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
    _ = α * (G.degree v : ℝ) := mul_comm _ _

/-- For `1 / 2 ≤ α`, the Hermitian energy of `aAlphaMatrix G α` equals its trace. -/
theorem energy_aAlphaMatrix_eq_trace [DecidableEq V] (G : SimpleGraph V) {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    (isHermitian_aAlphaMatrix G α).energy = (aAlphaMatrix G α).trace :=
  Matrix.PosSemidef.energy_eq_trace (posSemidef_aAlphaMatrix G hα)

/-- For `1 / 2 ≤ α`, the Hermitian energy of `aAlphaMatrix G α` equals
`α * ∑ v : V, (G.degree v : ℝ)`. -/
theorem energy_aAlphaMatrix_eq_alpha_mul_sum_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : 1 / 2 ≤ α) :
    (isHermitian_aAlphaMatrix G α).energy = α * ∑ v : V, (G.degree v : ℝ) := by
  rw [energy_aAlphaMatrix_eq_trace G hα, aAlphaMatrix_def, trace_weightedAdjDegMatrix G,
    ← Finset.mul_sum]

/-- For `1 / 2 ≤ α`, the Hermitian energy of `aAlphaMatrix G α` equals
`2 * α * #G.edgeFinset`. -/
theorem energy_aAlphaMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    (isHermitian_aAlphaMatrix G α).energy = 2 * α * (G.edgeFinset.card : ℝ) := by
  rw [energy_aAlphaMatrix_eq_alpha_mul_sum_degree G hα, sum_degree_cast_eq_two_mul_card_edgeFinset]
  ring

/-- For `1 / 2 ≤ α`, the characteristic-polynomial energy of `aAlphaMatrix G α` equals
`2 * α * #G.edgeFinset`. -/
theorem charpolyEnergy_aAlphaMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα : 1 / 2 ≤ α) :
    (aAlphaMatrix G α).charpolyEnergy = 2 * α * (G.edgeFinset.card : ℝ) := by
  rw [← (isHermitian_aAlphaMatrix G α).energy_eq_charpolyEnergy, energy_aAlphaMatrix G hα]

/-- At `α = 1 / 2`, the Hermitian energy of `aAlphaMatrix G (1 / 2)` equals `#G.edgeFinset`. -/
theorem energy_aAlphaMatrix_half [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (isHermitian_aAlphaMatrix G (1 / 2)).energy = (G.edgeFinset.card : ℝ) := by
  rw [energy_aAlphaMatrix G le_rfl]
  ring

private lemma card_edgeFinset_cast_of_add_one {e v : ℕ} (h : e + 1 = v) :
    (e : ℝ) = (v : ℝ) - 1 := by
  have hv : 1 ≤ v := by omega
  have he : e = v - 1 := by omega
  rw [he, Nat.cast_sub hv, Nat.cast_one]

/-- Closed-form signless Laplacian energy of `dendrimerTree n k`:
`2 * (|V(D_{n,k})| - 1)`. -/
theorem energy_signlessLapMatrix_dendrimerTree (n k : ℕ) :
    ((dendrimerTree n k).isHermitian_signlessLapMatrix (R := ℝ)).energy =
      2 * ((Fintype.card (DendrimerVertex n k) : ℝ) - 1) := by
  rw [energy_signlessLapMatrix (dendrimerTree n k),
    card_edgeFinset_cast_of_add_one (card_edgeFinset_dendrimerTree_add_one n k)]

/-- Closed-form Laplacian energy of `dendrimerTree n k`: `2 * (|V(D_{n,k})| - 1)`. -/
theorem energy_lapMatrix_dendrimerTree (n k : ℕ) :
    ((dendrimerTree n k).isHermitian_lapMatrix (R := ℝ)).energy =
      2 * ((Fintype.card (DendrimerVertex n k) : ℝ) - 1) := by
  rw [energy_lapMatrix (dendrimerTree n k),
    card_edgeFinset_cast_of_add_one (card_edgeFinset_dendrimerTree_add_one n k)]

/-- Closed-form $A_\alpha$ energy of `dendrimerTree n k` for `1 / 2 ≤ α`:
`2 * α * (|V(D_{n,k})| - 1)`. -/
theorem energy_aAlphaMatrix_dendrimerTree (n k : ℕ) {α : ℝ} (hα : 1 / 2 ≤ α) :
    (isHermitian_aAlphaMatrix (dendrimerTree n k) α).energy =
      2 * α * ((Fintype.card (DendrimerVertex n k) : ℝ) - 1) := by
  rw [energy_aAlphaMatrix (dendrimerTree n k) hα,
    card_edgeFinset_cast_of_add_one (card_edgeFinset_dendrimerTree_add_one n k)]

/-- Closed-form signless Laplacian energy of `betheTree n k`: `2 * (|V(B_{n,k})| - 1)`. -/
theorem energy_signlessLapMatrix_betheTree (n k : ℕ) :
    ((betheTree n k).isHermitian_signlessLapMatrix (R := ℝ)).energy =
      2 * ((Fintype.card (BetheVertex n k) : ℝ) - 1) := by
  rw [energy_signlessLapMatrix (betheTree n k),
    card_edgeFinset_cast_of_add_one (card_edgeFinset_betheTree_add_one n k)]

/-- Closed-form Laplacian energy of `betheTree n k`: `2 * (|V(B_{n,k})| - 1)`. -/
theorem energy_lapMatrix_betheTree (n k : ℕ) :
    ((betheTree n k).isHermitian_lapMatrix (R := ℝ)).energy =
      2 * ((Fintype.card (BetheVertex n k) : ℝ) - 1) := by
  rw [energy_lapMatrix (betheTree n k),
    card_edgeFinset_cast_of_add_one (card_edgeFinset_betheTree_add_one n k)]

/-- Closed-form $A_\alpha$ energy of `betheTree n k` for `1 / 2 ≤ α`:
`2 * α * (|V(B_{n,k})| - 1)`. -/
theorem energy_aAlphaMatrix_betheTree (n k : ℕ) {α : ℝ} (hα : 1 / 2 ≤ α) :
    (isHermitian_aAlphaMatrix (betheTree n k) α).energy =
      2 * α * ((Fintype.card (BetheVertex n k) : ℝ) - 1) := by
  rw [energy_aAlphaMatrix (betheTree n k) hα,
    card_edgeFinset_cast_of_add_one (card_edgeFinset_betheTree_add_one n k)]

/-- The adjacency specialization `weightedAdjDegMatrix G adjWeight 0` has trace `0`. -/
@[simp]
theorem trace_weightedAdjDegMatrix_adjMatrix (G : SimpleGraph V) :
    (weightedAdjDegMatrix G adjWeight 0).trace = 0 := by
  classical simp

/-- The Randić specialization `weightedAdjDegMatrix G randicWeight 0` has trace `0`. -/
@[simp]
theorem trace_weightedAdjDegMatrix_randic (G : SimpleGraph V) :
    (weightedAdjDegMatrix G randicWeight 0).trace = 0 := by
  classical simp

/-- The ABC specialization `weightedAdjDegMatrix G abcWeight 0` has trace `0`. -/
@[simp]
theorem trace_weightedAdjDegMatrix_abc (G : SimpleGraph V) :
    (weightedAdjDegMatrix G abcWeight 0).trace = 0 := by
  classical simp

/-- The Sombor specialization `weightedAdjDegMatrix G somborWeight 0` has trace `0`. -/
@[simp]
theorem trace_weightedAdjDegMatrix_sombor (G : SimpleGraph V) :
    (weightedAdjDegMatrix G somborWeight 0).trace = 0 := by
  classical simp

end EnergyEqualities

end SimpleGraph

end Papers.arxiv_2610_10107
