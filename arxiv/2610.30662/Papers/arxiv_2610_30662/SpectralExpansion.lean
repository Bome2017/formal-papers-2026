module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2610_30662.Operators

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Spectral Gap Transfer and Two-Sided Expansion of Aleshin Level Graphs

This module establishes the spectral gap transfer from the Bellaterra level graphs $B_n$ to the
undirected Aleshin level graphs $A_n$ (Proposition `\ref{cmp:transfer}`), formalizes the
Bellaterra spectral bound (Theorem `\ref{thm:bellaterra}`, conditioned on the external Bellaterra
Ramanujan estimate `BellaterraRamanujanBound` from `\cite[Theorem~2.3]{Bell}`,
`arXiv:2610.25324`), and deduces uniform two-sided spectral expansion, connectivity, and
non-bipartiteness of the Aleshin graphs $A_n$ (Theorem `\ref{thm:expansion}`).

## Main declarations

- **Spectral gaps and undirected level graphs**:
  `aleshinSpectralGap`, `bellaterraSpectralGap`, `aleshinGraph`, `bellaterraGraph`,
  `IsBipartiteMultigraph`.
- **General spectral gap transfer (`\ref{cmp:transfer}`)**:
  `norm_aleshinWalkH_le`, `bellaterraSpectralGap_le_aleshinSpectralGap`,
  `norm_eigenvalue_aleshinWalkH_le`, `abs_real_eigenvalue_aleshinWalkH_le`,
  `aleshinGraph_connected_of_norm_lt_one`, `not_isBipartiteMultigraph_aleshin_of_norm_lt_one`.
- **Counterexample and level-1 comparison (`§2.2`)**:
  `two_by_two_one_sided_counterexample`, `level_one_eigenvalue_comparison`.
- **Bellaterra and Aleshin expansion theorems (`\ref{thm:bellaterra}`, `\ref{thm:expansion}`)**:
  `BellaterraRamanujanBound`, `bellaterraRamanujanBound_iff`, `bellPaperAdj_eq_conj`,
  `norm_bellaterraAdjH_eq_norm_bellPaperAdjH`, `bellaterra_spectral_bound`,
  `aleshin_spectral_expansion`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`):
- `\ref{cmp:transfer}` (`\eqref{cmp:norm-bound}`, `\eqref{cmp:gap-bound}`,
  `\eqref{cmp:spectral-interval}`):
  `norm_aleshinWalkH_le`, `bellaterraSpectralGap_le_aleshinSpectralGap`,
  `norm_eigenvalue_aleshinWalkH_le`, `abs_real_eigenvalue_aleshinWalkH_le`,
  `aleshinGraph_connected_of_norm_lt_one`, `not_isBipartiteMultigraph_aleshin_of_norm_lt_one`.
- Section 2.2 remarks (lines 582–600):
  `two_by_two_one_sided_counterexample`, `level_one_eigenvalue_comparison`.
- `\ref{thm:bellaterra}` (`\eqref{eq:input}`):
  `BellaterraRamanujanBound`, `bellaterraRamanujanBound_iff`, `bellPaperAdj_eq_conj`,
  `norm_bellaterraAdjH_eq_norm_bellPaperAdjH`, `bellaterra_spectral_bound`.
- `\ref{thm:expansion}` (`\eqref{eq:bound}`, `\eqref{eq:gap}`):
  `aleshin_spectral_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Spectral Gaps, Underlying Graphs, and Proposition `\ref{cmp:transfer}` -/

section SpectralTransfer

/-- Normalized two-sided spectral gap $\varepsilon_n^{\mathrm{A}} = 1 - \|P_n|_{H_n}\|$ of the
undirected Aleshin graph $A_n$. -/
noncomputable def aleshinSpectralGap (n : ℕ) : ℝ :=
  1 - ‖aleshinWalkH n‖

/-- Normalized two-sided spectral gap $\varepsilon_n^{\mathrm{B}} = 1 - \|R_n|_{H_n}\|$ of the
Bellaterra graph $B_n$. -/
noncomputable def bellaterraSpectralGap (n : ℕ) : ℝ :=
  1 - ‖bellaterraWalkH n‖

/-- Underlying simple graph of the undirected Aleshin level graph $A_n$ on $V_n$. -/
def aleshinGraph (n : ℕ) : SimpleGraph (WordVec n) where
  Adj u v := u ≠ v ∧ 0 < aleshinAdj n v u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [(isSymm_aleshinAdj n).apply]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency criterion in `aleshinGraph n`. -/
theorem aleshinGraph_adj_iff (n : ℕ) (u v : WordVec n) :
    (aleshinGraph n).Adj u v ↔ u ≠ v ∧ 0 < aleshinAdj n v u := Iff.rfl

/-- Underlying simple graph of the Bellaterra level graph $B_n$ on $V_n$. -/
def bellaterraGraph (n : ℕ) : SimpleGraph (WordVec n) where
  Adj u v := u ≠ v ∧ 0 < bellaterraAdj n v u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [(isSymm_bellaterraAdj n).apply]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency criterion in `bellaterraGraph n`. -/
theorem bellaterraGraph_adj_iff (n : ℕ) (u v : WordVec n) :
    (bellaterraGraph n).Adj u v ↔ u ≠ v ∧ 0 < bellaterraAdj n v u := Iff.rfl

/-- A multigraph with nonnegative adjacency matrix $K$ is bipartite if there is a $2$-coloring
$c : V \to \mathrm{Fin}\ 2$ such that every positive-multiplicity edge (including loops) has
endpoints of distinct colors. -/
def IsBipartiteMultigraph {V : Type*} (K : Matrix V V ℝ) : Prop :=
  ∃ c : V → Fin 2, ∀ u v : V, 0 < K u v → c u ≠ c v

/-- Proposition `\ref{cmp:transfer}` (`\eqref{cmp:norm-bound}`):
$\|P_n|_{H_n}\| \le \|R_n|_{H_n}\|$ at every level $n$. -/
theorem norm_aleshinWalkH_le (n : ℕ) :
    ‖aleshinWalkH n‖ ≤ ‖bellaterraWalkH n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (bellaterraWalkH n)) fun f ↦ ?_
  rw [aleshinWalkH_eq_avg]
  change ‖((1 / 2 : ℝ) : ℂ) • (aleshinDirWalkH n f + aleshinDirWalkAdjH n f)‖ ≤
    ‖bellaterraWalkH n‖ * ‖f‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h1 : ‖aleshinDirWalkH n f‖ ≤ ‖bellaterraWalkH n‖ * ‖f‖ := by
    rw [← norm_aleshinDirWalkH_eq]
    exact (aleshinDirWalkH n).le_opNorm f
  have h2 : ‖aleshinDirWalkAdjH n f‖ ≤ ‖bellaterraWalkH n‖ * ‖f‖ := by
    rw [← norm_aleshinDirWalkAdjH_eq]
    exact (aleshinDirWalkAdjH n).le_opNorm f
  have htri : ‖aleshinDirWalkH n f + aleshinDirWalkAdjH n f‖ ≤
      ‖aleshinDirWalkH n f‖ + ‖aleshinDirWalkAdjH n f‖ := norm_add_le _ _
  linarith

/-- Proposition `\ref{cmp:transfer}` (`\eqref{cmp:gap-bound}`):
$\varepsilon_n^{\mathrm{A}} \ge \varepsilon_n^{\mathrm{B}}$ at every level $n$. -/
theorem bellaterraSpectralGap_le_aleshinSpectralGap (n : ℕ) :
    bellaterraSpectralGap n ≤ aleshinSpectralGap n := by
  simp only [bellaterraSpectralGap, aleshinSpectralGap]
  linarith [norm_aleshinWalkH_le n]

/-- Spectral enclosure (`\eqref{cmp:spectral-interval}`): every complex eigenvalue $\mu$ of
$P_n|_{H_n}$ satisfies $\|\mu\| \le \|R_n|_{H_n}\|$. -/
theorem norm_eigenvalue_aleshinWalkH_le (n : ℕ) {μ : ℂ} {f : meanZeroSubspaceComplex n}
    (hf : f ≠ 0) (heig : aleshinWalkH n f = μ • f) :
    ‖μ‖ ≤ ‖bellaterraWalkH n‖ := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hnorm : ‖μ‖ * ‖f‖ ≤ ‖bellaterraWalkH n‖ * ‖f‖ := by
    calc
      ‖μ‖ * ‖f‖ = ‖μ • f‖ := (norm_smul μ f).symm
      _ = ‖aleshinWalkH n f‖ := by rw [← heig]
      _ ≤ ‖aleshinWalkH n‖ * ‖f‖ := (aleshinWalkH n).le_opNorm f
      _ ≤ ‖bellaterraWalkH n‖ * ‖f‖ := mul_le_mul_of_nonneg_right (norm_aleshinWalkH_le n)
          (norm_nonneg f)
  exact le_of_mul_le_mul_right hnorm hf_pos

/-- Real spectral enclosure (`\eqref{cmp:spectral-interval}`): every real eigenvalue $\mu$ of
$P_n|_{H_n}$ lies in $[-\|R_n|_{H_n}\|, \|R_n|_{H_n}\|]$. -/
theorem abs_real_eigenvalue_aleshinWalkH_le (n : ℕ) {μ : ℝ} {f : meanZeroSubspaceComplex n}
    (hf : f ≠ 0) (heig : aleshinWalkH n f = (μ : ℂ) • f) :
    μ ∈ Set.Icc (-‖bellaterraWalkH n‖) ‖bellaterraWalkH n‖ := by
  have h := norm_eigenvalue_aleshinWalkH_le n hf heig
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact abs_le.mp h

/-! ### 2. Row-Sum, Connectivity, and Non-Bipartiteness Helpers -/

/-- Entries of `permMat ℝ σ` are nonnegative. -/
private theorem permMat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (u w : V) : 0 ≤ permMat ℝ σ u w := by
  rw [permMat_apply]
  split_ifs <;> norm_num

/-- Row sum of `permMat ℝ σ` equals `1`. -/
private theorem sum_permMat_row {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (v : V) : ∑ u : V, permMat ℝ σ v u = 1 := by
  simp_rw [permMat_apply]
  rw [Finset.sum_eq_single (σ⁻¹ v)]
  · simp
  · intro u _ hu
    have hvu : v ≠ σ u := fun h ↦ hu (by simp [h])
    simp [hvu]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Every entry of `aleshinAdj n` is nonnegative. -/
theorem aleshinAdj_nonneg (n : ℕ) (v u : WordVec n) : 0 ≤ aleshinAdj n v u := by
  simp only [aleshinAdj_def, aleshinDirAdj_def, aleshinPermMat_def, Matrix.add_apply,
    Matrix.transpose_apply]
  linarith [permMat_nonneg (aleshinLevelPerm n .a) v u,
    permMat_nonneg (aleshinLevelPerm n .b) v u,
    permMat_nonneg (aleshinLevelPerm n .c) v u,
    permMat_nonneg (aleshinLevelPerm n .a) u v,
    permMat_nonneg (aleshinLevelPerm n .b) u v,
    permMat_nonneg (aleshinLevelPerm n .c) u v]

/-- Every row sum of `aleshinAdj n` equals `6`. -/
theorem sum_aleshinAdj_row (n : ℕ) (v : WordVec n) :
    ∑ u : WordVec n, aleshinAdj n v u = 6 := by
  simp only [aleshinAdj_def, aleshinDirAdj_def, Matrix.add_apply, Matrix.transpose_apply,
    Finset.sum_add_distrib]
  have hta : ∑ u : WordVec n, aleshinPermMat n .a u v =
      ∑ u : WordVec n, permMat ℝ (aleshinLevelPerm n .a)⁻¹ v u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [aleshinPermMat_def, ← permMat_transpose, Matrix.transpose_apply]
  have htb : ∑ u : WordVec n, aleshinPermMat n .b u v =
      ∑ u : WordVec n, permMat ℝ (aleshinLevelPerm n .b)⁻¹ v u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [aleshinPermMat_def, ← permMat_transpose, Matrix.transpose_apply]
  have htc : ∑ u : WordVec n, aleshinPermMat n .c u v =
      ∑ u : WordVec n, permMat ℝ (aleshinLevelPerm n .c)⁻¹ v u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [aleshinPermMat_def, ← permMat_transpose, Matrix.transpose_apply]
  rw [hta, htb, htc]
  simp only [aleshinPermMat_def, sum_permMat_row]
  norm_num

/-- Every entry of `bellaterraAdj n` is nonnegative. -/
theorem bellaterraAdj_nonneg (n : ℕ) (v u : WordVec n) : 0 ≤ bellaterraAdj n v u := by
  simp only [bellaterraAdj_def, bellaterraPermMat_def, Matrix.add_apply]
  linarith [permMat_nonneg (bellaterraLevelPerm n .a) v u,
    permMat_nonneg (bellaterraLevelPerm n .b) v u,
    permMat_nonneg (bellaterraLevelPerm n .c) v u]

/-- Every row sum of `bellaterraAdj n` equals `3`. -/
theorem sum_bellaterraAdj_row (n : ℕ) (v : WordVec n) :
    ∑ u : WordVec n, bellaterraAdj n v u = 3 := by
  simp only [bellaterraAdj_def, Matrix.add_apply, Finset.sum_add_distrib, bellaterraPermMat_def,
    sum_permMat_row]
  norm_num

/-- Any function constant on connected components of `aleshinGraph n` is fixed by
`aleshinWalk n`. -/
private theorem aleshinWalk_mulVec_eq_self_of_comp_const (n : ℕ) (f : WordVec n → ℝ)
    (hcomp : ∀ v u : WordVec n, (aleshinGraph n).Reachable v u → f u = f v) :
    aleshinWalk n *ᵥ f = f := by
  ext v
  rw [aleshinWalk_def, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hterm : ∑ u : WordVec n, aleshinAdj n v u * f u =
      ∑ u : WordVec n, aleshinAdj n v u * f v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h0 : aleshinAdj n v u = 0
    · simp [h0]
    · have hpos : 0 < aleshinAdj n v u :=
        lt_of_le_of_ne (aleshinAdj_nonneg n v u) (Ne.symm h0)
      by_cases huv : v = u
      · subst huv; rfl
      · have hadj : (aleshinGraph n).Adj u v := ⟨Ne.symm huv, hpos⟩
        rw [← hcomp v u hadj.symm.reachable]
  rw [hterm, ← Finset.sum_mul, sum_aleshinAdj_row]
  ring

/-- Any function constant on connected components of `bellaterraGraph n` is fixed by
`bellaterraWalk n`. -/
private theorem bellaterraWalk_mulVec_eq_self_of_comp_const (n : ℕ) (f : WordVec n → ℝ)
    (hcomp : ∀ v u : WordVec n, (bellaterraGraph n).Reachable v u → f u = f v) :
    bellaterraWalk n *ᵥ f = f := by
  ext v
  rw [bellaterraWalk_def, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hterm : ∑ u : WordVec n, bellaterraAdj n v u * f u =
      ∑ u : WordVec n, bellaterraAdj n v u * f v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h0 : bellaterraAdj n v u = 0
    · simp [h0]
    · have hpos : 0 < bellaterraAdj n v u :=
        lt_of_le_of_ne (bellaterraAdj_nonneg n v u) (Ne.symm h0)
      by_cases huv : v = u
      · subst huv; rfl
      · have hadj : (bellaterraGraph n).Adj u v := ⟨Ne.symm huv, hpos⟩
        rw [← hcomp v u hadj.symm.reachable]
  rw [hterm, ← Finset.sum_mul, sum_bellaterraAdj_row]
  ring

/-- Proposition `\ref{cmp:transfer}` (connectivity): whenever $\|R_n|_{H_n}\| < 1$, the
undirected Aleshin graph $A_n$ is connected. -/
theorem aleshinGraph_connected_of_norm_lt_one (n : ℕ) (hnorm : ‖bellaterraWalkH n‖ < 1) :
    (aleshinGraph n).Connected := by
  classical
  have hP : ‖aleshinWalkH n‖ < 1 := lt_of_le_of_lt (norm_aleshinWalkH_le n) hnorm
  refine ⟨fun u₀ v₀ ↦ ?_⟩
  by_contra hnr
  let S : Finset (WordVec n) := Finset.univ.filter fun u ↦ (aleshinGraph n).Reachable u₀ u
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u₀⟩
  have hv₀ : v₀ ∉ S := fun h ↦ hnr (Finset.mem_filter.mp h).2
  let N : ℝ := (Fintype.card (WordVec n) : ℝ)
  let s : ℝ := (S.card : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨u₀⟩
  have hs_pos : 0 < s := by
    dsimp [s]
    rw [Nat.cast_pos]
    exact Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hs_lt : s < N := by
    dsimp [s, N]
    rw [Nat.cast_lt]
    refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    exact hv₀ (h (Finset.mem_univ v₀))
  let fR : EuclideanSpace ℝ (WordVec n) :=
    WithLp.toLp 2 (fun u ↦ if u ∈ S then 1 - s / N else -(s / N))
  have hfR_sum : ∑ u : WordVec n, fR.ofLp u = 0 := by
    have hsplit : ∑ u : WordVec n, fR.ofLp u =
        (∑ u ∈ S, fR.ofLp u) + ∑ u ∈ Finset.univ \ S, fR.ofLp u := by
      rw [← Finset.sum_union disjoint_sdiff_self_right]
      congr 1; ext u; simp
    have h1 : ∑ u ∈ S, fR.ofLp u = s * (1 - s / N) := by
      have : ∑ u ∈ S, fR.ofLp u = ∑ _u ∈ S, (1 - s / N) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [fR, hu]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ Finset.univ \ S, fR.ofLp u = (N - s) * -(s / N) := by
      have hcard : ((Finset.univ \ S).card : ℝ) = N - s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Nat.cast_sub (Finset.card_le_univ S)]
      have : ∑ u ∈ Finset.univ \ S, fR.ofLp u = ∑ _u ∈ Finset.univ \ S, -(s / N) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [fR, (Finset.mem_sdiff.mp hu).2]
      rw [this, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsplit, h1, h2]
    field_simp [ne_of_gt hN_pos]
    ring
  let fC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun u ↦ (fR.ofLp u : ℂ))
  have hfC_mem : fC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ u : WordVec n, (fR.ofLp u : ℂ)) = ((∑ u : WordVec n, fR.ofLp u : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hfR_sum, Complex.ofReal_zero]
  let f : meanZeroSubspaceComplex n := ⟨fC, hfC_mem⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have hu0_eq : f.1.ofLp u₀ = 0 := congrArg (fun v : meanZeroSubspaceComplex n ↦ v.1.ofLp u₀) h0
    have hval : (1 - s / N : ℝ) = 0 := by
      have := congrArg Complex.re hu0_eq
      simpa [f, fC, fR, hu₀] using this
    have : s = N := by
      have hmul : (1 - s / N) * N = 0 * N := by rw [hval]
      field_simp [ne_of_gt hN_pos] at hmul
      linarith
    linarith
  have heig : aleshinWalkH n f = (1 : ℂ) • f := by
    rw [one_smul]
    ext u
    have hfix : (aleshinWalk n *ᵥ fR.ofLp) u = fR.ofLp u := by
      have hall := aleshinWalk_mulVec_eq_self_of_comp_const n fR.ofLp fun v w hvw ↦ by
        have hvS : v ∈ S ↔ w ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.trans hvw, fun h ↦ h.trans hvw.symm⟩
        simp [fR, hvS]
      exact congrFun hall u
    have hcu : ((toComplexMat (aleshinWalk n)) *ᵥ fC.ofLp) u =
        ((aleshinWalk n *ᵥ fR.ofLp) u : ℂ) := by
      simp [toComplexMat_def, fC, Matrix.mulVec, dotProduct]
    change ((toComplexMat (aleshinWalk n)) *ᵥ fC.ofLp) u = fC.ofLp u
    rw [hcu, hfix]
  have hle : ‖(1 : ℂ)‖ ≤ ‖aleshinWalkH n‖ := by
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    have h1 : ‖(1 : ℂ)‖ * ‖f‖ ≤ ‖aleshinWalkH n‖ * ‖f‖ := by
      calc
        ‖(1 : ℂ)‖ * ‖f‖ = ‖(1 : ℂ) • f‖ := (norm_smul (1 : ℂ) f).symm
        _ = ‖aleshinWalkH n f‖ := by rw [← heig]
        _ ≤ ‖aleshinWalkH n‖ * ‖f‖ := (aleshinWalkH n).le_opNorm f
    exact le_of_mul_le_mul_right h1 hf_pos
  rw [norm_one] at hle
  linarith

/-- Proposition `\ref{cmp:transfer}` (non-bipartiteness): whenever $\|R_n|_{H_n}\| < 1$, the
undirected Aleshin multigraph $A_n$ is not bipartite. -/
theorem not_isBipartiteMultigraph_aleshin_of_norm_lt_one (n : ℕ)
    (hnorm : ‖bellaterraWalkH n‖ < 1) :
    ¬ IsBipartiteMultigraph (aleshinAdj n) := by
  rintro ⟨c, hc⟩
  have hP : ‖aleshinWalkH n‖ < 1 := lt_of_le_of_lt (norm_aleshinWalkH_le n) hnorm
  let fR : EuclideanSpace ℝ (WordVec n) :=
    WithLp.toLp 2 (fun u ↦ if c u = 0 then (1 : ℝ) else -1)
  have heigR : ∀ v : WordVec n, (aleshinWalk n *ᵥ fR.ofLp) v = -fR.ofLp v := by
    intro v
    rw [aleshinWalk_def, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hterm : ∑ u : WordVec n, aleshinAdj n v u * fR.ofLp u =
        ∑ u : WordVec n, aleshinAdj n v u * (-fR.ofLp v) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h0 : aleshinAdj n v u = 0
      · simp [h0]
      · have hpos : 0 < aleshinAdj n v u :=
          lt_of_le_of_ne (aleshinAdj_nonneg n v u) (Ne.symm h0)
        have hne : c v ≠ c u := hc v u hpos
        dsimp [fR]
        rcases Fin.exists_fin_two.mp ⟨c v, rfl⟩ with hcv | hcv <;>
          rcases Fin.exists_fin_two.mp ⟨c u, rfl⟩ with hcu | hcu <;>
          simp_all
    rw [hterm, ← Finset.sum_mul, sum_aleshinAdj_row]
    ring
  have hfR_sum : ∑ u : WordVec n, fR.ofLp u = 0 := by
    have hsum1 : ∑ v : WordVec n, (aleshinWalk n *ᵥ fR.ofLp) v = ∑ u : WordVec n, fR.ofLp u := by
      simp_rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      have hcol : ∀ u : WordVec n, ∑ v : WordVec n, aleshinWalk n v u = 1 := by
        intro u
        rw [aleshinWalk_def]
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        have hsym : ∑ v : WordVec n, aleshinAdj n v u = ∑ v : WordVec n, aleshinAdj n u v := by
          refine Finset.sum_congr rfl fun v _ ↦ (isSymm_aleshinAdj n).apply u v
        rw [hsym, sum_aleshinAdj_row]
        norm_num
      simp_rw [← Finset.sum_mul, hcol, one_mul]
    have hsum2 : ∑ v : WordVec n, (aleshinWalk n *ᵥ fR.ofLp) v = -∑ u : WordVec n, fR.ofLp u := by
      simp_rw [heigR, Finset.sum_neg_distrib]
    linarith
  let fC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun u ↦ (fR.ofLp u : ℂ))
  have hfC_mem : fC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ u : WordVec n, (fR.ofLp u : ℂ)) = ((∑ u : WordVec n, fR.ofLp u : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hfR_sum, Complex.ofReal_zero]
  let f : meanZeroSubspaceComplex n := ⟨fC, hfC_mem⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    let w₀ : WordVec n := List.Vector.replicate n 0
    have hw0 := congrArg (fun v : meanZeroSubspaceComplex n ↦ (v.1.ofLp w₀).re) h0
    have hval : fR.ofLp w₀ = 0 := by simpa [f, fC] using hw0
    dsimp [fR] at hval
    split_ifs at hval <;> norm_num at hval
  have heigC : aleshinWalkH n f = (-1 : ℂ) • f := by
    ext u
    have hcu : ((toComplexMat (aleshinWalk n)) *ᵥ fC.ofLp) u =
        ((aleshinWalk n *ᵥ fR.ofLp) u : ℂ) := by
      simp [toComplexMat_def, fC, Matrix.mulVec, dotProduct]
    change ((toComplexMat (aleshinWalk n)) *ᵥ fC.ofLp) u = (-1 : ℂ) * fC.ofLp u
    rw [hcu, heigR u]
    simp [fC]
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hle : ‖(-1 : ℂ)‖ * ‖f‖ ≤ ‖aleshinWalkH n‖ * ‖f‖ := by
    calc
      ‖(-1 : ℂ)‖ * ‖f‖ = ‖(-1 : ℂ) • f‖ := (norm_smul (-1 : ℂ) f).symm
      _ = ‖aleshinWalkH n f‖ := by rw [← heigC]
      _ ≤ ‖aleshinWalkH n‖ * ‖f‖ := (aleshinWalkH n).le_opNorm f
  have h1 : ‖(-1 : ℂ)‖ ≤ ‖aleshinWalkH n‖ := le_of_mul_le_mul_right hle hf_pos
  rw [norm_neg, norm_one] at h1
  linarith

/-! ### 3. Section 2.2 Counterexample and Level-1 Spectrum Comparison -/

/-- Counterexample from Section 2.2 (lines 582–590): for $R = D = \begin{pmatrix} 0 & 1 \\
1 & 0 \end{pmatrix}$ and $v = (1, -1) \in \mathbf{1}^\perp$, $R v = -v$ (so $R$ has one-sided
spectral gap $2$), whereas $\frac{1}{2}(DR + RD) v = v$ has spectral gap $0$. -/
theorem two_by_two_one_sided_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let v : Fin 2 → ℝ := ![1, -1]
    R *ᵥ v = (-1 : ℝ) • v ∧ ((1 / 2 : ℝ) • (R * R + R * R)) *ᵥ v = v := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num

/-- Explicit level-1 comparison from Section 2.2 (lines 592–600): on the mean-zero vector
$v = e_{[0]} - e_{[1]} \in H_1$, $R_1 v = \frac{1}{3} v$ while $P_1 v = -\frac{1}{3} v$. -/
theorem level_one_eigenvalue_comparison :
    let w₀ : WordVec 1 := 0 ::ᵥ List.Vector.nil
    let v : WordVec 1 → ℝ := fun w ↦ if w = w₀ then 1 else -1
    bellaterraWalk 1 *ᵥ v = (1 / 3 : ℝ) • v ∧ aleshinWalk 1 *ᵥ v = (-1 / 3 : ℝ) • v := by
  let w₀ : WordVec 1 := 0 ::ᵥ List.Vector.nil
  let w₁ : WordVec 1 := 1 ::ᵥ List.Vector.nil
  have h10 : w₁ ≠ w₀ := by decide
  have hba0 : bellaterraLevelPerm 1 .a w₀ = w₀ := by decide
  have hba1 : bellaterraLevelPerm 1 .a w₁ = w₁ := by decide
  have hbb0 : bellaterraLevelPerm 1 .b w₀ = w₀ := by decide
  have hbb1 : bellaterraLevelPerm 1 .b w₁ = w₁ := by decide
  have hbc0 : bellaterraLevelPerm 1 .c w₀ = w₁ := by decide
  have hbc1 : bellaterraLevelPerm 1 .c w₁ = w₀ := by decide
  have haa0 : aleshinLevelPerm 1 .a w₀ = w₁ := by decide
  have haa1 : aleshinLevelPerm 1 .a w₁ = w₀ := by decide
  have hab0 : aleshinLevelPerm 1 .b w₀ = w₁ := by decide
  have hab1 : aleshinLevelPerm 1 .b w₁ = w₀ := by decide
  have hac0 : aleshinLevelPerm 1 .c w₀ = w₀ := by decide
  have hac1 : aleshinLevelPerm 1 .c w₁ = w₁ := by decide
  have haa0' : (aleshinLevelPerm 1 .a).symm w₀ = w₁ := by decide
  have haa1' : (aleshinLevelPerm 1 .a).symm w₁ = w₀ := by decide
  have hab0' : (aleshinLevelPerm 1 .b).symm w₀ = w₁ := by decide
  have hab1' : (aleshinLevelPerm 1 .b).symm w₁ = w₀ := by decide
  have hac0' : (aleshinLevelPerm 1 .c).symm w₀ = w₀ := by decide
  have hac1' : (aleshinLevelPerm 1 .c).symm w₁ = w₁ := by decide
  refine ⟨?_, ?_⟩
  · ext w
    obtain ⟨x, xs, rfl⟩ := List.Vector.exists_eq_cons w
    rw [Subsingleton.elim xs .nil]
    rw [bellaterraWalk_def, bellaterraAdj_def]
    fin_cases x <;>
      simp [bellaterraPermMat_def, permMat_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        hba0, hba1, hbb0, hbb1, hbc0, hbc1, h10, w₀, w₁]
  · ext w
    obtain ⟨x, xs, rfl⟩ := List.Vector.exists_eq_cons w
    rw [Subsingleton.elim xs .nil]
    rw [aleshinWalk_def, aleshinAdj_def, aleshinDirAdj_def]
    fin_cases x <;>
      simp [aleshinPermMat_def, permMat_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        haa0, haa1, hab0, hab1, hac0, hac1, haa0', haa1', hab0', hab1', hac0', hac1',
        h10, w₀, w₁] <;>
      norm_num

/-! ### 4. Bellaterra Spectral Bound (`\ref{thm:bellaterra}`) and Aleshin Expansion
(`\ref{thm:expansion}`) -/

/-- The Bellaterra Ramanujan spectral estimate cited from O. Kharlampovich and A. Vdovina,
*The Bellaterra graphs are Ramanujan* (`arXiv:2610.25324`, Theorem 2.3): for every level
$n \ge 1$, the restricted adjacency operator $\widehat{M}_n|_{H_n}$ of the conjugated
Bellaterra graph has operator norm at most $2\sqrt{2}$. -/
def BellaterraRamanujanBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖bellPaperAdjH n‖ ≤ 2 * Real.sqrt 2

/-- Definitional characterization of `BellaterraRamanujanBound`. -/
@[simp]
theorem bellaterraRamanujanBound_iff :
    BellaterraRamanujanBound ↔ ∀ n : ℕ, 1 ≤ n → ‖bellPaperAdjH n‖ ≤ 2 * Real.sqrt 2 :=
  Iff.rfl

/-- Matrix conjugation identity from Theorem `\ref{thm:bellaterra}` (line 647):
$\widehat{M}_n = D_n M_n D_n$. -/
theorem bellPaperAdj_eq_conj (n : ℕ) :
    bellPaperAdj n = bitComplementMat n * bellaterraAdj n * bitComplementMat n := by
  have hgen : ∀ s : AutomatonState,
      bellPaperPermMat n s =
        bitComplementMat n * bellaterraPermMat n s * bitComplementMat n := by
    intro s
    rw [bellPaperPermMat_def, bellPaperLevelPerm_eq_conj, permMat_mul, permMat_mul,
      bitComplementMat_def, bellaterraPermMat_def]
  simp only [bellPaperAdj_def, bellaterraAdj_def, hgen, mul_add, add_mul]

/-- Operator norm equality $\|M_n|_{H_n}\| = \|\widehat{M}_n|_{H_n}\|$ from unitary conjugation
by $D_n$ (line 652). -/
theorem norm_bellaterraAdjH_eq_norm_bellPaperAdjH (n : ℕ) :
    ‖bellaterraAdjH n‖ = ‖bellPaperAdjH n‖ := by
  have hconj : bellPaperAdjH n = bitComplementH n * bellaterraAdjH n * bitComplementH n := by
    ext f w
    have h := congrArg (fun T : EuclideanSpace ℂ (WordVec n) →L[ℂ] EuclideanSpace ℂ (WordVec n) ↦
      (T f.1).ofLp w) (by
        calc
          matCLM (toComplexMat (bellPaperAdj n))
              = matCLM (toComplexMat (bitComplementMat n)) *
                  matCLM (toComplexMat (bellaterraAdj n)) *
                  matCLM (toComplexMat (bitComplementMat n)) := by
                  rw [bellPaperAdj_eq_conj, toComplexMat_mul, toComplexMat_mul,
                    matCLM_mul, matCLM_mul])
    exact h
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (bellPaperAdjH n)) fun f ↦ ?_
    have h1 : bellaterraAdjH n f = bitComplementH n (bellPaperAdjH n (bitComplementH n f)) := by
      have hsq : bitComplementH n * (bitComplementH n * bellaterraAdjH n * bitComplementH n) *
          bitComplementH n = bellaterraAdjH n := by
        calc
          bitComplementH n * (bitComplementH n * bellaterraAdjH n * bitComplementH n) *
              bitComplementH n
              = (bitComplementH n ^ 2) * bellaterraAdjH n * (bitComplementH n ^ 2) := by
                  simp only [sq, mul_assoc]
          _ = bellaterraAdjH n := by simp [bitComplementH_sq]
      rw [hconj]
      exact congrArg (fun T : meanZeroSubspaceComplex n →L[ℂ] meanZeroSubspaceComplex n ↦ T f)
        hsq.symm
    rw [h1, norm_bitComplementH_apply]
    calc
      ‖bellPaperAdjH n (bitComplementH n f)‖
          ≤ ‖bellPaperAdjH n‖ * ‖bitComplementH n f‖ := (bellPaperAdjH n).le_opNorm _
      _ = ‖bellPaperAdjH n‖ * ‖f‖ := by rw [norm_bitComplementH_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (bellaterraAdjH n)) fun f ↦ ?_
    rw [hconj]
    change ‖bitComplementH n (bellaterraAdjH n (bitComplementH n f))‖ ≤
      ‖bellaterraAdjH n‖ * ‖f‖
    rw [norm_bitComplementH_apply]
    calc
      ‖bellaterraAdjH n (bitComplementH n f)‖
          ≤ ‖bellaterraAdjH n‖ * ‖bitComplementH n f‖ := (bellaterraAdjH n).le_opNorm _
      _ = ‖bellaterraAdjH n‖ * ‖f‖ := by rw [norm_bitComplementH_apply]

/-- Elementary numerical bound $2\sqrt{2} < 3$. -/
theorem two_mul_sqrt_two_lt_three : 2 * Real.sqrt 2 < 3 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
    calc
      (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ < 3 ^ 2 := by norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Elementary numerical bound $2\sqrt{2} / 3 < 1$. -/
private theorem two_mul_sqrt_two_div_three_lt_one : 2 * Real.sqrt 2 / 3 < 1 := by
  linarith [two_mul_sqrt_two_lt_three]

/-- Theorem `\ref{thm:bellaterra}` (Bellaterra spectral bound): under `BellaterraRamanujanBound`,
for every $n \ge 1$, the Bellaterra level graph $B_n$ is connected, the eigenvalue $3$ of $M_n$
is simple, and $\|M_n|_{H_n}\| \le 2\sqrt{2}$. -/
theorem bellaterra_spectral_bound (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    (bellaterraGraph n).Connected ∧
      (∀ f : WordVec n → ℝ, bellaterraAdj n *ᵥ f = (3 : ℝ) • f → ∃ c : ℝ, f = fun _ ↦ c) ∧
      ‖bellaterraAdjH n‖ ≤ 2 * Real.sqrt 2 := by
  have hM : ‖bellaterraAdjH n‖ ≤ 2 * Real.sqrt 2 := by
    rw [norm_bellaterraAdjH_eq_norm_bellPaperAdjH]
    exact hBell n hn
  have hR : ‖bellaterraWalkH n‖ < 1 := by
    rw [norm_bellaterraWalkH_eq]
    linarith [two_mul_sqrt_two_lt_three]
  have hsimple :
      ∀ f : WordVec n → ℝ, bellaterraAdj n *ᵥ f = (3 : ℝ) • f → ∃ c : ℝ, f = fun _ ↦ c := by
    intro f hf
    let N : ℝ := (Fintype.card (WordVec n) : ℝ)
    have hN_pos : 0 < N := by
      dsimp [N]
      rw [Nat.cast_pos, Fintype.card_pos_iff]
      exact ⟨List.Vector.replicate n 0⟩
    let c : ℝ := (∑ u : WordVec n, f u) / N
    refine ⟨c, ?_⟩
    let gR : EuclideanSpace ℝ (WordVec n) := WithLp.toLp 2 (fun u ↦ f u - c)
    have hgR_sum : ∑ u : WordVec n, gR.ofLp u = 0 := by
      simp only [gR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [c, N]
      field_simp [ne_of_gt hN_pos]
      ring
    have hgR_eig : ∀ u : WordVec n, (bellaterraAdj n *ᵥ gR.ofLp) u = 3 * gR.ofLp u := by
      intro u
      have hfu : (bellaterraAdj n *ᵥ f) u = 3 * f u := congrFun hf u
      have hcu : (bellaterraAdj n *ᵥ fun _ ↦ c) u = 3 * c := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_bellaterraAdj_row]
      have hsub : (bellaterraAdj n *ᵥ gR.ofLp) u =
          (bellaterraAdj n *ᵥ f) u - (bellaterraAdj n *ᵥ fun _ ↦ c) u := by
        change (bellaterraAdj n *ᵥ (f - fun _ ↦ c)) u = _
        rw [Matrix.mulVec_sub, Pi.sub_apply]
      rw [hsub, hfu, hcu]
      dsimp [gR]
      ring
    let gC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun u ↦ (gR.ofLp u : ℂ))
    have hgC_mem : gC ∈ meanZeroSubspaceComplex n := by
      rw [mem_meanZeroSubspaceComplex_iff]
      have hsum : (∑ u : WordVec n, (gR.ofLp u : ℂ)) = ((∑ u : WordVec n, gR.ofLp u : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum, hgR_sum, Complex.ofReal_zero]
    let g : meanZeroSubspaceComplex n := ⟨gC, hgC_mem⟩
    have hg_zero : g = 0 := by
      by_contra hne
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hne
      have heig : bellaterraAdjH n g = (3 : ℂ) • g := by
        ext u
        have hcu : ((toComplexMat (bellaterraAdj n)) *ᵥ gC.ofLp) u =
            ((bellaterraAdj n *ᵥ gR.ofLp) u : ℂ) := by
          simp [toComplexMat_def, gC, Matrix.mulVec, dotProduct]
        change ((toComplexMat (bellaterraAdj n)) *ᵥ gC.ofLp) u = (3 : ℂ) * gC.ofLp u
        rw [hcu, hgR_eig u]
        simp [gC]
      have h3 : ‖(3 : ℂ)‖ * ‖g‖ ≤ ‖bellaterraAdjH n‖ * ‖g‖ := by
        calc
          ‖(3 : ℂ)‖ * ‖g‖ = ‖(3 : ℂ) • g‖ := (norm_smul (3 : ℂ) g).symm
          _ = ‖bellaterraAdjH n g‖ := by rw [← heig]
          _ ≤ ‖bellaterraAdjH n‖ * ‖g‖ := (bellaterraAdjH n).le_opNorm g
      have hle3 : ‖(3 : ℂ)‖ ≤ ‖bellaterraAdjH n‖ := le_of_mul_le_mul_right h3 hg_pos
      have hnorm3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [hnorm3] at hle3
      linarith [two_mul_sqrt_two_lt_three]
    ext u
    have hu := congrArg (fun v : meanZeroSubspaceComplex n ↦ (v.1.ofLp u).re) hg_zero
    have hsub : f u - c = 0 := by simpa [g, gC, gR] using hu
    linarith
  refine ⟨?_, hsimple, hM⟩
  classical
  refine ⟨fun u₀ v₀ ↦ ?_⟩
  by_contra hnr
  let S : Finset (WordVec n) := Finset.univ.filter fun u ↦ (bellaterraGraph n).Reachable u₀ u
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u₀⟩
  have hv₀ : v₀ ∉ S := fun h ↦ hnr (Finset.mem_filter.mp h).2
  let f : WordVec n → ℝ := fun u ↦ if u ∈ S then 1 else 0
  have hwalk : bellaterraWalk n *ᵥ f = f := by
    refine bellaterraWalk_mulVec_eq_self_of_comp_const n f fun v w hvw ↦ ?_
    have hvS : v ∈ S ↔ w ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.trans hvw, fun h ↦ h.trans hvw.symm⟩
    simp [f, hvS]
  have hadj : bellaterraAdj n *ᵥ f = (3 : ℝ) • f := by
    have := congrArg ((3 : ℝ) • ·) hwalk
    rw [bellaterraWalk_def, Matrix.smul_mulVec, smul_smul] at this
    norm_num at this
    exact this
  obtain ⟨c, hc⟩ := hsimple f hadj
  have h1 : f u₀ = c := congrFun hc u₀
  have h0 : f v₀ = c := congrFun hc v₀
  simp [f, hu₀, hv₀] at h1 h0
  linarith

/-- Theorem `\ref{thm:expansion}` (Aleshin spectral expansion): under `BellaterraRamanujanBound`,
for every $n \ge 1$:
1. Every complex eigenvalue $\mu$ of $K_n|_{H_n}$ satisfies $\|\mu\| \le 4\sqrt{2}$ (and every
   real eigenvalue lies in $[-4\sqrt{2}, 4\sqrt{2}]$);
2. $\|P_n|_{H_n}\| \le \frac{2\sqrt{2}}{3} < 1$;
3. The undirected Aleshin graph $A_n$ is connected and non-bipartite, with normalized two-sided
   spectral gap $\varepsilon_n^{\mathrm{A}} \ge 1 - \frac{2\sqrt{2}}{3} > 0$. -/
theorem aleshin_spectral_expansion (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    (∀ (μ : ℂ) (f : meanZeroSubspaceComplex n),
        f ≠ 0 → aleshinAdjH n f = μ • f → ‖μ‖ ≤ 4 * Real.sqrt 2) ∧
      (∀ (μ : ℝ) (f : meanZeroSubspaceComplex n),
        f ≠ 0 → aleshinAdjH n f = (μ : ℂ) • f →
          μ ∈ Set.Icc (-4 * Real.sqrt 2) (4 * Real.sqrt 2)) ∧
      ‖aleshinWalkH n‖ ≤ 2 * Real.sqrt 2 / 3 ∧
      (aleshinGraph n).Connected ∧
      ¬ IsBipartiteMultigraph (aleshinAdj n) ∧
      1 - 2 * Real.sqrt 2 / 3 ≤ aleshinSpectralGap n := by
  obtain ⟨_, _, hM⟩ := bellaterra_spectral_bound hBell hn
  have hR : ‖bellaterraWalkH n‖ ≤ 2 * Real.sqrt 2 / 3 := by
    rw [norm_bellaterraWalkH_eq]
    linarith
  have hP : ‖aleshinWalkH n‖ ≤ 2 * Real.sqrt 2 / 3 :=
    le_trans (norm_aleshinWalkH_le n) hR
  have hP_lt_one : ‖bellaterraWalkH n‖ < 1 :=
    lt_of_le_of_lt hR two_mul_sqrt_two_div_three_lt_one
  have heigC : ∀ (μ : ℂ) (f : meanZeroSubspaceComplex n),
      f ≠ 0 → aleshinAdjH n f = μ • f → ‖μ‖ ≤ 4 * Real.sqrt 2 := by
    intro μ f hf heig
    have heigP : aleshinWalkH n f = (μ / 6) • f := by
      rw [aleshinWalkH_eq_sixth]
      change ((1 / 6 : ℝ) : ℂ) • aleshinAdjH n f = (μ / 6) • f
      rw [heig, smul_smul]
      congr 1
      push_cast
      ring
    have hmu6 : ‖μ / 6‖ ≤ ‖bellaterraWalkH n‖ :=
      norm_eigenvalue_aleshinWalkH_le n hf heigP
    rw [norm_div, Complex.norm_ofNat] at hmu6
    linarith
  have heigR : ∀ (μ : ℝ) (f : meanZeroSubspaceComplex n),
      f ≠ 0 → aleshinAdjH n f = (μ : ℂ) • f →
        μ ∈ Set.Icc (-4 * Real.sqrt 2) (4 * Real.sqrt 2) := by
    intro μ f hf heig
    have h := heigC (μ : ℂ) f hf heig
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have habs := abs_le.mp h
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  refine ⟨heigC, heigR, hP, aleshinGraph_connected_of_norm_lt_one n hP_lt_one,
    not_isBipartiteMultigraph_aleshin_of_norm_lt_one n hP_lt_one, ?_⟩
  simp only [aleshinSpectralGap]
  linarith

end SpectralTransfer

end Papers.arxiv_2610_30662
