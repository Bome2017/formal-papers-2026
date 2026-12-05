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

public import Papers.arxiv_2610_30662.SpectralExpansion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Expansion and Directed Walk Contraction for Aleshin Level Graphs

This module formalizes Section 3 of Kharlampovich and Vdovina (`arXiv:2610.30662`), proving:
1. The Laplacian quadratic-form identity for the multiset edge boundary $|\partial S|$ of a
   subset $S \subset V_n$ of the degree-six undirected Aleshin multigraph $A_n$;
2. Corollary `\ref{cor:edge}` (`\eqref{eq:edge}`): every nonempty $S \subset V_n$ with
   $|S| \le 2^{n-1}$ satisfies $|\partial S| \ge (3 - 2\sqrt{2})|S|$, so the Cheeger
   edge-expansion constant satisfies $h(A_n) \ge 3 - 2\sqrt{2} > 0$;
3. The directed walk adjoint formula on observables and uniform contraction
   `\|Q_n^t|_{H_n}\| \le (2\sqrt{2}/3)^t` (`\eqref{eq:directed}`), together with exponential
   $L^2$-convergence of probability distributions to the uniform distribution.

## Main declarations

- **Edge boundary, Laplacian, and Corollary `\ref{cor:edge}`**:
  `edgeBoundaryCount`, `aleshinLaplacian`, `edgeBoundaryCount_eq_half_sum_sq`,
  `edgeBoundaryCount_eq_laplacian_quad`, `edgeBoundaryCount_ge_of_opNorm_le`,
  `aleshin_edge_expansion`, `aleshinEdgeExpansion`, `aleshin_cheeger_bound`.
- **Directed walk contraction (`\eqref{eq:directed}`)**:
  `aleshinDirWalk_transpose_mulVec`, `norm_aleshinDirWalkH_le_of_bellaterra`,
  `norm_aleshinDirWalkH_pow_le`, `uniformDist`, `aleshinDirWalk_pow_dist_to_uniform_le`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`), Section 3 (lines 690–769):
- `\ref{cor:edge}` (`\eqref{eq:edge}`):
  `edgeBoundaryCount_eq_half_sum_sq`, `edgeBoundaryCount_eq_laplacian_quad`,
  `edgeBoundaryCount_ge_of_opNorm_le`, `aleshin_edge_expansion`, `aleshin_cheeger_bound`.
- Directed walk contraction (`\eqref{eq:directed}`):
  `aleshinDirWalk_transpose_mulVec`, `norm_aleshinDirWalkH_le_of_bellaterra`,
  `norm_aleshinDirWalkH_pow_le`, `aleshinDirWalk_pow_dist_to_uniform_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Multigraph Edge Boundary, Laplacian, and Corollary `\ref{cor:edge}` -/

section EdgeExpansion

/-- Multiset count $|\partial S|$ of undirected edges in $A_n$ with one endpoint in $S$ and
one endpoint outside $S$, counted with edge multiplicities (loops contribute zero). -/
noncomputable def edgeBoundaryCount (n : ℕ) (S : Finset (WordVec n)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, aleshinAdj n v u

/-- Graph Laplacian $L_n = 6I - K_n$ of the degree-six undirected Aleshin multigraph $A_n$. -/
noncomputable def aleshinLaplacian (n : ℕ) : Matrix (WordVec n) (WordVec n) ℝ :=
  (6 : ℝ) • 1 - aleshinAdj n

/-- Centered indicator vector $f_S = \mathbf{1}_S - \frac{|S|}{2^n}\mathbf{1}$ on $V_n$. -/
noncomputable def centeredIndicator (n : ℕ) (S : Finset (WordVec n)) (u : WordVec n) : ℝ :=
  (if u ∈ S then 1 else 0) - (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ)

/-- Every entry of `edgeBoundaryCount n S` is nonnegative. -/
theorem edgeBoundaryCount_nonneg (n : ℕ) (S : Finset (WordVec n)) :
    0 ≤ edgeBoundaryCount n S := by
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact aleshinAdj_nonneg n v u

/-- The centered indicator $f_S$ has zero sum over $V_n$. -/
theorem sum_centeredIndicator_eq_zero (n : ℕ) (S : Finset (WordVec n)) :
    ∑ u : WordVec n, centeredIndicator n S u = 0 := by
  let N : ℝ := (Fintype.card (WordVec n) : ℝ)
  let s : ℝ := (S.card : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨List.Vector.replicate n 0⟩
  simp only [centeredIndicator, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change s - N * (s / N) = 0
  field_simp [ne_of_gt hN_pos]
  ring

/-- Squared Euclidean norm $\|f_S\|^2 = |S|(1 - |S|/2^n)$. -/
theorem sum_sq_centeredIndicator (n : ℕ) (S : Finset (WordVec n)) :
    ∑ u : WordVec n, (centeredIndicator n S u) ^ 2 =
      (S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ)) := by
  let N : ℝ := (Fintype.card (WordVec n) : ℝ)
  let s : ℝ := (S.card : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨List.Vector.replicate n 0⟩
  have hsplit : ∑ u : WordVec n, (centeredIndicator n S u) ^ 2 =
      (∑ u ∈ S, (centeredIndicator n S u) ^ 2) +
        ∑ u ∈ Finset.univ \ S, (centeredIndicator n S u) ^ 2 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext u; simp
  have h1 : ∑ u ∈ S, (centeredIndicator n S u) ^ 2 = s * (1 - s / N) ^ 2 := by
    have : ∑ u ∈ S, (centeredIndicator n S u) ^ 2 = ∑ _u ∈ S, (1 - s / N) ^ 2 :=
      Finset.sum_congr rfl fun u hu ↦ by simp [centeredIndicator, hu, s, N]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ u ∈ Finset.univ \ S, (centeredIndicator n S u) ^ 2 = (N - s) * (-(s / N)) ^ 2 := by
    have hcard : ((Finset.univ \ S).card : ℝ) = N - s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ S)]
    have : ∑ u ∈ Finset.univ \ S, (centeredIndicator n S u) ^ 2 =
        ∑ _u ∈ Finset.univ \ S, (-(s / N)) ^ 2 :=
      Finset.sum_congr rfl fun u hu ↦ by
        simp [centeredIndicator, (Finset.mem_sdiff.mp hu).2, s, N]
    rw [this, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsplit, h1, h2]
  change s * (1 - s / N) ^ 2 + (N - s) * (-(s / N)) ^ 2 = s * (1 - s / N)
  field_simp [ne_of_gt hN_pos]
  ring

/-- Quadratic-form Dirichlet identity:
$|\partial S| = \frac{1}{2} \sum_{u,v \in V_n} (K_n)_{vu} (f_S(u) - f_S(v))^2$. -/
theorem edgeBoundaryCount_eq_half_sum_sq (n : ℕ) (S : Finset (WordVec n)) :
    edgeBoundaryCount n S =
      (1 / 2 : ℝ) * ∑ u : WordVec n, ∑ v : WordVec n,
        aleshinAdj n v u * (centeredIndicator n S u - centeredIndicator n S v) ^ 2 := by
  have hdiff : ∀ u v : WordVec n,
      (centeredIndicator n S u - centeredIndicator n S v) ^ 2 =
        ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 := by
    intro u v
    simp only [centeredIndicator]
    ring
  simp_rw [hdiff]
  have hsum_split : ∀ g : WordVec n → WordVec n → ℝ,
      (∑ u : WordVec n, ∑ v : WordVec n, g u v) =
        (∑ u ∈ S, ∑ v ∈ S, g u v) +
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, g u v) +
        (∑ u ∈ Finset.univ \ S, ∑ v ∈ S, g u v) +
        (∑ u ∈ Finset.univ \ S, ∑ v ∈ Finset.univ \ S, g u v) := by
    intro g
    have houter : ∀ h : WordVec n → ℝ,
        (∑ u : WordVec n, h u) = (∑ u ∈ S, h u) + ∑ u ∈ Finset.univ \ S, h u := by
      intro h
      rw [← Finset.sum_union disjoint_sdiff_self_right]
      congr 1; ext u; simp
    rw [houter]
    simp_rw [houter, Finset.sum_add_distrib]
    ring
  rw [hsum_split]
  have hSS : ∑ u ∈ S, ∑ v ∈ S,
      aleshinAdj n v u * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    simp [hu, hv]
  have hCC : ∑ u ∈ Finset.univ \ S, ∑ v ∈ Finset.univ \ S,
      aleshinAdj n v u * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    simp [(Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2]
  have hSC : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S,
      aleshinAdj n v u * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 =
        edgeBoundaryCount n S := by
    rw [edgeBoundaryCount]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp [hu, (Finset.mem_sdiff.mp hv).2]
  have hCS : ∑ u ∈ Finset.univ \ S, ∑ v ∈ S,
      aleshinAdj n v u * ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 =
        edgeBoundaryCount n S := by
    rw [edgeBoundaryCount, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    simp [(Finset.mem_sdiff.mp hu).2, hv, (isSymm_aleshinAdj n).apply v u]
  rw [hSS, hCC, hSC, hCS]
  ring

/-- Laplacian quadratic-form identity $|\partial S| = \langle f_S, L_n f_S \rangle$. -/
theorem edgeBoundaryCount_eq_laplacian_quad (n : ℕ) (S : Finset (WordVec n)) :
    edgeBoundaryCount n S =
      ∑ u : WordVec n, centeredIndicator n S u *
        (aleshinLaplacian n *ᵥ centeredIndicator n S) u := by
  let f := centeredIndicator n S
  have hquad : ∑ u : WordVec n, f u * (aleshinLaplacian n *ᵥ f) u =
      6 * ∑ u : WordVec n, (f u) ^ 2 -
        ∑ u : WordVec n, ∑ v : WordVec n, aleshinAdj n u v * f u * f v := by
    rw [aleshinLaplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · have h6 : ∀ u : WordVec n, f u * (6 * f u) = 6 * (f u) ^ 2 := fun u ↦ by ring
      simp_rw [h6]
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hhalf : (1 / 2 : ℝ) * ∑ u : WordVec n, ∑ v : WordVec n,
      aleshinAdj n v u * (f u - f v) ^ 2 =
      6 * ∑ u : WordVec n, (f u) ^ 2 -
        ∑ u : WordVec n, ∑ v : WordVec n, aleshinAdj n u v * f u * f v := by
    have hexp : ∀ u v : WordVec n,
        aleshinAdj n v u * (f u - f v) ^ 2 =
          aleshinAdj n v u * (f u) ^ 2 + aleshinAdj n v u * (f v) ^ 2 -
            2 * (aleshinAdj n u v * f u * f v) := by
      intro u v
      rw [(isSymm_aleshinAdj n).apply v u]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ u : WordVec n, ∑ v : WordVec n, aleshinAdj n v u * (f u) ^ 2 =
        6 * ∑ u : WordVec n, (f u) ^ 2 := by
      simp_rw [← Finset.sum_mul]
      have hcol : ∀ u : WordVec n, ∑ v : WordVec n, aleshinAdj n v u = 6 := by
        intro u
        have hsym : ∑ v : WordVec n, aleshinAdj n v u = ∑ v : WordVec n, aleshinAdj n u v :=
          Finset.sum_congr rfl fun v _ ↦ (isSymm_aleshinAdj n).apply u v
        rw [hsym, sum_aleshinAdj_row]
      simp_rw [hcol]
      rw [← Finset.mul_sum]
    have hs2 : ∑ u : WordVec n, ∑ v : WordVec n, aleshinAdj n v u * (f v) ^ 2 =
        6 * ∑ v : WordVec n, (f v) ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_aleshinAdj_row, ← Finset.mul_sum]
    have hs3 : ∑ u : WordVec n, ∑ v : WordVec n, 2 * (aleshinAdj n u v * f u * f v) =
        2 * ∑ u : WordVec n, ∑ v : WordVec n, aleshinAdj n u v * f u * f v := by
      simp_rw [← Finset.mul_sum]
    rw [hs1, hs2, hs3]
    ring
  rw [edgeBoundaryCount_eq_half_sum_sq, hquad, hhalf]

/-- Spectral lower bound on edge boundary: if $\|P_n|_{H_n}\| \le 1 - \varepsilon$, then
$|\partial S| \ge 6 \varepsilon |S|(1 - |S|/2^n)$ for every $S \subset V_n$. -/
theorem edgeBoundaryCount_ge_of_opNorm_le (n : ℕ) (S : Finset (WordVec n)) {ε : ℝ}
    (hP : ‖aleshinWalkH n‖ ≤ 1 - ε) :
    6 * ε * (S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ)) ≤
      edgeBoundaryCount n S := by
  let f : WordVec n → ℝ := centeredIndicator n S
  let fC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun u ↦ (f u : ℂ))
  have hfC_mem : fC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ u : WordVec n, (f u : ℂ)) = ((∑ u : WordVec n, f u : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, sum_centeredIndicator_eq_zero, Complex.ofReal_zero]
  let g : meanZeroSubspaceComplex n := ⟨fC, hfC_mem⟩
  have hnorm_sq : ‖g‖ ^ 2 = ∑ u : WordVec n, (f u) ^ 2 := by
    change ‖fC‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [fC, Real.norm_eq_abs, sq_abs]
  have hwalk_inner :
      ∑ u : WordVec n, f u * (aleshinWalk n *ᵥ f) u ≤ (1 - ε) * ‖g‖ ^ 2 := by
    have hre : (inner (𝕜 := ℂ) g (aleshinWalkH n g)).re =
        ∑ u : WordVec n, f u * (aleshinWalk n *ᵥ f) u := by
      change (inner (𝕜 := ℂ) fC (matCLM (toComplexMat (aleshinWalk n)) fC)).re = _
      rw [PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmul : (matCLM (toComplexMat (aleshinWalk n)) fC).ofLp u =
          ((aleshinWalk n *ᵥ f) u : ℂ) := by
        simp [matCLM_def, toComplexMat_def, fC, Matrix.mulVec, dotProduct]
      rw [hmul, RCLike.inner_apply]
      simp [fC, mul_comm]
    have hcs : (inner (𝕜 := ℂ) g (aleshinWalkH n g)).re ≤ ‖g‖ * ‖aleshinWalkH n g‖ := by
      calc
        (inner (𝕜 := ℂ) g (aleshinWalkH n g)).re ≤ ‖inner (𝕜 := ℂ) g (aleshinWalkH n g)‖ :=
          Complex.re_le_norm _
        _ ≤ ‖g‖ * ‖aleshinWalkH n g‖ := norm_inner_le_norm _ _
    have hop : ‖g‖ * ‖aleshinWalkH n g‖ ≤ (1 - ε) * ‖g‖ ^ 2 := by
      calc
        ‖g‖ * ‖aleshinWalkH n g‖ ≤ ‖g‖ * (‖aleshinWalkH n‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left ((aleshinWalkH n).le_opNorm g) (norm_nonneg g)
        _ ≤ ‖g‖ * ((1 - ε) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (norm_nonneg g)) (norm_nonneg g)
        _ = (1 - ε) * ‖g‖ ^ 2 := by ring
    linarith
  have hlap : edgeBoundaryCount n S =
      6 * ∑ u : WordVec n, (f u) ^ 2 - 6 * ∑ u : WordVec n, f u * (aleshinWalk n *ᵥ f) u := by
    rw [edgeBoundaryCount_eq_laplacian_quad]
    change ∑ u : WordVec n, f u * (aleshinLaplacian n *ᵥ f) u = _
    have hvec : ∀ u : WordVec n,
        (aleshinLaplacian n *ᵥ f) u = 6 * f u - 6 * (aleshinWalk n *ᵥ f) u := by
      intro u
      rw [aleshinLaplacian, aleshinWalk_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hvec, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hnorm_sq] at hwalk_inner
  have hlin : 6 * ε * ∑ u : WordVec n, (f u) ^ 2 ≤
      6 * ∑ u : WordVec n, (f u) ^ 2 - 6 * ∑ u : WordVec n, f u * (aleshinWalk n *ᵥ f) u := by
    linarith
  rw [sum_sq_centeredIndicator] at hlin
  rw [hlap, sum_sq_centeredIndicator]
  linarith

/-- Corollary `\ref{cor:edge}` (`\eqref{eq:edge}`): under `BellaterraRamanujanBound`, for every
$n \ge 1$ and every subset $S \subset V_n$ with $0 < |S| \le 2^{n-1}$,
$|\partial S| \ge (3 - 2\sqrt{2})|S|$. -/
theorem aleshin_edge_expansion (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (WordVec n)) (hS_pos : 0 < S.card) (hS_half : S.card ≤ 2 ^ (n - 1)) :
    (3 - 2 * Real.sqrt 2) * (S.card : ℝ) ≤ edgeBoundaryCount n S := by
  obtain ⟨_, _, hP, _, _, _⟩ := aleshin_spectral_expansion hBell hn
  have hP' : ‖aleshinWalkH n‖ ≤ 1 - (1 - 2 * Real.sqrt 2 / 3) := by linarith
  have hbound := edgeBoundaryCount_ge_of_opNorm_le n S hP'
  have hcardN : Fintype.card (WordVec n) = 2 ^ n := by
    simp [WordVec_def]
  have hhalf_real : (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ) ≤ 1 / 2 := by
    rw [hcardN]
    have hpow : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hs_le : (S.card : ℝ) ≤ (2 ^ (n - 1) : ℕ) := Nat.cast_le.mpr hS_half
    have h2pos : (0 : ℝ) < (2 ^ (n - 1) : ℕ) := by positivity
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs_pos_real : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have hs_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := le_of_lt hs_pos_real
  have heps_pos : 0 < 1 - 2 * Real.sqrt 2 / 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]
  let x : ℝ := (1 - 2 * Real.sqrt 2 / 3) * (S.card : ℝ)
  have hx_nonneg : 0 ≤ x := mul_nonneg (le_of_lt heps_pos) hs_nonneg
  have hstep : 3 * x ≤ 6 * x * (1 - (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ)) := by
    nlinarith
  have h3eps : 3 * x = (3 - 2 * Real.sqrt 2) * (S.card : ℝ) := by
    dsimp [x]
    ring
  have hrhs : 6 * x * (1 - (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ)) =
      6 * (1 - 2 * Real.sqrt 2 / 3) * (S.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card (WordVec n) : ℝ)) := by
    dsimp [x]
    ring
  rw [← h3eps]
  linarith [hstep, hrhs, hbound]

/-- Edge-expansion (Cheeger) constant
$h(A_n) = \min_{0 < |S| \le |V_n|/2} \frac{|\partial S|}{|S|}$. -/
noncomputable def aleshinEdgeExpansion (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ S : Finset (WordVec n),
    0 < S.card ∧ S.card ≤ 2 ^ (n - 1) ∧ r = edgeBoundaryCount n S / (S.card : ℝ) }

/-- Corollary `\ref{cor:edge}`: under `BellaterraRamanujanBound`, for every $n \ge 1$,
$h(A_n) \ge 3 - 2\sqrt{2} > 0$. -/
theorem aleshin_cheeger_bound (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    3 - 2 * Real.sqrt 2 ≤ aleshinEdgeExpansion n ∧ 0 < 3 - 2 * Real.sqrt 2 := by
  have hpos : 0 < 3 - 2 * Real.sqrt 2 := by
    linarith [two_mul_sqrt_two_lt_three]
  refine ⟨?_, hpos⟩
  let w₀ : WordVec n := List.Vector.replicate n 0
  let S₀ : Finset (WordVec n) := {w₀}
  have hS₀_pos : 0 < S₀.card := by simp [S₀]
  have hS₀_half : S₀.card ≤ 2 ^ (n - 1) := by
    simp only [S₀, Finset.card_singleton]
    exact Nat.one_le_two_pow
  refine le_csInf ⟨edgeBoundaryCount n S₀ / (S₀.card : ℝ), S₀, hS₀_pos, hS₀_half, rfl⟩ ?_
  rintro r ⟨S, hS_pos, hS_half, rfl⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  rw [le_div_iff₀ hcard_pos]
  exact aleshin_edge_expansion hBell hn S hS_pos hS_half

end EdgeExpansion

/-! ### 2. Directed Walk Action on Observables and Contraction (`\eqref{eq:directed}`) -/

section DirectedWalkContraction

/-- Action of the adjoint directed walk $Q_n^*$ on observables (line 743):
$(Q_n^* f)(w) = \frac{f(a(w)) + f(b(w)) + f(c(w))}{3}$. -/
theorem aleshinDirWalk_transpose_mulVec (n : ℕ) (f : WordVec n → ℝ) (w : WordVec n) :
    ((aleshinDirWalk n)ᵀ *ᵥ f) w =
      (f (aleshinLevelPerm n .a w) + f (aleshinLevelPerm n .b w) +
        f (aleshinLevelPerm n .c w)) / 3 := by
  rw [aleshinDirWalk_def, aleshinDirAdj_def, Matrix.transpose_smul, Matrix.smul_mulVec,
    Matrix.transpose_add, Matrix.transpose_add, Matrix.add_mulVec, Matrix.add_mulVec,
    aleshinPermMat_def, aleshinPermMat_def, aleshinPermMat_def,
    permMat_transpose, permMat_transpose, permMat_transpose]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, permMat_mulVec, inv_inv]
  ring

/-- Single-step contraction (`\eqref{eq:directed}`): under `BellaterraRamanujanBound`, for every
$n \ge 1$, $\|Q_n|_{H_n}\| = \|Q_n^*|_{H_n}\| \le \frac{2\sqrt{2}}{3}$. -/
theorem norm_aleshinDirWalkH_le_of_bellaterra (hBell : BellaterraRamanujanBound) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖aleshinDirWalkH n‖ = ‖aleshinDirWalkAdjH n‖ ∧
      ‖aleshinDirWalkH n‖ ≤ 2 * Real.sqrt 2 / 3 := by
  obtain ⟨_, _, hM⟩ := bellaterra_spectral_bound hBell hn
  have h1 := norm_aleshinDirWalkH_eq n
  have h2 := norm_aleshinDirWalkAdjH_eq n
  have hR : ‖bellaterraWalkH n‖ ≤ 2 * Real.sqrt 2 / 3 := by
    rw [norm_bellaterraWalkH_eq]
    linarith
  exact ⟨h1.trans h2.symm, h1.trans_le hR⟩

/-- Multi-step contraction (`\eqref{eq:directed}`): under `BellaterraRamanujanBound`, for every
$n \ge 1$ and $t \ge 0$, $\|Q_n^t|_{H_n}\| \le \left(\frac{2\sqrt{2}}{3}\right)^t$. -/
theorem norm_aleshinDirWalkH_pow_le (hBell : BellaterraRamanujanBound) {n : ℕ}
    (hn : 1 ≤ n) (t : ℕ) :
    ‖(aleshinDirWalkH n) ^ t‖ ≤ (2 * Real.sqrt 2 / 3) ^ t := by
  obtain ⟨_, hQ⟩ := norm_aleshinDirWalkH_le_of_bellaterra hBell hn
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp
  | succ t ih =>
    rw [pow_succ', pow_succ']
    calc
      ‖aleshinDirWalkH n * (aleshinDirWalkH n) ^ t‖
          ≤ ‖aleshinDirWalkH n‖ * ‖(aleshinDirWalkH n) ^ t‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * Real.sqrt 2 / 3) * (2 * Real.sqrt 2 / 3) ^ t :=
            mul_le_mul hQ ih (norm_nonneg _) (by positivity)

/-- Uniform probability distribution $u = 2^{-n} \mathbf{1}$ on $V_n$. -/
noncomputable def uniformDist (n : ℕ) : WordVec n → ℝ :=
  fun _ ↦ 1 / (Fintype.card (WordVec n) : ℝ)

/-- Definitional unfolding of `uniformDist n`. -/
theorem uniformDist_def (n : ℕ) :
    uniformDist n = fun _ ↦ 1 / (Fintype.card (WordVec n) : ℝ) := rfl

/-- `aleshinDirWalk n` fixes the uniform distribution $u = 2^{-n}\mathbf{1}$. -/
theorem aleshinDirWalk_mulVec_uniformDist (n : ℕ) :
    aleshinDirWalk n *ᵥ uniformDist n = uniformDist n := by
  ext v
  simp only [Matrix.mulVec, dotProduct, uniformDist_def, ← Finset.sum_mul]
  have hrow : ∑ u : WordVec n, aleshinDirWalk n v u = 1 := by
    rw [aleshinDirWalk_def, aleshinDirAdj_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, aleshinPermMat_def]
    have hr : ∀ s : AutomatonState,
        ∑ u : WordVec n, permMat ℝ (aleshinLevelPerm n s) v u = 1 := by
      intro s
      simp_rw [permMat_apply]
      rw [Finset.sum_eq_single ((aleshinLevelPerm n s)⁻¹ v)]
      · simp
      · intro u _ hu
        have hvu : v ≠ aleshinLevelPerm n s u := fun h ↦ hu (by simp [h])
        simp [hvu]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hr .a, hr .b, hr .c]
    norm_num
  rw [hrow, one_mul]

/-- $L^2$-contraction of probability distributions toward $u = 2^{-n}\mathbf{1}$ (line 766):
for every $\mu$ with $\sum_{w \in V_n} \mu(w) = 1$ and every $t \ge 0$,
$\|Q_n^t \mu - u\| \le \left(\frac{2\sqrt{2}}{3}\right)^t \|\mu - u\|$. -/
theorem aleshinDirWalk_pow_dist_to_uniform_le (hBell : BellaterraRamanujanBound) {n : ℕ}
    (hn : 1 ≤ n) (μ : WordVec n → ℝ) (hμ : ∑ w : WordVec n, μ w = 1) (t : ℕ) :
    ‖(WithLp.toLp 2 ((aleshinDirWalk n ^ t) *ᵥ μ - uniformDist n) :
        EuclideanSpace ℝ (WordVec n))‖ ≤
      (2 * Real.sqrt 2 / 3) ^ t *
        ‖(WithLp.toLp 2 (μ - uniformDist n) : EuclideanSpace ℝ (WordVec n))‖ := by
  let N : ℝ := (Fintype.card (WordVec n) : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨List.Vector.replicate n 0⟩
  let δ : WordVec n → ℝ := μ - uniformDist n
  have hδ_sum : ∑ w : WordVec n, δ w = 0 := by
    simp only [δ, Pi.sub_apply, Finset.sum_sub_distrib, hμ, uniformDist_def, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change 1 - N * (1 / N) = 0
    field_simp [ne_of_gt hN_pos]
    ring
  let δC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun w ↦ (δ w : ℂ))
  have hδC_mem : δC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ w : WordVec n, (δ w : ℂ)) = ((∑ w : WordVec n, δ w : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hδ_sum, Complex.ofReal_zero]
  let g : meanZeroSubspaceComplex n := ⟨δC, hδC_mem⟩
  have hpow_u : ∀ k : ℕ, (aleshinDirWalk n ^ k) *ᵥ uniformDist n = uniformDist n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, aleshinDirWalk_mulVec_uniformDist]
  have hdiff : (aleshinDirWalk n ^ t) *ᵥ μ - uniformDist n = (aleshinDirWalk n ^ t) *ᵥ δ := by
    rw [← hpow_u t, ← Matrix.mulVec_sub]
  have hpow_g : ∀ k : ℕ,
      (((aleshinDirWalkH n) ^ k) g).1 =
        WithLp.toLp 2 (fun w ↦ (((aleshinDirWalk n ^ k) *ᵥ δ) w : ℂ)) := by
    intro k
    induction k with
    | zero =>
      ext w
      simp [g, δC]
    | succ k ih =>
      ext w
      rw [pow_succ']
      have hstep : (((aleshinDirWalkH n) (((aleshinDirWalkH n) ^ k) g)).1).ofLp w =
          ((aleshinDirWalk n *ᵥ (((aleshinDirWalk n ^ k) *ᵥ δ))) w : ℂ) := by
        change (matCLM (toComplexMat (aleshinDirWalk n))
          (((aleshinDirWalkH n) ^ k) g).1).ofLp w = _
        rw [ih]
        simp [matCLM_def, toComplexMat_def, Matrix.mulVec, dotProduct]
      change (((aleshinDirWalkH n) (((aleshinDirWalkH n) ^ k) g)).1).ofLp w = _
      rw [hstep, Matrix.mulVec_mulVec, ← pow_succ']
  have hnorm_real : ∀ v : WordVec n → ℝ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (WordVec n))‖ =
        ‖(WithLp.toLp 2 (fun w ↦ (v w : ℂ)) : EuclideanSpace ℂ (WordVec n))‖ := by
    intro v
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (WordVec n))‖ ^ 2 =
        ‖(WithLp.toLp 2 (fun w ↦ (v w : ℂ)) : EuclideanSpace ℂ (WordVec n))‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (WordVec n)),
      norm_nonneg (WithLp.toLp 2 (fun w ↦ (v w : ℂ)) : EuclideanSpace ℂ (WordVec n))]
  rw [hdiff, hnorm_real, hnorm_real δ]
  have hlhs : ‖(WithLp.toLp 2 (fun w ↦ (((aleshinDirWalk n ^ t) *ᵥ δ) w : ℂ)) :
      EuclideanSpace ℂ (WordVec n))‖ = ‖((aleshinDirWalkH n) ^ t) g‖ := by
    change _ = ‖(((aleshinDirWalkH n) ^ t) g).1‖
    rw [hpow_g t]
  rw [hlhs]
  calc
    ‖((aleshinDirWalkH n) ^ t) g‖ ≤ ‖(aleshinDirWalkH n) ^ t‖ * ‖g‖ :=
      ((aleshinDirWalkH n) ^ t).le_opNorm g
    _ ≤ (2 * Real.sqrt 2 / 3) ^ t * ‖g‖ :=
      mul_le_mul_of_nonneg_right (norm_aleshinDirWalkH_pow_le hBell hn t) (norm_nonneg g)

end DirectedWalkContraction

end Papers.arxiv_2610_30662
