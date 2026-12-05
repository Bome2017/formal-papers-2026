module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Remarks on pairwise
   comparisons, transition amplitudes, and qubit states", arXiv:2605.04092 (v1),
   https://arxiv.org/abs/2605.04092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2605_04092.BargmannDefects
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Realizability, Incomplete Comparisons, and Non-Unitary Aspects

This module formalizes Section 5 of Jean-Pierre Magnot, *"Remarks on pairwise comparisons,
transition amplitudes, and qubit states"* (`arXiv:2605.04092v1`):

1. **Gram matrix characterization and phase realizability** (Section 5.1, Proposition 5.1,
   Corollary 5.2, and Proposition 5.4):
   - `exists_normalized_qubitFamily_gram_eq_iff`: an $N \times N$ complex matrix $G$ is the Gram
     matrix of normalized qubit vectors $\psi_1, \dots, \psi_N \in \mathbb{C}^2$ if and only if $G$
     is Hermitian, positive semidefinite, has diagonal entries $g_{ii} = 1$, and satisfies
     $\mathrm{rank}(G) \le 2$.
   - `IsPhaseRealizable` and `isPhaseRealizable_iff_exists_gram`: realizability of a phase
     comparison matrix $U \in \mathrm{PC}_N(U(1))$ by a non-orthogonal qubit family holds if and
     only if $U$ lifts to a rank-at-most-$2$ positive semidefinite Gram matrix with unit diagonal
     and nonzero entries.
   - `exists_nonrealizable_phasePCMatrix`: explicit $4 \times 4$ counterexample showing that not
     every $U \in \mathrm{PC}_4(U(1))$ is realizable by qubit states.
   - `isPhaseRealizable_of_isMultiplicativelyTransitive` and
     `isPhaseRealizable_of_defect_eq_one`: every multiplicatively transitive (coherent) phase
     comparison matrix is realizable by a single projective ray with varying phase factors.
2. **Incomplete pairwise comparisons and support graphs** (Section 5.2):
   - `supportGraph`: the simple graph $\Gamma_\psi$ on `Fin N` with edges $\{i, j\}$ ($i \ne j$)
     where $\langle \psi_i, \psi_j \rangle \ne 0$.
   - `partialPhaseComparison`, `partialPhaseMatrix`, `partialPhaseComparison_self`, and
     `partialPhaseComparison_symm`: the partially defined $U(1)$-valued reciprocal comparison
     matrix $U^\partial$ on non-orthogonal pairs.
   - `IsSupportTriangle`, `isSupportTriangle_iff`, `partialTriangularDefect`, and
     `partialTriangularDefect_eq_normalizedBargmannInvariant`: partial triangular defects
     $\kappa_{ijk}^{\partial}$ on triangles of $\Gamma_\psi$ coincide with normalized Bargmann
     invariants.
   - `supportGraph_compl_adj_unique` and `supportGraph_compl_degree_le_one`: when the rays
     $[\psi_1], \dots, [\psi_N] \in \mathbb{CP}^1$ are pairwise distinct, every vertex of the
     complement graph $\Gamma_\psi^c$ has degree at most $1$ (the orthogonality graph is a
     matching).
3. **Modulus–phase splitting and intended-domain non-vacuity** (Section 5.3):
   - `bargmannInvariant_eq_sqrt_transitionProb_mul_triangularDefect`: factorization
     $\mathrm{B}_{ijk} = \sqrt{p_{ij}} \, \sqrt{p_{jk}} \, \sqrt{p_{ki}} \, \kappa_{ijk}$
     combining transition probabilities and triangular defects.
   - `intendedDomain_nonorthogonal_qubit_witness`: explicit three-state non-orthogonal qubit
     family in $\mathbb{C}^2$ with pairwise distinct projective rays, Bargmann invariant
     $(1 + i)/4$, and nontrivial triangular defect $\kappa_{012} \ne 1$.

## Main declarations

- `Papers.arxiv_2605_04092.exists_normalized_qubitFamily_gram_eq_iff`,
  `Papers.arxiv_2605_04092.IsPhaseRealizable`,
  `Papers.arxiv_2605_04092.isPhaseRealizable_iff`,
  `Papers.arxiv_2605_04092.isPhaseRealizable_iff_exists_gram`,
  `Papers.arxiv_2605_04092.exists_nonrealizable_phasePCMatrix`,
  `Papers.arxiv_2605_04092.isPhaseRealizable_of_isMultiplicativelyTransitive`,
  `Papers.arxiv_2605_04092.isPhaseRealizable_of_defect_eq_one`.
- `Papers.arxiv_2605_04092.supportGraph`,
  `Papers.arxiv_2605_04092.partialPhaseComparison`,
  `Papers.arxiv_2605_04092.partialPhaseComparison_def`,
  `Papers.arxiv_2605_04092.partialPhaseMatrix`,
  `Papers.arxiv_2605_04092.partialPhaseComparison_self`,
  `Papers.arxiv_2605_04092.partialPhaseComparison_symm`,
  `Papers.arxiv_2605_04092.IsSupportTriangle`,
  `Papers.arxiv_2605_04092.isSupportTriangle_iff`,
  `Papers.arxiv_2605_04092.partialTriangularDefect`,
  `Papers.arxiv_2605_04092.partialTriangularDefect_def`,
  `Papers.arxiv_2605_04092.partialTriangularDefect_eq_normalizedBargmannInvariant`,
  `Papers.arxiv_2605_04092.supportGraph_compl_adj_unique`,
  `Papers.arxiv_2605_04092.supportGraph_compl_degree_le_one`.
- `Papers.arxiv_2605_04092.bargmannInvariant_eq_sqrt_transitionProb_mul_triangularDefect`,
  `Papers.arxiv_2605_04092.intendedDomain_nonorthogonal_qubit_witness`,
  `Papers.arxiv_2605_04092.intendedDomain_incomplete_qubit_witness`.

## Source correspondence

- `main21.tex` (`arXiv:2605.04092v1`, Section 5):
  - Section 5.1, Gram matrix characterization (Proposition 5.1,
    `\label{prop:gram-characterization}`):
    `exists_normalized_qubitFamily_gram_eq_iff`.
  - Section 5.1, phase comparison matrix realizability (Corollary 5.2,
    `\label{cor:phase-realizability}`):
    `IsPhaseRealizable`, `isPhaseRealizable_iff_exists_gram`,
    `exists_nonrealizable_phasePCMatrix`.
  - Section 5.1, realizability of coherent phase comparison matrices (Proposition 5.4,
    `\label{prop:coherent-realizable}`):
    `isPhaseRealizable_of_isMultiplicativelyTransitive`, `isPhaseRealizable_of_defect_eq_one`.
  - Section 5.2, support graph, partial phase comparison matrix, partial triangular defect,
    and matching bound on the complement graph:
    `supportGraph`, `partialPhaseComparison`, `partialPhaseMatrix`,
    `partialPhaseComparison_self`, `partialPhaseComparison_symm`, `IsSupportTriangle`,
    `isSupportTriangle_iff`, `partialTriangularDefect`,
    `partialTriangularDefect_eq_normalizedBargmannInvariant`, `supportGraph_compl_adj_unique`,
    `supportGraph_compl_degree_le_one`, `intendedDomain_incomplete_qubit_witness`.
  - Section 5.3, modulus–phase factorization in terms of transition probabilities and non-vacuity:
    `bargmannInvariant_eq_sqrt_transitionProb_mul_triangularDefect`,
    `intendedDomain_nonorthogonal_qubit_witness`.
-/

public section

open Complex Matrix QuantumInformation
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace Papers.arxiv_2605_04092

/-! ### 1. Gram Matrix Characterization and Phase Realizability -/

section Realizability

/-- Characterization of Gram matrices of normalized qubit families: an $N \times N$ complex
matrix $G$ arises as the Gram matrix $g_{ij} = \langle \psi_i, \psi_j \rangle$ of normalized
vectors $\psi_1, \dots, \psi_N \in \mathbb{C}^2$ if and only if $G$ is Hermitian, positive
semidefinite, has diagonal entries $g_{ii} = 1$, and has $\mathrm{rank}(G) \le 2$. -/
theorem exists_normalized_qubitFamily_gram_eq_iff {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) :
    (∃ ψ : Fin N → QubitVec, (∀ i : Fin N, IsNormalizedState (ψ i)) ∧ qubitGramMatrix ψ = G) ↔
      G.IsHermitian ∧ G.PosSemidef ∧ (∀ i : Fin N, G i i = 1) ∧ G.rank ≤ 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hnorm, rfl⟩
    exact ⟨qubitGramMatrix_isHermitian ψ, qubitGramMatrix_posSemidef ψ,
      qubitGramMatrix_diag hnorm, qubitGramMatrix_rank_le_two ψ⟩
  · rintro ⟨hH, hpsd, hdiag, hrank⟩
    let S := {k : Fin N // hH.eigenvalues k ≠ 0}
    have hcard : Fintype.card S ≤ 2 := by
      rw [← hH.rank_eq_card_non_zero_eigs]; exact hrank
    let ι : S ↪ Fin 2 :=
      (Fintype.equivFin S).toEmbedding.trans ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
    let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
    let D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun k ↦ (Real.sqrt (hH.eigenvalues k) : ℂ))
    let B : Matrix (Fin N) (Fin N) ℂ := D * star U
    have hDconj : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply]
        change ((Real.sqrt (hH.eigenvalues i) : ℂ) * (Real.sqrt (hH.eigenvalues i) : ℂ)) =
          (hH.eigenvalues i : ℂ)
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)]
      · simp [D, hij]
    have hBB : Bᴴ * B = G := by
      have hUstar : (star U)ᴴ = U := by
        ext i j; simp
      calc
        Bᴴ * B = ((star U)ᴴ * Dᴴ) * (D * star U) := by simp only [B, conjTranspose_mul]
        _ = U * (D * D) * star U := by rw [hUstar, hDconj]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by rw [hDD]
        _ = G := hH.spectral_theorem.symm
    let ψ : Fin N → QubitVec := fun j ↦
      WithLp.toLp 2 (fun a : Fin 2 ↦ ∑ s : S, if ι s = a then B s.1 j else 0)
    have hgram : qubitGramMatrix ψ = G := by
      ext i j
      rw [qubitGramMatrix_apply, ← hBB, Matrix.mul_apply, PiLp.inner_apply]
      have hsum_a :
          (∑ a : Fin 2, ⟪ψ i a, ψ j a⟫_ℂ) = ∑ s : S, B s.1 j * star (B s.1 i) := by
        simp only [ψ, RCLike.inner_apply, ← RCLike.star_def]
        have hterm (a : Fin 2) :
            (∑ s : S, if ι s = a then B s.1 j else 0) *
              star (∑ s : S, if ι s = a then B s.1 i else 0) =
            ∑ s : S, if ι s = a then B s.1 j * star (B s.1 i) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs with hsa
          · have huniq : (∑ t : S, if ι t = a then B t.1 i else 0) = B s.1 i := by
              rw [Finset.sum_eq_single s]
              · simp [hsa]
              · intro t _ hts
                have hta : ι t ≠ a := fun hta ↦ hts (ι.injective (hta.trans hsa.symm))
                simp [hta]
              · intro hs; exact absurd (Finset.mem_univ s) hs
            rw [huniq]
          · exact zero_mul _
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_ite_eq Finset.univ (ι s) (fun _ ↦ B s.1 j * star (B s.1 i))]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ (ι s)) h
      have hzero (k : Fin N) (hk : hH.eigenvalues k = 0) : B k j = 0 := by simp [B, D, hk]
      calc
        ∑ a : Fin 2, ⟪ψ i a, ψ j a⟫_ℂ = ∑ s : S, B s.1 j * star (B s.1 i) := hsum_a
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ hH.eigenvalues k ≠ 0),
              B k j * star (B k i) := by
            refine Finset.sum_bij (fun s _ ↦ s.1) ?_ ?_ ?_ ?_
            · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
            · intro s₁ _ s₂ _ h; exact Subtype.ext h
            · intro k hk; exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
        _ = ∑ k : Fin N, B k j * star (B k i) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
            rw [hzero k hk, zero_mul]
        _ = ∑ k : Fin N, Bᴴ i k * B k j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [conjTranspose_apply]; ring
    refine ⟨ψ, fun i ↦ (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ (ψ i)).mpr ?_, hgram⟩
    rw [← qubitGramMatrix_apply, hgram, hdiag i]

/-- A phase pairwise comparison matrix $U \in \mathrm{PC}_N(U(1))$ is **realizable** if it arises as
the phase comparison matrix of a non-orthogonal family of normalized qubit vectors in
$\mathbb{C}^2$. -/
def IsPhaseRealizable {N : ℕ} (U : PhasePCMatrix N) : Prop :=
  ∃ (ψ : Fin N → QubitVec) (hnonorth : NonOrthogonalFamily ψ),
    (∀ i : Fin N, IsNormalizedState (ψ i)) ∧ phaseComparisonMatrix hnonorth = U

/-- Equivalence characterization of `IsPhaseRealizable`. -/
@[simp, grind =]
lemma isPhaseRealizable_iff {N : ℕ} (U : PhasePCMatrix N) :
    IsPhaseRealizable U ↔
      ∃ (ψ : Fin N → QubitVec) (hnonorth : NonOrthogonalFamily ψ),
        (∀ i : Fin N, IsNormalizedState (ψ i)) ∧ phaseComparisonMatrix hnonorth = U := by rfl

/-- Realizability criterion for phase comparison matrices: $U \in \mathrm{PC}_N(U(1))$ is
realizable by a non-orthogonal family of normalized qubit states if and only if there exists a
Hermitian positive semidefinite matrix $G \in M_N(\mathbb{C})$ with unit diagonal, rank at most
$2$, and nonvanishing entries whose unit phases match $U$. -/
theorem isPhaseRealizable_iff_exists_gram {N : ℕ} (U : PhasePCMatrix N) :
    IsPhaseRealizable U ↔
      ∃ G : Matrix (Fin N) (Fin N) ℂ,
        G.IsHermitian ∧ G.PosSemidef ∧ (∀ i : Fin N, G i i = 1) ∧ G.rank ≤ 2 ∧
        (∀ i j : Fin N, G i j ≠ 0) ∧
        ∀ (i j : Fin N) (hij : G i j ≠ 0), unitPhase (G i j) hij = U i j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hnonorth, hnorm, rfl⟩
    refine ⟨qubitGramMatrix ψ, qubitGramMatrix_isHermitian ψ, qubitGramMatrix_posSemidef ψ,
      qubitGramMatrix_diag hnorm, qubitGramMatrix_rank_le_two ψ, fun i j ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [qubitGramMatrix_apply]; exact hnonorth i j
    · rw [phaseComparisonMatrix_apply]
      congr 1; exact qubitGramMatrix_apply ψ i j
  · rintro ⟨G, hH, hpsd, hdiag, hrank, hnz, hphase⟩
    obtain ⟨ψ, hnorm, hgram⟩ :=
      (exists_normalized_qubitFamily_gram_eq_iff G).mpr ⟨hH, hpsd, hdiag, hrank⟩
    have hnonorth : NonOrthogonalFamily ψ := fun i j ↦ by
      rw [← qubitGramMatrix_apply, hgram]; exact hnz i j
    refine ⟨ψ, hnonorth, hnorm, ?_⟩
    ext i j
    rw [phaseComparisonMatrix_apply]
    have hijG : G i j ≠ 0 := hnz i j
    have heq : unitPhase ⟪ψ i, ψ j⟫_ℂ (hnonorth i j) = unitPhase (G i j) hijG := by
      congr 1; rw [← qubitGramMatrix_apply, hgram]
    exact congrArg (fun z : Circle ↦ (z : ℂ)) (heq.trans (hphase i j hijG))

/-- Non-realizability counterexample in dimension $N = 4$: there exists a $U(1)$-valued
reciprocal pairwise comparison matrix $U \in \mathrm{PC}_4(U(1))$ that cannot arise from any
non-orthogonal family of normalized qubit states in $\mathbb{C}^2$. -/
theorem exists_nonrealizable_phasePCMatrix :
    ∃ U : PhasePCMatrix 4, ¬ IsPhaseRealizable U := by
  let U : PhasePCMatrix 4 :=
    { entries := Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∨ j = 0 then 1 else -1
      diag_one := fun i ↦ by simp
      recip := fun i j ↦ by
        simp only [Matrix.of_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte]
          by_cases h0 : i = 0 ∨ j = 0
          · have h0' : j = 0 ∨ i = 0 := h0.symm
            simp [h0, h0']
          · have h0' : ¬ (j = 0 ∨ i = 0) := fun h ↦ h0 h.symm
            simp only [h0, h0', ↓reduceIte]; ext; simp }
  refine ⟨U, ?_⟩
  rintro ⟨ψ, hnonorth, hnorm, hU⟩
  have hU_apply (i j : Fin 4) : unitPhase ⟪ψ i, ψ j⟫_ℂ (hnonorth i j) = U i j := by
    rw [← phaseComparisonMatrix_apply hnonorth i j, hU]
  let r : Fin 4 → ℝ := fun j ↦ ‖⟪ψ 0, ψ j⟫_ℂ‖
  have hr_pos (j : Fin 4) : 0 < r j := norm_pos_iff.mpr (hnonorth 0 j)
  have h0j_eq {j : Fin 4} (hj0 : j ≠ 0) : ⟪ψ 0, ψ j⟫_ℂ = (r j : ℂ) := by
    have hu : unitPhase ⟪ψ 0, ψ j⟫_ℂ (hnonorth 0 j) = 1 := by
      rw [hU_apply 0 j]; simp [U, hj0.symm]
    have hval := congrArg (fun z : Circle ↦ (z : ℂ)) hu
    simp only [coe_unitPhase, Circle.coe_one] at hval
    exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hr_pos j).ne')).mp hval
  have hjk_eq {j k : Fin 4} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k) :
      ⟪ψ j, ψ k⟫_ℂ = (-‖⟪ψ j, ψ k⟫_ℂ‖ : ℂ) := by
    have hu : unitPhase ⟪ψ j, ψ k⟫_ℂ (hnonorth j k) = -1 := by
      rw [hU_apply j k]; simp [U, hjk, hj0, hk0]
    have hval := congrArg (fun z : Circle ↦ (z : ℂ)) hu
    simp only [coe_unitPhase, Circle.coe_neg, Circle.coe_one] at hval
    have hnormC : (‖⟪ψ j, ψ k⟫_ℂ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnonorth j k))
    rw [div_eq_iff hnormC] at hval
    simpa [neg_one_mul] using hval
  let η : QubitVec := WithLp.toLp 2 ![-conj (ψ 0 1), conj (ψ 0 0)]
  let c : Fin 4 → ℂ := fun j ↦ ⟪η, ψ j⟫_ℂ
  have h00_coords : ψ 0 0 * star (ψ 0 0) + ψ 0 1 * star (ψ 0 1) = 1 := by
    have h0 : ⟪ψ 0, ψ 0⟫_ℂ = 1 := (hnorm 0).inner_self_eq_one
    simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def] using h0
  have hdecomp (j k : Fin 4) :
      ⟪ψ j, ψ k⟫_ℂ = conj ⟪ψ 0, ψ j⟫_ℂ * ⟪ψ 0, ψ k⟫_ℂ + conj (c j) * c k := by
    simp only [c, η, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, map_add, map_mul, ← RCLike.star_def,
      star_neg, star_star]
    linear_combination -(ψ k 0 * star (ψ j 0) + ψ k 1 * star (ψ j 1)) * h00_coords
  have hpair {j k : Fin 4} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k) :
      ∃ d : ℝ, d < 0 ∧ conj (c j) * c k = (d : ℂ) := by
    refine ⟨-‖⟪ψ j, ψ k⟫_ℂ‖ - r j * r k, ?_, ?_⟩
    · have h1 : 0 < r j * r k := mul_pos (hr_pos j) (hr_pos k)
      have h2 : 0 ≤ ‖⟪ψ j, ψ k⟫_ℂ‖ := norm_nonneg _
      linarith
    · have hd := hdecomp j k
      rw [h0j_eq hj0, h0j_eq hk0, hjk_eq hj0 hk0 hjk, Complex.conj_ofReal] at hd
      push_cast
      linear_combination -hd
  obtain ⟨d₁₂, hd₁₂_neg, hc₁₂⟩ :=
    hpair (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)
  obtain ⟨d₂₃, hd₂₃_neg, hc₂₃⟩ :=
    hpair (by decide : (2 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)
  obtain ⟨d₁₃, hd₁₃_neg, hc₁₃⟩ :=
    hpair (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3)
  have hprod_neg : d₁₂ * d₂₃ * d₁₃ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hd₁₂_neg hd₂₃_neg) hd₁₃_neg
  have hprodC :
      ((d₁₂ * d₂₃ * d₁₃ : ℝ) : ℂ) = (((c 2).re ^ 2 + (c 2).im ^ 2) * d₁₃ ^ 2 : ℝ) := by
    have h1 : ((d₁₂ * d₂₃ * d₁₃ : ℝ) : ℂ) =
        (conj (c 1) * c 2) * (conj (c 2) * c 3) * (conj (c 1) * c 3) := by
      rw [hc₁₂, hc₂₃, hc₁₃]; push_cast; ring
    have h2 : (conj (c 1) * c 2) * (conj (c 2) * c 3) * (conj (c 1) * c 3) =
        (c 2 * conj (c 2)) * (conj (c 1) * c 3) ^ 2 := by ring
    have hc2_norm : c 2 * conj (c 2) = (((c 2).re ^ 2 + (c 2).im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    rw [h1, h2, hc2_norm, hc₁₃]; push_cast; ring
  have hprod_eq : d₁₂ * d₂₃ * d₁₃ = ((c 2).re ^ 2 + (c 2).im ^ 2) * d₁₃ ^ 2 :=
    Complex.ofReal_injective hprodC
  have hnonneg : 0 ≤ ((c 2).re ^ 2 + (c 2).im ^ 2) * d₁₃ ^ 2 := by positivity
  linarith

/-- Every multiplicatively transitive (coherent) phase pairwise comparison matrix
$U \in \mathrm{PC}_N(U(1))$ is realizable by a family of normalized qubit vectors sharing a
single projective ray in $\mathbb{CP}^1$. -/
theorem isPhaseRealizable_of_isMultiplicativelyTransitive {N : ℕ} {U : PhasePCMatrix N}
    (hcoh : IsMultiplicativelyTransitive U) : IsPhaseRealizable U := by
  cases N with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    ext i; exact Fin.elim0 i
  | succ n =>
    let i₀ : Fin (n + 1) := 0
    let lam : Fin (n + 1) → Circle := fun i ↦ U i i₀
    let ψ₀ : QubitVec := EuclideanSpace.single 0 1
    let ψ : Fin (n + 1) → QubitVec := fun i ↦ (((lam i)⁻¹ : Circle) : ℂ) • ψ₀
    have hψ₀ : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by simp [ψ₀]
    have hinner (i j : Fin (n + 1)) : ⟪ψ i, ψ j⟫_ℂ = (U i j : ℂ) := by
      have hlam_eq : lam i * (lam j)⁻¹ = U i j := by
        dsimp only [lam]; rw [← hcoh i j i₀, mul_inv_cancel_right]
      calc
        ⟪ψ i, ψ j⟫_ℂ =
            star (((lam i)⁻¹ : Circle) : ℂ) * (((lam j)⁻¹ : Circle) : ℂ) * ⟪ψ₀, ψ₀⟫_ℂ := by
          simp only [ψ, inner_smul_left, inner_smul_right, RCLike.star_def]; ring
        _ = (((lam i * (lam j)⁻¹ : Circle) : ℂ)) := by
          rw [hψ₀, mul_one, RCLike.star_def, ← Circle.coe_inv_eq_conj, inv_inv, Circle.coe_mul]
        _ = (U i j : ℂ) := congrArg (fun z : Circle ↦ (z : ℂ)) hlam_eq
    have hnorm (i : Fin (n + 1)) : IsNormalizedState (ψ i) :=
      (isNormalizedState_iff_inner_self_eq_one (ψ i)).mpr
        (by rw [hinner i i, U.apply_self, Circle.coe_one])
    have hnonorth : NonOrthogonalFamily ψ := fun i j ↦ by
      rw [hinner i j]; exact (U i j).coe_ne_zero
    refine ⟨ψ, hnonorth, hnorm, ?_⟩
    ext i j
    rw [phaseComparisonMatrix_apply]
    simp only [hinner i j, coe_unitPhase, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- Any phase comparison matrix $U \in \mathrm{PC}_N(U(1))$ whose triangular defects all equal
$1$ is realizable by a non-orthogonal family of normalized qubit states. -/
theorem isPhaseRealizable_of_defect_eq_one {N : ℕ} {U : PhasePCMatrix N}
    (hdef : ∀ i j k : Fin N, triangularDefect U i j k = 1) : IsPhaseRealizable U :=
  isPhaseRealizable_of_isMultiplicativelyTransitive
    ((isMultiplicativelyTransitive_iff_defect_eq_one U).mpr fun i j k ↦ by
      simpa only [triangularDefect_def] using hdef i j k)

end Realizability

/-! ### 2. Incomplete Pairwise Comparisons and Support Graph -/

section Incomplete

/-- The **support graph** $\Gamma_\psi$ of a qubit family $(\psi_i)_{1 \le i \le N}$ on vertex
set `Fin N`, whose edges connect distinct indices $i \ne j$ with nonvanishing transition
amplitude $\langle \psi_i, \psi_j \rangle \ne 0$. -/
@[expose] noncomputable def supportGraph {N : ℕ} (ψ : Fin N → QubitVec) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ⟪ψ i, ψ j⟫_ℂ ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h0 ↦ h.2 (by rw [← inner_conj_symm, h0, map_zero])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in the support graph $\Gamma_\psi$. -/
@[simp, grind =]
lemma supportGraph_adj {N : ℕ} (ψ : Fin N → QubitVec) (i j : Fin N) :
    (supportGraph ψ).Adj i j ↔ i ≠ j ∧ ⟪ψ i, ψ j⟫_ℂ ≠ 0 := Iff.rfl

/-- The **partial phase comparison**
$u_{ij} = \langle \psi_i, \psi_j \rangle / |\langle \psi_i, \psi_j \rangle| \in U(1)$ defined
whenever $\langle \psi_i, \psi_j \rangle \ne 0$. -/
noncomputable def partialPhaseComparison {N : ℕ} (ψ : Fin N → QubitVec) (i j : Fin N)
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) : Circle :=
  unitPhase ⟪ψ i, ψ j⟫_ℂ hij

/-- Definitional unfolding of `partialPhaseComparison`. -/
theorem partialPhaseComparison_def {N : ℕ} (ψ : Fin N → QubitVec) (i j : Fin N)
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) :
    partialPhaseComparison ψ i j hij = unitPhase ⟪ψ i, ψ j⟫_ℂ hij := by rfl

/-- The **partial phase comparison matrix** $U^\partial \in M_N(\mathrm{Option}\ U(1))$
recording `some (partialPhaseComparison ψ i j hij)` when $\langle \psi_i, \psi_j \rangle \ne 0$
and `none` for orthogonal pairs. -/
noncomputable def partialPhaseMatrix {N : ℕ} (ψ : Fin N → QubitVec) :
    Matrix (Fin N) (Fin N) (Option Circle) :=
  Matrix.of fun i j ↦
    if hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0 then some (partialPhaseComparison ψ i j hij) else none

/-- Entrywise evaluation of `partialPhaseMatrix` on a non-orthogonal pair. -/
lemma partialPhaseMatrix_apply_of_ne_zero {N : ℕ} (ψ : Fin N → QubitVec) {i j : Fin N}
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) :
    partialPhaseMatrix ψ i j = some (partialPhaseComparison ψ i j hij) := by
  simp [partialPhaseMatrix, hij]

/-- Entrywise evaluation of `partialPhaseMatrix` on an orthogonal pair. -/
lemma partialPhaseMatrix_apply_of_eq_zero {N : ℕ} (ψ : Fin N → QubitVec) {i j : Fin N}
    (hij : ⟪ψ i, ψ j⟫_ℂ = 0) :
    partialPhaseMatrix ψ i j = none := by
  simp [partialPhaseMatrix, hij]

/-- Diagonal entries of the partial phase comparison equal $1 \in U(1)$ for normalized states. -/
theorem partialPhaseComparison_self {N : ℕ} {ψ : Fin N → QubitVec} {i : Fin N}
    (hnorm : IsNormalizedState (ψ i)) (hii : ⟪ψ i, ψ i⟫_ℂ ≠ 0) :
    partialPhaseComparison ψ i i hii = 1 := by
  simp only [partialPhaseComparison_def, hnorm.inner_self_eq_one, unitPhase_one]

/-- Reciprocity of available partial phase comparisons: $u_{ji} = u_{ij}^{-1}$. -/
theorem partialPhaseComparison_symm {N : ℕ} (ψ : Fin N → QubitVec) {i j : Fin N}
    (hij : ⟪ψ i, ψ j⟫_ℂ ≠ 0) (hji : ⟪ψ j, ψ i⟫_ℂ ≠ 0) :
    partialPhaseComparison ψ j i hji = (partialPhaseComparison ψ i j hij)⁻¹ := by
  have hconj : ⟪ψ j, ψ i⟫_ℂ = conj ⟪ψ i, ψ j⟫_ℂ := (inner_conj_symm _ _).symm
  have hunit : unitPhase ⟪ψ j, ψ i⟫_ℂ hji =
      unitPhase (conj ⟪ψ i, ψ j⟫_ℂ) (star_ne_zero.mpr hij) := by congr 1
  rw [partialPhaseComparison_def, partialPhaseComparison_def, hunit, unitPhase_conj]

/-- A triple $(i, j, k)$ of indices spans a **triangle in the support graph** $\Gamma_\psi$ if
$i, j, k$ are pairwise distinct and pairwise adjacent in $\Gamma_\psi$. -/
@[expose] def IsSupportTriangle {N : ℕ} (ψ : Fin N → QubitVec) (i j k : Fin N) : Prop :=
  i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    (supportGraph ψ).Adj i j ∧ (supportGraph ψ).Adj j k ∧ (supportGraph ψ).Adj k i

/-- A triple $(i, j, k)$ spans a triangle in the support graph $\Gamma_\psi$ if and only if
$i, j, k$ are pairwise distinct and all three pairwise transition amplitudes are nonzero. -/
theorem isSupportTriangle_iff {N : ℕ} (ψ : Fin N → QubitVec) (i j k : Fin N) :
    IsSupportTriangle ψ i j k ↔
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        ⟪ψ i, ψ j⟫_ℂ ≠ 0 ∧ ⟪ψ j, ψ k⟫_ℂ ≠ 0 ∧ ⟪ψ k, ψ i⟫_ℂ ≠ 0 := by
  simp only [IsSupportTriangle, supportGraph_adj]; tauto

/-- The **partial triangular defect** $\kappa_{ijk}^{\partial} := u_{ij} u_{jk} u_{ki} \in U(1)$
defined on any triple $(i, j, k)$ spanning a triangle in the support graph $\Gamma_\psi$. -/
noncomputable def partialTriangularDefect {N : ℕ} (ψ : Fin N → QubitVec) {i j k : Fin N}
    (htri : IsSupportTriangle ψ i j k) : Circle :=
  partialPhaseComparison ψ i j htri.2.2.2.1.2 *
    partialPhaseComparison ψ j k htri.2.2.2.2.1.2 *
    partialPhaseComparison ψ k i htri.2.2.2.2.2.2

/-- Definitional unfolding of `partialTriangularDefect`. -/
theorem partialTriangularDefect_def {N : ℕ} (ψ : Fin N → QubitVec) {i j k : Fin N}
    (htri : IsSupportTriangle ψ i j k) :
    partialTriangularDefect ψ htri =
      partialPhaseComparison ψ i j htri.2.2.2.1.2 *
        partialPhaseComparison ψ j k htri.2.2.2.2.1.2 *
        partialPhaseComparison ψ k i htri.2.2.2.2.2.2 := by rfl

/-- On every triangle $(i, j, k)$ of the support graph $\Gamma_\psi$, the partial triangular
defect $\kappa_{ijk}^{\partial}$ equals the normalized Bargmann invariant
$\widetilde{\mathrm{B}}_{ijk}$. -/
theorem partialTriangularDefect_eq_normalizedBargmannInvariant {N : ℕ} (ψ : Fin N → QubitVec)
    {i j k : Fin N} (htri : IsSupportTriangle ψ i j k) :
    partialTriangularDefect ψ htri =
      normalizedBargmannInvariant ψ i j k
        htri.2.2.2.1.2 htri.2.2.2.2.1.2 htri.2.2.2.2.2.2 := by
  ext
  simp only [partialTriangularDefect_def, partialPhaseComparison_def, Circle.coe_mul,
    coe_unitPhase, coe_normalizedBargmannInvariant, bargmannInvariant_def, norm_mul,
    Complex.ofReal_mul]
  ring

/-- In $\mathbb{C}^2$, any normalized qubit state has a one-dimensional orthogonal complement, so
if the rays $[\psi_1], \dots, [\psi_N] \in \mathbb{CP}^1$ are pairwise distinct, each vertex $i$
can be adjacent to at most one vertex in the complement graph $\Gamma_\psi^c$. -/
theorem supportGraph_compl_adj_unique {N : ℕ} {ψ : Fin N → QubitVec}
    (hnorm : ∀ i : Fin N, IsNormalizedState (ψ i))
    (hinj : Function.Injective (fun i : Fin N ↦ rayOfNormalized (ψ i) (hnorm i)))
    {i j k : Fin N} (hij : (supportGraph ψ)ᶜ.Adj i j) (hik : (supportGraph ψ)ᶜ.Adj i k) :
    j = k := by
  rw [SimpleGraph.compl_adj, supportGraph_adj, not_and_or, not_ne_iff] at hij hik
  have horth_j : ⟪ψ i, ψ j⟫_ℂ = 0 := not_not.mp (hij.2.resolve_left hij.1)
  have horth_k : ⟪ψ i, ψ k⟫_ℂ = 0 := not_not.mp (hik.2.resolve_left hik.1)
  let η : QubitVec := WithLp.toLp 2 ![-conj (ψ i 1), conj (ψ i 0)]
  have hii : ψ i 0 * star (ψ i 0) + ψ i 1 * star (ψ i 1) = 1 := by
    have h0 : ⟪ψ i, ψ i⟫_ℂ = 1 := (hnorm i).inner_self_eq_one
    simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def] using h0
  have hη_norm : IsNormalizedState η := by
    refine (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ η).mpr ?_
    simp only [η, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, ← RCLike.star_def, star_neg, star_star]
    linear_combination hii
  have horth_span {x : QubitVec} (hx : ⟪ψ i, x⟫_ℂ = 0) : x = ⟪η, x⟫_ℂ • η := by
    have hx_coords : x 0 * star (ψ i 0) + x 1 * star (ψ i 1) = 0 := by
      simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        ← RCLike.star_def] using hx
    ext a
    fin_cases a
    · change x 0 = ⟪η, x⟫_ℂ * η 0
      simp only [η, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, ← RCLike.star_def, star_neg, star_star]
      linear_combination -x 0 * hii + ψ i 0 * hx_coords
    · change x 1 = ⟪η, x⟫_ℂ * η 1
      simp only [η, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, ← RCLike.star_def, star_neg, star_star]
      linear_combination -x 1 * hii + ψ i 1 * hx_coords
  have hray_eq {x : QubitVec} (hx_norm : IsNormalizedState x) (hx_orth : ⟪ψ i, x⟫_ℂ = 0) :
      rayOfNormalized η hη_norm = rayOfNormalized x hx_norm := by
    rw [rayOfNormalized_eq_iff hη_norm hx_norm]
    have hspan := horth_span hx_orth
    have hcoeff_norm : ‖⟪η, x⟫_ℂ‖ = 1 := by
      have h1 : ‖⟪η, x⟫_ℂ • η‖ = ‖x‖ := congrArg norm hspan.symm
      rw [norm_smul, hη_norm.norm_eq_one, hx_norm.norm_eq_one, mul_one] at h1
      exact h1
    exact ⟨⟨⟪η, x⟫_ℂ, mem_sphere_zero_iff_norm.mpr hcoeff_norm⟩, hspan⟩
  exact hinj ((hray_eq (hnorm j) horth_j).symm.trans (hray_eq (hnorm k) horth_k))

/-- For a family of qubit states representing pairwise distinct projective rays in
$\mathbb{CP}^1$, every vertex of the complement graph $\Gamma_\psi^c$ has degree at most $1$
(equivalently, the orthogonality graph is a matching). -/
theorem supportGraph_compl_degree_le_one {N : ℕ} {ψ : Fin N → QubitVec}
    (hnorm : ∀ i : Fin N, IsNormalizedState (ψ i))
    (hinj : Function.Injective (fun i : Fin N ↦ rayOfNormalized (ψ i) (hnorm i)))
    (i : Fin N) [Fintype ((supportGraph ψ)ᶜ.neighborSet i)] :
    (supportGraph ψ)ᶜ.degree i ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun j hj k hk ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hj hk
  exact supportGraph_compl_adj_unique hnorm hinj hj hk

end Incomplete

/-! ### 3. Probability–Phase Factorization and Intended-Domain Non-Vacuity -/

section FactorizationAndWitness

/-- Factorization of the Bargmann invariant into transition probabilities and triangular defect:
for every non-orthogonal triple $(i, j, k)$,
$\mathrm{B}_{ijk} = \sqrt{p_{ij}} \, \sqrt{p_{jk}} \, \sqrt{p_{ki}} \, \kappa_{ijk}$. -/
theorem bargmannInvariant_eq_sqrt_transitionProb_mul_triangularDefect {N : ℕ}
    {ψ : Fin N → QubitVec} (hnonorth : NonOrthogonalFamily ψ) (i j k : Fin N) :
    bargmannInvariant ψ i j k =
      ((Real.sqrt (transitionProbMatrix ψ i j) *
        Real.sqrt (transitionProbMatrix ψ j k) *
        Real.sqrt (transitionProbMatrix ψ k i) : ℝ) : ℂ) *
        ((triangularDefect (phaseComparisonMatrix hnonorth) i j k : Circle) : ℂ) := by
  simp only [transitionProbMatrix_apply, Real.sqrt_sq (norm_nonneg _)]
  exact bargmannInvariant_eq_norm_mul_triangularDefect hnonorth i j k

/-- Intended-domain non-vacuity witness: the three normalized qubit vectors
$\psi_0 = (1, 0)$, $\psi_1 = \frac{1}{\sqrt{2}}(1, 1)$, $\psi_2 = \frac{1}{\sqrt{2}}(1, i)$
in $\mathbb{C}^2$ are pairwise non-orthogonal, represent pairwise distinct projective rays in
$\mathbb{CP}^1$, have Bargmann invariant $\mathrm{B}_{012} = (1 + i)/4$, and exhibit a nontrivial
triangular phase defect $\kappa_{012} \ne 1$. -/
theorem intendedDomain_nonorthogonal_qubit_witness :
    ∃ (ψ : Fin 3 → QubitVec) (hnorm : ∀ i : Fin 3, IsNormalizedState (ψ i))
      (hnonorth : NonOrthogonalFamily ψ),
      Function.Injective (fun i : Fin 3 ↦ rayOfNormalized (ψ i) (hnorm i)) ∧
      bargmannInvariant ψ 0 1 2 = (1 + Complex.I) / 4 ∧
      triangularDefect (phaseComparisonMatrix hnonorth) 0 1 2 ≠ 1 := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hs_ne : s ≠ 0 := by simp [s]
  have hs_conj : conj s = s := Complex.conj_ofReal _
  have hs_sq : s ^ 2 = (1 / 2 : ℂ) := by
    have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      s ^ 2 = ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ := by simp [s, inv_pow]
      _ = (2 : ℂ)⁻¹ := by rw [hsqrt2]
      _ = 1 / 2 := by norm_num
  let ψ : Fin 3 → QubitVec := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![s, s]
    | 2 => WithLp.toLp 2 ![s, s * Complex.I]
  have h01 : ⟪ψ 0, ψ 1⟫_ℂ = s := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have h12 : ⟪ψ 1, ψ 2⟫_ℂ = (1 + Complex.I) / 2 := by
    simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, hs_conj]
    linear_combination (1 + Complex.I) * hs_sq
  have h20 : ⟪ψ 2, ψ 0⟫_ℂ = s := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, hs_conj]
  have hnorm : ∀ i : Fin 3, IsNormalizedState (ψ i) := by
    intro i
    refine (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ (ψ i)).mpr ?_
    fin_cases i
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_one, map_zero, mul_one, mul_zero, add_zero]
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, hs_conj]
      linear_combination 2 * hs_sq
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_mul, hs_conj, Complex.conj_I]
      linear_combination 2 * hs_sq - s ^ 2 * Complex.I_sq
  have h12_ne : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hnonorth : NonOrthogonalFamily ψ := by
    intro i j
    fin_cases i <;> fin_cases j
    · rw [(hnorm 0).inner_self_eq_one]; exact one_ne_zero
    · rw [h01]; exact hs_ne
    · rw [← inner_conj_symm, h20, hs_conj]; exact hs_ne
    · rw [← inner_conj_symm, h01, hs_conj]; exact hs_ne
    · rw [(hnorm 1).inner_self_eq_one]; exact one_ne_zero
    · rw [h12]; exact h12_ne
    · rw [h20]; exact hs_ne
    · rw [← inner_conj_symm, h12]; exact star_ne_zero.mpr h12_ne
    · rw [(hnorm 2).inner_self_eq_one]; exact one_ne_zero
  have hinj : Function.Injective (fun i : Fin 3 ↦ rayOfNormalized (ψ i) (hnorm i)) := by
    intro i j hij
    rw [rayOfNormalized_eq_iff (hnorm i) (hnorm j)] at hij
    obtain ⟨u, hu⟩ := hij
    have hu0 := congrFun (congrArg WithLp.ofLp hu) 0
    have hu1 := congrFun (congrArg WithLp.ofLp hu) 1
    fin_cases i <;> fin_cases j
    · rfl
    · simp [ψ, hs_ne] at hu1
    · simp [ψ, hs_ne] at hu1
    · simp [ψ, hs_ne, u.coe_ne_zero] at hu1
    · rfl
    · simp only [ψ, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] at hu0 hu1
      have hu_one : (u : ℂ) = 1 := mul_right_cancel₀ hs_ne (by linear_combination -hu0)
      rw [hu_one, one_mul] at hu1
      have hI : Complex.I = 1 := mul_left_cancel₀ hs_ne (by linear_combination hu1)
      have him := congrArg Complex.im hI; simp at him
    · simp [ψ, hs_ne, u.coe_ne_zero] at hu1
    · simp only [ψ, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] at hu0 hu1
      have hu_one : (u : ℂ) = 1 := mul_right_cancel₀ hs_ne (by linear_combination -hu0)
      rw [hu_one, one_mul] at hu1
      have hI : Complex.I = 1 := mul_left_cancel₀ hs_ne (by linear_combination -hu1)
      have him := congrArg Complex.im hI; simp at him
    · rfl
  have hbarg : bargmannInvariant ψ 0 1 2 = (1 + Complex.I) / 4 := by
    rw [bargmannInvariant_def, h01, h12, h20]
    linear_combination ((1 + Complex.I) / 2) * hs_sq
  have hdef_ne : triangularDefect (phaseComparisonMatrix hnonorth) 0 1 2 ≠ 1 := by
    rw [ne_eq, triangularDefect_eq_one_iff_bargmann_pos hnonorth 0 1 2, hbarg]
    intro ⟨_, him⟩; simp at him
  exact ⟨ψ, hnorm, hnonorth, hinj, hbarg, hdef_ne⟩

/-- Intended-domain witness for incomplete comparisons: the four normalized qubit states
$\psi_0 = (1, 0)$, $\psi_1 = (0, 1)$, $\psi_2 = \frac{1}{\sqrt{2}}(1, 1)$,
$\psi_3 = \frac{1}{\sqrt{2}}(1, i)$ represent pairwise distinct projective rays in $\mathbb{CP}^1$,
satisfy $\langle \psi_0, \psi_1 \rangle = 0$ (so $\{0, 1\}$ is an edge of the complement
orthogonality graph $\Gamma_\psi^c$), and admit a triangle $(0, 2, 3)$ in $\Gamma_\psi$ with
nontrivial partial triangular defect $\kappa_{023}^{\partial} \ne 1$. -/
theorem intendedDomain_incomplete_qubit_witness :
    ∃ (ψ : Fin 4 → QubitVec) (hnorm : ∀ i : Fin 4, IsNormalizedState (ψ i))
      (htri : IsSupportTriangle ψ 0 2 3),
      Function.Injective (fun i : Fin 4 ↦ rayOfNormalized (ψ i) (hnorm i)) ∧
      (supportGraph ψ)ᶜ.Adj 0 1 ∧
      partialPhaseMatrix ψ 0 1 = none ∧
      partialTriangularDefect ψ htri ≠ 1 := by
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hs_ne : s ≠ 0 := by simp [s]
  have hs_conj : conj s = s := Complex.conj_ofReal _
  have hs_sq : s ^ 2 = (1 / 2 : ℂ) := by
    have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      s ^ 2 = ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ := by simp [s, inv_pow]
      _ = (2 : ℂ)⁻¹ := by rw [hsqrt2]
      _ = 1 / 2 := by norm_num
  let ψ : Fin 4 → QubitVec := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![s, s]
    | 3 => WithLp.toLp 2 ![s, s * Complex.I]
  have hnorm : ∀ i : Fin 4, IsNormalizedState (ψ i) := by
    intro i
    refine (@isNormalizedState_iff_inner_self_eq_one _ _ ℂ _ _ (ψ i)).mpr ?_
    fin_cases i
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_one, map_zero, mul_one, mul_zero, add_zero]
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_one, map_zero, mul_one, mul_zero, zero_add]
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, hs_conj]
      linear_combination 2 * hs_sq
    · simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, map_mul, hs_conj, Complex.conj_I]
      linear_combination 2 * hs_sq - s ^ 2 * Complex.I_sq
  have h01 : ⟪ψ 0, ψ 1⟫_ℂ = 0 := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have h02 : ⟪ψ 0, ψ 2⟫_ℂ = s := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have h23 : ⟪ψ 2, ψ 3⟫_ℂ = (1 + Complex.I) / 2 := by
    simp only [ψ, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, hs_conj]
    linear_combination (1 + Complex.I) * hs_sq
  have h30 : ⟪ψ 3, ψ 0⟫_ℂ = s := by
    simp [ψ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, hs_conj]
  have h23_ne : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have htri : IsSupportTriangle ψ 0 2 3 := (isSupportTriangle_iff ψ 0 2 3).mpr
    ⟨by decide, by decide, by decide, by rw [h02]; exact hs_ne,
      by rw [h23]; exact h23_ne, by rw [h30]; exact hs_ne⟩
  have hinj : Function.Injective (fun i : Fin 4 ↦ rayOfNormalized (ψ i) (hnorm i)) := by
    intro i j hij
    rw [rayOfNormalized_eq_iff (hnorm i) (hnorm j)] at hij
    obtain ⟨u, hu⟩ := hij
    have hu0 := congrFun (congrArg WithLp.ofLp hu) 0
    have hu1 := congrFun (congrArg WithLp.ofLp hu) 1
    fin_cases i <;> fin_cases j
    · rfl
    · simp [ψ, u.coe_ne_zero.symm] at hu0
    · simp [ψ, hs_ne] at hu1
    · simp [ψ, hs_ne] at hu1
    · simp [ψ, u.coe_ne_zero.symm] at hu1
    · rfl
    · simp [ψ, hs_ne] at hu0
    · simp [ψ, hs_ne] at hu0
    · simp [ψ, hs_ne, u.coe_ne_zero] at hu1
    · simp [ψ, hs_ne, u.coe_ne_zero] at hu0
    · rfl
    · simp only [ψ, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] at hu0 hu1
      have hu_one : (u : ℂ) = 1 := mul_right_cancel₀ hs_ne (by linear_combination -hu0)
      rw [hu_one, one_mul] at hu1
      have hI : Complex.I = 1 := mul_left_cancel₀ hs_ne (by linear_combination hu1)
      have him := congrArg Complex.im hI; simp at him
    · simp [ψ, hs_ne, u.coe_ne_zero] at hu1
    · simp [ψ, hs_ne, u.coe_ne_zero] at hu0
    · simp only [ψ, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] at hu0 hu1
      have hu_one : (u : ℂ) = 1 := mul_right_cancel₀ hs_ne (by linear_combination -hu0)
      rw [hu_one, one_mul] at hu1
      have hI : Complex.I = 1 := mul_left_cancel₀ hs_ne (by linear_combination -hu1)
      have him := congrArg Complex.im hI; simp at him
    · rfl
  have hadj_compl : (supportGraph ψ)ᶜ.Adj 0 1 := by
    rw [SimpleGraph.compl_adj, supportGraph_adj]
    exact ⟨by decide, fun h ↦ h.2 h01⟩
  have hnone : partialPhaseMatrix ψ 0 1 = none := partialPhaseMatrix_apply_of_eq_zero ψ h01
  have hbarg : bargmannInvariant ψ 0 2 3 = (1 + Complex.I) / 4 := by
    rw [bargmannInvariant_def, h02, h23, h30]
    linear_combination ((1 + Complex.I) / 2) * hs_sq
  have hdef_ne : partialTriangularDefect ψ htri ≠ 1 := by
    intro h1
    rw [partialTriangularDefect_eq_normalizedBargmannInvariant] at h1
    have hval := congrArg (fun z : Circle ↦ (z : ℂ)) h1
    simp only [coe_normalizedBargmannInvariant, Circle.coe_one, hbarg] at hval
    have hne : ((1 + Complex.I) / 4 : ℂ) ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him
    have hnormC : (‖((1 + Complex.I) / 4 : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    have heq := (div_eq_one_iff_eq hnormC).mp hval
    have him := congrArg Complex.im heq
    simp at him
  exact ⟨ψ, hnorm, htri, hinj, hadj_compl, hnone, hdef_ne⟩

end FactorizationAndWitness

end Papers.arxiv_2605_04092
