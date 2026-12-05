module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.Defs

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Spectral Bounds, Majorization, and Trace Inequalities

Formalization of the technical matrix inequalities in Appendix B and the Ky Fan sandwich bound
in Appendix D of `arXiv:2601.19126v2`:

1. **Abel summation / majorization inequalities** (`sum_mul_le_of_partial_sum_le` and
   `sum_mul_ge_of_partial_sum_ge`, Lemma `\label{lemma:majorization-dec}`).
2. **Complex Cauchy interlacing theorem** (`sortedEigvals_conjTranspose_mul_mul_le`,
   Lemma `\label{lemma:Cauchy}`): for Hermitian $X \in \mathbb{C}^{N \times N}$ and isometric
   $P \in \mathbb{C}^{N \times M}$ ($P^\dagger P = I_M$), $\sigma_j(P^\dagger X P) \le \sigma_j(X)$.
3. **Complex positive-semidefinite von Neumann trace inequality**
   (`re_trace_mul_le_sum_sortedEigvals` and `sum_sortedEigvals_rev_le_re_trace_mul`,
   Lemma `\label{lemma:trace-ineq}`):
   $$\sum_{j=1}^N \sigma_j(X)\sigma_{N+1-j}(Y) \le \mathrm{Re}\,\mathrm{Tr}(XY) \le
     \sum_{j=1}^N \sigma_j(X)\sigma_j(Y).$$
4. **Nonzero eigenvalue matching and Ky Fan sandwich bound** (`posSemidef_mul_conjTranspose`,
   `sortedEigvals_mul_conjTranspose_eq`, and `sum_sortedEigvals_sandwich_le`), establishing
   `\label{eq:kyfanbound}` (`main.tex:1026`) of Appendix D.

## Main declarations

- `sum_mul_le_of_partial_sum_le`, `sum_mul_ge_of_partial_sum_ge`: Abel summation majorization
  bounds for monotone/antitone weight sequences.
- `sortedEigvals_conjTranspose_mul_mul_le`: complex Cauchy interlacing for isometric compressions.
- `re_trace_mul_le_sum_sortedEigvals`, `sum_sortedEigvals_rev_le_re_trace_mul`: upper and lower
  von Neumann trace inequalities for complex positive-semidefinite matrices.
- `sortedEigvals_mul_conjTranspose_eq`, `sum_sortedEigvals_sandwich_le`: nonzero spectrum
  identity for $B B^\dagger$ vs $B^\dagger B$ and Ky Fan partial-sum bound for
  $\Lambda^{1/2} \widetilde{\mathcal{K}}_A \Lambda^{1/2}$.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Appendix B, Lemma 1 (`\label{lemma:Cauchy}`, `main.tex:789-795`):
  `sortedEigvals_conjTranspose_mul_mul_le`.
- Appendix B, Lemma 2 (`\label{lemma:trace-ineq}`, `main.tex:797-803`):
  `re_trace_mul_le_sum_sortedEigvals`, `sum_sortedEigvals_rev_le_re_trace_mul`.
- Appendix B, Lemma 3 (`\label{lemma:majorization-dec}`, `main.tex:805-829`):
  `sum_mul_le_of_partial_sum_le`, `sum_mul_ge_of_partial_sum_ge`.
- Appendix D, Step 2 (`\label{eq:kyfanbound}`, `main.tex:1026`):
  `sortedEigvals_mul_conjTranspose_eq`, `sum_sortedEigvals_sandwich_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2601_19126

/-! ### Abel Summation and Majorization Inequalities (Lemma 3) -/

section Majorization

/-- **Lemma 3 (Majorization bound for decreasing weights)**: if `y : Fin N → ℝ` is nonincreasing
and nonnegative, and `∑ j ≤ m, z j ≤ ∑ j ≤ m, x j` for every `m : Fin N`, then
`∑ j, y j * z j ≤ ∑ j, y j * x j`. -/
theorem sum_mul_le_of_partial_sum_le :
    ∀ {N : ℕ} {x y z : Fin N → ℝ},
      Antitone y → (∀ j, 0 ≤ y j) →
      (∀ m : Fin N, ∑ j ∈ Finset.univ.filter (· ≤ m), z j ≤
        ∑ j ∈ Finset.univ.filter (· ≤ m), x j) →
      ∑ j : Fin N, y j * z j ≤ ∑ j : Fin N, y j * x j
  | 0, _, _, _, _, _, _ => by simp
  | M + 1, x, y, z, hy_anti, hy_nonneg, hpart => by
    let y' : Fin M → ℝ := fun i ↦ y i.castSucc - y (Fin.last M)
    have hy'_anti : Antitone y' := fun i j hij ↦ sub_le_sub_right (hy_anti hij) _
    have hy'_nonneg : ∀ i : Fin M, 0 ≤ y' i := fun i ↦
      sub_nonneg.mpr (hy_anti (Fin.le_last i.castSucc))
    have hpart' : ∀ m : Fin M,
        ∑ i ∈ Finset.univ.filter (· ≤ m), z i.castSucc ≤
          ∑ i ∈ Finset.univ.filter (· ≤ m), x i.castSucc := by
      intro m
      have hcast : ∀ f : Fin (M + 1) → ℝ,
          ∑ i ∈ Finset.univ.filter (· ≤ m), f i.castSucc =
            ∑ j ∈ Finset.univ.filter (· ≤ m.castSucc), f j := by
        intro f
        refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i₁ _ i₂ _ h
          exact Fin.castSucc_injective M h
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_filter] at hj
          have hlt : (j : ℕ) < M := lt_of_le_of_lt hj.2 m.2
          refine ⟨⟨j.1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
            Fin.ext rfl⟩
          exact hj.2
      rw [hcast z, hcast x]
      exact hpart m.castSucc
    have hind := sum_mul_le_of_partial_sum_le hy'_anti hy'_nonneg hpart'
    have hfull : ∑ j : Fin (M + 1), z j ≤ ∑ j : Fin (M + 1), x j := by
      simpa [Fin.le_last] using hpart (Fin.last M)
    have hdiff_nonneg :
        0 ≤ ∑ j : Fin (M + 1), y j * (x j - z j) := by
      rw [Fin.sum_univ_castSucc]
      have hsplit :
          ∑ i : Fin M, y i.castSucc * (x i.castSucc - z i.castSucc) +
            y (Fin.last M) * (x (Fin.last M) - z (Fin.last M)) =
          ∑ i : Fin M, y' i * (x i.castSucc - z i.castSucc) +
            y (Fin.last M) * ∑ j : Fin (M + 1), (x j - z j) := by
        rw [Fin.sum_univ_castSucc]
        simp only [y', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hsplit]
      have h1 : 0 ≤ ∑ i : Fin M, y' i * (x i.castSucc - z i.castSucc) := by
        have hsub : ∑ i : Fin M, y' i * (x i.castSucc - z i.castSucc) =
            ∑ i : Fin M, y' i * x i.castSucc - ∑ i : Fin M, y' i * z i.castSucc := by
          simp [mul_sub, Finset.sum_sub_distrib]
        linarith
      have h2 : 0 ≤ y (Fin.last M) * ∑ j : Fin (M + 1), (x j - z j) := by
        refine mul_nonneg (hy_nonneg (Fin.last M)) ?_
        rw [Finset.sum_sub_distrib]
        linarith
      linarith
    have hsub_all : ∑ j : Fin (M + 1), y j * (x j - z j) =
        ∑ j : Fin (M + 1), y j * x j - ∑ j : Fin (M + 1), y j * z j := by
      simp [mul_sub, Finset.sum_sub_distrib]
    linarith

/-- Reversed majorization bound: if `y : Fin (M + 1) → ℝ` is nondecreasing (`Monotone`) and
`∑ j ≤ m, x j ≤ ∑ j ≤ m, z j` for all `m`, with equal total sum `∑ j, x j = ∑ j, z j`, then
`∑ j, y j * z j ≤ ∑ j, y j * x j`. -/
theorem sum_mul_ge_of_partial_sum_ge {M : ℕ} {x y z : Fin (M + 1) → ℝ}
    (hy_mono : Monotone y) (hsum : ∑ j, x j = ∑ j, z j)
    (hpart : ∀ m : Fin (M + 1), ∑ j ∈ Finset.univ.filter (· ≤ m), x j ≤
      ∑ j ∈ Finset.univ.filter (· ≤ m), z j) :
    ∑ j : Fin (M + 1), y j * z j ≤ ∑ j : Fin (M + 1), y j * x j := by
  let y' : Fin (M + 1) → ℝ := fun j ↦ y (Fin.last M) - y j
  have hy'_anti : Antitone y' := fun i j hij ↦ sub_le_sub_left (hy_mono hij) _
  have hy'_nonneg : ∀ j, 0 ≤ y' j := fun j ↦ sub_nonneg.mpr (hy_mono (Fin.le_last j))
  have hle := sum_mul_le_of_partial_sum_le hy'_anti hy'_nonneg hpart
  have hrew1 : ∑ j : Fin (M + 1), y' j * x j =
      y (Fin.last M) * ∑ j, x j - ∑ j, y j * x j := by
    simp [y', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hrew2 : ∑ j : Fin (M + 1), y' j * z j =
      y (Fin.last M) * ∑ j, z j - ∑ j, y j * z j := by
    simp [y', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmul_sum : y (Fin.last M) * ∑ j, x j = y (Fin.last M) * ∑ j, z j :=
    congrArg (y (Fin.last M) * ·) hsum
  rw [hrew1, hrew2, hmul_sum] at hle
  exact (sub_le_sub_iff_left (y (Fin.last M) * ∑ j, z j)).mp hle

end Majorization

/-! ### Complex Cauchy Interlacing Theorem (Lemma 1) -/

section CauchyInterlacing

/-- **Lemma 1 (Cauchy interlacing for isometric compressions)**: if `X : Matrix (Fin N) (Fin N) ℂ`
is Hermitian and `P : Matrix (Fin N) (Fin M) ℂ` satisfies `Pᴴ * P = 1`, then for every `j : Fin M`
(with `hMN : M ≤ N`), `sortedEigvals (Pᴴ * X * P) _ j ≤ sortedEigvals X hX (Fin.castLE hMN j)`. -/
theorem sortedEigvals_conjTranspose_mul_mul_le {N M : ℕ} (hMN : M ≤ N)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian)
    {P : Matrix (Fin N) (Fin M) ℂ} (hP : Pᴴ * P = 1) (j : Fin M) :
    sortedEigvals (Pᴴ * X * P) (Matrix.isHermitian_conjTranspose_mul_mul P hX) j ≤
      sortedEigvals X hX (Fin.castLE hMN j) := by
  have hcardM : Fintype.card (Fin M) = M := Fintype.card_fin M
  have hcardN : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hint : Matrix.Interlaces (Matrix.isHermitian_conjTranspose_mul_mul P hX) hX :=
    Matrix.Interlaces.conjTranspose_mul_mul hX hP
  have hinc := hint.eigenvaluesInc_le (Fin.cast hcardM.symm j.rev)
  have hrev :
      (⟨(Fin.cast hcardM.symm j.rev).1 + (Fintype.card (Fin N) - Fintype.card (Fin M)), by
        have := j.2; simp only [Fin.val_cast, Fin.val_rev, hcardM, hcardN]; omega⟩ :
          Fin (Fintype.card (Fin N))) =
        (Fin.cast hcardN.symm (Fin.castLE hMN j)).rev := by
    ext
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_castLE, hcardM, hcardN]
    have := j.2
    omega
  rw [hrev, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hinc
  have hcast_rev : Fin.cast hcardM.symm j.rev = (Fin.cast hcardM.symm j).rev := by
    ext; simp [Fin.val_rev]
  rw [hcast_rev, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hinc
  exact hinc

end CauchyInterlacing

/-! ### Complex PSD von Neumann Trace Inequality (Lemma 2) -/

section VonNeumannTrace

private lemma sum_antitone_mul_weights_le {N : ℕ} {β c : Fin N → ℝ}
    (hβ : Antitone β) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    {k : ℕ} (hk : k ≤ N) (hsum : ∑ j : Fin N, c j = k) :
    ∑ j : Fin N, β j * c j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), β j := by
  by_cases hkN : k = N
  · rw [hkN] at hsum ⊢
    have hall : ∀ j : Fin N, c j = 1 := by
      intro j
      by_contra hne
      have hlt : c j < 1 := lt_of_le_of_ne (hc1 j) hne
      have hlt_sum : ∑ i : Fin N, c i < ∑ _ : Fin N, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ ↦ hc1 i) ⟨j, Finset.mem_univ j, hlt⟩
      simp [hsum] at hlt_sum
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < N) = Finset.univ := by
      ext j; simp
    rw [hfilt]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hall j, mul_one]
  · have hklt : k < N := lt_of_le_of_ne hk hkN
    let idxK : Fin N := ⟨k, hklt⟩
    let p : Fin N → Prop := fun j ↦ (j : ℕ) < k
    have hcardS₁ : ((Finset.univ.filter p).card : ℝ) = k := by
      have hcard : (Finset.univ.filter p).card = k := by
        have hbij : (Finset.univ.filter p).card = (Finset.range k).card :=
          Finset.card_nbij Fin.val
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hklt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      exact_mod_cast hcard
    have hpart : ∑ j : Fin N, β j * c j =
        ∑ j ∈ Finset.univ.filter p, β j * c j +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), β j * c j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ p (fun j ↦ β j * c j)).symm
    have hpart_c : ∑ j : Fin N, c j =
        ∑ j ∈ Finset.univ.filter p, c j + ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), c j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ p c).symm
    have hS₁_eq :
        ∑ j ∈ Finset.univ.filter p, β j - ∑ j ∈ Finset.univ.filter p, β j * c j =
          ∑ j ∈ Finset.univ.filter p, β j * (1 - c j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbal :
        ∑ j ∈ Finset.univ.filter p, (1 - c j) = ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), c j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardS₁]
      linarith
    have hmul_bal :
        β idxK * ∑ j ∈ Finset.univ.filter p, (1 - c j) =
          β idxK * ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), c j :=
      congrArg (β idxK * ·) hbal
    have h1 :
        ∑ j ∈ Finset.univ.filter p, (β j - β idxK) * (1 - c j) =
          ∑ j ∈ Finset.univ.filter p, β j * (1 - c j) -
            β idxK * ∑ j ∈ Finset.univ.filter p, (1 - c j) := by
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 :
        ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), (β idxK - β j) * c j =
          β idxK * ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), c j -
            ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), β j * c j := by
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hterm1 : 0 ≤ ∑ j ∈ Finset.univ.filter p, (β j - β idxK) * (1 - c j) := by
      refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ (sub_nonneg.mpr (hc1 j))
      have hjk : j ≤ idxK := Nat.le_of_lt (Finset.mem_filter.mp hj).2
      exact sub_nonneg.mpr (hβ hjk)
    have hterm2 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ¬p j), (β idxK - β j) * c j := by
      refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ (hc0 j)
      have hkj : idxK ≤ j := Nat.not_lt.mp (Finset.mem_filter.mp hj).2
      exact sub_nonneg.mpr (hβ hkj)
    linarith

private lemma sum_antitone_mul_weights_ge {N : ℕ} {β c : Fin N → ℝ}
    (hβ : Antitone β) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    {k : ℕ} (hk : k ≤ N) (hsum : ∑ j : Fin N, c j = k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), β j.rev ≤
      ∑ j : Fin N, β j * c j := by
  let c' : Fin N → ℝ := fun j ↦ 1 - c j
  have hc'0 : ∀ j, 0 ≤ c' j := fun j ↦ sub_nonneg.mpr (hc1 j)
  have hc'1 : ∀ j, c' j ≤ 1 := fun j ↦ sub_le_self 1 (hc0 j)
  have hsum' : ∑ j : Fin N, c' j = (N - k : ℕ) := by
    simp only [c', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum, Nat.cast_sub hk]
  have hle := sum_antitone_mul_weights_le hβ hc'0 hc'1 (Nat.sub_le N k) hsum'
  have hrew : ∑ j : Fin N, β j * c' j = ∑ j : Fin N, β j - ∑ j : Fin N, β j * c j := by
    simp [c', mul_sub, Finset.sum_sub_distrib]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin N ↦ (j : ℕ) < k) (fun j ↦ β j.rev)).symm
  have hcomp :
      Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < k) =
        (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < N - k)).map Fin.revPerm.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Fin.revPerm_apply]
    constructor
    · intro hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Fin.val_rev]; have := j.2; omega
    · rintro ⟨i, hi, rfl⟩
      simp only [Fin.val_rev]; have := i.2; omega
  have hcomp_sum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < k), β j.rev =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < N - k), β j := by
    rw [hcomp, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.rev_rev]
  have hall_rev : ∑ j : Fin N, β j.rev = ∑ j : Fin N, β j := by
    simpa [Fin.revPerm_apply] using Equiv.sum_comp Fin.revPerm β
  linarith

private noncomputable def sortedEigenvectorBasis {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).reindex
    (finCongr (Fintype.card_fin N))

private lemma mulVec_sortedEigenvectorBasis {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i : Fin N) :
    A.mulVec (sortedEigenvectorBasis hA i) =
      (sortedEigvals A hA i : ℂ) • (sortedEigenvectorBasis hA i : Fin N → ℂ) := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin N).symm i)
  have h' := congr_arg (fun v ↦ v.ofLp) h
  simp only [sortedEigenvectorBasis, sortedEigvals, Matrix.IsHermitian.eigenvalues₀,
    Matrix.toLpLin_apply, OrthonormalBasis.reindex_apply, finCongr_symm, finCongr_apply] at h' ⊢
  exact h'

private lemma re_trace_mul_eq_sum_overlap {N : ℕ}
    {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace.re = ∑ i : Fin N, ∑ j : Fin N,
      sortedEigvals X hX i * sortedEigvals Y hY j *
        ‖⟪sortedEigenvectorBasis hX i, sortedEigenvectorBasis hY j⟫_ℂ‖ ^ 2 := by
  have hidX : cfc id X = X := cfc_id' ℝ X hX.isSelfAdjoint
  have hidY : cfc id Y = Y := cfc_id' ℝ Y hY.isSelfAdjoint
  have htr := hX.re_trace_cfc_mul_cfc hY id id
  rw [hidX, hidY] at htr
  rw [show (X * Y).trace.re = RCLike.re (X * Y).trace from rfl, htr]
  let e : Fin N ≃ Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm.trans
      (finCongr (Fintype.card_fin N))
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx : hX.eigenvalues (e.symm i) = sortedEigvals X hX i := by
    simp [e, Matrix.IsHermitian.eigenvalues, sortedEigvals_def]
  have hy : hY.eigenvalues (e.symm j) = sortedEigvals Y hY j := by
    simp [e, Matrix.IsHermitian.eigenvalues, sortedEigvals_def]
  have hbx : hX.eigenvectorBasis (e.symm i) = sortedEigenvectorBasis hX i := by
    simp [e, Matrix.IsHermitian.eigenvectorBasis, sortedEigenvectorBasis]
  have hby : hY.eigenvectorBasis (e.symm j) = sortedEigenvectorBasis hY j := by
    simp [e, Matrix.IsHermitian.eigenvectorBasis, sortedEigenvectorBasis]
  simp only [id_eq, hx, hy, hbx, hby]

/-- **Lemma 2 (von Neumann trace upper bound)**: for positive-semidefinite matrices
`X, Y : Matrix (Fin N) (Fin N) ℂ`,
`Re Tr(X * Y) ≤ ∑ j, sortedEigvals X _ j * sortedEigvals Y _ j`. -/
theorem re_trace_mul_le_sum_sortedEigvals {N : ℕ}
    {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (X * Y).trace.re ≤ ∑ j : Fin N, sortedEigvals X hX.1 j * sortedEigvals Y hY.1 j := by
  rw [re_trace_mul_eq_sum_overlap hX.1 hY.1]
  let W : Fin N → Fin N → ℝ := fun i j ↦
    ‖⟪sortedEigenvectorBasis hX.1 i, sortedEigenvectorBasis hY.1 j⟫_ℂ‖ ^ 2
  have hW_nonneg (i j : Fin N) : 0 ≤ W i j := sq_nonneg _
  have hW_row (i : Fin N) : ∑ j : Fin N, W i j = 1 := by
    have hnorm :=
      (sortedEigenvectorBasis hY.1).repr.norm_map (sortedEigenvectorBasis hX.1 i)
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, (sortedEigenvectorBasis hX.1).orthonormal.1 i,
      one_pow] at hsq
    have hsymm (j : Fin N) :
        ‖⟪sortedEigenvectorBasis hX.1 i, sortedEigenvectorBasis hY.1 j⟫_ℂ‖ ^ 2 =
          ‖⟪sortedEigenvectorBasis hY.1 j, sortedEigenvectorBasis hX.1 i⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    simp_rw [W, hsymm]
    simpa [OrthonormalBasis.repr_apply_apply] using hsq
  have hW_col (j : Fin N) : ∑ i : Fin N, W i j = 1 := by
    have hnorm :=
      (sortedEigenvectorBasis hX.1).repr.norm_map (sortedEigenvectorBasis hY.1 j)
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, (sortedEigenvectorBasis hY.1).orthonormal.1 j,
      one_pow] at hsq
    simpa [W, OrthonormalBasis.repr_apply_apply] using hsq
  let z : Fin N → ℝ := fun i ↦ ∑ j : Fin N, sortedEigvals Y hY.1 j * W i j
  have hrew : ∑ i : Fin N, ∑ j : Fin N,
      sortedEigvals X hX.1 i * sortedEigvals Y hY.1 j * W i j =
      ∑ i : Fin N, sortedEigvals X hX.1 i * z i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  refine sum_mul_le_of_partial_sum_le (sortedEigvals_antitone hX.1)
    (fun i ↦ hX.eigenvalues₀_nonneg _) fun m ↦ ?_
  let Sm := Finset.univ.filter (· ≤ m)
  have hcard : (Sm.card : ℝ) = ((m : ℕ) + 1 : ℕ) := by
    have hc : Sm.card = (m : ℕ) + 1 := by
      have hbij : Sm.card = (Finset.range ((m : ℕ) + 1)).card :=
        Finset.card_nbij Fin.val
          (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_of_lt m.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact_mod_cast hc
  let c : Fin N → ℝ := fun j ↦ ∑ i ∈ Sm, W i j
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hW_nonneg i j
  have hc1 : ∀ j, c j ≤ 1 := fun j ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ ↦ hW_nonneg i j)).trans_eq (hW_col j)
  have hcsum : ∑ j : Fin N, c j = ((m : ℕ) + 1 : ℕ) := by
    simp only [c]
    rw [Finset.sum_comm]
    simp [hW_row, hcard]
  have hsum_z : ∑ i ∈ Sm, z i = ∑ j : Fin N, sortedEigvals Y hY.1 j * c j := by
    simp only [z, c, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_z]
  have hbound := sum_antitone_mul_weights_le (sortedEigvals_antitone hY.1) hc0 hc1
    (Nat.succ_le_of_lt m.2) hcsum
  have hfilt_eq : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (m : ℕ) + 1) = Sm := by
    ext j; simp [Sm]
  rwa [hfilt_eq] at hbound

/-- **Lemma 2 (von Neumann trace lower bound)**: for positive-semidefinite matrices
`X, Y : Matrix (Fin N) (Fin N) ℂ`,
`∑ j, sortedEigvals X _ j * sortedEigvals Y _ j.rev ≤ Re Tr(X * Y)`. -/
theorem sum_sortedEigvals_rev_le_re_trace_mul {N : ℕ}
    {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ∑ j : Fin N, sortedEigvals X hX.1 j * sortedEigvals Y hY.1 j.rev ≤ (X * Y).trace.re := by
  rw [re_trace_mul_eq_sum_overlap hX.1 hY.1]
  let W : Fin N → Fin N → ℝ := fun i j ↦
    ‖⟪sortedEigenvectorBasis hX.1 i, sortedEigenvectorBasis hY.1 j⟫_ℂ‖ ^ 2
  have hW_nonneg (i j : Fin N) : 0 ≤ W i j := sq_nonneg _
  have hW_row (i : Fin N) : ∑ j : Fin N, W i j = 1 := by
    have hnorm :=
      (sortedEigenvectorBasis hY.1).repr.norm_map (sortedEigenvectorBasis hX.1 i)
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, (sortedEigenvectorBasis hX.1).orthonormal.1 i,
      one_pow] at hsq
    have hsymm (j : Fin N) :
        ‖⟪sortedEigenvectorBasis hX.1 i, sortedEigenvectorBasis hY.1 j⟫_ℂ‖ ^ 2 =
          ‖⟪sortedEigenvectorBasis hY.1 j, sortedEigenvectorBasis hX.1 i⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    simp_rw [W, hsymm]
    simpa [OrthonormalBasis.repr_apply_apply] using hsq
  have hW_col (j : Fin N) : ∑ i : Fin N, W i j = 1 := by
    have hnorm :=
      (sortedEigenvectorBasis hX.1).repr.norm_map (sortedEigenvectorBasis hY.1 j)
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, (sortedEigenvectorBasis hY.1).orthonormal.1 j,
      one_pow] at hsq
    simpa [W, OrthonormalBasis.repr_apply_apply] using hsq
  let z : Fin N → ℝ := fun i ↦ ∑ j : Fin N, sortedEigvals Y hY.1 j * W i j
  have hrew : ∑ i : Fin N, ∑ j : Fin N,
      sortedEigvals X hX.1 i * sortedEigvals Y hY.1 j * W i j =
      ∑ i : Fin N, sortedEigvals X hX.1 i * z i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  refine sum_mul_le_of_partial_sum_le (sortedEigvals_antitone hX.1)
    (fun i ↦ hX.eigenvalues₀_nonneg _) fun m ↦ ?_
  let Sm := Finset.univ.filter (· ≤ m)
  have hcard : (Sm.card : ℝ) = ((m : ℕ) + 1 : ℕ) := by
    have hc : Sm.card = (m : ℕ) + 1 := by
      have hbij : Sm.card = (Finset.range ((m : ℕ) + 1)).card :=
        Finset.card_nbij Fin.val
          (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.succ_le_of_lt m.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact_mod_cast hc
  let c : Fin N → ℝ := fun j ↦ ∑ i ∈ Sm, W i j
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hW_nonneg i j
  have hc1 : ∀ j, c j ≤ 1 := fun j ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ ↦ hW_nonneg i j)).trans_eq (hW_col j)
  have hcsum : ∑ j : Fin N, c j = ((m : ℕ) + 1 : ℕ) := by
    simp only [c]
    rw [Finset.sum_comm]
    simp [hW_row, hcard]
  have hsum_z : ∑ i ∈ Sm, z i = ∑ j : Fin N, sortedEigvals Y hY.1 j * c j := by
    simp only [z, c, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_z]
  have hbound := sum_antitone_mul_weights_ge (sortedEigvals_antitone hY.1) hc0 hc1
    (Nat.succ_le_of_lt m.2) hcsum
  have hfilt_eq : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (m : ℕ) + 1) = Sm := by
    ext j; simp [Sm]
  rwa [hfilt_eq] at hbound

end VonNeumannTrace

/-! ### Nonzero Eigenvalues of `B * Bᴴ` vs `Bᴴ * B` and Ky Fan Sandwich Bound -/

section KyFanSandwich

/-- Product `B * Bᴴ` is positive semidefinite for any rectangular complex matrix `B`. -/
theorem posSemidef_mul_conjTranspose {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℂ) :
    (B * Bᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self Bᴴ

/-- Nonzero eigenvalues of `B * Bᴴ` (`N × N`) and `Bᴴ * B` (`M × M`) coincide for `M ≤ N`. -/
theorem sortedEigvals_mul_conjTranspose_eq {N M : ℕ} (hMN : M ≤ N)
    (B : Matrix (Fin N) (Fin M) ℂ) (i : Fin M) :
    sortedEigvals (B * Bᴴ) (posSemidef_mul_conjTranspose B).1 (Fin.castLE hMN i) =
      sortedEigvals (Bᴴ * B) (Matrix.posSemidef_conjTranspose_mul_self B).1 i := by
  have h1 : (B * Bᴴ).IsHermitian := (posSemidef_mul_conjTranspose B).1
  have h2 : (Bᴴ * B).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self B).1
  have hchar :
      Polynomial.X ^ (Fintype.card (Fin M)) * (B * Bᴴ).charpoly =
        Polynomial.X ^ (Fintype.card (Fin N)) * (Bᴴ * B).charpoly :=
    Matrix.charpoly_mul_comm' B Bᴴ
  have hroots_eq := congrArg Polynomial.roots hchar
  have hne1 : Polynomial.X ^ (Fintype.card (Fin M)) * (B * Bᴴ).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hne2 : Polynomial.X ^ (Fintype.card (Fin N)) * (Bᴴ * B).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_mul hne1, Polynomial.roots_mul hne2,
    Polynomial.roots_X_pow, Polynomial.roots_X_pow, h1.roots_charpoly_eq_eigenvalues₀,
    h2.roots_charpoly_eq_eigenvalues₀] at hroots_eq
  have hre_sort := congrArg (fun s : Multiset ℂ ↦ (s.map Complex.re).sort (· ≥ ·)) hroots_eq
  have hsort1 :
      (((Multiset.replicate M (0 : ℂ) +
        Multiset.map (RCLike.ofReal ∘ h1.eigenvalues₀) Finset.univ.val).map Complex.re).sort
          (· ≥ ·)) =
        List.ofFn (sortedEigvals (B * Bᴴ) h1) ++ List.replicate M 0 := by
    have hlist :
        (List.ofFn (sortedEigvals (B * Bᴴ) h1) ++ List.replicate M (0 : ℝ)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_ofFn.mpr fun a b hab ↦ sortedEigvals_antitone h1 hab.le,
        List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro x hx y hy
      rcases List.mem_replicate.mp hy with ⟨_, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact (posSemidef_mul_conjTranspose B).eigenvalues₀_nonneg _
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hlist ?_
    have hperm :
        (Multiset.map Complex.re (Multiset.replicate M (0 : ℂ) +
          Multiset.map (RCLike.ofReal ∘ h1.eigenvalues₀) Finset.univ.val)) =
        ((List.ofFn (sortedEigvals (B * Bᴴ) h1) ++ List.replicate M (0 : ℝ)) : Multiset ℝ) := by
      rw [add_comm]
      simp [Multiset.map_add, Function.comp_def, List.ofFn_eq_map, ← Multiset.coe_add,
        Multiset.coe_replicate]
      rfl
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))).trans
      (Multiset.coe_eq_coe.mp hperm)
  have hsort2 :
      (((Multiset.replicate N (0 : ℂ) +
        Multiset.map (RCLike.ofReal ∘ h2.eigenvalues₀) Finset.univ.val).map Complex.re).sort
          (· ≥ ·)) =
        List.ofFn (sortedEigvals (Bᴴ * B) h2) ++ List.replicate N 0 := by
    have hlist :
        (List.ofFn (sortedEigvals (Bᴴ * B) h2) ++ List.replicate N (0 : ℝ)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_ofFn.mpr fun a b hab ↦ sortedEigvals_antitone h2 hab.le,
        List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro x hx y hy
      rcases List.mem_replicate.mp hy with ⟨_, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact (Matrix.posSemidef_conjTranspose_mul_self B).eigenvalues₀_nonneg _
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hlist ?_
    have hperm :
        (Multiset.map Complex.re (Multiset.replicate N (0 : ℂ) +
          Multiset.map (RCLike.ofReal ∘ h2.eigenvalues₀) Finset.univ.val)) =
        ((List.ofFn (sortedEigvals (Bᴴ * B) h2) ++ List.replicate N (0 : ℝ)) : Multiset ℝ) := by
      rw [add_comm]
      simp [Multiset.map_add, Function.comp_def, List.ofFn_eq_map, ← Multiset.coe_add,
        Multiset.coe_replicate]
      rfl
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))).trans
      (Multiset.coe_eq_coe.mp hperm)
  have hrep (k : ℕ) : (k • ({0} : Multiset ℂ)) = Multiset.replicate k (0 : ℂ) :=
    Multiset.nsmul_singleton 0 k
  simp only [Fintype.card_fin, hrep] at hre_sort
  rw [hsort1, hsort2] at hre_sort
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hre_sort
  have hiN : i.1 < N := lt_of_lt_of_le i.2 hMN
  rw [List.getElem?_append_left (by simp [hiN]), List.getElem?_append_left (by simp [i.2]),
    List.getElem?_ofFn, List.getElem?_ofFn] at hget
  simp only [hiN, i.2, ↓reduceDIte] at hget
  exact Option.some.inj hget

/-- Diagonal matrix with real antitone entries `lam` has `sortedEigvals = lam`. -/
theorem sortedEigvals_diagonal_of_antitone {N : ℕ} {lam : Fin N → ℝ} (hlam : Antitone lam) :
    sortedEigvals (Matrix.diagonal fun i : Fin N ↦ (lam i : ℂ))
      (Matrix.isHermitian_diagonal_of_self_adjoint (fun i : Fin N ↦ (lam i : ℂ))
        (funext fun i ↦ by simp)) = lam := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i : Fin N ↦ (lam i : ℂ)
  let hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint
    (fun i : Fin N ↦ (lam i : ℂ)) (funext fun i ↦ by simp)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let e := finCongr (Fintype.card_fin N).symm
  let b := (EuclideanSpace.basisFun (Fin N) ℂ).reindex e
  have hw : ∀ i : Fin (Fintype.card (Fin N)),
      D.toEuclideanLin (b i) = (lam (e.symm i) : ℂ) • b i := by
    intro i
    ext a
    simp [D, b, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hlam' : Antitone fun i : Fin (Fintype.card (Fin N)) ↦ lam (e.symm i) :=
    fun _ _ hij ↦ hlam hij
  have heq := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b hlam' hw
  ext i
  exact congrFun heq (Fin.cast (Fintype.card_fin N).symm i)

/-- **Ky Fan sandwich partial-sum bound (`\label{eq:kyfanbound}`, `main.tex:1026`)**:
for PSD `KA : Matrix (Fin N) (Fin N) ℂ`
with ordered eigenvalues `α = sortedEigvals KA hKA.1` and antitone nonnegative `lam : Fin N → ℝ`,
letting `S = Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ))` and `X = S * KA * S`, for every
`m ≤ N` we have `∑ i : Fin m, sortedEigvals X _ (Fin.castLE hm i) ≤
∑ i : Fin m, α (Fin.castLE hm i) * lam (Fin.castLE hm i)`. -/
theorem sum_sortedEigvals_sandwich_le {N : ℕ}
    {KA : Matrix (Fin N) (Fin N) ℂ} (hKA : KA.PosSemidef)
    {lam : Fin N → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam_anti : Antitone lam)
    {m : ℕ} (hm : m ≤ N) :
    let S : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
    let X : Matrix (Fin N) (Fin N) ℂ := S * KA * S
    have hX : X.PosSemidef := by
      have hSh : Sᴴ = S := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [S, Complex.conj_ofReal]
        · simp [S, hij, Ne.symm hij]
      simpa [X, hSh] using hKA.conjTranspose_mul_mul_same S
    ∑ i : Fin m, sortedEigvals X hX.1 (Fin.castLE hm i) ≤
      ∑ i : Fin m, sortedEigvals KA hKA.1 (Fin.castLE hm i) * lam (Fin.castLE hm i) := by
  intro S X hX
  let P : Matrix (Fin N) (Fin m) ℂ := fun r c ↦
    sortedEigenvectorBasis hX.1 (Fin.castLE hm c) r
  have hP_iso : Pᴴ * P = 1 := by
    ext c₁ c₂
    have horth := orthonormal_iff_ite.mp (sortedEigenvectorBasis hX.1).orthonormal
      (Fin.castLE hm c₁) (Fin.castLE hm c₂)
    rw [PiLp.inner_apply] at horth
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, RCLike.inner_apply, Fin.castLE_inj] at horth ⊢
    rw [← horth]
    refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hPXP_diag : Pᴴ * X * P =
      Matrix.diagonal fun c : Fin m ↦ (sortedEigvals X hX.1 (Fin.castLE hm c) : ℂ) := by
    ext c₁ c₂
    have heig := mulVec_sortedEigenvectorBasis hX.1 (Fin.castLE hm c₂)
    have hcol (r : Fin N) : (X * P) r c₂ =
        (sortedEigvals X hX.1 (Fin.castLE hm c₂) : ℂ) * P r c₂ := by
      have hr := congr_fun heig r
      rw [Matrix.mul_apply]
      simpa [P, Matrix.mulVec, dotProduct] using hr
    have hmul_entry : (Pᴴ * (X * P)) c₁ c₂ =
        (sortedEigvals X hX.1 (Fin.castLE hm c₂) : ℂ) * (Pᴴ * P) c₁ c₂ := by
      simp only [Matrix.mul_apply, hcol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hassoc : (Pᴴ * X * P) c₁ c₂ = (Pᴴ * (X * P)) c₁ c₂ := by
      rw [Matrix.mul_assoc]
    rw [hassoc, hmul_entry, hP_iso, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hc : c₁ = c₂
    · subst hc; simp
    · simp [hc]
  have htr_eq :
      ∑ i : Fin m, sortedEigvals X hX.1 (Fin.castLE hm i) = (Pᴴ * X * P).trace.re := by
    rw [hPXP_diag, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have hSh : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S, Complex.conj_ofReal]
    · simp [S, hij, Ne.symm hij]
  have hS_sq : S * S = Matrix.diagonal fun i : Fin N ↦ (lam i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [S, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 i)]
    · simp [S, hij]
  let B : Matrix (Fin N) (Fin m) ℂ := S * P
  have hcyc : (Pᴴ * X * P).trace.re = (KA * (B * Bᴴ)).trace.re := by
    have hmat : Pᴴ * X * P = (Pᴴ * S * KA) * (S * P) := by
      simp only [X, Matrix.mul_assoc]
    rw [hmat, Matrix.trace_mul_comm (Pᴴ * S * KA) (S * P)]
    have hmat2 : (S * P) * (Pᴴ * S * KA) = (B * Bᴴ) * KA := by
      simp [B, Matrix.mul_assoc, Matrix.conjTranspose_mul, hSh]
    rw [hmat2, Matrix.trace_mul_comm]
  have hBB_psd : (B * Bᴴ).PosSemidef := posSemidef_mul_conjTranspose B
  have hvn := re_trace_mul_le_sum_sortedEigvals hKA hBB_psd
  have hBB_zero : ∀ j : Fin N, m ≤ (j : ℕ) → sortedEigvals (B * Bᴴ) hBB_psd.1 j = 0 := by
    intro j hj
    have hrank : (B * Bᴴ).rank ≤ m :=
      (Matrix.rank_mul_le_right B Bᴴ).trans (Matrix.rank_le_height Bᴴ)
    exact hBB_psd.eigenvalues₀_eq_zero_of_rank_le hrank _ hj
  have hsum_N :
      ∑ j : Fin N, sortedEigvals KA hKA.1 j * sortedEigvals (B * Bᴴ) hBB_psd.1 j =
        ∑ i : Fin m, sortedEigvals KA hKA.1 (Fin.castLE hm i) *
          sortedEigvals (B * Bᴴ) hBB_psd.1 (Fin.castLE hm i) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin N ↦ (j : ℕ) < m)
      (fun j ↦ sortedEigvals KA hKA.1 j * sortedEigvals (B * Bᴴ) hBB_psd.1 j)).symm
    have hzero_tail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < m),
          sortedEigvals KA hKA.1 j * sortedEigvals (B * Bᴴ) hBB_psd.1 j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hBB_zero j (Nat.not_lt.mp (Finset.mem_filter.mp hj).2), mul_zero]
    rw [hzero_tail, add_zero] at hpart
    rw [hpart]
    refine (Finset.sum_nbij (s := Finset.univ)
      (t := Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m))
      (Fin.castLE hm) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro a _ b _ h; exact Fin.castLE_inj.mp h
    · intro j hj
      have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.1, hjm⟩, Finset.mem_univ _, Fin.ext rfl⟩
  let Lam : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i : Fin N ↦ (lam i : ℂ)
  have hLam_herm : Lam.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint (fun i : Fin N ↦ (lam i : ℂ))
      (funext fun i ↦ by simp)
  have hBB_eq_PLamP : Bᴴ * B = Pᴴ * Lam * P := by
    simp [B, Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc, ← Matrix.mul_assoc S S P,
      hS_sq, Lam]
  have hinterl (i : Fin m) :
      sortedEigvals (B * Bᴴ) hBB_psd.1 (Fin.castLE hm i) ≤ lam (Fin.castLE hm i) := by
    rw [sortedEigvals_mul_conjTranspose_eq hm B i]
    have hcongr :
        sortedEigvals (Bᴴ * B) (Matrix.posSemidef_conjTranspose_mul_self B).1 i =
          sortedEigvals (Pᴴ * Lam * P)
            (Matrix.isHermitian_conjTranspose_mul_mul P hLam_herm) i := by
      simp [sortedEigvals_def, hBB_eq_PLamP]
    rw [hcongr]
    exact (sortedEigvals_conjTranspose_mul_mul_le hm hLam_herm hP_iso i).trans_eq
      (congrFun (sortedEigvals_diagonal_of_antitone hlam_anti) (Fin.castLE hm i))
  calc ∑ i : Fin m, sortedEigvals X hX.1 (Fin.castLE hm i)
      = (Pᴴ * X * P).trace.re := htr_eq
    _ = (KA * (B * Bᴴ)).trace.re := hcyc
    _ ≤ ∑ j : Fin N, sortedEigvals KA hKA.1 j * sortedEigvals (B * Bᴴ) hBB_psd.1 j := hvn
    _ = ∑ i : Fin m, sortedEigvals KA hKA.1 (Fin.castLE hm i) *
          sortedEigvals (B * Bᴴ) hBB_psd.1 (Fin.castLE hm i) := hsum_N
    _ ≤ ∑ i : Fin m, sortedEigvals KA hKA.1 (Fin.castLE hm i) * lam (Fin.castLE hm i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hinterl i) (hKA.eigenvalues₀_nonneg _)

end KyFanSandwich

end Papers.arxiv_2601_19126
