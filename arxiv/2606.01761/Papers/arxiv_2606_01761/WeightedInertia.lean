module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Jie Ma, Oleg Pikhurko, "A note on
   the Ratio and Inertia Bounds for the $k$-Independence Number", arXiv:2606.01761,
   https://arxiv.org/abs/2606.01761. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_01761.SpectralPrelims

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Weighted Inertia Bound and Abiad--Coutinho--Fiol Inertia Bound

This module proves the Calderbank--Frankl weighted inertia lower bound
$\alpha(G) \le n_{\ge 0}(G)$, Proposition~\ref{pr:inertia} ($n^*_{\ge 0}(G) = n_{\ge 0}(G)$),
Theorem~\ref{th:Inertia} ($n_{\ge 0}(G^k) \le \mathcal{I}_k(G)$), and
Theorem~\ref{thm:ACF-inertia} ($\alpha_k(G) \le \mathcal{I}_k(G)$) from
`paper.tex`, together with concrete non-vacuity and sharpness
witnesses on $K_3$ ($k = 1$) and $P_4$ ($k = 2$).

## Main declarations

- `Papers.arxiv_2606_01761.indepNum_le_weightedInertiaBound`: the Calderbank--Frankl bound
  $\alpha(G) \le n_{\ge 0}(G)$.
- `Papers.arxiv_2606_01761.weightedInertiaStarBound_eq_weightedInertiaBound`:
  Proposition~\ref{pr:inertia}, $n^*_{\ge 0}(G) = n_{\ge 0}(G)$.
- `Papers.arxiv_2606_01761.weightedInertiaStarBound_graphPower_le_polyInertiaBound`,
  `Papers.arxiv_2606_01761.weightedInertiaBound_graphPower_le_acfInertiaBound`:
  Theorem~\ref{th:Inertia}, $n_{\ge 0}(G^k) \le \mathcal{I}_k(G)$.
- `Papers.arxiv_2606_01761.distIndepNum_le_acfInertiaBound`:
  Theorem~\ref{thm:ACF-inertia}, $\alpha_k(G) \le \mathcal{I}_k(G)$.
- `Papers.arxiv_2606_01761.weightedInertiaBound_top_fin_three_witness`,
  `Papers.arxiv_2606_01761.distIndepNum_eq_acfInertiaBound_pathGraph_four_two`: concrete
  non-vacuity and sharpness witnesses on $K_3$ and $P_4$.

## Source correspondence

Corresponds to `paper.tex`:
- Section 1 (`\label{thm:ACF-inertia}`, $n_{\ge 0}(G) \ge \alpha(G)$)
- Section 2 (`\label{pr:inertia}`, proof of `\label{pr:inertia}`, proof of `\label{th:Inertia}`)

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2606_01761

/-! ### 1. Calderbank--Frankl Weighted Inertia Lower Bound -/

section CalderbankFrankl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every finite simple graph $G$, the independence number satisfies
$\alpha(G) \le n_{\ge 0}(G)$. -/
theorem indepNum_le_weightedInertiaBound (G : SimpleGraph V) :
    G.indepNum ≤ weightedInertiaBound G := by
  obtain ⟨W, hW, hW_eq⟩ := exists_mem_weightedAdjSet_card_eq_weightedInertiaBound G
  rcases hW with ⟨hW_symm, hW_diag, hW_off⟩
  have hcf := G.indepNum_le_card_eigenvalues_nonneg W hW_symm hW_diag hW_off
  have hcard : Fintype.card {i : V // 0 ≤ hW_symm.isHermitian.eigenvalues i} =
      #{i : Fin (Fintype.card V) | 0 ≤ hW_symm.isHermitian.eigenvalues₀ i} := by
    rw [Fintype.card_subtype]
    exact hW_symm.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (fun x : ℝ ↦ 0 ≤ x)
  rw [← hW_eq, ← hcard]
  exact hcf

end CalderbankFrankl

/-! ### 2. Equivalence of $n^*_{\ge 0}(G)$ and $n_{\ge 0}(G)$ -/

section DiagonalShiftEquivalence

variable {V : Type*} [DecidableEq V]

private lemma eigenvalues₀_congr [Fintype V] {X Y : Matrix V V ℝ} (h : X = Y)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hX.eigenvalues₀ = hY.eigenvalues₀ := by
  subst h
  rfl

private def diagUpdate (X : Matrix V V ℝ) (s : Finset V) (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j : V ↦ if i = j ∧ i ∈ s then t else X i j

private lemma diagUpdate_apply (X : Matrix V V ℝ) (s : Finset V) (t : ℝ) (i j : V) :
    diagUpdate X s t i j = if i = j ∧ i ∈ s then t else X i j :=
  rfl

private lemma diagUpdate_isSymm {X : Matrix V V ℝ} (hX : X.IsSymm) (s : Finset V) (t : ℝ) :
    (diagUpdate X s t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, diagUpdate_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, false_and, ↓reduceIte]
    exact hX.apply i j

private lemma diagUpdate_mem_weightedAdjStarMatSet {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : X ∈ weightedAdjStarMatSet G) (s : Finset V) (t : ℝ) :
    diagUpdate X s t ∈ weightedAdjStarMatSet G := by
  rcases mem_weightedAdjStarMatSet_iff.mp hX with ⟨hX_symm, hX_off⟩
  refine mem_weightedAdjStarMatSet_iff.mpr ⟨diagUpdate_isSymm hX_symm s t, fun i j hij hna ↦ ?_⟩
  simp [diagUpdate_apply, hij, hX_off i j hij hna]

private def diagBump (r : V) (c : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j : V ↦ if i = r ∧ j = r then c else 0

private lemma diagBump_posSemidef [Finite V] (r : V) {c : ℝ} (hc : 0 ≤ c) :
    (diagBump r c).PosSemidef := by
  have _ : Fintype V := Fintype.ofFinite V
  have hsymm : (diagBump r c).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, diagBump, Matrix.of_apply]
    by_cases h : j = r ∧ i = r
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (i = r ∧ j = r) := fun ⟨hi, hj⟩ ↦ h ⟨hj, hi⟩
      simp [h, h']
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm.isHermitian fun x ↦ ?_
  have hmul : (diagBump r c *ᵥ x) = fun i : V ↦ if i = r then c * x r else 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, diagBump, Matrix.of_apply]
    by_cases hir : i = r
    · subst hir
      simp only [true_and, ite_mul, zero_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp [hir]
  rw [hmul]
  simp only [dotProduct, star_trivial, mul_ite, mul_zero]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    nlinarith [mul_self_nonneg (x r)]
  · intro j _ hjr; simp [hjr]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

variable [Fintype V]

private lemma diagBump_rank_eq_one (r : V) {c : ℝ} (hc : c ≠ 0) :
    (diagBump r c).rank = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun (i : V) (_ : Fin 1) ↦ if i = r then c else 0,
      Matrix.of fun (_ : Fin 1) (j : V) ↦ if j = r then (1 : ℝ) else 0, ?_⟩
    ext i j
    simp only [diagBump, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj]
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ : Fin 1 ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun _ : Fin 1 ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    change ((diagBump r c).submatrix (fun _ : Fin 1 ↦ r) (fun _ : Fin 1 ↦ r)).det ≠ 0
    simp [diagBump, hc]

private lemma shiftInertiaScore_diagUpdate_insert_le (X : Matrix V V ℝ) (hX : X.IsSymm)
    {s : Finset V} {r : V} (hr : r ∉ s) (t : ℝ) :
    let hnext := (diagUpdate_isSymm hX (insert r s) t).isHermitian
    let hcurr := (diagUpdate_isSymm hX s t).isHermitian
    shiftInertiaScore hnext t ≤ shiftInertiaScore hcurr t := by
  intro hnext hcurr
  let Xcurr := diagUpdate X s t
  let Xnext := diagUpdate X (insert r s) t
  have hrr : Xcurr r r = X r r := by simp [Xcurr, diagUpdate_apply, hr]
  by_cases hge : t ≤ Xcurr r r
  · by_cases heq : Xcurr r r = t
    · have hmat : Xnext = Xcurr := by
        ext i j
        simp only [Xnext, Xcurr, diagUpdate_apply, Finset.mem_insert]
        by_cases hij : i = j
        · subst hij
          by_cases hir : i = r
          · subst hir
            simp [hr, ← hrr, heq]
          · simp [hir]
        · simp [hij]
      have hcard_eig :
          #{i : Fin (Fintype.card V) | t ≤ hnext.eigenvalues₀ i} =
            #{i : Fin (Fintype.card V) | t ≤ hcurr.eigenvalues₀ i} := by
        rw [eigenvalues₀_congr hmat hnext hcurr]
      have hcard_diag : #{j : V | Xnext j j < t} = #{j : V | Xcurr j j < t} := by
        simp [hmat]
      change #{i : Fin (Fintype.card V) | t ≤ hnext.eigenvalues₀ i} + #{j : V | Xnext j j < t} ≤
        #{i : Fin (Fintype.card V) | t ≤ hcurr.eigenvalues₀ i} + #{j : V | Xcurr j j < t}
      rw [hcard_eig, hcard_diag]
    · have hgt : t < Xcurr r r := lt_of_le_of_ne hge (Ne.symm heq)
      let c : ℝ := Xcurr r r - t
      have hc_pos : 0 < c := sub_pos.mpr hgt
      have hB_psd := diagBump_posSemidef r hc_pos.le
      have hadd : Xnext + diagBump r c = Xcurr := by
        ext i j
        simp only [Matrix.add_apply, Xnext, Xcurr, diagUpdate_apply, diagBump, Matrix.of_apply,
          Finset.mem_insert]
        by_cases hij : i = j
        · subst hij
          by_cases hir : i = r
          · subst hir
            dsimp only [c]
            rw [hrr]
            simp only [hr, ↓reduceIte, true_or, true_and, and_false]
            ring
          · simp [hir]
        · have hnot : ¬ (i = r ∧ j = r) := fun ⟨hi, hj⟩ ↦ hij (hi.trans hj.symm)
          simp [hij, hnot]
      have hinter : InterlacesDesc hcurr hnext := by
        have hinter' := interlacesDesc_add_of_posSemidef_rank_eq_one hnext
          hB_psd (diagBump_rank_eq_one r hc_pos.ne')
        rwa [interlacesDesc_iff, eigenvalues₀_congr hadd (hnext.add hB_psd.isHermitian) hcurr,
          ← interlacesDesc_iff] at hinter'
      have hcard_eig := hinter.card_eigenvalues₀_ge_le t
      have hcard_diag : #{j : V | Xnext j j < t} = #{j : V | Xcurr j j < t} := by
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Xnext, Xcurr, diagUpdate_apply,
          Finset.mem_insert]
        by_cases hjr : j = r
        · subst hjr
          simp [hr, ← hrr, not_lt.mpr hge]
        · simp [hjr]
      change #{i : Fin (Fintype.card V) | t ≤ hnext.eigenvalues₀ i} + #{j : V | Xnext j j < t} ≤
        #{i : Fin (Fintype.card V) | t ≤ hcurr.eigenvalues₀ i} + #{j : V | Xcurr j j < t}
      rw [hcard_diag]
      exact add_le_add_left hcard_eig _
  · have hlt : Xcurr r r < t := lt_of_not_ge hge
    let c : ℝ := t - Xcurr r r
    have hc_pos : 0 < c := sub_pos.mpr hlt
    have hB_psd := diagBump_posSemidef r hc_pos.le
    have hadd : Xcurr + diagBump r c = Xnext := by
      ext i j
      simp only [Matrix.add_apply, Xnext, Xcurr, diagUpdate_apply, diagBump, Matrix.of_apply,
        Finset.mem_insert]
      by_cases hij : i = j
      · subst hij
        by_cases hir : i = r
        · subst hir
          dsimp only [c]
          rw [hrr]
          simp only [hr, ↓reduceIte, true_or, true_and, and_false]
          ring
        · simp [hir]
      · have hnot : ¬ (i = r ∧ j = r) := fun ⟨hi, hj⟩ ↦ hij (hi.trans hj.symm)
        simp [hij, hnot]
    have hinter : InterlacesDesc hnext hcurr := by
      have hinter' := interlacesDesc_add_of_posSemidef_rank_eq_one hcurr
        hB_psd (diagBump_rank_eq_one r hc_pos.ne')
      rwa [interlacesDesc_iff, eigenvalues₀_congr hadd (hcurr.add hB_psd.isHermitian) hnext,
        ← interlacesDesc_iff] at hinter'
    have hcard_eig := hinter.card_eigenvalues₀_ge_le_add_one t
    have hset_diag : Finset.univ.filter (fun j : V ↦ Xcurr j j < t) =
        insert r (Finset.univ.filter (fun j : V ↦ Xnext j j < t)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Xnext, Xcurr, diagUpdate_apply]
      by_cases hjr : j = r
      · subst hjr
        simp [hr, ← hrr, hlt]
      · simp [hjr]
    have hr_not_mem : r ∉ Finset.univ.filter (fun j : V ↦ Xnext j j < t) := by
      simp [Xnext, diagUpdate_apply]
    have hcard_diag : #{j : V | Xcurr j j < t} = #{j : V | Xnext j j < t} + 1 := by
      rw [hset_diag, Finset.card_insert_of_notMem hr_not_mem, add_comm]
    change #{i : Fin (Fintype.card V) | t ≤ hnext.eigenvalues₀ i} + #{j : V | Xnext j j < t} ≤
      #{i : Fin (Fintype.card V) | t ≤ hcurr.eigenvalues₀ i} + #{j : V | Xcurr j j < t}
    rw [hcard_diag]
    omega

private lemma shiftInertiaScore_diagUpdate_le (X : Matrix V V ℝ) (hX : X.IsSymm)
    (s : Finset V) (t : ℝ) :
    shiftInertiaScore (diagUpdate_isSymm hX s t).isHermitian t ≤
      shiftInertiaScore hX.isHermitian t := by
  induction s using Finset.induction_on with
  | empty =>
    have hem : diagUpdate X ∅ t = X := by
      ext i j; simp [diagUpdate_apply]
    have heig : #{i : Fin (Fintype.card V) |
        t ≤ (diagUpdate_isSymm hX ∅ t).isHermitian.eigenvalues₀ i} =
        #{i : Fin (Fintype.card V) | t ≤ hX.isHermitian.eigenvalues₀ i} := by
      rw [eigenvalues₀_congr hem]
    rw [shiftInertiaScore_def, shiftInertiaScore_def, heig]
    simp [hem]
  | @insert r s hr ih =>
    exact (shiftInertiaScore_diagUpdate_insert_le X hX hr t).trans ih

/-- Every graph satisfies $n^*_{\ge 0}(G) \le n_{\ge 0}(G)$. -/
theorem weightedInertiaStarBound_le_weightedInertiaBound (G : SimpleGraph V) :
    weightedInertiaStarBound G ≤ weightedInertiaBound G := by
  obtain ⟨X, hX, hX_eq⟩ := exists_mem_weightedAdjSet_card_eq_weightedInertiaBound G
  have hX_star : X ∈ weightedAdjStarMatSet G := weightedAdjSet_subset_weightedAdjStarMatSet G hX
  have hle := weightedInertiaStarBound_le_shiftInertiaScore hX_star 0
  have hdiag0 : #{j : V | X j j < 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjj : X j j = 0 := hX.2.1 j
    linarith [hj.2]
  have heig : #{i : Fin (Fintype.card V) | 0 ≤ hX_star.1.isHermitian.eigenvalues₀ i} =
      #{i : Fin (Fintype.card V) | 0 ≤ hX.1.isHermitian.eigenvalues₀ i} := by
    rw [eigenvalues₀_congr rfl hX_star.1.isHermitian hX.1.isHermitian]
  rw [shiftInertiaScore_def, hdiag0, add_zero, heig, hX_eq] at hle
  exact hle

/-- Every graph satisfies $n_{\ge 0}(G) \le n^*_{\ge 0}(G)$. -/
theorem weightedInertiaBound_le_weightedInertiaStarBound (G : SimpleGraph V) :
    weightedInertiaBound G ≤ weightedInertiaStarBound G := by
  obtain ⟨X₁, hX₁_star, t, hscore_eq⟩ := exists_mem_weightedAdjStarMatSet_shiftInertiaScore_eq G
  have hX₁_symm : X₁.IsSymm := (mem_weightedAdjStarMatSet_iff.mp hX₁_star).1
  let X : Matrix V V ℝ := diagUpdate X₁ Finset.univ t
  have hX_symm : X.IsSymm := diagUpdate_isSymm hX₁_symm Finset.univ t
  have hX_star : X ∈ weightedAdjStarMatSet G :=
    diagUpdate_mem_weightedAdjStarMatSet hX₁_star Finset.univ t
  let X₀ : Matrix V V ℝ := X - t • (1 : Matrix V V ℝ)
  have hX₀_mem : X₀ ∈ G.weightedAdjSet := by
    refine SimpleGraph.mem_weightedAdjSet_iff.mpr ⟨?_, fun u ↦ ?_, fun u v huv hna ↦ ?_⟩
    · exact hX_symm.sub (Matrix.isSymm_one.smul t)
    · simp [X₀, X, diagUpdate_apply]
    · have hXuv : X u v = 0 := (mem_weightedAdjStarMatSet_iff.mp hX_star).2 u v huv hna
      simp [X₀, hXuv, Matrix.one_apply_ne huv]
  have hle_bound := weightedInertiaBound_le_card_nonneg hX₀_mem
  have hX₀_eq : X₀ = Polynomial.aeval X (Polynomial.X - Polynomial.C t) := by
    simp [X₀, Algebra.algebraMap_eq_smul_one]
  have hX₀_herm : X₀.IsHermitian := hX₀_mem.1.isHermitian
  have haeval_herm : (Polynomial.aeval X (Polynomial.X - Polynomial.C t)).IsHermitian :=
    hX_symm.isHermitian.aeval _
  have heig_cnt :
      #{i : Fin (Fintype.card V) | 0 ≤ hX₀_herm.eigenvalues₀ i} =
        #{i : Fin (Fintype.card V) | t ≤ hX_symm.isHermitian.eigenvalues₀ i} := by
    rw [eigenvalues₀_congr hX₀_eq hX₀_herm haeval_herm]
    rw [← haeval_herm.card_eigenvalues_eq_card_eigenvalues₀ (fun x : ℝ ↦ 0 ≤ x)]
    rw [← hX_symm.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (fun x : ℝ ↦ t ≤ x)]
    rw [hX_symm.isHermitian.card_eigenvalues_aeval_ge (Polynomial.X - Polynomial.C t) 0]
    congr 1
    ext u
    simp [sub_nonneg]
  have hdiag_zero : #{j : V | X j j < t} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjj : X j j = t := by simp [X, diagUpdate_apply]
    linarith [hj.2]
  have hscore_le : shiftInertiaScore hX_symm.isHermitian t ≤
      shiftInertiaScore hX₁_star.1.isHermitian t := by
    have h1 := shiftInertiaScore_diagUpdate_le X₁ hX₁_symm Finset.univ t
    rwa [shiftInertiaScore_congr rfl hX₁_symm.isHermitian hX₁_star.1.isHermitian t] at h1
  calc weightedInertiaBound G
      ≤ #{i : Fin (Fintype.card V) | 0 ≤ hX₀_herm.eigenvalues₀ i} := hle_bound
    _ = #{i : Fin (Fintype.card V) | t ≤ hX_symm.isHermitian.eigenvalues₀ i} +
          #{j : V | X j j < t} := by rw [heig_cnt, hdiag_zero, add_zero]
    _ = shiftInertiaScore hX_symm.isHermitian t := rfl
    _ ≤ shiftInertiaScore hX₁_star.1.isHermitian t := hscore_le
    _ = weightedInertiaStarBound G := hscore_eq

/-- For every finite simple graph $G$, the relaxed weighted inertia bound coincides with the
Calderbank--Frankl weighted inertia bound: $n^*_{\ge 0}(G) = n_{\ge 0}(G)$. -/
theorem weightedInertiaStarBound_eq_weightedInertiaBound (G : SimpleGraph V) :
    weightedInertiaStarBound G = weightedInertiaBound G :=
  le_antisymm (weightedInertiaStarBound_le_weightedInertiaBound G)
    (weightedInertiaBound_le_weightedInertiaStarBound G)

end DiagonalShiftEquivalence

/-! ### 3. Comparison of $n_{\ge 0}(G^k)$ and $\alpha_k(G)$ with $\mathcal{I}_k(G)$ -/

section InertiaBoundTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
private lemma aeval_adjMatrix_mem_weightedAdjStarMatSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.degree ≤ (k : WithBot ℕ)) :
    Polynomial.aeval (G.adjMatrix ℝ) p ∈ weightedAdjStarMatSet (G.graphPower k) := by
  refine mem_weightedAdjStarMatSet_iff.mpr ⟨?_, fun u v huv hna ↦ ?_⟩
  · exact Matrix.isHermitian_iff_isSymm.mp (G.isHermitian_adjMatrix_real.aeval p)
  · rw [SimpleGraph.graphPower_adj, not_and, not_le] at hna
    exact G.aeval_adjMatrix_apply_eq_zero_of_lt_edist
      (Polynomial.natDegree_le_of_degree_le hp) (hna huv)

omit [Nonempty V] in
private lemma neg_aeval_adjMatrix_mem_weightedAdjStarMatSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.degree ≤ (k : WithBot ℕ)) :
    -Polynomial.aeval (G.adjMatrix ℝ) p ∈ weightedAdjStarMatSet (G.graphPower k) := by
  rcases mem_weightedAdjStarMatSet_iff.mp (aeval_adjMatrix_mem_weightedAdjStarMatSet G hp) with
    ⟨hsym, hoff⟩
  refine mem_weightedAdjStarMatSet_iff.mpr ⟨hsym.neg, fun u v huv hna ↦ ?_⟩
  simp [hoff u v huv hna]

private lemma shiftInertiaScore_aeval_polyDiagMin (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (hpA : (Polynomial.aeval (G.adjMatrix ℝ) p).IsHermitian) :
    shiftInertiaScore hpA (polyDiagMin G p) =
      #{i : Fin (Fintype.card V) | polyDiagMin G p ≤ p.eval (G.adjEigenvalues i)} := by
  have hdiag0 : #{u : V | (Polynomial.aeval (G.adjMatrix ℝ) p) u u < polyDiagMin G p} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Finset.mem_filter] at hu
    exact hu.2.not_ge (polyDiagMin_le_aeval_adjMatrix_diag G p u)
  have heig :
      #{i : Fin (Fintype.card V) | polyDiagMin G p ≤ hpA.eigenvalues₀ i} =
        #{i : Fin (Fintype.card V) | polyDiagMin G p ≤ p.eval (G.adjEigenvalues i)} := by
    have hpA' : hpA = G.isHermitian_adjMatrix_real.aeval p := rfl
    rw [hpA', ← (G.isHermitian_adjMatrix_real.aeval p).card_eigenvalues_eq_card_eigenvalues₀
      (fun x : ℝ ↦ polyDiagMin G p ≤ x)]
    rw [G.isHermitian_adjMatrix_real.card_eigenvalues_aeval_ge p (polyDiagMin G p)]
    rw [G.adjEigenvalues_def]
    exact G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀
      (fun x : ℝ ↦ polyDiagMin G p ≤ p.eval x)
  rw [shiftInertiaScore_def, hdiag0, add_zero, heig]

private lemma shiftInertiaScore_neg_aeval_polyDiagMax (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) (hneg : (-Polynomial.aeval (G.adjMatrix ℝ) p).IsHermitian) :
    shiftInertiaScore hneg (-polyDiagMax G p) =
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ polyDiagMax G p} := by
  have hdiag0 :
      #{u : V | (-Polynomial.aeval (G.adjMatrix ℝ) p) u u < -polyDiagMax G p} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Finset.mem_filter, Matrix.neg_apply] at hu
    have hle := aeval_adjMatrix_diag_le_polyDiagMax G p u
    linarith [hu.2]
  have hneg_eq : -Polynomial.aeval (G.adjMatrix ℝ) p = Polynomial.aeval (G.adjMatrix ℝ) (-p) := by
    rw [map_neg]
  have hneg' := G.isHermitian_adjMatrix_real.aeval (-p)
  have heig :
      #{i : Fin (Fintype.card V) | -polyDiagMax G p ≤ hneg.eigenvalues₀ i} =
        #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ polyDiagMax G p} := by
    rw [eigenvalues₀_congr hneg_eq hneg hneg']
    rw [← hneg'.card_eigenvalues_eq_card_eigenvalues₀ (fun x : ℝ ↦ -polyDiagMax G p ≤ x)]
    rw [G.isHermitian_adjMatrix_real.card_eigenvalues_aeval_ge (-p) (-polyDiagMax G p)]
    have hfilt :
        Finset.univ.filter (fun u : V ↦
            -polyDiagMax G p ≤ (-p).eval (G.isHermitian_adjMatrix_real.eigenvalues u)) =
          Finset.univ.filter (fun u : V ↦
            p.eval (G.isHermitian_adjMatrix_real.eigenvalues u) ≤ polyDiagMax G p) := by
      ext u
      simp [Polynomial.eval_neg, neg_le_neg_iff]
    rw [hfilt, G.adjEigenvalues_def]
    exact G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀
      (fun x : ℝ ↦ p.eval x ≤ polyDiagMax G p)
  rw [shiftInertiaScore_def, hdiag0, add_zero, heig]

/-- For every graph $G$, every $k \in \mathbb{N}$, and every polynomial $p \in \mathbb{R}_k[x]$,
it holds that $n^*_{\ge 0}(G^k) \le \mathcal{I}^p_k(G)$. -/
theorem weightedInertiaStarBound_graphPower_le_polyInertiaBound (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]} (hp : p.degree ≤ (k : WithBot ℕ)) :
    weightedInertiaStarBound (G.graphPower k) ≤ polyInertiaBound G p := by
  have hpos := aeval_adjMatrix_mem_weightedAdjStarMatSet G hp
  have hneg := neg_aeval_adjMatrix_mem_weightedAdjStarMatSet G hp
  have h1 := (weightedInertiaStarBound_le_shiftInertiaScore hpos (polyDiagMin G p)).trans_eq
    (shiftInertiaScore_aeval_polyDiagMin G p hpos.1.isHermitian)
  have h2 := (weightedInertiaStarBound_le_shiftInertiaScore hneg (-polyDiagMax G p)).trans_eq
    (shiftInertiaScore_neg_aeval_polyDiagMax G p hneg.1.isHermitian)
  rw [polyInertiaBound_def]
  exact le_min h1 h2

/-- For every nonempty finite simple graph $G$ and every $k \in \mathbb{N}$ (in particular
$k \ge 1$), it holds that $n_{\ge 0}(G^k) \le \mathcal{I}_k(G)$. -/
theorem weightedInertiaBound_graphPower_le_acfInertiaBound (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    weightedInertiaBound (G.graphPower k) ≤ acfInertiaBound G k := by
  obtain ⟨p, hp_deg, hp_eq⟩ := exists_poly_degree_le_polyInertiaBound_eq G k
  rw [← weightedInertiaStarBound_eq_weightedInertiaBound, ← hp_eq]
  exact weightedInertiaStarBound_graphPower_le_polyInertiaBound G hp_deg

/-- For every nonempty finite simple graph $G$ and every $k \in \mathbb{N}$ (in particular
$k \ge 1$), it holds that $\alpha_k(G) \le \mathcal{I}_k(G)$. -/
theorem distIndepNum_le_acfInertiaBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.distIndepNum k ≤ acfInertiaBound G k := by
  rw [G.distIndepNum_def]
  exact (indepNum_le_weightedInertiaBound (G.graphPower k)).trans
    (weightedInertiaBound_graphPower_le_acfInertiaBound G k)

end InertiaBoundTheorems

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma adjEigenvalues_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 0 = 2 := by
  have hchar : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
    have hdet : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charmatrix =
        Matrix.of fun a b : Fin 3 ↦ if a = b then Polynomial.X else (-1 : ℝ[X]) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hab]
    rw [Matrix.charpoly, hdet, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) = 1 ↔ False by decide, show (1 : Fin 3) = 0 ↔ False by decide,
      show (0 : Fin 3) = 2 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide,
      show (1 : Fin 3) = 2 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide]
    simp only [map_ofNat, map_neg, map_one]
    ring
  have hroots : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.roots = {2, -1, -1} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1)))),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have h2 : (2 : ℝ) ∈ Multiset.map (⊤ : SimpleGraph (Fin 3)).adjEigenvalues Finset.univ.val := by
    rw [← (⊤ : SimpleGraph (Fin 3)).roots_charpoly_adjMatrix_real, hroots]
    simp
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h2
  have h0_ge : 2 ≤ (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 0 := by
    rw [← hi]
    exact (⊤ : SimpleGraph (Fin 3)).adjEigenvalues_antitone (Fin.zero_le i)
  have h0_root : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly.eval
      ((⊤ : SimpleGraph (Fin 3)).adjEigenvalues 0) = 0 :=
    (⊤ : SimpleGraph (Fin 3)).eval_charpoly_adjMatrix_adjEigenvalues 0
  rw [hchar, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at h0_root
  rcases mul_eq_zero.mp h0_root with h | h
  · linarith
  · have h' := eq_zero_of_pow_eq_zero h
    linarith

private lemma adjEigenvalues_top_fin_three_one_two :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 1 = -1 ∧
      (⊤ : SimpleGraph (Fin 3)).adjEigenvalues 2 = -1 := by
  let f : Fin 3 → ℝ := fun i ↦
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues (Fin.cast (Fintype.card_fin 3).symm i)
  have hf0 : f 0 = 2 := adjEigenvalues_top_fin_three_zero
  have hsum : ∑ i : Fin 3, f i = 0 := by
    let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
    change ∑ i : Fin 3, (⊤ : SimpleGraph (Fin 3)).adjEigenvalues (e i) = 0
    rw [Equiv.sum_comp e (⊤ : SimpleGraph (Fin 3)).adjEigenvalues]
    exact (⊤ : SimpleGraph (Fin 3)).sum_adjEigenvalues_eq_zero
  have hprod : ∏ i : Fin 3, f i = 2 := by
    let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
    change ∏ i : Fin 3, (⊤ : SimpleGraph (Fin 3)).adjEigenvalues (e i) = 2
    rw [Equiv.prod_comp e (⊤ : SimpleGraph (Fin 3)).adjEigenvalues,
      ← (⊤ : SimpleGraph (Fin 3)).det_adjMatrix_real_eq_prod_adjEigenvalues,
      Matrix.det_fin_three]
    simp [SimpleGraph.adjMatrix_apply]
    norm_num
  rw [Fin.sum_univ_three, hf0] at hsum
  rw [Fin.prod_univ_three, hf0] at hprod
  have hsq : (f 1 - f 2) ^ 2 = 0 := by nlinarith
  have heq : f 1 = f 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hf1 : f 1 = -1 := by linarith
  have hf2 : f 2 = -1 := by linarith
  exact ⟨hf1, hf2⟩

/-- On $K_3$ with $k = 1$, $\alpha_1(K_3) = n_{\ge 0}(K_3) = n^*_{\ge 0}(K_3) =
\mathcal{I}_1(K_3) = 1$, witnessing sharpness of the inertia inequalities. -/
theorem weightedInertiaBound_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).distIndepNum 1 =
      weightedInertiaBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) ∧
      weightedInertiaBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) =
        weightedInertiaStarBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) ∧
      weightedInertiaStarBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) =
        acfInertiaBound (⊤ : SimpleGraph (Fin 3)) 1 ∧
      acfInertiaBound (⊤ : SimpleGraph (Fin 3)) 1 = 1 := by
  have halpha : (⊤ : SimpleGraph (Fin 3)).distIndepNum 1 = 1 :=
    SimpleGraph.distIndepNum_top (by decide)
  have hcf : 1 ≤ weightedInertiaBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) := by
    have h1 := indepNum_le_weightedInertiaBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1)
    rw [← SimpleGraph.distIndepNum_def, halpha] at h1
    exact h1
  have hle_inertia := weightedInertiaBound_graphPower_le_acfInertiaBound (⊤ : SimpleGraph (Fin 3)) 1
  have hacf_le : acfInertiaBound (⊤ : SimpleGraph (Fin 3)) 1 ≤ 1 := by
    refine (acfInertiaBound_le_polyInertiaBound (⊤ : SimpleGraph (Fin 3))
      (p := Polynomial.X) (by simp)).trans ?_
    have hmin : polyDiagMin (⊤ : SimpleGraph (Fin 3)) (Polynomial.X : ℝ[X]) = 0 := by
      refine le_antisymm ?_ ?_
      · exact (polyDiagMin_le_aeval_adjMatrix_diag _ _ 0).trans_eq (by simp)
      · rw [le_polyDiagMin_iff]
        intro u; simp
    have hcard :
        #{i : Fin (Fintype.card (Fin 3)) | polyDiagMin (⊤ : SimpleGraph (Fin 3)) Polynomial.X ≤
            (Polynomial.X : ℝ[X]).eval ((⊤ : SimpleGraph (Fin 3)).adjEigenvalues i)} = 1 := by
      rw [hmin]
      have hfilt :
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
              0 ≤ (Polynomial.X : ℝ[X]).eval ((⊤ : SimpleGraph (Fin 3)).adjEigenvalues i)) =
            {0} := by
        ext i
        fin_cases i
        · simp [adjEigenvalues_top_fin_three_zero]
        · have h1 : (⟨1, by norm_num⟩ : Fin (Fintype.card (Fin 3))) = 1 := rfl
          simp [h1, adjEigenvalues_top_fin_three_one_two.1]
        · have h2 : (⟨2, by norm_num⟩ : Fin (Fintype.card (Fin 3))) = 2 := rfl
          simp [h2, adjEigenvalues_top_fin_three_one_two.2]
      rw [hfilt, Finset.card_singleton]
    rw [polyInertiaBound_def]
    exact (min_le_left _ _).trans_eq hcard
  have hwb_eq : weightedInertiaBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) = 1 := by omega
  have hwstar_eq : weightedInertiaStarBound ((⊤ : SimpleGraph (Fin 3)).graphPower 1) = 1 := by
    rw [weightedInertiaStarBound_eq_weightedInertiaBound, hwb_eq]
  have hacf_eq : acfInertiaBound (⊤ : SimpleGraph (Fin 3)) 1 = 1 := by omega
  refine ⟨?_, ?_, ?_, hacf_eq⟩ <;> omega

/-- On the $4$-path $P_4$ with $k = 2$, $\alpha_2(P_4) = n_{\ge 0}(P_4^2) = n^*_{\ge 0}(P_4^2) =
\mathcal{I}_2(P_4) = 2$, witnessing non-vacuity and sharpness on a non-regular graph with
$k \ge 2$. -/
theorem distIndepNum_eq_acfInertiaBound_pathGraph_four_two :
    (SimpleGraph.pathGraph 4).distIndepNum 2 =
      weightedInertiaBound ((SimpleGraph.pathGraph 4).graphPower 2) ∧
      weightedInertiaBound ((SimpleGraph.pathGraph 4).graphPower 2) =
        weightedInertiaStarBound ((SimpleGraph.pathGraph 4).graphPower 2) ∧
      weightedInertiaStarBound ((SimpleGraph.pathGraph 4).graphPower 2) =
        acfInertiaBound (SimpleGraph.pathGraph 4) 2 ∧
      acfInertiaBound (SimpleGraph.pathGraph 4) 2 = 2 := by
  let G := SimpleGraph.pathGraph 4
  have halpha : (SimpleGraph.pathGraph 4).distIndepNum 2 = 2 :=
    SimpleGraph.distIndepNum_pathGraph_four_two
  have hcf : 2 ≤ weightedInertiaBound ((SimpleGraph.pathGraph 4).graphPower 2) := by
    have h1 := indepNum_le_weightedInertiaBound ((SimpleGraph.pathGraph 4).graphPower 2)
    rw [← SimpleGraph.distIndepNum_def, halpha] at h1
    exact h1
  have hle_inertia := weightedInertiaBound_graphPower_le_acfInertiaBound (SimpleGraph.pathGraph 4) 2
  have hacf_le : acfInertiaBound (SimpleGraph.pathGraph 4) 2 ≤ 2 := by
    let p : ℝ[X] := Polynomial.X ^ 2
    refine (acfInertiaBound_le_polyInertiaBound G (p := p) (by simp [p])).trans ?_
    have hdiag_val : ∀ u : Fin 4,
        (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
          if u = 0 ∨ u = 3 then (1 : ℝ) else 2 := by
      intro u
      have hadj : ∀ a b : Fin 4, G.adjMatrix ℝ a b =
          if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0 := by
        intro a b
        rw [SimpleGraph.adjMatrix_apply]
        have hiff : G.Adj a b ↔ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
          fin_cases a <;> fin_cases b <;> decide
        simp [hiff]
      have hsq : (Polynomial.aeval (G.adjMatrix ℝ) p) u u =
          ∑ x : Fin 4, G.adjMatrix ℝ u x * G.adjMatrix ℝ x u := by
        simp [p, sq, Matrix.mul_apply]
      rw [hsq, Fin.sum_univ_four]
      simp only [hadj]
      fin_cases u <;> norm_num
    have hmin : polyDiagMin G p = 1 := by
      refine le_antisymm ?_ ?_
      · refine (polyDiagMin_le_aeval_adjMatrix_diag G p 0).trans_eq ?_
        simp [hdiag_val 0]
      · rw [le_polyDiagMin_iff]
        intro u
        rw [hdiag_val u]
        split_ifs <;> norm_num
    have hchar : (G.adjMatrix ℝ).charpoly =
        Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
      have hS2 : Polynomial.Chebyshev.S ℝ 2 = Polynomial.X ^ 2 - 1 := by
        rw [show (2 : ℤ) = 0 + 2 from rfl, Polynomial.Chebyshev.S_add_two,
          show (0 : ℤ) + 1 = 1 from rfl, Polynomial.Chebyshev.S_one,
          Polynomial.Chebyshev.S_zero]
        ring
      have hS3 : Polynomial.Chebyshev.S ℝ 3 = Polynomial.X ^ 3 - 2 * Polynomial.X := by
        rw [show (3 : ℤ) = 1 + 2 from rfl, Polynomial.Chebyshev.S_add_two,
          show (1 : ℤ) + 1 = 2 from rfl, hS2, Polynomial.Chebyshev.S_one]
        ring
      have hS4 : Polynomial.Chebyshev.S ℝ 4 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
        rw [show (4 : ℤ) = 2 + 2 from rfl, Polynomial.Chebyshev.S_add_two,
          show (2 : ℤ) + 1 = 3 from rfl, hS3, hS2]
        ring
      rw [SimpleGraph.charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ 4]
      exact hS4
    have hroot : ∀ i : Fin (Fintype.card (Fin 4)),
        (G.adjEigenvalues i) ^ 4 - 3 * (G.adjEigenvalues i) ^ 2 + 1 = 0 := by
      intro i
      have h := G.eval_charpoly_adjMatrix_adjEigenvalues i
      rw [hchar] at h
      simpa using h
    have hsplit : ∀ i : Fin (Fintype.card (Fin 4)),
        (G.adjEigenvalues i) ^ 2 < 1 ∨ 2 < (G.adjEigenvalues i) ^ 2 := by
      intro i
      have hi := hroot i
      have hprod : ((G.adjEigenvalues i) ^ 2 - 1) * ((G.adjEigenvalues i) ^ 2 - 2) = 1 := by
        linarith
      by_contra! hbetween
      nlinarith [hbetween.1, hbetween.2]
    have hlt3 : ∀ i : Fin (Fintype.card (Fin 4)), (G.adjEigenvalues i) ^ 2 < 3 := by
      intro i
      have hi := hroot i
      by_contra! hge3
      nlinarith [sq_nonneg (G.adjEigenvalues i)]
    have hsum_sq : ∑ i : Fin (Fintype.card (Fin 4)), (G.adjEigenvalues i) ^ 2 = 6 := by
      have htr1 : (Polynomial.aeval (G.adjMatrix ℝ) p).trace = 6 := by
        rw [Matrix.trace, Fin.sum_univ_four]
        simp only [Matrix.diag_apply, hdiag_val]
        norm_num
      have htr2 : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
          ∑ i : Fin (Fintype.card (Fin 4)), (G.adjEigenvalues i) ^ 2 := by
        have hA := G.isHermitian_adjMatrix_real
        have htrp : (Polynomial.aeval (G.adjMatrix ℝ) p).trace =
            ∑ u : Fin 4, p.eval (hA.eigenvalues u) := by
          rw [Matrix.IsHermitian.aeval_eq_conj_diagonal hA p,
            Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          have hunit : (hA.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)ᴴ *
              (hA.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using
              Unitary.coe_star_mul_self hA.eigenvectorUnitary
          rw [hunit, Matrix.one_mul]
          simp [Matrix.trace, Matrix.diag_apply]
        simp only [p, Polynomial.eval_pow, Polynomial.eval_X] at htrp
        rw [htrp, G.adjEigenvalues_def]
        let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
          Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
        refine (Fintype.sum_equiv e (fun j ↦ (hA.eigenvalues₀ j) ^ 2)
          (fun u ↦ (hA.eigenvalues u) ^ 2) fun j ↦ ?_).symm
        simp only [Matrix.IsHermitian.eigenvalues]
        dsimp only [e]
        rw [Equiv.symm_apply_apply]
      exact htr2.symm.trans htr1
    let hiSet : Finset (Fin (Fintype.card (Fin 4))) :=
      Finset.univ.filter fun i ↦ 2 < (G.adjEigenvalues i) ^ 2
    let loSet : Finset (Fin (Fintype.card (Fin 4))) :=
      Finset.univ.filter fun i ↦ (G.adjEigenvalues i) ^ 2 < 1
    have hdisj : Disjoint hiSet loSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith
    have hunion : hiSet ∪ loSet = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hsplit i with h | h
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hcard_sum : hiSet.card + loSet.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      simp
    have hcard_le2 : hiSet.card ≤ 2 := by
      by_contra! hge3
      have hhi_pos : hiSet.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hhi_pos
      have hlow : 2 * (hiSet.card : ℝ) < ∑ i ∈ hiSet, (G.adjEigenvalues i) ^ 2 := by
        have hlt_sum : ∑ _i ∈ hiSet, (2 : ℝ) < ∑ i ∈ hiSet, (G.adjEigenvalues i) ^ 2 :=
          Finset.sum_lt_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2.le)
            ⟨i₀, hi₀, (Finset.mem_filter.mp hi₀).2⟩
        simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hlt_sum
      have hlo_nn : 0 ≤ ∑ i ∈ loSet, (G.adjEigenvalues i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have htot : ∑ i : Fin (Fintype.card (Fin 4)), (G.adjEigenvalues i) ^ 2 =
          ∑ i ∈ hiSet, (G.adjEigenvalues i) ^ 2 + ∑ i ∈ loSet, (G.adjEigenvalues i) ^ 2 := by
        rw [← Finset.sum_union hdisj, hunion]
      have hcardR : (3 : ℝ) ≤ (hiSet.card : ℝ) := by exact_mod_cast hge3
      linarith
    have hcard_ge2 : 2 ≤ hiSet.card := by
      by_contra! hle1
      have hhi_up : ∑ i ∈ hiSet, (G.adjEigenvalues i) ^ 2 ≤ 3 * (hiSet.card : ℝ) := by
        have h1 : ∑ i ∈ hiSet, (G.adjEigenvalues i) ^ 2 ≤ ∑ _i ∈ hiSet, (3 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hlt3 i).le
        simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h1
      have hlo_pos : loSet.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := hlo_pos
      have hlo_up : ∑ i ∈ loSet, (G.adjEigenvalues i) ^ 2 < (loSet.card : ℝ) := by
        have h1 : ∑ i ∈ loSet, (G.adjEigenvalues i) ^ 2 < ∑ _i ∈ loSet, (1 : ℝ) :=
          Finset.sum_lt_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2.le)
            ⟨j₀, hj₀, (Finset.mem_filter.mp hj₀).2⟩
        simpa [Finset.sum_const, nsmul_eq_mul] using h1
      have htot : ∑ i : Fin (Fintype.card (Fin 4)), (G.adjEigenvalues i) ^ 2 =
          ∑ i ∈ hiSet, (G.adjEigenvalues i) ^ 2 + ∑ i ∈ loSet, (G.adjEigenvalues i) ^ 2 := by
        rw [← Finset.sum_union hdisj, hunion]
      have hcard_eq : (hiSet.card : ℝ) + (loSet.card : ℝ) = 4 := by exact_mod_cast hcard_sum
      have hcardR : (hiSet.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hle1
      linarith
    have hi_card_eq : hiSet.card = 2 := le_antisymm hcard_le2 hcard_ge2
    have hge_filt :
        (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
            polyDiagMin G p ≤ p.eval (G.adjEigenvalues i)) = hiSet := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hmin, p, Polynomial.eval_pow, Polynomial.eval_X]
      constructor
      · intro hge
        rcases hsplit i with hlt1 | hgt2
        · linarith
        · exact hgt2
      · intro hgt2
        linarith
    rw [polyInertiaBound_def]
    refine (min_le_left _ _).trans_eq ?_
    rw [hge_filt, hi_card_eq]
  have hwb_eq : weightedInertiaBound ((SimpleGraph.pathGraph 4).graphPower 2) = 2 := by omega
  have hwstar_eq : weightedInertiaStarBound ((SimpleGraph.pathGraph 4).graphPower 2) = 2 := by
    rw [weightedInertiaStarBound_eq_weightedInertiaBound, hwb_eq]
  have hacf_eq : acfInertiaBound (SimpleGraph.pathGraph 4) 2 = 2 := by omega
  refine ⟨?_, ?_, ?_, hacf_eq⟩ <;> omega

end Witnesses

end Papers.arxiv_2606_01761
