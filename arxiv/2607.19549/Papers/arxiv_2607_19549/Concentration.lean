module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.DegreeConcentration
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.Concentration.MatrixBernstein.Classic

/-!
# Spectral-Norm Concentration Around the Expected Adjacency Matrix (Lemma 3.2)

This module formalizes Lemma 3.2 of *The Generalized Friendship
Paradox for Eigenvectors* (`arXiv:2607.19549v1`, Section 3) on canonical `SimpleGraph`,
`TauCeti.DenseGraphLimits.Graphon`, `Matrix`, `Measure.compProd`, and `Matrix.Norms.L2Operator`
carriers:

- `meanAdjMatrix`: expected (or conditionally expected) adjacency matrix `P_n` with zero diagonal
  and `(P_n)_{ij} = p({i, j})` for `i ≠ j`.
- `norm_adjMatrix_sub_meanAdjMatrix_tail`: non-asymptotic matrix Bernstein spectral-norm tail
  bound $\mathbb{P}(\|A_n - P_n\| \ge t) \le 2n \exp(-(t^2 / 2) / (d_{\max} + t / 3))$ via
  `Matrix.matrix_bernstein_norm` on symmetric rank-2 edge-perturbation matrices.
- `concentrationAroundMean_modelA` and `concentrationAroundMean_modelB`:
  $\|A_n - P_n\| / n \to 0$ in probability in Model A and
  $\|A_n - P_n\| / (n\varepsilon_n) \to 0$ in probability in Model B (`IsSparseSequence ε ξ` with
  `4 < ξ`).

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Section 3:
  - Lemma 3.2: `meanAdjMatrix`,
    `norm_adjMatrix_sub_meanAdjMatrix_tail`, `concentrationAroundMean_modelA`,
    `concentrationAroundMean_modelB`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology
  unitInterval

namespace Papers.arxiv_2607_19549

open TauCeti.DenseGraphLimits

/-! ### Lemma 3.2: Spectral-Norm Concentration Around the Expected Adjacency Matrix -/

section SpectralNormConcentration

/-- Expected (or conditionally expected) adjacency matrix `P_n` with zero diagonal and
`(P_n)_{ij} = p({i, j})` for `i ≠ j`. -/
@[expose] def meanAdjMatrix {n : ℕ} (p : NonDiagPair n → I) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if hij : i = j then 0 else (p (pairOfNe hij) : ℝ)

theorem meanAdjMatrix_def {n : ℕ} (p : NonDiagPair n → I) (i j : Fin n) :
    meanAdjMatrix p i j = if hij : i = j then 0 else (p (pairOfNe hij) : ℝ) :=
  rfl

@[simp]
theorem meanAdjMatrix_apply_self {n : ℕ} (p : NonDiagPair n → I) (i : Fin n) :
    meanAdjMatrix p i i = 0 := by
  simp [meanAdjMatrix_def]

@[simp]
theorem meanAdjMatrix_apply_ne {n : ℕ} (p : NonDiagPair n → I) {i j : Fin n} (hij : i ≠ j) :
    meanAdjMatrix p i j = (p (pairOfNe hij) : ℝ) := by
  simp [meanAdjMatrix_def, hij]

private def edgeBasisMatrix {n : ℕ} (e : NonDiagPair n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single e.1.out.1 e.1.out.2 1 + Matrix.single e.1.out.2 e.1.out.1 1

private lemma edgeBasisMatrix_mk {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    edgeBasisMatrix (pairOfNe huv) = Matrix.single u v 1 + Matrix.single v u 1 := by
  dsimp only [edgeBasisMatrix]
  have hout : s((pairOfNe huv).1.out.1, (pairOfNe huv).1.out.2) = s(u, v) :=
    Quot.out_eq (pairOfNe huv).1
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

private lemma isSymm_edgeBasisMatrix {n : ℕ} (e : NonDiagPair n) :
    (edgeBasisMatrix e).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, edgeBasisMatrix, Matrix.add_apply, Matrix.single_apply]
  by_cases h1 : i = e.1.out.1 <;> by_cases h2 : j = e.1.out.2 <;>
    by_cases h3 : i = e.1.out.2 <;> by_cases h4 : j = e.1.out.1 <;>
    simp [h1, h2, h3, h4, eq_comm, add_comm]

private lemma edgeBasisMatrix_sq {n : ℕ} (e : NonDiagPair n) :
    (edgeBasisMatrix e) ^ 2 =
      Matrix.diagonal (fun k : Fin n ↦ if k = e.1.out.1 ∨ k = e.1.out.2 then (1 : ℝ) else 0) := by
  have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
  have hout_ne : e.1.out.1 ≠ e.1.out.2 :=
    Sym2.mk_isDiag_iff.not.mp (by rw [hout]; exact e.2)
  ext a b
  simp only [sq, Matrix.mul_apply, edgeBasisMatrix, Matrix.add_apply, Matrix.single_apply,
    Matrix.diagonal_apply]
  by_cases ha1 : a = e.1.out.1
  · subst ha1
    rw [Finset.sum_eq_single e.1.out.2]
    · by_cases hb1 : b = e.1.out.1 <;> simp [hb1, hout_ne, Ne.symm hout_ne, eq_comm]
    · intro k _ hk
      simp [hk.symm, Ne.symm hout_ne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · by_cases ha2 : a = e.1.out.2
    · subst ha2
      rw [Finset.sum_eq_single e.1.out.1]
      · by_cases hb2 : b = e.1.out.2 <;> simp [hb2, hout_ne, Ne.symm hout_ne, eq_comm]
      · intro k _ hk
        simp [hk.symm, hout_ne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp [ha1, ha2, eq_comm]

private lemma norm_edgeBasisMatrix_le_one {n : ℕ} (e : NonDiagPair n) :
    ‖edgeBasisMatrix e‖ ≤ 1 := by
  have hsymm : (edgeBasisMatrix e).IsSymm := isSymm_edgeBasisMatrix e
  have hsq_norm : ‖edgeBasisMatrix e‖ * ‖edgeBasisMatrix e‖ ≤ 1 := by
    have hconj : (edgeBasisMatrix e)ᴴ * edgeBasisMatrix e = (edgeBasisMatrix e) ^ 2 := by
      rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq]
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hconj, edgeBasisMatrix_sq,
      Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    split_ifs <;> norm_num
  nlinarith [norm_nonneg (edgeBasisMatrix e)]

private lemma adjMatrix_sub_meanAdjMatrix_eq_sum {n : ℕ} (p : NonDiagPair n → I)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.adjMatrix ℝ - meanAdjMatrix p =
      ∑ e : NonDiagPair n, (edgeIndicator e G - (p e : ℝ)) • edgeBasisMatrix e := by
  classical
  ext i j
  simp only [Matrix.sub_apply, SimpleGraph.adjMatrix_apply, meanAdjMatrix_def, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [G.loopless.irrefl, ↓reduceIte, sub_zero, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    have hout_ne : e.1.out.1 ≠ e.1.out.2 :=
      Sym2.mk_isDiag_iff.not.mp (by rw [hout]; exact e.2)
    have h0 : edgeBasisMatrix e i i = 0 := by
      have h1 : ¬(e.1.out.1 = i ∧ e.1.out.2 = i) := fun h ↦ hout_ne (h.1.trans h.2.symm)
      have h2 : ¬(e.1.out.2 = i ∧ e.1.out.1 = i) := fun h ↦ hout_ne (h.2.trans h.1.symm)
      simp only [edgeBasisMatrix, Matrix.add_apply, Matrix.single_apply, h1, h2, ↓reduceIte,
        add_zero]
    rw [h0, mul_zero]
  · simp only [hij, ↓reduceDIte]
    rw [Finset.sum_eq_single (pairOfNe hij)]
    · rw [edgeBasisMatrix_mk hij, edgeIndicator_pairOfNe_eq_ite hij]
      simp [hij, Ne.symm hij]
    · intro e _ he
      have h0 : edgeBasisMatrix e i j = 0 := by
        have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
        have hnot :
            ¬((e.1.out.1 = i ∧ e.1.out.2 = j) ∨ (e.1.out.1 = j ∧ e.1.out.2 = i)) := by
          intro hpair
          apply he
          apply Subtype.ext
          rw [← hout, pairOfNe_val, Sym2.eq_iff]
          exact hpair
        simp only [edgeBasisMatrix, Matrix.add_apply, Matrix.single_apply]
        have h1 : ¬(e.1.out.1 = i ∧ e.1.out.2 = j) := fun h ↦ hnot (Or.inl h)
        have h2 : ¬(e.1.out.2 = i ∧ e.1.out.1 = j) := fun ⟨hji, hij⟩ ↦ hnot (Or.inr ⟨hij, hji⟩)
        simp only [h1, h2, ↓reduceIte, add_zero]
      rw [h0, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma sum_prob_smul_edgeBasisMatrix_sq_le {n : ℕ} (p : NonDiagPair n → I)
    {d_max : ℝ}
    (hrow : ∀ i : Fin n,
      (∑ j : Fin n, if hij : i = j then (0 : ℝ) else (p (pairOfNe hij) : ℝ)) ≤ d_max) :
    (∑ e : NonDiagPair n, (p e : ℝ) • (edgeBasisMatrix e) ^ 2) ≤
      d_max • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff]
  have hdiag_eq : d_max • (1 : Matrix (Fin n) (Fin n) ℝ) -
      ∑ e : NonDiagPair n, (p e : ℝ) • (edgeBasisMatrix e) ^ 2 =
      Matrix.diagonal (fun i : Fin n ↦
        d_max - ∑ j : Fin n, if hij : i = j then (0 : ℝ) else (p (pairOfNe hij) : ℝ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.sum_apply, edgeBasisMatrix_sq, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, sub_right_inj]
      have hsplit : ∀ e : NonDiagPair n,
          (p e : ℝ) * (if i = e.1.out.1 ∨ i = e.1.out.2 then (1 : ℝ) else 0) =
            (∑ j : Fin n, if hij : i = j then (0 : ℝ) else
              if e = pairOfNe hij then (p (pairOfNe hij) : ℝ) else 0) := by
        intro e
        have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
        have hout_ne : e.1.out.1 ≠ e.1.out.2 :=
          Sym2.mk_isDiag_iff.not.mp (by rw [hout]; exact e.2)
        by_cases h1 : i = e.1.out.1
        · subst h1
          simp only [true_or, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single e.1.out.2]
          · have he_eq : pairOfNe hout_ne = e := by
              apply Subtype.ext
              rw [pairOfNe_val, hout]
            simp only [hout_ne, ↓reduceDIte, he_eq, ↓reduceIte]
          · intro j _ hj
            by_cases hij : e.1.out.1 = j
            · simp [hij]
            · simp only [hij, ↓reduceDIte, ite_eq_right_iff]
              intro he_eq
              have hsym : s(e.1.out.1, e.1.out.2) = s(e.1.out.1, j) :=
                hout.trans ((congrArg Subtype.val he_eq).trans (pairOfNe_val _))
              rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨_, h_eq2⟩
              · exact absurd rfl hj
              · exact absurd h_eq2.symm hout_ne
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · by_cases h2 : i = e.1.out.2
          · subst h2
            simp only [or_true, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single e.1.out.1]
            · have he_eq : pairOfNe hout_ne.symm = e := by
                apply Subtype.ext
                rw [pairOfNe_val, Sym2.eq_swap, hout]
              simp only [hout_ne.symm, ↓reduceDIte, he_eq, ↓reduceIte]
            · intro j _ hj
              by_cases hij : e.1.out.2 = j
              · simp [hij]
              · simp only [hij, ↓reduceDIte, ite_eq_right_iff]
                intro he_eq
                have hsym : s(e.1.out.1, e.1.out.2) = s(e.1.out.2, j) :=
                  hout.trans ((congrArg Subtype.val he_eq).trans (pairOfNe_val _))
                rcases Sym2.eq_iff.mp hsym with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
                · exact absurd h_eq hout_ne
                · exact absurd h_eq.symm hj
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · simp only [h1, h2, or_self, ↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceDIte, ite_eq_right_iff]
              intro he_eq
              have hsym : s(e.1.out.1, e.1.out.2) = s(i, j) :=
                hout.trans ((congrArg Subtype.val he_eq).trans (pairOfNe_val _))
              rcases Sym2.eq_iff.mp hsym with ⟨h_eq, _⟩ | ⟨_, h_eq⟩
              · exact absurd h_eq.symm h1
              · exact absurd h_eq.symm h2
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    · simp [hij]
  rw [hdiag_eq]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hrow i)

/-- **Lemma 3.2, general tail bound**: Under
`inhomogeneousGraphMeasure p` with maximum expected degree `d_max`,
$\mathbb{P}(\|A_n - P_n\| \ge t) \le 2n \exp(-(t^2 / 2) / (d_{\max} + t / 3))$ for all $t \ge 0$. -/
theorem norm_adjMatrix_sub_meanAdjMatrix_tail {n : ℕ} [NeZero n] (p : NonDiagPair n → I)
    {d_max t : ℝ} (hd : 0 ≤ d_max) (ht : 0 ≤ t)
    (hrow : ∀ i : Fin n,
      (∑ j : Fin n,
        if hij : i = j then (0 : ℝ) else
          (p (pairOfNe hij) : ℝ)) ≤ d_max) :
    (inhomogeneousGraphMeasure p).real
      {G : SimpleGraph (Fin n) | by
        classical
        exact t ≤ ‖G.adjMatrix ℝ - meanAdjMatrix p‖} ≤
      2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (d_max + t / 3)) := by
  classical
  set μ := inhomogeneousGraphMeasure p
  let Z : NonDiagPair n → SimpleGraph (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun e G ↦ (edgeIndicator e G - (p e : ℝ)) • edgeBasisMatrix e
  have hZ_ind : iIndepFun Z μ :=
    (iIndepFun_edge_inhomogeneousGraphMeasure p).comp
      (fun e r ↦ (r - (p e : ℝ)) • edgeBasisMatrix e)
      (fun e ↦ ((continuous_id.sub continuous_const).smul continuous_const).measurable)
  have hZ_meas : ∀ e : NonDiagPair n, AEMeasurable (Z e) μ := fun e ↦
    (((measurable_edgeIndicator e).sub measurable_const).smul measurable_const).aemeasurable
  have hZ_symm : ∀ e ∈ (Finset.univ : Finset (NonDiagPair n)), ∀ᵐ G ∂μ, (Z e G).IsSymm :=
    fun e _ ↦ ae_of_all _ fun G ↦ (isSymm_edgeBasisMatrix e).smul _
  have hZ_mean : ∀ e ∈ (Finset.univ : Finset (NonDiagPair n)), ∫ G, Z e G ∂μ = 0 := by
    intro e _
    dsimp only [Z]
    rw [integral_smul_const]
    have hint_e : Integrable (edgeIndicator e) μ :=
      Integrable.of_bound (measurable_edgeIndicator e).aestronglyMeasurable 1
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (edgeIndicator_nonneg e G)]
          exact edgeIndicator_le_one e G)
    rw [integral_sub hint_e (integrable_const _), integral_edgeIndicator, integral_const,
      probReal_univ, one_smul, sub_self, zero_smul]
  have hZ_bdd : ∀ e ∈ (Finset.univ : Finset (NonDiagPair n)), ∀ᵐ G ∂μ, ‖Z e G‖ ≤ (1 : ℝ) := by
    intro e _
    refine ae_of_all _ fun G ↦ ?_
    dsimp only [Z]
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |edgeIndicator e G - (p e : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 := edgeIndicator_nonneg e G
      have h1 := edgeIndicator_le_one e G
      have hp0 := (p e).2.1
      have hp1 := (p e).2.2
      constructor <;> linarith
    calc |edgeIndicator e G - (p e : ℝ)| * ‖edgeBasisMatrix e‖
        ≤ 1 * 1 := mul_le_mul habs (norm_edgeBasisMatrix_le_one e) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hZ_var : ∑ e ∈ (Finset.univ : Finset (NonDiagPair n)), ∫ G, (Z e G) ^ 2 ∂μ ≤
      d_max • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hterm (e : NonDiagPair n) : ∫ G, (Z e G) ^ 2 ∂μ =
        (∫ G, (edgeIndicator e G - (p e : ℝ)) ^ 2 ∂μ) • (edgeBasisMatrix e) ^ 2 := by
      have hsq : ∀ G, (Z e G) ^ 2 =
          ((edgeIndicator e G - (p e : ℝ)) ^ 2) • (edgeBasisMatrix e) ^ 2 := by
        intro G
        dsimp only [Z]
        rw [smul_pow]
      simp_rw [hsq]
      exact integral_smul_const _ _
    simp_rw [hterm]
    have hle_each : ∑ e : NonDiagPair n,
        (∫ G, (edgeIndicator e G - (p e : ℝ)) ^ 2 ∂μ) • (edgeBasisMatrix e) ^ 2 ≤
        ∑ e : NonDiagPair n, (p e : ℝ) • (edgeBasisMatrix e) ^ 2 := by
      rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun e _ ↦ ?_
      rw [← sub_smul, edgeBasisMatrix_sq]
      exact (Matrix.PosSemidef.diagonal fun k ↦ by split_ifs <;> norm_num).smul
        (sub_nonneg.mpr (integral_edgeIndicator_sub_sq_le p e))
    exact hle_each.trans (sum_prob_smul_edgeBasisMatrix_sq_le p hrow)
  have hbern := Matrix.matrix_bernstein_norm (d := Fin n) hZ_ind hZ_meas
    (s := Finset.univ) zero_le_one hZ_symm hZ_mean hZ_bdd hZ_var ht
  have hsum_pt :
      ∀ G : SimpleGraph (Fin n),
        ∑ e ∈ (Finset.univ : Finset (NonDiagPair n)), Z e G =
          G.adjMatrix ℝ - meanAdjMatrix p :=
    fun G ↦ (adjMatrix_sub_meanAdjMatrix_eq_sum p G).symm
  simp_rw [hsum_pt] at hbern
  rw [Fintype.card_fin, one_mul] at hbern
  have hV_norm : ‖d_max • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ d_max := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd Matrix.l2_opNorm_one_le
  by_cases ht0 : t = 0
  · subst ht0
    simpa using hbern
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    refine hbern.trans ?_
    rw [neg_div, neg_div]
    gcongr

/-- **Lemma 3.2, Model A**:
$\|A_n - P_n\| / n \to 0$ in probability as $n \to \infty$. -/
theorem concentrationAroundMean_modelA {W : Graphon I (volume : Measure I)} {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ / (n : ℝ)})
      atTop (𝓝 0) := by
  classical
  set c : ℝ := η ^ 2 / 2 / (1 + η / 3)
  have hc : 0 < c := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      (if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) |
            η ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ / (n : ℝ)}) ≤
      2 * (n : ℝ) * Real.exp (-c * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn : n ≠ 0 := by omega
    simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hrow (i : Fin n) :
        (∑ j : Fin n, if hij : i = j then (0 : ℝ) else
          (modelAProb W n (pairOfNe hij) : ℝ)) ≤ (n : ℝ) := by
      calc (∑ j : Fin n, if hij : i = j then (0 : ℝ) else
            (modelAProb W n (pairOfNe hij) : ℝ))
          ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            by_cases hij : i = j
            · simp [hij]
            · simp [hij, (modelAProb W n (pairOfNe hij)).2.2]
        _ = (n : ℝ) := by simp
    have htail := norm_adjMatrix_sub_meanAdjMatrix_tail (modelAProb W n) hn_pos.le
      (mul_nonneg hn_pos.le hη.le) hrow
    have heq_set : {G : SimpleGraph (Fin n) |
        η ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ / (n : ℝ)} =
        {G : SimpleGraph (Fin n) |
          (n : ℝ) * η ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖} := by
      ext G
      simp only [Set.mem_ofPred_eq, le_div_iff₀ hn_pos, mul_comm]
    rw [heq_set]
    change (inhomogeneousGraphMeasure (modelAProb W n)).real _ ≤ _
    refine htail.trans_eq ?_
    congr 2
    dsimp only [c]
    field_simp [hn_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_nat_mul_exp_neg hc)
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) hbound

/-- **Lemma 3.2, Model B**:
$\|A_n - P_n\| / (n\varepsilon_n) \to 0$ in probability as $n \to \infty$ when
`IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem concentrationAroundMean_modelB {W : Graphon I (volume : Measure I)}
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ ‖p.2.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) p.1)‖ /
              ((n : ℝ) * (ε n : ℝ))})
      atTop (𝓝 0) := by
  classical
  set c : ℝ := η ^ 2 / 2 / (1 + η / 3)
  have hc : 0 < c := by positivity
  obtain ⟨N_pos, hN_pos⟩ := eventually_atTop.mp hε.2.1
  have hlim := tendsto_nat_mul_exp_neg_sparse hε hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) ?_
  filter_upwards [eventually_ge_atTop (max N_pos 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < (ε n : ℝ) := hN_pos n ((le_max_left N_pos 1).trans hn_ge)
  have hscale_pos : 0 < (n : ℝ) * (ε n : ℝ) := mul_pos hn_pos hε_pos
  let μX := Measure.pi (fun _ : Fin n ↦ (volume : Measure I))
  let κ := modelBEdgeKernel W n (ε n)
  let S : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | η ≤ ‖p.2.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) p.1)‖ /
      ((n : ℝ) * (ε n : ℝ))}
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    refine measurableSet_prod_simpleGraph
      (P := fun x G ↦ η ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) x)‖ /
        ((n : ℝ) * (ε n : ℝ))) fun G ↦ ?_
    refine (measurableSet_Ici (a := η)).preimage
      (f := fun x : Fin n → I ↦ ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) x)‖ /
        ((n : ℝ) * (ε n : ℝ))) ?_
    refine (Continuous.measurable (f := fun r : ℝ ↦ r / ((n : ℝ) * (ε n : ℝ)))
      (continuous_id.div_const _)).comp ?_
    refine continuous_norm.measurable.comp ?_
    refine Continuous.measurable (f := fun M : Matrix (Fin n) (Fin n) ℝ ↦ G.adjMatrix ℝ - M)
      (continuous_const.sub continuous_id) |>.comp ?_
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [meanAdjMatrix_def, hij, ↓reduceDIte]
      exact measurable_subtype_coe.comp (measurable_modelBProb W n (ε n) (pairOfNe hij))
  refine compProd_real_le_of_forall_kernel_real_le μX κ hS_meas (by positivity) fun x ↦ ?_
  have hrow (i : Fin n) :
      (∑ j : Fin n, if hij : i = j then (0 : ℝ) else
        (modelBProb W n (ε n) x (pairOfNe hij) : ℝ)) ≤ (n : ℝ) * (ε n : ℝ) := by
    calc (∑ j : Fin n, if hij : i = j then (0 : ℝ) else
          (modelBProb W n (ε n) x (pairOfNe hij) : ℝ))
        ≤ ∑ _j : Fin n, (ε n : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hij : i = j
          · simp [hij, hε_pos.le]
          · simp only [hij, ↓reduceDIte]
            exact mul_le_of_le_one_right hε_pos.le (W.le_one _ _)
      _ = (n : ℝ) * (ε n : ℝ) := by simp
  have htail := norm_adjMatrix_sub_meanAdjMatrix_tail (modelBProb W n (ε n) x)
    hscale_pos.le (mul_nonneg hscale_pos.le hη.le) hrow
  have hpre : Prod.mk x ⁻¹' S =
      {G : SimpleGraph (Fin n) |
        ((n : ℝ) * (ε n : ℝ)) * η ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) x)‖} := by
    ext G
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, le_div_iff₀ hscale_pos]
    rw [mul_comm]
  rw [hpre]
  change (inhomogeneousGraphMeasure (modelBProb W n (ε n) x)).real _ ≤ _
  refine htail.trans_eq ?_
  congr 2
  dsimp only [c]
  field_simp [hn_pos.ne', hε_pos.ne']

end SpectralNormConcentration

end Papers.arxiv_2607_19549
