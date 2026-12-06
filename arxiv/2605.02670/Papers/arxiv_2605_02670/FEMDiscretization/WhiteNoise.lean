module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.FEMDiscretization.Assembly
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Spectral Equivalence, Positive Definiteness, and Discrete White-Noise Generation

Formalization of the positive-definiteness, $1/3$ spectral equivalence, Cholesky factorization, and
discrete Gaussian white-noise sampling theorems of Sections 2.4–2.5 and 3.2 of `arXiv:2605.02670`:

1. **Nonnegativity and positive definiteness**: `posDef_consistentMassMatrix`,
   `lumpedMassMatrix_diag_pos`, `posDef_lumpedMassMatrix`, `posSemidef_graphStiffnessMatrix`,
   `posDef_femLinearMatrix`, and `posDef_femLumpedLinearMatrix`.
2. **Row-sum conservation and universal $1/3$ spectral equivalence**:
   `sum_consistentMassMatrix_row`, `lumpedMassMatrix_apply_self_eq_sum_halfEdge`,
   `quadForm_consistentMassMatrix_le_lumped`, `lumped_le_three_mul_quadForm_consistentMassMatrix`,
   and the sharp `1/3` two-node cell constant `edgeMassCell2_spectral_sharp`.
3. **Cholesky factorization and discrete white noise generation**: lower-triangular Cholesky
   sampling for the consistent mass matrix via `TauCeti.cholesky` (`consistentWhiteNoiseLaw`) and
   diagonal square-root Cholesky sampling for the lumped mass matrix (`lumpedWhiteNoiseLaw`).

## Main declarations

* `FiniteElement.posDef_consistentMassMatrix`, `FiniteElement.lumpedMassMatrix_diag_pos`,
  `FiniteElement.posDef_lumpedMassMatrix`, `FiniteElement.posSemidef_graphStiffnessMatrix`,
  `FiniteElement.posDef_femLinearMatrix`, `FiniteElement.posDef_femLumpedLinearMatrix`.
* `FiniteElement.lumpedMassMatrix_apply_self_eq_sum_halfEdge`,
  `FiniteElement.quadForm_consistentMassMatrix_le_lumped`,
  `FiniteElement.lumped_le_three_mul_quadForm_consistentMassMatrix`,
  `FiniteElement.edgeMassCell2_spectral_sharp`.
* `FiniteElement.consistentMassPosDefMatrix`, `FiniteElement.consistentMassCholesky`,
  `FiniteElement.consistentWhiteNoiseLaw`, `FiniteElement.lumpedMassSqrtDiag`,
  `FiniteElement.lumpedWhiteNoiseLaw`.

## Source correspondence

* `main.tex`:
  * Section 2.4 (Eqs. (5)–(7), lines 173–200),
    Section 2.5 (Mass Lumping, `M^{\mathrm{lumped}}`, line 204),
    Section 3.2 (Phase 2: Global Setup and Noise Generation, line 223).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.FEM

open MeasureTheory ProbabilityTheory Set MetricGraph FiniteElement
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Positive Definiteness of Consistent/Lumped Mass and Shifted Operators -/

section PositiveDefiniteness

section MassNonneg

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)

/-- Nonnegativity of every entry of `consistentMassMatrix G n hn`. -/
theorem consistentMassMatrix_nonneg (a b : GraphMeshNode V BEdge n) :
    0 ≤ consistentMassMatrix G n hn a b := by
  rw [consistentMassMatrix_eq_sum]
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
  have h1 : 0 ≤ if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg h1 h2) (edgeMassEntry_nonneg (localMeshStep_nonneg G n e) (n e) j l)

end MassNonneg

/-- Every global hat function `globalHatForm G n hn a` has nonzero $L^2(\Gamma)$ image when every
vertex has at least one incident half-edge. -/
theorem toL2_globalHatForm_ne_zero {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (a : GraphMeshNode V BEdge n) :
    FormDomain.toL2 (globalHatForm G n hn a) ≠ 0 := by
  intro h0
  have hinj := FormDomain.injective_toL2 (G := G) (D := ∅)
  have hzero : globalHatForm G n hn a = 0 :=
    hinj (h0.trans (map_zero (FormDomain.toL2 (G := G) (D := ∅)).toLinearMap).symm)
  have hli := linearIndependent_globalHatForm G n hn hinc
  exact hli.ne_zero a hzero

section PosDefMatrices

variable {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)

/-- Positive definiteness of `consistentMassMatrix G n hn` when every vertex has at least one
incident half-edge. -/
theorem posDef_consistentMassMatrix [Finite V] [Fintype BEdge]
    (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    (consistentMassMatrix G n hn).PosDef :=
  Matrix.posDef_gramMass (linearIndependent_globalHatForm G n hn hinc)
    (injective_toL2_span_globalHatForm G n hn)

/-- Positive semidefiniteness of `graphStiffnessMatrix G n hn`. -/
theorem posSemidef_graphStiffnessMatrix [Finite V] [Fintype BEdge] :
    (graphStiffnessMatrix G n hn).PosSemidef := by
  cases nonempty_fintype V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_graphStiffnessMatrix G n hn)) fun c ↦ ?_
  rw [star_trivial, graphStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
    graphGradBilin_apply, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Positive definiteness of the shifted consistent FEM matrix `femLinearMatrix G n hn cI cL`
whenever `0 < cI`, `0 ≤ cL`, and every vertex has at least one incident half-edge. -/
theorem posDef_femLinearMatrix [Finite V] [Fintype BEdge]
    (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (femLinearMatrix G n hn cI cL).PosDef := by
  cases nonempty_fintype V
  rw [femLinearMatrix_def]
  have hM : (cI • consistentMassMatrix G n hn).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_iff_isSymm.mpr
        ((isSymm_consistentMassMatrix G n hn).smul cI)), fun c hc ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hcI ((Matrix.posDef_iff_dotProduct_mulVec.mp
      (posDef_consistentMassMatrix G n hn hinc)).2 hc)
  have hG : (cL • graphStiffnessMatrix G n hn).PosSemidef :=
    (posSemidef_graphStiffnessMatrix G n hn).smul hcL
  exact hM.add_posSemidef hG

end PosDefMatrices

end PositiveDefiniteness

/-! ### 2. Row-Sum Lumped Mass Matrix, Positive Definiteness, and $1/3$ Spectral Equivalence -/

section SpectralEquivalence

variable {V BEdge : Type*} [Fintype V] [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)

/-- Exact row-sum formula for `consistentMassMatrix` (and hence diagonal of `lumpedMassMatrix`)
via partition of unity:
`∑ b, M_{a b} = ∑ e, ∑ j, 1_{ι(e,j)=a} * (if j=0 ∨ j=n_e then h_e/2 else h_e)`. -/
theorem sum_consistentMassMatrix_row (a : GraphMeshNode V BEdge n) :
    (∑ b : GraphMeshNode V BEdge n, consistentMassMatrix G n hn a b) =
      ∑ e : BEdge, ∑ j : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e) := by
  simp_rw [consistentMassMatrix_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hl_sum : ∀ b : GraphMeshNode V BEdge n,
      (∑ l : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
          edgeMassEntry (localMeshStep G n e) (n e) j l) =
      (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
        ∑ l : Fin (n e + 1),
          (if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) *
          edgeMassEntry (localMeshStep G n e) (n e) j l := fun b ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hl_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hl_b : ∀ l : Fin (n e + 1),
      (∑ b : GraphMeshNode V BEdge n,
        (if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) *
          edgeMassEntry (localMeshStep G n e) (n e) j l) =
      edgeMassEntry (localMeshStep G n e) (n e) j l := fun l ↦ by
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ (edgeLocalToGlobal G n hn e l)
      (fun _ ↦ (1 : ℝ)), ite_eq_left (Finset.mem_univ _), one_mul]
  simp_rw [hl_b]
  exact sum_edgeMassEntry_row (localMeshStep G n e) (hn e) j

/-- Explicit closed-form diagonal entries of `lumpedMassMatrix G n hn`:
at an interior node `Sum.inr ⟨e, i⟩` it equals `h_e`, and at a vertex `Sum.inl v` it equals
`∑ h : G.IncidHalfEdge v, h_{e(h)} / 2`. -/
theorem lumpedMassMatrix_apply_self_eq_sum_halfEdge :
    (∀ e i, lumpedMassMatrix G n hn (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, i⟩) = localMeshStep G n e) ∧
    (∀ v, lumpedMassMatrix G n hn (Sum.inl v) (Sum.inl v) =
      ∑ h : G.IncidHalfEdge v, localMeshStep G n (halfEdgeBEdge h) / 2) := by
  constructor
  · intro e i
    rw [lumpedMassMatrix_apply_self, sum_consistentMassMatrix_row]
    let k : Fin (n e + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single k]
      · have h1 : k.1 ≠ 0 := by dsimp [k]; omega
        have h2 : k.1 ≠ n e := by have := i.isLt; dsimp [k]; omega
        simp [k, edgeLocalToGlobal_interior, h2]
      · intro j _ hjk
        have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
          obtain ⟨_, rfl⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
          exact hjk rfl
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro e' _ he'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : edgeLocalToGlobal G n hn e' j ≠ Sum.inr ⟨e, i⟩ := fun h ↦ by
        obtain ⟨rfl, _⟩ := (edgeLocalToGlobal_eq_inr_iff G).mp h
        exact he' rfl
      simp [hne]
    · intro he; exact absurd (Finset.mem_univ e) he
  · intro v
    rw [lumpedMassMatrix_apply_self, sum_consistentMassMatrix_row,
      sum_incidHalfEdge_halfEdgeBEdge G v (fun e ↦ localMeshStep G n e / 2)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h0neL : (0 : Fin (n e + 1)) ≠ Fin.last (n e) := fun h ↦ by
      have hval := congrArg Fin.val h; have := hn e; simp at hval; omega
    have hsplit : ∀ j : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = Sum.inl v then (1 : ℝ) else 0) *
          (if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e) =
        (if j = 0 ∧ G.src e = v then localMeshStep G n e / 2 else 0) +
        (if j = Fin.last (n e) ∧ G.tgt e = v then localMeshStep G n e / 2 else 0) := fun j ↦ by
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hsrc : G.src e = v <;> simp [edgeLocalToGlobal_zero, h0neL, hsrc]
      · by_cases hjL : j = Fin.last (n e)
        · subst hjL
          by_cases htgt : G.tgt e = v <;> simp [edgeLocalToGlobal_last, h0neL.symm, htgt]
        · have hne : edgeLocalToGlobal G n hn e j ≠ Sum.inl v := by
            rw [ne_eq, edgeLocalToGlobal_eq_inl_iff]; simp [hj0, hjL]
          simp [hne, hj0, hjL]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin (n e + 1),
        if j = 0 ∧ G.src e = v then localMeshStep G n e / 2 else 0) =
        if G.src e = v then localMeshStep G n e / 2 else 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n e + 1))]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hs2 : (∑ j : Fin (n e + 1),
        if j = Fin.last (n e) ∧ G.tgt e = v then localMeshStep G n e / 2 else 0) =
        if G.tgt e = v then localMeshStep G n e / 2 else 0 := by
      rw [Finset.sum_eq_single (Fin.last (n e))]
      · simp
      · intro j _ hj; simp [hj]
      · intro hL; exact absurd (Finset.mem_univ _) hL
    rw [hs1, hs2]

/-- Strict positivity of every diagonal entry of `lumpedMassMatrix G n hn` when every vertex has
at least one incident half-edge. -/
theorem lumpedMassMatrix_diag_pos (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    (a : GraphMeshNode V BEdge n) :
    0 < lumpedMassMatrix G n hn a a := by
  have hdiag := lumpedMassMatrix_apply_self_eq_sum_halfEdge G n hn
  rcases a with v | ⟨e, i⟩
  · rw [hdiag.2 v]
    obtain ⟨h0⟩ := hinc v
    exact Finset.sum_pos' (fun h _ ↦ div_nonneg (localMeshStep_nonneg G n _) zero_le_two)
      ⟨h0, Finset.mem_univ h0, div_pos (localMeshStep_pos G (hn _)) zero_lt_two⟩
  · rw [hdiag.1 e i]
    exact localMeshStep_pos G (hn e)

/-- Positive definiteness of `lumpedMassMatrix G n hn` when every vertex has at least one incident
half-edge. -/
theorem posDef_lumpedMassMatrix (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    (lumpedMassMatrix G n hn).PosDef := by
  rw [lumpedMassMatrix_def]
  refine Matrix.PosDef.diagonal fun a ↦ ?_
  rw [← lumpedMassMatrix_apply_self]
  exact lumpedMassMatrix_diag_pos G n hn hinc a

/-- Positive definiteness of the shifted lumped-mass FEM operator
`femLumpedLinearMatrix G n hn cI cL` whenever `0 < cI`, `0 ≤ cL`, and every vertex has at least
one incident half-edge. -/
theorem posDef_femLumpedLinearMatrix (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v))
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (femLumpedLinearMatrix G n hn cI cL).PosDef := by
  rw [femLumpedLinearMatrix_def]
  have hM : (cI • lumpedMassMatrix G n hn).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_diagonal _).smul cI), fun c hc ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hcI ((Matrix.posDef_iff_dotProduct_mulVec.mp
      (posDef_lumpedMassMatrix G n hn hinc)).2 hc)
  have hG : (cL • graphStiffnessMatrix G n hn).PosSemidef :=
    (posSemidef_graphStiffnessMatrix G n hn).smul hcL
  exact hM.add_posSemidef hG

private lemma quadForm_consistentMassMatrix_eq_sum (c : GraphMeshNode V BEdge n → ℝ) :
    dotProduct c (consistentMassMatrix G n hn *ᵥ c) =
      ∑ e : BEdge, ∑ k : Fin (n e),
        (localMeshStep G n e / 3) *
          (c (edgeLocalToGlobal G n hn e k.castSucc) ^ 2 +
            c (edgeLocalToGlobal G n hn e k.castSucc) *
              c (edgeLocalToGlobal G n hn e k.succ) +
            c (edgeLocalToGlobal G n hn e k.succ) ^ 2) := by
  let x : ∀ e : BEdge, Fin (n e + 1) → ℝ := fun e j ↦ c (edgeLocalToGlobal G n hn e j)
  calc dotProduct c (consistentMassMatrix G n hn *ᵥ c)
      = ∑ a, ∑ b, c a * c b * consistentMassMatrix G n hn a b := by
          simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
          x e j * x e l * edgeMassEntry (localMeshStep G n e) (n e) j l := by
          simp_rw [consistentMassMatrix_eq_sum]
          have h0 : ∀ a b, c a * c b * (∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
              (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
                (if edgeLocalToGlobal G n hn e l = b then 1 else 0) *
                edgeMassEntry (localMeshStep G n e) (n e) j l) =
              ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                ((if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) * c a) *
                  ((if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) * c b) *
                  edgeMassEntry (localMeshStep G n e) (n e) j l := fun a b ↦ by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun l _ ↦ by ring
          simp_rw [h0]
          rw [Finset.sum_comm]
          have h1 : ∀ b, (∑ a, ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
              ((if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) * c a) *
                ((if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) * c b) *
                edgeMassEntry (localMeshStep G n e) (n e) j l) =
              ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * ((if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) * c b) *
                  edgeMassEntry (localMeshStep G n e) (n e) j l := fun b ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_eq_single (edgeLocalToGlobal G n hn e j)]
            · simp [x]
            · intro a _ ha
              rw [ite_eq_right (Ne.symm ha), zero_mul, zero_mul, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have h1' : (∑ b, ∑ a, ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
              ((if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) * c a) *
                ((if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) * c b) *
                edgeMassEntry (localMeshStep G n e) (n e) j l) =
              ∑ b, ∑ e : BEdge, ∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * ((if edgeLocalToGlobal G n hn e l = b then (1 : ℝ) else 0) * c b) *
                  edgeMassEntry (localMeshStep G n e) (n e) j l :=
            Finset.sum_congr rfl fun b _ ↦ h1 b
          rw [h1', Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_eq_single (edgeLocalToGlobal G n hn e l)]
          · simp [x]
          · intro b _ hb
            rw [ite_eq_right (Ne.symm hb), zero_mul, mul_zero, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ e : BEdge, ∑ k : Fin (n e), (localMeshStep G n e / 3) *
          (x e k.castSucc ^ 2 + x e k.castSucc * x e k.succ + x e k.succ ^ 2) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hcell : ∀ j l : Fin (n e + 1),
              x e j * x e l * edgeMassEntry (localMeshStep G n e) (n e) j l =
                ∑ k : Fin (n e),
                  x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                    (localMeshStep G n e / 6) k j l := fun j l ↦ by
            rw [← Finset.mul_sum, sum_cellPairSum_mass (localMeshStep G n e) (hn e) j l]
          simp_rw [hcell]
          have h_step1 : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1), ∑ k : Fin (n e),
              x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                (localMeshStep G n e / 6) k j l) =
              ∑ l : Fin (n e + 1), ∑ j : Fin (n e + 1), ∑ k : Fin (n e),
                x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                  (localMeshStep G n e / 6) k j l := Finset.sum_comm
          have h_step2 : (∑ l : Fin (n e + 1), ∑ j : Fin (n e + 1), ∑ k : Fin (n e),
              x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                (localMeshStep G n e / 6) k j l) =
              ∑ l : Fin (n e + 1), ∑ k : Fin (n e), ∑ j : Fin (n e + 1),
                x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                  (localMeshStep G n e / 6) k j l :=
            Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
          have h_step3 : (∑ l : Fin (n e + 1), ∑ k : Fin (n e), ∑ j : Fin (n e + 1),
              x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                (localMeshStep G n e / 6) k j l) =
              ∑ k : Fin (n e), ∑ l : Fin (n e + 1), ∑ j : Fin (n e + 1),
                x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                  (localMeshStep G n e / 6) k j l := Finset.sum_comm
          rw [h_step1, h_step2, h_step3]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          have hswap :
              (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * x e l * cellPairSum (localMeshStep G n e / 3)
                  (localMeshStep G n e / 6) k j l) =
              (localMeshStep G n e / 3) *
                (x e k.castSucc ^ 2 + x e k.castSucc * x e k.succ + x e k.succ ^ 2) := by
            simp only [cellPairSum_def, mul_add]
            simp only [Finset.sum_add_distrib]
            have t1 : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * x e l * if j = k.castSucc ∧ l = k.castSucc then
                  localMeshStep G n e / 3 else 0) =
                (localMeshStep G n e / 3) * x e k.castSucc ^ 2 := by
              rw [Finset.sum_eq_single k.castSucc]
              · rw [Finset.sum_eq_single k.castSucc]
                · simp; ring
                · intro l _ hl; simp [hl]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have t2 : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * x e l * if j = k.succ ∧ l = k.succ then
                  localMeshStep G n e / 3 else 0) =
                (localMeshStep G n e / 3) * x e k.succ ^ 2 := by
              rw [Finset.sum_eq_single k.succ]
              · rw [Finset.sum_eq_single k.succ]
                · simp; ring
                · intro l _ hl; simp [hl]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have t3 : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * x e l * if j = k.castSucc ∧ l = k.succ then
                  localMeshStep G n e / 6 else 0) =
                (localMeshStep G n e / 6) * (x e k.castSucc * x e k.succ) := by
              rw [Finset.sum_eq_single k.castSucc]
              · rw [Finset.sum_eq_single k.succ]
                · simp; ring
                · intro l _ hl; simp [hl]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            have t4 : (∑ j : Fin (n e + 1), ∑ l : Fin (n e + 1),
                x e j * x e l * if j = k.succ ∧ l = k.castSucc then
                  localMeshStep G n e / 6 else 0) =
                (localMeshStep G n e / 6) * (x e k.castSucc * x e k.succ) := by
              rw [Finset.sum_eq_single k.succ]
              · rw [Finset.sum_eq_single k.castSucc]
                · simp; ring
                · intro l _ hl; simp [hl]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [t1, t2, t3, t4]
            ring
          exact hswap

private lemma quadForm_lumpedMassMatrix_eq_sum (c : GraphMeshNode V BEdge n → ℝ) :
    dotProduct c (lumpedMassMatrix G n hn *ᵥ c) =
      ∑ e : BEdge, ∑ k : Fin (n e),
        (localMeshStep G n e / 2) *
          (c (edgeLocalToGlobal G n hn e k.castSucc) ^ 2 +
            c (edgeLocalToGlobal G n hn e k.succ) ^ 2) := by
  have hlhs : dotProduct c (lumpedMassMatrix G n hn *ᵥ c) =
      ∑ a, c a ^ 2 * ∑ b, consistentMassMatrix G n hn a b := by
    rw [lumpedMassMatrix_def]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hlhs]
  simp_rw [sum_consistentMassMatrix_row]
  have h1 : ∑ a : GraphMeshNode V BEdge n,
      c a ^ 2 * ∑ e : BEdge, ∑ j : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          (if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e) =
      ∑ e : BEdge, ∑ j : Fin (n e + 1),
        c (edgeLocalToGlobal G n hn e j) ^ 2 *
          (if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (edgeLocalToGlobal G n hn e j)]
    · simp
    · intro a _ ha
      rw [ite_eq_right (Ne.symm ha)]; ring
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let f : Fin (n e + 1) → ℝ := fun j ↦
    (localMeshStep G n e / 2) * c (edgeLocalToGlobal G n hn e j) ^ 2
  have hrhs : (∑ k : Fin (n e),
      (localMeshStep G n e / 2) *
        (c (edgeLocalToGlobal G n hn e k.castSucc) ^ 2 +
          c (edgeLocalToGlobal G n hn e k.succ) ^ 2)) =
      (∑ k : Fin (n e), f k.castSucc) + ∑ k : Fin (n e), f k.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; ring
  rw [hrhs]
  have hf_sum : (∑ j : Fin (n e + 1),
      c (edgeLocalToGlobal G n hn e j) ^ 2 *
        (if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e)) =
      (∑ j : Fin (n e + 1), f j) +
        ∑ j : Fin (n e + 1), (if j.1 = 0 ∨ j.1 = n e then 0 else f j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    split_ifs <;> ring
  have hcast : (∑ k : Fin (n e), f k.castSucc) =
      (∑ j : Fin (n e + 1), f j) - f (Fin.last (n e)) := by
    rw [Fin.sum_univ_castSucc]
    ring
  have hsucc : (∑ k : Fin (n e), f k.succ) =
      (∑ j : Fin (n e + 1), f j) - f 0 := by
    rw [Fin.sum_univ_succ]
    ring
  have hinterior : (∑ j : Fin (n e + 1), if j.1 = 0 ∨ j.1 = n e then 0 else f j) =
      (∑ j : Fin (n e + 1), f j) - f 0 - f (Fin.last (n e)) := by
    have h0neL : (0 : Fin (n e + 1)) ≠ Fin.last (n e) := fun h ↦ by
      have hval := congrArg Fin.val h; have := hn e; simp at hval; omega
    have hite : ∀ j : Fin (n e + 1),
        f j - (if j.1 = 0 ∨ j.1 = n e then 0 else f j) =
          (if j = 0 then f 0 else 0) + (if j = Fin.last (n e) then f (Fin.last (n e)) else 0) :=
      fun j ↦ by
        by_cases hj0 : j = 0
        · subst hj0; simp [h0neL]
        · by_cases hjL : j = Fin.last (n e)
          · subst hjL; simp [h0neL.symm]
          · have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have h2 : j.1 ≠ n e := fun h ↦ hjL (Fin.ext (by simp [h]))
            simp [hj0, hjL, h1, h2]
    have hsum_diff : (∑ j : Fin (n e + 1), f j) -
        ∑ j : Fin (n e + 1), (if j.1 = 0 ∨ j.1 = n e then 0 else f j) =
        f 0 + f (Fin.last (n e)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hite, Finset.sum_add_distrib]
      simp
    linarith
  rw [hf_sum, hcast, hsucc, hinterior]
  ring

/-- Universal Rayleigh upper bound `cᵀ M c ≤ cᵀ M^{lumped} c` for every metric graph and vector
`c` (proved directly from the positive cell-by-cell representation). -/
theorem quadForm_consistentMassMatrix_le_lumped (c : GraphMeshNode V BEdge n → ℝ) :
    dotProduct c (consistentMassMatrix G n hn *ᵥ c) ≤
      dotProduct c (lumpedMassMatrix G n hn *ᵥ c) := by
  rw [quadForm_consistentMassMatrix_eq_sum, quadForm_lumpedMassMatrix_eq_sum]
  refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  have hh : 0 ≤ localMeshStep G n e := localMeshStep_nonneg G n e
  set u := c (edgeLocalToGlobal G n hn e k.castSucc)
  set v := c (edgeLocalToGlobal G n hn e k.succ)
  have hcell : (localMeshStep G n e / 3) * (u ^ 2 + u * v + v ^ 2) ≤
      (localMeshStep G n e / 2) * (u ^ 2 + v ^ 2) := by
    have hsq : 0 ≤ localMeshStep G n e * (u - v) ^ 2 := mul_nonneg hh (sq_nonneg _)
    linarith
  exact hcell

/-- Universal $1/3$ Rayleigh lower bound `cᵀ M^{lumped} c ≤ 3 (cᵀ M c)` (i.e.
`(1/3) cᵀ M^{lumped} c ≤ cᵀ M c`) for every metric graph and vector `c`. -/
theorem lumped_le_three_mul_quadForm_consistentMassMatrix (c : GraphMeshNode V BEdge n → ℝ) :
    dotProduct c (lumpedMassMatrix G n hn *ᵥ c) ≤
      3 * dotProduct c (consistentMassMatrix G n hn *ᵥ c) := by
  rw [quadForm_consistentMassMatrix_eq_sum, quadForm_lumpedMassMatrix_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hh : 0 ≤ localMeshStep G n e := localMeshStep_nonneg G n e
  set u := c (edgeLocalToGlobal G n hn e k.castSucc)
  set v := c (edgeLocalToGlobal G n hn e k.succ)
  have hsq : 0 ≤ localMeshStep G n e * (u + v) ^ 2 := mul_nonneg hh (sq_nonneg _)
  linarith

/-- Symmetric `1/3 * (cᵀ M^{lumped} c) ≤ cᵀ M c ≤ cᵀ M^{lumped} c` form of the universal $1/3$
spectral equivalence for every metric graph and nodal vector `c`. -/
theorem spectralEquivalence_consistentMass_lumped (c : GraphMeshNode V BEdge n → ℝ) :
    (1 / 3 : ℝ) * dotProduct c (lumpedMassMatrix G n hn *ᵥ c) ≤
        dotProduct c (consistentMassMatrix G n hn *ᵥ c) ∧
      dotProduct c (consistentMassMatrix G n hn *ᵥ c) ≤
        dotProduct c (lumpedMassMatrix G n hn *ᵥ c) := by
  refine ⟨?_, quadForm_consistentMassMatrix_le_lumped G n hn c⟩
  linarith [lumped_le_three_mul_quadForm_consistentMassMatrix G n hn c]

/-- Sharpness of the `1/3` spectral lower bound on a single $P_1$ cell: for `[1, -1]`,
`M_cell` achieves `(1/3) * cᵀ M_cell^{lumped} c`, and for `[1, 1]` it achieves
`cᵀ M_cell^{lumped} c`. -/
theorem edgeMassCell2_spectral_sharp {h : ℝ} (hh : 0 < h) :
    let Mcell : Matrix (Fin 2) (Fin 2) ℝ := !![h / 3, h / 6; h / 6, h / 3]
    let Mlump : Matrix (Fin 2) (Fin 2) ℝ := !![h / 2, 0; 0, h / 2]
    let cMin : Fin 2 → ℝ := ![1, -1]
    let cMax : Fin 2 → ℝ := ![1, 1]
    dotProduct cMin (Mcell *ᵥ cMin) = (1 / 3 : ℝ) * dotProduct cMin (Mlump *ᵥ cMin) ∧
      dotProduct cMax (Mcell *ᵥ cMax) = dotProduct cMax (Mlump *ᵥ cMax) ∧
      0 < dotProduct cMin (Mlump *ᵥ cMin) := by
  simp only [Fin.isValue, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
  refine ⟨by ring, by ring, by linarith⟩

end SpectralEquivalence

/-! ### 3. Cholesky Factorization and Discrete White-Noise Generation -/

section WhiteNoiseGeneration

variable {V BEdge : Type*} [Fintype V] [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
  (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)

/-- Index equivalence `Fin (Fintype.card (GraphMeshNode V BEdge n)) ≃ GraphMeshNode V BEdge n`
for invoking `TauCeti.cholesky`. -/
@[expose, nolint defsWithUnderscore] def graphMeshNodeEquivFin :
    Fin (Fintype.card (GraphMeshNode V BEdge n)) ≃ GraphMeshNode V BEdge n :=
  (Fintype.equivFin (GraphMeshNode V BEdge n)).symm

/-- Reindexed consistent mass matrix on `Fin N` where
`N = Fintype.card (GraphMeshNode V BEdge n)`. -/
@[expose, nolint defsWithUnderscore] def consistentMassFinMatrix :
    Matrix (Fin (Fintype.card (GraphMeshNode V BEdge n)))
      (Fin (Fintype.card (GraphMeshNode V BEdge n))) ℝ :=
  (consistentMassMatrix G n hn).submatrix (graphMeshNodeEquivFin n)
    (graphMeshNodeEquivFin n)

/-- Positive definiteness of `consistentMassFinMatrix G n hn`. -/
theorem posDef_consistentMassFinMatrix (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    (consistentMassFinMatrix G n hn).PosDef :=
  (posDef_consistentMassMatrix G n hn hinc).submatrix (graphMeshNodeEquivFin n).injective

/-- Bundled `TauCeti.PosDefMatrix` wrapper for `consistentMassFinMatrix G n hn`. -/
@[expose, nolint defsWithUnderscore]
def consistentMassPosDefMatrix (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    TauCeti.PosDefMatrix (Fintype.card (GraphMeshNode V BEdge n)) :=
  ⟨⟨consistentMassFinMatrix G n hn,
      Matrix.isHermitian_iff_isSelfAdjoint.1 (posDef_consistentMassFinMatrix G n hn hinc).1⟩,
    posDef_consistentMassFinMatrix G n hn hinc⟩

/-- Lower-triangular Cholesky factor `L` of the consistent mass matrix via `TauCeti.cholesky`. -/
@[expose, nolint defsWithUnderscore]
def consistentMassCholesky (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    TauCeti.PosDiagLowerTriangular (Fintype.card (GraphMeshNode V BEdge n)) :=
  TauCeti.cholesky (consistentMassPosDefMatrix G n hn hinc)

/-- Cholesky reconstruction identity `L * Lᵀ = M` for the consistent mass matrix. -/
theorem consistentMassCholesky_mul_transpose (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    (consistentMassCholesky G n hn hinc).1 * ((consistentMassCholesky G n hn hinc).1)ᵀ =
      consistentMassFinMatrix G n hn :=
  TauCeti.cholesky_mul_transpose (consistentMassPosDefMatrix G n hn hinc)

/-- **Consistent discrete white-noise sampling** (§2.4): pushing forward standard Gaussian noise
`𝓝(0, I_N)` by the Cholesky factor `L = consistentMassCholesky G n hn hinc` produces
`𝓝(0, M)`. -/
theorem consistentWhiteNoiseLaw (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    let N := Fintype.card (GraphMeshNode V BEdge n)
    let L := (consistentMassCholesky G n hn hinc).1
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (1 : Matrix (Fin N) (Fin N) ℝ)).map
        (fun z ↦ Matrix.toEuclideanLin L z) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
        (consistentMassFinMatrix G n hn) := by
  intro N L
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N)) (Matrix.PosSemidef.one (n := Fin N) (R := ℝ)) L 0
  have hmul : L * (1 : Matrix (Fin N) (Fin N) ℝ) * Lᵀ = consistentMassFinMatrix G n hn := by
    rw [Matrix.mul_one]
    exact consistentMassCholesky_mul_transpose G n hn hinc
  simpa only [map_zero, add_zero, hmul] using hmap

/-- Explicit $\mathcal{O}(N)$ diagonal square-root matrix `D = diag(√(M^{lumped}_{aa}))` for
lumped white-noise generation (Section 2.5 / Section 3.2). -/
@[expose, nolint defsWithUnderscore] def lumpedMassSqrtDiag :
    Matrix (GraphMeshNode V BEdge n) (GraphMeshNode V BEdge n) ℝ :=
  Matrix.diagonal fun a ↦ Real.sqrt (lumpedMassMatrix G n hn a a)

/-- Explicit diagonal Cholesky factorization `D * Dᵀ = M^{lumped}` in $\mathcal{O}(N)$ entries
with zero fill-in. -/
theorem lumpedMassSqrtDiag_mul_transpose :
    lumpedMassSqrtDiag G n hn * (lumpedMassSqrtDiag G n hn)ᵀ = lumpedMassMatrix G n hn := by
  have hdiag_nn : ∀ a : GraphMeshNode V BEdge n, 0 ≤ lumpedMassMatrix G n hn a a := fun a ↦ by
    rw [lumpedMassMatrix_apply_self]
    exact Finset.sum_nonneg fun b _ ↦ consistentMassMatrix_nonneg G n hn a b
  rw [lumpedMassSqrtDiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq]
    rw [← sq, Real.sq_sqrt (hdiag_nn a)]
  · rw [Matrix.diagonal_apply_ne _ hab, lumpedMassMatrix_def, Matrix.diagonal_apply_ne _ hab]

/-- **Lumped discrete white-noise sampling** (§2.5 & §3.2): pushing forward standard Gaussian noise
`𝓝(0, I)` by the diagonal square-root operator `D = lumpedMassSqrtDiag G n hn` produces
`𝓝(0, M^{lumped})`, avoiding matrix Cholesky fill-in in $\mathcal{O}(N)$ operations. -/
theorem lumpedWhiteNoiseLaw :
    let N := GraphMeshNode V BEdge n
    let D := lumpedMassSqrtDiag G n hn
    (multivariateGaussian (0 : EuclideanSpace ℝ N) (1 : Matrix N N ℝ)).map
        (fun z ↦ Matrix.toEuclideanLin D z) =
      multivariateGaussian (0 : EuclideanSpace ℝ N) (lumpedMassMatrix G n hn) := by
  intro N D
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ N) (Matrix.PosSemidef.one (n := N) (R := ℝ)) D 0
  have hmul : D * (1 : Matrix N N ℝ) * Dᵀ = lumpedMassMatrix G n hn := by
    rw [Matrix.mul_one]
    exact lumpedMassSqrtDiag_mul_transpose G n hn
  simpa only [map_zero, add_zero, hmul] using hmap

end WhiteNoiseGeneration

end Papers.arxiv_2605_02670.FEM
