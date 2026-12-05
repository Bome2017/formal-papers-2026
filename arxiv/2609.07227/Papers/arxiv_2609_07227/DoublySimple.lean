module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu and Yisheng Song,
"New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks",
arXiv:2609.07227 (v1, 2026-09-07), https://arxiv.org/abs/2609.07227.
Original paper copyright (c) 2026 Hanxin Liu and Yisheng Song, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2609_07227.Defs

/-!
# Doubly Simple Biquadratic Forms, Limited Zarankiewicz Numbers, and Complete-Incidence Reductions

This module formalizes the exact SOS rank identity for doubly simple biquadratic forms, the
limited augmented Zarankiewicz number $z_L(m, n)$, the fundamental inequality chain
$z(m, n) \le z_L(m, n) \le \mathrm{BSR}(m, n)$, and extremal-uniqueness reductions to
complete-graph incidence augmentations from Hanxin Liu and Yisheng Song,
*New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks*
(`arXiv:2609.07227v1`, Section 2) in Lean with standard Lean axioms:

1. **Doubly simple biquadratic forms and exact SOS rank**:
   `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.doublySimpleForm` and the exact Euclidean
   rank identity `biquadraticSosRankOf_doublySimpleForm_eq_totalEdges`.
2. **Limited augmented Zarankiewicz numbers**: `Papers.arxiv_2609_07227.limitedZarankiewicz`,
   symmetry `limitedZarankiewicz_comm`, and the fundamental inequality chain
   `zarankiewicz m n 2 2 ≤ limitedZarankiewicz m n ≤ maxBiquadraticSosRank m n`.
3. **Complete-incidence augmentation interface**:
   `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.ofCompleteIncidence` and Reiman extremal
   uniqueness reductions `exists_ofCompleteIncidence_of_isAdmissibleLimited` and
   `limitedZarankiewicz_choose_two_le_iff`.

## Main declarations

- `Papers.arxiv_2609_07227.cellBilinearPoly`, `Papers.arxiv_2609_07227.twoEdgeSqPoly`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.doublySimpleForm`,
  `Papers.arxiv_2609_07227.isSOSBiquadratic_doublySimpleForm`,
  `Papers.arxiv_2609_07227.biquadraticSosRankOf_doublySimpleForm_le`,
  `Papers.arxiv_2609_07227.biquadraticSosRankOf_doublySimpleForm_eq_totalEdges`
- `Papers.arxiv_2609_07227.limitedZarankiewicz`,
  `Papers.arxiv_2609_07227.exists_isAdmissibleLimited`,
  `Papers.arxiv_2609_07227.totalEdges_le_limitedZarankiewicz`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_le_iff`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_le_iff_of_card`,
  `Papers.arxiv_2609_07227.exists_isAdmissibleLimited_totalEdges_eq_limitedZarankiewicz`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_comm`,
  `Papers.arxiv_2609_07227.zarankiewicz_le_limitedZarankiewicz`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_le_maxBiquadraticSosRank`,
  `Papers.arxiv_2609_07227.zarankiewicz_le_limitedZarankiewicz_and_le_maxBiquadraticSosRank`
- `Papers.arxiv_2609_07227.completeIncidenceEdges1`,
  `Papers.arxiv_2609_07227.AugmentedBipartiteGraph.ofCompleteIncidence`,
  `Papers.arxiv_2609_07227.isRectFree_completeIncidenceEdges1`,
  `Papers.arxiv_2609_07227.card_completeIncidenceEdges1`,
  `Papers.arxiv_2609_07227.not_hasCond1_ofCompleteIncidence`,
  `Papers.arxiv_2609_07227.isAdmissibleLimited_ofCompleteIncidence_iff`,
  `Papers.arxiv_2609_07227.le_limitedZarankiewicz_of_ofCompleteIncidence`,
  `Papers.arxiv_2609_07227.exists_ofCompleteIncidence_of_isAdmissibleLimited`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_choose_two_le_iff`

## Source correspondence

All references below correspond to `arXiv:2609.07227v1`
(`New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`
):

- Section `\label{2}` (lines 162–171): `doublySimpleForm`,
  `biquadraticSosRankOf_doublySimpleForm_eq_totalEdges`,
  `zarankiewicz_le_limitedZarankiewicz_and_le_maxBiquadraticSosRank`.
- Definition `\label{D1}` (lines 190–192): `limitedZarankiewicz`, `limitedZarankiewicz_comm`,
  `exists_ofCompleteIncidence_of_isAdmissibleLimited`, `limitedZarankiewicz_choose_two_le_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07227

open SimpleGraph Finset MvPolynomial Optimization.SumOfSquares
open scoped RealInnerProductSpace

/-! ### 1. Doubly Simple Biquadratic Form $P_G(\mathbf{x}, \mathbf{y})$ and Exact SOS Rank -/

section DoublySimpleForm

variable {S T : Type*}

/-- Elementary bilinear monomial `x_i y_j` associated with a cell `c = (i, j) : S × T`. -/
noncomputable def cellBilinearPoly (c : S × T) : MvPolynomial (S ⊕ T) ℝ :=
  MvPolynomial.X (Sum.inl c.1) * MvPolynomial.X (Sum.inr c.2)

/-- Definitional unfolding of `cellBilinearPoly`. -/
theorem cellBilinearPoly_def (c : S × T) :
    cellBilinearPoly c = MvPolynomial.X (Sum.inl c.1) * MvPolynomial.X (Sum.inr c.2) := rfl

/-- Bilinear square `(x_i y_j + x_k y_l)^2` canonically associated with `e : TwoEdge S T`. -/
noncomputable def twoEdgeSqPoly (e : TwoEdge S T) : MvPolynomial (S ⊕ T) ℝ :=
  Sym2.lift ⟨fun c₁ c₂ ↦ (cellBilinearPoly c₁ + cellBilinearPoly c₂) ^ 2,
    fun c₁ c₂ ↦ by dsimp only; rw [add_comm]⟩ e.1

/-- Definitional unfolding of `twoEdgeSqPoly`. -/
theorem twoEdgeSqPoly_def (e : TwoEdge S T) :
    twoEdgeSqPoly e = Sym2.lift ⟨fun c₁ c₂ ↦ (cellBilinearPoly c₁ + cellBilinearPoly c₂) ^ 2,
      fun c₁ c₂ ↦ by dsimp only; rw [add_comm]⟩ e.1 := rfl

@[simp, grind =] theorem twoEdgeSqPoly_mkOfNe {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    twoEdgeSqPoly (TwoEdge.mkOfNe h) = (cellBilinearPoly c₁ + cellBilinearPoly c₂) ^ 2 := rfl

/-- Evaluation of `twoEdgeSqPoly e` on any unordered pair representation `e.1 = s(c₁, c₂)`. -/
theorem twoEdgeSqPoly_of_eq {e : TwoEdge S T} {c₁ c₂ : S × T} (he : e.1 = s(c₁, c₂)) :
    twoEdgeSqPoly e = (cellBilinearPoly c₁ + cellBilinearPoly c₂) ^ 2 := by
  rw [twoEdgeSqPoly_def, he, Sym2.lift_mk]

/-- The doubly simple biquadratic form
`P_G(x, y) = ∑_{(i, j) ∈ E₁} x_i^2 y_j^2 + ∑_{{c₁, c₂} ∈ E₂} (x_{i₁} y_{j₁} + x_{i₂} y_{j₂})^2`. -/
noncomputable def AugmentedBipartiteGraph.doublySimpleForm
    (G : AugmentedBipartiteGraph S T) : MvPolynomial (S ⊕ T) ℝ :=
  (∑ c ∈ G.edges1, cellBilinearPoly c ^ 2) + (∑ e ∈ G.edges2, twoEdgeSqPoly e)

/-- Definitional unfolding of `AugmentedBipartiteGraph.doublySimpleForm`. -/
theorem AugmentedBipartiteGraph.doublySimpleForm_def (G : AugmentedBipartiteGraph S T) :
    G.doublySimpleForm =
      (∑ c ∈ G.edges1, cellBilinearPoly c ^ 2) + (∑ e ∈ G.edges2, twoEdgeSqPoly e) := rfl

private lemma exists_sum_sq_doublySimpleForm (G : AugmentedBipartiteGraph S T) :
    ∃ f : Fin G.totalEdges → MvPolynomial (S ⊕ T) ℝ,
      (∀ p, IsBilinearFormPoly (f p)) ∧ G.doublySimpleForm = ∑ p, f p ^ 2 := by
  classical
  let eqv : ↥G.edges1 ⊕ ↥G.edges2 ≃ Fin G.totalEdges :=
    (G.edges1.equivFin.sumCongr G.edges2.equivFin).trans finSumFinEquiv
  let g : ↥G.edges1 ⊕ ↥G.edges2 → MvPolynomial (S ⊕ T) ℝ
    | .inl c => cellBilinearPoly c.1
    | .inr e =>
      let p := Classical.choose (Quot.exists_rep e.1.1)
      cellBilinearPoly p.1 + cellBilinearPoly p.2
  refine ⟨fun q ↦ g (eqv.symm q), fun q ↦ ?_, ?_⟩
  · dsimp only
    rcases eqv.symm q with c | e
    · exact isBilinearFormPoly_X_inl_mul_X_inr c.1.1 c.1.2
    · exact (isBilinearFormPoly_X_inl_mul_X_inr _ _).add
        (isBilinearFormPoly_X_inl_mul_X_inr _ _)
  · rw [Equiv.sum_comp eqv.symm (fun x ↦ (g x) ^ 2), Fintype.sum_sum_type,
      AugmentedBipartiteGraph.doublySimpleForm_def]
    congr 1
    · exact (Finset.sum_coe_sort G.edges1 (fun c ↦ cellBilinearPoly c ^ 2)).symm
    · rw [← Finset.sum_coe_sort G.edges2 twoEdgeSqPoly]
      exact Finset.sum_congr rfl fun e _ ↦
        twoEdgeSqPoly_of_eq (Classical.choose_spec (Quot.exists_rep e.1.1)).symm

/-- For every augmented bipartite graph `G`, `G.doublySimpleForm` is an SOS biquadratic form. -/
theorem isSOSBiquadratic_doublySimpleForm (G : AugmentedBipartiteGraph S T) :
    IsSOSBiquadratic G.doublySimpleForm :=
  let ⟨f, hf, hsum⟩ := exists_sum_sq_doublySimpleForm G
  isSOSBiquadratic_iff_exists_bilinear_sum_sq.mpr ⟨G.totalEdges, f, hf, hsum⟩

/-- Upper bound `biquadraticSosRankOf G.doublySimpleForm ≤ G.totalEdges`. -/
theorem biquadraticSosRankOf_doublySimpleForm_le (G : AugmentedBipartiteGraph S T) :
    biquadraticSosRankOf G.doublySimpleForm ≤ G.totalEdges :=
  let ⟨_, hf, hsum⟩ := exists_sum_sq_doublySimpleForm G
  biquadraticSosRankOf_le_of_eq_sum_sq hf hsum

private lemma poly_coeff_add (p q : MvPolynomial (S ⊕ T) ℝ) (d : (S ⊕ T) →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by simp

private lemma cellBilinearPoly_sq_eq_monomial (c : S × T) :
    cellBilinearPoly c ^ 2 = monomial (biquadMonomial c.1 c.1 c.2 c.2) 1 := by
  have hc : cellBilinearPoly c = monomial (bilinearMonomial c.1 c.2) 1 := by
    rw [cellBilinearPoly_def, X, X, monomial_mul_monomial, mul_one, bilinearMonomial_def]
  rw [sq, hc, monomial_mul_monomial, mul_one, bilinearMonomial_add_bilinearMonomial]

private lemma twoEdgeSqPoly_eq_monomial_sum {c₁ c₂ : S × T} (h : c₁ ≠ c₂) :
    twoEdgeSqPoly (TwoEdge.mkOfNe h) =
      monomial (biquadMonomial c₁.1 c₁.1 c₁.2 c₁.2) 1 +
        monomial (biquadMonomial c₁.1 c₂.1 c₁.2 c₂.2) 2 +
        monomial (biquadMonomial c₂.1 c₂.1 c₂.2 c₂.2) 1 := by
  have hc : ∀ d : S × T, cellBilinearPoly d = monomial (bilinearMonomial d.1 d.2) 1 := fun d ↦ by
    rw [cellBilinearPoly_def, X, X, monomial_mul_monomial, mul_one, bilinearMonomial_def]
  rw [twoEdgeSqPoly_mkOfNe, add_sq, cellBilinearPoly_sq_eq_monomial,
    cellBilinearPoly_sq_eq_monomial]
  congr 2
  rw [mul_assoc, hc, hc, monomial_mul_monomial, mul_one, bilinearMonomial_add_bilinearMonomial,
    ← map_ofNat C 2, C_mul_monomial, mul_one]

private lemma coeff_diag_doublySimpleForm [DecidableEq S] [DecidableEq T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) (i : S) (j : T) :
    G.doublySimpleForm.coeff (biquadMonomial i i j j) = if G.IsOccupied (i, j) then 1 else 0 := by
  have hc1 : ∀ c : S × T,
      (cellBilinearPoly c ^ 2).coeff (biquadMonomial i i j j) = if c = (i, j) then 1 else 0 := by
    intro ⟨a, b⟩
    rw [cellBilinearPoly_sq_eq_monomial, coeff_monomial]
    have heq : biquadMonomial a a b b = biquadMonomial i i j j ↔ (a, b) = (i, j) := by
      rw [biquadMonomial_eq_iff, Prod.mk.injEq]; simp
    simp [heq]
  have hc2 : ∀ e : TwoEdge S T,
      (twoEdgeSqPoly e).coeff (biquadMonomial i i j j) = if (i, j) ∈ e.1 then 1 else 0 := by
    intro e
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne, rfl⟩ := TwoEdge.exists_mkOfNe e
    rw [twoEdgeSqPoly_eq_monomial_sum hne, poly_coeff_add, poly_coeff_add,
      coeff_monomial, coeff_monomial, coeff_monomial]
    have h1 : biquadMonomial a₁ a₁ b₁ b₁ = biquadMonomial i i j j ↔ (a₁, b₁) = (i, j) := by
      rw [biquadMonomial_eq_iff, Prod.mk.injEq]; simp
    have hm : biquadMonomial a₁ a₂ b₁ b₂ ≠ biquadMonomial i i j j := by
      rw [ne_eq, biquadMonomial_eq_iff]
      rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact hne rfl
    have h2 : biquadMonomial a₂ a₂ b₂ b₂ = biquadMonomial i i j j ↔ (a₂, b₂) = (i, j) := by
      rw [biquadMonomial_eq_iff, Prod.mk.injEq]; simp
    simp only [h1, hm, ↓reduceIte, add_zero, h2, TwoEdge.mem_mkOfNe_iff]
    simp_rw [eq_comm (a := (i, j))]
    by_cases eq1 : (a₁, b₁) = (i, j) <;> by_cases eq2 : (a₂, b₂) = (i, j)
    · exact absurd (eq1.trans eq2.symm) hne
    all_goals simp [eq1, eq2]
  rw [AugmentedBipartiteGraph.doublySimpleForm_def, poly_coeff_add, coeff_sum, coeff_sum]
  simp_rw [hc1, hc2]
  split_ifs with hocc
  · rcases hocc with h1 | ⟨e₀, he₀, hm₀⟩
    · have hs2 : ∑ e ∈ G.edges2, (if (i, j) ∈ e.1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hm ↦ absurd h1 (hS.1 e he _ hm)
      simp [h1, hs2]
    · have hs1 : ∑ c ∈ G.edges1, (if c = (i, j) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun c hc ↦
          ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hc) (hS.1 e₀ he₀ _ hm₀)
      have hs2 : ∑ e ∈ G.edges2, (if (i, j) ∈ e.1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single e₀]
        · simp [hm₀]
        · exact fun e he hne ↦ ite_eq_right_iff.mpr fun hm ↦
            absurd hm (hS.2 e₀ he₀ e he hne.symm _ hm₀)
        · exact fun hnot ↦ absurd he₀ hnot
      rw [hs1, hs2, zero_add]
  · rw [AugmentedBipartiteGraph.isOccupied_iff, not_or, not_exists] at hocc
    have hs1 : ∑ c ∈ G.edges1, (if c = (i, j) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hc) hocc.1
    have hs2 : ∑ e ∈ G.edges2, (if (i, j) ∈ e.1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hm ↦ absurd ⟨he, hm⟩ (hocc.2 e)
    rw [hs1, hs2, add_zero]

private lemma coeff_offdiag_doublySimpleForm [DecidableEq S] [DecidableEq T]
    (G : AugmentedBipartiteGraph S T) {i₁ i₂ : S} {j₁ j₂ : T} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    G.doublySimpleForm.coeff (biquadMonomial i₁ i₂ j₁ j₂) =
      ∑ e ∈ G.edges2,
        if e.1 = s((i₁, j₁), (i₂, j₂)) ∨ e.1 = s((i₁, j₂), (i₂, j₁)) then 2 else 0 := by
  rw [AugmentedBipartiteGraph.doublySimpleForm_def, poly_coeff_add, coeff_sum, coeff_sum]
  have hs1 : ∑ c ∈ G.edges1, (cellBilinearPoly c ^ 2).coeff (biquadMonomial i₁ i₂ j₁ j₂) = 0 := by
    refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
    rw [cellBilinearPoly_sq_eq_monomial, coeff_monomial]
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    rw [biquadMonomial_eq_iff] at heq
    rcases heq with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact absurd rfl hne
  rw [hs1, zero_add]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hcne, rfl⟩ := TwoEdge.exists_mkOfNe e
  rw [twoEdgeSqPoly_eq_monomial_sum hcne, poly_coeff_add, poly_coeff_add,
    coeff_monomial, coeff_monomial, coeff_monomial]
  have hd1 : biquadMonomial a₁ a₁ b₁ b₁ ≠ biquadMonomial i₁ i₂ j₁ j₂ := by
    rw [ne_eq, biquadMonomial_eq_iff]
    rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact hne rfl
  have hd2 : biquadMonomial a₂ a₂ b₂ b₂ ≠ biquadMonomial i₁ i₂ j₁ j₂ := by
    rw [ne_eq, biquadMonomial_eq_iff]
    rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact hne rfl
  have hmid : biquadMonomial a₁ a₂ b₁ b₂ = biquadMonomial i₁ i₂ j₁ j₂ ↔
      s((a₁, b₁), (a₂, b₂)) = s((i₁, j₁), (i₂, j₂)) ∨
        s((a₁, b₁), (a₂, b₂)) = s((i₁, j₂), (i₂, j₁)) := by
    rw [biquadMonomial_eq_iff, Sym2.eq_iff, Sym2.eq_iff]; simp only [Prod.mk.injEq]; tauto
  simp only [hd1, hd2, ↓reduceIte, zero_add, add_zero, hmid]; rfl

private lemma sum_edges2_eq_sym2 [DecidableEq S] [DecidableEq T]
    (G : AugmentedBipartiteGraph S T) (z : Sym2 (S × T)) :
    (∑ e ∈ G.edges2, if e.1 = z then (2 : ℝ) else 0) =
      if ∃ e ∈ G.edges2, e.1 = z then 2 else 0 := by
  split_ifs with hz
  · obtain ⟨e₀, he₀, rfl⟩ := hz
    rw [Finset.sum_eq_single e₀]
    · simp
    · exact fun e _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne
    · exact fun hnot ↦ absurd he₀ hnot
  · exact Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨e, he, h⟩ hz

private noncomputable def cellVec {r : ℕ} (B : Fin r → Matrix S T ℝ) (c : S × T) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun p : Fin r ↦ B p c.1 c.2)

private lemma inner_cellVec {r : ℕ} (B : Fin r → Matrix S T ℝ) (c₁ c₂ : S × T) :
    ⟪cellVec B c₁, cellVec B c₂⟫ = ∑ p : Fin r, B p c₁.1 c₁.2 * B p c₂.1 c₂.2 := by
  simp [cellVec, PiLp.inner_apply, mul_comm]

private lemma cellVec_inner_self_of_isOccupied [Fintype S] [Fintype T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {c : S × T} (hc : G.IsOccupied c) :
    ⟪cellVec B c, cellVec B c⟫ = 1 := by
  classical
  rw [inner_cellVec]; simp_rw [← sq]
  rw [← coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq B c.1 c.2, ← hB,
    coeff_diag_doublySimpleForm hS c.1 c.2]
  simp [hc]

private lemma cellVec_eq_zero_of_not_isOccupied [Fintype S] [Fintype T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {c : S × T} (hc : ¬ G.IsOccupied c) :
    cellVec B c = 0 := by
  classical
  apply inner_self_eq_zero (𝕜 := ℝ).mp
  rw [inner_cellVec]; simp_rw [← sq]
  rw [← coeff_biquadMonomial_diag_sum_bilinearFormPoly_sq B c.1 c.2, ← hB,
    coeff_diag_doublySimpleForm hS c.1 c.2]
  simp [hc]

private lemma cellVec_inner_same_row [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (G : AugmentedBipartiteGraph S T) {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    (i : S) {j₁ j₂ : T} (hj : j₁ ≠ j₂) :
    ⟪cellVec B (i, j₁), cellVec B (i, j₂)⟫ =
      if ∃ e ∈ G.edges2, e.1 = s((i, j₁), (i, j₂)) then 1 else 0 := by
  have h1 := coeff_biquadMonomial_same_row_sum_bilinearFormPoly_sq B i hj
  rw [← hB, coeff_offdiag_doublySimpleForm G (fun h ↦ hj (Prod.mk.inj h).2)] at h1
  have hsym : s((i, j₂), (i, j₁)) = s((i, j₁), (i, j₂)) := Sym2.eq_swap
  simp_rw [hsym, or_self] at h1
  rw [sum_edges2_eq_sym2] at h1
  rw [inner_cellVec]; dsimp only
  split_ifs with hex <;> simp only [hex, ↓reduceIte] at h1 <;> linarith

private lemma cellVec_inner_same_col [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (G : AugmentedBipartiteGraph S T) {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) (j : T) :
    ⟪cellVec B (i₁, j), cellVec B (i₂, j)⟫ =
      if ∃ e ∈ G.edges2, e.1 = s((i₁, j), (i₂, j)) then 1 else 0 := by
  have h1 := coeff_biquadMonomial_same_col_sum_bilinearFormPoly_sq B hi j
  rw [← hB, coeff_offdiag_doublySimpleForm G (fun h ↦ hi (Prod.mk.inj h).1)] at h1
  simp_rw [or_self] at h1
  rw [sum_edges2_eq_sym2] at h1
  rw [inner_cellVec]; dsimp only
  split_ifs with hex <;> simp only [hex, ↓reduceIte] at h1 <;> linarith

private lemma cellVec_inner_nondeg [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (G : AugmentedBipartiteGraph S T) {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) {j₁ j₂ : T} (hj : j₁ ≠ j₂) :
    ⟪cellVec B (i₁, j₁), cellVec B (i₂, j₂)⟫ + ⟪cellVec B (i₁, j₂), cellVec B (i₂, j₁)⟫ =
      (if ∃ e ∈ G.edges2, e.1 = s((i₁, j₁), (i₂, j₂)) then 1 else 0) +
      (if ∃ e ∈ G.edges2, e.1 = s((i₁, j₂), (i₂, j₁)) then 1 else 0) := by
  have h1 := coeff_biquadMonomial_nondeg_sum_bilinearFormPoly_sq B hi hj
  rw [← hB, coeff_offdiag_doublySimpleForm G (fun h ↦ hi (Prod.mk.inj h).1)] at h1
  have hdisj : s((i₁, j₁), (i₂, j₂)) ≠ s((i₁, j₂), (i₂, j₁)) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hj (Prod.mk.inj h).2
    · exact hi (Prod.mk.inj h).1
  have hsplit :
      (∑ e ∈ G.edges2,
        if e.1 = s((i₁, j₁), (i₂, j₂)) ∨ e.1 = s((i₁, j₂), (i₂, j₁)) then (2 : ℝ) else 0) =
      (∑ e ∈ G.edges2, if e.1 = s((i₁, j₁), (i₂, j₂)) then (2 : ℝ) else 0) +
      (∑ e ∈ G.edges2, if e.1 = s((i₁, j₂), (i₂, j₁)) then (2 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases ha : e.1 = s((i₁, j₁), (i₂, j₂))
    · rw [ha]; simp [hdisj]
    · by_cases hb : e.1 = s((i₁, j₂), (i₂, j₁))
      · rw [hb]; simp [hdisj.symm]
      · simp [ha, hb]
  rw [hsplit, sum_edges2_eq_sym2, sum_edges2_eq_sym2] at h1
  rw [inner_cellVec, inner_cellVec]; dsimp only
  split_ifs with hx hy hy <;> simp only [hx, hy, ↓reduceIte] at h1 <;> linarith

private lemma cellVec_eq_of_mem_edges2 [Fintype S] [Fintype T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) (hC2 : ¬ G.HasCond2)
    {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {e : TwoEdge S T} (he : e ∈ G.edges2) {c₁ c₂ : S × T} (heq : e.1 = s(c₁, c₂)) :
    cellVec B c₁ = cellVec B c₂ := by
  classical
  rcases c₁ with ⟨i, j⟩
  rcases c₂ with ⟨k, l⟩
  have hne : (i, j) ≠ (k, l) := fun h ↦ e.2 (heq ▸ Sym2.mk_isDiag_iff.mpr h)
  have hu1 := cellVec_inner_self_of_isOccupied hS hB (Or.inr ⟨e, he, heq ▸ Sym2.mem_mk_left _ _⟩)
  have hu2 := cellVec_inner_self_of_isOccupied hS hB (Or.inr ⟨e, he, heq ▸ Sym2.mem_mk_right _ _⟩)
  have hinner : ⟪cellVec B (i, j), cellVec B (k, l)⟫ = 1 := by
    by_cases hik : i = k
    · subst hik
      rw [cellVec_inner_same_row G hB i (fun h ↦ hne (Prod.ext rfl h)),
        ite_eq_left_iff.mpr fun hno ↦ absurd ⟨e, he, heq⟩ hno]
    · by_cases hjl : j = l
      · subst hjl
        rw [cellVec_inner_same_col G hB hik j,
          ite_eq_left_iff.mpr fun hno ↦ absurd ⟨e, he, heq⟩ hno]
      · have hnot_opp : ¬ (G.IsOccupied (i, l) ∧ G.IsOccupied (k, j)) :=
          fun ⟨hil, hkj⟩ ↦ hC2 ⟨e, he, i, k, j, l, heq, hik, hjl, hil, hkj⟩
        have hno_comp : ¬ ∃ e' ∈ G.edges2, e'.1 = s((i, l), (k, j)) :=
          fun ⟨e', he', heq'⟩ ↦ hnot_opp
            ⟨Or.inr ⟨e', he', heq' ▸ Sym2.mem_mk_left _ _⟩,
              Or.inr ⟨e', he', heq' ▸ Sym2.mem_mk_right _ _⟩⟩
        have hzero_opp : ⟪cellVec B (i, l), cellVec B (k, j)⟫ = 0 := by
          by_cases hil : G.IsOccupied (i, l)
          · rw [cellVec_eq_zero_of_not_isOccupied hS hB (fun h ↦ hnot_opp ⟨hil, h⟩),
              inner_zero_right]
          · rw [cellVec_eq_zero_of_not_isOccupied hS hB hil, inner_zero_left]
        have hnd := cellVec_inner_nondeg G hB hik hjl
        rw [ite_eq_left_iff.mpr fun hno ↦ absurd ⟨e, he, heq⟩ hno,
          ite_eq_right_iff.mpr fun h ↦ absurd h hno_comp, hzero_opp] at hnd
        linarith
  apply sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (cellVec B (i, j)) (cellVec B (k, l)), hu1, hu2, hinner]
  ring

private lemma cellVec_inner_eq_zero_of_corner_mem_edges2 [Fintype S] [Fintype T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) (hC2 : ¬ G.HasCond2) (hC3 : ¬ G.HasCond3)
    {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {i k : S} {j l : T} (hik : i ≠ k) (hjl : j ≠ l)
    (hkl : G.IsOccupied (k, l)) (hil : G.IsOccupied (i, l)) (hkj : G.IsOccupied (k, j))
    (hno : ∀ e' ∈ G.edges2, e'.1 ≠ s((i, j), (k, l)))
    {e : TwoEdge S T} (he : e ∈ G.edges2) (hmem : (i, j) ∈ e.1) :
    ⟪cellVec B (i, j), cellVec B (k, l)⟫ = 0 := by
  classical
  let pq : S × T := Sym2.Mem.other hmem
  have heq : e.1 = s((i, j), pq) := (Sym2.other_spec hmem).symm
  have hpq_ne_ij : pq ≠ (i, j) := Sym2.other_ne e.2 hmem
  have hpq_ne_kl : pq ≠ (k, l) := fun h ↦ hno e he (h ▸ heq)
  rcases pq with ⟨p, q⟩
  rw [cellVec_eq_of_mem_edges2 hS hC2 hB he heq]
  have hno_pq : ¬ ∃ e' ∈ G.edges2, e'.1 = s((p, q), (k, l)) := by
    rintro ⟨e', he', heq'⟩
    have hee' : e = e' := by
      by_contra hne_e
      exact hS.2 e he e' he' hne_e (p, q)
        (heq ▸ Sym2.mem_mk_right _ _) (heq' ▸ Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp (heq.symm.trans (hee' ▸ heq')) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpq_ne_ij h1.symm
    · exact hik (Prod.mk.inj h1).1
  by_cases hpk : p = k
  · subst hpk
    rw [cellVec_inner_same_row G hB p (fun h ↦ hpq_ne_kl (Prod.ext rfl h)),
      ite_eq_right_iff.mpr fun h ↦ absurd h hno_pq]
  · by_cases hql : q = l
    · subst hql
      rw [cellVec_inner_same_col G hB hpk q, ite_eq_right_iff.mpr fun h ↦ absurd h hno_pq]
    · have hnot_both : ¬ (G.IsOccupied (k, q) ∧ G.IsOccupied (p, l)) :=
        fun ⟨hkq, hpl⟩ ↦ hC3 ((G.hasCond3_iff).mpr
          ⟨e, he, i, p, k, j, q, l, heq, hik.symm, Ne.symm hpk, hjl.symm, Ne.symm hql,
            hkl, hkj, hkq, hil, hpl⟩)
      have hno_comp : ¬ ∃ e' ∈ G.edges2, e'.1 = s((p, l), (k, q)) :=
        fun ⟨e', he', heq'⟩ ↦ hnot_both
          ⟨Or.inr ⟨e', he', heq' ▸ Sym2.mem_mk_right _ _⟩,
            Or.inr ⟨e', he', heq' ▸ Sym2.mem_mk_left _ _⟩⟩
      have hzero_opp : ⟪cellVec B (p, l), cellVec B (k, q)⟫ = 0 := by
        by_cases hkq : G.IsOccupied (k, q)
        · rw [cellVec_eq_zero_of_not_isOccupied hS hB (fun h ↦ hnot_both ⟨hkq, h⟩),
            inner_zero_left]
        · rw [cellVec_eq_zero_of_not_isOccupied hS hB hkq, inner_zero_right]
      have hnd := cellVec_inner_nondeg G hB hpk hql
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno_pq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hno_comp, hzero_opp] at hnd
      linarith

private lemma cellVec_inner_eq_zero_of_unpaired [Fintype S] [Fintype T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) (hfree : ¬ G.HasGenC4)
    {r : ℕ} {B : Fin r → Matrix S T ℝ}
    (hB : G.doublySimpleForm = ∑ p : Fin r, (bilinearFormPoly (B p)) ^ 2)
    {c₁ c₂ : S × T} (hne : c₁ ≠ c₂) (hno : ∀ e ∈ G.edges2, e.1 ≠ s(c₁, c₂)) :
    ⟪cellVec B c₁, cellVec B c₂⟫ = 0 := by
  classical
  have hC1 : ¬ G.HasCond1 := fun h ↦ hfree (Or.inl h)
  have hC2 : ¬ G.HasCond2 := fun h ↦ hfree (Or.inr (Or.inl h))
  have hC3 : ¬ G.HasCond3 := fun h ↦ hfree (Or.inr (Or.inr h))
  rcases c₁ with ⟨i, j⟩
  rcases c₂ with ⟨k, l⟩
  have hno1 : ¬ ∃ e ∈ G.edges2, e.1 = s((i, j), (k, l)) := fun ⟨e, he, h⟩ ↦ hno e he h
  by_cases hij : G.IsOccupied (i, j)
  · by_cases hkl : G.IsOccupied (k, l)
    · by_cases hik : i = k
      · subst hik
        rw [cellVec_inner_same_row G hB i (fun h ↦ hne (Prod.ext rfl h)),
          ite_eq_right_iff.mpr fun h ↦ absurd h hno1]
      · by_cases hjl : j = l
        · subst hjl
          rw [cellVec_inner_same_col G hB hik j, ite_eq_right_iff.mpr fun h ↦ absurd h hno1]
        · have hno_comp : ∀ e' ∈ G.edges2, e'.1 ≠ s((i, l), (k, j)) :=
            fun e' he' heq' ↦ hC2 ⟨e', he', i, k, l, j, heq', hik, Ne.symm hjl, hij, hkl⟩
          have hno2 : ¬ ∃ e ∈ G.edges2, e.1 = s((i, l), (k, j)) := fun ⟨e, he, h⟩ ↦ hno_comp e he h
          by_cases hil : G.IsOccupied (i, l)
          · by_cases hkj : G.IsOccupied (k, j)
            · rcases (G.isOccupied_iff).mp hij with hij1 | ⟨e, he, hmem⟩
              · rcases (G.isOccupied_iff).mp hkl with hkl1 | ⟨e, he, hmem⟩
                · rcases (G.isOccupied_iff).mp hil with hil1 | ⟨e, he, hmem⟩
                  · rcases (G.isOccupied_iff).mp hkj with hkj1 | ⟨e, he, hmem⟩
                    · exact False.elim (hC1 ((G.hasCond1_iff_exists).mpr
                        ⟨i, k, j, l, hik, hjl, hij1, hil1, hkj1, hkl1⟩))
                    · have hzero : ⟪cellVec B (i, l), cellVec B (k, j)⟫ = 0 := by
                        rw [real_inner_comm]
                        exact cellVec_inner_eq_zero_of_corner_mem_edges2 hS hC2 hC3 hB
                          (Ne.symm hik) hjl hil hkl hij
                          (fun e' he' heq' ↦ hno_comp e' he' (heq'.trans Sym2.eq_swap))
                          he hmem
                      have hnd := cellVec_inner_nondeg G hB hik hjl
                      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
                        ite_eq_right_iff.mpr fun h ↦ absurd h hno2, hzero] at hnd
                      linarith
                  · have hzero : ⟪cellVec B (i, l), cellVec B (k, j)⟫ = 0 :=
                      cellVec_inner_eq_zero_of_corner_mem_edges2 hS hC2 hC3 hB
                        hik (Ne.symm hjl) hkj hij hkl hno_comp he hmem
                    have hnd := cellVec_inner_nondeg G hB hik hjl
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hno2, hzero] at hnd
                    linarith
                · rw [real_inner_comm]
                  exact cellVec_inner_eq_zero_of_corner_mem_edges2 hS hC2 hC3 hB
                    (Ne.symm hik) (Ne.symm hjl) hij hkj hil
                    (fun e' he' heq' ↦ hno e' he' (heq'.trans Sym2.eq_swap)) he hmem
              · exact cellVec_inner_eq_zero_of_corner_mem_edges2 hS hC2 hC3 hB
                  hik hjl hkl hil hkj hno he hmem
            · have hzero : ⟪cellVec B (i, l), cellVec B (k, j)⟫ = 0 := by
                rw [cellVec_eq_zero_of_not_isOccupied hS hB hkj, inner_zero_right]
              have hnd := cellVec_inner_nondeg G hB hik hjl
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hno2, hzero] at hnd
              linarith
          · have hzero : ⟪cellVec B (i, l), cellVec B (k, j)⟫ = 0 := by
              rw [cellVec_eq_zero_of_not_isOccupied hS hB hil, inner_zero_left]
            have hnd := cellVec_inner_nondeg G hB hik hjl
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hno2, hzero] at hnd
            linarith
    · rw [cellVec_eq_zero_of_not_isOccupied hS hB hkl, inner_zero_right]
  · rw [cellVec_eq_zero_of_not_isOccupied hS hB hij, inner_zero_left]

/-- Exact SOS Rank Theorem for doubly simple biquadratic forms: if `G` is a simple augmented
bipartite graph on finite parts `S` and `T` containing no generalized $C_4$-cycle, then
`biquadraticSosRankOf G.doublySimpleForm = G.totalEdges`. -/
theorem biquadraticSosRankOf_doublySimpleForm_eq_totalEdges [Finite S] [Finite T]
    {G : AugmentedBipartiteGraph S T} (hS : G.IsSimple) (hfree : ¬ G.HasGenC4) :
    biquadraticSosRankOf G.doublySimpleForm = G.totalEdges := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  refine le_antisymm (biquadraticSosRankOf_doublySimpleForm_le G) ?_
  have hcard : Fintype.card (↥G.edges1 ⊕ ↥G.edges2) = G.totalEdges := by
    rw [AugmentedBipartiteGraph.totalEdges_def]; simp
  rw [← hcard]
  refine card_le_biquadraticSosRankOf_of_orthonormal
    (isSOSBiquadratic_doublySimpleForm G) fun r B hB ↦ ?_
  let rep : ↥G.edges2 → S × T := fun e ↦ (Classical.choose (Quot.exists_rep e.1.1)).1
  have hrep_mem : ∀ e : ↥G.edges2, rep e ∈ e.1.1 := fun e ↦ by
    rw [← Classical.choose_spec (Quot.exists_rep e.1.1)]; exact Sym2.mem_mk_left _ _
  let cellOf : ↥G.edges1 ⊕ ↥G.edges2 → S × T
    | .inl c => c.1
    | .inr e => rep e
  have hcell_occ : ∀ x : ↥G.edges1 ⊕ ↥G.edges2, G.IsOccupied (cellOf x) := by
    rintro (c | e)
    · exact Or.inl c.2
    · exact Or.inr ⟨e.1, e.2, hrep_mem e⟩
  have hcell_unpaired : ∀ {x y : ↥G.edges1 ⊕ ↥G.edges2}, x ≠ y →
      cellOf x ≠ cellOf y ∧ ∀ e' ∈ G.edges2, e'.1 ≠ s(cellOf x, cellOf y) := by
    rintro (c₁ | e₁) (c₂ | e₂) hxy
    · exact ⟨fun h ↦ hxy (congrArg Sum.inl (Subtype.ext h)),
        fun e' he' heq' ↦ hS.1 e' he' c₁.1 (heq' ▸ Sym2.mem_mk_left _ _) c₁.2⟩
    · exact ⟨fun h : c₁.1 = rep e₂ ↦ hS.1 e₂.1 e₂.2 c₁.1 (h.symm ▸ hrep_mem e₂) c₁.2,
        fun e' he' heq' ↦ hS.1 e' he' c₁.1 (heq' ▸ Sym2.mem_mk_left _ _) c₁.2⟩
    · exact ⟨fun h : rep e₁ = c₂.1 ↦ hS.1 e₁.1 e₁.2 c₂.1 (h ▸ hrep_mem e₁) c₂.2,
        fun e' he' heq' ↦ hS.1 e' he' c₂.1 (heq' ▸ Sym2.mem_mk_right _ _) c₂.2⟩
    · have he_ne : e₁.1 ≠ e₂.1 := fun h ↦ hxy (congrArg Sum.inr (Subtype.ext h))
      refine ⟨fun h : rep e₁ = rep e₂ ↦
          hS.2 e₁.1 e₁.2 e₂.1 e₂.2 he_ne (rep e₁) (hrep_mem e₁) (h ▸ hrep_mem e₂),
        fun e' he' heq' ↦ ?_⟩
      have he1 : e' = e₁.1 := by
        by_contra hne1
        exact hS.2 e' he' e₁.1 e₁.2 hne1 (rep e₁) (heq' ▸ Sym2.mem_mk_left _ _) (hrep_mem e₁)
      have he2 : e' = e₂.1 := by
        by_contra hne2
        exact hS.2 e' he' e₂.1 e₂.2 hne2 (rep e₂) (heq' ▸ Sym2.mem_mk_right _ _) (hrep_mem e₂)
      exact he_ne (he1.symm.trans he2)
  refine ⟨fun x ↦ cellVec B (cellOf x), ?_⟩
  rw [orthonormal_iff_ite]
  intro x y
  split_ifs with hxy
  · subst hxy; exact cellVec_inner_self_of_isOccupied hS hB (hcell_occ x)
  · obtain ⟨hne, hno⟩ := hcell_unpaired hxy
    exact cellVec_inner_eq_zero_of_unpaired hS hfree hB hne hno

end DoublySimpleForm

/-! ### 2. Limited Augmented Zarankiewicz Number and Complete-Incidence Helper -/

section LimitedZarankiewicz

/-- The limited augmented Zarankiewicz number $z_L(m, n)$, defined as the maximum of
`G.totalEdges` over all admissible limited augmented bipartite graphs `G` on `Fin m` and `Fin n`. -/
noncomputable def limitedZarankiewicz (m n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : AugmentedBipartiteGraph (Fin m) (Fin n) ↦
    G.IsAdmissibleLimited).sup AugmentedBipartiteGraph.totalEdges

/-- Unfolding formula for `limitedZarankiewicz` independent of the decidability instance on
`IsAdmissibleLimited`. -/
theorem limitedZarankiewicz_def (m n : ℕ)
    [DecidablePred (AugmentedBipartiteGraph.IsAdmissibleLimited (S := Fin m) (T := Fin n))] :
    limitedZarankiewicz m n =
      (Finset.univ.filter fun G : AugmentedBipartiteGraph (Fin m) (Fin n) ↦
        G.IsAdmissibleLimited).sup AugmentedBipartiteGraph.totalEdges := by
  rw [limitedZarankiewicz]; congr 1; ext G; simp

private lemma exists_admissible_with_empty_edges2_of_pos {m n : ℕ}
    (hpos : 0 < zarankiewicz m n 2 2) :
    ∃ G : AugmentedBipartiteGraph (Fin m) (Fin n),
      G.IsAdmissibleLimited ∧ G.edges2 = ∅ ∧ G.totalEdges = zarankiewicz m n 2 2 := by
  classical
  have hlt : zarankiewicz m n 2 2 - 1 < zarankiewicz m n 2 2 := Nat.sub_lt hpos zero_lt_one
  obtain ⟨H, _, hH, hfree, hgt⟩ :=
    (lt_zarankiewicz_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin 2) (Fintype.card_fin 2) (zarankiewicz m n 2 2 - 1)).mp hlt
  have hle :=
    (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin 2) (Fintype.card_fin 2) (zarankiewicz m n 2 2)).mp le_rfl hH hfree
  have hHcard : #H.edgeFinset = zarankiewicz m n 2 2 := by omega
  let E₁ : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun p : Fin m × Fin n ↦ H.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsub : E₁ ⊆ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :=
    fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let iso : E₁.bipartiteGraph Finset.univ Finset.univ ≃g H := {
    toEquiv := (Equiv.subtypeUnivEquiv Finset.mem_univ).sumCongr
      (Equiv.subtypeUnivEquiv Finset.mem_univ)
    map_rel_iff' := fun {x y} ↦ by
      rcases x with i | j <;> rcases y with i' | j'
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.subtypeUnivEquiv_apply,
          Finset.bipartiteGraph_adj_inl_inl, iff_false]
        exact fun hadj ↦ by have hc := hH hadj; simp [completeBipartiteGraph_adj] at hc
      · simp [E₁]
      · simp [E₁, H.adj_comm]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.subtypeUnivEquiv_apply,
          Finset.bipartiteGraph_adj_inr_inr, iff_false]
        exact fun hadj ↦ by have hc := hH hadj; simp [completeBipartiteGraph_adj] at hc
  }
  have hE₁_rect : E₁.IsRectFree :=
    (Finset.free_completeBipartiteGraph_two_two_bipartiteGraph_iff hsub).mp
      ((free_congr Iso.refl iso.symm).mp hfree)
  have hE₁_card : #E₁ = zarankiewicz m n 2 2 := by
    rw [← Finset.card_edgeFinset_bipartiteGraph hsub, iso.card_edgeFinset_eq, hHcard]
  refine ⟨⟨E₁, ∅⟩, ⟨⟨hE₁_rect, by simpa [Fintype.card_fin] using hE₁_card,
    by rw [AugmentedBipartiteGraph.isSimple_def]; simp⟩, ?_⟩, rfl,
    by rw [AugmentedBipartiteGraph.totalEdges_def]; simp [hE₁_card]⟩
  rintro (h1 | ⟨e, he, _⟩ | ⟨e, he, _⟩)
  · exact h1 hE₁_rect
  · exact Finset.notMem_empty e he
  · exact Finset.notMem_empty e he

private lemma exists_admissible_with_empty_edges2 (m n : ℕ) :
    ∃ G : AugmentedBipartiteGraph (Fin m) (Fin n),
      G.IsAdmissibleLimited ∧ G.edges2 = ∅ ∧ G.totalEdges = zarankiewicz m n 2 2 := by
  by_cases hz : zarankiewicz m n 2 2 = 0
  · refine ⟨⟨∅, ∅⟩, ⟨⟨Finset.isRectFree_empty, by simp [hz],
      by rw [AugmentedBipartiteGraph.isSimple_def]; simp⟩, ?_⟩, rfl,
      by rw [AugmentedBipartiteGraph.totalEdges_def]; simp [hz]⟩
    rintro (h1 | ⟨e, he, _⟩ | ⟨e, he, _⟩)
    · exact h1 Finset.isRectFree_empty
    · exact Finset.notMem_empty e he
    · exact Finset.notMem_empty e he
  · exact exists_admissible_with_empty_edges2_of_pos (Nat.pos_of_ne_zero hz)

/-- For all `m, n : ℕ`, there exists an admissible limited augmented bipartite graph on `Fin m` and
`Fin n`. -/
theorem exists_isAdmissibleLimited (m n : ℕ) :
    ∃ G : AugmentedBipartiteGraph (Fin m) (Fin n), G.IsAdmissibleLimited :=
  let ⟨G, hG, _, _⟩ := exists_admissible_with_empty_edges2 m n
  ⟨G, hG⟩

/-- Every admissible limited augmented bipartite graph `G` on finite parts `S` and `T` with
`Fintype.card S = m` and `Fintype.card T = n` satisfies `G.totalEdges ≤ limitedZarankiewicz m n`. -/
theorem totalEdges_le_limitedZarankiewicz {S T : Type*} [Fintype S] [Fintype T] {m n : ℕ}
    (hm : Fintype.card S = m) (hn : Fintype.card T = n)
    {G : AugmentedBipartiteGraph S T} (hG : G.IsAdmissibleLimited) :
    G.totalEdges ≤ limitedZarankiewicz m n := by
  classical
  let eS : S ≃ Fin m := Fintype.equivFinOfCardEq hm
  let eT : T ≃ Fin n := Fintype.equivFinOfCardEq hn
  let G' := AugmentedBipartiteGraph.map eS eT G
  rw [← G.totalEdges_map eS eT, limitedZarankiewicz_def]
  exact Finset.le_sup (f := AugmentedBipartiteGraph.totalEdges)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ G', (G.isAdmissibleLimited_map eS eT).mpr hG⟩)

/-- Upper-bound characterization of `limitedZarankiewicz m n` on `Fin m` and `Fin n`. -/
theorem limitedZarankiewicz_le_iff {m n k : ℕ} :
    limitedZarankiewicz m n ≤ k ↔
      ∀ G : AugmentedBipartiteGraph (Fin m) (Fin n), G.IsAdmissibleLimited → G.totalEdges ≤ k := by
  classical
  rw [limitedZarankiewicz_def, Finset.sup_le_iff]; simp

/-- Upper-bound characterization of `limitedZarankiewicz m n` on arbitrary finite parts `S` and `T`
of cardinalities `m` and `n`. -/
theorem limitedZarankiewicz_le_iff_of_card {S T : Type*} [Fintype S] [Fintype T] {m n k : ℕ}
    (hm : Fintype.card S = m) (hn : Fintype.card T = n) :
    limitedZarankiewicz m n ≤ k ↔
      ∀ G : AugmentedBipartiteGraph S T, G.IsAdmissibleLimited → G.totalEdges ≤ k := by
  refine ⟨fun hk G hG ↦ (totalEdges_le_limitedZarankiewicz hm hn hG).trans hk, fun H ↦ ?_⟩
  rw [limitedZarankiewicz_le_iff]
  intro G' hG'
  let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq hm).symm
  let eT : Fin n ≃ T := (Fintype.equivFinOfCardEq hn).symm
  simpa using H (AugmentedBipartiteGraph.map eS eT G') ((G'.isAdmissibleLimited_map eS eT).mpr hG')

/-- For all `m, n : ℕ`, `limitedZarankiewicz m n` is attained by some admissible limited augmented
bipartite graph on `Fin m` and `Fin n`. -/
theorem exists_isAdmissibleLimited_totalEdges_eq_limitedZarankiewicz (m n : ℕ) :
    ∃ G : AugmentedBipartiteGraph (Fin m) (Fin n),
      G.IsAdmissibleLimited ∧ G.totalEdges = limitedZarankiewicz m n := by
  classical
  obtain ⟨G₀, hG₀⟩ := exists_isAdmissibleLimited m n
  let F := Finset.univ.filter fun G : AugmentedBipartiteGraph (Fin m) (Fin n) ↦
    G.IsAdmissibleLimited
  obtain ⟨G, hGF, hsup⟩ := Finset.exists_mem_eq_sup F
    ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ G₀, hG₀⟩⟩ AugmentedBipartiteGraph.totalEdges
  rw [limitedZarankiewicz_def]; exact ⟨G, (Finset.mem_filter.mp hGF).2, hsup.symm⟩

private def swapTwoEdge {S T : Type*} : TwoEdge S T ↪ TwoEdge T S where
  toFun e := ⟨e.1.map (Equiv.prodComm S T),
    (Sym2.isDiag_map (Equiv.prodComm S T).injective).not.mpr e.2⟩
  inj' _ _ h := Subtype.ext (Sym2.map.injective (Equiv.prodComm S T).injective
    (congrArg Subtype.val h))

private def swapGraph {S T : Type*} (G : AugmentedBipartiteGraph S T) :
    AugmentedBipartiteGraph T S :=
  ⟨G.edges1.map (Equiv.prodComm S T).toEmbedding, G.edges2.map swapTwoEdge⟩

private lemma isOccupied_swapGraph {S T : Type*} (G : AugmentedBipartiteGraph S T) (c : S × T) :
    (swapGraph G).IsOccupied c.swap ↔ G.IsOccupied c := by
  refine or_congr (by simp [swapGraph]) ⟨fun ⟨e', he', hc⟩ ↦ ?_, fun ⟨e, he, hc⟩ ↦ ?_⟩
  · rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    rcases Sym2.mem_map.mp hc with ⟨d, hd, heq⟩
    exact ⟨e, he, (Equiv.prodComm S T).injective heq ▸ hd⟩
  · exact ⟨swapTwoEdge e, Finset.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨c, hc, rfl⟩⟩

private lemma isAdmissibleLimited_swapGraph {S T : Type*} [Fintype S] [Fintype T]
    {G : AugmentedBipartiteGraph S T} (hG : G.IsAdmissibleLimited) :
    (swapGraph G).IsAdmissibleLimited := by
  refine ⟨⟨hG.1.1.swap,
    by simp [swapGraph, hG.1.2.1, zarankiewicz_comm (Fintype.card S) (Fintype.card T) 2 2],
    ⟨fun e' he' c' hc' hm1 ↦ ?_, fun e₁' he₁' e₂' he₂' hne c' hc₁' hc₂' ↦ ?_⟩⟩, ?_⟩
  · rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    rcases Finset.mem_map.mp hm1 with ⟨c, hc1, rfl⟩
    rcases Sym2.mem_map.mp hc' with ⟨d, hd, heq⟩
    exact hG.1.2.2.1 e he d hd ((Equiv.prodComm S T).injective heq ▸ hc1)
  · rcases Finset.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
    rcases Sym2.mem_map.mp hc₁' with ⟨d₁, hd₁, rfl⟩
    rcases Sym2.mem_map.mp hc₂' with ⟨d₂, hd₂, heq⟩
    exact hG.1.2.2.2 e₁ he₁ e₂ he₂ (fun h ↦ hne (congrArg swapTwoEdge h)) d₁ hd₁
      ((Equiv.prodComm S T).injective heq ▸ hd₂)
  · rintro (h1 | ⟨e', he', j, l, i, k, heq, hjl, hik, o1, o2⟩ | h3)
    · exact h1 hG.1.1.swap
    · rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
      have heq' : e.1 = s((i, j), (k, l)) :=
        Sym2.map.injective (Equiv.prodComm S T).injective (by simpa [swapTwoEdge] using heq)
      exact hG.2 (Or.inr (Or.inl ⟨e, he, i, k, j, l, heq', hik, hjl,
        (isOccupied_swapGraph G (i, l)).mp o2, (isOccupied_swapGraph G (k, j)).mp o1⟩))
    · rw [AugmentedBipartiteGraph.hasCond3_iff] at h3
      obtain ⟨e', he', j, q, l, i, p, k, heq, hlj, hlq, hki, hkp, o1, o2, o3, o4, o5⟩ := h3
      rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
      have heq' : e.1 = s((i, j), (p, q)) :=
        Sym2.map.injective (Equiv.prodComm S T).injective (by simpa [swapTwoEdge] using heq)
      exact hG.2 (Or.inr (Or.inr ((G.hasCond3_iff).mpr ⟨e, he, i, p, k, j, q, l, heq',
        hki, hkp, hlj, hlq, (isOccupied_swapGraph G (k, l)).mp o1,
        (isOccupied_swapGraph G (k, j)).mp o4, (isOccupied_swapGraph G (k, q)).mp o5,
        (isOccupied_swapGraph G (i, l)).mp o2, (isOccupied_swapGraph G (p, l)).mp o3⟩)))

/-- Symmetry of the limited augmented Zarankiewicz number:
`limitedZarankiewicz m n = limitedZarankiewicz n m`. -/
theorem limitedZarankiewicz_comm (m n : ℕ) :
    limitedZarankiewicz m n = limitedZarankiewicz n m := by
  have hle : ∀ a b : ℕ, limitedZarankiewicz a b ≤ limitedZarankiewicz b a := fun a b ↦
    limitedZarankiewicz_le_iff.mpr fun G hG ↦ by
      have htot : G.totalEdges = (swapGraph G).totalEdges := by
        simp [swapGraph, AugmentedBipartiteGraph.totalEdges_def]
      exact htot ▸ totalEdges_le_limitedZarankiewicz (Fintype.card_fin b) (Fintype.card_fin a)
        (isAdmissibleLimited_swapGraph hG)
  exact le_antisymm (hle m n) (hle n m)

/-- Lower half of the fundamental inequality chain:
`zarankiewicz m n 2 2 ≤ limitedZarankiewicz m n`. -/
theorem zarankiewicz_le_limitedZarankiewicz (m n : ℕ) :
    zarankiewicz m n 2 2 ≤ limitedZarankiewicz m n := by
  obtain ⟨G, hG, -, htot⟩ := exists_admissible_with_empty_edges2 m n
  exact htot ▸ totalEdges_le_limitedZarankiewicz (Fintype.card_fin m) (Fintype.card_fin n) hG

/-- Upper half of the fundamental inequality chain:
`limitedZarankiewicz m n ≤ maxBiquadraticSosRank m n`. -/
theorem limitedZarankiewicz_le_maxBiquadraticSosRank (m n : ℕ) :
    limitedZarankiewicz m n ≤ Optimization.SumOfSquares.maxBiquadraticSosRank m n := by
  rw [limitedZarankiewicz_le_iff]
  intro G hG
  rw [← biquadraticSosRankOf_doublySimpleForm_eq_totalEdges hG.1.2.2 hG.2]
  exact Optimization.SumOfSquares.biquadraticSosRankOf_le_maxBiquadraticSosRank
    (isSOSBiquadratic_doublySimpleForm G)

/-- Fundamental inequality chain `zarankiewicz m n 2 2 ≤ limitedZarankiewicz m n` and
`limitedZarankiewicz m n ≤ maxBiquadraticSosRank m n` for `2 ≤ m` and `2 ≤ n`. -/
theorem zarankiewicz_le_limitedZarankiewicz_and_le_maxBiquadraticSosRank {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    zarankiewicz m n 2 2 ≤ limitedZarankiewicz m n ∧
      limitedZarankiewicz m n ≤ Optimization.SumOfSquares.maxBiquadraticSosRank m n := by
  have hpos : 0 < zarankiewicz m n 2 2 := by
    have h22 : 3 ≤ zarankiewicz m n 2 2 :=
      calc
        3 = zarankiewicz 2 2 2 2 := zarankiewicz_two_two_two_two.symm
        _ ≤ zarankiewicz m 2 2 2 := zarankiewicz_mono_left hm 2 (by decide) (by decide)
        _ ≤ zarankiewicz m n 2 2 := zarankiewicz_mono_right m hn (by decide) (by decide)
    omega
  obtain ⟨G, hG, -, htot⟩ := exists_admissible_with_empty_edges2_of_pos hpos
  exact ⟨htot ▸ totalEdges_le_limitedZarankiewicz (Fintype.card_fin m) (Fintype.card_fin n) hG,
    limitedZarankiewicz_le_maxBiquadraticSosRank m n⟩

end LimitedZarankiewicz

/-! ### 3. Complete-Incidence Augmentation Interface -/

section CompleteIncidenceAugmentation

/-- The finite $1$-edge set `{(e, v) ∈ CompleteEdge V × V | v ∈ e.1}` of the complete-graph
incidence bipartite graph on `V`. -/
def completeIncidenceEdges1 (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (CompleteEdge V × V) := Finset.univ.filter fun p ↦ p.2 ∈ p.1.1

/-- Definitional unfolding of `completeIncidenceEdges1`. -/
theorem completeIncidenceEdges1_def (V : Type*) [Fintype V] [DecidableEq V] :
    completeIncidenceEdges1 V = Finset.univ.filter fun p ↦ p.2 ∈ p.1.1 := rfl

@[simp, grind =] theorem mem_completeIncidenceEdges1 {V : Type*} [Fintype V] [DecidableEq V]
    {p : CompleteEdge V × V} : p ∈ completeIncidenceEdges1 V ↔ p.2 ∈ p.1.1 := by
  simp [completeIncidenceEdges1]

/-- Augmented bipartite graph on `CompleteEdge V` and `V` with $1$-edges `completeIncidenceEdges1 V`
and $2$-edges `E₂`. -/
def AugmentedBipartiteGraph.ofCompleteIncidence (V : Type*) [Fintype V] [DecidableEq V]
    (E₂ : Finset (TwoEdge (CompleteEdge V) V)) : AugmentedBipartiteGraph (CompleteEdge V) V :=
  ⟨completeIncidenceEdges1 V, E₂⟩

/-- Definitional unfolding of `AugmentedBipartiteGraph.ofCompleteIncidence`. -/
theorem AugmentedBipartiteGraph.ofCompleteIncidence_def (V : Type*) [Fintype V] [DecidableEq V]
    (E₂ : Finset (TwoEdge (CompleteEdge V) V)) :
    AugmentedBipartiteGraph.ofCompleteIncidence V E₂ = ⟨completeIncidenceEdges1 V, E₂⟩ := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.edges1_ofCompleteIncidence
    (V : Type*) [Fintype V] [DecidableEq V] (E₂ : Finset (TwoEdge (CompleteEdge V) V)) :
    (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).edges1 = completeIncidenceEdges1 V := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.edges2_ofCompleteIncidence
    (V : Type*) [Fintype V] [DecidableEq V] (E₂ : Finset (TwoEdge (CompleteEdge V) V)) :
    (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).edges2 = E₂ := rfl

@[simp, grind =] theorem AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence
    {V : Type*} [Fintype V] [DecidableEq V]
    (E₂ : Finset (TwoEdge (CompleteEdge V) V)) (c : CompleteEdge V × V) :
    (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).IsOccupied c ↔
      c.2 ∈ c.1.1 ∨ ∃ e ∈ E₂, c ∈ e.1 := by simp [AugmentedBipartiteGraph.isOccupied_iff]

/-- The complete-graph incidence $1$-edge set `completeIncidenceEdges1 V` is rectangle-free. -/
theorem isRectFree_completeIncidenceEdges1 (V : Type*) [Fintype V] [DecidableEq V] :
    (completeIncidenceEdges1 V).IsRectFree := fun _ _ _ _ he hv h11 h12 h21 h22 ↦
  he (Subtype.ext (Sym2.eq_of_ne_mem hv
    (mem_completeIncidenceEdges1.mp h11) (mem_completeIncidenceEdges1.mp h12)
    (mem_completeIncidenceEdges1.mp h21) (mem_completeIncidenceEdges1.mp h22)))

/-- `completeIncidenceEdges1 V` has cardinality `2 * (Fintype.card V).choose 2`. -/
@[simp] theorem card_completeIncidenceEdges1 (V : Type*) [Fintype V] [DecidableEq V] :
    #(completeIncidenceEdges1 V) = 2 * (Fintype.card V).choose 2 := by
  rw [completeIncidenceEdges1_def, Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ e : CompleteEdge V, (∑ v : V, if v ∈ e.1 then 1 else 0) = 2 := fun e ↦ by
    rw [← Finset.card_filter]
    have hfeq : (Finset.univ.filter fun v : V ↦ v ∈ e.1) = e.1.toFinset := by
      ext v; simp [Sym2.mem_toFinset]
    rw [hfeq]; exact Sym2.card_toFinset_of_not_isDiag e.1 e.2
  simp_rw [hrow]; rw [Finset.sum_const, Finset.card_univ, card_completeEdge, smul_eq_mul, mul_comm]

/-- No complete-incidence augmentation `ofCompleteIncidence V E₂` satisfies `HasCond1`. -/
@[simp] theorem not_hasCond1_ofCompleteIncidence (V : Type*) [Fintype V] [DecidableEq V]
    (E₂ : Finset (TwoEdge (CompleteEdge V) V)) :
    ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond1 :=
  not_not.mpr (isRectFree_completeIncidenceEdges1 V)

/-- `(ofCompleteIncidence V E₂).IsAdmissibleLimited` holds iff `IsSimple`, `¬ HasCond2`, and
`¬ HasCond3` hold. -/
theorem isAdmissibleLimited_ofCompleteIncidence_iff {V : Type*} [Fintype V] [DecidableEq V]
    (E₂ : Finset (TwoEdge (CompleteEdge V) V)) :
    (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).IsAdmissibleLimited ↔
      (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).IsSimple ∧
      ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond2 ∧
      ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond3 := by
  rw [AugmentedBipartiteGraph.isAdmissibleLimited_def, AugmentedBipartiteGraph.isLimited_def,
    AugmentedBipartiteGraph.hasGenC4_def, AugmentedBipartiteGraph.edges1_ofCompleteIncidence,
    card_completeIncidenceEdges1, card_completeEdge, zarankiewicz_choose_two_two_two]
  exact ⟨fun ⟨⟨_, _, hs⟩, hg⟩ ↦
      ⟨hs, fun h ↦ hg (Or.inr (Or.inl h)), fun h ↦ hg (Or.inr (Or.inr h))⟩,
    fun ⟨hs, h2, h3⟩ ↦ ⟨⟨isRectFree_completeIncidenceEdges1 V, rfl, hs⟩, by
      rintro (h1 | h2' | h3')
      exacts [not_hasCond1_ofCompleteIncidence V E₂ h1, h2 h2', h3 h3']⟩⟩

/-- Any `ofCompleteIncidence V E₂` satisfying `IsSimple`, `¬ HasCond2`, and `¬ HasCond3` yields
`2 * (Fintype.card V).choose 2 + #E₂ ≤ limitedZarankiewicz ((Fintype.card V).choose 2)
(Fintype.card V)`. -/
theorem le_limitedZarankiewicz_of_ofCompleteIncidence {V : Type*} [Fintype V] [DecidableEq V]
    {E₂ : Finset (TwoEdge (CompleteEdge V) V)}
    (hS : (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).IsSimple)
    (hC2 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond2)
    (hC3 : ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond3) :
    2 * (Fintype.card V).choose 2 + #E₂ ≤
      limitedZarankiewicz ((Fintype.card V).choose 2) (Fintype.card V) := by
  have hadm := (isAdmissibleLimited_ofCompleteIncidence_iff E₂).mpr ⟨hS, hC2, hC3⟩
  simpa [AugmentedBipartiteGraph.totalEdges_def] using
    totalEdges_le_limitedZarankiewicz (card_completeEdge V) rfl hadm

/-- Extremal-uniqueness reduction to complete-incidence augmentations: every admissible limited
augmented bipartite graph `G` on `S` and `V` with `Fintype.card S = (Fintype.card V).choose 2` is
mapped via a left-part equivalence `eL : S ≃ CompleteEdge V` to `ofCompleteIncidence V E₂`. -/
theorem exists_ofCompleteIncidence_of_isAdmissibleLimited {S V : Type*}
    [Fintype S] [Fintype V] [DecidableEq V]
    (hS : Fintype.card S = (Fintype.card V).choose 2)
    {G : AugmentedBipartiteGraph S V} (hG : G.IsAdmissibleLimited) :
    ∃ (eL : S ≃ CompleteEdge V) (E₂ : Finset (TwoEdge (CompleteEdge V) V)),
      AugmentedBipartiteGraph.map eL (Equiv.refl V) G =
        AugmentedBipartiteGraph.ofCompleteIncidence V E₂ := by
  classical
  have hsub : G.edges1 ⊆ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset V) :=
    fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let H := G.edges1.bipartiteGraph Finset.univ Finset.univ
  have hH := Finset.bipartiteGraph_le_completeBipartiteGraph G.edges1 Finset.univ Finset.univ
  have hfree := (Finset.free_completeBipartiteGraph_two_two_bipartiteGraph_iff hsub).mpr hG.1.1
  have hS' : Fintype.card ↥(Finset.univ : Finset S) =
      (Fintype.card ↥(Finset.univ : Finset V)).choose 2 := by simpa using hS
  have hcard : #H.edgeFinset = 2 * (Fintype.card ↥(Finset.univ : Finset V)).choose 2 := by
    rw [Finset.card_edgeFinset_bipartiteGraph hsub, hG.1.2.1, hS, zarankiewicz_choose_two_two_two]
    simp
  obtain ⟨eL', heL'⟩ := exists_equiv_completeEdge_of_card_edgeFinset_eq hS' hH hfree hcard
  let eSuniv : S ≃ ↥(Finset.univ : Finset S) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  let eVuniv : ↥(Finset.univ : Finset V) ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
  let eL : S ≃ CompleteEdge V := (eSuniv.trans eL').trans (completeEdgeCongr eVuniv)
  refine ⟨eL, (AugmentedBipartiteGraph.map eL (Equiv.refl V) G).edges2, ?_⟩
  ext ⟨e, v⟩
  · simp only [AugmentedBipartiteGraph.edges1_map, Finset.mem_map_equiv, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply,
      AugmentedBipartiteGraph.edges1_ofCompleteIncidence, mem_completeIncidenceEdges1]
    dsimp only [Prod.map_apply, Equiv.refl_apply]
    have hmem : (eL.symm e, v) ∈ G.edges1 ↔
        (⟨v, Finset.mem_univ v⟩ : ↥(Finset.univ : Finset V)) ∈ (eL' (eSuniv (eL.symm e))).1 :=
      heL' (eSuniv (eL.symm e)) ⟨v, Finset.mem_univ v⟩
    have hv_iff : (⟨v, Finset.mem_univ v⟩ : ↥(Finset.univ : Finset V)) ∈
        (eL' (eSuniv (eL.symm e))).1 ↔
        v ∈ (completeEdgeCongr eVuniv (eL' (eSuniv (eL.symm e)))).1 := by
      simp [eVuniv, Sym2.mem_map]
    have heq : completeEdgeCongr eVuniv (eL' (eSuniv (eL.symm e))) = e := eL.apply_symm_apply e
    rw [hmem, hv_iff, heq]
  · rfl

/-- Exact upper-bound reduction for `limitedZarankiewicz (n.choose 2) n` to complete-incidence
augmentations on a finite vertex set `V` of cardinality `n`. -/
theorem limitedZarankiewicz_choose_two_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} (hn : Fintype.card V = n) :
    limitedZarankiewicz (n.choose 2) n ≤ k ↔
      ∀ E₂ : Finset (TwoEdge (CompleteEdge V) V),
        (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).IsSimple →
        ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond2 →
        ¬ (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).HasCond3 →
        2 * n.choose 2 + #E₂ ≤ k := by
  subst hn
  rw [limitedZarankiewicz_le_iff_of_card (card_completeEdge V) rfl]
  refine ⟨fun H E₂ hS hC2 hC3 ↦ ?_, fun H G hG ↦ ?_⟩
  · simpa [AugmentedBipartiteGraph.totalEdges_def] using H
      (AugmentedBipartiteGraph.ofCompleteIncidence V E₂)
      ((isAdmissibleLimited_ofCompleteIncidence_iff E₂).mpr ⟨hS, hC2, hC3⟩)
  · obtain ⟨eL, E₂, heq⟩ :=
      exists_ofCompleteIncidence_of_isAdmissibleLimited (card_completeEdge V) hG
    have hadm : (AugmentedBipartiteGraph.ofCompleteIncidence V E₂).IsAdmissibleLimited := by
      rw [← heq]; exact (G.isAdmissibleLimited_map eL (Equiv.refl V)).mpr hG
    obtain ⟨hS, hC2, hC3⟩ := (isAdmissibleLimited_ofCompleteIncidence_iff E₂).mp hadm
    have htot : G.totalEdges = 2 * (Fintype.card V).choose 2 + #E₂ := by
      rw [← G.totalEdges_map eL (Equiv.refl V), heq]
      simp [AugmentedBipartiteGraph.totalEdges_def]
    exact htot ▸ H E₂ hS hC2 hC3

end CompleteIncidenceAugmentation

end Papers.arxiv_2609_07227
