module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39890.Defs

/-!
# Szegedy Quantum Walk Operators on Signed Graphs

Edge-duplication arc counts, positive/negative out-degree identities, column-stochasticity of the
signed random walk, and Hermiticity, unitarity, and entrywise evolution formulas for the coined
Szegedy walk operator `U_α = S C_α` (`arXiv:2609.39890v1`, Section 3).

## Main declarations

- `Papers.arxiv_2609_39890.SignedSimpleGraph.card_dart_eq_two_mul_card_edgeFinset`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.posOutDeg_add_negOutDeg`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.posOutDeg_eq_card_filter`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.negOutDeg_eq_card_filter`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.sum_arcProb_outgoingDarts`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.sum_walkStochasticMatrix_col`: edge-duplication
  arc count `|E(G⃗)| = 2 |E(G)|`, degree decompositions, and probability normalization.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.coinMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.shiftMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalk_mem_unitaryGroup`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalkEquiv`: unitarity of `C_α`, `S`, and
  `U_α` for `α ∈ [0, 1]` and bundled `LinearIsometryEquiv` on `EuclideanSpace ℂ S.graph.Dart`.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalk_apply`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalk_mulVec_single`: entrywise formula and
  single-arc evolution identity for `U_α`.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 3:
- `Glued_Tree.tex:113–156`: `posOutDeg_eq_toSignedDigraph`, `negOutDeg_eq_toSignedDigraph`,
  `card_dart_eq_two_mul_card_edgeFinset`, `sum_arcProb_outgoingDarts`,
  `sum_walkStochasticMatrix_col`.
- `Glued_Tree.tex:298–316`:
  `coinMatrix_mem_unitaryGroup`, `szegedyWalk_mem_unitaryGroup`, `szegedyWalk_apply`,
  `szegedyWalk_mulVec_single`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

namespace SignedSimpleGraph

/-! ### Out-Degrees, Edge Duplication, and Transition Probabilities -/

section CardDart

variable {V : Type*} [Fintype V] (S : SignedSimpleGraph V) [DecidableRel S.graph.Adj]

/-- The edge-duplicated arc space `S.graph.Dart` has cardinality `2 * |E(G)|`. -/
theorem card_dart_eq_two_mul_card_edgeFinset :
    Fintype.card S.graph.Dart = 2 * S.graph.edgeFinset.card := by
  classical
  have hsum := S.graph.sum_degrees_eq_twice_card_edges
  have hfiber : ∀ v : V,
      (Finset.univ.filter fun d : S.graph.Dart ↦ d.fst = v).card = S.graph.degree v := by
    intro v
    rw [S.graph.dart_fst_fiber v,
      Finset.card_image_of_injective _ (S.graph.dartOfNeighborSet_injective v),
      Finset.card_univ, ← S.graph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
      Set.toFinset_card]
  have hdart : Fintype.card S.graph.Dart = ∑ v : V, S.graph.degree v := by
    have hunion :
        (Finset.univ : Finset S.graph.Dart) =
          Finset.univ.biUnion
            (fun v : V ↦ Finset.univ.filter fun d : S.graph.Dart ↦ d.fst = v) := by
      ext d
      simp
    have hdisj :
        (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint
          (fun v : V ↦ Finset.univ.filter fun d : S.graph.Dart ↦ d.fst = v) := by
      intro u _ v _ huv
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hdu hdv
      exact huv (hdu.symm.trans hdv)
    rw [← Finset.card_univ, hunion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun v _ ↦ hfiber v
  omega

end CardDart

section DegreesAndProbs

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
  [DecidableRel S.graph.Adj]

/-- Outgoing arcs from `u` have cardinality equal to the undirected degree `S.graph.degree u`. -/
@[simp]
theorem card_outgoingDarts (u : V) :
    (S.outgoingDarts u).card = S.graph.degree u := by
  rw [outgoingDarts_def, S.graph.dart_fst_fiber u,
    Finset.card_image_of_injective _ (S.graph.dartOfNeighborSet_injective u),
    Finset.card_univ, ← S.graph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
    Set.toFinset_card]

/-- Positive and negative outgoing arc sets are disjoint. -/
theorem disjoint_posOutgoingDarts_negOutgoingDarts (u : V) :
    Disjoint (S.posOutgoingDarts u) (S.negOutgoingDarts u) := by
  rw [Finset.disjoint_left]
  intro e hpos hneg
  rw [S.mem_posOutgoingDarts_iff] at hpos
  rw [S.mem_negOutgoingDarts_iff] at hneg
  exact Graph.Sign.pos_ne_neg (hpos.2.symm.trans hneg.2)

/-- Every outgoing arc from `u` is either positive or negative. -/
theorem posOutgoingDarts_union_negOutgoingDarts (u : V) :
    S.posOutgoingDarts u ∪ S.negOutgoingDarts u = S.outgoingDarts u := by
  ext e
  simp only [Finset.mem_union, S.mem_posOutgoingDarts_iff, S.mem_negOutgoingDarts_iff,
    S.mem_outgoingDarts_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    cases hs : S.dartSign e with
    | pos => exact Or.inl ⟨h, rfl⟩
    | neg => exact Or.inr ⟨h, rfl⟩

/-- Positive and negative out-degrees sum to the total vertex degree `S.graph.degree u`. -/
theorem posOutDeg_add_negOutDeg (u : V) :
    S.posOutDeg u + S.negOutDeg u = S.graph.degree u := by
  rw [posOutDeg_def, negOutDeg_def,
    ← Finset.card_union_of_disjoint (S.disjoint_posOutgoingDarts_negOutgoingDarts u),
    S.posOutgoingDarts_union_negOutgoingDarts u, S.card_outgoingDarts u]

/-- Positive out-degree expressed as a vertex-neighbor filter cardinality. -/
theorem posOutDeg_eq_card_filter (u : V) :
    S.posOutDeg u =
      (Finset.univ.filter fun v : V ↦ S.graph.Adj u v ∧ S.sign s(u, v) = .pos).card := by
  rw [posOutDeg_def]
  refine Finset.card_bij (fun e _ ↦ e.snd) ?_ ?_ ?_
  · intro e he
    rw [S.mem_posOutgoingDarts_iff] at he
    rcases e with ⟨⟨x, y⟩, hadj⟩
    rcases he with ⟨hxfst, hsign⟩
    subst hxfst
    simpa [dartSign_mk] using And.intro hadj hsign
  · intro e₁ he₁ e₂ he₂ hsnd
    rw [S.mem_posOutgoingDarts_iff] at he₁ he₂
    ext : 1
    exact Prod.ext (he₁.1.trans he₂.1.symm) hsnd
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨⟨(u, v), hv.1⟩, (S.mem_posOutgoingDarts_iff).mpr ⟨rfl, ?_⟩, rfl⟩
    simpa [dartSign_mk] using hv.2

/-- Negative out-degree expressed as a vertex-neighbor filter cardinality. -/
theorem negOutDeg_eq_card_filter (u : V) :
    S.negOutDeg u =
      (Finset.univ.filter fun v : V ↦ S.graph.Adj u v ∧ S.sign s(u, v) = .neg).card := by
  rw [negOutDeg_def]
  refine Finset.card_bij (fun e _ ↦ e.snd) ?_ ?_ ?_
  · intro e he
    rw [S.mem_negOutgoingDarts_iff] at he
    rcases e with ⟨⟨x, y⟩, hadj⟩
    rcases he with ⟨hxfst, hsign⟩
    subst hxfst
    simpa [dartSign_mk] using And.intro hadj hsign
  · intro e₁ he₁ e₂ he₂ hsnd
    rw [S.mem_negOutgoingDarts_iff] at he₁ he₂
    ext : 1
    exact Prod.ext (he₁.1.trans he₂.1.symm) hsnd
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨⟨(u, v), hv.1⟩, (S.mem_negOutgoingDarts_iff).mpr ⟨rfl, ?_⟩, rfl⟩
    simpa [dartSign_mk] using hv.2

/-- Positive out-degree on `S` agrees with positive out-degree on `S.toSignedDigraph`. -/
theorem posOutDeg_eq_toSignedDigraph (u : V) :
    S.posOutDeg u = S.toSignedDigraph.posOutDeg u := by
  rw [S.posOutDeg_eq_card_filter, S.toSignedDigraph.posOutDeg_def]
  simp only [toSignedDigraph_adj_iff, toSignedDigraph_sign]

/-- Negative out-degree on `S` agrees with negative out-degree on `S.toSignedDigraph`. -/
theorem negOutDeg_eq_toSignedDigraph (u : V) :
    S.negOutDeg u = S.toSignedDigraph.negOutDeg u := by
  rw [S.negOutDeg_eq_card_filter, S.toSignedDigraph.negOutDeg_def]
  simp only [toSignedDigraph_adj_iff, toSignedDigraph_sign]

/-- An outgoing positive arc witnesses `0 < S.posOutDeg e.fst`. -/
theorem posOutDeg_pos_of_dartSign_eq_pos {e : S.graph.Dart} (hs : S.dartSign e = .pos) :
    0 < S.posOutDeg e.fst := by
  rw [posOutDeg_def]
  exact Finset.card_pos.mpr ⟨e, (S.mem_posOutgoingDarts_iff).mpr ⟨rfl, hs⟩⟩

/-- An outgoing negative arc witnesses `0 < S.negOutDeg e.fst`. -/
theorem negOutDeg_pos_of_dartSign_eq_neg {e : S.graph.Dart} (hs : S.dartSign e = .neg) :
    0 < S.negOutDeg e.fst := by
  rw [negOutDeg_def]
  exact Finset.card_pos.mpr ⟨e, (S.mem_negOutgoingDarts_iff).mpr ⟨rfl, hs⟩⟩

/-- Nonnegativity of `S.arcProb α e` for every bias `α ∈ [0, 1]`. -/
theorem arcProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (e : S.graph.Dart) :
    0 ≤ S.arcProb α e := by
  rw [arcProb_def]
  split_ifs
  · positivity
  · positivity
  · cases S.dartSign e with
    | pos => exact div_nonneg hα0 (Nat.cast_nonneg _)
    | neg => exact div_nonneg (sub_nonneg.mpr hα1) (Nat.cast_nonneg _)

/-- Outgoing arc probabilities from any non-isolated vertex `v` sum to `1`. -/
theorem sum_arcProb_outgoingDarts (α : ℝ) {v : V} (hv : 0 < S.graph.degree v) :
    ∑ e ∈ S.outgoingDarts v, S.arcProb α e = 1 := by
  rw [← S.posOutgoingDarts_union_negOutgoingDarts v,
    Finset.sum_union (S.disjoint_posOutgoingDarts_negOutgoingDarts v)]
  by_cases hneg : S.negOutDeg v = 0
  · have hpos : 0 < S.posOutDeg v := by
      have hsum := S.posOutDeg_add_negOutDeg v
      omega
    have hemp : S.negOutgoingDarts v = ∅ :=
      Finset.card_eq_zero.mp (by rw [← negOutDeg_def]; exact hneg)
    have hsum1 : ∑ e ∈ S.posOutgoingDarts v, S.arcProb α e = 1 := by
      have hcongr : ∀ e ∈ S.posOutgoingDarts v, S.arcProb α e = (S.posOutDeg v : ℝ)⁻¹ := by
        intro e he
        rw [S.mem_posOutgoingDarts_iff] at he
        simp [arcProb_def, he.1, hneg]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← posOutDeg_def, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
    rw [hemp, Finset.sum_empty, add_zero, hsum1]
  · by_cases hpos : S.posOutDeg v = 0
    · have hneg' : 0 < S.negOutDeg v := Nat.pos_of_ne_zero hneg
      have hemp : S.posOutgoingDarts v = ∅ :=
        Finset.card_eq_zero.mp (by rw [← posOutDeg_def]; exact hpos)
      have hsum2 : ∑ e ∈ S.negOutgoingDarts v, S.arcProb α e = 1 := by
        have hcongr : ∀ e ∈ S.negOutgoingDarts v, S.arcProb α e = (S.negOutDeg v : ℝ)⁻¹ := by
          intro e he
          rw [S.mem_negOutgoingDarts_iff] at he
          simp [arcProb_def, he.1, hneg, hpos]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← negOutDeg_def, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hneg'.ne')]
      rw [hemp, Finset.sum_empty, zero_add, hsum2]
    · have hsum1 : ∑ e ∈ S.posOutgoingDarts v, S.arcProb α e = α := by
        have hcongr : ∀ e ∈ S.posOutgoingDarts v, S.arcProb α e = α / (S.posOutDeg v : ℝ) := by
          intro e he
          rw [S.mem_posOutgoingDarts_iff] at he
          simp [arcProb_def, he.1, hneg, hpos, he.2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← posOutDeg_def, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos)]
      have hsum2 : ∑ e ∈ S.negOutgoingDarts v, S.arcProb α e = 1 - α := by
        have hcongr :
            ∀ e ∈ S.negOutgoingDarts v, S.arcProb α e = (1 - α) / (S.negOutDeg v : ℝ) := by
          intro e he
          rw [S.mem_negOutgoingDarts_iff] at he
          simp [arcProb_def, he.1, hneg, hpos, he.2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← negOutDeg_def, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hneg)]
      rw [hsum1, hsum2, add_sub_cancel]

/-- Column-stochasticity of the random-walk transition matrix `S.walkStochasticMatrix α` at every
non-isolated vertex `j`. -/
theorem sum_walkStochasticMatrix_col (α : ℝ) {j : V} (hj : 0 < S.graph.degree j) :
    ∑ i : V, S.walkStochasticMatrix α i j = 1 := by
  rw [← S.sum_arcProb_outgoingDarts α hj]
  have hfilter :
      ∑ i : V, S.walkStochasticMatrix α i j =
        ∑ i ∈ Finset.univ.filter (fun i : V ↦ S.graph.Adj j i),
          S.walkStochasticMatrix α i j := by
    rw [Finset.sum_filter_of_ne]
    intro i _ hne
    by_contra hadj
    exact hne (by simp [hadj])
  rw [hfilter]
  refine Finset.sum_bij (fun i hi ↦ ⟨(j, i), (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro i _
    exact (S.mem_outgoingDarts_iff).mpr rfl
  · intro i₁ _ i₂ _ heq
    exact congrArg (fun d : S.graph.Dart ↦ d.snd) heq
  · intro e he
    rw [S.mem_outgoingDarts_iff] at he
    rcases e with ⟨⟨x, y⟩, hadj⟩
    subst he
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  · intro i hi
    have hadj : S.graph.Adj j i := (Finset.mem_filter.mp hi).2
    simp [hadj]

end DegreesAndProbs

/-! ### Unitarity, Entrywise Formula, and Evolution Equations for `U_α` -/

section ShiftHermitian

variable {V : Type*} [DecidableEq V] (S : SignedSimpleGraph V)

/-- The flip-flop shift matrix `S.shiftMatrix` is Hermitian. -/
theorem isHermitian_shiftMatrix : S.shiftMatrix.IsHermitian := by
  ext f e
  simp only [conjTranspose_apply, shiftMatrix_apply]
  split_ifs with h1 h2 h2
  · simp
  · exfalso
    apply h2
    rw [h1, Dart.symm_symm]
  · exfalso
    apply h1
    rw [h2, Dart.symm_symm]
  · simp

end ShiftHermitian

section WalkOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
  [DecidableRel S.graph.Adj]

/-- The flip-flop shift matrix `S.shiftMatrix` is involutive: `S^2 = I`. -/
@[simp]
theorem shiftMatrix_mul_self : S.shiftMatrix * S.shiftMatrix = 1 := by
  ext f e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [shiftMatrix_apply]
  rw [Finset.sum_eq_single e.symm]
  · simp
  · intro b _ hb
    have hbe : ¬ (b = e.symm) := hb
    simp [hbe]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- The flip-flop shift matrix belongs to the unitary group `Matrix.unitaryGroup`. -/
theorem shiftMatrix_mem_unitaryGroup :
    S.shiftMatrix ∈ Matrix.unitaryGroup S.graph.Dart ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, S.isHermitian_shiftMatrix.eq]
  exact S.shiftMatrix_mul_self

/-- Unitaries preserve `star x ⬝ᵥ y` on finite index types. -/
theorem unitary_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (x y : n → ℂ) :
    star (U.mulVec x) ⬝ᵥ U.mulVec y = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.vecMul_one]

/-- Norm-sum identity `(star x ⬝ᵥ x).re = ∑ d, ‖x d‖^2` on `n → ℂ`. -/
theorem re_star_dotProduct_self {n : Type*} [Fintype n] (x : n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ d : n, ‖x d‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Inner product of vertex incidence vectors: orthonormal on non-isolated vertices and zero on
isolated vertices. -/
theorem dotProduct_star_incidenceVec {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : V) :
    star (S.incidenceVec α u) ⬝ᵥ S.incidenceVec α v =
      if u = v ∧ 0 < S.graph.degree u then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp only [dotProduct, Pi.star_apply, incidenceVec_apply, true_and]
    have hterm : ∀ e : S.graph.Dart,
        star (if e.fst = u then (Real.sqrt (S.arcProb α e) : ℂ) else 0) *
          (if e.fst = u then (Real.sqrt (S.arcProb α e) : ℂ) else 0) =
        if e.fst = u then (S.arcProb α e : ℂ) else 0 := by
      intro e
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (S.arcProb_nonneg hα0 hα1 e)]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← outgoingDarts_def]
    by_cases hdeg : 0 < S.graph.degree u
    · simp only [hdeg, ↓reduceIte]
      rw [← Complex.ofReal_sum, S.sum_arcProb_outgoingDarts α hdeg, Complex.ofReal_one]
    · simp only [hdeg, ↓reduceIte]
      have hzero : S.outgoingDarts u = ∅ := by
        rw [← Finset.card_eq_zero, S.card_outgoingDarts u]
        omega
      simp [hzero]
  · simp only [dotProduct, Pi.star_apply, incidenceVec_apply, huv, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases he : e.fst = u
    · simp only [he, huv, ↓reduceIte, mul_zero]
    · simp only [he, ↓reduceIte, star_zero, zero_mul]

/-- Simplified entrywise formula for the Szegedy coin reflection matrix `C_α`. -/
theorem coinMatrix_apply_eq (α : ℝ) (f e : S.graph.Dart) :
    S.coinMatrix α f e =
      if f.fst = e.fst then
        (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) -
          if f = e then 1 else 0
      else 0 := by
  rw [coinMatrix_apply]
  have hsum :
      ∑ u : V, S.incidenceVec α u f * star (S.incidenceVec α u e) =
        if f.fst = e.fst then
          (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ)
        else 0 := by
    rw [Finset.sum_eq_single f.fst]
    · by_cases hfe : f.fst = e.fst
      · simp only [incidenceVec_apply, hfe, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      · have hef : ¬ (e.fst = f.fst) := fun h ↦ hfe h.symm
        simp only [incidenceVec_apply, hef, hfe, ↓reduceIte, star_zero, mul_zero]
    · intro u _ hu
      have hfu : ¬ (f.fst = u) := Ne.symm hu
      simp only [incidenceVec_apply, hfu, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum]
  by_cases hfe : f.fst = e.fst
  · simp only [hfe, ↓reduceIte]
    ring
  · have hne : ¬ (f = e) := fun h ↦ hfe (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
    simp only [hfe, hne, ↓reduceIte]
    ring

/-- The coin operator `C_α` is Hermitian for every real parameter `α`. -/
theorem isHermitian_coinMatrix (α : ℝ) : (S.coinMatrix α).IsHermitian := by
  ext f e
  rw [conjTranspose_apply, S.coinMatrix_apply_eq, S.coinMatrix_apply_eq]
  by_cases hfe : f.fst = e.fst
  · simp only [hfe, ↓reduceIte]
    by_cases h : f = e
    · subst h
      simp [Complex.conj_ofReal]
    · have he : ¬ (e = f) := Ne.symm h
      simp only [he, h, ↓reduceIte]
      simp [Complex.conj_ofReal, mul_assoc, mul_left_comm, mul_comm]
  · have hef : ¬ (e.fst = f.fst) := fun h ↦ hfe h.symm
    simp only [hef, hfe, ↓reduceIte, star_zero]

/-- The coin operator `C_α` is involutive (`C_α^2 = I`) whenever `α ∈ [0, 1]`. -/
theorem coinMatrix_mul_self {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    S.coinMatrix α * S.coinMatrix α = 1 := by
  ext f e
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hfe : f.fst = e.fst
  · have hdeg : 0 < S.graph.degree f.fst := by
      rw [← S.card_outgoingDarts f.fst]
      exact Finset.card_pos.mpr ⟨f, (S.mem_outgoingDarts_iff).mpr rfl⟩
    have hsplit : ∀ d : S.graph.Dart,
        S.coinMatrix α f d * S.coinMatrix α d e =
          if d.fst = f.fst then
            ((4 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) *
                (S.arcProb α d : ℂ) -
              (if f = d then (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
                (Real.sqrt (S.arcProb α e) : ℂ) else 0) -
              (if d = e then (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
                (Real.sqrt (S.arcProb α e) : ℂ) else 0) +
              if f = d ∧ d = e then 1 else 0)
          else 0 := by
      intro d
      by_cases hdf : d.fst = f.fst
      · rw [S.coinMatrix_apply_eq, S.coinMatrix_apply_eq]
        simp only [hdf, hfe, ↓reduceIte]
        have hsq :
            (Real.sqrt (S.arcProb α d) : ℂ) * (Real.sqrt (S.arcProb α d) : ℂ) =
              (S.arcProb α d : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (S.arcProb_nonneg hα0 hα1 d)]
        by_cases hfd : f = d <;> by_cases hde' : d = e
        · subst hfd; subst hde'
          simp only [↓reduceIte, and_self]
          linear_combination
            (4 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * hsq
        · subst hfd
          simp only [↓reduceIte, hde', and_false]
          linear_combination (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
            (Real.sqrt (S.arcProb α e) : ℂ) * ((2 : ℂ) * hsq)
        · subst hde'
          simp only [hfd, ↓reduceIte, false_and]
          linear_combination (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
            (Real.sqrt (S.arcProb α d) : ℂ) * ((2 : ℂ) * hsq)
        · simp only [hfd, hde', ↓reduceIte, and_self]
          linear_combination (4 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
            (Real.sqrt (S.arcProb α e) : ℂ) * hsq
      · have hfd : ¬ (f.fst = d.fst) := Ne.symm hdf
        rw [S.coinMatrix_apply_eq α f d]
        simp only [hdf, hfd, ↓reduceIte, zero_mul]
    simp_rw [hsplit]
    rw [← Finset.sum_filter, ← outgoingDarts_def]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hs1 :
        ∑ x ∈ S.outgoingDarts f.fst,
          (4 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) *
            (S.arcProb α x : ℂ) =
          (4 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) := by
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, S.sum_arcProb_outgoingDarts α hdeg,
        Complex.ofReal_one, mul_one]
    have hs2 :
        ∑ x ∈ S.outgoingDarts f.fst,
          (if f = x then (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
            (Real.sqrt (S.arcProb α e) : ℂ) else 0) =
          (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) := by
      rw [Finset.sum_eq_single f]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hfmem; exact False.elim (hfmem ((S.mem_outgoingDarts_iff).mpr rfl))
    have hs3 :
        ∑ x ∈ S.outgoingDarts f.fst,
          (if x = e then (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) *
            (Real.sqrt (S.arcProb α e) : ℂ) else 0) =
          (2 : ℂ) * (Real.sqrt (S.arcProb α f) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · intro hemem; exact False.elim (hemem ((S.mem_outgoingDarts_iff).mpr hfe.symm))
    have hs4 :
        ∑ x ∈ S.outgoingDarts f.fst, (if f = x ∧ x = e then (1 : ℂ) else 0) =
          if f = e then 1 else 0 := by
      by_cases hfe_eq : f = e
      · subst hfe_eq
        rw [Finset.sum_eq_single f]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hfmem; exact False.elim (hfmem ((S.mem_outgoingDarts_iff).mpr rfl))
      · simp only [hfe_eq, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with h
        · exact False.elim (hfe_eq (h.1.trans h.2))
        · rfl
    rw [hs1, hs2, hs3, hs4]
    ring
  · have hzero : ∀ d : S.graph.Dart, S.coinMatrix α f d * S.coinMatrix α d e = 0 := by
      intro d
      by_cases hdf : f.fst = d.fst
      · have hde : ¬ (d.fst = e.fst) := fun h ↦ hfe (hdf.trans h)
        rw [S.coinMatrix_apply_eq α d e]
        simp only [hde, ↓reduceIte, mul_zero]
      · rw [S.coinMatrix_apply_eq α f d]
        simp only [hdf, ↓reduceIte, zero_mul]
    have hne : ¬ (f = e) := fun h ↦ hfe (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun d _ ↦ hzero d

/-- The coin operator `C_α` belongs to the unitary group whenever `α ∈ [0, 1]`. -/
theorem coinMatrix_mem_unitaryGroup {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    S.coinMatrix α ∈ Matrix.unitaryGroup S.graph.Dart ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, (S.isHermitian_coinMatrix α).eq]
  exact S.coinMatrix_mul_self hα0 hα1

/-- The Szegedy walk evolution matrix `U_α = S C_α` is unitary whenever `α ∈ [0, 1]`. -/
theorem szegedyWalk_mem_unitaryGroup {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    S.szegedyWalk α ∈ Matrix.unitaryGroup S.graph.Dart ℂ := by
  rw [szegedyWalk_def]
  exact Submonoid.mul_mem _ S.shiftMatrix_mem_unitaryGroup (S.coinMatrix_mem_unitaryGroup hα0 hα1)

/-- Every discrete time power `(U_α)^t` is unitary whenever `α ∈ [0, 1]`. -/
theorem szegedyWalk_pow_mem_unitaryGroup {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) :
    S.szegedyWalk α ^ t ∈ Matrix.unitaryGroup S.graph.Dart ℂ :=
  Submonoid.pow_mem _ (S.szegedyWalk_mem_unitaryGroup hα0 hα1) t

/-- Bundled unitary `LinearIsometryEquiv` induced by `S.szegedyWalk α` on the Euclidean arc
Hilbert space `EuclideanSpace ℂ S.graph.Dart` for `α ∈ [0, 1]`. -/
def szegedyWalkEquiv (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    EuclideanSpace ℂ S.graph.Dart ≃ₗᵢ[ℂ] EuclideanSpace ℂ S.graph.Dart where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 ((S.szegedyWalk α).mulVec ψ.ofLp)
      map_add' := fun x y ↦ by ext d; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext d; simp [Matrix.mulVec_smul]
      invFun := fun ψ ↦ WithLp.toLp 2 ((star (S.szegedyWalk α)).mulVec ψ.ofLp)
      left_inv := fun x ↦ by
        have hU := Matrix.mem_unitaryGroup_iff'.mp (S.szegedyWalk_mem_unitaryGroup hα0 hα1)
        ext d
        change ((star (S.szegedyWalk α)).mulVec ((S.szegedyWalk α).mulVec x.ofLp)) d = x.ofLp d
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        have hU := Matrix.mem_unitaryGroup_iff.mp (S.szegedyWalk_mem_unitaryGroup hα0 hα1)
        ext d
        change ((S.szegedyWalk α).mulVec ((star (S.szegedyWalk α)).mulVec x.ofLp)) d = x.ofLp d
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] }
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← re_star_dotProduct_self, ← re_star_dotProduct_self]
    change (star ((S.szegedyWalk α).mulVec x.ofLp) ⬝ᵥ (S.szegedyWalk α).mulVec x.ofLp).re =
      (star x.ofLp ⬝ᵥ x.ofLp).re
    rw [unitary_dotProduct_mulVec (S.szegedyWalk_mem_unitaryGroup hα0 hα1)]

@[simp]
theorem szegedyWalkEquiv_ofLp (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ψ : EuclideanSpace ℂ S.graph.Dart) :
    (S.szegedyWalkEquiv α hα0 hα1 ψ).ofLp = (S.szegedyWalk α).mulVec ψ.ofLp := by
  rfl

/-- Iterating `S.szegedyWalkEquiv α` `t` times matches matrix power `(S.szegedyWalk α)^t`. -/
theorem szegedyWalkEquiv_pow_ofLp (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ)
    (ψ : EuclideanSpace ℂ S.graph.Dart) :
    (((S.szegedyWalkEquiv α hα0 hα1).toLinearMap ^ t) ψ).ofLp =
      ((S.szegedyWalk α) ^ t).mulVec ψ.ofLp := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (S.szegedyWalkEquiv α hα0 hα1
      (((S.szegedyWalkEquiv α hα0 hα1).toLinearMap ^ t) ψ)).ofLp =
      (S.szegedyWalk α ^ (t + 1)).mulVec ψ.ofLp
    rw [S.szegedyWalkEquiv_ofLp, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Exact entrywise formula for the Szegedy walk operator `U_α = S C_α`:
`(U_α)_{f, e} = 2 √(p(e)) √(p(f⁻¹)) - δ_{e⁻¹, f}` if `t(f) = o(e)`, and `0` otherwise. -/
theorem szegedyWalk_apply (α : ℝ) (f e : S.graph.Dart) :
    S.szegedyWalk α f e =
      if f.snd = e.fst then
        (2 : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) * (Real.sqrt (S.arcProb α f.symm) : ℂ) -
          if e.symm = f then 1 else 0
      else 0 := by
  rw [szegedyWalk_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single f.symm]
  · rw [shiftMatrix_apply, S.coinMatrix_apply_eq]
    simp only [Dart.symm_symm, ↓reduceIte, one_mul]
    have hfst : f.symm.fst = f.snd := rfl
    rw [hfst]
    split_ifs with hsnd heq1 heq2 heq2
    · ring
    · exfalso; apply heq2; rw [← heq1, Dart.symm_symm]
    · exfalso; apply heq1; rw [← heq2, Dart.symm_symm]
    · ring
    · rfl
  · intro d _ hd
    have hne : ¬ (f = d.symm) := fun h ↦ hd (by rw [h, Dart.symm_symm])
    rw [shiftMatrix_apply]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Action of `U_α` on a single directed-arc basis vector `|e⟩`, summing over incoming/outgoing
incident arcs `f` satisfying `t(f) = o(e)`. -/
theorem szegedyWalk_mulVec_single (α : ℝ) (e : S.graph.Dart) :
    (S.szegedyWalk α).mulVec (Pi.single e 1) =
      ∑ f ∈ Finset.univ.filter (fun f : S.graph.Dart ↦ f.snd = e.fst),
        S.szegedyWalk α f e • Pi.single f 1 := by
  ext g
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hg : g.snd = e.fst
  · rw [Finset.sum_eq_single g]
    · simp
    · intro f _ hfg
      simp [Ne.symm hfg]
    · intro hgmem
      exact False.elim (hgmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩))
  · rw [S.szegedyWalk_apply α g e]
    simp only [hg, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hfg : ¬ (g = f) := fun h ↦ hg (h ▸ (Finset.mem_filter.mp hf).2)
    simp [hfg]

end WalkOperators

end SignedSimpleGraph

end Papers.arxiv_2609_39890
