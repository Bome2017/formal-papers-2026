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

public import Papers.arxiv_2609_39890.SzegedyWalk

/-!
# Perfect State Transfer, Zero Back-Scattering, and Degree-Two Forwarding

Characterization of Perfect State Transfer via unit state-transfer fidelity, the zero
back-scattering lemma (`p(e) = 1/2 ↔ (U_α)_{e⁻¹, e} = 0`), the degree-two forwarding lemma
(`U_{1/2} |(v, w)⟩ = |(u, v)⟩`), and the five-vertex signed graph example
(`arXiv:2609.39890v1`, Section 3).

## Main declarations

- `Papers.arxiv_2609_39890.SignedSimpleGraph.dotProduct_star_vertexState_self`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.dotProduct_star_vertexState_of_ne`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.norm_toLp_vertexState`: orthonormality of uniform
  outgoing vertex states `|u⟩`.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.HasPST.stateFidelity_eq_one`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.stateFidelity_le_one`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.hasPST_iff_stateFidelity_eq_one`: Cauchy–Schwarz
  upper bound and exact equivalence between Perfect State Transfer and unit fidelity.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.arcProb_eq_half_iff_szegedyWalk_symm_eq_zero`:
  zero back-scattering characterization.
- `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalk_half_mulVec_single_of_degree_eq_two`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.szegedyWalk_half_mulVec_single_of_neighborSet_eq`:
  degree-two forwarding identity at `α = 1/2`.
- `Papers.arxiv_2609_39890.fig1SignedGraph`,
  `Papers.arxiv_2609_39890.fig1SignedGraph_card_dart`,
  `Papers.arxiv_2609_39890.fig1SignedGraph_arcProb`: five-vertex signed graph example.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 3:
- `Glued_Tree.tex:157–296`:
  `fig1SignedGraph`, `fig1SignedGraph_card_dart`, `fig1SignedGraph_arcProb`.
- `Glued_Tree.tex:329–336`: `HasPST.stateFidelity_eq_one`,
  `stateFidelity_le_one`, `hasPST_iff_stateFidelity_eq_one`.
- `Glued_Tree.tex:344–350` (Lemma 1):
  `arcProb_eq_half_iff_szegedyWalk_symm_eq_zero`.
- `Glued_Tree.tex:352–373` (Lemma 2):
  `szegedyWalk_half_mulVec_single_of_degree_eq_two`,
  `szegedyWalk_half_mulVec_single_of_neighborSet_eq`.

## Formalization Notes

None in Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

namespace SignedSimpleGraph

section PSTAndLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
  [DecidableRel S.graph.Adj]

/-- Non-isolated vertex states `|u⟩` have unit `ℓ²` inner product. -/
theorem dotProduct_star_vertexState_self {u : V} (hu : 0 < S.graph.degree u) :
    star (S.vertexState u) ⬝ᵥ S.vertexState u = 1 := by
  simp only [dotProduct, Pi.star_apply, vertexState_apply]
  have hterm : ∀ e : S.graph.Dart,
      star (if e.fst = u then (((Real.sqrt (S.outgoingDarts u).card)⁻¹ : ℝ) : ℂ) else 0) *
        (if e.fst = u then (((Real.sqrt (S.outgoingDarts u).card)⁻¹ : ℝ) : ℂ) else 0) =
      if e.fst = u then (((S.outgoingDarts u).card : ℝ)⁻¹ : ℂ) else 0 := by
    intro e
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← outgoingDarts_def, Finset.sum_const, nsmul_eq_mul,
    S.card_outgoingDarts u]
  have hne : (S.graph.degree u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  exact mul_inv_cancel₀ hne

/-- Distinct vertices have orthogonal vertex states `⟨u | v⟩ = 0`. -/
theorem dotProduct_star_vertexState_of_ne {u v : V} (huv : u ≠ v) :
    star (S.vertexState u) ⬝ᵥ S.vertexState v = 0 := by
  simp only [dotProduct, Pi.star_apply, vertexState_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases he : e.fst = u
  · simp only [he, huv, ↓reduceIte, mul_zero]
  · simp only [he, ↓reduceIte, star_zero, zero_mul]

/-- Euclidean norm of `WithLp.toLp 2 (S.vertexState u)` is `1` for any non-isolated vertex `u`. -/
theorem norm_toLp_vertexState {u : V} (hu : 0 < S.graph.degree u) :
    ‖(WithLp.toLp 2 (S.vertexState u) : EuclideanSpace ℂ S.graph.Dart)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, ← re_star_dotProduct_self, S.dotProduct_star_vertexState_self hu,
    Complex.one_re, Real.sqrt_one]

/-- Perfect State Transfer implies unit state-transfer fidelity `F_{u → v}(t; α) = 1`. -/
theorem HasPST.stateFidelity_eq_one {α : ℝ} {u v : V} {t : ℕ} (h : S.HasPST α u v t) :
    S.stateFidelity α u v t = 1 := by
  rw [hasPST_iff] at h
  rcases h with ⟨_, hv, z, hz, heq⟩
  rw [stateFidelity_def, heq, dotProduct_smul, S.dotProduct_star_vertexState_self hv, smul_eq_mul,
    mul_one, hz, one_pow]

/-- State-transfer fidelity is bounded above by `1` for every `α ∈ [0, 1]`. -/
theorem stateFidelity_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : V) (t : ℕ) :
    S.stateFidelity α u v t ≤ 1 := by
  by_cases hu : 0 < S.graph.degree u
  · by_cases hv : 0 < S.graph.degree v
    · let x : EuclideanSpace ℂ S.graph.Dart := WithLp.toLp 2 (S.vertexState v)
      let y : EuclideanSpace ℂ S.graph.Dart :=
        WithLp.toLp 2 (((S.szegedyWalk α) ^ t).mulVec (S.vertexState u))
      have hx : ‖x‖ = 1 := S.norm_toLp_vertexState hv
      have hy : ‖y‖ = 1 := by
        rw [EuclideanSpace.norm_eq, ← re_star_dotProduct_self]
        change Real.sqrt
          (star (((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)) ⬝ᵥ
            ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)).re = 1
        rw [unitary_dotProduct_mulVec (S.szegedyWalk_pow_mem_unitaryGroup hα0 hα1 t),
          S.dotProduct_star_vertexState_self hu, Complex.one_re, Real.sqrt_one]
      have hcs : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      rw [hx, hy, mul_one] at hcs
      have hnorm_eq :
          ‖star (S.vertexState v) ⬝ᵥ ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)‖ =
            ‖⟪x, y⟫_ℂ‖ := by
        simp [x, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [stateFidelity_def, hnorm_eq]
      nlinarith [norm_nonneg ⟪x, y⟫_ℂ]
    · have hv0 : S.vertexState v = 0 := by
        ext e
        have hemp : (S.outgoingDarts v).card = 0 := by
          rw [S.card_outgoingDarts v]; omega
        simp [vertexState_apply, hemp]
      simp [stateFidelity_def, hv0]
  · have hu0 : S.vertexState u = 0 := by
      ext e
      have hemp : (S.outgoingDarts u).card = 0 := by
        rw [S.card_outgoingDarts u]; omega
      simp [vertexState_apply, hemp]
    simp [stateFidelity_def, hu0]

/-- Equivalence between Perfect State Transfer and unit state-transfer fidelity `F = 1` between
non-isolated vertices `u` and `v` for `α ∈ [0, 1]`. -/
theorem hasPST_iff_stateFidelity_eq_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {u v : V}
    (hu : 0 < S.graph.degree u) (hv : 0 < S.graph.degree v) (t : ℕ) :
    S.HasPST α u v t ↔ S.stateFidelity α u v t = 1 := by
  constructor
  · exact HasPST.stateFidelity_eq_one S
  · intro hfid
    rw [hasPST_iff]
    refine ⟨hu, hv, ?_⟩
    set ψ := ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)
    set z := star (S.vertexState v) ⬝ᵥ ψ
    have hz : ‖z‖ = 1 := by
      rw [stateFidelity_def] at hfid
      nlinarith [norm_nonneg z]
    refine ⟨z, hz, ?_⟩
    have hU := S.szegedyWalk_pow_mem_unitaryGroup hα0 hα1 t
    have hψ : star ψ ⬝ᵥ ψ = 1 := by
      rw [unitary_dotProduct_mulVec hU, S.dotProduct_star_vertexState_self hu]
    have hdiff : star (ψ - z • S.vertexState v) ⬝ᵥ (ψ - z • S.vertexState v) = 0 := by
      have hv1 := S.dotProduct_star_vertexState_self hv
      have hzv : star (S.vertexState v) ⬝ᵥ ψ = z := rfl
      have hvz : star ψ ⬝ᵥ S.vertexState v = star z := by
        change star ψ ⬝ᵥ S.vertexState v = star (star (S.vertexState v) ⬝ᵥ ψ)
        rw [star_dotProduct]
      have hzz : star z * z = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
          one_pow, Complex.ofReal_one]
      calc star (ψ - z • S.vertexState v) ⬝ᵥ (ψ - z • S.vertexState v)
          = star ψ ⬝ᵥ ψ - z * (star ψ ⬝ᵥ S.vertexState v) -
              star z * (star (S.vertexState v) ⬝ᵥ ψ) +
              (star z * z) * (star (S.vertexState v) ⬝ᵥ S.vertexState v) := by
            simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
              dotProduct_smul, smul_eq_mul]
            ring
        _ = 1 - z * star z - star z * z + 1 * 1 := by rw [hψ, hvz, hzv, hzz, hv1]
        _ = 0 := by
            have hzz' : z * star z = 1 := by rw [mul_comm, hzz]
            rw [hzz, hzz']
            ring
    have heq0 : ψ - z • S.vertexState v = 0 := by
      ext e
      have hsum_eq : ∑ d : S.graph.Dart, ‖(ψ - z • S.vertexState v) d‖ ^ 2 = 0 := by
        rw [← re_star_dotProduct_self, hdiff, Complex.zero_re]
      have hle : ‖(ψ - z • S.vertexState v) e‖ ^ 2 ≤
          ∑ d : S.graph.Dart, ‖(ψ - z • S.vertexState v) d‖ ^ 2 :=
        Finset.single_le_sum (f := fun d : S.graph.Dart ↦ ‖(ψ - z • S.vertexState v) d‖ ^ 2)
          (fun d _ ↦ sq_nonneg _) (Finset.mem_univ e)
      have hsq0 : ‖(ψ - z • S.vertexState v) e‖ ^ 2 = 0 :=
        le_antisymm (hle.trans hsum_eq.le) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact sub_eq_zero.mp heq0

/-- Zero back-scattering characterization: for `α ∈ [0, 1]` and any arc `e`, `p(e) = 1/2` if and
only if the back-reflection amplitude `(U_α)_{e⁻¹, e}` vanishes. -/
theorem arcProb_eq_half_iff_szegedyWalk_symm_eq_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (e : S.graph.Dart) :
    S.arcProb α e = 1 / 2 ↔ S.szegedyWalk α e.symm e = 0 := by
  have hsnd : e.symm.snd = e.fst := rfl
  rw [S.szegedyWalk_apply α e.symm e]
  simp only [hsnd, Dart.symm_symm, ↓reduceIte]
  have hsq :
      (2 : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) * (Real.sqrt (S.arcProb α e) : ℂ) - 1 =
        (((2 * S.arcProb α e - 1 : ℝ)) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (S.arcProb_nonneg hα0 hα1 e)]
    push_cast
    ring
  rw [hsq, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- At bias `α = 1/2`, if vertex `v` has degree `2`, every outgoing arc from `v` has transition
probability `1/2` regardless of the signs on its two incident edges. -/
theorem arcProb_half_of_degree_eq_two {e : S.graph.Dart} (hdeg : S.graph.degree e.fst = 2) :
    S.arcProb (1 / 2) e = 1 / 2 := by
  have hsum := S.posOutDeg_add_negOutDeg e.fst
  rw [hdeg] at hsum
  rw [arcProb_def]
  split_ifs with hneg hpos
  · have hp : S.posOutDeg e.fst = 2 := by omega
    rw [hp]; norm_num
  · have hn : S.negOutDeg e.fst = 2 := by omega
    rw [hn]; norm_num
  · have hp1 : S.posOutDeg e.fst = 1 := by omega
    have hn1 : S.negOutDeg e.fst = 1 := by omega
    cases S.dartSign e
    · simp [hp1]
    · simp [hn1]; norm_num

/-- Degree-two forwarding identity: if `v` has degree `2` and distinct neighbors `u` and `w`, then
`U_{1/2} |(v, w)⟩ = |(u, v)⟩`. -/
theorem szegedyWalk_half_mulVec_single_of_degree_eq_two {u v w : V}
    (hdeg : S.graph.degree v = 2) (hvu : S.graph.Adj v u) (hvw : S.graph.Adj v w)
    (huw : u ≠ w) :
    (S.szegedyWalk (1 / 2)).mulVec (Pi.single ⟨(v, w), hvw⟩ 1) =
      Pi.single ⟨(u, v), hvu.symm⟩ 1 := by
  set ew : S.graph.Dart := ⟨(v, w), hvw⟩
  let eu : S.graph.Dart := ⟨(v, u), hvu⟩
  set fuv : S.graph.Dart := ⟨(u, v), hvu.symm⟩
  have hcard_nb : (S.graph.neighborFinset v).card = 2 := by
    rw [S.graph.card_neighborFinset_eq_degree, hdeg]
  have hpair_sub : ({u, w} : Finset V) ⊆ S.graph.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (S.graph.mem_neighborFinset v _).mpr hvu
    · exact (S.graph.mem_neighborFinset v _).mpr hvw
  have hnb_eq : S.graph.neighborFinset v = {u, w} :=
    (Finset.eq_of_subset_of_card_le hpair_sub
      (by rw [hcard_nb, Finset.card_pair huw])).symm
  ext f
  rw [Matrix.mulVec_single_one]
  change S.szegedyWalk (1 / 2) f ew = (Pi.single fuv (1 : ℂ) : S.graph.Dart → ℂ) f
  rw [Pi.single_apply]
  by_cases hfv : f.snd = v
  · have hmem : f.fst ∈ S.graph.neighborFinset v := by
      rw [S.graph.mem_neighborFinset]
      exact hfv ▸ f.adj.symm
    rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hfu | hfw
    · have hf_eq : f = fuv := by
        ext : 1
        exact Prod.ext hfu hfv
      rw [hf_eq, S.szegedyWalk_apply]
      have hsnd : fuv.snd = ew.fst := rfl
      have hne_symm : ¬ (ew.symm = fuv) := by
        intro h
        exact huw.symm (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      have hfuv_symm : fuv.symm = eu := rfl
      have hpew : S.arcProb (1 / 2) ew = 1 / 2 := S.arcProb_half_of_degree_eq_two hdeg
      have hpeu : S.arcProb (1 / 2) eu = 1 / 2 := S.arcProb_half_of_degree_eq_two hdeg
      simp only [hsnd, hne_symm, hfuv_symm, hpew, hpeu, ↓reduceIte, sub_zero]
      rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    · have hf_eq : f = ew.symm := by
        ext : 1
        exact Prod.ext hfw hfv
      have hne_fuv : ¬ (ew.symm = fuv) := by
        intro h
        exact huw.symm (congrArg (fun d : S.graph.Dart ↦ d.fst) h)
      rw [hf_eq]
      simp only [hne_fuv, ↓reduceIte]
      exact (S.arcProb_eq_half_iff_szegedyWalk_symm_eq_zero (by norm_num) (by norm_num) ew).mp
        (S.arcProb_half_of_degree_eq_two hdeg)
  · have hne : ¬ (f = fuv) := fun h ↦ hfv (h ▸ rfl)
    rw [S.szegedyWalk_apply]
    have hsnd : ¬ (f.snd = ew.fst) := hfv
    simp only [hsnd, hne, ↓reduceIte]

/-- Degree-two forwarding identity stated directly in terms of `S.graph.neighborSet v = {u, w}`
with `u ≠ w`. -/
theorem szegedyWalk_half_mulVec_single_of_neighborSet_eq {u v w : V} (huw : u ≠ w)
    (hnb : S.graph.neighborSet v = {u, w}) (hvu : S.graph.Adj v u) (hvw : S.graph.Adj v w) :
    (S.szegedyWalk (1 / 2)).mulVec (Pi.single ⟨(v, w), hvw⟩ 1) =
      Pi.single ⟨(u, v), hvu.symm⟩ 1 := by
  have hnb_fin : S.graph.neighborFinset v = {u, w} := by
    ext x
    rw [S.graph.mem_neighborFinset, ← S.graph.mem_neighborSet, hnb]
    simp
  have hdeg : S.graph.degree v = 2 := by
    rw [← S.graph.card_neighborFinset_eq_degree, hnb_fin, Finset.card_pair huw]
  exact S.szegedyWalk_half_mulVec_single_of_degree_eq_two hdeg hvu hvw huw

end PSTAndLemmas

end SignedSimpleGraph

/-! ### Five-Vertex Signed Graph Example (Section 3, Figure 1) -/

section Fig1Example

/-- Edge finset of the five-vertex example graph in Section 3: `(0,1)`, `(1,4)`, `(3,4)`, `(0,2)`,
`(0,3)`, and `(2,4)`. -/
def fig1EdgeFinset : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 4), s(3, 4), s(0, 2), s(0, 3), s(2, 4)}

/-- Five-vertex signed simple graph of Section 3, Figure 1, with positive edges `(0,1)`, `(1,4)`,
`(3,4)` and negative edges `(0,2)`, `(0,3)`, `(2,4)`. -/
def fig1SignedGraph : SignedSimpleGraph (Fin 5) where
  graph := SimpleGraph.fromEdgeSet (fig1EdgeFinset : Set (Sym2 (Fin 5)))
  sign e := if e ∈ ({s(0, 1), s(1, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) then .pos else .neg

@[simp]
theorem fig1SignedGraph_adj_iff (u v : Fin 5) :
    fig1SignedGraph.graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 4), s(3, 4), s(0, 2), s(0, 3), s(2, 4)} :
        Finset (Sym2 (Fin 5))) ∧ u ≠ v := by
  simp [fig1SignedGraph, fig1EdgeFinset, SimpleGraph.fromEdgeSet_adj]

@[simp]
theorem fig1SignedGraph_sign (e : Sym2 (Fin 5)) :
    fig1SignedGraph.sign e =
      if e ∈ ({s(0, 1), s(1, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) then .pos else .neg := by
  rfl

/-- Decidable adjacency for `fig1SignedGraph.graph`. -/
instance instDecidableRelFig1SignedGraphAdj : DecidableRel fig1SignedGraph.graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig1SignedGraph_adj_iff u v).symm

/-- The edge-duplicated graph of `fig1SignedGraph` has `6` undirected edges and `12` directed
arcs. -/
theorem fig1SignedGraph_card_dart : Fintype.card fig1SignedGraph.graph.Dart = 12 := by
  rw [fig1SignedGraph.card_dart_eq_two_mul_card_edgeFinset]
  have hedge : fig1SignedGraph.graph.edgeFinset =
      ({s(0, 1), s(1, 4), s(3, 4), s(0, 2), s(0, 3), s(2, 4)} : Finset (Sym2 (Fin 5))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, fig1SignedGraph_adj_iff]
      revert u v
      decide
  rw [hedge]
  decide

/-- Verification of representative transition probabilities at `α = 1/2` on `fig1SignedGraph`:
`p(0, 1) = 1/2`, `p(0, 2) = 1/4`, `p(4, 1) = 1/4`, and `p(4, 2) = 1/2`. -/
theorem fig1SignedGraph_arcProb :
    fig1SignedGraph.arcProb (1 / 2) ⟨(0, 1), by simp⟩ = 1 / 2 ∧
      fig1SignedGraph.arcProb (1 / 2) ⟨(0, 2), by simp⟩ = 1 / 4 ∧
      fig1SignedGraph.arcProb (1 / 2) ⟨(4, 1), by simp⟩ = 1 / 4 ∧
      fig1SignedGraph.arcProb (1 / 2) ⟨(4, 2), by simp⟩ = 1 / 2 := by
  have hp0 : fig1SignedGraph.posOutDeg 0 = 1 := by
    rw [fig1SignedGraph.posOutDeg_eq_card_filter]
    simp only [fig1SignedGraph_adj_iff, fig1SignedGraph_sign]
    decide
  have hn0 : fig1SignedGraph.negOutDeg 0 = 2 := by
    rw [fig1SignedGraph.negOutDeg_eq_card_filter]
    simp only [fig1SignedGraph_adj_iff, fig1SignedGraph_sign]
    decide
  have hp4 : fig1SignedGraph.posOutDeg 4 = 2 := by
    rw [fig1SignedGraph.posOutDeg_eq_card_filter]
    simp only [fig1SignedGraph_adj_iff, fig1SignedGraph_sign]
    decide
  have hn4 : fig1SignedGraph.negOutDeg 4 = 1 := by
    rw [fig1SignedGraph.negOutDeg_eq_card_filter]
    simp only [fig1SignedGraph_adj_iff, fig1SignedGraph_sign]
    decide
  have hs01 : fig1SignedGraph.dartSign ⟨(0, 1), by simp⟩ = .pos := by
    rw [SignedSimpleGraph.dartSign_mk, fig1SignedGraph_sign]; decide
  have hs02 : fig1SignedGraph.dartSign ⟨(0, 2), by simp⟩ = .neg := by
    rw [SignedSimpleGraph.dartSign_mk, fig1SignedGraph_sign]; decide
  have hs41 : fig1SignedGraph.dartSign ⟨(4, 1), by simp⟩ = .pos := by
    rw [SignedSimpleGraph.dartSign_mk, fig1SignedGraph_sign]; decide
  have hs42 : fig1SignedGraph.dartSign ⟨(4, 2), by simp⟩ = .neg := by
    rw [SignedSimpleGraph.dartSign_mk, fig1SignedGraph_sign]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SignedSimpleGraph.arcProb_def, hp0, hn0, hs01]; norm_num
  · rw [SignedSimpleGraph.arcProb_def, hp0, hn0, hs02]; norm_num
  · rw [SignedSimpleGraph.arcProb_def, hp4, hn4, hs41]; norm_num
  · rw [SignedSimpleGraph.arcProb_def, hp4, hn4, hs42]; norm_num

end Fig1Example

end Papers.arxiv_2609_39890
