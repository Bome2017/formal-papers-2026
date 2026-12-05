module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant,
   "Characteristic adjacency matrix associated with a hypergraph", arXiv:2608.18747,
   https://arxiv.org/abs/2608.18747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18747.SpectralBounds

/-!
# Uniform Hypergraph Spectral Bounds, `2`-Section Degrees, and Loop Characterizations

This module formalizes the spectral bounds and $2$-section degree identities for $k$-uniform and
linear hypergraphs, together with the $1$-uniform quadratic form and isolated-loop zero-eigenvalue
characterizations and their sharpness counterexamples, from Section 4 of Alain Bretto and Alain
Faisant, *Characteristic adjacency matrix associated with a hypergraph* (`arXiv:2608.18747`), in
standard Lean axioms.

## Main declarations

- **Uniform and linear hypergraph bounds and $2$-section counterexample**:
  `rank_eq_of_isUniform`, `lambdaMax_bounds_of_isUniform`,
  `ncard_neighborSet_twoSection_eq_of_isUniform_of_isLinear`,
  `degree_twoSection_eq_of_isUniform_of_isLinear`,
  `maxDegreeTwoSection_eq_of_isUniform_of_isLinear`, `lambdaMax_bounds_of_isUniform_of_isLinear`,
  `uniformThreeCounterexample`, `isWellFormed_uniformThreeCounterexample`,
  `isSimple_uniformThreeCounterexample`, `not_isLinear_uniformThreeCounterexample`,
  `isUniform_three_uniformThreeCounterexample`, `maxDegree_uniformThreeCounterexample`,
  `maxDegreeTwoSection_uniformThreeCounterexample`,
  `maxDegreeTwoSection_lt_maxDegree_add_three_sub_two_uniformThreeCounterexample`,
  `maxDegreeTwoSection_lt_lambdaMax_uniformThreeCounterexample`.
- **One-uniform quadratic form and loop zero-eigenvalue characterizations**:
  `forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one`,
  `inner_adjEndo_self_eq_zero_of_isUniform_one_of_injOn`, `twoLoopsHypergraph`,
  `exists_inner_adjEndo_self_ne_zero_twoLoopsHypergraph`,
  `adjEndo_flagBasis_eq_zero_of_isolated_loop`, `zero_mem_spectrum_adjEndo_of_isolated_loop`,
  `twoLoopsWithEdgeHypergraph`, `zero_notMem_spectrum_adjEndo_twoLoopsWithEdgeHypergraph`.

## Source correspondence

- `articleJLAAA2026.tex`:
  - Section 4 Remark 5 (lines 524–526) and Remark 6 (lines 562–564):
    `forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one`,
    `inner_adjEndo_self_eq_zero_of_isUniform_one_of_injOn`,
    `zero_mem_spectrum_adjEndo_of_isolated_loop`.
  - Section 4 Corollary 4.5 (lines 629–639): `lambdaMax_bounds_of_isUniform`,
    `degree_twoSection_eq_of_isUniform_of_isLinear`,
    `maxDegreeTwoSection_eq_of_isUniform_of_isLinear`, `lambdaMax_bounds_of_isUniform_of_isLinear`.
-/

@[expose] public section

open scoped Finset InnerProductSpace

namespace Papers.arxiv_2608_18747

/-! ### 1. Uniform and Linear Hypergraph Bounds and $2$-Section Counterexample -/

section UniformAndCounterexample

variable {V E : Type*}

/-- Every $k$-uniform hypergraph with nonempty edge set has `rank H = k`. -/
theorem rank_eq_of_isUniform {H : MultiHypergraph V E} {k : ℕ} (hU : H.IsUniform k)
    (hne : H.edges.Nonempty) : rank H = k := by
  obtain ⟨e, he, hrank⟩ := exists_eq_rank hne
  exact hrank.symm.trans (hU e he)
/-- **General $k$-uniform eigenvalue bounds ($k \ge 2$).** For any $k$-uniform hypergraph `H`
with `2 ≤ k` and `H.flags.Nonempty`:
$k - 1 \le \lambda_{\max}(H) \le \Delta(H) + k - 2 \le (k - 1)\Delta(H)$. -/
theorem lambdaMax_bounds_of_isUniform {H : MultiHypergraph V E} [LinearOrder E] {k : ℕ}
    (hU : H.IsUniform k) (hk : 2 ≤ k) (hne : H.flags.Nonempty) :
    (k : ℝ) - 1 ≤ lambdaMax H ∧
      lambdaMax H ≤ (maxDegree H : ℝ) + k - 2 ∧
      (maxDegree H : ℝ) + k - 2 ≤ ((k - 1 : ℕ) : ℝ) * (maxDegree H : ℝ) := by
  obtain ⟨p₀, hp₀⟩ := id hne
  have hedges : H.edges.Nonempty := ⟨p₀.2, (MultiHypergraph.mem_flags_iff.mp hp₀).1⟩
  have hrank : rank H = k := rank_eq_of_isUniform hU hedges
  have hmaxD : 1 ≤ maxDegree H :=
    (two_le_degree_add_card_inc_of_mem_flags hp₀).1.trans (degree_le_maxDegree H p₀.1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrank]; exact rank_sub_one_le_lambdaMax hne
  · refine (lambdaMax_le_max_degree_add_card_sub_two hne).trans ?_
    have hsup : H.flags.sup' hne (fun p ↦ H.degree p.1 + #(H.inc p.2) - 2) ≤
        maxDegree H + k - 2 := by
      refine Finset.sup'_le hne _ fun p hp ↦ ?_
      rw [hU p.2 (MultiHypergraph.mem_flags_iff.mp hp).1]
      have hd := degree_le_maxDegree H p.1; omega
    calc ((H.flags.sup' hne fun p ↦ H.degree p.1 + #(H.inc p.2) - 2 : ℕ) : ℝ)
        ≤ ((maxDegree H + k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hsup
      _ = (maxDegree H : ℝ) + k - 2 := by
          have hle : 2 ≤ maxDegree H + k := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_ofNat]
  · have hk1 : 1 ≤ k := by omega
    have hmaxD_r : (1 : ℝ) ≤ (maxDegree H : ℝ) := by exact_mod_cast hmaxD
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub hk1, Nat.cast_one]; nlinarith
/-- Neighbor-set cardinality in `twoSection H` for a linear $k$-uniform hypergraph. -/
theorem ncard_neighborSet_twoSection_eq_of_isUniform_of_isLinear {H : MultiHypergraph V E}
    {k : ℕ} (hU : H.IsUniform k) (hlin : IsLinear H) (x : H.verts) :
    ((twoSection H).neighborSet x).ncard = (k - 1) * H.degree x.1 := by
  classical
  let S : Finset (Σ _ : E, V) := (H.incEdges x.1).sigma fun e ↦ (H.inc e).erase x.1
  have hcard_S : #S = (k - 1) * H.degree x.1 := by
    rw [Finset.card_sigma]
    have hterm : ∀ e ∈ H.incEdges x.1, #((H.inc e).erase x.1) = k - 1 := fun e he ↦ by
      obtain ⟨he_edges, hx_inc⟩ := MultiHypergraph.mem_incEdges_iff.mp he
      rw [Finset.card_erase_of_mem hx_inc, hU e he_edges]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
      MultiHypergraph.degree_def]
  let f : S → (twoSection H).neighborSet x := fun p ↦
    let he := (Finset.mem_sigma.mp p.2).1
    let hy := (Finset.mem_sigma.mp p.2).2
    let he_inc := MultiHypergraph.mem_incEdges_iff.mp he
    let hy_mem := Finset.mem_of_mem_erase hy
    ⟨⟨p.1.2, H.inc_subset_verts he_inc.1 hy_mem⟩,
      twoSection_adj.mpr ⟨fun hxy ↦ (Finset.ne_of_mem_erase hy) (congrArg Subtype.val hxy).symm,
        p.1.1, he_inc.1, he_inc.2, hy_mem⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ hf ↦ ?_, fun y ↦ ?_⟩
    · have hy_eq : p₁.1.2 = p₂.1.2 := congrArg (fun z : (twoSection H).neighborSet x ↦ z.1.1) hf
      obtain ⟨he₁, hy₁⟩ := Finset.mem_sigma.mp p₁.2
      obtain ⟨he₂, hy₂⟩ := Finset.mem_sigma.mp p₂.2
      obtain ⟨he₁_ed, hx₁⟩ := MultiHypergraph.mem_incEdges_iff.mp he₁
      obtain ⟨he₂_ed, hx₂⟩ := MultiHypergraph.mem_incEdges_iff.mp he₂
      have hy₁_mem : p₁.1.2 ∈ H.inc p₁.1.1 := Finset.mem_of_mem_erase hy₁
      have hy₂_mem : p₁.1.2 ∈ H.inc p₂.1.1 := hy_eq ▸ Finset.mem_of_mem_erase hy₂
      have he_eq : p₁.1.1 = p₂.1.1 := by
        by_contra hne_e
        have hxy := isLinear_iff_forall.mp hlin he₁_ed he₂_ed hne_e hx₁ hx₂ hy₁_mem hy₂_mem
        exact (Finset.ne_of_mem_erase hy₁) hxy.symm
      exact Subtype.ext (Sigma.ext he_eq (heq_of_eq hy_eq))
    · obtain ⟨hne_xy, e, he_ed, hx_inc, hy_inc⟩ := twoSection_adj.mp y.2
      have hne_val : y.1.1 ≠ x.1 := fun h ↦ hne_xy (Subtype.ext h.symm)
      have hmem : (⟨e, y.1.1⟩ : Σ _ : E, V) ∈ S :=
        Finset.mem_sigma.mpr ⟨MultiHypergraph.mem_incEdges_iff.mpr ⟨he_ed, hx_inc⟩,
          Finset.mem_erase.mpr ⟨hne_val, hy_inc⟩⟩
      exact ⟨⟨⟨e, y.1.1⟩, hmem⟩, Subtype.ext (Subtype.ext rfl)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe, hcard_S]
/-- **Vertex degree in $[H]_2$ for linear $k$-uniform hypergraphs.** Every active vertex
`x : H.verts` has `2`-section degree `(k - 1) * H.degree x.1`. -/
theorem degree_twoSection_eq_of_isUniform_of_isLinear {H : MultiHypergraph V E} {k : ℕ}
    (hU : H.IsUniform k) (hlin : IsLinear H) [DecidableRel (twoSection H).Adj] (x : H.verts) :
    (twoSection H).degree x = (k - 1) * H.degree x.1 := by
  rw [← SimpleGraph.ncard_neighborSet,
    ncard_neighborSet_twoSection_eq_of_isUniform_of_isLinear hU hlin x]
/-- **Maximum degree of $[H]_2$ for linear $k$-uniform hypergraphs:**
$\Delta([H]_2) = (k - 1)\Delta(H)$. -/
theorem maxDegreeTwoSection_eq_of_isUniform_of_isLinear {H : MultiHypergraph V E} {k : ℕ}
    (hU : H.IsUniform k) (hlin : IsLinear H) :
    maxDegreeTwoSection H = (k - 1) * maxDegree H := by
  let _ : DecidableRel (twoSection H).Adj := Classical.decRel _
  rw [maxDegreeTwoSection_def,
    Subsingleton.elim (Classical.decRel (twoSection H).Adj) inferInstance]
  simp_rw [degree_twoSection_eq_of_isUniform_of_isLinear hU hlin]
  refine le_antisymm
    (Finset.sup_le fun x _ ↦ Nat.mul_le_mul_left (k - 1) (degree_le_maxDegree H x.1)) ?_
  by_cases hne : H.verts.Nonempty
  · obtain ⟨x₀, hx₀, hsup⟩ := exists_eq_maxDegree hne
    rw [← hsup]
    exact Finset.le_sup (f := fun x : H.verts ↦ (k - 1) * H.degree x.1)
      (Finset.mem_univ ⟨x₀, hx₀⟩)
  · rw [maxDegree_def, Finset.not_nonempty_iff_eq_empty.mp hne]; simp
/-- **Linear $k$-uniform eigenvalue bounds ($k \ge 2$).** For any linear $k$-uniform hypergraph
`H` with `2 ≤ k` and `H.flags.Nonempty`:
$k - 1 \le \lambda_{\max}(H) \le \Delta(H) + k - 2 \le \Delta([H]_2)$. -/
theorem lambdaMax_bounds_of_isUniform_of_isLinear {H : MultiHypergraph V E} [LinearOrder E]
    {k : ℕ} (hU : H.IsUniform k) (hk : 2 ≤ k) (hlin : IsLinear H) (hne : H.flags.Nonempty) :
    (k : ℝ) - 1 ≤ lambdaMax H ∧
      lambdaMax H ≤ (maxDegree H : ℝ) + k - 2 ∧
      (maxDegree H : ℝ) + k - 2 ≤ (maxDegreeTwoSection H : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := lambdaMax_bounds_of_isUniform hU hk hne
  refine ⟨h1, h2, h3.trans_eq ?_⟩
  rw [maxDegreeTwoSection_eq_of_isUniform_of_isLinear hU hlin, Nat.cast_mul]
/-- Well-formed simple $3$-uniform non-linear counterexample on `Fin 4` vertices and `Fin 3`
hyperedges (`{0, 1, 2}`, `{0, 1, 3}`, `{0, 2, 3}`), refuting $\Delta(H) + k - 2 \le \Delta([H]_2)$
and $\lambda_{\max}(H) \le \Delta([H]_2)$ without `IsLinear H`. -/
def uniformThreeCounterexample : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1, 2} | 1 => {0, 1, 3} | 2 => {0, 2, 3}
  inc_subset_verts e _ := by fin_cases e <;> decide
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))
/-- `uniformThreeCounterexample` has `9` flags. -/
@[simp] theorem card_flags_uniformThreeCounterexample :
    #uniformThreeCounterexample.flags = 9 := by
  rw [← MultiHypergraph.sum_card_inc_eq_card_flags]; decide
private lemma degree_uniformThree_eq {v : Fin 4} {S : Finset (Fin 3)}
    (hS : ∀ e : Fin 3,
      (e ∈ uniformThreeCounterexample.edges ∧ v ∈ uniformThreeCounterexample.inc e) ↔ e ∈ S) :
    uniformThreeCounterexample.degree v = #S := by
  rw [MultiHypergraph.degree_def]; congr 1; ext e; rw [MultiHypergraph.mem_incEdges_iff, hS]
/-- Vertex degrees of `uniformThreeCounterexample`: `(3, 2, 2, 2)`. -/
theorem degree_uniformThreeCounterexample :
    uniformThreeCounterexample.degree 0 = 3 ∧ uniformThreeCounterexample.degree 1 = 2 ∧
      uniformThreeCounterexample.degree 2 = 2 ∧ uniformThreeCounterexample.degree 3 = 2 :=
  ⟨degree_uniformThree_eq (S := {0, 1, 2}) (fun e ↦ by fin_cases e <;> decide),
   degree_uniformThree_eq (S := {0, 1}) (fun e ↦ by fin_cases e <;> decide),
   degree_uniformThree_eq (S := {0, 2}) (fun e ↦ by fin_cases e <;> decide),
   degree_uniformThree_eq (S := {1, 2}) (fun e ↦ by fin_cases e <;> decide)⟩
/-- `uniformThreeCounterexample` is well-formed (no isolated vertices and no empty hyperedges). -/
theorem isWellFormed_uniformThreeCounterexample : IsWellFormed uniformThreeCounterexample := by
  rw [isWellFormed_iff]
  obtain ⟨h0, h1, h2, h3⟩ := degree_uniformThreeCounterexample
  refine ⟨fun x _ ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩
  fin_cases x
  · change uniformThreeCounterexample.degree 0 ≠ 0; omega
  · change uniformThreeCounterexample.degree 1 ≠ 0; omega
  · change uniformThreeCounterexample.degree 2 ≠ 0; omega
  · change uniformThreeCounterexample.degree 3 ≠ 0; omega
/-- `uniformThreeCounterexample` is a simple hypergraph (injective `inc` and loopless). -/
theorem isSimple_uniformThreeCounterexample : IsSimple uniformThreeCounterexample := by
  refine ⟨fun e₁ _ e₂ _ h ↦ ?_, fun e _ ↦ by fin_cases e <;> decide⟩
  fin_cases e₁ <;> fin_cases e₂ <;> revert h <;> decide
/-- `uniformThreeCounterexample` is not linear (`inc 0 ∩ inc 1 = {0, 1}`). -/
theorem not_isLinear_uniformThreeCounterexample : ¬ IsLinear uniformThreeCounterexample := by
  rw [isLinear_iff_card_inter_le_one]; intro h
  have h01 := h (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (1 : Fin 3)) (by decide)
  revert h01; decide
/-- `uniformThreeCounterexample` is $3$-uniform. -/
theorem isUniform_three_uniformThreeCounterexample : uniformThreeCounterexample.IsUniform 3 := by
  intro e _; fin_cases e <;> decide
/-- `maxDegree uniformThreeCounterexample = 3`. -/
@[simp] theorem maxDegree_uniformThreeCounterexample :
    maxDegree uniformThreeCounterexample = 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := degree_uniformThreeCounterexample
  refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) ?_
  · fin_cases x
    · change uniformThreeCounterexample.degree 0 ≤ 3; omega
    · change uniformThreeCounterexample.degree 1 ≤ 3; omega
    · change uniformThreeCounterexample.degree 2 ≤ 3; omega
    · change uniformThreeCounterexample.degree 3 ≤ 3; omega
  · have hle := degree_le_maxDegree uniformThreeCounterexample 0; omega
/-- `maxDegreeTwoSection uniformThreeCounterexample = 3` ($[H]_2 \cong K_4$). -/
@[simp] theorem maxDegreeTwoSection_uniformThreeCounterexample :
    maxDegreeTwoSection uniformThreeCounterexample = 3 := by
  let _ : DecidableRel (twoSection uniformThreeCounterexample).Adj := Classical.decRel _
  let φ : twoSection uniformThreeCounterexample ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := ⟨Subtype.val, fun v ↦ ⟨v, Finset.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, SimpleGraph.top_adj, twoSection_adj]
        refine ⟨fun hne ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩,
          fun h ↦ fun hv ↦ h.1 (Subtype.ext hv)⟩
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        change u ≠ v at hne
        change ∃ e ∈ (Finset.univ : Finset (Fin 3)),
          u ∈ uniformThreeCounterexample.inc e ∧ v ∈ uniformThreeCounterexample.inc e
        clear hu hv
        fin_cases u <;> fin_cases v <;> revert hne <;> decide }
  have hdeg : ∀ x : uniformThreeCounterexample.verts,
      (twoSection uniformThreeCounterexample).degree x = 3 := fun x ↦ by
    rw [← φ.degree_eq x]
    have htop_deg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by decide
    exact htop_deg (φ x)
  rw [maxDegreeTwoSection_def, Subsingleton.elim
    (Classical.decRel (twoSection uniformThreeCounterexample).Adj) inferInstance]
  simp_rw [hdeg]
  exact Finset.sup_const ⟨⟨0, Finset.mem_univ 0⟩, Finset.mem_univ _⟩ 3
/-- On `uniformThreeCounterexample`, $\Delta([H]_2) = 3 < 4 = \Delta(H) + 3 - 2$. -/
theorem maxDegreeTwoSection_lt_maxDegree_add_three_sub_two_uniformThreeCounterexample :
    (maxDegreeTwoSection uniformThreeCounterexample : ℝ) <
      (maxDegree uniformThreeCounterexample : ℝ) + 3 - 2 := by
  rw [maxDegreeTwoSection_uniformThreeCounterexample, maxDegree_uniformThreeCounterexample]
  norm_num
private def ceFlags : Finset (Fin 4 × Fin 3) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ∈ uniformThreeCounterexample.inc p.2
private lemma uniformThreeCounterexample_flags_eq :
    uniformThreeCounterexample.flags = ceFlags := by
  ext p
  rw [MultiHypergraph.mem_flags_iff, ceFlags, Finset.mem_filter]
  simp [uniformThreeCounterexample]
private def ceVecGaussian : Fin 4 × Fin 3 → GaussianInt
  | (0, 0) => ⟨2, 0⟩
  | (1, 0) => ⟨2, 0⟩
  | (2, 0) => ⟨2, 0⟩
  | (0, 1) => ⟨1, -2⟩
  | (1, 1) => ⟨1, -1⟩
  | (3, 1) => ⟨1, -1⟩
  | (0, 2) => ⟨-1, -2⟩
  | (2, 2) => ⟨-1, -1⟩
  | (3, 2) => ⟨-1, -1⟩
  | _ => 0
private def ceAdjGaussian (p q : Fin 4 × Fin 3) : GaussianInt :=
  if p.1 ≠ q.1 ∧ p.2 = q.2 then 1
  else if p.1 = q.1 ∧ p.2 = q.2 then 0
  else if p.1 = q.1 ∧ p.2 < q.2 then ⟨0, 1⟩
  else if p.1 = q.1 ∧ q.2 < p.2 then ⟨0, -1⟩
  else 0
private def ceConj (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩
private lemma ceFlags_norm_sq :
    (∑ p ∈ ceFlags, ((ceVecGaussian p).re ^ 2 + (ceVecGaussian p).im ^ 2) : ℤ) = 30 := by decide
private lemma ceFlags_quad_re :
    (∑ p ∈ ceFlags, ∑ q ∈ ceFlags,
      (ceConj (ceVecGaussian q) * ceAdjGaussian q p * ceVecGaussian p).re : ℤ) = 92 := by decide
/-- **Spectral counterexample without linearity.** On the well-formed simple $3$-uniform hypergraph
`uniformThreeCounterexample`, $\Delta([H]_2) = 3 < 46 / 15 \le \lambda_{\max}(H)$. -/
theorem maxDegreeTwoSection_lt_lambdaMax_uniformThreeCounterexample :
    (maxDegreeTwoSection uniformThreeCounterexample : ℝ) <
      lambdaMax uniformThreeCounterexample := by
  rw [maxDegreeTwoSection_uniformThreeCounterexample]
  let w : EuclideanSpace ℂ uniformThreeCounterexample.flags :=
    WithLp.toLp 2 fun p ↦ GaussianInt.toComplex (ceVecGaussian p.1)
  have hw_norm : ‖w‖ ^ 2 = 30 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ p : uniformThreeCounterexample.flags,
        ‖w p‖ ^ 2 = (((ceVecGaussian p.1).re ^ 2 + (ceVecGaussian p.1).im ^ 2 : ℤ) : ℝ) :=
      fun p ↦ by
        change ‖GaussianInt.toComplex (ceVecGaussian p.1)‖ ^ 2 = _
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [GaussianInt.toComplex_def, Complex.add_re, Complex.intCast_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
          Int.cast_add, Int.cast_pow]
        ring
    simp_rw [hterm]
    rw [Finset.sum_coe_sort uniformThreeCounterexample.flags
      (fun p ↦ (((ceVecGaussian p).re ^ 2 + (ceVecGaussian p).im ^ 2 : ℤ) : ℝ)),
      uniformThreeCounterexample_flags_eq, ← Int.cast_sum, ceFlags_norm_sq]
    norm_num
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  have hadj_entry : ∀ p q : uniformThreeCounterexample.flags,
      adjMatrix uniformThreeCounterexample p q =
        GaussianInt.toComplex (ceAdjGaussian p.1 q.1) := fun p q ↦ by
    rw [adjMatrix_apply_of_decidableEq]
    simp only [ceAdjGaussian]
    split_ifs <;> simp [GaussianInt.toComplex_def]
  have hconj_toComplex : ∀ z : GaussianInt,
      starRingEnd ℂ (GaussianInt.toComplex z) = GaussianInt.toComplex (ceConj z) := fun z ↦ by
    rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def, ceConj, map_add, map_mul,
      map_intCast, map_intCast, Complex.conj_I, Int.cast_neg]
    ring
  have hw_quad : RCLike.re ⟪adjEndo uniformThreeCounterexample w, w⟫_ℂ = 92 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply', adjEndo_apply, map_sum, Finset.sum_mul, map_mul]
    have hterm : ∀ p q : uniformThreeCounterexample.flags,
        starRingEnd ℂ (adjMatrix uniformThreeCounterexample p q) *
          starRingEnd ℂ (w q) * w p =
        GaussianInt.toComplex
          (ceConj (ceVecGaussian q.1) * ceAdjGaussian q.1 p.1 * ceVecGaussian p.1) := fun p q ↦ by
      have hsymm : starRingEnd ℂ (adjMatrix uniformThreeCounterexample p q) =
          adjMatrix uniformThreeCounterexample q p :=
        (isHermitian_adjMatrix uniformThreeCounterexample).apply q p
      rw [hsymm, hadj_entry]
      change GaussianInt.toComplex (ceAdjGaussian q.1 p.1) *
          starRingEnd ℂ (GaussianInt.toComplex (ceVecGaussian q.1)) *
          GaussianInt.toComplex (ceVecGaussian p.1) = _
      rw [hconj_toComplex, ← map_mul, ← map_mul]
      congr 1; ring
    simp_rw [hterm]
    have hre_z : ∀ z : GaussianInt, RCLike.re (GaussianInt.toComplex z) = (z.re : ℝ) := fun z ↦ by
      simp only [RCLike.re_eq_complex_re, GaussianInt.toComplex_def, Complex.add_re,
        Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.intCast_im, Complex.I_im]
      ring
    simp_rw [hre_z]
    have hcoe : (∑ p : uniformThreeCounterexample.flags, ∑ q : uniformThreeCounterexample.flags,
          (((ceConj (ceVecGaussian q.1) * ceAdjGaussian q.1 p.1 *
            ceVecGaussian p.1).re : ℤ) : ℝ)) =
        ∑ p ∈ ceFlags, ∑ q ∈ ceFlags,
          (((ceConj (ceVecGaussian q) * ceAdjGaussian q p *
            ceVecGaussian p).re : ℤ) : ℝ) := by
      rw [← uniformThreeCounterexample_flags_eq,
        Finset.sum_coe_sort uniformThreeCounterexample.flags
          (fun x ↦ ∑ q : uniformThreeCounterexample.flags,
            (((ceConj (ceVecGaussian q.1) * ceAdjGaussian q.1 x *
              ceVecGaussian x).re : ℤ) : ℝ))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact Finset.sum_coe_sort uniformThreeCounterexample.flags
        (fun y ↦ (((ceConj (ceVecGaussian y) * ceAdjGaussian y p *
          ceVecGaussian p).re : ℤ) : ℝ))
    rw [hcoe]
    have hint : (∑ p ∈ ceFlags, ∑ q ∈ ceFlags,
          (((ceConj (ceVecGaussian q) * ceAdjGaussian q p *
            ceVecGaussian p).re : ℤ) : ℝ)) =
        ((∑ p ∈ ceFlags, ∑ q ∈ ceFlags,
          (ceConj (ceVecGaussian q) * ceAdjGaussian q p * ceVecGaussian p).re : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hint, ceFlags_quad_re]; norm_num
  have hray := hermitianRayleigh_le_lambdaMax uniformThreeCounterexample hw_ne
  rw [hermitianRayleigh_def, hw_quad, hw_norm] at hray
  push_cast; linarith

end UniformAndCounterexample

/-! ### 2. One-Uniform Quadratic Form and Loop Eigenvalue Characterizations -/

section LoopRemarks

variable {V E : Type*}

/-- **Quadratic form characterization for $1$-uniform hypergraphs.** When `H.IsUniform 1`,
$\langle \mathfrak{A}_H(\xi), \xi \rangle = 0$ for all $\xi$ holds if and only if every vertex in
`H.verts` has degree at most `1`. -/
theorem forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one {H : MultiHypergraph V E}
    [LinearOrder E] (h1 : H.IsUniform 1) :
    (∀ ξ : EuclideanSpace ℂ H.flags, ⟪adjEndo H ξ, ξ⟫_ℂ = 0) ↔ ∀ x ∈ H.verts, H.degree x ≤ 1 := by
  refine ⟨fun hzero x hx ↦ ?_, fun hdeg ξ ↦ ?_⟩
  · by_cases hpos : 0 < H.degree x
    · have hne_flags : H.flags.Nonempty := by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by rwa [← MultiHypergraph.degree_def] :
          0 < #(H.incEdges x))
        exact ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr (MultiHypergraph.mem_incEdges_iff.mp he)⟩
      have hS0 : {r : ℝ | ∃ ξ : EuclideanSpace ℂ H.flags, ‖ξ‖ = 1 ∧
          RCLike.re ⟪adjEndo H ξ, ξ⟫_ℂ = r} = {0} := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨ξ, _, hr⟩ ↦ by rw [← hr, hzero ξ]; simp, fun hr ↦ ?_⟩
        subst hr
        obtain ⟨p₀, hp₀⟩ := hne_flags
        refine ⟨flagBasis H ⟨p₀, hp₀⟩, (flagBasis H).orthonormal.1 ⟨p₀, hp₀⟩, ?_⟩
        rw [hzero]; simp
      have hmax0 : lambdaMax H = 0 := by
        rw [lambdaMax_eq_sSup_unit_sphere hne_flags, hS0, csSup_singleton]
      have hmin0 : lambdaMin H = 0 := by
        rw [lambdaMin_eq_sInf_unit_sphere hne_flags, hS0, csInf_singleton]
      have heig0 : ∀ i : Fin #H.flags, charEigenvalues₀ H i = 0 := fun i ↦
        le_antisymm ((charEigenvalues₀_le_lambdaMax H i).trans_eq hmax0)
          (hmin0.symm.trans_le (lambdaMin_le_charEigenvalues₀ H i))
      have hsum0 : ∑ p ∈ H.flags, (H.degree p.1 + #(H.inc p.2) - 2) = 0 := by
        have hsq := sum_sq_charEigenvalues₀_eq_natCast H
        simp_rw [heig0, zero_pow two_ne_zero, Finset.sum_const_zero] at hsq
        exact_mod_cast hsq.symm
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rwa [← MultiHypergraph.degree_def] :
        0 < #(H.incEdges x))
      have hp : (x, e) ∈ H.flags :=
        MultiHypergraph.mem_flags_iff.mpr (MultiHypergraph.mem_incEdges_iff.mp he)
      have hterm0 : H.degree x + #(H.inc e) - 2 = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp).trans_eq hsum0)
      have hcard1 : #(H.inc e) = 1 := h1 e (MultiHypergraph.mem_incEdges_iff.mp he).1
      omega
    · omega
  · have hadj0 : ∀ p q : H.flags, adjMatrix H p q = 0 := fun p q ↦ by
      have hp := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp p.2
      have hq := MultiHypergraph.mem_flags_iff_mem_verts_and_edges.mp q.2
      by_cases hx : p.1.1 = q.1.1
      · have hp_inc : p.1.2 ∈ H.incEdges p.1.1 :=
          MultiHypergraph.mem_incEdges_iff.mpr ⟨hp.2.1, hp.2.2⟩
        have hq_inc : q.1.2 ∈ H.incEdges p.1.1 :=
          MultiHypergraph.mem_incEdges_iff.mpr ⟨hq.2.1, hx.symm ▸ hq.2.2⟩
        have he : p.1.2 = q.1.2 :=
          Finset.card_le_one.mp (by rw [← MultiHypergraph.degree_def]; exact hdeg p.1.1 hp.1)
            p.1.2 hp_inc q.1.2 hq_inc
        exact adjMatrix_apply_eq_vert_eq_edge hx he
      · have he : p.1.2 ≠ q.1.2 := fun heq ↦ hx <|
          Finset.card_le_one.mp (le_of_eq (h1 p.1.2 hp.2.1))
            p.1.1 hp.2.2 q.1.1 (heq.symm ▸ hq.2.2)
        exact adjMatrix_apply_diff_vert_diff_edge hx he
    have hendo0 : adjEndo H ξ = 0 := by ext p; simp [adjEndo_apply, hadj0]
    rw [hendo0, inner_zero_left]
/-- **Vanishing quadratic form for $1$-uniform hypergraphs without parallel loops.** -/
theorem inner_adjEndo_self_eq_zero_of_isUniform_one_of_injOn {H : MultiHypergraph V E}
    [LinearOrder E] (h1 : H.IsUniform 1) (hinj : Set.InjOn H.inc (H.edges : Set E))
    (ξ : EuclideanSpace ℂ H.flags) :
    ⟪adjEndo H ξ, ξ⟫_ℂ = 0 := by
  refine (forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one h1).mpr (fun x _ ↦ ?_) ξ
  rw [MultiHypergraph.degree_def, Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  obtain ⟨he₁E, hx₁⟩ := MultiHypergraph.mem_incEdges_iff.mp he₁
  obtain ⟨he₂E, hx₂⟩ := MultiHypergraph.mem_incEdges_iff.mp he₂
  have hsing₁ : H.inc e₁ = {x} :=
    Finset.card_eq_one.mp (h1 e₁ he₁E) |>.elim fun y hy ↦ by
      have : x = y := Finset.mem_singleton.mp (hy ▸ hx₁); subst this; exact hy
  have hsing₂ : H.inc e₂ = {x} :=
    Finset.card_eq_one.mp (h1 e₂ he₂E) |>.elim fun y hy ↦ by
      have : x = y := Finset.mem_singleton.mp (hy ▸ hx₂); subst this; exact hy
  exact hinj he₁E he₂E (hsing₁.trans hsing₂.symm)
/-- Well-formed $1$-uniform multi-hypergraph with two parallel loops on a single vertex. -/
def twoLoopsHypergraph : MultiHypergraph (Fin 1) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := {0}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))
/-- **Counterexample for $1$-uniform multi-hypergraphs with parallel loops.** `twoLoopsHypergraph`
is well-formed and $1$-uniform, yet admits $\xi$ with
$\langle \mathfrak{A}_H(\xi), \xi \rangle \neq 0$. -/
theorem exists_inner_adjEndo_self_ne_zero_twoLoopsHypergraph :
    IsWellFormed twoLoopsHypergraph ∧ twoLoopsHypergraph.IsUniform 1 ∧
      ∃ ξ : EuclideanSpace ℂ twoLoopsHypergraph.flags,
        ⟪adjEndo twoLoopsHypergraph ξ, ξ⟫_ℂ ≠ 0 := by
  have hdeg0 : twoLoopsHypergraph.degree 0 = 2 := by
    rw [MultiHypergraph.degree_def]
    have : twoLoopsHypergraph.incEdges 0 = Finset.univ := by
      ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e <;> decide
    rw [this]; decide
  have hunif : twoLoopsHypergraph.IsUniform 1 := fun e _ ↦ by fin_cases e <;> decide
  refine ⟨?_, hunif, ?_⟩
  · rw [isWellFormed_iff]
    exact ⟨fun x _ ↦ by fin_cases x; change twoLoopsHypergraph.degree 0 ≠ 0; omega,
      fun e _ ↦ by fin_cases e <;> decide⟩
  · by_contra! hzero
    have hle := (forall_inner_adjEndo_self_eq_zero_iff_of_isUniform_one hunif).mp hzero 0
      (Finset.mem_univ 0)
    omega
/-- An isolated loop (`#(H.inc e) = 1` and `H.degree x = 1`) defines a kernel vector of
`adjEndo H`. -/
theorem adjEndo_flagBasis_eq_zero_of_isolated_loop {H : MultiHypergraph V E} [LinearOrder E]
    {x : V} {e : E} (he : e ∈ H.edges) (hxe : x ∈ H.inc e)
    (hcard : #(H.inc e) = 1) (hdeg : H.degree x = 1) :
    adjEndo H (flagBasis H ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hxe⟩⟩) = 0 := by
  classical
  let p : H.flags := ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hxe⟩⟩
  have hbp : flagBasis H p = EuclideanSpace.single p 1 := by simp [flagBasis_def]
  change adjEndo H (flagBasis H p) = 0
  rw [hbp]
  ext q
  simp only [adjEndo_apply, PiLp.zero_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single p (fun r _ hrp ↦ by simp [hrp])
    (fun hp ↦ False.elim (hp (Finset.mem_univ p)))]
  simp only [↓reduceIte, mul_one]
  have hq := MultiHypergraph.mem_flags_iff.mp q.2
  by_cases hx : q.1.1 = x
  · have hq_inc : q.1.2 ∈ H.incEdges x := MultiHypergraph.mem_incEdges_iff.mpr ⟨hq.1, hx ▸ hq.2⟩
    have hp_inc : e ∈ H.incEdges x := MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hxe⟩
    have heq : q.1.2 = e := Finset.card_le_one.mp
      (le_of_eq (by rwa [← MultiHypergraph.degree_def])) q.1.2 hq_inc e hp_inc
    exact adjMatrix_apply_eq_vert_eq_edge hx heq
  · have heq : q.1.2 ≠ e := fun h ↦ hx <|
      Finset.card_le_one.mp (le_of_eq hcard) q.1.1 (h ▸ hq.2) x hxe
    exact adjMatrix_apply_diff_vert_diff_edge hx heq
/-- **Zero eigenvalue from an isolated loop.** If `e ∈ H.edges` is a loop (`#(H.inc e) = 1`) at a
degree-`1` vertex `x ∈ H.inc e`, then `0 ∈ spectrum ℂ (adjEndo H)`. -/
theorem zero_mem_spectrum_adjEndo_of_isolated_loop {H : MultiHypergraph V E} [LinearOrder E]
    {x : V} {e : E} (he : e ∈ H.edges) (hxe : x ∈ H.inc e)
    (hcard : #(H.inc e) = 1) (hdeg : H.degree x = 1) :
    (0 : ℂ) ∈ spectrum ℂ (adjEndo H) := by
  rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]
  rintro ⟨u, hu⟩
  let p : H.flags := ⟨(x, e), MultiHypergraph.mem_flags_iff.mpr ⟨he, hxe⟩⟩
  have hzero : (u : Module.End ℂ (EuclideanSpace ℂ H.flags)) (flagBasis H p) = 0 := by
    rw [hu]; exact adjEndo_flagBasis_eq_zero_of_isolated_loop he hxe hcard hdeg
  have hbp : flagBasis H p = 0 := by
    calc flagBasis H p = ((u⁻¹ * u : Units _) : Module.End ℂ _) (flagBasis H p) := by simp
      _ = (↑u⁻¹ : Module.End ℂ _) ((u : Module.End ℂ _) (flagBasis H p)) := rfl
      _ = 0 := by rw [hzero, map_zero]
  have hnorm : ‖flagBasis H p‖ = 1 := (flagBasis H).orthonormal.1 p
  rw [hbp, norm_zero] at hnorm
  exact zero_ne_one hnorm
/-- Well-formed linear hypergraph on `Fin 2` and `Fin 3` with distinct hyperedges `{0}`, `{1}`, and
`{0, 1}` (two non-isolated loops and one `2`-edge). -/
def twoLoopsWithEdgeHypergraph : MultiHypergraph (Fin 2) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0} | 1 => {1} | 2 => {0, 1}
  inc_subset_verts e _ := by fin_cases e <;> decide
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))
/-- **Counterexample for non-isolated loops.** `twoLoopsWithEdgeHypergraph` is well-formed, linear,
has pairwise distinct hyperedges, and contains loops (`#(inc 0) = 1`), yet
`0 ∉ spectrum ℂ (adjEndo twoLoopsWithEdgeHypergraph)`. -/
theorem zero_notMem_spectrum_adjEndo_twoLoopsWithEdgeHypergraph :
    IsWellFormed twoLoopsWithEdgeHypergraph ∧
      Set.InjOn twoLoopsWithEdgeHypergraph.inc (twoLoopsWithEdgeHypergraph.edges : Set (Fin 3)) ∧
      IsLinear twoLoopsWithEdgeHypergraph ∧
      (∃ e ∈ twoLoopsWithEdgeHypergraph.edges, #(twoLoopsWithEdgeHypergraph.inc e) = 1) ∧
      (0 : ℂ) ∉ spectrum ℂ (adjEndo twoLoopsWithEdgeHypergraph) := by
  have hdeg : ∀ x : Fin 2, twoLoopsWithEdgeHypergraph.degree x = 2 := fun x ↦ by
    fin_cases x
    · change twoLoopsWithEdgeHypergraph.degree 0 = 2
      rw [MultiHypergraph.degree_def]
      have : twoLoopsWithEdgeHypergraph.incEdges 0 = {0, 2} := by
        ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e <;> decide
      rw [this]; decide
    · change twoLoopsWithEdgeHypergraph.degree 1 = 2
      rw [MultiHypergraph.degree_def]
      have : twoLoopsWithEdgeHypergraph.incEdges 1 = {1, 2} := by
        ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e <;> decide
      rw [this]; decide
  refine ⟨?_, ?_, ?_, ⟨0, Finset.mem_univ 0, by decide⟩, ?_⟩
  · rw [isWellFormed_iff]
    exact ⟨fun x _ ↦ by rw [hdeg x]; decide, fun e _ ↦ by fin_cases e <;> decide⟩
  · intro e₁ _ e₂ _ h; fin_cases e₁ <;> fin_cases e₂ <;> revert h <;> decide
  · rw [isLinear_iff_card_inter_le_one]
    intro e₁ _ e₂ _ hne; fin_cases e₁ <;> fin_cases e₂ <;> revert hne <;> decide
  · rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, Module.End.isUnit_iff, not_not]
    suffices hinj : Function.Injective (adjEndo twoLoopsWithEdgeHypergraph) from
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    let f00 : twoLoopsWithEdgeHypergraph.flags :=
      ⟨(0, 0), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 0, by decide⟩⟩
    let f11 : twoLoopsWithEdgeHypergraph.flags :=
      ⟨(1, 1), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 1, by decide⟩⟩
    let f02 : twoLoopsWithEdgeHypergraph.flags :=
      ⟨(0, 2), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 2, by decide⟩⟩
    let f12 : twoLoopsWithEdgeHypergraph.flags :=
      ⟨(1, 2), MultiHypergraph.mem_flags_iff.mpr ⟨Finset.mem_univ 2, by decide⟩⟩
    have huniv :
        (Finset.univ : Finset twoLoopsWithEdgeHypergraph.flags) = {f00, f11, f02, f12} := by
      ext ⟨⟨v, e⟩, hmem⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      have hinc : v ∈ twoLoopsWithEdgeHypergraph.inc e :=
        (MultiHypergraph.mem_flags_iff.mp hmem).2
      revert hinc; fin_cases e <;> fin_cases v <;> decide
    have heval : ∀ p : twoLoopsWithEdgeHypergraph.flags,
        adjMatrix twoLoopsWithEdgeHypergraph p f00 * ξ f00 +
        adjMatrix twoLoopsWithEdgeHypergraph p f11 * ξ f11 +
        adjMatrix twoLoopsWithEdgeHypergraph p f02 * ξ f02 +
        adjMatrix twoLoopsWithEdgeHypergraph p f12 * ξ f12 = 0 := fun p ↦ by
      have hp0 : adjEndo twoLoopsWithEdgeHypergraph ξ p = 0 := by rw [hξ]; rfl
      rw [adjEndo_apply, huniv] at hp0
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hp0
      linear_combination hp0
    have h02 : ξ f02 = 0 := by
      have h := heval f00
      simp only [adjMatrix_apply_of_decidableEq, f00, f11, f02, f12] at h
      norm_num at h
      exact h
    have h12 : ξ f12 = 0 := by
      have h := heval f11
      simp only [adjMatrix_apply_of_decidableEq, f00, f11, f02, f12] at h
      norm_num at h
      exact h
    have h00 : ξ f00 = 0 := by
      have h := heval f02
      rw [h02, h12] at h
      simp only [adjMatrix_apply_of_decidableEq, f00, f11, f02, f12] at h
      norm_num at h
      exact h
    have h11 : ξ f11 = 0 := by
      have h := heval f12
      rw [h02, h12] at h
      simp only [adjMatrix_apply_of_decidableEq, f00, f11, f02, f12] at h
      norm_num at h
      exact h
    ext p
    have hp_mem : p ∈ ({f00, f11, f02, f12} : Finset twoLoopsWithEdgeHypergraph.flags) := by
      rw [← huniv]; exact Finset.mem_univ p
    rcases Finset.mem_insert.mp hp_mem with rfl | hp1
    · exact h00
    · rcases Finset.mem_insert.mp hp1 with rfl | hp2
      · exact h11
      · rcases Finset.mem_insert.mp hp2 with rfl | hp3
        · exact h02
        · rw [Finset.mem_singleton.mp hp3]; exact h12

end LoopRemarks

end Papers.arxiv_2608_18747
