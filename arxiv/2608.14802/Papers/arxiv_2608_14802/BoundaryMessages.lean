module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14802.TreeMarkovGoodness

/-!
# Inward Boundary Messages and Recursive Root Conditional Probabilities

Permutation-invariant finset boundary-law recursions (`inhomRecursionFinset`,
`timeDepInhomRecursionFinset`), inward time- and conditioning-dependent boundary messages
`l^t_{xy}[ζ_K]` on `(d + 1)`-regular trees (`boundaryMessage`), the two-layer finite-volume
conditional probability representation (`singleSiteCondProb_timeEvolvedTreeMeasure_eq_twoLayer`),
and the exact recursive root marginal identity
(`singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal`) under standard Lean axioms
(`arXiv:2608.14802v1`).

## Main declarations

- `Papers.arxiv_2608_14802.inhomRecursionFinset`,
  `Papers.arxiv_2608_14802.timeDepInhomRecursionFinset`
- `Papers.arxiv_2608_14802.boundaryMessageAtRadius`,
  `Papers.arxiv_2608_14802.boundaryMessage`,
  `Papers.arxiv_2608_14802.boundaryMessage_of_mem`,
  `Papers.arxiv_2608_14802.boundaryMessage_of_notMem`,
  `Papers.arxiv_2608_14802.boundaryMessage_outerBoundary_of_isConnectedFinset`
- `Papers.arxiv_2608_14802.singleSiteCondProb_timeEvolvedTreeMeasure_eq_twoLayer`,
  `Papers.arxiv_2608_14802.singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`: `\label{eq: Time evolved cond prob. repr. through BL}`, and
`\label{eq: Root marginals recursive description}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Finset MeasureTheory ProbabilityTheory Set SimpleGraph

/-! ### 1. Permutation-Invariant Finset Evaluation of `F` and `G_t^{[k]}` -/

section FinsetRecursions
variable {V S : Type*} [Fintype S]

/-- Finset-indexed time-independent inhomogeneous normalized recursion
`F_C(m)_i = (∏ c ∈ C, (Q (m c))_i) / ∑ b, ∏ c ∈ C, (Q (m c))_b`. -/
noncomputable def inhomRecursionFinset (Q : S → S → ℝ) (C : Finset V) (m : V → S → ℝ) (i : S) : ℝ :=
  (∏ c ∈ C, transferLinear Q (m c) i) / ∑ b : S, ∏ c ∈ C, transferLinear Q (m c) b
@[simp] theorem inhomRecursionFinset_apply (Q : S → S → ℝ) (C : Finset V) (m : V → S → ℝ) (i : S) :
    inhomRecursionFinset Q C m i =
      (∏ c ∈ C, transferLinear Q (m c) i) / ∑ b : S, ∏ c ∈ C, transferLinear Q (m c) b := rfl

/-- Finset-indexed time-dependent inhomogeneous normalized recursion
`G_{t, C}^{[k]}(m) = H_t^{[k]}(F_C(m))`. -/
noncomputable def timeDepInhomRecursionFinset (Q : S → S → ℝ) (t : ℝ) (k : S) (C : Finset V)
    (m : V → S → ℝ) : S → ℝ := spinFlipFieldMap S t k (inhomRecursionFinset Q C m)
@[simp] theorem timeDepInhomRecursionFinset_apply (Q : S → S → ℝ) (t : ℝ) (k : S) (C : Finset V)
    (m : V → S → ℝ) (i : S) : timeDepInhomRecursionFinset Q t k C m i =
      spinFlipFieldMap S t k (inhomRecursionFinset Q C m) i := rfl

theorem inhomRecursionFinset_congr (Q : S → S → ℝ) {C : Finset V} {m₁ m₂ : V → S → ℝ}
    (h : ∀ c ∈ C, m₁ c = m₂ c) : inhomRecursionFinset Q C m₁ = inhomRecursionFinset Q C m₂ := by
  ext i; have hp (b : S) : (∏ c ∈ C, transferLinear Q (m₁ c) b) =
      ∏ c ∈ C, transferLinear Q (m₂ c) b := Finset.prod_congr rfl fun c hc ↦ by rw [h c hc]
  simp only [inhomRecursionFinset_apply, hp]
theorem timeDepInhomRecursionFinset_congr (Q : S → S → ℝ) (t : ℝ) (k : S) {C : Finset V}
    {m₁ m₂ : V → S → ℝ} (h : ∀ c ∈ C, m₁ c = m₂ c) :
    timeDepInhomRecursionFinset Q t k C m₁ = timeDepInhomRecursionFinset Q t k C m₂ := by
  rw [timeDepInhomRecursionFinset, timeDepInhomRecursionFinset, inhomRecursionFinset_congr Q h]

private theorem prod_transferLinear_equiv (Q : S → S → ℝ) {C : Finset V} (m : V → S → ℝ)
    {d : ℕ} (e : Fin d ≃ C) (b : S) :
    (∏ r : Fin d, transferLinear Q (m (e r).1) b) = ∏ c ∈ C, transferLinear Q (m c) b :=
  (Equiv.prod_comp e fun c : C ↦ transferLinear Q (m c.1) b).trans
    (Finset.prod_coe_sort C fun c ↦ transferLinear Q (m c) b)

/-- For every bijection `e : Fin d ≃ C`, `inhomRecursionFinset Q C m` coincides with
`inhomRecursion Q (fun r ↦ m (e r).1)`. -/
theorem inhomRecursionFinset_eq_inhomRecursion (Q : S → S → ℝ) {C : Finset V} (m : V → S → ℝ)
    {d : ℕ} (e : Fin d ≃ C) :
    inhomRecursionFinset Q C m = inhomRecursion Q (fun r : Fin d ↦ m (e r).1) := by
  ext i; simp only [inhomRecursionFinset_apply, inhomRecursion_apply,
    prod_transferLinear_equiv Q m e]
/-- For every bijection `e : Fin d ≃ C`, `timeDepInhomRecursionFinset Q t k C m` coincides with
`timeDepInhomRecursion Q t k (fun r ↦ m (e r).1)`. -/
theorem timeDepInhomRecursionFinset_eq_timeDepInhomRecursion (Q : S → S → ℝ) (t : ℝ) (k : S)
    {C : Finset V} (m : V → S → ℝ) {d : ℕ} (e : Fin d ≃ C) :
    timeDepInhomRecursionFinset Q t k C m =
      timeDepInhomRecursion Q t k (fun r : Fin d ↦ m (e r).1) := by
  ext i; rw [timeDepInhomRecursionFinset_apply, timeDepInhomRecursion_apply,
    inhomRecursionFinset_eq_inhomRecursion Q m e]

/-- Bijection invariance of `inhomRecursion Q` across enumerations `Fin d ≃ C`. -/
theorem inhomRecursion_bijection_invariant (Q : S → S → ℝ) {C : Finset V} (m : V → S → ℝ)
    {d : ℕ} (e₁ e₂ : Fin d ≃ C) :
    inhomRecursion Q (fun r ↦ m (e₁ r).1) = inhomRecursion Q (fun r ↦ m (e₂ r).1) := by
  rw [← inhomRecursionFinset_eq_inhomRecursion Q m e₁,
    ← inhomRecursionFinset_eq_inhomRecursion Q m e₂]
/-- Bijection invariance of `timeDepInhomRecursion Q t k` across enumerations `Fin d ≃ C`. -/
theorem timeDepInhomRecursion_bijection_invariant (Q : S → S → ℝ) (t : ℝ) (k : S) {C : Finset V}
    (m : V → S → ℝ) {d : ℕ} (e₁ e₂ : Fin d ≃ C) :
    timeDepInhomRecursion Q t k (fun r ↦ m (e₁ r).1) =
      timeDepInhomRecursion Q t k (fun r ↦ m (e₂ r).1) := by
  rw [← timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t k m e₁,
    ← timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t k m e₂]

theorem inhomRecursionFinset_const (Q : S → S → ℝ) {C : Finset V} {d : ℕ} (hcard : C.card = d)
    (v : S → ℝ) : inhomRecursionFinset Q C (fun _ ↦ v) = homRecursion Q d v := by
  ext i; simp [inhomRecursionFinset_apply, homRecursion_apply, hcard]
theorem timeDepInhomRecursionFinset_const (Q : S → S → ℝ) (t : ℝ) (k : S) {C : Finset V} {d : ℕ}
    (hcard : C.card = d) (v : S → ℝ) :
    timeDepInhomRecursionFinset Q t k C (fun _ ↦ v) = timeDepHomRecursion Q d t k v := by
  rw [timeDepInhomRecursionFinset, inhomRecursionFinset_const Q hcard,
    timeDepHomRecursion_eq_spinFlipFieldMap_homRecursion]

theorem inhomRecursionFinset_mem_simplexRelInterior [Nonempty S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {C : Finset V} {m : V → S → ℝ} (hm : ∀ c ∈ C, m c ∈ simplex S) :
    inhomRecursionFinset Q C m ∈ simplexRelInterior S := by
  rw [inhomRecursionFinset_eq_inhomRecursion Q m (Fintype.equivFin C).symm]
  exact inhomRecursion_mem_simplexRelInterior hQ fun r ↦ hm _ ((Fintype.equivFin C).symm r).2
theorem inhomRecursionFinset_mem_simplex [Nonempty S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {C : Finset V} {m : V → S → ℝ} (hm : ∀ c ∈ C, m c ∈ simplex S) :
    inhomRecursionFinset Q C m ∈ simplex S :=
  (inhomRecursionFinset_mem_simplexRelInterior hQ hm).1
theorem timeDepInhomRecursionFinset_mem_simplex [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {t : ℝ} (ht : 0 ≤ t) (k : S) {C : Finset V} {m : V → S → ℝ}
    (hm : ∀ c ∈ C, m c ∈ simplex S) : timeDepInhomRecursionFinset Q t k C m ∈ simplex S := by
  rw [timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t k m (Fintype.equivFin C).symm]
  exact timeDepInhomRecursion_mem_simplex hQ ht k fun r ↦ hm _ ((Fintype.equivFin C).symm r).2
theorem timeDepInhomRecursionFinset_mem_simplexRelInterior [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {t : ℝ} (ht : 0 < t) (k : S) {C : Finset V} {m : V → S → ℝ}
    (hm : ∀ c ∈ C, m c ∈ simplex S) :
    timeDepInhomRecursionFinset Q t k C m ∈ simplexRelInterior S := by
  rw [timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t k m (Fintype.equivFin C).symm]
  exact timeDepInhomRecursion_mem_simplexRelInterior hQ ht k fun r ↦
    hm _ ((Fintype.equivFin C).symm r).2

theorem timeDepInhomRecursionFinset_eq_prod_div [Nonempty S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) (t : ℝ) (k : S) {C : Finset V} {m : V → S → ℝ}
    (hm : ∀ c ∈ C, m c ∈ simplex S) (i : S) :
    timeDepInhomRecursionFinset Q t k C m i =
      (spinFlipProb S t i k * ∏ c ∈ C, transferLinear Q (m c) i) /
        ∑ b : S, spinFlipProb S t b k * ∏ c ∈ C, transferLinear Q (m c) b := by
  let e := (Fintype.equivFin C).symm
  rw [timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t k m e,
    timeDepInhomRecursion_eq_prod_div hQ t k (fun r ↦ hm _ (e r).2) i]
  simp only [prod_transferLinear_equiv Q m e]
private theorem exists_pos_mul_inhomRecursionFinset [Nonempty S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {C : Finset V} {m : V → S → ℝ} (hm : ∀ c ∈ C, m c ∈ simplex S) :
    ∃ Z > 0, ∀ i : S, (∏ c ∈ C, transferLinear Q (m c) i) = Z * inhomRecursionFinset Q C m i := by
  have hZ : 0 < ∑ b : S, ∏ c ∈ C, transferLinear Q (m c) b := Finset.sum_pos
    (fun b _ ↦ Finset.prod_pos fun c hc ↦ transferLinear_pos hQ (hm c hc) b) Finset.univ_nonempty
  exact ⟨_, hZ, fun i ↦ by rw [inhomRecursionFinset_apply, mul_div_cancel₀ _ hZ.ne']⟩
private theorem exists_pos_mul_timeDepInhomRecursionFinset [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {t : ℝ} (ht : 0 ≤ t) (k : S) {C : Finset V} {m : V → S → ℝ}
    (hm : ∀ c ∈ C, m c ∈ simplex S) :
    ∃ Z > 0, ∀ i : S, spinFlipProb S t i k * (∏ c ∈ C, transferLinear Q (m c) i) =
      Z * timeDepInhomRecursionFinset Q t k C m i := by
  have hZ : 0 < ∑ b : S, spinFlipProb S t b k * ∏ c ∈ C, transferLinear Q (m c) b :=
    Finset.sum_pos' (fun b _ ↦ mul_nonneg (spinFlipProb_nonneg ht b k)
      (Finset.prod_nonneg fun c hc ↦ (transferLinear_pos hQ (hm c hc) b).le))
      ⟨k, Finset.mem_univ k, mul_pos (spinFlipProb_self_pos t k)
        (Finset.prod_pos fun c hc ↦ transferLinear_pos hQ (hm c hc) k)⟩
  exact ⟨_, hZ, fun i ↦ by
    rw [timeDepInhomRecursionFinset_eq_prod_div hQ t k hm i, mul_div_cancel₀ _ hZ.ne']⟩
end FinsetRecursions

/-! ### 2. Rooted Regular-Tree Children and Ball Closure Geometry -/

section RootedTreeBalls
variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

omit [G.LocallyFinite] in
private theorem dist_treeParent_add_one (hTree : G.IsTree) {o v : V} (hv : v ≠ o) :
    G.dist o (hTree.treeParent o v) + 1 = G.dist o v := by
  simpa [vertexLength_def] using hTree.vertexLength_treeParent_add_one hv
private theorem dist_eq_of_mem_childrenFinset (hTree : G.IsTree) {o w c : V}
    (hc : c ∈ hTree.childrenFinset o w) : G.dist o c = G.dist o w + 1 := by
  simpa [vertexLength_def] using (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq

/-- At the root `o`, `hTree.childrenFinset o o` is `G.neighborFinset o`. -/
@[simp] theorem childrenFinset_root (hTree : G.IsTree) (o : V) :
    hTree.childrenFinset o o = G.neighborFinset o := by
  ext v; simp only [hTree.mem_childrenFinset_iff, G.mem_neighborFinset,
    hTree.isChild_iff_adj_and_dist_eq, G.dist_self, zero_add]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, dist_eq_one_iff_adj.mpr h⟩⟩
/-- On a `(d + 1)`-regular tree, the root `o` has `d + 1` children. -/
theorem card_childrenFinset_root {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    (o : V) : (hTree.childrenFinset o o).card = d + 1 := by
  rw [childrenFinset_root, G.card_neighborFinset_eq_degree, hReg o]

/-- At any `w ≠ o`, `hTree.childrenFinset o w` is `(G.neighborFinset w).erase (treeParent o w)`. -/
theorem childrenFinset_eq_erase_treeParent (hTree : G.IsTree) [DecidableEq V] {o w : V}
    (hw : w ≠ o) :
    hTree.childrenFinset o w = (G.neighborFinset w).erase (hTree.treeParent o w) := by
  ext v; simp only [hTree.mem_childrenFinset_iff, Finset.mem_erase, G.mem_neighborFinset]
  refine ⟨fun hc ↦ ⟨?_, hc.adj⟩, fun ⟨hne, hadj⟩ ↦ ?_⟩
  · rintro rfl
    have hp := (hTree.isChild_treeParent hw).vertexLength_eq; have hc' := hc.vertexLength_eq; omega
  · exact ((hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj).resolve_right fun hvw ↦
      hne ((hTree.treeParent_eq_iff hw).mpr hvw).symm
/-- On a `(d + 1)`-regular tree, every non-root vertex `w ≠ o` has `d` children. -/
theorem card_childrenFinset_of_ne {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {o w : V} (hw : w ≠ o) : (hTree.childrenFinset o w).card = d := by
  classical
  rw [childrenFinset_eq_erase_treeParent hTree hw]
  exact card_neighborFinset_erase_of_mem_outerBoundary hReg (hTree.adj_treeParent hw)

theorem treeParent_mem_ballFinset (hTree : G.IsTree) {o v : V} {n : ℕ}
    (hv : v ∈ hTree.ballFinset o n) : hTree.treeParent o v ∈ hTree.ballFinset o n := by
  by_cases hvo : v = o
  · subst hvo; simp
  · have hv' : G.dist o v ≤ n := by simpa [vertexLength_def] using hTree.mem_ballFinset_iff.mp hv
    have hp := dist_treeParent_add_one hTree hvo
    exact hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; omega)
@[simp] theorem ballFinset_zero (hTree : G.IsTree) (o : V) : hTree.ballFinset o 0 = {o} := by
  ext v; simp [hTree.mem_ballFinset_iff, hTree.vertexLength_eq_zero_iff]

/-- `outerBoundary G (hTree.ballFinset o R)` is the sphere of radius `R + 1` around `o`. -/
theorem outerBoundary_ballFinset (hTree : G.IsTree) (o : V) (R : ℕ) :
    outerBoundary G (hTree.ballFinset o R) =
      (hTree.ballFinset o (R + 1)).filter (fun v ↦ G.dist o v = R + 1) := by
  ext v; simp only [mem_outerBoundary_iff, Finset.mem_filter, hTree.mem_ballFinset_iff,
    vertexLength_def]
  refine ⟨fun ⟨_, _, _, hadj⟩ ↦ ?_, fun ⟨_, hdist⟩ ↦ ⟨by omega, ?_⟩⟩
  · rcases hadj.diff_dist_adj (u := o) with h | h | h <;> exact ⟨by omega, by omega⟩
  · have hvo : v ≠ o := by rintro rfl; simp at hdist
    have hp := dist_treeParent_add_one hTree hvo
    exact ⟨hTree.treeParent o v, by omega, hTree.adj_treeParent hvo⟩
/-- `closureFinset G (hTree.ballFinset o R)` equals `hTree.ballFinset o (R + 1)`. -/
@[simp] theorem closureFinset_ballFinset (hTree : G.IsTree) (o : V) (R : ℕ) :
    closureFinset G (hTree.ballFinset o R) = hTree.ballFinset o (R + 1) := by
  ext v; rw [mem_closureFinset_iff, outerBoundary_ballFinset]
  simp only [Finset.mem_filter, hTree.mem_ballFinset_iff, vertexLength_def]; omega

/-- `edgesMeeting G (hTree.ballFinset o R)` is in bijection with
`(hTree.ballFinset o (R + 1)).erase o` via `v ↦ s(hTree.treeParent o v, v)`. -/
theorem edgesMeeting_ballFinset (hTree : G.IsTree) [DecidableEq V] (o : V) (R : ℕ) :
    edgesMeeting G (hTree.ballFinset o R) =
      ((hTree.ballFinset o (R + 1)).erase o).image (fun v ↦ s(hTree.treeParent o v, v)) ∧
    Set.InjOn (fun v ↦ s(hTree.treeParent o v, v)) ((hTree.ballFinset o (R + 1)).erase o) := by
  refine ⟨?_, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_⟩
  · ext e; induction e using Sym2.ind with | _ u w =>
    simp only [mk_mem_edgesMeeting_iff, Finset.mem_image, Finset.mem_erase,
      hTree.mem_ballFinset_iff, vertexLength_def, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    refine ⟨fun ⟨hadj, hmem⟩ ↦ ?_, ?_⟩
    · rcases (hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj with huw | hwu
      · have hd : G.dist o w = G.dist o u + 1 := by
          simpa [vertexLength_def] using huw.vertexLength_eq
        exact ⟨w, ⟨huw.ne_root, by omega⟩, Or.inl ⟨hTree.isAncestor_treeParent_of_isChild huw, rfl⟩⟩
      · have hd : G.dist o u = G.dist o w + 1 := by
          simpa [vertexLength_def] using hwu.vertexLength_eq
        exact ⟨u, ⟨hwu.ne_root, by omega⟩, Or.inr ⟨hTree.isAncestor_treeParent_of_isChild hwu, rfl⟩⟩
    · rintro ⟨v, ⟨hvo, hvR⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hp := dist_treeParent_add_one hTree hvo
        exact ⟨hTree.adj_treeParent hvo, Or.inl (by omega)⟩
      · have hp := dist_treeParent_add_one hTree hvo
        exact ⟨(hTree.adj_treeParent hvo).symm, Or.inr (by omega)⟩
  · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · have hp₁ := dist_treeParent_add_one hTree (Finset.mem_erase.mp hv₁).1
      have hp₂ := dist_treeParent_add_one hTree (Finset.mem_erase.mp hv₂).1
      rw [h1] at hp₁; rw [← h2] at hp₂; omega
private theorem sphere_succ_eq_biUnion_childrenFinset (hTree : G.IsTree) [DecidableEq V]
    (o : V) (n : ℕ) : (hTree.ballFinset o (n + 1)).filter (fun v ↦ G.dist o v = n + 1) =
      ((hTree.ballFinset o n).filter (fun u ↦ G.dist o u = n)).biUnion
        (hTree.childrenFinset o) := by
  ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, hTree.mem_ballFinset_iff,
    vertexLength_def, hTree.mem_childrenFinset_iff]
  refine ⟨fun ⟨_, hdist⟩ ↦ ?_, fun ⟨u, ⟨_, hu⟩, hchild⟩ ↦ ?_⟩
  · have hvo : v ≠ o := by rintro rfl; simp at hdist
    have hp := dist_treeParent_add_one hTree hvo
    exact ⟨hTree.treeParent o v, ⟨by omega, by omega⟩, hTree.isChild_treeParent hvo⟩
  · have hc : G.dist o v = G.dist o u + 1 := by
      simpa [vertexLength_def] using hchild.vertexLength_eq
    exact ⟨by omega, by omega⟩
end RootedTreeBalls

/-! ### 3. Inward Boundary Messages and Recursive Boundary-Law Equations `(3.5)` -/

section BoundaryMessages
variable {V S : Type*} [Fintype S] {G : SimpleGraph V} [G.LocallyFinite]

/-- Fuel-indexed inward boundary-message recursion on the rooted tree `(G, o)`. -/
noncomputable def boundaryMessageFuel (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ)
    (o : V) (K : Finset V) (ζ : V → S) : ℕ → V → S → ℝ
  | 0, _ => l
  | rem + 1, w => by
    classical exact
      let m := boundaryMessageFuel hTree Q l t o K ζ rem
      if w ∈ K then timeDepInhomRecursionFinset Q t (ζ w) (hTree.childrenFinset o w) m
      else inhomRecursionFinset Q (hTree.childrenFinset o w) m

/-- Inward boundary message on `(G, o)` truncated outside radius `R` from `o`, initialized to `l`
for `G.dist o w > R` and propagating inward via `G_t^{[ζ w]}` on `K \ {o}` and `F` off `K \ {o}`. -/
noncomputable def boundaryMessageAtRadius (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ)
    (o : V) (K : Finset V) (ζ : V → S) (R : ℕ) (w : V) : S → ℝ := by
  classical exact boundaryMessageFuel hTree Q l t o (K.erase o) ζ (R + 1 - G.dist o w) w

/-- Canonical time- and conditioning-dependent inward boundary message `l^t_{w, parent(w)}[ζ_K]` on
`(G, o)` for a finite conditioning set `K : Finset V` and configuration `ζ : V → S`. -/
noncomputable def boundaryMessage (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ)
    (o : V) (K : Finset V) (ζ : V → S) (w : V) : S → ℝ := by
  classical exact boundaryMessageAtRadius hTree Q l t o K ζ ((K.erase o).sup (G.dist o)) w

@[simp] theorem boundaryMessageAtRadius_erase_root [DecidableEq V] (hTree : G.IsTree)
    (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ) (o : V) (K : Finset V) (ζ : V → S) (R : ℕ) :
    boundaryMessageAtRadius hTree Q l t o (K.erase o) ζ R =
      boundaryMessageAtRadius hTree Q l t o K ζ R := by
  have h : @Finset.erase V (Classical.decEq V) (K.erase o) o =
      @Finset.erase V (Classical.decEq V) K o := by ext x; simp
  ext w i; unfold boundaryMessageAtRadius; rw [h]
@[simp] theorem boundaryMessage_erase_root [DecidableEq V] (hTree : G.IsTree) (Q : S → S → ℝ)
    (l : S → ℝ) (t : ℝ) (o : V) (K : Finset V) (ζ : V → S) :
    boundaryMessage hTree Q l t o (K.erase o) ζ = boundaryMessage hTree Q l t o K ζ := by
  have h : @Finset.erase V (Classical.decEq V) (K.erase o) o =
      @Finset.erase V (Classical.decEq V) K o := by ext x; simp
  unfold boundaryMessage; rw [boundaryMessageAtRadius_erase_root, h]

theorem boundaryMessageAtRadius_of_gt (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ)
    (o : V) (K : Finset V) (ζ : V → S) {R : ℕ} {w : V} (hw : R < G.dist o w) :
    boundaryMessageAtRadius hTree Q l t o K ζ R w = l := by
  classical simp [boundaryMessageAtRadius, show R + 1 - G.dist o w = 0 by omega,
    boundaryMessageFuel]
theorem boundaryMessageAtRadius_of_le_of_mem (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ)
    (o : V) (K : Finset V) (ζ : V → S) {R : ℕ} {w : V} (hw : G.dist o w ≤ R) (hwo : w ≠ o)
    (hwK : w ∈ K) : boundaryMessageAtRadius hTree Q l t o K ζ R w =
      timeDepInhomRecursionFinset Q t (ζ w) (hTree.childrenFinset o w)
        (boundaryMessageAtRadius hTree Q l t o K ζ R) := by
  classical
  have hw_er : w ∈ K.erase o := Finset.mem_erase.mpr ⟨hwo, hwK⟩
  unfold boundaryMessageAtRadius
  rw [show R + 1 - G.dist o w = (R - G.dist o w) + 1 by omega, boundaryMessageFuel]
  simp only [hw_er, ↓reduceIte]
  refine timeDepInhomRecursionFinset_congr Q t (ζ w) fun c hc ↦ ?_
  have hd := dist_eq_of_mem_childrenFinset hTree hc
  rw [show R + 1 - G.dist o c = R - G.dist o w by omega]
theorem boundaryMessageAtRadius_of_le_of_notMem (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (o : V) (K : Finset V) (ζ : V → S) {R : ℕ} {w : V} (hw : G.dist o w ≤ R)
    (hwK : w ∉ K ∨ w = o) : boundaryMessageAtRadius hTree Q l t o K ζ R w =
      inhomRecursionFinset Q (hTree.childrenFinset o w)
        (boundaryMessageAtRadius hTree Q l t o K ζ R) := by
  classical
  have hw_er : w ∉ K.erase o := by rw [Finset.mem_erase]; tauto
  unfold boundaryMessageAtRadius
  rw [show R + 1 - G.dist o w = (R - G.dist o w) + 1 by omega, boundaryMessageFuel]
  simp only [hw_er, ↓reduceIte]
  refine inhomRecursionFinset_congr Q fun c hc ↦ ?_
  have hd := dist_eq_of_mem_childrenFinset hTree hc
  rw [show R + 1 - G.dist o c = R - G.dist o w by omega]

private theorem boundaryMessageFuel_mem_simplex [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) (o : V) (K : Finset V) (ζ : V → S) :
    ∀ (rem : ℕ) (w : V), boundaryMessageFuel hTree Q l t o K ζ rem w ∈ simplex S
  | 0, _ => hl
  | rem + 1, w => by
    classical simp only [boundaryMessageFuel]
    have ih := fun c (_ : c ∈ hTree.childrenFinset o w) ↦
      boundaryMessageFuel_mem_simplex hQ hl ht hTree o K ζ rem c
    split_ifs
    · exact timeDepInhomRecursionFinset_mem_simplex hQ ht (ζ w) ih
    · exact inhomRecursionFinset_mem_simplex hQ ih
private theorem boundaryMessageFuel_mem_simplexRelInterior [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplexRelInterior S) {t : ℝ} (ht : 0 < t)
    (hTree : G.IsTree) (o : V) (K : Finset V) (ζ : V → S) :
    ∀ (rem : ℕ) (w : V), boundaryMessageFuel hTree Q l t o K ζ rem w ∈ simplexRelInterior S
  | 0, _ => hl
  | rem + 1, w => by
    classical simp only [boundaryMessageFuel]
    have ih := fun c (_ : c ∈ hTree.childrenFinset o w) ↦
      (boundaryMessageFuel_mem_simplexRelInterior hQ hl ht hTree o K ζ rem c).1
    split_ifs
    · exact timeDepInhomRecursionFinset_mem_simplexRelInterior hQ ht (ζ w) ih
    · exact inhomRecursionFinset_mem_simplexRelInterior hQ ih
theorem boundaryMessageAtRadius_mem_simplex [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) (o : V) (K : Finset V) (ζ : V → S) (R : ℕ) (w : V) :
    boundaryMessageAtRadius hTree Q l t o K ζ R w ∈ simplex S :=
  boundaryMessageFuel_mem_simplex hQ hl ht hTree o _ ζ _ w
/-- Every `boundaryMessage` lies in `simplex S` for `t ≥ 0`. -/
theorem boundaryMessage_mem_simplex [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t) (hTree : G.IsTree) (o : V)
    (K : Finset V) (ζ : V → S) (w : V) : boundaryMessage hTree Q l t o K ζ w ∈ simplex S :=
  boundaryMessageAtRadius_mem_simplex hQ hl ht hTree o K ζ _ w
/-- Every `boundaryMessage` lies in `simplexRelInterior S` for `t > 0` when `l = f(l)`. -/
theorem boundaryMessage_mem_simplexRelInterior [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {d : ℕ} {l : S → ℝ} (hl_mem : l ∈ simplex S)
    (hl_fp : homRecursion Q d l = l) {t : ℝ} (ht : 0 < t) (hTree : G.IsTree) (o : V)
    (K : Finset V) (ζ : V → S) (w : V) :
    boundaryMessage hTree Q l t o K ζ w ∈ simplexRelInterior S :=
  boundaryMessageFuel_mem_simplexRelInterior hQ
    (mem_simplexRelInterior_of_homRecursion_eq hQ hl_mem hl_fp) ht hTree o _ ζ _ w

private theorem boundaryMessageAtRadius_eq_of_notMem_sector {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ}
    (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) (K : Finset V) (ζ : V → S) (R : ℕ) :
    ∀ {k : ℕ} {w : V}, R + 1 - G.dist o w = k → w ≠ o →
      (∀ u ∈ K, u ≠ o → ¬hTree.IsAncestor o w u) →
      boundaryMessageAtRadius hTree Q l t o K ζ R w = l
  | 0, _, _, _, _ => boundaryMessageAtRadius_of_gt hTree Q l t o K ζ (by omega)
  | k + 1, w, _, hwo, hsec => by
    have hwK : w ∉ K := fun hwK ↦ hsec w hwK hwo (hTree.isAncestor_refl o w)
    rw [boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K ζ (by omega) (Or.inl hwK)]
    have hch : ∀ c ∈ hTree.childrenFinset o w,
        boundaryMessageAtRadius hTree Q l t o K ζ R c = l := fun c hc ↦ by
      have hd := dist_eq_of_mem_childrenFinset hTree hc
      have hc' := hTree.mem_childrenFinset_iff.mp hc
      exact boundaryMessageAtRadius_eq_of_notMem_sector hTree hReg hl_fp t o K ζ R
        (k := k) (by omega) hc'.ne_root fun u huK huo hcu ↦
          hsec u huK huo (hTree.isAncestor_trans hc'.isAncestor hcu)
    rw [inhomRecursionFinset_congr Q (m₂ := fun _ ↦ l) hch,
      inhomRecursionFinset_const Q (card_childrenFinset_of_ne hTree hReg hwo), hl_fp]

/-- Radius independence: any enclosing radius `R` with `∀ u ∈ K, u ≠ o → G.dist o u ≤ R` yields the
same boundary messages at all non-root vertices `w ≠ o` as `boundaryMessage`. -/
theorem boundaryMessageAtRadius_eq_boundaryMessage {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ}
    (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) (K : Finset V) (ζ : V → S) {R : ℕ}
    (hR : ∀ u ∈ K, u ≠ o → G.dist o u ≤ R) {w : V} (hwo : w ≠ o) :
    boundaryMessageAtRadius hTree Q l t o K ζ R w = boundaryMessage hTree Q l t o K ζ w := by
  classical
  let R₀ := (K.erase o).sup (G.dist o)
  have hR₀_le : R₀ ≤ R := Finset.sup_le fun u hu ↦
    hR u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
  have hstep (k : ℕ) : ∀ {z : V}, R + 1 - G.dist o z = k → z ≠ o →
      boundaryMessageAtRadius hTree Q l t o K ζ R z =
        boundaryMessageAtRadius hTree Q l t o K ζ R₀ z := by
    induction k with
    | zero => intro z _ _; rw [boundaryMessageAtRadius_of_gt hTree Q l t o K ζ (by omega),
        boundaryMessageAtRadius_of_gt hTree Q l t o K ζ (by omega)]
    | succ k ih =>
      intro z hk hzo; by_cases hzR₀ : G.dist o z ≤ R₀
      · have hzR : G.dist o z ≤ R := hzR₀.trans hR₀_le
        have hch : ∀ c ∈ hTree.childrenFinset o z, boundaryMessageAtRadius hTree Q l t o K ζ R c =
            boundaryMessageAtRadius hTree Q l t o K ζ R₀ c := fun c hc ↦ by
          have hd := dist_eq_of_mem_childrenFinset hTree hc
          exact ih (by omega) (hTree.mem_childrenFinset_iff.mp hc).ne_root
        by_cases hzK : z ∈ K
        · rw [boundaryMessageAtRadius_of_le_of_mem hTree Q l t o K ζ hzR hzo hzK,
            boundaryMessageAtRadius_of_le_of_mem hTree Q l t o K ζ hzR₀ hzo hzK,
            timeDepInhomRecursionFinset_congr Q t (ζ z) hch]
        · rw [boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K ζ hzR (Or.inl hzK),
            boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K ζ hzR₀ (Or.inl hzK),
            inhomRecursionFinset_congr Q hch]
      · rw [boundaryMessageAtRadius_of_gt hTree Q l t o K ζ (show R₀ < G.dist o z by omega)]
        refine boundaryMessageAtRadius_eq_of_notMem_sector hTree hReg hl_fp t o K ζ R hk hzo
          fun u huK huo hzu ↦ ?_
        have hu_le : G.dist o u ≤ R₀ := Finset.le_sup (f := G.dist o)
          (Finset.mem_erase.mpr ⟨huo, huK⟩)
        have hle : G.dist o z ≤ G.dist o u := by
          simpa [vertexLength_def] using hTree.vertexLength_le_of_isAncestor hzu
        omega
  exact hstep (R + 1 - G.dist o w) rfl hwo

/-- Inward recursion on `K`: for any `w ∈ K` with `w ≠ o`, `boundaryMessage` applies
`timeDepInhomRecursionFinset Q t (ζ w)` (`G_t^{[ζ w]}`) to the `d` child messages of `w`. -/
theorem boundaryMessage_of_mem {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} {l : S → ℝ} (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) (K : Finset V)
    (ζ : V → S) {w : V} (hwK : w ∈ K) (hwo : w ≠ o) :
    boundaryMessage hTree Q l t o K ζ w =
      timeDepInhomRecursionFinset Q t (ζ w) (hTree.childrenFinset o w)
        (boundaryMessage hTree Q l t o K ζ) := by
  classical
  let R := max ((K.erase o).sup (G.dist o)) (G.dist o w)
  have hR (u : V) (huK : u ∈ K) (huo : u ≠ o) : G.dist o u ≤ R :=
    (Finset.le_sup (f := G.dist o) (Finset.mem_erase.mpr ⟨huo, huK⟩)).trans (le_max_left _ _)
  rw [← boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o K ζ hR hwo,
    boundaryMessageAtRadius_of_le_of_mem hTree Q l t o K ζ (le_max_right _ _) hwo hwK]
  exact timeDepInhomRecursionFinset_congr Q t (ζ w) fun c hc ↦
    boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o K ζ hR
      (hTree.mem_childrenFinset_iff.mp hc).ne_root
/-- Inward recursion off `K`: for any `w ∉ K` with `w ≠ o`, `boundaryMessage` applies
`inhomRecursionFinset Q` (`F`) to the `d` child messages of `w`. -/
theorem boundaryMessage_of_notMem {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} {l : S → ℝ} (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) (K : Finset V)
    (ζ : V → S) {w : V} (hwK : w ∉ K) (hwo : w ≠ o) :
    boundaryMessage hTree Q l t o K ζ w =
      inhomRecursionFinset Q (hTree.childrenFinset o w) (boundaryMessage hTree Q l t o K ζ) := by
  classical
  let R := max ((K.erase o).sup (G.dist o)) (G.dist o w)
  have hR (u : V) (huK : u ∈ K) (huo : u ≠ o) : G.dist o u ≤ R :=
    (Finset.le_sup (f := G.dist o) (Finset.mem_erase.mpr ⟨huo, huK⟩)).trans (le_max_left _ _)
  rw [← boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o K ζ hR hwo,
    boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K ζ (le_max_right _ _) (Or.inl hwK)]
  exact inhomRecursionFinset_congr Q fun c hc ↦
    boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o K ζ hR
      (hTree.mem_childrenFinset_iff.mp hc).ne_root
/-- When no vertex of `K \ {o}` lies in `hTree.sector o w` (`w ≠ o`), `boundaryMessage = l`. -/
theorem boundaryMessage_eq_of_notMem_sector {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ}
    (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) (K : Finset V) (ζ : V → S) {w : V}
    (hwo : w ≠ o) (hsec : ∀ u ∈ K, u ≠ o → ¬hTree.IsAncestor o w u) :
    boundaryMessage hTree Q l t o K ζ w = l :=
  boundaryMessageAtRadius_eq_of_notMem_sector hTree hReg hl_fp t o K ζ _ rfl hwo hsec

/-- Sector locality: `boundaryMessageAtRadius` at `w` depends only on `K \ {o}` and `ζ` inside
`hTree.sector o w`. -/
theorem boundaryMessageAtRadius_congr_sector (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ) (t : ℝ)
    (o : V) {K₁ K₂ : Finset V} {ζ₁ ζ₂ : V → S} {R : ℕ} {w : V}
    (hK : ∀ u, u ≠ o → hTree.IsAncestor o w u → (u ∈ K₁ ↔ u ∈ K₂))
    (hζ : ∀ u ∈ K₁, u ≠ o → hTree.IsAncestor o w u → ζ₁ u = ζ₂ u) :
    boundaryMessageAtRadius hTree Q l t o K₁ ζ₁ R w =
      boundaryMessageAtRadius hTree Q l t o K₂ ζ₂ R w := by
  classical
  have haux (k : ℕ) : ∀ {z : V}, R + 1 - G.dist o z = k → hTree.IsAncestor o w z →
      boundaryMessageAtRadius hTree Q l t o K₁ ζ₁ R z =
        boundaryMessageAtRadius hTree Q l t o K₂ ζ₂ R z := by
    induction k with
    | zero => intro z _ _; rw [boundaryMessageAtRadius_of_gt hTree Q l t o K₁ ζ₁ (by omega),
        boundaryMessageAtRadius_of_gt hTree Q l t o K₂ ζ₂ (by omega)]
    | succ k ih =>
      intro z _ hwz; have hzR : G.dist o z ≤ R := by omega
      have hch : ∀ c ∈ hTree.childrenFinset o z, boundaryMessageAtRadius hTree Q l t o K₁ ζ₁ R c =
          boundaryMessageAtRadius hTree Q l t o K₂ ζ₂ R c := fun c hc ↦ by
        have hd := dist_eq_of_mem_childrenFinset hTree hc
        exact ih (by omega) (hTree.isAncestor_trans hwz
          (hTree.mem_childrenFinset_iff.mp hc).isAncestor)
      by_cases hzo : z = o
      · rw [boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K₁ ζ₁ hzR (Or.inr hzo),
          boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K₂ ζ₂ hzR (Or.inr hzo),
          inhomRecursionFinset_congr Q hch]
      · by_cases hzK₁ : z ∈ K₁
        · rw [boundaryMessageAtRadius_of_le_of_mem hTree Q l t o K₁ ζ₁ hzR hzo hzK₁,
            boundaryMessageAtRadius_of_le_of_mem hTree Q l t o K₂ ζ₂ hzR hzo
              ((hK z hzo hwz).mp hzK₁),
            hζ z hzK₁ hzo hwz, timeDepInhomRecursionFinset_congr Q t (ζ₂ z) hch]
        · have hzK₂ : z ∉ K₂ := fun h ↦ hzK₁ ((hK z hzo hwz).mpr h)
          rw [boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K₁ ζ₁ hzR (Or.inl hzK₁),
            boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K₂ ζ₂ hzR (Or.inl hzK₂),
            inhomRecursionFinset_congr Q hch]
  exact haux _ rfl (hTree.isAncestor_refl o w)
/-- Sector locality for `boundaryMessage`: at any `w ≠ o`, `boundaryMessage` depends only on
membership in `K` and values of `ζ` inside `hTree.sector o w`. -/
theorem boundaryMessage_congr_sector {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ}
    (hl_fp : homRecursion Q d l = l) (t : ℝ) (o : V) {K₁ K₂ : Finset V} {ζ₁ ζ₂ : V → S}
    {w : V} (hwo : w ≠ o) (hK : ∀ u, u ≠ o → hTree.IsAncestor o w u → (u ∈ K₁ ↔ u ∈ K₂))
    (hζ : ∀ u ∈ K₁, u ≠ o → hTree.IsAncestor o w u → ζ₁ u = ζ₂ u) :
    boundaryMessage hTree Q l t o K₁ ζ₁ w = boundaryMessage hTree Q l t o K₂ ζ₂ w := by
  classical
  let R := max ((K₁.erase o).sup (G.dist o)) ((K₂.erase o).sup (G.dist o))
  have hR₁ (u : V) (hu : u ∈ K₁) (huo : u ≠ o) : G.dist o u ≤ R :=
    (Finset.le_sup (f := G.dist o) (Finset.mem_erase.mpr ⟨huo, hu⟩)).trans (le_max_left _ _)
  have hR₂ (u : V) (hu : u ∈ K₂) (huo : u ≠ o) : G.dist o u ≤ R :=
    (Finset.le_sup (f := G.dist o) (Finset.mem_erase.mpr ⟨huo, hu⟩)).trans (le_max_right _ _)
  rw [← boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o K₁ ζ₁ hR₁ hwo,
    ← boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o K₂ ζ₂ hR₂ hwo]
  exact boundaryMessageAtRadius_congr_sector hTree Q l t o hK hζ

/-- Boundary initialization of `boundaryMessage`: for any connected finite set `Δ` containing `o`
and any `x ∈ outerBoundary G Δ`, the incoming boundary message from `x` equals `l`. -/
theorem boundaryMessage_outerBoundary_of_isConnectedFinset {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ}
    (hl_fp : homRecursion Q d l = l) (t : ℝ) {o : V} {Δ : Finset V}
    (hΔ : IsConnectedFinset G Δ) (ho : o ∈ Δ) (ζ : V → S) {x : V} (hx : x ∈ outerBoundary G Δ) :
    boundaryMessage hTree Q l t o Δ ζ x = l := by
  have hx_not : x ∉ Δ := (mem_outerBoundary_iff.mp hx).1
  refine boundaryMessage_eq_of_notMem_sector hTree hReg hl_fp t o Δ ζ (fun h ↦ hx_not (h ▸ ho))
    fun u huΔ _ hxu ↦ hx_not (mem_of_mem_uniquePath_of_isConnectedFinset hTree hΔ ho huΔ hxu)
end BoundaryMessages

/-! ### 4. Two-Layer Conditional Probability `(3.1)` and Recursive Root Marginal `(3.6)` -/

private def finsetUnionPiEquiv {α β : Type*} [DecidableEq α] {A B C : Finset α}
    (hdisj : Disjoint A B) (hC : C = A ∪ B) : (C → β) ≃ (A → β) × (B → β) where
  toFun f := (fun x ↦ f ⟨x.1, hC ▸ Finset.mem_union_left B x.2⟩,
    fun x ↦ f ⟨x.1, hC ▸ Finset.mem_union_right A x.2⟩)
  invFun p x := if hx : x.1 ∈ A then p.1 ⟨x.1, hx⟩
    else p.2 ⟨x.1, (Finset.mem_union.mp (hC ▸ x.2)).resolve_left hx⟩
  left_inv f := by ext ⟨x, hx⟩; dsimp only; split_ifs <;> rfl
  right_inv := fun ⟨fA, fB⟩ ↦ Prod.ext (funext fun ⟨x, hxA⟩ ↦ by simp [hxA])
    (funext fun ⟨x, hxB⟩ ↦ by simp [Finset.disjoint_right.mp hdisj hxB])
private def extCfg {V S : Type*} [DecidableEq V] (a₀ : S) {A : Finset V} (ω : A → S) (v : V) : S :=
  if hv : v ∈ A then ω ⟨v, hv⟩ else a₀
private theorem extCfg_mem {V S : Type*} [DecidableEq V] (a₀ : S) {A : Finset V} (ω : A → S)
    {v : V} (hv : v ∈ A) : extCfg a₀ ω v = ω ⟨v, hv⟩ := by simp [extCfg, hv]

section RootMarginalIdentity
variable {V S : Type*} [Fintype S] {G : SimpleGraph V} [G.LocallyFinite]

private theorem sum_indicator_singleton (f : S → ℝ) (b : S) :
    (∑ s : S, ({b} : Set S).indicator f s) = f b := by
  classical
  have h (s : S) : ({b} : Set S).indicator f s = if s = b then f s else 0 := by
    by_cases hsb : s = b <;> simp [hsb]
  simp_rw [h]; simp

private theorem singleSiteCondProb_eq_twoLayer_of_erase_subset [Nontrivial S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq V] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t)
    {o : V} {Λ Δ : Finset V} (hΛ : IsConnectedFinset G Λ) (ho : o ∈ Λ) (hΔΛ : Δ.erase o ⊆ Λ)
    (ζ : V → S) (a : S) :
    singleSiteCondProb (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) o Δ ζ a =
      (∑ ω : (closureFinset G Λ → S),
          spinFlipProb S t (ω ⟨o, subset_closureFinset G Λ ho⟩) a * connMarkovWeight G hQ l Λ ω *
            ∏ v ∈ (closureFinset G Λ).attach,
              if v.1 ∈ Δ.erase o then spinFlipProb S t (ω v) (ζ v.1) else 1) /
        (∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω *
          ∏ v ∈ (closureFinset G Λ).attach,
            if v.1 ∈ Δ.erase o then spinFlipProb S t (ω v) (ζ v.1) else 1) := by
  let μ := timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht; let K := Δ.erase o
  have hoK : o ∉ K := Finset.notMem_erase o Δ
  have hK_cl : K ⊆ closureFinset G Λ := hΔΛ.trans (subset_closureFinset G Λ)
  have ho_cl : o ∈ closureFinset G Λ := subset_closureFinset G Λ ho
  change (ProbabilityTheory.cond μ (outsideEvent o Δ ζ)).real {σ | σ o = a} = _
  rw [Measure.real, ProbabilityTheory.cond_apply (measurableSet_outsideEvent o Δ ζ) μ,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← Measure.real, ← Measure.real,
    outsideEvent_eq_erase]
  let Td : closureFinset G Λ → Set S := fun v ↦ if v.1 ∈ K then {ζ v.1} else Set.univ
  let Tn : closureFinset G Λ → Set S :=
    fun v ↦ if v.1 = o then {a} else if v.1 ∈ K then {ζ v.1} else Set.univ
  have hev_d : {σ : V → S | ∀ y ∈ K, σ y = ζ y} = {σ | ∀ v : closureFinset G Λ, σ v.1 ∈ Td v} := by
    ext σ; simp only [Set.mem_ofPred_eq, Td]
    exact ⟨fun h ⟨v, _⟩ ↦ by by_cases hv : v ∈ K <;> simp [hv, h v],
      fun h y hy ↦ by simpa [hy] using h ⟨y, hK_cl hy⟩⟩
  have hev_n : {σ : V → S | ∀ y ∈ K, σ y = ζ y} ∩ {σ | σ o = a} =
      {σ | ∀ v : closureFinset G Λ, σ v.1 ∈ Tn v} := by
    ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Tn]
    refine ⟨fun ⟨hK', ho'⟩ ⟨v, _⟩ ↦ ?_, fun h ↦ ⟨fun y hy ↦ ?_, by simpa using h ⟨o, ho_cl⟩⟩⟩
    · by_cases hvo : v = o
      · subst hvo; simp [ho']
      · by_cases hvK : v ∈ K <;> simp [hvo, hvK, hK' v]
    · have hyo : y ≠ o := fun hyo ↦ hoK (hyo ▸ hy); simpa [hyo, hy] using h ⟨y, hK_cl hy⟩
  have hTd_eval (ω : closureFinset G Λ → S) (v : closureFinset G Λ) :
      (∑ s : S, (Td v).indicator (spinFlipProb S t (ω v)) s) =
        if v.1 ∈ K then spinFlipProb S t (ω v) (ζ v.1) else 1 := by
    by_cases hvK : v.1 ∈ K
    · simp only [Td, hvK, ↓reduceIte]; exact sum_indicator_singleton _ _
    · simp only [Td, hvK, ↓reduceIte, Set.indicator_univ, sum_spinFlipProb_right]
  have hprod_d (ω : closureFinset G Λ → S) :
      (∏ v : closureFinset G Λ, ∑ s : S, (Td v).indicator (spinFlipProb S t (ω v)) s) =
        ∏ v ∈ (closureFinset G Λ).attach,
          if v.1 ∈ K then spinFlipProb S t (ω v) (ζ v.1) else 1 := by
    rw [Finset.prod_coe_sort_eq_attach]; exact Finset.prod_congr rfl fun v _ ↦ hTd_eval ω v
  have hprod_n (ω : closureFinset G Λ → S) :
      (∏ v : closureFinset G Λ, ∑ s : S, (Tn v).indicator (spinFlipProb S t (ω v)) s) =
        spinFlipProb S t (ω ⟨o, ho_cl⟩) a * ∏ v ∈ (closureFinset G Λ).attach,
          if v.1 ∈ K then spinFlipProb S t (ω v) (ζ v.1) else 1 := by
    rw [Finset.prod_coe_sort_eq_attach]; let o_sub : closureFinset G Λ := ⟨o, ho_cl⟩
    rw [← Finset.mul_prod_erase (closureFinset G Λ).attach _ (Finset.mem_attach _ o_sub),
      ← Finset.mul_prod_erase (closureFinset G Λ).attach _ (Finset.mem_attach _ o_sub)]
    have ho_n : (∑ s : S, (Tn o_sub).indicator (spinFlipProb S t (ω o_sub)) s) =
        spinFlipProb S t (ω o_sub) a := by
      simp only [Tn, o_sub, ↓reduceIte]; exact sum_indicator_singleton _ _
    rw [ho_n, show (if o_sub.1 ∈ K then spinFlipProb S t (ω o_sub) (ζ o_sub.1) else 1) = 1 by
      simp [o_sub, hoK], one_mul]
    congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvo : v.1 ≠ o := fun h ↦ (Finset.ne_of_mem_erase hv) (Subtype.ext h)
    rw [show Tn v = Td v by simp [Tn, Td, hvo], hTd_eval ω v]
  have hl_pos := (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp).2
  rw [hev_n, hev_d,
    timeEvolvedTreeMeasure_real_pi_closureFinset G hTree hReg hQ hl_mem hl_fp t ht hΛ Tn,
    timeEvolvedTreeMeasure_real_pi_closureFinset G hTree hReg hQ hl_mem hl_fp t ht hΛ Td,
    div_div_div_cancel_right₀ (connMarkovPartition_pos G hQ hl_pos Λ).ne']
  exact congrArg₂ (· / ·) (Finset.sum_congr rfl fun ω _ ↦ by rw [hprod_n ω]; ring)
    (Finset.sum_congr rfl fun ω _ ↦ by rw [hprod_d ω])

/-- Two-layer finite-volume representation of `μ^l_t(σ_o = a | σ_{Λ \ {o}} = ζ_{Λ \ {o}})` on any
connected finite subtree `Λ` containing `o`. -/
theorem singleSiteCondProb_timeEvolvedTreeMeasure_eq_twoLayer [Nontrivial S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq V] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t)
    {o : V} {Λ : Finset V} (hΛ : IsConnectedFinset G Λ) (ho : o ∈ Λ) (ζ : V → S) (a : S) :
    singleSiteCondProb (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) o Λ ζ a =
      (∑ ω : (closureFinset G Λ → S),
          connMarkovWeight G hQ l Λ ω * spinFlipProb S t (ω ⟨o, subset_closureFinset G Λ ho⟩) a *
            ∏ w ∈ (Λ.erase o).attach, spinFlipProb S t
              (ω ⟨w.1, subset_closureFinset G Λ (Finset.mem_of_mem_erase w.2)⟩) (ζ w.1)) /
        (∑ ω : (closureFinset G Λ → S), connMarkovWeight G hQ l Λ ω *
          ∏ w ∈ (Λ.erase o).attach, spinFlipProb S t
            (ω ⟨w.1, subset_closureFinset G Λ (Finset.mem_of_mem_erase w.2)⟩) (ζ w.1)) := by
  rw [singleSiteCondProb_eq_twoLayer_of_erase_subset hTree hReg hQ hl_mem hl_fp t ht hΛ ho
    (Finset.erase_subset o Λ) ζ a]
  have hsub_prod (ω : closureFinset G Λ → S) :
      (∏ v ∈ (closureFinset G Λ).attach,
          if v.1 ∈ Λ.erase o then spinFlipProb S t (ω v) (ζ v.1) else 1) =
        ∏ w ∈ (Λ.erase o).attach, spinFlipProb S t
          (ω ⟨w.1, subset_closureFinset G Λ (Finset.mem_of_mem_erase w.2)⟩) (ζ w.1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_bij (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (·.1) h))
      (fun w _ ↦ ⟨⟨w.1, subset_closureFinset G Λ (Finset.mem_of_mem_erase w.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, w.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  exact congrArg₂ (· / ·) (Finset.sum_congr rfl fun ω _ ↦ by rw [hsub_prod ω]; ring)
    (Finset.sum_congr rfl fun ω _ ↦ by rw [hsub_prod ω])

private noncomputable def ballNodeFactor [DecidableEq V] (hTree : G.IsTree) (Q : S → S → ℝ)
    (t : ℝ) (o : V) (K' : Finset V) (ζ : V → S) (m : V → S → ℝ) (n : ℕ) (ω' : V → S) (v : V) : ℝ :=
  (if v = o then 1 else Q (ω' (hTree.treeParent o v)) (ω' v)) *
    (if G.dist o v < n ∧ v ∈ K' then spinFlipProb S t (ω' v) (ζ v) else 1) *
    (if G.dist o v = n then m v (ω' v) else 1)
private noncomputable def ballLayerSum [DecidableEq V] (hTree : G.IsTree) (Q : S → S → ℝ)
    (t : ℝ) (o : V) (K' : Finset V) (ζ : V → S) (m : V → S → ℝ) (a₀ : S) (n : ℕ)
    (g : S → ℝ) : ℝ :=
  ∑ ω : (hTree.ballFinset o n → S), g (extCfg a₀ ω o) *
    ∏ v ∈ hTree.ballFinset o n, ballNodeFactor hTree Q t o K' ζ m n (extCfg a₀ ω) v

private theorem ballLayerSum_zero [DecidableEq V] (hTree : G.IsTree) (Q : S → S → ℝ) (t : ℝ)
    (o : V) (K' : Finset V) (ζ : V → S) (m : V → S → ℝ) (a₀ : S) (g : S → ℝ) :
    ballLayerSum hTree Q t o K' ζ m a₀ 0 g = ∑ s : S, g s * m o s := by
  unfold ballLayerSum; have ho₀ : o ∈ hTree.ballFinset o 0 := by simp
  let e : (hTree.ballFinset o 0 → S) ≃ S :=
    ⟨fun ω ↦ ω ⟨o, ho₀⟩, fun s _ ↦ s, fun ω ↦ funext fun ⟨v, hv⟩ ↦ by
      cases Finset.mem_singleton.mp (ballFinset_zero hTree o ▸ hv); rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h₀ : extCfg a₀ (e.symm s) o = s := extCfg_mem a₀ (e.symm s) ho₀
  have hprod : (∏ v ∈ hTree.ballFinset o 0,
      ballNodeFactor hTree Q t o K' ζ m 0 (extCfg a₀ (e.symm s)) v) = m o s := by
    conv_lhs => arg 1; rw [ballFinset_zero hTree o]
    simp [Finset.prod_singleton, ballNodeFactor, h₀]
  rw [hprod, h₀]

private theorem ballLayerSum_succ_exists_pos [Nontrivial S] [DecidableEq V] (hTree : G.IsTree)
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_mem : l ∈ simplex S)
    {t : ℝ} (ht : 0 ≤ t) (o : V) (K : Finset V) (ζ : V → S) (R : ℕ) (a₀ : S) {n : ℕ}
    (hn : n ≤ R) :
    let m := boundaryMessageAtRadius hTree Q l t o K ζ R
    ∃ C > 0, ∀ g : S → ℝ, ballLayerSum hTree Q t o (K.erase o) ζ m a₀ (n + 1) g =
      C * ballLayerSum hTree Q t o (K.erase o) ζ m a₀ n g := by
  intro m; let K' := K.erase o
  let Bn := hTree.ballFinset o n; let Bn1 := hTree.ballFinset o (n + 1)
  let Sn := Bn.filter (fun u ↦ G.dist o u = n); let Sn1 := Bn1.filter (fun v ↦ G.dist o v = n + 1)
  have hdisj : Disjoint Bn Sn1 := Finset.disjoint_left.mpr fun v hvBn hvSn1 ↦ by
    have h1 : G.dist o v ≤ n := by simpa [vertexLength_def] using hTree.mem_ballFinset_iff.mp hvBn
    have h2 := (Finset.mem_filter.mp hvSn1).2; omega
  have hBn1_eq : Bn1 = Bn ∪ Sn1 := by
    ext v; simp only [Bn1, Bn, Sn1, Finset.mem_union, Finset.mem_filter,
      hTree.mem_ballFinset_iff, vertexLength_def]; omega
  have hm_simp (v : V) : m v ∈ simplex S :=
    boundaryMessageAtRadius_mem_simplex hQ.pos hl_mem ht hTree o K ζ R v
  have hZ_ex : ∀ u ∈ Sn, ∃ Zu > 0, ∀ s : S,
      (if u ∈ K' then spinFlipProb S t s (ζ u) else 1) *
        (∏ c ∈ hTree.childrenFinset o u, transferLinear Q (m c) s) = Zu * m u s := fun u huSn ↦ by
    have huR : G.dist o u ≤ R := (Finset.mem_filter.mp huSn).2 ▸ hn
    have hm_ch : ∀ c ∈ hTree.childrenFinset o u, m c ∈ simplex S := fun c _ ↦ hm_simp c
    by_cases huK' : u ∈ K'
    · obtain ⟨huo, huK⟩ := Finset.mem_erase.mp huK'
      obtain ⟨Zu, hZu, hmul⟩ := exists_pos_mul_timeDepInhomRecursionFinset hQ.pos ht (ζ u) hm_ch
      exact ⟨Zu, hZu, fun s ↦ by simp only [huK', ↓reduceIte, hmul s]; rw [←
        boundaryMessageAtRadius_of_le_of_mem hTree Q l t o K ζ huR huo huK]⟩
    · obtain ⟨Zu, hZu, hmul⟩ := exists_pos_mul_inhomRecursionFinset hQ.pos hm_ch
      have huK_or : u ∉ K ∨ u = o := by simp only [K', Finset.mem_erase] at huK'; tauto
      exact ⟨Zu, hZu, fun s ↦ by simp only [huK', ↓reduceIte, one_mul, hmul s]; rw [←
        boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o K ζ huR huK_or]⟩
  choose Z hZ_spec using fun u : Sn ↦ hZ_ex u.1 u.2
  refine ⟨∏ u : Sn, Z u, Finset.prod_pos fun u _ ↦ (hZ_spec u).1, fun g ↦ ?_⟩
  let eqv := finsetUnionPiEquiv (β := S) hdisj hBn1_eq; unfold ballLayerSum
  change (∑ ω : (Bn1 → S), g (extCfg a₀ ω o) *
      ∏ v ∈ Bn1, ballNodeFactor hTree Q t o K' ζ m (n + 1) (extCfg a₀ ω) v) =
    (∏ u : Sn, Z u) * ∑ ω_in : (Bn → S), g (extCfg a₀ ω_in o) *
      ∏ v ∈ Bn, ballNodeFactor hTree Q t o K' ζ m n (extCfg a₀ ω_in) v
  rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω_in _ ↦ ?_
  have hω_in (x : V) (hx : x ∈ Bn) (τ : Sn1 → S) :
      extCfg a₀ (eqv.symm (ω_in, τ)) x = extCfg a₀ ω_in x := by
    rw [extCfg_mem a₀ _ (hBn1_eq ▸ Finset.mem_union_left _ hx), extCfg_mem a₀ _ hx]
    simp [eqv, finsetUnionPiEquiv, hx]
  have hω_root (τ : Sn1 → S) : extCfg a₀ (eqv.symm (ω_in, τ)) o = extCfg a₀ ω_in o :=
    hω_in o (by simp [Bn]) τ
  have hsplit_τ (τ : Sn1 → S) :
      (∏ v ∈ Bn1, ballNodeFactor hTree Q t o K' ζ m (n + 1) (extCfg a₀ (eqv.symm (ω_in, τ))) v) =
      (∏ v ∈ Bn, ballNodeFactor hTree Q t o K' ζ m (n + 1) (extCfg a₀ ω_in) v) *
        (∏ v : Sn1, Q (extCfg a₀ ω_in (hTree.treeParent o v.1)) (τ v) * m v.1 (τ v)) := by
    conv_lhs => arg 1; rw [hBn1_eq]
    rw [Finset.prod_union hdisj]; congr 1
    · exact Finset.prod_congr rfl fun v hvBn ↦ by
        simp only [ballNodeFactor, hω_in v hvBn τ, hω_in _ (treeParent_mem_ballFinset hTree hvBn) τ]
    · rw [← Finset.prod_attach Sn1, Finset.prod_coe_sort_eq_attach]
      refine Finset.prod_congr rfl fun ⟨v, hvSn1⟩ _ ↦ ?_
      have hv_dist : G.dist o v = n + 1 := (Finset.mem_filter.mp hvSn1).2
      have hvo : v ≠ o := by rintro rfl; simp at hv_dist
      have hp_eq := dist_treeParent_add_one hTree hvo
      have hpBn : hTree.treeParent o v ∈ Bn :=
        hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; omega)
      have hev_v : extCfg a₀ (eqv.symm (ω_in, τ)) v = τ ⟨v, hvSn1⟩ := by
        rw [extCfg_mem a₀ _ (hBn1_eq ▸ Finset.mem_union_right _ hvSn1)]
        simp [eqv, finsetUnionPiEquiv, Finset.disjoint_right.mp hdisj hvSn1]
      simp [ballNodeFactor, hvo, hv_dist, hω_in _ hpBn τ, hev_v]
  simp_rw [hω_root, hsplit_τ, ← mul_assoc, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun (v : Sn1) (s : S) ↦
    Q (extCfg a₀ ω_in (hTree.treeParent o v.1)) s * m v.1 s]
  change g (extCfg a₀ ω_in o) * _ *
    (∏ v : Sn1, transferLinear Q (m v.1) (extCfg a₀ ω_in (hTree.treeParent o v.1))) = _
  rw [Finset.prod_coe_sort Sn1 (fun v ↦
    transferLinear Q (m v) (extCfg a₀ ω_in (hTree.treeParent o v)))]
  have hSn1_disj : PairwiseDisjoint (Sn : Set V) (hTree.childrenFinset o) :=
    fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne <|
      (hTree.mem_childrenFinset_iff.mp hc₁).unique_parent (hTree.mem_childrenFinset_iff.mp hc₂)
  have hbi_prod : (∏ v ∈ Sn1, transferLinear Q (m v) (extCfg a₀ ω_in (hTree.treeParent o v))) =
      ∏ u ∈ Sn, ∏ c ∈ hTree.childrenFinset o u, transferLinear Q (m c) (extCfg a₀ ω_in u) := by
    change (∏ v ∈ (hTree.ballFinset o (n + 1)).filter _, _) = _
    rw [sphere_succ_eq_biUnion_childrenFinset hTree o n, Finset.prod_biUnion hSn1_disj]
    exact Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun c hc ↦ by
      rw [hTree.isAncestor_treeParent_of_isChild (hTree.mem_childrenFinset_iff.mp hc)]
  rw [hbi_prod]; let Blt := Bn.filter (fun v ↦ G.dist o v < n)
  have hBn_disj : Disjoint Blt Sn := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hBn_split : Bn = Blt ∪ Sn := by
    ext v; simp only [Bn, Blt, Sn, Finset.mem_union, Finset.mem_filter, hTree.mem_ballFinset_iff,
      vertexLength_def]; omega
  have hprod_Bn (f : V → ℝ) : (∏ v ∈ Bn, f v) = (∏ v ∈ Blt, f v) * ∏ v ∈ Sn, f v := by
    rw [hBn_split, Finset.prod_union hBn_disj]
  rw [hprod_Bn, hprod_Bn]
  have hBlt_eq : (∏ v ∈ Blt, ballNodeFactor hTree Q t o K' ζ m (n + 1) (extCfg a₀ ω_in) v) =
      ∏ v ∈ Blt, ballNodeFactor hTree Q t o K' ζ m n (extCfg a₀ ω_in) v :=
    Finset.prod_congr rfl fun v hv ↦ by
      have hv_lt : G.dist o v < n := (Finset.mem_filter.mp hv).2
      have h1 : G.dist o v ≠ n + 1 := by omega
      have h2 : G.dist o v ≠ n := by omega
      have hiff : (G.dist o v < n + 1 ∧ v ∈ K') ↔ (G.dist o v < n ∧ v ∈ K') :=
        and_congr_left fun _ ↦ by omega
      simp only [ballNodeFactor, h1, h2, ↓reduceIte, hiff]
  have hSn_combine :
      (∏ u ∈ Sn, ballNodeFactor hTree Q t o K' ζ m (n + 1) (extCfg a₀ ω_in) u) *
        (∏ u ∈ Sn, ∏ c ∈ hTree.childrenFinset o u, transferLinear Q (m c) (extCfg a₀ ω_in u)) =
      (∏ u : Sn, Z u) * ∏ u ∈ Sn, ballNodeFactor hTree Q t o K' ζ m n (extCfg a₀ ω_in) u := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_attach Sn, Finset.prod_coe_sort_eq_attach,
      ← Finset.prod_attach Sn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ⟨u, huSn⟩ _ ↦ ?_
    have hu_dist : G.dist o u = n := (Finset.mem_filter.mp huSn).2
    have hZ_u := (hZ_spec ⟨u, huSn⟩).2 (extCfg a₀ ω_in u)
    simp [ballNodeFactor, hu_dist, -transferLinear_apply, -ite_mul, -mul_ite]
    linear_combination (if u = o then 1
      else Q (extCfg a₀ ω_in (hTree.treeParent o u)) (extCfg a₀ ω_in u)) * hZ_u
  rw [hBlt_eq]
  linear_combination g (extCfg a₀ ω_in o) *
    (∏ v ∈ Blt, ballNodeFactor hTree Q t o K' ζ m n (extCfg a₀ ω_in) v) * hSn_combine

private theorem ballLayerSum_closure_eq_twoLayer [DecidableEq V] (hTree : G.IsTree)
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) (l : S → ℝ) (t : ℝ) (o : V)
    (K : Finset V) (ζ : V → S) {R : ℕ} (hR : ∀ u ∈ K, u ≠ o → G.dist o u ≤ R)
    (a₀ : S) (g : S → ℝ) :
    ballLayerSum hTree Q t o (K.erase o) ζ (boundaryMessageAtRadius hTree Q l t o K ζ R)
        a₀ (R + 1) g =
      ∑ ω : (closureFinset G (hTree.ballFinset o R) → S),
        g (ω ⟨o, subset_closureFinset G _ (by simp)⟩) *
          connMarkovWeight G hQ l (hTree.ballFinset o R) ω *
          ∏ v ∈ (closureFinset G (hTree.ballFinset o R)).attach,
            if v.1 ∈ K.erase o then spinFlipProb S t (ω v) (ζ v.1) else 1 := by
  let BR := hTree.ballFinset o R; let BR1 := hTree.ballFinset o (R + 1)
  have hcl : closureFinset G BR = BR1 := closureFinset_ballFinset hTree o R
  let eqv : (closureFinset G BR → S) ≃ (BR1 → S) :=
    ⟨fun ω v ↦ ω ⟨v.1, hcl.symm ▸ v.2⟩, fun τ v ↦ τ ⟨v.1, hcl ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold ballLayerSum; change (∑ τ : (BR1 → S), _) = _
  rw [← Equiv.sum_comp eqv]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  let ω' := extCfg a₀ (eqv ω)
  have hω' (v : V) (hv : v ∈ closureFinset G BR) : ω' v = ω ⟨v, hv⟩ := by
    change extCfg a₀ (eqv ω) v = _; rw [extCfg_mem a₀ _ (hcl ▸ hv)]; rfl
  have hroot : g (ω' o) = g (ω ⟨o, subset_closureFinset G BR (by simp [BR])⟩) := hω' o _ ▸ rfl
  obtain ⟨hedges, hinj⟩ := edgesMeeting_ballFinset hTree o R
  have hedge_prod : (∏ v ∈ BR1, if v = o then 1 else Q (ω' (hTree.treeParent o v)) (ω' v)) =
      ∏ e ∈ (edgesMeeting G BR).attach, Sym2.lift ⟨Q, hQ.symm⟩
        (e.1.pmap (fun v hv ↦ ω ⟨v, hv⟩) (mem_closureFinset_of_mem_edgesMeeting e.2)) := by
    rw [← Finset.mul_prod_erase BR1 _ (by simp [BR1] : o ∈ BR1)]; simp only [↓reduceIte, one_mul]
    refine Finset.prod_bij (fun v hv ↦ ⟨s(hTree.treeParent o v, v),
        hedges ▸ Finset.mem_image_of_mem _ hv⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ hv₁ _ hv₂ h ↦ hinj hv₁ hv₂ (congrArg Subtype.val h))
      (fun ⟨e, he⟩ _ ↦ let ⟨v, hv, hev⟩ := Finset.mem_image.mp (hedges ▸ he); ⟨v, hv, hev ▸ rfl⟩)
      fun v hv ↦ ?_
    obtain ⟨hvo, hvBR1⟩ := Finset.mem_erase.mp hv; simp only [hvo, ↓reduceIte]
    rw [hω' _ (hcl.symm ▸ treeParent_mem_ballFinset hTree hvBR1), hω' v (hcl.symm ▸ hvBR1)]; rfl
  have hbdry_prod : (∏ v ∈ BR1, if G.dist o v = R + 1 then
        boundaryMessageAtRadius hTree Q l t o K ζ R v (ω' v) else 1) =
      ∏ z ∈ (outerBoundary G BR).attach,
        l (ω ⟨z.1, outerBoundary_subset_closureFinset G BR z.2⟩) := by
    have hbdry_eq := outerBoundary_ballFinset hTree o R
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_bij (fun z hz ↦ ⟨z, hbdry_eq.symm ▸ hz⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨z, hz⟩ _ ↦ ⟨z, hbdry_eq ▸ hz, rfl⟩)
      fun z hz ↦ ?_
    obtain ⟨hzBR1, hz_dist⟩ := Finset.mem_filter.mp hz
    rw [boundaryMessageAtRadius_of_gt hTree Q l t o K ζ (show R < G.dist o z by omega),
      hω' z (hcl.symm ▸ hzBR1)]
  have hspin_prod : (∏ v ∈ BR1, if G.dist o v < R + 1 ∧ v ∈ K.erase o then
        spinFlipProb S t (ω' v) (ζ v) else 1) =
      ∏ v ∈ (closureFinset G BR).attach,
        if v.1 ∈ K.erase o then spinFlipProb S t (ω v) (ζ v.1) else 1 := by
    refine Finset.prod_bij (fun v hv ↦ ⟨v, hcl.symm ▸ hv⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨v, hv⟩ _ ↦ ⟨v, hcl ▸ hv, rfl⟩)
      fun v hvBR1 ↦ ?_
    have hiff : (G.dist o v < R + 1 ∧ v ∈ K.erase o) ↔ v ∈ K.erase o :=
      ⟨fun h ↦ h.2, fun hvK ↦ ⟨Nat.lt_succ_of_le
        (hR v (Finset.mem_of_mem_erase hvK) (Finset.ne_of_mem_erase hvK)), hvK⟩⟩
    simp only [hiff, hω' v (hcl.symm ▸ hvBR1)]
  change g (ω' o) * (∏ v ∈ BR1, ballNodeFactor hTree Q t o (K.erase o) ζ _ (R + 1) ω' v) = _
  unfold ballNodeFactor
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hroot, hedge_prod, hbdry_prod, hspin_prod,
    connMarkovWeight_def]
  ring

/-- Recursive root-marginal representation: for any vertex `o : V`, any finite conditioning region
`Δ : Finset V`, any configuration `ζ : V → S`, any spin `a : S`, `t ≥ 0`, and any enumeration
`e_o : Fin (d + 1) ≃ G.neighborFinset o` of the neighbors of `o`, the finite-volume single-site
conditional probability `μ^l_t(σ_o = a | σ_{Δ \ {o}} = ζ_{Δ \ {o}})` equals `rootMarginal Q t a`
applied to the `d + 1` incoming `boundaryMessage`s at `o`. -/
theorem singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal [Nontrivial S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l) (t : ℝ) (ht : 0 ≤ t)
    (o : V) (Δ : Finset V) (ζ : V → S) (a : S) (e_o : Fin (d + 1) ≃ G.neighborFinset o) :
    singleSiteCondProb (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) o Δ ζ a =
      rootMarginal Q t a (fun r : Fin (d + 1) ↦ boundaryMessage hTree Q l t o Δ ζ (e_o r).1) := by
  classical
  let R := (Δ.erase o).sup (G.dist o)
  have hR (u : V) (huΔ : u ∈ Δ) (huo : u ≠ o) : G.dist o u ≤ R :=
    Finset.le_sup (f := G.dist o) (Finset.mem_erase.mpr ⟨huo, huΔ⟩)
  have hK_BR : Δ.erase o ⊆ hTree.ballFinset o R := fun u hu ↦ hTree.mem_ballFinset_iff.mpr
    (by rw [vertexLength_def]; exact hR u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
  rw [singleSiteCondProb_eq_twoLayer_of_erase_subset hTree hReg hQ hl_mem hl_fp t ht
    (isConnectedFinset_ballFinset hTree o R) (by simp) hK_BR ζ a]
  let a₀ : S := Classical.arbitrary S; let m := boundaryMessageAtRadius hTree Q l t o Δ ζ R
  have hnum := ballLayerSum_closure_eq_twoLayer hTree hQ l t o Δ ζ hR a₀
    (fun s ↦ spinFlipProb S t s a)
  have hden := ballLayerSum_closure_eq_twoLayer hTree hQ l t o Δ ζ hR a₀ (fun _ ↦ 1)
  simp only [one_mul] at hden; rw [← hnum, ← hden]
  have peel (k : ℕ) : k ≤ R + 1 → ∃ C > 0, ∀ g : S → ℝ,
      ballLayerSum hTree Q t o (Δ.erase o) ζ m a₀ k g =
        C * ballLayerSum hTree Q t o (Δ.erase o) ζ m a₀ 0 g := by
    induction k with
    | zero => exact fun _ ↦ ⟨1, zero_lt_one, fun g ↦ (one_mul _).symm⟩
    | succ k ih =>
      intro hk; obtain ⟨C₁, hC₁, heq₁⟩ := ballLayerSum_succ_exists_pos hTree hQ hl_mem ht o Δ ζ R
        a₀ (Nat.le_of_succ_le_succ hk)
      obtain ⟨C₂, hC₂, heq₂⟩ := ih (Nat.le_of_succ_le hk)
      exact ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun g ↦ by rw [heq₁ g, heq₂ g, mul_assoc]⟩
  obtain ⟨C, hC_pos, hC_eq⟩ := peel (R + 1) le_rfl
  rw [hC_eq (fun s ↦ spinFlipProb S t s a), hC_eq (fun _ ↦ 1),
    mul_div_mul_left _ _ hC_pos.ne', ballLayerSum_zero, ballLayerSum_zero]
  have hsum_one : (∑ s : S, (1 : ℝ) * m o s) = 1 := by
    simp only [one_mul]
    exact sum_eq_one_of_mem_simplex
      (boundaryMessageAtRadius_mem_simplex hQ.pos hl_mem ht hTree o Δ ζ R o)
  rw [hsum_one, div_one]
  have hm_o_eq : m o = inhomRecursion Q (fun r : Fin (d + 1) ↦
      boundaryMessage hTree Q l t o Δ ζ (e_o r).1) := by
    change boundaryMessageAtRadius hTree Q l t o Δ ζ R o = _
    rw [boundaryMessageAtRadius_of_le_of_notMem hTree Q l t o Δ ζ (by simp) (Or.inr rfl),
      childrenFinset_root hTree o]
    have hch (c : V) (hc : c ∈ G.neighborFinset o) : m c = boundaryMessage hTree Q l t o Δ ζ c :=
      boundaryMessageAtRadius_eq_boundaryMessage hTree hReg hl_fp t o Δ ζ hR
        ((G.mem_neighborFinset o c).mp hc).ne.symm
    rw [inhomRecursionFinset_congr Q hch, inhomRecursionFinset_eq_inhomRecursion Q _ e_o]
  rw [hm_o_eq]; simp only [inhomRecursion_apply, ← mul_div_assoc, ← Finset.sum_div]; rfl
end RootMarginalIdentity

end Papers.arxiv_2608_14802
