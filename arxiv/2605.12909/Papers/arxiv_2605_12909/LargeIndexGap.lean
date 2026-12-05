module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BorsukUlam.DoldTheorem
public import Papers.arxiv_2605_12909.ExampleGapPoset
public import Papers.arxiv_2605_12909.PosetJoin
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Arbitrarily Large Index Gaps and Torsion-Free Phenomena (`arXiv:2605.12909`)

This module formalizes the equivariant join map infrastructure on order complexes, the arbitrarily
large gap construction between cross-index and topological index via iterated poset joins, the
poset-join gap-boosting proposition, the torsion-free `G = ℤ` index collapse, and the exact
torsion-free counterexamples and repairs for Section 1 and Section 3.2 of Vuong Bui, Hamid Reza
Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of the cross-index"*
(`arXiv:2605.12909v1`), under standard Lean axioms.

## Main declarations

* `equivariantMap_iteratedJoin_one_of_pathConnected`, `exists_finset_support_subset_of_isCompact`,
  `equivariantMap_iteratedJoin_sumLex`: continuous `G`-equivariant maps `E_1 G →_G X` for
  path-connected `G`-spaces and `E_{m+n+1} G →_G |Δ(P ⊕ₗ Q)|` for arbitrary discrete groups `G`.
* `xind_iteratedPosetJoin_exampleGapPoset`,
  `topIndex_iteratedJoin_le_topInd_iteratedPosetJoin_exampleGapPoset`,
  `topInd_iteratedPosetJoin_exampleGapPoset_le`, `exists_poset_large_gap_of_torsion`,
  `exists_poset_large_gap_of_finite`: iterated join `P_G^{*n}` realizing `xind = 3n - 1` and
  `topInd = 2n - 1` whenever `G` contains a nontrivial element of finite order (in particular for
  all nontrivial finite discrete groups).
* `prop_poset_join_gap_bounds`, `prop_poset_join_gap_of_torsion`, `prop_poset_join_gap_of_finite`:
  join `Q = P ⊕ₗ CrossTarget G (m - 2)` realizing `xind Q = n` and `topInd (orderComplex Q) = m`.
* `realToJoinInt`, `topIndex_real_int`, `topIndex_le_one_multiplicative_int_of_ne_top`,
  `topInd_orderComplex_le_one_multiplicative_int_of_xind_ne_top`,
  `crossTarget_multiplicative_int_gap`: explicit `ℤ`-equivariant map `ℝ →_ℤ E_1 ℤ`, index collapse
  `ind_ℤ(X) ≤ 1` on finite-index `ℤ`-spaces, and connected free `ℤ`-posets with `xind = n` and
  `topInd = 1`.
* `not_exists_poset_large_gap_multiplicative_int`,
  `not_exists_free_poset_large_gap_multiplicative_int`,
  `nonvacuous_not_exists_poset_large_gap_multiplicative_int`,
  `disproof_prop_poset_join_gap_multiplicative_int`,
  `nonvacuous_disproof_prop_poset_join_gap_multiplicative_int`: torsion-free `G = Multiplicative ℤ`
  counterexamples and non-vacuity witnesses for the unrestricted statements of Theorem 1.6 and
  Proposition 3.7.

## Source correspondence

* `stabilmain.tex` Theorem 1.6 (`thm:large-gap`, lines 226–228; proof in Section 3.2,
  lines 663–674): `xind_iteratedPosetJoin_exampleGapPoset`,
  `topIndex_iteratedJoin_le_topInd_iteratedPosetJoin_exampleGapPoset`,
  `topInd_iteratedPosetJoin_exampleGapPoset_le`, `exists_poset_large_gap_of_torsion`,
  `exists_poset_large_gap_of_finite`.
* `stabilmain.tex` Question 3.6 (`que: que3`, lines 684–690) and Remark 3.8 (lines 714–753):
  `realToJoinInt`, `topIndex_real_int`, `topIndex_le_one_multiplicative_int_of_ne_top`,
  `topInd_orderComplex_le_one_multiplicative_int_of_xind_ne_top`,
  `crossTarget_multiplicative_int_gap`.
* `stabilmain.tex` Proposition 3.7 (lines 693–712): `prop_poset_join_gap_bounds`,
  `prop_poset_join_gap_of_torsion`, `prop_poset_join_gap_of_finite`.

## Formalization Notes

Theorem 1.6 (`stabilmain.tex:226–228`, proof at line 673) and Proposition 3.7
(`stabilmain.tex:693–695`, proof at line 709) state their topological index equalities for an
arbitrary nontrivial discrete group `G`, citing `ind_G(E_k G) = k`. As observed in Remark 3.8
(`stabilmain.tex:714–753`), torsion-free discrete groups such as `G = ℤ` satisfy `ind_ℤ(E_k ℤ) = 1`
for all `k ≥ 1`, so `ind_ℤ(Δ Q) ≤ 1` whenever `xind_ℤ Q < ∞`. Consequently, the literal
unrestricted statements fail for `G = Multiplicative ℤ` (`n ≥ 2` in Theorem 1.6; `2 ≤ m < n` in
Proposition 3.7), proved in `not_exists_poset_large_gap_multiplicative_int` and
`disproof_prop_poset_join_gap_multiplicative_int`, and hold whenever `G` contains a nontrivial
element of finite order (`exists_poset_large_gap_of_torsion`, `prop_poset_join_gap_of_torsion`), in
particular for all nontrivial finite discrete groups (`exists_poset_large_gap_of_finite`,
`prop_poset_join_gap_of_finite`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_12909

open Convexity
open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex)

universe u v w

/-! ### Equivariant join maps into path-connected spaces and order complexes -/

/-- Any path-connected topological `G`-space over a discrete group `G` admits a continuous
`G`-equivariant map from `TopJoin.iteratedJoin 1 G`. -/
noncomputable def equivariantMap_iteratedJoin_one_of_pathConnected {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] [MulAction G X] [PathConnectedSpace X] [ContinuousConstSMul G X] :
    EquivariantMap G (TopJoin.iteratedJoin 1 G) X :=
  let x₀ : X := Classical.arbitrary X
  let γ : (k : G) → Path x₀ (k • x₀) := fun k ↦ PathConnectedSpace.somePath x₀ (k • x₀)
  let f₀ : EquivariantMap G G X :=
    { toContinuousMap := ⟨fun g ↦ g • x₀, continuous_of_discreteTopology⟩
      map_smul' := fun g h ↦ by
        change (g * h) • x₀ = g • (h • x₀)
        exact mul_smul g h x₀ }
  let fs : C(unitInterval × G × G, X) :=
    ⟨fun p ↦ p.2.1 • γ (p.2.1⁻¹ * p.2.2) p.1, by
      rw [continuous_prod_of_discrete_right]
      rintro ⟨g, h⟩
      exact (continuous_const_smul g).comp (γ (g⁻¹ * h)).continuous⟩
  TopJoin.equivariantDesc (X := G) (Y := G) f₀ f₀ fs
    (fun g h ↦ by change g • γ (g⁻¹ * h) 0 = g • x₀; rw [(γ (g⁻¹ * h)).source])
    (fun g h ↦ by
      change g • γ (g⁻¹ * h) 1 = h • x₀
      rw [(γ (g⁻¹ * h)).target, ← mul_smul, mul_inv_cancel_left])
    (fun k t g h ↦ by
      change (k * g) • γ ((k * g)⁻¹ * (k * h)) t = k • (g • γ (g⁻¹ * h) t)
      rw [mul_inv_rev, mul_assoc, ← mul_assoc k⁻¹ k h, inv_mul_cancel, one_mul, mul_smul])

/-- Every compact subset of the geometric realization of an abstract simplicial complex has
coordinate supports contained in a single finite vertex set. -/
theorem exists_finset_support_subset_of_isCompact {V : Type*} (K : AbstractSimplicialComplex V)
    {C : Set K.Realization} (hC : IsCompact C) :
    ∃ S : Finset V, ∀ x ∈ C, x.1.support ⊆ S := by
  classical
  by_contra! hno
  let pick : Finset V → K.Realization := fun S ↦ Classical.choose (hno S)
  have hpick : ∀ S, pick S ∈ C ∧ ¬ (pick S).1.support ⊆ S := fun S ↦ Classical.choose_spec (hno S)
  let seq : ℕ → Finset V := Nat.rec ∅ (fun _ S ↦ S ∪ (pick S).1.support)
  let x : ℕ → K.Realization := fun n ↦ pick (seq n)
  have hx_mem : ∀ n, x n ∈ C := fun n ↦ (hpick (seq n)).1
  have hv_ex : ∀ n, ∃ v ∈ (x n).1.support, v ∉ seq n := fun n ↦
    Finset.not_subset.mp (hpick (seq n)).2
  let v : ℕ → V := fun n ↦ Classical.choose (hv_ex n)
  have hv_mem : ∀ n, v n ∈ (x n).1.support := fun n ↦ (Classical.choose_spec (hv_ex n)).1
  have hv_not : ∀ n, v n ∉ seq n := fun n ↦ (Classical.choose_spec (hv_ex n)).2
  have hsub_seq : ∀ {k n : ℕ}, k ≤ n → seq k ⊆ seq n := by
    intro k n hkn
    induction hkn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans Finset.subset_union_left
  have hsupp_seq : ∀ {k n : ℕ}, k < n → (x k).1.support ⊆ seq n := fun hkn ↦
    Finset.subset_union_right.trans (hsub_seq hkn)
  have hv_inj : Function.Injective v := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (hv_not b (hab ▸ hsupp_seq hlt (hv_mem a)))
    · rfl
    · exact False.elim (hv_not a (hab.symm ▸ hsupp_seq hgt (hv_mem b)))
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (hv_not b (hsupp_seq hlt (hab ▸ hv_mem b)))
    · rfl
    · exact False.elim (hv_not a (hsupp_seq hgt (hab.symm ▸ hv_mem a)))
  let T : Set K.Realization := Set.range x
  have hclosed_sub : ∀ A : Set K.Realization, A ⊆ T → IsClosed A := fun A hAT ↦ by
    rw [K.isClosed_iff_faceInclusion]
    intro σ
    let N : Set ℕ := { n | v n ∈ σ.1 }
    have hN_fin : N.Finite := σ.1.finite_toSet.preimage hv_inj.injOn
    have hpre_sub : AbstractSimplicialComplex.faceInclusion K σ ⁻¹' A ⊆
        AbstractSimplicialComplex.faceInclusion K σ ⁻¹' (x '' N) := by
      intro s hs
      obtain ⟨n, hn⟩ := hAT hs
      refine ⟨n, ?_, hn⟩
      change v n ∈ σ.1
      have hsupp_s : (AbstractSimplicialComplex.faceInclusion K σ s).1.support ⊆ σ.1 := by
        rw [AbstractSimplicialComplex.faceInclusion_val]
        exact AbstractSimplicialComplex.StandardSimplex.support_subset s
      exact hsupp_s (hn.symm ▸ hv_mem n)
    have hf_inj : Function.Injective (AbstractSimplicialComplex.faceInclusion K σ) :=
      fun a b hab ↦ Subtype.ext
        ((AbstractSimplicialComplex.faceInclusion_val K σ a).symm.trans
          ((congrArg Subtype.val hab).trans (AbstractSimplicialComplex.faceInclusion_val K σ b)))
    have himg_fin : (AbstractSimplicialComplex.faceInclusion K σ ⁻¹' (x '' N)).Finite :=
      (hN_fin.image x).preimage hf_inj.injOn
    exact (himg_fin.subset hpre_sub).isClosed
  have hT_comp : IsCompact T :=
    hC.of_isClosed_subset (hclosed_sub T Set.Subset.rfl) (by rintro _ ⟨n, rfl⟩; exact hx_mem n)
  obtain ⟨s, hs⟩ := hT_comp.elim_finite_subcover
    (fun n : ℕ ↦ (T \ {x n})ᶜ)
    (fun n ↦ (hclosed_sub (T \ {x n}) Set.sdiff_subset).isOpen_compl)
    (fun y hy ↦ by obtain ⟨n, rfl⟩ := hy; exact Set.mem_iUnion.mpr ⟨n, fun h ↦ h.2 rfl⟩)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset s
  have hxm := hs ⟨m, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hxm
  obtain ⟨n, hns, hn⟩ := hxm
  by_cases heq : x m = x n
  · exact hm (hx_inj heq ▸ hns)
  · exact hn ⟨⟨m, rfl⟩, heq⟩

private def joinFinEquiv (m n : ℕ) : Fin (m + 1) ⊕ Fin (n + 1) ≃ Fin (m + n + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def inlEmb' (P Q : Type*) : P ↪ P ⊕ₗ Q :=
  ⟨Sum.inlₗ, fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)⟩

private def inrEmb' (P Q : Type*) : Q ↪ P ⊕ₗ Q :=
  ⟨Sum.inrₗ, fun _ _ h ↦ Sum.inr.inj (ofLex.injective h)⟩

private lemma sumLex_eq_inl_or_inr' {P Q : Type*} (z : P ⊕ₗ Q) :
    (∃ p, z = Sum.inlₗ p) ∨ (∃ q, z = Sum.inrₗ q) := by
  obtain ⟨p | q, rfl⟩ := toLex.surjective z
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨q, rfl⟩

private noncomputable def mkStdSimplex' {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∑ i, f i = 1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg i := by simpa using hf0 i
  total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa using hf1

private noncomputable def joinLeftSum {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) : ℝ :=
  ∑ i : Fin (m + 1), w.weights (joinFinEquiv m n (.inl i))

private noncomputable def joinRightSum {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) : ℝ :=
  ∑ k : Fin (n + 1), w.weights (joinFinEquiv m n (.inr k))

private lemma joinLeftSum_nonneg {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) :
    0 ≤ joinLeftSum w :=
  Finset.sum_nonneg fun _ _ ↦ w.weights_nonneg _

private lemma joinRightSum_nonneg {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) :
    0 ≤ joinRightSum w :=
  Finset.sum_nonneg fun _ _ ↦ w.weights_nonneg _

private lemma joinLeftSum_add_joinRightSum {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) :
    joinLeftSum w + joinRightSum w = 1 := by
  have h := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Equiv.sum_comp (joinFinEquiv m n),
    Fintype.sum_sum_type] at h
  exact h

private lemma continuous_joinLeftSum (m n : ℕ) :
    Continuous (joinLeftSum (m := m) (n := n)) :=
  continuous_finsetSum _ fun _ _ ↦ StdSimplex.continuous_weights_apply ℝ _

private lemma continuous_joinRightSum (m n : ℕ) :
    Continuous (joinRightSum (m := m) (n := n)) :=
  continuous_finsetSum _ fun _ _ ↦ StdSimplex.continuous_weights_apply ℝ _

private noncomputable def rescaleJoinLeft {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) :
    StdSimplex ℝ (Fin (m + 1)) :=
  let _ := Classical.propDecidable
  if h : joinLeftSum w = 0 then StdSimplex.single 0
  else mkStdSimplex' (fun i ↦ w.weights (joinFinEquiv m n (.inl i)) / joinLeftSum w)
    (fun i ↦ div_nonneg (w.weights_nonneg _) (joinLeftSum_nonneg w))
    (by rw [← Finset.sum_div]; exact div_self h)

private noncomputable def rescaleJoinRight {m n : ℕ} (w : StdSimplex ℝ (Fin (m + n + 2))) :
    StdSimplex ℝ (Fin (n + 1)) :=
  let _ := Classical.propDecidable
  if h : joinRightSum w = 0 then StdSimplex.single 0
  else mkStdSimplex' (fun k ↦ w.weights (joinFinEquiv m n (.inr k)) / joinRightSum w)
    (fun k ↦ div_nonneg (w.weights_nonneg _) (joinRightSum_nonneg w))
    (by rw [← Finset.sum_div]; exact div_self h)

private lemma continuousOn_rescaleJoinLeft (m n : ℕ) :
    ContinuousOn (rescaleJoinLeft (m := m) (n := n))
      { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinLeftSum w } := by
  classical
  rw [continuousOn_iff_continuous_domRestrict,
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff, continuous_pi_iff]
  intro i
  have hEq : (fun w : { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinLeftSum w } ↦
      (rescaleJoinLeft w.1).weights i) =
      fun w ↦ w.1.weights (joinFinEquiv m n (.inl i)) / joinLeftSum w.1 := by
    ext w
    have hne : joinLeftSum w.1 ≠ 0 := w.2.ne'
    simp [rescaleJoinLeft, hne, mkStdSimplex']
  change Continuous fun w : { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinLeftSum w } ↦
    (rescaleJoinLeft w.1).weights i
  rw [hEq]
  exact ((StdSimplex.continuous_weights_apply ℝ _).comp continuous_subtype_val).div
    ((continuous_joinLeftSum m n).comp continuous_subtype_val) (fun w ↦ w.2.ne')

private lemma continuousOn_rescaleJoinRight (m n : ℕ) :
    ContinuousOn (rescaleJoinRight (m := m) (n := n))
      { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinRightSum w } := by
  classical
  rw [continuousOn_iff_continuous_domRestrict,
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff, continuous_pi_iff]
  intro k
  have hEq : (fun w : { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinRightSum w } ↦
      (rescaleJoinRight w.1).weights k) =
      fun w ↦ w.1.weights (joinFinEquiv m n (.inr k)) / joinRightSum w.1 := by
    ext w
    have hne : joinRightSum w.1 ≠ 0 := w.2.ne'
    simp [rescaleJoinRight, hne, mkStdSimplex']
  change Continuous fun w : { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinRightSum w } ↦
    (rescaleJoinRight w.1).weights k
  rw [hEq]
  exact ((StdSimplex.continuous_weights_apply ℝ _).comp continuous_subtype_val).div
    ((continuous_joinRightSum m n).comp continuous_subtype_val) (fun w ↦ w.2.ne')

private noncomputable def rawSumLexRealization {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (TopJoin.iteratedJoin m G) (orderComplex P).Realization)
    (fQ : EquivariantMap G (TopJoin.iteratedJoin n G) (orderComplex Q).Realization)
    (p : StdSimplex ℝ (Fin (m + n + 2)) × (Fin (m + n + 2) → G)) :
    (orderComplex (P ⊕ₗ Q)).Realization := by
  let _ := Classical.decEq (P ⊕ₗ Q)
  let aP : Fin (m + 1) → G := fun i ↦ p.2 (joinFinEquiv m n (.inl i))
  let aQ : Fin (n + 1) → G := fun k ↦ p.2 (joinFinEquiv m n (.inr k))
  let xP := fP (TopJoin.simplexQuot m G (rescaleJoinLeft p.1, aP))
  let xQ := fQ (TopJoin.simplexQuot n G (rescaleJoinRight p.1, aQ))
  let vec : (P ⊕ₗ Q) →₀ ℝ :=
    joinLeftSum p.1 • xP.1.mapDomain (inlEmb' P Q) +
      joinRightSum p.1 • xQ.1.mapDomain (inrEmb' P Q)
  have hvec_nn : ∀ z, 0 ≤ vec z := fun z ↦ by
    refine add_nonneg (mul_nonneg (joinLeftSum_nonneg p.1) ?_)
      (mul_nonneg (joinRightSum_nonneg p.1) ?_)
    · rcases sumLex_eq_inl_or_inr' z with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · rw [show Sum.inlₗ u = inlEmb' P Q u from rfl,
          Finsupp.mapDomain_apply_of_injective (inlEmb' P Q).injective]
        exact AbstractSimplicialComplex.Realization.nonneg _ xP u
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨u, h⟩; cases ofLex.injective h)]
    · rcases sumLex_eq_inl_or_inr' z with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨v, h⟩; cases ofLex.injective h)]
      · rw [show Sum.inrₗ v = inrEmb' P Q v from rfl,
          Finsupp.mapDomain_apply_of_injective (inrEmb' P Q).injective]
        exact AbstractSimplicialComplex.Realization.nonneg _ xQ v
  have hvec_sum : vec.sum (fun _ r ↦ r) = 1 := by
    dsimp only [vec]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      AbstractSimplicialComplex.Realization.sum_eq_one _ xP,
      AbstractSimplicialComplex.Realization.sum_eq_one _ xQ, mul_one, mul_one]
    exact joinLeftSum_add_joinRightSum p.1
  have hvec_mem : vec.support ∈ orderComplex (P ⊕ₗ Q) := by
    rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
    refine ⟨Finsupp.support_nonempty_iff.mpr fun h0 ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · have hsum := hvec_sum
      rw [h0] at hsum; simp at hsum
    · have hsupp_sub : vec.support ⊆
          xP.1.support.map (inlEmb' P Q) ∪ xQ.1.support.map (inrEmb' P Q) := fun z hz ↦ by
        rw [Finsupp.mem_support_iff] at hz
        by_contra hnot
        have hL : (xP.1.mapDomain (inlEmb' P Q)) z = 0 := by
          by_contra hne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
            (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
          exact hnot (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hu))
        have hR : (xQ.1.mapDomain (inrEmb' P Q)) z = 0 := by
          by_contra hne
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
            (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
          exact hnot (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hv))
        exact hz (by simp [vec, hL, hR])
      rcases Finset.mem_union.mp (hsupp_sub hz₁) with h1 | h1 <;>
        rcases Finset.mem_union.mp (hsupp_sub hz₂) with h2 | h2
      · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.mp h2
        exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
          (AbstractSimplicialComplex.support_mem _ xP) hp₁ hp₂).imp
          (fun h ↦ Sum.Lex.inl_mono h) (fun h ↦ Sum.Lex.inl_mono h)
      · obtain ⟨p₁, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_map.mp h2
        exact Or.inl (Sum.Lex.inl_le_inr p₁ q₂)
      · obtain ⟨q₁, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨p₂, _, rfl⟩ := Finset.mem_map.mp h2
        exact Or.inr (Sum.Lex.inl_le_inr p₂ q₁)
      · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_map.mp h2
        exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
          (AbstractSimplicialComplex.support_mem _ xQ) hq₁ hq₂).imp
          (fun h ↦ Sum.Lex.inr_mono h) (fun h ↦ Sum.Lex.inr_mono h)
  refine ⟨vec, AbstractSimplicialComplex.mem_realization_iff.mpr ⟨vec.support, hvec_mem, ?_⟩⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  exact ⟨hvec_nn, hvec_sum, Finset.Subset.rfl⟩

private lemma rawSumLexRealization_apply_inl {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (TopJoin.iteratedJoin m G) (orderComplex P).Realization)
    (fQ : EquivariantMap G (TopJoin.iteratedJoin n G) (orderComplex Q).Realization)
    (w : StdSimplex ℝ (Fin (m + n + 2))) (a : Fin (m + n + 2) → G) (p : P) :
    (rawSumLexRealization fP fQ (w, a)).1 (Sum.inlₗ p) =
      joinLeftSum w *
        (fP (TopJoin.simplexQuot m G (rescaleJoinLeft w,
          fun i ↦ a (joinFinEquiv m n (.inl i))))).1 p := by
  have h1 : ((fP (TopJoin.simplexQuot m G (rescaleJoinLeft w,
      fun i ↦ a (joinFinEquiv m n (.inl i))))).1.mapDomain (inlEmb' P Q)) (Sum.inlₗ p) =
      (fP (TopJoin.simplexQuot m G (rescaleJoinLeft w,
        fun i ↦ a (joinFinEquiv m n (.inl i))))).1 p :=
    Finsupp.mapDomain_apply_of_injective (inlEmb' P Q).injective _ p
  have h2 : ((fQ (TopJoin.simplexQuot n G (rescaleJoinRight w,
      fun k ↦ a (joinFinEquiv m n (.inr k))))).1.mapDomain (inrEmb' P Q)) (Sum.inlₗ p) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_; rintro ⟨q, hq⟩; cases ofLex.injective hq
  dsimp only [rawSumLexRealization]
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, smul_eq_mul,
    smul_eq_mul, mul_zero, add_zero]

private lemma rawSumLexRealization_apply_inr {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (TopJoin.iteratedJoin m G) (orderComplex P).Realization)
    (fQ : EquivariantMap G (TopJoin.iteratedJoin n G) (orderComplex Q).Realization)
    (w : StdSimplex ℝ (Fin (m + n + 2))) (a : Fin (m + n + 2) → G) (q : Q) :
    (rawSumLexRealization fP fQ (w, a)).1 (Sum.inrₗ q) =
      joinRightSum w *
        (fQ (TopJoin.simplexQuot n G (rescaleJoinRight w,
          fun k ↦ a (joinFinEquiv m n (.inr k))))).1 q := by
  have h1 : ((fP (TopJoin.simplexQuot m G (rescaleJoinLeft w,
      fun i ↦ a (joinFinEquiv m n (.inl i))))).1.mapDomain (inlEmb' P Q)) (Sum.inrₗ q) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_; rintro ⟨p, hp⟩; cases ofLex.injective hp
  have h2 : ((fQ (TopJoin.simplexQuot n G (rescaleJoinRight w,
      fun k ↦ a (joinFinEquiv m n (.inr k))))).1.mapDomain (inrEmb' P Q)) (Sum.inrₗ q) =
      (fQ (TopJoin.simplexQuot n G (rescaleJoinRight w,
        fun k ↦ a (joinFinEquiv m n (.inr k))))).1 q :=
    Finsupp.mapDomain_apply_of_injective (inrEmb' P Q).injective _ q
  dsimp only [rawSumLexRealization]
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, smul_eq_mul,
    smul_eq_mul, mul_zero, zero_add]

/-- Functorial join combining continuous `G`-equivariant maps `E_m G →_G |Δ P|` and
`E_n G →_G |Δ Q|` into a continuous `G`-equivariant map `E_{m+n+1} G →_G |Δ(P ⊕ₗ Q)|` for any
discrete group `G`. -/
noncomputable def equivariantMap_iteratedJoin_sumLex {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (TopJoin.iteratedJoin m G) (orderComplex P).Realization)
    (fQ : EquivariantMap G (TopJoin.iteratedJoin n G) (orderComplex Q).Realization) :
    EquivariantMap G (TopJoin.iteratedJoin (m + n + 1) G)
      (orderComplex (P ⊕ₗ Q)).Realization := by
  classical
  have hraw_eq : ∀ w w' a a',
      TopJoin.simplexQuot (m + n + 1) G (w, a) = TopJoin.simplexQuot (m + n + 1) G (w', a') →
      rawSumLexRealization fP fQ (w, a) = rawSumLexRealization fP fQ (w', a') := by
    intro w w' a a' h
    obtain ⟨rfl, ha⟩ := (TopJoin.simplexQuot_eq_iff (m + n + 1) w w' a a').mp h
    apply Subtype.ext; ext z
    rcases sumLex_eq_inl_or_inr' z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [rawSumLexRealization_apply_inl, rawSumLexRealization_apply_inl]
      by_cases hL : joinLeftSum w = 0
      · simp [hL]
      · have hqP : TopJoin.simplexQuot m G
            (rescaleJoinLeft w, fun i ↦ a (joinFinEquiv m n (.inl i))) =
            TopJoin.simplexQuot m G
              (rescaleJoinLeft w, fun i ↦ a' (joinFinEquiv m n (.inl i))) := by
          refine (TopJoin.simplexQuot_eq_iff m _ _ _ _).mpr ⟨rfl, fun i hi ↦ ?_⟩
          have hi' : 0 < w.weights (joinFinEquiv m n (.inl i)) / joinLeftSum w := by
            simpa [rescaleJoinLeft, hL, mkStdSimplex'] using hi
          have hpos : 0 < joinLeftSum w := lt_of_le_of_ne (joinLeftSum_nonneg w) (Ne.symm hL)
          have hmul : 0 < w.weights (joinFinEquiv m n (.inl i)) / joinLeftSum w * joinLeftSum w :=
            mul_pos hi' hpos
          rw [div_mul_cancel₀ _ hL] at hmul
          exact ha _ hmul
        rw [hqP]
    · rw [rawSumLexRealization_apply_inr, rawSumLexRealization_apply_inr]
      by_cases hR : joinRightSum w = 0
      · simp [hR]
      · have hqQ : TopJoin.simplexQuot n G
            (rescaleJoinRight w, fun k ↦ a (joinFinEquiv m n (.inr k))) =
            TopJoin.simplexQuot n G
              (rescaleJoinRight w, fun k ↦ a' (joinFinEquiv m n (.inr k))) := by
          refine (TopJoin.simplexQuot_eq_iff n _ _ _ _).mpr ⟨rfl, fun k hk ↦ ?_⟩
          have hk' : 0 < w.weights (joinFinEquiv m n (.inr k)) / joinRightSum w := by
            simpa [rescaleJoinRight, hR, mkStdSimplex'] using hk
          have hpos : 0 < joinRightSum w := lt_of_le_of_ne (joinRightSum_nonneg w) (Ne.symm hR)
          have hmul : 0 < w.weights (joinFinEquiv m n (.inr k)) / joinRightSum w * joinRightSum w :=
            mul_pos hk' hpos
          rw [div_mul_cancel₀ _ hR] at hmul
          exact ha _ hmul
        rw [hqQ]
  let φ : TopJoin.iteratedJoin (m + n + 1) G → (orderComplex (P ⊕ₗ Q)).Realization := fun z ↦
    rawSumLexRealization fP fQ (Classical.choose (TopJoin.surjective_simplexQuot (m + n + 1) G z))
  have hφ_apply : ∀ w a,
      φ (TopJoin.simplexQuot (m + n + 1) G (w, a)) = rawSumLexRealization fP fQ (w, a) :=
    fun w a ↦ hraw_eq _ w _ a
      (Classical.choose_spec (TopJoin.surjective_simplexQuot (m + n + 1) G
        (TopJoin.simplexQuot (m + n + 1) G (w, a))))
  have hφ_cont : Continuous φ := by
    refine (TopJoin.isQuotientMap_simplexQuot (m + n + 1) G).continuous_iff.mpr ?_
    refine (continuous_prod_of_discrete_right.mpr fun a ↦ ?_).congr fun ⟨w, a⟩ ↦
      (hφ_apply w a).symm
    let aP : Fin (m + 1) → G := fun i ↦ a (joinFinEquiv m n (.inl i))
    let aQ : Fin (n + 1) → G := fun k ↦ a (joinFinEquiv m n (.inr k))
    let imgP : Set (orderComplex P).Realization :=
      Set.range fun u : StdSimplex ℝ (Fin (m + 1)) ↦ fP (TopJoin.simplexQuot m G (u, aP))
    let imgQ : Set (orderComplex Q).Realization :=
      Set.range fun v : StdSimplex ℝ (Fin (n + 1)) ↦ fQ (TopJoin.simplexQuot n G (v, aQ))
    have hP_comp : IsCompact imgP := isCompact_range
      (fP.continuous.comp ((TopJoin.continuous_simplexQuot m G).comp
        (continuous_id.prodMk continuous_const)))
    have hQ_comp : IsCompact imgQ := isCompact_range
      (fQ.continuous.comp ((TopJoin.continuous_simplexQuot n G).comp
        (continuous_id.prodMk continuous_const)))
    obtain ⟨SP, hSP⟩ := exists_finset_support_subset_of_isCompact (orderComplex P) hP_comp
    obtain ⟨SQ, hSQ⟩ := exists_finset_support_subset_of_isCompact (orderComplex Q) hQ_comp
    let S : Finset (P ⊕ₗ Q) := SP.image (inlEmb' P Q) ∪ SQ.image (inrEmb' P Q)
    let L : PreAbstractSimplicialComplex (P ⊕ₗ Q) :=
      { faces := { σ ∈ orderComplex (P ⊕ₗ Q) | σ ⊆ S }
        isRelLowerSet_faces := fun {σ} hσ ↦
          ⟨((orderComplex (P ⊕ₗ Q)).isRelLowerSet_faces hσ.1).1, fun {τ} hτσ hτne ↦
            ⟨(orderComplex (P ⊕ₗ Q)).isRelLowerSet_faces.mem_of_le hσ.1 hτσ hτne,
              hτσ.trans hσ.2⟩⟩ }
    have hL_le : L ≤ (orderComplex (P ⊕ₗ Q)).toPreAbstractSimplicialComplex := fun _ h ↦ h.1
    have hL_fin : L.faces.Finite := (S.powerset.finite_toSet).subset fun _ h ↦
      Finset.mem_powerset.mpr h.2
    let C : Set (orderComplex (P ⊕ₗ Q)).Realization := { x | x.1.support ∈ L }
    have hC_comp : IsCompact C := (orderComplex (P ⊕ₗ Q)).isCompact_setOf_support_mem hL_le hL_fin
    have hEmb := (orderComplex (P ⊕ₗ Q)).isClosedEmbedding_realization_coe_restrict hC_comp
    have hmemC : ∀ w : StdSimplex ℝ (Fin (m + n + 2)),
        rawSumLexRealization fP fQ (w, a) ∈ C := fun w ↦ by
      refine ⟨AbstractSimplicialComplex.support_mem _ _, fun z hz ↦ ?_⟩
      rcases sumLex_eq_inl_or_inr' z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rw [Finsupp.mem_support_iff, rawSumLexRealization_apply_inl] at hz
        have hp_ne : (fP (TopJoin.simplexQuot m G (rescaleJoinLeft w, aP))).1 p ≠ 0 :=
          right_ne_zero_of_mul hz
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (hSP _ ⟨rescaleJoinLeft w, rfl⟩ (Finsupp.mem_support_iff.mpr hp_ne)))
      · rw [Finsupp.mem_support_iff, rawSumLexRealization_apply_inr] at hz
        have hq_ne : (fQ (TopJoin.simplexQuot n G (rescaleJoinRight w, aQ))).1 q ≠ 0 :=
          right_ne_zero_of_mul hz
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (hSQ _ ⟨rescaleJoinRight w, rfl⟩ (Finsupp.mem_support_iff.mpr hq_ne)))
    let toC : StdSimplex ℝ (Fin (m + n + 2)) → C := fun w ↦
      ⟨rawSumLexRealization fP fQ (w, a), hmemC w⟩
    have htoC : Continuous toC := by
      rw [hEmb.isEmbedding.continuous_iff, continuous_pi_iff]
      intro z
      rw [continuous_iff_continuousAt]
      intro w₀
      rcases sumLex_eq_inl_or_inr' z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · have hEq : (fun w ↦ ((toC w).1.1 : P ⊕ₗ Q → ℝ) (Sum.inlₗ p)) =
            fun w ↦ joinLeftSum w *
              (fP (TopJoin.simplexQuot m G (rescaleJoinLeft w, aP))).1 p := by
          ext w; exact rawSumLexRealization_apply_inl fP fQ w a p
        change ContinuousAt (fun w ↦ ((toC w).1.1 : P ⊕ₗ Q → ℝ) (Sum.inlₗ p)) w₀
        rw [hEq]
        by_cases hL : joinLeftSum w₀ = 0
        · rw [ContinuousAt, hL, zero_mul]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun w ↦ mul_nonneg (joinLeftSum_nonneg w)
              (AbstractSimplicialComplex.Realization.nonneg _ _ p))
            (fun w ↦ mul_le_of_le_one_right (joinLeftSum_nonneg w)
              (AbstractSimplicialComplex.Realization.le_one _ _ p))
          exact hL ▸ (continuous_joinLeftSum m n).continuousAt.tendsto
        · have hpos : 0 < joinLeftSum w₀ := lt_of_le_of_ne (joinLeftSum_nonneg w₀) (Ne.symm hL)
          have hOpen : IsOpen { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinLeftSum w } :=
            isOpen_lt continuous_const (continuous_joinLeftSum m n)
          have hCont_xP : ContinuousOn
              (fun w ↦ (fP (TopJoin.simplexQuot m G (rescaleJoinLeft w, aP))).1 p)
              { w | 0 < joinLeftSum w } :=
            (((continuous_apply p).comp
              (AbstractSimplicialComplex.continuous_realization_coe (orderComplex P))).comp
                (fP.continuous.comp ((TopJoin.continuous_simplexQuot m G).comp
                  (continuous_id.prodMk continuous_const)))).comp_continuousOn
              (continuousOn_rescaleJoinLeft m n)
          exact (continuous_joinLeftSum m n).continuousAt.mul
            (hCont_xP.continuousAt (hOpen.mem_nhds hpos))
      · have hEq : (fun w ↦ ((toC w).1.1 : P ⊕ₗ Q → ℝ) (Sum.inrₗ q)) =
            fun w ↦ joinRightSum w *
              (fQ (TopJoin.simplexQuot n G (rescaleJoinRight w, aQ))).1 q := by
          ext w; exact rawSumLexRealization_apply_inr fP fQ w a q
        change ContinuousAt (fun w ↦ ((toC w).1.1 : P ⊕ₗ Q → ℝ) (Sum.inrₗ q)) w₀
        rw [hEq]
        by_cases hR : joinRightSum w₀ = 0
        · rw [ContinuousAt, hR, zero_mul]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun w ↦ mul_nonneg (joinRightSum_nonneg w)
              (AbstractSimplicialComplex.Realization.nonneg _ _ q))
            (fun w ↦ mul_le_of_le_one_right (joinRightSum_nonneg w)
              (AbstractSimplicialComplex.Realization.le_one _ _ q))
          exact hR ▸ (continuous_joinRightSum m n).continuousAt.tendsto
        · have hpos : 0 < joinRightSum w₀ := lt_of_le_of_ne (joinRightSum_nonneg w₀) (Ne.symm hR)
          have hOpen : IsOpen { w : StdSimplex ℝ (Fin (m + n + 2)) | 0 < joinRightSum w } :=
            isOpen_lt continuous_const (continuous_joinRightSum m n)
          have hCont_xQ : ContinuousOn
              (fun w ↦ (fQ (TopJoin.simplexQuot n G (rescaleJoinRight w, aQ))).1 q)
              { w | 0 < joinRightSum w } :=
            (((continuous_apply q).comp
              (AbstractSimplicialComplex.continuous_realization_coe (orderComplex Q))).comp
                (fQ.continuous.comp ((TopJoin.continuous_simplexQuot n G).comp
                  (continuous_id.prodMk continuous_const)))).comp_continuousOn
              (continuousOn_rescaleJoinRight m n)
          exact (continuous_joinRightSum m n).continuousAt.mul
            (hCont_xQ.continuousAt (hOpen.mem_nhds hpos))
    exact continuous_subtype_val.comp htoC
  exact
    { toContinuousMap := ⟨φ, hφ_cont⟩
      map_smul' := fun g z ↦ by
        change φ (g • z) = g • φ z
        obtain ⟨⟨w, a⟩, rfl⟩ := TopJoin.surjective_simplexQuot (m + n + 1) G z
        rw [← TopJoin.simplexQuot_smul, hφ_apply, hφ_apply]
        apply Subtype.ext; ext v
        rw [smul_realization_val]
        conv_rhs => rw [← smul_inv_smul g v]
        rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
        rcases sumLex_eq_inl_or_inr' v with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · have hv' : g⁻¹ • (Sum.inlₗ p : P ⊕ₗ Q) = Sum.inlₗ (g⁻¹ • p) := smul_inlₗ g⁻¹ p
          rw [hv', rawSumLexRealization_apply_inl, rawSumLexRealization_apply_inl]
          have hsq : TopJoin.simplexQuot m G
              (rescaleJoinLeft w, fun i ↦ g • a (joinFinEquiv m n (.inl i))) =
              g • TopJoin.simplexQuot m G
                (rescaleJoinLeft w, fun i ↦ a (joinFinEquiv m n (.inl i))) :=
            TopJoin.simplexQuot_smul m g _ _
          rw [hsq, fP.map_smul, smul_realization_val]
          congr 1
          conv_lhs => rw [← smul_inv_smul g p]
          exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ (g⁻¹ • p)
        · have hv' : g⁻¹ • (Sum.inrₗ q : P ⊕ₗ Q) = Sum.inrₗ (g⁻¹ • q) := smul_inrₗ g⁻¹ q
          rw [hv', rawSumLexRealization_apply_inr, rawSumLexRealization_apply_inr]
          have hsq : TopJoin.simplexQuot n G
              (rescaleJoinRight w, fun k ↦ g • a (joinFinEquiv m n (.inr k))) =
              g • TopJoin.simplexQuot n G
                (rescaleJoinRight w, fun k ↦ a (joinFinEquiv m n (.inr k))) :=
            TopJoin.simplexQuot_smul n g _ _
          rw [hsq, fQ.map_smul, smul_realization_val]
          congr 1
          conv_lhs => rw [← smul_inv_smul g q]
          exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ (g⁻¹ • q) }

/-! ### Arbitrarily large gaps via iterated poset joins -/

/-- Exact cross-index `3k + 2` of the `(k + 1)`-fold iterated join of `ExampleGapPoset G gStar`
when `gStar ≠ 1`. -/
theorem xind_iteratedPosetJoin_exampleGapPoset {G : Type u} [Group G] {gStar : G}
    (hg : gStar ≠ 1) (k : ℕ) :
    xind G (IteratedPosetJoin (ExampleGapPoset G gStar) k) = ((3 * k + 2 : ℕ) : ℕ∞) := by
  have _ : Nontrivial G := ⟨⟨gStar, 1, hg⟩⟩
  rw [xind_iteratedPosetJoin k, xind_exampleGapPoset hg]
  norm_cast
  ring

private noncomputable def equivariantMapIteratedPosetJoinExampleGap {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (gStar : G) (k : ℕ) :
    EquivariantMap G (TopJoin.iteratedJoin (2 * k + 1) G)
      (orderComplex (IteratedPosetJoin (ExampleGapPoset G gStar) k)).Realization := by
  induction k with
  | zero =>
      change EquivariantMap G (TopJoin.iteratedJoin 1 G)
        (orderComplex (ExampleGapPoset G gStar)).Realization
      let _ := pathConnectedSpace_orderComplex_exampleGapPoset G gStar
      let _ : ContinuousConstSMul G (orderComplex (ExampleGapPoset G gStar)).Realization :=
        (orderComplex (ExampleGapPoset G gStar)).continuousConstSMul_realization G
      exact equivariantMap_iteratedJoin_one_of_pathConnected
  | succ k ih =>
      change EquivariantMap G (TopJoin.iteratedJoin (2 * (k + 1) + 1) G)
        (orderComplex (IteratedPosetJoin (ExampleGapPoset G gStar) k ⊕ₗ
          ExampleGapPoset G gStar)).Realization
      let _ := pathConnectedSpace_orderComplex_exampleGapPoset G gStar
      let _ : ContinuousConstSMul G (orderComplex (ExampleGapPoset G gStar)).Realization :=
        (orderComplex (ExampleGapPoset G gStar)).continuousConstSMul_realization G
      let f0 : EquivariantMap G (TopJoin.iteratedJoin 1 G)
          (orderComplex (ExampleGapPoset G gStar)).Realization :=
        equivariantMap_iteratedJoin_one_of_pathConnected
      have hm : (2 * k + 1) + 1 + 1 = 2 * (k + 1) + 1 := by omega
      exact hm ▸ @equivariantMap_iteratedJoin_sumLex G _ _ _
        (IteratedPosetJoin (ExampleGapPoset G gStar) k) (ExampleGapPoset G gStar)
        (instPartialOrderIteratedPosetJoin _ k) _
        (instMulActionIteratedPosetJoin _ k) _
        (@instCovariantLEIteratedPosetJoin G _ _ _ _ k) _ (2 * k + 1) 1 ih f0

/-- Lower bound `topIndex G (TopJoin.iteratedJoin (2 * k + 1) G) ≤ topInd G (Δ(P_G^{*(k+1)}))`
holding for every discrete group `G`. -/
theorem topIndex_iteratedJoin_le_topInd_iteratedPosetJoin_exampleGapPoset (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (gStar : G) (k : ℕ) :
    EquivariantMap.topIndex G (TopJoin.iteratedJoin (2 * k + 1) G) ≤
      topInd G (orderComplex (IteratedPosetJoin (ExampleGapPoset G gStar) k)) := by
  rw [topInd_def]
  exact EquivariantMap.topIndex_le_of_equivariantMap
    (equivariantMapIteratedPosetJoinExampleGap gStar k)

/-- Upper bound `topInd G (Δ(P_G^{*(k+1)})) ≤ 2 * k + 1` when `gStar ≠ 1`. -/
theorem topInd_iteratedPosetJoin_exampleGapPoset_le {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {gStar : G} (hg : gStar ≠ 1) (k : ℕ) :
    topInd G (orderComplex (IteratedPosetJoin (ExampleGapPoset G gStar) k)) ≤
      ((2 * k + 1 : ℕ) : ℕ∞) := by
  refine (topInd_orderComplex_iteratedPosetJoin_le k).trans ?_
  rw [topInd_exampleGapPoset hg]
  norm_cast
  omega

/-- For any discrete group `G` containing a nontrivial element of finite order and every `n ≥ 1`,
there exists a free `G`-poset `Q` with `xind G Q = 3n - 1` and `topInd G (orderComplex Q) = 2n - 1`.
-/
theorem exists_poset_large_gap_of_torsion {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)),
      IsFreeAction G Q ∧ xind G Q = ((3 * n - 1 : ℕ) : ℕ∞) ∧
        topInd G (orderComplex Q) = ((2 * n - 1 : ℕ) : ℕ∞) := by
  obtain ⟨gStar, hg, hfin⟩ := htor
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  refine ⟨IteratedPosetJoin (ExampleGapPoset G gStar) k, inferInstance, inferInstance,
    inferInstance, isFreeAction_iteratedPosetJoin (isFreeAction_exampleGapPoset G gStar) k, ?_, ?_⟩
  · rw [h1]; exact xind_iteratedPosetJoin_exampleGapPoset hg k
  · rw [h2]
    refine le_antisymm (topInd_iteratedPosetJoin_exampleGapPoset_le hg k) ?_
    rw [← EquivariantMap.topIndex_iteratedJoin_of_torsion ⟨gStar, hg, hfin⟩ (2 * k + 1)]
    exact topIndex_iteratedJoin_le_topInd_iteratedPosetJoin_exampleGapPoset G gStar k

/-- For any nontrivial finite discrete group `G` and every `n ≥ 1`, there exists a finite free
`G`-poset `Q` with `xind G Q = 3n - 1` and `topInd G (orderComplex Q) = 2n - 1`. -/
theorem exists_poset_large_gap_of_finite {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] [Nontrivial G] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : Finite Q) (_ : MulAction G Q)
      (_ : CovariantClass G Q (· • ·) (· ≤ ·)),
      IsFreeAction G Q ∧ xind G Q = ((3 * n - 1 : ℕ) : ℕ∞) ∧
        topInd G (orderComplex Q) = ((2 * n - 1 : ℕ) : ℕ∞) := by
  obtain ⟨gStar, hg⟩ := exists_ne (1 : G)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  refine ⟨IteratedPosetJoin (ExampleGapPoset G gStar) k, inferInstance, inferInstance,
    inferInstance, inferInstance,
    isFreeAction_iteratedPosetJoin (isFreeAction_exampleGapPoset G gStar) k, ?_, ?_⟩
  · rw [h1]; exact xind_iteratedPosetJoin_exampleGapPoset hg k
  · rw [h2]
    refine le_antisymm (topInd_iteratedPosetJoin_exampleGapPoset_le hg k) ?_
    rw [← EquivariantMap.topIndex_iteratedJoin_of_finite G (2 * k + 1)]
    exact topIndex_iteratedJoin_le_topInd_iteratedPosetJoin_exampleGapPoset G gStar k

/-! ### Boosting poset-index gaps via join with `CrossTarget` -/

private lemma nonempty_of_connectedSpace_realization {P : Type*} [Preorder P]
    [ConnectedSpace (orderComplex P).Realization] : Nonempty P := by
  let x : (orderComplex P).Realization := Classical.arbitrary _
  obtain ⟨p, _⟩ := ((orderComplex P).isRelLowerSet_faces
    (AbstractSimplicialComplex.support_mem _ x)).1
  exact ⟨p⟩

/-- General discrete-group bounds for joining a connected `G`-poset `P` of cross-index
`n - m + 1` and topological index `1` with `CrossTarget G (m - 2)` when `2 ≤ m < n`. -/
theorem prop_poset_join_gap_bounds {G : Type u} {P : Type v} [Group G] [Nontrivial G]
    [TopologicalSpace G] [DiscreteTopology G] [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] [ConnectedSpace (orderComplex P).Realization]
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hxP : xind G P = ((n - m + 1 : ℕ) : ℕ∞))
    (htP : topInd G (orderComplex P) = 1) :
    xind G (P ⊕ₗ CrossTarget G (m - 2)) = (n : ℕ∞) ∧
      EquivariantMap.topIndex G (TopJoin.iteratedJoin m G) ≤
        topInd G (orderComplex (P ⊕ₗ CrossTarget G (m - 2))) ∧
      topInd G (orderComplex (P ⊕ₗ CrossTarget G (m - 2))) ≤ (m : ℕ∞) := by
  have _ : Nonempty P := nonempty_of_connectedSpace_realization
  have hxQ : xind G (P ⊕ₗ CrossTarget G (m - 2)) = (n : ℕ∞) := by
    rw [xind_sumLex, hxP, xind_crossTarget]
    norm_cast
    omega
  have ht_upper : topInd G (orderComplex (P ⊕ₗ CrossTarget G (m - 2))) ≤ (m : ℕ∞) := by
    refine topInd_orderComplex_sumLex_le.trans ?_
    rw [htP, topInd_orderComplex_crossTarget_eq_topIndex]
    have hle := EquivariantMap.topIndex_iteratedJoin_le G (m - 2)
    have hsum : 1 + EquivariantMap.topIndex G (TopJoin.iteratedJoin (m - 2) G) + 1 ≤
        1 + ((m - 2 : ℕ) : ℕ∞) + 1 := by gcongr
    refine hsum.trans_eq ?_
    norm_cast
    omega
  have _ : PathConnectedSpace (orderComplex P).Realization :=
    pathConnectedSpace_realization_of_connectedSpace (orderComplex P)
  have _ : ContinuousConstSMul G (orderComplex P).Realization :=
    (orderComplex P).continuousConstSMul_realization G
  let fP : EquivariantMap G (TopJoin.iteratedJoin 1 G) (orderComplex P).Realization :=
    equivariantMap_iteratedJoin_one_of_pathConnected
  let fQ : EquivariantMap G (TopJoin.iteratedJoin (m - 2) G)
      (orderComplex (CrossTarget G (m - 2))).Realization :=
    (realizationCrossTargetEquivariantHomeomorph G (m - 2)).symm.toEquivariantMap
  have hlo0 : EquivariantMap.topIndex G (TopJoin.iteratedJoin (1 + (m - 2) + 1) G) ≤
      EquivariantMap.topIndex G (orderComplex (P ⊕ₗ CrossTarget G (m - 2))).Realization :=
    EquivariantMap.topIndex_le_of_equivariantMap (equivariantMap_iteratedJoin_sumLex fP fQ)
  have hm_eq : 1 + (m - 2) + 1 = m := by omega
  rw [hm_eq, ← topInd_def] at hlo0
  exact ⟨hxQ, hlo0, ht_upper⟩

/-- If a discrete group `G` contains a nontrivial element of finite order and `P` is a connected
`G`-poset with `xind G P = n - m + 1` and `topInd G (orderComplex P) = 1` for `2 ≤ m < n`, then
`Q = P ⊕ₗ CrossTarget G (m - 2)` satisfies `xind G Q = n` and `topInd G (orderComplex Q) = m`. -/
theorem prop_poset_join_gap_of_torsion {G : Type u} {P : Type v} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) [PartialOrder P]
    [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    [ConnectedSpace (orderComplex P).Realization] {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hxP : xind G P = ((n - m + 1 : ℕ) : ℕ∞))
    (htP : topInd G (orderComplex P) = 1) :
    xind G (P ⊕ₗ CrossTarget G (m - 2)) = (n : ℕ∞) ∧
      topInd G (orderComplex (P ⊕ₗ CrossTarget G (m - 2))) = (m : ℕ∞) := by
  obtain ⟨g, hg, hfin⟩ := htor
  have _ : Nontrivial G := ⟨⟨g, 1, hg⟩⟩
  obtain ⟨hxQ, hlo, hhi⟩ := prop_poset_join_gap_bounds hm hmn hxP htP
  rw [EquivariantMap.topIndex_iteratedJoin_of_torsion ⟨g, hg, hfin⟩ m] at hlo
  exact ⟨hxQ, le_antisymm hhi hlo⟩

/-- For any nontrivial finite discrete group `G`, if `P` is a connected `G`-poset with
`xind G P = n - m + 1` and `topInd G (orderComplex P) = 1` for `2 ≤ m < n`, then
`Q = P ⊕ₗ CrossTarget G (m - 2)` satisfies `xind G Q = n` and `topInd G (orderComplex Q) = m`. -/
theorem prop_poset_join_gap_of_finite {G : Type u} {P : Type v} [Group G] [Nontrivial G]
    [Finite G] [TopologicalSpace G] [DiscreteTopology G] [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] [ConnectedSpace (orderComplex P).Realization]
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hxP : xind G P = ((n - m + 1 : ℕ) : ℕ∞))
    (htP : topInd G (orderComplex P) = 1) :
    xind G (P ⊕ₗ CrossTarget G (m - 2)) = (n : ℕ∞) ∧
      topInd G (orderComplex (P ⊕ₗ CrossTarget G (m - 2))) = (m : ℕ∞) := by
  obtain ⟨hxQ, hlo, hhi⟩ := prop_poset_join_gap_bounds hm hmn hxP htP
  rw [EquivariantMap.topIndex_iteratedJoin_of_finite G m] at hlo
  exact ⟨hxQ, le_antisymm hhi hlo⟩

/-! ### Explicit `G = Multiplicative ℤ` index collapse and torsion-free counterexamples -/

/-- Explicit continuous `(Multiplicative ℤ)`-equivariant map from `ℝ` (with integer translations)
to `TopJoin.iteratedJoin 1 (Multiplicative ℤ)`. -/
noncomputable def realToJoinInt :
    let _ := TopJoin.intShiftMulActionReal
    EquivariantMap (Multiplicative ℤ) ℝ (TopJoin.iteratedJoin 1 (Multiplicative ℤ)) :=
  TopJoin.realToJoinMultiplicativeInt

/-- Under integer translation on `ℝ`, the topological `(Multiplicative ℤ)`-index of `ℝ` is `1`. -/
theorem topIndex_real_int :
    let _ := TopJoin.intShiftMulActionReal
    EquivariantMap.topIndex (Multiplicative ℤ) ℝ = 1 :=
  TopJoin.topIndex_real_multiplicative_int

/-- Every topological `(Multiplicative ℤ)`-space with finite mapping index has topological index at
most `1`. -/
theorem topIndex_le_one_multiplicative_int_of_ne_top {X : Type u} [TopologicalSpace X]
    [MulAction (Multiplicative ℤ) X]
    (hfin : EquivariantMap.topIndex (Multiplicative ℤ) X ≠ ⊤) :
    EquivariantMap.topIndex (Multiplicative ℤ) X ≤ 1 := by
  lift EquivariantMap.topIndex (Multiplicative ℤ) X to ℕ using hfin with k hk
  cases k with
  | zero => simp
  | succ m =>
      obtain ⟨f⟩ := (EquivariantMap.topIndex_le_natCast_iff (m + 1)).mp hk.symm.le
      exact hk ▸ (EquivariantMap.topIndex_le_of_equivariantMap f).trans_eq
        (TopJoin.topIndex_iteratedJoin_multiplicative_int m)

/-- Every `(Multiplicative ℤ)`-poset `Q` with `xind (Multiplicative ℤ) Q ≠ ⊤` satisfies
`topInd (Multiplicative ℤ) (orderComplex Q) ≤ 1`. -/
theorem topInd_orderComplex_le_one_multiplicative_int_of_xind_ne_top {Q : Type u} [PartialOrder Q]
    [MulAction (Multiplicative ℤ) Q] [CovariantClass (Multiplicative ℤ) Q (· • ·) (· ≤ ·)]
    (hx : xind (Multiplicative ℤ) Q ≠ ⊤) :
    topInd (Multiplicative ℤ) (orderComplex Q) ≤ 1 := by
  have hlt : topInd (Multiplicative ℤ) (orderComplex Q) < ⊤ :=
    (topInd_orderComplex_le_xind (G := Multiplicative ℤ) (P := Q)).trans_lt
      (lt_top_iff_ne_top.mpr hx)
  rw [topInd_def] at hlt ⊢
  exact topIndex_le_one_multiplicative_int_of_ne_top hlt.ne

/-- For every `n ≥ 1`, `CrossTarget (Multiplicative ℤ) n` is a connected free
`(Multiplicative ℤ)`-poset with `xind = n` and `topInd (orderComplex _) = 1`. -/
theorem crossTarget_multiplicative_int_gap {n : ℕ} (hn : 1 ≤ n) :
    ConnectedSpace (orderComplex (CrossTarget (Multiplicative ℤ) n)).Realization ∧
      IsFreeAction (Multiplicative ℤ) (CrossTarget (Multiplicative ℤ) n) ∧
      xind (Multiplicative ℤ) (CrossTarget (Multiplicative ℤ) n) = (n : ℕ∞) ∧
      topInd (Multiplicative ℤ) (orderComplex (CrossTarget (Multiplicative ℤ) n)) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have _ : PathConnectedSpace
      (orderComplex (CrossTarget (Multiplicative ℤ) (k + 1))).Realization :=
    pathConnectedSpace_orderComplex_crossTarget (Multiplicative ℤ) k
  refine ⟨inferInstance, isFreeAction_crossTarget (Multiplicative ℤ) (k + 1),
    xind_crossTarget (Multiplicative ℤ) (k + 1), ?_⟩
  rw [topInd_orderComplex_crossTarget_eq_topIndex]
  exact TopJoin.topIndex_iteratedJoin_multiplicative_int k

/-- Counterexample to the unrestricted nontrivial-group statement of the `(3n - 1, 2n - 1)` gap
claim: for the nontrivial discrete group `Multiplicative ℤ` and every `n ≥ 2`, no
`(Multiplicative ℤ)`-poset `Q` can satisfy both `xind (Multiplicative ℤ) Q = 3n - 1` and
`topInd (Multiplicative ℤ) (orderComplex Q) = 2n - 1`. -/
theorem not_exists_poset_large_gap_multiplicative_int {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (Q : Type u) (_ : PartialOrder Q) (_ : MulAction (Multiplicative ℤ) Q)
        (_ : CovariantClass (Multiplicative ℤ) Q (· • ·) (· ≤ ·)),
        xind (Multiplicative ℤ) Q = ((3 * n - 1 : ℕ) : ℕ∞) ∧
          topInd (Multiplicative ℤ) (orderComplex Q) = ((2 * n - 1 : ℕ) : ℕ∞) := by
  rintro ⟨Q, _, _, _, hx, ht⟩
  have hle1 : topInd (Multiplicative ℤ) (orderComplex Q) ≤ 1 :=
    topInd_orderComplex_le_one_multiplicative_int_of_xind_ne_top
      (hx.trans_lt (ENat.natCast_lt_top _)).ne
  rw [ht] at hle1
  have hle1' : ((2 * n - 1 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := hle1
  have hle_nat : 2 * n - 1 ≤ 1 := Nat.cast_le.mp hle1'
  omega

/-- Free-poset specialization of `not_exists_poset_large_gap_multiplicative_int`: for every `n ≥ 2`,
no free `(Multiplicative ℤ)`-poset `Q` satisfies `xind = 3n - 1` and `topInd (orderComplex Q) =
2n - 1`. -/
theorem not_exists_free_poset_large_gap_multiplicative_int {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (Q : Type u) (_ : PartialOrder Q) (_ : MulAction (Multiplicative ℤ) Q)
        (_ : CovariantClass (Multiplicative ℤ) Q (· • ·) (· ≤ ·)),
        IsFreeAction (Multiplicative ℤ) Q ∧
          xind (Multiplicative ℤ) Q = ((3 * n - 1 : ℕ) : ℕ∞) ∧
          topInd (Multiplicative ℤ) (orderComplex Q) = ((2 * n - 1 : ℕ) : ℕ∞) := by
  rintro ⟨Q, instPO, instMA, instCov, _, hx, ht⟩
  exact not_exists_poset_large_gap_multiplicative_int hn ⟨Q, instPO, instMA, instCov, hx, ht⟩

/-- Non-vacuity witness for `not_exists_poset_large_gap_multiplicative_int`: `Multiplicative ℤ` is
a nontrivial discrete group admitting free posets of cross-index `3n - 1` for every `n ≥ 2`. -/
theorem nonvacuous_not_exists_poset_large_gap_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ DiscreteTopology (Multiplicative ℤ) ∧ (2 ≤ (2 : ℕ)) ∧
      ∃ (Q : Type) (_ : PartialOrder Q) (_ : MulAction (Multiplicative ℤ) Q)
        (_ : CovariantClass (Multiplicative ℤ) Q (· • ·) (· ≤ ·)),
        IsFreeAction (Multiplicative ℤ) Q ∧
          xind (Multiplicative ℤ) Q = ((3 * 2 - 1 : ℕ) : ℕ∞) :=
  ⟨inferInstance, inferInstance, le_rfl, CrossTarget (Multiplicative ℤ) 5, inferInstance,
    inferInstance, inferInstance, isFreeAction_crossTarget (Multiplicative ℤ) 5,
    xind_crossTarget (Multiplicative ℤ) 5⟩

/-- Counterexample to the unrestricted nontrivial-group statement of the poset-join gap-boosting
claim: for `G = Multiplicative ℤ`, every `2 ≤ m < n`, and every connected `(Multiplicative ℤ)`-poset
`P` satisfying `xind (Multiplicative ℤ) P = n - m + 1` and `topInd (Multiplicative ℤ) (orderComplex
P) = 1`, the join `Q = P ⊕ₗ CrossTarget (Multiplicative ℤ) (m - 2)` has
`topInd (Multiplicative ℤ) (orderComplex Q) = 1`, and hence `topInd (Multiplicative ℤ)
(orderComplex Q) ≠ m`. -/
theorem disproof_prop_poset_join_gap_multiplicative_int {P : Type u} [PartialOrder P]
    [MulAction (Multiplicative ℤ) P] [CovariantClass (Multiplicative ℤ) P (· • ·) (· ≤ ·)]
    [ConnectedSpace (orderComplex P).Realization] {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hxP : xind (Multiplicative ℤ) P = ((n - m + 1 : ℕ) : ℕ∞))
    (htP : topInd (Multiplicative ℤ) (orderComplex P) = 1) :
    topInd (Multiplicative ℤ) (orderComplex (P ⊕ₗ CrossTarget (Multiplicative ℤ) (m - 2))) = 1 ∧
      topInd (Multiplicative ℤ) (orderComplex (P ⊕ₗ CrossTarget (Multiplicative ℤ) (m - 2))) ≠
        (m : ℕ∞) := by
  obtain ⟨hxQ, hlo, -⟩ := prop_poset_join_gap_bounds hm hmn hxP htP
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [TopJoin.topIndex_iteratedJoin_multiplicative_int k] at hlo
  have hhi : topInd (Multiplicative ℤ)
      (orderComplex (P ⊕ₗ CrossTarget (Multiplicative ℤ) (k + 1 - 2))) ≤ 1 :=
    topInd_orderComplex_le_one_multiplicative_int_of_xind_ne_top
      (hxQ.trans_lt (ENat.natCast_lt_top _)).ne
  have heq : topInd (Multiplicative ℤ)
      (orderComplex (P ⊕ₗ CrossTarget (Multiplicative ℤ) (k + 1 - 2))) = 1 :=
    le_antisymm hhi hlo
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have hm1 : 1 = k + 1 := Nat.cast_inj.mp (by simpa using hcontra)
  omega

/-- Non-vacuity witness for `disproof_prop_poset_join_gap_multiplicative_int` on `2 ≤ m < n`:
`P = CrossTarget (Multiplicative ℤ) (n - m + 1)` satisfies all standing and local hypotheses while
its join `P ⊕ₗ CrossTarget (Multiplicative ℤ) (m - 2)` has topological index `1 ≠ m`. -/
theorem nonvacuous_disproof_prop_poset_join_gap_multiplicative_int {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m < n) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : MulAction (Multiplicative ℤ) P)
      (_ : CovariantClass (Multiplicative ℤ) P (· • ·) (· ≤ ·))
      (_ : ConnectedSpace (orderComplex P).Realization),
      IsFreeAction (Multiplicative ℤ) P ∧
        xind (Multiplicative ℤ) P = ((n - m + 1 : ℕ) : ℕ∞) ∧
        topInd (Multiplicative ℤ) (orderComplex P) = 1 ∧
        xind (Multiplicative ℤ) (P ⊕ₗ CrossTarget (Multiplicative ℤ) (m - 2)) = (n : ℕ∞) ∧
        topInd (Multiplicative ℤ)
          (orderComplex (P ⊕ₗ CrossTarget (Multiplicative ℤ) (m - 2))) ≠ (m : ℕ∞) := by
  obtain ⟨hconn, hfree, hxP, htP⟩ :=
    crossTarget_multiplicative_int_gap (n := n - m + 1) (by omega)
  let _ := hconn
  obtain ⟨hxQ, -, -⟩ := prop_poset_join_gap_bounds hm hmn hxP htP
  obtain ⟨_, hne⟩ := disproof_prop_poset_join_gap_multiplicative_int hm hmn hxP htP
  exact ⟨CrossTarget (Multiplicative ℤ) (n - m + 1), inferInstance, inferInstance, inferInstance,
    hconn, hfree, hxP, htP, hxQ, hne⟩

end Papers.arxiv_2605_12909
