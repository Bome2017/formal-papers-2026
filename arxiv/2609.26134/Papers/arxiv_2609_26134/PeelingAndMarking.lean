module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.PrescribedForests
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Peeling Recurrences, Component Marking, and Termwise Adjacent Comparison

This module establishes the component-peeling recurrences, normalised kernel identities,
component-marking formulas, and termwise adjacent-orbit bound for the uniform random forest of
the complete simple graph $K_n$ on `Fin n`, proved under standard Lean axioms:

* Component-peeling recurrences for $A(n)$ (`forestCount_recurrence`), $N_e(n)$
  (`edgeForestCount_recurrence`), $N_{\mathrm{adj}}(n)$ (`adjForestCount_recurrence`), and
  $N_{\mathrm{dis}}(n)$ (`disForestCount_recurrence`), obtained by classifying forests via the
  connected component containing vertex $0$ and splitting into a spanning tree on that block and
  a forest on its complement.
* Vertex-transitivity of degree-square sums over spanning trees and forests, the peeling formula
  for $\sum_F D(F)$ (`sumDegSq_recurrence`, `sumDegSq_recurrence_formula`), and the exact
  $\varphi_k$-weighted reformulation of $\mathbf{E}[D_n] \ge 5n - \tfrac{29}{2}$
  (`sumDegSq_sub_linear_eq_sum_phi`, `meanDegSq_ge_iff_sum_degSqPhi_nonneg`).
* Normalised forest recursion $a_n = 1 + \sum_{m=1}^{n-1} q_m(n) a_m$
  (`normForestCount_recurrence`) and finite-product representations of the kernel ratios
  $R_m(n) = q_m(n) / w_m$ and $\rho_m(n) = R_m(n) / (1 - m / n)$ (`kernelRatio_eq_prod_zpow`,
  `shiftedKernelRatio_eq_prod_zpow`, `kernelRatio_eq_prod`, `shiftedKernelRatio_eq_prod`).
* Component-marking recurrences (`sumComp_recurrence`, `sumCompFalling_recurrence`,
  `sumComp_eq_forestCount_add_sum`) and expectation identities for $\tau_j(n)$ and $\sigma_k(n)$
  (`markTau_sum_eq_meanComp`, `forestExpect_compFalling_eq_sum_markTau`,
  `meanComp_eq_one_add_sum_markSigma`, `markSigma_eq_peelKernel_mul`,
  `markSigma_eq_limitKernel_mul`, `markTau_eq_shiftedKernelRatio_mul`).
* Termwise comparison $2(n - 2) N_{\mathrm{adj}}(n) < 3 N_e(n)$ for all $n \ge 3$
  (`two_mul_sub_two_mul_adjForestCount_lt`).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Internal component-peeling equivalence on `SimpleGraph (Fin n)` -/

/-- Predicate stating that `S` is the vertex support of a connected component of `F`. -/
private def HasComponentSupp {n : ℕ} (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ C : F.ConnectedComponent, C.supp = (S : Set (Fin n))

private noncomputable def compFinset {n : ℕ} {F : SimpleGraph (Fin n)}
    (C : F.ConnectedComponent) : Finset (Fin n) := by
  classical exact Finset.univ.filter (· ∈ C.supp)

private theorem mem_compFinset_iff {n : ℕ} {F : SimpleGraph (Fin n)}
    {C : F.ConnectedComponent} {v : Fin n} :
    v ∈ compFinset C ↔ F.connectedComponentMk v = C := by
  unfold compFinset; classical simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

private theorem coe_compFinset {n : ℕ} {F : SimpleGraph (Fin n)} (C : F.ConnectedComponent) :
    (compFinset C : Set (Fin n)) = C.supp := by
  ext v; simp [mem_compFinset_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]

private theorem hasComponentSupp_compFinset {n : ℕ} {F : SimpleGraph (Fin n)}
    (C : F.ConnectedComponent) : HasComponentSupp F (compFinset C) :=
  ⟨C, (coe_compFinset C).symm⟩

private theorem HasComponentSupp.nonempty {n : ℕ} {F : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : HasComponentSupp F S) : S.Nonempty := by
  rcases h with ⟨C, hC⟩
  obtain ⟨v, rfl⟩ := C.exists_rep
  have hv : v ∈ (S : Set (Fin n)) :=
    hC ▸ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  exact ⟨v, Finset.mem_coe.mp hv⟩

private theorem HasComponentSupp.no_cross_adj {n : ℕ} {F : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (h : HasComponentSupp F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S) :
    ¬ F.Adj u v := by
  rcases h with ⟨C, hC⟩
  intro hadj
  have huC : F.connectedComponentMk u = C := by
    rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, hC]; exact hu
  have hvC : v ∈ (S : Set (Fin n)) := by
    rw [← hC, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans huC
  exact hv (Finset.mem_coe.mp hvC)

private theorem HasComponentSupp.mem_iff_of_adj {n : ℕ} {F : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (h : HasComponentSupp F S) {u v : Fin n} (hadj : F.Adj u v) :
    u ∈ S ↔ v ∈ S :=
  ⟨fun hu ↦ by by_contra hv; exact h.no_cross_adj hu hv hadj,
   fun hv ↦ by by_contra hu; exact h.no_cross_adj hv hu hadj.symm⟩

private noncomputable def compOfVertex {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  compFinset (F.connectedComponentMk v)

private theorem mem_compOfVertex_self {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ compOfVertex F v :=
  mem_compFinset_iff.mpr rfl

private theorem compOfVertex_eq_iff {n : ℕ} {F : SimpleGraph (Fin n)} {v : Fin n}
    {S : Finset (Fin n)} :
    compOfVertex F v = S ↔ HasComponentSupp F S ∧ v ∈ S := by
  refine ⟨fun h ↦ ⟨h ▸ hasComponentSupp_compFinset _, h ▸ mem_compOfVertex_self F v⟩, ?_⟩
  rintro ⟨⟨C, hC⟩, hv⟩
  have hvC : F.connectedComponentMk v = C := by
    rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, hC]; exact hv
  rw [compOfVertex, hvC, ← Finset.coe_inj, coe_compFinset, hC]

private def isoS {n : ℕ} (S : Finset (Fin n)) : Fin S.card ≃o S :=
  S.orderIsoOfFin rfl

private def isoSc {n : ℕ} (S : Finset (Fin n)) : Fin (n - S.card) ≃o (Sᶜ : Finset (Fin n)) :=
  Sᶜ.orderIsoOfFin (by simp [Finset.card_compl])

private def projGraphS {n : ℕ} (S : Finset (Fin n)) (F : SimpleGraph (Fin n)) :
    SimpleGraph (Fin S.card) where
  Adj i j := F.Adj (isoS S i).1 (isoS S j).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h⟩

private def projGraphSc {n : ℕ} (S : Finset (Fin n)) (F : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (n - S.card)) where
  Adj i j := F.Adj (isoSc S i).1 (isoSc S j).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h⟩

private def projIsoInduceS {n : ℕ} (S : Finset (Fin n)) (F : SimpleGraph (Fin n)) :
    projGraphS S F ≃g F.induce (S : Set (Fin n)) where
  toEquiv := (isoS S).toEquiv
  map_rel_iff' := Iff.rfl

private def projIsoInduceSc {n : ℕ} (S : Finset (Fin n)) (F : SimpleGraph (Fin n)) :
    projGraphSc S F ≃g F.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n)) where
  toEquiv := (isoSc S).toEquiv
  map_rel_iff' := Iff.rfl

private def glueGraphs {n : ℕ} (S : Finset (Fin n)) (T : SimpleGraph (Fin S.card))
    (H : SimpleGraph (Fin (n - S.card))) : SimpleGraph (Fin n) where
  Adj u v :=
    if hu : u ∈ S then
      if hv : v ∈ S then T.Adj ((isoS S).symm ⟨u, hu⟩) ((isoS S).symm ⟨v, hv⟩) else False
    else
      if hv : v ∈ S then False
      else H.Adj ((isoSc S).symm ⟨u, Finset.mem_compl.mpr hu⟩)
        ((isoSc S).symm ⟨v, Finset.mem_compl.mpr hv⟩)
  symm := ⟨fun u v h ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u ∈ S <;> simp_all⟩

private theorem projGraphS_glueGraphs {n : ℕ} (S : Finset (Fin n))
    (T : SimpleGraph (Fin S.card)) (H : SimpleGraph (Fin (n - S.card))) :
    projGraphS S (glueGraphs S T H) = T := by
  ext i j; simp [projGraphS, glueGraphs]

private theorem projGraphSc_glueGraphs {n : ℕ} (S : Finset (Fin n))
    (T : SimpleGraph (Fin S.card)) (H : SimpleGraph (Fin (n - S.card))) :
    projGraphSc S (glueGraphs S T H) = H := by
  ext i j
  have hi : (isoSc S i).1 ∉ S := Finset.mem_compl.mp (isoSc S i).2
  have hj : (isoSc S j).1 ∉ S := Finset.mem_compl.mp (isoSc S j).2
  simp [projGraphSc, glueGraphs, hi, hj]

private theorem glueGraphs_no_cross {n : ℕ} (S : Finset (Fin n))
    (T : SimpleGraph (Fin S.card)) (H : SimpleGraph (Fin (n - S.card)))
    {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S) :
    ¬ (glueGraphs S T H).Adj u v := by
  simp [glueGraphs, hu, hv]

private theorem glueGraphs_proj {n : ℕ} {S : Finset (Fin n)} {F : SimpleGraph (Fin n)}
    (hcross : ∀ u ∈ S, ∀ v ∉ S, ¬ F.Adj u v) :
    glueGraphs S (projGraphS S F) (projGraphSc S F) = F := by
  ext u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp [glueGraphs, projGraphS, hu, hv]
  · simp [glueGraphs, hu, hv, hcross u hu v hv]
  · have hvu : ¬ F.Adj u v := fun h ↦ hcross v hv u hu h.symm
    simp [glueGraphs, hu, hv, hvu]
  · simp [glueGraphs, projGraphSc, hu, hv]

private theorem walk_support_subset_of_no_cross {n : ℕ} {A : Set (Fin n)}
    {F : SimpleGraph (Fin n)} (hA : ∀ x ∈ A, ∀ y ∉ A, ¬ F.Adj x y) {u v : Fin n}
    (w : F.Walk u v) (hu : u ∈ A) : ∀ x ∈ w.support, x ∈ A := by
  induction w with
  | nil => simp [hu]
  | @cons a b _ hadj _ ih =>
    have hb : b ∈ A := by by_contra hb; exact hA a hu b hb hadj
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · exact ih hb x hx'

private theorem isAcyclic_induce_of_isAcyclic {n : ℕ} {A : Set (Fin n)}
    {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) : (F.induce A).IsAcyclic :=
  fun _ _ hc ↦ hF _ (hc.map (f := (SimpleGraph.Embedding.induce A).toHom) Subtype.val_injective)

private theorem isAcyclic_iff_proj {n : ℕ} {S : Finset (Fin n)} {F : SimpleGraph (Fin n)}
    (hcross : ∀ x ∈ S, ∀ y ∉ S, ¬ F.Adj x y) :
    F.IsAcyclic ↔ (projGraphS S F).IsAcyclic ∧ (projGraphSc S F).IsAcyclic := by
  rw [(projIsoInduceS S F).isAcyclic_iff, (projIsoInduceSc S F).isAcyclic_iff]
  refine ⟨fun hF ↦ ⟨isAcyclic_induce_of_isAcyclic hF, isAcyclic_induce_of_isAcyclic hF⟩,
    fun ⟨hS_ac, hSc_ac⟩ u c hc ↦ ?_⟩
  by_cases hu : u ∈ S
  · have hA : ∀ x ∈ (S : Set (Fin n)), ∀ y ∉ (S : Set (Fin n)), ¬ F.Adj x y :=
      fun x hx y hy ↦ hcross x hx y hy
    have hsupp := walk_support_subset_of_no_cross hA c hu
    let c' := c.induce (S : Set (Fin n)) hsupp
    have hc' : c'.IsCycle := by
      rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce (S : Set (Fin n))).toHom) Subtype.val_injective,
        SimpleGraph.Walk.map_induce]
      exact hc
    exact hS_ac _ hc'
  · have hAc : ∀ x ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n)),
        ∀ y ∉ ((Sᶜ : Finset (Fin n)) : Set (Fin n)), ¬ F.Adj x y := by
      intro x hx y hy hadj
      have hx' : x ∉ S := Finset.mem_compl.mp (Finset.mem_coe.mp hx)
      have hy' : y ∈ S := by
        by_contra hyS
        exact hy (Finset.mem_coe.mpr (Finset.mem_compl.mpr hyS))
      exact hcross y hy' x hx' hadj.symm
    have hu' : u ∈ ((Sᶜ : Finset (Fin n)) : Set (Fin n)) :=
      Finset.mem_coe.mpr (Finset.mem_compl.mpr hu)
    have hsupp := walk_support_subset_of_no_cross hAc c hu'
    let c' := c.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n)) hsupp
    have hc' : c'.IsCycle := by
      rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce ((Sᶜ : Finset (Fin n)) : Set (Fin n))).toHom)
        Subtype.val_injective, SimpleGraph.Walk.map_induce]
      exact hc
    exact hSc_ac _ hc'

private theorem hasComponentSupp_iff_connected_and_no_cross {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) {F : SimpleGraph (Fin n)} :
    HasComponentSupp F S ↔
      (projGraphS S F).Connected ∧ ∀ u ∈ S, ∀ v ∉ S, ¬ F.Adj u v := by
  rw [(projIsoInduceS S F).connected_iff]
  refine ⟨fun h ↦ ⟨?_, fun u hu v hv ↦ h.no_cross_adj hu hv⟩, fun ⟨hconn, hcross⟩ ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hS
    have : Nonempty (S : Set (Fin n)) := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    rcases h with ⟨C, hC⟩
    have huC : F.connectedComponentMk u = C := by
      rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, hC]; exact hu
    have hvC : F.connectedComponentMk v = C := by
      rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, hC]; exact hv
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)
    have hA : ∀ x ∈ (S : Set (Fin n)), ∀ y ∉ (S : Set (Fin n)), ¬ F.Adj x y :=
      fun x hx y hy ↦ HasComponentSupp.no_cross_adj ⟨C, hC⟩ hx hy
    exact (w.induce (S : Set (Fin n)) (walk_support_subset_of_no_cross hA w hu)).reachable
  · obtain ⟨u₀, hu₀⟩ := hS
    refine ⟨F.connectedComponentMk u₀, ?_⟩
    ext v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      Finset.mem_coe]
    refine ⟨fun ⟨w⟩ ↦ ?_, fun hv ↦ ?_⟩
    · have hA : ∀ x ∈ (S : Set (Fin n)), ∀ y ∉ (S : Set (Fin n)), ¬ F.Adj x y :=
        fun x hx y hy ↦ hcross x hx y hy
      exact walk_support_subset_of_no_cross hA w.reverse hu₀ v w.reverse.end_mem_support
    · obtain ⟨w'⟩ := hconn ⟨v, hv⟩ ⟨u₀, hu₀⟩
      exact (w'.map (SimpleGraph.Embedding.induce (S : Set (Fin n))).toHom).reachable

/-- Component-peeling bijection for any nonempty vertex subset `S ⊆ Fin n`: forests of $K_n$
having `S` as a connected component biject with pairs `(T, H)` consisting of a spanning tree `T`
on `Fin S.card` and a forest `H` on `Fin (n - S.card)`. -/
private noncomputable def forestSplitEquiv {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    {F : SimpleGraph (Fin n) // F ∈ completeForestFinset n ∧ HasComponentSupp F S} ≃
      {T : SimpleGraph (Fin S.card) // T ∈ completeTreeFinset S.card} ×
        {H : SimpleGraph (Fin (n - S.card)) // H ∈ completeForestFinset (n - S.card)} where
  toFun F :=
    let hF_acyc := mem_completeForestFinset_iff.mp F.2.1
    let hcomp := (hasComponentSupp_iff_connected_and_no_cross hS).mp F.2.2
    let hproj_acyc := (isAcyclic_iff_proj hcomp.2).mp hF_acyc
    (⟨projGraphS S F.1, mem_completeTreeFinset_iff.mpr ⟨hcomp.1, hproj_acyc.1⟩⟩,
     ⟨projGraphSc S F.1, mem_completeForestFinset_iff.mpr hproj_acyc.2⟩)
  invFun p :=
    let G := glueGraphs S p.1.1 p.2.1
    let hT := mem_completeTreeFinset_iff.mp p.1.2
    let hH := mem_completeForestFinset_iff.mp p.2.2
    let hcross : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v :=
      fun _ hu _ hv ↦ glueGraphs_no_cross S p.1.1 p.2.1 hu hv
    have hS_eq : projGraphS S G = p.1.1 := projGraphS_glueGraphs S p.1.1 p.2.1
    have hSc_eq : projGraphSc S G = p.2.1 := projGraphSc_glueGraphs S p.1.1 p.2.1
    ⟨G, mem_completeForestFinset_iff.mpr
        ((isAcyclic_iff_proj hcross).mpr ⟨hS_eq ▸ hT.isAcyclic, hSc_eq ▸ hH⟩),
      (hasComponentSupp_iff_connected_and_no_cross hS).mpr ⟨hS_eq ▸ hT.connected, hcross⟩⟩
  left_inv := fun ⟨_, _, hC⟩ ↦
    Subtype.ext (glueGraphs_proj fun _ hu _ hv ↦ hC.no_cross_adj hu hv)
  right_inv := fun ⟨⟨T, _⟩, ⟨H, _⟩⟩ ↦
    Prod.ext (Subtype.ext (projGraphS_glueGraphs S T H))
      (Subtype.ext (projGraphSc_glueGraphs S T H))

private theorem sum_forests_with_compSupp {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (gT : SimpleGraph (Fin S.card) → ℕ) (gH : SimpleGraph (Fin (n - S.card)) → ℕ)
    [DecidablePred fun F : SimpleGraph (Fin n) ↦ HasComponentSupp F S] :
    (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
      gT (projGraphS S F) * gH (projGraphSc S F)) =
      (∑ T ∈ completeTreeFinset S.card, gT T) *
        (∑ H ∈ completeForestFinset (n - S.card), gH H) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let eqv := forestSplitEquiv S hS
  refine Finset.sum_bij (fun F hF ↦
      let h := Finset.mem_filter.mp hF
      ((eqv ⟨F, h.1, h.2⟩).1.1, (eqv ⟨F, h.1, h.2⟩).2.1))
    (fun F hF ↦ ?_) (fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · let h := Finset.mem_filter.mp hF
    exact Finset.mem_product.mpr ⟨(eqv ⟨F, h.1, h.2⟩).1.2, (eqv ⟨F, h.1, h.2⟩).2.2⟩
  · let h₁ := Finset.mem_filter.mp hF₁
    let h₂ := Finset.mem_filter.mp hF₂
    have hp : eqv ⟨F₁, h₁.1, h₁.2⟩ = eqv ⟨F₂, h₂.1, h₂.2⟩ :=
      Prod.ext (Subtype.ext (congrArg Prod.fst hEq)) (Subtype.ext (congrArg Prod.snd hEq))
    exact congrArg Subtype.val (eqv.injective hp)
  · obtain ⟨hT, hH⟩ := Finset.mem_product.mp hq
    let Fsub := eqv.symm (⟨q.1, hT⟩, ⟨q.2, hH⟩)
    have happ := eqv.apply_symm_apply (⟨q.1, hT⟩, ⟨q.2, hH⟩)
    exact ⟨Fsub.1, Finset.mem_filter.mpr ⟨Fsub.2.1, Fsub.2.2⟩,
      Prod.ext (congrArg (fun p ↦ p.1.1) happ) (congrArg (fun p ↦ p.2.1) happ)⟩

private theorem edgeCount_eq_proj_add {n : ℕ} {S : Finset (Fin n)} {F : SimpleGraph (Fin n)}
    (hcross : ∀ u ∈ S, ∀ v ∉ S, ¬ F.Adj u v) :
    edgeCount F = edgeCount (projGraphS S F) + edgeCount (projGraphSc S F) := by
  classical
  rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset,
    ← Finset.card_filter_add_card_filter_not (fun e : Sym2 (Fin n) ↦ ∀ x ∈ e, x ∈ S)]
  congr 1
  · refine (Finset.card_bij (fun e _ ↦ Sym2.map (fun i ↦ (isoS S i).1) e)
      (fun e he ↦ ?_) (fun e₁ _ e₂ _ hEq ↦ ?_) (fun e he ↦ ?_)).symm
    · rcases e with ⟨i, j⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact (isoS S i).2; exact (isoS S j).2]
    · exact Sym2.map.injective (fun _ _ h ↦ (isoS S).injective (Subtype.ext h)) hEq
    · rcases e with ⟨u, v⟩
      obtain ⟨heF, heS⟩ := Finset.mem_filter.mp he
      have hadj : F.Adj u v := SimpleGraph.mem_edgeFinset.mp heF
      have hu : u ∈ S := heS u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := heS v (Sym2.mem_mk_right u v)
      refine ⟨s((isoS S).symm ⟨u, hu⟩, (isoS S).symm ⟨v, hv⟩),
        SimpleGraph.mem_edgeFinset.mpr (by simpa [projGraphS] using hadj), by simp⟩
  · refine (Finset.card_bij (fun e _ ↦ Sym2.map (fun i ↦ (isoSc S i).1) e)
      (fun e he ↦ ?_) (fun e₁ _ e₂ _ hEq ↦ ?_) (fun e he ↦ ?_)).symm
    · rcases e with ⟨i, j⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, fun hall ↦ ?_⟩
      exact Finset.mem_compl.mp (isoSc S i).2 (hall (isoSc S i).1 (Sym2.mem_mk_left _ _))
    · exact Sym2.map.injective (fun _ _ h ↦ (isoSc S).injective (Subtype.ext h)) hEq
    · rcases e with ⟨u, v⟩
      obtain ⟨heF, hnS⟩ := Finset.mem_filter.mp he
      have hadj : F.Adj u v := SimpleGraph.mem_edgeFinset.mp heF
      have hu : u ∉ S := fun hu ↦ hnS fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with hxu | hxv
        · exact hxu ▸ hu
        · by_contra hv; exact hcross u hu v (hxv ▸ hv) hadj
      have hv : v ∉ S := fun hv ↦ hu (by by_contra hu'; exact hcross v hv u hu' hadj.symm)
      refine ⟨s((isoSc S).symm ⟨u, Finset.mem_compl.mpr hu⟩,
          (isoSc S).symm ⟨v, Finset.mem_compl.mpr hv⟩),
        SimpleGraph.mem_edgeFinset.mpr (by simpa [projGraphSc] using hadj), by simp⟩

private theorem compCount_eq_one_add_projSc {n : ℕ} {S : Finset (Fin n)}
    {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) (hC : HasComponentSupp F S) :
    compCount F = 1 + compCount (projGraphSc S F) := by
  classical
  have hS : S.Nonempty := hC.nonempty
  obtain ⟨hconn, hcross⟩ := (hasComponentSupp_iff_connected_and_no_cross hS).mp hC
  obtain ⟨hTS_ac, hTSc_ac⟩ := (isAcyclic_iff_proj hcross).mp hF
  have hTree : (projGraphS S F).IsTree := ⟨hconn, hTS_ac⟩
  have hT_edge : edgeCount (projGraphS S F) + 1 = S.card := by
    rw [edgeCount_eq_card_edgeFinset]; simpa using hTree.card_edgeFinset
  have hH_edge := edgeCount_add_compCount hTSc_ac
  have hF_edge := edgeCount_add_compCount hF
  have hsum := edgeCount_eq_proj_add hcross
  have hcard_le : S.card ≤ n := by simpa using S.card_le_univ
  omega

private theorem natCard_neighborSet_eq_projGraphS {n : ℕ} {S : Finset (Fin n)}
    {F : SimpleGraph (Fin n)} (hcross : ∀ x ∈ S, ∀ y ∉ S, ¬ F.Adj x y)
    {u : Fin n} (hu : u ∈ S) :
    Nat.card (F.neighborSet u) =
      Nat.card ((projGraphS S F).neighborSet ((isoS S).symm ⟨u, hu⟩)) := by
  refine Nat.card_congr
    { toFun := fun v ↦
        have hadj : F.Adj u v.1 := v.2
        have hvS : v.1 ∈ S := by by_contra hv; exact hcross u hu v.1 hv hadj
        ⟨(isoS S).symm ⟨v.1, hvS⟩,
          show (projGraphS S F).Adj _ _ by simpa [projGraphS] using hadj⟩
      invFun := fun j ↦
        have hadj : (projGraphS S F).Adj ((isoS S).symm ⟨u, hu⟩) j.1 := j.2
        ⟨(isoS S j.1).1, show F.Adj _ _ by simpa [projGraphS] using hadj⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }

private theorem mem_edgeSet_projGraphS_iff {n : ℕ} {S : Finset (Fin n)}
    {F : SimpleGraph (Fin n)} {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    s(u, v) ∈ F.edgeSet ↔
      s((isoS S).symm ⟨u, hu⟩, (isoS S).symm ⟨v, hv⟩) ∈ (projGraphS S F).edgeSet := by
  simp [projGraphS]

private theorem mem_edgeSet_projGraphSc_iff {n : ℕ} {S : Finset (Fin n)}
    {F : SimpleGraph (Fin n)} {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S) :
    s(u, v) ∈ F.edgeSet ↔
      s((isoSc S).symm ⟨u, Finset.mem_compl.mpr hu⟩,
        (isoSc S).symm ⟨v, Finset.mem_compl.mpr hv⟩) ∈ (projGraphSc S F).edgeSet := by
  simp [projGraphSc]

private theorem card_powersetCard_superset_disjoint {n : ℕ} (k : ℕ)
    (Rin Rout : Finset (Fin n)) (hdis : Disjoint Rin Rout) (hk : Rin.card ≤ k) :
    ((Finset.univ.powersetCard k).filter fun S : Finset (Fin n) ↦
      Rin ⊆ S ∧ Disjoint S Rout).card =
      (n - (Rin.card + Rout.card)).choose (k - Rin.card) := by
  let U : Finset (Fin n) := (Rin ∪ Rout)ᶜ
  have hU_card : U.card = n - (Rin.card + Rout.card) := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdis]
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ S \ Rin) (fun S hS ↦ ?_)
    (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hSk, hsub, hSRout⟩ := Finset.mem_filter.mp hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨hxS, hxRin⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_compl.mpr (Finset.mem_union.not.mpr
        (not_or.mpr ⟨hxRin, Finset.disjoint_left.mp hSRout hxS⟩))
    · have hsd := Finset.card_sdiff_add_card_eq_card hsub; omega
  · obtain ⟨_, hsub₁, _⟩ := Finset.mem_filter.mp hS₁
    obtain ⟨_, hsub₂, _⟩ := Finset.mem_filter.mp hS₂
    rw [← Finset.sdiff_union_of_subset hsub₁, hEq, Finset.sdiff_union_of_subset hsub₂]
  · obtain ⟨hTU, hTc⟩ := Finset.mem_powersetCard.mp hT
    have hdis_RinT : Disjoint Rin T := Finset.disjoint_left.mpr fun x hxR hxT ↦
      Finset.mem_compl.mp (hTU hxT) (Finset.mem_union_left _ hxR)
    have hdis_TRout : Disjoint T Rout := Finset.disjoint_left.mpr fun x hxT hxO ↦
      Finset.mem_compl.mp (hTU hxT) (Finset.mem_union_right _ hxO)
    refine ⟨Rin ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left,
      Finset.disjoint_union_left.mpr ⟨hdis, hdis_TRout⟩⟩,
      Finset.union_sdiff_cancel_left hdis_RinT⟩
    rw [Finset.card_union_of_disjoint hdis_RinT, hTc]; omega

/-- Master peeling summation lemma classifying forests `F` by `S = compOfVertex F v₀`
when the weight `W F` is supported on `{F | Rin ⊆ S ∧ Disjoint S Rout}`. -/
private theorem peel_compOfVertex_sum {n : ℕ} {v₀ : Fin n}
    [DecidableRel (@HasComponentSupp n)]
    (Rin Rout : Finset (Fin n)) (hv₀ : v₀ ∈ Rin) (hdis : Disjoint Rin Rout)
    (W : SimpleGraph (Fin n) → ℕ) (cT cH : ℕ → ℕ)
    (hsupp : ∀ F ∈ completeForestFinset n, W F ≠ 0 →
      Rin ⊆ compOfVertex F v₀ ∧ Disjoint (compOfVertex F v₀) Rout)
    (hfib : ∀ (S : Finset (Fin n)), Rin ⊆ S → Disjoint S Rout →
      (∑ F ∈ completeForestFinset n,
        if HasComponentSupp F S then W F else 0) = cT S.card * cH (n - S.card)) :
    ∑ F ∈ completeForestFinset n, W F =
      ∑ k ∈ Finset.Icc Rin.card (n - Rout.card),
        (n - (Rin.card + Rout.card)).choose (k - Rin.card) * cT k * cH (n - k) := by
  let Dom := (completeForestFinset n).filter
    fun F ↦ Rin ⊆ compOfVertex F v₀ ∧ Disjoint (compOfVertex F v₀) Rout
  have hsum_dom : (∑ F ∈ completeForestFinset n, W F) = ∑ F ∈ Dom, W F := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    by_cases hW : W F = 0
    · simp [hW]
    · simp [hsupp F hF hW]
  have hmaps_k : ∀ F ∈ Dom, (compOfVertex F v₀).card ∈ Finset.Icc Rin.card (n - Rout.card) :=
    fun F hF ↦ by
      obtain ⟨_, hsub, hdisF⟩ := Finset.mem_filter.mp hF
      have hle1 : Rin.card ≤ (compOfVertex F v₀).card := Finset.card_le_card hsub
      have hunion : (compOfVertex F v₀ ∪ Rout).card ≤ n := by
        simpa using (compOfVertex F v₀ ∪ Rout).card_le_univ
      rw [Finset.card_union_of_disjoint hdisF] at hunion
      exact Finset.mem_Icc.mpr ⟨hle1, by omega⟩
  rw [hsum_dom, ← Finset.sum_fiberwise_of_maps_to hmaps_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk_lo, _⟩ := Finset.mem_Icc.mp hk
  let Pk := (Finset.univ.powersetCard k).filter
    fun S : Finset (Fin n) ↦ Rin ⊆ S ∧ Disjoint S Rout
  have hmaps_S : ∀ F ∈ Dom.filter (fun F ↦ (compOfVertex F v₀).card = k),
      compOfVertex F v₀ ∈ Pk := fun F hF ↦ by
    obtain ⟨hFD, hcard⟩ := Finset.mem_filter.mp hF
    obtain ⟨_, hsub, hdisF⟩ := Finset.mem_filter.mp hFD
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hsub, hdisF⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_S]
  have hS_eval : ∀ S ∈ Pk,
      (∑ F ∈ (Dom.filter (fun F ↦ (compOfVertex F v₀).card = k)).filter
        (fun F ↦ compOfVertex F v₀ = S), W F) = cT k * cH (n - k) := fun S hS ↦ by
    obtain ⟨hSk, hsubS, hdisS⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
    have hv₀S : v₀ ∈ S := hsubS hv₀
    have hfilt_eq :
        ((Dom.filter (fun F ↦ (compOfVertex F v₀).card = k)).filter
          fun F ↦ compOfVertex F v₀ = S) =
        (completeForestFinset n).filter fun F ↦ HasComponentSupp F S := by
      ext F; simp only [Dom, Finset.mem_filter, compOfVertex_eq_iff]
      exact ⟨fun ⟨⟨⟨hF, _⟩, _⟩, hCS, _⟩ ↦ ⟨hF, hCS⟩,
        fun ⟨hF, hCS⟩ ↦
          have hceq := compOfVertex_eq_iff.mpr ⟨hCS, hv₀S⟩
          ⟨⟨⟨hF, hceq.symm ▸ hsubS, hceq.symm ▸ hdisS⟩, hceq.symm ▸ hScard⟩, hCS, hv₀S⟩⟩
    rw [hfilt_eq, Finset.sum_filter, hfib S hsubS hdisS, hScard]
  rw [Finset.sum_congr rfl hS_eval, Finset.sum_const, smul_eq_mul,
    card_powersetCard_superset_disjoint k Rin Rout hdis hk_lo, mul_assoc]

/-! ### Component-peeling recurrences for $A(n)$, $N_e(n)$, $N_{\mathrm{adj}}(n)$,
$N_{\mathrm{dis}}(n)$ -/

/-- Peeling recurrence for the total forest count $A(n)$ (`forestCount n`) for $n \ge 1$,
obtained by classifying forests by the size $k$ of the connected component of vertex $0$. -/
theorem forestCount_recurrence {n : ℕ} (hn : 1 ≤ n) :
    forestCount n =
      ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * treeFormula k * forestCount (n - k) := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  rw [forestCount_def, Finset.card_eq_sum_ones]
  have hpeel := peel_compOfVertex_sum (v₀ := v₀) {v₀} ∅ (Finset.mem_singleton_self v₀)
    (Finset.disjoint_empty_right _) (fun _ ↦ 1) treeFormula forestCount
    (fun F _ _ ↦ ⟨Finset.singleton_subset_iff.mpr (mem_compOfVertex_self F v₀),
      Finset.disjoint_empty_right _⟩)
    (fun S hsub _ ↦ by
      have hv₀S : v₀ ∈ S := hsub (Finset.mem_singleton_self v₀)
      rw [← Finset.sum_filter]
      have h1 :
          (∑ _F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S), (1 : ℕ)) =
          ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S), 1 * 1 := by simp
      rw [h1, sum_forests_with_compSupp ⟨v₀, hv₀S⟩ (fun _ ↦ 1) (fun _ ↦ 1)]
      simp [card_completeTreeFinset, ← forestCount_def])
  simpa using hpeel

/-- Peeling recurrence for $N_e(n)$ (`edgeForestCount n`), valid for all $n \in \mathbb{N}$. -/
theorem edgeForestCount_recurrence (n : ℕ) :
    edgeForestCount n =
      ∑ k ∈ Finset.Icc 2 n,
        (n - 2).choose (k - 2) * treeEdgeFormula k * forestCount (n - k) := by
  classical
  by_cases hn : 2 ≤ n
  · let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
    rw [edgeForestCount_eq_of_le hn, forestsWithEdge_def, refEdge01_def, Finset.card_filter]
    have hpeel := peel_compOfVertex_sum (v₀ := v₀) {v₀, v₁} ∅ (by simp)
      (Finset.disjoint_empty_right _) (fun F ↦ if s(v₀, v₁) ∈ F.edgeSet then 1 else 0)
      treeEdgeFormula forestCount
      (fun F _ hW ↦ by
        have he := (ite_ne_right_iff.mp hW).1
        have hCS := hasComponentSupp_compFinset (F.connectedComponentMk v₀)
        have hv₀_in := mem_compOfVertex_self F v₀
        have hv₁_in := (hCS.mem_iff_of_adj (F.mem_edgeSet.mp he)).mp hv₀_in
        refine ⟨fun x hx ↦ ?_, Finset.disjoint_empty_right _⟩
        rcases Finset.mem_insert.mp hx with rfl | hx₁
        · exact hv₀_in
        · exact Finset.mem_singleton.mp hx₁ ▸ hv₁_in)
      (fun S hsub _ ↦ by
        have hv₀S : v₀ ∈ S := hsub (by simp)
        have hv₁S : v₁ ∈ S := hsub (by simp)
        let e' : Sym2 (Fin S.card) := s((isoS S).symm ⟨v₀, hv₀S⟩, (isoS S).symm ⟨v₁, hv₁S⟩)
        have he'_top : e' ∈ (⊤ : SimpleGraph (Fin S.card)).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
          exact fun hEq ↦ hv01 (Subtype.mk.inj ((isoS S).symm.injective hEq))
        rw [← Finset.sum_filter]
        have hcongr :
            (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
              if s(v₀, v₁) ∈ F.edgeSet then 1 else 0) =
            ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
              (if e' ∈ (projGraphS S F).edgeSet then 1 else 0) * 1 := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          simp [e', mem_edgeSet_projGraphS_iff hv₀S hv₁S]
        rw [hcongr, sum_forests_with_compSupp ⟨v₀, hv₀S⟩
            (fun T ↦ if e' ∈ T.edgeSet then 1 else 0) (fun _ ↦ 1),
          ← Finset.card_filter, card_trees_with_edge he'_top]
        simp [← forestCount_def])
    simpa [Finset.card_pair hv01] using hpeel
  · rw [edgeForestCount_of_lt_two (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Peeling recurrence for $N_{\mathrm{adj}}(n)$ (`adjForestCount n`), valid for all $n \in
\mathbb{N}$. -/
theorem adjForestCount_recurrence (n : ℕ) :
    adjForestCount n =
      ∑ k ∈ Finset.Icc 3 n,
        (n - 3).choose (k - 3) * treeAdjFormula k * forestCount (n - k) := by
  classical
  by_cases hn : 3 ≤ n
  · let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    let v₂ : Fin n := ⟨2, by omega⟩
    have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
    have hv02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
    have hv12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
    have hcard3 : ({v₀, v₁, v₂} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv01, hv02]), Finset.card_pair hv12]
    rw [adjForestCount_eq_of_le hn, forestsWithPair_def, refEdge01_def, refEdge02_def,
      Finset.card_filter]
    have hpeel := peel_compOfVertex_sum (v₀ := v₀) {v₀, v₁, v₂} ∅ (by simp)
      (Finset.disjoint_empty_right _)
      (fun F ↦ if s(v₀, v₁) ∈ F.edgeSet ∧ s(v₀, v₂) ∈ F.edgeSet then 1 else 0)
      treeAdjFormula forestCount
      (fun F _ hW ↦ by
        have he := (ite_ne_right_iff.mp hW).1
        have hCS := hasComponentSupp_compFinset (F.connectedComponentMk v₀)
        have hv₀_in := mem_compOfVertex_self F v₀
        have hv₁_in := (hCS.mem_iff_of_adj (F.mem_edgeSet.mp he.1)).mp hv₀_in
        have hv₂_in := (hCS.mem_iff_of_adj (F.mem_edgeSet.mp he.2)).mp hv₀_in
        refine ⟨fun x hx ↦ ?_, Finset.disjoint_empty_right _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      (fun S hsub _ ↦ by
        have hv₀S : v₀ ∈ S := hsub (by simp)
        have hv₁S : v₁ ∈ S := hsub (by simp)
        have hv₂S : v₂ ∈ S := hsub (by simp)
        let i₀ := (isoS S).symm ⟨v₀, hv₀S⟩
        let i₁ := (isoS S).symm ⟨v₁, hv₁S⟩
        let i₂ := (isoS S).symm ⟨v₂, hv₂S⟩
        have hadj_pair : IsAdjacentEdgePair s(i₀, i₁) s(i₀, i₂) :=
          IsAdjacentEdgePair.of_exists
            (fun h ↦ hv01 (Subtype.mk.inj ((isoS S).symm.injective h)))
            (fun h ↦ hv02 (Subtype.mk.inj ((isoS S).symm.injective h)))
            (fun h ↦ hv12 (Subtype.mk.inj ((isoS S).symm.injective h)))
        rw [← Finset.sum_filter]
        have hcongr :
            (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
              if s(v₀, v₁) ∈ F.edgeSet ∧ s(v₀, v₂) ∈ F.edgeSet then 1 else 0) =
            ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
              (if s(i₀, i₁) ∈ (projGraphS S F).edgeSet ∧ s(i₀, i₂) ∈ (projGraphS S F).edgeSet
               then 1 else 0) * 1 := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          simp [i₀, i₁, i₂, mem_edgeSet_projGraphS_iff hv₀S hv₁S,
            mem_edgeSet_projGraphS_iff hv₀S hv₂S]
        rw [hcongr, sum_forests_with_compSupp ⟨v₀, hv₀S⟩
            (fun T ↦ if s(i₀, i₁) ∈ T.edgeSet ∧ s(i₀, i₂) ∈ T.edgeSet then 1 else 0)
            (fun _ ↦ 1),
          ← Finset.card_filter, card_trees_with_adj_pair hadj_pair]
        simp [← forestCount_def])
    simpa [hcard3] using hpeel
  · rw [adjForestCount_of_lt_three (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Peeling recurrence for $N_{\mathrm{dis}}(n)$ (`disForestCount n`), splitting according to
whether $\{2, 3\}$ lies inside or outside the connected component of $\{0, 1\}$. -/
theorem disForestCount_recurrence (n : ℕ) :
    disForestCount n =
      (∑ k ∈ Finset.Icc 4 n,
        (n - 4).choose (k - 4) * treeDisFormula k * forestCount (n - k)) +
      (∑ k ∈ Finset.Icc 2 (n - 2),
        (n - 4).choose (k - 2) * treeEdgeFormula k * edgeForestCount (n - k)) := by
  classical
  by_cases hn : 4 ≤ n
  · let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    let v₂ : Fin n := ⟨2, by omega⟩
    let v₃ : Fin n := ⟨3, by omega⟩
    have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
    have hv02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
    have hv03 : v₀ ≠ v₃ := by simp [v₀, v₃, Fin.ext_iff]
    have hv12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
    have hv13 : v₁ ≠ v₃ := by simp [v₁, v₃, Fin.ext_iff]
    have hv23 : v₂ ≠ v₃ := by simp [v₂, v₃, Fin.ext_iff]
    have hcard4 : ({v₀, v₁, v₂, v₃} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hv03]),
        Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
    have hdis0123 : Disjoint ({v₀, v₁} : Finset (Fin n)) {v₂, v₃} := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
        first | exact hv02 h | exact hv03 h | exact hv12 h | exact hv13 h
    rw [disForestCount_eq_of_le hn, forestsWithPair_def, refEdge01_def, refEdge23_def,
      ← Finset.card_filter_add_card_filter_not
        (fun F : SimpleGraph (Fin n) ↦ v₂ ∈ compOfVertex F v₀),
      Finset.filter_filter, Finset.filter_filter, Finset.card_filter, Finset.card_filter]
    congr 1
    · have hpeel1 := peel_compOfVertex_sum (v₀ := v₀) {v₀, v₁, v₂, v₃} ∅ (by simp)
        (Finset.disjoint_empty_right _)
        (fun F ↦ if (s(v₀, v₁) ∈ F.edgeSet ∧ s(v₂, v₃) ∈ F.edgeSet) ∧ v₂ ∈ compOfVertex F v₀
                 then 1 else 0)
        treeDisFormula forestCount
        (fun F _ hW ↦ by
          have hcond := (ite_ne_right_iff.mp hW).1
          have hCS := hasComponentSupp_compFinset (F.connectedComponentMk v₀)
          have hv₀_in := mem_compOfVertex_self F v₀
          have hv₁_in := (hCS.mem_iff_of_adj (F.mem_edgeSet.mp hcond.1.1)).mp hv₀_in
          have hv₂_in := hcond.2
          have hv₃_in := (hCS.mem_iff_of_adj (F.mem_edgeSet.mp hcond.1.2)).mp hv₂_in
          refine ⟨fun x hx ↦ ?_, Finset.disjoint_empty_right _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (fun S hsub _ ↦ by
          have hv₀S : v₀ ∈ S := hsub (by simp)
          have hv₁S : v₁ ∈ S := hsub (by simp)
          have hv₂S : v₂ ∈ S := hsub (by simp)
          have hv₃S : v₃ ∈ S := hsub (by simp)
          let i₀ := (isoS S).symm ⟨v₀, hv₀S⟩
          let i₁ := (isoS S).symm ⟨v₁, hv₁S⟩
          let i₂ := (isoS S).symm ⟨v₂, hv₂S⟩
          let i₃ := (isoS S).symm ⟨v₃, hv₃S⟩
          have hdis_pair : IsDisjointEdgePair s(i₀, i₁) s(i₂, i₃) :=
            isDisjointEdgePair_iff_exists.mpr ⟨i₀, i₁, i₂, i₃,
              fun h ↦ hv01 (Subtype.mk.inj ((isoS S).symm.injective h)),
              fun h ↦ hv02 (Subtype.mk.inj ((isoS S).symm.injective h)),
              fun h ↦ hv03 (Subtype.mk.inj ((isoS S).symm.injective h)),
              fun h ↦ hv12 (Subtype.mk.inj ((isoS S).symm.injective h)),
              fun h ↦ hv13 (Subtype.mk.inj ((isoS S).symm.injective h)),
              fun h ↦ hv23 (Subtype.mk.inj ((isoS S).symm.injective h)), rfl, rfl⟩
          rw [← Finset.sum_filter]
          have hcongr :
              (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
                if (s(v₀, v₁) ∈ F.edgeSet ∧ s(v₂, v₃) ∈ F.edgeSet) ∧ v₂ ∈ compOfVertex F v₀
                then 1 else 0) =
              ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
                (if s(i₀, i₁) ∈ (projGraphS S F).edgeSet ∧ s(i₂, i₃) ∈ (projGraphS S F).edgeSet
                 then 1 else 0) * 1 := by
            refine Finset.sum_congr rfl fun F hF ↦ ?_
            have hceq := compOfVertex_eq_iff.mpr ⟨(Finset.mem_filter.mp hF).2, hv₀S⟩
            simp [i₀, i₁, i₂, i₃, hceq, hv₂S, mem_edgeSet_projGraphS_iff hv₀S hv₁S,
              mem_edgeSet_projGraphS_iff hv₂S hv₃S]
          rw [hcongr, sum_forests_with_compSupp ⟨v₀, hv₀S⟩
              (fun T ↦ if s(i₀, i₁) ∈ T.edgeSet ∧ s(i₂, i₃) ∈ T.edgeSet then 1 else 0)
              (fun _ ↦ 1),
            ← Finset.card_filter, card_trees_with_dis_pair hdis_pair]
          simp [← forestCount_def])
      simpa [hcard4] using hpeel1
    · have hpeel2 := peel_compOfVertex_sum (v₀ := v₀) {v₀, v₁} {v₂, v₃} (by simp) hdis0123
        (fun F ↦ if (s(v₀, v₁) ∈ F.edgeSet ∧ s(v₂, v₃) ∈ F.edgeSet) ∧ v₂ ∉ compOfVertex F v₀
                 then 1 else 0)
        treeEdgeFormula edgeForestCount
        (fun F _ hW ↦ by
          have hcond := (ite_ne_right_iff.mp hW).1
          have hCS := hasComponentSupp_compFinset (F.connectedComponentMk v₀)
          have hv₀_in := mem_compOfVertex_self F v₀
          have hv₁_in := (hCS.mem_iff_of_adj (F.mem_edgeSet.mp hcond.1.1)).mp hv₀_in
          have hv₂_out := hcond.2
          have hv₃_out : v₃ ∉ compOfVertex F v₀ := fun hv₃_in ↦
            hv₂_out ((hCS.mem_iff_of_adj (F.mem_edgeSet.mp hcond.1.2)).mpr hv₃_in)
          refine ⟨fun x hx ↦ ?_, Finset.disjoint_right.mpr fun x hx ↦ ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx₁
            · exact hv₀_in
            · exact Finset.mem_singleton.mp hx₁ ▸ hv₁_in
          · rcases Finset.mem_insert.mp hx with rfl | hx₃
            · exact hv₂_out
            · exact Finset.mem_singleton.mp hx₃ ▸ hv₃_out)
        (fun S hsub hdisS ↦ by
          have hv₀S : v₀ ∈ S := hsub (by simp)
          have hv₁S : v₁ ∈ S := hsub (by simp)
          have hv₂nS : v₂ ∉ S := Finset.disjoint_right.mp hdisS (by simp)
          have hv₃nS : v₃ ∉ S := Finset.disjoint_right.mp hdisS (by simp)
          let e' : Sym2 (Fin S.card) := s((isoS S).symm ⟨v₀, hv₀S⟩, (isoS S).symm ⟨v₁, hv₁S⟩)
          let f' : Sym2 (Fin (n - S.card)) :=
            s((isoSc S).symm ⟨v₂, Finset.mem_compl.mpr hv₂nS⟩,
              (isoSc S).symm ⟨v₃, Finset.mem_compl.mpr hv₃nS⟩)
          have he'_top : e' ∈ (⊤ : SimpleGraph (Fin S.card)).edgeSet := by
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
            exact fun hEq ↦ hv01 (Subtype.mk.inj ((isoS S).symm.injective hEq))
          have hf'_top : f' ∈ (⊤ : SimpleGraph (Fin (n - S.card))).edgeSet := by
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
            exact fun hEq ↦ hv23 (Subtype.mk.inj ((isoSc S).symm.injective hEq))
          rw [← Finset.sum_filter]
          have hcongr :
              (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
                if (s(v₀, v₁) ∈ F.edgeSet ∧ s(v₂, v₃) ∈ F.edgeSet) ∧ v₂ ∉ compOfVertex F v₀
                then 1 else 0) =
              ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
                (if e' ∈ (projGraphS S F).edgeSet then 1 else 0) *
                  (if f' ∈ (projGraphSc S F).edgeSet then 1 else 0) := by
            refine Finset.sum_congr rfl fun F hF ↦ ?_
            have hceq := compOfVertex_eq_iff.mpr ⟨(Finset.mem_filter.mp hF).2, hv₀S⟩
            rw [hceq]
            split_ifs <;> simp_all [e', f', mem_edgeSet_projGraphS_iff hv₀S hv₁S,
              mem_edgeSet_projGraphSc_iff hv₂nS hv₃nS]
          rw [hcongr, sum_forests_with_compSupp ⟨v₀, hv₀S⟩
              (fun T ↦ if e' ∈ T.edgeSet then 1 else 0)
              (fun H ↦ if f' ∈ H.edgeSet then 1 else 0),
            ← Finset.card_filter, ← Finset.card_filter, card_trees_with_edge he'_top,
            ← forestsWithEdge_def, forestsWithEdge_eq_edgeForestCount hf'_top])
      simpa [Finset.card_pair hv01, Finset.card_pair hv23] using hpeel2
  · rw [disForestCount_of_lt_four (by omega), Finset.Icc_eq_empty (by omega),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, add_zero]

/-- Combined peeling recurrences for $A(n)$, $N_e(n)$, $N_{\mathrm{adj}}(n)$, and
$N_{\mathrm{dis}}(n)$ for all $n \ge 1$. -/
theorem peeling_recurrences {n : ℕ} (hn : 1 ≤ n) :
    forestCount n =
        (∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * treeFormula k * forestCount (n - k)) ∧
      edgeForestCount n =
        (∑ k ∈ Finset.Icc 2 n,
          (n - 2).choose (k - 2) * treeEdgeFormula k * forestCount (n - k)) ∧
      adjForestCount n =
        (∑ k ∈ Finset.Icc 3 n,
          (n - 3).choose (k - 3) * treeAdjFormula k * forestCount (n - k)) ∧
      disForestCount n =
        (∑ k ∈ Finset.Icc 4 n,
          (n - 4).choose (k - 4) * treeDisFormula k * forestCount (n - k)) +
        (∑ k ∈ Finset.Icc 2 (n - 2),
          (n - 4).choose (k - 2) * treeEdgeFormula k * edgeForestCount (n - k)) :=
  ⟨forestCount_recurrence hn, edgeForestCount_recurrence n,
    adjForestCount_recurrence n, disForestCount_recurrence n⟩

/-! ### Degree-square vertex-transitivity, peeling sum, and $\varphi_k$ reduction -/

private theorem natCard_neighborSet_perm {k : ℕ} (σ : Equiv.Perm (Fin k))
    (G : SimpleGraph (Fin k)) (u : Fin k) :
    Nat.card ((σ.simpleGraph G).neighborSet (σ u)) = Nat.card (G.neighborSet u) := by
  refine Nat.card_congr
    { toFun := fun w ↦
        have hadj : (σ.simpleGraph G).Adj (σ u) w.1 := w.2
        ⟨σ.symm w.1, show G.Adj _ _ by simpa [Equiv.simpleGraph_apply] using hadj⟩
      invFun := fun x ↦
        have hadj : G.Adj u x.1 := x.2
        ⟨σ x.1, show (σ.simpleGraph G).Adj _ _ by simpa [Equiv.simpleGraph_apply] using hadj⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }

/-- Vertex-transitivity of squared vertex degrees over `completeTreeFinset k`: for $k \ge 1$
and every vertex `v : Fin k`, $\sum_T \deg_T(v)^2 = g(k)$ (`treeDegSqSum k`). -/
theorem sum_tree_neighborSet_sq_eq_treeDegSqSum {k : ℕ} (hk : 1 ≤ k) (v : Fin k) :
    ∑ T ∈ completeTreeFinset k, (Nat.card (T.neighborSet v)) ^ 2 = treeDegSqSum k := by
  rw [treeDegSqSum_eq_of_le hk]
  let v₀ : Fin k := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin k) := Equiv.swap v₀ v
  have hσv₀ : σ v₀ = v := Equiv.swap_apply_left v₀ v
  refine (Finset.sum_bij (fun T _ ↦ σ.simpleGraph T)
    (fun T hT ↦ ?_) (fun _ _ _ _ hEq ↦ σ.simpleGraph.injective hEq)
    (fun T hT ↦ ?_) (fun T _ ↦ ?_)).symm
  · rw [mem_completeTreeFinset_iff] at hT ⊢
    exact (SimpleGraph.Iso.comap σ.symm T).isTree_iff.mpr hT
  · rw [mem_completeTreeFinset_iff] at hT
    refine ⟨σ.symm.simpleGraph T, mem_completeTreeFinset_iff.mpr
      ((SimpleGraph.Iso.comap σ T).isTree_iff.mpr hT), by simp [Equiv.simpleGraph_apply]⟩
  · rw [← hσv₀, natCard_neighborSet_perm]

/-- Vertex-transitivity of squared degrees over `completeForestFinset n`: for $n \ge 1$ and
every vertex `v : Fin n`, $\sum_F \deg_F(v)^2 = \sum_F \deg_F(0)^2$. -/
theorem sum_forest_neighborSet_sq_eq {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    (∑ F ∈ completeForestFinset n, (Nat.card (F.neighborSet v)) ^ 2) =
      ∑ F ∈ completeForestFinset n, (Nat.card (F.neighborSet ⟨0, by omega⟩)) ^ 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap v₀ v
  have hσv₀ : σ v₀ = v := Equiv.swap_apply_left v₀ v
  refine (Finset.sum_bij (fun F _ ↦ σ.simpleGraph F)
    (fun F hF ↦ ?_) (fun _ _ _ _ hEq ↦ σ.simpleGraph.injective hEq)
    (fun F hF ↦ ?_) (fun F _ ↦ ?_)).symm
  · rw [mem_completeForestFinset_iff] at hF ⊢
    exact (SimpleGraph.Iso.comap σ.symm F).isAcyclic_iff.mpr hF
  · rw [mem_completeForestFinset_iff] at hF
    refine ⟨σ.symm.simpleGraph F, mem_completeForestFinset_iff.mpr
      ((SimpleGraph.Iso.comap σ F).isAcyclic_iff.mpr hF), by simp [Equiv.simpleGraph_apply]⟩
  · rw [← hσv₀, natCard_neighborSet_perm]

/-- By vertex-transitivity on $K_n$ ($n \ge 1$), $\sum_F D(F) = n \sum_F \deg_F(0)^2$. -/
theorem sumDegSq_eq_mul_sum_zero {n : ℕ} (hn : 1 ≤ n) :
    sumDegSq n =
      n * ∑ F ∈ completeForestFinset n, (Nat.card (F.neighborSet ⟨0, by omega⟩)) ^ 2 := by
  rw [sumDegSq_def]
  simp_rw [degSqSum_def]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ ↦ sum_forest_neighborSet_sq_eq hn v,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Peeling recurrence for the unnormalised degree-square sum $\sum_F D(F)$ (`sumDegSq n`) for
$n \ge 1$ in terms of `treeDegSqSum`. -/
theorem sumDegSq_recurrence {n : ℕ} (hn : 1 ≤ n) :
    sumDegSq n =
      n * ∑ k ∈ Finset.Icc 1 n,
        (n - 1).choose (k - 1) * treeDegSqSum k * forestCount (n - k) := by
  classical
  rw [sumDegSq_eq_mul_sum_zero hn]
  congr 1
  let v₀ : Fin n := ⟨0, by omega⟩
  have hpeel := peel_compOfVertex_sum (v₀ := v₀) {v₀} ∅ (Finset.mem_singleton_self v₀)
    (Finset.disjoint_empty_right _) (fun F ↦ (Nat.card (F.neighborSet v₀)) ^ 2)
    treeDegSqSum forestCount
    (fun F _ _ ↦ ⟨Finset.singleton_subset_iff.mpr (mem_compOfVertex_self F v₀),
      Finset.disjoint_empty_right _⟩)
    (fun S hsub _ ↦ by
      have hv₀S : v₀ ∈ S := hsub (Finset.mem_singleton_self v₀)
      have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀S⟩
      let i₀ : Fin S.card := (isoS S).symm ⟨v₀, hv₀S⟩
      rw [← Finset.sum_filter]
      have hcongr :
          (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
            (Nat.card (F.neighborSet v₀)) ^ 2) =
          ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
            (Nat.card ((projGraphS S F).neighborSet i₀)) ^ 2 * 1 := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        have hCS := (Finset.mem_filter.mp hF).2
        rw [natCard_neighborSet_eq_projGraphS (fun _ hu _ hv ↦ hCS.no_cross_adj hu hv) hv₀S,
          mul_one]
      rw [hcongr, sum_forests_with_compSupp ⟨v₀, hv₀S⟩
          (fun T ↦ (Nat.card (T.neighborSet i₀)) ^ 2) (fun _ ↦ 1),
        sum_tree_neighborSet_sq_eq_treeDegSqSum hk1 i₀]
      simp [← forestCount_def])
  simpa using hpeel

/-- Closed-form peeling recurrence for $\sum_F D(F)$ (`sumDegSq n`) for $n \ge 1$ in terms of
`treeDegSqFormula`. -/
theorem sumDegSq_recurrence_formula {n : ℕ} (hn : 1 ≤ n) :
    sumDegSq n =
      n * ∑ k ∈ Finset.Icc 1 n,
        (n - 1).choose (k - 1) * treeDegSqFormula k * forestCount (n - k) := by
  rw [sumDegSq_recurrence hn]
  simp_rw [treeDegSqSum_eq_formula]

/-- Peeling expansion of $\sum_F D(F) - (5n - \tfrac{29}{2}) A(n)$ as the $\varphi_k$-weighted
sum over $1 \le k \le n$. -/
theorem sumDegSq_sub_linear_eq_sum_phi {n : ℕ} (hn : 1 ≤ n) :
    (sumDegSq n : ℝ) - (5 * (n : ℝ) - 29 / 2) * (forestCount n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n,
        ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ) := by
  rw [sumDegSq_recurrence hn, forestCount_recurrence hn]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [cast_treeFormula_eq_zpow hk1, degSqPhi_def]
  ring

/-- Equivalence between $\mathbf{E}[D_n] \ge 5n - \tfrac{29}{2}$ and nonnegativity of the
$\varphi_k$-weighted peeling sum for $n \ge 1$. -/
theorem meanDegSq_ge_iff_sum_degSqPhi_nonneg {n : ℕ} (hn : 1 ≤ n) :
    5 * (n : ℝ) - 29 / 2 ≤ meanDegSq n ↔
      0 ≤ ∑ k ∈ Finset.Icc 1 n,
        ((n - 1).choose (k - 1) : ℝ) * degSqPhi n k * (forestCount (n - k) : ℝ) := by
  have hA : (0 : ℝ) < (forestCount n : ℝ) := Nat.cast_pos.mpr (forestCount_pos n)
  rw [meanDegSq_eq_div, le_div_iff₀ hA, ← sub_nonneg, sumDegSq_sub_linear_eq_sum_phi hn]

/-! ### Normalised forest recursion and finite-product formulas for $R_m(n)$ and $\rho_m(n)$ -/

private theorem sum_Icc_sub_rev {M : Type*} [AddCommMonoid M] (n : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ m ∈ Finset.Icc (n - b) (n - a), f (n - m) := by
  refine Finset.sum_nbij (fun k ↦ n - k) (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨hka, hkb⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · dsimp only at hEq
    have hk₁' : k₁ ≤ n := (Finset.mem_Icc.mp hk₁).2.trans hbn
    have hk₂' : k₂ ≤ n := (Finset.mem_Icc.mp hk₂).2.trans hbn
    omega
  · obtain ⟨hmb, hma⟩ := Finset.mem_Icc.mp hm
    exact ⟨n - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      by dsimp only; omega⟩
  · have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans hbn
    rw [show n - (n - k) = k by omega]

/-- Normalised peeling recursion $a_n = 1 + \sum_{m=1}^{n-1} q_m(n) a_m$ for all $n \ge 1$. -/
theorem normForestCount_recurrence {n : ℕ} (hn : 1 ≤ n) :
    normForestCount n =
      1 + ∑ m ∈ Finset.Icc 1 (n - 1), peelKernel m n * normForestCount m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_zpow : (n : ℝ) ^ ((n : ℤ) - 2) ≠ 0 := (zpow_pos hn_pos _).ne'
  rw [normForestCount_def, forestCount_recurrence hn]
  have hn_split : n - 1 + 1 = n := Nat.sub_add_cancel hn
  conv_lhs => rw [← hn_split]
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [hn_split, Nat.choose_self, Nat.sub_self, forestCount_zero, one_mul, mul_one]
  push_cast
  rw [cast_treeFormula_eq_zpow hn, add_comm, add_div, div_self hn_zpow]
  congr 1
  by_cases hn2 : 2 ≤ n
  · rw [Finset.sum_div, sum_Icc_sub_rev n (by omega) (by omega)]
    have hlow : n - (n - 1) = 1 := by omega
    rw [hlow]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    have hchoose : (n - 1).choose (n - m - 1) = (n - 1).choose m := by
      rw [show n - m - 1 = (n - 1) - m by omega, Nat.choose_symm hmn]
    rw [hchoose, cast_treeFormula_eq_zpow (by omega), show n - (n - m) = m by omega,
      forestCount_eq_normForestCount_mul hm1, peelKernel_def]
    ring
  · have hn1_eq : n = 1 := by omega
    subst hn1_eq; simp

private theorem choose_sub_one_mul_factorial_nat (n m : ℕ) :
    (n - 1).choose m * m.factorial = ∏ i ∈ Finset.Icc 1 m, (n - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (n - 1).choose (m + 1) * (m + 1).factorial =
        ((n - 1).choose m * m.factorial) * (n - (m + 1)) := by
      calc (n - 1).choose (m + 1) * (m + 1).factorial
          = ((n - 1).choose (m + 1) * (m + 1)) * m.factorial := by
              rw [Nat.factorial_succ]; ring
        _ = ((n - 1).choose m * (n - 1 - m)) * m.factorial := by
              rw [Nat.choose_succ_right_eq]
        _ = ((n - 1).choose m * m.factorial) * (n - (m + 1)) := by
              have hsub : n - 1 - m = n - (m + 1) := by omega
              rw [hsub]; ring
    rw [hstep, ih, Finset.prod_Icc_succ_top (by omega)]

private theorem choose_sub_one_mul_factorial_div_pow {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    (((n - 1).choose m : ℝ) * (m.factorial : ℝ)) / (n : ℝ) ^ m =
      ∏ i ∈ Finset.Icc 1 m, (1 - (i : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : ((n - 1).choose m : ℝ) * (m.factorial : ℝ) =
      ∏ i ∈ Finset.Icc 1 m, ((n : ℝ) - (i : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (choose_sub_one_mul_factorial_nat n m)
    push_cast at h
    rw [h]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact Nat.cast_sub ((Finset.mem_Icc.mp hi).2.trans hmn)
  have hden : (n : ℝ) ^ m = ∏ _i ∈ Finset.Icc 1 m, (n : ℝ) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hnum, hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_div, div_self hn0]

/-- Finite-product representation of $R_m(n) = q_m(n) / w_m$ for all $1 \le m \le n - 1$,
written with integer exponent $n - m - 2$ to cover $m = n - 1$ alongside $m \le n - 2$. -/
theorem kernelRatio_eq_prod_zpow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 1) :
    kernelRatio m n =
      Real.exp (m : ℝ) * (∏ i ∈ Finset.Icc 1 m, (1 - (i : ℝ) / (n : ℝ))) *
        (1 - (m : ℝ) / (n : ℝ)) ^ (((n - m : ℕ) : ℤ) - 2) := by
  have hn1 : 1 ≤ n := by omega
  have hmn_le : m ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_zpow : (m : ℝ) ^ ((m : ℤ) - 2) ≠ 0 := (zpow_pos (Nat.cast_pos.mpr hm) _).ne'
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hexp : Real.exp (-(m : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  rw [kernelRatio_def, peelKernel_def, limitKernel_def]
  have hn_split : (n : ℝ) ^ ((n : ℤ) - 2) =
      (n : ℝ) ^ m * (n : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) := by
    have he : ((n : ℤ) - 2) = (m : ℕ) + (((n - m : ℕ) : ℤ) - 2) := by omega
    rw [he, zpow_add₀ hn0, zpow_natCast]
  have hsub_div : ((n - m : ℕ) : ℝ) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hmn_le, sub_div, div_self hn0]
  have hzpow_div :
      ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) / (n : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) =
        (1 - (m : ℝ) / (n : ℝ)) ^ (((n - m : ℕ) : ℤ) - 2) := by
    rw [← div_zpow, hsub_div]
  rw [hn_split, ← choose_sub_one_mul_factorial_div_pow hn1 hmn_le, ← hzpow_div, Real.exp_neg]
  have hpow_m : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn0
  have hzpow_nm : (n : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) ≠ 0 := zpow_ne_zero _ hn0
  field_simp

/-- Finite-product representation of the shifted kernel ratio
$\rho_m(n) = R_m(n) / (1 - m / n)$ for all $1 \le m \le n - 1$. -/
theorem shiftedKernelRatio_eq_prod_zpow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 1) :
    shiftedKernelRatio m n =
      Real.exp (m : ℝ) * (∏ i ∈ Finset.Icc 1 (m - 1), (1 - (i : ℝ) / (n : ℝ))) *
        (1 - (m : ℝ) / (n : ℝ)) ^ (((n - m : ℕ) : ℤ) - 2) := by
  have hlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m : 1 - (m : ℝ) / (n : ℝ) ≠ 0 := by
    have hlt1 : (m : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
    linarith
  rw [shiftedKernelRatio_def, kernelRatio_eq_prod_zpow hm hmn]
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hprod : (∏ i ∈ Finset.Icc 1 m, (1 - (i : ℝ) / (n : ℝ))) =
      (∏ i ∈ Finset.Icc 1 (m - 1), (1 - (i : ℝ) / (n : ℝ))) * (1 - (m : ℝ) / (n : ℝ)) := by
    conv_lhs => rw [← hm_eq]
    rw [Finset.prod_Icc_succ_top (by omega), hm_eq]
  rw [hprod]
  field_simp

/-- Natural-power product representation of $R_m(n)$ for $1 \le m \le n - 2$. -/
theorem kernelRatio_eq_prod {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    kernelRatio m n =
      Real.exp (m : ℝ) * (∏ i ∈ Finset.Icc 1 m, (1 - (i : ℝ) / (n : ℝ))) *
        (1 - (m : ℝ) / (n : ℝ)) ^ (n - m - 2) := by
  rw [kernelRatio_eq_prod_zpow hm (by omega)]
  have hexp : (((n - m : ℕ) : ℤ) - 2) = ((n - m - 2 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- Natural-power product representation of $\rho_m(n)$ for $1 \le m \le n - 2$. -/
theorem shiftedKernelRatio_eq_prod {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    shiftedKernelRatio m n =
      Real.exp (m : ℝ) * (∏ i ∈ Finset.Icc 1 (m - 1), (1 - (i : ℝ) / (n : ℝ))) *
        (1 - (m : ℝ) / (n : ℝ)) ^ (n - m - 2) := by
  rw [shiftedKernelRatio_eq_prod_zpow hm (by omega)]
  have hexp : (((n - m : ℕ) : ℤ) - 2) = ((n - m - 2 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-! ### Component-marking identities for $\tau_j(n)$, $\sigma_k(n)$, $\mathbf{E}[c_n]$, and
$\mathbf{E}[c_n(c_n - 1)]$ -/

@[simp]
theorem sumComp_zero : sumComp 0 = 0 := by
  rw [sumComp_def]
  refine Finset.sum_eq_zero fun F _ ↦ ?_
  rw [compCount_def]
  have : IsEmpty F.ConnectedComponent := ⟨fun C ↦ by
    obtain ⟨v, _⟩ := C.exists_rep; exact Fin.elim0 v⟩
  simp

@[simp]
theorem sumComp_one : sumComp 1 = 1 := by
  rw [sumComp_def]
  have h : completeForestFinset 1 = {⊥} := by
    ext F; simp [Subsingleton.elim F ⊥, SimpleGraph.isAcyclic_bot]
  rw [h, Finset.sum_singleton, compCount_bot, Fintype.card_fin]

@[simp]
theorem meanComp_zero : meanComp 0 = 0 := by
  rw [meanComp_eq_div, sumComp_zero]; simp

@[simp]
theorem meanComp_one : meanComp 1 = 1 := by
  rw [meanComp_eq_div, sumComp_one, forestCount_one]; simp

private theorem card_filter_hasComponentSupp (n : ℕ) (F : SimpleGraph (Fin n))
    [DecidablePred (HasComponentSupp F)] :
    ((Finset.univ : Finset (Finset (Fin n))).filter (HasComponentSupp F)).card =
      compCount F := by
  rw [compCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun S ↦
        let hCS := (Finset.mem_filter.mp S.2).2
        Classical.choose hCS
      invFun := fun C ↦
        ⟨compFinset C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasComponentSupp_compFinset C⟩⟩
      left_inv := fun ⟨S, hS⟩ ↦ by
        let hCS := (Finset.mem_filter.mp hS).2
        have hspec : (Classical.choose hCS).supp = (S : Set (Fin n)) :=
          Classical.choose_spec hCS
        exact Subtype.ext (Finset.coe_inj.mp ((coe_compFinset _).trans hspec))
      right_inv := fun C ↦ by
        let hCS := hasComponentSupp_compFinset C
        have hspec : (Classical.choose hCS).supp = C.supp :=
          (Classical.choose_spec hCS).trans (coe_compFinset C)
        obtain ⟨v, rfl⟩ := C.exists_rep
        have hv : v ∈ (Classical.choose hCS).supp :=
          hspec.symm ▸ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv).symm }

private theorem sum_mul_compCount_eq_sum_nonempty {n : ℕ}
    [inst : DecidableRel (@HasComponentSupp n)] (w : SimpleGraph (Fin n) → ℕ) :
    (∑ F ∈ completeForestFinset n, compCount F * w F) =
      ∑ k ∈ Finset.Icc 1 n, ∑ S ∈ Finset.univ.powersetCard k,
        ∑ F ∈ completeForestFinset n, if HasComponentSupp F S then w F else 0 := by
  have h1 : (∑ F ∈ completeForestFinset n, compCount F * w F) =
      ∑ F ∈ completeForestFinset n,
        ∑ S ∈ (@Finset.filter _ (HasComponentSupp F) (fun S ↦ inst F S) Finset.univ), w F := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, @card_filter_hasComponentSupp n F (fun S ↦ inst F S)]
  have h2 : (∑ F ∈ completeForestFinset n,
        ∑ S ∈ (@Finset.filter _ (HasComponentSupp F) (fun S ↦ inst F S) Finset.univ), w F) =
      ∑ S : Finset (Fin n),
        ∑ F ∈ completeForestFinset n, if HasComponentSupp F S then w F else 0 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hempty :
      (∑ F ∈ completeForestFinset n, if HasComponentSupp F ∅ then w F else 0) = 0 :=
    Finset.sum_eq_zero fun F _ ↦ by
      split_ifs with hCS
      · exact False.elim (Finset.not_nonempty_empty hCS.nonempty)
      · rfl
  rw [hempty, zero_add]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      S.card ∈ Finset.Icc 1 n := fun S hS ↦
    Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)),
        by simpa using S.card_le_univ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hset_eq : ((Finset.univ : Finset (Finset (Fin n))).erase ∅).filter (fun S ↦ S.card = k) =
      Finset.univ.powersetCard k := by
    ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rintro rfl; simp at h; omega, h⟩⟩
  rw [hset_eq]

/-- Integer component-marking recurrence for $\sum_F c(F)$ (`sumComp n`) for every $n$. -/
theorem sumComp_recurrence (n : ℕ) :
    sumComp n = ∑ k ∈ Finset.Icc 1 n, n.choose k * treeFormula k * forestCount (n - k) := by
  classical
  rw [sumComp_def]
  have hmul : (∑ F ∈ completeForestFinset n, compCount F) =
      ∑ F ∈ completeForestFinset n, compCount F * 1 := by simp
  rw [hmul, sum_mul_compCount_eq_sum_nonempty]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ F ∈ completeForestFinset n, if HasComponentSupp F S then 1 else 0) =
        treeFormula k * forestCount (n - k) := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [← Finset.sum_filter]
    have h1 : (∑ _F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S), (1 : ℕ)) =
        ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S), 1 * 1 := by simp
    rw [h1, sum_forests_with_compSupp hSne (fun _ ↦ 1) (fun _ ↦ 1)]
    simp [card_completeTreeFinset, ← forestCount_def, hScard]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Integer ordered-pair component-marking recurrence for $\sum_F c(F)(c(F) - 1)$
(`sumCompFalling n`) for every $n$. -/
theorem sumCompFalling_recurrence (n : ℕ) :
    sumCompFalling n = ∑ k ∈ Finset.Icc 1 n, n.choose k * treeFormula k * sumComp (n - k) := by
  classical
  rw [sumCompFalling_def, sum_mul_compCount_eq_sum_nonempty]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ F ∈ completeForestFinset n, if HasComponentSupp F S then compCount F - 1 else 0) =
        treeFormula k * sumComp (n - k) := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [← Finset.sum_filter]
    have hcongr :
        (∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
          (compCount F - 1)) =
        ∑ F ∈ (completeForestFinset n).filter (fun F ↦ HasComponentSupp F S),
          1 * compCount (projGraphSc S F) := by
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      obtain ⟨hFm, hCS⟩ := Finset.mem_filter.mp hF
      rw [compCount_eq_one_add_projSc (mem_completeForestFinset_iff.mp hFm) hCS]; omega
    rw [hcongr, sum_forests_with_compSupp hSne (fun _ ↦ 1) compCount, Finset.sum_const,
      smul_eq_mul, mul_one, card_completeTreeFinset, ← sumComp_def, hScard]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Exact integer vertex-complement decomposition
$\sum_F c(F) = A(n) + \sum_{k=1}^{n-1} \binom{n-1}{k} t(k) A(n - k)$ for $n \ge 1$. -/
theorem sumComp_eq_forestCount_add_sum {n : ℕ} (hn : 1 ≤ n) :
    sumComp n =
      forestCount n +
        ∑ k ∈ Finset.Icc 1 (n - 1), (n - 1).choose k * treeFormula k * forestCount (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmul_eq : (m + 1) * sumComp (m + 1) =
      (m + 1) * (forestCount (m + 1) +
        ∑ k ∈ Finset.Icc 1 m, m.choose k * treeFormula k * forestCount (m + 1 - k)) := by
    rw [mul_add, sumComp_recurrence, forestCount_recurrence hn, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_Icc_succ_top (by omega)]
    conv_rhs =>
      arg 1
      rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.sub_self, one_mul]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hc1 : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq m j
    have hc2 : (m + 1) * m.choose (j + 1) = (m + 1).choose (j + 1) * (m + 1 - (j + 1)) := by
      rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_right_eq]
    have hadd_m : (j + 1) + (m + 1 - (j + 1)) = m + 1 := by omega
    let tf := treeFormula (j + 1) * forestCount (m + 1 - (j + 1))
    calc (m + 1) * ((m + 1).choose (j + 1) * treeFormula (j + 1) *
          forestCount (m + 1 - (j + 1)))
        = ((m + 1).choose (j + 1) * (j + 1) + (m + 1).choose (j + 1) * (m + 1 - (j + 1))) *
            tf := by rw [← mul_add, hadd_m]; ring
      _ = (m + 1) * (m.choose j * treeFormula (j + 1) * forestCount (m + 1 - (j + 1))) +
            (m + 1) * (m.choose (j + 1) * tf) := by rw [← hc1, ← hc2]; ring
      _ = (m + 1) * (m.choose j * treeFormula (j + 1) * forestCount (m + 1 - (j + 1))) +
            (m + 1) * (m.choose (j + 1) * treeFormula (j + 1) *
              forestCount (m + 1 - (j + 1))) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq

theorem markTau_nonneg (j n : ℕ) : 0 ≤ markTau j n := by
  rw [markTau_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (zpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem markSigma_nonneg (k n : ℕ) : 0 ≤ markSigma k n := by
  rw [markSigma_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (zpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem markTau_pos {j n : ℕ} (hjn : j ≤ n - 1) (hn : 1 ≤ n) : 0 < markTau j n := by
  rw [markTau_def]
  have hj_le : j ≤ n := by omega
  have hnj_pos : 0 < n - j := by omega
  exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj_le))
    (zpow_pos (Nat.cast_pos.mpr hnj_pos) _)) (Nat.cast_pos.mpr (forestCount_pos j)))
    (Nat.cast_pos.mpr (forestCount_pos n))

theorem markSigma_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : 0 < markSigma k n := by
  rw [markSigma_def]
  exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn))
    (zpow_pos (Nat.cast_pos.mpr hk) _)) (Nat.cast_pos.mpr (forestCount_pos (n - k))))
    (Nat.cast_pos.mpr (forestCount_pos n))

/-- Component-marking identity $\sum_{j=0}^{n-1} \tau_j(n) = \mathbf{E}[c_n]$ on `Finset.Icc`
for $n \ge 1$. -/
theorem markTau_sum_Icc_eq_meanComp {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 0 (n - 1), markTau j n = meanComp n := by
  rw [meanComp_eq_div, sumComp_recurrence, Nat.cast_sum, Finset.sum_div,
    sum_Icc_sub_rev n hn le_rfl, Nat.sub_self]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨_, hjn⟩ := Finset.mem_Icc.mp hj
  have hj_le : j ≤ n := by omega
  rw [markTau_def, show n - (n - j) = j by omega, Nat.choose_symm hj_le]
  push_cast
  rw [cast_treeFormula_eq_zpow (by omega)]

/-- Component-marking identity $\sum_{j < n} \tau_j(n) = \mathbf{E}[c_n]$ on `Finset.range n`
for $n \ge 1$. -/
theorem markTau_sum_eq_meanComp {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, markTau j n = meanComp n := by
  have hset : Finset.range n = Finset.Icc 0 (n - 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]; omega
  rw [hset, markTau_sum_Icc_eq_meanComp hn]

/-- Tail-sum identity $\sum_{j=1}^{n-1} \tau_j(n) = \mathbf{E}[c_n] - 1 / a_n$ for $n \ge 1$,
obtained by isolating the $j = 0$ term $\tau_0(n) = 1 / a_n$. -/
theorem markTau_sum_Icc_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n - 1), markTau j n = meanComp n - 1 / normForestCount n := by
  have hset : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, zero_le, true_and]; omega
  have hsum := markTau_sum_Icc_eq_meanComp hn
  rw [hset, Finset.sum_insert (by simp), markTau_zero] at hsum
  linarith

/-- Ordered-pair component-marking identity
$\mathbf{E}[c_n(c_n - 1)] = \sum_{j=1}^{n-1} \tau_j(n) \mathbf{E}[c_j]$ for $n \ge 2$. -/
theorem forestExpect_compFalling_eq_sum_markTau {n : ℕ} (hn : 2 ≤ n) :
    forestExpect n (fun F ↦ (compCount F : ℝ) * ((compCount F : ℝ) - 1)) =
      ∑ j ∈ Finset.Icc 1 (n - 1), markTau j n * meanComp j := by
  rw [forestExpect_compFalling_eq_div, sumCompFalling_recurrence]
  have hn_split : n - 1 + 1 = n := by omega
  conv_lhs => arg 1; arg 1; rw [← hn_split]
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp only [hn_split, Nat.sub_self, sumComp_zero, mul_zero, add_zero]
  rw [Nat.cast_sum, Finset.sum_div, sum_Icc_sub_rev n (by omega) (by omega),
    show n - (n - 1) = 1 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  have hj_le : j ≤ n := by omega
  have hAj : (forestCount j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero _)
  have hsum_j : (sumComp j : ℝ) = (forestCount j : ℝ) * meanComp j := by
    rw [meanComp_eq_div, mul_div_cancel₀ _ hAj]
  rw [markTau_def, show n - (n - j) = j by omega, Nat.choose_symm hj_le]
  push_cast
  rw [cast_treeFormula_eq_zpow (by omega), hsum_j]
  ring

/-- Vertex-complement component-marking identity
$\mathbf{E}[c_n] = 1 + \sum_{k=1}^{n-1} \sigma_k(n)$ for all $n \ge 1$. -/
theorem meanComp_eq_one_add_sum_markSigma {n : ℕ} (hn : 1 ≤ n) :
    meanComp n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), markSigma k n := by
  have hAn : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  rw [meanComp_eq_div, sumComp_eq_forestCount_add_sum hn]
  push_cast
  rw [add_div, div_self hAn, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [cast_treeFormula_eq_zpow hk1, markSigma_def]

/-- Normalised identity $\sigma_k(n) = q_k(n) \frac{a_{n-k}}{a_n}$ for $1 \le k \le n - 1$. -/
theorem markSigma_eq_peelKernel_mul {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    markSigma k n = peelKernel k n * (normForestCount (n - k) / normForestCount n) := by
  have hnk1 : 1 ≤ n - k := by omega
  have hn1 : 1 ≤ n := by omega
  have hAn : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hznk : ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℤ) - 2) ≠ 0 :=
    (zpow_pos (Nat.cast_pos.mpr hnk1) _).ne'
  have hzn : (n : ℝ) ^ ((n : ℤ) - 2) ≠ 0 := (zpow_pos (Nat.cast_pos.mpr hn1) _).ne'
  rw [markSigma_def, peelKernel_def, normForestCount_def, normForestCount_def]
  field_simp

/-- Limiting-kernel representation
$\sigma_k(n) = w_k (1 - k / n) \rho_k(n) \frac{a_{n-k}}{a_n}$ for $1 \le k \le n - 1$. -/
theorem markSigma_eq_limitKernel_mul {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    markSigma k n =
      limitKernel k * (1 - (k : ℝ) / (n : ℝ)) * shiftedKernelRatio k n *
        (normForestCount (n - k) / normForestCount n) := by
  have hw : limitKernel k ≠ 0 := (limitKernel_pos hk).ne'
  have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1k : 1 - (k : ℝ) / (n : ℝ) ≠ 0 := by
    have hlt1 : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hlt
    linarith
  rw [markSigma_eq_peelKernel_mul hk hkn, shiftedKernelRatio_def, kernelRatio_def]
  field_simp

/-- Shifted-kernel representation $\tau_j(n) = \rho_j(n) \frac{v_j}{a_n}$ for
$1 \le j \le n - 1$. -/
theorem markTau_eq_shiftedKernelRatio_mul {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    markTau j n = shiftedKernelRatio j n * (forestEgfTerm j / normForestCount n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj_le : j ≤ m + 1 := by omega
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  have h1j_eq :
      1 - (j : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj_le, sub_div, div_self hn0]
  have hnj0 : ((m + 1 - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_zpow : (j : ℝ) ^ ((j : ℤ) - 2) ≠ 0 := (zpow_pos (Nat.cast_pos.mpr hj) _).ne'
  have hn_zpow : ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) ≠ 0 := (zpow_pos hn_pos _).ne'
  have hexp : Real.exp (-(j : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hAn : (forestCount (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero _)
  have hchoose_nat : (m + 1) * m.choose j = (m + 1).choose j * (m + 1 - j) := by
    rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_right_eq]
  have hchoose :
      ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
        ((m + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ) := by
    exact_mod_cast hchoose_nat
  rw [markTau_def, shiftedKernelRatio_def, h1j_eq, kernelRatio_def, peelKernel_def,
    limitKernel_def, forestEgfTerm_def, normForestCount_def, Nat.add_sub_cancel]
  field_simp
  linear_combination (forestCount j : ℝ) * hchoose.symm

/-! ### Termwise adjacent-orbit comparison $2(n - 2) N_{\mathrm{adj}}(n) < 3 N_e(n)$ -/

private theorem two_mul_treeAdjFormula_eq {k : ℕ} (hk : 3 ≤ k) :
    2 * k * treeAdjFormula k = 3 * treeEdgeFormula k := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · rw [treeAdjFormula_three, treeEdgeFormula_of_three_le le_rfl]; norm_num
  · rw [treeAdjFormula_of_four_le hk4, treeEdgeFormula_of_three_le hk]
    have hpow : k * k ^ (k - 4) = k ^ (k - 3) := by
      have hsub : k - 4 + 1 = k - 3 := by omega
      rw [← hsub, pow_succ, mul_comm]
    calc 2 * k * (3 * k ^ (k - 4))
        = 6 * (k * k ^ (k - 4)) := by ring
      _ = 6 * k ^ (k - 3) := by rw [hpow]
      _ = 3 * (2 * k ^ (k - 3)) := by ring

/-- Termwise comparison $2(n - 2) N_{\mathrm{adj}}(n) < 3 N_e(n)$ for every $n \ge 3$, proved by
matching each $k \ge 3$ summand of `adjForestCount_recurrence` against the matched summand of
`edgeForestCount_recurrence` (ratio $(k - 2) / k < 1$) and keeping the positive $k = 2$ term. -/
theorem two_mul_sub_two_mul_adjForestCount_lt {n : ℕ} (hn : 3 ≤ n) :
    2 * (n - 2) * adjForestCount n < 3 * edgeForestCount n := by
  rw [adjForestCount_recurrence n, edgeForestCount_recurrence n]
  have hIcc : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [Nat.sub_self, Nat.choose_zero_right, treeEdgeFormula_two, one_mul]
  have hk2_pos : 0 < 3 * forestCount (n - 2) := mul_pos (by omega) (forestCount_pos (n - 2))
  have hterm_le : ∀ k ∈ Finset.Icc 3 n,
      2 * (n - 2) * ((n - 3).choose (k - 3) * treeAdjFormula k * forestCount (n - k)) ≤
        3 * ((n - 2).choose (k - 2) * treeEdgeFormula k * forestCount (n - k)) := by
    intro k hk
    obtain ⟨hk3, _⟩ := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hchoose : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
      Nat.add_one_mul_choose_eq m j
    have hsub_m : m + 3 - 2 = m + 1 ∧ m + 3 - 3 = m := by omega
    have hsub_j : j + 3 - 2 = j + 1 ∧ j + 3 - 3 = j := by omega
    rw [hsub_m.1, hsub_m.2, hsub_j.1, hsub_j.2]
    have hident :
        (j + 3) * (2 * (m + 1) * (m.choose j * treeAdjFormula (j + 3))) =
          (j + 1) * (3 * ((m + 1).choose (j + 1) * treeEdgeFormula (j + 3))) := by
      calc (j + 3) * (2 * (m + 1) * (m.choose j * treeAdjFormula (j + 3)))
          = ((m + 1) * m.choose j) * (2 * (j + 3) * treeAdjFormula (j + 3)) := by ring
        _ = ((m + 1).choose (j + 1) * (j + 1)) * (3 * treeEdgeFormula (j + 3)) := by
              rw [hchoose, two_mul_treeAdjFormula_eq hk3]
        _ = (j + 1) * (3 * ((m + 1).choose (j + 1) * treeEdgeFormula (j + 3))) := by ring
    have hle_coeff :
        2 * (m + 1) * (m.choose j * treeAdjFormula (j + 3)) ≤
          3 * ((m + 1).choose (j + 1) * treeEdgeFormula (j + 3)) := by
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < j + 3)
      rw [hident]
      exact Nat.mul_le_mul_right _ (by omega)
    calc 2 * (m + 1) * (m.choose j * treeAdjFormula (j + 3) * forestCount (m + 3 - (j + 3)))
        = (2 * (m + 1) * (m.choose j * treeAdjFormula (j + 3))) *
            forestCount (m + 3 - (j + 3)) := by ring
      _ ≤ (3 * ((m + 1).choose (j + 1) * treeEdgeFormula (j + 3))) *
            forestCount (m + 3 - (j + 3)) := Nat.mul_le_mul_right _ hle_coeff
      _ = 3 * ((m + 1).choose (j + 1) * treeEdgeFormula (j + 3) *
            forestCount (m + 3 - (j + 3))) := by ring
  have hsum_le := Finset.sum_le_sum hterm_le
  omega

end Papers.arxiv_2609_26134
