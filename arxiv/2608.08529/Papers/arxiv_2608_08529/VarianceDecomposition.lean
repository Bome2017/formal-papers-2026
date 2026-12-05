module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.ResolventVariance
public import Papers.arxiv_2608_08529.UpperTailMoments

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Efron–Stein Variance Decomposition and Leave-One-Out Proxies for BRGGs

This module sets up the Efron–Stein product decomposition over vertex coordinates `Fin n` and
joint edge state–weight coordinates `EdgeIdx n` for the BRGG sample space `BRGGSample n` and
establishes the basic `L²`, measurability, and off-event tail estimates supporting Theorem 2
(`\label{thm_var_est}`, `\eqref{sigma_loc_exp}`) of Ghurumuruhan Ganesan, *Maximum Spanning
Trees of Random Geometric Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`).

## Main declarations

* `Papers.arxiv_2608_08529.BRGGCoord`, `Papers.arxiv_2608_08529.coordMeas`,
  `Papers.arxiv_2608_08529.sampleToCoord`, `Papers.arxiv_2608_08529.coordToSample`,
  `Papers.arxiv_2608_08529.coordProj`,
  `Papers.arxiv_2608_08529.measurePreserving_sampleToCoord`,
  `Papers.arxiv_2608_08529.iIndepFun_coordProj`: measurable equivalence between `BRGGSample n`
  and the `(Fin n ⊕ EdgeIdx n)`-indexed product probability space.
* `Papers.arxiv_2608_08529.tauRemVertex`, `Papers.arxiv_2608_08529.tauRemEdge`,
  `Papers.arxiv_2608_08529.measurable_tauRemVertex`,
  `Papers.arxiv_2608_08529.measurable_tauRemEdge`: leave-one-out spanning-tree weight
  proxies under single-vertex and single-edge deletion.
* `Papers.arxiv_2608_08529.variance_maxTreeWeight_le_efronStein`: Efron–Stein variance
  upper bound separating vertex-location (`Fin n`) and edge-state/weight (`EdgeIdx n`) terms.
* `Papers.arxiv_2608_08529.eventTotXZ`, `Papers.arxiv_2608_08529.measurableSet_eventTot`,
  `Papers.arxiv_2608_08529.sq_sub_le_edgeCount_mul_sum_sq`,
  `Papers.arxiv_2608_08529.edgeCountMulSumSq`,
  `Papers.arxiv_2608_08529.integral_edgeCountMulSumSq_on_xz_compl_le`: product-integral
  decoupling and off-good-event quadratic majorants shared by Steps 1 and 2 of Theorem 2.

## Source correspondence

* Section 2 proof of Theorem 2 (`\label{thm_var_est}`, `\eqref{var_est_am}`--
  `\eqref{var_est_am_two}`, and leave-one-out proxy decompositions in Steps 1–2 of
  `max_wt_mst15.tex:693-763,829-875`).

## Formalization Notes

* None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Efron–Stein Coordinate Decomposition and Leave-One-Out Proxies -/

section EfronSteinSetup

/-- Coordinate types of the Efron–Stein product decomposition `Fin n ⊕ EdgeIdx n` for
`BRGGSample n`: vertex locations `Point2` on `Sum.inl u` and edge state–weight pairs
`Bool × ℝ` on `Sum.inr e`. -/
abbrev BRGGCoord (n : ℕ) : Fin n ⊕ EdgeIdx n → Type
  | Sum.inl _ => Point2
  | Sum.inr _ => Bool × ℝ

/-- Measurable space instance on each Efron–Stein coordinate `BRGGCoord n i`. -/
noncomputable instance instMeasurableSpaceBRGGCoord (n : ℕ) :
    ∀ i : Fin n ⊕ EdgeIdx n, MeasurableSpace (BRGGCoord n i)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace Point2)
  | Sum.inr _ => inferInstanceAs (MeasurableSpace (Bool × ℝ))

/-- Coordinate probability measures on `BRGGCoord n i` matching `brggMeasure n p μX μW`. -/
noncomputable def coordMeas (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ) :
    ∀ i : Fin n ⊕ EdgeIdx n, Measure (BRGGCoord n i)
  | Sum.inl _ => μX
  | Sum.inr _ => (bernoulliBoolMeasure p).prod μW

/-- Unfolding lemma for `coordMeas` on vertex coordinates. -/
@[simp]
theorem coordMeas_inl (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ) (u : Fin n) :
    coordMeas n p μX μW (Sum.inl u) = μX :=
  (rfl)

/-- Unfolding lemma for `coordMeas` on edge coordinates. -/
@[simp]
theorem coordMeas_inr (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ) (e : EdgeIdx n) :
    coordMeas n p μX μW (Sum.inr e) = (bernoulliBoolMeasure p).prod μW :=
  (rfl)

instance instIsProbabilityMeasureCoordMeas (n : ℕ) (p : ℝ) (μX : Measure Point2)
    (μW : Measure ℝ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    (i : Fin n ⊕ EdgeIdx n) : IsProbabilityMeasure (coordMeas n p μX μW i) := by
  cases i <;> [rw [coordMeas_inl]; rw [coordMeas_inr]] <;> infer_instance

/-- Measurable equivalence between `BRGGSample n` and the Efron–Stein product space
`∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i`. -/
noncomputable def sampleToCoord (n : ℕ) :
    BRGGSample n ≃ᵐ (∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) :=
  ((MeasurableEquiv.refl (Fin n → Point2)).prodCongr
    (MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (BRGGCoord n)).symm

/-- Inverse measurable equivalence from `∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i` to
`BRGGSample n`. -/
noncomputable def coordToSample (n : ℕ) :
    (∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) ≃ᵐ BRGGSample n :=
  (sampleToCoord n).symm

/-- Unfolding lemma for `coordToSample`. -/
theorem coordToSample_def (n : ℕ) : coordToSample n = (sampleToCoord n).symm := (rfl)

/-- Coordinate projection of `ω : BRGGSample n` onto `BRGGCoord n i`. -/
noncomputable def coordProj (n : ℕ) (i : Fin n ⊕ EdgeIdx n) (ω : BRGGSample n) :
    BRGGCoord n i :=
  sampleToCoord n ω i

/-- Unfolding lemma for `coordProj`. -/
theorem coordProj_def (n : ℕ) (i : Fin n ⊕ EdgeIdx n) (ω : BRGGSample n) :
    coordProj n i ω = sampleToCoord n ω i := (rfl)

@[simp]
theorem sampleToCoord_apply_inl (n : ℕ) (ω : BRGGSample n) (u : Fin n) :
    sampleToCoord n ω (Sum.inl u) = ω.1 u := (rfl)

@[simp]
theorem sampleToCoord_apply_inr (n : ℕ) (ω : BRGGSample n) (e : EdgeIdx n) :
    sampleToCoord n ω (Sum.inr e) = (ω.2.1 e, ω.2.2 e) := (rfl)

@[simp]
theorem coordToSample_apply (n : ℕ) (x : ∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) :
    coordToSample n x =
      (fun u ↦ x (Sum.inl u), fun e ↦ (x (Sum.inr e)).1, fun e ↦ (x (Sum.inr e)).2) := (rfl)

theorem coordToSample_sampleToCoord (n : ℕ) (ω : BRGGSample n) :
    coordToSample n (sampleToCoord n ω) = ω := (sampleToCoord n).left_inv ω

theorem sampleToCoord_coordToSample (n : ℕ) (x : ∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) :
    sampleToCoord n (coordToSample n x) = x := (sampleToCoord n).right_inv x

/-- `sampleToCoord n` pushes `brggMeasure n p μX μW` forward to `Measure.pi (coordMeas n p μX μW)`.
-/
theorem measurePreserving_sampleToCoord (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW] :
    MeasurePreserving (sampleToCoord n) (brggMeasure n p μX μW)
      (Measure.pi (coordMeas n p μX μW)) := by
  refine (measurePreserving_sumPiEquivProdPi_symm (coordMeas n p μX μW)).comp ?_
  rw [brggMeasure_def]
  exact (MeasurePreserving.id _).prod
    (measurePreserving_arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)
      (fun _ ↦ bernoulliBoolMeasure p) (fun _ ↦ μW)).symm

/-- The Efron–Stein coordinate projections `coordProj n i` are mutually independent under
`brggMeasure n p μX μW`. -/
theorem iIndepFun_coordProj (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW] :
    iIndepFun (coordProj n) (brggMeasure n p μX μW) := by
  have mp := measurePreserving_sampleToCoord n p μX μW
  have hmeas : ∀ i, AEMeasurable (coordProj n i) (brggMeasure n p μX μW) := fun i ↦
    ((measurable_pi_apply i).comp (sampleToCoord n).measurable).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).2 ?_
  rw [show (fun ω i ↦ coordProj n i ω) = sampleToCoord n from rfl, mp.map_eq]
  congr 1; funext i
  exact ((measurePreserving_eval (coordMeas n p μX μW) i).comp mp).map_eq.symm

/-- Leave-one-out proxy `τ_rem(u)` obtained by deleting vertex `u` from `brggGraph`. -/
noncomputable def tauRemVertex {n : ℕ} (r : ℝ) (u : Fin n) (ω : BRGGSample n) : ℝ :=
  maxSpanningTreeWeight (vertexDeletedGraph r ω.1 ω.2.1 {u})
    (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val))

/-- Unfolding lemma for `tauRemVertex`. -/
theorem tauRemVertex_def {n : ℕ} (r : ℝ) (u : Fin n) (ω : BRGGSample n) :
    tauRemVertex r u ω =
      maxSpanningTreeWeight (vertexDeletedGraph r ω.1 ω.2.1 {u})
        (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) := (rfl)

/-- Leave-one-out proxy `τ_rem(e₀)` obtained by deleting edge `e₀` from `brggGraph`. -/
noncomputable def tauRemEdge {n : ℕ} (r : ℝ) (e₀ : EdgeIdx n) (ω : BRGGSample n) : ℝ :=
  maxSpanningTreeWeight (deleteEdge (brggGraph r ω.1 ω.2.1) e₀.1) (edgeWeight ω.2.2)

/-- Unfolding lemma for `tauRemEdge`. -/
theorem tauRemEdge_def {n : ℕ} (r : ℝ) (e₀ : EdgeIdx n) (ω : BRGGSample n) :
    tauRemEdge r e₀ ω =
      maxSpanningTreeWeight (deleteEdge (brggGraph r ω.1 ω.2.1) e₀.1) (edgeWeight ω.2.2) := (rfl)

private lemma measurable_graphWeight_pullback {n : ℕ} {V : Type*} [Finite V]
    (A : SimpleGraph V) (φ : Sym2 V → Sym2 (Fin n)) :
    Measurable fun ω : BRGGSample n ↦ graphWeight A (fun e ↦ edgeWeight ω.2.2 (φ e)) := by
  classical
  have := Fintype.ofFinite V
  simp_rw [graphWeight_eq_sum_edgeFinset]
  refine Finset.measurable_sum _ fun e _ ↦ ?_
  by_cases hd : ¬ (φ e).IsDiag
  · rw [show (fun ω : BRGGSample n ↦ edgeWeight ω.2.2 (φ e)) = fun ω ↦ ω.2.2 ⟨φ e, hd⟩ from
      funext fun ω ↦ by rw [edgeWeight_def, dite_eq_left hd]]
    exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  · rw [show (fun ω : BRGGSample n ↦ edgeWeight ω.2.2 (φ e)) = fun _ ↦ 0 from
      funext fun ω ↦ by rw [edgeWeight_def, dite_eq_right hd]]
    exact measurable_const

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.sup' hs (fun i ↦ f i a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @cons i₀ t hi₀ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf i₀ (Finset.mem_cons_self _ _)
    · rw [show (fun a ↦ (Finset.cons i₀ t hi₀).sup' hs (fun i ↦ f i a)) =
          fun a ↦ max (f i₀ a) (t.sup' ht (fun i ↦ f i a)) from
        funext fun _ ↦ Finset.sup'_cons ht _]
      exact (hf i₀ (Finset.mem_cons_self _ _)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_maxSpanningTreeWeight_of_graph {n : ℕ} {V : Type*} [Finite V]
    (r : ℝ) (Ψ : SimpleGraph (Fin n) → SimpleGraph V) (φ : Sym2 V → Sym2 (Fin n)) :
    Measurable fun ω : BRGGSample n ↦
      maxSpanningTreeWeight (Ψ (brggGraph r ω.1 ω.2.1))
        (fun e ↦ edgeWeight ω.2.2 (φ e)) := by
  classical
  have := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with _ | _
  · rw [show (fun ω : BRGGSample n ↦ maxSpanningTreeWeight (Ψ (brggGraph r ω.1 ω.2.1))
        (fun e ↦ edgeWeight ω.2.2 (φ e))) = fun _ ↦ (0 : ℝ) from funext fun _ ↦
      maxSpanningTreeWeight_eq_zero_of_subsingleton _ _ (by simp [Fintype.card_eq_zero])]
    exact measurable_const
  · have hH_meas : ∀ H : SimpleGraph V,
        MeasurableSet {ω : BRGGSample n | Ψ (brggGraph r ω.1 ω.2.1) = H} := fun H ↦
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        ((show @Measurable (SimpleGraph (Fin n)) (SimpleGraph V) ⊤ ⊤ Ψ from fun _ _ ↦ trivial).comp
          (measurable_brggGraph n r) (t := {H}) trivial)
    have hH_sup : ∀ H : SimpleGraph V,
        Measurable fun ω : BRGGSample n ↦
          maxSpanningTreeWeight H (fun e ↦ edgeWeight ω.2.2 (φ e)) := fun H ↦ by
      let cand : Finset (SimpleGraph V) := (Finset.univ : Finset (SimpleGraph V)).filter fun A ↦
        ∃ (C : H.ConnectedComponent) (T : SimpleGraph C.supp),
          isLargestComponent H C ∧ T.IsTree ∧ T ≤ H.induce C.supp ∧
            A = T.map (Function.Embedding.subtype _)
      obtain ⟨C₀, hC₀⟩ := exists_isLargestComponent H
      obtain ⟨T₀, hT₀H, hT₀⟩ := C₀.connected_toSimpleGraph.exists_isTree_le
      have hcand_ne : cand.Nonempty := ⟨T₀.map (Function.Embedding.subtype _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, C₀, T₀, hC₀, hT₀, hT₀H, rfl⟩⟩
      let val (A : SimpleGraph V) (ω : BRGGSample n) : ℝ :=
        graphWeight A (fun e ↦ edgeWeight ω.2.2 (φ e))
      rw [show (fun ω : BRGGSample n ↦ maxSpanningTreeWeight H (fun e ↦ edgeWeight ω.2.2 (φ e))) =
          fun ω ↦ cand.sup' hcand_ne (fun A ↦ val A ω) from funext fun ω ↦ by
        rw [maxSpanningTreeWeight_def]
        refine le_antisymm (csSup_le ⟨val (T₀.map (Function.Embedding.subtype _)) ω,
            C₀, T₀, hC₀, hT₀, hT₀H, rfl⟩ ?_) (Finset.sup'_le hcand_ne _ fun A hA ↦ ?_)
        · rintro x ⟨C, T, hC, hT, hTH, rfl⟩
          exact Finset.le_sup' (fun A ↦ val A ω)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, T, hC, hT, hTH, rfl⟩)
        · obtain ⟨C, T, hC, hT, hTH, rfl⟩ := (Finset.mem_filter.mp hA).2
          exact le_csSup ⟨cand.sup' hcand_ne (fun A ↦ val A ω), by
            rintro x ⟨C', T', hC', hT', hTH', rfl⟩
            exact Finset.le_sup' (fun A ↦ val A ω)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C', T', hC', hT', hTH', rfl⟩)⟩
            ⟨C, T, hC, hT, hTH, rfl⟩]
      exact measurable_finset_sup' cand hcand_ne _ fun A _ ↦ measurable_graphWeight_pullback A φ
    rw [show (fun ω : BRGGSample n ↦ maxSpanningTreeWeight (Ψ (brggGraph r ω.1 ω.2.1))
          (fun e ↦ edgeWeight ω.2.2 (φ e))) = fun ω ↦ ∑ H : SimpleGraph V,
        if Ψ (brggGraph r ω.1 ω.2.1) = H then
          maxSpanningTreeWeight H (fun e ↦ edgeWeight ω.2.2 (φ e)) else 0 from funext fun ω ↦ by
      rw [Finset.sum_eq_single_of_mem (Ψ (brggGraph r ω.1 ω.2.1)) (Finset.mem_univ _),
        ite_eq_left rfl]
      intro H _ hne; exact ite_eq_right hne.symm]
    exact Finset.measurable_sum _ fun H _ ↦ Measurable.ite (hH_meas H) (hH_sup H) measurable_const

/-- `tauRemVertex r u` is measurable on `BRGGSample n`. -/
theorem measurable_tauRemVertex (n : ℕ) (r : ℝ) (u : Fin n) :
    Measurable (tauRemVertex (n := n) r u) :=
  measurable_maxSpanningTreeWeight_of_graph r (fun G ↦ G.induce {v : Fin n | v ∉ ({u} : Set _)})
    (Sym2.map Subtype.val)

/-- `tauRemEdge r e₀` is measurable on `BRGGSample n`. -/
theorem measurable_tauRemEdge (n : ℕ) (r : ℝ) (e₀ : EdgeIdx n) :
    Measurable (tauRemEdge (n := n) r e₀) :=
  measurable_maxSpanningTreeWeight_of_graph r (fun G ↦ deleteEdge G e₀.1) id

private lemma maxSpanningTreeWeight_congr {V : Type*} [Finite V] {G : SimpleGraph V}
    {w₁ w₂ : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w₁ e = w₂ e) :
    maxSpanningTreeWeight G w₁ = maxSpanningTreeWeight G w₂ :=
  le_antisymm (maxSpanningTreeWeight_mono_weight fun e he ↦ (hw e he).le)
    (maxSpanningTreeWeight_mono_weight fun e he ↦ (hw e he).symm.le)

/-- Under `∀ᵐ w ∂μW, 0 < w`, almost every BRGG sample has strictly positive edge weights on all
`e : EdgeIdx n`. -/
theorem ae_forall_pos_edgeWeight (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∀ᵐ ω ∂(brggMeasure n p μX μW), ∀ e : EdgeIdx n, 0 < ω.2.2 e := by
  rw [ae_all_iff]; intro e
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  rw [brggWMeasure_def] at mp
  exact ((MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
    (MeasureTheory.measurePreserving_snd.comp mp)).quasiMeasurePreserving.ae hpos

private lemma graphWeight_brggGraph_eq_sum {n : ℕ} (r : ℝ) (X : Fin n → Point2)
    (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ) :
    let _ := Classical.decRel (brggGraph r X Z).Adj
    graphWeight (brggGraph r X Z) (edgeWeight W) =
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X Z).edgeSet then W e else 0 := by
  classical
  dsimp only
  rw [graphWeight_eq_sum_edgeFinset]; symm; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (e : EdgeIdx n) _ ↦ e.1)
    (fun e he ↦ (brggGraph r X Z).mem_edgeFinset.mpr (Finset.mem_filter.mp he).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_) (fun e _ ↦ (edgeWeight_coe W e).symm)
  have heG := (brggGraph r X Z).mem_edgeFinset.mp he
  exact ⟨⟨e, (brggGraph r X Z).not_isDiag_of_mem_edgeSet heG⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heG⟩, rfl⟩

private lemma graphWeight_top_edgeWeight {n : ℕ} (W : EdgeIdx n → ℝ) :
    graphWeight (⊤ : SimpleGraph (Fin n)) (edgeWeight W) = ∑ e : EdgeIdx n, W e := by
  classical
  rw [graphWeight_eq_sum_edgeFinset, SimpleGraph.edgeFinset_top]; symm
  exact Finset.sum_bij (fun (e : EdgeIdx n) _ ↦ e.1) (fun e _ ↦ Set.mem_toFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, Set.mem_toFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
    (fun e _ ↦ (edgeWeight_coe W e).symm)

/-- Nonnegativity of `tauRemVertex r u ω` when all edge weights are nonnegative. -/
theorem tauRemVertex_nonneg {n : ℕ} {r : ℝ} {u : Fin n} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) : 0 ≤ tauRemVertex r u ω :=
  tauRemVertex_def r u ω ▸ maxSpanningTreeWeight_nonneg fun _ _ ↦ edgeWeight_nonneg hW _

/-- `tauRemVertex r u ω` is bounded above by the total edge weight of `brggGraph`. -/
theorem tauRemVertex_le_graphWeight {n : ℕ} {r : ℝ} {u : Fin n} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) :
    tauRemVertex r u ω ≤ graphWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2) := by
  rw [tauRemVertex_def]
  have h1 := maxSpanningTreeWeight_le_graphWeight (G := vertexDeletedGraph r ω.1 ω.2.1 {u})
    (w := fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) fun e _ ↦ edgeWeight_nonneg hW _
  have hmap := graphWeight_map_embedding (vertexDeletedGraph r ω.1 ω.2.1 {u})
    (Function.Embedding.subtype _) (edgeWeight ω.2.2)
  simp only [Function.Embedding.coe_subtype] at hmap; rw [← hmap] at h1
  exact h1.trans (graphWeight_le_of_le (map_le_iff_le_comap.mpr le_rfl)
    fun e _ ↦ edgeWeight_nonneg hW e)

/-- Nonnegativity of `tauRemEdge r e₀ ω` when all edge weights are nonnegative. -/
theorem tauRemEdge_nonneg {n : ℕ} {r : ℝ} {e₀ : EdgeIdx n} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) : 0 ≤ tauRemEdge r e₀ ω :=
  tauRemEdge_def r e₀ ω ▸ maxSpanningTreeWeight_nonneg fun _ _ ↦ edgeWeight_nonneg hW _

/-- `tauRemEdge r e₀ ω` is bounded above by the total edge weight of `brggGraph`. -/
theorem tauRemEdge_le_graphWeight {n : ℕ} {r : ℝ} {e₀ : EdgeIdx n} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) :
    tauRemEdge r e₀ ω ≤ graphWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2) := by
  rw [tauRemEdge_def]
  exact (maxSpanningTreeWeight_le_graphWeight (G := deleteEdge (brggGraph r ω.1 ω.2.1) e₀.1)
      (w := edgeWeight ω.2.2) fun e _ ↦ edgeWeight_nonneg hW _).trans
    (graphWeight_le_of_le (deleteEdge_le _ _) fun e _ ↦ edgeWeight_nonneg hW e)

/-- For nonnegative weights `W`, the total weight of any `G : SimpleGraph (Fin n)` is bounded above
by `∑ e : EdgeIdx n, W e`. -/
theorem graphWeight_le_sum_edgeWeight {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : EdgeIdx n → ℝ} (hW : ∀ e, 0 ≤ W e) :
    graphWeight G (edgeWeight W) ≤ ∑ e : EdgeIdx n, W e :=
  (graphWeight_le_of_le le_top fun e _ ↦ edgeWeight_nonneg hW e).trans_eq
    (graphWeight_top_edgeWeight W)

/-- Each squared edge weight `ω ↦ (ω.2.2 e) ^ 2` is integrable under `brggMeasure n p μX μW`
whenever `w ↦ w ^ 2` is `μW`-integrable. -/
theorem integrable_coord_sq (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW) (e : EdgeIdx n) :
    Integrable (fun ω : BRGGSample n ↦ (ω.2.2 e) ^ 2) (brggMeasure n p μX μW) := by
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  rw [brggWMeasure_def] at mp
  exact (((MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).comp
    (MeasureTheory.measurePreserving_snd.comp mp)).integrable_comp hsq.aestronglyMeasurable).mpr hsq

/-- Any measurable `f : BRGGSample n → ℝ` dominated between `0` and `∑ e : EdgeIdx n, ω.2.2 e`
for nonnegative weights belongs to `L²(brggMeasure n p μX μW)`. -/
theorem memLp_two_of_le_sum_edgeWeight {n : ℕ} {p : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    {f : BRGGSample n → ℝ} (hf : Measurable f)
    (hbound : ∀ ω : BRGGSample n, (∀ e, 0 ≤ ω.2.2 e) → 0 ≤ f ω ∧ f ω ≤ ∑ e : EdgeIdx n, ω.2.2 e) :
    MemLp f 2 (brggMeasure n p μX μW) := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
  have hmaj : Integrable (fun ω : BRGGSample n ↦
      (Fintype.card (EdgeIdx n) : ℝ) * ∑ e : EdgeIdx n, (ω.2.2 e) ^ 2)
      (brggMeasure n p μX μW) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
      integrable_coord_sq n p μX μW hsq e).const_mul _
  refine hmaj.mono (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_forall_pos_edgeWeight n p μX μW hpos] with ω hW
  have hfb := hbound ω fun e ↦ (hW e).le
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (EdgeIdx n)))
    (f := fun e ↦ ω.2.2 e)
  rw [Finset.card_univ] at hcs
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact (sq_le_sq' (by linarith [hfb.1]) hfb.2).trans hcs

private lemma tauRemVertex_coordToSample_update {n : ℕ} (r : ℝ) (u : Fin n)
    (x : ∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) (y : BRGGCoord n (Sum.inl u)) :
    tauRemVertex r u (coordToSample n (Function.update x (Sum.inl u) y)) =
      tauRemVertex r u (coordToSample n x) := by
  rw [tauRemVertex_def, tauRemVertex_def]
  let ω₁ := coordToSample n (Function.update x (Sum.inl u) y)
  let ω₂ := coordToSample n x
  have hG : vertexDeletedGraph r ω₁.1 ω₁.2.1 {u} = vertexDeletedGraph r ω₂.1 ω₂.2.1 {u} := by
    ext a b
    simp only [vertexDeletedGraph_adj, brggGraph_adj, ω₁, ω₂, coordToSample_apply,
      Function.update_of_ne (fun h ↦ a.2 (Sum.inl.inj h)),
      Function.update_of_ne (fun h ↦ b.2 (Sum.inl.inj h))]
    simp
  rw [hG, show ω₁.2.2 = ω₂.2.2 from funext fun _ ↦ by simp [ω₁, ω₂]]

private lemma tauRemEdge_coordToSample_update {n : ℕ} (r : ℝ) (e₀ : EdgeIdx n)
    (x : ∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) (y : BRGGCoord n (Sum.inr e₀)) :
    tauRemEdge r e₀ (coordToSample n (Function.update x (Sum.inr e₀) y)) =
      tauRemEdge r e₀ (coordToSample n x) := by
  rw [tauRemEdge_def, tauRemEdge_def]
  let ω₁ := coordToSample n (Function.update x (Sum.inr e₀) y)
  let ω₂ := coordToSample n x
  have hG : deleteEdge (brggGraph r ω₁.1 ω₁.2.1) e₀.1 =
      deleteEdge (brggGraph r ω₂.1 ω₂.2.1) e₀.1 := by
    ext a b
    simp only [deleteEdge_adj, brggGraph_adj, ω₁, ω₂, coordToSample_apply]
    simp_rw [show ∀ v : Fin n, Function.update x (Sum.inr e₀) y (Sum.inl v) = x (Sum.inl v) from
      fun _ ↦ by simp]
    refine and_congr_left fun hne_e ↦ exists_congr fun hab ↦ and_congr_right fun _ ↦ ?_
    have hne : (⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩ : EdgeIdx n) ≠ e₀ :=
      fun h ↦ hne_e (congrArg Subtype.val h)
    rw [Function.update_of_ne (fun h ↦ hne (Sum.inr.inj h))]
  rw [hG]
  refine maxSpanningTreeWeight_congr fun e he ↦ ?_
  rw [edgeSet_deleteEdge, Set.mem_sdiff, Set.mem_singleton_iff] at he
  let e' : EdgeIdx n := ⟨e, (deleteEdge (brggGraph r ω₂.1 ω₂.2.1) e₀.1).not_isDiag_of_mem_edgeSet
    (by rwa [edgeSet_deleteEdge])⟩
  have hne : e' ≠ e₀ := fun h ↦ he.2 (congrArg Subtype.val h)
  change edgeWeight ω₁.2.2 e'.1 = edgeWeight ω₂.2.2 e'.1
  rw [edgeWeight_coe, edgeWeight_coe]
  simp only [ω₁, ω₂, coordToSample_apply, Function.update_of_ne (fun h ↦ hne (Sum.inr.inj h))]

/-- Efron–Stein variance decomposition for `maxTreeWeight r` over vertex locations `Fin n` and
joint edge state–weight pairs `EdgeIdx n`. -/
theorem variance_maxTreeWeight_le_efronStein {n : ℕ} {r p C x₀ s : ℝ} (hs : 2 < s)
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hreg : IsTailRegular μW C x₀ s) :
    Var[maxTreeWeight (n := n) r; brggMeasure n p μX μW] ≤
      (∑ u : Fin n,
        ∫ ω, (maxTreeWeight r ω - tauRemVertex r u ω) ^ 2 ∂(brggMeasure n p μX μW)) +
      (∑ e₀ : EdgeIdx n,
        ∫ ω, (maxTreeWeight r ω - tauRemEdge r e₀ ω) ^ 2 ∂(brggMeasure n p μX μW)) := by
  classical
  let P := brggMeasure n p μX μW
  have hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW := hreg.integrable_sq hpos hs
  let f : (∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) → ℝ := fun x ↦
    maxTreeWeight r (coordToSample n x)
  let g : (Fin n ⊕ EdgeIdx n) → (∀ i : Fin n ⊕ EdgeIdx n, BRGGCoord n i) → ℝ
    | Sum.inl u => fun x ↦ tauRemVertex r u (coordToSample n x)
    | Sum.inr e₀ => fun x ↦ tauRemEdge r e₀ (coordToSample n x)
  have hf_meas : Measurable f := (measurable_maxTreeWeight n r).comp (coordToSample n).measurable
  have hg_meas : ∀ j : Fin n ⊕ EdgeIdx n, Measurable (g j) := fun j ↦ by
    cases j with
    | inl u => exact (measurable_tauRemVertex n r u).comp (coordToSample n).measurable
    | inr e₀ => exact (measurable_tauRemEdge n r e₀).comp (coordToSample n).measurable
  have hg_indep : ∀ j x y, g j (Function.update x j y) = g j x := fun j x y ↦ by
    cases j with
    | inl u => exact tauRemVertex_coordToSample_update r u x y
    | inr e₀ => exact tauRemEdge_coordToSample_update r e₀ x y
  have hf_comp : (fun ω : BRGGSample n ↦ f (fun i ↦ coordProj n i ω)) = maxTreeWeight r :=
    funext fun ω ↦ congrArg (maxTreeWeight r) (coordToSample_sampleToCoord n ω)
  have hg_inl : ∀ (u : Fin n) (ω : BRGGSample n),
      g (Sum.inl u) (fun i ↦ coordProj n i ω) = tauRemVertex r u ω := fun u ω ↦
    congrArg (tauRemVertex r u) (coordToSample_sampleToCoord n ω)
  have hg_inr : ∀ (e₀ : EdgeIdx n) (ω : BRGGSample n),
      g (Sum.inr e₀) (fun i ↦ coordProj n i ω) = tauRemEdge r e₀ ω := fun e₀ ω ↦
    congrArg (tauRemEdge r e₀) (coordToSample_sampleToCoord n ω)
  have hLf : MemLp (fun ω ↦ f (fun i ↦ coordProj n i ω)) 2 P :=
    hf_comp ▸ memLp_two_of_le_sum_edgeWeight hpos hsq (measurable_maxTreeWeight n r) fun ω hW ↦
      ⟨maxTreeWeight_nonneg hW, maxTreeWeight_le_sum_edgeWeight hW⟩
  have hLg : ∀ j : Fin n ⊕ EdgeIdx n, MemLp (fun ω ↦ g j (fun i ↦ coordProj n i ω)) 2 P := by
    rintro (u | e₀)
    · rw [show (fun ω ↦ g (Sum.inl u) (fun i ↦ coordProj n i ω)) = tauRemVertex r u from
        funext (hg_inl u)]
      exact memLp_two_of_le_sum_edgeWeight hpos hsq (measurable_tauRemVertex n r u) fun ω hW ↦
        ⟨tauRemVertex_nonneg hW,
          (tauRemVertex_le_graphWeight hW).trans (graphWeight_le_sum_edgeWeight hW)⟩
    · rw [show (fun ω ↦ g (Sum.inr e₀) (fun i ↦ coordProj n i ω)) = tauRemEdge r e₀ from
        funext (hg_inr e₀)]
      exact memLp_two_of_le_sum_edgeWeight hpos hsq (measurable_tauRemEdge n r e₀) fun ω hW ↦
        ⟨tauRemEdge_nonneg hW,
          (tauRemEdge_le_graphWeight hW).trans (graphWeight_le_sum_edgeWeight hW)⟩
  have hmeas_coord : ∀ i, AEMeasurable (coordProj n i) P := fun i ↦
    ((measurable_pi_apply i).comp (sampleToCoord n).measurable).aemeasurable
  have hes := ProbabilityTheory.variance_le_sum_integral_sub_sq_efronStein
    hmeas_coord (iIndepFun_coordProj n p μX μW) hf_meas hLf hg_meas hg_indep hLg
  rw [Fintype.sum_sum_type] at hes
  simpa only [show ∀ ω, f (fun i ↦ coordProj n i ω) = maxTreeWeight r ω from
    fun ω ↦ congrFun hf_comp ω, hg_inl, hg_inr] using hes

end EfronSteinSetup

/-! ### 2. Product-Integral Decoupling, Events, and Off-Event Quadratic Majorants -/

section ProductIntegralsAndEvents

/-- Product integral factorization decoupling `(X, Z)` from edge weights `W` under
`brggMeasure n p μX μW`. -/
theorem integral_xz_mul_weight (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    (f : (Fin n → Point2) × (EdgeIdx n → Bool) → ℝ) (g : (EdgeIdx n → ℝ) → ℝ) :
    ∫ ω : BRGGSample n, f (ω.1, ω.2.1) * g ω.2.2 ∂(brggMeasure n p μX μW) =
      (∫ xz, f xz ∂(brggXZMeasure n p μX)) * (∫ W, g W ∂(brggWMeasure n μW)) := by
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  exact (mp.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding
    (fun q ↦ f q.1 * g q.2)).trans (integral_prod_mul f g)

/-- Marginal second moment `∫ W, (W e) ^ 2 ∂(brggWMeasure n μW) = ∫ w, w ^ 2 ∂μW`. -/
theorem integral_brggW_eval_sq (n : ℕ) (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (e : EdgeIdx n) :
    ∫ W : EdgeIdx n → ℝ, (W e) ^ 2 ∂(brggWMeasure n μW) = ∫ w, w ^ 2 ∂μW := by
  have mp := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e
  rw [brggWMeasure_def]
  have h := integral_map (φ := Function.eval e) (μ := Measure.pi fun _ : EdgeIdx n ↦ μW)
    mp.measurable.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable
  rw [mp.map_eq] at h; exact h.symm

/-- `(X, Z)`-projection of `eventTot r hr0 hr1 ε₁ ε₂ Vdel`. -/
def eventTotXZ {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) : Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
  {xz | (xz.1, xz.2, fun _ ↦ (0 : ℝ)) ∈ eventTot r hr0 hr1 ε₁ ε₂ Vdel}

/-- Unfolding lemma for `eventTotXZ`. -/
theorem eventTotXZ_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) :
    eventTotXZ r hr0 hr1 ε₁ ε₂ Vdel =
      {xz | (xz.1, xz.2, fun _ ↦ (0 : ℝ)) ∈ eventTot r hr0 hr1 ε₁ ε₂ Vdel} := (rfl)

/-- `eventTot r hr0 hr1 ε₁ ε₂ Vdel` equals the `(X, Z)` preimage of `eventTotXZ`. -/
theorem eventTot_eq_preimage_xz {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) :
    eventTot r hr0 hr1 ε₁ ε₂ Vdel =
      {ω : BRGGSample n | (ω.1, ω.2.1) ∈ eventTotXZ r hr0 hr1 ε₁ ε₂ Vdel} := by
  ext ω
  simp only [eventTotXZ, mem_eventTot, mem_eventVert, mem_eventCon, mem_eventCross,
    Set.mem_ofPred_eq]

/-- Measurability of `eventTotXZ r hr0 hr1 ε₁ ε₂ Vdel`. -/
theorem measurableSet_eventTot_xz {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) :
    MeasurableSet (eventTotXZ (n := n) r hr0 hr1 ε₁ ε₂ Vdel) := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have heq : eventTotXZ (n := n) r hr0 hr1 ε₁ ε₂ Vdel =
      ((⋂ v : Fin n, (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ xz.1 v) ⁻¹' unitSquare) ∩
       (⋂ idx : Fin (k * k), {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
         ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx xz.1 : ℝ) ∧
           (cellCount Vdel k hk idx xz.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2})) ∩
      {xz | ∀ idx : Fin (k * k), (cellSubgraph r xz.1 xz.2 Vdel k hk idx).Connected} ∩
      {xz | ∀ j : Fin (k * k - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (xz.1 u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (xz.1 v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r xz.1 xz.2 Vdel).Adj u v} := by
    ext xz
    simp only [eventTotXZ, mem_eventTot, mem_eventVert, mem_eventCon, mem_eventCross,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  refine (((MeasurableSet.iInter fun v : Fin n ↦ ((measurable_pi_apply v).comp measurable_fst)
    measurableSet_unitSquare).inter (MeasurableSet.iInter fun idx ↦ ?_)).inter
    (measurableSet_eventCon_xz r hr0 hr1 Vdel)).inter (measurableSet_eventCross_xz r hr0 hr1 Vdel)
  have hm : Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
      (cellCount Vdel k hk idx xz.1 : ℝ) :=
    measurable_from_top.comp ((measurable_cellCount Vdel k hk idx).comp measurable_fst)
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- Measurability of `eventTot r hr0 hr1 ε₁ ε₂ Vdel`. -/
theorem measurableSet_eventTot {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) :
    MeasurableSet (eventTot (n := n) r hr0 hr1 ε₁ ε₂ Vdel) := by
  rw [eventTot_eq_preimage_xz]
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    (measurableSet_eventTot_xz r hr0 hr1 ε₁ ε₂ Vdel)

/-- Cauchy–Schwarz upper bound `(a - b) ^ 2 ≤ m_G * ∑_{e ∈ G} W(e) ^ 2` for any quantities
`a, b ∈ [0, graphWeight (brggGraph r X Z) (edgeWeight W)]`. -/
theorem sq_sub_le_edgeCount_mul_sum_sq {n : ℕ} {r : ℝ} {X : Fin n → Point2}
    {Z : EdgeIdx n → Bool} {W : EdgeIdx n → ℝ} (hW : ∀ e, 0 ≤ W e)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ graphWeight (brggGraph r X Z) (edgeWeight W))
    (hb0 : 0 ≤ b) (hb : b ≤ graphWeight (brggGraph r X Z) (edgeWeight W)) :
    let _ := Classical.decRel (brggGraph r X Z).Adj
    (a - b) ^ 2 ≤ (edgeCount r X Z : ℝ) *
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r X Z).edgeSet then (W e) ^ 2 else 0 := by
  classical
  dsimp only
  let M : ℝ := graphWeight (brggGraph r X Z) (edgeWeight W)
  have hM0 : 0 ≤ M := graphWeight_nonneg fun e _ ↦ edgeWeight_nonneg hW e
  have hsq : (a - b) ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hM0, abs_le]; exact ⟨by linarith, by linarith⟩)
  let F : Finset (EdgeIdx n) :=
    Finset.univ.filter fun e : EdgeIdx n ↦ e.1 ∈ (brggGraph r X Z).edgeSet
  have hM_eq : M = ∑ e ∈ F, W e := by
    rw [show M = graphWeight (brggGraph r X Z) (edgeWeight W) from rfl,
      graphWeight_brggGraph_eq_sum, ← Finset.sum_filter]
  have hcs := sq_sum_le_card_mul_sum_sq (s := F) (f := W)
  rw [← hM_eq, card_filter_edgeSet_eq_edgeCount r X Z, Finset.sum_filter] at hcs
  exact hsq.trans hcs

/-- `(X, Z)` event that edge `e : EdgeIdx n` is open in `brggGraph r xz.1 xz.2`. -/
def edgeInXZ {n : ℕ} (r : ℝ) (e : EdgeIdx n) :
    Set ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
  {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet}

/-- Unfolding lemma for `edgeInXZ`. -/
theorem edgeInXZ_def {n : ℕ} (r : ℝ) (e : EdgeIdx n) :
    edgeInXZ r e = {xz | e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet} := (rfl)

/-- Membership characterization for `edgeInXZ`. -/
@[simp]
theorem mem_edgeInXZ {n : ℕ} (r : ℝ) (e : EdgeIdx n)
    (xz : (Fin n → Point2) × (EdgeIdx n → Bool)) :
    xz ∈ edgeInXZ r e ↔ e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet := Iff.rfl

/-- Measurability of `edgeInXZ r e`. -/
theorem measurableSet_edgeInXZ {n : ℕ} (r : ℝ) (e : EdgeIdx n) :
    MeasurableSet (edgeInXZ r e) :=
  measurableSet_mem_brggGraph_edgeSet_xz r e

/-- Sum of `edgeInXZ r e` indicators equals `edgeCount r xz.1 xz.2`. -/
theorem sum_edgeInXZ_indicator_eq_edgeCount {n : ℕ} (r : ℝ)
    (xz : (Fin n → Point2) × (EdgeIdx n → Bool)) :
    (∑ e : EdgeIdx n, (edgeInXZ r e).indicator (fun _ ↦ (1 : ℝ)) xz) =
      (edgeCount r xz.1 xz.2 : ℝ) := by
  classical
  rw [← card_filter_edgeSet_eq_edgeCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.1 ∈ (brggGraph r xz.1 xz.2).edgeSet
  · rw [Set.indicator_of_mem (show xz ∈ edgeInXZ r e from he), ite_eq_left he, Nat.cast_one]
  · rw [Set.indicator_of_notMem (show xz ∉ edgeInXZ r e from he), ite_eq_right he, Nat.cast_zero]

/-- Measurability of `xz ↦ (edgeCount r xz.1 xz.2 : ℝ)` on `(X, Z)` space. -/
theorem measurable_edgeCount_xz_real (n : ℕ) (r : ℝ) :
    Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ (edgeCount r xz.1 xz.2 : ℝ) := by
  rw [show (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ (edgeCount r xz.1 xz.2 : ℝ)) =
      fun xz ↦ ∑ e : EdgeIdx n, (edgeInXZ r e).indicator (fun _ ↦ (1 : ℝ)) xz from
    funext fun xz ↦ (sum_edgeInXZ_indicator_eq_edgeCount r xz).symm]
  exact Finset.measurable_sum Finset.univ fun e _ ↦
    measurable_const.indicator (measurableSet_mem_brggGraph_edgeSet_xz r e)

/-- Measurability of `ω ↦ (edgeCount r ω.1 ω.2.1 : ℝ)` on `BRGGSample n`. -/
theorem measurable_edgeCount_real (n : ℕ) (r : ℝ) :
    Measurable fun ω : BRGGSample n ↦ (edgeCount r ω.1 ω.2.1 : ℝ) := by
  have hcomp : (fun ω : BRGGSample n ↦ (edgeCount r ω.1 ω.2.1 : ℝ)) =
      (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ (edgeCount r xz.1 xz.2 : ℝ)) ∘
        fun ω : BRGGSample n ↦ (ω.1, ω.2.1) := rfl
  rw [hcomp]
  exact (measurable_edgeCount_xz_real n r).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- Off-good-event Cauchy–Schwarz quadratic majorant `m_G * ∑_{e ∈ G} W(e) ^ 2`. -/
noncomputable def edgeCountMulSumSq {n : ℕ} (r : ℝ) (ω : BRGGSample n) : ℝ :=
  let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
  (edgeCount r ω.1 ω.2.1 : ℝ) *
    ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then (ω.2.2 e) ^ 2 else 0

/-- Unfolding lemma for `edgeCountMulSumSq`. -/
theorem edgeCountMulSumSq_def {n : ℕ} (r : ℝ) (ω : BRGGSample n) :
    edgeCountMulSumSq r ω =
      (let _ := Classical.decRel (brggGraph r ω.1 ω.2.1).Adj
       (edgeCount r ω.1 ω.2.1 : ℝ) *
         ∑ e : EdgeIdx n,
           if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then (ω.2.2 e) ^ 2 else 0) := (rfl)

/-- Cauchy–Schwarz majorant `(a - b) ^ 2 ≤ edgeCountMulSumSq r ω` for nonnegative quantities
bounded by total graph weight. -/
theorem sq_sub_le_edgeCountMulSumSq {n : ℕ} {r : ℝ} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ graphWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2))
    (hb0 : 0 ≤ b) (hb : b ≤ graphWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2)) :
    (a - b) ^ 2 ≤ edgeCountMulSumSq r ω :=
  edgeCountMulSumSq_def r ω ▸ sq_sub_le_edgeCount_mul_sum_sq hW ha0 ha hb0 hb

/-- Nonnegativity of `edgeCountMulSumSq r ω`. -/
theorem edgeCountMulSumSq_nonneg {n : ℕ} (r : ℝ) (ω : BRGGSample n) :
    0 ≤ edgeCountMulSumSq r ω := by
  classical
  dsimp only [edgeCountMulSumSq]
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity)

/-- Integrability of `edgeCountMulSumSq r` whenever `w ↦ w ^ 2` is `μW`-integrable. -/
theorem integrable_edgeCountMulSumSq {n : ℕ} {r p : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW) :
    Integrable (edgeCountMulSumSq (n := n) r) (brggMeasure n p μX μW) := by
  classical
  have hm_sum : Measurable fun ω : BRGGSample n ↦
      ∑ e : EdgeIdx n, if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then (ω.2.2 e) ^ 2 else 0 :=
    Finset.measurable_sum Finset.univ fun e _ ↦
      Measurable.ite (measurableSet_mem_brggGraph_edgeSet r e)
        (((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)).pow_const 2)
        measurable_const
  have hmaj : Integrable (fun ω : BRGGSample n ↦ (n : ℝ) ^ 2 * ∑ e : EdgeIdx n, (ω.2.2 e) ^ 2)
      (brggMeasure n p μX μW) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦
      integrable_coord_sq n p μX μW hsq e).const_mul _
  refine hmaj.mono ((measurable_edgeCount_real n r).mul hm_sum).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have h_ec : (edgeCount r ω.1 ω.2.1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast edgeCount_le_sq r ω.1 ω.2.1
  have hsum_le : (∑ e : EdgeIdx n,
      if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then (ω.2.2 e) ^ 2 else 0) ≤
      ∑ e : EdgeIdx n, (ω.2.2 e) ^ 2 :=
    Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hsum_nn : 0 ≤ ∑ e : EdgeIdx n,
      if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then (ω.2.2 e) ^ 2 else 0 :=
    Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity
  rw [Real.norm_of_nonneg (edgeCountMulSumSq_nonneg r ω),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact mul_le_mul h_ec hsum_le hsum_nn (sq_nonneg _)

/-- Integral bound for `edgeCountMulSumSq r` on the complement of any `(X, Z)`-determined event
`E = {ω | (ω.1, ω.2.1) ∈ E_xz}`: at most `n ^ 4 * 𝔼[W ^ 2] * P(Eᶜ)`. -/
theorem integral_edgeCountMulSumSq_on_xz_compl_le {n : ℕ} {r p : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hsq : Integrable (fun w : ℝ ↦ w ^ 2) μW)
    {E_xz : Set ((Fin n → Point2) × (EdgeIdx n → Bool))} (hEm : MeasurableSet E_xz) :
    let P := brggMeasure n p μX μW
    let E : Set (BRGGSample n) := {ω | (ω.1, ω.2.1) ∈ E_xz}
    ∫ ω in Eᶜ, edgeCountMulSumSq r ω ∂P ≤ (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * P.real Eᶜ := by
  classical
  intro P E
  have hEm' : MeasurableSet E := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hEm
  have hint_e : ∀ e : EdgeIdx n, Integrable (Eᶜ.indicator fun ω : BRGGSample n ↦ (ω.2.2 e) ^ 2) P :=
    fun e ↦ (integrable_coord_sq n p μX μW hsq e).indicator hEm'.compl
  have hint1 : ∫ ω in Eᶜ, edgeCountMulSumSq r ω ∂P ≤
      (n : ℝ) ^ 2 * ∑ e : EdgeIdx n, ∫ ω, Eᶜ.indicator (fun ω ↦ (ω.2.2 e) ^ 2) ω ∂P := by
    rw [← integral_indicator hEm'.compl]
    refine (integral_mono ((integrable_edgeCountMulSumSq hsq).indicator hEm'.compl)
      ((MeasureTheory.integrable_finsetSum Finset.univ fun e _ ↦ hint_e e).const_mul ((n : ℝ) ^ 2))
      fun ω ↦ ?_).trans_eq ?_
    · by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω]; simp_rw [Set.indicator_of_mem hω]
        have h_ec : (edgeCount r ω.1 ω.2.1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast edgeCount_le_sq r ω.1 ω.2.1
        have hsum_le : (∑ e : EdgeIdx n,
            if e.1 ∈ (brggGraph r ω.1 ω.2.1).edgeSet then (ω.2.2 e) ^ 2 else 0) ≤
            ∑ e : EdgeIdx n, (ω.2.2 e) ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
        exact mul_le_mul h_ec hsum_le
          (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun e _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    · rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun e _ ↦ hint_e e]
  have hfac : ∀ e : EdgeIdx n, ∫ ω, Eᶜ.indicator (fun ω ↦ (ω.2.2 e) ^ 2) ω ∂P =
      (brggXZMeasure n p μX).real E_xzᶜ * ∫ w, w ^ 2 ∂μW := fun e ↦ by
    have heq : Eᶜ.indicator (fun ω : BRGGSample n ↦ (ω.2.2 e) ^ 2) =
        Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E_xzᶜ} (fun ω ↦ (ω.2.2 e) ^ 2) := rfl
    rw [heq, integral_indicator_xz_mul_weight n p μX μW hEm.compl
      (g := fun W : EdgeIdx n → ℝ ↦ (W e) ^ 2), integral_brggW_eval_sq n μW e]
  have hpre := brggMeasure_real_preimage_xz n p μX μW hEm.compl
  have hcard_le : (Fintype.card (EdgeIdx n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [card_edgeIdx, Nat.choose_two_right]
    exact_mod_cast (Nat.div_le_of_le_mul (by nlinarith [Nat.sub_le n 1]) : n * (n - 1) / 2 ≤ n ^ 2)
  have hW2_nn : 0 ≤ ∫ w, w ^ 2 ∂μW := integral_nonneg fun _ ↦ sq_nonneg _
  calc
    ∫ ω in Eᶜ, edgeCountMulSumSq r ω ∂P
      ≤ (n : ℝ) ^ 2 * ((Fintype.card (EdgeIdx n) : ℝ) * P.real Eᶜ * ∫ w, w ^ 2 ∂μW) := by
          refine hint1.trans_eq ?_
          have hP_eq : P.real Eᶜ = (brggXZMeasure n p μX).real E_xzᶜ := hpre
          simp_rw [hfac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hP_eq]; ring
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * P.real Eᶜ * ∫ w, w ^ 2 ∂μW) := by gcongr
    _ = (n : ℝ) ^ 4 * (∫ w, w ^ 2 ∂μW) * P.real Eᶜ := by ring

end ProductIntegralsAndEvents

end Papers.arxiv_2608_08529

end
