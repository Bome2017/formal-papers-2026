module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.CoarsenedMeasures

import PaperLib.Analysis.Convex.ProperSeparation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.PiSystem

/-!
# Finite-Horizon Equivalence of Suprema (`lemma:supsup`)

This module proves that the supremum of expectations of any Borel nonnegative function `f` over
the finite-horizon conditional hypothesis `ℋ_{Φ, S}^T` equals the supremum over the finitely
branching coarsened hypothesis `bar ℋ_{Φ, S}^T` (`lemma:supsup`), together with nonemptiness of
`Θ_T` whenever `ℋ_{Φ, S}` is nonempty.

## Main declarations

- `Papers.arxiv_2606_06769.nonempty_finTreeParamSet`: nonemptiness of `Θ_T`.
- `Papers.arxiv_2606_06769.iSup_finCondHyp_lintegral_eq_finCoarseHyp`: finite-horizon
  supremum equivalence (`lemma:supsup`).

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Appendix F.2 (`Equivalence of suprema`): `nonempty_finTreeParamSet`,
  `iSup_finCondHyp_lintegral_eq_finCoarseHyp` (`lemma:supsup`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Finite-Horizon Equivalence of Suprema (`lemma:supsup`) -/

section SupremumEquivalence

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private lemma exists_oneStep_coarse_param [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    {P : Measure X} (hP : P ∈ singleHyp Phi S) {B : ℕ} {g : X → ℝ≥0∞} (hg : Measurable g)
    (hg_le : ∀ x, g x ≤ (B : ℝ≥0∞)) :
    ∃ (xbar : Fin (coarseDim Phi S) → X) (wbar : Fin (coarseDim Phi S) → ℝ),
      (∀ j, xbar j ∈ effDomain Phi S) ∧ (∀ j, wbar j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ j, wbar j = 1 ∧ ∑ j, wbar j • Phi (xbar j) ∈ S ∧ Function.Injective xbar ∧
      ∫⁻ x, g x ∂P ≤ ∑ j, ENNReal.ofReal (wbar j) * g (xbar j) := by
  classical
  obtain ⟨_, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
  let gR : X → ℝ := fun x ↦ (g x).toReal
  have hgR_ofReal (x : X) : ENNReal.ofReal (gR x) = g x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top B) (hg_le x))
  have hgR_meas : Measurable gR := ENNReal.measurable_toReal.comp hg
  have hgR_int : Integrable gR P := Integrable.of_bound hgR_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top B) (hg_le x))
  let L₁ : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.lastCases 0 fun i ↦ ContinuousLinearMap.proj i)
  let L₂ : ℝ →L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.lastCases (ContinuousLinearMap.id ℝ ℝ) fun _ ↦ 0)
  let e : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun i : Fin m ↦ ContinuousLinearMap.proj i.castSucc).prod
      (ContinuousLinearMap.proj (Fin.last m))
  let Psi : X → Fin (m + 1) → ℝ := fun x ↦ L₁ (Phi x) + L₂ (gR x)
  have hPsi_meas : Measurable Psi :=
    (L₁.continuous.measurable.comp hPhi).add (L₂.continuous.measurable.comp hgR_meas)
  have hPsi_int : Integrable Psi P :=
    (L₁.integrable_comp hP_int).add (L₂.integrable_comp hgR_int)
  have he_Psi (x : X) : e (Psi x) = (Phi x, gR x) := by ext i <;> simp [e, Psi, L₁, L₂]
  have hPsi_hull : (∫ x, Phi x ∂P, ∫ x, gR x ∂P) ∈
      convexHull ℝ (e.toLinearMap '' (Psi '' effDomain Phi S)) := by
    have hmean_eq : e (∫ x, Psi x ∂P) = (∫ x, Phi x ∂P, ∫ x, gR x ∂P) := by
      rw [← e.integral_comp_comm hPsi_int]; simp_rw [he_Psi]
      exact Prod.ext ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).integral_comp_comm
          (hP_int.prodMk hgR_int)).symm
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).integral_comp_comm
          (hP_int.prodMk hgR_int)).symm
    rw [← hmean_eq, ← LinearMap.image_convexHull]
    exact ⟨∫ x, Psi x ∂P, integral_mem_convexHull_image hPsi_meas
      (measurableSet_effDomain hPhi hS_conv) hPsi_int
      (measure_effDomain_compl_eq_zero hPhi hS_conv hP), rfl⟩
  let A : Set ((Fin m → ℝ) × ℝ) := {p | ∃ x ∈ effDomain Phi S, p.1 = Phi x ∧ p.2 ≤ gR x}
  have hsub_A : e.toLinearMap '' (Psi '' effDomain Phi S) ⊆ A := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩; change (e (Psi x)).1 = Phi x ∧ (e (Psi x)).2 ≤ gR x
    rw [he_Psi]; exact ⟨rfl, le_rfl⟩
  have hdown_A : ∀ y r₁ r₂, (y, r₁) ∈ A → r₂ ≤ r₁ → (y, r₂) ∈ A := by
    rintro y r₁ r₂ ⟨x, hx, h1, h2⟩ hr; exact ⟨x, hx, h1, hr.trans h2⟩
  obtain ⟨k, w₀, p₀, _, hk_le, hp₀, hw₀_pos, hw₀_sum, hw₀_comb⟩ :=
    Convex.mem_convexHull_fin_of_downwardClosed hdown_A (convexHull_mono hsub_A hPsi_hull)
  rw [Module.finrank_fin_fun] at hk_le
  choose x₀ hx₀_dom hx₀_Phi hx₀_g using (hp₀ : ∀ i, ∃ x ∈ effDomain Phi S,
    (p₀ i).1 = Phi x ∧ (p₀ i).2 ≤ gR x)
  have hcomb_Phi : ∑ i, w₀ i • Phi (x₀ i) = ∫ x, Phi x ∂P := by
    simpa [Prod.fst_sum, hx₀_Phi] using congrArg Prod.fst hw₀_comb
  have hcomb_g : ∫ x, gR x ∂P ≤ ∑ i, w₀ i * gR (x₀ i) := by
    have hs := congrArg Prod.snd hw₀_comb; simp only [Prod.snd_sum] at hs; rw [← hs]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx₀_g i) (hw₀_pos i).le
  let pts : Finset X := Finset.univ.image x₀
  let w_pts : X → ℝ := fun a ↦ ∑ i ∈ Finset.univ with x₀ i = a, w₀ i
  have hpts_dom : (pts : Set X) ⊆ effDomain Phi S := fun a ha ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hx₀_dom i
  have hpts_le : pts.card ≤ coarseDim Phi S := by
    have hpts_coe : (pts.card : ℕ∞) ≤ min (effDomain Phi S).encard ((m + 1 : ℕ) : ℕ∞) :=
      le_min ((Set.encard_coe_eq_coe_finsetCard pts) ▸ Set.encard_le_encard hpts_dom)
        (by exact_mod_cast (Finset.card_image_le.trans_eq (Fintype.card_fin k)).trans hk_le)
    have hdim_coe : (coarseDim Phi S : ℕ∞) = min (effDomain Phi S).encard ((m + 1 : ℕ) : ℕ∞) := by
      rw [coarseDim_def]
      exact ENat.natCast_toNat (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top _)).ne
    rw [← hdim_coe] at hpts_coe; exact_mod_cast hpts_coe
  obtain ⟨extra, hextra_inj, hextra_mem⟩ := exists_fin_inj_mem_effDomain_diff pts hpts_dom hpts_le
  let e_pts : Fin pts.card ≃ ↥pts :=
    (finCongr (Fintype.card_coe pts).symm).trans (Fintype.equivFin pts).symm
  let e_dom : (Fin pts.card ⊕ Fin (coarseDim Phi S - pts.card)) ≃ Fin (coarseDim Phi S) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hpts_le))
  let xι : Fin pts.card ⊕ Fin (coarseDim Phi S - pts.card) → X :=
    Sum.elim (fun i ↦ (e_pts i).1) extra
  let wι : Fin pts.card ⊕ Fin (coarseDim Phi S - pts.card) → ℝ :=
    Sum.elim (fun i ↦ w_pts (e_pts i).1) (fun _ ↦ 0)
  let xbar := xι ∘ e_dom.symm; let wbar := wι ∘ e_dom.symm
  have hsum_eq {E : Type} [AddCommMonoid E] [Module ℝ E] (F : X → E) :
      (∑ j, wbar j • F (xbar j)) = ∑ i, w₀ i • F (x₀ i) := by
    rw [Fintype.sum_equiv e_dom.symm (fun j ↦ wbar j • F (xbar j))
      (fun s ↦ wι s • F (xι s)) (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [wι, xι, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_equiv e_pts (fun i ↦ w_pts (e_pts i).1 • F (e_pts i).1)
      (fun a ↦ w_pts a.1 • F a.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort pts (fun a ↦ w_pts a • F a)]
    dsimp only [w_pts]; simp_rw [Finset.sum_smul]
    calc ∑ a ∈ pts, ∑ i ∈ Finset.univ with x₀ i = a, w₀ i • F a
        = ∑ a ∈ pts, ∑ i ∈ Finset.univ with x₀ i = a, w₀ i • F (x₀ i) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i, w₀ i • F (x₀ i) := Finset.sum_fiberwise_of_maps_to
          (fun i _ ↦ Finset.mem_image_of_mem x₀ (Finset.mem_univ i)) _
  have hwbar_sum : ∑ j, wbar j = 1 := by
    simpa [smul_eq_mul, mul_one, hw₀_sum] using hsum_eq (fun _ ↦ (1 : ℝ))
  have hwbar_nonneg (j : Fin (coarseDim Phi S)) : 0 ≤ wbar j := by
    dsimp only [wbar, Function.comp_apply]
    rcases e_dom.symm j with i | _
    · exact Finset.sum_nonneg fun _ _ ↦ (hw₀_pos _).le
    · exact le_rfl
  refine ⟨xbar, wbar, fun j ↦ ?_, fun j ↦ ⟨hwbar_nonneg j, hwbar_sum ▸
      Finset.single_le_sum (fun b _ ↦ hwbar_nonneg b) (Finset.mem_univ j)⟩, hwbar_sum,
    (hsum_eq Phi).trans hcomb_Phi ▸ hP_S, ?_, ?_⟩
  · dsimp only [xbar, Function.comp_apply]
    rcases e_dom.symm j with i | r; exacts [hpts_dom (e_pts i).2, (hextra_mem r).1]
  · refine Function.Injective.comp (fun a b hab ↦ ?_) e_dom.symm.injective
    rcases a with i | r <;> rcases b with i' | r'
    · exact congrArg Sum.inl (e_pts.injective (Subtype.ext hab))
    · have heq : (e_pts i).1 = extra r' := hab
      exact absurd (heq ▸ (e_pts i).2) (hextra_mem r').2
    · have heq : (e_pts i').1 = extra r := hab.symm
      exact absurd (heq ▸ (e_pts i').2) (hextra_mem r).2
    · exact congrArg Sum.inr (hextra_inj hab)
  · have hle_real : ∫ x, gR x ∂P ≤ ∑ j, wbar j * gR (xbar j) := by
      simpa [smul_eq_mul] using hcomb_g.trans_eq (hsum_eq gR).symm
    calc ∫⁻ x, g x ∂P = ∫⁻ x, ENNReal.ofReal (gR x) ∂P := by simp_rw [hgR_ofReal]
      _ = ENNReal.ofReal (∫ x, gR x ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hgR_int
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).symm
      _ ≤ ENNReal.ofReal (∑ j, wbar j * gR (xbar j)) := ENNReal.ofReal_le_ofReal hle_real
      _ = ∑ j, ENNReal.ofReal (wbar j) * g (xbar j) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hwbar_nonneg j)
            ENNReal.toReal_nonneg)]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [ENNReal.ofReal_mul (hwbar_nonneg j), hgR_ofReal]

/-- Nonemptiness of `Θ_T` whenever `ℋ_{Φ, S}` is nonempty. -/
theorem nonempty_finTreeParamSet [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) (T : ℕ) : (finTreeParamSet Phi S T).Nonempty := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨xbar, wbar, hx, hw, hsum, hS, hinj, _⟩ := exists_oneStep_coarse_param hPhi hS_conv hP
    (B := 0) (g := fun _ ↦ 0) measurable_const (fun _ ↦ bot_le)
  let θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ :=
    fun v ↦ (xbar (v.2 (Fin.last v.1.1)), wbar (v.2 (Fin.last v.1.1)))
  refine ⟨θ, mem_finTreeParamSet_iff.mpr ⟨fun _ ↦ hx _, fun _ ↦ hw _, fun u ↦ ?_⟩⟩
  have hch (j : Fin (coarseDim Phi S)) : θ (finTreeChild u j) = (xbar j, wbar j) := by
    dsimp only [θ]; rw [finTreeChild_def]; simp
  simp_rw [hch]; exact ⟨hsum, hS, hinj⟩

private lemma mem_countablePartition_inter (α : Type*) [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {n k : ℕ} (hnk : n ≤ k) {s t : Set α}
    (hs : s ∈ MeasurableSpace.countablePartition α n)
    (ht : t ∈ MeasurableSpace.countablePartition α k) (hst : (s ∩ t).Nonempty) :
    s ∩ t ∈ MeasurableSpace.countablePartition α k := by
  have hs_gen : MeasurableSet[MeasurableSpace.generateFrom
      (MeasurableSpace.countablePartition α k)] s := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk; clear hnk ht hst
    induction d with
    | zero => exact MeasurableSpace.measurableSet_generateFrom hs
    | succ d ih => exact MeasurableSpace.generateFrom_countablePartition_le_succ α (n + d) _ ih
  obtain ⟨F, hF_sub, rfl⟩ :=
    (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff k s).mp hs_gen
  obtain ⟨_, ⟨u, huF, hau⟩, hat⟩ := hst
  have hut : u = t := by
    by_contra hne
    exact (MeasurableSpace.disjoint_countablePartition (hF_sub huF) ht hne).le_bot ⟨hau, hat⟩
  rw [Set.inter_eq_right.mpr fun y hy ↦ Set.mem_sUnion.mpr ⟨t, hut ▸ huF, hy⟩]; exact ht

private lemma isPiSystem_insert_iUnion_countablePartition (α : Type*) [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] :
    IsPiSystem (insert Set.univ (⋃ n, MeasurableSpace.countablePartition α n)) := by
  rintro s hs t ht hst
  rcases hs with rfl | hs
  · simpa using ht
  · rcases ht with rfl | ht
    · rw [Set.inter_univ]; exact Or.inr hs
    · obtain ⟨n, hsn⟩ := Set.mem_iUnion.mp hs
      obtain ⟨k, htk⟩ := Set.mem_iUnion.mp ht
      rcases le_total n k with hnk | hkn
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, mem_countablePartition_inter α hnk hsn htk hst⟩)
      · rw [Set.inter_comm]
        exact Or.inr (Set.mem_iUnion.mpr
          ⟨n, mem_countablePartition_inter α hkn htk hsn (Set.inter_comm s t ▸ hst)⟩)

private lemma map_zero_mem_singleHyp_of_mem_finCondHyp {Phi : X → Fin m → ℝ}
    (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} {t : ℕ} {P : Measure (Fin (t + 1) → X)}
    (hP : P ∈ finCondHyp Phi S (t + 1)) :
    P.map (fun x : Fin (t + 1) → X ↦ x 0) ∈ singleHyp Phi S := by
  obtain ⟨hP_prob, hP_t⟩ := mem_finCondHyp_iff.mp hP
  have hmeas0 : Measurable (fun x : Fin (t + 1) → X ↦ x 0) := measurable_pi_apply 0
  have hcond0 : P[fun y ↦ Phi (y 0) | finFiltration X (t + 1) 0] =
      fun _ ↦ ∫ x, Phi (x 0) ∂P := by rw [finFiltration_zero, condExp_bot']; simp
  have hS0 : ∀ᵐ x ∂P, (∫ y, Phi (y 0) ∂P) ∈ S := by simpa [hcond0] using (hP_t 0).2
  exact mem_singleHyp_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff hmeas0.aemeasurable).mpr hP_prob,
      (integrable_map_measure hPhi.aestronglyMeasurable hmeas0.aemeasurable).mpr (hP_t 0).1,
      (integral_map hmeas0.aemeasurable hPhi.aestronglyMeasurable).symm ▸ hS0.exists.choose_spec⟩

private lemma measurable_finCons {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (fun p : Y × (Fin n → Y) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → Y)) :=
  Measurable.of_eval fun i ↦ by
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_fst
    | succ j => simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

private lemma condDistrib_tail_mem_finCondHyp [StandardBorelSpace X] [Nonempty X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} {t : ℕ}
    {P : Measure (Fin (t + 1) → X)} [IsFiniteMeasure P]
    (hP : P ∈ finCondHyp Phi S (t + 1)) :
    ∀ᵐ x₀ ∂(P.map (fun x : Fin (t + 1) → X ↦ x 0)),
      condDistrib (Fin.tail : (Fin (t + 1) → X) → (Fin t → X)) (fun x ↦ x 0) P x₀ ∈
        finCondHyp Phi S t := by
  have : IsProbabilityMeasure P := (mem_finCondHyp_iff.mp hP).1
  let π₀ : (Fin (t + 1) → X) → X := fun x ↦ x 0
  let tail : (Fin (t + 1) → X) → (Fin t → X) := Fin.tail
  let P₀ : Measure X := P.map π₀
  let κ : Kernel X (Fin t → X) := condDistrib tail π₀ P
  have hπ₀ : Measurable π₀ := measurable_pi_apply 0
  have htail : Measurable tail := Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
  have hcons := measurable_finCons (Y := X) t
  have : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff hπ₀.aemeasurable).mpr inferInstance
  have hP_eq : P = (P₀ ⊗ₘ κ).map (fun p : X × (Fin t → X) ↦ Fin.cons p.1 p.2) := by
    rw [ProbabilityTheory.compProd_map_condDistrib hπ₀.aemeasurable htail.aemeasurable,
      Measure.map_map hcons (hπ₀.prodMk htail),
      show ((fun p : X × (Fin t → X) ↦ (Fin.cons p.1 p.2 : Fin (t + 1) → X)) ∘
        fun a ↦ (π₀ a, tail a)) = id from funext Fin.cons_self_tail, Measure.map_id]
  suffices hforall : ∀ s : Fin t, ∀ᵐ x₀ ∂P₀,
      Integrable (fun y ↦ Phi (y s)) (κ x₀) ∧
        ∀ᵐ y ∂κ x₀, (κ x₀)[fun z ↦ Phi (z s) | finFiltration X t s.1] y ∈ S by
    have hprob : ∀ x₀ : X, IsProbabilityMeasure (κ x₀) :=
      fun x₀ ↦ IsMarkovKernel.isProbabilityMeasure x₀
    filter_upwards [Filter.Eventually.of_forall hprob,
      ae_all_iff.mpr hforall] with x₀ h1 h2
    exact mem_finCondHyp_iff.mpr ⟨h1, h2⟩
  intro s
  have hs_succ : (s.succ : Fin (t + 1)).1 = s.1 + 1 := rfl
  let F : (Fin (t + 1) → X) → Fin m → ℝ :=
    P[fun x ↦ Phi (x s.succ) | finFiltration X (t + 1) s.succ.1]
  have hF_strong :
      StronglyMeasurable[MeasurableSpace.pi.comap (finPrefix (t + 1) s.succ.1)] F := by
    rw [← finFiltration_apply]; exact stronglyMeasurable_condExp
  obtain ⟨h₀, hh₀_sm, hh₀_eq⟩ := hF_strong.exists_eq_measurable_comp
  let e_min : Fin (min s.1 t + 1) ≃ Fin (min s.succ.1 (t + 1)) :=
    finCongr (by have := s.isLt; rw [hs_succ]; omega)
  let join : X × (Fin (min s.1 t) → X) → (Fin (min s.succ.1 (t + 1)) → X) :=
    fun p i ↦ (Fin.cons p.1 p.2 : Fin (min s.1 t + 1) → X) (e_min.symm i)
  let h : X → (Fin (min s.1 t) → X) → Fin m → ℝ := fun x₀ z ↦ h₀ (join (x₀, z))
  have h_join_meas : Measurable join :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (e_min.symm i)).comp (measurable_finCons _)
  have h_strong : StronglyMeasurable (fun p : X × (Fin t → X) ↦ h p.1 (finPrefix t s.1 p.2)) :=
    hh₀_sm.comp_measurable (h_join_meas.comp (measurable_fst.prodMk
      ((measurable_finPrefix t s.1).comp measurable_snd)))
  have h_eq_F (x₀ : X) (y : Fin t → X) : h x₀ (finPrefix t s.1 y) = F (Fin.cons x₀ y) := by
    dsimp only [h]; rw [hh₀_eq]; refine congrArg h₀ ?_; ext i
    have hidx : ∀ (k : Fin (min s.1 t + 1)) (hk : i = e_min k),
        join (x₀, finPrefix t s.1 y) i = finPrefix (t + 1) s.succ.1 (Fin.cons x₀ y) i := by
      intro k hk; subst hk; simp only [join, e_min.symm_apply_apply]
      refine Fin.cases (by simp [finPrefix_apply, e_min]) (fun j ↦ ?_) k
      simp only [Fin.cons_succ, finPrefix_apply, e_min]
      change y ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩ =
        (Fin.cons x₀ y : Fin (t + 1) → X)
          (Fin.succ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)⟩)
      rw [Fin.cons_succ]
    exact hidx (e_min.symm i) (e_min.apply_symm_apply i).symm
  have hPhi_P : Integrable (fun x ↦ Phi (x s.succ)) P := ((mem_finCondHyp_iff.mp hP).2 s.succ).1
  have hPhi_cp : Integrable (fun p : X × (Fin t → X) ↦ Phi (p.2 s)) (P₀ ⊗ₘ κ) :=
    ((integrable_map_measure (hPhi.comp (measurable_pi_apply s.succ)).aestronglyMeasurable
      hcons.aemeasurable).mp (hP_eq ▸ hPhi_P)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [Fin.cons_succ])
  have hF_cp : Integrable (fun p : X × (Fin t → X) ↦ h p.1 (finPrefix t s.1 p.2)) (P₀ ⊗ₘ κ) :=
    ((integrable_map_measure (stronglyMeasurable_condExp.mono
      ((finFiltration X (t + 1)).le s.succ.1)).aestronglyMeasurable hcons.aemeasurable).mp
      (hP_eq ▸ integrable_condExp)).congr
      (Filter.Eventually.of_forall fun p ↦ (h_eq_F p.1 p.2).symm)
  have hae_Phi_int : ∀ᵐ x₀ ∂P₀, Integrable (fun y ↦ Phi (y s)) (κ x₀) :=
    ((Measure.integrable_compProd_iff (hPhi.comp ((measurable_pi_apply s).comp
      measurable_snd)).aestronglyMeasurable).mp hPhi_cp).1
  have hae_h_int : ∀ᵐ x₀ ∂P₀, Integrable (fun y ↦ h x₀ (finPrefix t s.1 y)) (κ x₀) :=
    ((Measure.integrable_compProd_iff h_strong.aestronglyMeasurable).mp hF_cp).1
  obtain ⟨M_s, hM_s_sub, hM_s_meas, hM_s_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp ((mem_finCondHyp_iff.mp hP).2 s.succ).2)
  let M_s' : Set (X × (Fin t → X)) := (fun p ↦ Fin.cons p.1 p.2) ⁻¹' M_s
  have hM_s'_meas : MeasurableSet M_s' := hM_s_meas.preimage hcons
  have hM_s'_null : (P₀ ⊗ₘ κ) M_s' = 0 := by
    rw [← Measure.map_apply hcons hM_s_meas, ← hP_eq]; exact hM_s_null
  rw [Measure.compProd_apply hM_s'_meas,
    lintegral_eq_zero_iff' (Kernel.measurable_kernel_prodMk_left hM_s'_meas).aemeasurable]
    at hM_s'_null
  have hae_S : ∀ᵐ x₀ ∂P₀, ∀ᵐ y ∂(κ x₀), h x₀ (finPrefix t s.1 y) ∈ S :=
    hM_s'_null.mono fun x₀ hx₀ ↦ ae_iff.mpr (measure_mono_null (fun y hy ↦ by
      apply hM_s_sub; change F (Fin.cons x₀ y) ∉ S; rwa [← h_eq_F x₀ y]) hx₀)
  let Z := Fin (min s.1 t) → X
  let 𝒞 : Set (Set Z) := insert Set.univ (⋃ n, MeasurableSpace.countablePartition Z n)
  have h𝒞_count : 𝒞.Countable := Set.Countable.insert _
    (Set.countable_iUnion fun n ↦ (MeasurableSpace.finite_countablePartition Z n).countable)
  have h𝒞_meas : ∀ C ∈ 𝒞, MeasurableSet C := by
    rintro C (rfl | hC)
    · exact MeasurableSet.univ
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hC
      exact MeasurableSpace.measurableSet_countablePartition n hn
  have hae_C : ∀ C ∈ 𝒞, ∀ᵐ x₀ ∂P₀,
      ∫ y in finPrefix t s.1 ⁻¹' C, h x₀ (finPrefix t s.1 y) ∂(κ x₀) =
        ∫ y in finPrefix t s.1 ⁻¹' C, Phi (y s) ∂(κ x₀) := by
    intro C hC; have hC_meas := h𝒞_meas C hC
    have hT_C : MeasurableSet (finPrefix t s.1 ⁻¹' C) :=
      hC_meas.preimage (measurable_finPrefix t s.1)
    let I₁ : X → Fin m → ℝ := fun x₀ ↦
      ∫ y in finPrefix t s.1 ⁻¹' C, h x₀ (finPrefix t s.1 y) ∂(κ x₀)
    let I₂ : X → Fin m → ℝ := fun x₀ ↦ ∫ y in finPrefix t s.1 ⁻¹' C, Phi (y s) ∂(κ x₀)
    have hI₁_int : Integrable I₁ P₀ := by
      have h0 := (hF_cp.indicator (MeasurableSet.univ.prod hT_C)).integral_compProd
      simp only [Kernel.const_apply, Kernel.prodMkLeft_apply] at h0
      refine h0.congr (Filter.Eventually.of_forall fun x₀ ↦ ?_)
      dsimp only [I₁]; rw [← integral_indicator hT_C]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ finPrefix t s.1 ⁻¹' C <;> simp [Set.indicator, hy])
    have hI₂_int : Integrable I₂ P₀ := by
      have h0 := (hPhi_cp.indicator (MeasurableSet.univ.prod hT_C)).integral_compProd
      simp only [Kernel.const_apply, Kernel.prodMkLeft_apply] at h0
      refine h0.congr (Filter.Eventually.of_forall fun x₀ ↦ ?_)
      dsimp only [I₂]; rw [← integral_indicator hT_C]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ finPrefix t s.1 ⁻¹' C <;> simp [Set.indicator, hy])
    refine Integrable.ae_eq_of_forall_setIntegral_eq I₁ I₂ hI₁_int hI₂_int fun A hA _ ↦ ?_
    let C' : Set (Fin (min s.succ.1 (t + 1)) → X) :=
      {z | z ⟨0, by simp⟩ ∈ A ∧
        (fun i : Fin (min s.1 t) ↦ z ⟨i.1 + 1, by
          have := i.isLt; have := s.isLt; rw [hs_succ]; omega⟩) ∈ C}
    have hC'_meas : MeasurableSet C' := (hA.preimage (measurable_pi_apply _)).inter
      (hC_meas.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _))
    let B : Set (Fin (t + 1) → X) := finPrefix (t + 1) s.succ.1 ⁻¹' C'
    have hB_filt : MeasurableSet[finFiltration X (t + 1) s.succ.1] B := by
      rw [finFiltration_apply]; exact ⟨C', hC'_meas, rfl⟩
    have hB_meas : MeasurableSet B := (finFiltration X (t + 1)).le s.succ.1 _ hB_filt
    have hB_pre : (fun p : X × (Fin t → X) ↦ (Fin.cons p.1 p.2 : Fin (t + 1) → X)) ⁻¹' B =
        A ×ˢ (finPrefix t s.1 ⁻¹' C) := by
      ext ⟨x₀, y⟩
      have htail_eq : (fun i : Fin (min s.1 t) ↦ (Fin.cons x₀ y : Fin (t + 1) → X)
          ⟨i.1 + 1, by have := i.isLt; have := s.isLt; omega⟩) =
          finPrefix t s.1 y := by
        ext i
        change (Fin.cons x₀ y : Fin (t + 1) → X)
            (Fin.succ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩) = _
        rw [Fin.cons_succ, finPrefix_apply]
      simp [B, C', finPrefix_apply, htail_eq]
    have hL : ∫ x₀ in A, I₁ x₀ ∂P₀ = ∫ x in B, F x ∂P := by
      rw [← Measure.setIntegral_compProd hA hT_C hF_cp.integrableOn, ← hB_pre]
      conv_rhs => rw [hP_eq, setIntegral_map hB_meas (stronglyMeasurable_condExp.mono
        ((finFiltration X (t + 1)).le s.succ.1)).aestronglyMeasurable hcons.aemeasurable]
      exact setIntegral_congr_fun (hB_meas.preimage hcons) fun p _ ↦ h_eq_F p.1 p.2
    have hR : ∫ x₀ in A, I₂ x₀ ∂P₀ = ∫ x in B, Phi (x s.succ) ∂P := by
      rw [← Measure.setIntegral_compProd hA hT_C hPhi_cp.integrableOn, ← hB_pre]
      conv_rhs =>
        rw [hP_eq, setIntegral_map (f := fun x : Fin (t + 1) → X ↦ Phi (x s.succ)) hB_meas
          (hPhi.comp (measurable_pi_apply s.succ)).aestronglyMeasurable hcons.aemeasurable]
      exact setIntegral_congr_fun (hB_meas.preimage hcons) fun p _ ↦ by simp [Fin.cons_succ]
    rw [hL, hR]; exact setIntegral_condExp ((finFiltration X (t + 1)).le s.succ.1) hPhi_P hB_filt
  filter_upwards [hae_Phi_int, hae_h_int, hae_S, (ae_ball_iff h𝒞_count).mpr hae_C] with
    x₀ hxPhi hxh hxS hxC
  refine ⟨hxPhi, ?_⟩
  have hgen : (inferInstance : MeasurableSpace Z) = MeasurableSpace.generateFrom 𝒞 :=
    le_antisymm (by rw [← MeasurableSpace.generateFrom_iUnion_countablePartition Z]
                    exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _))
      (MeasurableSpace.generateFrom_le h𝒞_meas)
  have hset_eq : ∀ C : Set Z, MeasurableSet C →
      ∫ y in finPrefix t s.1 ⁻¹' C, h x₀ (finPrefix t s.1 y) ∂(κ x₀) =
        ∫ y in finPrefix t s.1 ⁻¹' C, Phi (y s) ∂(κ x₀) := by
    refine MeasurableSpace.induction_on_inter hgen
      (isPiSystem_insert_iUnion_countablePartition Z) (by simp) (fun C hC ↦ hxC C hC) ?_ ?_
    · intro C hC ih
      have hpre_meas := hC.preimage (measurable_finPrefix t s.1)
      have huniv := hxC Set.univ (Set.mem_insert _ _)
      simp only [Set.preimage_univ, setIntegral_univ] at huniv
      rw [← integral_add_compl hpre_meas hxh, ← integral_add_compl hpre_meas hxPhi, ih] at huniv
      simpa only [Set.preimage_compl] using add_left_cancel huniv
    · intro f hf_disj hf_meas ih
      have hpre_disj : Pairwise (Function.onFun Disjoint fun i ↦ finPrefix t s.1 ⁻¹' f i) :=
        fun i j hij ↦ (hf_disj hij).preimage _
      have hpre_meas : ∀ i, MeasurableSet (finPrefix t s.1 ⁻¹' f i) :=
        fun i ↦ (hf_meas i).preimage (measurable_finPrefix t s.1)
      rw [Set.preimage_iUnion, integral_iUnion hpre_meas hpre_disj hxh.integrableOn,
        integral_iUnion hpre_meas hpre_disj hxPhi.integrableOn]
      exact tsum_congr ih
  have hh_loc_sm : StronglyMeasurable[finFiltration X t s.1]
      (fun y ↦ h x₀ (finPrefix t s.1 y)) := by
    rw [finFiltration_apply]
    exact (hh₀_sm.comp_measurable (h_join_meas.comp
      (measurable_const.prodMk measurable_id))).comp_measurable (Measurable.of_comap_le le_rfl)
  have hcond_eq : (fun y ↦ h x₀ (finPrefix t s.1 y)) =ᵐ[κ x₀]
      (κ x₀)[fun y ↦ Phi (y s) | finFiltration X t s.1] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq ((finFiltration X t).le s.1) hxPhi
      (fun _ _ _ ↦ hxh.integrableOn) (fun B hB _ ↦ ?_) hh_loc_sm.aestronglyMeasurable
    rw [finFiltration_apply] at hB; obtain ⟨C, hC_meas, rfl⟩ := hB; exact hset_eq C hC_meas
  filter_upwards [hcond_eq, hxS] with y hy_eq hy_S; rwa [← hy_eq]

private def finTreeConsParam {d t : ℕ} (xbar : Fin d → X) (wbar : Fin d → ℝ)
    (θsub : Fin d → FinTreeNonRoot d t → X × ℝ) (v : FinTreeNonRoot d (t + 1)) : X × ℝ :=
  if h : v.1.1 = 0 then (xbar (v.2 ⟨0, Nat.succ_pos _⟩), wbar (v.2 ⟨0, Nat.succ_pos _⟩))
  else θsub (v.2 ⟨0, Nat.succ_pos _⟩)
    ⟨⟨v.1.1 - 1, by have := v.1.isLt; omega⟩,
      fun i ↦ v.2 ⟨i.1 + 1, by have hi := i.isLt; dsimp only at hi; omega⟩⟩

omit [MeasurableSpace X] in
private lemma finTreeConsParam_zero {d t : ℕ} (xbar : Fin d → X) (wbar : Fin d → ℝ)
    (θsub : Fin d → FinTreeNonRoot d t → X × ℝ) {s : Fin (t + 1)} (hs : s.1 = 0)
    (p : Fin (s.1 + 1) → Fin d) :
    finTreeConsParam xbar wbar θsub ⟨s, p⟩ =
      (xbar (p ⟨0, Nat.succ_pos _⟩), wbar (p ⟨0, Nat.succ_pos _⟩)) := by
  simp [finTreeConsParam, hs]

omit [MeasurableSpace X] in
private lemma finTreeConsParam_succ {d t : ℕ} (xbar : Fin d → X) (wbar : Fin d → ℝ)
    (θsub : Fin d → FinTreeNonRoot d t → X × ℝ) {s : Fin (t + 1)} (hs : s.1 ≠ 0)
    (p : Fin (s.1 + 1) → Fin d) :
    finTreeConsParam xbar wbar θsub ⟨s, p⟩ = θsub (p ⟨0, Nat.succ_pos _⟩)
      ⟨⟨s.1 - 1, by have := s.isLt; omega⟩,
        fun i ↦ p ⟨i.1 + 1, by have hi := i.isLt; dsimp only at hi; omega⟩⟩ := by
  simp [finTreeConsParam, hs]

omit [MeasurableSpace X] in
private lemma fin_cons_succ_val {α : Type*} {t : ℕ} (a : α) (f : Fin t → α)
    (n : ℕ) (hn : n + 1 < t + 1) :
    @Fin.cons t (fun _ ↦ α) a f ⟨n + 1, hn⟩ = f ⟨n, Nat.lt_of_succ_lt_succ hn⟩ := by
  change @Fin.cons t (fun _ ↦ α) a f (Fin.succ ⟨n, Nat.lt_of_succ_lt_succ hn⟩) = _
  exact Fin.cons_succ (α := fun _ ↦ α) a f ⟨n, Nat.lt_of_succ_lt_succ hn⟩

omit [MeasurableSpace X] in
private lemma finTreeTrace_cons {d t : ℕ} (xbar : Fin d → X) (wbar : Fin d → ℝ)
    (θsub : Fin d → FinTreeNonRoot d t → X × ℝ) (j : Fin d) (w : Fin t → Fin d) :
    finTreeLeafTrace (finTreeConsParam xbar wbar θsub) (@Fin.cons t (fun _ ↦ Fin d) j w) =
      @Fin.cons t (fun _ ↦ X) (xbar j) (finTreeLeafTrace (θsub j) w) := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [finTreeLeafTrace_apply, finTreeConsParam_zero _ _ _ (Fin.val_zero _)]
    change xbar ((@Fin.cons t (fun _ ↦ Fin d) j w) 0) = _
    simp
  · rw [finTreeLeafTrace_apply, finTreeConsParam_succ _ _ _ (Nat.succ_ne_zero k.1)]
    have hj0 : (@Fin.cons t (fun _ ↦ Fin d) j w) ⟨0, Nat.succ_pos _⟩ = j := rfl
    rw [hj0, Fin.cons_succ, finTreeLeafTrace_apply]
    refine congrArg (fun v ↦ (θsub j v).1) (Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun l ↦ ?_)))
    dsimp only
    rw [fin_cons_succ_val]

omit [MeasurableSpace X] in
private lemma finTreePathProb_cons {d t : ℕ} (xbar : Fin d → X) (wbar : Fin d → ℝ)
    (θsub : Fin d → FinTreeNonRoot d t → X × ℝ) (j : Fin d) (w : Fin t → Fin d) :
    finTreePathProb (finTreeConsParam xbar wbar θsub)
        (finTreeLeafNode (@Fin.cons t (fun _ ↦ Fin d) j w)) =
      wbar j * finTreePathProb (θsub j) (finTreeLeafNode w) := by
  rw [finTreePathProb_def, finTreePathProb_def]
  simp only [finTreePrefixNonRoot_def]
  change (∏ i : Fin (t + 1), (finTreeConsParam xbar wbar θsub ⟨⟨i.1, i.isLt⟩,
      fun k ↦ (@Fin.cons t (fun _ ↦ Fin d) j w)
        ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩).2) =
    wbar j * ∏ i : Fin t, (θsub j ⟨⟨i.1, i.isLt⟩,
      fun k ↦ w ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩).2
  rw [Fin.prod_univ_succ]
  congr 1

private lemma exists_finTreeMeasure_le_of_mem_finCondHyp [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S) :
    ∀ (T : ℕ) {B : ℕ} {f : (Fin T → X) → ℝ≥0∞}, Measurable f → (∀ x, f x ≤ (B : ℝ≥0∞)) →
      ∀ {P : Measure (Fin T → X)}, P ∈ finCondHyp Phi S T →
        ∃ θ ∈ finTreeParamSet Phi S T,
          ∫⁻ x, f x ∂P ≤ ∫⁻ x, f x ∂(finTreeMeasure Phi S T θ)
  | 0, _, f, hf, _, P, hP => by
    have : IsProbabilityMeasure P := (mem_finCondHyp_iff.mp hP).1
    let θ₀ : FinTreeNonRoot (coarseDim Phi S) 0 → X × ℝ := fun v ↦ v.1.elim0
    have hθ₀ : θ₀ ∈ finTreeParamSet Phi S 0 := mem_finTreeParamSet_iff.mpr
      ⟨fun v ↦ v.1.elim0, fun v ↦ v.1.elim0, fun u ↦ u.1.elim0⟩
    have : IsProbabilityMeasure (finTreeMeasure Phi S 0 θ₀) :=
      isProbabilityMeasure_finTreeMeasure hθ₀
    exact ⟨θ₀, hθ₀, (measure_eq_of_subsingleton P (finTreeMeasure Phi S 0 θ₀)) ▸ le_rfl⟩
  | t + 1, B, f, hf, hf_le, P, hP => by
    classical
    have hP_prob : IsProbabilityMeasure P := (mem_finCondHyp_iff.mp hP).1
    have hne_fin : Nonempty (Fin (t + 1) → X) := by
      by_contra h; rw [not_nonempty_iff] at h
      exact one_ne_zero (hP_prob.measure_univ.symm.trans (by simp [Set.univ_eq_empty_iff.mpr h]))
    obtain ⟨x₀₀⟩ := hne_fin
    have : Nonempty X := ⟨x₀₀ 0⟩; have : Nonempty (Fin t → X) := ⟨Fin.tail x₀₀⟩
    let π₀ : (Fin (t + 1) → X) → X := fun x ↦ x 0
    let P₀ : Measure X := P.map π₀
    have hP₀_hyp : P₀ ∈ singleHyp Phi S := map_zero_mem_singleHyp_of_mem_finCondHyp hPhi hP
    obtain ⟨θ₀, hθ₀⟩ := nonempty_finTreeParamSet hPhi hS_conv ⟨P₀, hP₀_hyp⟩ t
    let Q₀ : Measure (Fin t → X) := finTreeMeasure Phi S t θ₀
    have : IsProbabilityMeasure Q₀ := isProbabilityMeasure_finTreeMeasure hθ₀
    have hQ₀_hyp : Q₀ ∈ finCondHyp Phi S t := finTreeMeasure_mem_finCondHyp hPhi hθ₀
    let κ : Kernel X (Fin t → X) := condDistrib Fin.tail π₀ P
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp (condDistrib_tail_mem_finCondHyp hPhi hP))
    let μ : X → Measure (Fin t → X) := fun x₀ ↦ if x₀ ∈ N then Q₀ else κ x₀
    have hμ_hyp (x₀ : X) : μ x₀ ∈ finCondHyp Phi S t := by
      dsimp only [μ]; split_ifs with h
      · exact hQ₀_hyp
      · by_contra hx; exact h (hN_sub hx)
    have hcons := measurable_finCons (Y := X) t
    have htail : Measurable (Fin.tail : (Fin (t + 1) → X) → (Fin t → X)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    let g₀ : X → ℝ≥0∞ := fun x₀ ↦ ∫⁻ y, f (Fin.cons x₀ y) ∂(κ x₀)
    let gQ₀ : X → ℝ≥0∞ := fun x₀ ↦ ∫⁻ y, f (Fin.cons x₀ y) ∂Q₀
    let g : X → ℝ≥0∞ := fun x₀ ↦ ∫⁻ y, f (Fin.cons x₀ y) ∂(μ x₀)
    have hg_eq : g = fun x₀ ↦ if x₀ ∈ N then gQ₀ x₀ else g₀ x₀ := by
      ext x₀; dsimp only [g, μ, gQ₀, g₀]; split_ifs <;> rfl
    have hg_meas : Measurable g := hg_eq ▸ Measurable.ite hN_meas
      (Measurable.lintegral_kernel_prod_right (f := fun x₀ y ↦ f (Fin.cons x₀ y))
        (κ := Kernel.const X Q₀) (hf.comp hcons))
      (Measurable.lintegral_kernel_prod_right (f := fun x₀ y ↦ f (Fin.cons x₀ y))
        (hf.comp hcons))
    have hg_le (x₀ : X) : g x₀ ≤ (B : ℝ≥0∞) := by
      have : IsProbabilityMeasure (μ x₀) := (mem_finCondHyp_iff.mp (hμ_hyp x₀)).1
      exact (lintegral_mono fun y ↦ hf_le _).trans_eq (by simp)
    have hP_int : ∫⁻ x, f x ∂P = ∫⁻ x₀, g x₀ ∂P₀ := by
      have hP_eq : P = (P₀ ⊗ₘ κ).map (fun p : X × (Fin t → X) ↦ Fin.cons p.1 p.2) := by
        rw [ProbabilityTheory.compProd_map_condDistrib (measurable_pi_apply 0).aemeasurable
          htail.aemeasurable, Measure.map_map hcons ((measurable_pi_apply 0).prodMk htail),
          show ((fun p : X × (Fin t → X) ↦ (Fin.cons p.1 p.2 : Fin (t + 1) → X)) ∘
            fun a ↦ (a 0, Fin.tail a)) = id from funext Fin.cons_self_tail, Measure.map_id]
      calc ∫⁻ x, f x ∂P = ∫⁻ p, f (Fin.cons p.1 p.2) ∂(P₀ ⊗ₘ κ) := by
            conv_lhs => rw [hP_eq, lintegral_map hf hcons]
        _ = ∫⁻ x₀, g₀ x₀ ∂P₀ := Measure.lintegral_compProd (hf.comp hcons)
        _ = ∫⁻ x₀, g x₀ ∂P₀ := lintegral_congr_ae (ae_iff.mpr (measure_mono_null (fun x₀ hx ↦ by
            by_contra hxN; apply hx; simp [hg_eq, hxN]) hN_null))
    obtain ⟨xbar, wbar, hxbar_dom, hwbar_Icc, hwbar_sum, hwbar_S, hxbar_inj, hg_step⟩ :=
      exists_oneStep_coarse_param hPhi hS_conv hP₀_hyp hg_meas hg_le
    have hsub (j : Fin (coarseDim Phi S)) :
        ∃ θj ∈ finTreeParamSet Phi S t,
          g (xbar j) ≤ ∫⁻ y, f (Fin.cons (xbar j) y) ∂(finTreeMeasure Phi S t θj) :=
      exists_finTreeMeasure_le_of_mem_finCondHyp hPhi hS_conv t
        (hf.comp (hcons.comp (measurable_const.prodMk measurable_id)))
        (fun y ↦ hf_le _) (hμ_hyp (xbar j))
    choose θsub hθsub_mem hθsub_le using hsub
    let θ := finTreeConsParam xbar wbar θsub
    have hθ_mem : θ ∈ finTreeParamSet Phi S (t + 1) := by
      refine mem_finTreeParamSet_iff.mpr
        ⟨fun ⟨⟨s, hs⟩, p⟩ ↦ ?_, fun ⟨⟨s, hs⟩, p⟩ ↦ ?_, fun ⟨⟨s, hs⟩, q⟩ ↦ ?_⟩
      · cases s with
        | zero =>
          dsimp only [θ]; rw [finTreeConsParam_zero _ _ _ rfl]; exact hxbar_dom _
        | succ s' =>
          dsimp only [θ]; rw [finTreeConsParam_succ _ _ _ (Nat.succ_ne_zero s')]
          exact (mem_finTreeParamSet_iff.mp (hθsub_mem _)).1 _
      · cases s with
        | zero =>
          dsimp only [θ]; rw [finTreeConsParam_zero _ _ _ rfl]; exact hwbar_Icc _
        | succ s' =>
          dsimp only [θ]; rw [finTreeConsParam_succ _ _ _ (Nat.succ_ne_zero s')]
          exact (mem_finTreeParamSet_iff.mp (hθsub_mem _)).2.1 _
      · cases s with
        | zero =>
          have hch (j : Fin (coarseDim Phi S)) :
              θ (finTreeChild ⟨⟨0, hs⟩, q⟩ j) = (xbar j, wbar j) := by
            dsimp only [θ]; rw [finTreeChild_def, finTreeConsParam_zero _ _ _ rfl]
            have hsn : (@Fin.snoc 0 (fun _ ↦ Fin (coarseDim Phi S)) q j)
                ⟨0, Nat.succ_pos _⟩ = j := by
              change (@Fin.snoc 0 (fun _ ↦ Fin (coarseDim Phi S)) q j) (Fin.last 0) = j
              simp only [Fin.snoc_last]
            rw [hsn]
          simp_rw [hch]; exact ⟨hwbar_sum, hwbar_S, hxbar_inj⟩
        | succ s' =>
          have hch (j : Fin (coarseDim Phi S)) :
              θ (finTreeChild ⟨⟨s' + 1, hs⟩, q⟩ j) =
                θsub (q 0) (finTreeChild ⟨⟨s', Nat.lt_of_succ_lt_succ hs⟩,
                  fun k ↦ q k.succ⟩ j) := by
            dsimp only [θ]
            rw [finTreeChild_def, finTreeChild_def,
              finTreeConsParam_succ _ _ _ (Nat.succ_ne_zero s')]
            have hq0 : (@Fin.snoc (s' + 1) (fun _ ↦ Fin (coarseDim Phi S)) q j)
                ⟨0, Nat.succ_pos _⟩ = q 0 := by
              change (@Fin.snoc (s' + 1) (fun _ ↦ Fin (coarseDim Phi S)) q j)
                (Fin.castSucc 0) = _
              rw [Fin.snoc_castSucc]
            rw [hq0]
            refine congrArg (θsub (q 0)) (Sigma.ext (Fin.ext rfl) (heq_of_eq (funext ?_)))
            refine Fin.lastCases ?_ fun k ↦ ?_
            · change (@Fin.snoc (s' + 1) (fun _ ↦ Fin (coarseDim Phi S)) q j)
                  (Fin.last (s' + 1)) =
                (@Fin.snoc s' (fun _ ↦ Fin (coarseDim Phi S)) (fun k ↦ q k.succ) j) (Fin.last s')
              simp only [Fin.snoc_last]
            · change (@Fin.snoc (s' + 1) (fun _ ↦ Fin (coarseDim Phi S)) q j)
                  (k.succ.castSucc) =
                (@Fin.snoc s' (fun _ ↦ Fin (coarseDim Phi S)) (fun k ↦ q k.succ) j) k.castSucc
              simp only [Fin.snoc_castSucc]
          simp_rw [hch]
          exact (mem_finTreeParamSet_iff.mp (hθsub_mem (q 0))).2.2
            ⟨⟨s', Nat.lt_of_succ_lt_succ hs⟩, fun k ↦ q k.succ⟩
    refine ⟨θ, hθ_mem, ?_⟩
    let e_leaf : (Fin (coarseDim Phi S) × (Fin t → Fin (coarseDim Phi S))) ≃
        (Fin (t + 1) → Fin (coarseDim Phi S)) :=
      ⟨fun p ↦ @Fin.cons t (fun _ ↦ Fin (coarseDim Phi S)) p.1 p.2, fun v ↦ (v 0, Fin.tail v),
        fun ⟨j, w⟩ ↦ Prod.ext (by simp) (by simp), Fin.cons_self_tail⟩
    have hmeas_int : ∫⁻ x, f x ∂(finTreeMeasure Phi S (t + 1) θ) =
        ∑ j, ENNReal.ofReal (wbar j) *
          ∫⁻ y, f (Fin.cons (xbar j) y) ∂(finTreeMeasure Phi S t (θsub j)) := by
      rw [lintegral_finTreeMeasure Phi S (t + 1) θ hf,
        ← Fintype.sum_equiv e_leaf _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_finTreeMeasure Phi S t (θsub j) (g := fun y ↦ f (Fin.cons (xbar j) y))
        (hf.comp (hcons.comp (measurable_const.prodMk measurable_id))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      change ENNReal.ofReal (finTreePathProb (finTreeConsParam xbar wbar θsub)
          (finTreeLeafNode (@Fin.cons t (fun _ ↦ Fin (coarseDim Phi S)) j w))) *
        f (finTreeLeafTrace (finTreeConsParam xbar wbar θsub)
          (@Fin.cons t (fun _ ↦ Fin (coarseDim Phi S)) j w)) = _
      rw [finTreeTrace_cons, finTreePathProb_cons, ENNReal.ofReal_mul (hwbar_Icc j).1, mul_assoc]
    calc ∫⁻ x, f x ∂P = ∫⁻ x₀, g x₀ ∂P₀ := hP_int
      _ ≤ ∑ j, ENNReal.ofReal (wbar j) * g (xbar j) := hg_step
      _ ≤ ∑ j, ENNReal.ofReal (wbar j) *
            ∫⁻ y, f (Fin.cons (xbar j) y) ∂(finTreeMeasure Phi S t (θsub j)) :=
          Finset.sum_le_sum fun j _ ↦ by gcongr; exact hθsub_le j
      _ = ∫⁻ x, f x ∂(finTreeMeasure Phi S (t + 1) θ) := hmeas_int.symm

/-- Equality of finite-horizon suprema over `ℋ_{Φ, S}^T` and `bar ℋ_{Φ, S}^T` (`lemma:supsup`). -/
theorem iSup_finCondHyp_lintegral_eq_finCoarseHyp [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)} (hS_conv : Convex ℝ S)
    (T : ℕ) {f : (Fin T → X) → ℝ≥0∞} (hf : Measurable f) :
    (⨆ P ∈ finCondHyp Phi S T, ∫⁻ x, f x ∂P) =
      ⨆ P ∈ finCoarseHyp Phi S T, ∫⁻ x, f x ∂P := by
  refine le_antisymm ?_ (biSup_mono (finCoarseHyp_subset_finCondHyp hPhi S T))
  refine iSup₂_le fun P hP ↦ ?_
  let fn : ℕ → (Fin T → X) → ℝ≥0∞ := fun n x ↦ min (f x) (n : ℝ≥0∞)
  have hfn_meas (n : ℕ) : Measurable (fn n) := hf.min measurable_const
  have hfn_mono : Monotone fn := fun _ _ h x ↦ min_le_min_left _ (Nat.cast_le.mpr h)
  have hfn_sup : (fun x ↦ ⨆ n, fn n x) = f := by
    ext x; refine le_antisymm (iSup_le fun n ↦ min_le_left _ _) ?_
    rcases eq_or_ne (f x) ⊤ with htop | hne
    · simp only [fn, htop, min_top_left, ENNReal.iSup_natCast, le_top]
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact le_iSup_of_le n (le_of_eq (min_eq_left hn.le).symm)
  conv_lhs => rw [← hfn_sup, lintegral_iSup hfn_meas hfn_mono]
  refine iSup_le fun n ↦ ?_
  obtain ⟨θ, hθ, hle⟩ := exists_finTreeMeasure_le_of_mem_finCondHyp hPhi hS_conv T
    (hfn_meas n) (fun x ↦ min_le_right _ _) hP
  exact hle.trans (le_trans (lintegral_mono fun x ↦ min_le_left _ _)
    (le_biSup (fun Q ↦ ∫⁻ x, f x ∂Q) (mem_finCoarseHyp_iff.mpr ⟨θ, hθ, rfl⟩)))

end SupremumEquivalence

end Papers.arxiv_2606_06769
