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

public import PaperLib.Analysis.Convex.Straszewicz
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2606_06769.Defs

import PaperLib.Analysis.Convex.ProperSeparation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Effective Domain, Relatively Open Core, and Affine E-Processes

This module formalizes the convex-analytic and measure-theoretic foundations of the effective
domain `𝒳_{Φ, S}` and affine e-variables/e-processes for `arXiv:2606.06769` (*Sequential testing
of conditionally constrained hypotheses*).

## Main declarations

- `Papers.arxiv_2606_06769.integral_mem_convexHull_range`,
  `Papers.arxiv_2606_06769.mem_convexHull_range_iff_exists_singleHyp_univ`,
  `Papers.arxiv_2606_06769.integral_mem_convexHull_image`: characterization of the achievable
  mean vectors `{E_P[Φ] : P ∈ 𝒫_Φ}` as `convexHull ℝ (Set.range Φ)` (`lemma:convexhull`).
- `Papers.arxiv_2606_06769.exists_face_effDomain_eq`,
  `Papers.arxiv_2606_06769.effDomain_eq_univ_imp_inter_intrinsicInterior_nonempty`: minimal
  convex face characterization `𝒳_{Φ, S} = Φ⁻¹(aff F)` (`lemma:exF`).
- `Papers.arxiv_2606_06769.measurableSet_effDomain`,
  `Papers.arxiv_2606_06769.measure_effDomain_eq_one`,
  `Papers.arxiv_2606_06769.measure_effDomain_compl_eq_zero`,
  `Papers.arxiv_2606_06769.ae_condDistrib_mem_singleHyp_of_mem_condHyp`,
  `Papers.arxiv_2606_06769.ae_mem_effDomain_of_mem_condHyp`,
  `Papers.arxiv_2606_06769.ae_seqPrefix_mem_seqDom_of_mem_condHyp`: Borel measurability of
  `𝒳_{Φ, S}` and full-measure concentration under single-step and conditional hypotheses
  (`lemma:XP`).
- `Papers.arxiv_2606_06769.ropenCore` and its invariance theorems: reduction from an arbitrary
  convex set `S` to the Borel relatively open convex set `S' = relint (S ∩ aff Φ(𝒳_{Φ, S}))`
  (`lemma:ropen`).
- `Papers.arxiv_2606_06769.isSingleEVar_singleAffineEVar`: single-step affine e-variables lie
  in the e-variable class for `ℋ_{Φ, S}` (`lemma:EePevar`).
- `Papers.arxiv_2606_06769.isSeqEProcess_seqAffineProcess`: predictable affine product
  processes belong to the e-process class for `ℋ_{Φ, S}^∞` (`lemma:EePinfeproc`).

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Appendix B.2 (`lemma:convexhull`): `integral_mem_convexHull_range`,
  `mem_convexHull_range_iff_exists_singleHyp_univ`, `integral_mem_convexHull_image`.
- Appendix C.1 (`lemma:exF`, `lemma:XP`): `exists_face_effDomain_eq`,
  `effDomain_eq_univ_imp_inter_intrinsicInterior_nonempty`, `measurableSet_effDomain`,
  `measure_effDomain_eq_one`, `measure_effDomain_compl_eq_zero`.
- Appendix C.2 (`lemma:ropen`): `ropenCore`, `ropenCore_nonempty`, `convex_ropenCore`,
  `measurableSet_ropenCore`, `singleHyp_ropenCore_nonempty`, `effDomain_ropenCore`,
  `supportFun_ropenCore`, `affineParamSet_ropenCore`, `singleAffineEVar_ropenCore`,
  `condHyp_ropenCore_subset`.
- Section 3 (`lemma:EePevar`): `isSingleEVar_singleAffineEVar`.
- Section 4 (`lemma:EePinfeproc`): `isSeqEProcess_seqAffineProcess`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Convex Hull Characterization of Achievable Means (`lemma:convexhull`) -/

section ConvexHullMeans

private theorem nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
  exact one_ne_zero (h1.symm.trans h0)

private def dotProductCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  { toFun := fun z ↦ v ⬝ᵥ z
    map_add' := dotProduct_add v
    map_smul' := fun c z ↦ by simp [dotProduct_smul, smul_eq_mul]
    cont := by
      simp only [dotProduct]
      fun_prop }

private lemma dotProductCLM_apply {n : ℕ} (v z : Fin n → ℝ) :
    dotProductCLM v z = v ⬝ᵥ z := rfl

private lemma convex_intrinsicInterior_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : Convex ℝ (intrinsicInterior ℝ s) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    simpa [hab] using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab
      simpa [hab] using hx
    · exact hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
        (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a, b, ha_pos, hb_pos, hab, rfl⟩

private lemma exists_fin_pos_dirac_of_mem_convexHull_image {X : Type*}
    {m : ℕ} {Phi : X → Fin m → ℝ} {A : Set X} {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ (Phi '' A)) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (x : Fin k → X),
      1 ≤ k ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ∈ A) ∧
      ∑ i, w i • Phi (x i) = y := by
  classical
  obtain ⟨ι, hιfin, z₀, w₀, hz₀_range, _, hw₀_pos, hw₀_sum, hw₀_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let k : ℕ := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let z : Fin k → Fin m → ℝ := z₀ ∘ e
  let w : Fin k → ℝ := w₀ ∘ e
  have hz_mem : ∀ i, z i ∈ Phi '' A := fun i ↦ hz₀_range (mem_range_self (e i))
  choose x hxA hPhi_x using hz_mem
  have hw_pos : ∀ i, 0 < w i := fun i ↦ hw₀_pos (e i)
  have hw_sum : ∑ i, w i = 1 :=
    (Fintype.sum_equiv e w w₀ (fun _ ↦ rfl)).trans hw₀_sum
  have hw_comb : ∑ i, w i • Phi (x i) = y := by
    have heq : ∑ i, w i • Phi (x i) = ∑ i, w i • z i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hPhi_x i]
    rw [heq]
    exact (Fintype.sum_equiv e (fun i ↦ w i • z i) (fun j ↦ w₀ j • z₀ j)
      (fun _ ↦ rfl)).trans hw₀_comb
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hemp : IsEmpty (Fin k) := by rw [hk0]; infer_instance
    simp at hw_sum
  exact ⟨k, w, x, hk_pos, hw_pos, hw_sum, hxA, hw_comb⟩

private lemma fin_dirac_sum_univ {X : Type*} [MeasurableSpace X] {k : ℕ}
    (w : Fin k → ℝ) (hw_pos : ∀ i, 0 ≤ w i) (x : Fin k → X) :
    (∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i)) Set.univ =
      ENNReal.ofReal (∑ i, w i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
      ih (fun i ↦ w i.castSucc) (fun i ↦ hw_pos i.castSucc) (fun i ↦ x i.castSucc),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hw_pos i.castSucc) (hw_pos (Fin.last k)),
      Fin.sum_univ_castSucc]

private lemma isProbabilityMeasure_fin_dirac_sum {X : Type*} [MeasurableSpace X]
    {k : ℕ} {w : Fin k → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (x : Fin k → X) :
    IsProbabilityMeasure (∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  refine ⟨?_⟩
  rw [fin_dirac_sum_univ w (fun i ↦ (hw_pos i).le) x, hw_sum, ENNReal.ofReal_one]

private lemma integrable_fin_dirac_sum {X : Type*} [MeasurableSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) :
    ∀ {k : ℕ} (w : Fin k → ℝ) (x : Fin k → X),
      Integrable Phi (∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i))
  | 0, _, _ => by simp
  | k + 1, w, x => by
    rw [Fin.sum_univ_castSucc]
    have hprev := integrable_fin_dirac_sum hPhi (fun i ↦ w i.castSucc) (fun i ↦ x i.castSucc)
    refine hprev.add_measure
      ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_lt_top.ne)

private lemma le_fin_dirac_sum_apply {X : Type*} [MeasurableSpace X] :
    ∀ {k : ℕ} (w : Fin k → ℝ) (x : Fin k → X) (i₀ : Fin k) (s : Set X),
      ENNReal.ofReal (w i₀) * Measure.dirac (x i₀) s ≤
        (∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i)) s
  | 0, _, _, i₀, _ => i₀.elim0
  | k + 1, w, x, i₀, s => by
    rw [Fin.sum_univ_castSucc, add_apply, smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i₀
    · exact le_add_self
    · exact (le_fin_dirac_sum_apply (fun i ↦ w i.castSucc) (fun i ↦ x i.castSucc) j s).trans
        le_self_add

private lemma integral_fin_dirac_sum {X : Type*} [MeasurableSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {k : ℕ} (w : Fin k → ℝ) (hw_pos : ∀ i, 0 ≤ w i) (x : Fin k → X) :
    ∫ z, Phi z ∂(∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i, w i • Phi (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, integral_add_measure]
    · rw [integral_smul_measure, integral_dirac' _ _ hPhi.stronglyMeasurable,
        ENNReal.toReal_ofReal (hw_pos (Fin.last k))]
      have ih' := ih (fun i ↦ w i.castSucc) (fun i ↦ hw_pos i.castSucc) (fun i ↦ x i.castSucc)
      rw [ih', Fin.sum_univ_castSucc, add_comm]
    · exact integrable_fin_dirac_sum hPhi (fun i ↦ w i.castSucc) (fun i ↦ x i.castSucc)
    · exact (integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_lt_top.ne

private theorem integral_mem_convexHull_range_aux.{u} :
    ∀ (m : ℕ) {X : Type u} [MeasurableSpace X] {Phi : X → Fin m → ℝ}
      (_hPhi : Measurable Phi) {P : Measure X} [IsProbabilityMeasure P]
      (_hInt : Integrable Phi P),
      (∫ x, Phi x ∂P) ∈ convexHull ℝ (Set.range Phi)
  | 0, X, _, Phi, _, P, _, _ => by
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
    have heq : (∫ x, Phi x ∂P) = Phi x₀ := Subsingleton.elim _ _
    rw [heq]
    exact subset_convexHull ℝ (Set.range Phi) ⟨x₀, rfl⟩
  | m + 1, X, _, Phi, hPhi, P, _, hInt => by
    let μ : Fin (m + 1) → ℝ := ∫ x, Phi x ∂P
    let Phi' : X → Fin (m + 1) → ℝ := fun x ↦ Phi x - μ
    have hPhi' : Measurable Phi' := hPhi.sub measurable_const
    have hInt' : Integrable Phi' P := hInt.sub (integrable_const μ)
    have hMean' : ∫ x, Phi' x ∂P = 0 := by
      change ∫ x, Phi x - μ ∂P = 0
      rw [integral_sub hInt (integrable_const μ), integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul, sub_self]
    let C' : Set (Fin (m + 1) → ℝ) := convexHull ℝ (Set.range Phi')
    suffices h0 : (0 : Fin (m + 1) → ℝ) ∈ C' by
      let T : (Fin (m + 1) → ℝ) →ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
        (AffineEquiv.vaddConst ℝ (-μ)).toAffineMap
      have hT_apply (y : Fin (m + 1) → ℝ) : T y = y - μ := by
        simp [T, vadd_eq_add, sub_eq_add_neg]
      have hT_range : T '' Set.range Phi = Set.range Phi' := by
        ext y
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hT_apply, Phi']
      have hT_hull : T '' convexHull ℝ (Set.range Phi) = C' := by
        rw [AffineMap.image_convexHull, hT_range]
      rw [← hT_hull] at h0
      obtain ⟨z, hz_hull, hz_eq⟩ := h0
      rw [hT_apply] at hz_eq
      have hz_μ : z = μ := eq_of_sub_eq_zero hz_eq
      change μ ∈ convexHull ℝ (Set.range Phi)
      rwa [← hz_μ]
    by_contra h0_notMem
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure P
    have hC'_conv : Convex ℝ C' := convex_convexHull ℝ (Set.range Phi')
    have hC'_ne : C'.Nonempty := ⟨Phi' x₀, subset_convexHull ℝ _ ⟨x₀, rfl⟩⟩
    have hK_conv : Convex ℝ ({0} : Set (Fin (m + 1) → ℝ)) := convex_singleton 0
    have hK_ne : ({0} : Set (Fin (m + 1) → ℝ)).Nonempty := ⟨0, rfl⟩
    have hdisj : Disjoint (intrinsicInterior ℝ C')
        (intrinsicInterior ℝ ({0} : Set (Fin (m + 1) → ℝ))) := by
      rw [intrinsicInterior_singleton, Set.disjoint_singleton_right]
      exact fun h ↦ h0_notMem (intrinsicInterior_subset h)
    obtain ⟨v, c, -, hv_ne, hv_le, hv_ge, -⟩ :=
      Convex.exists_pi_dotProduct_properlySep hC'_conv hK_conv hC'_ne hK_ne hdisj
        0 ⊤ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    have hc_nonpos : c ≤ 0 := by simpa using hv_ge 0 rfl
    have hv_nonpos : ∀ x : X, v ⬝ᵥ Phi' x ≤ 0 := fun x ↦
      (hv_le (Phi' x) (subset_convexHull ℝ _ ⟨x, rfl⟩)).trans hc_nonpos
    let g : X → ℝ := fun x ↦ -(v ⬝ᵥ Phi' x)
    have hg_nonneg : 0 ≤ᵐ[P] g := Eventually.of_forall fun x ↦ neg_nonneg.mpr (hv_nonpos x)
    have hg_int : Integrable g P :=
      (-(dotProductCLM v)).integrable_comp hInt'
    have hg_mean : ∫ x, g x ∂P = 0 := by
      have heq : g = fun x ↦ (-(dotProductCLM v)) (Phi' x) := rfl
      rw [heq, (-(dotProductCLM v)).integral_comp_comm hInt', hMean', map_zero]
    have hg_ae : g =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_mean
    let X' : Set X := {x : X | v ⬝ᵥ Phi' x = 0}
    have hX'_meas : MeasurableSet X' :=
      (measurableSet_singleton 0).preimage ((dotProductCLM v).continuous.measurable.comp hPhi')
    have hX'_ae : ∀ᵐ x ∂P, x ∈ X' := hg_ae.mono fun x hx ↦ by
      simpa [g, X'] using hx
    have hEmb : MeasurableEmbedding (Subtype.val : X' → X) :=
      MeasurableEmbedding.subtype_coe hX'_meas
    have hrange_ae : ∀ᵐ x ∂P, x ∈ Set.range (Subtype.val : X' → X) := by
      simpa [Subtype.range_coe_subtype] using hX'_ae
    let P' : Measure X' := P.comap Subtype.val
    have : IsProbabilityMeasure P' := hEmb.isProbabilityMeasure_comap hrange_ae
    have hmap_P' : P'.map Subtype.val = P := by
      rw [map_comap_subtype_coe hX'_meas]
      exact Measure.restrict_eq_self_of_ae_mem hX'_ae
    have hPhi'_P' : Integrable (fun x : X' ↦ Phi' x.1) P' := by
      change Integrable (Phi' ∘ Subtype.val) P'
      rw [← hEmb.integrable_map_iff, hmap_P']
      exact hInt'
    let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ := (dotProductCLM v).toLinearMap
    have hL_range : LinearMap.range L = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      refine ⟨(r / v i₀) • Pi.single i₀ 1, ?_⟩
      change dotProductCLM v ((r / v i₀) • Pi.single i₀ 1) = r
      rw [map_smul, dotProductCLM_apply, dotProduct_single, mul_one, smul_eq_mul,
        div_mul_cancel₀ r hi₀]
    have hker_dim : Module.finrank ℝ (LinearMap.ker L) = m := by
      have hdim := LinearMap.finrank_range_add_finrank_ker L
      rw [hL_range, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hdim
      omega
    let e : LinearMap.ker L ≃ₗ[ℝ] (Fin m → ℝ) :=
      LinearEquiv.ofFinrankEq (LinearMap.ker L) (Fin m → ℝ) (by
        rw [hker_dim, Module.finrank_fin_fun])
    let eCLM : LinearMap.ker L →L[ℝ] (Fin m → ℝ) :=
      { toLinearMap := e.toLinearMap
        cont := e.toLinearMap.continuous_of_finiteDimensional }
    let ιL : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      (LinearMap.ker L).subtype.comp e.symm.toLinearMap
    let ι : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
      { toLinearMap := ιL
        cont := ιL.continuous_of_finiteDimensional }
    let Psi : X' → Fin m → ℝ := fun x ↦ eCLM ⟨Phi' x.1, x.2⟩
    have hPsi_meas : Measurable Psi :=
      eCLM.continuous.measurable.comp ((hPhi'.comp measurable_subtype_coe).subtype_mk)
    have hPsi_int : Integrable Psi P' := by
      refine Integrable.mono' ((hPhi'_P'.norm).const_mul ‖eCLM‖) hPsi_meas.aestronglyMeasurable ?_
      refine Eventually.of_forall fun x ↦ ?_
      change ‖eCLM ⟨Phi' x.1, x.2⟩‖ ≤ ‖eCLM‖ * ‖Phi' x.1‖
      exact (eCLM.le_opNorm ⟨Phi' x.1, x.2⟩).trans_eq rfl
    have hι_Psi (x : X') : ι (Psi x) = Phi' x.1 := by
      simp [ι, ιL, Psi, eCLM]
    have hPsi_mean : ∫ x, Psi x ∂P' = 0 := by
      have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
      apply hι_inj
      rw [map_zero, ← ι.integral_comp_comm hPsi_int]
      have hfun : (fun x : X' ↦ ι (Psi x)) = fun x : X' ↦ Phi' x.1 := funext hι_Psi
      rw [hfun, ← hEmb.integral_map Phi', hmap_P', hMean']
    have ih_mem : (0 : Fin m → ℝ) ∈ convexHull ℝ (Set.range Psi) := by
      rw [← hPsi_mean]
      exact integral_mem_convexHull_range_aux m hPsi_meas hPsi_int
    have hι_img : ι.toLinearMap '' Set.range Psi ⊆ Set.range Phi' := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.1, (hι_Psi x).symm⟩
    have h0_mem : (0 : Fin (m + 1) → ℝ) ∈ convexHull ℝ (Set.range Phi') := by
      have hmem : ι.toLinearMap 0 ∈ ι.toLinearMap '' convexHull ℝ (Set.range Psi) :=
        ⟨0, ih_mem, rfl⟩
      rw [map_zero, LinearMap.image_convexHull] at hmem
      exact convexHull_mono hι_img hmem
    exact h0_notMem h0_mem

/-- Any integrable `Φ : X → ℝ^m` under a probability measure has mean inside the convex hull of
its range. -/
theorem integral_mem_convexHull_range {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {P : Measure X} [IsProbabilityMeasure P]
    (hInt : Integrable Phi P) :
    (∫ x, Phi x ∂P) ∈ convexHull ℝ (Set.range Phi) :=
  integral_mem_convexHull_range_aux m hPhi hInt

/-- **Achievable mean vectors** (`lemma:convexhull`): a vector `y : Fin m → ℝ` is the expectation
of a measurable `Φ` under some `P ∈ 𝒫_Φ` if and only if `y ∈ convexHull ℝ (Set.range Φ)`. -/
theorem mem_convexHull_range_iff_exists_singleHyp_univ {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {y : Fin m → ℝ} :
    (∃ P : Measure X, IsProbabilityMeasure P ∧ Integrable Phi P ∧ ∫ x, Phi x ∂P = y) ↔
      y ∈ convexHull ℝ (Set.range Phi) := by
  constructor
  · rintro ⟨P, hP, hInt, rfl⟩
    exact integral_mem_convexHull_range hPhi hInt
  · intro hy
    have hconv_img : Convex ℝ {z : Fin m → ℝ |
        ∃ P : Measure X, IsProbabilityMeasure P ∧ Integrable Phi P ∧ ∫ x, Phi x ∂P = z} := by
      rintro z₁ ⟨P₁, hP₁, hInt₁, rfl⟩ z₂ ⟨P₂, hP₂, hInt₂, rfl⟩ a b ha hb hab
      let P : Measure X := ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
      have hP_prob : IsProbabilityMeasure P := by
        refine ⟨?_⟩
        simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
      have hP_int : Integrable Phi P :=
        (hInt₁.smul_measure ENNReal.ofReal_lt_top.ne).add_measure
          (hInt₂.smul_measure ENNReal.ofReal_lt_top.ne)
      have hP_mean : ∫ x, Phi x ∂P = a • (∫ x, Phi x ∂P₁) + b • (∫ x, Phi x ∂P₂) := by
        simp only [P]
        rw [integral_add_measure (hInt₁.smul_measure ENNReal.ofReal_lt_top.ne)
          (hInt₂.smul_measure ENNReal.ofReal_lt_top.ne),
          integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
      exact ⟨P, hP_prob, hP_int, hP_mean⟩
    refine convexHull_min (fun z hz ↦ ?_) hconv_img hy
    obtain ⟨x, rfl⟩ := hz
    exact ⟨Measure.dirac x, inferInstance, integrable_dirac' hPhi.stronglyMeasurable (by simp),
      integral_dirac' Phi x hPhi.stronglyMeasurable⟩

/-- Subset form of `lemma:convexhull`: if a probability measure concentrates on a measurable
subset `A`, then `E_P[Φ] ∈ convexHull ℝ (Φ '' A)`. -/
theorem integral_mem_convexHull_image {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {A : Set X} (hA : MeasurableSet A)
    {P : Measure X} [IsProbabilityMeasure P] (hInt : Integrable Phi P) (hPA : P Aᶜ = 0) :
    (∫ x, Phi x ∂P) ∈ convexHull ℝ (Phi '' A) := by
  have hEmb : MeasurableEmbedding (Subtype.val : A → X) := MeasurableEmbedding.subtype_coe hA
  have hrange : ∀ᵐ x ∂P, x ∈ Set.range (Subtype.val : A → X) := by
    rw [Subtype.range_coe_subtype]
    exact ae_iff.mpr hPA
  let PA : Measure A := P.comap Subtype.val
  have : IsProbabilityMeasure PA := hEmb.isProbabilityMeasure_comap hrange
  have hmap : PA.map Subtype.val = P := by
    rw [map_comap_subtype_coe hA]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hPA)
  have hPhiA_meas : Measurable (fun a : A ↦ Phi a.1) := hPhi.comp measurable_subtype_coe
  have hPhiA_int : Integrable (fun a : A ↦ Phi a.1) PA := by
    change Integrable (Phi ∘ Subtype.val) PA
    rw [← hEmb.integrable_map_iff, hmap]
    exact hInt
  have hmean : ∫ a : A, Phi a.1 ∂PA = ∫ x, Phi x ∂P := by
    rw [← hEmb.integral_map Phi, hmap]
  have hmem := integral_mem_convexHull_range hPhiA_meas hPhiA_int
  have hrange_eq : Set.range (fun a : A ↦ Phi a.1) = Phi '' A := by
    ext y
    simp
  rwa [hmean, hrange_eq] at hmem

end ConvexHullMeans

/-! ### Minimal Face Characterization of the Effective Domain (`lemma:exF`) -/

section MinimalFaceEffDomain

/-- **Face characterization of the effective domain** (`lemma:exF`): when `ℋ_{Φ, S}` is nonempty,
there is a convex face `F` of `C = convexHull ℝ (Set.range Φ)` containing `C ∩ S` such that
`S ∩ intrinsicInterior ℝ F` is nonempty, `F = convexHull ℝ (Set.range Φ ∩ aff F)`, and
`𝒳_{Φ, S} = Φ⁻¹(aff F)`. -/
theorem exists_face_effDomain_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    let C := convexHull ℝ (Set.range Phi)
    (C ∩ S).Nonempty ∧
      ∃ F : Set (Fin m → ℝ),
        Set.IsConvexFace C F ∧
        C ∩ S ⊆ F ∧
        (S ∩ intrinsicInterior ℝ F).Nonempty ∧
        F = convexHull ℝ (Set.range Phi ∩ (affineSpan ℝ F : Set (Fin m → ℝ))) ∧
        effDomain Phi S = Phi ⁻¹' (affineSpan ℝ F : Set (Fin m → ℝ)) := by
  intro C
  obtain ⟨P₀, hP₀⟩ := hne
  rw [mem_singleHyp_iff] at hP₀
  obtain ⟨hP₀_prob, hP₀_int, hP₀_S⟩ := hP₀
  have hCS_ne : (C ∩ S).Nonempty :=
    ⟨∫ x, Phi x ∂P₀, integral_mem_convexHull_range hPhi hP₀_int, hP₀_S⟩
  refine ⟨hCS_ne, ?_⟩
  obtain ⟨F, hF_face, hCSF, hSF_int, hF_hull⟩ :=
    Set.exists_isConvexFace_minimal_of_inter_nonempty hS hCS_ne
  refine ⟨F, hF_face, hCSF, hSF_int, hF_hull, ?_⟩
  ext x
  rw [mem_effDomain_iff, Set.mem_preimage, SetLike.mem_coe]
  constructor
  · rintro ⟨P, hP, hx_pos⟩
    rw [mem_singleHyp_iff] at hP
    obtain ⟨hP_prob, hP_int, hP_S⟩ := hP
    have hmean_F : (∫ z, Phi z ∂P) ∈ F :=
      hCSF ⟨integral_mem_convexHull_range hPhi hP_int, hP_S⟩
    let α : ℝ≥0∞ := P {x}
    have hα_le : α ≤ 1 := by
      simpa [α] using (measure_mono (Set.subset_univ {x})).trans_eq measure_univ
    rcases eq_or_lt_of_le hα_le with hα_eq | hα_lt
    · have hcompl : P ({x} : Set X)ᶜ = 0 :=
        (prob_compl_eq_zero_iff (measurableSet_singleton x)).mpr hα_eq
      have hae : ∀ᵐ z ∂P, Phi z = Phi x := (ae_iff.mpr hcompl).mono fun z hz ↦ by
        simp only [Set.mem_singleton_iff] at hz
        rw [hz]
      have hmean_eq : (∫ z, Phi z ∂P) = Phi x := by
        rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_smul]
      exact subset_affineSpan ℝ F (hmean_eq ▸ hmean_F)
    · have h1α_pos : 0 < 1 - α := tsub_pos_of_lt hα_lt
      have h1α_ne_zero : 1 - α ≠ 0 := h1α_pos.ne'
      have h1α_ne_top : 1 - α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      let Q : Measure X := (1 - α)⁻¹ • P.restrict ({x} : Set X)ᶜ
      have hP_compl : P ({x} : Set X)ᶜ = 1 - α := by
        rw [measure_compl (measurableSet_singleton x) (measure_ne_top P {x}), measure_univ]
      have hQ_prob : IsProbabilityMeasure Q := by
        refine ⟨?_⟩
        simp only [Q, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hP_compl]
        exact ENNReal.inv_mul_cancel h1α_ne_zero h1α_ne_top
      have hQ_int : Integrable Phi Q :=
        hP_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr h1α_ne_zero)
      have hsplit : (∫ z, Phi z ∂P) =
          (∫ z in ({x} : Set X), Phi z ∂P) + ∫ z in ({x} : Set X)ᶜ, Phi z ∂P :=
        (integral_add_compl (measurableSet_singleton x) hP_int).symm
      have hint_x : (∫ z in ({x} : Set X), Phi z ∂P) = α.toReal • Phi x := by
        rw [Measure.restrict_singleton, integral_smul_measure,
          integral_dirac' _ _ hPhi.stronglyMeasurable]
      have hint_xc : (∫ z in ({x} : Set X)ᶜ, Phi z ∂P) = (1 - α).toReal • ∫ z, Phi z ∂Q := by
        simp only [Q]
        rw [integral_smul_measure, ENNReal.toReal_inv, smul_smul,
          mul_inv_cancel₀ (ENNReal.toReal_pos h1α_ne_zero h1α_ne_top).ne', one_smul]
      have hmean_comb : (∫ z, Phi z ∂P) =
          α.toReal • Phi x + (1 - α.toReal) • ∫ z, Phi z ∂Q := by
        rw [hsplit, hint_x, hint_xc, ENNReal.toReal_sub_of_le hα_le ENNReal.one_ne_top,
          ENNReal.toReal_one]
      have hα_real_pos : 0 < α.toReal :=
        ENNReal.toReal_pos hx_pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hα_le)
      have h1α_real_pos : 0 < 1 - α.toReal := by
        rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le hα_le ENNReal.one_ne_top]
        exact ENNReal.toReal_pos h1α_ne_zero h1α_ne_top
      have hseg : (∫ z, Phi z ∂P) ∈ openSegment ℝ (Phi x) (∫ z, Phi z ∂Q) :=
        ⟨α.toReal, 1 - α.toReal, hα_real_pos, h1α_real_pos, by ring, hmean_comb.symm⟩
      have hPhi_x_F : Phi x ∈ F :=
        hF_face.isExtreme.left_mem_of_mem_openSegment
          (subset_convexHull ℝ (Set.range Phi) ⟨x, rfl⟩)
          (integral_mem_convexHull_range hPhi hQ_int) hmean_F hseg
      exact subset_affineSpan ℝ F hPhi_x_F
  · intro hx_aff
    have hx_F : Phi x ∈ F := by
      rw [hF_hull]
      exact subset_convexHull ℝ _ ⟨⟨x, rfl⟩, hx_aff⟩
    obtain ⟨y, hyS, hy_int⟩ := hSF_int
    have hv : y - Phi x ∈ (affineSpan ℝ F).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hy_int) hx_F
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy_int hv
    obtain ⟨ε, hεF, hεpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    replace hεpos : 0 < ε := mem_Ioi.mp hεpos
    let z : Fin m → ℝ := y + ε • (y - Phi x)
    have hz_C : z ∈ C := hF_face.subset hεF
    obtain ⟨Q, hQ_prob, hQ_int, hQ_mean⟩ :=
      (mem_convexHull_range_iff_exists_singleHyp_univ hPhi).mpr hz_C
    let α : ℝ := ε / (1 + ε)
    have hα_pos : 0 < α := by positivity
    have h1α_pos : 0 < 1 - α := by
      have : 1 - α = 1 / (1 + ε) := by dsimp only [α]; field_simp; ring
      rw [this]
      positivity
    let P : Measure X := ENNReal.ofReal α • Measure.dirac x + ENNReal.ofReal (1 - α) • Q
    have hP_prob : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hα_pos.le h1α_pos.le]
      simp
    have hP_int : Integrable Phi P :=
      ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_lt_top.ne).add_measure (hQ_int.smul_measure ENNReal.ofReal_lt_top.ne)
    have hP_mean : ∫ w, Phi w ∂P = y := by
      simp only [P]
      rw [integral_add_measure
        ((integrable_dirac' hPhi.stronglyMeasurable (by simp)).smul_measure
          ENNReal.ofReal_lt_top.ne)
        (hQ_int.smul_measure ENNReal.ofReal_lt_top.ne),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hPhi.stronglyMeasurable, hQ_mean,
        ENNReal.toReal_ofReal hα_pos.le, ENNReal.toReal_ofReal h1α_pos.le]
      dsimp only [α, z]
      match_scalars
      · field_simp; ring
      · field_simp; ring
    refine ⟨P, mem_singleHyp_iff.mpr ⟨hP_prob, hP_int, hP_mean.symm ▸ hyS⟩, ?_⟩
    have hdirac_pos : (0 : ℝ≥0∞) < ENNReal.ofReal α * Measure.dirac x {x} := by
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
      exact ENNReal.ofReal_pos.mpr hα_pos
    exact lt_of_lt_of_le hdirac_pos (by simp [P])

/-- Corollary of `lemma:exF`: when `𝒳_{Φ, S} = X`, `S` meets the intrinsic interior of
`convexHull ℝ (Set.range Φ)`. -/
theorem effDomain_eq_univ_imp_inter_intrinsicInterior_nonempty {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ}
    {S : Set (Fin m → ℝ)} (hPhi : Measurable Phi) (hS : Convex ℝ S)
    (hne : (singleHyp Phi S).Nonempty) (huniv : effDomain Phi S = Set.univ) :
    (S ∩ intrinsicInterior ℝ (convexHull ℝ (Set.range Phi))).Nonempty := by
  obtain ⟨_, F, hF_face, _, hSF_int, _, hXP⟩ := exists_face_effDomain_eq hPhi hS hne
  have hrange_aff : Set.range Phi ⊆ (affineSpan ℝ F : Set (Fin m → ℝ)) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ effDomain Phi S := by simp [huniv]
    rw [hXP] at hx
    exact hx
  have hC_aff : convexHull ℝ (Set.range Phi) ⊆ (affineSpan ℝ F : Set (Fin m → ℝ)) :=
    convexHull_min hrange_aff (affineSpan ℝ F).convex
  have hF_ne : F.Nonempty := by
    obtain ⟨y, _, hyF⟩ := hSF_int
    exact ⟨y, intrinsicInterior_subset hyF⟩
  have hF_eq_C : F = convexHull ℝ (Set.range Phi) := by
    rw [← hF_face.inter_affineSpan_eq hF_ne]
    exact Set.inter_eq_left.mpr hC_aff
  rwa [hF_eq_C] at hSF_int

end MinimalFaceEffDomain

/-! ### Measurability and Full-Measure Concentration (`lemma:XP`) -/

section EffectiveDomainMeasurable

/-- `𝒳_{Φ, S}` is a Borel subset of `X` (`lemma:XP`, part 1). -/
theorem measurableSet_effDomain {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) :
    MeasurableSet (effDomain Phi S) := by
  by_cases hne : (singleHyp Phi S).Nonempty
  · obtain ⟨_, F, _, _, _, _, hXP⟩ := exists_face_effDomain_eq hPhi hS hne
    rw [hXP]
    exact (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ F)).measurableSet.preimage
      hPhi
  · have hemp : effDomain Phi S = ∅ := by
      ext x
      simp only [mem_effDomain_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, hP, -⟩
      exact hne ⟨P, hP⟩
    rw [hemp]
    exact MeasurableSet.empty

/-- Every `P ∈ ℋ_{Φ, S}` assigns measure `0` to `(𝒳_{Φ, S})ᶜ` (`lemma:XP`, part 2). -/
theorem measure_effDomain_compl_eq_zero {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) {P : Measure X} (hP : P ∈ singleHyp Phi S) :
    P (effDomain Phi S)ᶜ = 0 := by
  rw [mem_singleHyp_iff] at hP
  obtain ⟨hP_prob, hP_int, hP_S⟩ := hP
  by_contra hne_zero
  let E : Set X := effDomain Phi S
  have hE_meas : MeasurableSet E := measurableSet_effDomain hPhi hS
  let α : ℝ≥0∞ := P Eᶜ
  have hα_pos : 0 < α := pos_iff_ne_zero.mpr hne_zero
  have hα_le : α ≤ 1 := by
    simpa [α] using (measure_mono (Set.subset_univ Eᶜ)).trans_eq measure_univ
  rcases eq_or_lt_of_le hα_le with hα_eq | hα_lt
  · have hPE : P E = 0 := by
      have h := measure_add_measure_compl (μ := P) hE_meas
      rw [measure_univ, show P Eᶜ = 1 from hα_eq, add_comm] at h
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h.trans (add_zero 1).symm)
    have hmean_hull : (∫ x, Phi x ∂P) ∈ convexHull ℝ (Phi '' Eᶜ) :=
      integral_mem_convexHull_image hPhi hE_meas.compl hP_int (by simpa [compl_compl] using hPE)
    obtain ⟨k, w, x, hk_pos, hw_pos, hw_sum, hx_compl, hw_comb⟩ :=
      exists_fin_pos_dirac_of_mem_convexHull_image hmean_hull
    let Q : Measure X := ∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i)
    have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_fin_dirac_sum hw_pos hw_sum x
    have hQ_int : Integrable Phi Q := integrable_fin_dirac_sum hPhi w x
    have hQ_mean : ∫ z, Phi z ∂Q = ∫ z, Phi z ∂P :=
      (integral_fin_dirac_sum hPhi w (fun i ↦ (hw_pos i).le) x).trans hw_comb
    have hQ_hyp : Q ∈ singleHyp Phi S :=
      mem_singleHyp_iff.mpr ⟨hQ_prob, hQ_int, hQ_mean.symm ▸ hP_S⟩
    let i₀ : Fin k := ⟨0, hk_pos⟩
    have hQ_pos : 0 < Q {x i₀} := by
      have hle : ENNReal.ofReal (w i₀) ≤ Q {x i₀} := by
        calc
          ENNReal.ofReal (w i₀)
            = ENNReal.ofReal (w i₀) * Measure.dirac (x i₀) {x i₀} := by
              rw [Measure.dirac_apply_of_mem (Set.mem_singleton (x i₀)), mul_one]
          _ ≤ Q {x i₀} := le_fin_dirac_sum_apply w x i₀ {x i₀}
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hw_pos i₀)) hle
    exact hx_compl i₀ (mem_effDomain_iff.mpr ⟨Q, hQ_hyp, hQ_pos⟩)
  · have hα_ne_zero : α ≠ 0 := hα_pos.ne'
    have hα_ne_top : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hα_le
    have h1α_pos : 0 < 1 - α := tsub_pos_of_lt hα_lt
    have h1α_ne_zero : 1 - α ≠ 0 := h1α_pos.ne'
    have h1α_ne_top : 1 - α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    let P' : Measure X := α⁻¹ • P.restrict Eᶜ
    let P'' : Measure X := (1 - α)⁻¹ • P.restrict E
    have hPE : P E = 1 - α := by
      simpa [α, compl_compl] using measure_compl hE_meas.compl (measure_ne_top P Eᶜ)
    have hP'_prob : IsProbabilityMeasure P' := by
      refine ⟨?_⟩
      simp only [P', smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hα_ne_zero hα_ne_top
    have hP'_int : Integrable Phi P' :=
      hP_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hα_ne_zero)
    have hP'_null : P' (Eᶜ)ᶜ = 0 := by
      simp [P', Measure.restrict_apply hE_meas]
    have hmean'_hull : (∫ z, Phi z ∂P') ∈ convexHull ℝ (Phi '' Eᶜ) :=
      integral_mem_convexHull_image hPhi hE_meas.compl hP'_int hP'_null
    obtain ⟨k, w, x, hk_pos, hw_pos, hw_sum, hx_compl, hw_comb⟩ :=
      exists_fin_pos_dirac_of_mem_convexHull_image hmean'_hull
    let Q' : Measure X := ∑ i : Fin k, ENNReal.ofReal (w i) • Measure.dirac (x i)
    have hQ'_prob : IsProbabilityMeasure Q' := isProbabilityMeasure_fin_dirac_sum hw_pos hw_sum x
    have hQ'_int : Integrable Phi Q' := integrable_fin_dirac_sum hPhi w x
    have hQ'_mean : ∫ z, Phi z ∂Q' = ∫ z, Phi z ∂P' :=
      (integral_fin_dirac_sum hPhi w (fun i ↦ (hw_pos i).le) x).trans hw_comb
    have hP''_prob : IsProbabilityMeasure P'' := by
      refine ⟨?_⟩
      simp only [P'', smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hPE]
      exact ENNReal.inv_mul_cancel h1α_ne_zero h1α_ne_top
    have hP''_int : Integrable Phi P'' :=
      hP_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr h1α_ne_zero)
    let Q : Measure X := α • Q' + (1 - α) • P''
    have hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact add_tsub_cancel_of_le hα_le
    have hQ_int : Integrable Phi Q :=
      (hQ'_int.smul_measure hα_ne_top).add_measure (hP''_int.smul_measure h1α_ne_top)
    have hQ_mean : ∫ z, Phi z ∂Q = ∫ z, Phi z ∂P := by
      simp only [Q]
      rw [integral_add_measure (hQ'_int.smul_measure hα_ne_top)
        (hP''_int.smul_measure h1α_ne_top),
        integral_smul_measure, integral_smul_measure, hQ'_mean]
      have h1 : α.toReal • ∫ z, Phi z ∂P' = ∫ z in Eᶜ, Phi z ∂P := by
        simp only [P']
        rw [integral_smul_measure, ENNReal.toReal_inv, smul_smul,
          mul_inv_cancel₀ (ENNReal.toReal_pos hα_ne_zero hα_ne_top).ne', one_smul]
      have h2 : (1 - α).toReal • ∫ z, Phi z ∂P'' = ∫ z in E, Phi z ∂P := by
        simp only [P'']
        rw [integral_smul_measure, ENNReal.toReal_inv, smul_smul,
          mul_inv_cancel₀ (ENNReal.toReal_pos h1α_ne_zero h1α_ne_top).ne', one_smul]
      rw [h1, h2, add_comm, integral_add_compl hE_meas hP_int]
    have hQ_hyp : Q ∈ singleHyp Phi S :=
      mem_singleHyp_iff.mpr ⟨hQ_prob, hQ_int, hQ_mean.symm ▸ hP_S⟩
    let i₀ : Fin k := ⟨0, hk_pos⟩
    have hQ_pos : 0 < Q {x i₀} := by
      have hle : α * ENNReal.ofReal (w i₀) ≤ Q {x i₀} := by
        have h1 : ENNReal.ofReal (w i₀) ≤ Q' {x i₀} := by
          calc
            ENNReal.ofReal (w i₀)
              = ENNReal.ofReal (w i₀) * Measure.dirac (x i₀) {x i₀} := by
                rw [Measure.dirac_apply_of_mem (Set.mem_singleton (x i₀)), mul_one]
            _ ≤ Q' {x i₀} := le_fin_dirac_sum_apply w x i₀ {x i₀}
        calc
          α * ENNReal.ofReal (w i₀) ≤ α * Q' {x i₀} := by gcongr
          _ ≤ α * Q' {x i₀} + (1 - α) * P'' {x i₀} := le_self_add
      exact lt_of_lt_of_le
        (ENNReal.mul_pos hα_ne_zero (ENNReal.ofReal_pos.mpr (hw_pos i₀)).ne') hle
    exact hx_compl i₀ (mem_effDomain_iff.mpr ⟨Q, hQ_hyp, hQ_pos⟩)

/-- Every `P ∈ ℋ_{Φ, S}` assigns measure `1` to `𝒳_{Φ, S}` (`lemma:XP`, part 2). -/
theorem measure_effDomain_eq_one {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) {P : Measure X} (hP : P ∈ singleHyp Phi S) :
    P (effDomain Phi S) = 1 := by
  have : IsProbabilityMeasure P := (mem_singleHyp_iff.mp hP).1
  exact (prob_compl_eq_zero_iff (measurableSet_effDomain hPhi hS)).mp
    (measure_effDomain_compl_eq_zero hPhi hS hP)

/-- Under any `P ∈ ℋ_{Φ, S}^∞`, the regular conditional distribution of `ω t` given `ω^t`
belongs `P`-almost surely to `ℋ_{Φ, S}`. -/
theorem ae_condDistrib_mem_singleHyp_of_mem_condHyp {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) {P : Measure (ℕ → X)} [IsFiniteMeasure P]
    (hP : P ∈ condHyp Phi S) (t : ℕ) :
    ∀ᵐ ω ∂P, condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P (seqPrefix t ω) ∈ singleHyp Phi S := by
  rw [mem_condHyp_iff] at hP
  obtain ⟨_, hP_t⟩ := hP
  obtain ⟨hInt_t, hS_ae⟩ := hP_t t
  have hX_meas : Measurable (seqPrefix (X := X) t) := measurable_seqPrefix t
  have hY_meas : Measurable (fun ω : ℕ → X ↦ ω t) := measurable_pi_apply t
  let f : (Fin t → X) × X → Fin m → ℝ := fun p ↦ Phi p.2
  have hf_strong : StronglyMeasurable f := (hPhi.comp measurable_snd).stronglyMeasurable
  have hf_int_map : Integrable f (P.map fun ω ↦ (seqPrefix t ω, ω t)) :=
    (integrable_map_measure hf_strong.aestronglyMeasurable
      (hX_meas.aemeasurable.prodMk hY_meas.aemeasurable)).mpr hInt_t
  have h_ae_int_map : ∀ᵐ x ∂P.map (seqPrefix t),
      Integrable Phi (condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P x) :=
    ((hf_strong.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
      hX_meas.aemeasurable hY_meas.aemeasurable).mpr hf_int_map).1
  have h_ae_int : ∀ᵐ ω ∂P,
      Integrable Phi (condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P (seqPrefix t ω)) :=
    ae_of_ae_map hX_meas.aemeasurable h_ae_int_map
  have h_cond_eq : P[fun ω' ↦ Phi (ω' t) | seqFiltration X t] =ᵐ[P]
      fun ω ↦ ∫ y, Phi y ∂condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P (seqPrefix t ω) := by
    rw [seqFiltration_apply]
    exact condExp_prod_ae_eq_integral_condDistrib hX_meas hY_meas.aemeasurable hf_strong hInt_t
  filter_upwards [h_ae_int, h_cond_eq, hS_ae] with ω hω_int hω_eq hω_S
  refine mem_singleHyp_iff.mpr ⟨inferInstance, hω_int, ?_⟩
  rwa [← hω_eq]

/-- Under any `P ∈ ℋ_{Φ, S}^∞`, each coordinate `ω t` belongs `P`-almost surely to `𝒳_{Φ, S}`. -/
theorem ae_mem_effDomain_of_mem_condHyp {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) {P : Measure (ℕ → X)}
    (hP : P ∈ condHyp Phi S) (t : ℕ) :
    ∀ᵐ ω ∂P, ω t ∈ effDomain Phi S := by
  have : IsProbabilityMeasure P := (mem_condHyp_iff.mp hP).1
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty X := ⟨ω₀ t⟩
  have h_ae_hyp := ae_condDistrib_mem_singleHyp_of_mem_condHyp hPhi hP t
  have h_ae_zero : ∀ᵐ ω ∂P,
      condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P (seqPrefix t ω) (effDomain Phi S)ᶜ = 0 :=
    h_ae_hyp.mono fun ω hω ↦ measure_effDomain_compl_eq_zero hPhi hS hω
  have hE_meas : MeasurableSet (effDomain Phi S) := measurableSet_effDomain hPhi hS
  have hlint : ∫⁻ ω in (seqPrefix (X := X) t) ⁻¹' Set.univ,
      condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P (seqPrefix t ω) (effDomain Phi S)ᶜ ∂P =
      P ((seqPrefix t) ⁻¹' Set.univ ∩ (fun ω' ↦ ω' t) ⁻¹' (effDomain Phi S)ᶜ) :=
    setLIntegral_preimage_condDistrib (measurable_seqPrefix t)
      (measurable_pi_apply t).aemeasurable hE_meas.compl MeasurableSet.univ
  have hzero : ∫⁻ ω,
      condDistrib (fun ω' ↦ ω' t) (seqPrefix t) P (seqPrefix t ω) (effDomain Phi S)ᶜ ∂P = 0 :=
    lintegral_eq_zero_iff' (Kernel.measurable_coe _ hE_meas.compl |>.comp
      (measurable_seqPrefix t)).aemeasurable |>.mpr h_ae_zero
  simp only [Set.preimage_univ, Measure.restrict_univ, Set.univ_inter] at hlint
  rw [hzero] at hlint
  exact ae_iff.mpr hlint.symm

/-- Under any `P ∈ ℋ_{Φ, S}^∞`, the `t`-prefix `seqPrefix t ω` belongs `P`-a.s. to
`seqDom 𝒳_{Φ, S} t`. -/
theorem ae_seqPrefix_mem_seqDom_of_mem_condHyp {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) {P : Measure (ℕ → X)}
    (hP : P ∈ condHyp Phi S) (t : ℕ) :
    ∀ᵐ ω ∂P, seqPrefix t ω ∈ seqDom (effDomain Phi S) t := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin t, ω i.1 ∈ effDomain Phi S :=
    ae_all_iff.mpr fun i ↦ ae_mem_effDomain_of_mem_condHyp hPhi hS hP i.1
  exact hall.mono fun ω hω ↦ mem_seqDom_iff.mpr fun i ↦ by simpa [seqPrefix_apply] using hω i

end EffectiveDomainMeasurable

/-! ### Relatively Open Core Reduction (`lemma:ropen`) -/

section RopenReduction

/-- The relatively open convex core `S' = relint (S ∩ aff Φ(𝒳_{Φ, S}))` (`lemma:ropen`). -/
noncomputable def ropenCore {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  intrinsicInterior ℝ (S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)))

theorem ropenCore_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    ropenCore Phi S =
      intrinsicInterior ℝ (S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))) := by
  rfl

theorem ropenCore_subset_inter {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    ropenCore Phi S ⊆ S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) := by
  rw [ropenCore_def]
  exact intrinsicInterior_subset

theorem ropenCore_subset {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    ropenCore Phi S ⊆ S :=
  (ropenCore_subset_inter Phi S).trans Set.inter_subset_left

theorem convex_ropenCore {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) {S : Set (Fin m → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (ropenCore Phi S) := by
  rw [ropenCore_def]
  exact convex_intrinsicInterior_set (hS.inter (affineSpan ℝ _).convex)

theorem measurableSet_ropenCore {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    MeasurableSet (ropenCore Phi S) := by
  rw [ropenCore_def, intrinsicInterior]
  let K : Set (Fin m → ℝ) := S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))
  have hclosed : IsClosed (affineSpan ℝ K : Set (Fin m → ℝ)) :=
    AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ K)
  have hemb : MeasurableEmbedding ((↑) : affineSpan ℝ K → Fin m → ℝ) :=
    hclosed.isClosedEmbedding_subtypeVal.measurableEmbedding
  exact hemb.measurableSet_image' isOpen_interior.measurableSet

private lemma affineSpan_image_effDomain_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    ∃ F : Set (Fin m → ℝ),
      Set.IsConvexFace (convexHull ℝ (Set.range Phi)) F ∧
      convexHull ℝ (Set.range Phi) ∩ S ⊆ F ∧
      (S ∩ intrinsicInterior ℝ F).Nonempty ∧
      effDomain Phi S = Phi ⁻¹' (affineSpan ℝ F : Set (Fin m → ℝ)) ∧
      affineSpan ℝ (Phi '' effDomain Phi S) = affineSpan ℝ F := by
  obtain ⟨_, F, hF_face, hCSF, hSF_int, hF_hull, hXP⟩ := exists_face_effDomain_eq hPhi hS hne
  refine ⟨F, hF_face, hCSF, hSF_int, hXP, ?_⟩
  have himg : Phi '' effDomain Phi S = Set.range Phi ∩ (affineSpan ℝ F : Set (Fin m → ℝ)) := by
    rw [hXP, Set.image_preimage_eq_inter_range, Set.inter_comm]
  rw [himg, ← affineSpan_convexHull (Set.range Phi ∩ (affineSpan ℝ F : Set (Fin m → ℝ))),
    ← hF_hull]

private lemma inter_intrinsicInterior_face_ropenCore_nonempty {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    ∃ F : Set (Fin m → ℝ),
      Set.IsConvexFace (convexHull ℝ (Set.range Phi)) F ∧
      convexHull ℝ (Set.range Phi) ∩ S ⊆ F ∧
      (ropenCore Phi S ∩ intrinsicInterior ℝ F).Nonempty ∧
      effDomain Phi S = Phi ⁻¹' (affineSpan ℝ F : Set (Fin m → ℝ)) ∧
      affineSpan ℝ (Phi '' effDomain Phi S) = affineSpan ℝ F := by
  obtain ⟨F, hF_face, hCSF, hSF_int, hXP, haff⟩ :=
    affineSpan_image_effDomain_eq hPhi hS hne
  refine ⟨F, hF_face, hCSF, ?_, hXP, haff⟩
  obtain ⟨y, hyS, hy_int⟩ := hSF_int
  let K : Set (Fin m → ℝ) := S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ))
  have hK_conv : Convex ℝ K := hS.inter (affineSpan ℝ _).convex
  have hy_K : y ∈ K := by
    refine ⟨hyS, ?_⟩
    rw [haff]
    exact subset_affineSpan ℝ F (intrinsicInterior_subset hy_int)
  obtain ⟨z₀, hz₀⟩ := Set.Nonempty.intrinsicInterior hK_conv ⟨y, hy_K⟩
  have hz₀_aff : z₀ ∈ (affineSpan ℝ F : Set (Fin m → ℝ)) := by
    have hz₀_K : z₀ ∈ K := intrinsicInterior_subset hz₀
    dsimp only [K] at hz₀_K
    rw [haff] at hz₀_K
    exact hz₀_K.2
  have hv : z₀ - y ∈ (affineSpan ℝ F).direction :=
    AffineSubspace.vsub_mem_direction hz₀_aff
      (subset_affineSpan ℝ F (intrinsicInterior_subset hy_int))
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy_int hv
  obtain ⟨ε, hεF, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hεpos : 0 < ε := mem_Ioi.mp hεpos
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hεpos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_lt_eps : t < ε := (min_le_right _ _).trans_lt (half_lt_self hεpos)
  let p : Fin m → ℝ := (1 - t) • y + t • z₀
  have hp_ropen : p ∈ ropenCore Phi S := by
    rw [ropenCore_def]
    exact hK_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hz₀ (subset_intrinsicClosure hy_K) ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt_one, by ring,
        by simp [p, add_comm]⟩
  have hp_Fint : p ∈ intrinsicInterior ℝ F := by
    have hq_pos : 0 < t / ε := div_pos ht_pos hεpos
    have hq_lt : t / ε < 1 := (div_lt_one hεpos).mpr ht_lt_eps
    refine hF_face.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hy_int (subset_intrinsicClosure hεF)
      ⟨1 - t / ε, t / ε, sub_pos.mpr hq_lt, hq_pos, by ring, ?_⟩
    dsimp only [p]
    match_scalars
    · field_simp; ring
    · field_simp
  exact ⟨p, hp_ropen, hp_Fint⟩

theorem ropenCore_nonempty {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    (ropenCore Phi S).Nonempty := by
  obtain ⟨F, _, _, hne_inter, _, _⟩ :=
    inter_intrinsicInterior_face_ropenCore_nonempty hPhi hS hne
  exact hne_inter.mono Set.inter_subset_left

theorem singleHyp_ropenCore_nonempty {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    (singleHyp Phi (ropenCore Phi S)).Nonempty := by
  obtain ⟨F, hF_face, _, ⟨p, hp_ropen, hp_Fint⟩, _, _⟩ :=
    inter_intrinsicInterior_face_ropenCore_nonempty hPhi hS hne
  have hp_C : p ∈ convexHull ℝ (Set.range Phi) :=
    hF_face.subset (intrinsicInterior_subset hp_Fint)
  obtain ⟨P, hP_prob, hP_int, hP_mean⟩ :=
    (mem_convexHull_range_iff_exists_singleHyp_univ hPhi).mpr hp_C
  exact ⟨P, mem_singleHyp_iff.mpr ⟨hP_prob, hP_int, hP_mean.symm ▸ hp_ropen⟩⟩

theorem effDomain_ropenCore {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    effDomain Phi (ropenCore Phi S) = effDomain Phi S := by
  obtain ⟨F, hF_face, _, ⟨p, hp_ropen, hp_Fint⟩, hXP, haff⟩ :=
    inter_intrinsicInterior_face_ropenCore_nonempty hPhi hS hne
  have hS'_conv : Convex ℝ (ropenCore Phi S) := convex_ropenCore Phi hS
  have hS'_ne : (singleHyp Phi (ropenCore Phi S)).Nonempty :=
    singleHyp_ropenCore_nonempty hPhi hS hne
  obtain ⟨_, F', hF'_face, hCS'F', hS'F'_int, _, hXP'⟩ :=
    exists_face_effDomain_eq hPhi hS'_conv hS'_ne
  have hFF' : F ⊆ F' := by
    refine hF_face.subset_of_inter_intrinsicInterior_nonempty hF'_face ⟨p, ?_, hp_Fint⟩
    exact hCS'F' ⟨hF_face.subset (intrinsicInterior_subset hp_Fint), hp_ropen⟩
  have hF_ne : F.Nonempty := ⟨p, intrinsicInterior_subset hp_Fint⟩
  have hF'F : F' ⊆ F := by
    obtain ⟨w, hw_S', hw_F'int⟩ := hS'F'_int
    have hw_aff : w ∈ (affineSpan ℝ F : Set (Fin m → ℝ)) := by
      rw [← haff]
      exact (ropenCore_subset_inter Phi S hw_S').2
    have hw_C : w ∈ convexHull ℝ (Set.range Phi) :=
      hF'_face.subset (intrinsicInterior_subset hw_F'int)
    have hw_F : w ∈ F := by
      rw [← hF_face.inter_affineSpan_eq hF_ne]
      exact ⟨hw_C, hw_aff⟩
    exact hF'_face.subset_of_inter_intrinsicInterior_nonempty hF_face ⟨w, hw_F, hw_F'int⟩
  have hF_eq : F' = F := subset_antisymm hF'F hFF'
  rw [hXP', hXP, hF_eq]

theorem supportFun_ropenCore {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    supportFun Phi (ropenCore Phi S) = supportFun Phi S := by
  funext lam
  rw [supportFun_apply, supportFun_apply, effDomain_ropenCore hPhi hS hne]
  have hinter : ropenCore Phi S ∩ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) =
      ropenCore Phi S :=
    Set.inter_eq_left.mpr ((ropenCore_subset_inter Phi S).trans Set.inter_subset_right)
  rw [hinter, ropenCore_def]
  exact (hS.inter (affineSpan ℝ _).convex).iSup_ereal_dotProduct_intrinsicInterior lam

theorem affineParamSet_ropenCore {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    affineParamSet Phi (ropenCore Phi S) = affineParamSet Phi S := by
  ext lam
  simp only [mem_affineParamSet_iff, effDomain_ropenCore hPhi hS hne,
    supportFun_ropenCore hPhi hS hne]

theorem singleAffineEVar_ropenCore {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) (hne : (singleHyp Phi S).Nonempty) :
    singleAffineEVar Phi (ropenCore Phi S) = singleAffineEVar Phi S := by
  classical
  funext lam x
  have hE : effDomain Phi (ropenCore Phi S) = effDomain Phi S :=
    effDomain_ropenCore hPhi hS hne
  have hσ : supportFun Phi (ropenCore Phi S) lam = supportFun Phi S lam :=
    congrFun (supportFun_ropenCore hPhi hS hne) lam
  by_cases hx : x ∈ effDomain Phi S
  · have hx' : x ∈ effDomain Phi (ropenCore Phi S) := hE.symm ▸ hx
    by_cases htop : supportFun Phi S lam = ⊤
    · have htop' : supportFun Phi (ropenCore Phi S) lam = ⊤ := hσ.trans htop
      rw [singleAffineEVar_def, singleAffineEVar_def]
      simp [hx, hx', htop, htop']
    · by_cases hbot : supportFun Phi S lam = ⊥
      · have hbot' : supportFun Phi (ropenCore Phi S) lam = ⊥ := hσ.trans hbot
        rw [singleAffineEVar_def, singleAffineEVar_def]
        simp [hx, hx', hbot, hσ]
      · have htop' : supportFun Phi (ropenCore Phi S) lam ≠ ⊤ := fun h ↦ htop (hσ.symm.trans h)
        have hbot' : supportFun Phi (ropenCore Phi S) lam ≠ ⊥ := fun h ↦ hbot (hσ.symm.trans h)
        rw [singleAffineEVar_of_mem_of_ne hx' hbot' htop',
          singleAffineEVar_of_mem_of_ne hx hbot htop, hσ]
  · have hx' : x ∉ effDomain Phi (ropenCore Phi S) := fun h ↦ hx (hE ▸ h)
    rw [singleAffineEVar_of_notMem hx', singleAffineEVar_of_notMem hx]

theorem condHyp_ropenCore_subset {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    condHyp Phi (ropenCore Phi S) ⊆ condHyp Phi S :=
  condHyp_mono (ropenCore_subset Phi S)

end RopenReduction

/-! ### Single-Step Affine E-Variables and Predictable Affine E-Processes -/

section AffineEValidity

private lemma integral_mem_affineSpan_effDomain {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) {P : Measure X} (hP : P ∈ singleHyp Phi S) :
    (∫ x, Phi x ∂P) ∈ (affineSpan ℝ (Phi '' effDomain Phi S) : Set (Fin m → ℝ)) := by
  have hE_meas : MeasurableSet (effDomain Phi S) := measurableSet_effDomain hPhi hS
  have hP_compl : P (effDomain Phi S)ᶜ = 0 := measure_effDomain_compl_eq_zero hPhi hS hP
  obtain ⟨hP_prob, hP_int, _⟩ := mem_singleHyp_iff.mp hP
  exact convexHull_min (subset_affineSpan ℝ (Phi '' effDomain Phi S))
    (affineSpan ℝ (Phi '' effDomain Phi S)).convex
    (integral_mem_convexHull_image hPhi hE_meas hP_int hP_compl)

private lemma supportFun_ne_bot_and_ne_top_of_mem {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S) {lam : Fin m → ℝ}
    (hlam : lam ∈ affineParamSet Phi S) {P : Measure X} (hP : P ∈ singleHyp Phi S) :
    supportFun Phi S lam ≠ ⊥ ∧ supportFun Phi S lam ≠ ⊤ := by
  have hmean_aff := integral_mem_affineSpan_effDomain hPhi hS hP
  obtain ⟨hP_prob, _, hP_S⟩ := mem_singleHyp_iff.mp hP
  have hle_sup : ((dotProduct lam (∫ x, Phi x ∂P) : ℝ) : EReal) ≤ supportFun Phi S lam := by
    rw [supportFun_apply]
    exact le_biSup (fun y ↦ ((dotProduct lam y : ℝ) : EReal)) ⟨hP_S, hmean_aff⟩
  have hbot : supportFun Phi S lam ≠ ⊥ := by
    intro h
    rw [h] at hle_sup
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle_sup)
  have hE_ne : (effDomain Phi S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 := measure_effDomain_eq_one hPhi hS hP
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x₀, hx₀⟩ := hE_ne
  have hsup_le : supportFun Phi S lam ≤ ((1 + dotProduct lam (Phi x₀) : ℝ) : EReal) :=
    mem_affineParamSet_iff.mp hlam x₀ hx₀
  have htop : supportFun Phi S lam ≠ ⊤ := by
    intro h
    rw [h] at hsup_le
    exact EReal.coe_ne_top _ (top_le_iff.mp hsup_le)
  exact ⟨hbot, htop⟩

/-- **Single-step affine e-variable validity** (`lemma:EePevar`): every `e_λ` with `λ ∈ Λ_{Φ, S}`
is an e-variable for `ℋ_{Φ, S}`. -/
theorem isSingleEVar_singleAffineEVar {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S)
    {lam : Fin m → ℝ} (hlam : lam ∈ affineParamSet Phi S) :
    IsSingleEVar (singleHyp Phi S) (singleAffineEVar Phi S lam) := by
  refine isSingleEVar_iff.mpr
    ⟨measurable_singleAffineEVar hPhi (measurableSet_effDomain hPhi hS) lam, fun P hP ↦ ?_⟩
  obtain ⟨hbot, htop⟩ := supportFun_ne_bot_and_ne_top_of_mem hPhi hS hlam hP
  have hP_compl : P (effDomain Phi S)ᶜ = 0 := measure_effDomain_compl_eq_zero hPhi hS hP
  have hmean_aff := integral_mem_affineSpan_effDomain hPhi hS hP
  obtain ⟨hP_prob, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
  have hle_sup : ((dotProduct lam (∫ x, Phi x ∂P) : ℝ) : EReal) ≤ supportFun Phi S lam := by
    rw [supportFun_apply]
    exact le_biSup (fun y ↦ ((dotProduct lam y : ℝ) : EReal)) ⟨hP_S, hmean_aff⟩
  let σ : ℝ := (supportFun Phi S lam).toReal
  have hσ_coe : (σ : EReal) = supportFun Phi S lam := EReal.coe_toReal htop hbot
  have hdot_le_σ : dotProduct lam (∫ x, Phi x ∂P) ≤ σ := by
    rw [← hσ_coe, EReal.coe_le_coe_iff] at hle_sup
    exact hle_sup
  have hae_E : ∀ᵐ x ∂P, x ∈ effDomain Phi S := ae_iff.mpr hP_compl
  let g : X → ℝ := fun x ↦ 1 + dotProduct lam (Phi x) - σ
  have hg_nonneg_ae : 0 ≤ᵐ[P] g := hae_E.mono fun x hx ↦ by
    have hle := mem_affineParamSet_iff.mp hlam x hx
    rw [← hσ_coe, EReal.coe_le_coe_iff] at hle
    change 0 ≤ 1 + dotProduct lam (Phi x) - σ
    linarith
  have hg_int : Integrable g P :=
    ((integrable_const (1 : ℝ)).add ((dotProductCLM lam).integrable_comp hP_int)).sub
      (integrable_const σ)
  have hg_mean : ∫ x, g x ∂P = 1 + dotProduct lam (∫ x, Phi x ∂P) - σ := by
    change ∫ x, (1 + dotProductCLM lam (Phi x) - σ) ∂P = _
    rw [integral_sub (f := fun x ↦ 1 + dotProductCLM lam (Phi x)) (g := fun _ ↦ σ)
      ((integrable_const (1 : ℝ)).add ((dotProductCLM lam).integrable_comp hP_int))
      (integrable_const σ),
      integral_add (f := fun _ : X ↦ (1 : ℝ)) (g := fun x ↦ dotProductCLM lam (Phi x))
        (integrable_const (1 : ℝ)) ((dotProductCLM lam).integrable_comp hP_int),
      (dotProductCLM lam).integral_comp_comm hP_int, integral_const, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul,
      dotProductCLM_apply]
  have hae_eq : singleAffineEVar Phi S lam =ᵐ[P] fun x ↦ ENNReal.ofReal (g x) :=
    hae_E.mono fun x hx ↦ singleAffineEVar_of_mem_of_ne hx hbot htop
  rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg_ae,
    hg_mean]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

private lemma evalProcessAt_congr_time {X : Type*} {E : (t : ℕ) → (Fin t → X) → ℝ≥0∞}
    {τ₁ τ₂ : (ℕ → X) → WithTop ℕ} {ω : ℕ → X} (h : τ₁ ω = τ₂ ω) :
    evalProcessAt E τ₁ ω = evalProcessAt E τ₂ ω := by
  simp [evalProcessAt_def, h]

private lemma finSnoc_seqPrefix {X : Type*} (n : ℕ) (ω : ℕ → X) :
    @Fin.snoc n (fun _ ↦ X) (seqPrefix n ω) (ω n) = seqPrefix (n + 1) ω := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [seqPrefix_apply]
  · simp [Fin.snoc_castSucc, seqPrefix_apply]

private lemma measurable_finSnoc {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (fun p : (Fin n → X) × X ↦ @Fin.snoc n (fun _ ↦ X) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using measurable_snd
  · simp_rw [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- **Sequential affine e-process validity** (`lemma:EePinfeproc`): every predictable product
process `E^{λ^∞}` with `λ^∞ ∈ Λ_{Φ, S}^∞` is an e-process for `ℋ_{Φ, S}^∞`. -/
theorem isSeqEProcess_seqAffineProcess {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {m : ℕ} {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (hPhi : Measurable Phi) (hS : Convex ℝ S)
    {lam : (t : ℕ) → (Fin t → X) → (Fin m → ℝ)}
    (hlam : IsSeqAffineParam Phi S lam) :
    IsSeqEProcess (condHyp Phi S) (seqAffineProcess Phi S lam) := by
  have hE_meas : MeasurableSet (effDomain Phi S) := measurableSet_effDomain hPhi hS
  have hlam_meas : ∀ t, Measurable (lam t) := fun t ↦ ((isSeqAffineParam_iff.mp hlam) t).1
  have hlam_param : ∀ t, ∀ x ∈ seqDom (effDomain Phi S) t, lam t x ∈ affineParamSet Phi S :=
    fun t ↦ ((isSeqAffineParam_iff.mp hlam) t).2
  let E := seqAffineProcess Phi S lam
  have hE_nonneg : IsNonnegProcess E := isNonnegProcess_seqAffineProcess hPhi hE_meas hlam_meas
  refine isSeqEProcess_iff.mpr ⟨hE_nonneg, fun x₀ ↦ by simp, fun P hP τ hτ ↦ ?_⟩
  have : IsProbabilityMeasure P := (mem_condHyp_iff.mp hP).1
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty X := ⟨ω₀ 0⟩
  obtain ⟨hτ_stop, T, hτ_le⟩ := isBoundedStoppingTime_iff.mp hτ
  let M : ℕ → (ℕ → X) → ℝ≥0∞ := fun k ω ↦ evalProcessAt E (fun ω' ↦ min (τ ω') (k : WithTop ℕ)) ω
  have hM_step : ∀ n : ℕ, ∫⁻ ω, M (n + 1) ω ∂P ≤ ∫⁻ ω, M n ω ∂P := by
    intro n
    let A : Set (ℕ → X) := {ω | τ ω ≤ (n : WithTop ℕ)}
    have hA_filt : MeasurableSet[seqFiltration X n] A := hτ_stop.measurableSet_le n
    have hA_meas : MeasurableSet A := (seqFiltration X).le n A hA_filt
    have hA_comap : MeasurableSet[MeasurableSpace.pi.comap (seqPrefix n)] A := by
      rwa [← seqFiltration_apply]
    obtain ⟨B₀, hB₀_meas, hB₀_eq⟩ := hA_comap
    let B : Set (Fin n → X) := B₀ᶜ
    have hB_meas : MeasurableSet B := hB₀_meas.compl
    have hAc_eq : Aᶜ = (seqPrefix n) ⁻¹' B := by
      rw [← hB₀_eq]
      rfl
    have hsplit_succ : ∫⁻ ω, M (n + 1) ω ∂P =
        (∫⁻ ω in A, M (n + 1) ω ∂P) + ∫⁻ ω in Aᶜ, M (n + 1) ω ∂P :=
      (lintegral_add_compl (M (n + 1)) hA_meas).symm
    have hsplit_n : ∫⁻ ω, M n ω ∂P =
        (∫⁻ ω in A, M n ω ∂P) + ∫⁻ ω in Aᶜ, M n ω ∂P :=
      (lintegral_add_compl (M n) hA_meas).symm
    have hOn_A : ∫⁻ ω in A, M (n + 1) ω ∂P = ∫⁻ ω in A, M n ω ∂P := by
      refine setLIntegral_congr_fun hA_meas fun ω hω ↦ ?_
      have hω0 : min (τ ω) (n : WithTop ℕ) = τ ω := min_eq_left hω
      have hω1 : min (τ ω) ((n + 1 : ℕ) : WithTop ℕ) = τ ω :=
        min_eq_left (le_trans hω (WithTop.coe_le_coe.mpr (Nat.le_succ n)))
      exact evalProcessAt_congr_time (hω1.trans hω0.symm)
    have hOn_Ac_n : ∫⁻ ω in Aᶜ, M n ω ∂P = ∫⁻ ω in Aᶜ, E n (seqPrefix n ω) ∂P := by
      refine setLIntegral_congr_fun hA_meas.compl fun ω hω ↦ ?_
      have hω_lt : (n : WithTop ℕ) < τ ω := lt_of_not_ge hω
      exact evalProcessAt_coe (min_eq_right hω_lt.le)
    have hOn_Ac_succ :
        ∫⁻ ω in Aᶜ, M (n + 1) ω ∂P = ∫⁻ ω in Aᶜ, E (n + 1) (seqPrefix (n + 1) ω) ∂P := by
      refine setLIntegral_congr_fun hA_meas.compl fun ω hω ↦ ?_
      have hω_lt : (n : WithTop ℕ) < τ ω := lt_of_not_ge hω
      have hω_le : ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        cases hτ_ω : τ ω with
        | top => exact le_top
        | coe k =>
          have hnk : n < k := by simpa [hτ_ω] using hω_lt
          exact WithTop.coe_le_coe.mpr hnk
      exact evalProcessAt_coe (min_eq_right hω_le)
    rw [hsplit_succ, hsplit_n, hOn_A, hOn_Ac_succ, hOn_Ac_n]
    refine add_le_add le_rfl ?_
    let μn : Kernel (Fin n → X) X := condDistrib (fun ω' ↦ ω' n) (seqPrefix n) P
    let g : (Fin n → X) × X → ℝ≥0∞ := fun p ↦ E (n + 1) (@Fin.snoc n (fun _ ↦ X) p.1 p.2)
    have hg_meas : Measurable g :=
      ((isNonnegProcess_iff.mp hE_nonneg) (n + 1)).comp (measurable_finSnoc n)
    have hX_meas : Measurable (seqPrefix (X := X) n) := measurable_seqPrefix n
    have hY_meas : Measurable (fun ω : ℕ → X ↦ ω n) := measurable_pi_apply n
    have hcomp_prod : (P.map (seqPrefix n)) ⊗ₘ μn = P.map fun ω ↦ (seqPrefix n ω, ω n) :=
      compProd_map_condDistrib hX_meas.aemeasurable hY_meas.aemeasurable
    have hlhs : ∫⁻ ω in Aᶜ, E (n + 1) (seqPrefix (n + 1) ω) ∂P =
        ∫⁻ ω in Aᶜ, ∫⁻ y, g (seqPrefix n ω, y) ∂(μn (seqPrefix n ω)) ∂P := by
      have hpre : (fun ω : ℕ → X ↦ (seqPrefix n ω, ω n)) ⁻¹' (B ×ˢ Set.univ) = Aᶜ := by
        ext ω
        simp [hAc_eq]
      have h1 : ∫⁻ ω in Aᶜ, E (n + 1) (seqPrefix (n + 1) ω) ∂P =
          ∫⁻ ω in (fun ω' : ℕ → X ↦ (seqPrefix n ω', ω' n)) ⁻¹' (B ×ˢ Set.univ),
            g (seqPrefix n ω, ω n) ∂P := by
        rw [hpre]
        refine setLIntegral_congr_fun hA_meas.compl fun ω _ ↦ ?_
        simp only [g, finSnoc_seqPrefix]
      rw [h1, ← setLIntegral_map (hB_meas.prod MeasurableSet.univ) hg_meas
        (hX_meas.prodMk hY_meas), ← hcomp_prod,
        Measure.setLIntegral_compProd hg_meas hB_meas MeasurableSet.univ]
      simp_rw [Measure.restrict_univ]
      rw [setLIntegral_map hB_meas hg_meas.lintegral_kernel_prod_right' hX_meas, hAc_eq]
    rw [hlhs]
    refine setLIntegral_mono_ae' hA_meas.compl ?_
    have h_ae_hyp := ae_condDistrib_mem_singleHyp_of_mem_condHyp hPhi hP n
    have h_ae_dom := ae_seqPrefix_mem_seqDom_of_mem_condHyp hPhi hS hP n
    filter_upwards [h_ae_hyp, h_ae_dom] with ω hω_hyp hω_dom _
    have hg_eq : ∀ y : X, g (seqPrefix n ω, y) =
        mulTop (E n (seqPrefix n ω))
          (singleAffineEVar Phi S (lam n (seqPrefix n ω)) y) := by
      intro y
      dsimp only [g, E]
      rw [seqAffineProcess_succ]
      have hprev : (fun i : Fin n ↦ @Fin.snoc n (fun _ ↦ X) (seqPrefix n ω) y i.castSucc) =
          seqPrefix n ω := by
        ext i
        simp [Fin.snoc_castSucc]
      have hlast : @Fin.snoc n (fun _ ↦ X) (seqPrefix n ω) y (Fin.last n) = y :=
        Fin.snoc_last _ _
      dsimp only
      rw [hprev, hlast]
      simp only [hω_dom, ↓reduceIte]
    simp_rw [hg_eq]
    by_cases htop : E n (seqPrefix n ω) = ⊤
    · simp only [htop, mulTop_top_left, lintegral_const, measure_univ, mul_one, le_top]
    · have hparam := hlam_param n (seqPrefix n ω) hω_dom
      obtain ⟨hbot_sup, htop_sup⟩ := supportFun_ne_bot_and_ne_top_of_mem hPhi hS hparam hω_hyp
      have hae_E : ∀ᵐ y ∂(μn (seqPrefix n ω)), y ∈ effDomain Phi S :=
        ae_iff.mpr (measure_effDomain_compl_eq_zero hPhi hS hω_hyp)
      have hae_mul : (fun y ↦ mulTop (E n (seqPrefix n ω))
            (singleAffineEVar Phi S (lam n (seqPrefix n ω)) y)) =ᵐ[μn (seqPrefix n ω)]
          fun y ↦ E n (seqPrefix n ω) * singleAffineEVar Phi S (lam n (seqPrefix n ω)) y :=
        hae_E.mono fun y hy ↦ by
          have hy_ne_top : singleAffineEVar Phi S (lam n (seqPrefix n ω)) y ≠ ⊤ := by
            rw [singleAffineEVar_of_mem_of_ne hy hbot_sup htop_sup]
            exact ENNReal.ofReal_ne_top
          exact mulTop_of_ne_top htop hy_ne_top
      rw [lintegral_congr_ae hae_mul,
        lintegral_const_mul _ (measurable_singleAffineEVar hPhi hE_meas _)]
      have hevar := (isSingleEVar_iff.mp (isSingleEVar_singleAffineEVar hPhi hS hparam)).2
        (μn (seqPrefix n ω)) hω_hyp
      calc
        E n (seqPrefix n ω) *
            ∫⁻ y, singleAffineEVar Phi S (lam n (seqPrefix n ω)) y ∂(μn (seqPrefix n ω))
          ≤ E n (seqPrefix n ω) * 1 := by gcongr
        _ = E n (seqPrefix n ω) := mul_one _
  have hM_le_zero : ∀ k : ℕ, ∫⁻ ω, M k ω ∂P ≤ ∫⁻ ω, M 0 ω ∂P := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hM_step k).trans ih
  have hM_T : M T = evalProcessAt E τ := by
    ext ω
    exact evalProcessAt_congr_time (min_eq_left (hτ_le ω))
  have hM_0 : ∫⁻ ω, M 0 ω ∂P = 1 := by
    have h0 : M 0 = fun _ ↦ (1 : ℝ≥0∞) := by
      ext ω
      have hmin0 : min (τ ω) ((0 : ℕ) : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) :=
        min_eq_right bot_le
      change evalProcessAt E (fun ω' ↦ min (τ ω') ((0 : ℕ) : WithTop ℕ)) ω = 1
      rw [evalProcessAt_coe (τ := fun ω' ↦ min (τ ω') ((0 : ℕ) : WithTop ℕ)) hmin0]
      simp [E]
    rw [h0, lintegral_one, measure_univ]
  rw [← hM_T]
  exact (hM_le_zero T).trans_eq hM_0

end AffineEValidity

end Papers.arxiv_2606_06769
