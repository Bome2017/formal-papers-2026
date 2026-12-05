module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09609.StaticCounterexamples
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.Clopen

import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Stratification, Connected-Component, and Manifold Counterexamples for PDVIs

Formalizes the refutations of Theorem 3 (`\label{thm:connected_components_bound}`), Theorem 5
(`\label{thm:structural_properties_general}` topological and Lebesgue-measure claims), and the
Section 5.3 `(B2)` `C¹` manifold claim from Huang, Li, and Wang (`arXiv:2606.09609`,
`PDVI.tex`), strictly inside `Papers.«arxiv-2606.09609»`.

## Main declarations

- `thm3_counterexample_unbounded_deg_g`, `thm3_counterexample_unbounded_deg_g_archimedean`:
  refutations of Theorem 3 (`\label{thm:connected_components_bound}`) at `p = 1` and with
  Remark 1's Archimedean ball constraint at `p = 2`.
- `diskContPDVI`: unit-disk PDVI witness for Theorem 5(i).
- `thm5_contRegion_not_closed`, `thm5_volume_contRegion_pos`,
  `thm5_volume_contRegion_pos_nonconstant_F`,
  `thm5_intRegion_not_open_and_bdryRegion_not_closed`: refutations of Theorem 5
  (`\label{thm:structural_properties_general}`).
- `corner_graphS_not_c1_curve_through_origin`: refutation of the Section 5.3 `(B2)` `C¹`
  manifold claim.
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2606_09609

private lemma volume_fin_one_univ_aux : (volume : Measure (Fin 1 → ℝ)) Set.univ = ⊤ := by
  have hpi : (Set.univ : Set (Fin 1 → ℝ)) = Set.univ.pi fun _ : Fin 1 ↦ Set.univ := by
    ext x
    simp
  rw [hpi]
  change Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ ↦ Set.univ) = ⊤
  rw [Measure.pi_pi]
  simp

/-! ### 1. Theorem 3 Refutation (`PDVI.tex:298-303`, `\label{thm:connected_components_bound}`) -/

section Theorem3Refutation

private lemma prod_range_two_mul {α : Type*} [CommMonoid α] (φ : ℕ → α) (m : ℕ) :
    ∏ j ∈ Finset.range (2 * m), φ j = ∏ k ∈ Finset.range m, (φ (2 * k) * φ (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, mul_assoc]

private lemma neg_prod_range_nonneg_iff (M : ℕ) (t : ℝ) :
    0 ≤ -∏ j ∈ Finset.range (2 * (M + 1)), (t - (j : ℝ)) ↔
      ∃ k : Fin (M + 1), 2 * (k : ℝ) ≤ t ∧ t ≤ 2 * (k : ℝ) + 1 := by
  rw [prod_range_two_mul, neg_nonneg]
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hpos : 0 < ∏ k ∈ Finset.range (M + 1),
        ((t - (2 * k : ℕ)) * (t - ((2 * k + 1 : ℕ) : ℝ))) := by
      refine Finset.prod_pos fun k hk ↦ ?_
      have hk_lt : k < M + 1 := Finset.mem_range.mp hk
      rcases lt_or_ge t (2 * (k : ℝ)) with hlt | hge
      · have h1 : t - (2 * k : ℕ) < 0 := by push_cast; linarith
        have h2 : t - ((2 * k + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
        exact mul_pos_of_neg_of_neg h1 h2
      · have hgt : 2 * (k : ℝ) + 1 < t := hnone ⟨k, hk_lt⟩ hge
        have h1 : 0 < t - (2 * k : ℕ) := by push_cast; linarith
        have h2 : 0 < t - ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact mul_pos h1 h2
    exact hle.not_gt hpos
  · rintro ⟨⟨k₀, hk₀⟩, hlo, hhi⟩
    rw [← Finset.mul_prod_erase (Finset.range (M + 1)) _ (Finset.mem_range.mpr hk₀)]
    have hfac : (t - (2 * k₀ : ℕ)) * (t - ((2 * k₀ + 1 : ℕ) : ℝ)) ≤ 0 := by
      have h1 : 0 ≤ t - (2 * k₀ : ℕ) := by push_cast; linarith
      have h2 : t - ((2 * k₀ + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hrest : 0 ≤ ∏ k ∈ (Finset.range (M + 1)).erase k₀,
        ((t - (2 * k : ℕ)) * (t - ((2 * k + 1 : ℕ) : ℝ))) := by
      refine Finset.prod_nonneg fun k hk ↦ ?_
      have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
        have h1 : 0 ≤ t - (2 * k : ℕ) := by push_cast; linarith
        have h2 : 0 ≤ t - ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact mul_nonneg h1 h2
      · have hle : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
        have h1 : t - (2 * k : ℕ) ≤ 0 := by push_cast; linarith
        have h2 : t - ((2 * k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    exact mul_nonpos_of_nonpos_of_nonneg hfac hrest

private lemma thm3_g0_zero_mem_range_and_pderiv_ne_zero (N : ℕ) (z : Fin 1 → ℂ)
    (hz : MvPolynomial.eval z
      (map (algebraMap ℝ ℂ) (-∏ j ∈ Finset.range N, (X 0 - C (j : ℝ)))) = 0) :
    (∃ j₀ ∈ Finset.range N, z 0 = (j₀ : ℂ)) ∧
      MvPolynomial.eval z
        (pderiv 0 (map (algebraMap ℝ ℂ) (-∏ j ∈ Finset.range N, (X 0 - C (j : ℝ))))) ≠ 0 := by
  have hprod_zero : ∏ j ∈ Finset.range N, (z 0 - (j : ℂ)) = 0 := by
    simpa [map_neg, map_prod, map_sub, map_X, map_C, eval_X, eval_C, neg_eq_zero] using hz
  obtain ⟨j₀, hj₀, hzj₀⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
  have hzj₀' : z 0 = (j₀ : ℂ) := sub_eq_zero.mp hzj₀
  refine ⟨⟨j₀, hj₀, hzj₀'⟩, ?_⟩
  have hp_factor :
      map (algebraMap ℝ ℂ)
        (-∏ j ∈ Finset.range N, (X (0 : Fin 1) - C (j : ℝ))) =
        -((X (0 : Fin 1) - C (j₀ : ℂ)) *
          ∏ j ∈ (Finset.range N).erase j₀, (X (0 : Fin 1) - C (j : ℂ))) := by
    simp only [map_neg, map_prod, map_sub, map_X]
    rw [Finset.mul_prod_erase (Finset.range N)
      (fun j ↦ (X (0 : Fin 1) - C (j : ℂ))) hj₀]
    simp
  rw [hp_factor, map_neg, Derivation.leibniz, map_neg, map_add, smul_eq_mul, smul_eq_mul]
  have hz_fac : MvPolynomial.eval z (X 0 - C (j₀ : ℂ)) = 0 := by
    simp [hzj₀']
  have hp_lin : MvPolynomial.eval z (pderiv 0 (X 0 - C (j₀ : ℂ))) = 1 := by
    simp
  rw [eval_mul, hz_fac, zero_mul, zero_add, eval_mul, hp_lin, mul_one, neg_ne_zero]
  simp only [map_prod, map_sub, eval_X, eval_C, hzj₀']
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
  exact sub_ne_zero.mpr (by exact_mod_cast hjne.symm)

private lemma thm3_card_components_of_feasibleSet {p : ℕ} (P : PDVISystem 1 1 p) (B : ℕ)
    (hF : P.F = 0) (hns : P.IsNonsingular)
    (hfeas : P.feasibleSet =
      ⋃ k : Fin (B + 1), {u : Fin 1 → ℝ | 2 * (k : ℝ) ≤ u 0 ∧ u 0 ≤ 2 * (k : ℝ) + 1}) :
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧
      (∀ j : Fin 1, (P.F j).totalDegree ≤ 1) ∧ (0 : Fin 1 → ℝ) ∈ P.paramFeasibleSet ∧
      Nat.card (ConnectedComponents ↥(P.solSet 0)) = B + 1 := by
  have hcore : P.SatisfiesAssCore :=
    { nonempty := by
        rw [hfeas]
        refine ⟨0, Set.mem_iUnion.mpr ⟨⟨0, Nat.succ_pos B⟩, ?_⟩⟩
        norm_num
      compact := by
        have hsub : P.feasibleSet ⊆ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc 0 (2 * (B : ℝ) + 1) := by
          rw [hfeas]
          intro u hu i _
          fin_cases i
          dsimp
          rcases Set.mem_iUnion.mp hu with ⟨k, hk1, hk2⟩
          have hk_le : (k : ℝ) ≤ B := by exact_mod_cast Nat.le_of_lt_succ k.2
          exact ⟨by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k], by linarith⟩
        exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
          P.isClosed_feasibleSet hsub
      licq := fun u _ ↦ PDVISystem.IsNonsingular.hasLICQAt _ hns u }
  have hint : (interior P.feasibleSet).Nonempty := by
    refine ⟨![1 / 2], mem_interior.mpr ⟨{u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1}, ?_, ?_, by norm_num⟩⟩
    · intro u hu
      rw [hfeas]
      exact Set.mem_iUnion.mpr ⟨⟨0, Nat.succ_pos B⟩, by simpa using ⟨hu.1.le, hu.2.le⟩⟩
    · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
  have hdeg : ∀ j : Fin 1, (P.F j).totalDegree ≤ 1 := fun j ↦ by
    simp [hF]
  have hsol0 : P.solSet 0 = P.feasibleSet := by
    ext u
    rw [PDVISystem.mem_solSet_iff]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, fun z _ ↦ ?_⟩⟩
    simp [PDVISystem.evalF_apply, hF]
  have h0dom : (0 : Fin 1 → ℝ) ∈ P.paramFeasibleSet := by
    rw [PDVISystem.mem_paramFeasibleSet_iff, hsol0]
    exact hcore.nonempty
  let U : Fin (B + 1) → Set ↥(P.solSet 0) :=
    fun k ↦ {u | 2 * (k : ℝ) ≤ u.1 0 ∧ u.1 0 ≤ 2 * (k : ℝ) + 1}
  have hclosed_U : ∀ k : Fin (B + 1), IsClosed (U k) := fun k ↦
    ((isClosed_le continuous_const ((continuous_apply 0).comp continuous_subtype_val)).inter
      (isClosed_le ((continuous_apply 0).comp continuous_subtype_val) continuous_const))
  have hdisj_U : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      linarith [hui.2, huj.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      linarith [huj.2, hui.1]
  have hunion_U : ⋃ k : Fin (B + 1), U k = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, Set.mem_ofPred_eq]
    have hu : u.1 ∈ P.feasibleSet := hsol0 ▸ u.2
    rw [hfeas, Set.mem_iUnion] at hu
    exact hu
  have hclopen_U : ∀ k : Fin (B + 1), IsClopen (U k) := fun k ↦ by
    refine ⟨hclosed_U k, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl : (U k)ᶜ = ⋃ j ∈ (Finset.univ.erase k), U j := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hnot
        have hu : u ∈ ⋃ j : Fin (B + 1), U j := hunion_U.symm ▸ Set.mem_univ u
        rcases Set.mem_iUnion.mp hu with ⟨j, hj⟩
        exact ⟨j, fun hjk ↦ hnot (hjk ▸ hj), hj⟩
      · rintro ⟨j, hjk, hj⟩ hk
        exact Set.disjoint_left.mp (hdisj_U hjk) hj hk
    rw [hcompl]
    exact isClosed_biUnion_finset fun j _ ↦ hclosed_U j
  have hconn_U : ∀ k : Fin (B + 1), IsConnected (U k) := fun k ↦ by
    let I_k := Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)
    have hIc : IsConnected I_k := isConnected_Icc (by linarith)
    have : ConnectedSpace ↥I_k := Subtype.connectedSpace hIc
    let φ : ↥I_k → ↥(P.solSet 0) :=
      fun t ↦ ⟨fun _ ↦ t.1, by rw [hsol0, hfeas, Set.mem_iUnion]; exact ⟨k, t.2⟩⟩
    have hφ_cont : Continuous φ :=
      (continuous_pi fun _ ↦ continuous_subtype_val).subtype_mk _
    have hrange : Set.range φ = U k := by
      ext u
      simp only [Set.mem_range, Subtype.exists, U, Set.mem_ofPred_eq]
      refine ⟨fun ⟨t, ht, htu⟩ ↦ ?_, fun hu ↦ ⟨u.1 0, hu, Subtype.ext ?_⟩⟩
      · have h0 : t = u.1 0 := congr_fun (congrArg Subtype.val htu) 0
        exact h0 ▸ ht
      · ext i; fin_cases i; rfl
    rw [← hrange, ← Set.image_univ]
    exact isConnected_univ.image φ hφ_cont.continuousOn
  let e := ConnectedComponents.equivOfIsClopenOfIsConnected hclopen_U hdisj_U hunion_U hconn_U
  have hcard : Nat.card (ConnectedComponents ↥(P.solSet 0)) = B + 1 := by
    rw [Nat.card_congr e, Nat.card_fin]
  exact ⟨hcore, hint, hdeg, h0dom, hcard⟩

/-- Counterexample to Theorem 3 (`\label{thm:connected_components_bound}`): even for
`n = m = p = 1`, `F = 0` (`totalDegree ≤ 1`), Assumption 1, nonempty interior, and complex
nonsingularity, the number of connected components of `𝒮(x)` is unbounded as `deg(g)` varies
(`PDVI.tex:298-303`). -/
theorem thm3_counterexample_unbounded_deg_g :
    ¬ ∃ B : ℕ, ∀ (P : PDVISystem 1 1 1),
      P.SatisfiesAssCore → (interior P.feasibleSet).Nonempty → P.IsNonsingular →
      (∀ j, (P.F j).totalDegree ≤ 1) →
      ∀ x ∈ P.paramFeasibleSet, Nat.card (ConnectedComponents ↥(P.solSet x)) ≤ B := by
  rintro ⟨B, hbound⟩
  let N : ℕ := 2 * (B + 1)
  let g₀ : MvPolynomial (Fin 1) ℝ := -∏ j ∈ Finset.range N, (X 0 - C (j : ℝ))
  let P : PDVISystem 1 1 1 := ⟨0, 0, ![g₀]⟩
  have hfeas : P.feasibleSet =
      ⋃ k : Fin (B + 1), {u : Fin 1 → ℝ | 2 * (k : ℝ) ≤ u 0 ∧ u 0 ≤ 2 * (k : ℝ) + 1} := by
    ext u
    rw [PDVISystem.mem_feasibleSet_iff]
    simp only [Fin.forall_fin_one, PDVISystem.evalg_apply, P, Matrix.cons_val_zero, g₀,
      map_neg, map_prod, map_sub, eval_X, eval_C, Set.mem_iUnion, Set.mem_ofPred_eq]
    simpa [N] using neg_prod_range_nonneg_iff B (u 0)
  have hns : P.IsNonsingular := by
    rw [PDVISystem.isNonsingular_iff]
    intro z
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have hsingle : Subsingleton {k : Fin 1 //
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g k)) = 0} :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have hc0 := congr_fun hc 0
    rw [Finset.sum_apply] at hc0
    have hs : ∑ k : {k : Fin 1 // MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g k)) = 0},
        c k * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) (P.g k.1))) =
        c idx * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) (P.g idx.1))) :=
      Finset.sum_eq_single idx (fun k _ hne ↦ (hne (Subsingleton.elim k idx)).elim)
        (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)
    have hterm : c idx * MvPolynomial.eval z
        (pderiv 0 (map (algebraMap ℝ ℂ) (P.g idx.1))) = 0 := by
      simpa [hs] using hc0
    have hidx0 : idx.1 = 0 := Subsingleton.elim idx.1 0
    have hz0 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₀) = 0 := by
      simpa [P, hidx0] using idx.2
    have hp_ne := (thm3_g0_zero_mem_range_and_pderiv_ne_zero N z hz0).2
    have hterm0 : c idx * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) g₀)) = 0 := by
      simpa [P, hidx0] using hterm
    exact (mul_eq_zero.mp hterm0).resolve_right hp_ne
  obtain ⟨hcore, hint, hdeg, h0dom, hcard⟩ :=
    thm3_card_components_of_feasibleSet P B rfl hns hfeas
  have hleC := hbound P hcore hint hns hdeg 0 h0dom
  omega

/-- Archimedean companion counterexample to Theorem 3 (`\label{thm:connected_components_bound}`):
even under all four standing assumptions (`SatisfiesAssCore`, nonempty interior, `IsNonsingular`,
and `SatisfiesArchimedean`) with `n = m = 1`, `p = 2`, and `F = 0` (`totalDegree ≤ 1`), appending
Remark 1's redundant ball constraint `(2B + 2)² - u₀²` still produces unboundedly many connected
components of `𝒮(x)` as `deg(g)` varies (`PDVI.tex:298-303`). -/
theorem thm3_counterexample_unbounded_deg_g_archimedean :
    ¬ ∃ B : ℕ, ∀ (P : PDVISystem 1 1 2),
      P.SatisfiesAssCore → (interior P.feasibleSet).Nonempty → P.IsNonsingular →
      P.SatisfiesArchimedean → (∀ j, (P.F j).totalDegree ≤ 1) →
      ∀ x ∈ P.paramFeasibleSet, Nat.card (ConnectedComponents ↥(P.solSet x)) ≤ B := by
  rintro ⟨B, hbound⟩
  let N : ℕ := 2 * (B + 1)
  let g₀ : MvPolynomial (Fin 1) ℝ := -∏ j ∈ Finset.range N, (X 0 - C (j : ℝ))
  let R : ℝ := (N : ℝ) ^ 2
  let g₁ : MvPolynomial (Fin 1) ℝ := C R - X 0 ^ 2
  let P : PDVISystem 1 1 2 := ⟨0, 0, ![g₀, g₁]⟩
  have hfeas : P.feasibleSet =
      ⋃ k : Fin (B + 1), {u : Fin 1 → ℝ | 2 * (k : ℝ) ≤ u 0 ∧ u 0 ≤ 2 * (k : ℝ) + 1} := by
    ext u
    rw [PDVISystem.mem_feasibleSet_iff, Fin.forall_fin_two]
    have hg0_iff : 0 ≤ P.evalg u 0 ↔
        ∃ k : Fin (B + 1), 2 * (k : ℝ) ≤ u 0 ∧ u 0 ≤ 2 * (k : ℝ) + 1 := by
      simp only [PDVISystem.evalg_apply, P, Matrix.cons_val_zero, g₀, map_neg, map_prod,
        map_sub, eval_X, eval_C]
      simpa [N] using neg_prod_range_nonneg_iff B (u 0)
    have hball_of_mem : ∀ k : Fin (B + 1), 2 * (k : ℝ) ≤ u 0 → u 0 ≤ 2 * (k : ℝ) + 1 →
        0 ≤ P.evalg u 1 := by
      intro k hk1 hk2
      have hk_le : (k : ℝ) ≤ B := by exact_mod_cast Nat.le_of_lt_succ k.2
      have hnonneg : 0 ≤ u 0 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      have hle_N : u 0 ≤ (N : ℝ) := by
        have hN : (N : ℝ) = 2 * (B : ℝ) + 2 := by push_cast [N]; ring
        linarith
      have hsq : u 0 ^ 2 ≤ R := by
        dsimp [R]
        nlinarith
      simp only [PDVISystem.evalg_apply, P, Matrix.cons_val_one, Matrix.cons_val_zero, g₁,
        map_sub, map_pow, eval_C, eval_X]
      linarith
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact hg0_iff.mp h.1
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨hg0_iff.mpr ⟨k, hk1, hk2⟩, hball_of_mem k hk1 hk2⟩
  have hns : P.IsNonsingular := by
    rw [PDVISystem.isNonsingular_iff]
    intro z
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    have hg0_g1_disj :
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₀) = 0 →
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₁) = 0 → False := by
      intro hz0 hz1
      obtain ⟨⟨j₀, hj₀, hzj₀⟩, _⟩ := thm3_g0_zero_mem_range_and_pderiv_ne_zero N z hz0
      have hj₀_lt : j₀ < N := Finset.mem_range.mp hj₀
      have hsq : (j₀ : ℂ) ^ 2 = (N : ℂ) ^ 2 := by
        have h1 : (N : ℂ) ^ 2 - z 0 ^ 2 = 0 := by
          simpa [g₁, R, map_sub, map_pow, map_C, map_X, eval_C, eval_X] using hz1
        rw [hzj₀] at h1
        exact (sub_eq_zero.mp h1).symm
      have hnat_sq : ((j₀ ^ 2 : ℕ) : ℂ) = ((N ^ 2 : ℕ) : ℂ) := by
        simpa using hsq
      have hsq_nat : j₀ ^ 2 = N ^ 2 := Nat.cast_injective hnat_sq
      nlinarith
    have hfin2 (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    have hsingle : Subsingleton {k : Fin 2 //
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g k)) = 0} := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      rcases hfin2 a.1 with ha | ha <;> rcases hfin2 b.1 with hb | hb
      · rw [ha, hb]
      · exfalso
        have ha0 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₀) = 0 := by
          simpa [P, ha] using a.2
        have hb1 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₁) = 0 := by
          simpa [P, hb] using b.2
        exact hg0_g1_disj ha0 hb1
      · exfalso
        have ha1 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₁) = 0 := by
          simpa [P, ha] using a.2
        have hb0 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₀) = 0 := by
          simpa [P, hb] using b.2
        exact hg0_g1_disj hb0 ha1
      · rw [ha, hb]
    have hc0 := congr_fun hc 0
    rw [Finset.sum_apply] at hc0
    have hs : ∑ k : {k : Fin 2 // MvPolynomial.eval z (map (algebraMap ℝ ℂ) (P.g k)) = 0},
        c k * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) (P.g k.1))) =
        c idx * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) (P.g idx.1))) :=
      Finset.sum_eq_single idx (fun k _ hne ↦ (hne (Subsingleton.elim k idx)).elim)
        (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)
    have hterm : c idx * MvPolynomial.eval z
        (pderiv 0 (map (algebraMap ℝ ℂ) (P.g idx.1))) = 0 := by
      simpa [hs] using hc0
    rcases hfin2 idx.1 with hi | hi
    · have hz0 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₀) = 0 := by
        simpa [P, hi] using idx.2
      have hp_ne := (thm3_g0_zero_mem_range_and_pderiv_ne_zero N z hz0).2
      have hterm0 : c idx * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) g₀)) = 0 := by
        simpa [P, hi] using hterm
      exact (mul_eq_zero.mp hterm0).resolve_right hp_ne
    · have hz1 : MvPolynomial.eval z (map (algebraMap ℝ ℂ) g₁) = 0 := by
        simpa [P, hi] using idx.2
      have hz_sq : z 0 ^ 2 = (N : ℂ) ^ 2 := by
        have h1 : (N : ℂ) ^ 2 - z 0 ^ 2 = 0 := by
          simpa [g₁, R, map_sub, map_pow, map_C, map_X, eval_C, eval_X] using hz1
        exact (sub_eq_zero.mp h1).symm
      have hN_ne : (N : ℂ) ≠ 0 := by
        exact_mod_cast (show N ≠ 0 by positivity)
      have hz_ne : z 0 ≠ 0 := by
        intro hz0
        rw [hz0, zero_pow two_ne_zero] at hz_sq
        exact (pow_ne_zero 2 hN_ne) hz_sq.symm
      have hp_eq : MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) g₁)) = -(2 * z 0) := by
        simp only [g₁, map_sub, map_C, map_pow, map_X]
        simp [Derivation.leibniz_pow]
      have hp_ne : MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) g₁)) ≠ 0 := by
        rw [hp_eq]
        exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hz_ne)
      have hterm1 : c idx * MvPolynomial.eval z (pderiv 0 (map (algebraMap ℝ ℂ) g₁)) = 0 := by
        simpa [P, hi] using hterm
      exact (mul_eq_zero.mp hterm1).resolve_right hp_ne
  have harch : P.SatisfiesArchimedean := by
    rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
    have hR : 0 < R := by positivity
    refine ⟨R, hR, 0, ![0, 1], IsSumSq.zero, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact IsSumSq.zero
      · exact IsSumSq.one
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one, g₁]
      ring
  obtain ⟨hcore, hint, hdeg, h0dom, hcard⟩ :=
    thm3_card_components_of_feasibleSet P B rfl hns hfeas
  have hleC := hbound P hcore hint hns harch hdeg 0 h0dom
  omega

end Theorem3Refutation

/-! ### 2. Theorem 5 Refutations (`PDVI.tex:367-424`, `thm:structural_properties_general`) -/

section Theorem5Refutations

/-- Unit-disk PDVI system `K = {u ∈ ℝ² | u₀² + u₁² ≤ 1}` with `F(x, u) = (-x₀, u₀ - x₁)`. -/
noncomputable def diskContPDVI : PDVISystem 2 2 1 where
  f := 0
  F := ![-X (Sum.inl 0), X (Sum.inr 0) - X (Sum.inl 1)]
  g := ![1 - X 0 ^ 2 - X 1 ^ 2]

theorem diskContPDVI_def :
    diskContPDVI = ⟨0, ![-X (Sum.inl 0), X (Sum.inr 0) - X (Sum.inl 1)],
      ![1 - X 0 ^ 2 - X 1 ^ 2]⟩ := by
  rfl

@[grind =]
theorem diskContPDVI_evalF_zero (x : Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    diskContPDVI.evalF x u 0 = -x 0 := by
  simp [diskContPDVI]

@[grind =]
theorem diskContPDVI_evalF_one (x : Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    diskContPDVI.evalF x u 1 = u 0 - x 1 := by
  simp [diskContPDVI]

@[simp, grind =]
theorem diskContPDVI_feasibleSet :
    diskContPDVI.feasibleSet = {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ 1} := by
  ext u
  rw [PDVISystem.mem_feasibleSet_iff]
  simp only [Fin.forall_fin_one, PDVISystem.evalg_apply, diskContPDVI, Matrix.cons_val_zero,
    map_sub, map_one, map_pow, eval_X, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem diskContPDVI_interior_nonempty : (interior diskContPDVI.feasibleSet).Nonempty := by
  rw [diskContPDVI_feasibleSet]
  refine ⟨0, mem_interior.mpr ⟨{u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 < 1}, ?_, ?_, ?_⟩⟩
  · intro u hu
    exact show u 0 ^ 2 + u 1 ^ 2 ≤ 1 from le_of_lt hu
  · exact isOpen_lt (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2)
      continuous_const
  · norm_num

theorem diskContPDVI_isNonsingular : diskContPDVI.IsNonsingular := by
  rw [PDVISystem.isNonsingular_iff]
  intro z
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hsingle : Subsingleton {k : Fin 1 //
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (diskContPDVI.g k)) = 0} :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hzero : 1 - z 0 ^ 2 - z 1 ^ 2 = 0 := by
    have hi0 : idx.1 = 0 := Subsingleton.elim idx.1 0
    simpa [diskContPDVI, hi0] using idx.2
  have hzj : ∃ j : Fin 2, z j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    rw [hnone 0, hnone 1] at hzero
    norm_num at hzero
  rcases hzj with ⟨j, hzj⟩
  have hcj := congr_fun hc j
  rw [Finset.sum_apply] at hcj
  have hs : ∑ k : {k : Fin 1 //
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (diskContPDVI.g k)) = 0},
      c k * MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (diskContPDVI.g k.1))) =
      c idx * MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (diskContPDVI.g idx.1))) :=
    Finset.sum_eq_single idx (fun k _ hne ↦ (hne (Subsingleton.elim k idx)).elim)
      (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)
  have hterm : c idx * MvPolynomial.eval z
      (pderiv j (map (algebraMap ℝ ℂ) (diskContPDVI.g idx.1))) = 0 := by
    simpa [hs] using hcj
  have hi0 : idx.1 = 0 := Subsingleton.elim idx.1 0
  have hj01 : j = 0 ∨ j = 1 := by
    rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hp : MvPolynomial.eval z
      (pderiv j (map (algebraMap ℝ ℂ) (diskContPDVI.g 0))) = -(2 * z j) := by
    rcases hj01 with rfl | rfl <;>
      · simp only [diskContPDVI, Matrix.cons_val_zero, map_sub, map_one, map_pow, map_X]
        simp [Derivation.leibniz_pow]
  rw [hi0, hp] at hterm
  exact (mul_eq_zero.mp hterm).resolve_right (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hzj))

theorem diskContPDVI_satisfiesAssCore : diskContPDVI.SatisfiesAssCore where
  nonempty := by
    rw [diskContPDVI_feasibleSet]
    exact ⟨0, by norm_num⟩
  compact := by
    rw [diskContPDVI_feasibleSet]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hcomp.of_isClosed_subset
      (isClosed_le (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2)
        continuous_const) ?_
    intro u hu i _
    have hu0 : u 0 ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_right (sq_nonneg (u 1))) hu
    have hu1 : u 1 ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_left (sq_nonneg (u 0))) hu
    fin_cases i
    · dsimp; exact abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)
    · dsimp; exact abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)
  licq u _ := PDVISystem.IsNonsingular.hasLICQAt _ diskContPDVI_isNonsingular u

theorem diskContPDVI_satisfiesArchimedean : diskContPDVI.SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  refine ⟨1, one_pos, 0, ![1], IsSumSq.zero, fun i ↦ by fin_cases i; exact IsSumSq.one, ?_⟩
  simp [Fin.sum_univ_two, diskContPDVI]
  ring

private lemma diskContPDVI_mem_contRegion {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    ![0, t] ∈ diskContPDVI.contRegion := by
  have hsub : {u : Fin 2 → ℝ | u 0 = t ∧ u 1 ^ 2 ≤ 1 - t ^ 2} ⊆ diskContPDVI.solSet ![0, t] := by
    intro u ⟨hu0, hu1⟩
    rw [PDVISystem.mem_solSet_iff, diskContPDVI_feasibleSet]
    refine ⟨show u 0 ^ 2 + u 1 ^ 2 ≤ 1 by rw [hu0]; linarith, fun z _ ↦ ?_⟩
    rw [Fin.sum_univ_two, diskContPDVI_evalF_zero, diskContPDVI_evalF_one]
    simp [hu0]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hdom : ![0, t] ∈ diskContPDVI.paramFeasibleSet := by
    rw [PDVISystem.mem_paramFeasibleSet_iff]
    exact ⟨![t, 0], hsub ⟨rfl, by simp [hpos.le]⟩⟩
  rw [PDVISystem.mem_contRegion_iff]
  refine ⟨hdom, ?_⟩
  let r : ℝ := Real.sqrt (1 - t ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  let X := Metric.ball (0 : Fin 1 → ℝ) r
  have : Nonempty ↥X := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  let emb : ↥X → Fin 2 → ℝ := fun s ↦ ![t, s.1 0]
  have hemb_cont : Continuous emb :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply 0).comp continuous_subtype_val
  have hemb : Topology.IsEmbedding emb :=
    Topology.IsEmbedding.of_comp hemb_cont
      (g := fun u : Fin 2 → ℝ ↦ (fun _ : Fin 1 ↦ u 1))
      (continuous_pi fun _ ↦ continuous_apply 1) <| by
        convert (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : ↥X → _))
          using 1
        ext s i; fin_cases i; rfl
  have hrange : Set.range emb ⊆ diskContPDVI.solSet ![0, t] := by
    rintro _ ⟨s, rfl⟩
    refine hsub ⟨rfl, ?_⟩
    have hlt : |s.1 0| < r := by
      have hs := (dist_pi_lt_iff hr).mp s.2 0
      simpa [Real.dist_eq] using hs
    have hsq : (s.1 0) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
    simpa [emb, r, Real.sq_sqrt hpos.le] using hsq
  exact TauCeti.le_semialgebraicDim hemb hrange Metric.isOpen_ball.isOpenEmbedding_subtypeVal

private lemma diskContPDVI_solSet_01 :
    diskContPDVI.solSet ![0, 1] = {![1, 0], ![0, 1]} := by
  ext u
  rw [PDVISystem.mem_solSet_iff, diskContPDVI_feasibleSet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hvi⟩
    have htest := hvi ![0, 1] (by norm_num)
    simp only [Fin.sum_univ_two, diskContPDVI_evalF_zero, diskContPDVI_evalF_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul, zero_add] at htest
    have hu0_le : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    rcases eq_or_lt_of_le hu0_le with hu0_eq | hu0_lt
    · left
      have hu1_eq : u 1 = 0 := by nlinarith [sq_nonneg (u 1)]
      ext i; fin_cases i <;> simp [hu0_eq, hu1_eq]
    · right
      have hu1_ge : 1 ≤ u 1 := by nlinarith
      have hu1_eq : u 1 = 1 := by nlinarith [sq_nonneg (u 0)]
      have hu0_eq : u 0 = 0 := by nlinarith [sq_nonneg (u 0)]
      ext i; fin_cases i <;> simp [hu0_eq, hu1_eq]
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, fun z _ ↦ ?_⟩
      rw [Fin.sum_univ_two, diskContPDVI_evalF_zero, diskContPDVI_evalF_one]
      norm_num
    · refine ⟨by norm_num, fun z hz ↦ ?_⟩
      simp only [Fin.sum_univ_two, diskContPDVI_evalF_zero, diskContPDVI_evalF_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_mul, zero_add, zero_sub]
      have hz1 : z 1 ≤ 1 := by nlinarith [sq_nonneg (z 0)]
      linarith

/-- Counterexample to Theorem 5(i) (`\label{thm:structural_properties_general}`): `𝒟_cont` is not
closed in `𝒟` even under Assumption 1, nonempty interior, complex nonsingularity, and the
Archimedean condition (`PDVI.tex:367-424`). -/
theorem thm5_contRegion_not_closed :
    let P := diskContPDVI
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧
      ¬ IsClosed ((Subtype.val : ↥P.paramFeasibleSet → Fin 2 → ℝ) ⁻¹' P.contRegion) := by
  intro P
  refine ⟨diskContPDVI_satisfiesAssCore, diskContPDVI_interior_nonempty,
    diskContPDVI_isNonsingular, diskContPDVI_satisfiesArchimedean, ?_⟩
  intro hclosed
  have hmem_k (k : ℕ) : ![0, 1 - 1 / ((k : ℝ) + 2)] ∈ P.contRegion := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := div_pos one_pos hk_pos
    have hinv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos two_pos]
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact diskContPDVI_mem_contRegion (by linarith) (by linarith)
  have h01_dom : ![0, 1] ∈ P.paramFeasibleSet := by
    rw [PDVISystem.mem_paramFeasibleSet_iff, diskContPDVI_solSet_01]
    exact ⟨![1, 0], Set.mem_insert _ _⟩
  let seq : ℕ → ↥P.paramFeasibleSet :=
    fun k ↦ ⟨![0, 1 - 1 / ((k : ℝ) + 2)], (P.mem_contRegion_iff.mp (hmem_k k)).1⟩
  have htend : Tendsto seq atTop (𝓝 ⟨![0, 1], h01_dom⟩) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [seq]
    · have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have h01_cont : ![0, 1] ∈ P.contRegion :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall fun k ↦ hmem_k k)
  have hdim_ge : (1 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (P.solSet ![0, 1]) :=
    (P.mem_contRegion_iff.mp h01_cont).2
  have hfin : (P.solSet ![0, 1]).Finite := by
    rw [diskContPDVI_solSet_01]
    exact (Set.finite_singleton _).insert _
  have hdim_le : TauCeti.semialgebraicDim (P.solSet ![0, 1]) ≤ 0 :=
    TauCeti.semialgebraicDim_le_zero_of_finite hfin
  have h10 : (1 : WithBot ℕ∞) ≤ 0 := hdim_ge.trans hdim_le
  norm_num at h10

/-- Counterexample to Theorem 5(i) (`\label{thm:structural_properties_general}`): `𝒟_cont` can have
strictly positive (even infinite) Lebesgue measure under Assumption 1, nonempty interior, complex
nonsingularity, and the Archimedean condition (`F = 0`, `K = [-1, 1]`). -/
theorem thm5_volume_contRegion_pos :
    let P := intervalPDVI 1 (-1) 1 0 0
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧ P.contRegion = Set.univ ∧ volume P.contRegion ≠ 0 := by
  intro P
  have hcore := intervalPDVI_satisfiesAssCore 1 (by norm_num : (-1 : ℝ) < 1) 0 0
  have hint := intervalPDVI_interior_nonempty 1 (by norm_num : (-1 : ℝ) < 1) 0 0
  have hns := intervalPDVI_isNonsingular 1 (by norm_num : (-1 : ℝ) < 1) 0 0
  have harch := intervalPDVI_satisfiesArchimedean 1 (by norm_num : (-1 : ℝ) < 1) 0 0
  have hcont : P.contRegion = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, PDVISystem.mem_contRegion_iff,
      PDVISystem.mem_paramFeasibleSet_iff]
    have hsol : P.solSet x = P.feasibleSet := by
      ext u
      rw [PDVISystem.mem_solSet_iff]
      exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, fun _ _ ↦ by simp [P, intervalPDVI_def]⟩⟩
    rw [hsol]
    refine ⟨hcore.nonempty, ?_⟩
    let X := Metric.ball (0 : Fin 1 → ℝ) 1
    have : Nonempty ↥X := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
    have hsub : Set.range (Subtype.val : ↥X → Fin 1 → ℝ) ⊆ P.feasibleSet := by
      rintro _ ⟨s, rfl⟩
      rw [intervalPDVI_feasibleSet]
      have hs := (dist_pi_lt_iff one_pos).mp s.2 0
      simpa [Real.dist_eq, abs_le] using hs.le
    exact TauCeti.le_semialgebraicDim Topology.IsEmbedding.subtypeVal hsub
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨hcore, hint, hns, harch, hcont, ?_⟩
  rw [hcont, volume_fin_one_univ_aux]
  exact ENNReal.top_ne_zero

/-- Nonconstant-`F` counterexample to Theorem 5(i) (`\label{thm:structural_properties_general}`):
for `boxPDVI` (`K = [-1, 1]²`, `F(x, u) = (u₀ - x₀, 0)`), `𝒟_cont = ℝ` has infinite Lebesgue
measure. -/
theorem thm5_volume_contRegion_pos_nonconstant_F :
    let P := boxPDVI
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧ P.contRegion = Set.univ ∧ volume P.contRegion ≠ 0 := by
  intro P
  have hcont : P.contRegion = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, PDVISystem.mem_contRegion_iff,
      PDVISystem.mem_paramFeasibleSet_iff]
    refine ⟨⟨![max (-1 : ℝ) (min 1 (x 0)), 0],
      boxPDVI_branch_subset_solSet x ⟨rfl, by norm_num, by norm_num⟩⟩, ?_⟩
    let X := Metric.ball (0 : Fin 1 → ℝ) 1
    have : Nonempty ↥X := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
    let emb : ↥X → Fin 2 → ℝ := fun s ↦ ![max (-1 : ℝ) (min 1 (x 0)), s.1 0]
    have hemb_cont : Continuous emb :=
      continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact (continuous_apply 0).comp continuous_subtype_val
    have hemb : Topology.IsEmbedding emb :=
      Topology.IsEmbedding.of_comp hemb_cont
        (g := fun u : Fin 2 → ℝ ↦ (fun _ : Fin 1 ↦ u 1))
        (continuous_pi fun _ ↦ continuous_apply 1) <| by
          convert (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : ↥X → _))
            using 1
          ext s i; fin_cases i; rfl
    have hrange : Set.range emb ⊆ P.solSet x := by
      rintro _ ⟨s, rfl⟩
      have hs : |s.1 0| < 1 := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff one_pos).mp s.2 0
      exact boxPDVI_branch_subset_solSet x ⟨rfl, (abs_le.mp hs.le).1, (abs_le.mp hs.le).2⟩
    exact TauCeti.le_semialgebraicDim hemb hrange Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨boxPDVI_satisfiesAssCore, boxPDVI_interior_nonempty, boxPDVI_isNonsingular,
    boxPDVI_satisfiesArchimedean, hcont, ?_⟩
  rw [hcont, volume_fin_one_univ_aux]
  exact ENNReal.top_ne_zero

/-- Counterexample to Theorem 5(ii) (`\label{thm:structural_properties_general}`): for
`K = [-1, 1]` and `F(x, u) = u₀² - x₀`, `𝒟 = ℝ`, `𝒟_cont = ∅`, `0 ∈ 𝒟_int`, and every
`x < 0` lies in `𝒟_∂`, so `𝒟_int` is not relatively open and `𝒟_∂` is not relatively closed in
`𝒟 \ 𝒟_cont` (`PDVI.tex:367-424`). -/
theorem thm5_intRegion_not_open_and_bdryRegion_not_closed :
    let P := intervalPDVI 1 (-1) 1 0 ![X (Sum.inr 0) ^ 2 - X (Sum.inl 0)]
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧ P.paramFeasibleSet = Set.univ ∧ P.contRegion = ∅ ∧
      ¬ IsOpen ((Subtype.val : ↥(P.paramFeasibleSet \ P.contRegion) → Fin 1 → ℝ) ⁻¹' P.intRegion) ∧
      ¬ IsClosed
          ((Subtype.val : ↥(P.paramFeasibleSet \ P.contRegion) → Fin 1 → ℝ) ⁻¹' P.bdryRegion) := by
  intro P
  have hcore := intervalPDVI_satisfiesAssCore 1 (by norm_num : (-1 : ℝ) < 1) 0
    ![X (Sum.inr 0) ^ 2 - X (Sum.inl 0)]
  have hint := intervalPDVI_interior_nonempty 1 (by norm_num : (-1 : ℝ) < 1) 0
    ![X (Sum.inr 0) ^ 2 - X (Sum.inl 0)]
  have hns := intervalPDVI_isNonsingular 1 (by norm_num : (-1 : ℝ) < 1) 0
    ![X (Sum.inr 0) ^ 2 - X (Sum.inl 0)]
  have harch := intervalPDVI_satisfiesArchimedean 1 (by norm_num : (-1 : ℝ) < 1) 0
    ![X (Sum.inr 0) ^ 2 - X (Sum.inl 0)]
  have hevalF (x u : Fin 1 → ℝ) : P.evalF x u 0 = u 0 ^ 2 - x 0 := by
    simp [P, intervalPDVI_def]
  have hintK : interior P.feasibleSet = {u : Fin 1 → ℝ | -1 < u 0 ∧ u 0 < 1} := by
    rw [intervalPDVI_feasibleSet]
    ext u
    constructor
    · intro hu
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
      obtain ⟨ε, hε, hball⟩ := hu
      have hhi := hball (show (fun _ : Fin 1 ↦ u 0 + ε / 2) ∈ Metric.ball u ε by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i; fin_cases i; dsimp
        rw [Real.dist_eq, show u 0 + ε / 2 - u 0 = ε / 2 by ring, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have hlo := hball (show (fun _ : Fin 1 ↦ u 0 - ε / 2) ∈ Metric.ball u ε by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i; fin_cases i; dsimp
        rw [Real.dist_eq, show u 0 - ε / 2 - u 0 = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      exact ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
    · intro hu
      refine mem_interior.mpr ⟨{v : Fin 1 → ℝ | -1 < v 0 ∧ v 0 < 1},
        fun v hv ↦ ⟨hv.1.le, hv.2.le⟩,
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const), hu⟩
  have hfrK : frontier P.feasibleSet = {u : Fin 1 → ℝ | u 0 = -1 ∨ u 0 = 1} := by
    rw [frontier, P.isClosed_feasibleSet.closure_eq, hintK, intervalPDVI_feasibleSet]
    ext u
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      rcases eq_or_lt_of_le h1 with h1' | h1'
      · exact Or.inl h1'.symm
      · exact Or.inr (le_antisymm h2 (hnot h1'))
    · rintro (h | h)
      · exact ⟨⟨by linarith, by linarith⟩, fun hlt ↦ by linarith⟩
      · exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
  have hsol_fin (x : Fin 1 → ℝ) : (P.solSet x).Finite := by
    let r : ℝ := Real.sqrt (max 0 (x 0))
    have hsub : P.solSet x ⊆ {![-1], ![1], ![-r], ![r]} := by
      intro u hu
      rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet] at hu
      rcases hu with ⟨⟨h1, h2⟩, hvi⟩
      rcases eq_or_lt_of_le h1 with h1' | h1'
      · left; ext i; fin_cases i; exact h1'.symm
      · rcases eq_or_lt_of_le h2 with h2' | h2'
        · right; left; ext i; fin_cases i; exact h2'
        · have ht1 := hvi ![-1] ⟨le_rfl, by norm_num⟩
          have ht2 := hvi ![1] ⟨by norm_num, le_rfl⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF,
            Matrix.cons_val_zero] at ht1 ht2
          have hsq : u 0 ^ 2 = x 0 := by nlinarith
          have hx0 : 0 ≤ x 0 := hsq ▸ sq_nonneg (u 0)
          have hr2 : r ^ 2 = x 0 := by
            simp [r, max_eq_right hx0, Real.sq_sqrt hx0]
          have hdiff : (u 0 - r) * (u 0 + r) = 0 := by linarith
          rcases mul_eq_zero.mp hdiff with hpos | hneg
          · right; right; right; ext i; fin_cases i; dsimp; linarith
          · right; right; left; ext i; fin_cases i; dsimp; linarith
    exact (((Set.finite_singleton _).insert _).insert _ |>.insert _).subset hsub
  have hdom : P.paramFeasibleSet = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, PDVISystem.mem_paramFeasibleSet_iff]
    rcases le_or_gt (x 0) 1 with hx | hx
    · refine ⟨![-1], ?_⟩
      rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet]
      refine ⟨⟨le_rfl, by norm_num⟩, fun z hz ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF,
        Matrix.cons_val_zero]
      exact mul_nonneg (by nlinarith) (by linarith [hz.1])
    · refine ⟨![1], ?_⟩
      rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet]
      refine ⟨⟨by norm_num, le_rfl⟩, fun z hz ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF,
        Matrix.cons_val_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith [hz.2])
  have hcont : P.contRegion = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, PDVISystem.mem_contRegion_iff, not_and]
    intro _ hge
    have hle := TauCeti.semialgebraicDim_le_zero_of_finite (hsol_fin x)
    have h10 : (1 : WithBot ℕ∞) ≤ 0 := hge.trans hle
    norm_num at h10
  have h0_mem_sub : (0 : Fin 1 → ℝ) ∈ P.paramFeasibleSet \ P.contRegion := by
    rw [hdom, hcont]
    simp
  have h0_int : (0 : Fin 1 → ℝ) ∈ P.intRegion := by
    rw [PDVISystem.mem_intRegion_iff]
    refine ⟨h0_mem_sub, ⟨0, ?_, ?_⟩⟩
    · rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet]
      refine ⟨⟨by norm_num, by norm_num⟩, fun z _ ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF]
      norm_num
    · rw [hintK]
      norm_num
  have hneg_bdry (t : ℝ) (ht : t < 0) : (fun _ : Fin 1 ↦ t) ∈ P.bdryRegion := by
    rw [PDVISystem.mem_bdryRegion_iff]
    refine ⟨by rw [hdom, hcont]; simp, fun u hu ↦ ?_⟩
    rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet] at hu
    rw [hfrK]
    rcases eq_or_lt_of_le hu.1.1 with h1 | h1
    · exact Or.inl h1.symm
    · have htest := hu.2 ![-1] ⟨le_rfl, by norm_num⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF,
        Matrix.cons_val_zero] at htest
      have hpos : 0 < u 0 ^ 2 - t := by nlinarith [sq_nonneg (u 0)]
      nlinarith
  have h0_not_bdry : (0 : Fin 1 → ℝ) ∉ P.bdryRegion := by
    intro hbd
    have hsub := (P.mem_bdryRegion_iff.mp hbd).2
    have h0sol : (0 : Fin 1 → ℝ) ∈ P.solSet 0 := by
      rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet]
      refine ⟨⟨by norm_num, by norm_num⟩, fun z _ ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF]
      norm_num
    have hfr := hsub h0sol
    rw [hfrK] at hfr
    norm_num at hfr
  let seq : ℕ → ↥(P.paramFeasibleSet \ P.contRegion) :=
    fun k ↦ ⟨fun _ ↦ -(1 / ((k : ℝ) + 1)), by rw [hdom, hcont]; simp⟩
  have htend : Tendsto seq atTop (𝓝 ⟨0, h0_mem_sub⟩) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    fin_cases i
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using hdiv.neg
  have hseq_bdry (k : ℕ) : seq k ∈
      (Subtype.val : ↥(P.paramFeasibleSet \ P.contRegion) → Fin 1 → ℝ) ⁻¹' P.bdryRegion :=
    hneg_bdry (-(1 / ((k : ℝ) + 1))) (neg_lt_zero.mpr (div_pos one_pos (by positivity)))
  have hseq_not_int (k : ℕ) : seq k ∉
      (Subtype.val : ↥(P.paramFeasibleSet \ P.contRegion) → Fin 1 → ℝ) ⁻¹' P.intRegion := by
    intro hint_k
    obtain ⟨u, hu_sol, hu_int⟩ := (P.mem_intRegion_iff.mp hint_k).2
    have hu_fr := (P.mem_bdryRegion_iff.mp (hseq_bdry k)).2 hu_sol
    rw [hintK] at hu_int
    rw [hfrK] at hu_fr
    rcases hu_fr with h | h <;> linarith [hu_int.1, hu_int.2]
  refine ⟨hcore, hint, hns, harch, hdom, hcont, ?_, ?_⟩
  · intro hopen
    have hcompl_closed : IsClosed
        ((Subtype.val : ↥(P.paramFeasibleSet \ P.contRegion) → Fin 1 → ℝ) ⁻¹' P.intRegion)ᶜ :=
      hopen.isClosed_compl
    have hmem := hcompl_closed.mem_of_tendsto htend (Eventually.of_forall hseq_not_int)
    exact hmem h0_int
  · intro hclosed
    exact h0_not_bdry (hclosed.mem_of_tendsto htend (Eventually.of_forall hseq_bdry))

end Theorem5Refutations

/-! ### 3. Section 5.3 `(B2)` Corner Note (`PDVI.tex:814`) -/

section Section5CornerNote

/-- Refutation of the Section 5.3 `(B2)` prose claim (`PDVI.tex:814`): for `K = [0, 2]` and
`F(x, u) = u₀ - x₀`, Assumption 1, nonempty interior, complex nonsingularity, and the Archimedean
condition hold everywhere and `𝒮(x) = {![max 0 (min 2 (x 0))]}`, yet `Graph(𝒮)` has a corner at
`(0, 0)` and cannot be locally parameterized by any `C¹` curve `γ` with `γ 0 = 0` and
`deriv γ 0 ≠ 0`. -/
theorem corner_graphS_not_c1_curve_through_origin :
    let P := intervalPDVI 1 0 2 0 ![X (Sum.inr 0) - X (Sum.inl 0)]
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧
      (∀ x : Fin 1 → ℝ, P.solSet x = {![max 0 (min 2 (x 0))]}) ∧
      ¬ ∃ (γ : ℝ → Fin 1 ⊕ Fin 1 → ℝ) (δ : ℝ), 0 < δ ∧
        ContDiffAt ℝ 1 γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
        Set.Ioo (-δ) δ ⊆ γ ⁻¹' P.graphS := by
  intro P
  have hcore := intervalPDVI_satisfiesAssCore 1 (by norm_num : (0 : ℝ) < 2) 0
    ![X (Sum.inr 0) - X (Sum.inl 0)]
  have hint := intervalPDVI_interior_nonempty 1 (by norm_num : (0 : ℝ) < 2) 0
    ![X (Sum.inr 0) - X (Sum.inl 0)]
  have hns := intervalPDVI_isNonsingular 1 (by norm_num : (0 : ℝ) < 2) 0
    ![X (Sum.inr 0) - X (Sum.inl 0)]
  have harch := intervalPDVI_satisfiesArchimedean 1 (by norm_num : (0 : ℝ) < 2) 0
    ![X (Sum.inr 0) - X (Sum.inl 0)]
  have hevalF (x u : Fin 1 → ℝ) : P.evalF x u 0 = u 0 - x 0 := by
    simp [P, intervalPDVI_def]
  have hsol (x : Fin 1 → ℝ) : P.solSet x = {![max 0 (min 2 (x 0))]} := by
    let u₀ : ℝ := max 0 (min 2 (x 0))
    have hu₀_mem : ![u₀] ∈ {u : Fin 1 → ℝ | 0 ≤ u 0 ∧ u 0 ≤ 2} :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    ext u
    rw [PDVISystem.mem_solSet_iff, intervalPDVI_feasibleSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h2⟩, hvi⟩
      have htest := hvi ![u₀] hu₀_mem
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF,
        Matrix.cons_val_zero] at htest
      have heq : u 0 = u₀ := by
        rcases le_total (x 0) 0 with hx0 | hx0
        · have hu0_eq : u₀ = 0 := max_eq_left (le_trans (min_le_right _ _) hx0)
          rw [hu0_eq] at htest ⊢
          nlinarith
        · rcases le_total (x 0) 2 with hx2 | hx2
          · have hu0_eq : u₀ = x 0 := by dsimp [u₀]; rw [min_eq_right hx2, max_eq_right hx0]
            rw [hu0_eq] at htest ⊢
            nlinarith
          · have hu0_eq : u₀ = 2 := by dsimp [u₀]; rw [min_eq_left hx2]; norm_num
            rw [hu0_eq] at htest ⊢
            nlinarith
      ext i; fin_cases i; exact heq
    · rintro rfl
      refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun z hz ↦ ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hevalF,
        Matrix.cons_val_zero]
      rcases le_total (x 0) 0 with hx0 | hx0
      · have hu0_eq : max 0 (min 2 (x 0)) = 0 := max_eq_left (le_trans (min_le_right _ _) hx0)
        rw [hu0_eq]
        exact mul_nonneg (by linarith) (by linarith [hz.1])
      · rcases le_total (x 0) 2 with hx2 | hx2
        · have hu0_eq : max 0 (min 2 (x 0)) = x 0 := by rw [min_eq_right hx2, max_eq_right hx0]
          rw [hu0_eq, sub_self, zero_mul]
        · have hu0_eq : max 0 (min 2 (x 0)) = 2 := by rw [min_eq_left hx2]; norm_num
          rw [hu0_eq]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hz.2])
  refine ⟨hcore, hint, hns, harch, hsol, ?_⟩
  rintro ⟨γ, δ, hδ, hC1, hγ0, hγ', hsub⟩
  have hdiff : DifferentiableAt ℝ γ 0 := hC1.differentiableAt one_ne_zero
  have hpi := hasDerivAt_pi.mp hdiff.hasDerivAt
  let x : ℝ → ℝ := fun t ↦ γ t (Sum.inl 0)
  let u : ℝ → ℝ := fun t ↦ γ t (Sum.inr 0)
  have hx : HasDerivAt x (deriv γ 0 (Sum.inl 0)) 0 := hpi (Sum.inl 0)
  have hu : HasDerivAt u (deriv γ 0 (Sum.inr 0)) 0 := hpi (Sum.inr 0)
  have hx0 : x 0 = 0 := by simp [x, hγ0]
  have hu0 : u 0 = 0 := by simp [u, hγ0]
  have hu_eq_max : ∀ t ∈ Set.Ioo (-δ) δ, u t = max 0 (min 2 (x t)) := by
    intro t ht
    have hmem := hsub ht
    rw [Set.mem_preimage, PDVISystem.mem_graphS_iff, hsol, Set.mem_singleton_iff] at hmem
    simpa [u, x] using congr_fun hmem 0
  have hdu : deriv γ 0 (Sum.inr 0) = 0 := by
    have hmin : IsLocalMin u 0 := by
      refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun t ht ↦ ?_
      rw [hu0, hu_eq_max t ht]
      exact le_max_left _ _
    rw [← hu.deriv]
    exact hmin.deriv_eq_zero
  have hdx : deriv γ 0 (Sum.inl 0) = 0 := by
    by_contra hdx_ne
    have hx_lt2 : ∀ᶠ t in 𝓝 (0 : ℝ), x t < 2 :=
      hx.continuousAt.eventually (by rw [hx0]; exact gt_mem_nhds two_pos)
    have hIoo : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioo (-δ) δ :=
      Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
    rcases lt_or_gt_of_ne hdx_ne with hdx_neg | hdx_pos
    · have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (x t - x 0)) (𝓝[<] 0)
          (𝓝 (deriv γ 0 (Sum.inl 0))) := by
        have h := (hasDerivAt_iff_tendsto_slope_zero.mp hx).mono_left
          (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Iio (0 : ℝ)) ↦
            ne_of_lt (Set.mem_Iio.mp ht))
        simpa [smul_eq_mul, zero_add] using h
      have hneg_sl : ∀ᶠ t in 𝓝[<] 0, t⁻¹ * (x t - x 0) < 0 :=
        hsl.eventually (gt_mem_nhds hdx_neg)
      have huv_eq : u =ᶠ[𝓝[<] 0] x := by
        filter_upwards [hneg_sl, self_mem_nhdsWithin, nhdsWithin_le_nhds hx_lt2,
          nhdsWithin_le_nhds hIoo] with t hslt ht_neg hxt2 ht_ioo
        have hxt_pos : 0 < x t := by
          rw [hx0, sub_zero] at hslt
          have ht_inv : t⁻¹ < 0 := inv_lt_zero.mpr ht_neg
          nlinarith [mul_inv_cancel₀ (ne_of_lt ht_neg)]
        rw [hu_eq_max t ht_ioo, min_eq_right hxt2.le, max_eq_right hxt_pos.le]
      have hu_left : HasDerivWithinAt u (deriv γ 0 (Sum.inl 0)) (Set.Iio 0) 0 :=
        hx.hasDerivWithinAt.congr_of_eventuallyEq huv_eq (by rw [hu0, hx0])
      have heq := (uniqueDiffWithinAt_Iio 0).eq_deriv (Set.Iio 0) hu_left hu.hasDerivWithinAt
      exact hdx_neg.ne (heq.trans hdu)
    · have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (x t - x 0)) (𝓝[>] 0)
          (𝓝 (deriv γ 0 (Sum.inl 0))) := by
        have h := (hasDerivAt_iff_tendsto_slope_zero.mp hx).mono_left
          (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
            ne_of_gt (Set.mem_Ioi.mp ht))
        simpa [smul_eq_mul, zero_add] using h
      have hpos_sl : ∀ᶠ t in 𝓝[>] 0, 0 < t⁻¹ * (x t - x 0) :=
        hsl.eventually (lt_mem_nhds hdx_pos)
      have huv_eq : u =ᶠ[𝓝[>] 0] x := by
        filter_upwards [hpos_sl, self_mem_nhdsWithin, nhdsWithin_le_nhds hx_lt2,
          nhdsWithin_le_nhds hIoo] with t hslt ht_pos hxt2 ht_ioo
        have hxt_pos : 0 < x t := by
          rw [hx0, sub_zero] at hslt
          have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht_pos
          nlinarith [mul_inv_cancel₀ (ne_of_gt ht_pos)]
        rw [hu_eq_max t ht_ioo, min_eq_right hxt2.le, max_eq_right hxt_pos.le]
      have hu_right : HasDerivWithinAt u (deriv γ 0 (Sum.inl 0)) (Set.Ioi 0) 0 :=
        hx.hasDerivWithinAt.congr_of_eventuallyEq huv_eq (by rw [hu0, hx0])
      have heq := (uniqueDiffWithinAt_Ioi 0).eq_deriv (Set.Ioi 0) hu_right hu.hasDerivWithinAt
      exact hdx_pos.ne' (heq.trans hdu)
  apply hγ'
  ext s
  rcases s with i | j
  · fin_cases i; exact hdx
  · fin_cases j; exact hdu

end Section5CornerNote

end Papers.arxiv_2606_09609
