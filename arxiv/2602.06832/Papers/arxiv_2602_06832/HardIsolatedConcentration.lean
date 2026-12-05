module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.IsolatedSets

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concentration of Hard-Isolated Vertices `|J|`

Formalization of the Markov concentration bound `|J| = n^{1 - α - λ s^2 + o(1)}` with probability
`1 - o(1)` (`lem:j_size`) and the resulting pigeonhole witness showing two distinct same-community
vertices exist in `J` with high probability below the threshold `((a + b) / 2) * s^2 < 1 - α`,
from Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching*
(`arXiv:2602.06832`).

## Main declarations

- `jSize_concentration`, `exists_two_sameComm_hardIsolated_whp`.

## Source correspondence

- `graph_matching.tex`, Section 4.1 (`lem:j_size`, `th:lower_SBM` pigeonhole step).
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

section JSizeConcentration

private lemma tendsto_two_mul_add_two_atTop :
    Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun m hm ↦ by
    have := le_trans (le_max_left B 0) (Nat.le_ceil (max B 0))
    have := (Nat.cast_le (α := ℝ)).mpr hm; push_cast; linarith⟩

private lemma scbmBaseMeasure_real_iInter_erase_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {R : Finset V} (π : Equiv.Perm V)
    {u : V} (hu : u ∈ unrevealedSet R) {e₁ : EdgeIndex V} (he₁ : e₁ ∈ incidentEdges u)
    {S_out : Finset (EdgeIndex V)} (hdisj_out : Disjoint S_out (incidentEdges u))
    (sets : EdgeIndex V → Set (Bool × Bool × Bool))
    (hsets_rest : ∀ e ∈ (incidentEdges u).erase e₁, sets e = badEdgeTripleSet)
    {E : Set (SCBMOmega V)} (hqe1 : (q e₁ : ℝ) * (s : ℝ) ^ 2 ≤ 1 / 2)
    (hE_sub : E ⊆ ⋂ e ∈ S_out ∪ insert e₁ ((incidentEdges u).erase e₁),
      (fun ω : SCBMOmega V ↦ ω e) ⁻¹' sets e) :
    (scbmBaseMeasure q s).real E ≤
      2 * (∏ e ∈ S_out, (edgeTripleMeasure (q e) s).real (sets e)) *
        (edgeTripleMeasure (q e₁) s).real (sets e₁) *
        (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} := by
  classical
  let Tset := S_out ∪ insert e₁ ((incidentEdges u).erase e₁)
  have h1 := measureReal_mono (μ := scbmBaseMeasure q s) hE_sub
  change (scbmBaseMeasure q s).real E ≤
      (scbmBaseMeasure q s).real (⋂ e ∈ Tset, (fun ω : SCBMOmega V ↦ ω e) ⁻¹' sets e) at h1
  simp only [measureReal_def] at h1
  rw [(iIndepFun_eval_scbmBaseMeasure q s).measure_inter_preimage_eq_mul
    Tset (sets := sets) (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod,
    Finset.prod_congr rfl fun e _ ↦ by
      rw [← measureReal_def, ← map_measureReal_apply (measurable_pi_apply e) .of_discrete,
        map_eval_scbmBaseMeasure],
    Finset.prod_union (Finset.disjoint_of_subset_right
      (Finset.insert_subset_iff.mpr ⟨he₁, Finset.erase_subset _ _⟩) hdisj_out),
    Finset.prod_insert (Finset.notMem_erase _ _)] at h1
  have hrest : ∏ e ∈ (incidentEdges u).erase e₁, (edgeTripleMeasure (q e) s).real (sets e) =
      ∏ e ∈ (incidentEdges u).erase e₁, (1 - (q e : ℝ) * (s : ℝ) ^ 2) :=
    Finset.prod_congr rfl fun e he ↦ by
      rw [hsets_rest e he, edgeTripleMeasure_real_badEdgeTripleSet]
  have hrest_nn : 0 ≤ ∏ e ∈ (incidentEdges u).erase e₁, (1 - (q e : ℝ) * (s : ℝ) ^ 2) :=
    Finset.prod_nonneg fun e _ ↦ by
      have := unitInterval.le_one (q e); have := unitInterval.nonneg (q e)
      have : (s : ℝ) ^ 2 ≤ 1 := by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]
      nlinarith [sq_nonneg (s : ℝ)]
  have hprod_ge : (1 / 2 : ℝ) *
      ∏ e ∈ (incidentEdges u).erase e₁, (1 - (q e : ℝ) * (s : ℝ) ^ 2) ≤
      (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} := by
    rw [scbmBaseMeasure_real_mem_isolatedIntersectSet q s π hu,
      ← Finset.mul_prod_erase (incidentEdges u) _ he₁]
    exact mul_le_mul_of_nonneg_right (by linarith) hrest_nn
  rw [hrest, ← measureReal_def] at h1
  calc (scbmBaseMeasure q s).real E
      ≤ (∏ e ∈ S_out, (edgeTripleMeasure (q e) s).real (sets e)) *
          ((edgeTripleMeasure (q e₁) s).real (sets e₁) *
            ∏ e ∈ (incidentEdges u).erase e₁, (1 - (q e : ℝ) * (s : ℝ) ^ 2)) := h1
    _ = 2 * (∏ e ∈ S_out, (edgeTripleMeasure (q e) s).real (sets e)) *
          (edgeTripleMeasure (q e₁) s).real (sets e₁) *
          ((1 / 2 : ℝ) * ∏ e ∈ (incidentEdges u).erase e₁, (1 - (q e : ℝ) * (s : ℝ) ^ 2)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg (by positivity) measureReal_nonneg)

private lemma scbmBaseMeasure_real_mem_isolated_and_edge_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {R : Finset V} (π : Equiv.Perm V)
    {u : V} (hu : u ∈ unrevealedSet R) {e₀ : EdgeIndex V} (he₀ : e₀ ∈ incidentEdges u)
    {T : Set (Bool × Bool × Bool)} {M : ℝ} (hMhalf : M ≤ 1 / 2)
    (hqe : (q e₀ : ℝ) * (s : ℝ) ^ 2 ≤ M) (hT : (edgeTripleMeasure (q e₀) s).real T ≤ M) :
    (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π ∧ ω e₀ ∈ T} ≤
      2 * M * (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} := by
  classical
  let sets : EdgeIndex V → Set (Bool × Bool × Bool) :=
    fun e ↦ if e = e₀ then T else badEdgeTripleSet
  have hsub : {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π ∧ ω e₀ ∈ T} ⊆
      ⋂ e ∈ (∅ : Finset (EdgeIndex V)) ∪ insert e₀ ((incidentEdges u).erase e₀),
        (fun ω : SCBMOmega V ↦ ω e) ⁻¹' sets e := fun ω ⟨huI, hω⟩ ↦ by
    have huI' : ω ∈ ⋂ e ∈ incidentEdges u, (fun ω : SCBMOmega V ↦ ω e) ⁻¹' badEdgeTripleSet :=
      (setOf_mem_isolatedIntersectSet_eq_biInter π hu) ▸
        (show ω ∈ {ω | u ∈ isolatedIntersectSet ω R π} from huI)
    simp only [Finset.empty_union, Finset.mem_insert, Set.mem_iInter, Set.mem_preimage] at huI' ⊢
    rintro e (rfl | he)
    · dsimp [sets]; rwa [ite_eq_left rfl]
    · dsimp [sets]; rw [ite_eq_right (Finset.ne_of_mem_erase he)]
      exact huI' e (Finset.erase_subset _ _ he)
  have hle := scbmBaseMeasure_real_iInter_erase_le q s π hu he₀ (Finset.disjoint_empty_left _)
    sets (fun e he ↦ ite_eq_right (Finset.ne_of_mem_erase he)) (le_trans hqe hMhalf) hsub
  simp only [Finset.prod_empty, mul_one, sets, ite_eq_left rfl] at hle
  exact le_trans hle (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num))
    measureReal_nonneg)

private lemma scbmBaseMeasure_real_mem_isolated_and_cross_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {R : Finset V} (π : Equiv.Perm V)
    {u y : V} (hu : u ∈ unrevealedSet R) (hy : y ∈ unrevealedSet R) (huy : u ≠ y)
    {r : V} (hr : r ∈ R) {M : ℝ} (hMhalf : M ≤ 1 / 2)
    (hqM : ∀ e : EdgeIndex V, (q e : ℝ) ≤ M) :
    (scbmBaseMeasure q s).real
        {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphA ω).Adj u r ∧ (graphBPrime ω).Adj y r} ≤
      2 * M ^ 2 * (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} := by
  classical
  have hur : u ≠ r := fun h ↦ (mem_unrevealedSet R u).mp hu (h ▸ hr)
  have hyr : y ≠ r := fun h ↦ (mem_unrevealedSet R y).mp hy (h ▸ hr)
  let e₁ := mkEdgeIndex hur; let e₂ := mkEdgeIndex hyr
  have he₁ : e₁ ∈ incidentEdges u := mkEdgeIndex_mem_incidentEdges hur
  have he₂_notin : e₂ ∉ incidentEdges u := by
    rw [mem_incidentEdges, mkEdgeIndex_val, Sym2.mem_iff]
    rintro (rfl | rfl) <;> [exact huy rfl; exact (mem_unrevealedSet R u).mp hu hr]
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h ↦ he₂_notin (h ▸ he₁)
  let TA : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.1 = true}
  let TB : Set (Bool × Bool × Bool) := {t | t.1 = true ∧ t.2.2 = true}
  let sets : EdgeIndex V → Set (Bool × Bool × Bool) := fun e ↦
    if e = e₂ then TB else if e = e₁ then TA else badEdgeTripleSet
  have hsub : {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π ∧
      (graphA ω).Adj u r ∧ (graphBPrime ω).Adj y r} ⊆
      ⋂ e ∈ ({e₂} : Finset (EdgeIndex V)) ∪ insert e₁ ((incidentEdges u).erase e₁),
        (fun ω : SCBMOmega V ↦ ω e) ⁻¹' sets e := fun ω ⟨huI, hA, hB⟩ ↦ by
    have huI' : ω ∈ ⋂ e ∈ incidentEdges u, (fun ω : SCBMOmega V ↦ ω e) ⁻¹' badEdgeTripleSet :=
      (setOf_mem_isolatedIntersectSet_eq_biInter π hu) ▸
        (show ω ∈ {ω | u ∈ isolatedIntersectSet ω R π} from huI)
    rw [graphA_adj_of_ne ω hur] at hA; rw [graphBPrime_adj_of_ne ω hyr] at hB
    simp only [Finset.singleton_union, Finset.mem_insert, Set.mem_iInter, Set.mem_preimage]
      at huI' ⊢
    rintro e (rfl | rfl | he)
    · dsimp [sets]; rwa [ite_eq_left rfl]
    · dsimp [sets]; rw [ite_eq_right he₁_ne_e₂, ite_eq_left rfl]; exact hA
    · have hne2 : e ≠ e₂ := fun h ↦ he₂_notin (h ▸ Finset.erase_subset _ _ he)
      dsimp [sets]; rw [ite_eq_right hne2, ite_eq_right (Finset.ne_of_mem_erase he)]
      exact huI' e (Finset.erase_subset _ _ he)
  have hqe1 : (q e₁ : ℝ) * (s : ℝ) ^ 2 ≤ M :=
    le_trans (mul_le_of_le_one_right (unitInterval.nonneg _)
      (by nlinarith [unitInterval.nonneg s, unitInterval.le_one s])) (hqM e₁)
  have hle := scbmBaseMeasure_real_iInter_erase_le q s π hu he₁
    (Finset.disjoint_singleton_left.mpr he₂_notin) sets
    (fun e he ↦ by
      have hne2 : e ≠ e₂ := fun h ↦ he₂_notin (h ▸ Finset.erase_subset _ _ he)
      dsimp [sets]; rw [ite_eq_right hne2, ite_eq_right (Finset.ne_of_mem_erase he)])
    (le_trans hqe1 hMhalf) hsub
  dsimp only [sets] at hle
  rw [Finset.prod_singleton, ite_eq_left rfl, ite_eq_right he₁_ne_e₂, ite_eq_left rfl] at hle
  have hB_le : (edgeTripleMeasure (q e₂) s).real TB ≤ M := by
    rw [edgeTripleMeasure_real_B]
    exact le_trans (mul_le_of_le_one_right (unitInterval.nonneg _) (unitInterval.le_one s)) (hqM e₂)
  have hA_le : (edgeTripleMeasure (q e₁) s).real TA ≤ M := by
    rw [edgeTripleMeasure_real_A]
    exact le_trans (mul_le_of_le_one_right (unitInterval.nonneg _) (unitInterval.le_one s)) (hqM e₁)
  have hM0 : 0 ≤ M := le_trans (unitInterval.nonneg (q e₁)) (hqM e₁)
  nlinarith [hle, mul_le_mul hB_le hA_le measureReal_nonneg hM0,
    measureReal_nonneg (μ := scbmBaseMeasure q s) (s := {ω | u ∈ isolatedIntersectSet ω R π})]

private lemma scbmBaseMeasure_real_isolated_sdiff_hardIsolated_le {V : Type*} [Fintype V]
    [DecidableEq V] (q : EdgeIndex V → unitInterval) (s : unitInterval) {R : Finset V}
    (π : Equiv.Perm V) {u : V} (hu : u ∈ unrevealedSet R) {M : ℝ} (hM0 : 0 ≤ M)
    (hMhalf : M ≤ 1 / 2) (hqM : ∀ e : EdgeIndex V, (q e : ℝ) ≤ M) :
    (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π \ hardIsolatedSet ω R π} ≤
      (4 * ((unrevealedSet R).card : ℝ) * M +
        2 * ((unrevealedSet R).card : ℝ) * (R.card : ℝ) * M ^ 2) *
        (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} := by
  classical
  let P := scbmBaseMeasure q s; let S_A := (unrevealedSet R).erase u; let S_cross := S_A ×ˢ R
  have hsub : {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π \ hardIsolatedSet ω R π} ⊆
      (⋃ v ∈ S_A, {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphA ω).Adj u v}) ∪
      (⋃ v ∈ S_A, {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphBPrime ω).Adj u v}) ∪
      (⋃ p ∈ S_cross, {ω | u ∈ isolatedIntersectSet ω R π ∧
        (graphA ω).Adj u p.2 ∧ (graphBPrime ω).Adj p.1 p.2}) := fun ω hω ↦ by
    simp only [Finset.mem_sdiff, mem_hardIsolatedSet_iff_graphBPrime, not_and, not_forall,
      not_not] at hω
    rcases hω with ⟨huI, hfail⟩
    by_cases h1 : ∃ v ∈ unrevealedSet R, (graphA ω).Adj u v
    · rcases h1 with ⟨v, hv, hAv⟩
      exact .inl (.inl (Set.mem_biUnion (Finset.mem_erase.mpr
        ⟨(graphA ω).ne_of_adj hAv |>.symm, hv⟩) ⟨huI, hAv⟩))
    · push Not at h1; by_cases h2 : ∃ v ∈ unrevealedSet R, (graphBPrime ω).Adj u v
      · rcases h2 with ⟨v, hv, hBv⟩
        exact .inl (.inr (Set.mem_biUnion (Finset.mem_erase.mpr
          ⟨(graphBPrime ω).ne_of_adj hBv |>.symm, hv⟩) ⟨huI, hBv⟩))
      · push Not at h2; rcases hfail huI h1 h2 with ⟨y, hy, r, hr, hAr, hBr⟩
        have hyu : y ≠ u := fun h ↦ ((mem_isolatedIntersectSet_iff_graphBPrime ω R π u).mp huI).2 r
          ⟨hAr, h ▸ hBr⟩
        exact .inr (Set.mem_biUnion (x := (y, r))
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hyu, hy⟩, hr⟩) ⟨huI, hAr, hBr⟩)
  have hs1 : (s : ℝ) ^ 2 ≤ 1 := by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]
  have hcardSA : (S_A.card : ℝ) ≤ ((unrevealedSet R).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_erase_le
  have hsum_edge : ∀ (G : SCBMOmega V → SimpleGraph V) (T : Set (Bool × Bool × Bool)),
      (∀ (ω : SCBMOmega V) {v : V} (huv : u ≠ v), (G ω).Adj u v ↔ ω (mkEdgeIndex huv) ∈ T) →
      (∀ e : EdgeIndex V, (edgeTripleMeasure (q e) s).real T ≤ M) →
      ∑ v ∈ S_A, P.real {ω | u ∈ isolatedIntersectSet ω R π ∧ (G ω).Adj u v} ≤
        2 * ((unrevealedSet R).card : ℝ) * M * P.real {ω | u ∈ isolatedIntersectSet ω R π} := by
    intro G T hG hT
    have hsum := Finset.sum_le_sum fun v (hv : v ∈ S_A) ↦ by
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      have heq : {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π ∧ (G ω).Adj u v} =
          {ω | u ∈ isolatedIntersectSet ω R π ∧ ω (mkEdgeIndex huv) ∈ T} := by
        ext ω; simp [hG ω huv]
      exact (congrArg P.real heq).trans_le (scbmBaseMeasure_real_mem_isolated_and_edge_le q s π hu
        (mkEdgeIndex_mem_incidentEdges huv) hMhalf
        (le_trans (mul_le_of_le_one_right (unitInterval.nonneg _) hs1) (hqM _)) (hT _))
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith [mul_le_mul_of_nonneg_right hcardSA (by positivity :
      0 ≤ 2 * M * P.real {ω | u ∈ isolatedIntersectSet ω R π})]
  have hsumA := hsum_edge graphA {t | t.1 = true ∧ t.2.1 = true}
    (fun ω _ huv ↦ graphA_adj_of_ne ω huv) fun e ↦ by
      rw [edgeTripleMeasure_real_A]
      exact le_trans (mul_le_of_le_one_right (unitInterval.nonneg _) (unitInterval.le_one s))
        (hqM e)
  have hsumB := hsum_edge graphBPrime {t | t.1 = true ∧ t.2.2 = true}
    (fun ω _ huv ↦ graphBPrime_adj_of_ne ω huv) fun e ↦ by
      rw [edgeTripleMeasure_real_B]
      exact le_trans (mul_le_of_le_one_right (unitInterval.nonneg _) (unitInterval.le_one s))
        (hqM e)
  have hsumC : ∑ p ∈ S_cross, P.real {ω | u ∈ isolatedIntersectSet ω R π ∧
      (graphA ω).Adj u p.2 ∧ (graphBPrime ω).Adj p.1 p.2} ≤
      2 * ((unrevealedSet R).card : ℝ) * (R.card : ℝ) * M ^ 2 *
        P.real {ω | u ∈ isolatedIntersectSet ω R π} := by
    have hsum := Finset.sum_le_sum fun p (hp : p ∈ S_cross) ↦
      scbmBaseMeasure_real_mem_isolated_and_cross_le q s π hu
        (Finset.erase_subset _ _ (Finset.mem_product.mp hp).1)
        (Finset.ne_of_mem_erase (Finset.mem_product.mp hp).1).symm
        (Finset.mem_product.mp hp).2 hMhalf hqM
    simp only [S_cross, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul] at hsum
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcardSA (Nat.cast_nonneg R.card))
      (by positivity : 0 ≤ 2 * M ^ 2 * P.real {ω | u ∈ isolatedIntersectSet ω R π})]
  dsimp only [P] at hsumA hsumB hsumC ⊢
  linarith [measureReal_mono (μ := scbmBaseMeasure q s) hsub,
    measureReal_union_le (μ := scbmBaseMeasure q s)
      ((⋃ v ∈ S_A, {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphA ω).Adj u v}) ∪
        (⋃ v ∈ S_A, {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphBPrime ω).Adj u v}))
      (⋃ p ∈ S_cross,
        {ω | u ∈ isolatedIntersectSet ω R π ∧
          (graphA ω).Adj u p.2 ∧ (graphBPrime ω).Adj p.1 p.2}),
    measureReal_union_le (μ := scbmBaseMeasure q s)
      (⋃ v ∈ S_A, {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphA ω).Adj u v})
      (⋃ v ∈ S_A, {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphBPrime ω).Adj u v}),
    measureReal_biUnion_finset_le (μ := scbmBaseMeasure q s)
      (s := S_A) (f := fun v ↦ {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphA ω).Adj u v}),
    measureReal_biUnion_finset_le (μ := scbmBaseMeasure q s)
      (s := S_A) (f := fun v ↦ {ω | u ∈ isolatedIntersectSet ω R π ∧ (graphBPrime ω).Adj u v}),
    measureReal_biUnion_finset_le (μ := scbmBaseMeasure q s) (s := S_cross)
      (f := fun p ↦ {ω | u ∈ isolatedIntersectSet ω R π ∧
        (graphA ω).Adj u p.2 ∧ (graphBPrime ω).Adj p.1 p.2})]

private lemma integral_card_sdiff_hardIsolated_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (R : Finset V) (π : Equiv.Perm V)
    {M : ℝ} (hM0 : 0 ≤ M) (hMhalf : M ≤ 1 / 2) (hqM : ∀ e : EdgeIndex V, (q e : ℝ) ≤ M) :
    let P := scbmBaseMeasure q s
    ∫ ω, ((isolatedIntersectSet ω R π \ hardIsolatedSet ω R π).card : ℝ) ∂P ≤
      (4 * ((unrevealedSet R).card : ℝ) * M +
        2 * ((unrevealedSet R).card : ℝ) * (R.card : ℝ) * M ^ 2) *
        ∫ ω, ((isolatedIntersectSet ω R π).card : ℝ) ∂P := by
  intro P
  rw [integral_card_finset_indicator P R _ (fun ω ↦ Finset.sdiff_subset.trans
      (isolatedIntersectSet_subset_unrevealedSet ω R π)),
    integral_card_finset_indicator P R _ (fun ω ↦ isolatedIntersectSet_subset_unrevealedSet ω R π),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu ↦
    scbmBaseMeasure_real_isolated_sdiff_hardIsolated_le q s π hu hM0 hMhalf hqM

/-- For an admissible SCSBM sequence below the threshold `((a + b) / 2) * s^2 < 1 - α`,
the hard-isolated set `J` also has size `n^{1 - α - ((a + b) / 2) s^2 + o(1)}` with probability
`1 - o(1)`, uniformly over `π`. -/
theorem jSize_concentration {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool}
    (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hs_cond : ((a + b) / 2) * (s : ℝ) ^ 2 < 1 - α) :
    ∀ δ > 0, ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        (scbmModelMeasure a b s (labSeq n)).real
          {ω | (n : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - δ) ≤
              ((hardIsolatedSet ω (Rseq n) π).card : ℝ) ∧
            ((hardIsolatedSet ω (Rseq n) π).card : ℝ) ≤
              (n : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 + δ)} ≥ 1 - err m := by
  intro δ hδ
  obtain ⟨errI, herrI_tendsto, herrI⟩ := iSize_mean_concentration hseq ha hb s hs_cond
  let M : ℕ → ℝ := fun m ↦ maxEdgeProb m a b
  let C : ℕ → ℝ := fun m ↦ 4 * ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * M m +
    2 * ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * ((Rseq (2 * m + 2)).card : ℝ) * (M m) ^ 2
  have hM_tendsto : Tendsto M atTop (nhds 0) := maxEdgeProb_tendsto a b
  have hC_tendsto : Tendsto C atTop (nhds 0) := by
    let c1 : ℝ := 4 * ((4 / 3 : ℝ) * max a b); let c2 : ℝ := 2 * ((4 / 3 : ℝ) * (max a b) ^ 2)
    let Ubound : ℕ → ℝ := fun m ↦
      c1 * (Real.log ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ^ α) +
        c2 * ((Real.log ((2 * m + 2 : ℕ) : ℝ)) ^ 2 / ((2 * m + 2 : ℕ) : ℝ) ^ α)
    have hlogpow : ∀ k : ℕ, Tendsto (fun m : ℕ ↦ (Real.log ((2 * m + 2 : ℕ) : ℝ)) ^ k /
        ((2 * m + 2 : ℕ) : ℝ) ^ α) atTop (nhds 0) := fun k ↦
      ((isLittleO_log_rpow_rpow_atTop k hseq.alpha_mem.1).tendsto_div_nhds_zero.comp
        tendsto_two_mul_add_two_atTop).congr' (.of_forall fun m ↦ by simp)
    have ht1 : Tendsto (fun m ↦ c1 * (Real.log ((2 * m + 2 : ℕ) : ℝ) /
        ((2 * m + 2 : ℕ) : ℝ) ^ α)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := c1)).mul (hlogpow 1)
    have ht2 : Tendsto (fun m ↦ c2 * ((Real.log ((2 * m + 2 : ℕ) : ℝ)) ^ 2 /
        ((2 * m + 2 : ℕ) : ℝ) ^ α)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := c2)).mul (hlogpow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Ubound] using ht1.add ht2) (.of_forall fun m ↦ by
        have := maxEdgeProb_nonneg ha.le (m := m) (b := b); dsimp [C]; positivity) ?_
    filter_upwards [unrevealed_card_eventually_bounds hseq] with m ⟨_, hUu⟩
    set n : ℝ := ((2 * m + 2 : ℕ) : ℝ); have hn_pos : 0 < n := by dsimp [n]; positivity
    have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
    have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by linarith)).le
    have hmax_nn : 0 ≤ max a b := le_trans ha.le (le_max_left a b)
    have hR_le : ((Rseq (2 * m + 2)).card : ℝ) ≤ n := by
      simpa [n] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (Rseq (2 * m + 2)))
    have hM_eq : M m = max a b * (Real.log n / n) := by
      dsimp [M]; rw [maxEdgeProb_def]; dsimp [n]; ring
    have h1 : n ^ (1 - α) * (Real.log n / n) = Real.log n / n ^ α := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
    have h2 : n ^ (1 - α) * n * (Real.log n / n) ^ 2 = (Real.log n) ^ 2 / n ^ α := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
    have hle1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUu (by norm_num :
      (0 : ℝ) ≤ 4)) (mul_nonneg hmax_nn (div_nonneg hlog_nn hn_pos.le))
    have hle2 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hUu
      (by norm_num : (0 : ℝ) ≤ 2)) hR_le (Nat.cast_nonneg _) (by positivity))
      (sq_nonneg (max a b * (Real.log n / n)))
    have hUeq : Ubound m = c1 * (Real.log n / n ^ α) + c2 * ((Real.log n) ^ 2 / n ^ α) := rfl
    calc C m = 4 * ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * (max a b * (Real.log n / n)) +
          2 * ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) *
            ((Rseq (2 * m + 2)).card : ℝ) * (max a b * (Real.log n / n)) ^ 2 := by
          dsimp [C]; rw [hM_eq]
      _ ≤ 4 * ((4 / 3 : ℝ) * n ^ (1 - α)) * (max a b * (Real.log n / n)) +
          2 * ((4 / 3 : ℝ) * n ^ (1 - α)) * n * (max a b * (Real.log n / n)) ^ 2 :=
          add_le_add hle1 hle2
      _ = c1 * (Real.log n / n ^ α) + c2 * ((Real.log n) ^ 2 / n ^ α) := by
          rw [← h1, ← h2]; dsimp [c1, c2]; ring
      _ = Ubound m := hUeq.symm
      _ = _ := by dsimp [Ubound]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  classical
  rcases eventually_atTop.mp ((eventually_rpow_bounds_mul_isoVertexProb hseq ha hb s hδ
      (show (0 : ℝ) < 1 / 4 by norm_num)).and
    (hM_tendsto.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))) with ⟨N, hN⟩
  let err : ℕ → ℝ := fun m ↦ if N ≤ m then errI m + 4 * C m else 1
  refine ⟨err, (by simpa using herrI_tendsto.add (hC_tendsto.const_mul 4) :
    Tendsto (fun m ↦ errI m + 4 * C m) atTop (nhds 0)).congr'
      (eventually_atTop.mpr ⟨N, fun m hm ↦ by simp [err, hm]⟩), fun m π ↦ ?_⟩
  by_cases hm : N ≤ m
  · obtain ⟨⟨hmu_pos, hb_low, hb_upp⟩, hM_half⟩ := hN m hm
    rw [show err m = errI m + 4 * C m by simp [err, hm]]
    let n := 2 * m + 2; let P := scbmModelMeasure a b s (labSeq n)
    let mu := ((unrevealedSet (Rseq n)).card : ℝ) * isoVertexProb m a b s
    have hmu_eq : ∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P = mu :=
      integral_card_isolatedIntersectSet_eq (hseq.balanced_comm n ⟨m + 1, by omega⟩) a b s π
    let GoodI : Set (SCBMOmega (Fin n)) := {ω | (1 / 2 : ℝ) * mu ≤
      ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∧
      ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ≤ (3 / 2 : ℝ) * mu}
    let BadDiff : Set (SCBMOmega (Fin n)) := {ω | (1 / 4 : ℝ) * mu ≤
      ((isolatedIntersectSet ω (Rseq n) π \ hardIsolatedSet ω (Rseq n) π).card : ℝ)}
    have hI_prob : P.real GoodI ≥ 1 - errI m := by
      have h0 := herrI m π; dsimp only at h0; rwa [hmu_eq] at h0
    have hDiff_prob : P.real BadDiff ≤ 4 * C m := by
      have hint_le := integral_card_sdiff_hardIsolated_le
        (edgeProb (Fintype.card (Fin n)) a b (labSeq n)) s (Rseq n) π
        (maxEdgeProb_nonneg ha.le) hM_half
        (fun e ↦ edgeProb_le_maxEdgeProb ha hb (by linarith) (labSeq n) e)
      dsimp only at hint_le; rw [← scbmModelMeasure_def] at hint_le
      change ∫ ω, ((isolatedIntersectSet ω (Rseq n) π \
          hardIsolatedSet ω (Rseq n) π).card : ℝ) ∂P ≤
        C m * ∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P at hint_le
      rw [hmu_eq] at hint_le
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (f := fun ω ↦ ((isolatedIntersectSet ω (Rseq n) π \
          hardIsolatedSet ω (Rseq n) π).card : ℝ))
        (.of_forall fun _ ↦ Nat.cast_nonneg _) Integrable.of_finite ((1 / 4 : ℝ) * mu)
      exact le_of_mul_le_mul_left (by linarith [le_trans hmarkov hint_le] :
        ((1 / 4 : ℝ) * mu) * P.real BadDiff ≤ ((1 / 4 : ℝ) * mu) * (4 * C m)) (by positivity)
    let GoodJ : Set (SCBMOmega (Fin n)) :=
      {ω | ((n : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - δ)) ≤
          ((hardIsolatedSet ω (Rseq n) π).card : ℝ) ∧
        ((hardIsolatedSet ω (Rseq n) π).card : ℝ) ≤
          (n : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 + δ)}
    have hsub_compl : GoodJᶜ ⊆ GoodIᶜ ∪ BadDiff := fun ω hω ↦ by
      by_cases hI : ω ∈ GoodI
      · right; by_contra hnotD; apply hω
        simp only [Set.mem_ofPred_eq, not_le, GoodI, BadDiff] at hI hnotD ⊢
        have hsub_JI := hardIsolatedSet_subset_isolatedIntersectSet ω (Rseq n) π
        have hcard_r : ((hardIsolatedSet ω (Rseq n) π).card : ℝ) +
            ((isolatedIntersectSet ω (Rseq n) π \ hardIsolatedSet ω (Rseq n) π).card : ℝ) =
            ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) := by
          exact_mod_cast (by rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hsub_JI)
        exact ⟨le_trans hb_low (by linarith),
          le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_JI)) (le_trans hI.2 hb_upp)⟩
      · exact Or.inl hI
    have hIc : P.real GoodIᶜ ≤ errI m := by
      rw [measureReal_compl (.of_discrete), probReal_univ]; linarith
    have hcompl_le := le_trans (measureReal_mono hsub_compl)
      (le_trans (measureReal_union_le GoodIᶜ BadDiff) (add_le_add hIc hDiff_prob))
    rw [measureReal_compl (.of_discrete), probReal_univ] at hcompl_le; linarith
  · rw [show err m = 1 by simp [err, hm], sub_self]; exact measureReal_nonneg

/-- Below the threshold `((a + b) / 2) * s^2 < 1 - α`, with high probability there exist two
distinct same-community vertices in the hard-isolated set `J`. -/
theorem exists_two_sameComm_hardIsolated_whp {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool}
    (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hs_cond : ((a + b) / 2) * (s : ℝ) ^ 2 < 1 - α) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        (scbmModelMeasure a b s (labSeq n)).real
          {ω | ∃ u ∈ hardIsolatedSet ω (Rseq n) π,
            ∃ v ∈ hardIsolatedSet ω (Rseq n) π, u ≠ v ∧ labSeq n u = labSeq n v} ≥ 1 - err m := by
  let gap : ℝ := 1 - α - ((a + b) / 2) * (s : ℝ) ^ 2
  obtain ⟨err₀, herr₀_tendsto, herr₀⟩ :=
    jSize_concentration hseq ha hb s hs_cond (gap / 2) (half_pos (sub_pos.mpr hs_cond))
  classical
  rcases eventually_atTop.mp (((tendsto_rpow_atTop (half_pos (sub_pos.mpr hs_cond))).comp
    tendsto_two_mul_add_two_atTop).eventually_ge_atTop 3) with ⟨N, hN⟩
  let err : ℕ → ℝ := fun m ↦ if N ≤ m then err₀ m else 1
  refine ⟨err, herr₀_tendsto.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ by simp [err, hm]⟩),
    fun m π ↦ ?_⟩
  by_cases hm : N ≤ m
  · rw [show err m = err₀ m by simp [err, hm]]
    refine le_trans (herr₀ m π) (measureReal_mono fun ω ⟨hlow, _⟩ ↦ ?_)
    have hexp : 1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - gap / 2 = gap / 2 := by dsimp [gap]; ring
    have hlow' : ((2 * m + 2 : ℕ) : ℝ) ^ (gap / 2) ≤
        ((hardIsolatedSet ω (Rseq (2 * m + 2)) π).card : ℝ) := by
      simpa [hexp] using hlow
    have h3 : (3 : ℝ) ≤ ((hardIsolatedSet ω (Rseq (2 * m + 2)) π).card : ℝ) :=
      le_trans (hN m hm) hlow'
    exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by
      rw [Finset.card_univ, Fintype.card_bool]
      exact_mod_cast (by linarith :
        (2 : ℝ) < ((hardIsolatedSet ω (Rseq (2 * m + 2)) π).card : ℝ)))
      fun x _ ↦ Finset.mem_univ _
  · rw [show err m = 1 by simp [err, hm], sub_self]; exact measureReal_nonneg

end JSizeConcentration

end Papers.arxiv_2602_06832
