module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.Expansion
public import Papers.arxiv_2602_02166.IsolatedPoisson

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Small-Component Union Bounds (`S_0 = o(1)`)

This module formalizes the spanning-tree edge-partition decomposition and asymptotic bound for
small connected components (`2 ≤ k ≤ φ_n`) in the proof of Lemma `Lemma_1G` from Section 2.2 of
Bloznelis (`arXiv:2602.02166`).

## Main declarations

* **Combinatorial and non-connection bounds**: `probReal_isComponentSet_le_prod_qNonConnect`,
  `choose_le_pow_div_factorial`, `probReal_isComponentSet_tree_le`.
* **Adaptive small-component cutoff**: `smallCompPrefixSum`, `smallCompPrefixSum_def`,
  `smallCompCutoff`, `smallCompCutoff_def`, `tendsto_smallCompCutoff`,
  `tendsto_mul_smallCompPrefixSum`.
* **Asymptotic vanish of small components**: `tendsto_sum_smallComponents`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 2.2 (`Proof of S_0 = o(1)`, including `\ref{suma}`, `\ref{S_T+}`, `\ref{Stirling}`):
  `probReal_isComponentSet_tree_le`, `smallCompCutoff`, `tendsto_sum_smallComponents`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Deterministic Cut, Binomial, Tree-Edge, and Falling-Factorial Bounds -/

section CombinatorialAndTreeHelpers

/-- Every subset of `SimpleGraph (Fin n)` is measurable. -/
theorem measurableSet_of_simpleGraph {n : ℕ} (s : Set (SimpleGraph (Fin n))) :
    MeasurableSet s := by
  classical
  have hs : s = (fun H : SimpleGraph (Fin n) ↦ decide (H ∈ s)) ⁻¹' {true} := by
    ext H; simp
  rw [hs]
  exact (measurable_of_simpleGraph (fun H : SimpleGraph (Fin n) ↦ decide (H ∈ s)))
    (measurableSet_singleton true)

/-- Any real-valued binomial coefficient satisfies
`(n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ)`. -/
theorem choose_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  have hnat : n.choose k * Nat.factorial k ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact n.descFactorial_le_pow k
  have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hk_pos]
  exact_mod_cast hnat

/-- For any community family, no component `U` connects to `Uᶜ`, so by independence
`P.real {ω | IsComponentSet (unionGraph (G · ω)) U} ≤ ∏ i, qNonConnect n P G U i`. -/
theorem probReal_isComponentSet_le_prod_qNonConnect {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hIndep : iIndepFun G P) (hG : ∀ i, AEMeasurable (G i) P) (U : Finset (Fin n)) :
    P.real {ω | IsComponentSet (unionGraph (G · ω)) U} ≤
      ∏ i : Fin m, qNonConnect n P G U i := by
  classical
  let G' : Fin m → Ω → SimpleGraph (Fin n) := fun i ↦ (hG i).mk (G i)
  have hG'_ae : ∀ i, G' i =ᵐ[P] G i := fun i ↦ (hG i).ae_eq_mk.symm
  have hG'_indep : iIndepFun G' P := hIndep.congr fun i ↦ (hG'_ae i).symm
  let A_set : Set (SimpleGraph (Fin n)) :=
    {H : SimpleGraph (Fin n) | ¬ ConnectsSets H (U : Set (Fin n)) (U : Set (Fin n))ᶜ}
  have hA_meas : MeasurableSet A_set := measurableSet_of_simpleGraph A_set
  have hsub : {ω | IsComponentSet (unionGraph (G · ω)) U} ⊆
      {ω | ¬ ConnectsSets (unionGraph (G · ω)) (U : Set (Fin n)) (U : Set (Fin n))ᶜ} :=
    fun _ hω ↦ not_connectsSets_compl_of_isComponentSet hω
  have hUG_ae : (fun ω ↦ unionGraph (G' · ω)) =ᵐ[P] (fun ω ↦ unionGraph (G · ω)) := by
    filter_upwards [ae_all_iff.mpr hG'_ae] with ω hω
    congr 1; funext i; exact hω i
  have hcomp_eq : P.real {ω | ¬ ConnectsSets (unionGraph (G · ω)) (U : Set (Fin n))
        (U : Set (Fin n))ᶜ} =
      P.real {ω | ¬ ConnectsSets (unionGraph (G' · ω)) (U : Set (Fin n))
        (U : Set (Fin n))ᶜ} :=
    measureReal_congr (hUG_ae.symm.mono fun ω hω ↦ by simp [hω])
  have hinter_eq : {ω | ¬ ConnectsSets (unionGraph (G' · ω)) (U : Set (Fin n))
        (U : Set (Fin n))ᶜ} =
      ⋂ i : Fin m, {ω | G' i ω ∈ A_set} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, A_set, connectsSets_unionGraph_iff, not_exists]
  have hmeas_i (i : Fin m) :
      MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap (G' i)]
        {ω | G' i ω ∈ A_set} :=
    ⟨A_set, hA_meas, rfl⟩
  have hprod : P.real (⋂ i : Fin m, {ω | G' i ω ∈ A_set}) =
      ∏ i : Fin m, P.real {ω | G' i ω ∈ A_set} := by
    rw [measureReal_def, hG'_indep.meas_iInter hmeas_i, ENNReal.toReal_prod]
    rfl
  have hq_eq (i : Fin m) : P.real {ω | G' i ω ∈ A_set} = qNonConnect n P G U i := by
    have hae_set : P {ω | G' i ω ∈ A_set} = P {ω | G i ω ∈ A_set} :=
      measure_congr ((hG'_ae i).mono fun ω hω ↦ by simp [hω])
    let C_set : Set (SimpleGraph (Fin n)) :=
      {H : SimpleGraph (Fin n) | ConnectsSets H (U : Set (Fin n)) (U : Set (Fin n))ᶜ}
    have hnull : NullMeasurableSet (G i ⁻¹' C_set) P :=
      (hG i).nullMeasurableSet_preimage (measurableSet_of_simpleGraph C_set)
    have hcompl : {ω | G i ω ∈ A_set} = (G i ⁻¹' C_set)ᶜ := by ext ω; rfl
    rw [measureReal_def, hae_set, ← measureReal_def, hcompl, measureReal_compl₀ hnull,
      probReal_univ, qNonConnect_def]
    rfl
  have hmono : P.real {ω | IsComponentSet (unionGraph (G · ω)) U} ≤
      P.real {ω | ¬ ConnectsSets (unionGraph (G · ω)) (U : Set (Fin n))
        (U : Set (Fin n))ᶜ} :=
    measureReal_mono hsub (measure_ne_top P _)
  refine hmono.trans_eq ?_
  rw [hcomp_eq, hinter_eq, hprod]
  exact Finset.prod_congr rfl fun i _ ↦ hq_eq i

private lemma descFactorial_div_le_of_le {X n a v : ℕ} (hXn : X ≤ n) (hav : a ≤ v) (hvn : v ≤ n) :
    (X.descFactorial v : ℝ) / (n.descFactorial v : ℝ) ≤
      (X.descFactorial a : ℝ) / (n.descFactorial a : ℝ) := by
  induction v, hav using Nat.le_induction with
  | base => exact le_rfl
  | succ w haw ih =>
    have hwn : w ≤ n := Nat.le_of_succ_le hvn
    refine le_trans ?_ (ih hwn)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul]
    have hnw_pos : (0 : ℝ) < ((n - w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - w)
    have hnd_pos : (0 : ℝ) < (n.descFactorial w : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hwn)
    by_cases hXw : X ≤ w
    · have hsub0 : X - w = 0 := Nat.sub_eq_zero_of_le hXw
      rw [hsub0, Nat.cast_zero, zero_mul, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) hnd_pos.le
    · have hX_cast : ((X - w : ℕ) : ℝ) ≤ ((n - w : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_le_sub_right hXn w)
      have hfrac : ((X - w : ℕ) : ℝ) / ((n - w : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hnw_pos).mpr hX_cast
      have hdiv_eq : (((X - w : ℕ) : ℝ) * (X.descFactorial w : ℝ)) /
            (((n - w : ℕ) : ℝ) * (n.descFactorial w : ℝ)) =
          ((X.descFactorial w : ℝ) / (n.descFactorial w : ℝ)) *
            (((X - w : ℕ) : ℝ) / ((n - w : ℕ) : ℝ)) := by ring
      rw [hdiv_eq]
      exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) hnd_pos.le) hfrac

private lemma descFactorial_div_le_pow_div {X n a : ℕ} (hXn : X ≤ n) (han : a ≤ n) (hn : 1 ≤ n) :
    (X.descFactorial a : ℝ) / (n.descFactorial a : ℝ) ≤ ((X : ℝ) / (n : ℝ)) ^ a := by
  induction a with
  | zero => simp
  | succ b ih =>
    have hbn : b ≤ n := Nat.le_of_succ_le han
    have ihb := ih hbn
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnb_pos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - b)
    have hnd_pos : (0 : ℝ) < (n.descFactorial b : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hbn)
    by_cases hXb : X ≤ b
    · have hsub0 : X - b = 0 := Nat.sub_eq_zero_of_le hXb
      rw [hsub0, Nat.cast_zero, zero_mul, zero_div]
      exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) b)
        (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    · have hXgt : b < X := Nat.lt_of_not_ge hXb
      have hdiv_eq : (((X - b : ℕ) : ℝ) * (X.descFactorial b : ℝ)) /
            (((n - b : ℕ) : ℝ) * (n.descFactorial b : ℝ)) =
          ((X.descFactorial b : ℝ) / (n.descFactorial b : ℝ)) *
            (((X - b : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) := by ring
      have hfactor : ((X - b : ℕ) : ℝ) / ((n - b : ℕ) : ℝ) ≤ (X : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hnb_pos hn_pos, Nat.cast_sub hXgt.le, Nat.cast_sub hbn]
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        have hXnR : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hXn
        nlinarith
      rw [hdiv_eq]
      exact mul_le_mul ihb hfactor (div_nonneg (Nat.cast_nonneg _) hnb_pos.le)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _)

private def incidentVertsU {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun u ↦ ∃ v : V, s(u, v) ∈ E

private def incidentVerts {n : ℕ} (U : Finset (Fin n)) [DecidableEq ↥U]
    (E : Finset (Sym2 ↥U)) : Finset (Fin n) :=
  (incidentVertsU E).image Subtype.val

private lemma card_incidentVerts_eq {n : ℕ} (U : Finset (Fin n)) [DecidableEq ↥U]
    (E : Finset (Sym2 ↥U)) :
    (incidentVerts U E).card = (incidentVertsU E).card :=
  Finset.card_image_of_injective _ Subtype.coe_injective

private lemma incidentVerts_subset_nonIsolatedVerts {n : ℕ} (U : Finset (Fin n)) [DecidableEq ↥U]
    (E : Finset (Sym2 ↥U)) {H : SimpleGraph (Fin n)}
    (hcov : ∀ u v : ↥U, s(u, v) ∈ E → H.Adj u.1 v.1) :
    incidentVerts U E ⊆ nonIsolatedVerts H := by
  intro x hx
  simp only [incidentVerts, Finset.mem_image, incidentVertsU, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  obtain ⟨u, ⟨v, huv⟩, rfl⟩ := hx
  exact mem_nonIsolatedVerts.mpr (vertDeg_pos_iff.mpr ⟨v.1, hcov u v huv⟩)

private lemma edge_card_add_one_le_incidentVerts {n : ℕ} (U : Finset (Fin n)) [DecidableEq ↥U]
    {T : SimpleGraph ↥U} [Fintype T.edgeSet] (hT : T.IsTree) {E : Finset (Sym2 ↥U)}
    (hET : E ⊆ T.edgeFinset) (hE_ne : E.Nonempty) :
    E.card + 1 ≤ (incidentVerts U E).card := by
  classical
  rw [card_incidentVerts_eq]
  let F₀ : SimpleGraph ↥U := SimpleGraph.fromEdgeSet (E : Set (Sym2 ↥U))
  have hF₀_le : F₀ ≤ T := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact (T.mem_edgeFinset).mp (hET huv.1)
  have hF₀_acyc : F₀.IsAcyclic := hT.isAcyclic.anti hF₀_le
  let F : SimpleGraph ↥(incidentVertsU E) := F₀.induce (incidentVertsU E : Set ↥U)
  have hF_acyc : F.IsAcyclic := hF₀_acyc.induce _
  have hne : Nonempty ↥(incidentVertsU E) := by
    obtain ⟨e, he⟩ := hE_ne
    rcases e with ⟨u, v⟩
    refine ⟨⟨u, ?_⟩⟩
    simp only [incidentVertsU, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, he⟩
  have hF_bound : F.edgeSet.ncard + 1 ≤ Nat.card ↥(incidentVertsU E) :=
    hF_acyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hF_bound
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥(incidentVertsU E) → ↥U)) :=
    Sym2.map.injective Subtype.coe_injective
  have hE_sub : (E : Set (Sym2 ↥U)) ⊆
      Sym2.map (Subtype.val : ↥(incidentVertsU E) → ↥U) '' F.edgeSet := by
    intro e he
    rcases e with ⟨u, v⟩
    have huv_edge : s(u, v) ∈ T.edgeSet := (T.mem_edgeFinset).mp (hET he)
    have huv_ne : u ≠ v := (T.ne_of_adj huv_edge)
    have hu : u ∈ incidentVertsU E := by
      simp only [incidentVertsU, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, he⟩
    have hv : v ∈ incidentVertsU E := by
      simp only [incidentVertsU, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, by simpa [Sym2.eq_swap] using he⟩
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    change F.Adj ⟨u, hu⟩ ⟨v, hv⟩
    change F₀.Adj u v
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨he, huv_ne⟩
  have hE_le : E.card ≤ F.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset E]
    exact (Set.ncard_le_ncard hE_sub (Set.toFinite _)).trans_eq
      (Set.ncard_image_of_injective _ hinj)
  omega

private noncomputable def edgeFiber {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] {r : ℕ} (g : ↥T.edgeFinset → Fin r) (j : Fin r) : Finset (Sym2 V) :=
  ((Finset.univ : Finset ↥T.edgeFinset).filter fun e ↦ g e = j).map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma edgeFiber_subset {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    {r : ℕ} (g : ↥T.edgeFinset → Fin r) (j : Fin r) :
    edgeFiber g j ⊆ T.edgeFinset := by
  intro e he
  simp only [edgeFiber, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at he
  obtain ⟨⟨e', he'⟩, _, rfl⟩ := he
  exact he'

private lemma edgeFiber_nonempty_of_surjective {V : Type*} {T : SimpleGraph V}
    [Fintype T.edgeSet] {r : ℕ} {g : ↥T.edgeFinset → Fin r} (hg : Function.Surjective g)
    (j : Fin r) : (edgeFiber g j).Nonempty := by
  obtain ⟨e, he⟩ := hg j
  exact ⟨e.1, Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩⟩

private lemma embI_injective {m r : ℕ} :
    Function.Injective (fun I : {I : Finset (Fin m) // I.card = r} ↦
      fun j : Fin r ↦ (I.1.orderIsoOfFin I.2 j).1) := by
  intro I₁ I₂ h
  apply Subtype.ext
  have himg (I : {I : Finset (Fin m) // I.card = r}) :
      Finset.univ.image (fun j : Fin r ↦ (I.1.orderIsoOfFin I.2 j).1) = I.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact (I.1.orderIsoOfFin I.2 j).2
    · intro hx
      refine ⟨(I.1.orderIsoOfFin I.2).symm ⟨x, hx⟩, ?_⟩
      simp
  rw [← himg I₁, ← himg I₂]
  congr 1

/-- Level-wise spanning-tree and community-partition bound for
`P.real {ω | IsComponentSet (unionGraph (G · ω)) U}`. -/
theorem probReal_isComponentSet_tree_le {n m k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk2 : 2 ≤ k)
    (hkn : k ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ i : Fin m, ∀ σ : Equiv.Perm (Fin n),
      IdentDistrib (fun ω ↦ (G i ω).comap σ) (G i) P P)
    (U : Finset (Fin n)) (hU : U.card = k)
    {c₁ Φ Q : ℝ} (hc₁ : 0 < c₁) (hΦ_nn : 0 ≤ Φ) (hc₁Φ : c₁ * Φ ≤ 1)
    (hm_le : (m : ℝ) ≤ c₁ * (n : ℝ) * Real.log (n : ℝ))
    (hΦ_moment : ∀ b : ℕ, 1 ≤ b → b ≤ k - 1 →
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (b + 1) ∂P ≤
        (n : ℝ) ^ b / Real.log (n : ℝ) * Φ)
    (hQ_nn : 0 ≤ Q)
    (hQ : ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ k - 1 →
      ∏ i ∈ Finset.univ \ I, qNonConnect n P G U i ≤ Q) :
    P.real {ω | IsComponentSet (unionGraph (G · ω)) U} ≤
      Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * Φ)) := by
  classical
  have hG : ∀ i, AEMeasurable (G i) P := fun i ↦ (hSymm i (Equiv.refl _)).aemeasurable_snd
  let G' : Fin m → Ω → SimpleGraph (Fin n) := fun i ↦ (hG i).mk (G i)
  have hG'_ae : ∀ i, G' i =ᵐ[P] G i := fun i ↦ (hG i).ae_eq_mk.symm
  have hG'_indep : iIndepFun G' P := hIndep.congr fun i ↦ (hG'_ae i).symm
  have hUG_ae : (fun ω ↦ unionGraph (G' · ω)) =ᵐ[P] (fun ω ↦ unionGraph (G · ω)) := by
    filter_upwards [ae_all_iff.mpr hG'_ae] with ω hω
    congr 1; funext i; exact hω i
  have hP_eq : P.real {ω | IsComponentSet (unionGraph (G · ω)) U} =
      P.real {ω | IsComponentSet (unionGraph (G' · ω)) U} := by
    rw [measureReal_def, measureReal_def]; congr 1
    exact measure_congr (hUG_ae.symm.mono fun ω hω ↦ by simp [hω])
  rw [hP_eq]
  have hU_card : Fintype.card ↥U = k := by simp [hU]
  have hU_ne : Nonempty ↥U := Fintype.card_pos_iff.mp (by omega)
  let Trees := {T : SimpleGraph ↥U // T.IsTree}
  let coverNoCross (T : Trees) (r : ℕ) (I : {I : Finset (Fin m) // I.card = r})
      (g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g}) : Set Ω :=
    {ω | (∀ j : Fin r, ∀ u v : ↥U, s(u, v) ∈ edgeFiber g.1 j →
        (G' (I.1.orderIsoOfFin I.2 j).1 ω).Adj u.1 v.1) ∧
      (∀ i ∉ I.1, ¬ ConnectsSets (G' i ω) (U : Set (Fin n)) (U : Set (Fin n))ᶜ)}
  have hcover_sub : {ω | IsComponentSet (unionGraph (G' · ω)) U} ⊆
      ⋃ (T : Trees) (r ∈ Finset.Icc 1 (k - 1))
        (I : {I : Finset (Fin m) // I.card = r})
        (g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g}),
        coverNoCross T r I g := by
    intro ω hcomp
    obtain ⟨_, hconn, _⟩ := isComponentSet_iff.mp hcomp
    obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hconn.exists_isTree_le
    let T : Trees := ⟨T₀, hT₀_tree⟩
    have hT_edges : T.1.edgeFinset.card = k - 1 := by
      have h1 := hT₀_tree.card_edgeFinset
      have h2 : Fintype.card ↑(U : Set (Fin n)) = k := by simpa using hU_card
      rw [h2] at h1
      change T.1.edgeFinset.card + 1 = k at h1
      omega
    have hT_ne : T.1.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    have hex_c : ∀ e : ↥T.1.edgeFinset, ∃ i : Fin m,
        ∀ u v : ↥U, e.1 = s(u, v) → (G' i ω).Adj u.1 v.1 := fun e ↦ by
      rcases e with ⟨e', he'⟩
      rcases e' with ⟨u, v⟩
      have hadjT : T.1.Adj u v := (T.1.mem_edgeFinset).mp he'
      have hadjU : (unionGraph (G' · ω)).Adj u.1 v.1 := hT₀_le hadjT
      obtain ⟨i, hi⟩ := (unionGraph_adj (G' · ω) u.1 v.1).mp hadjU
      refine ⟨i, fun a b hab ↦ ?_⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hi
      · exact hi.symm
    let c : ↥T.1.edgeFinset → Fin m := fun e ↦ (hex_c e).choose
    have hc_spec : ∀ e : ↥T.1.edgeFinset, ∀ u v : ↥U, e.1 = s(u, v) →
        (G' (c e) ω).Adj u.1 v.1 := fun e ↦ (hex_c e).choose_spec
    let I₀ : Finset (Fin m) := Finset.univ.image c
    let r : ℕ := I₀.card
    have hr1 : 1 ≤ r := by
      obtain ⟨e, he⟩ := hT_ne
      exact Finset.card_pos.mpr ⟨c ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hrk : r ≤ k - 1 := by
      calc r ≤ (Finset.univ : Finset ↥T.1.edgeFinset).card := Finset.card_image_le
        _ = T.1.edgeFinset.card := by simp
        _ = k - 1 := hT_edges
    let I : {I : Finset (Fin m) // I.card = r} := ⟨I₀, rfl⟩
    let g₀ : ↥T.1.edgeFinset → Fin r :=
      fun e ↦ (I.1.orderIsoOfFin I.2).symm
        ⟨c e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩
    have hg₀_surj : Function.Surjective g₀ := fun j ↦ by
      have hj_mem : ((I.1.orderIsoOfFin I.2 j : ↥I.1) : Fin m) ∈ I₀ :=
        (I.1.orderIsoOfFin I.2 j).2
      obtain ⟨e, -, he⟩ := Finset.mem_image.mp hj_mem
      refine ⟨e, ?_⟩
      have hsub : (⟨c e, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩ : ↥I.1) =
          I.1.orderIsoOfFin I.2 j := Subtype.ext he
      simp [g₀, hsub]
    have hno : ∀ i ∉ I₀, ¬ ConnectsSets (G' i ω) (U : Set (Fin n)) (U : Set (Fin n))ᶜ := by
      intro i _ hconn_i
      exact not_connectsSets_compl_of_isComponentSet hcomp
        (connectsSets_mono (le_unionGraph (G' · ω) i) hconn_i)
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr1, hrk⟩, Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr
        ⟨⟨g₀, hg₀_surj⟩, ⟨fun j u v huv ↦ ?_, hno⟩⟩⟩⟩⟩⟩
    simp only [edgeFiber, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at huv
    obtain ⟨e, hge, he_eq⟩ := huv
    have hce : c e = (I.1.orderIsoOfFin I.2 j).1 := by
      have h1 : I.1.orderIsoOfFin I.2 (g₀ e) = I.1.orderIsoOfFin I.2 j := by rw [hge]
      simpa [g₀] using congrArg Subtype.val h1
    rw [← hce]
    exact hc_spec e u v he_eq
  have hunion_bound : P.real {ω | IsComponentSet (unionGraph (G' · ω)) U} ≤
      ∑ T : Trees, ∑ r ∈ Finset.Icc 1 (k - 1),
        ∑ I : {I : Finset (Fin m) // I.card = r},
          ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
            P.real (coverNoCross T r I g) := by
    have h1 := measureReal_mono hcover_sub (measure_ne_top P _)
    refine h1.trans (le_trans (measureReal_iUnion_fintype_le _) (Finset.sum_le_sum fun T _ ↦ ?_))
    refine le_trans (measureReal_biUnion_finset_le _ _) (Finset.sum_le_sum fun r _ ↦ ?_)
    refine le_trans (measureReal_iUnion_fintype_le _) (Finset.sum_le_sum fun I _ ↦ ?_)
    exact measureReal_iUnion_fintype_le _
  have hterm_bound (T : Trees) (r : ℕ) (I : {I : Finset (Fin m) // I.card = r})
      (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
      (g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g}) :
      P.real (coverNoCross T r I g) ≤
        Q * ∏ j : Fin r,
          (∫ ω, (nonIsolatedCount (G (I.1.orderIsoOfFin I.2 j).1 ω) : ℝ) ^
            ((edgeFiber g.1 j).card + 1) ∂P) /
          (n : ℝ) ^ ((edgeFiber g.1 j).card + 1) := by
    let S_i (i : Fin m) : Set (SimpleGraph (Fin n)) :=
      {H | (∀ hi : i ∈ I.1, ∀ u v : ↥U,
          s(u, v) ∈ edgeFiber g.1 ((I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩) → H.Adj u.1 v.1) ∧
        (i ∉ I.1 → ¬ ConnectsSets H (U : Set (Fin n)) (U : Set (Fin n))ᶜ)}
    have hcov_inter : coverNoCross T r I g = ⋂ i : Fin m, {ω | G' i ω ∈ S_i i} := by
      ext ω
      simp only [coverNoCross, Set.mem_ofPred_eq, Set.mem_iInter, S_i]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine ⟨fun hi u v huv ↦ ?_, fun hnot ↦ h2 i hnot⟩
        have h_eq : (I.1.orderIsoOfFin I.2 ((I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩)).1 = i :=
          congrArg Subtype.val ((I.1.orderIsoOfFin I.2).apply_symm_apply ⟨i, hi⟩)
        have hj := h1 ((I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩) u v huv
        rwa [h_eq] at hj
      · intro h
        refine ⟨fun j u v huv ↦ ?_, fun i hi ↦ (h i).2 hi⟩
        have hj_mem : (I.1.orderIsoOfFin I.2 j).1 ∈ I.1 := (I.1.orderIsoOfFin I.2 j).2
        have h_symm : (I.1.orderIsoOfFin I.2).symm
            ⟨(I.1.orderIsoOfFin I.2 j).1, hj_mem⟩ = j :=
          (I.1.orderIsoOfFin I.2).symm_apply_apply j
        have hi := (h (I.1.orderIsoOfFin I.2 j).1).1 hj_mem
        rw [h_symm] at hi
        exact hi u v huv
    have hmeas_i (i : Fin m) :
        MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap (G' i)]
          {ω | G' i ω ∈ S_i i} :=
      ⟨S_i i, measurableSet_of_simpleGraph (S_i i), rfl⟩
    have hprod_prob : P.real (coverNoCross T r I g) =
        ∏ i : Fin m, P.real {ω | G' i ω ∈ S_i i} := by
      rw [hcov_inter, measureReal_def, hG'_indep.meas_iInter hmeas_i, ENNReal.toReal_prod]
      rfl
    have hsplit : ∏ i : Fin m, P.real {ω | G' i ω ∈ S_i i} =
        (∏ i ∈ I.1, P.real {ω | G' i ω ∈ S_i i}) *
          (∏ i ∈ Finset.univ \ I.1, P.real {ω | G' i ω ∈ S_i i}) := by
      rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ I.1)]
    have hI_prod : ∏ i ∈ I.1, P.real {ω | G' i ω ∈ S_i i} =
        ∏ j : Fin r, P.real {ω | ∀ u v : ↥U, s(u, v) ∈ edgeFiber g.1 j →
          (G' (I.1.orderIsoOfFin I.2 j).1 ω).Adj u.1 v.1} := by
      have hbi : ∏ j : Fin r, P.real {ω | G' (I.1.orderIsoOfFin I.2 j).1 ω ∈
            S_i (I.1.orderIsoOfFin I.2 j).1} =
          ∏ i ∈ I.1, P.real {ω | G' i ω ∈ S_i i} :=
        Finset.prod_bij (fun j _ ↦ (I.1.orderIsoOfFin I.2 j).1)
          (fun j _ ↦ (I.1.orderIsoOfFin I.2 j).2)
          (fun j₁ _ j₂ _ h ↦ (I.1.orderIsoOfFin I.2).injective (Subtype.ext h))
          (fun i hi ↦ ⟨(I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ ↦ rfl)
      rw [← hbi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_mem : (I.1.orderIsoOfFin I.2 j).1 ∈ I.1 := (I.1.orderIsoOfFin I.2 j).2
      have h_symm : (I.1.orderIsoOfFin I.2).symm
          ⟨(I.1.orderIsoOfFin I.2 j).1, hj_mem⟩ = j :=
        (I.1.orderIsoOfFin I.2).symm_apply_apply j
      have hset : {ω | G' (I.1.orderIsoOfFin I.2 j).1 ω ∈ S_i (I.1.orderIsoOfFin I.2 j).1} =
          {ω | ∀ u v : ↥U, s(u, v) ∈ edgeFiber g.1 j →
            (G' (I.1.orderIsoOfFin I.2 j).1 ω).Adj u.1 v.1} := by
        ext ω
        simp only [S_i, Set.mem_ofPred_eq]
        constructor
        · intro h u v huv
          rw [← h_symm] at huv
          exact h.1 hj_mem u v huv
        · intro h
          refine ⟨fun hi u v huv ↦ ?_, fun hnot ↦ (hnot hj_mem).elim⟩
          rw [h_symm] at huv
          exact h u v huv
      rw [hset]
    have hHc_prod : ∏ i ∈ Finset.univ \ I.1, P.real {ω | G' i ω ∈ S_i i} =
        ∏ i ∈ Finset.univ \ I.1, qNonConnect n P G U i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ I.1 := (Finset.mem_sdiff.mp hi).2
      have hS_eq : S_i i = {H : SimpleGraph (Fin n) |
          ¬ ConnectsSets H (U : Set (Fin n)) (U : Set (Fin n))ᶜ} := by
        ext H
        simp only [S_i, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2 hnot, fun h ↦ ⟨fun hi ↦ (hnot hi).elim, fun _ ↦ h⟩⟩
      rw [hS_eq]
      have hae_set : P {ω | G' i ω ∈ {H : SimpleGraph (Fin n) |
            ¬ ConnectsSets H (U : Set (Fin n)) (U : Set (Fin n))ᶜ}} =
          P {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n)) (U : Set (Fin n))ᶜ} :=
        measure_congr ((hG'_ae i).mono fun ω hω ↦ by simp [hω])
      let C_set : Set (SimpleGraph (Fin n)) :=
        {H : SimpleGraph (Fin n) | ConnectsSets H (U : Set (Fin n)) (U : Set (Fin n))ᶜ}
      have hnull : NullMeasurableSet (G i ⁻¹' C_set) P :=
        (hG i).nullMeasurableSet_preimage (measurableSet_of_simpleGraph C_set)
      have hc : {ω | ¬ ConnectsSets (G i ω) (U : Set (Fin n)) (U : Set (Fin n))ᶜ} =
          (G i ⁻¹' C_set)ᶜ := by ext ω; rfl
      rw [measureReal_def, hae_set, ← measureReal_def, hc, measureReal_compl₀ hnull,
        probReal_univ, qNonConnect_def]
      rfl
    have hj_bound (j : Fin r) :
        P.real {ω | ∀ u v : ↥U, s(u, v) ∈ edgeFiber g.1 j →
            (G' (I.1.orderIsoOfFin I.2 j).1 ω).Adj u.1 v.1} ≤
          (∫ ω, (nonIsolatedCount (G (I.1.orderIsoOfFin I.2 j).1 ω) : ℝ) ^
              ((edgeFiber g.1 j).card + 1) ∂P) /
            (n : ℝ) ^ ((edgeFiber g.1 j).card + 1) := by
      let idx : Fin m := (I.1.orderIsoOfFin I.2 j).1
      let E_j : Finset (Sym2 ↥U) := edgeFiber g.1 j
      let V_j : Finset (Fin n) := incidentVerts U E_j
      have hsub_V : {ω | ∀ u v : ↥U, s(u, v) ∈ E_j → (G' idx ω).Adj u.1 v.1} ⊆
          {ω | V_j ⊆ nonIsolatedVerts (G' idx ω)} :=
        fun ω hω ↦ incidentVerts_subset_nonIsolatedVerts U E_j hω
      have hmeas_le : P.real {ω | ∀ u v : ↥U, s(u, v) ∈ E_j → (G' idx ω).Adj u.1 v.1} ≤
          P.real {ω | V_j ⊆ nonIsolatedVerts (G idx ω)} := by
        have h1 := measureReal_mono hsub_V (measure_ne_top P _)
        have h2 : P.real {ω | V_j ⊆ nonIsolatedVerts (G' idx ω)} =
            P.real {ω | V_j ⊆ nonIsolatedVerts (G idx ω)} := by
          rw [measureReal_def, measureReal_def]; congr 1
          exact measure_congr ((hG'_ae idx).mono fun ω hω ↦ by simp [hω])
        exact h1.trans_eq h2
      rw [probReal_subset_nonIsolatedVerts_eq (hSymm idx) V_j] at hmeas_le
      have hv_ge : E_j.card + 1 ≤ V_j.card :=
        edge_card_add_one_le_incidentVerts U T.2 (edgeFiber_subset g.1 j)
          (edgeFiber_nonempty_of_surjective g.2 j)
      have hv_le_k : V_j.card ≤ k := by
        calc V_j.card = (incidentVertsU E_j).card := card_incidentVerts_eq U E_j
          _ ≤ Fintype.card ↥U := (incidentVertsU E_j).card_le_univ
          _ = k := hU_card
      have hv_le_n : V_j.card ≤ n := hv_le_k.trans hkn
      have hpt (ω : Ω) :
          ((nonIsolatedCount (G idx ω)).descFactorial V_j.card : ℝ) /
              (n.descFactorial V_j.card : ℝ) ≤
            (nonIsolatedCount (G idx ω) : ℝ) ^ (E_j.card + 1) / (n : ℝ) ^ (E_j.card + 1) := by
        have hXn : nonIsolatedCount (G idx ω) ≤ n := by
          simpa only [Fintype.card_fin] using nonIsolatedCount_le_card (G idx ω)
        have h1 := descFactorial_div_le_of_le hXn hv_ge hv_le_n
        have h2 := descFactorial_div_le_pow_div hXn (by omega : E_j.card + 1 ≤ n) (by omega)
        exact (h1.trans h2).trans_eq (div_pow _ _ _)
      have hint_l : Integrable (fun ω ↦
          ((nonIsolatedCount (G idx ω)).descFactorial V_j.card : ℝ) /
            (n.descFactorial V_j.card : ℝ)) P :=
        integrable_of_aemeasurable_simpleGraph (hG idx) fun H ↦
          ((nonIsolatedCount H).descFactorial V_j.card : ℝ) / (n.descFactorial V_j.card : ℝ)
      have hint_r : Integrable (fun ω ↦
          (nonIsolatedCount (G idx ω) : ℝ) ^ (E_j.card + 1) / (n : ℝ) ^ (E_j.card + 1)) P :=
        integrable_of_aemeasurable_simpleGraph (hG idx) fun H ↦
          (nonIsolatedCount H : ℝ) ^ (E_j.card + 1) / (n : ℝ) ^ (E_j.card + 1)
      have hmono_int := integral_mono hint_l hint_r hpt
      simp only [integral_div] at hmono_int
      exact hmeas_le.trans hmono_int
    have hI_bound : ∏ i ∈ I.1, P.real {ω | G' i ω ∈ S_i i} ≤
        ∏ j : Fin r, (∫ ω, (nonIsolatedCount (G (I.1.orderIsoOfFin I.2 j).1 ω) : ℝ) ^
          ((edgeFiber g.1 j).card + 1) ∂P) / (n : ℝ) ^ ((edgeFiber g.1 j).card + 1) := by
      rw [hI_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦ hj_bound j
    have hHc_bound : ∏ i ∈ Finset.univ \ I.1, P.real {ω | G' i ω ∈ S_i i} ≤ Q := by
      rw [hHc_prod]
      exact hQ I.1 (I.2.symm ▸ hr1) (I.2.symm ▸ hrk)
    rw [hprod_prob, hsplit, mul_comm]
    exact mul_le_mul hHc_bound hI_bound (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg) hQ_nn
  have hT_bound (T : Trees) :
      ∑ r ∈ Finset.Icc 1 (k - 1),
        ∑ I : {I : Finset (Fin m) // I.card = r},
          ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
            P.real (coverNoCross T r I g) ≤
        Q * ((k : ℝ) ^ k * (c₁ * Φ)) := by
    have hr_bound (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) :
        ∑ I : {I : Finset (Fin m) // I.card = r},
          ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
            P.real (coverNoCross T r I g) ≤
          Q * ((r : ℝ) ^ (k - 1) * (c₁ * Φ)) := by
      obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
      have hstep1 : ∑ I : {I : Finset (Fin m) // I.card = r},
          ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
            P.real (coverNoCross T r I g) ≤
          Q * ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
            ∑ I : {I : Finset (Fin m) // I.card = r},
              ∏ j : Fin r,
                (∫ ω, (nonIsolatedCount (G (I.1.orderIsoOfFin I.2 j).1 ω) : ℝ) ^
                  ((edgeFiber g.1 j).card + 1) ∂P) /
                (n : ℝ) ^ ((edgeFiber g.1 j).card + 1) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun g _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun I _ ↦ hterm_bound T r I hr1 hrk g
      have hg_bound (g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g}) :
          ∑ I : {I : Finset (Fin m) // I.card = r},
            ∏ j : Fin r,
              (∫ ω, (nonIsolatedCount (G (I.1.orderIsoOfFin I.2 j).1 ω) : ℝ) ^
                ((edgeFiber g.1 j).card + 1) ∂P) /
              (n : ℝ) ^ ((edgeFiber g.1 j).card + 1) ≤
            (c₁ * Φ) ^ r := by
        let w (j : Fin r) (i : Fin m) : ℝ :=
          (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ ((edgeFiber g.1 j).card + 1) ∂P) /
            (n : ℝ) ^ ((edgeFiber g.1 j).card + 1)
        have hw_nn (j : Fin r) (i : Fin m) : 0 ≤ w j i :=
          div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (Nat.cast_nonneg _) _)
        let embI : {I : Finset (Fin m) // I.card = r} → (Fin r → Fin m) :=
          fun I j ↦ (I.1.orderIsoOfFin I.2 j).1
        have hsum_img : ∑ I : {I : Finset (Fin m) // I.card = r}, ∏ j : Fin r, w j (embI I j) =
            ∑ t ∈ Finset.univ.image embI, ∏ j : Fin r, w j (t j) := by
          rw [Finset.sum_image]
          intro I₁ _ I₂ _ h
          exact embI_injective h
        have hsum_all : ∑ t ∈ Finset.univ.image embI, ∏ j : Fin r, w j (t j) ≤
            ∑ t : Fin r → Fin m, ∏ j : Fin r, w j (t j) :=
          Finset.sum_le_univ_sum_of_nonneg fun t ↦ Finset.prod_nonneg fun j _ ↦ hw_nn j (t j)
        have hprod_sum : ∑ t : Fin r → Fin m, ∏ j : Fin r, w j (t j) =
            ∏ j : Fin r, ∑ i : Fin m, w j i :=
          (Fintype.prod_sum fun j i ↦ w j i).symm
        have hfactor (j : Fin r) : ∑ i : Fin m, w j i ≤ c₁ * Φ := by
          let b : ℕ := (edgeFiber g.1 j).card
          have hb1 : 1 ≤ b := Finset.Nonempty.card_pos (edgeFiber_nonempty_of_surjective g.2 j)
          have hbk : b ≤ k - 1 := by
            have h1 : b ≤ T.1.edgeFinset.card := Finset.card_le_card (edgeFiber_subset g.1 j)
            have h2 := T.2.card_edgeFinset
            omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hlog_pos : 0 < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hsum_eq : ∑ i : Fin m, w j i = ((m : ℝ) / (n : ℝ) ^ (b + 1)) *
              ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (b + 1) ∂P) := by
            simp only [w, b, ← Finset.sum_div]
            field_simp [hm_pos.ne', (pow_pos hn_pos (b + 1)).ne']
          rw [hsum_eq]
          calc ((m : ℝ) / (n : ℝ) ^ (b + 1)) *
                ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ (b + 1) ∂P)
              ≤ ((m : ℝ) / (n : ℝ) ^ (b + 1)) * ((n : ℝ) ^ b / Real.log (n : ℝ) * Φ) :=
                mul_le_mul_of_nonneg_left (hΦ_moment b hb1 hbk) (by positivity)
            _ = ((m : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) * Φ := by
                rw [pow_succ]; field_simp [hn_pos.ne', hlog_pos.ne']
            _ ≤ c₁ * Φ := by
                refine mul_le_mul_of_nonneg_right ?_ hΦ_nn
                rw [div_le_iff₀ (mul_pos hn_pos hlog_pos)]
                nlinarith [hm_le]
        calc ∑ I : {I : Finset (Fin m) // I.card = r}, ∏ j : Fin r, w j (embI I j)
            ≤ ∏ j : Fin r, ∑ i : Fin m, w j i := hsum_img.trans_le (hsum_all.trans_eq hprod_sum)
          _ ≤ ∏ _ : Fin r, (c₁ * Φ) :=
              Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hw_nn j i)
                fun j _ ↦ hfactor j
          _ = (c₁ * Φ) ^ r := by simp
      have hc₁Φ_pow : (c₁ * Φ) ^ r ≤ c₁ * Φ :=
        pow_le_of_le_one (mul_nonneg hc₁.le hΦ_nn) hc₁Φ (by omega)
      have hcard_g : (Fintype.card {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g} : ℝ) ≤
          (r : ℝ) ^ (k - 1) := by
        have hT_edges : T.1.edgeFinset.card = k - 1 := by
          have := T.2.card_edgeFinset
          omega
        have h1 : Fintype.card {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g} ≤
            Fintype.card (↥T.1.edgeFinset → Fin r) := Fintype.card_subtype_le _
        have h2 : Fintype.card (↥T.1.edgeFinset → Fin r) = r ^ (k - 1) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hT_edges]
        exact_mod_cast h1.trans h2.le
      have hsum_g : ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
            ∑ I : {I : Finset (Fin m) // I.card = r},
              ∏ j : Fin r,
                (∫ ω, (nonIsolatedCount (G (I.1.orderIsoOfFin I.2 j).1 ω) : ℝ) ^
                  ((edgeFiber g.1 j).card + 1) ∂P) /
                (n : ℝ) ^ ((edgeFiber g.1 j).card + 1) ≤
          (r : ℝ) ^ (k - 1) * (c₁ * Φ) := by
        calc ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g}, _
            ≤ ∑ _ : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
                (c₁ * Φ) := Finset.sum_le_sum fun g _ ↦ (hg_bound g).trans hc₁Φ_pow
          _ = (Fintype.card {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g} : ℝ) *
                (c₁ * Φ) := by simp
          _ ≤ (r : ℝ) ^ (k - 1) * (c₁ * Φ) :=
                mul_le_mul_of_nonneg_right hcard_g (mul_nonneg hc₁.le hΦ_nn)
      exact hstep1.trans (mul_le_mul_of_nonneg_left hsum_g hQ_nn)
    have hsum_r : ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) ^ (k - 1) * (c₁ * Φ) ≤
        (k : ℝ) ^ k * (c₁ * Φ) := by
      have h1 : ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) ^ (k - 1) * (c₁ * Φ) ≤
          ∑ _ ∈ Finset.Icc 1 (k - 1), (k : ℝ) ^ (k - 1) * (c₁ * Φ) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrk : (r : ℝ) ≤ (k : ℝ) := by
          have := (Finset.mem_Icc.mp hr).2
          exact_mod_cast (by omega : r ≤ k)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg r) hrk _) (mul_nonneg hc₁.le hΦ_nn)
      have h2 : ∑ _ ∈ Finset.Icc 1 (k - 1), (k : ℝ) ^ (k - 1) * (c₁ * Φ) =
          ((k - 1 : ℕ) : ℝ) * ((k : ℝ) ^ (k - 1) * (c₁ * Φ)) := by
        simp [Nat.card_Icc]
      have h3 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have h4 : (k : ℝ) * (k : ℝ) ^ (k - 1) = (k : ℝ) ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      calc ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) ^ (k - 1) * (c₁ * Φ)
          ≤ ((k - 1 : ℕ) : ℝ) * ((k : ℝ) ^ (k - 1) * (c₁ * Φ)) := h1.trans_eq h2
        _ ≤ (k : ℝ) * ((k : ℝ) ^ (k - 1) * (c₁ * Φ)) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _)
              (mul_nonneg hc₁.le hΦ_nn))
        _ = (k : ℝ) ^ k * (c₁ * Φ) := by rw [← mul_assoc, h4]
    calc ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ I : {I : Finset (Fin m) // I.card = r},
            ∑ g : {g : ↥T.1.edgeFinset → Fin r // Function.Surjective g},
              P.real (coverNoCross T r I g)
        ≤ ∑ r ∈ Finset.Icc 1 (k - 1), Q * ((r : ℝ) ^ (k - 1) * (c₁ * Φ)) :=
          Finset.sum_le_sum fun r hr ↦ hr_bound r hr
      _ = Q * ∑ r ∈ Finset.Icc 1 (k - 1), (r : ℝ) ^ (k - 1) * (c₁ * Φ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Q * ((k : ℝ) ^ k * (c₁ * Φ)) := mul_le_mul_of_nonneg_left hsum_r hQ_nn
  have hcard_trees : (Fintype.card Trees : ℝ) = (k : ℝ) ^ (k - 2) := by
    have hcay := SimpleGraph.fintypeCard_isTree ↥U
    rw [hU_card] at hcay
    exact_mod_cast hcay
  have hpow_merge : (k : ℝ) ^ (k - 2) * (k : ℝ) ^ k = (k : ℝ) ^ (2 * k - 2) := by
    rw [← pow_add]; congr 1; omega
  calc P.real {ω | IsComponentSet (unionGraph (G' · ω)) U}
      ≤ ∑ T : Trees, (Q * ((k : ℝ) ^ k * (c₁ * Φ))) :=
        hunion_bound.trans (Finset.sum_le_sum fun T _ ↦ hT_bound T)
    _ = (Fintype.card Trees : ℝ) * (Q * ((k : ℝ) ^ k * (c₁ * Φ))) := by simp
    _ = Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * Φ)) := by
        rw [hcard_trees]; rw [← mul_assoc, mul_comm ((k : ℝ) ^ (k - 2)) Q, mul_assoc,
          ← mul_assoc ((k : ℝ) ^ (k - 2)), hpow_merge]

end CombinatorialAndTreeHelpers

/-! ### 2. Adaptive Small-Component Cutoff and Asymptotic Bound (`S_0 → 0`) -/

section SmallComponentAsymptotics

/-- Partial sum `∑_{k=2}^K exp(k(2c_1 + c_2)) k^{2k-2} / k!` appearing in `S_0`. -/
noncomputable def smallCompPrefixSum (c₁ c₂ : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 K,
    Real.exp ((k : ℝ) * (2 * c₁ + c₂)) * (k : ℝ) ^ (2 * k - 2) / (Nat.factorial k : ℝ)

/-- Definitional unfolding of `smallCompPrefixSum`. -/
theorem smallCompPrefixSum_def (c₁ c₂ : ℝ) (K : ℕ) :
    smallCompPrefixSum c₁ c₂ K =
      ∑ k ∈ Finset.Icc 2 K,
        Real.exp ((k : ℝ) * (2 * c₁ + c₂)) * (k : ℝ) ^ (2 * k - 2) / (Nat.factorial k : ℝ) := (rfl)

/-- Nonnegativity of `smallCompPrefixSum`. -/
theorem smallCompPrefixSum_nonneg (c₁ c₂ : ℝ) (K : ℕ) : 0 ≤ smallCompPrefixSum c₁ c₂ K := by
  rw [smallCompPrefixSum_def]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg k) _))
    (Nat.cast_nonneg _)

/-- Adaptive truncation threshold `\varphi_n` choosing the largest `K ≤ min(ln n, φ_N^{-1/4})`
satisfying `smallCompPrefixSum c₁ c₂ K ≤ φ_N^{-1/2}`. -/
noncomputable def smallCompCutoff (n : ℕ → ℕ) (φ : ℕ → ℝ) (c₁ c₂ : ℝ) (N : ℕ) : ℕ :=
  let cap : ℕ := Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))))
  let S : Finset ℕ := (Finset.range (cap + 1)).filter fun K ↦
    smallCompPrefixSum c₁ c₂ K ≤ (φ N) ^ (-(1 / 2 : ℝ))
  if h : S.Nonempty then S.max' h else 0

/-- Definitional unfolding of `smallCompCutoff`. -/
theorem smallCompCutoff_def (n : ℕ → ℕ) (φ : ℕ → ℝ) (c₁ c₂ : ℝ) (N : ℕ) :
    smallCompCutoff n φ c₁ c₂ N =
      let cap : ℕ := Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))))
      let S : Finset ℕ := (Finset.range (cap + 1)).filter fun K ↦
        smallCompPrefixSum c₁ c₂ K ≤ (φ N) ^ (-(1 / 2 : ℝ))
      if h : S.Nonempty then S.max' h else 0 := (rfl)

private lemma smallCompCutoff_mem_filter (n : ℕ → ℕ) (φ : ℕ → ℝ) (c₁ c₂ : ℝ)
    (hφ_pos : ∀ N, 0 < φ N) (N : ℕ) :
    let cap : ℕ := Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))))
    smallCompCutoff n φ c₁ c₂ N ≤ cap ∧
      smallCompPrefixSum c₁ c₂ (smallCompCutoff n φ c₁ c₂ N) ≤ (φ N) ^ (-(1 / 2 : ℝ)) := by
  set cap : ℕ := Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))))
  set S : Finset ℕ := (Finset.range (cap + 1)).filter fun K ↦
    smallCompPrefixSum c₁ c₂ K ≤ (φ N) ^ (-(1 / 2 : ℝ))
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
      smallCompPrefixSum_def, Finset.Icc_eq_empty (by norm_num : ¬ 2 ≤ 0), Finset.sum_empty]
    exact (Real.rpow_pos_of_pos (hφ_pos N) _).le
  have hne : S.Nonempty := ⟨0, h0⟩
  have hmax : S.max' hne ∈ S := Finset.max'_mem S hne
  have hmem := Finset.mem_filter.mp hmax
  have hval : smallCompCutoff n φ c₁ c₂ N = S.max' hne := by
    dsimp only [smallCompCutoff]
    exact dite_eq_left_of_eq_true (eq_true hne)
  rw [hval]
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1), hmem.2⟩

/-- `smallCompCutoff n φ c₁ c₂` is bounded above by `Real.log (n N)`. -/
theorem smallCompCutoff_le_log {n : ℕ → ℕ} {φ : ℕ → ℝ} (c₁ c₂ : ℝ) (hφ_pos : ∀ N, 0 < φ N)
    (N : ℕ) :
    (smallCompCutoff n φ c₁ c₂ N : ℝ) ≤ Real.log (n N) := by
  have hmem := (smallCompCutoff_mem_filter n φ c₁ c₂ hφ_pos N).1
  have hmin_nn : 0 ≤ min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))) :=
    le_min (Real.log_natCast_nonneg (n N)) (Real.rpow_pos_of_pos (hφ_pos N) _).le
  have hcast : (smallCompCutoff n φ c₁ c₂ N : ℝ) ≤
      (Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ)))) : ℝ) :=
    Nat.cast_le.mpr hmem
  exact hcast.trans ((Nat.floor_le hmin_nn).trans (min_le_left _ _))

/-- `smallCompCutoff n φ c₁ c₂` is bounded above by `(φ N) ^ (-1/4)`. -/
theorem smallCompCutoff_le_rpow {n : ℕ → ℕ} {φ : ℕ → ℝ} (c₁ c₂ : ℝ) (hφ_pos : ∀ N, 0 < φ N)
    (N : ℕ) :
    (smallCompCutoff n φ c₁ c₂ N : ℝ) ≤ (φ N) ^ (-(1 / 4 : ℝ)) := by
  have hmem := (smallCompCutoff_mem_filter n φ c₁ c₂ hφ_pos N).1
  have hmin_nn : 0 ≤ min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))) :=
    le_min (Real.log_natCast_nonneg (n N)) (Real.rpow_pos_of_pos (hφ_pos N) _).le
  have hcast : (smallCompCutoff n φ c₁ c₂ N : ℝ) ≤
      (Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ)))) : ℝ) :=
    Nat.cast_le.mpr hmem
  exact hcast.trans ((Nat.floor_le hmin_nn).trans (min_le_right _ _))

/-- `smallCompCutoff n φ c₁ c₂ N → ∞` as `N → ∞` whenever `n N → ∞`, `φ N > 0`, and `φ N → 0`. -/
theorem tendsto_smallCompCutoff {n : ℕ → ℕ} {φ : ℕ → ℝ} (c₁ c₂ : ℝ)
    (hn : Tendsto n atTop atTop) (hφ_pos : ∀ N, 0 < φ N) (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    Tendsto (smallCompCutoff n φ c₁ c₂) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hlog_top : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hinv_top : Tendsto (fun N ↦ (φ N)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hφ_lim (Eventually.of_forall hφ_pos))
  have hrpow_quarter : Tendsto (fun N ↦ (φ N) ^ (-(1 / 4 : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun N ↦ ((φ N)⁻¹) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hinv_top
    refine h1.congr fun N ↦ ?_
    rw [Real.inv_rpow (hφ_pos N).le, ← Real.rpow_neg (hφ_pos N).le]
  have hrpow_half : Tendsto (fun N ↦ (φ N) ^ (-(1 / 2 : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun N ↦ ((φ N)⁻¹) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv_top
    refine h1.congr fun N ↦ ?_
    rw [Real.inv_rpow (hφ_pos N).le, ← Real.rpow_neg (hφ_pos N).le]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((hlog_top.eventually_ge_atTop (M : ℝ)).and
      (hrpow_quarter.eventually_ge_atTop (M : ℝ))).and
      (hrpow_half.eventually_ge_atTop (smallCompPrefixSum c₁ c₂ M)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨hlog_M, hrpow_M⟩, hsum_M⟩ := hN₀ N hN
  have hmin_M : (M : ℝ) ≤ min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))) :=
    le_min hlog_M hrpow_M
  have hM_lt : M < Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ)))) + 1 :=
    Nat.lt_succ_of_le (Nat.le_floor hmin_M)
  set cap : ℕ := Nat.floor (min (Real.log (n N)) ((φ N) ^ (-(1 / 4 : ℝ))))
  set S : Finset ℕ := (Finset.range (cap + 1)).filter fun K ↦
    smallCompPrefixSum c₁ c₂ K ≤ (φ N) ^ (-(1 / 2 : ℝ))
  have hM_mem : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM_lt, hsum_M⟩
  have hne : S.Nonempty := ⟨M, hM_mem⟩
  have hval : smallCompCutoff n φ c₁ c₂ N = S.max' hne := by
    dsimp only [smallCompCutoff]
    exact dite_eq_left_of_eq_true (eq_true hne)
  rw [hval]
  exact Finset.le_max' S M hM_mem

/-- `φ N * smallCompPrefixSum c₁ c₂ (smallCompCutoff n φ c₁ c₂ N) → 0` as `N → ∞`. -/
theorem tendsto_mul_smallCompPrefixSum {n : ℕ → ℕ} {φ : ℕ → ℝ} (c₁ c₂ : ℝ)
    (hφ_pos : ∀ N, 0 < φ N) (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    Tendsto (fun N ↦ φ N * smallCompPrefixSum c₁ c₂ (smallCompCutoff n φ c₁ c₂ N))
      atTop (𝓝 0) := by
  have hhalf : Tendsto (fun N ↦ (φ N) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Function.comp_def] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp hφ_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
    (Eventually.of_forall fun N ↦ mul_nonneg (hφ_pos N).le (smallCompPrefixSum_nonneg c₁ c₂ _))
    (Eventually.of_forall fun N ↦ ?_)
  have hmem := (smallCompCutoff_mem_filter n φ c₁ c₂ hφ_pos N).2
  calc φ N * smallCompPrefixSum c₁ c₂ (smallCompCutoff n φ c₁ c₂ N)
      ≤ φ N * (φ N) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hmem (hφ_pos N).le
    _ = (φ N) ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (φ N)]
        rw [← Real.rpow_add (hφ_pos N)]; norm_num

/-- Asymptotic vanishing of the small-component sum `S_0` (`2 ≤ k ≤ smallCompCutoff ... N`). -/
theorem tendsto_sum_smallComponents {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hm_le : ∀ᶠ N in atTop, (m N : ℝ) ≤ c₁ * n N * Real.log (n N))
    (hlam_le : ∀ᶠ N in atTop, lambdaVal (n N) (m N) (P N) (G N) 0 ≤ c₂)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    {φ : ℕ → ℝ} (hφ_pos : ∀ N, 0 < φ N) (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hφ_ev : ∀ᶠ N in atTop,
      (∀ b : ℕ, 1 ≤ b → (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ (b + 1) ∂(P N) ≤
        (n N : ℝ) ^ b / Real.log (n N) * φ N) ∧
      (∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤
        (n N : ℝ) ^ 2 * φ N)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.Icc 2 (smallCompCutoff n φ c₁ c₂ N),
      ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}) atTop (𝓝 0) := by
  let K₀ := smallCompCutoff n φ c₁ c₂
  have hq := qBounds_subset hSymm hn hm hUI (β := (1 / 2 : ℝ)) (by norm_num) hφ_pos
    (hφ_ev.mono fun _ h ↦ h.2)
  have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hlog_sqrt : ∀ᶠ N in atTop, Real.log (n N) ≤ (n N : ℝ) ^ (1 / 2 : ℝ) := by
    have hev : ∀ᶠ N in atTop, ‖Real.log (n N)‖ ≤ 1 * ‖(n N : ℝ) ^ (1 / 2 : ℝ)‖ :=
      (tendsto_natCast_atTop_atTop.comp hn).eventually (hlog_o.bound (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev, hn.eventually_ge_atTop 2] with N hN hn2
    have hnR : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
    have hlog_nn : 0 ≤ Real.log (n N) := Real.log_nonneg (by linarith)
    have hrpow_nn : 0 ≤ (n N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn, one_mul] at hN
    exact hN
  have hlog_le_self : ∀ᶠ N in atTop, Real.log (n N) ≤ (n N : ℝ) := by
    filter_upwards [hn.eventually_ge_atTop 2] with N hn2
    have hnR : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc₁φ_small : ∀ᶠ N in atTop, c₁ * φ N ≤ 1 := by
    have hmul : Tendsto (fun N ↦ c₁ * φ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_lim.const_mul c₁
    exact hmul.eventually (Iic_mem_nhds zero_lt_one)
  have hupper_lim : Tendsto (fun N ↦
      (c₁ * Real.exp 1) * (φ N * smallCompPrefixSum c₁ c₂ (K₀ N))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_mul_smallCompPrefixSum c₁ c₂ hφ_pos hφ_lim).const_mul (c₁ * Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop 2, hm.eventually_ge_atTop 1, hm_le, hlam_le, hφ_ev,
    hq, hlog_sqrt, hlog_le_self, hc₁φ_small] with
    N hn2 hm1 hmN hlamN hφN hqN hsqrtN hlognN hc₁φN
  have hk0_log : (K₀ N : ℝ) ≤ Real.log (n N) :=
    smallCompCutoff_le_log c₁ c₂ hφ_pos N
  have hk0_rpow : (K₀ N : ℝ) ≤ (φ N) ^ (-(1 / 4 : ℝ)) :=
    smallCompCutoff_le_rpow c₁ c₂ hφ_pos N
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
  calc ∑ k ∈ Finset.Icc 2 (K₀ N),
        ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
      ≤ ∑ k ∈ Finset.Icc 2 (K₀ N),
          (c₁ * Real.exp 1) * (φ N * (Real.exp ((k : ℝ) * (2 * c₁ + c₂)) *
            (k : ℝ) ^ (2 * k - 2) / (Nat.factorial k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
        have hkR_le_K : (k : ℝ) ≤ (K₀ N : ℝ) := Nat.cast_le.mpr hkK
        have hkR_le_log : (k : ℝ) ≤ Real.log (n N) := hkR_le_K.trans hk0_log
        have hkR_le_sqrt : (k : ℝ) ≤ (n N : ℝ) ^ (1 / 2 : ℝ) := hkR_le_log.trans hsqrtN
        have hkn : k ≤ n N := by exact_mod_cast hkR_le_log.trans hlognN
        let Q : ℝ := Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
          (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N)) + 1)
        have hQ_ev (U : Finset (Fin (n N))) (hU : U.card = k) :
            ∀ I : Finset (Fin (m N)), 1 ≤ I.card → I.card ≤ k - 1 →
              ∏ i ∈ Finset.univ \ I, qNonConnect (n N) (P N) (G N) U i ≤ Q := by
          intro I _ _
          have hH_card : (m N : ℝ) - (φ N) ^ (-(1 / 4 : ℝ)) ≤
              ((Finset.univ \ I).card : ℝ) := by
            have hI_le_m : I.card ≤ m N := by simpa using I.card_le_univ
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
              Fintype.card_fin, Nat.cast_sub hI_le_m]
            have hI_le_rpow : (I.card : ℝ) ≤ (φ N) ^ (-(1 / 4 : ℝ)) := by
              have h1 : (I.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : I.card ≤ k)
              exact h1.trans (hkR_le_K.trans hk0_rpow)
            linarith
          have hkφ : (k : ℝ) * (φ N) ^ (1 / 4 : ℝ) ≤ 1 := by
            calc (k : ℝ) * (φ N) ^ (1 / 4 : ℝ)
                ≤ (φ N) ^ (-(1 / 4 : ℝ)) * (φ N) ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right (hkR_le_K.trans hk0_rpow)
                    (Real.rpow_pos_of_pos (hφ_pos N) _).le
              _ = 1 := by
                  rw [← Real.rpow_add (hφ_pos N)]; norm_num
          have hqb := hqN k (by omega) hkR_le_sqrt U hU (Finset.univ \ I) hH_card
          refine hqb.trans (Real.exp_le_exp.mpr ?_)
          linarith
        have hU_bound (U : Finset (Fin (n N)))
            (hU : U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k) :
            (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
              Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N)) :=
          probReal_isComponentSet_tree_le hn2 hm1 hk2 hkn (hIndep N) (hSymm N) U
            (Finset.mem_powersetCard.mp hU).2 hc₁ (hφ_pos N).le hc₁φN hmN
            (fun b hb1 _ ↦ hφN.1 b hb1) (Real.exp_pos _).le
            (hQ_ev U (Finset.mem_powersetCard.mp hU).2)
        have hsum_U : ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
              (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
            ((n N).choose k : ℝ) * (Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N))) := by
          calc ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
                (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
              ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
                  Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N)) :=
                Finset.sum_le_sum fun U hU ↦ hU_bound U hU
            _ = ((n N).choose k : ℝ) * (Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N))) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
        have hch : ((n N).choose k : ℝ) ≤
            Real.exp ((k : ℝ) * Real.log (n N)) / (Nat.factorial k : ℝ) := by
          refine (choose_le_pow_div_factorial (n N) k).trans_eq ?_
          conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
        have hexp_comb : Real.exp ((k : ℝ) * Real.log (n N)) * Q ≤
            Real.exp 1 * Real.exp ((k : ℝ) * (2 * c₁ + c₂)) := by
          rw [← Real.exp_add]
          have h1e : Real.exp 1 * Real.exp ((k : ℝ) * (2 * c₁ + c₂)) =
              Real.exp (1 + (k : ℝ) * (2 * c₁ + c₂)) := (Real.exp_add _ _).symm
          rw [h1e]
          refine Real.exp_le_exp.mpr ?_
          have hm_div : (m N : ℝ) / ((n N : ℝ) * Real.log (n N)) ≤ c₁ := by
            rw [div_le_iff₀ (mul_pos hn_pos hlog_pos)]
            linarith [hmN]
          have hident : (k : ℝ) * Real.log (n N) + (-(k : ℝ) * ((m N : ℝ) / n N) *
              (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N)) + 1) =
              1 + (k : ℝ) * (lambdaVal (n N) (m N) (P N) (G N) 0 +
                2 * ((m N : ℝ) / ((n N : ℝ) * Real.log (n N)))) := by
            rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero]
            field_simp [hn_pos.ne', hlog_pos.ne']; ring
          rw [hident]
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [hlamN, hm_div]
        have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hrest_nn : 0 ≤ (k : ℝ) ^ (2 * k - 2) * (c₁ * φ N) :=
          mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (mul_nonneg hc₁.le (hφ_pos N).le)
        calc ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
              (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
            ≤ (Real.exp ((k : ℝ) * Real.log (n N)) / (Nat.factorial k : ℝ)) *
                (Q * ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N))) :=
              hsum_U.trans (mul_le_mul_of_nonneg_right hch
                (mul_nonneg (Real.exp_pos _).le hrest_nn))
          _ = (Real.exp ((k : ℝ) * Real.log (n N)) * Q) *
                ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N) / (Nat.factorial k : ℝ)) := by ring
          _ ≤ (Real.exp 1 * Real.exp ((k : ℝ) * (2 * c₁ + c₂))) *
                ((k : ℝ) ^ (2 * k - 2) * (c₁ * φ N) / (Nat.factorial k : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp_comb (div_nonneg hrest_nn hfac_pos.le)
          _ = (c₁ * Real.exp 1) * (φ N * (Real.exp ((k : ℝ) * (2 * c₁ + c₂)) *
                (k : ℝ) ^ (2 * k - 2) / (Nat.factorial k : ℝ))) := by ring
    _ = (c₁ * Real.exp 1) * (φ N * smallCompPrefixSum c₁ c₂ (K₀ N)) := by
        rw [smallCompPrefixSum_def, Finset.mul_sum, Finset.mul_sum]

end SmallComponentAsymptotics

end Papers.arxiv_2602_02166

end
