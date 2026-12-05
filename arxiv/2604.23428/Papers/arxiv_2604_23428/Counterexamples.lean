module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23428.Defs
public import Papers.arxiv_2604_23428.ExtremalGraphs
public import PaperLib.RingTheory.ReesAlgebra.BrodmannStability
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Source Statement Discrepancies (`arXiv:2604.23428`)

Counterexamples refuting literal source discrepancies in *Associated primes of powers of
closed neighborhood ideals and diameters of graphs* (`arXiv:2604.23428`, Ha Thi Thu Hien and
Thanh Vu). See `Papers/arxiv_2604_23428/README.md` (and `CounterexamplesSteps` for Step 4 and
edge-ideal counterexamples).

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `triangleEdgeIdeal_eq_edgeIdeal_top`, `not_lem_quotient_literal`,
  `not_lem_quotient_literal_monomial`, `not_lem_quotient_literal_closedNeighborhoodIdeal`,
  `not_connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq`
- `not_extremeGraph_diam_eq_seven_t_sub_eight`
- `not_thm_diam_step3_dist_le_sub_one`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`): Lemma 2.1 (`\label{lem_quotient}`,
  L305--307), L298 disconnected `t = 2` remark, L309 prose diameter, and Theorem 1.2 Step 3
  (L510--522).

## Formalization notes

All items formalize concrete counterexamples to the localized discrepancies recorded in
`Papers/arxiv_2604_23428/README.md`.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

private lemma finset_sum_single_one_apply {α : Type*} [DecidableEq α] (U : Finset α) (v : α) :
    (U.sum fun z ↦ Finsupp.single z (1 : ℕ)) v = if v ∈ U then 1 else 0 := by
  rw [Finset.sum_apply']; split_ifs with hv
  · rw [Finset.sum_eq_single v (fun _ _ h ↦ Finsupp.single_eq_of_ne h.symm) (absurd hv),
      Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun _ hz ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hv hz)

private lemma sum_finsupp_apply_le {ι V : Type*} [Fintype ι] {f : ι → V →₀ ℕ} {α : V →₀ ℕ}
    (hfle : ∑ j, f j ≤ α) (z : V) : ∑ j, f j z ≤ α z := by rw [← Finset.sum_apply']; exact hfle z

private lemma isSquarefreeMonomialIdeal_edgeIdeal {V : Type*} (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) : MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) :=
  SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R G ▸
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _

private lemma idealOfVars_mem_assPrimes_pow {V : Type*} [Finite V] {J : Ideal (MvPolynomial V ℚ)}
    (hJ : MvPolynomial.IsSquarefreeMonomialIdeal J) {t : ℕ} (_ : 2 ≤ t) (U : Finset V)
    (hcol : (J ^ t).colon ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial V ℚ)) =
      MvPolynomial.idealOfVars V ℚ) :
    MvPolynomial.idealOfVars V ℚ ∈
      associatedPrimes (MvPolynomial V ℚ) (MvPolynomial V ℚ ⧸ J ^ t) := by
  classical
  rw [← MvPolynomial.coordVarIdeal_univ ℚ (ι := V),
    hJ.isAssociatedPrime_coordVarIdeal_pow_iff t Set.univ, MvPolynomial.coordVarIdeal_univ]
  exact ⟨U.sum fun v ↦ Finsupp.single v 1, fun v _ ↦ by
      rw [finset_sum_single_one_apply]; split_ifs <;> omega,
    by rwa [← MvPolynomial.squarefreeMonomial_eq_monomial]⟩

private lemma fin3_prod_cc_data {k : ℕ} {G : SimpleGraph (Fin 3 × Fin k)}
    {W : Set (Fin 3 × Fin k)} (c₀ : Fin k) (hc₀ : ∀ i : Fin 3, (i, c₀) ∈ W)
    (hadj : ∀ x ∈ W, ∀ y, G.Adj x y → y.1 = x.1) (hreach : ∀ (i : Fin 3) (c : Fin k)
      (hc : (i, c) ∈ W), (G.induce W).Reachable ⟨(i, c₀), hc₀ i⟩ ⟨(i, c), hc⟩) :
    ∃ e : (G.induce W).ConnectedComponent ≃ Fin 3, Nat.card (G.induce W).ConnectedComponent = 3 ∧
      (∀ i : Fin 3, (i, c₀) ∈ Subtype.val '' (e.symm i).supp) ∧
      ∀ (i : Fin 3) {u : Fin 3 × Fin k},
        u ∈ Subtype.val '' (e.symm i).supp → u.1 = i ∧ u ∈ W := by
  have hwalk : ∀ {x y : ↥W}, (G.induce W).Walk x y → x.1.1 = y.1.1 := fun p ↦ by
    induction p with | nil => rfl | @cons a _ _ h _ ih => exact (hadj a.1 a.2 _ h).symm.trans ih
  let e : (G.induce W).ConnectedComponent ≃ Fin 3 :=
    ⟨ConnectedComponent.lift (fun x ↦ x.1.1) fun _ _ p _ ↦ hwalk p,
     fun i ↦ (G.induce W).connectedComponentMk ⟨(i, c₀), hc₀ i⟩,
     ConnectedComponent.ind fun ⟨⟨i, c⟩, hc⟩ ↦ ConnectedComponent.sound (hreach i c hc),
     fun _ ↦ rfl⟩
  refine ⟨e, by rw [Nat.card_congr e, Nat.card_fin], fun i ↦ ⟨⟨(i, c₀), hc₀ i⟩,
    (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩, ?_⟩
  rintro i u ⟨⟨w, hw⟩, hmem, rfl⟩; rw [ConnectedComponent.mem_supp_iff] at hmem
  dsimp only [e] at hmem; exact ⟨hwalk (ConnectedComponent.eq.mp hmem).some, hw⟩

private def extremeUnitCoreFinset : Finset (Fin 12) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
private def extremeUnitInnerFinset : Finset (Fin 12) := {2, 3, 4, 5, 6, 7, 8, 9}
private def euAdjB (x y : Fin 12) : Bool := match x.val with
  | 0 => y.val == 1 | 1 => y.val == 0 || y.val == 2 || y.val == 4
  | 2 => y.val == 1 || y.val == 3 || y.val == 7 | 3 => y.val == 2 || y.val == 5 || y.val == 9
  | 4 => y.val == 1 || y.val == 5 || y.val == 8 | 5 => y.val == 3 || y.val == 4 || y.val == 6
  | 6 => y.val == 5 || y.val == 7 || y.val == 10 | 7 => y.val == 2 || y.val == 6 || y.val == 8
  | 8 => y.val == 4 || y.val == 7 || y.val == 9 | 9 => y.val == 3 || y.val == 8 || y.val == 10
  | 10 => y.val == 6 || y.val == 9 || y.val == 11 | _ => y.val == 10
private def euCNB (x w : Fin 12) : Bool := w == x || euAdjB x w
private lemma extremeUnitGraph_adj_iff_euAdjB (x y : Fin 12) :
    extremeUnitGraph.Adj x y ↔ euAdjB x y = true :=
  (by intro a; fin_cases a <;> decide : ∀ a b : Fin 12,
    s(a, b) ∈ extremeUnitEdges ↔ euAdjB a b = true) x y
private lemma mem_closedNeighborSet_euCNB (x w : Fin 12) :
    w ∈ extremeUnitGraph.closedNeighborSet x ↔ euCNB x w = true := by
  rw [mem_closedNeighborSet, extremeUnitGraph_adj_iff_euAdjB]; simp [euCNB, beq_iff_eq]
private lemma extremeUnitGraph_closedNeighborSet_subset_core_iff (c : Fin 12) :
    extremeUnitGraph.closedNeighborSet c ⊆ (extremeUnitCoreFinset : Set (Fin 12)) ↔
      c ∈ extremeUnitInnerFinset := by
  simp_rw [Set.subset_def, Finset.mem_coe, mem_closedNeighborSet_euCNB]
  exact (by decide : ∀ x : Fin 12, (∀ w, euCNB x w = true → w ∈ extremeUnitCoreFinset) ↔
    x ∈ extremeUnitInnerFinset) c
private lemma extremeUnitGraph_inner_closedNeighbor_inter_nonempty {c₁ c₂ : Fin 12}
    (hc₁ : c₁ ∈ extremeUnitInnerFinset) (hc₂ : c₂ ∈ extremeUnitInnerFinset) :
    ∃ w : Fin 12, w ∈ extremeUnitGraph.closedNeighborSet c₁ ∧
      w ∈ extremeUnitGraph.closedNeighborSet c₂ := by
  simp_rw [mem_closedNeighborSet_euCNB]
  exact (by intro a; fin_cases a <;> decide : ∀ a ∈ extremeUnitInnerFinset, ∀ b ∈
    extremeUnitInnerFinset, ∃ w : Fin 12, euCNB a w = true ∧ euCNB b w = true) c₁ hc₁ c₂ hc₂

/-! ### 1. Missing Power Exponent in the Associated-Prime Colon Criterion -/
section QuotIdealDisproof

/-- The triangle edge ideal `(X₀ X₁, X₁ X₂, X₀ X₂)` in `ℚ[X₀, X₁, X₂]` coincides with
`(⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ`. -/
theorem triangleEdgeIdeal_eq_edgeIdeal_top :
    Ideal.triangleEdgeIdeal = (⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ := by
  rw [Ideal.triangleEdgeIdeal_def, edgeIdeal_top_fin_three]
  congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma not_exists_colon_triangleEdgeIdeal :
    ¬ ∃ f : MvPolynomial (Fin 3) ℚ, Ideal.triangleEdgeIdeal.colon
        ({f} : Set (MvPolynomial (Fin 3) ℚ)) = MvPolynomial.idealOfVars (Fin 3) ℚ := by
  rintro ⟨f, hf⟩; apply Ideal.idealOfVars_notMem_associatedPrimes_triangleEdgeIdeal
  rw [pow_one, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨MvPolynomial.isPrime_idealOfVars _ ℚ, Ideal.Quotient.mk _ f, ?_⟩
  ext p; rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.mk_eq_mk,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
    ← hf, Submodule.mem_colon_singleton, smul_eq_mul]

/-- Disproof of the literal colon-ideal characterization omitting `^ t` on `triangleEdgeIdeal`. -/
theorem not_lem_quotient_literal :
    ¬ ∀ {V k : Type} [Field k] [Finite V] (J : Ideal (MvPolynomial V k)) (t : ℕ),
      2 ≤ t → MvPolynomial.IsSquarefreeMonomialIdeal J →
      (MvPolynomial.idealOfVars V k ∈
          associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t) ↔
        ∃ f : MvPolynomial V k,
          J.colon ({f} : Set (MvPolynomial V k)) = MvPolynomial.idealOfVars V k) := fun h ↦
  not_exists_colon_triangleEdgeIdeal ((h Ideal.triangleEdgeIdeal 2 le_rfl
    (triangleEdgeIdeal_eq_edgeIdeal_top ▸ isSquarefreeMonomialIdeal_edgeIdeal ℚ _)).mp
    Ideal.idealOfVars_mem_associatedPrimes_triangleEdgeIdeal_sq)

/-- Monomial-restricted disproof of the literal colon-ideal characterization omitting `^ t`. -/
theorem not_lem_quotient_literal_monomial :
    ¬ ∀ {V k : Type} [Field k] [Finite V] (J : Ideal (MvPolynomial V k)) (t : ℕ),
      2 ≤ t → MvPolynomial.IsSquarefreeMonomialIdeal J →
      (MvPolynomial.idealOfVars V k ∈
          associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t) ↔
        ∃ α : V →₀ ℕ, (∀ v : V, α v < t) ∧
          J.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
            MvPolynomial.idealOfVars V k) := fun h ↦
  let ⟨α, _, hcol⟩ := (h Ideal.triangleEdgeIdeal 2 le_rfl
    (triangleEdgeIdeal_eq_edgeIdeal_top ▸ isSquarefreeMonomialIdeal_edgeIdeal ℚ _)).mp
    Ideal.idealOfVars_mem_associatedPrimes_triangleEdgeIdeal_sq
  not_exists_colon_triangleEdgeIdeal ⟨MvPolynomial.monomial α 1, hcol⟩

private lemma extremeUnitGraph_sq_colon_eq_idealOfVars :
    (extremeUnitGraph.closedNeighborhoodIdeal ℚ ^ 2).colon
        ({MvPolynomial.squarefreeMonomial ℚ extremeUnitCoreFinset} :
          Set (MvPolynomial (Fin 12) ℚ)) =
      MvPolynomial.idealOfVars (Fin 12) ℚ := by
  rw [colon_singleton_squarefreeMonomial_eq_idealOfVars_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v hdisj hsub
    obtain ⟨w, hw1, hw2⟩ := extremeUnitGraph_inner_closedNeighbor_inter_nonempty
      ((extremeUnitGraph_closedNeighborSet_subset_core_iff u).mp (Set.subset_union_left.trans hsub))
      ((extremeUnitGraph_closedNeighborSet_subset_core_iff v).mp
        (Set.subset_union_right.trans hsub))
    exact Set.disjoint_left.mp hdisj hw1 hw2
  · intro i hi
    obtain ⟨u, v, huv1, huv2⟩ :=
      (by intro x; fin_cases x <;> decide : ∀ x ∈ extremeUnitCoreFinset, ∃ u v : Fin 12,
        (∀ w : Fin 12, (euCNB u w = true ∧ euCNB v w = true) ↔ w = x) ∧
        (∀ w : Fin 12, euCNB u w = true ∨ euCNB v w = true → w ∈ extremeUnitCoreFinset)) i hi
    refine ⟨u, v, Set.ext fun w ↦ ?_, fun w hw ↦ ?_⟩
    · simpa only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_closedNeighborSet_euCNB] using
        huv1 w
    · simp only [Set.mem_union, Finset.mem_coe, mem_closedNeighborSet_euCNB] at hw ⊢
      exact huv2 w hw
  · intro j hj
    obtain ⟨u, v, huv1, huv2⟩ :=
      (by intro x; fin_cases x <;> decide : ∀ x : Fin 12, x ∉ extremeUnitCoreFinset →
        ∃ u v : Fin 12, (∀ w : Fin 12, ¬ (euCNB u w = true ∧ euCNB v w = true)) ∧
          (∀ w : Fin 12, euCNB u w = true ∨ euCNB v w = true →
            w = x ∨ w ∈ extremeUnitCoreFinset)) j hj
    refine ⟨u, v, Set.disjoint_left.mpr fun w hw1 hw2 ↦ huv1 w ⟨?_, ?_⟩, fun w hw ↦ ?_⟩
    · exact (mem_closedNeighborSet_euCNB u w).mp hw1
    · exact (mem_closedNeighborSet_euCNB v w).mp hw2
    · simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe,
        mem_closedNeighborSet_euCNB] at hw ⊢
      exact huv2 w hw

private lemma not_exists_colon_extremeUnitGraph :
    ¬ ∃ f : MvPolynomial (Fin 12) ℚ,
      (extremeUnitGraph.closedNeighborhoodIdeal ℚ).colon
          ({f} : Set (MvPolynomial (Fin 12) ℚ)) =
        MvPolynomial.idealOfVars (Fin 12) ℚ := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨hfnot, hX⟩ :=
    (colon_singleton_eq_idealOfVars_iff
      (extremeUnitGraph.isMonomialIdeal_closedNeighborhoodIdeal ℚ)).mp hf
  rw [(extremeUnitGraph.isMonomialIdeal_closedNeighborhoodIdeal ℚ).mem_iff] at hfnot
  push Not at hfnot
  obtain ⟨m, hm_supp, hm_not⟩ := hfnot
  rw [← MvPolynomial.mem_monomialUpperSet_iff,
    mem_monomialUpperSet_closedNeighborhoodIdeal_iff] at hm_not
  push Not at hm_not
  have hnot (u : Fin 12) : ∃ w : Fin 12, euCNB u w = true ∧ ¬ (1 ≤ m w) := by
    obtain ⟨w, hw, h0⟩ := hm_not u
    exact ⟨w, (mem_closedNeighborSet_euCNB u w).mp hw, by omega⟩
  have hstep (v : Fin 12) :
      ∃ u : Fin 12, ∀ w : Fin 12, euCNB u w = true → w = v ∨ 1 ≤ m w := by
    have hsupp : Finsupp.single v 1 + m ∈ (MvPolynomial.X v * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.X,
        MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hm_supp
    have hmon := (extremeUnitGraph.isMonomialIdeal_closedNeighborhoodIdeal ℚ).mem_iff.mp
      (hX v) (Finsupp.single v 1 + m) hsupp
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      mem_monomialUpperSet_closedNeighborhoodIdeal_iff] at hmon
    obtain ⟨u, hu⟩ := hmon
    refine ⟨u, fun w hw ↦ ?_⟩
    have h1 := hu w ((mem_closedNeighborSet_euCNB u w).mpr hw)
    rw [Finsupp.add_apply, Finsupp.single_apply] at h1
    by_cases hwv : w = v
    · exact Or.inl hwv
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hwv, zero_add] at h1
      exact Or.inr h1
  have hno_inner (v : Fin 12) (hv : ∀ w : Fin 12, euCNB v w = true → 1 ≤ m w) : False := by
    obtain ⟨w, hw, hmw⟩ := hnot v
    exact hmw (hv w hw)
  have hm_of {u v w : Fin 12} (hu : ∀ z : Fin 12, euCNB u z = true → z = v ∨ 1 ≤ m z)
      (hw : euCNB u w = true) (hwv : w ≠ v) : 1 ≤ m w :=
    (hu w hw).resolve_left hwv
  have h11 : 1 ≤ m 10 ∧ ¬ (1 ≤ m 11) := by
    obtain ⟨u, hu⟩ := hstep 11
    have hu11 : euCNB u 11 = true := by
      obtain ⟨w, hw, hmw⟩ := hnot u
      rcases hu w hw with rfl | h1
      · exact hw
      · exact False.elim (hmw h1)
    have hu10 : euCNB u 10 = true :=
      (by decide : ∀ x : Fin 12, euCNB x 11 = true → euCNB x 10 = true) u hu11
    have hm10 : 1 ≤ m 10 := hm_of hu hu10 (by decide)
    exact ⟨hm10, fun hm11 ↦ hno_inner 11 fun w hw ↦ by
      rcases (by decide : ∀ w : Fin 12, euCNB 11 w = true → w = 10 ∨ w = 11) w hw with
        rfl | rfl <;> assumption⟩
  obtain ⟨u10, hu10⟩ := hstep 10
  have hu10_10 : euCNB u10 10 = true := by
    obtain ⟨w, hw, hmw⟩ := hnot u10
    rcases hu10 w hw with rfl | h1
    · exact hw
    · exact False.elim (hmw h1)
  have hu10_11 : euCNB u10 11 = false := by
    cases h : euCNB u10 11 with
    | false => rfl
    | true =>
      rcases hu10 11 h with h1 | h2
      · exact absurd h1 (by decide)
      · exact False.elim (h11.2 h2)
  rcases (by decide : ∀ x : Fin 12, euCNB x 10 = true → euCNB x 11 = false → x = 6 ∨ x = 9)
      u10 hu10_10 hu10_11 with rfl | rfl
  · have hm5 : 1 ≤ m 5 := hm_of hu10 (by decide) (by decide)
    have hm6 : 1 ≤ m 6 := hm_of hu10 (by decide) (by decide)
    have hm7 : 1 ≤ m 7 := hm_of hu10 (by decide) (by decide)
    obtain ⟨u6, hu6⟩ := hstep 6
    have hu6_6 : euCNB u6 6 = true := by
      obtain ⟨w, hw, hmw⟩ := hnot u6
      rcases hu6 w hw with rfl | h1
      · exact hw
      · exact False.elim (hmw h1)
    rcases (by decide : ∀ x : Fin 12, euCNB x 6 = true → x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 10)
        u6 hu6_6 with rfl | rfl | rfl | rfl
    · have hm3 : 1 ≤ m 3 := hm_of hu6 (by decide) (by decide)
      have hm4 : 1 ≤ m 4 := hm_of hu6 (by decide) (by decide)
      exact hno_inner 5 fun w hw ↦ by
        rcases (by decide : ∀ w : Fin 12, euCNB 5 w = true → w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6)
          w hw with rfl | rfl | rfl | rfl <;> assumption
    · exact hno_inner 6 fun w hw ↦ by
        rcases (by decide : ∀ w : Fin 12, euCNB 6 w = true → w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 10)
          w hw with rfl | rfl | rfl | rfl <;> first | exact h11.1 | assumption
    · have hm2 : 1 ≤ m 2 := hm_of hu6 (by decide) (by decide)
      have hm8 : 1 ≤ m 8 := hm_of hu6 (by decide) (by decide)
      exact hno_inner 7 fun w hw ↦ by
        rcases (by decide : ∀ w : Fin 12, euCNB 7 w = true → w = 2 ∨ w = 6 ∨ w = 7 ∨ w = 8)
          w hw with rfl | rfl | rfl | rfl <;> assumption
    · exact h11.2 (hm_of hu6 (by decide) (by decide))
  · have hm3 : 1 ≤ m 3 := hm_of hu10 (by decide) (by decide)
    have hm8 : 1 ≤ m 8 := hm_of hu10 (by decide) (by decide)
    have hm9 : 1 ≤ m 9 := hm_of hu10 (by decide) (by decide)
    obtain ⟨u9, hu9⟩ := hstep 9
    have hu9_9 : euCNB u9 9 = true := by
      obtain ⟨w, hw, hmw⟩ := hnot u9
      rcases hu9 w hw with rfl | h1
      · exact hw
      · exact False.elim (hmw h1)
    rcases (by decide : ∀ x : Fin 12, euCNB x 9 = true → x = 3 ∨ x = 8 ∨ x = 9 ∨ x = 10)
        u9 hu9_9 with rfl | rfl | rfl | rfl
    · have hm2 : 1 ≤ m 2 := hm_of hu9 (by decide) (by decide)
      have hm5 : 1 ≤ m 5 := hm_of hu9 (by decide) (by decide)
      exact hno_inner 3 fun w hw ↦ by
        rcases (by decide : ∀ w : Fin 12, euCNB 3 w = true → w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 9)
          w hw with rfl | rfl | rfl | rfl <;> assumption
    · have hm4 : 1 ≤ m 4 := hm_of hu9 (by decide) (by decide)
      have hm7 : 1 ≤ m 7 := hm_of hu9 (by decide) (by decide)
      exact hno_inner 8 fun w hw ↦ by
        rcases (by decide : ∀ w : Fin 12, euCNB 8 w = true → w = 4 ∨ w = 7 ∨ w = 8 ∨ w = 9)
          w hw with rfl | rfl | rfl | rfl <;> assumption
    · exact hno_inner 9 fun w hw ↦ by
        rcases (by decide : ∀ w : Fin 12, euCNB 9 w = true → w = 3 ∨ w = 8 ∨ w = 9 ∨ w = 10)
          w hw with rfl | rfl | rfl | rfl <;> first | exact h11.1 | assumption
    · exact h11.2 (hm_of hu9 (by decide) (by decide))

/-- Literal Lemma 2.1 (`J : f = m` without `^ t`) fails even when specialized to
`J = G.closedNeighborhoodIdeal ℚ` for a finite connected simple graph `G`. -/
theorem not_lem_quotient_literal_closedNeighborhoodIdeal :
    ¬ ∀ {V k : Type} [Field k] [Finite V] (G : SimpleGraph V) (t : ℕ),
      G.Connected → 2 ≤ t →
      (MvPolynomial.idealOfVars V k ∈
          associatedPrimes (MvPolynomial V k)
            (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t) ↔
        ∃ f : MvPolynomial V k,
          (G.closedNeighborhoodIdeal k).colon ({f} : Set (MvPolynomial V k)) =
            MvPolynomial.idealOfVars V k) := fun h ↦
  not_exists_colon_extremeUnitGraph ((h extremeUnitGraph 2 extremeUnitGraph_connected le_rfl).mp
    (idealOfVars_mem_assPrimes_pow
      (extremeUnitGraph.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal ℚ)
      le_rfl extremeUnitCoreFinset extremeUnitGraph_sq_colon_eq_idealOfVars))

/-- Without the no-isolated-vertices assumption, a disconnected finite graph can still have
`MvPolynomial.idealOfVars V k ∈ associatedPrimes _ (_ ⧸ G.closedNeighborhoodIdeal k ^ 2)`,
refuting the literal `t = 2` contrast in `asspowersneighborhoodideals.tex` line 298 on
`(⊥ : SimpleGraph (Fin 2))`. -/
theorem not_connected_of_idealOfVars_mem_associatedPrimes_closedNeighborhoodIdeal_sq :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      MvPolynomial.idealOfVars (Fin 2) ℚ ∈
        associatedPrimes (MvPolynomial (Fin 2) ℚ)
          (MvPolynomial (Fin 2) ℚ ⧸ (⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal ℚ ^ 2) :=
  ⟨fun h ↦ by
    obtain ⟨w⟩ := h 0 1
    cases w with
    | cons hadj _ => exact hadj,
   SimpleGraph.mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq_fin_two⟩

end QuotIdealDisproof

/-! ### 2. Diameter Formula Discrepancy on `extremeGraph` -/

/-- Refutes the literal value `7 * t - 8` for `(extremeGraph t).diam` for every `t ≥ 1`. -/
theorem not_extremeGraph_diam_eq_seven_t_sub_eight {t : ℕ} (ht : 1 ≤ t) :
    (extremeGraph t).diam ≠ 7 * t - 8 := by rw [extremeGraph_diam ht]; omega

/-! ### 3. Counterexamples to Closed-Neighborhood Diameter Proof Steps -/
section ClosedNeighborhoodSteps

private def extremePair (c : Fin 12) : Fin 12 × Fin 12 := match c.val with
  | 0 => (1, 9) | 1 => (2, 4) | 2 => (3, 7) | 3 => (2, 9) | 4 => (5, 8) | 5 => (4, 6)
  | 6 => (5, 7) | 7 => (6, 8) | 8 => (4, 7) | 9 => (3, 8) | 10 => (6, 9) | _ => (2, 10)
private lemma extremePair_le : ∀ a b : Fin 12,
    (if euCNB (extremePair a).1 b = true then 1 else 0) +
      (if euCNB (extremePair a).2 b = true then 1 else 0) ≤
    (if a = b then 1 else 0) + if b ∈ extremeUnitCoreFinset then 1 else 0 :=
  fun a ↦ by fin_cases a <;> decide
private lemma extremeUnit_inner_two_step : ∀ u ∈ ({3, 5, 7} : Finset (Fin 12)),
    ∀ v ∈ extremeUnitInnerFinset, ∃ m ∈ extremeUnitInnerFinset,
      euCNB u m = true ∧ euCNB m v = true := fun u ↦ by fin_cases u <;> decide

private lemma extremeGraph_closedNeighborSet_of_core {t : ℕ} {i : Fin t} {c : Fin 12}
    (hc : c ∈ extremeUnitCoreFinset) (w : Fin t × Fin 12) :
    w ∈ (extremeGraph t).closedNeighborSet (i, c) ↔
      w.1 = i ∧ w.2 ∈ extremeUnitGraph.closedNeighborSet c := by
  obtain ⟨hc0, hc11⟩ := (by decide : ∀ x ∈ extremeUnitCoreFinset, x ≠ 0 ∧ x ≠ 11) c hc
  rw [mem_closedNeighborSet, mem_closedNeighborSet, extremeGraph_adj_iff]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h2.elim (fun e ↦ .inl (Prod.ext h1 e))
    (fun h ↦ .inr (.inl ⟨h1.symm, h⟩))⟩
  rintro (rfl | ⟨h1, h2⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩)
  exacts [⟨rfl, .inl rfl⟩, ⟨h1.symm, .inr h2⟩, absurd h2 hc11, absurd h3 hc0]

private lemma extremeGraph_three_colon_eq_idealOfVars :
    let G := extremeGraph 3
    let U : Finset (Fin 3 × Fin 12) := Finset.univ ×ˢ extremeUnitCoreFinset
    (G.closedNeighborhoodIdeal ℚ ^ 4).colon
        ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 3 × Fin 12) ℚ)) =
      MvPolynomial.idealOfVars (Fin 3 × Fin 12) ℚ := by
  classical
  intro G U; let α : Fin 3 × Fin 12 →₀ ℕ := U.sum fun v ↦ Finsupp.single v 1
  have hα_pt (a : Fin 3) (b : Fin 12) :
      α (a, b) = if b ∈ extremeUnitCoreFinset then 1 else 0 := by
    rw [finset_sum_single_one_apply]; simp [U]
  rw [MvPolynomial.squarefreeMonomial_eq_monomial ℚ U,
    colon_singleton_monomial_eq_idealOfVars_iff
      ((G.isMonomialIdeal_closedNeighborhoodIdeal ℚ).pow 4)]
  refine ⟨?_, ?_⟩
  · intro hmem; rw [← MvPolynomial.mem_monomialUpperSet_iff,
      (G.isMonomialIdeal_closedNeighborhoodIdeal ℚ).mem_monomialUpperSet_pow_iff] at hmem
    obtain ⟨f, hf, hfle⟩ := hmem
    choose v hv using fun j ↦ mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp (hf j)
    have mk_cnb (j : Fin 4) {w} (hw : w ∈ extremeUnitGraph.closedNeighborSet (v j).2) :
        ((v j).1, w) ∈ G.closedNeighborSet (v j) :=
      hw.elim (fun e ↦ .inl (Prod.ext rfl e)) (fun h ↦ .inr (.inl ⟨rfl, h⟩))
    have hv_inner (j : Fin 4) : (v j).2 ∈ extremeUnitInnerFinset :=
      (extremeUnitGraph_closedNeighborSet_subset_core_iff _).mp fun w hw ↦ by
        have h1 := (hv j _ (mk_cnb j hw)).trans ((Finset.single_le_sum (fun _ _ ↦
          Nat.zero_le _) (Finset.mem_univ j)).trans (sum_finsupp_apply_le hfle _))
        rw [hα_pt] at h1; split_ifs at h1 with hwU <;> first | exact hwU | omega
    obtain ⟨j₁, j₂, hjne, hjeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin 4 ↦ (v j).1) (by simp)
    obtain ⟨w, hw₁, hw₂⟩ :=
      extremeUnitGraph_inner_closedNeighbor_inter_nonempty (hv_inner j₁) (hv_inner j₂)
    have hsum_le : f j₁ ((v j₁).1, w) + f j₂ ((v j₁).1, w) ≤ α ((v j₁).1, w) :=
      (Finset.sum_pair hjne (f := fun j ↦ f j ((v j₁).1, w))).symm.trans_le
        ((Finset.sum_le_sum_of_subset (Finset.subset_univ {j₁, j₂})).trans
          (sum_finsupp_apply_le hfle _))
    have := hv j₁ _ (mk_cnb j₁ hw₁); have := hv j₂ _ (hjeq ▸ mk_cnb j₂ hw₂)
    rw [hα_pt] at hsum_le; split_ifs at hsum_le <;> omega
  · rintro ⟨i, c⟩; rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← MvPolynomial.mem_monomialUpperSet_iff,
      (G.isMonomialIdeal_closedNeighborhoodIdeal ℚ).mem_monomialUpperSet_pow_iff]
    let u : Fin 4 → Fin 3 × Fin 12 := ![(i.succAbove 0, 5), (i.succAbove 1, 5),
      (i, (extremePair c).1), (i, (extremePair c).2)]
    refine ⟨fun j ↦ (G.closedNeighborSet (u j)).toFinite.toFinset.sum fun z ↦ Finsupp.single z 1,
      fun j ↦ mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mpr ⟨u j, fun w hw ↦ by
        rw [finset_sum_single_one_apply]; simp only [Set.Finite.mem_toFinset, hw, ↓reduceIte,
          le_refl]⟩, fun ⟨r, w⟩ ↦ ?_⟩
    have hf_eq (k : Fin 3) {d : Fin 12} (hd : d ∈ extremeUnitCoreFinset) :
        ((G.closedNeighborSet (k, d)).toFinite.toFinset.sum fun z ↦ Finsupp.single z (1 : ℕ))
          (r, w) = if r = k ∧ euCNB d w = true then 1 else 0 := by
      rw [finset_sum_single_one_apply]; exact ite_congr (propext (by rw [Set.Finite.mem_toFinset,
        extremeGraph_closedNeighborSet_of_core hd, mem_closedNeighborSet_euCNB])) (fun _ ↦ rfl)
        (fun _ ↦ rfl)
    have hp := (by decide : ∀ x : Fin 12, (extremePair x).1 ∈ extremeUnitCoreFinset ∧
      (extremePair x).2 ∈ extremeUnitCoreFinset) c
    rw [Finset.sum_apply', Fin.sum_univ_four]
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hf_eq _ (by decide), hf_eq _ (by decide), hf_eq _ hp.1, hf_eq _ hp.2,
      Finsupp.add_apply, Finsupp.single_apply, hα_pt]
    by_cases hri : r = i
    · subst hri; simp only [(Fin.succAbove_ne r 0).symm, (Fin.succAbove_ne r 1).symm, false_and,
        ↓reduceIte, true_and, zero_add, Prod.mk.injEq]; exact extremePair_le c w
    · have hne01 := (i.strictMono_succAbove).injective.ne (by decide : (0 : Fin 2) ≠ 1)
      simp only [hri, false_and, ↓reduceIte, show (i, c) ≠ (r, w) from
        fun h ↦ hri (congrArg Prod.fst h).symm, add_zero, zero_add]
      by_cases h5 : euCNB 5 w = true; swap; · simp [h5]
      have hw10 := (by decide : ∀ z, euCNB 5 z = true → z ∈ extremeUnitCoreFinset) w h5
      by_cases h0 : r = i.succAbove 0 <;> by_cases h1 : r = i.succAbove 1
      · exact False.elim (hne01 (h0.symm.trans h1))
      all_goals simp [h0, h1, h5, hw10]

private lemma extremeGraph_mem_W_iff {t : ℕ} (v : Fin t × Fin 12) :
    v ∈ {u ∈ ((Finset.univ ×ˢ extremeUnitCoreFinset : Finset (Fin t × Fin 12)) :
        Set (Fin t × Fin 12)) | (extremeGraph t).closedNeighborSet u ⊆
        ((Finset.univ ×ˢ extremeUnitCoreFinset : Finset (Fin t × Fin 12)) :
          Set (Fin t × Fin 12))} ↔ v.2 ∈ extremeUnitInnerFinset := by
  rcases v with ⟨i, c⟩
  simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and]
  have hsub : extremeUnitInnerFinset ⊆ extremeUnitCoreFinset := by decide
  refine ⟨fun ⟨hc, h⟩ ↦ (extremeUnitGraph_closedNeighborSet_subset_core_iff c).mp fun w hw ↦
      (Finset.mem_product.mp (h ((extremeGraph_closedNeighborSet_of_core hc (i, w)).mpr
        ⟨rfl, hw⟩))).2, fun hcI ↦ ⟨hsub hcI, fun w hw ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (extremeUnitGraph_closedNeighborSet_subset_core_iff c).mpr hcI
        ((extremeGraph_closedNeighborSet_of_core (hsub hcI) w).mp hw).2⟩⟩⟩

private lemma extremeUnitGraph_inner_walk_reachable {a b : Fin 12}
    (ha : a ∈ extremeUnitInnerFinset) (hb : b ∈ extremeUnitInnerFinset) {t : ℕ} (i : Fin t)
    (W : Set (Fin t × Fin 12)) (hW : ∀ v, v ∈ W ↔ v.2 ∈ extremeUnitInnerFinset) :
    ((extremeGraph t).induce W).Reachable ⟨(i, a), (hW _).mpr ha⟩ ⟨(i, b), (hW _).mpr hb⟩ := by
  let mkV (c) (hc : c ∈ extremeUnitInnerFinset) : ↥W := ⟨(i, c), (hW _).mpr hc⟩
  have hr {x y} (hx : x ∈ extremeUnitInnerFinset) (hy : y ∈ extremeUnitInnerFinset)
      (h : euCNB x y = true) : ((extremeGraph t).induce W).Reachable (mkV x hx) (mkV y hy) :=
    ((mem_closedNeighborSet _ _ _).mp ((mem_closedNeighborSet_euCNB x y).mpr h)).elim
      (fun e ↦ by subst e; rfl) (fun hadj ↦ (show ((extremeGraph t).induce W).Adj
        (mkV x hx) (mkV y hy) from .inl ⟨rfl, hadj⟩).reachable)
  have h3 (c) (hc : c ∈ extremeUnitInnerFinset) :
      ((extremeGraph t).induce W).Reachable (mkV 3 (by decide)) (mkV c hc) := by
    obtain ⟨m, hmI, h1, h2⟩ := extremeUnit_inner_two_step 3 (by decide) c hc
    exact (hr (by decide) hmI h1).trans (hr hmI hc h2)
  exact (h3 a ha).symm.trans (h3 b hb)

/-- Counterexample to `dist_G(V_i, V_j) ≤ s - 1` on `extremeGraph 3` (`t = 4`, `s = 3`): `V₀` and
`V₂` are nonempty yet satisfy `(8 : ℕ∞) ≤ (extremeGraph 3).edistSets V₀ V₂` and
`8 ≤ (extremeGraph 3).dist x y` for all `x ∈ V₀`, `y ∈ V₂`. -/
theorem not_thm_diam_step3_dist_le_sub_one :
    let G := extremeGraph 3
    let U : Finset (Fin 3 × Fin 12) := Finset.univ ×ˢ {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
    let W : Set (Fin 3 × Fin 12) :=
      {u ∈ (U : Set (Fin 3 × Fin 12)) | G.closedNeighborSet u ⊆ (U : Set (Fin 3 × Fin 12))}
    G.Connected ∧ (G.closedNeighborhoodIdeal ℚ ^ 4).colon
        ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 3 × Fin 12) ℚ)) =
      MvPolynomial.idealOfVars (Fin 3 × Fin 12) ℚ ∧
    MvPolynomial.idealOfVars (Fin 3 × Fin 12) ℚ ∈
      associatedPrimes (MvPolynomial (Fin 3 × Fin 12) ℚ)
        (MvPolynomial (Fin 3 × Fin 12) ℚ ⧸ G.closedNeighborhoodIdeal ℚ ^ 4) ∧
    Nat.card (G.induce W).ConnectedComponent = 3 ∧
    ∃ c₀ c₂ : (G.induce W).ConnectedComponent,
      let V₀ := G.setClosedNeighborSet (G.setClosedNeighborSet (Subtype.val '' c₀.supp))
      let V₂ := G.setClosedNeighborSet (G.setClosedNeighborSet (Subtype.val '' c₂.supp))
      V₀.Nonempty ∧ V₂.Nonempty ∧
        (8 : ℕ∞) ≤ G.edistSets V₀ V₂ ∧
        ¬ G.edistSets V₀ V₂ ≤ ((Nat.card (G.induce W).ConnectedComponent - 1 : ℕ) : ℕ∞) ∧
        ∀ x ∈ V₀, ∀ y ∈ V₂,
          8 ≤ G.dist x y ∧ ¬ G.dist x y ≤ Nat.card (G.induce W).ConnectedComponent - 1 := by
  intro G U W; have hcol := extremeGraph_three_colon_eq_idealOfVars
  have hass := idealOfVars_mem_assPrimes_pow
    (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal ℚ) (by decide : 2 ≤ 4) U hcol
  have hW : ∀ v : Fin 3 × Fin 12, v ∈ W ↔ v.2 ∈ extremeUnitInnerFinset := extremeGraph_mem_W_iff
  have hsub_core : extremeUnitInnerFinset ⊆ extremeUnitCoreFinset := by decide
  have hadj : ∀ x ∈ W, ∀ y, G.Adj x y → y.1 = x.1 := fun x hx y hxy ↦
    ((extremeGraph_closedNeighborSet_of_core (hsub_core ((hW x).mp hx)) y).mp (.inr hxy)).1
  have h2I : (2 : Fin 12) ∈ extremeUnitInnerFinset := by decide
  let hc₀ : ∀ i : Fin 3, (i, (2 : Fin 12)) ∈ W := fun i ↦ (hW (i, 2)).mpr h2I
  obtain ⟨e, hcard, hmem_supp, hsupp_fst⟩ := fin3_prod_cc_data 2 hc₀ hadj fun i c hc ↦
    extremeUnitGraph_inner_walk_reachable h2I ((hW (i, c)).mp hc) i W hW
  have hGconn : G.Connected := extremeGraph_connected (by decide : 1 ≤ 3)
  refine ⟨hGconn, hcol, hass, hcard, e.symm 0, e.symm 2, ?_⟩
  intro V₀ V₂
  have hpt (i : Fin 3) : (i, 0) ∈
      G.setClosedNeighborSet (G.setClosedNeighborSet (Subtype.val '' (e.symm i).supp)) :=
    (G.mem_setClosedNeighborSet _ _).mpr (.inr ⟨(i, 1), (G.mem_setClosedNeighborSet _ _).mpr
      (.inr ⟨(i, 2), hmem_supp i, .inl ⟨rfl, (by decide : extremeUnitGraph.Adj 2 1)⟩⟩),
      .inl ⟨rfl, (by decide : extremeUnitGraph.Adj 1 0)⟩⟩)
  have hfst_V (i : Fin 3) (x : Fin 3 × Fin 12) (hx : x ∈ G.setClosedNeighborSet
      (G.setClosedNeighborSet (Subtype.val '' (e.symm i).supp))) : x.1 = i := by
    have h1 : ∀ y ∈ G.setClosedNeighborSet (Subtype.val '' (e.symm i).supp),
        y.1 = i ∧ y.2 ∈ extremeUnitCoreFinset := fun y hy ↦ by
      rcases (G.mem_setClosedNeighborSet _ _).mp hy with hy | ⟨u, hu, huy⟩
      · obtain ⟨hy1, hyW⟩ := hsupp_fst i hy; exact ⟨hy1, hsub_core ((hW y).mp hyW)⟩
      · obtain ⟨hu1, huW⟩ := hsupp_fst i hu; exact ⟨(hadj u huW y huy).trans hu1,
          (Finset.mem_product.mp (Finset.mem_coe.mp (huW.2 (.inr huy)))).2⟩
    rcases (G.mem_setClosedNeighborSet _ _).mp hx with hx | ⟨y, hy, hyx⟩
    exacts [(h1 x hx).1, ((extremeGraph_closedNeighborSet_of_core (h1 y hy).2 x).mp
      (.inr hyx)).1.trans (h1 y hy).1]
  have hpt_dist : ∀ x ∈ V₀, ∀ y ∈ V₂,
      8 ≤ G.dist x y ∧ ¬ G.dist x y ≤ Nat.card (G.induce W).ConnectedComponent - 1 := by
    intro x hx y hy
    have hEq := chainGraph_dist_of_lt extremeUnitGraph_connected 0 11 (by decide : (0 : Fin 3) < 2)
      x.2 y.2
    change G.dist (0, x.2) (2, y.2) = _ at hEq
    rw [show x = (0, x.2) from Prod.ext (hfst_V 0 x hx) rfl, show y = (2, y.2) from
      Prod.ext (hfst_V 2 y hy) rfl, hEq, extremeUnitGraph_dist_zero_eleven, hcard]; omega
  have hed : (8 : ℕ∞) ≤ G.edistSets V₀ V₂ :=
    SimpleGraph.le_edistSets_iff.mpr fun x hx y hy ↦ by
      rw [← (hGconn x y).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (hpt_dist x hx y hy).1
  refine ⟨⟨(0, 0), hpt 0⟩, ⟨(2, 0), hpt 2⟩, hed,
    fun hle ↦ absurd (hed.trans hle) (by rw [hcard]; decide), hpt_dist⟩

end ClosedNeighborhoodSteps

end Papers.arxiv_2604_23428
