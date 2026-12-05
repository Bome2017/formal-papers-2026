module

/- Source paper attribution (adapted work):
   Adapted from: Oleksiy Dovgoshey and Olga Rovenska, "On the Graph Corresponding
   to Center of Distances of Metric Space", arXiv:2610.11596 (v1),
   https://arxiv.org/abs/2610.11596. Copyright (c) 2026 Oleksiy Dovgoshey and
   Olga Rovenska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2610_11596.Diametrical

/-!
# Open Conjectures and Extremal Problems for Central Graphs

This module formalizes under standard Lean axioms the open conjectures and extremal questions
on central graphs of finite metric spaces, together with unconditional structural results,
base cases, extremal bounds, and a refutation of the unrestricted metric-competitor form of
the 3-central ultrametric minimality conjecture on four points.

## Main declarations

- **Complete self-central conjecture**:
  `Papers.arxiv_2610_11596.AdmitsCompleteKCentralOfOrder`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_def`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_iff`,
  `Papers.arxiv_2610_11596.CompleteSelfCentralConjectureFor`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjectureFor_def`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjectureFor_iff`,
  `Papers.arxiv_2610_11596.CompleteSelfCentralConjecture`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjecture_def`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjecture_iff`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjecture_iff_forall_fintype`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_of_isKCentral_card`,
  `Papers.arxiv_2610_11596.even_card_of_isKCentral_card`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_one`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_two`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_four`,
  `Papers.arxiv_2610_11596.not_admitsCompleteKCentralOfOrder_zero`,
  `Papers.arxiv_2610_11596.not_admitsCompleteKCentralOfOrder_of_odd`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjectureFor_of_card_le_five`.
- **Ultrametric 3-central minimality conjecture and 4-point analysis**:
  `Papers.arxiv_2610_11596.IsBipartiteDiametricalStarUnion`,
  `Papers.arxiv_2610_11596.isBipartiteDiametricalStarUnion_def`,
  `Papers.arxiv_2610_11596.isBipartiteDiametricalStarUnion_iff`,
  `isCompleteKPartite_diametricalGraph_of_isBipartiteDiametricalStarUnion`
  (in `Papers.arxiv_2610_11596`),
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_of_isBipartiteDiametricalStarUnion`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinConjectureFor`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinConjectureFor_def`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinConjectureFor_iff`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinConjecture`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinConjecture_def`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinConjecture_iff`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinAmongUltrametricFor`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinAmongUltrametricFor_def`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinAmongUltrametricFor_iff`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinAmongUltrametricConjecture`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinAmongUltrametricConjecture_def`,
  `Papers.arxiv_2610_11596.ultrametricThreeCentralMinAmongUltrametricConjecture_iff`,
  `Papers.arxiv_2610_11596.fin4BalancedUltrametric`,
  `Papers.arxiv_2610_11596.isUltrametricDist_fin4BalancedUltrametric`,
  `Papers.arxiv_2610_11596.isKCentral_fin4BalancedUltrametric`,
  `Papers.arxiv_2610_11596.isBipartiteDiametricalStarUnion_fin4BalancedUltrametric`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_fin4BalancedUltrametric`,
  `Papers.arxiv_2610_11596.fin4CycleThreeCentralMetric`,
  `Papers.arxiv_2610_11596.isKCentral_fin4CycleThreeCentralMetric`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_fin4CycleThreeCentralMetric`,
  `Papers.arxiv_2610_11596.not_ultrametricThreeCentralMinConjecture`.
- **Extremal edge count and minimum cardinality for $k$-central spaces**:
  `Papers.arxiv_2610_11596.minCentralGraphEdgeCount`,
  `Papers.arxiv_2610_11596.minCentralGraphEdgeCount_def`,
  `Papers.arxiv_2610_11596.nonempty_centralGraphEdgeCountSet`,
  `Papers.arxiv_2610_11596.exists_metricSpace_ncard_edgeSet_eq_minCentralGraphEdgeCount`,
  `Papers.arxiv_2610_11596.le_two_mul_minCentralGraphEdgeCount`,
  `Papers.arxiv_2610_11596.minCentralGraphEdgeCount_two`,
  `Papers.arxiv_2610_11596.minCardKCentral`,
  `Papers.arxiv_2610_11596.minCardKCentral_def`,
  `Papers.arxiv_2610_11596.nonempty_cardKCentralSet`,
  `Papers.arxiv_2610_11596.le_minCardKCentral`,
  `Papers.arxiv_2610_11596.minCardKCentral_le_two_pow`,
  `Papers.arxiv_2610_11596.minCardKCentral_one`,
  `Papers.arxiv_2610_11596.minCardKCentral_two`,
  `Papers.arxiv_2610_11596.minCardKCentral_three`,
  `Papers.arxiv_2610_11596.minCardKCentral_four`.

## Source correspondence

Corresponds to Oleksiy Dovgoshey and Olga Rovenska, *"On the Graph Corresponding to Center of
Distances of Metric Space"*, `arXiv:2610.11596v1`:
- Section 1, Problem 1.3:
  `Papers.arxiv_2610_11596.minCentralGraphEdgeCount`,
  `Papers.arxiv_2610_11596.nonempty_centralGraphEdgeCountSet`,
  `Papers.arxiv_2610_11596.exists_metricSpace_ncard_edgeSet_eq_minCentralGraphEdgeCount`,
  `Papers.arxiv_2610_11596.le_two_mul_minCentralGraphEdgeCount`,
  `Papers.arxiv_2610_11596.minCentralGraphEdgeCount_two`.
- Section 4, Conjecture 4.1:
  `Papers.arxiv_2610_11596.AdmitsCompleteKCentralOfOrder`,
  `Papers.arxiv_2610_11596.CompleteSelfCentralConjectureFor`,
  `Papers.arxiv_2610_11596.CompleteSelfCentralConjecture`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjecture_iff_forall_fintype`,
  `Papers.arxiv_2610_11596.centralGraph_eq_top_of_isKCentral_card`,
  `Papers.arxiv_2610_11596.even_card_of_isKCentral_card`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_one`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_two`,
  `Papers.arxiv_2610_11596.admitsCompleteKCentralOfOrder_four`,
  `Papers.arxiv_2610_11596.not_admitsCompleteKCentralOfOrder_zero`,
  `Papers.arxiv_2610_11596.not_admitsCompleteKCentralOfOrder_of_odd`,
  `Papers.arxiv_2610_11596.completeSelfCentralConjectureFor_of_card_le_five`.
- Section 4, Conjecture 4.2:
  `Papers.arxiv_2610_11596.IsBipartiteDiametricalStarUnion`,
  `isCompleteKPartite_diametricalGraph_of_isBipartiteDiametricalStarUnion`,
  `Papers.arxiv_2610_11596.ncard_edgeSet_centralGraph_of_isBipartiteDiametricalStarUnion`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinConjectureFor`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinConjecture`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinAmongUltrametricFor`,
  `Papers.arxiv_2610_11596.UltrametricThreeCentralMinAmongUltrametricConjecture`,
  `Papers.arxiv_2610_11596.fin4BalancedUltrametric`,
  `Papers.arxiv_2610_11596.fin4CycleThreeCentralMetric`,
  `Papers.arxiv_2610_11596.not_ultrametricThreeCentralMinConjecture`.
- Section 4, Problem 4.3:
  `Papers.arxiv_2610_11596.minCardKCentral`,
  `Papers.arxiv_2610_11596.nonempty_cardKCentralSet`,
  `Papers.arxiv_2610_11596.le_minCardKCentral`,
  `Papers.arxiv_2610_11596.minCardKCentral_le_two_pow`,
  `Papers.arxiv_2610_11596.minCardKCentral_one`,
  `Papers.arxiv_2610_11596.minCardKCentral_two`,
  `Papers.arxiv_2610_11596.minCardKCentral_three`,
  `Papers.arxiv_2610_11596.minCardKCentral_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

universe u

/-! ### 1. Complete Self-Central Conjecture and Unconditional Structural Cases -/

section CompleteSelfCentralConjecture

/-- Predicate asserting that `Fin n` admits a metric whose central graph is complete and whose
center of distances has cardinality `n`. -/
def AdmitsCompleteKCentralOfOrder (n : ℕ) : Prop :=
  ∃ m : MetricSpace (Fin n),
    @centralGraph (Fin n) m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral (Fin n) m n

/-- Definitional expansion of `AdmitsCompleteKCentralOfOrder`. -/
lemma admitsCompleteKCentralOfOrder_def (n : ℕ) :
    AdmitsCompleteKCentralOfOrder n =
      (∃ m : MetricSpace (Fin n),
        @centralGraph (Fin n) m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral (Fin n) m n) := rfl

/-- Characterization of `AdmitsCompleteKCentralOfOrder`. -/
@[simp, grind =]
lemma admitsCompleteKCentralOfOrder_iff {n : ℕ} :
    AdmitsCompleteKCentralOfOrder n ↔
      ∃ m : MetricSpace (Fin n),
        @centralGraph (Fin n) m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral (Fin n) m n := Iff.rfl

/-- Set-level formulation of the complete self-central conjecture for a finite type `X`: `X`
admits a metric with complete `|X|`-central graph if and only if `Fintype.card X ∈ {1, 2, 4}`. -/
def CompleteSelfCentralConjectureFor (X : Type*) [Fintype X] : Prop :=
  (∃ m : MetricSpace X,
    @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m (Fintype.card X)) ↔
    (Fintype.card X = 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 4)

/-- Definitional expansion of `CompleteSelfCentralConjectureFor`. -/
lemma completeSelfCentralConjectureFor_def (X : Type*) [Fintype X] :
    CompleteSelfCentralConjectureFor X =
      ((∃ m : MetricSpace X,
        @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m (Fintype.card X)) ↔
        (Fintype.card X = 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 4)) := rfl

/-- Characterization of `CompleteSelfCentralConjectureFor`. -/
@[simp, grind =]
lemma completeSelfCentralConjectureFor_iff {X : Type*} [Fintype X] :
    CompleteSelfCentralConjectureFor X ↔
      ((∃ m : MetricSpace X,
        @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m (Fintype.card X)) ↔
        (Fintype.card X = 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 4)) := Iff.rfl

/-- Global formulation of the complete self-central conjecture across all orders `n : ℕ`. -/
def CompleteSelfCentralConjecture : Prop :=
  ∀ n : ℕ, AdmitsCompleteKCentralOfOrder n ↔ (n = 1 ∨ n = 2 ∨ n = 4)

/-- Definitional expansion of `CompleteSelfCentralConjecture`. -/
lemma completeSelfCentralConjecture_def :
    CompleteSelfCentralConjecture =
      (∀ n : ℕ, AdmitsCompleteKCentralOfOrder n ↔ (n = 1 ∨ n = 2 ∨ n = 4)) := rfl

/-- Characterization of `CompleteSelfCentralConjecture`. -/
@[simp, grind =]
lemma completeSelfCentralConjecture_iff :
    CompleteSelfCentralConjecture ↔
      ∀ n : ℕ, AdmitsCompleteKCentralOfOrder n ↔ (n = 1 ∨ n = 2 ∨ n = 4) := Iff.rfl

private lemma exists_complete_kCentral_of_equiv {X Y : Type*} (e : X ≃ Y) (k : ℕ)
    (h : ∃ m : MetricSpace X, @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m k) :
    ∃ m : MetricSpace Y, @centralGraph Y m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral Y m k := by
  obtain ⟨mX, hTop, hK⟩ := h
  let mY : MetricSpace Y := @MetricSpace.induced Y X e.symm e.symm.injective mX
  let iso : @IsometryEquiv Y X mY.toPseudoEMetricSpace mX.toPseudoEMetricSpace :=
    { toEquiv := e.symm
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  let gIso := @centralGraphIsoOfIsometryEquiv Y X mY.toPseudoMetricSpace mX.toPseudoMetricSpace iso
  refine ⟨mY, ?_, (@isKCentral_congr_isometryEquiv Y X mY mX iso k).mpr hK⟩
  ext u v
  rw [SimpleGraph.top_adj]
  constructor
  · exact fun hadj ↦ hadj.ne
  · intro huv
    have hne : gIso u ≠ gIso v := gIso.injective.ne huv
    have h_top_adj : ∀ a b : X, a ≠ b →
        (@centralGraph X mX.toPseudoMetricSpace).Adj a b := fun a b hab ↦ by
      rw [hTop, SimpleGraph.top_adj]
      exact hab
    exact gIso.map_rel_iff.mp (h_top_adj (gIso u) (gIso v) hne)

private lemma exists_complete_kCentral_congr {X Y : Type*} (e : X ≃ Y) (k : ℕ) :
    (∃ m : MetricSpace X, @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m k) ↔
      (∃ m : MetricSpace Y, @centralGraph Y m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral Y m k) :=
  ⟨exists_complete_kCentral_of_equiv e k, exists_complete_kCentral_of_equiv e.symm k⟩

private lemma exists_kCentral_of_equiv {X Y : Type*} (e : X ≃ Y) (k : ℕ)
    (h : ∃ m : MetricSpace X, @IsKCentral X m k) :
    ∃ m : MetricSpace Y, @IsKCentral Y m k := by
  obtain ⟨mX, hK⟩ := h
  let mY : MetricSpace Y := @MetricSpace.induced Y X e.symm e.symm.injective mX
  let iso : @IsometryEquiv Y X mY.toPseudoEMetricSpace mX.toPseudoEMetricSpace :=
    { toEquiv := e.symm
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact ⟨mY, (@isKCentral_congr_isometryEquiv Y X mY mX iso k).mpr hK⟩

/-- Equivalence between `CompleteSelfCentralConjecture` on `Fin n` and the universal statement
over all `Fintype` carriers in universe `u`. -/
theorem completeSelfCentralConjecture_iff_forall_fintype :
    CompleteSelfCentralConjecture ↔
      ∀ (X : Type u) [Fintype X], CompleteSelfCentralConjectureFor X := by
  rw [completeSelfCentralConjecture_iff]
  constructor
  · intro h X _
    rw [completeSelfCentralConjectureFor_iff,
      exists_complete_kCentral_congr (Fintype.equivFin X) (Fintype.card X)]
    exact h (Fintype.card X)
  · intro h n
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hX := h (ULift.{u} (Fin n))
    rw [completeSelfCentralConjectureFor_iff, hcard,
      exists_complete_kCentral_congr (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) n] at hX
    exact hX

/-- If a nonempty finite metric space `X` is `Fintype.card X`-central, then `centralGraph X` is
the complete graph. -/
theorem centralGraph_eq_top_of_isKCentral_card (X : Type*) [MetricSpace X] [Fintype X] [Nonempty X]
    (h : IsKCentral X (Fintype.card X)) :
    centralGraph X = ⊤ := by
  have hncard : (centerOfDistances X).ncard = Fintype.card X := isKCentral_iff_ncard_eq.mp h
  rw [centralGraph_eq_top_iff]
  refine Set.Subset.antisymm ?_ (centerOfDistances_subset_distanceSet X)
  intro t ht
  obtain ⟨x, y, hxy⟩ := mem_distanceSet_iff.mp ht
  let S : Set ℝ := (fun z : X ↦ dist z y) '' Set.univ
  have hsub : centerOfDistances X ⊆ S := fun r hr ↦ by
    obtain ⟨z, hz⟩ := exists_dist_eq_of_mem_centerOfDistances hr y
    exact ⟨z, Set.mem_univ z, hz⟩
  have hSfin : S.Finite := Set.finite_univ.image _
  have hSncard : S.ncard ≤ (centerOfDistances X).ncard := by
    rw [hncard]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have heq : centerOfDistances X = S := Set.eq_of_subset_of_ncard_le hsub hSncard hSfin
  rw [heq, ← hxy]
  exact ⟨x, Set.mem_univ x, rfl⟩

/-- Every finite metric space `X` with `2 ≤ Fintype.card X` that is `Fintype.card X`-central has
even cardinality. -/
theorem even_card_of_isKCentral_card (X : Type*) [MetricSpace X] [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (h : IsKCentral X (Fintype.card X)) :
    Even (Fintype.card X) := by
  classical
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have htop : centralGraph X = ⊤ := centralGraph_eq_top_of_isKCentral_card X h
  have hCD : distanceSet X = centerOfDistances X := (centralGraph_eq_top_iff X).mp htop
  have hfinC : (centerOfDistances X).Finite := finite_centerOfDistances X
  have hncardC : (centerOfDistances X).ncard = Fintype.card X := isKCentral_iff_ncard_eq.mp h
  have hnot_sub : ¬ centerOfDistances X ⊆ ({0} : Set ℝ) := by
    intro hsub
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
    rw [Set.ncard_singleton, hncardC] at hle
    omega
  obtain ⟨t, htC, ht0⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_singleton_iff] at ht0
  let _ : Fintype (centerOfDistances X) := hfinC.fintype
  have hcardC : Fintype.card (centerOfDistances X) = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hncardC]
  have huniq : ∀ p : X, ∃! y : X, dist y p = t := by
    intro p
    let g : X → centerOfDistances X := fun y ↦
      ⟨dist y p, hCD ▸ dist_mem_distanceSet y p⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨r, hr⟩
      obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances hr p
      exact ⟨y, Subtype.ext hy⟩
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcardC.symm⟩
    obtain ⟨y, hy⟩ := hbij.surjective ⟨t, htC⟩
    refine ⟨y, congrArg Subtype.val hy, fun z hz ↦ hbij.injective ?_⟩
    exact Subtype.ext (hz.trans (congrArg Subtype.val hy).symm)
  let G : SimpleGraph X :=
    { Adj := fun x y ↦ dist x y = t
      symm := ⟨fun _ _ hxy ↦ by rwa [dist_comm]⟩
      loopless := ⟨fun x hxx ↦ ht0 (by simpa [dist_self] using hxx.symm)⟩ }
  have hdeg : ∀ p : X, (G.neighborSet p).ncard = 1 := by
    intro p
    obtain ⟨y, hy, hyu⟩ := huniq p
    have hset : G.neighborSet p = {y} := by
      ext z
      rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      change dist p z = t ↔ z = y
      rw [dist_comm]
      exact ⟨fun hz ↦ hyu z hz, fun hzy ↦ hzy ▸ hy⟩
    rw [hset, Set.ncard_singleton]
  have hsum := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet G
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  exact ⟨G.edgeSet.ncard, by omega⟩

@[instance_reducible]
private def discreteFinMetric (n : ℕ) : MetricSpace (Fin n) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; by_cases hxy : x = y <;> simp [hxy, eq_comm]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxz]
        · simp [hxz, hxy, hyz]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

private lemma discreteFinMetric_dist {n : ℕ} (x y : Fin n) :
    @dist (Fin n) (discreteFinMetric n).toDist x y = if x = y then 0 else 1 := rfl

private def fin4RectDist : Fin 4 → Fin 4 → ℝ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 3
  | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 4
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 5

@[instance_reducible]
private def fin4RectangleMetric : MetricSpace (Fin 4) where
  dist := fin4RectDist
  dist_self x := by fin_cases x <;> rfl
  dist_comm x y := by fin_cases x <;> fin_cases y <;> rfl
  dist_triangle x y z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [fin4RectDist]
  eq_of_dist_eq_zero {x y} h := by
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num [fin4RectDist] at h

private lemma fin4RectangleMetric_dist (x y : Fin 4) :
    @dist (Fin 4) fin4RectangleMetric.toDist x y = fin4RectDist x y := rfl

/-- A singleton space (`Fin 1`) admits a complete `1`-central metric space. -/
theorem admitsCompleteKCentralOfOrder_one : AdmitsCompleteKCentralOfOrder 1 := by
  let m : MetricSpace (Fin 1) := discreteFinMetric 1
  refine ⟨m, ?_, ?_⟩
  · ext u v
    rw [centralGraph_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ absurd (Subsingleton.elim u v) hne⟩
  · have hC : @centerOfDistances (Fin 1) m.toPseudoMetricSpace = {0} := by
      ext t
      rw [mem_centerOfDistances_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hall⟩
        obtain ⟨y, hy⟩ := hall 0
        rw [Subsingleton.elim y 0, @dist_self _ m.toPseudoMetricSpace] at hy
        exact hy.symm
      · rintro rfl
        exact ⟨le_rfl, fun p ↦ ⟨p, @dist_self _ m.toPseudoMetricSpace p⟩⟩
    rw [isKCentral_iff, hC]
    exact ⟨Set.finite_singleton 0, Set.ncard_singleton 0⟩

/-- A two-point space (`Fin 2`) admits a complete `2`-central metric space. -/
theorem admitsCompleteKCentralOfOrder_two : AdmitsCompleteKCentralOfOrder 2 := by
  let m : MetricSpace (Fin 2) := discreteFinMetric 2
  have hC : @centerOfDistances (Fin 2) m.toPseudoMetricSpace = {0, 1} := by
    ext t
    rw [mem_centerOfDistances_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hall⟩
      obtain ⟨y, hy⟩ := hall 0
      change @dist (Fin 2) (discreteFinMetric 2).toDist y 0 = t at hy
      rw [discreteFinMetric_dist] at hy
      fin_cases y <;> norm_num at hy <;> simp [← hy]
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, fun p ↦ ⟨p, @dist_self _ m.toPseudoMetricSpace p⟩⟩
      · refine ⟨by norm_num, fun p ↦ ?_⟩
        fin_cases p
        · refine ⟨1, ?_⟩
          change @dist (Fin 2) (discreteFinMetric 2).toDist 1 0 = 1
          rw [discreteFinMetric_dist]; norm_num
        · refine ⟨0, ?_⟩
          change @dist (Fin 2) (discreteFinMetric 2).toDist 0 1 = 1
          rw [discreteFinMetric_dist]; norm_num
  refine ⟨m, ?_, ?_⟩
  · ext u v
    rw [centralGraph_adj, SimpleGraph.top_adj, hC, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inr ?_⟩⟩
    change @dist (Fin 2) (discreteFinMetric 2).toDist u v = 1
    rw [discreteFinMetric_dist]
    simp [hne]
  · rw [isKCentral_iff, hC]
    refine ⟨(Set.finite_singleton 1).insert 0, ?_⟩
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]

/-- A four-point space (`Fin 4`) admits a complete `4`-central metric space via the `3-4-5`
rectangle metric. -/
theorem admitsCompleteKCentralOfOrder_four : AdmitsCompleteKCentralOfOrder 4 := by
  let m := fin4RectangleMetric
  have hC : @centerOfDistances (Fin 4) m.toPseudoMetricSpace = {0, 3, 4, 5} := by
    ext t
    rw [mem_centerOfDistances_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hall⟩
      obtain ⟨y, hy⟩ := hall 0
      change @dist (Fin 4) fin4RectangleMetric.toDist y 0 = t at hy
      rw [fin4RectangleMetric_dist] at hy
      fin_cases y <;> norm_num [fin4RectDist] at hy <;> simp [← hy]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨le_rfl, fun p ↦ ⟨p, @dist_self _ m.toPseudoMetricSpace p⟩⟩
      · refine ⟨by norm_num, fun p ↦ ?_⟩
        change ∃ y : Fin 4, @dist (Fin 4) fin4RectangleMetric.toDist y p = 3
        simp_rw [fin4RectangleMetric_dist]
        fin_cases p
        · exact ⟨1, by norm_num [fin4RectDist]⟩
        · exact ⟨0, by norm_num [fin4RectDist]⟩
        · exact ⟨3, by norm_num [fin4RectDist]⟩
        · exact ⟨2, by norm_num [fin4RectDist]⟩
      · refine ⟨by norm_num, fun p ↦ ?_⟩
        change ∃ y : Fin 4, @dist (Fin 4) fin4RectangleMetric.toDist y p = 4
        simp_rw [fin4RectangleMetric_dist]
        fin_cases p
        · exact ⟨3, by norm_num [fin4RectDist]⟩
        · exact ⟨2, by norm_num [fin4RectDist]⟩
        · exact ⟨1, by norm_num [fin4RectDist]⟩
        · exact ⟨0, by norm_num [fin4RectDist]⟩
      · refine ⟨by norm_num, fun p ↦ ?_⟩
        change ∃ y : Fin 4, @dist (Fin 4) fin4RectangleMetric.toDist y p = 5
        simp_rw [fin4RectangleMetric_dist]
        fin_cases p
        · exact ⟨2, by norm_num [fin4RectDist]⟩
        · exact ⟨3, by norm_num [fin4RectDist]⟩
        · exact ⟨0, by norm_num [fin4RectDist]⟩
        · exact ⟨1, by norm_num [fin4RectDist]⟩
  have hK : @IsKCentral (Fin 4) m 4 := by
    rw [isKCentral_iff, hC]
    refine ⟨(((Set.finite_singleton 5).insert 4).insert 3).insert 0, ?_⟩
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
  exact ⟨m, @centralGraph_eq_top_of_isKCentral_card (Fin 4) m _ _ hK, hK⟩

/-- An empty metric space cannot be `k`-central for any `k : ℕ`, because its center of distances
is `[0, ∞)`. -/
private lemma not_isKCentral_of_isEmpty (X : Type*) [MetricSpace X] [IsEmpty X] (k : ℕ) :
    ¬ IsKCentral X k := by
  intro hk
  have hC : centerOfDistances X = Set.Ici (0 : ℝ) := by
    ext t
    rw [mem_centerOfDistances_iff, Set.mem_Ici]
    exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, fun p ↦ IsEmpty.elim ‹IsEmpty X› p⟩⟩
  have hfin : (Set.Ici (0 : ℝ)).Finite := hC ▸ (isKCentral_iff.mp hk).1
  exact Set.Ici_infinite (0 : ℝ) hfin

/-- The empty order `0` does not admit a complete `0`-central metric space. -/
theorem not_admitsCompleteKCentralOfOrder_zero : ¬ AdmitsCompleteKCentralOfOrder 0 := by
  rintro ⟨m, _, hk⟩
  exact @not_isKCentral_of_isEmpty (Fin 0) m _ 0 hk

/-- Every odd order `n ≥ 3` fails to admit a complete `n`-central metric space. -/
theorem not_admitsCompleteKCentralOfOrder_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ AdmitsCompleteKCentralOfOrder n := by
  rintro ⟨m, _, hk⟩
  have hev : Even (Fintype.card (Fin n)) :=
    @even_card_of_isKCentral_card (Fin n) m _ (by rw [Fintype.card_fin]; omega)
      (by simpa only [Fintype.card_fin] using hk)
  rw [Fintype.card_fin] at hev
  exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- The complete self-central conjecture holds unconditionally for every finite type `X` of
cardinality at most `5`. -/
theorem completeSelfCentralConjectureFor_of_card_le_five (X : Type*) [Fintype X]
    (hcard : Fintype.card X ≤ 5) : CompleteSelfCentralConjectureFor X := by
  rw [completeSelfCentralConjectureFor_iff,
    exists_complete_kCentral_congr (Fintype.equivFin X) (Fintype.card X)]
  change AdmitsCompleteKCentralOfOrder (Fintype.card X) ↔
    Fintype.card X = 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 4
  interval_cases hn : Fintype.card X
  · exact ⟨fun h ↦ absurd h not_admitsCompleteKCentralOfOrder_zero, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ admitsCompleteKCentralOfOrder_one⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ admitsCompleteKCentralOfOrder_two⟩
  · exact ⟨fun h ↦ absurd h (not_admitsCompleteKCentralOfOrder_of_odd (by decide) (by decide)),
      fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ admitsCompleteKCentralOfOrder_four⟩
  · exact ⟨fun h ↦ absurd h (not_admitsCompleteKCentralOfOrder_of_odd (by decide) (by decide)),
      fun h ↦ by omega⟩

end CompleteSelfCentralConjecture

/-! ### 2. Ultrametric 3-Central Minimality Conjecture and 4-Point Analysis -/

section UltrametricThreeCentralMinimality

/-- Structural condition for an ultrametric space `X` whose diametrical graph is complete
bipartite with parts `X₁`, `X₂` satisfying `min X₁.ncard X₂.ncard = 2`, and whose central graph
is the union of `diametricalGraph X` with star graphs `S₁` on `X₁` and `S₂` on `X₂`. -/
def IsBipartiteDiametricalStarUnion (X : Type*) [MetricSpace X] : Prop :=
  ∃ X₁ X₂ : Set X,
    X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
    (∀ u v : X, (diametricalGraph X).Adj u v ↔
      (u ∈ X₁ ∧ v ∈ X₂) ∨ (u ∈ X₂ ∧ v ∈ X₁)) ∧
    min X₁.ncard X₂.ncard = 2 ∧
    ∃ (S₁ : SimpleGraph X₁) (S₂ : SimpleGraph X₂),
      S₁.IsStar ∧ S₂.IsStar ∧
      ∀ u v : X, (centralGraph X).Adj u v ↔
        (diametricalGraph X).Adj u v ∨
        (∃ hu : u ∈ X₁, ∃ hv : v ∈ X₁, S₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ hu : u ∈ X₂, ∃ hv : v ∈ X₂, S₂.Adj ⟨u, hu⟩ ⟨v, hv⟩)

/-- Definitional expansion of `IsBipartiteDiametricalStarUnion`. -/
lemma isBipartiteDiametricalStarUnion_def (X : Type*) [MetricSpace X] :
    IsBipartiteDiametricalStarUnion X =
      (∃ X₁ X₂ : Set X,
        X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
        (∀ u v : X, (diametricalGraph X).Adj u v ↔
          (u ∈ X₁ ∧ v ∈ X₂) ∨ (u ∈ X₂ ∧ v ∈ X₁)) ∧
        min X₁.ncard X₂.ncard = 2 ∧
        ∃ (S₁ : SimpleGraph X₁) (S₂ : SimpleGraph X₂),
          S₁.IsStar ∧ S₂.IsStar ∧
          ∀ u v : X, (centralGraph X).Adj u v ↔
            (diametricalGraph X).Adj u v ∨
            (∃ hu : u ∈ X₁, ∃ hv : v ∈ X₁, S₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
            (∃ hu : u ∈ X₂, ∃ hv : v ∈ X₂, S₂.Adj ⟨u, hu⟩ ⟨v, hv⟩)) := rfl

/-- Characterization of `IsBipartiteDiametricalStarUnion`. -/
lemma isBipartiteDiametricalStarUnion_iff {X : Type*} [MetricSpace X] :
    IsBipartiteDiametricalStarUnion X ↔
      ∃ X₁ X₂ : Set X,
        X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
        (∀ u v : X, (diametricalGraph X).Adj u v ↔
          (u ∈ X₁ ∧ v ∈ X₂) ∨ (u ∈ X₂ ∧ v ∈ X₁)) ∧
        min X₁.ncard X₂.ncard = 2 ∧
        ∃ (S₁ : SimpleGraph X₁) (S₂ : SimpleGraph X₂),
          S₁.IsStar ∧ S₂.IsStar ∧
          ∀ u v : X, (centralGraph X).Adj u v ↔
            (diametricalGraph X).Adj u v ∨
            (∃ hu : u ∈ X₁, ∃ hv : v ∈ X₁, S₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
            (∃ hu : u ∈ X₂, ∃ hv : v ∈ X₂, S₂.Adj ⟨u, hu⟩ ⟨v, hv⟩) := Iff.rfl

/-- Under `IsBipartiteDiametricalStarUnion X`, the diametrical graph `diametricalGraph X` is
complete bipartite (`IsCompleteKPartite (diametricalGraph X) 2`). -/
theorem isCompleteKPartite_diametricalGraph_of_isBipartiteDiametricalStarUnion
    {X : Type*} [MetricSpace X] (h : IsBipartiteDiametricalStarUnion X) :
    IsCompleteKPartite (diametricalGraph X) 2 := by
  obtain ⟨X₁, X₂, hne₁, hne₂, hdisj, huniv, hdiam, _⟩ := isBipartiteDiametricalStarUnion_iff.mp h
  rw [isCompleteKPartite_iff]
  refine ⟨le_rfl, fun i ↦ if i = 0 then X₁ else X₂, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hne₁
    · simpa using hne₂
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hdisj
    · simpa using hdisj.symm
    · exact absurd rfl hij
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ X₁ ∪ X₂ := huniv ▸ Set.mem_univ x
    rcases hx with hx1 | hx2
    · exact ⟨0, by simpa using hx1⟩
    · exact ⟨1, by simpa using hx2⟩
  · intro u v
    rw [hdiam u v]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨0, 1, by decide, by simpa using hu, by simpa using hv⟩
      · exact ⟨1, 0, by decide, by simpa using hu, by simpa using hv⟩
    · rintro ⟨i, j, hij, hui, hvj⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Or.inl ⟨by simpa using hui, by simpa using hvj⟩
      · exact Or.inr ⟨by simpa using hui, by simpa using hvj⟩
      · exact absurd rfl hij

private lemma mem_image_sym2_subtype {X : Type*} {A : Set X} (S : SimpleGraph A) (u v : X) :
    s(u, v) ∈ Sym2.map Subtype.val '' S.edgeSet ↔
      ∃ hu : u ∈ A, ∃ hv : v ∈ A, S.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · rintro ⟨e, he, hes⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      change s(a.1, b.1) = s(u, v) at hes
      rw [Sym2.eq_iff] at hes
      rcases hes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a.2, b.2, he⟩
      · exact ⟨b.2, a.2, he.symm⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (by rw [SimpleGraph.mem_edgeSet]; exact hadj), rfl⟩

private lemma ncard_image_sym2_star {X : Type*} [Finite X] {A : Set X} {S : SimpleGraph A}
    (hS : S.IsStar) :
    (Sym2.map (Subtype.val : A → X) '' S.edgeSet).ncard = A.ncard - 1 := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : A → X)) :=
    Sym2.map.injective Subtype.val_injective
  let _ : Fintype A := (Set.toFinite A).fintype
  rw [Set.ncard_image_of_injective _ hinj, ncard_edgeSet_of_isStar hS,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- A finite metric space `X` with `4 ≤ Fintype.card X` satisfying
`IsBipartiteDiametricalStarUnion X` has exactly `3 * Fintype.card X - 6` edges in
`centralGraph X`. -/
theorem ncard_edgeSet_centralGraph_of_isBipartiteDiametricalStarUnion
    {X : Type*} [MetricSpace X] [Fintype X] (hcard : 4 ≤ Fintype.card X)
    (h : IsBipartiteDiametricalStarUnion X) :
    (centralGraph X).edgeSet.ncard = 3 * Fintype.card X - 6 := by
  classical
  obtain ⟨X₁, X₂, _, _, hdisj, huniv, hdiam, hmin, S₁, S₂, hS₁, hS₂, hcent⟩ :=
    isBipartiteDiametricalStarUnion_iff.mp h
  let E₀ : Set (Sym2 X) := (diametricalGraph X).edgeSet
  let E₁ : Set (Sym2 X) := Sym2.map Subtype.val '' S₁.edgeSet
  let E₂ : Set (Sym2 X) := Sym2.map Subtype.val '' S₂.edgeSet
  have hedge : (centralGraph X).edgeSet = E₀ ∪ (E₁ ∪ E₂) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_union, SimpleGraph.mem_edgeSet, E₀]
      rw [mem_image_sym2_subtype S₁ u v, mem_image_sym2_subtype S₂ u v]
      exact hcent u v
  have hdisj0 : Disjoint E₀ (E₁ ∪ E₂) := by
    rw [Set.disjoint_left]
    intro e he0 he12
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (diametricalGraph X).Adj u v := by
        rw [← SimpleGraph.mem_edgeSet]
        exact he0
      rcases (hdiam u v).mp hadj with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · rcases he12 with he1 | he2
        · obtain ⟨_, hv1, _⟩ := (mem_image_sym2_subtype S₁ u v).mp he1
          exact Set.disjoint_left.mp hdisj hv1 hv2
        · obtain ⟨hu2, _, _⟩ := (mem_image_sym2_subtype S₂ u v).mp he2
          exact Set.disjoint_left.mp hdisj hu1 hu2
      · rcases he12 with he1 | he2
        · obtain ⟨hu1, _, _⟩ := (mem_image_sym2_subtype S₁ u v).mp he1
          exact Set.disjoint_left.mp hdisj hu1 hu2
        · obtain ⟨_, hv2, _⟩ := (mem_image_sym2_subtype S₂ u v).mp he2
          exact Set.disjoint_left.mp hdisj hv1 hv2
  have hdisj12 : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu1, _, _⟩ := (mem_image_sym2_subtype S₁ u v).mp he1
      obtain ⟨hu2, _, _⟩ := (mem_image_sym2_subtype S₂ u v).mp he2
      exact Set.disjoint_left.mp hdisj hu1 hu2
  have hE₀_card : E₀.ncard = X₁.ncard * X₂.ncard := by
    let f : X₁ × X₂ → Sym2 X := fun p ↦ s(p.1.1, p.2.1)
    have hf_inj : Function.Injective f := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
      simp only [f, Sym2.eq_iff] at hab
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
      · exact False.elim (Set.disjoint_left.mp hdisj a₁.2 (ha ▸ b₂.2))
    have hf_range : Set.range f = E₀ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_range, Prod.exists, Subtype.exists, E₀, SimpleGraph.mem_edgeSet]
        rw [hdiam u v]
        constructor
        · rintro ⟨a, ha, b, hb, hab⟩
          simp only [f, Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨ha, hb⟩
          · exact Or.inr ⟨hb, ha⟩
        · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
          · exact ⟨u, hu, v, hv, rfl⟩
          · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    rw [← hf_range, Set.ncard_range_of_injective hf_inj, Nat.card_prod,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hE₁_card : E₁.ncard = X₁.ncard - 1 := ncard_image_sym2_star hS₁
  have hE₂_card : E₂.ncard = X₂.ncard - 1 := ncard_image_sym2_star hS₂
  have hsum_parts : X₁.ncard + X₂.ncard = Fintype.card X := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite X₁) (Set.toFinite X₂), huniv,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hedge, Set.ncard_union_eq hdisj0 (Set.toFinite E₀) (Set.toFinite (E₁ ∪ E₂)),
    Set.ncard_union_eq hdisj12 (Set.toFinite E₁) (Set.toFinite E₂),
    hE₀_card, hE₁_card, hE₂_card]
  rcases min_cases X₁.ncard X₂.ncard with ⟨h1, _⟩ | ⟨h2, _⟩
  · have ha : X₁.ncard = 2 := h1.symm.trans hmin
    have hb : X₂.ncard = Fintype.card X - 2 := by omega
    rw [ha, hb]
    omega
  · have hb : X₂.ncard = 2 := h2.symm.trans hmin
    have ha : X₁.ncard = Fintype.card X - 2 := by omega
    rw [ha, hb]
    omega

/-- Local form of the 3-central ultrametric minimality conjecture on a finite metric space `X`
when `X` carries an ultrametric distance (comparing against all 3-central metric spaces `Y` of
the same cardinality in the same universe). -/
def UltrametricThreeCentralMinConjectureFor (X : Type u) [MetricSpace X] [Fintype X] : Prop :=
  IsUltrametricDist X → 4 ≤ Fintype.card X → IsKCentral X 3 →
    (IsBipartiteDiametricalStarUnion X ↔
      ∀ (Y : Type u) (m : MetricSpace Y) (f : Fintype Y),
        @IsKCentral Y m 3 → @Fintype.card Y f = Fintype.card X →
        (centralGraph X).edgeSet.ncard ≤
          (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard)

/-- Definitional expansion of `UltrametricThreeCentralMinConjectureFor`. -/
lemma ultrametricThreeCentralMinConjectureFor_def (X : Type u) [MetricSpace X] [Fintype X] :
    UltrametricThreeCentralMinConjectureFor X =
      (IsUltrametricDist X → 4 ≤ Fintype.card X → IsKCentral X 3 →
        (IsBipartiteDiametricalStarUnion X ↔
          ∀ (Y : Type u) (m : MetricSpace Y) (f : Fintype Y),
            @IsKCentral Y m 3 → @Fintype.card Y f = Fintype.card X →
            (centralGraph X).edgeSet.ncard ≤
              (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard)) := rfl

/-- Characterization of `UltrametricThreeCentralMinConjectureFor`. -/
lemma ultrametricThreeCentralMinConjectureFor_iff {X : Type u} [MetricSpace X] [Fintype X] :
    UltrametricThreeCentralMinConjectureFor X ↔
      (IsUltrametricDist X → 4 ≤ Fintype.card X → IsKCentral X 3 →
        (IsBipartiteDiametricalStarUnion X ↔
          ∀ (Y : Type u) (m : MetricSpace Y) (f : Fintype Y),
            @IsKCentral Y m 3 → @Fintype.card Y f = Fintype.card X →
            (centralGraph X).edgeSet.ncard ≤
              (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard)) := Iff.rfl

/-- Global form of the 3-central ultrametric minimality conjecture over all finite ultrametric
spaces `Fin n`. -/
def UltrametricThreeCentralMinConjecture : Prop :=
  ∀ (n : ℕ) (m : MetricSpace (Fin n)),
    @UltrametricThreeCentralMinConjectureFor (Fin n) m inferInstance

/-- Definitional expansion of `UltrametricThreeCentralMinConjecture`. -/
lemma ultrametricThreeCentralMinConjecture_def :
    UltrametricThreeCentralMinConjecture =
      (∀ (n : ℕ) (m : MetricSpace (Fin n)),
        @UltrametricThreeCentralMinConjectureFor (Fin n) m inferInstance) := rfl

/-- Characterization of `UltrametricThreeCentralMinConjecture`. -/
lemma ultrametricThreeCentralMinConjecture_iff :
    UltrametricThreeCentralMinConjecture ↔
      ∀ (n : ℕ) (m : MetricSpace (Fin n)),
        @UltrametricThreeCentralMinConjectureFor (Fin n) m inferInstance := Iff.rfl

/-- Ultrametric-competitor variant of `UltrametricThreeCentralMinConjectureFor`, restricting the
comparison spaces `(Y, ρ)` to 3-central ultrametric spaces of the same cardinality. -/
def UltrametricThreeCentralMinAmongUltrametricFor (X : Type u) [MetricSpace X]
    [Fintype X] : Prop :=
  IsUltrametricDist X → 4 ≤ Fintype.card X → IsKCentral X 3 →
    (IsBipartiteDiametricalStarUnion X ↔
      ∀ (Y : Type u) (m : MetricSpace Y),
        @IsUltrametricDist Y m.toDist → ∀ (f : Fintype Y),
        @IsKCentral Y m 3 → @Fintype.card Y f = Fintype.card X →
        (centralGraph X).edgeSet.ncard ≤
          (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard)

/-- Definitional expansion of `UltrametricThreeCentralMinAmongUltrametricFor`. -/
lemma ultrametricThreeCentralMinAmongUltrametricFor_def (X : Type u) [MetricSpace X]
    [Fintype X] :
    UltrametricThreeCentralMinAmongUltrametricFor X =
      (IsUltrametricDist X → 4 ≤ Fintype.card X → IsKCentral X 3 →
        (IsBipartiteDiametricalStarUnion X ↔
          ∀ (Y : Type u) (m : MetricSpace Y),
            @IsUltrametricDist Y m.toDist → ∀ (f : Fintype Y),
            @IsKCentral Y m 3 → @Fintype.card Y f = Fintype.card X →
            (centralGraph X).edgeSet.ncard ≤
              (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard)) := rfl

/-- Characterization of `UltrametricThreeCentralMinAmongUltrametricFor`. -/
lemma ultrametricThreeCentralMinAmongUltrametricFor_iff {X : Type u} [MetricSpace X]
    [Fintype X] :
    UltrametricThreeCentralMinAmongUltrametricFor X ↔
      (IsUltrametricDist X → 4 ≤ Fintype.card X → IsKCentral X 3 →
        (IsBipartiteDiametricalStarUnion X ↔
          ∀ (Y : Type u) (m : MetricSpace Y),
            @IsUltrametricDist Y m.toDist → ∀ (f : Fintype Y),
            @IsKCentral Y m 3 → @Fintype.card Y f = Fintype.card X →
            (centralGraph X).edgeSet.ncard ≤
              (@centralGraph Y m.toPseudoMetricSpace).edgeSet.ncard)) := Iff.rfl

/-- Global ultrametric-competitor variant of the 3-central ultrametric minimality conjecture
over all finite ultrametric spaces `Fin n`. -/
def UltrametricThreeCentralMinAmongUltrametricConjecture : Prop :=
  ∀ (n : ℕ) (m : MetricSpace (Fin n)),
    @UltrametricThreeCentralMinAmongUltrametricFor (Fin n) m inferInstance

/-- Definitional expansion of `UltrametricThreeCentralMinAmongUltrametricConjecture`. -/
lemma ultrametricThreeCentralMinAmongUltrametricConjecture_def :
    UltrametricThreeCentralMinAmongUltrametricConjecture =
      (∀ (n : ℕ) (m : MetricSpace (Fin n)),
        @UltrametricThreeCentralMinAmongUltrametricFor (Fin n) m inferInstance) := rfl

/-- Characterization of `UltrametricThreeCentralMinAmongUltrametricConjecture`. -/
lemma ultrametricThreeCentralMinAmongUltrametricConjecture_iff :
    UltrametricThreeCentralMinAmongUltrametricConjecture ↔
      ∀ (n : ℕ) (m : MetricSpace (Fin n)),
        @UltrametricThreeCentralMinAmongUltrametricFor (Fin n) m inferInstance := Iff.rfl

/-- The balanced four-point ultrametric on `Fin 4` with `d(0, 1) = d(2, 3) = 1` and all four
cross distances equal to `2`. -/
@[instance_reducible]
def fin4BalancedUltrametric : MetricSpace (Fin 4) where
  dist x y := if x = y then 0 else if x.val / 2 = y.val / 2 then 1 else 2
  dist_self x := by simp
  dist_comm x y := by fin_cases x <;> fin_cases y <;> rfl
  dist_triangle x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num at h

private lemma fin4BalancedUltrametric_dist (x y : Fin 4) :
    @dist (Fin 4) fin4BalancedUltrametric.toDist x y =
      if x = y then 0 else if x.val / 2 = y.val / 2 then 1 else 2 := rfl

/-- `fin4BalancedUltrametric` is an ultrametric space. -/
theorem isUltrametricDist_fin4BalancedUltrametric :
    @IsUltrametricDist (Fin 4) fin4BalancedUltrametric.toDist :=
  @IsUltrametricDist.mk (Fin 4) fin4BalancedUltrametric.toDist fun x y z ↦ by
    simp_rw [fin4BalancedUltrametric_dist]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num

private lemma centerOfDistances_fin4BalancedUltrametric :
    @centerOfDistances (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace = {0, 1, 2} := by
  ext t
  rw [@mem_centerOfDistances_iff (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨y, hy⟩ := hall 0
    change @dist (Fin 4) fin4BalancedUltrametric.toDist y 0 = t at hy
    rw [fin4BalancedUltrametric_dist] at hy
    fin_cases y <;> norm_num at hy <;> simp [← hy]
  · rintro (rfl | rfl | rfl)
    · exact ⟨le_rfl, fun p ↦ ⟨p, @dist_self _ fin4BalancedUltrametric.toPseudoMetricSpace p⟩⟩
    · refine ⟨by norm_num, fun p ↦ ?_⟩
      simp_rw [fin4BalancedUltrametric_dist]
      fin_cases p
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨3, by norm_num⟩
      · exact ⟨2, by norm_num⟩
    · refine ⟨by norm_num, fun p ↦ ?_⟩
      simp_rw [fin4BalancedUltrametric_dist]
      fin_cases p
      · exact ⟨2, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩

/-- `fin4BalancedUltrametric` is `3`-central. -/
theorem isKCentral_fin4BalancedUltrametric :
    @IsKCentral (Fin 4) fin4BalancedUltrametric 3 := by
  rw [@isKCentral_iff (Fin 4) fin4BalancedUltrametric 3, centerOfDistances_fin4BalancedUltrametric]
  refine ⟨((Set.finite_singleton 2).insert 1).insert 0, ?_⟩
  rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_singleton]

/-- `fin4BalancedUltrametric` satisfies `IsBipartiteDiametricalStarUnion` with parts `{0, 1}` and
`{2, 3}`. -/
theorem isBipartiteDiametricalStarUnion_fin4BalancedUltrametric :
    @IsBipartiteDiametricalStarUnion (Fin 4) fin4BalancedUltrametric := by
  have hdiam_eq :
      @Metric.diam (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace Set.univ = 2 := by
    refine le_antisymm ?_ ?_
    · refine @Metric.diam_le_of_forall_dist_le (Fin 4) Set.univ
        fin4BalancedUltrametric.toPseudoMetricSpace 2 (by norm_num) ?_
      intro x _ y _
      rw [fin4BalancedUltrametric_dist]
      fin_cases x <;> fin_cases y <;> norm_num
    · have h02 : @dist (Fin 4) fin4BalancedUltrametric.toDist 0 2 = 2 := by
        rw [fin4BalancedUltrametric_dist]; norm_num
      exact h02 ▸ @dist_le_diam_univ (Fin 4) fin4BalancedUltrametric _ 0 2
  let X₁ : Set (Fin 4) := {0, 1}
  let X₂ : Set (Fin 4) := {2, 3}
  have hne₁ : X₁.Nonempty := ⟨0, by simp [X₁]⟩
  have hne₂ : X₂.Nonempty := ⟨2, by simp [X₂]⟩
  have hdisj : Disjoint X₁ X₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    fin_cases x <;> simp [X₁, X₂] at hx1 hx2
  have huniv : X₁ ∪ X₂ = Set.univ := by
    ext x
    fin_cases x <;> simp [X₁, X₂]
  have hdiam_adj : ∀ u v : Fin 4,
      (@diametricalGraph (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace).Adj u v ↔
        (u ∈ X₁ ∧ v ∈ X₂) ∨ (u ∈ X₂ ∧ v ∈ X₁) := by
    intro u v
    rw [@diametricalGraph_adj (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace, hdiam_eq]
    rw [fin4BalancedUltrametric_dist]
    fin_cases u <;> fin_cases v <;> norm_num [X₁, X₂]
  have hmin : min X₁.ncard X₂.ncard = 2 := by
    have hc1 : X₁.ncard = 2 := by
      simp [X₁, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    have hc2 : X₂.ncard = 2 := by
      simp [X₂, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    rw [hc1, hc2, min_self]
  let S₁ : SimpleGraph X₁ := ⊤
  let S₂ : SimpleGraph X₂ := ⊤
  have isStar_pair : ∀ {a b : Fin 4} {A : Set (Fin 4)}, A = {a, b} →
      (⊤ : SimpleGraph A).IsStar := by
    intro a b A hA
    rw [isStar_iff_exists_center_all_adj_no_noncenter_adj]
    refine ⟨⟨a, by simp [hA]⟩, fun ⟨v, _⟩ hvc ↦ ?_, fun ⟨u, hu⟩ ⟨w, hw⟩ huc hwc hadj ↦ ?_⟩
    · exact fun h ↦ hvc (Subtype.ext (congrArg Subtype.val h).symm)
    · simp only [hA, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      rcases hu with rfl | rfl
      · exact False.elim (huc rfl)
      · rcases hw with rfl | rfl
        · exact False.elim (hwc rfl)
        · exact hadj rfl
  have hS₁ : S₁.IsStar := isStar_pair rfl
  have hS₂ : S₂.IsStar := isStar_pair rfl
  rw [@isBipartiteDiametricalStarUnion_iff (Fin 4) fin4BalancedUltrametric]
  refine ⟨X₁, X₂, hne₁, hne₂, hdisj, huniv, hdiam_adj, hmin, S₁, S₂, hS₁, hS₂, fun u v ↦ ?_⟩
  rw [@centralGraph_adj (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace,
    centerOfDistances_fin4BalancedUltrametric,
    @diametricalGraph_adj (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace, hdiam_eq]
  rw [fin4BalancedUltrametric_dist]
  fin_cases u <;> fin_cases v <;> norm_num [S₁, S₂, X₁, X₂]

/-- The central graph of `fin4BalancedUltrametric` has `6` edges. -/
theorem ncard_edgeSet_centralGraph_fin4BalancedUltrametric :
    (@centralGraph (Fin 4) fin4BalancedUltrametric.toPseudoMetricSpace).edgeSet.ncard = 6 := by
  have h6 := @ncard_edgeSet_centralGraph_of_isBipartiteDiametricalStarUnion
    (Fin 4) fin4BalancedUltrametric _ (by decide)
    isBipartiteDiametricalStarUnion_fin4BalancedUltrametric
  simpa using h6

/-- The four-point non-ultrametric space on `Fin 4` with distances `d(0, 2) = d(1, 3) = 2`,
`d(0, 3) = d(1, 2) = 3`, `d(0, 1) = 4`, and `d(2, 3) = 7 / 2`. -/
@[instance_reducible]
noncomputable def fin4CycleThreeCentralMetric : MetricSpace (Fin 4) where
  dist x y :=
    match x, y with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
    | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 2
    | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 3
    | 0, 1 | 1, 0 => 4
    | 2, 3 | 3, 2 => 7 / 2
  dist_self x := by fin_cases x <;> rfl
  dist_comm x y := by fin_cases x <;> fin_cases y <;> rfl
  dist_triangle x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    fin_cases x <;> fin_cases y <;> first | rfl | norm_num at h

private lemma fin4CycleThreeCentralMetric_dist (x y : Fin 4) :
    @dist (Fin 4) fin4CycleThreeCentralMetric.toDist x y =
      match x, y with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
      | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 2
      | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 3
      | 0, 1 | 1, 0 => 4
      | 2, 3 | 3, 2 => 7 / 2 := rfl

private lemma centerOfDistances_fin4CycleThreeCentralMetric :
    @centerOfDistances (Fin 4) fin4CycleThreeCentralMetric.toPseudoMetricSpace = {0, 2, 3} := by
  ext t
  rw [@mem_centerOfDistances_iff (Fin 4) fin4CycleThreeCentralMetric.toPseudoMetricSpace]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨y0, hy0⟩ := hall 0
    obtain ⟨y2, hy2⟩ := hall 2
    change @dist (Fin 4) fin4CycleThreeCentralMetric.toDist y0 0 = t at hy0
    change @dist (Fin 4) fin4CycleThreeCentralMetric.toDist y2 2 = t at hy2
    rw [fin4CycleThreeCentralMetric_dist] at hy0 hy2
    fin_cases y0 <;> fin_cases y2 <;> norm_num at hy0 hy2 <;>
      first | (rw [← hy0]; norm_num; done) | linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨le_rfl, fun p ↦ ⟨p, @dist_self _ fin4CycleThreeCentralMetric.toPseudoMetricSpace p⟩⟩
    · refine ⟨by norm_num, fun p ↦ ?_⟩
      simp_rw [fin4CycleThreeCentralMetric_dist]
      fin_cases p
      · exact ⟨2, by norm_num⟩
      · exact ⟨3, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · refine ⟨by norm_num, fun p ↦ ?_⟩
      simp_rw [fin4CycleThreeCentralMetric_dist]
      fin_cases p
      · exact ⟨3, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩

/-- `fin4CycleThreeCentralMetric` is `3`-central, with center of distances `{0, 2, 3}`. -/
theorem isKCentral_fin4CycleThreeCentralMetric :
    @IsKCentral (Fin 4) fin4CycleThreeCentralMetric 3 := by
  rw [@isKCentral_iff (Fin 4) fin4CycleThreeCentralMetric 3,
    centerOfDistances_fin4CycleThreeCentralMetric]
  refine ⟨((Set.finite_singleton 3).insert 2).insert 0, ?_⟩
  rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_singleton]

/-- The central graph of `fin4CycleThreeCentralMetric` is a `4`-cycle and therefore has `4`
edges. -/
theorem ncard_edgeSet_centralGraph_fin4CycleThreeCentralMetric :
    (@centralGraph (Fin 4) fin4CycleThreeCentralMetric.toPseudoMetricSpace).edgeSet.ncard = 4 := by
  let G := @centralGraph (Fin 4) fin4CycleThreeCentralMetric.toPseudoMetricSpace
  have hset : ∀ u v : Fin 4, G.Adj u v ↔
      match u with
      | 0 => v = 2 ∨ v = 3
      | 1 => v = 2 ∨ v = 3
      | 2 => v = 0 ∨ v = 1
      | 3 => v = 0 ∨ v = 1 := by
    intro u v
    dsimp only [G]
    rw [@centralGraph_adj (Fin 4) fin4CycleThreeCentralMetric.toPseudoMetricSpace,
      centerOfDistances_fin4CycleThreeCentralMetric]
    rw [fin4CycleThreeCentralMetric_dist]
    fin_cases u <;> fin_cases v <;> norm_num
  have hdeg : ∀ u : Fin 4, (G.neighborSet u).ncard = 2 := by
    intro u
    fin_cases u
    · have hN : G.neighborSet 0 = ({2, 3} : Set (Fin 4)) := by
        ext v; rw [SimpleGraph.mem_neighborSet, hset 0 v]; simp
      change (G.neighborSet 0).ncard = 2
      rw [hN, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
    · have hN : G.neighborSet 1 = ({2, 3} : Set (Fin 4)) := by
        ext v; rw [SimpleGraph.mem_neighborSet, hset 1 v]; simp
      change (G.neighborSet 1).ncard = 2
      rw [hN, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
    · have hN : G.neighborSet 2 = ({0, 1} : Set (Fin 4)) := by
        ext v; rw [SimpleGraph.mem_neighborSet, hset 2 v]; simp
      change (G.neighborSet 2).ncard = 2
      rw [hN, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
    · have hN : G.neighborSet 3 = ({0, 1} : Set (Fin 4)) := by
        ext v; rw [SimpleGraph.mem_neighborSet, hset 3 v]; simp
      change (G.neighborSet 3).ncard = 2
      rw [hN, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  have hsum := two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet G
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  dsimp only [G] at hsum
  omega

/-- Refutation of the unrestricted metric-competitor form `UltrametricThreeCentralMinConjecture`:
`fin4BalancedUltrametric` satisfies `IsBipartiteDiametricalStarUnion` with `6` edges, while the
non-ultrametric `3`-central space `fin4CycleThreeCentralMetric` on `Fin 4` has only `4` edges. -/
theorem not_ultrametricThreeCentralMinConjecture :
    ¬ UltrametricThreeCentralMinConjecture := by
  intro hconj
  rw [ultrametricThreeCentralMinConjecture_iff] at hconj
  have h4 := hconj 4 fin4BalancedUltrametric
  rw [@ultrametricThreeCentralMinConjectureFor_iff (Fin 4) fin4BalancedUltrametric
    inferInstance] at h4
  have hmin := (h4 isUltrametricDist_fin4BalancedUltrametric (by decide)
    isKCentral_fin4BalancedUltrametric).mp
    isBipartiteDiametricalStarUnion_fin4BalancedUltrametric
  have hle := hmin (Fin 4) fin4CycleThreeCentralMetric inferInstance
    isKCentral_fin4CycleThreeCentralMetric rfl
  rw [ncard_edgeSet_centralGraph_fin4BalancedUltrametric,
    ncard_edgeSet_centralGraph_fin4CycleThreeCentralMetric] at hle
  omega

end UltrametricThreeCentralMinimality

/-! ### 3. Minimum Central-Graph Edge Count and Minimum $k$-Central Cardinality -/

section ExtremalProblems

/-- Minimum number of edges in a nonempty central graph on a metric space of order `n`. -/
noncomputable def minCentralGraphEdgeCount (n : ℕ) : ℕ :=
  sInf {e : ℕ | ∃ m : MetricSpace (Fin n),
    @centralGraph (Fin n) m.toPseudoMetricSpace ≠ ⊥ ∧
    (@centralGraph (Fin n) m.toPseudoMetricSpace).edgeSet.ncard = e}

/-- Definitional expansion of `minCentralGraphEdgeCount`. -/
lemma minCentralGraphEdgeCount_def (n : ℕ) :
    minCentralGraphEdgeCount n =
      sInf {e : ℕ | ∃ m : MetricSpace (Fin n),
        @centralGraph (Fin n) m.toPseudoMetricSpace ≠ ⊥ ∧
        (@centralGraph (Fin n) m.toPseudoMetricSpace).edgeSet.ncard = e} := rfl

/-- For every `n ≥ 2`, the discrete metric on `Fin n` has a nonempty central graph, so the
feasible edge-count set for `minCentralGraphEdgeCount n` is nonempty. -/
theorem nonempty_centralGraphEdgeCountSet {n : ℕ} (hn : 2 ≤ n) :
    {e : ℕ | ∃ m : MetricSpace (Fin n),
      @centralGraph (Fin n) m.toPseudoMetricSpace ≠ ⊥ ∧
      (@centralGraph (Fin n) m.toPseudoMetricSpace).edgeSet.ncard = e}.Nonempty := by
  let m := discreteFinMetric n
  refine ⟨(@centralGraph (Fin n) m.toPseudoMetricSpace).edgeSet.ncard, m, ?_, rfl⟩
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have h1 : (1 : ℝ) ∈ @centerOfDistances (Fin n) m.toPseudoMetricSpace := by
    rw [mem_centerOfDistances_iff]
    refine ⟨by norm_num, fun p ↦ ?_⟩
    by_cases hp : p = u
    · refine ⟨v, ?_⟩
      change @dist (Fin n) (discreteFinMetric n).toDist v p = 1
      rw [discreteFinMetric_dist]
      simp [hp, huv.symm]
    · refine ⟨u, ?_⟩
      change @dist (Fin n) (discreteFinMetric n).toDist u p = 1
      rw [discreteFinMetric_dist]
      simp [Ne.symm hp]
  have hadj : (@centralGraph (Fin n) m.toPseudoMetricSpace).Adj u v := by
    rw [centralGraph_adj]
    refine ⟨huv, ?_⟩
    change @dist (Fin n) (discreteFinMetric n).toDist u v ∈ _
    rw [discreteFinMetric_dist]
    simpa [huv] using h1
  exact SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨u, v, hadj⟩

/-- For every `n ≥ 2`, there exists a metric space on `Fin n` with nonempty central graph
realizing `minCentralGraphEdgeCount n` edges. -/
theorem exists_metricSpace_ncard_edgeSet_eq_minCentralGraphEdgeCount {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : MetricSpace (Fin n),
      @centralGraph (Fin n) m.toPseudoMetricSpace ≠ ⊥ ∧
      (@centralGraph (Fin n) m.toPseudoMetricSpace).edgeSet.ncard = minCentralGraphEdgeCount n :=
  Nat.sInf_mem (nonempty_centralGraphEdgeCountSet hn)

/-- For every `n ≥ 2`, `n ≤ 2 * minCentralGraphEdgeCount n`. -/
theorem le_two_mul_minCentralGraphEdgeCount {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 * minCentralGraphEdgeCount n := by
  obtain ⟨m, hne, hed⟩ := exists_metricSpace_ncard_edgeSet_eq_minCentralGraphEdgeCount hn
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsum := @two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet (Fin n) _
    (@centralGraph (Fin n) m.toPseudoMetricSpace)
  have hdeg : ∀ v : Fin n,
      1 ≤ ((@centralGraph (Fin n) m.toPseudoMetricSpace).neighborSet v).ncard :=
    fun v ↦ @one_le_ncard_neighborSet_centralGraph_of_ne_bot (Fin n) m _ _ hne v
  have hle : ∑ _ : Fin n, (1 : ℕ) ≤
      ∑ v : Fin n, ((@centralGraph (Fin n) m.toPseudoMetricSpace).neighborSet v).ncard :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

/-- For `n = 2`, the minimum number of edges in a nonempty central graph is `1`. -/
theorem minCentralGraphEdgeCount_two : minCentralGraphEdgeCount 2 = 1 := by
  have hlow := le_two_mul_minCentralGraphEdgeCount (n := 2) (by decide)
  let m := discreteFinMetric 2
  have h1 : (1 : ℝ) ∈ @centerOfDistances (Fin 2) m.toPseudoMetricSpace := by
    rw [mem_centerOfDistances_iff]
    refine ⟨by norm_num, fun p ↦ ?_⟩
    change ∃ y : Fin 2, @dist (Fin 2) (discreteFinMetric 2).toDist y p = 1
    simp_rw [discreteFinMetric_dist]
    fin_cases p
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hne : @centralGraph (Fin 2) m.toPseudoMetricSpace ≠ ⊥ := by
    refine SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, ?_⟩
    rw [centralGraph_adj]
    refine ⟨by decide, ?_⟩
    change @dist (Fin 2) (discreteFinMetric 2).toDist 0 1 ∈ _
    rw [discreteFinMetric_dist]
    simpa using h1
  have hed : (@centralGraph (Fin 2) m.toPseudoMetricSpace).edgeSet.ncard = 1 := by
    have htop : @centralGraph (Fin 2) m.toPseudoMetricSpace = ⊤ := by
      ext u v
      rw [centralGraph_adj, SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
      change @dist (Fin 2) (discreteFinMetric 2).toDist u v ∈ _
      rw [discreteFinMetric_dist]
      simpa [huv] using h1
    have hsum := @two_mul_ncard_edgeSet_eq_sum_ncard_neighborSet (Fin 2) _
      (@centralGraph (Fin 2) m.toPseudoMetricSpace)
    have hdeg : ∀ v : Fin 2,
        ((@centralGraph (Fin 2) m.toPseudoMetricSpace).neighborSet v).ncard = 1 := by
      intro v
      rw [htop]
      fin_cases v
      · have hN : (⊤ : SimpleGraph (Fin 2)).neighborSet 0 = {1} := by
          ext w; fin_cases w <;> simp
        change ((⊤ : SimpleGraph (Fin 2)).neighborSet 0).ncard = 1
        rw [hN, Set.ncard_singleton]
      · have hN : (⊤ : SimpleGraph (Fin 2)).neighborSet 1 = {0} := by
          ext w; fin_cases w <;> simp
        change ((⊤ : SimpleGraph (Fin 2)).neighborSet 1).ncard = 1
        rw [hN, Set.ncard_singleton]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    omega
  have hle : minCentralGraphEdgeCount 2 ≤ 1 := by
    rw [minCentralGraphEdgeCount_def]
    exact Nat.sInf_le ⟨m, hne, hed⟩
  omega

/-- Smallest cardinality `n ≥ 1` of a finite set admitting a `k`-central metric space. -/
noncomputable def minCardKCentral (k : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ m : MetricSpace (Fin n), @IsKCentral (Fin n) m k}

/-- Definitional expansion of `minCardKCentral`. -/
lemma minCardKCentral_def (k : ℕ) :
    minCardKCentral k =
      sInf {n : ℕ | 1 ≤ n ∧ ∃ m : MetricSpace (Fin n), @IsKCentral (Fin n) m k} := rfl

private def boolCubeDiff (m : ℕ) (x y : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ x i ≠ y i

private lemma boolCubeDiff_nonempty_iff {m : ℕ} {x y : Fin m → Bool} :
    (boolCubeDiff m x y).Nonempty ↔ x ≠ y := by
  simp only [boolCubeDiff, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq, Function.ne_iff]

private def boolCubeDist (m : ℕ) (x y : Fin m → Bool) : ℝ :=
  if h : (boolCubeDiff m x y).Nonempty then ((boolCubeDiff m x y).max' h : ℕ) + 1 else 0

private lemma boolCubeDist_self (m : ℕ) (x : Fin m → Bool) : boolCubeDist m x x = 0 := by
  have h : ¬ (boolCubeDiff m x x).Nonempty := by
    rw [boolCubeDiff_nonempty_iff]
    exact not_not.mpr rfl
  simp [boolCubeDist, h]

private lemma boolCubeDist_comm (m : ℕ) (x y : Fin m → Bool) :
    boolCubeDist m x y = boolCubeDist m y x := by
  have hdiff : boolCubeDiff m x y = boolCubeDiff m y x := by
    ext i
    simp [boolCubeDiff, ne_comm]
  simp only [boolCubeDist, hdiff]

private lemma boolCubeDist_nonneg (m : ℕ) (x y : Fin m → Bool) : 0 ≤ boolCubeDist m x y := by
  dsimp only [boolCubeDist]
  split_ifs
  · positivity
  · rfl

private lemma boolCubeDist_ultra (m : ℕ) (x y z : Fin m → Bool) :
    boolCubeDist m x z ≤ max (boolCubeDist m x y) (boolCubeDist m y z) := by
  by_cases hxz : (boolCubeDiff m x z).Nonempty
  · let idx := (boolCubeDiff m x z).max' hxz
    have hmem : idx ∈ boolCubeDiff m x z := Finset.max'_mem _ hxz
    simp only [boolCubeDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hval : boolCubeDist m x z = (idx : ℕ) + 1 := by
      simp [boolCubeDist, hxz, idx]
    rw [hval]
    by_cases hxy : x idx = y idx
    · have hyz : y idx ≠ z idx := by rwa [← hxy]
      have hmem_yz : idx ∈ boolCubeDiff m y z := by
        simp [boolCubeDiff, hyz]
      have hne_yz : (boolCubeDiff m y z).Nonempty := ⟨idx, hmem_yz⟩
      have hle : idx ≤ (boolCubeDiff m y z).max' hne_yz := Finset.le_max' _ _ hmem_yz
      have hle_real : ((idx : ℕ) : ℝ) + 1 ≤ boolCubeDist m y z := by
        simp only [boolCubeDist, hne_yz, ↓reduceDIte]
        exact_mod_cast Nat.succ_le_succ hle
      exact hle_real.trans (le_max_right _ _)
    · have hmem_xy : idx ∈ boolCubeDiff m x y := by
        simp [boolCubeDiff, hxy]
      have hne_xy : (boolCubeDiff m x y).Nonempty := ⟨idx, hmem_xy⟩
      have hle : idx ≤ (boolCubeDiff m x y).max' hne_xy := Finset.le_max' _ _ hmem_xy
      have hle_real : ((idx : ℕ) : ℝ) + 1 ≤ boolCubeDist m x y := by
        simp only [boolCubeDist, hne_xy, ↓reduceDIte]
        exact_mod_cast Nat.succ_le_succ hle
      exact hle_real.trans (le_max_left _ _)
  · simp only [boolCubeDist, hxz, ↓reduceDIte]
    exact le_max_of_le_left (boolCubeDist_nonneg m x y)

@[instance_reducible]
private def boolCubeUltrametric (m : ℕ) : MetricSpace (Fin m → Bool) where
  dist := boolCubeDist m
  dist_self := boolCubeDist_self m
  dist_comm := boolCubeDist_comm m
  dist_triangle x y z :=
    (boolCubeDist_ultra m x y z).trans
      (max_le_add_of_nonneg (boolCubeDist_nonneg m x y) (boolCubeDist_nonneg m y z))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hne_diff : (boolCubeDiff m x y).Nonempty := boolCubeDiff_nonempty_iff.mpr hne
    have hpos : (0 : ℝ) < boolCubeDist m x y := by
      simp only [boolCubeDist, hne_diff, ↓reduceDIte]
      positivity
    exact hpos.ne' h

private lemma isKCentral_boolCubeUltrametric (m : ℕ) :
    @IsKCentral (Fin m → Bool) (boolCubeUltrametric m) (m + 1) := by
  let inst := boolCubeUltrametric m
  have hC : @centerOfDistances (Fin m → Bool) inst.toPseudoMetricSpace =
      (fun r : ℕ ↦ (r : ℝ)) '' (Set.Icc 0 m) := by
    ext t
    rw [mem_centerOfDistances_iff]
    constructor
    · rintro ⟨_, hall⟩
      let p0 : Fin m → Bool := fun _ ↦ false
      obtain ⟨y, hy⟩ := hall p0
      by_cases hne : (boolCubeDiff m y p0).Nonempty
      · refine ⟨((boolCubeDiff m y p0).max' hne : ℕ) + 1, ?_, ?_⟩
        · refine ⟨Nat.zero_le _, ?_⟩
          exact Nat.succ_le_of_lt ((boolCubeDiff m y p0).max' hne).isLt
        · change boolCubeDist m y p0 = t at hy
          simp only [boolCubeDist, hne, ↓reduceDIte] at hy
          push_cast
          exact hy
      · refine ⟨0, ⟨le_rfl, Nat.zero_le _⟩, ?_⟩
        change boolCubeDist m y p0 = t at hy
        simp only [boolCubeDist, hne, ↓reduceDIte] at hy
        simpa using hy
    · rintro ⟨r, hr, rfl⟩
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · refine ⟨by norm_num, fun p ↦ ⟨p, ?_⟩⟩
        simp
      · have hrm : r ≤ m := hr.2
        let idx : Fin m := ⟨r - 1, by omega⟩
        refine ⟨Nat.cast_nonneg r, fun p ↦ ?_⟩
        let y : Fin m → Bool := fun j ↦ if j = idx then !p j else p j
        have hdiff : boolCubeDiff m y p = {idx} := by
          ext j
          simp only [boolCubeDiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          by_cases hj : j = idx
          · simp [y, hj]
          · simp [y, hj]
        refine ⟨y, ?_⟩
        have hne : (boolCubeDiff m y p).Nonempty := by rw [hdiff]; exact ⟨idx, by simp⟩
        change boolCubeDist m y p = (r : ℝ)
        simp only [boolCubeDist, hne, ↓reduceDIte]
        have hmax : (boolCubeDiff m y p).max' hne = idx := by
          simp_rw [hdiff]
          exact Finset.max'_singleton idx
        rw [hmax]
        have hidx : (idx : ℕ) + 1 = r := by dsimp [idx]; omega
        exact_mod_cast hidx
  rw [isKCentral_iff, hC]
  refine ⟨(Set.finite_Icc 0 m).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Nat.card_Icc]
  omega

private lemma mem_cardKCentralSet_two_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) ∈ {n : ℕ | 1 ≤ n ∧ ∃ m : MetricSpace (Fin n), @IsKCentral (Fin n) m k} := by
  refine ⟨Nat.one_le_two_pow, ?_⟩
  have hcard : Fintype.card (Fin (k - 1) → Bool) = 2 ^ (k - 1) := by simp
  let e : (Fin (k - 1) → Bool) ≃ Fin (2 ^ (k - 1)) :=
    (Fintype.equivFin (Fin (k - 1) → Bool)).trans (finCongr hcard)
  have hk_eq : (k - 1) + 1 = k := by omega
  exact exists_kCentral_of_equiv e k
    ⟨boolCubeUltrametric (k - 1), hk_eq ▸ isKCentral_boolCubeUltrametric (k - 1)⟩

/-- For every `k ≥ 1`, there exists a `k`-central metric space on `Fin (2 ^ (k - 1))`, so the
feasible cardinality set for `minCardKCentral k` is nonempty. -/
theorem nonempty_cardKCentralSet {k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | 1 ≤ n ∧ ∃ m : MetricSpace (Fin n), @IsKCentral (Fin n) m k}.Nonempty :=
  ⟨2 ^ (k - 1), mem_cardKCentralSet_two_pow hk⟩

/-- Lower bound `k ≤ minCardKCentral k` for every `k ≥ 1`. -/
theorem le_minCardKCentral {k : ℕ} (hk : 1 ≤ k) : k ≤ minCardKCentral k := by
  rw [minCardKCentral_def]
  refine le_csInf (nonempty_cardKCentralSet hk) ?_
  rintro n ⟨hn1, m, hK⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle := @ncard_centerOfDistances_le_card (Fin n) m _ _
  rw [Fintype.card_fin] at hle
  rw [(@isKCentral_iff_ncard_eq (Fin n) m _ _ k).mp hK] at hle
  exact hle

/-- Exponential upper bound `minCardKCentral k ≤ 2 ^ (k - 1)` for every `k ≥ 1`, realized by
the binary-cube ultrametric on `Fin (k - 1) → Bool`. -/
theorem minCardKCentral_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    minCardKCentral k ≤ 2 ^ (k - 1) := by
  rw [minCardKCentral_def]
  exact Nat.sInf_le (mem_cardKCentralSet_two_pow hk)

/-- Exact value `minCardKCentral 1 = 1`. -/
theorem minCardKCentral_one : minCardKCentral 1 = 1 := by
  have h1 := le_minCardKCentral (k := 1) (by decide)
  have h2 := minCardKCentral_le_two_pow (k := 1) (by decide)
  norm_num at h2
  omega

/-- Exact value `minCardKCentral 2 = 2`. -/
theorem minCardKCentral_two : minCardKCentral 2 = 2 := by
  have h1 := le_minCardKCentral (k := 2) (by decide)
  have h2 := minCardKCentral_le_two_pow (k := 2) (by decide)
  norm_num at h2
  omega

/-- Exact value `minCardKCentral 3 = 4`. -/
theorem minCardKCentral_three : minCardKCentral 3 = 4 := by
  have h1 := le_minCardKCentral (k := 3) (by decide)
  have h2 := minCardKCentral_le_two_pow (k := 3) (by decide)
  norm_num at h2
  have hne3 : minCardKCentral 3 ≠ 3 := by
    intro heq
    have hmem : minCardKCentral 3 ∈
        {n : ℕ | 1 ≤ n ∧ ∃ m : MetricSpace (Fin n), @IsKCentral (Fin n) m 3} :=
      Nat.sInf_mem (nonempty_cardKCentralSet (k := 3) (by decide))
    rw [heq] at hmem
    obtain ⟨_, m, hK⟩ := hmem
    have htop := @centralGraph_eq_top_of_isKCentral_card (Fin 3) m _ ⟨0⟩ (by simpa using hK)
    have hadm : AdmitsCompleteKCentralOfOrder 3 := ⟨m, htop, hK⟩
    exact not_admitsCompleteKCentralOfOrder_of_odd (by decide) (by decide) hadm
  omega

/-- Exact value `minCardKCentral 4 = 4`. -/
theorem minCardKCentral_four : minCardKCentral 4 = 4 := by
  have h1 := le_minCardKCentral (k := 4) (by decide)
  obtain ⟨m, _, hK⟩ := admitsCompleteKCentralOfOrder_four
  have h2 : minCardKCentral 4 ≤ 4 := by
    rw [minCardKCentral_def]
    exact Nat.sInf_le ⟨by decide, m, hK⟩
  omega

end ExtremalProblems

end Papers.arxiv_2610_11596
