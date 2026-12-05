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
# Characterization of Bicentral Graphs of Finite Metric Spaces

This module formalizes under standard Lean axioms the characterization of bicentral graphs
of finite metric spaces and the equivalence between nonempty central graphs and bicentral
central graphs on a given finite vertex set.

## Main declarations

- **General `IsKCentral` / `IsBicentral` and equality consequences**:
  `Papers.arxiv_2610_11596.nonempty_of_isKCentral`,
  `Papers.arxiv_2610_11596.centralGraph_ne_bot_of_isBicentral`,
  `Papers.arxiv_2610_11596.centerOfDistances_eq_pair_diam_of_diametricalGraph_eq_centralGraph`,
  `Papers.arxiv_2610_11596.isBicentral_of_diametricalGraph_eq_centralGraph`.
- **Characterization of bicentral graphs**:
  `Papers.arxiv_2610_11596.one_le_ncard_neighborSet_of_isBicentral_iso`,
  `exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet`
  (in `Papers.arxiv_2610_11596`),
  `Papers.arxiv_2610_11596.bicentral_characterization_tfae`,
  `Papers.arxiv_2610_11596.bicentral_characterization_tfae_degree`,
  `Papers.arxiv_2610_11596.exists_metricSpace_isBicentral_centralGraph_iso_iff`.
- **Nonempty central graphs vs. bicentral realizations**:
  `Papers.arxiv_2610_11596.exists_metricSpace_centralGraph_eq_ne_bot_iff_isBicentral`.

## Source correspondence

Corresponds to Oleksiy Dovgoshey and Olga Rovenska, *"On the Graph Corresponding to Center of
Distances of Metric Space"*, `arXiv:2610.11596v1`:
- Section 3, Theorem 3.8:
  `Papers.arxiv_2610_11596.bicentral_characterization_tfae`,
  `Papers.arxiv_2610_11596.bicentral_characterization_tfae_degree`,
  `exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet`,
  `Papers.arxiv_2610_11596.exists_metricSpace_isBicentral_centralGraph_iso_iff`,
  `Papers.arxiv_2610_11596.one_le_ncard_neighborSet_of_isBicentral_iso`.
- Section 3, Corollary 3.9:
  `Papers.arxiv_2610_11596.exists_metricSpace_centralGraph_eq_ne_bot_iff_isBicentral`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

universe u v

/-! ### 1. Elementary Consequences of Bicentrality and Diametrical-Central Equality -/

/-- A `k`-central metric space is nonempty, since an empty metric space has infinite center of
distances `[0, ∞)`. -/
theorem nonempty_of_isKCentral {Y : Type*} [MetricSpace Y] {k : ℕ} (hk : IsKCentral Y k) :
    Nonempty Y := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hsub : Set.Ici (0 : ℝ) ⊆ centerOfDistances Y := by
    intro t ht
    exact mem_centerOfDistances_iff.mpr ⟨ht, fun p ↦ IsEmpty.elim hne p⟩
  have hfin : (centerOfDistances Y).Finite := (isKCentral_iff.mp hk).1
  exact (Set.Ici_infinite (0 : ℝ)).mono hsub hfin

/-- The central graph of any bicentral metric space has at least one edge. -/
theorem centralGraph_ne_bot_of_isBicentral {Y : Type*} [MetricSpace Y] (hbi : IsBicentral Y) :
    centralGraph Y ≠ ⊥ := by
  have : Nonempty Y := nonempty_of_isKCentral (isBicentral_iff.mp hbi)
  intro hbot
  have hC : centerOfDistances Y = {0} :=
    (centralGraph_eq_bot_iff_centerOfDistances_eq_singleton Y).mp hbot
  have hcard : (centerOfDistances Y).ncard = 2 := isBicentral_iff_ncard_eq_two.mp hbi
  rw [hC, Set.ncard_singleton] at hcard
  omega

/-- If a finite nontrivial metric space has `diametricalGraph X = centralGraph X`, then its
center of distances is `{0, Metric.diam (Set.univ : Set X)}`. -/
theorem centerOfDistances_eq_pair_diam_of_diametricalGraph_eq_centralGraph
    (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X]
    (h : diametricalGraph X = centralGraph X) :
    centerOfDistances X = {0, Metric.diam (Set.univ : Set X)} := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨p⟩ := ‹Nontrivial X›.to_nonempty
    obtain ⟨y, hy⟩ := exists_dist_eq_of_mem_centerOfDistances ht p
    by_cases hyp : y = p
    · subst hyp
      simp [← hy]
    · have hadj : (centralGraph X).Adj y p := centralGraph_adj.mpr ⟨hyp, hy ▸ ht⟩
      rw [← h, diametricalGraph_adj] at hadj
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton_iff.mpr (hy.symm.trans hadj.2))
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht_diam
    · exact zero_mem_centerOfDistances X
    · rw [Set.mem_singleton_iff] at ht_diam
      subst ht_diam
      obtain ⟨u, v, hne, huv⟩ := exists_ne_dist_eq_diam_univ X
      have hadj : (diametricalGraph X).Adj u v := diametricalGraph_adj.mpr ⟨hne, huv⟩
      rw [h, centralGraph_adj] at hadj
      exact huv ▸ hadj.2

/-- If a finite nontrivial metric space satisfies `diametricalGraph X = centralGraph X`, then it
is bicentral. -/
theorem isBicentral_of_diametricalGraph_eq_centralGraph
    (X : Type*) [MetricSpace X] [Finite X] [Nontrivial X]
    (h : diametricalGraph X = centralGraph X) :
    IsBicentral X := by
  rw [isBicentral_iff_ncard_eq_two,
    centerOfDistances_eq_pair_diam_of_diametricalGraph_eq_centralGraph X h]
  exact Set.ncard_pair (diam_univ_pos X).ne

/-! ### 2. Characterization of Bicentral Graphs -/

/-- If `H` on a finite vertex type `X` is isomorphic to the central graph of a bicentral metric
space `Y`, then every vertex of `H` has at least one neighbor. -/
theorem one_le_ncard_neighborSet_of_isBicentral_iso {X : Type u} {Y : Type v}
    [Finite X] [MetricSpace Y] (hbi : IsBicentral Y) {H : SimpleGraph X}
    (e : centralGraph Y ≃g H) (u : X) :
    1 ≤ (H.neighborSet u).ncard := by
  have hfinY : Finite Y := Equiv.finite_iff e.toEquiv |>.mpr ‹Finite X›
  have hneY : Nonempty Y := ⟨e.symm u⟩
  have hneBot : centralGraph Y ≠ ⊥ := centralGraph_ne_bot_of_isBicentral hbi
  have hdegY : 1 ≤ ((centralGraph Y).neighborSet (e.symm u)).ncard :=
    one_le_ncard_neighborSet_centralGraph_of_ne_bot Y hneBot (e.symm u)
  have hcongr : ((centralGraph Y).neighborSet (e.symm u)).ncard = (H.neighborSet u).ncard := by
    simpa only [e.apply_symm_apply] using ncard_neighborSet_congr e (e.symm u)
  omega

private noncomputable def bicentralEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] :
    Hᶜ.edgeFinset ≃ Fin Hᶜ.edgeFinset.card :=
  (Fintype.equivFin Hᶜ.edgeFinset).trans (finCongr (Fintype.card_coe Hᶜ.edgeFinset))

private noncomputable def bicentralWeight {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (s : Sym2 X) : ℝ :=
  if hs : s ∈ Hᶜ.edgeFinset then
    1 + (((bicentralEquiv H ⟨s, hs⟩ : ℕ) + 1 : ℕ) : ℝ) / ((Hᶜ.edgeFinset.card : ℝ) + 2)
  else 0

private lemma bicentralWeight_bounds {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] {s : Sym2 X} (hs : s ∈ Hᶜ.edgeFinset) :
    1 < bicentralWeight H s ∧ bicentralWeight H s < 2 := by
  have hdef :
      bicentralWeight H s =
        1 + (((bicentralEquiv H ⟨s, hs⟩ : ℕ) + 1 : ℕ) : ℝ) / ((Hᶜ.edgeFinset.card : ℝ) + 2) :=
    dite_eq_left hs
  have hlt : (bicentralEquiv H ⟨s, hs⟩ : ℕ) < Hᶜ.edgeFinset.card :=
    (bicentralEquiv H ⟨s, hs⟩).isLt
  have hden_pos : (0 : ℝ) < (Hᶜ.edgeFinset.card : ℝ) + 2 := by positivity
  have hnum_pos : (0 : ℝ) < (((bicentralEquiv H ⟨s, hs⟩ : ℕ) + 1 : ℕ) : ℝ) := by positivity
  have hnum_lt : (((bicentralEquiv H ⟨s, hs⟩ : ℕ) + 1 : ℕ) : ℝ) <
      (Hᶜ.edgeFinset.card : ℝ) + 2 := by
    exact_mod_cast (by omega : (bicentralEquiv H ⟨s, hs⟩ : ℕ) + 1 < Hᶜ.edgeFinset.card + 2)
  rw [hdef]
  exact ⟨by linarith [div_pos hnum_pos hden_pos], by linarith [(div_lt_one hden_pos).mpr hnum_lt]⟩

private lemma bicentralWeight_inj {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] {s₁ s₂ : Sym2 X}
    (hs₁ : s₁ ∈ Hᶜ.edgeFinset) (hs₂ : s₂ ∈ Hᶜ.edgeFinset)
    (heq : bicentralWeight H s₁ = bicentralWeight H s₂) : s₁ = s₂ := by
  have heq' :
      1 + (((bicentralEquiv H ⟨s₁, hs₁⟩ : ℕ) + 1 : ℕ) : ℝ) / ((Hᶜ.edgeFinset.card : ℝ) + 2) =
      1 + (((bicentralEquiv H ⟨s₂, hs₂⟩ : ℕ) + 1 : ℕ) : ℝ) / ((Hᶜ.edgeFinset.card : ℝ) + 2) := by
    simpa only [bicentralWeight, dite_eq_left hs₁, dite_eq_left hs₂] using heq
  have hden_ne : ((Hᶜ.edgeFinset.card : ℝ) + 2) ≠ 0 := by positivity
  have hdiv :
      (((bicentralEquiv H ⟨s₁, hs₁⟩ : ℕ) + 1 : ℕ) : ℝ) / ((Hᶜ.edgeFinset.card : ℝ) + 2) =
      (((bicentralEquiv H ⟨s₂, hs₂⟩ : ℕ) + 1 : ℕ) : ℝ) / ((Hᶜ.edgeFinset.card : ℝ) + 2) := by
    linarith
  have hnat_real :
      (((bicentralEquiv H ⟨s₁, hs₁⟩ : ℕ) + 1 : ℕ) : ℝ) =
      (((bicentralEquiv H ⟨s₂, hs₂⟩ : ℕ) + 1 : ℕ) : ℝ) :=
    (div_left_inj₀ hden_ne).mp hdiv
  have hnat : (bicentralEquiv H ⟨s₁, hs₁⟩ : ℕ) + 1 = (bicentralEquiv H ⟨s₂, hs₂⟩ : ℕ) + 1 := by
    exact_mod_cast hnat_real
  have hfin : bicentralEquiv H ⟨s₁, hs₁⟩ = bicentralEquiv H ⟨s₂, hs₂⟩ := Fin.ext (by omega)
  exact congrArg Subtype.val ((bicentralEquiv H).injective hfin)

private noncomputable def bicentralDist {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (x y : X) : ℝ :=
  if x = y then 0 else if H.Adj x y then 2 else bicentralWeight H s(x, y)

private lemma mem_compl_edgeFinset_of_ne_not_adj {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] {x y : X} (hne : x ≠ y) (hnadj : ¬ H.Adj x y) :
    s(x, y) ∈ Hᶜ.edgeFinset :=
  Hᶜ.mem_edgeFinset.mpr ((H.compl_adj x y).mpr ⟨hne, hnadj⟩)

private lemma bicentralDist_bounds {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] {x y : X} (hne : x ≠ y) :
    1 ≤ bicentralDist H x y ∧ bicentralDist H x y ≤ 2 := by
  by_cases hadj : H.Adj x y
  · simp only [bicentralDist, ite_eq_right hne, ite_eq_left hadj]
    norm_num
  · have hfb := bicentralWeight_bounds H (mem_compl_edgeFinset_of_ne_not_adj H hne hadj)
    simp only [bicentralDist, ite_eq_right hne, ite_eq_right hadj]
    exact ⟨hfb.1.le, hfb.2.le⟩

private lemma bicentralDist_self {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (x : X) :
    bicentralDist H x x = 0 :=
  ite_eq_left rfl

private lemma bicentralDist_comm {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (x y : X) :
    bicentralDist H x y = bicentralDist H y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [bicentralDist, ite_eq_right hxy, ite_eq_right hyx, H.adj_comm, Sym2.eq_swap]

private lemma bicentralDist_triangle {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (x y z : X) :
    bicentralDist H x z ≤ bicentralDist H x y + bicentralDist H y z := by
  have hnonneg : ∀ a b : X, 0 ≤ bicentralDist H a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [bicentralDist_self]
    · linarith [(bicentralDist_bounds H hab).1]
  by_cases hxz : x = z
  · subst hxz; rw [bicentralDist_self]; linarith [hnonneg x y, hnonneg y x]
  · by_cases hxy : x = y
    · subst hxy; rw [bicentralDist_self, zero_add]
    · by_cases hyz : y = z
      · subst hyz; rw [bicentralDist_self, add_zero]
      · linarith [(bicentralDist_bounds H hxz).2,
          (bicentralDist_bounds H hxy).1, (bicentralDist_bounds H hyz).1]

@[instance_reducible]
private noncomputable def bicentralMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] : MetricSpace X where
  dist := bicentralDist H
  dist_self := bicentralDist_self H
  dist_comm := bicentralDist_comm H
  dist_triangle := bicentralDist_triangle H
  eq_of_dist_eq_zero {x y} h0 := by
    by_contra hne
    linarith [(bicentralDist_bounds H hne).1]

private lemma diam_bicentralMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) (H : SimpleGraph X) [DecidableRel H.Adj]
    (hdeg : ∀ u : X, 1 ≤ (H.neighborSet u).ncard) :
    @Metric.diam X (bicentralMetricSpace H).toPseudoMetricSpace Set.univ = 2 := by
  let _ : MetricSpace X := bicentralMetricSpace H
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p₀⟩ := hnt.to_nonempty
  obtain ⟨y₀, hy₀⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := H.neighborSet p₀) (by have := hdeg p₀; omega)
  have hne : y₀ ≠ p₀ := (H.ne_of_adj ((SimpleGraph.mem_neighborSet H p₀ y₀).mp hy₀)).symm
  have hadj : H.Adj y₀ p₀ := ((SimpleGraph.mem_neighborSet H p₀ y₀).mp hy₀).symm
  have hle : Metric.diam (Set.univ : Set X) ≤ 2 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; rw [dist_self]; norm_num
    · exact (bicentralDist_bounds H hxy).2
  have hge : 2 ≤ Metric.diam (Set.univ : Set X) := by
    have hdist : dist y₀ p₀ = 2 := by
      change bicentralDist H y₀ p₀ = 2
      simp only [bicentralDist, ite_eq_right hne, ite_eq_left hadj]
    exact hdist ▸ dist_le_diam_univ y₀ p₀
  exact le_antisymm hle hge

private lemma diametricalGraph_bicentralMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) (H : SimpleGraph X) [DecidableRel H.Adj]
    (hdeg : ∀ u : X, 1 ≤ (H.neighborSet u).ncard) :
    H = @diametricalGraph X (bicentralMetricSpace H).toPseudoMetricSpace := by
  let _ : MetricSpace X := bicentralMetricSpace H
  have hdiam := diam_bicentralMetricSpace hX H hdeg
  ext u v
  rw [diametricalGraph_adj, hdiam]
  constructor
  · intro hadj
    have hne : u ≠ v := H.ne_of_adj hadj
    refine ⟨hne, ?_⟩
    change bicentralDist H u v = 2
    simp only [bicentralDist, ite_eq_right hne, ite_eq_left hadj]
  · rintro ⟨hne, hdist⟩
    by_contra hnadj
    have hlt : dist u v < 2 := by
      change bicentralDist H u v < 2
      simp only [bicentralDist, ite_eq_right hne, ite_eq_right hnadj]
      exact (bicentralWeight_bounds H (mem_compl_edgeFinset_of_ne_not_adj H hne hnadj)).2
    linarith

private lemma centerOfDistances_bicentralMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 2 ≤ Fintype.card X) (H : SimpleGraph X) [DecidableRel H.Adj]
    (hdeg : ∀ u : X, 1 ≤ (H.neighborSet u).ncard) :
    @centerOfDistances X (bicentralMetricSpace H).toPseudoMetricSpace = {0, 2} := by
  let _ : MetricSpace X := bicentralMetricSpace H
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnbr : ∀ p : X, ∃ y : X, H.Adj p y := fun p ↦ by
    obtain ⟨y, hy⟩ :=
      Set.nonempty_of_ncard_ne_zero (s := H.neighborSet p) (by have := hdeg p; omega)
    exact ⟨y, (SimpleGraph.mem_neighborSet H p y).mp hy⟩
  apply Set.Subset.antisymm
  · intro t ht
    by_contra ht_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_not
    obtain ⟨ht0, ht2⟩ := ht_not
    obtain ⟨p₀⟩ := hnt.to_nonempty
    obtain ⟨y₀, hy₀⟩ := exists_dist_eq_of_mem_centerOfDistances ht p₀
    have hne₀ : y₀ ≠ p₀ := fun heq ↦ ht0 (by subst heq; simpa [dist_self] using hy₀.symm)
    have hnadj₀ : ¬ H.Adj y₀ p₀ := fun hadj ↦ by
      have hdist : dist y₀ p₀ = 2 := by
        change bicentralDist H y₀ p₀ = 2
        simp only [bicentralDist, ite_eq_right hne₀, ite_eq_left hadj]
      exact ht2 (hy₀.symm.trans hdist)
    have hs₀ := mem_compl_edgeFinset_of_ne_not_adj H hne₀ hnadj₀
    have hft₀ : bicentralWeight H s(y₀, p₀) = t := by
      have : bicentralDist H y₀ p₀ = t := hy₀
      simpa only [bicentralDist, ite_eq_right hne₀, ite_eq_right hnadj₀] using this
    by_cases hcard2 : Fintype.card X = 2
    · obtain ⟨w, hw⟩ := hnbr p₀
      have hwp : w ≠ p₀ := (H.ne_of_adj hw).symm
      have huniv : ({p₀, y₀} : Finset X) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hne₀.symm, hcard2]
      have hw_mem : w ∈ ({p₀, y₀} : Finset X) := huniv ▸ Finset.mem_univ w
      rcases Finset.mem_insert.mp hw_mem with rfl | hw_eq
      · exact hwp rfl
      · rw [Finset.mem_singleton] at hw_eq
        subst hw_eq
        exact hnadj₀ hw.symm
    · have hlt_card : ({y₀, p₀} : Finset X).card < Fintype.card X := by
        have := Finset.card_pair hne₀
        omega
      have hne_univ : ({y₀, p₀} : Finset X) ≠ Finset.univ := fun heq ↦ by
        rw [heq, Finset.card_univ] at hlt_card
        exact lt_irrefl _ hlt_card
      obtain ⟨z₀, _, hz₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne_univ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₀
      obtain ⟨hzy, hzp⟩ := hz₀
      obtain ⟨xStar, hxStar⟩ := exists_dist_eq_of_mem_centerOfDistances ht z₀
      have hne₁ : xStar ≠ z₀ := fun heq ↦ ht0 (by subst heq; simpa [dist_self] using hxStar.symm)
      have hnadj₁ : ¬ H.Adj xStar z₀ := fun hadj ↦ by
        have hdist : dist xStar z₀ = 2 := by
          change bicentralDist H xStar z₀ = 2
          simp only [bicentralDist, ite_eq_right hne₁, ite_eq_left hadj]
        exact ht2 (hxStar.symm.trans hdist)
      have hs₁ := mem_compl_edgeFinset_of_ne_not_adj H hne₁ hnadj₁
      have hft₁ : bicentralWeight H s(xStar, z₀) = t := by
        have : bicentralDist H xStar z₀ = t := hxStar
        simpa only [bicentralDist, ite_eq_right hne₁, ite_eq_right hnadj₁] using this
      have hsym : s(xStar, z₀) = s(y₀, p₀) :=
        bicentralWeight_inj H hs₁ hs₀ (hft₁.trans hft₀.symm)
      have hz_mem : z₀ ∈ s(y₀, p₀) := by rw [← hsym]; exact Sym2.mem_mk_right xStar z₀
      rcases Sym2.mem_iff.mp hz_mem with rfl | rfl
      · exact hzy rfl
      · exact hzp rfl
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht2
    · exact zero_mem_centerOfDistances X
    · rw [Set.mem_singleton_iff] at ht2
      subst ht2
      refine mem_centerOfDistances_iff.mpr ⟨by norm_num, fun p ↦ ?_⟩
      obtain ⟨y, hy⟩ := hnbr p
      refine ⟨y, ?_⟩
      change bicentralDist H y p = 2
      simp only [bicentralDist, ite_eq_right (H.ne_of_adj hy).symm, ite_eq_left hy.symm]

/-- On a finite type `X` with `2 ≤ Fintype.card X`, if every vertex of `H : SimpleGraph X` has at
least one neighbor, then there exists a metric space structure `m` on `X` which is bicentral and
realizes `H` simultaneously as its diametrical graph and as its central graph. -/
theorem exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet
    {X : Type u} [Fintype X] (hX : 2 ≤ Fintype.card X) {H : SimpleGraph X}
    (hdeg : ∀ u : X, 1 ≤ (H.neighborSet u).ncard) :
    ∃ m : MetricSpace X,
      H = @diametricalGraph X m.toPseudoMetricSpace ∧
      H = @centralGraph X m.toPseudoMetricSpace ∧
      @IsBicentral X m := by
  classical
  let m : MetricSpace X := bicentralMetricSpace H
  let _ : MetricSpace X := m
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam := diam_bicentralMetricSpace hX H hdeg
  have hH_diam := diametricalGraph_bicentralMetricSpace hX H hdeg
  have hC := centerOfDistances_bicentralMetricSpace hX H hdeg
  have hdiam_cent : diametricalGraph X = centralGraph X := by
    ext u v
    rw [diametricalGraph_adj, centralGraph_adj, hdiam, hC]
    constructor
    · rintro ⟨hne, hdist⟩
      exact ⟨hne, Set.mem_insert_of_mem 0 (Set.mem_singleton_iff.mpr hdist)⟩
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, ?_⟩
      rcases Set.mem_insert_iff.mp hmem with h0 | h2
      · exact False.elim ((dist_ne_zero.mpr hne) h0)
      · exact Set.mem_singleton_iff.mp h2
  exact ⟨m, hH_diam, hH_diam.trans hdiam_cent,
    isBicentral_of_diametricalGraph_eq_centralGraph X hdiam_cent⟩

/-- Three-way characterization of finite graphs `H` of order at least `2` that arise as
bicentral central graphs: simultaneous realization as diametrical and central graph, abstract
bicentral central-graph isomorphism, and minimum neighbor cardinality at least `1`. -/
theorem bicentral_characterization_tfae {X : Type u} [Fintype X] (hX : 2 ≤ Fintype.card X)
    (H : SimpleGraph X) :
    List.TFAE
      [ ∃ m : MetricSpace X,
          H = @diametricalGraph X m.toPseudoMetricSpace ∧
          H = @centralGraph X m.toPseudoMetricSpace,
        ∃ (Y : Type u) (m : MetricSpace Y),
          @IsBicentral Y m ∧ Nonempty (@centralGraph Y m.toPseudoMetricSpace ≃g H),
        ∀ u : X, 1 ≤ (H.neighborSet u).ncard ] := by
  tfae_have 1 → 2 := by
    rintro ⟨m, hdiam, hcent⟩
    let _ : MetricSpace X := m
    have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hbi : IsBicentral X :=
      isBicentral_of_diametricalGraph_eq_centralGraph X (hdiam.symm.trans hcent)
    refine ⟨X, m, hbi, ⟨?_⟩⟩
    exact { toEquiv := Equiv.refl X, map_rel_iff' := fun {u v} ↦ by rw [← hcent]; rfl }
  tfae_have 2 → 3 := by
    rintro ⟨Y, m, hbi, ⟨e⟩⟩ u
    let _ : MetricSpace Y := m
    exact one_le_ncard_neighborSet_of_isBicentral_iso hbi e u
  tfae_have 3 → 1 := by
    intro hdeg
    obtain ⟨m, hdiam, hcent, _⟩ :=
      exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet hX hdeg
    exact ⟨m, hdiam, hcent⟩
  tfae_finish

/-- `SimpleGraph.degree` variant of the three-way characterization of bicentral graphs. -/
theorem bicentral_characterization_tfae_degree {X : Type u} [Fintype X]
    (hX : 2 ≤ Fintype.card X) (H : SimpleGraph X) [DecidableRel H.Adj] :
    List.TFAE
      [ ∃ m : MetricSpace X,
          H = @diametricalGraph X m.toPseudoMetricSpace ∧
          H = @centralGraph X m.toPseudoMetricSpace,
        ∃ (Y : Type u) (m : MetricSpace Y),
          @IsBicentral Y m ∧ Nonempty (@centralGraph Y m.toPseudoMetricSpace ≃g H),
        ∀ u : X, 1 ≤ H.degree u ] := by
  simpa only [← ncard_neighborSet_eq_degree] using bicentral_characterization_tfae hX H

/-- On a finite vertex type `X` of cardinality at least `2`, `H` is isomorphic to the central
graph of some bicentral metric space if and only if every vertex of `H` has at least one
neighbor. -/
theorem exists_metricSpace_isBicentral_centralGraph_iso_iff {X : Type u} [Fintype X]
    (hX : 2 ≤ Fintype.card X) (H : SimpleGraph X) :
    (∃ (Y : Type u) (m : MetricSpace Y),
      @IsBicentral Y m ∧ Nonempty (@centralGraph Y m.toPseudoMetricSpace ≃g H)) ↔
    ∀ u : X, 1 ≤ (H.neighborSet u).ncard :=
  (bicentral_characterization_tfae hX H).out 2 3

/-! ### 3. Nonempty Central Graphs vs. Bicentral Realizations -/

/-- For any finite type `X` and simple graph `H` on `X`, `H` is the central graph of some
metric space with nonempty central graph if and only if `H` is the central graph of some
bicentral metric space on `X`. -/
theorem exists_metricSpace_centralGraph_eq_ne_bot_iff_isBicentral
    {X : Type u} [Finite X] (H : SimpleGraph X) :
    (∃ m : MetricSpace X,
      @centralGraph X m.toPseudoMetricSpace = H ∧
      @centralGraph X m.toPseudoMetricSpace ≠ ⊥) ↔
    (∃ d : MetricSpace X,
      @centralGraph X d.toPseudoMetricSpace = H ∧
      @IsBicentral X d) := by
  constructor
  · rintro ⟨m, hcent, hne_bot⟩
    let _ : MetricSpace X := m
    let _ : Fintype X := Fintype.ofFinite X
    obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne_bot
    have hne : u ≠ v := (centralGraph X).ne_of_adj huv
    have hnt : Nontrivial X := ⟨⟨u, v, hne⟩⟩
    have hX : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    have hdeg : ∀ w : X, 1 ≤ (H.neighborSet w).ncard := by
      intro w
      rw [← hcent]
      exact one_le_ncard_neighborSet_centralGraph_of_ne_bot X hne_bot w
    obtain ⟨d, _, hd_cent, hd_bi⟩ :=
      exists_metricSpace_eq_diametricalGraph_eq_centralGraph_of_one_le_ncard_neighborSet hX hdeg
    exact ⟨d, hd_cent.symm, hd_bi⟩
  · rintro ⟨d, hcent, hbi⟩
    let _ : MetricSpace X := d
    exact ⟨d, hcent, centralGraph_ne_bot_of_isBicentral hbi⟩

end Papers.arxiv_2610_11596
