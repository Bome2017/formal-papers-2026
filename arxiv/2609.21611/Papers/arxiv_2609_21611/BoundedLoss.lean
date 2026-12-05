module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The circle as a
   topological fractal", arXiv:2609.21611, https://arxiv.org/abs/2609.21611. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_21611.ArcCutLemma

/-!
# Bounded-Loss Covering Estimate on Metric Circles

Formalization of Section 5 (`\label{lem:loss}`) of Benjamin Vejnar, *The circle as a topological
fractal* (`arXiv:2609.21611`).

## Main declarations
- `coveringNumber_sub_image_le_twelve`: if $f, g : S \to S$ are nonexpanding maps of a metric
  circle $(S, \rho)$ whose images $A = f(S)$ and $B = g(S)$ are nondegenerate proper closed arcs
  covering $S$, and $u, v \in S$ map to the two endpoints of $A$, then every nondegenerate
  closed arc $J \subseteq S$ with $\mathrm{int}_S(J) \cap \{u, v\} = \emptyset$ satisfies
  $0 \le N_\varepsilon(J) - N_\varepsilon(f(J)) \le 12$ for every $\varepsilon > 0$
  (`\label{lem:loss}`).

## Axioms
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex`:
  - `\eqref{eq:5.1}`--`\eqref{eq:5.5}`, `\label{lem:loss}`: `coveringNumber_sub_image_le_twelve`.
-/

public section

namespace Papers.arxiv_2609_21611

noncomputable section

open Set Filter
open scoped NNReal

section BoundedLoss

private lemma unitAddCircle_coe_eq_coe_iff {x y : ℝ} :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩⟩

private lemma isClosedArc_circleIcc_of_lt {a b : ℝ} (hab : a < b) (hlen : b - a < 1) :
    IsClosedArc UnitAddCircle (Dynamics.circleIcc a b) ∧
      arcEndpoints (Dynamics.circleIcc a b) = {(a : UnitAddCircle), (b : UnitAddCircle)} := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨harc, hend⟩ := isClosedArc_circleExp_Icc
    (mul_lt_mul_of_pos_left hab h2pi)
    (by nlinarith)
  let e := unitAddCircleHomeomorphCircle
  have himg : e.symm '' (Circle.exp '' Set.Icc (2 * Real.pi * a) (2 * Real.pi * b)) =
      Dynamics.circleIcc a b := by
    ext u
    rw [Dynamics.mem_circleIcc_iff]
    constructor
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨θ / (2 * Real.pi),
        ⟨(le_div_iff₀' h2pi).mpr hθ.1, (div_le_iff₀' h2pi).mpr hθ.2⟩, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, unitAddCircleHomeomorphCircle_coe, mul_div_cancel₀ _ h2pi.ne']
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t),
        ⟨2 * Real.pi * t,
          ⟨mul_le_mul_of_nonneg_left ht.1 h2pi.le, mul_le_mul_of_nonneg_left ht.2 h2pi.le⟩,
          rfl⟩, ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
  refine ⟨himg ▸ harc.image_homeomorph e.symm, ?_⟩
  rw [← himg, arcEndpoints_image_homeomorph e.symm, hend]
  ext u
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩
    · left; apply e.injective; rw [e.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
    · right; apply e.injective; rw [e.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
  · rintro (rfl | rfl)
    · refine ⟨Circle.exp (2 * Real.pi * a), Or.inl rfl, ?_⟩
      apply e.injective; rw [e.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
    · refine ⟨Circle.exp (2 * Real.pi * b), Or.inr rfl, ?_⟩
      apply e.injective; rw [e.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]

private lemma isClosed_image_of_isClosedArc {S : Type*} [TopologicalSpace S]
    {A : Set S} (hA : IsClosedArc S A) {h : S → S} (hh : Continuous h) {H : Set S}
    (hH_conn : IsConnected H) (hHA : h '' H ⊆ A) (hend : arcEndpoints A ⊆ h '' H) :
    h '' H = A := by
  obtain ⟨e⟩ := hA
  obtain ⟨heq_end, _⟩ := IsClosedArc.arcEndpoints_eq_pair e
  have h0_mem : ((e.symm 0 : A) : S) ∈ h '' H := hend (by simp [heq_end])
  have h1_mem : ((e.symm 1 : A) : S) ∈ h '' H := hend (by simp [heq_end])
  obtain ⟨x₀, hx₀H, hx₀⟩ := h0_mem
  obtain ⟨x₁, hx₁H, hx₁⟩ := h1_mem
  let g : H → unitInterval := fun x ↦ e ⟨h x.1, hHA ⟨x.1, x.2, rfl⟩⟩
  have hg_cont : Continuous g :=
    e.continuous.comp ((hh.comp continuous_subtype_val).subtype_mk _)
  have hconnH : ConnectedSpace H := isConnected_iff_connectedSpace.mp hH_conn
  have hpre : IsPreconnected (Set.range g) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image g hg_cont.continuousOn
  have h0g : (0 : unitInterval) ∈ Set.range g := by
    refine ⟨⟨x₀, hx₀H⟩, ?_⟩
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Subtype.ext hx₀
  have h1g : (1 : unitInterval) ∈ Set.range g := by
    refine ⟨⟨x₁, hx₁H⟩, ?_⟩
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Subtype.ext hx₁
  have hord : (Set.range g).OrdConnected :=
    isPreconnected_iff_ordConnected.mp hpre
  have hrange_univ : Set.range g = Set.univ := by
    ext t
    refine ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ ?_⟩
    exact hord.out h0g h1g ⟨t.2.1, t.2.2⟩
  refine Subset.antisymm hHA fun y hyA ↦ ?_
  have ht : e ⟨y, hyA⟩ ∈ Set.range g := hrange_univ.symm ▸ Set.mem_univ _
  obtain ⟨x, hx⟩ := ht
  have hy_eq : h x.1 = y := congrArg Subtype.val (e.injective hx)
  exact ⟨x.1, x.2, hy_eq⟩

private lemma exists_two_arcs_partition_of_ne {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ Circle) {u v : S} (huv : u ≠ v) :
    ∃ H₁ H₂ : Set S,
      IsClosedArc S H₁ ∧ IsClosedArc S H₂ ∧
      H₁ ∪ H₂ = Set.univ ∧
      Disjoint (interior H₁) (interior H₂) ∧
      arcEndpoints H₁ = {u, v} ∧
      arcEndpoints H₂ = {u, v} := by
  let e₀ : S ≃ₜ UnitAddCircle :=
    (e.trans unitAddCircleHomeomorphCircle.symm).trans
      (Homeomorph.addRight (-(e.trans unitAddCircleHomeomorphCircle.symm u)))
  have he₀_u : e₀ u = 0 := by simp [e₀]
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (e₀ v) : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 (e₀ v)).2
  have htv : (t : UnitAddCircle) = e₀ v := AddCircle.coe_equivIco
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro h0
    apply huv
    apply e₀.injective
    rw [he₀_u, ← htv, ← h0, AddCircle.coe_zero]
  let H₁' : Set UnitAddCircle := Dynamics.circleIcc 0 t
  let H₂' : Set UnitAddCircle := Dynamics.circleIcc t 1
  obtain ⟨harc1', hend1'⟩ := isClosedArc_circleIcc_of_lt ht_pos (by linarith [ht.2])
  obtain ⟨harc2', hend2'⟩ :=
    isClosedArc_circleIcc_of_lt (a := t) (b := 1) ht.2 (by linarith [ht_pos])
  refine ⟨e₀.symm '' H₁', e₀.symm '' H₂',
    harc1'.image_homeomorph e₀.symm, harc2'.image_homeomorph e₀.symm, ?_, ?_, ?_, ?_⟩
  · rw [← Set.image_union]
    have hunion' : H₁' ∪ H₂' = Set.univ := by
      ext z
      simp only [H₁', H₂', Set.mem_union, Set.mem_univ, iff_true, Dynamics.mem_circleIcc_iff]
      let s : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
      have hs : s ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
      have hsz : (s : UnitAddCircle) = z := AddCircle.coe_equivIco
      by_cases hst : s ≤ t
      · exact Or.inl ⟨s, ⟨hs.1, hst⟩, hsz⟩
      · exact Or.inr ⟨s, ⟨le_of_not_ge hst, hs.2.le⟩, hsz⟩
    rw [hunion', Set.image_univ, e₀.symm.surjective.range_eq]
  · rw [← e₀.symm.image_interior, ← e₀.symm.image_interior,
      Set.disjoint_image_iff e₀.symm.injective]
    rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [ht.2]),
      Dynamics.interior_circleIcc_eq_circleIoo (by linarith [ht_pos])]
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs12⟩
    obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_coe_iff.mp hs12
    have hdiff : s₂ - s₁ = (k : ℝ) := hk
    have hk1 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith [hs₁.2, hs₂.1])
    have hk2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs₁.1, hs₂.2])
    omega
  · rw [arcEndpoints_image_homeomorph e₀.symm, hend1']
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, AddCircle.coe_zero, htv]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · left; exact he₀_u ▸ e₀.symm_apply_apply u
      · right; exact e₀.symm_apply_apply v
    · rintro (h | h)
      · rw [h]; exact ⟨0, Or.inl rfl, by rw [← he₀_u, e₀.symm_apply_apply]⟩
      · rw [h]; exact ⟨e₀ v, Or.inr rfl, e₀.symm_apply_apply v⟩
  · rw [arcEndpoints_image_homeomorph e₀.symm, hend2']
    have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, htv, h1]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · right; exact e₀.symm_apply_apply v
      · left; exact he₀_u ▸ e₀.symm_apply_apply u
    · rintro (h | h)
      · rw [h]; exact ⟨0, Or.inr rfl, by rw [← he₀_u, e₀.symm_apply_apply]⟩
      · rw [h]; exact ⟨e₀ v, Or.inl rfl, e₀.symm_apply_apply v⟩

private lemma two_mul_coveringNumber_range_le {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {g : S → S} (hg : LipschitzWith 1 g)
    (hB : IsClosedArc S (Set.range g)) {ε : ℝ} (hε : 0 < ε) :
    2 * coveringNumber ε (Set.range g) ≤ coveringNumber ε (Set.univ : Set S) + 4 := by
  classical
  obtain ⟨b₁, b₂, hb12, hendB⟩ := hB.exists_pair_ne_arcEndpoints
  have hb₁_mem : b₁ ∈ Set.range g := (show b₁ ∈ arcEndpoints (Set.range g) by simp [hendB]).1
  have hb₂_mem : b₂ ∈ Set.range g := (show b₂ ∈ arcEndpoints (Set.range g) by simp [hendB]).1
  obtain ⟨u', rfl⟩ := hb₁_mem
  obtain ⟨v', rfl⟩ := hb₂_mem
  have huv' : u' ≠ v' := fun h ↦ hb12 (congrArg g h)
  obtain ⟨H₁, H₂, harc1, harc2, hunion, hdisj, hend1, hend2⟩ :=
    exists_two_arcs_partition_of_ne e huv'
  have hgH1 : g '' H₁ = Set.range g := by
    refine isClosed_image_of_isClosedArc hB hg.continuous harc1.isConnected
      (Set.image_subset_range g H₁) ?_
    rw [hendB]
    rintro z (rfl | rfl)
    · exact ⟨u', (show u' ∈ arcEndpoints H₁ by simp [hend1]).1, rfl⟩
    · exact ⟨v', (show v' ∈ arcEndpoints H₁ by simp [hend1]).1, rfl⟩
  have hgH2 : g '' H₂ = Set.range g := by
    refine isClosed_image_of_isClosedArc hB hg.continuous harc2.isConnected
      (Set.image_subset_range g H₂) ?_
    rw [hendB]
    rintro z (rfl | rfl)
    · exact ⟨u', (show u' ∈ arcEndpoints H₂ by simp [hend2]).1, rfl⟩
    · exact ⟨v', (show v' ∈ arcEndpoints H₂ by simp [hend2]).1, rfl⟩
  let P : Finset (Set S) := {H₁, H₂}
  have hH12_ne : H₁ ≠ H₂ := by
    intro h
    have huniv' : H₁ = Set.univ := by simpa [h] using hunion
    let e' := e.trans unitAddCircleHomeomorphCircle.symm
    have harc_univ : IsClosedArc UnitAddCircle Set.univ := by
      have : e' '' H₁ = Set.univ := by rw [huniv', Set.image_univ, e'.surjective.range_eq]
      exact this ▸ harc1.image_homeomorph e'
    obtain ⟨ψ⟩ := harc_univ
    let p0 : UnitAddCircle :=
      ((ψ.symm ⟨1 / 2, by norm_num, by norm_num⟩ : Set.univ) : UnitAddCircle)
    have hp0 : p0 ∈ arcEndpoints (Set.univ : Set UnitAddCircle) := by
      refine ⟨Set.mem_univ p0, ?_⟩
      have hp0_eq : (p0 : UnitAddCircle) =
          (((AddCircle.equivIco (1 : ℝ) 0 p0 : ℝ)) : UnitAddCircle) := AddCircle.coe_equivIco.symm
      rw [hp0_eq, ← Set.compl_eq_univ_sdiff, ← Dynamics.circleIoo_eq_compl_singleton]
      exact ((convex_Ioo _ _).isConnected (Set.nonempty_Ioo.mpr (by linarith))).image _
        (AddCircle.continuous_mk' 1).continuousOn
    obtain ⟨heqψ, _⟩ := IsClosedArc.arcEndpoints_eq_pair ψ
    rw [heqψ] at hp0
    simp only [p0, Set.mem_insert_iff, Set.mem_singleton_iff] at hp0
    rcases hp0 with h0 | h1
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 0 :=
        ψ.symm.injective (Subtype.ext h0)
      norm_num [Subtype.ext_iff] at this
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        ψ.symm.injective (Subtype.ext h1)
      norm_num [Subtype.ext_iff] at this
  have hP_card : P.card = 2 := Finset.card_pair hH12_ne
  have hP_union : (⋃ I ∈ P, I) = Set.univ := by
    ext x; simp [P, ← hunion]
  have hP_disj : (P : Set (Set S)).PairwiseDisjoint interior := by
    intro I₁ hI₁ I₂ hI₂ hne
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hI₁ hI₂
    rcases hI₁ with rfl | rfl <;> rcases hI₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hne rfl).elim
  have hconnS : IsConnected (Set.univ : Set S) := by
    rw [← e.symm.surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image e.symm e.symm.continuous.continuousOn
  have hcut := sum_coveringNumber_le_of_isClosedArc_partition e hε P
    (by
      intro I hI
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl
      · exact harc1
      · exact harc2)
    hP_disj (hP_union ▸ hconnS)
  rw [Finset.sum_pair hH12_ne, hP_union, hP_card] at hcut
  have h1 := coveringNumber_image_le_of_lipschitzWith_one e hε hg H₁
  have h2 := coveringNumber_image_le_of_lipschitzWith_one e hε hg H₂
  rw [hgH1] at h1
  rw [hgH2] at h2
  omega

private lemma exists_four_arc_partition_with_subarc {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ Circle) {u v : S} (huv : u ≠ v) {J : Set S} (hJ : IsClosedArc S J)
    (hJ_int : Disjoint (interior J) {u, v}) :
    ∃ (H₁ H₂ : Set S) (P₁ P₂ : Finset (Set S)),
      IsClosedArc S H₁ ∧ IsClosedArc S H₂ ∧
      H₁ ∪ H₂ = Set.univ ∧
      arcEndpoints H₁ = {u, v} ∧ arcEndpoints H₂ = {u, v} ∧
      (⋃ I ∈ P₁, I) = H₁ ∧ (⋃ I ∈ P₂, I) = H₂ ∧
      Disjoint P₁ P₂ ∧
      (P₁ ∪ P₂).card ≤ 4 ∧
      J ∈ P₁ ∪ P₂ ∧
      (∀ I ∈ P₁ ∪ P₂, IsClosedArc S I) ∧
      ((P₁ ∪ P₂ : Finset (Set S)) : Set (Set S)).PairwiseDisjoint interior := by
  classical
  let e₀ : S ≃ₜ UnitAddCircle :=
    (e.trans unitAddCircleHomeomorphCircle.symm).trans
      (Homeomorph.addRight (-(e.trans unitAddCircleHomeomorphCircle.symm u)))
  have he₀_u : e₀ u = 0 := by simp [e₀]
  let tv : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (e₀ v) : ℝ)
  have htv_mem : tv ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 (e₀ v)).2
  have htv_eq : (tv : UnitAddCircle) = e₀ v := AddCircle.coe_equivIco
  have htv_pos : 0 < tv := by
    refine lt_of_le_of_ne htv_mem.1 fun h0 ↦ huv (e₀.injective ?_)
    rw [he₀_u, ← htv_eq, ← h0, AddCircle.coe_zero]
  let H₁' : Set UnitAddCircle := Dynamics.circleIcc 0 tv
  let H₂' : Set UnitAddCircle := Dynamics.circleIcc tv 1
  obtain ⟨harc1', hend1'⟩ := isClosedArc_circleIcc_of_lt htv_pos (by linarith [htv_mem.2])
  obtain ⟨harc2', hend2'⟩ :=
    isClosedArc_circleIcc_of_lt (a := tv) (b := 1) htv_mem.2 (by linarith [htv_pos])
  have hJ'_arc : IsClosedArc UnitAddCircle (e₀ '' J) := hJ.image_homeomorph e₀
  have hJ'_univ : e₀ '' J ≠ Set.univ := by
    intro h
    obtain ⟨ψ⟩ := hJ'_arc
    let p0 : UnitAddCircle := ((ψ.symm ⟨1 / 2, by norm_num, by norm_num⟩ : e₀ '' J) : UnitAddCircle)
    have hp0 : p0 ∈ arcEndpoints (e₀ '' J) := by
      rw [h]
      refine ⟨Set.mem_univ p0, ?_⟩
      have hp0_eq : (p0 : UnitAddCircle) =
          (((AddCircle.equivIco (1 : ℝ) 0 p0 : ℝ)) : UnitAddCircle) := AddCircle.coe_equivIco.symm
      rw [hp0_eq, ← Set.compl_eq_univ_sdiff, ← Dynamics.circleIoo_eq_compl_singleton]
      exact ((convex_Ioo _ _).isConnected (Set.nonempty_Ioo.mpr (by linarith))).image _
        (AddCircle.continuous_mk' 1).continuousOn
    obtain ⟨heqψ, _⟩ := IsClosedArc.arcEndpoints_eq_pair ψ
    rw [heqψ] at hp0
    simp only [p0, Set.mem_insert_iff, Set.mem_singleton_iff] at hp0
    rcases hp0 with h0 | h1
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 0 :=
        ψ.symm.injective (Subtype.ext h0)
      norm_num [Subtype.ext_iff] at this
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        ψ.symm.injective (Subtype.ext h1)
      norm_num [Subtype.ext_iff] at this
  have ht2 : T2Space S := e.isEmbedding.t2Space
  have hJ'_closed : IsClosed (e₀ '' J) := e₀.isClosed_image.mpr hJ.isClosed
  have hJ'_conn : IsConnected (e₀ '' J) := hJ.isConnected.image e₀ e₀.continuous.continuousOn
  let eC := unitAddCircleHomeomorphCircle
  obtain ⟨α₀, β₀, hαβ₀, hlen₀, heqC⟩ :=
    TauCeti.exists_eq_circleExp_image_Icc
      (eC.isClosed_image.mpr hJ'_closed)
      (hJ'_conn.image eC eC.continuous.continuousOn).isPreconnected
      (hJ'_conn.image eC eC.continuous.continuousOn).nonempty
      (by
        intro h
        apply hJ'_univ
        ext z
        refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
        obtain ⟨w, _, hwz⟩ := h.symm ▸ Set.mem_univ (eC z)
        rwa [← eC.injective hwz])
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let a₀ : ℝ := α₀ / (2 * Real.pi)
  let b₀ : ℝ := β₀ / (2 * Real.pi)
  have ha₀b₀ : a₀ < b₀ := by
    rcases eq_or_lt_of_le hαβ₀ with rfl | hlt
    · exfalso
      obtain ⟨x, y, hxy, hendJ⟩ := hJ.exists_pair_ne_arcEndpoints
      have hxC : eC (e₀ x) ∈ Circle.exp '' Set.Icc α₀ α₀ :=
        heqC ▸ ⟨e₀ x, ⟨x, (show x ∈ arcEndpoints J by simp [hendJ]).1, rfl⟩, rfl⟩
      have hyC : eC (e₀ y) ∈ Circle.exp '' Set.Icc α₀ α₀ :=
        heqC ▸ ⟨e₀ y, ⟨y, (show y ∈ arcEndpoints J by simp [hendJ]).1, rfl⟩, rfl⟩
      simp only [Set.Icc_self, Set.image_singleton, Set.mem_singleton_iff] at hxC hyC
      exact hxy (e₀.injective (eC.injective (hxC.trans hyC.symm)))
    · exact div_lt_div_of_pos_right hlt h2pi
  have hlen_ab₀ : b₀ - a₀ < 1 := by
    dsimp [a₀, b₀]
    rw [← sub_div, div_lt_one h2pi]
    exact hlen₀
  have hJ'_eq₀ : e₀ '' J = Dynamics.circleIcc a₀ b₀ := by
    ext z
    have hiff : z ∈ e₀ '' J ↔ eC z ∈ eC '' (e₀ '' J) :=
      ⟨fun hz ↦ ⟨z, hz, rfl⟩, by rintro ⟨w, _, hwz⟩; rwa [← eC.injective hwz]⟩
    rw [hiff, heqC, Dynamics.mem_circleIcc_iff]
    constructor
    · rintro ⟨θ, hθ, hθz⟩
      refine ⟨θ / (2 * Real.pi),
        ⟨div_le_div_of_nonneg_right hθ.1 h2pi.le, div_le_div_of_nonneg_right hθ.2 h2pi.le⟩, ?_⟩
      apply eC.injective
      rw [unitAddCircleHomeomorphCircle_coe, mul_div_cancel₀ _ h2pi.ne', hθz]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨2 * Real.pi * t,
        ⟨(div_le_iff₀' h2pi).mp ht.1, (le_div_iff₀' h2pi).mp ht.2⟩, ?_⟩
      rw [unitAddCircleHomeomorphCircle_coe]
  let k : ℤ := Int.floor a₀
  let α : ℝ := a₀ - (k : ℝ)
  let β : ℝ := b₀ - (k : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le a₀)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a₀)
  have hαβ : α < β := sub_lt_sub_right ha₀b₀ _
  have hlen_αβ : β - α < 1 := by dsimp [α, β]; linarith
  have hJ'_eq : e₀ '' J = Dynamics.circleIcc α β := by
    rw [hJ'_eq₀]
    have hshift : Dynamics.circleIcc α β = Dynamics.circleIcc (α + (k : ℤ)) (β + (k : ℤ)) :=
      (Dynamics.circleIcc_add_int α β k).symm
    simpa [α, β, sub_add_cancel] using hshift.symm
  have hJ'_int_disj : Disjoint (Dynamics.circleIoo α β) {(0 : UnitAddCircle), e₀ v} := by
    have hint : interior (e₀ '' J) = Dynamics.circleIoo α β := by
      rw [hJ'_eq]; exact Dynamics.interior_circleIcc_eq_circleIoo hlen_αβ
    rw [← hint, ← e₀.image_interior]
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (h0 | hv)
    · exact Set.disjoint_left.mp hJ_int hx (Or.inl (e₀.injective (h0.trans he₀_u.symm)))
    · exact Set.disjoint_left.mp hJ_int hx (Or.inr (e₀.injective hv))
  have h_no_1 : ¬ (α < 1 ∧ 1 < β) := by
    rintro ⟨h1, h2⟩
    have hmem : (0 : UnitAddCircle) ∈ Dynamics.circleIoo α β := by
      rw [Dynamics.mem_circleIoo_iff]
      exact ⟨1, ⟨h1, h2⟩, by simp⟩
    exact Set.disjoint_left.mp hJ'_int_disj hmem (Or.inl rfl)
  have hβ_le_1 : β ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact h_no_1 ⟨hα1, hgt⟩
  have h_no_tv : ¬ (α < tv ∧ tv < β) := by
    rintro ⟨h1, h2⟩
    have hmem : e₀ v ∈ Dynamics.circleIoo α β := by
      rw [Dynamics.mem_circleIoo_iff]
      exact ⟨tv, ⟨h1, h2⟩, htv_eq⟩
    exact Set.disjoint_left.mp hJ'_int_disj hmem (Or.inr rfl)
  have hcases : β ≤ tv ∨ tv ≤ α := by
    by_contra hneither
    push Not at hneither
    exact h_no_tv ⟨hneither.2, hneither.1⟩
  have hsplit_interval : ∀ {p q : ℝ}, p ≤ α → β ≤ q → q - p < 1 →
      ∃ Q : Finset (Set UnitAddCircle),
        Q.card ≤ 3 ∧
        Dynamics.circleIcc α β ∈ Q ∧
        (∀ I' ∈ Q, IsClosedArc UnitAddCircle I') ∧
        (∀ I' ∈ Q, interior I' ⊆ Dynamics.circleIoo p q) ∧
        (Q : Set (Set UnitAddCircle)).PairwiseDisjoint interior ∧
        (⋃ I' ∈ Q, I') = Dynamics.circleIcc p q := by
    intro p q hpα hβq hqp
    let L₁ : Set UnitAddCircle := Dynamics.circleIcc p α
    let L₂ : Set UnitAddCircle := Dynamics.circleIcc α β
    let L₃ : Set UnitAddCircle := Dynamics.circleIcc β q
    let Q₁ : Finset (Set UnitAddCircle) := if p < α then {L₁} else ∅
    let Q₃ : Finset (Set UnitAddCircle) := if β < q then {L₃} else ∅
    let Q : Finset (Set UnitAddCircle) := Q₁ ∪ ({L₂} ∪ Q₃)
    have hQ_mem : ∀ {I' : Set UnitAddCircle}, I' ∈ Q →
        (p < α ∧ I' = L₁) ∨ I' = L₂ ∨ (β < q ∧ I' = L₃) := by
      intro I' hI'
      simp only [Q, Q₁, Q₃, Finset.mem_union, Finset.mem_singleton] at hI'
      rcases hI' with h1 | h2 | h3
      · split_ifs at h1 with hpa
        · simp only [Finset.mem_singleton] at h1; exact Or.inl ⟨hpa, h1⟩
        · simp at h1
      · exact Or.inr (Or.inl h2)
      · split_ifs at h3 with hbq
        · simp only [Finset.mem_singleton] at h3; exact Or.inr (Or.inr ⟨hbq, h3⟩)
        · simp at h3
    have hdisj_ioo : ∀ {a₁ b₁ a₂ b₂ : ℝ},
        p ≤ a₁ → a₁ < b₁ → b₁ ≤ a₂ → a₂ < b₂ → b₂ ≤ q →
        Disjoint (Dynamics.circleIoo a₁ b₁) (Dynamics.circleIoo a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hpa1 ha1b1 hb1a2 ha2b2 hb2q
      rw [Set.disjoint_left]
      rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs12⟩
      obtain ⟨m, hm⟩ := unitAddCircle_coe_eq_coe_iff.mp hs12
      have hdiff : s₂ - s₁ = (m : ℝ) := hm
      have hm1 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith [hs₁.2, hs₂.1])
      have hm2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hs₁.1, hs₂.2])
      omega
    have hsub_ioo : ∀ {a₁ b₁ : ℝ}, p ≤ a₁ → a₁ < b₁ → b₁ ≤ q →
        Dynamics.circleIoo a₁ b₁ ⊆ Dynamics.circleIoo p q := by
      rintro a₁ b₁ hpa1 _ hb1q _ ⟨s, hs, rfl⟩
      exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hQ1 : Q₁.card ≤ 1 := by dsimp [Q₁]; split_ifs <;> simp
      have hQ3 : Q₃.card ≤ 1 := by dsimp [Q₃]; split_ifs <;> simp
      calc Q.card ≤ Q₁.card + ({L₂} ∪ Q₃).card := Finset.card_union_le _ _
        _ ≤ Q₁.card + (1 + Q₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 3 := by omega
    · simp [Q, L₂]
    · intro I' hI'
      rcases hQ_mem hI' with ⟨hpa, rfl⟩ | rfl | ⟨hbq, rfl⟩
      · exact (isClosedArc_circleIcc_of_lt hpa (by linarith)).1
      · exact (isClosedArc_circleIcc_of_lt hαβ hlen_αβ).1
      · exact (isClosedArc_circleIcc_of_lt hbq (by linarith)).1
    · intro I' hI'
      rcases hQ_mem hI' with ⟨hpa, rfl⟩ | rfl | ⟨hbq, rfl⟩
      · rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith)]
        exact hsub_ioo le_rfl hpa (by linarith)
      · rw [Dynamics.interior_circleIcc_eq_circleIoo hlen_αβ]
        exact hsub_ioo hpα hαβ hβq
      · rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith)]
        exact hsub_ioo (by linarith) hbq le_rfl
    · intro I₁' hI₁' I₂' hI₂' hne
      rcases hQ_mem hI₁' with ⟨hpa1, rfl⟩ | rfl | ⟨hbq1, rfl⟩ <;>
      rcases hQ_mem hI₂' with ⟨hpa2, rfl⟩ | rfl | ⟨hbq2, rfl⟩
      · exact (hne rfl).elim
      · dsimp [Function.onFun, L₁, L₂]
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith),
          Dynamics.interior_circleIcc_eq_circleIoo hlen_αβ]
        exact hdisj_ioo le_rfl hpa1 le_rfl hαβ hβq
      · dsimp [Function.onFun, L₁, L₃]
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith),
          Dynamics.interior_circleIcc_eq_circleIoo (by linarith)]
        exact hdisj_ioo le_rfl hpa1 hαβ.le hbq2 le_rfl
      · dsimp [Function.onFun, L₁, L₂]
        rw [Dynamics.interior_circleIcc_eq_circleIoo hlen_αβ,
          Dynamics.interior_circleIcc_eq_circleIoo (by linarith)]
        exact (hdisj_ioo le_rfl hpa2 le_rfl hαβ hβq).symm
      · exact (hne rfl).elim
      · dsimp [Function.onFun, L₂, L₃]
        rw [Dynamics.interior_circleIcc_eq_circleIoo hlen_αβ,
          Dynamics.interior_circleIcc_eq_circleIoo (by linarith)]
        exact hdisj_ioo hpα hαβ le_rfl hbq2 le_rfl
      · dsimp [Function.onFun, L₁, L₃]
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith),
          Dynamics.interior_circleIcc_eq_circleIoo (by linarith)]
        exact (hdisj_ioo le_rfl hpa2 hαβ.le hbq1 le_rfl).symm
      · dsimp [Function.onFun, L₂, L₃]
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith),
          Dynamics.interior_circleIcc_eq_circleIoo hlen_αβ]
        exact (hdisj_ioo hpα hαβ le_rfl hbq1 le_rfl).symm
      · exact (hne rfl).elim
    · ext z
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨I', hI', hzI'⟩
        rcases hQ_mem hI' with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
        · rw [Dynamics.mem_circleIcc_iff] at hzI' ⊢
          obtain ⟨t, ht, rfl⟩ := hzI'
          exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
        · rw [Dynamics.mem_circleIcc_iff] at hzI' ⊢
          obtain ⟨t, ht, rfl⟩ := hzI'
          exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
        · rw [Dynamics.mem_circleIcc_iff] at hzI' ⊢
          obtain ⟨t, ht, rfl⟩ := hzI'
          exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩
      · intro hz
        rw [Dynamics.mem_circleIcc_iff] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        by_cases htα : t < α
        · refine ⟨L₁, ?_, ?_⟩
          · have hpa : p < α := lt_of_le_of_lt ht.1 htα
            simp [Q, Q₁, hpa]
          · rw [Dynamics.mem_circleIcc_iff]
            exact ⟨t, ⟨ht.1, htα.le⟩, rfl⟩
        · push Not at htα
          by_cases htβ : t ≤ β
          · refine ⟨L₂, by simp [Q, L₂], ?_⟩
            rw [Dynamics.mem_circleIcc_iff]
            exact ⟨t, ⟨htα, htβ⟩, rfl⟩
          · push Not at htβ
            refine ⟨L₃, ?_, ?_⟩
            · have hbq : β < q := lt_of_lt_of_le htβ ht.2
              simp [Q, Q₃, hbq]
            · rw [Dynamics.mem_circleIcc_iff]
              exact ⟨t, ⟨htβ.le, ht.2⟩, rfl⟩
  let pullF : Set UnitAddCircle → Set S := Set.image e₀.symm
  have hpull_inj : Function.Injective pullF := by
    intro A B hab
    ext z
    have : e₀.symm z ∈ pullF A ↔ e₀.symm z ∈ pullF B := by rw [hab]
    simpa [pullF, e₀.symm.injective.mem_set_image] using this
  have hpull_J : pullF (Dynamics.circleIcc α β) = J := by
    ext x
    simp [pullF, ← hJ'_eq, e₀.symm_apply_apply]
  have hH12_union : (e₀.symm '' H₁') ∪ (e₀.symm '' H₂') = Set.univ := by
    rw [← Set.image_union]
    have hunion' : H₁' ∪ H₂' = Set.univ := by
      ext z
      simp only [H₁', H₂', Set.mem_union, Set.mem_univ, iff_true, Dynamics.mem_circleIcc_iff]
      let s : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
      have hs : s ∈ Set.Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2
      have hsz : (s : UnitAddCircle) = z := AddCircle.coe_equivIco
      by_cases hst : s ≤ tv
      · exact Or.inl ⟨s, ⟨hs.1, hst⟩, hsz⟩
      · exact Or.inr ⟨s, ⟨le_of_not_ge hst, hs.2.le⟩, hsz⟩
    rw [hunion', Set.image_univ, e₀.symm.surjective.range_eq]
  have hH1_end : arcEndpoints (e₀.symm '' H₁') = {u, v} := by
    rw [arcEndpoints_image_homeomorph e₀.symm, hend1']
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, AddCircle.coe_zero, htv_eq]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · left; exact he₀_u ▸ e₀.symm_apply_apply u
      · right; exact e₀.symm_apply_apply v
    · rintro (h | h)
      · rw [h]; exact ⟨0, Or.inl rfl, by rw [← he₀_u, e₀.symm_apply_apply]⟩
      · rw [h]; exact ⟨e₀ v, Or.inr rfl, e₀.symm_apply_apply v⟩
  have hH2_end : arcEndpoints (e₀.symm '' H₂') = {u, v} := by
    rw [arcEndpoints_image_homeomorph e₀.symm, hend2']
    have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, htv_eq, h1]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · right; exact e₀.symm_apply_apply v
      · left; exact he₀_u ▸ e₀.symm_apply_apply u
    · rintro (h | h)
      · rw [h]; exact ⟨0, Or.inr rfl, by rw [← he₀_u, e₀.symm_apply_apply]⟩
      · rw [h]; exact ⟨e₀ v, Or.inl rfl, e₀.symm_apply_apply v⟩
  have hdisj_H12' : Disjoint (Dynamics.circleIoo 0 tv) (Dynamics.circleIoo tv 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs12⟩
    obtain ⟨m, hm⟩ := unitAddCircle_coe_eq_coe_iff.mp hs12
    have hdiff : s₂ - s₁ = (m : ℝ) := hm
    have hm1 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith [hs₁.2, hs₂.1])
    have hm2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hs₁.1, hs₂.2])
    omega
  rcases hcases with hβ_tv | htv_α
  · obtain ⟨Q₁, hQ₁_card, hQ₁_mem, hQ₁_arc, hQ₁_ioo, hQ₁_disj, hQ₁_union⟩ :=
      hsplit_interval hα0 hβ_tv (by linarith [htv_mem.2])
    let Q₂ : Finset (Set UnitAddCircle) := {H₂'}
    have hH2'_not_Q1 : H₂' ∉ Q₁ := by
      intro hmem
      have hsub := hQ₁_ioo H₂' hmem
      rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [htv_pos])] at hsub
      obtain ⟨w, hw⟩ := Dynamics.circleIoo_nonempty htv_mem.2
      exact Set.disjoint_left.mp hdisj_H12' (hsub hw) hw
    refine ⟨e₀.symm '' H₁', e₀.symm '' H₂', Q₁.image pullF, Q₂.image pullF,
      harc1'.image_homeomorph e₀.symm, harc2'.image_homeomorph e₀.symm,
      hH12_union, hH1_end, hH2_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [pullF, Finset.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨_, ⟨I', hI', rfl⟩, y, hy, rfl⟩
        have hyH1 : y ∈ H₁' := by
          dsimp [H₁']
          rw [← hQ₁_union]
          exact Set.mem_iUnion₂.mpr ⟨I', hI', hy⟩
        exact ⟨y, hyH1, rfl⟩
      · rintro ⟨y, hyH1, rfl⟩
        dsimp [H₁'] at hyH1
        rw [← hQ₁_union] at hyH1
        simp only [Set.mem_iUnion, exists_prop] at hyH1
        obtain ⟨I', hI', hyI'⟩ := hyH1
        exact ⟨e₀.symm '' I', ⟨I', hI', rfl⟩, y, hyI', rfl⟩
    · ext x; simp [Q₂, pullF]
    · rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨I₁', hI₁', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨I₂', hI₂', heq12⟩ := Finset.mem_image.mp h2
      have hI12 := hpull_inj heq12
      subst hI12
      simp only [Q₂, Finset.mem_singleton] at hI₂'
      subst hI₂'
      exact hH2'_not_Q1 hI₁'
    · calc (Q₁.image pullF ∪ Q₂.image pullF).card
          ≤ (Q₁.image pullF).card + (Q₂.image pullF).card := Finset.card_union_le _ _
        _ ≤ Q₁.card + Q₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 3 + 1 := Nat.add_le_add hQ₁_card (by simp [Q₂])
        _ = 4 := rfl
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨Dynamics.circleIcc α β, hQ₁_mem, hpull_J⟩)
    · intro I hI
      rw [← Finset.image_union] at hI
      obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hI
      rcases Finset.mem_union.mp hI' with h1 | h2
      · exact (hQ₁_arc I' h1).image_homeomorph e₀.symm
      · simp only [Q₂, Finset.mem_singleton] at h2; subst h2
        dsimp [H₂']
        exact harc2'.image_homeomorph e₀.symm
    · intro I₁ hI₁ I₂ hI₂ hne
      rw [← Finset.image_union] at hI₁ hI₂
      obtain ⟨I₁', hI₁', rfl⟩ := Finset.mem_image.mp hI₁
      obtain ⟨I₂', hI₂', rfl⟩ := Finset.mem_image.mp hI₂
      have hI12' : I₁' ≠ I₂' := fun h ↦ hne (congrArg pullF h)
      dsimp [Function.onFun, pullF]
      rw [← e₀.symm.image_interior, ← e₀.symm.image_interior,
        Set.disjoint_image_iff e₀.symm.injective]
      rcases Finset.mem_union.mp hI₁' with h1 | h1 <;>
      rcases Finset.mem_union.mp hI₂' with h2 | h2
      · exact hQ₁_disj h1 h2 hI12'
      · simp only [Q₂, Finset.mem_singleton] at h2; subst h2
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [htv_pos])]
        exact hdisj_H12'.mono_left (hQ₁_ioo I₁' h1)
      · simp only [Q₂, Finset.mem_singleton] at h1; subst h1
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [htv_pos])]
        exact (hdisj_H12'.mono_left (hQ₁_ioo I₂' h2)).symm
      · simp only [Q₂, Finset.mem_singleton] at h1 h2
        exact (hI12' (h1.trans h2.symm)).elim
  · obtain ⟨Q₂, hQ₂_card, hQ₂_mem, hQ₂_arc, hQ₂_ioo, hQ₂_disj, hQ₂_union⟩ :=
      hsplit_interval htv_α hβ_le_1 (by linarith [htv_pos])
    let Q₁ : Finset (Set UnitAddCircle) := {H₁'}
    have hH1'_not_Q2 : H₁' ∉ Q₂ := by
      intro hmem
      have hsub := hQ₂_ioo H₁' hmem
      rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [htv_mem.2])] at hsub
      obtain ⟨w, hw⟩ := Dynamics.circleIoo_nonempty htv_pos
      exact Set.disjoint_left.mp hdisj_H12' hw (hsub hw)
    refine ⟨e₀.symm '' H₁', e₀.symm '' H₂', Q₁.image pullF, Q₂.image pullF,
      harc1'.image_homeomorph e₀.symm, harc2'.image_homeomorph e₀.symm,
      hH12_union, hH1_end, hH2_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext x; simp [Q₁, pullF]
    · ext x
      simp only [pullF, Finset.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨_, ⟨I', hI', rfl⟩, y, hy, rfl⟩
        have hyH2 : y ∈ H₂' := by
          dsimp [H₂']
          rw [← hQ₂_union]
          exact Set.mem_iUnion₂.mpr ⟨I', hI', hy⟩
        exact ⟨y, hyH2, rfl⟩
      · rintro ⟨y, hyH2, rfl⟩
        dsimp [H₂'] at hyH2
        rw [← hQ₂_union] at hyH2
        simp only [Set.mem_iUnion, exists_prop] at hyH2
        obtain ⟨I', hI', hyI'⟩ := hyH2
        exact ⟨e₀.symm '' I', ⟨I', hI', rfl⟩, y, hyI', rfl⟩
    · rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨I₁', hI₁', rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨I₂', hI₂', heq12⟩ := Finset.mem_image.mp h2
      have hI12 := hpull_inj heq12
      subst hI12
      simp only [Q₁, Finset.mem_singleton] at hI₁'
      subst hI₁'
      exact hH1'_not_Q2 hI₂'
    · calc (Q₁.image pullF ∪ Q₂.image pullF).card
          ≤ (Q₁.image pullF).card + (Q₂.image pullF).card := Finset.card_union_le _ _
        _ ≤ Q₁.card + Q₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 1 + 3 := Nat.add_le_add (by simp [Q₁]) hQ₂_card
        _ = 4 := rfl
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨Dynamics.circleIcc α β, hQ₂_mem, hpull_J⟩)
    · intro I hI
      rw [← Finset.image_union] at hI
      obtain ⟨I', hI', rfl⟩ := Finset.mem_image.mp hI
      rcases Finset.mem_union.mp hI' with h1 | h2
      · simp only [Q₁, Finset.mem_singleton] at h1; subst h1
        dsimp [H₁']
        exact harc1'.image_homeomorph e₀.symm
      · exact (hQ₂_arc I' h2).image_homeomorph e₀.symm
    · intro I₁ hI₁ I₂ hI₂ hne
      rw [← Finset.image_union] at hI₁ hI₂
      obtain ⟨I₁', hI₁', rfl⟩ := Finset.mem_image.mp hI₁
      obtain ⟨I₂', hI₂', rfl⟩ := Finset.mem_image.mp hI₂
      have hI12' : I₁' ≠ I₂' := fun h ↦ hne (congrArg pullF h)
      dsimp [Function.onFun, pullF]
      rw [← e₀.symm.image_interior, ← e₀.symm.image_interior,
        Set.disjoint_image_iff e₀.symm.injective]
      rcases Finset.mem_union.mp hI₁' with h1 | h1 <;>
      rcases Finset.mem_union.mp hI₂' with h2 | h2
      · simp only [Q₁, Finset.mem_singleton] at h1 h2
        exact (hI12' (h1.trans h2.symm)).elim
      · simp only [Q₁, Finset.mem_singleton] at h1; subst h1
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [htv_mem.2])]
        exact hdisj_H12'.mono_right (hQ₂_ioo I₂' h2)
      · simp only [Q₁, Finset.mem_singleton] at h2; subst h2
        rw [Dynamics.interior_circleIcc_eq_circleIoo (by linarith [htv_mem.2])]
        exact (hdisj_H12'.mono_right (hQ₂_ioo I₁' h1)).symm
      · exact hQ₂_disj h1 h2 hI12'

/-- **Lemma 5.1 (`\label{lem:loss}`)**: Let $f, g : S \to S$ be nonexpanding maps of a metric
circle $(S, \rho)$. Suppose that $A = f(S)$ and $B = g(S)$ are nondegenerate proper closed arcs
and that $A \cup B = S$. Choose $u, v \in S$ such that $f(u)$ and $f(v)$ are the two endpoints
of $A$. Then every nondegenerate closed arc $J \subseteq S$ with $\mathrm{int}_S(J) \cap \{u, v\}
= \emptyset$ satisfies
$$0 \le N_\varepsilon(J) - N_\varepsilon(f(J)) \le 12 \qquad \text{for every }\varepsilon > 0.$$ -/
theorem coveringNumber_sub_image_le_twelve {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {f g : S → S}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (hA : IsClosedArc S (Set.range f)) (hB : IsClosedArc S (Set.range g))
    (hcov : Set.range f ∪ Set.range g = Set.univ)
    {u v : S} (huv_end : arcEndpoints (Set.range f) = {f u, f v})
    {J : Set S} (hJ : IsClosedArc S J) (hJ_int : Disjoint (interior J) {u, v})
    {ε : ℝ} (hε : 0 < ε) :
    coveringNumber ε (f '' J) ≤ coveringNumber ε J ∧
      coveringNumber ε J - coveringNumber ε (f '' J) ≤ 12 := by
  classical
  refine ⟨coveringNumber_image_le_of_lipschitzWith_one e hε hf J, ?_⟩
  obtain ⟨a₁, a₂, ha12, hendA⟩ := hA.exists_pair_ne_arcEndpoints
  have hf_uv_ne : f u ≠ f v := by
    intro h
    rw [huv_end, h, Set.pair_eq_singleton] at hendA
    have ha1_mem : a₁ ∈ ({f v} : Set S) :=
      hendA ▸ (show a₁ ∈ ({a₁, a₂} : Set S) by simp)
    have ha2_mem : a₂ ∈ ({f v} : Set S) :=
      hendA ▸ (show a₂ ∈ ({a₁, a₂} : Set S) by simp)
    rw [Set.mem_singleton_iff] at ha1_mem ha2_mem
    exact ha12 (ha1_mem.trans ha2_mem.symm)
  have huv : u ≠ v := fun h ↦ hf_uv_ne (congrArg f h)
  obtain ⟨H₁, H₂, P₁, P₂, harc1, harc2, hunion12, hend1, hend2, hP1_union, hP2_union,
    hP12_disj, hP_card, hJ_mem, hP_arc, hP_disj⟩ :=
    exists_four_arc_partition_with_subarc e huv hJ hJ_int
  have hfH1 : f '' H₁ = Set.range f := by
    refine isClosed_image_of_isClosedArc hA hf.continuous harc1.isConnected
      (Set.image_subset_range f H₁) ?_
    rw [huv_end]
    rintro z (rfl | rfl)
    · exact ⟨u, (show u ∈ arcEndpoints H₁ by simp [hend1]).1, rfl⟩
    · exact ⟨v, (show v ∈ arcEndpoints H₁ by simp [hend1]).1, rfl⟩
  have hfH2 : f '' H₂ = Set.range f := by
    refine isClosed_image_of_isClosedArc hA hf.continuous harc2.isConnected
      (Set.image_subset_range f H₂) ?_
    rw [huv_end]
    rintro z (rfl | rfl)
    · exact ⟨u, (show u ∈ arcEndpoints H₂ by simp [hend2]).1, rfl⟩
    · exact ⟨v, (show v ∈ arcEndpoints H₂ by simp [hend2]).1, rfl⟩
  have hNA1 : coveringNumber ε (Set.range f) ≤ ∑ I ∈ P₁, coveringNumber ε (f '' I) := by
    rw [← hfH1, ← hP1_union]
    refine coveringNumber_biUnion_le e hε P₁ (fun I ↦ f '' I) ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    obtain ⟨I, hI, hyI⟩ := hy
    exact ⟨I, hI, y, hyI, rfl⟩
  have hNA2 : coveringNumber ε (Set.range f) ≤ ∑ I ∈ P₂, coveringNumber ε (f '' I) := by
    rw [← hfH2, ← hP2_union]
    refine coveringNumber_biUnion_le e hε P₂ (fun I ↦ f '' I) ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    obtain ⟨I, hI, hyI⟩ := hy
    exact ⟨I, hI, y, hyI, rfl⟩
  let P := P₁ ∪ P₂
  have hP_card' : P.card ≤ 4 := hP_card
  have h2NA : 2 * coveringNumber ε (Set.range f) ≤ ∑ I ∈ P, coveringNumber ε (f '' I) := by
    rw [Finset.sum_union hP12_disj]
    omega
  have h_loss_sum :
      (∑ I ∈ P, coveringNumber ε (f '' I)) + (coveringNumber ε J - coveringNumber ε (f '' J)) ≤
        ∑ I ∈ P, coveringNumber ε I := by
    have hsplit_f := Finset.add_sum_erase P (fun I ↦ coveringNumber ε (f '' I)) hJ_mem
    have hsplit_id := Finset.add_sum_erase P (fun I ↦ coveringNumber ε I) hJ_mem
    have hrest : ∑ I ∈ P.erase J, coveringNumber ε (f '' I) ≤
        ∑ I ∈ P.erase J, coveringNumber ε I :=
      Finset.sum_le_sum fun I _ ↦ coveringNumber_image_le_of_lipschitzWith_one e hε hf I
    have hJ_le : coveringNumber ε (f '' J) ≤ coveringNumber ε J :=
      coveringNumber_image_le_of_lipschitzWith_one e hε hf J
    omega
  have hP_union_univ : (⋃ I ∈ P, I) = Set.univ := by
    ext x
    simp only [P, Finset.mem_union, Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    have hxH : x ∈ H₁ ∪ H₂ := hunion12.symm ▸ Set.mem_univ x
    rcases hxH with hx1 | hx2
    · rw [← hP1_union] at hx1
      obtain ⟨I, hI1, hxI⟩ := Set.mem_iUnion₂.mp hx1
      exact ⟨I, Or.inl hI1, hxI⟩
    · rw [← hP2_union] at hx2
      obtain ⟨I, hI2, hxI⟩ := Set.mem_iUnion₂.mp hx2
      exact ⟨I, Or.inr hI2, hxI⟩
  have hconnS : IsConnected (Set.univ : Set S) := by
    rw [← e.symm.surjective.range_eq, ← Set.image_univ]
    exact isConnected_univ.image e.symm e.symm.continuous.continuousOn
  have hcut := sum_coveringNumber_le_of_isClosedArc_partition e hε P hP_arc hP_disj
    (hP_union_univ ▸ hconnS)
  rw [hP_union_univ] at hcut
  have h2NB := two_mul_coveringNumber_range_le e hg hB hε
  have hNS : coveringNumber ε (Set.univ : Set S) ≤
      coveringNumber ε (Set.range f) + coveringNumber ε (Set.range g) := by
    rw [← hcov]
    exact coveringNumber_union_le e hε (Set.range f) (Set.range g)
  omega

end BoundedLoss

end

end Papers.arxiv_2609_21611
