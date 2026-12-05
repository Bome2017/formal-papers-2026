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

public import «Papers».arxiv_2609_21611.BoundedLoss
public import «Papers».arxiv_2609_21611.TwoMapApprox

/-!
# Nonexistence of Two-Map Circle Fractals and Witnessing Number

Formalization of Section 6 (`\label{thm:main}`, `\label{cor:wn}`) of Benjamin Vejnar, *The circle
as a topological fractal* (`arXiv:2609.21611`).

## Main declarations
- `thm_circle_not_two_map_contractive_of_metricSpace`, `thm_circle_not_two_map_fractal`: no pair
  of continuous self-maps $f, g : S \to S$ with $f(S) \cup g(S) = S$ on a space $S$ homeomorphic
  to the circle is topologically contractive (`\label{thm:main}`).
- `cor_circle_witnessingNumber_eq_three`: the witnessing number of any space homeomorphic to the
  circle equals $3$ (`\label{cor:wn}`).

## Axioms
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex`:
  - `\eqref{eq:6.1}`--`\eqref{eq:6.3}`, `\label{thm:main}`:
    `thm_circle_not_two_map_contractive_of_metricSpace`, `thm_circle_not_two_map_fractal`.
  - `\label{cor:wn}`: `cor_circle_witnessingNumber_eq_three`.
-/

public section

namespace Papers.arxiv_2609_21611

noncomputable section

open Set Filter
open scoped NNReal

section MainTheorem

private lemma unitAddCircle_coe_eq_coe_iff_main {x y : ℝ} :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩⟩

private lemma exists_strict_circleIcc_of_isClosedArc_main {I : Set UnitAddCircle}
    (hI : IsClosedArc UnitAddCircle I) :
    ∃ a b : ℝ, a < b ∧ b - a < 1 ∧ I = Dynamics.circleIcc a b := by
  let eC := unitAddCircleHomeomorphCircle
  have huniv : I ≠ Set.univ := by
    intro h
    obtain ⟨e⟩ := hI
    let p0 : UnitAddCircle := ((e.symm ⟨1 / 2, by norm_num, by norm_num⟩ : I) : UnitAddCircle)
    have hp0_end : p0 ∈ arcEndpoints I := by
      rw [h]
      refine ⟨Set.mem_univ p0, ?_⟩
      have hp0_eq : (p0 : UnitAddCircle) =
          (((AddCircle.equivIco (1 : ℝ) 0 p0 : ℝ)) : UnitAddCircle) := AddCircle.coe_equivIco.symm
      rw [hp0_eq, ← Set.compl_eq_univ_sdiff, ← Dynamics.circleIoo_eq_compl_singleton]
      exact ((convex_Ioo _ _).isConnected (Set.nonempty_Ioo.mpr (by linarith))).image _
        (AddCircle.continuous_mk' 1).continuousOn
    obtain ⟨heq_end, _⟩ := IsClosedArc.arcEndpoints_eq_pair e
    rw [heq_end] at hp0_end
    simp only [p0, Set.mem_insert_iff, Set.mem_singleton_iff] at hp0_end
    rcases hp0_end with h0 | h1
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 0 :=
        e.symm.injective (Subtype.ext h0)
      norm_num [Subtype.ext_iff] at this
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        e.symm.injective (Subtype.ext h1)
      norm_num [Subtype.ext_iff] at this
  have huniv' : eC '' I ≠ Set.univ := by
    intro h
    apply huniv
    ext u
    refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
    obtain ⟨v, _, hvu⟩ := h.symm ▸ Set.mem_univ (eC u)
    rwa [← eC.injective hvu]
  obtain ⟨α, β, hαβ, hlen, heq⟩ := TauCeti.exists_eq_circleExp_image_Icc
    (eC.isClosed_image.mpr hI.isClosed)
    (hI.isConnected.image eC eC.continuous.continuousOn).isPreconnected
    (hI.isConnected.image eC eC.continuous.continuousOn).nonempty huniv'
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let a : ℝ := α / (2 * Real.pi)
  let b : ℝ := β / (2 * Real.pi)
  have heq_u : I = Dynamics.circleIcc a b := by
    ext u
    have hiff : u ∈ I ↔ eC u ∈ eC '' I :=
      ⟨fun hu ↦ ⟨u, hu, rfl⟩, by rintro ⟨v, _, hvu⟩; rwa [← eC.injective hvu]⟩
    rw [hiff, heq, Dynamics.mem_circleIcc_iff]
    constructor
    · rintro ⟨θ, hθ, hθu⟩
      refine ⟨θ / (2 * Real.pi),
        ⟨div_le_div_of_nonneg_right hθ.1 h2pi.le, div_le_div_of_nonneg_right hθ.2 h2pi.le⟩, ?_⟩
      apply eC.injective
      rw [unitAddCircleHomeomorphCircle_coe, mul_div_cancel₀ _ h2pi.ne', hθu]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨2 * Real.pi * t,
        ⟨(div_le_iff₀' h2pi).mp ht.1, (le_div_iff₀' h2pi).mp ht.2⟩, ?_⟩
      rw [unitAddCircleHomeomorphCircle_coe]
  have hab : a ≤ b := div_le_div_of_nonneg_right hαβ h2pi.le
  have hlen_ab : b - a < 1 := by
    dsimp [a, b]; rw [← sub_div, div_lt_one h2pi]; exact hlen
  rcases eq_or_lt_of_le hab with hab_eq | hlt
  · exfalso
    obtain ⟨x, y, hxy, hend⟩ := hI.exists_pair_ne_arcEndpoints
    have hxI : x ∈ I := (show x ∈ arcEndpoints I by simp [hend]).1
    have hyI : y ∈ I := (show y ∈ arcEndpoints I by simp [hend]).1
    rw [heq_u, Dynamics.mem_circleIcc_iff] at hxI hyI
    obtain ⟨tx, htx, rfl⟩ := hxI
    obtain ⟨ty, hty, rfl⟩ := hyI
    have htxa : tx = a := le_antisymm (hab_eq ▸ htx.2) htx.1
    have htya : ty = a := le_antisymm (hab_eq ▸ hty.2) hty.1
    exact hxy (congrArg ((↑) : ℝ → UnitAddCircle) (htxa.trans htya.symm))
  · exact ⟨a, b, hlt, hlen_ab, heq_u⟩

private lemma isClosedArc_range_of_covering {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ Circle) {f g : S → S} (hf : Continuous f) (hg : Continuous g)
    (hcov : Set.range f ∪ Set.range g = Set.univ)
    (hf_nsurj : Set.range f ≠ Set.univ) (hg_nsurj : Set.range g ≠ Set.univ) :
    IsClosedArc S (Set.range f) := by
  have hcomp : CompactSpace S := e.symm.compactSpace
  have ht2 : T2Space S := e.isEmbedding.t2Space
  have hneS : Nonempty S := ⟨e.symm 1⟩
  have hconnS : ConnectedSpace S :=
    { toNonempty := hneS
      isPreconnected_univ := by
        rw [← e.symm.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image e.symm e.symm.continuous.continuousOn }
  have hcontA : TopologicalSpace.IsContinuum (Set.range f) :=
    ⟨Set.range_nonempty f, isCompact_range hf, isConnected_range hf⟩
  rcases subcontinuum_trichotomy e hcontA with hsub | harc | huniv
  · exfalso
    obtain ⟨a, ha⟩ := Set.range_nonempty f
    have hA_eq : Set.range f = {a} := Set.Subset.antisymm (fun x hx ↦ hsub hx ha)
      (Set.singleton_subset_iff.mpr ha)
    have hB_closed : IsClosed (Set.range g) := (isCompact_range hg).isClosed
    have hcompl_sub : (Set.univ : Set S) \ {a} ⊆ Set.range g := by
      intro x hx
      have hx_cov : x ∈ Set.range f ∪ Set.range g := hcov.symm ▸ Set.mem_univ x
      rw [hA_eq, Set.mem_union] at hx_cov
      rcases hx_cov with hxa | hxg
      · exact (hx.2 hxa).elim
      · exact hxg
    have hdense : closure ((Set.univ : Set S) \ {a}) = Set.univ := by
      let e' := e.trans unitAddCircleHomeomorphCircle.symm
      have himg :
          e' '' ((Set.univ : Set S) \ {a}) = (Set.univ : Set UnitAddCircle) \ {e' a} := by
        rw [Set.image_sdiff e'.injective, Set.image_univ, e'.surjective.range_eq,
          Set.image_singleton]
      let x₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (e' a) : ℝ)
      have hx₀ : (x₀ : UnitAddCircle) = e' a := AddCircle.coe_equivIco
      have hcompl_u :
          (Set.univ : Set UnitAddCircle) \ {e' a} = Dynamics.circleIoo x₀ (x₀ + 1) := by
        rw [← hx₀, ← Set.compl_eq_univ_sdiff]
        exact (Dynamics.circleIoo_eq_compl_singleton x₀).symm
      have hclos_u : closure ((Set.univ : Set UnitAddCircle) \ {e' a}) = Set.univ := by
        rw [hcompl_u, Dynamics.closure_circleIoo_eq_circleIcc (by linarith)]
        exact Dynamics.circleIcc_eq_univ_of_one_le (by norm_num)
      have hclos_img : e' '' closure ((Set.univ : Set S) \ {a}) =
          closure (e' '' ((Set.univ : Set S) \ {a})) := e'.image_closure _
      rw [himg, hclos_u] at hclos_img
      ext z
      refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
      obtain ⟨w, _, hwz⟩ := hclos_img.symm ▸ Set.mem_univ (e' z)
      rwa [← e'.injective hwz]
    have hunivB : Set.range g = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _)
        (hdense ▸ hB_closed.closure_subset_iff.mpr hcompl_sub)
    exact hg_nsurj hunivB
  · exact harc
  · exact (hf_nsurj huniv).elim

private lemma exists_subarc_disjoint_interior_pair {S : Type*} [TopologicalSpace S]
    {J : Set S} (hJ : IsClosedArc S J) (u v : S) :
    ∃ J' : Set S, IsClosedArc S J' ∧ J' ⊆ J ∧ J'.Nonempty ∧ Disjoint (interior J') {u, v} := by
  classical
  obtain ⟨e⟩ := hJ
  let pre : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1,
    ((e.symm ⟨t, ht⟩ : J) : S) = u ∨ ((e.symm ⟨t, ht⟩ : J) : S) = v}
  have hpre_sub : pre ⊆ {t : ℝ | ∃ hu : u ∈ J, t = (e ⟨u, hu⟩ : ℝ)} ∪
      {t : ℝ | ∃ hv : v ∈ J, t = (e ⟨v, hv⟩ : ℝ)} := by
    rintro t ⟨ht, htu | htv⟩
    · left
      have huJ : u ∈ J := htu ▸ (e.symm ⟨t, ht⟩).2
      refine ⟨huJ, ?_⟩
      have heq : (⟨t, ht⟩ : unitInterval) = e ⟨u, huJ⟩ := by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Subtype.ext htu
      exact congrArg Subtype.val heq
    · right
      have hvJ : v ∈ J := htv ▸ (e.symm ⟨t, ht⟩).2
      refine ⟨hvJ, ?_⟩
      have heq : (⟨t, ht⟩ : unitInterval) = e ⟨v, hvJ⟩ := by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Subtype.ext htv
      exact congrArg Subtype.val heq
  have hpre_finite : pre.Finite := by
    refine ((Set.subsingleton_of_forall_eq
      (if hu : u ∈ J then (e ⟨u, hu⟩ : ℝ) else 0) ?_).finite.union
      (Set.subsingleton_of_forall_eq
        (if hv : v ∈ J then (e ⟨v, hv⟩ : ℝ) else 0) ?_).finite).subset
      hpre_sub
    · rintro t ⟨hu, rfl⟩; simp only [dite_eq_left hu]
    · rintro t ⟨hv, rfl⟩; simp only [dite_eq_left hv]
  let I₁ := Set.Icc (0 : ℝ) (1 / 4)
  let I₂ := Set.Icc (3 / 8 : ℝ) (5 / 8)
  let I₃ := Set.Icc (3 / 4 : ℝ) 1
  have hchoose : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ Disjoint (Set.Icc a b) pre := by
    by_cases h1 : Disjoint I₁ pre
    · exact ⟨0, 1 / 4, by norm_num, by norm_num, by norm_num, h1⟩
    · by_cases h2 : Disjoint I₂ pre
      · exact ⟨3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num, h2⟩
      · by_cases h3 : Disjoint I₃ pre
        · exact ⟨3 / 4, 1, by norm_num, by norm_num, by norm_num, h3⟩
        · exfalso
          rw [Set.not_disjoint_iff] at h1 h2 h3
          obtain ⟨t₁, ht₁I, ht₁p⟩ := h1
          obtain ⟨t₂, ht₂I, ht₂p⟩ := h2
          obtain ⟨t₃, ht₃I, ht₃p⟩ := h3
          have h12 : t₁ ≠ t₂ := fun h ↦ by subst h; linarith [ht₁I.2, ht₂I.1]
          have h23 : t₂ ≠ t₃ := fun h ↦ by subst h; linarith [ht₂I.2, ht₃I.1]
          have h13 : t₁ ≠ t₃ := fun h ↦ by subst h; linarith [ht₁I.2, ht₃I.1]
          have hcard3 : 3 ≤ hpre_finite.toFinset.card := by
            have hm1 : t₁ ∈ hpre_finite.toFinset := hpre_finite.mem_toFinset.mpr ht₁p
            have hm2 : t₂ ∈ hpre_finite.toFinset := hpre_finite.mem_toFinset.mpr ht₂p
            have hm3 : t₃ ∈ hpre_finite.toFinset := hpre_finite.mem_toFinset.mpr ht₃p
            have hsub3 : ({t₁, t₂, t₃} : Finset ℝ) ⊆ hpre_finite.toFinset := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have h3 : ({t₁, t₂, t₃} : Finset ℝ).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
              simp [h12, h13]
            exact h3 ▸ Finset.card_le_card hsub3
          have hcard2 : hpre_finite.toFinset.card ≤ 2 := by
            let S2 : Finset ℝ :=
              {if hu : u ∈ J then (e ⟨u, hu⟩ : ℝ) else 0,
               if hv : v ∈ J then (e ⟨v, hv⟩ : ℝ) else 0}
            have hsub2 : hpre_finite.toFinset ⊆ S2 := by
              intro t ht
              rcases hpre_sub (hpre_finite.mem_toFinset.mp ht) with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
              · simp [S2, dite_eq_left hu]
              · simp [S2, dite_eq_left hv]
            exact (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
          omega
  obtain ⟨a, b, ha0, hab, hb1, hdisj_ab⟩ := hchoose
  let subU : Set unitInterval := {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}
  let J' : Set S := ((↑) : J → S) '' (e.symm '' subU)
  have hsubU_arc : IsClosedArc unitInterval subU := by
    obtain ⟨harc_ab, _⟩ := isClosedArc_Icc hab
    let ψ : Set.Icc a b ≃ₜ subU :=
      { toFun := fun x ↦ ⟨⟨x.1, ⟨le_trans ha0 x.2.1, le_trans x.2.2 hb1⟩⟩, x.2⟩
        invFun := fun t ↦ ⟨(t.1 : ℝ), t.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨ψ.symm.trans (Classical.choice harc_ab)⟩
  have hJ'_arc : IsClosedArc S J' := by
    obtain ⟨φ⟩ := hsubU_arc
    have hmem_J : ∀ y : J', y.1 ∈ J := fun y ↦ by
      obtain ⟨w, _, hw⟩ := y.2; exact hw ▸ w.2
    have hmem_subU : ∀ y : J', e ⟨y.1, hmem_J y⟩ ∈ subU := fun y ↦ by
      obtain ⟨_, ⟨t, ht, rfl⟩, hy⟩ := y.2
      have hy_eq : (⟨y.1, hmem_J y⟩ : J) = e.symm t := Subtype.ext hy.symm
      have het : e ⟨y.1, hmem_J y⟩ = t := by rw [hy_eq, e.apply_symm_apply]
      rwa [het]
    let ψ' : subU ≃ₜ J' :=
      { toFun := fun t ↦ ⟨((e.symm t.1 : J) : S), ⟨e.symm t.1, ⟨t.1, t.2, rfl⟩, rfl⟩⟩
        invFun := fun y ↦ ⟨e ⟨y.1, hmem_J y⟩, hmem_subU y⟩
        left_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1)
        right_inv := fun y ↦ by
          apply Subtype.ext
          dsimp
          obtain ⟨_, ⟨t, _, rfl⟩, hy⟩ := y.2
          have hy_eq : (⟨y.1, hmem_J y⟩ : J) = e.symm t := Subtype.ext hy.symm
          rw [hy_eq, e.apply_symm_apply]
          exact hy
        continuous_toFun :=
          (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun :=
          (e.continuous.comp (continuous_subtype_val.subtype_mk hmem_J)).subtype_mk hmem_subU }
    exact ⟨ψ'.symm.trans φ⟩
  refine ⟨J', hJ'_arc, ?_, hJ'_arc.nonempty, ?_⟩
  · rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩; exact (e.symm t).2
  · rw [Set.disjoint_left]
    intro x hx_int hx_uv
    have hxJ' : x ∈ J' := interior_subset hx_int
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hxJ'
    have hpre_mem : (t : ℝ) ∈ pre := ⟨t.2, by simpa using hx_uv⟩
    exact Set.disjoint_left.mp hdisj_ab ht hpre_mem

private lemma exists_arc_diff_subarc {S : Type*} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] [Nontrivial S]
    {J K : Set S} (hJ : IsClosedArc S J) (hK : IsClosedArc S K) (hKJ : K ⊂ J) :
    ∃ L : Set S, IsClosedArc S L ∧ L ∪ K ⊆ J ∧
      Disjoint (interior L) (interior K) ∧ IsConnected (L ∪ K) := by
  have hJ_comp : CompactSpace J := isCompact_iff_compactSpace.mp (IsClosedArc.isCompact hJ)
  obtain ⟨e⟩ := hJ
  let K_u : Set unitInterval := e '' (Subtype.val ⁻¹' K)
  have hKu_conn : IsConnected K_u := by
    have hpre_conn : IsConnected (Subtype.val ⁻¹' K : Set J) := by
      refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
      · obtain ⟨x, hx⟩ := hK.nonempty
        exact ⟨⟨x, hKJ.1 hx⟩, hx⟩
      · have himg : ((↑) : J → S) '' (Subtype.val ⁻¹' K) = K :=
          Subtype.coe_image_of_subset hKJ.1
        rw [himg]; exact hK.isConnected.isPreconnected
    exact hpre_conn.image e e.continuous.continuousOn
  have hKu_comp : IsCompact K_u := by
    have hpre_closed : IsClosed (Subtype.val ⁻¹' K : Set J) :=
      hK.isClosed.preimage continuous_subtype_val
    exact hpre_closed.isCompact.image e.continuous
  let K_r : Set ℝ := ((↑) : unitInterval → ℝ) '' K_u
  have hKr_conn : IsConnected K_r := hKu_conn.image _ continuous_subtype_val.continuousOn
  have hKr_comp : IsCompact K_r := hKu_comp.image continuous_subtype_val
  have hKr_eq : K_r = Set.Icc (sInf K_r) (sSup K_r) :=
    Subset.antisymm (fun x hx ↦ ⟨csInf_le hKr_comp.bddBelow hx, le_csSup hKr_comp.bddAbove hx⟩)
      ((isPreconnected_iff_ordConnected.mp hKr_conn.isPreconnected).out
        (hKr_comp.sInf_mem hKr_conn.nonempty) (hKr_comp.sSup_mem hKr_conn.nonempty))
  set a₀ := sInf K_r
  set b₀ := sSup K_r
  have ha₀_mem : a₀ ∈ K_r := hKr_comp.sInf_mem hKr_conn.nonempty
  have hb₀_mem : b₀ ∈ K_r := hKr_comp.sSup_mem hKr_conn.nonempty
  have ha₀_0 : 0 ≤ a₀ := by
    obtain ⟨t, _, ht⟩ := ha₀_mem; rw [← ht]; exact t.2.1
  have hb₀_1 : b₀ ≤ 1 := by
    obtain ⟨t, _, ht⟩ := hb₀_mem; rw [← ht]; exact t.2.2
  have ha₀b₀ : a₀ < b₀ := by
    rcases eq_or_lt_of_le (csInf_le hKr_comp.bddBelow hb₀_mem) with heq | hlt
    · exfalso
      obtain ⟨x, y, hxy, hendK⟩ := hK.exists_pair_ne_arcEndpoints
      have hxK : x ∈ K := (show x ∈ arcEndpoints K by simp [hendK]).1
      have hyK : y ∈ K := (show y ∈ arcEndpoints K by simp [hendK]).1
      have hxr : (e ⟨x, hKJ.1 hxK⟩ : ℝ) ∈ K_r :=
        ⟨e ⟨x, hKJ.1 hxK⟩, ⟨⟨x, hKJ.1 hxK⟩, hxK, rfl⟩, rfl⟩
      have hyr : (e ⟨y, hKJ.1 hyK⟩ : ℝ) ∈ K_r :=
        ⟨e ⟨y, hKJ.1 hyK⟩, ⟨⟨y, hKJ.1 hyK⟩, hyK, rfl⟩, rfl⟩
      rw [hKr_eq, ← heq, Set.Icc_self, Set.mem_singleton_iff] at hxr hyr
      have hxy_u : e ⟨x, hKJ.1 hxK⟩ = e ⟨y, hKJ.1 hyK⟩ := Subtype.ext (hxr.trans hyr.symm)
      exact hxy (congrArg Subtype.val (e.injective hxy_u))
    · exact hlt
  have hnot_both : ¬ (a₀ = 0 ∧ b₀ = 1) := by
    rintro ⟨ha0_eq, hb1_eq⟩
    apply hKJ.2
    intro z hzJ
    have hzr : (e ⟨z, hzJ⟩ : ℝ) ∈ Set.Icc (sInf K_r) (sSup K_r) := by
      change (e ⟨z, hzJ⟩ : ℝ) ∈ Set.Icc a₀ b₀
      rw [ha0_eq, hb1_eq]; exact ⟨(e ⟨z, hzJ⟩).2.1, (e ⟨z, hzJ⟩).2.2⟩
    rw [← hKr_eq] at hzr
    obtain ⟨t, ⟨w, hwK, hwt⟩, htz⟩ := hzr
    have hweq : w = ⟨z, hzJ⟩ := e.injective (hwt.trans (Subtype.ext htz))
    have hmem : (⟨z, hzJ⟩ : J) ∈ Subtype.val ⁻¹' K := hweq ▸ hwK
    exact hmem
  let pullU : Set unitInterval → Set S := fun U ↦ ((↑) : J → S) '' (e.symm '' U)
  have hK_eq_pull : K = pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc a₀ b₀} := by
    ext z
    simp only [pullU, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hzK
      have hzr : (e ⟨z, hKJ.1 hzK⟩ : ℝ) ∈ Set.Icc a₀ b₀ := by
        change (e ⟨z, hKJ.1 hzK⟩ : ℝ) ∈ Set.Icc (sInf K_r) (sSup K_r)
        rw [← hKr_eq]; exact ⟨e ⟨z, hKJ.1 hzK⟩, ⟨⟨z, hKJ.1 hzK⟩, hzK, rfl⟩, rfl⟩
      exact ⟨⟨z, hKJ.1 hzK⟩, ⟨e ⟨z, hKJ.1 hzK⟩, hzr, e.symm_apply_apply _⟩, rfl⟩
    · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      have htr : (t : ℝ) ∈ K_r := hKr_eq.symm ▸ ht
      obtain ⟨t', ⟨w', hw'K, hwt'⟩, htt'⟩ := htr
      have hteq : t' = t := Subtype.ext htt'
      subst hteq
      rw [← hwt', e.symm_apply_apply]
      exact hw'K
  have hpull_arc : ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ 1 →
      IsClosedArc S (pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p q}) := by
    intro p q hp0 hpq hq1
    obtain ⟨harc_pq, _⟩ := isClosedArc_Icc hpq
    have hmem_J : ∀ y : pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p q}, y.1 ∈ J := fun y ↦ by
      obtain ⟨w, _, hw⟩ := y.2; exact hw ▸ w.2
    have hmem_pq : ∀ y : pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p q},
        (e ⟨y.1, hmem_J y⟩ : ℝ) ∈ Set.Icc p q := fun y ↦ by
      obtain ⟨w, ⟨t, ht, rfl⟩, hy⟩ := y.2
      have hw : (⟨y.1, hmem_J y⟩ : J) = e.symm t := Subtype.ext hy.symm
      have het : e ⟨y.1, hmem_J y⟩ = t := by rw [hw, e.apply_symm_apply]
      rwa [het]
    let ψ : Set.Icc p q ≃ₜ pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p q} :=
      { toFun := fun x ↦ ⟨((e.symm ⟨x.1, ⟨le_trans hp0 x.2.1, le_trans x.2.2 hq1⟩⟩ : J) : S),
          ⟨_, ⟨⟨x.1, _⟩, x.2, rfl⟩, rfl⟩⟩
        invFun := fun y ↦ ⟨(e ⟨y.1, hmem_J y⟩ : ℝ), hmem_pq y⟩
        left_inv := fun x ↦ Subtype.ext (by simp [e.apply_symm_apply])
        right_inv := fun y ↦ by
          apply Subtype.ext
          dsimp
          obtain ⟨w, ⟨t, _, rfl⟩, hy⟩ := y.2
          have hw : (⟨y.1, hmem_J y⟩ : J) = e.symm t := Subtype.ext hy.symm
          have het : e ⟨y.1, hmem_J y⟩ = t := by rw [hw, e.apply_symm_apply]
          have hsub_t :
              (⟨(e ⟨y.1, hmem_J y⟩ : ℝ), by rw [het]; exact t.2⟩ : unitInterval) = t :=
            Subtype.ext (congrArg Subtype.val het)
          rw [hsub_t]
          exact hy
        continuous_toFun :=
          (continuous_subtype_val.comp (e.symm.continuous.comp
            (continuous_subtype_val.subtype_mk _))).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp (e.continuous.comp
            (continuous_subtype_val.subtype_mk hmem_J))).subtype_mk hmem_pq }
    exact ⟨ψ.symm.trans (Classical.choice harc_pq)⟩
  have hpull_sub : ∀ {U : Set unitInterval}, pullU U ⊆ J := by
    rintro U _ ⟨w, _, rfl⟩; exact w.2
  have hpull_disj_of_touch : ∀ {p₁ q₁ p₂ q₂ : ℝ}, q₁ = p₂ →
      Disjoint (interior (pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₁ q₁}))
        (interior (pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₂ q₂})) := by
    intro p₁ q₁ p₂ q₂ hq1p2
    have hinter_sub :
        pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₁ q₁} ∩
          pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₂ q₂} ⊆
        {x : S | ∃ ht : q₁ ∈ Set.Icc (0 : ℝ) 1, ((e.symm ⟨q₁, ht⟩ : J) : S) = x} := by
      rintro x ⟨⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩, ⟨_, ⟨t₂, ht₂, rfl⟩, hw12⟩⟩
      have ht12 : t₁ = t₂ := e.symm.injective (Subtype.ext hw12.symm)
      subst ht12
      have hteq : (t₁ : ℝ) = q₁ := le_antisymm ht₁.2 (hq1p2 ▸ ht₂.1)
      have hq1_mem : q₁ ∈ Set.Icc (0 : ℝ) 1 := hteq ▸ t₁.2
      have hsub_eq : (⟨q₁, hq1_mem⟩ : unitInterval) = t₁ := Subtype.ext hteq.symm
      exact ⟨hq1_mem, by rw [hsub_eq]⟩
    have hsubsingleton :
        (pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₁ q₁} ∩
          pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₂ q₂}).Subsingleton := by
      intro x hx y hy
      obtain ⟨htx, rfl⟩ := hinter_sub hx
      obtain ⟨hty, rfl⟩ := hinter_sub hy
      rfl
    rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
    exact (hsubsingleton.anti interior_subset).eq_empty_or_singleton.resolve_right <| by
      rintro ⟨x₀, hx₀⟩
      have hopen : IsOpen ({x₀} : Set S) := by
        have h0 : ({x₀} : Set S) = interior
            (pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₁ q₁} ∩
              pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc p₂ q₂}) := hx₀.symm
        exact h0 ▸ isOpen_interior
      have hclopen : IsClopen ({x₀} : Set S) := ⟨isClosed_singleton, hopen⟩
      rcases isClopen_iff.mp hclopen with hemp | huniv
      · exact Set.singleton_nonempty x₀ |>.ne_empty hemp
      · obtain ⟨a, b, hab⟩ := exists_pair_ne S
        have ha : a ∈ ({x₀} : Set S) := huniv ▸ Set.mem_univ a
        have hb : b ∈ ({x₀} : Set S) := huniv ▸ Set.mem_univ b
        rw [Set.mem_singleton_iff] at ha hb
        exact hab (ha.trans hb.symm)
  by_cases ha0_pos : 0 < a₀
  · refine ⟨pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc 0 a₀},
      hpull_arc le_rfl ha0_pos (le_trans ha₀b₀.le hb₀_1),
      Set.union_subset hpull_sub (hK_eq_pull ▸ hpull_sub),
      hK_eq_pull ▸ hpull_disj_of_touch rfl, ?_⟩
    have hunion_eq : pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc 0 a₀} ∪ K =
        pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc 0 b₀} := by
      rw [hK_eq_pull]
      ext z
      simp only [pullU, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro (⟨w, ⟨t, ht, rfl⟩, rfl⟩ | ⟨w, ⟨t, ht, rfl⟩, rfl⟩)
        · exact ⟨e.symm t, ⟨t, ⟨ht.1, le_trans ht.2 ha₀b₀.le⟩, rfl⟩, rfl⟩
        · exact ⟨e.symm t, ⟨t, ⟨le_trans ha0_pos.le ht.1, ht.2⟩, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
        by_cases hta : (t : ℝ) ≤ a₀
        · exact Or.inl ⟨e.symm t, ⟨t, ⟨ht.1, hta⟩, rfl⟩, rfl⟩
        · push Not at hta
          exact Or.inr ⟨e.symm t, ⟨t, ⟨hta.le, ht.2⟩, rfl⟩, rfl⟩
    rw [hunion_eq]
    exact (hpull_arc le_rfl (lt_trans ha0_pos ha₀b₀) hb₀_1).isConnected
  · push Not at ha0_pos
    have ha0_eq : a₀ = 0 := le_antisymm ha0_pos ha₀_0
    have hb0_lt : b₀ < 1 := lt_of_le_of_ne hb₀_1 fun h1 ↦ hnot_both ⟨ha0_eq, h1⟩
    refine ⟨pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc b₀ 1},
      hpull_arc (le_trans ha₀_0 ha₀b₀.le) hb0_lt le_rfl,
      Set.union_subset hpull_sub (hK_eq_pull ▸ hpull_sub),
      hK_eq_pull ▸ (hpull_disj_of_touch rfl).symm, ?_⟩
    have hunion_eq : pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc b₀ 1} ∪ K =
        pullU {t : unitInterval | (t : ℝ) ∈ Set.Icc a₀ 1} := by
      rw [hK_eq_pull]
      ext z
      simp only [pullU, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro (⟨w, ⟨t, ht, rfl⟩, rfl⟩ | ⟨w, ⟨t, ht, rfl⟩, rfl⟩)
        · exact ⟨e.symm t, ⟨t, ⟨le_trans ha₀b₀.le ht.1, ht.2⟩, rfl⟩, rfl⟩
        · exact ⟨e.symm t, ⟨t, ⟨ht.1, le_trans ht.2 hb0_lt.le⟩, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
        by_cases htb : b₀ ≤ (t : ℝ)
        · exact Or.inl ⟨e.symm t, ⟨t, ⟨htb, ht.2⟩, rfl⟩, rfl⟩
        · push Not at htb
          exact Or.inr ⟨e.symm t, ⟨t, ⟨ht.1, htb.le⟩, rfl⟩, rfl⟩
    rw [hunion_eq]
    exact (hpull_arc ha₀_0 (lt_trans ha₀b₀ hb0_lt) le_rfl).isConnected

private lemma not_two_map_contractive_of_lipschitzWith_one {S : Type*} [MetricSpace S]
    [CompactSpace S] (e : S ≃ₜ Circle) {f g : S → S}
    (hf_lip : LipschitzWith 1 f) (hg_lip : LipschitzWith 1 g)
    (hcov : Set.range f ∪ Set.range g = Set.univ) :
    ¬ Dynamics.IsTopologicallyContractive (![f, g] : Fin 2 → S → S) := by
  classical
  intro htc
  have hf : Continuous f := hf_lip.continuous
  have hg : Continuous g := hg_lip.continuous
  have hConnS : ConnectedSpace S :=
    { toNonempty := ⟨e.symm 1⟩
      isPreconnected_univ := by
        rw [← e.symm.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image e.symm e.symm.continuous.continuousOn }
  have hNontrivS : Nontrivial S := ⟨⟨e.symm 1, e.symm (-1), fun h ↦ by
    have h1m1 : (1 : Circle) = -1 := e.symm.injective h
    have hval := congrArg Subtype.val h1m1
    norm_num at hval⟩⟩
  have hiter_surj : ∀ {h : S → S},
      Set.range h = Set.univ → ∀ n : ℕ, h^[n] '' Set.univ = Set.univ := by
    intro h hsurj n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ', Set.image_comp, ih, Set.image_univ, hsurj]
  have hf_nsurj : Set.range f ≠ Set.univ := by
    intro hsurj
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    obtain ⟨k, _, hdiam⟩ := htc (dist x y) (dist_pos.mpr hxy)
    have hk := hdiam (fun _ : Fin k ↦ (0 : Fin 2))
    have hpoint : ∀ (m : ℕ) (w : S),
        Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
          (fun _ : Fin m ↦ (0 : Fin 2)) w = f^[m] w := by
      intro m
      induction m with
      | zero => intro w; simp [Dynamics.evalUnaryWord_zero]
      | succ m ihm =>
        intro w
        rw [Dynamics.evalUnaryWord_succ, Function.iterate_succ_apply']
        have htail : Fin.tail (fun _ : Fin (m + 1) ↦ (0 : Fin 2)) = fun _ : Fin m ↦ (0 : Fin 2) :=
          rfl
        rw [htail, ihm w]
        rfl
    have himg : Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
        (fun _ : Fin k ↦ (0 : Fin 2)) '' Set.univ = f^[k] '' Set.univ := by
      ext z; simp [hpoint]
    rw [himg, hiter_surj hsurj k] at hk
    have hd_le : dist x y ≤ Metric.diam (Set.univ : Set S) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (Set.mem_univ x) (Set.mem_univ y)
    linarith
  have hg_nsurj : Set.range g ≠ Set.univ := by
    intro hsurj
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    obtain ⟨k, _, hdiam⟩ := htc (dist x y) (dist_pos.mpr hxy)
    have hk := hdiam (fun _ : Fin k ↦ (1 : Fin 2))
    have hpoint : ∀ (m : ℕ) (w : S),
        Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
          (fun _ : Fin m ↦ (1 : Fin 2)) w = g^[m] w := by
      intro m
      induction m with
      | zero => intro w; simp [Dynamics.evalUnaryWord_zero]
      | succ m ihm =>
        intro w
        rw [Dynamics.evalUnaryWord_succ, Function.iterate_succ_apply']
        have htail : Fin.tail (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) = fun _ : Fin m ↦ (1 : Fin 2) :=
          rfl
        rw [htail, ihm w]
        rfl
    have himg : Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
        (fun _ : Fin k ↦ (1 : Fin 2)) '' Set.univ = g^[k] '' Set.univ := by
      ext z; simp [hpoint]
    rw [himg, hiter_surj hsurj k] at hk
    have hd_le : dist x y ≤ Metric.diam (Set.univ : Set S) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (Set.mem_univ x) (Set.mem_univ y)
    linarith
  have hA_arc : IsClosedArc S (Set.range f) :=
    isClosedArc_range_of_covering e hf hg hcov hf_nsurj hg_nsurj
  have hB_arc : IsClosedArc S (Set.range g) :=
    isClosedArc_range_of_covering e hg hf (Set.union_comm _ _ ▸ hcov) hg_nsurj hf_nsurj
  obtain ⟨a₁, a₂, _, hendA⟩ := hA_arc.exists_pair_ne_arcEndpoints
  obtain ⟨u, hfu⟩ := (show a₁ ∈ arcEndpoints (Set.range f) by simp [hendA]).1
  obtain ⟨v, hfv⟩ := (show a₂ ∈ arcEndpoints (Set.range f) by simp [hendA]).1
  have huv_end : arcEndpoints (Set.range f) = {f u, f v} := by rw [hendA, hfu, hfv]
  have h_not_const_on_arc : ∀ {J : Set S}, IsClosedArc S J → ¬ (f '' J).Subsingleton := by
    intro J hJ hsub
    obtain ⟨J', hJ', hJ'J, hJ'_ne, hJ'_int⟩ := exists_subarc_disjoint_interior_pair hJ u v
    obtain ⟨x₀, hx₀⟩ := hJ'_ne
    have hfJ'_eq : f '' J' = {f x₀} := Set.Subset.antisymm
      (fun y hy ↦ hsub (Set.image_mono hJ'J hy) (Set.image_mono hJ'J ⟨x₀, hx₀, rfl⟩))
      (Set.singleton_subset_iff.mpr ⟨x₀, hx₀, rfl⟩)
    obtain ⟨p', q', hpq', hendJ'⟩ := hJ'.exists_pair_ne_arcEndpoints
    have hdist_pos : 0 < dist p' q' := dist_pos.mpr hpq'
    let ε₀ : ℝ := dist p' q' / 14
    have hε₀ : 0 < ε₀ := div_pos hdist_pos (by norm_num)
    obtain ⟨_, hloss⟩ := coveringNumber_sub_image_le_twelve e hf_lip hg_lip
      hA_arc hB_arc hcov huv_end hJ' hJ'_int hε₀
    rw [hfJ'_eq, coveringNumber_singleton e hε₀ (f x₀)] at hloss
    have hend_bound := dist_le_mul_coveringNumber_of_isClosedArc e hε₀ hJ'
      (a := p') (b := q') (by simp [hendJ']) (by simp [hendJ'])
    have hN_le : (coveringNumber ε₀ J' : ℝ) ≤ 13 := by exact_mod_cast (show _ ≤ 13 by omega)
    have : dist p' q' ≤ ε₀ * 13 := hend_bound.trans (mul_le_mul_of_nonneg_left hN_le hε₀.le)
    dsimp [ε₀] at this
    linarith
  let Jseq : ℕ → Set S := fun n ↦ f^[n + 1] '' Set.univ
  have hJseq_succ : ∀ m : ℕ, Jseq (m + 1) = f '' Jseq m := fun m ↦ by
    ext x
    simp only [Jseq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨by
        rintro ⟨w, rfl⟩
        exact ⟨f^[m + 1] w, ⟨w, rfl⟩, (Function.iterate_succ_apply' f (m + 1) w).symm⟩,
      by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, Function.iterate_succ_apply' f (m + 1) w⟩⟩
  have hJseq_arc : ∀ n : ℕ, IsClosedArc S (Jseq n) := by
    intro n
    induction n with
    | zero =>
      have h0 : Jseq 0 = Set.range f := by ext x; simp [Jseq]
      rw [h0]; exact hA_arc
    | succ n ih =>
      rw [hJseq_succ n]
      rcases subcontinuum_trichotomy e (ih.isContinuum.image hf.continuousOn) with
        hsub | harc | huniv
      · exact (h_not_const_on_arc ih hsub).elim
      · exact harc
      · exfalso
        have hsubA : f '' Jseq n ⊆ Set.range f := Set.image_subset_range f _
        rw [huniv] at hsubA
        exact hf_nsurj (Set.Subset.antisymm (Set.subset_univ _) hsubA)
  have hJseq_anti : Antitone Jseq := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rintro _ ⟨x, _, rfl⟩
    rw [Function.iterate_succ_apply f (n + 1) x]
    exact ⟨f x, Set.mem_univ _, rfl⟩
  have hJseq_diam_tendsto :
      Filter.Tendsto (fun n ↦ Metric.diam (Jseq n)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, _, hdiam⟩ := htc η hη
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
    have hpoint : ∀ (m : ℕ) (w : S),
        Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
          (fun _ : Fin m ↦ (0 : Fin 2)) w = f^[m] w := by
      intro m
      induction m with
      | zero => intro w; simp [Dynamics.evalUnaryWord_zero]
      | succ m ihm =>
        intro w
        rw [Dynamics.evalUnaryWord_succ, Function.iterate_succ_apply']
        have htail : Fin.tail (fun _ : Fin (m + 1) ↦ (0 : Fin 2)) = fun _ : Fin m ↦ (0 : Fin 2) :=
          rfl
        rw [htail, ihm w]
        rfl
    have hsubN : Jseq N ⊆ Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
        (fun _ : Fin N ↦ (0 : Fin 2)) '' Set.univ := by
      rintro _ ⟨x, _, rfl⟩
      refine ⟨f x, Set.mem_univ _, ?_⟩
      rw [hpoint, ← Function.iterate_succ_apply f N x]
    have hle : Metric.diam (Jseq n) ≤ Metric.diam
        (Dynamics.evalUnaryWord (![f, g] : Fin 2 → S → S)
          (fun _ : Fin N ↦ (0 : Fin 2)) '' Set.univ) :=
      Metric.diam_mono ((hJseq_anti hn).trans hsubN) Metric.isBounded_of_compactSpace
    exact lt_of_le_of_lt hle (hdiam (fun _ : Fin N ↦ (0 : Fin 2)))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Jseq (fun n ↦ hJseq_anti (Nat.le_succ n)) (fun n ↦ (hJseq_arc n).nonempty)
    (hJseq_arc 0).isCompact (fun n ↦ (hJseq_arc n).isClosed)
  have hp_mem : ∀ n : ℕ, p ∈ Jseq n := Set.mem_iInter.mp hp
  have hfp : f p = p := by
    have hfp_mem : ∀ n : ℕ, f p ∈ Jseq n
      | 0 => ⟨p, Set.mem_univ p, rfl⟩
      | n + 1 => by
        obtain ⟨x, _, hxp⟩ := hp_mem n
        refine ⟨x, Set.mem_univ x, ?_⟩
        rw [Function.iterate_succ_apply', hxp]
    have hdist0 : dist (f p) p = 0 := by
      refine le_antisymm ?_ dist_nonneg
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [zero_add]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hJseq_diam_tendsto η hη
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hN'
      have hd_le : dist (f p) p ≤ Metric.diam (Jseq N) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace (hfp_mem N) (hp_mem N)
      exact le_of_lt (lt_of_le_of_lt hd_le hN')
    exact dist_eq_zero.mp hdist0
  have h_avoid_pt : ∀ z : S, f z ∈ arcEndpoints (Set.range f) →
      ∃ N : ℕ, ∀ n ≥ N, z ∉ interior (Jseq n) := by
    intro z hfz_end
    by_cases hzp : z = p
    · subst hzp
      refine ⟨0, fun n _ hint ↦ ?_⟩
      have hint0 : z ∈ interior (Jseq 0) := interior_mono (hJseq_anti (Nat.zero_le n)) hint
      have hJ0_eq : Jseq 0 = Set.range f := by ext x; simp [Jseq]
      rw [hJ0_eq] at hint0
      have hz_end : z ∈ arcEndpoints (Set.range f) := hfp ▸ hfz_end
      let e' := e.trans unitAddCircleHomeomorphCircle.symm
      have harc' : IsClosedArc UnitAddCircle (e' '' Set.range f) := hA_arc.image_homeomorph e'
      obtain ⟨a, b, hab, hlen, heq_u⟩ := exists_strict_circleIcc_of_isClosedArc_main harc'
      have hz'_end : e' z ∈ arcEndpoints (e' '' Set.range f) := by
        rw [arcEndpoints_image_homeomorph e']; exact ⟨z, hz_end, rfl⟩
      have hz'_int : e' z ∈ interior (e' '' Set.range f) := by
        rw [← e'.image_interior]; exact ⟨z, hint0, rfl⟩
      rw [heq_u, Dynamics.interior_circleIcc_eq_circleIoo hlen] at hz'_int
      have hend_ab :
          arcEndpoints (Dynamics.circleIcc a b) = {(a : UnitAddCircle), (b : UnitAddCircle)} := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        obtain ⟨_, hend⟩ := isClosedArc_circleExp_Icc
          (mul_lt_mul_of_pos_left hab h2pi) (by nlinarith)
        let eU := unitAddCircleHomeomorphCircle
        have himg : eU.symm '' (Circle.exp '' Set.Icc (2 * Real.pi * a) (2 * Real.pi * b)) =
            Dynamics.circleIcc a b := by
          ext u
          rw [Dynamics.mem_circleIcc_iff]
          constructor
          · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
            refine ⟨θ / (2 * Real.pi),
              ⟨by
                rw [← mul_div_cancel_left₀ a h2pi.ne']
                exact div_le_div_of_nonneg_right hθ.1 h2pi.le,
               by
                rw [← mul_div_cancel_left₀ b h2pi.ne']
                exact div_le_div_of_nonneg_right hθ.2 h2pi.le⟩, ?_⟩
            apply eU.injective
            rw [eU.apply_symm_apply, unitAddCircleHomeomorphCircle_coe, mul_div_cancel₀ _ h2pi.ne']
          · rintro ⟨t, ht, rfl⟩
            refine ⟨Circle.exp (2 * Real.pi * t),
              ⟨2 * Real.pi * t,
                ⟨mul_le_mul_of_nonneg_left ht.1 h2pi.le, mul_le_mul_of_nonneg_left ht.2 h2pi.le⟩,
                rfl⟩, ?_⟩
            apply eU.injective
            rw [eU.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
        rw [← himg, arcEndpoints_image_homeomorph eU.symm, hend]
        ext u
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩
          · left; apply eU.injective; rw [eU.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
          · right; apply eU.injective; rw [eU.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
        · rintro (rfl | rfl)
          · refine ⟨Circle.exp (2 * Real.pi * a), Or.inl rfl, ?_⟩
            apply eU.injective; rw [eU.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
          · refine ⟨Circle.exp (2 * Real.pi * b), Or.inr rfl, ?_⟩
            apply eU.injective; rw [eU.apply_symm_apply, unitAddCircleHomeomorphCircle_coe]
      rw [heq_u, hend_ab] at hz'_end
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'_end
      rw [Dynamics.mem_circleIoo_iff] at hz'_int
      obtain ⟨t, ht, htz'⟩ := hz'_int
      rcases hz'_end with ha_eq | hb_eq
      · obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_coe_iff_main.mp (htz'.trans ha_eq)
        have htk : t - a = (k : ℝ) := hk
        have hk1 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith [ht.1])
        have hk2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [ht.2, hlen])
        omega
      · obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_coe_iff_main.mp (htz'.trans hb_eq)
        have htk : t - b = (k : ℝ) := hk
        have hk1 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [ht.1, hlen])
        have hk2 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith [ht.2])
        omega
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hJseq_diam_tendsto (dist z p) (dist_pos.mpr hzp)
      refine ⟨N, fun n hn hint ↦ ?_⟩
      have hN' := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at hN'
      have hd_le : dist z p ≤ Metric.diam (Jseq n) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
          (interior_subset hint) (hp_mem n)
      linarith
  obtain ⟨Nu, hNu⟩ := h_avoid_pt u (by simp [huv_end])
  obtain ⟨Nv, hNv⟩ := h_avoid_pt v (by simp [huv_end])
  let n₀ : ℕ := max Nu Nv
  have hJ_int : Disjoint (interior (Jseq n₀)) {u, v} := by
    rw [Set.disjoint_left]
    rintro z hz (rfl | rfl)
    · exact hNu n₀ (le_max_left Nu Nv) hz
    · exact hNv n₀ (le_max_right Nu Nv) hz
  have hstrict : Jseq (n₀ + 1) ⊂ Jseq n₀ := by
    refine ⟨hJseq_anti (Nat.le_succ n₀), fun hrev ↦ ?_⟩
    have heq0 : Jseq (n₀ + 1) = Jseq n₀ := Subset.antisymm (hJseq_anti (Nat.le_succ n₀)) hrev
    have hconst : ∀ m : ℕ, Jseq (n₀ + m) = Jseq n₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [← Nat.add_assoc, hJseq_succ (n₀ + m), ihm, ← hJseq_succ n₀, heq0]
    obtain ⟨a, b, hab, hend⟩ := (hJseq_arc n₀).exists_pair_ne_arcEndpoints
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hJseq_diam_tendsto (dist a b) (dist_pos.mpr hab)
    have hM' := hM (n₀ + M) (Nat.le_add_left M n₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg, hconst M] at hM'
    have hd_le : dist a b ≤ Metric.diam (Jseq n₀) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
        (show a ∈ arcEndpoints (Jseq n₀) by simp [hend]).1
        (show b ∈ arcEndpoints (Jseq n₀) by simp [hend]).1
    linarith
  let J := Jseq n₀
  let K := Jseq (n₀ + 1)
  have hK_eq_fJ : K = f '' J := hJseq_succ n₀
  obtain ⟨L, hL_arc, hLK_sub, hLK_disj, hLK_conn⟩ :=
    exists_arc_diff_subarc (hJseq_arc n₀) (hJseq_arc (n₀ + 1)) hstrict
  have hL_ne_K : L ≠ K := by
    intro hLK
    let e' := e.trans unitAddCircleHomeomorphCircle.symm
    obtain ⟨a', b', hab', hlen', heq'⟩ :=
      exists_strict_circleIcc_of_isClosedArc_main (hL_arc.image_homeomorph e')
    have hint_ne : (interior (e' '' L)).Nonempty := by
      rw [heq', Dynamics.interior_circleIcc_eq_circleIoo hlen']
      exact Dynamics.circleIoo_nonempty hab'
    rw [← e'.image_interior] at hint_ne
    obtain ⟨_, x, hx_int, rfl⟩ := hint_ne
    have hx_intK : x ∈ interior K := hLK ▸ hx_int
    exact Set.disjoint_left.mp hLK_disj hx_int hx_intK
  obtain ⟨a, b, hab, hendL⟩ := hL_arc.exists_pair_ne_arcEndpoints
  have hdist_pos : 0 < dist a b := dist_pos.mpr hab
  let ε₀ : ℝ := dist a b / 17
  have hε₀ : 0 < ε₀ := div_pos hdist_pos (by norm_num)
  let P2 : Finset (Set S) := {L, K}
  have hP2_union : (⋃ I ∈ P2, I) = L ∪ K := by ext x; simp [P2]
  have hP2_disj : (P2 : Set (Set S)).PairwiseDisjoint interior := by
    intro I₁ hI₁ I₂ hI₂ hne
    simp only [P2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hI₁ hI₂
    rcases hI₁ with rfl | rfl <;> rcases hI₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hLK_disj
    · exact hLK_disj.symm
    · exact (hne rfl).elim
  have hcut := sum_coveringNumber_le_of_isClosedArc_partition e hε₀ P2
    (by
      intro I hI
      simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl
      · exact hL_arc
      · exact hJseq_arc (n₀ + 1))
    hP2_disj (hP2_union ▸ hLK_conn)
  rw [Finset.sum_pair hL_ne_K, hP2_union, Finset.card_pair hL_ne_K] at hcut
  have hmono : coveringNumber ε₀ (L ∪ K) ≤ coveringNumber ε₀ J :=
    coveringNumber_mono e hε₀ hLK_sub
  obtain ⟨_, hloss⟩ := coveringNumber_sub_image_le_twelve e hf_lip hg_lip
    hA_arc hB_arc hcov huv_end (hJseq_arc n₀) hJ_int hε₀
  change coveringNumber ε₀ J - coveringNumber ε₀ (f '' J) ≤ 12 at hloss
  rw [← hK_eq_fJ] at hloss
  have hend_bound := dist_le_mul_coveringNumber_of_isClosedArc e hε₀ hL_arc
    (a := a) (b := b) (by simp [hendL]) (by simp [hendL])
  have hNL_real : (coveringNumber ε₀ L : ℝ) ≤ 16 := by
    exact_mod_cast (show coveringNumber ε₀ L ≤ 16 by omega)
  have : dist a b ≤ ε₀ * 16 := hend_bound.trans (mul_le_mul_of_nonneg_left hNL_real hε₀.le)
  dsimp [ε₀] at this
  linarith

/-- **Theorem 1.2 (`\label{thm:main}`, metric form)**: On a compact metric space $(S, d)$
homeomorphic to the circle, no pair of continuous self-maps $f, g : S \to S$ with
$f(S) \cup g(S) = S$ is topologically contractive. -/
theorem thm_circle_not_two_map_contractive_of_metricSpace {S : Type*} [mS : MetricSpace S]
    [hcomp : CompactSpace S] (e : S ≃ₜ Circle) {f g : S → S}
    (hf : Continuous f) (hg : Continuous g)
    (hcov : Set.range f ∪ Set.range g = Set.univ) :
    ¬ Dynamics.IsTopologicallyContractive (![f, g] : Fin 2 → S → S) := by
  intro htc
  have hneS : Nonempty S := ⟨e.symm 1⟩
  have hf_cont : ∀ i : Fin 2, Continuous ((![f, g] : Fin 2 → S → S) i) := fun i ↦ by
    fin_cases i <;> assumption
  obtain ⟨ρ, hρ_top, hlip⟩ := lem_common_nonexpanding_metric hf_cont htc
  have huc : @UniformContinuous S S mS.toUniformSpace ρ.toUniformSpace id :=
    @CompactSpace.uniformContinuous_of_continuous S S mS.toUniformSpace ρ.toUniformSpace hcomp id
      (by
        rw [hρ_top]
        exact @continuous_id S mS.toUniformSpace.toTopologicalSpace)
  have htc_ρ : @Dynamics.IsTopologicallyContractive S ρ.toPseudoMetricSpace (Fin 2) ![f, g] :=
    htc.of_uniformContinuous_id huc
      (fun _ ↦ @Metric.isBounded_of_compactSpace S _ mS.toPseudoMetricSpace hcomp)
  have hcomp_ρ : @CompactSpace S ρ.toUniformSpace.toTopologicalSpace := hρ_top ▸ hcomp
  have he_ρ : @Homeomorph S Circle ρ.toUniformSpace.toTopologicalSpace inferInstance := hρ_top ▸ e
  have hf_lip : @LipschitzWith S S ρ.toPseudoEMetricSpace ρ.toPseudoEMetricSpace 1 f := by
    simpa using hlip 0
  have hg_lip : @LipschitzWith S S ρ.toPseudoEMetricSpace ρ.toPseudoEMetricSpace 1 g := by
    simpa using hlip 1
  exact @not_two_map_contractive_of_lipschitzWith_one S ρ hcomp_ρ he_ρ f g hf_lip hg_lip hcov htc_ρ

/-- **Theorem 1.2 (`\label{thm:main}`)**: Let $S$ be a space homeomorphic to the circle. If
continuous maps $f, g : S \to S$ satisfy $f(S) \cup g(S) = S$, then $\{f, g\}$ is not
topologically contractive. -/
theorem thm_circle_not_two_map_fractal {S : Type*} [TopologicalSpace S]
    (hS : Nonempty (S ≃ₜ Circle)) {f g : S → S}
    (hf : Continuous f) (hg : Continuous g)
    (hcov : Set.range f ∪ Set.range g = Set.univ) :
    ¬ ∀ (d : MetricSpace S),
        d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace S› →
          @Dynamics.IsTopologicallyContractive S d.toPseudoMetricSpace (Fin 2) ![f, g] := by
  obtain ⟨e⟩ := hS
  have hcomp : CompactSpace S := e.symm.compactSpace
  let d₀ : MetricSpace S := (inferInstance : MetricSpace Circle).induced e e.injective
  have hd₀ : d₀.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace S› := by
    change TopologicalSpace.induced e
      (inferInstance : MetricSpace Circle).toUniformSpace.toTopologicalSpace = _
    exact e.isInducing.eq_induced.symm
  have hcomp_d₀ : @CompactSpace S d₀.toUniformSpace.toTopologicalSpace := hd₀ ▸ hcomp
  have he_d₀ : @Homeomorph S Circle d₀.toUniformSpace.toTopologicalSpace inferInstance := hd₀ ▸ e
  intro htc_all
  exact @thm_circle_not_two_map_contractive_of_metricSpace S d₀ hcomp_d₀ he_d₀ f g
    (hd₀.symm ▸ hf) (hd₀.symm ▸ hg) hcov (htc_all d₀ hd₀)

/-- **Corollary 1.3 (`\label{cor:wn}`)**: The witnessing number of any space $S$ homeomorphic to
the circle is equal to $3$. -/
theorem cor_circle_witnessingNumber_eq_three {S : Type*} [TopologicalSpace S]
    (hS : Nonempty (S ≃ₜ Circle)) :
    Dynamics.witnessingNumber S = 3 := by
  classical
  obtain ⟨e⟩ := hS
  have hcomp_u : CompactSpace UnitAddCircle := unitAddCircleHomeomorphCircle.symm.compactSpace
  let mU : MetricSpace UnitAddCircle := inferInstance
  have hfrac_u : Dynamics.IsTopologicalFractal UnitAddCircle :=
    @Dynamics.isTopologicalFractal_of_metricSpace UnitAddCircle mU hcomp_u 3 (by omega)
      circleWitnessMaps (fun i ↦ (lipschitzWith_circleWitnessMaps i).continuous)
      iUnion_range_circleWitnessMaps exists_word_diam_lt_circleWitnessMaps
  have htc_u : @Dynamics.IsTopologicallyContractive UnitAddCircle mU.toPseudoMetricSpace (Fin 3)
      circleWitnessMaps := exists_word_diam_lt_circleWitnessMaps
  have hwn_u_le : Dynamics.witnessingNumber UnitAddCircle ≤ 3 :=
    Dynamics.witnessingNumber_le_of_witness (by omega : 0 < 3) circleWitnessMaps
      (fun i ↦ (lipschitzWith_circleWitnessMaps i).continuous)
      iUnion_range_circleWitnessMaps
      (fun d hd ↦
        htc_u.of_uniformContinuous_id
          (@CompactSpace.uniformContinuous_of_continuous UnitAddCircle UnitAddCircle
            mU.toUniformSpace d.toUniformSpace hcomp_u id
            (by
              rw [hd]
              exact continuous_id))
          (fun _ ↦
            @Metric.isBounded_of_compactSpace UnitAddCircle _ mU.toPseudoMetricSpace hcomp_u))
  let e' : UnitAddCircle ≃ₜ S := unitAddCircleHomeomorphCircle.trans e.symm
  have hfrac_S : Dynamics.IsTopologicalFractal S := e'.isTopologicalFractal_iff.mp hfrac_u
  have hwn_S_le : Dynamics.witnessingNumber S ≤ 3 := by
    rw [e'.symm.witnessingNumber_eq]
    exact hwn_u_le
  have hNontrivS : Nontrivial S := ⟨⟨e.symm 1, e.symm (-1), fun h ↦ by
    have h1m1 : (1 : Circle) = -1 := e.symm.injective h
    have hval := congrArg Subtype.val h1m1
    norm_num at hval⟩⟩
  have hwn_S_ge2 : 2 ≤ Dynamics.witnessingNumber S :=
    Dynamics.two_le_witnessingNumber_of_nontrivial hfrac_S
  have hwn_ne2 : Dynamics.witnessingNumber S ≠ 2 := by
    intro h2
    have hspec := Nat.find_spec hfrac_S.2.2
    have hfind2 : Nat.find hfrac_S.2.2 = 2 := by
      rw [Dynamics.witnessingNumber_def, dite_eq_left hfrac_S] at h2
      exact h2
    generalize Nat.find hfrac_S.2.2 = k at hspec hfind2
    subst hfind2
    obtain ⟨f, _, hf_cont, hf_cov, hf_tc⟩ := hspec
    have hcov01 : Set.range (f 0) ∪ Set.range (f 1) = Set.univ := by
      ext z
      refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
      have hz : z ∈ ⋃ i : Fin 2, Set.range (f i) := hf_cov.symm ▸ Set.mem_univ z
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    have hvec : ![f 0, f 1] = f := by
      ext i x
      fin_cases i <;> rfl
    rw [← hvec] at hf_tc
    exact thm_circle_not_two_map_fractal ⟨e⟩ (hf_cont 0) (hf_cont 1) hcov01 hf_tc
  omega

end MainTheorem

end

end Papers.arxiv_2609_21611
