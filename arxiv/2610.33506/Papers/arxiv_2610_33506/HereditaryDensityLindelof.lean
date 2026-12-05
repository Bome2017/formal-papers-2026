module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33506.FlooredInvariants

/-!
# Hereditary Lindelöf Number, Hereditary Density, Weight, and Lindelöf Number of $Q_p(X, Y)$

Formalization of Theorems 4.1, 4.3, and 4.6, Corollaries 4.2, 4.4, and 4.7, Remark 3, and the
weight equality $w(Q_p(X, Y)) = |X|$ (\cite[Theorem 4.7]{MR4491569}) from Section 4 of Mandeep
Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of
quasicontinuous functions with the topology of pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

-
  `hereditaryLindelofNum_lift_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le`,

  `hereditaryLindelofNum_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le`,

  `hereditaryLindelofNum_lift_le_hereditaryDensityCard_pointwiseQuasicontinuousMap`,

  `hereditaryLindelofNum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap`,

  `isHereditarilyLindelof_of_isHereditarilySeparable_pointwiseQuasicontinuousMap`:
  $hl(X) \le hd(Q_p(X, Y))$ and Corollary 4.2.
-
  `hereditaryDensityCard_lift_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le`,

  `hereditaryDensityCard_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le`,

  `hereditaryDensityCard_lift_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`,

  `hereditaryDensityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`,

  `isHereditarilySeparable_of_isHereditarilyLindelof_pointwiseQuasicontinuousMap`:
  $hd(X) \le hl(Q_p(X, Y))$ and Corollary 4.4.
- `Papers.arxiv_2610_33506.hereditaryLindelofNum_pointwiseContinuousMap_le`,
  `Papers.arxiv_2610_33506.hereditaryDensityCard_pointwiseContinuousMap_le`:
  $hl(C_p(X, Y)) \le hl(Q_p(X, Y))$ and $hd(C_p(X, Y)) \le hd(Q_p(X, Y))$ (Remark 3).
- `Papers.arxiv_2610_33506.weightCard_pointwiseQuasicontinuousMap_lift_eq`,
  `Papers.arxiv_2610_33506.weightCard_pointwiseQuasicontinuousMap_eq`,
  `Papers.arxiv_2610_33506.lindelofNum_pointwiseQuasicontinuousMap_lift_le`,
  `Papers.arxiv_2610_33506.lindelofNum_pointwiseQuasicontinuousMap_le`,
  `Papers.arxiv_2610_33506.lindelofSpace_pointwiseQuasicontinuousMap_of_countable`:
  $w(Q_p(X, Y)) = |X|$ (\cite[Theorem 4.7]{MR4491569}), $l(Q_p(X, Y)) \le |X|$, and Lindelöfness
  for countable $X$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex` (Section 4,
  ):
  -  (lines 338–347):
    `hereditaryLindelofNum_lift_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le`,
    `hereditaryLindelofNum_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le`,
    `hereditaryLindelofNum_lift_le_hereditaryDensityCard_pointwiseQuasicontinuousMap`,
    `hereditaryLindelofNum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap`.
  -  (lines 349–351):
    `isHereditarilyLindelof_of_isHereditarilySeparable_pointwiseQuasicontinuousMap`.
  -  (lines 353–363):
    `hereditaryDensityCard_lift_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le`,
    `hereditaryDensityCard_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le`,
    `hereditaryDensityCard_lift_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`,
    `hereditaryDensityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`.
  -  (lines 365–367):
    `isHereditarilySeparable_of_isHereditarilyLindelof_pointwiseQuasicontinuousMap`.
  - Remark 3 (lines 388–390):
    `hereditaryLindelofNum_pointwiseContinuousMap_le`,
    `hereditaryDensityCard_pointwiseContinuousMap_le`.
  -  (lines 392–398):
    `weightCard_pointwiseQuasicontinuousMap_lift_eq`, `weightCard_pointwiseQuasicontinuousMap_eq`,
    `lindelofNum_pointwiseQuasicontinuousMap_lift_le`,
    `lindelofNum_pointwiseQuasicontinuousMap_le`.
  -  (lines 400–402):
    `lindelofSpace_pointwiseQuasicontinuousMap_of_countable`.

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function Set TopologicalSpace Topology
open scoped Topology

universe u v

namespace Papers.arxiv_2610_33506

private lemma card_lift_range_le {A : Type (max u v)} {B : Type u} (f : A → B) :
    Cardinal.lift.{v} #(Set.range f) ≤ #A := by
  have hl : Cardinal.lift.{v} #(Set.range f) = #(ULift.{v} ↥(Set.range f)) := by
    simp
  rw [hl]
  exact Cardinal.mk_le_of_surjective
    (f := fun a : A ↦ (ULift.up ⟨f a, a, rfl⟩ : ULift.{v} ↥(Set.range f)))
    fun ⟨⟨_, a, rfl⟩⟩ ↦ ⟨a, rfl⟩

/-! ### Theorem 4.1, Corollary 4.2, Theorem 4.3, Corollary 4.4, and Remark 3 -/

/-- If $X$ is regular, $Y$ is
nontrivial $T_1$, $\kappa \ge \aleph_0$, and $hd(Q_p(X, Y)) \le \kappa$, then $hl(X) \le \kappa$.
-/
theorem hereditaryLindelofNum_lift_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [Nontrivial Y] [T1Space Y] {κ : Cardinal.{max u v}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : hereditaryDensityCard (PointwiseQuasicontinuousMap X Y) ≤ κ) :
    Cardinal.lift.{v} (hereditaryLindelofNum X) ≤ κ := by
  rw [hereditaryLindelofNum_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le hκ ?_
  by_contra! hlt
  obtain ⟨κ₀, hκ₀lt, hκ₀eq⟩ := Cardinal.lt_lift_iff.mp hlt
  have hnot : ¬ hereditaryLindelofDegree X ≤ κ₀ := not_le_of_gt hκ₀lt
  rw [hereditaryLindelofDegree_le_iff] at hnot
  push Not at hnot
  obtain ⟨Z, hZ⟩ := hnot
  have hZnot : ¬ lindelofDegree ↥Z ≤ κ₀ := not_le_of_gt hZ
  rw [lindelofDegree_le_iff] at hZnot
  push Not at hZnot
  obtain ⟨𝒰, h𝒰, h𝒰no⟩ := hZnot
  choose W hW𝒰 hzW using fun z : ↥Z ↦ h𝒰.exists_mem z
  choose U hUo hUeq using fun z : ↥Z ↦ isOpen_induced_iff.mp (h𝒰.isOpen (hW𝒰 z))
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  have hq_exists : ∀ z : ↥Z, ∃ q : QuasicontinuousMap X Y,
      q z.1 = y₁ ∧ ∀ w ∈ (U z)ᶜ, q w = y₀ := fun z ↦ by
    refine exists_quasicontinuousMap_eq_of_isClosed (hUo z).isClosed_compl ?_ y₁ y₀
    rw [Set.mem_compl_iff, not_not]
    have hzpre : z ∈ Subtype.val ⁻¹' U z := (hUeq z).symm ▸ hzW z
    exact hzpre
  choose q hqz hqU using hq_exists
  let f : ↥Z → PointwiseQuasicontinuousMap X Y := fun z ↦
    PointwiseQuasicontinuousMap.ofQuasicontinuousMap (q z)
  let F : Set (PointwiseQuasicontinuousMap X Y) := Set.range f
  have hF_le : topologicalDensity ↥F ≤ κ := by
    refine (topologicalDensity_subtype_le_hereditaryDensity F).trans ?_
    refine le_trans ?_ h
    rw [hereditaryDensityCard_eq_max]
    exact le_max_right _ _
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity ↥F
  let V : Set Y := ({y₀} : Set Y)ᶜ
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hy₁V : y₁ ∈ V := hyne.symm
  have hDhit : ∀ z : ↥Z, ∃ d : ↥D, d.1.1 z.1 ∈ V := fun z ↦ by
    let N : Set ↥F := Subtype.val ⁻¹' PointwiseQuasicontinuousMap.subbaseSet z.1 V
    have hNo : IsOpen N := (PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo).preimage
      continuous_subtype_val
    have hNne : N.Nonempty := ⟨⟨f z, ⟨z, rfl⟩⟩, by
      change q z z.1 ∈ V
      rw [hqz z]
      exact hy₁V⟩
    obtain ⟨d, hdN, hdD⟩ := hDdense.inter_open_nonempty N hNo hNne
    exact ⟨⟨d, hdD⟩, hdN⟩
  choose z_of hz_of using fun d : ↥D ↦ d.1.2
  let 𝒱 : Set (Set ↥Z) := Set.range fun d : ↥D ↦ W (z_of d)
  refine h𝒰no 𝒱 (by rintro _ ⟨d, rfl⟩; exact hW𝒰 (z_of d)) ?_ ?_
  · refine Cardinal.lift_le.{v}.mp ?_
    calc
      Cardinal.lift.{v} #𝒱 ≤ #↥D := card_lift_range_le fun d : ↥D ↦ W (z_of d)
      _ = topologicalDensity ↥F := hDcard
      _ ≤ κ := hF_le
      _ = Cardinal.lift.{v} κ₀ := hκ₀eq.symm
  · ext z
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨d, hdV⟩ := hDhit z
    refine ⟨W (z_of d), ⟨d, rfl⟩, ?_⟩
    rw [← hUeq (z_of d)]
    change z.1 ∈ U (z_of d)
    by_contra hznot
    have heq_f : f (z_of d) = d.1.1 := hz_of d
    have hval : d.1.1 z.1 = y₀ := by
      rw [← heq_f]
      exact hqU (z_of d) z.1 hznot
    exact hdV hval

/-- If $X$ is regular, $Y$ is nontrivial $T_1$, and
$\kappa \ge \aleph_0$, then $hd(Q_p(X, Y)) \le \kappa$ implies $hl(X) \le \kappa$. -/
theorem hereditaryLindelofNum_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y]
    [T1Space Y] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : hereditaryDensityCard (PointwiseQuasicontinuousMap X Y) ≤ κ) :
    hereditaryLindelofNum X ≤ κ := by
  simpa using
    hereditaryLindelofNum_lift_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le hκ h

/-- $hl(X) \le hd(Q_p(X, Y))$ (after cardinal lift) for regular $X$ and nontrivial $T_1$
space $Y$. -/
theorem hereditaryLindelofNum_lift_le_hereditaryDensityCard_pointwiseQuasicontinuousMap
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{v} (hereditaryLindelofNum X) ≤
      hereditaryDensityCard (PointwiseQuasicontinuousMap X Y) :=
  hereditaryLindelofNum_lift_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le
    (aleph0_le_hereditaryDensityCard _) le_rfl

/-- $hl(X) \le hd(Q_p(X, Y))$ for
regular $X$ and nontrivial $T_1$ space $Y$ in the same universe. -/
theorem hereditaryLindelofNum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y]
    [T1Space Y] :
    hereditaryLindelofNum X ≤ hereditaryDensityCard (PointwiseQuasicontinuousMap X Y) :=
  hereditaryLindelofNum_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le
    (aleph0_le_hereditaryDensityCard _) le_rfl

/-- If $X$ is regular, $Y$ is nontrivial
$T_1$, and $Q_p(X, Y)$ is hereditarily separable, then $X$ is hereditarily Lindelöf. -/
theorem isHereditarilyLindelof_of_isHereditarilySeparable_pointwiseQuasicontinuousMap
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [Nontrivial Y] [T1Space Y] (h : IsHereditarilySeparable (PointwiseQuasicontinuousMap X Y)) :
    IsHereditarilyLindelof X := by
  have hd_le : hereditaryDensityCard (PointwiseQuasicontinuousMap X Y) ≤ Cardinal.aleph0 := by
    rw [hereditaryDensityCard_eq_max]
    exact max_le le_rfl ((isHereditarilySeparable_iff _).mp h)
  have hhl_lift :=
    hereditaryLindelofNum_lift_le_of_hereditaryDensityCard_pointwiseQuasicontinuousMap_le le_rfl
      hd_le
  rw [← Cardinal.lift_aleph0.{v, u}, Cardinal.lift_le] at hhl_lift
  rw [hereditaryLindelofNum_eq_max] at hhl_lift
  exact (isHereditarilyLindelof_iff X).mpr ((le_max_right _ _).trans hhl_lift)

/-- If $X$ is regular, $Y$ is
nontrivial $T_1$, $\kappa \ge \aleph_0$, and $hl(Q_p(X, Y)) \le \kappa$, then $hd(X) \le \kappa$.
-/
theorem hereditaryDensityCard_lift_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [Nontrivial Y] [T1Space Y] {κ : Cardinal.{max u v}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) ≤ κ) :
    Cardinal.lift.{v} (hereditaryDensityCard X) ≤ κ := by
  classical
  rw [hereditaryDensityCard_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le hκ ?_
  by_contra! hlt
  obtain ⟨κ₀, hκ₀lt, hκ₀eq⟩ := Cardinal.lt_lift_iff.mp hlt
  have hκ₀_inf : Cardinal.aleph0 ≤ κ₀ := by
    rw [← Cardinal.lift_le.{v, u}, Cardinal.lift_aleph0, hκ₀eq]
    exact hκ
  have hnot : ¬ hereditaryDensity X ≤ κ₀ := not_le_of_gt hκ₀lt
  rw [hereditaryDensity_le_iff] at hnot
  push Not at hnot
  obtain ⟨Z, hZ⟩ := hnot
  let ℐ : Type u := {A : Set X // A ⊆ Z ∧ #A ≤ κ₀}
  have hz_exists : ∀ A : ℐ, ∃ z : ↥Z, z.1 ∉ closure A.1 := fun A ↦ by
    have hinj_pre : Function.Injective
        (fun p : ↥(Subtype.val ⁻¹' A.1 : Set ↥Z) ↦ (⟨p.1.1, p.2⟩ : ↥A.1)) := by
      intro p q hpq
      exact Subtype.ext (Subtype.ext (congrArg (fun r : ↥A.1 ↦ r.1) hpq))
    have hcard_pre : #(Subtype.val ⁻¹' A.1 : Set ↥Z) ≤ κ₀ :=
      (Cardinal.mk_le_of_injective hinj_pre).trans A.2.2
    have hnd : ¬ Dense (Subtype.val ⁻¹' A.1 : Set ↥Z) := fun hd ↦
      not_le_of_gt hZ ((topologicalDensity_le_card_of_dense hd).trans hcard_pre)
    rw [dense_iff_closure_eq] at hnd
    obtain ⟨z, hznot⟩ := (Set.ne_univ_iff_exists_notMem _).mp hnd
    refine ⟨z, fun hcl ↦ hznot ?_⟩
    rw [mem_closure_iff]
    intro U hUo hzU
    obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hUo
    have hzO : z.1 ∈ O := by
      have : z ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ hzU
      exact this
    obtain ⟨a, haO, haA⟩ := mem_closure_iff.mp hcl O hOo hzO
    refine ⟨⟨a, A.2.1 haA⟩, ?_, haA⟩
    rw [← hOeq]
    exact haO
  choose zOf hzOf using hz_exists
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  have hq_exists : ∀ A : ℐ, ∃ q : QuasicontinuousMap X Y,
      q (zOf A).1 = y₁ ∧ ∀ w ∈ closure A.1, q w = y₀ := fun A ↦
    exists_quasicontinuousMap_eq_of_isClosed isClosed_closure (hzOf A) y₁ y₀
  choose q hqz hqA using hq_exists
  let f : ℐ → PointwiseQuasicontinuousMap X Y := fun A ↦
    PointwiseQuasicontinuousMap.ofQuasicontinuousMap (q A)
  let W : Set (PointwiseQuasicontinuousMap X Y) := Set.range f
  let V : Set Y := ({y₀} : Set Y)ᶜ
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hy₁V : y₁ ∈ V := hyne.symm
  let U : ℐ → Set ↥W := fun A ↦ Subtype.val ⁻¹' PointwiseQuasicontinuousMap.subbaseSet (zOf A).1 V
  have hUcov : (Set.range U).IsOpenCover := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨A, rfl⟩
      exact (PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo).preimage continuous_subtype_val
    · ext ⟨_, A, rfl⟩
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
      refine ⟨A, ?_⟩
      change q A (zOf A).1 ∈ V
      rw [hqz A]
      exact hy₁V
  have hW_le : lindelofDegree ↥W ≤ κ := by
    refine (lindelofDegree_subtype_le_hereditaryLindelofDegree W).trans ?_
    refine le_trans ?_ h
    rw [hereditaryLindelofNum_eq_max]
    exact le_max_right _ _
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec hUcov
  choose A_of hA_of using fun G : ↥𝒱 ↦ h𝒱sub G.2
  let T : Set ℐ := Set.range A_of
  have hTcard : #T ≤ κ₀ := Cardinal.lift_le.{v}.mp <|
    (card_lift_range_le A_of).trans ((h𝒱card.trans hW_le).trans_eq hκ₀eq.symm)
  let B : Set X := ⋃ A ∈ T, A.1 ∪ {(zOf A).1}
  have hBZ : B ⊆ Z := by
    rintro x ⟨_, ⟨A, rfl⟩, hx⟩
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨hAT, hxA | hxz⟩
    · exact A.2.1 hxA
    · rw [Set.mem_singleton_iff] at hxz
      exact hxz ▸ (zOf A).2
  have hBcard : #B ≤ κ₀ := by
    have hBeq : B = ⋃ A : ↥T, (A.1.1 ∪ {(zOf A.1).1}) := by
      ext x
      simp [B]
    rw [hBeq]
    refine Cardinal.mk_iUnion_le_sum_mk.trans ?_
    have hstep : ∀ A : ↥T, #(A.1.1 ∪ {(zOf A.1).1} : Set X) ≤ κ₀ := fun A ↦ by
      refine (Cardinal.mk_union_le _ _).trans ?_
      have h1 : #({(zOf A.1).1} : Set X) ≤ 1 := by simp
      refine (add_le_add A.1.2.2 h1).trans ?_
      rw [Cardinal.add_eq_left hκ₀_inf (Cardinal.one_le_aleph0.trans hκ₀_inf)]
    calc
      Cardinal.sum (fun A : ↥T ↦ #(A.1.1 ∪ {(zOf A.1).1} : Set X))
          ≤ Cardinal.sum (fun _ : ↥T ↦ κ₀) := Cardinal.sum_le_sum _ _ hstep
      _ = #↥T * κ₀ := Cardinal.sum_const' _ _
      _ ≤ κ₀ * κ₀ := mul_le_mul' hTcard le_rfl
      _ = κ₀ := Cardinal.mul_eq_self hκ₀_inf
  let B_elem : ℐ := ⟨B, hBZ, hBcard⟩
  have hmem : (⟨f B_elem, ⟨B_elem, rfl⟩⟩ : ↥W) ∈ ⋃₀ 𝒱 := h𝒱univ.symm ▸ Set.mem_univ _
  obtain ⟨G, hG𝒱, hmemG⟩ := Set.mem_sUnion.mp hmem
  let A : ℐ := A_of ⟨G, hG𝒱⟩
  have hmemU : (⟨f B_elem, ⟨B_elem, rfl⟩⟩ : ↥W) ∈ U A := (hA_of ⟨G, hG𝒱⟩).symm ▸ hmemG
  have hne_y0 : q B_elem (zOf A).1 ≠ y₀ := hmemU
  have hzB : (zOf A).1 ∈ B :=
    Set.mem_biUnion (⟨⟨G, hG𝒱⟩, rfl⟩ : A ∈ T) (Or.inr rfl)
  exact hne_y0 (hqA B_elem (zOf A).1 (subset_closure hzB))

/-- If $X$ is regular, $Y$ is nontrivial $T_1$, and
$\kappa \ge \aleph_0$, then $hl(Q_p(X, Y)) \le \kappa$ implies $hd(X) \le \kappa$. -/
theorem hereditaryDensityCard_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y]
    [T1Space Y] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) ≤ κ) :
    hereditaryDensityCard X ≤ κ := by
  simpa using
    hereditaryDensityCard_lift_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le hκ h

/-- $hd(X) \le hl(Q_p(X, Y))$ (after cardinal lift) for regular $X$ and nontrivial $T_1$
space $Y$. -/
theorem hereditaryDensityCard_lift_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{v} (hereditaryDensityCard X) ≤
      hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) :=
  hereditaryDensityCard_lift_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le
    (aleph0_le_hereditaryLindelofNum _) le_rfl

/-- $hd(X) \le hl(Q_p(X, Y))$ for
regular $X$ and nontrivial $T_1$ space $Y$ in the same universe. -/
theorem hereditaryDensityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y]
    [T1Space Y] :
    hereditaryDensityCard X ≤ hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) :=
  hereditaryDensityCard_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le
    (aleph0_le_hereditaryLindelofNum _) le_rfl

/-- If $X$ is regular, $Y$ is nontrivial $T_1$,
and $Q_p(X, Y)$ is hereditarily Lindelöf, then $X$ is hereditarily separable. -/
theorem isHereditarilySeparable_of_isHereditarilyLindelof_pointwiseQuasicontinuousMap
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [Nontrivial Y] [T1Space Y] (h : IsHereditarilyLindelof (PointwiseQuasicontinuousMap X Y)) :
    IsHereditarilySeparable X := by
  have hl_le : hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) ≤ Cardinal.aleph0 := by
    rw [hereditaryLindelofNum_eq_max]
    exact max_le le_rfl ((isHereditarilyLindelof_iff _).mp h)
  have hhd_lift :=
    hereditaryDensityCard_lift_le_of_hereditaryLindelofNum_pointwiseQuasicontinuousMap_le le_rfl
      hl_le
  rw [← Cardinal.lift_aleph0.{v, u}, Cardinal.lift_le] at hhd_lift
  rw [hereditaryDensityCard_eq_max] at hhd_lift
  exact (isHereditarilySeparable_iff X).mpr ((le_max_right _ _).trans hhd_lift)

/-- $hl(C_p(X, Y)) \le hl(Q_p(X, Y))$ for arbitrary topological spaces $X$ and $Y$. -/
theorem hereditaryLindelofNum_pointwiseContinuousMap_le (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :
    hereditaryLindelofNum (PointwiseContinuousMap X Y) ≤
      hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) := by
  rw [hereditaryLindelofNum_eq_max, hereditaryLindelofNum_eq_max]
  exact max_le_max le_rfl
    PointwiseQuasicontinuousMap.isEmbedding_ofPointwiseContinuousMap.hereditaryLindelofDegree_le

/-- $hd(C_p(X, Y)) \le hd(Q_p(X, Y))$ for arbitrary topological spaces $X$ and $Y$. -/
theorem hereditaryDensityCard_pointwiseContinuousMap_le (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :
    hereditaryDensityCard (PointwiseContinuousMap X Y) ≤
      hereditaryDensityCard (PointwiseQuasicontinuousMap X Y) := by
  rw [hereditaryDensityCard_eq_max, hereditaryDensityCard_eq_max]
  exact max_le_max le_rfl
    PointwiseQuasicontinuousMap.isEmbedding_ofPointwiseContinuousMap.hereditaryDensity_le

/-! ### Weight equality (\cite[Theorem 4.7]{MR4491569}), Theorem 4.6, and Corollary 4.7 -/

/-- Universe-polymorphic weight equality: for an infinite
Hausdorff space $X$ and a nontrivial $T_0$ second-countable space $Y$,
$w(Q_p(X, Y)) = \mathrm{lift}\,\#X$. -/
theorem weightCard_pointwiseQuasicontinuousMap_lift_eq (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Infinite X] [T2Space X] [Nontrivial Y] [T0Space Y]
    [SecondCountableTopology Y] :
    weightCard (PointwiseQuasicontinuousMap X Y) = Cardinal.lift.{v} #X := by
  classical
  have hXinf : Cardinal.aleph0 ≤ Cardinal.lift.{v} #X :=
    Cardinal.aleph0_le_lift.mpr (Cardinal.infinite_iff.mp ‹Infinite X›)
  refine le_antisymm
    ((weightCard_pointwiseQuasicontinuousMap_le X Y).trans_eq (max_eq_right hXinf)) ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  have hnot_insep : ¬ Inseparable a b := fun hin ↦ hab (Inseparable.eq hin)
  rw [inseparable_iff_forall_isOpen] at hnot_insep
  push Not at hnot_insep
  obtain ⟨V, hVo, hVsep⟩ := hnot_insep
  have hpair : ∃ y₀ y₁ : Y, y₀ ∈ V ∧ y₁ ∉ V := by
    rcases hVsep with ⟨haV, hbV⟩ | ⟨haV, hbV⟩
    · exact ⟨a, b, haV, hbV⟩
    · exact ⟨b, a, hbV, haV⟩
  obtain ⟨y₀, y₁, hy₀V, hy₁V⟩ := hpair
  let c₀ : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.const X y₀
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ :=
    exists_isTopologicalBasis_card_eq_topologicalWeight (PointwiseQuasicontinuousMap X Y)
  let ℬ₀ : Set (Set (PointwiseQuasicontinuousMap X Y)) := {B ∈ ℬ | c₀ ∈ B}
  have hℬ₀_le : #↥ℬ₀ ≤ weightCard (PointwiseQuasicontinuousMap X Y) := by
    rw [weightCard_eq_max, ← hℬcard]
    exact (Cardinal.mk_le_mk_of_subset (fun _ h ↦ h.1 : ℬ₀ ⊆ ℬ)).trans (le_max_right _ _)
  have hl_exists : ∀ B : ↥ℬ₀, ∃ l : List (X × Set Y),
      (∀ p ∈ l, IsOpen p.2 ∧ c₀ p.1 ∈ p.2) ∧
      PointwiseQuasicontinuousMap.cylinder l ⊆ B.1 := fun B ↦
    (PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder c₀).mem_iff.mp
      ((hℬbasis.isOpen B.2.1).mem_nhds B.2.2)
  choose l hl_open hl_sub using hl_exists
  let F : ↥ℬ₀ → Finset X := fun B ↦ ((l B).map Prod.fst).toFinset
  have hcover : ∀ x : X, ∃ B : ↥ℬ₀, x ∈ (F B : Set X) := fun x ↦ by
    have hx_sub : PointwiseQuasicontinuousMap.subbaseSet x V ∈ 𝓝 c₀ :=
      (PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo).mem_nhds hy₀V
    obtain ⟨B, hBℬ, hc₀B, hBV⟩ := hℬbasis.mem_nhds_iff.mp hx_sub
    refine ⟨⟨B, hBℬ, hc₀B⟩, ?_⟩
    by_contra hxF
    let K : Finset X := insert x (F ⟨B, hBℬ, hc₀B⟩)
    obtain ⟨q, hq⟩ := exists_quasicontinuousMap_eq_on_finset K fun z ↦ if z = x then y₁ else y₀
    let f : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.ofQuasicontinuousMap q
    have hf_cyl : f ∈ PointwiseQuasicontinuousMap.cylinder (l ⟨B, hBℬ, hc₀B⟩) := by
      rw [PointwiseQuasicontinuousMap.mem_cylinder]
      intro p hp
      have hpF : p.1 ∈ F ⟨B, hBℬ, hc₀B⟩ :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hne : p.1 ≠ x := fun hpx ↦ hxF (hpx ▸ hpF)
      have hpK : p.1 ∈ K := Finset.mem_insert_of_mem hpF
      change q p.1 ∈ p.2
      rw [hq p.1 hpK, ite_eq_right hne]
      exact (hl_open ⟨B, hBℬ, hc₀B⟩ p hp).2
    have hfx : f x ∈ V := hBV (hl_sub ⟨B, hBℬ, hc₀B⟩ hf_cyl)
    change q x ∈ V at hfx
    rw [hq x (Finset.mem_insert_self x _), ite_eq_left rfl] at hfx
    exact hy₁V hfx
  let π : (Σ B : ↥ℬ₀, ULift.{v} ↥(F B : Set X)) → ULift.{v} X := fun p ↦ ULift.up p.2.down.1
  have hπsurj : Function.Surjective π := fun ⟨x⟩ ↦
    let ⟨B, hxB⟩ := hcover x
    ⟨⟨B, ULift.up ⟨x, hxB⟩⟩, rfl⟩
  have hl_X : Cardinal.lift.{v} #X = #(ULift.{v} X) := by
    simp
  rw [hl_X]
  refine (Cardinal.mk_le_of_surjective hπsurj).trans ?_
  rw [Cardinal.mk_sigma]
  have hsum : Cardinal.sum (fun B : ↥ℬ₀ ↦ #(ULift.{v} ↥(F B : Set X))) ≤
      #↥ℬ₀ * Cardinal.aleph0 := by
    calc
      Cardinal.sum (fun B : ↥ℬ₀ ↦ #(ULift.{v} ↥(F B : Set X)))
          ≤ Cardinal.sum (fun _ : ↥ℬ₀ ↦ (Cardinal.aleph0 : Cardinal.{max u v})) :=
            Cardinal.sum_le_sum _ _ fun _ ↦ Cardinal.mk_le_aleph0
      _ = #↥ℬ₀ * Cardinal.aleph0 := Cardinal.sum_const' _ _
  have hle_max : #↥ℬ₀ * Cardinal.aleph0 ≤ weightCard (PointwiseQuasicontinuousMap X Y) := by
    calc
      #↥ℬ₀ * Cardinal.aleph0
          ≤ weightCard (PointwiseQuasicontinuousMap X Y) * Cardinal.aleph0 :=
            mul_le_mul' hℬ₀_le le_rfl
      _ = weightCard (PointwiseQuasicontinuousMap X Y) :=
        Cardinal.mul_eq_left (aleph0_le_weightCard _) (aleph0_le_weightCard _)
          Cardinal.aleph0_ne_zero
  exact hsum.trans hle_max

/-- Weight equality: for an infinite Hausdorff space $X$ and a
nontrivial $T_0$ second-countable space $Y$ in the same universe, $w(Q_p(X, Y)) = \#X$. -/
theorem weightCard_pointwiseQuasicontinuousMap_eq (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [Infinite X] [T2Space X] [Nontrivial Y] [T0Space Y]
    [SecondCountableTopology Y] :
    weightCard (PointwiseQuasicontinuousMap X Y) = #X := by
  simpa using weightCard_pointwiseQuasicontinuousMap_lift_eq X Y

/-- For an infinite space $X$ and a
second-countable space $Y$, $l(Q_p(X, Y)) \le \mathrm{lift}\,\#X$. -/
theorem lindelofNum_pointwiseQuasicontinuousMap_lift_le (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Infinite X] [SecondCountableTopology Y] :
    lindelofNum (PointwiseQuasicontinuousMap X Y) ≤ Cardinal.lift.{v} #X := by
  have hXinf : Cardinal.aleph0 ≤ Cardinal.lift.{v} #X :=
    Cardinal.aleph0_le_lift.mpr (Cardinal.infinite_iff.mp ‹Infinite X›)
  exact lindelofNum_le_weightCard.trans
    ((weightCard_pointwiseQuasicontinuousMap_le X Y).trans_eq (max_eq_right hXinf))

/-- For an infinite space $X$ and a second-countable
space $Y$ in the same universe, $l(Q_p(X, Y)) \le \#X$. -/
theorem lindelofNum_pointwiseQuasicontinuousMap_le (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [Infinite X] [SecondCountableTopology Y] :
    lindelofNum (PointwiseQuasicontinuousMap X Y) ≤ #X := by
  simpa using lindelofNum_pointwiseQuasicontinuousMap_lift_le X Y

/-- For any countable space $X$ and second-countable space $Y$,
$Q_p(X, Y)$ is a Lindelöf space. -/
theorem lindelofSpace_pointwiseQuasicontinuousMap_of_countable (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Countable X] [SecondCountableTopology Y] :
    LindelofSpace (PointwiseQuasicontinuousMap X Y) := by
  rw [lindelofSpace_iff_lindelofNum_eq_aleph0]
  refine le_antisymm ?_ (aleph0_le_lindelofNum _)
  refine lindelofNum_le_weightCard.trans ((weightCard_pointwiseQuasicontinuousMap_le X Y).trans ?_)
  exact max_le le_rfl (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)

end Papers.arxiv_2610_33506
