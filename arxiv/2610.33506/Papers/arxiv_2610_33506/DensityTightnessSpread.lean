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

public import PaperLib.Topology.Constructions.Sym.Configuration
public import Papers.arxiv_2610_33506.FlooredInvariants

/-!
# Density Tightness, Cellularity, and Spread Bounds for $Q_p(X, Y)$

Formalization of Theorems 4.9, 4.11, 4.14, and 4.17 and Corollary 4.12 from Section 4 of Mandeep
Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of
quasicontinuous functions with the topology of pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.densityTight_pi_fin_lift_le_lindelofNum_pointwiseQuasicontinuousMap`,
  `Papers.arxiv_2610_33506.densityTight_pi_fin_le_lindelofNum_pointwiseQuasicontinuousMap`:
  $dt(X^n) \le l(Q_p(X, Y))$ for regular $T_1$ space $X$, nontrivial Hausdorff $Y$, and all
  $n \in \mathbb{N}$.
- `Papers.arxiv_2610_33506.cellularityCard_lift_le_spreadCard_pointwiseQuasicontinuousMap`,
  `Papers.arxiv_2610_33506.cellularityCard_le_spreadCard_pointwiseQuasicontinuousMap`,

  `cellularityCard_lift_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`,
  `Papers.arxiv_2610_33506.cellularityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`:
  $c(X) \le s(Q_p(X, Y)) \le hl(Q_p(X, Y))$ for any space $X$ and nontrivial $T_1$ space $Y$.
- `Papers.arxiv_2610_33506.spreadCard_pi_fin_lift_le`,
  `Papers.arxiv_2610_33506.spreadCard_pi_fin_le`:
  $s(X^n) \le s(Q_p(X, Y)^n)$ for regular $X$, nontrivial $T_1$ space $Y$, and all
  $n \in \mathbb{N}$.
- `Papers.arxiv_2610_33506.spreadCard_orderedConfigSet_lift_le`,
  `Papers.arxiv_2610_33506.spreadCard_orderedConfigSet_le`:
  $s(\Omega_n(X)) \le s(Q_p(X, Y))$ for regular $T_1$ space $X$, infinite $T_1$ space $Y$, and
  all $n \in \mathbb{N}$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex` (Section 4,
  ):
  -  (lines 417–437):
    `densityTight_pi_fin_lift_le_lindelofNum_pointwiseQuasicontinuousMap`,
    `densityTight_pi_fin_le_lindelofNum_pointwiseQuasicontinuousMap`.
  -  (lines 451–467):
    `cellularityCard_lift_le_spreadCard_pointwiseQuasicontinuousMap`,
    `cellularityCard_le_spreadCard_pointwiseQuasicontinuousMap`.
  -  (lines 470–476):
    `cellularityCard_lift_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`,
    `cellularityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap`.
  -  (lines 487–499):
    `spreadCard_pi_fin_lift_le`, `spreadCard_pi_fin_le`.
  -  (lines 511–528):
    `spreadCard_orderedConfigSet_lift_le`, `spreadCard_orderedConfigSet_le`.

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function PaperLib PaperLib.TopologicalSpace Set TopologicalSpace Topology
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

private lemma card_lift_le_card_range_of_injective {A : Type u} {B : Type (max u v)} (f : A → B)
    (hf : Function.Injective f) : Cardinal.lift.{v} #A ≤ #(Set.range f) := by
  have hl : Cardinal.lift.{v} #A = #(ULift.{v} A) := by
    simp
  rw [hl]
  exact Cardinal.mk_le_of_injective
    (f := fun a : ULift.{v} A ↦ (⟨f a.down, a.down, rfl⟩ : ↥(Set.range f)))
    fun _ _ h ↦ congrArg ULift.up (hf (congrArg Subtype.val h))

private lemma exists_pi_open_nhds_subset {X : Type*} [TopologicalSpace X] {n : ℕ}
    {x : Fin n → X} {O : Set (Fin n → X)} (hOo : IsOpen O) (hxO : x ∈ O) :
    ∃ U : Fin n → Set X, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ Set.pi Set.univ U ⊆ O := by
  classical
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hOo x hxO
  refine ⟨fun i ↦ if i ∈ I then V i else Set.univ, fun i ↦ ?_, fun z hz ↦ hsub fun i hi ↦ ?_⟩
  · dsimp only
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi]
      exact hV i hi
    · rw [ite_eq_right hi]
      exact ⟨isOpen_univ, Set.mem_univ _⟩
  · have hzi := hz i (Set.mem_univ i)
    dsimp only at hzi
    rwa [ite_eq_left (Finset.mem_coe.mp hi)] at hzi

/-! ### Theorem 4.9: Density tightness of finite powers $X^n$ -/

/-- If $X$ is regular $T_1$ and
$Y$ is nontrivial Hausdorff, then $dt(X^n) \le l(Q_p(X, Y))$ (after cardinal lift) for every
$n \in \mathbb{N}$. -/
theorem densityTight_pi_fin_lift_le_lindelofNum_pointwiseQuasicontinuousMap
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [T1Space X] [Nontrivial Y] [T2Space Y] (n : ℕ) :
    Cardinal.lift.{v} (densityTight (Fin n → X)) ≤
      lindelofNum (PointwiseQuasicontinuousMap X Y) := by
  classical
  have : T2Space X := inferInstance
  have : T1Space Y := inferInstance
  rw [densityTight_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le (aleph0_le_lindelofNum _) ?_
  by_contra! hlt
  obtain ⟨κ₀, hκ₀lt, hκ₀eq⟩ := Cardinal.lt_lift_iff.mp hlt
  have hnot : ¬ densityTightness (Fin n → X) ≤ κ₀ := not_le_of_gt hκ₀lt
  rw [densityTightness_le_iff] at hnot
  push Not at hnot
  obtain ⟨D, hDdense, hDno⟩ := hnot
  rw [isKappaDense_iff_forall] at hDno
  push Not at hDno
  obtain ⟨x, hxno⟩ := hDno
  obtain ⟨W, hWo, hWdisj⟩ := (Finset.univ.image x).finite_toSet.t2_separation
  let U : Fin n → Set X := fun i ↦ W (x i)
  let Uprod : Set (Fin n → X) := Set.pi Set.univ U
  have hUprod_o : IsOpen Uprod :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ (hWo (x i)).2
  have hxUprod : x ∈ Uprod := fun i _ ↦ (hWo (x i)).1
  let D' : Set (Fin n → X) := D ∩ Uprod
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  obtain ⟨O₀, O₁, hO₀o, hO₁o, hy₀O₀, hy₁O₁, hOdisj⟩ := t2_separation hyne
  let 𝒜 : Set (PointwiseQuasicontinuousMap X Y) := {f | ∀ i : Fin n, f (x i) = y₀}
  have h𝒜_closed : IsClosed 𝒜 := by
    have h𝒜_eq : 𝒜 = ⋂ i : Fin n,
        ((fun f : PointwiseQuasicontinuousMap X Y ↦ f (x i)) ⁻¹' {y₀}) := by
      ext f
      simp [𝒜]
    rw [h𝒜_eq]
    exact isClosed_iInter fun i ↦
      isClosed_singleton.preimage (PointwiseQuasicontinuousMap.continuous_eval_const (x i))
  let 𝒱 : (Fin n → X) → Set ↥𝒜 := fun z ↦ Subtype.val ⁻¹'
    ⋂ i : Fin n, PointwiseQuasicontinuousMap.subbaseSet (z i) ({y₁}ᶜ)
  have h𝒱_open : ∀ z : Fin n → X, IsOpen (𝒱 z) := fun z ↦
    (isOpen_iInter_of_finite fun i ↦
      PointwiseQuasicontinuousMap.isOpen_subbaseSet isClosed_singleton.isOpen_compl).preimage
      continuous_subtype_val
  let 𝒰 : Set (Set ↥𝒜) := Set.range fun z : ↥D' ↦ 𝒱 z.1
  have h𝒰cov : 𝒰.IsOpenCover := by
    refine ⟨by rintro _ ⟨z, rfl⟩; exact h𝒱_open z.1, ?_⟩
    ext ⟨f, hf𝒜⟩
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    have hG : ∀ i : Fin n, ∃ G : Set X,
        IsOpen G ∧ G.Nonempty ∧ G ⊆ U i ∧ G ⊆ f ⁻¹' O₀ := fun i ↦ by
      have hfqi := f.isQuasicontinuous (x i)
      rw [isQuasicontinuousAt_iff] at hfqi
      exact hfqi (U i) (hWo (x i)).2 (hWo (x i)).1 O₀ hO₀o (by rw [hf𝒜 i]; exact hy₀O₀)
    choose G hGo hGne hGU hGO using hG
    let Gprod : Set (Fin n → X) := Set.pi Set.univ G
    have hGprod_o : IsOpen Gprod := isOpen_set_pi Set.finite_univ fun i _ ↦ hGo i
    have hGprod_ne : Gprod.Nonempty := by
      choose g hg using hGne
      exact ⟨g, fun i _ ↦ hg i⟩
    obtain ⟨z, hzG, hzD⟩ := hDdense.inter_open_nonempty Gprod hGprod_o hGprod_ne
    have hzD' : z ∈ D' := ⟨hzD, fun i hi ↦ hGU i (hzG i hi)⟩
    refine ⟨𝒱 z, ⟨⟨z, hzD'⟩, rfl⟩, ?_⟩
    change ⟨f, hf𝒜⟩ ∈ 𝒱 z
    simp only [𝒱, Set.mem_preimage, Set.mem_iInter, PointwiseQuasicontinuousMap.mem_subbaseSet,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    intro i hfz
    have hmemO₀ : f (z i) ∈ O₀ := hGO i (hzG i (Set.mem_univ i))
    exact Set.disjoint_left.mp hOdisj hmemO₀ (hfz ▸ hy₁O₁)
  have h𝒜_le : lindelofDegree ↥𝒜 ≤ lindelofNum (PointwiseQuasicontinuousMap X Y) := by
    refine (lindelofDegree_isClosed_le h𝒜_closed).trans ?_
    rw [lindelofNum_eq_max]
    exact le_max_right _ _
  obtain ⟨𝒢, h𝒢sub, h𝒢card, h𝒢univ⟩ := lindelofDegree_spec h𝒰cov
  choose z_of hz_of using fun G : ↥𝒢 ↦ h𝒢sub G.2
  let B : Set (Fin n → X) := Set.range fun G : ↥𝒢 ↦ (z_of G).1
  have hBD : B ⊆ D := by
    rintro _ ⟨G, rfl⟩
    exact (z_of G).2.1
  have hBcard : #B ≤ κ₀ := Cardinal.lift_le.{v}.mp <|
    (card_lift_range_le fun G : ↥𝒢 ↦ (z_of G).1).trans
      ((h𝒢card.trans h𝒜_le).trans_eq hκ₀eq.symm)
  have hxcl : x ∉ closure B := hxno B hBD hBcard
  obtain ⟨V', hV', hV'sub⟩ := exists_pi_open_nhds_subset isClosed_closure.isOpen_compl hxcl
  let M : X → Set X := fun a ↦ W a ∩ ⋂ j : Fin n, if x j = a then V' j else Set.univ
  have hMo : ∀ a : X, IsOpen (M a) := fun a ↦
    (hWo a).2.inter <| isOpen_iInter_of_finite fun j ↦ by
      by_cases hxj : x j = a
      · rw [ite_eq_left hxj]
        exact (hV' j).1
      · rw [ite_eq_right hxj]
        exact isOpen_univ
  let U' : Fin n → Set X := fun i ↦ M (x i)
  have hxU' : ∀ i : Fin n, x i ∈ U' i := fun i ↦ by
    refine ⟨(hWo (x i)).1, Set.mem_iInter.mpr fun j ↦ ?_⟩
    by_cases hxj : x j = x i
    · rw [ite_eq_left hxj, ← hxj]
      exact (hV' j).2
    · rw [ite_eq_right hxj]
      exact Set.mem_univ _
  have hU'subV' : ∀ i : Fin n, U' i ⊆ V' i := fun i z hz ↦ by
    have hmem := Set.mem_iInter.mp hz.2 i
    rwa [ite_eq_left rfl] at hmem
  let K : Set X := Set.range x
  let F : Set X := (⋃ i : Fin n, U' i)ᶜ
  have hdisjKF : Disjoint K F := Set.disjoint_left.mpr fun _ ⟨i, hi⟩ hF ↦
    hF (Set.mem_iUnion.mpr ⟨i, hi ▸ hxU' i⟩)
  obtain ⟨h₀, hh₀K, hh₀F⟩ := exists_quasicontinuousMap_eq_of_isCompact_isClosed
    (Set.finite_range x).isCompact (isOpen_iUnion fun i ↦ hMo (x i)).isClosed_compl hdisjKF y₀ y₁
  let h : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.ofQuasicontinuousMap h₀
  have hh𝒜 : h ∈ 𝒜 := fun i ↦ hh₀K (x i) ⟨i, rfl⟩
  have hmem : (⟨h, hh𝒜⟩ : ↥𝒜) ∈ ⋃₀ 𝒢 := h𝒢univ.symm ▸ Set.mem_univ _
  obtain ⟨G, hG𝒢, hmemG⟩ := Set.mem_sUnion.mp hmem
  let z' : Fin n → X := (z_of ⟨G, hG𝒢⟩).1
  have hz'B : z' ∈ B := ⟨⟨G, hG𝒢⟩, rfl⟩
  have hz'U : z' ∈ Uprod := (z_of ⟨G, hG𝒢⟩).2.2
  have hGeq : 𝒱 z' = G := hz_of ⟨G, hG𝒢⟩
  have hmem𝒱 : (⟨h, hh𝒜⟩ : ↥𝒜) ∈ 𝒱 z' := hGeq.symm ▸ hmemG
  have hz'U' : ∀ i : Fin n, z' i ∈ U' i := fun i ↦ by
    have hne_y1 : h (z' i) ≠ y₁ := by
      have hsub := Set.mem_iInter.mp hmem𝒱 i
      exact hsub
    have hz'notF : z' i ∉ F := fun hmemF ↦ hne_y1 (hh₀F (z' i) hmemF)
    rw [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hz'notF
    obtain ⟨j, hj⟩ := hz'notF
    have hxe : x i = x j := by
      by_contra hxne
      have hdisj := hWdisj (Finset.mem_image_of_mem x (Finset.mem_univ i))
        (Finset.mem_image_of_mem x (Finset.mem_univ j)) hxne
      exact Set.disjoint_left.mp hdisj (hz'U i (Set.mem_univ i)) hj.1
    change z' i ∈ M (x i)
    rw [hxe]
    exact hj
  have hz'V' : z' ∈ Set.pi Set.univ V' := fun i _ ↦ hU'subV' i (hz'U' i)
  exact hV'sub hz'V' (subset_closure hz'B)

/-- If $X$ is regular $T_1$ and $Y$ is nontrivial
Hausdorff, then $dt(X^n) \le l(Q_p(X, Y))$ for every $n \in \mathbb{N}$. -/
theorem densityTight_pi_fin_le_lindelofNum_pointwiseQuasicontinuousMap (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T1Space X] [Nontrivial Y]
    [T2Space Y] (n : ℕ) :
    densityTight (Fin n → X) ≤ lindelofNum (PointwiseQuasicontinuousMap X Y) := by
  simpa using densityTight_pi_fin_lift_le_lindelofNum_pointwiseQuasicontinuousMap X Y n

/-! ### Theorems 4.11, 4.14, 4.17 and Corollary 4.12: Cellularity and spread bounds -/

/-- $c(X) \le s(Q_p(X, Y))$
(after cardinal lift) for any topological space $X$ and any nontrivial $T_1$ space $Y$. -/
theorem cellularityCard_lift_le_spreadCard_pointwiseQuasicontinuousMap (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{v} (cellularityCard X) ≤ spreadCard (PointwiseQuasicontinuousMap X Y) := by
  classical
  rw [cellularityCard_eq_max, spreadCard_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt ?_
  rw [cellularity_def X]
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro _ ⟨𝒰, h𝒰, rfl⟩
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  let V : Set Y := ({y₁} : Set Y)ᶜ
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hy₀V : y₀ ∈ V := hyne
  choose x_of hx_of using fun U : ↥𝒰 ↦ h𝒰.nonempty U.2
  let f : ↥𝒰 → PointwiseQuasicontinuousMap X Y := fun U ↦
    PointwiseQuasicontinuousMap.ofQuasicontinuousMap
      ⟨fun x ↦ if x ∈ closure U.1 then y₀ else y₁,
        isQuasicontinuous_ite_mem_closure_of_isOpen (h𝒰.isOpen U.2) y₀ y₁⟩
  have hdisj_cl : ∀ {U W : ↥𝒰}, U ≠ W → x_of U ∉ closure W.1 := fun {U W} hne hmem ↦ by
    have hdisj : Disjoint U.1 W.1 := h𝒰.pairwiseDisjoint U.2 W.2 (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨y, hyU, hyW⟩ := mem_closure_iff.mp hmem U.1 (h𝒰.isOpen U.2) (hx_of U)
    exact Set.disjoint_left.mp hdisj hyU hyW
  have hfinj : Function.Injective f := fun U W hUW ↦ by
    by_contra hne
    have hnot : x_of U ∉ closure W.1 := hdisj_cl hne
    have h1 : f U (x_of U) = y₀ := ite_eq_left (subset_closure (hx_of U))
    have h2 : f W (x_of U) = y₁ := ite_eq_right hnot
    have heq := DFunLike.congr_fun hUW (x_of U)
    rw [h1, h2] at heq
    exact hyne heq
  have hdisc : DiscreteTopology ↥(Set.range f) := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨_, U, rfl⟩
    refine ⟨PointwiseQuasicontinuousMap.subbaseSet (x_of U) V,
      PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo, ?_, ?_⟩
    · change f U (x_of U) ∈ V
      have h1 : f U (x_of U) = y₀ := ite_eq_left (subset_closure (hx_of U))
      rw [h1]
      exact hy₀V
    · rintro _ ⟨hfW, W, rfl⟩
      by_cases hUW : U = W
      · subst hUW; rfl
      · have hnot : x_of U ∉ closure W.1 := hdisj_cl hUW
        have h2 : f W (x_of U) = y₁ := ite_eq_right hnot
        change f W (x_of U) ∈ V at hfW
        rw [h2] at hfW
        exact False.elim (hfW rfl)
  refine Cardinal.lift_le.{v}.mp ?_
  calc
    Cardinal.lift.{v} #𝒰 = Cardinal.lift.{v} #↥𝒰 := rfl
    _ ≤ #(Set.range f) := card_lift_le_card_range_of_injective f hfinj
    _ ≤ topologicalSpread (PointwiseQuasicontinuousMap X Y) :=
      card_le_topologicalSpread_of_discreteTopology hdisc
    _ = Cardinal.lift.{v} κ := hκeq.symm

/-- $c(X) \le s(Q_p(X, Y))$ for any topological space
$X$ and any nontrivial $T_1$ space $Y$. -/
theorem cellularityCard_le_spreadCard_pointwiseQuasicontinuousMap (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    cellularityCard X ≤ spreadCard (PointwiseQuasicontinuousMap X Y) := by
  simpa using cellularityCard_lift_le_spreadCard_pointwiseQuasicontinuousMap X Y

/-- $c(X) \le hl(Q_p(X, Y))$ (after cardinal lift) for any topological space $X$ and any nontrivial
$T_1$ space $Y$. -/
theorem cellularityCard_lift_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial Y]
    [T1Space Y] :
    Cardinal.lift.{v} (cellularityCard X) ≤
      hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) :=
  (cellularityCard_lift_le_spreadCard_pointwiseQuasicontinuousMap X Y).trans
    spreadCard_le_hereditaryLindelofNum

/-- $c(X) \le hl(Q_p(X, Y))$ for any topological
space $X$ and any nontrivial $T_1$ space $Y$. -/
theorem cellularityCard_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    cellularityCard X ≤ hereditaryLindelofNum (PointwiseQuasicontinuousMap X Y) :=
  (cellularityCard_le_spreadCard_pointwiseQuasicontinuousMap X Y).trans
    spreadCard_le_hereditaryLindelofNum

/-- If $X$ is regular and $Y$
is nontrivial $T_1$, then $s(X^n) \le s(Q_p(X, Y)^n)$ (after cardinal lift) for every
$n \in \mathbb{N}$. -/
theorem spreadCard_pi_fin_lift_le (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y] [T1Space Y] (n : ℕ) :
    Cardinal.lift.{v} (spreadCard (Fin n → X)) ≤
      spreadCard (Fin n → PointwiseQuasicontinuousMap X Y) := by
  classical
  rw [spreadCard_eq_max, spreadCard_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (topologicalSpread_le_iff.mpr fun D hD ↦ ?_)
  have hO_exists : ∀ d : ↥D, ∃ O : Set (Fin n → X), IsOpen O ∧ d.1 ∈ O ∧ O ∩ D ⊆ {d.1} :=
    discreteTopology_subtype_iff_exists_isOpen.mp hD
  choose O hOo hdO hOD using hO_exists
  choose U hU hUsub using fun d : ↥D ↦ exists_pi_open_nhds_subset (hOo d) (hdO d)
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  let V : Set Y := ({y₁} : Set Y)ᶜ
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hy₀V : y₀ ∈ V := hyne
  have hq_exists : ∀ (d : ↥D) (i : Fin n), ∃ q : QuasicontinuousMap X Y,
      q (d.1 i) = y₀ ∧ ∀ z ∈ (U d i)ᶜ, q z = y₁ := fun d i ↦ by
    refine exists_quasicontinuousMap_eq_of_isClosed (hU d i).1.isClosed_compl ?_ y₀ y₁
    rw [Set.mem_compl_iff, not_not]
    exact (hU d i).2
  choose q hqd hqU using hq_exists
  let f : ↥D → (Fin n → PointwiseQuasicontinuousMap X Y) := fun d i ↦
    PointwiseQuasicontinuousMap.ofQuasicontinuousMap (q d i)
  have hsep : ∀ {d d' : ↥D}, d ≠ d' → ∃ i : Fin n, f d' i (d.1 i) = y₁ := fun {d d'} hne ↦ by
    have hnot_mem : d.1 ∉ Set.pi Set.univ (U d') := fun hmem ↦
      hne (Subtype.ext (Set.mem_singleton_iff.mp (hOD d' ⟨hUsub d' hmem, d.2⟩)))
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hnot_mem
    obtain ⟨i, hi⟩ := hnot_mem
    exact ⟨i, hqU d' i (d.1 i) hi⟩
  have hfinj : Function.Injective f := fun d d' hdd' ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := hsep hne
    have heq := DFunLike.congr_fun (congrFun hdd' i) (d.1 i)
    have h0 : f d i (d.1 i) = y₀ := hqd d i
    rw [h0, hi] at heq
    exact hyne heq
  have hdisc : DiscreteTopology ↥(Set.range f) := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨_, d, rfl⟩
    let W : Set (Fin n → PointwiseQuasicontinuousMap X Y) :=
      Set.pi Set.univ fun i ↦ PointwiseQuasicontinuousMap.subbaseSet (d.1 i) V
    refine ⟨W, isOpen_set_pi Set.finite_univ fun i _ ↦
        PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo, ?_, ?_⟩
    · intro i _
      change f d i (d.1 i) ∈ V
      rw [show f d i (d.1 i) = y₀ from hqd d i]
      exact hy₀V
    · rintro _ ⟨hfW, d', rfl⟩
      by_cases hdd' : d = d'
      · subst hdd'; rfl
      · obtain ⟨i, hi⟩ := hsep hdd'
        have hmem := hfW i (Set.mem_univ i)
        change f d' i (d.1 i) ∈ V at hmem
        rw [hi] at hmem
        exact False.elim (hmem rfl)
  refine Cardinal.lift_le.{v}.mp ?_
  calc
    Cardinal.lift.{v} #D = Cardinal.lift.{v} #↥D := rfl
    _ ≤ #(Set.range f) := card_lift_le_card_range_of_injective f hfinj
    _ ≤ topologicalSpread (Fin n → PointwiseQuasicontinuousMap X Y) :=
      card_le_topologicalSpread_of_discreteTopology hdisc
    _ = Cardinal.lift.{v} κ := hκeq.symm

/-- If $X$ is regular and $Y$ is nontrivial $T_1$,
then $s(X^n) \le s(Q_p(X, Y)^n)$ for every $n \in \mathbb{N}$. -/
theorem spreadCard_pi_fin_le (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y] (n : ℕ) :
    spreadCard (Fin n → X) ≤ spreadCard (Fin n → PointwiseQuasicontinuousMap X Y) := by
  simpa using spreadCard_pi_fin_lift_le X Y n

/-- If $X$ is regular $T_1$
and $Y$ is infinite $T_1$, then $s(\Omega_n(X)) \le s(Q_p(X, Y))$ (after cardinal lift) for every
$n \in \mathbb{N}$, where $\Omega_n(X) = \mathrm{Sym.orderedConfigSet}\ X\ n$. -/
theorem spreadCard_orderedConfigSet_lift_le (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace X] [T1Space X] [Infinite Y] [T1Space Y] (n : ℕ) :
    Cardinal.lift.{v} (spreadCard ↥(Sym.orderedConfigSet X n)) ≤
      spreadCard (PointwiseQuasicontinuousMap X Y) := by
  classical
  have : T2Space X := inferInstance
  rw [spreadCard_eq_max, spreadCard_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (topologicalSpread_le_iff.mpr fun D hD ↦ ?_)
  have hO_exists : ∀ d : ↥D, ∃ O : Set ↥(Sym.orderedConfigSet X n),
      IsOpen O ∧ d.1 ∈ O ∧ O ∩ D ⊆ {d.1} :=
    discreteTopology_subtype_iff_exists_isOpen.mp hD
  choose O hOo hdO hOD using hO_exists
  choose O' hO'o hO'eq using fun d : ↥D ↦ isOpen_induced_iff.mp (hOo d)
  have hdO' : ∀ d : ↥D, d.1.1 ∈ O' d := fun d ↦ by
    have : d.1 ∈ Subtype.val ⁻¹' O' d := (hO'eq d).symm ▸ hdO d
    exact this
  choose B hB hBsub using fun d : ↥D ↦ exists_pi_open_nhds_subset (hO'o d) (hdO' d)
  have hdisj_D : ∀ {d d' : ↥D}, d ≠ d' → d.1.1 ∉ Set.pi Set.univ (B d') := fun {d d'} hne hmem ↦
    hne (Subtype.ext (Set.mem_singleton_iff.mp
      (hOD d' ⟨(hO'eq d').symm ▸ hBsub d' hmem, d.2⟩)))
  let y : Fin (n + 1) → Y := fun k ↦ Infinite.natEmbedding Y k.1
  have hy_inj : Function.Injective y :=
    (Infinite.natEmbedding Y).injective.comp Fin.val_injective
  have hU_exists : ∀ d : ↥D, ∃ U : Fin n → Set X,
      (∀ i, IsOpen (U i) ∧ d.1.1 i ∈ U i ∧ closure (U i) ⊆ B d i) ∧
      Pairwise fun i j ↦ Disjoint (closure (U i)) (closure (U j)) := fun d ↦ by
    obtain ⟨W, hWo, hWdisj⟩ := (Finset.univ.image d.1.1).finite_toSet.t2_separation
    have hd_inj : Function.Injective d.1.1 := Sym.mem_orderedConfigSet.mp d.1.2
    have hU_i : ∀ i : Fin n, ∃ U : Set X,
        IsOpen U ∧ d.1.1 i ∈ U ∧ closure U ⊆ B d i ∩ W (d.1.1 i) := fun i ↦ by
      have hnhds : B d i ∩ W (d.1.1 i) ∈ 𝓝ˢ ({d.1.1 i} : Set X) :=
        ((hB d i).1.inter (hWo (d.1.1 i)).2).mem_nhdsSet.mpr
          (Set.singleton_subset_iff.mpr ⟨(hB d i).2, (hWo (d.1.1 i)).1⟩)
      obtain ⟨U, hUo, hdU, hclU⟩ := isCompact_singleton.exists_isOpen_closure_subset hnhds
      exact ⟨U, hUo, hdU rfl, hclU⟩
    choose U hUo hdU hUcl using hU_i
    refine ⟨U, fun i ↦ ⟨hUo i, hdU i, (hUcl i).trans Set.inter_subset_left⟩, fun i j hij ↦ ?_⟩
    have hdisjW := hWdisj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hd_inj.ne hij)
    exact hdisjW.mono ((hUcl i).trans Set.inter_subset_right)
      ((hUcl j).trans Set.inter_subset_right)
  choose U hU hUdisj using hU_exists
  let g_fn : ↥D → X → Y := fun d x ↦
    if h : ∃ i : Fin n, x ∈ closure (U d i) then y h.choose.succ else y 0
  have hg_q : ∀ d : ↥D, IsQuasicontinuous (g_fn d) := fun d ↦ by
    refine isQuasicontinuous_of_forall_mem_closure_open_const fun x ↦ ?_
    by_cases hx : ∃ i : Fin n, x ∈ closure (U d i)
    · refine ⟨U d hx.choose, (hU d hx.choose).1, hx.choose_spec, fun z hz ↦ ?_⟩
      have hz_ex : ∃ j : Fin n, z ∈ closure (U d j) := ⟨hx.choose, subset_closure hz⟩
      have hch : hz_ex.choose = hx.choose := by
        by_contra hne
        exact Set.disjoint_left.mp (hUdisj d hne) hz_ex.choose_spec (subset_closure hz)
      simp only [g_fn, dite_eq_left hx, dite_eq_left hz_ex, hch]
    · refine ⟨(⋃ i : Fin n, closure (U d i))ᶜ,
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).isOpen_compl, subset_closure ?_,
        fun z hz ↦ ?_⟩
      · simpa only [Set.mem_compl_iff, Set.mem_iUnion] using hx
      · have hz_not : ¬ ∃ i : Fin n, z ∈ closure (U d i) := by
          simpa only [Set.mem_compl_iff, Set.mem_iUnion] using hz
        simp only [g_fn, dite_eq_right hx, dite_eq_right hz_not]
  let g : ↥D → PointwiseQuasicontinuousMap X Y := fun d ↦
    PointwiseQuasicontinuousMap.ofQuasicontinuousMap ⟨g_fn d, hg_q d⟩
  have hg_diag : ∀ (d : ↥D) (i : Fin n), g d (d.1.1 i) = y i.succ := fun d i ↦ by
    have hex : ∃ j : Fin n, d.1.1 i ∈ closure (U d j) := ⟨i, subset_closure (hU d i).2.1⟩
    have hch : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hUdisj d hne) hex.choose_spec (subset_closure (hU d i).2.1)
    change g_fn d (d.1.1 i) = y i.succ
    simp only [g_fn, dite_eq_left hex, hch]
  let G : Fin (n + 1) → Set Y := fun k ↦ (y '' {j : Fin (n + 1) | j ≠ k})ᶜ
  have hGo : ∀ k : Fin (n + 1), IsOpen (G k) := fun k ↦
    ((Set.toFinite _).image y).isClosed.isOpen_compl
  have hy_mem_G : ∀ k m : Fin (n + 1), y m ∈ G k ↔ m = k := fun k m ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun h ↦ by_contra fun hne ↦ h m hne rfl,
      fun h j hjk hyjm ↦ hjk (hy_inj (by rw [h] at hyjm; exact hyjm))⟩
  have hsep : ∀ {d d' : ↥D}, d ≠ d' →
      g d' ∉ PointwiseQuasicontinuousMap.tupleCylinder d.1.1 (fun i ↦ G i.succ) :=
    fun {d d'} hne hmem ↦ by
      have hnot_pi : d.1.1 ∉ Set.pi Set.univ (B d') := hdisj_D hne
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hnot_pi
      obtain ⟨i, hiB⟩ := hnot_pi
      have hicl : d.1.1 i ∉ closure (U d' i) := fun hcl ↦ hiB ((hU d' i).2.2 hcl)
      have hmem_i : g d' (d.1.1 i) ∈ G i.succ := hmem i
      by_cases hex : ∃ j : Fin n, d.1.1 i ∈ closure (U d' j)
      · have hne_j : hex.choose ≠ i := fun heq ↦
          hicl (Eq.mp (congrArg (fun j ↦ d.1.1 i ∈ closure (U d' j)) heq) hex.choose_spec)
        have hval : g d' (d.1.1 i) = y hex.choose.succ := by
          change g_fn d' (d.1.1 i) = y hex.choose.succ
          simp only [g_fn, dite_eq_left hex]
        rw [hval, hy_mem_G] at hmem_i
        exact hne_j (Fin.succ_inj.mp hmem_i)
      · have hval : g d' (d.1.1 i) = y 0 := by
          change g_fn d' (d.1.1 i) = y 0
          simp only [g_fn, dite_eq_right hex]
        rw [hval, hy_mem_G] at hmem_i
        exact Fin.succ_ne_zero i hmem_i.symm
  have hginj : Function.Injective g := fun d d' hdd' ↦ by
    by_contra hne
    have hmem : g d ∈ PointwiseQuasicontinuousMap.tupleCylinder d.1.1 (fun i ↦ G i.succ) :=
      fun i ↦ by rw [hg_diag d i, hy_mem_G]
    exact hsep hne (hdd' ▸ hmem)
  have hdisc : DiscreteTopology ↥(Set.range g) := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨_, d, rfl⟩
    refine ⟨PointwiseQuasicontinuousMap.tupleCylinder d.1.1 (fun i ↦ G i.succ),
      PointwiseQuasicontinuousMap.isOpen_tupleCylinder fun i ↦ hGo i.succ, ?_, ?_⟩
    · intro i
      rw [hg_diag d i, hy_mem_G]
    · rintro _ ⟨hmem, d', rfl⟩
      by_cases hdd' : d = d'
      · subst hdd'; rfl
      · exact False.elim (hsep hdd' hmem)
  refine Cardinal.lift_le.{v}.mp ?_
  calc
    Cardinal.lift.{v} #D = Cardinal.lift.{v} #↥D := rfl
    _ ≤ #(Set.range g) := card_lift_le_card_range_of_injective g hginj
    _ ≤ topologicalSpread (PointwiseQuasicontinuousMap X Y) :=
      card_le_topologicalSpread_of_discreteTopology hdisc
    _ = Cardinal.lift.{v} κ := hκeq.symm

/-- If $X$ is regular $T_1$ and $Y$ is infinite
$T_1$, then $s(\Omega_n(X)) \le s(Q_p(X, Y))$ for every $n \in \mathbb{N}$, where
$\Omega_n(X) = \mathrm{Sym.orderedConfigSet}\ X\ n$. -/
theorem spreadCard_orderedConfigSet_le (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [T1Space X] [Infinite Y] [T1Space Y] (n : ℕ) :
    spreadCard ↥(Sym.orderedConfigSet X n) ≤ spreadCard (PointwiseQuasicontinuousMap X Y) := by
  simpa using spreadCard_orderedConfigSet_lift_le X Y n

end Papers.arxiv_2610_33506
