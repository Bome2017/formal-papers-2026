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
# Tightness of $Q_p(X, Y)$ and Lindelöf Numbers of Finite Powers $X^n$

Formalization of Theorem 3.11, Corollary 3.12, and Remark 1 of Section 3 of Mandeep Kumar and
Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of quasicontinuous
functions with the topology of pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le_lift`,
  `Papers.arxiv_2610_33506.lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le`,
  `Papers.arxiv_2610_33506.lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap_lift`,
  `Papers.arxiv_2610_33506.lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap`: Pytkeev-type
  bound $l(X^n) \le t(Q_p(X, Y))$ for every $n \in \mathbb{N}$ when $X$ is regular and $Y$ is
  nontrivial $T_1$.
- `Papers.arxiv_2610_33506.lindelofSpace_of_tight_pointwiseQuasicontinuousMap_eq_aleph0`,
  `Papers.arxiv_2610_33506.lindelofSpace_of_isCountablyTight_pointwiseQuasicontinuousMap`:
  countable tightness of $Q_p(X, Y)$ implies $X$ is Lindelöf.
- `Papers.arxiv_2610_33506.tight_pointwiseContinuousMap_le`,
  `Papers.arxiv_2610_33506.t35Space_of_tight_pointwiseQuasicontinuousMap_real_eq_aleph0`,
  `Papers.arxiv_2610_33506.t35Space_of_isCountablyTight_pointwiseQuasicontinuousMap_real`:
  $t(C_p(X, Y)) \le t(Q_p(X, Y))$, and regular $T_1$ spaces with countable tightness of
  $Q_p(X, \mathbb{R})$ are Lindelöf and Tychonoff ($T_{3.5}$)
  (Remark 1, ).

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex` (Section 3,
  ):
  -  (lines 295–309):
    `lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le_lift`,
    `lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le`,
    `lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap_lift`,
    `lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap`.
  -  (lines 311–313):
    `lindelofSpace_of_tight_pointwiseQuasicontinuousMap_eq_aleph0`,
    `lindelofSpace_of_isCountablyTight_pointwiseQuasicontinuousMap`.
  - Remark 1 (, lines 320–322):
    `tight_pointwiseContinuousMap_le`,
    `t35Space_of_tight_pointwiseQuasicontinuousMap_real_eq_aleph0`,
    `t35Space_of_isCountablyTight_pointwiseQuasicontinuousMap_real`.

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function Set TopologicalSpace Topology
open scoped Topology

universe u v

namespace Papers.arxiv_2610_33506

private lemma isEmbedding_topologicalTightness_le {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (hf : IsEmbedding f) :
    topologicalTightness A ≤ topologicalTightness B := by
  rw [topologicalTightness_le_iff]
  intro S a ha
  have hfa : f a ∈ closure (f '' S) := by
    rw [hf.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage] at ha
    exact ha
  obtain ⟨B', hB'sub, hB'card, hfaB'⟩ := (topologicalTightness_le_iff.mp le_rfl) hfa
  choose g hgS hgf using fun y : ↥B' ↦ hB'sub y.2
  refine ⟨Set.range g, Set.range_subset_iff.mpr hgS, Cardinal.mk_range_le.trans hB'card, ?_⟩
  rw [hf.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono (fun y hy ↦ ?_) hfaB'
  exact ⟨g ⟨y, hy⟩, Set.mem_range_self _, hgf ⟨y, hy⟩⟩

private lemma lindelofNum_pi_fin_le_of_tight_le_lift_core {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y] [T1Space Y]
    {τ : Cardinal.{u}} (hτ : Cardinal.aleph0 ≤ τ)
    (ht : tight (PointwiseQuasicontinuousMap X Y) ≤ Cardinal.lift.{v} τ) (n : ℕ) :
    lindelofNum (Fin n → X) ≤ τ := by
  classical
  rw [lindelofNum_eq_max]
  refine max_le hτ ?_
  rw [lindelofDegree_le_iff]
  intro γ hγ
  obtain ⟨y₁, y₂, hyne⟩ := exists_pair_ne Y
  let V : Set Y := {y₂}ᶜ
  have hVo : IsOpen V := isOpen_compl_singleton
  have hy₁V : y₁ ∈ V := hyne
  have hy₂V : y₂ ∉ V := fun h ↦ h rfl
  let c : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.const X y₁
  let IsGammaSmall : Set (Set X) → Prop := fun μ ↦
    μ.Finite ∧ (∀ U ∈ μ, IsOpen U) ∧
      ∀ U : Fin n → Set X, (∀ i, U i ∈ μ) → ∃ G ∈ γ, Set.pi Set.univ U ⊆ G
  let ℰ : Set (Set (Set X)) := {μ : Set (Set X) | IsGammaSmall μ}
  let A_of : Set (Set X) → Set (PointwiseQuasicontinuousMap X Y) := fun μ ↦
    {f : PointwiseQuasicontinuousMap X Y | ∀ x : X, x ∉ ⋃₀ μ → f x = y₂}
  let A : Set (PointwiseQuasicontinuousMap X Y) := ⋃ μ ∈ ℰ, A_of μ
  have hcA : c ∈ closure A := by
    rw [mem_closure_iff]
    intro W hWo hcW
    obtain ⟨l, hl, hlW⟩ :=
      (PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder c).mem_iff.mp (hWo.mem_nhds hcW)
    let K : Set X := ((l.map Prod.fst).toFinset : Set X)
    have hKfin : K.Finite := Finset.finite_toSet _
    have hKc : IsCompact K := hKfin.isCompact
    let Ξ := {ξ : Fin n → X // ∀ i, ξ i ∈ K}
    have hΞ : Finite Ξ := by
      have hK_fin : Finite ↥K := hKfin.to_subtype
      exact Finite.of_injective (fun (ξ : Ξ) (i : Fin n) ↦ (⟨ξ.1 i, ξ.2 i⟩ : ↥K))
        fun ξ₁ ξ₂ h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
    have hex_open : ∀ ξ : Ξ, ∃ (G : Set (Fin n → X)) (U : Fin n → Set X),
        G ∈ γ ∧ (∀ i, IsOpen (U i) ∧ ξ.1 i ∈ U i) ∧ Set.pi Set.univ U ⊆ G := by
      intro ξ
      obtain ⟨G, hGγ, hξG⟩ := hγ.exists_mem ξ.1
      obtain ⟨U, hUo, hUG⟩ := isOpen_pi_iff'.mp (hγ.isOpen hGγ) ξ.1 hξG
      exact ⟨G, U, hGγ, hUo, hUG⟩
    choose G₀ U₀ hG₀γ hU₀o hU₀sub using hex_open
    let θ_K : Set (Set X) := Set.range (fun p : Ξ × Fin n ↦ U₀ p.1 p.2)
    have hθfin : θ_K.Finite := Set.finite_range _
    let W : ↥K → Set X := fun x ↦ ⋂ O ∈ {O ∈ θ_K | x.1 ∈ O}, O
    have hWo : ∀ x : ↥K, IsOpen (W x) := fun x ↦
      (hθfin.sep (fun O ↦ x.1 ∈ O)).isOpen_biInter fun O hO ↦ by
        rcases hO.1 with ⟨⟨ξ, i⟩, rfl⟩
        exact (hU₀o ξ i).1
    have hxW : ∀ x : ↥K, x.1 ∈ W x := fun x ↦
      Set.mem_iInter₂.mpr fun _ hO ↦ hO.2
    let μ_K : Set (Set X) := Set.range W
    have hμK_small : μ_K ∈ ℰ := by
      refine ⟨Set.finite_range W, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact hWo x
      · intro U hU
        choose x hxW_eq using fun i : Fin n ↦ hU i
        let η : Ξ := ⟨fun i ↦ (x i).1, fun i ↦ (x i).2⟩
        refine ⟨G₀ η, hG₀γ η, fun z hz ↦ hU₀sub η fun i _ ↦ ?_⟩
        have hzi : z i ∈ W (x i) := (hxW_eq i).symm ▸ hz i trivial
        have hU₀mem : U₀ η i ∈ {O ∈ θ_K | (x i).1 ∈ O} :=
          ⟨⟨(η, i), rfl⟩, (hU₀o η i).2⟩
        exact Set.mem_iInter₂.mp hzi (U₀ η i) hU₀mem
    have hK_sub : K ⊆ ⋃₀ μ_K := fun x hxK ↦
      Set.mem_sUnion.mpr ⟨W ⟨x, hxK⟩, Set.mem_range_self _, hxW ⟨x, hxK⟩⟩
    let F : Set X := (⋃₀ μ_K)ᶜ
    have hFc : IsClosed F :=
      (isOpen_sUnion fun U hU ↦ hμK_small.2.1 U hU).isClosed_compl
    have hdisj : Disjoint K F := Set.disjoint_compl_right_iff_subset.mpr hK_sub
    obtain ⟨g, hgK, hgF⟩ :=
      exists_quasicontinuousMap_eq_of_isCompact_isClosed hKc hFc hdisj y₁ y₂
    let g' : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.ofQuasicontinuousMap g
    refine ⟨g', hlW ?_, Set.mem_iUnion₂.mpr ⟨μ_K, hμK_small, fun x hx ↦ ?_⟩⟩
    · rw [PointwiseQuasicontinuousMap.mem_cylinder]
      intro p hp
      have hpK : p.1 ∈ K :=
        Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hgp : g' p.1 = y₁ := by
        rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply]
        exact hgK p.1 hpK
      have hcp : c p.1 = y₁ := PointwiseQuasicontinuousMap.const_apply y₁ p.1
      rw [hgp, ← hcp]
      exact (hl p hp).2
    · rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply]
      exact hgF x hx
  have ht_top : topologicalTightness (PointwiseQuasicontinuousMap X Y) ≤ Cardinal.lift.{v} τ :=
    (topologicalTightness_le_tight _).trans ht
  obtain ⟨B, hBA, hBcard, hcB⟩ := (topologicalTightness_le_iff.mp ht_top) hcA
  choose μOf hμOf hfA using fun f : ↥B ↦ Set.mem_iUnion₂.mp (hBA f.2)
  have hGex : ∀ (f : ↥B) (ξ : Fin n → ↥(μOf f)),
      ∃ G ∈ γ, Set.pi Set.univ (fun i ↦ (ξ i).1) ⊆ G := fun f ξ ↦
    (hμOf f).2.2 (fun i ↦ (ξ i).1) (fun i ↦ (ξ i).2)
  choose G_of hG_γ hG_sub using hGex
  let idx := Σ f : ↥B, (Fin n → ↥(μOf f))
  let γ_tilde : Set (Set (Fin n → X)) := Set.range (fun p : idx ↦ G_of p.1 p.2)
  have hγ_sub : γ_tilde ⊆ γ := by
    rintro _ ⟨p, rfl⟩
    exact hG_γ p.1 p.2
  have hidx_card : #idx ≤ Cardinal.lift.{v} τ := by
    rw [Cardinal.mk_sigma]
    have h1 := Cardinal.sum_le_lift_mk_mul_iSup_lift (fun f : ↥B ↦ #(Fin n → ↥(μOf f)))
    have hsup : (⨆ f : ↥B, Cardinal.lift.{max u v} #(Fin n → ↥(μOf f))) ≤
        Cardinal.aleph0 := by
      refine ciSup_le' fun f ↦ ?_
      have hμ_fin : Finite ↥(μOf f) := (hμOf f).1.to_subtype
      exact Cardinal.lift_le_aleph0.mpr Cardinal.mk_lt_aleph0.le
    rw [Cardinal.lift_id'] at h1
    have hτinf : Cardinal.aleph0 ≤ Cardinal.lift.{v} τ :=
      Cardinal.aleph0_le_lift.mpr hτ
    have hmul : Cardinal.lift.{v} τ * Cardinal.aleph0 = Cardinal.lift.{v} τ :=
      Cardinal.mul_eq_left hτinf hτinf Cardinal.aleph0_ne_zero
    exact h1.trans ((mul_le_mul' hBcard hsup).trans_eq hmul)
  have hγ_card : #γ_tilde ≤ τ := by
    refine Cardinal.lift_le.{v}.mp ?_
    have h1 : Cardinal.lift.{max u v} #γ_tilde ≤ Cardinal.lift.{u} #idx :=
      Cardinal.mk_range_le_lift
    rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, v}] at h1
    exact h1.trans hidx_card
  refine ⟨γ_tilde, hγ_sub, hγ_card, ?_⟩
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  let O : Set (PointwiseQuasicontinuousMap X Y) :=
    PointwiseQuasicontinuousMap.cylinder (List.ofFn fun i : Fin n ↦ (x i, V))
  have hOo : IsOpen O := PointwiseQuasicontinuousMap.isOpen_cylinder fun p hp ↦ by
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact hVo
  have hcO : c ∈ O := by
    rw [PointwiseQuasicontinuousMap.mem_cylinder]
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
    exact hy₁V
  obtain ⟨f, hfO, hfB⟩ := mem_closure_iff.mp hcB O hOo hcO
  have hx_mem : ∀ i : Fin n, x i ∈ ⋃₀ μOf ⟨f, hfB⟩ := fun i ↦ by
    by_contra hnot
    have hfx : f (x i) = y₂ := hfA ⟨f, hfB⟩ (x i) hnot
    have hfi : f (x i) ∈ V := by
      rw [PointwiseQuasicontinuousMap.mem_cylinder] at hfO
      exact hfO (x i, V) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [hfx] at hfi
    exact hy₂V hfi
  choose U hUμ hxU using hx_mem
  let ξ : Fin n → ↥(μOf ⟨f, hfB⟩) := fun i ↦ ⟨U i, hUμ i⟩
  refine ⟨G_of ⟨f, hfB⟩ ξ, ⟨⟨⟨f, hfB⟩, ξ⟩, rfl⟩, hG_sub ⟨f, hfB⟩ ξ fun i _ ↦ ?_⟩
  exact hxU i

/-- Universe-polymorphic Pytkeev-type Lindelöf power bound: if $X$ is regular, $Y$ is nontrivial
$T_1$, and $t(Q_p(X, Y)) \le \tau$ for an infinite cardinal $\tau$, then
$\mathrm{lift}(l(X^n)) \le \tau$ for every $n \in \mathbb{N}$. -/
theorem lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le_lift
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y] {τ : Cardinal.{max u v}}
    (hτ : Cardinal.aleph0 ≤ τ) (ht : tight (PointwiseQuasicontinuousMap X Y) ≤ τ) (n : ℕ) :
    Cardinal.lift.{v} (lindelofNum (Fin n → X)) ≤ τ := by
  by_contra! hlt
  obtain ⟨κ', hκ'lt, hκ'eq⟩ := Cardinal.lt_lift_iff.mp hlt
  have hκ'inf : Cardinal.aleph0 ≤ κ' :=
    Cardinal.aleph0_le_lift.mp (hκ'eq ▸ hτ)
  exact not_le_of_gt hκ'lt
    (lindelofNum_pi_fin_le_of_tight_le_lift_core hκ'inf (ht.trans_eq hκ'eq.symm) n)

/-- If $X$ is regular, $Y$ is nontrivial $T_1$ in the same universe, and $t(Q_p(X, Y)) \le \tau$
for an infinite cardinal $\tau$, then $l(X^n) \le \tau$ for every $n \in \mathbb{N}$. -/
theorem lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y] {τ : Cardinal.{u}}
    (hτ : Cardinal.aleph0 ≤ τ) (ht : tight (PointwiseQuasicontinuousMap X Y) ≤ τ) (n : ℕ) :
    lindelofNum (Fin n → X) ≤ τ := by
  simpa using lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le_lift hτ ht n

/-- Unconditional universe-polymorphic bound $\mathrm{lift}(l(X^n)) \le t(Q_p(X, Y))$ for any
regular space $X$, nontrivial $T_1$-space $Y$, and $n \in \mathbb{N}$. -/
theorem lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap_lift
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y] (n : ℕ) :
    Cardinal.lift.{v} (lindelofNum (Fin n → X)) ≤ tight (PointwiseQuasicontinuousMap X Y) :=
  lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le_lift (aleph0_le_tight _) le_rfl n

/-- Unconditional same-universe bound $l(X^n) \le t(Q_p(X, Y))$ for any regular space $X$,
nontrivial $T_1$-space $Y$, and $n \in \mathbb{N}$. -/
theorem lindelofNum_pi_fin_le_tight_pointwiseQuasicontinuousMap
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y] (n : ℕ) :
    lindelofNum (Fin n → X) ≤ tight (PointwiseQuasicontinuousMap X Y) :=
  lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le (aleph0_le_tight _) le_rfl n

/-- If $X$ is regular, $Y$ is nontrivial $T_1$, and $t(Q_p(X, Y)) = \aleph_0$, then $X$ is a
Lindelöf space. -/
theorem lindelofSpace_of_tight_pointwiseQuasicontinuousMap_eq_aleph0
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y]
    (ht : tight (PointwiseQuasicontinuousMap X Y) = Cardinal.aleph0) :
    LindelofSpace X := by
  have hle : Cardinal.lift.{v} (lindelofNum (Fin 1 → X)) ≤ Cardinal.aleph0 :=
    lindelofNum_pi_fin_le_of_tight_pointwiseQuasicontinuousMap_le_lift le_rfl ht.le 1
  have hle' : lindelofNum (Fin 1 → X) ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mp hle
  have heq : lindelofNum (Fin 1 → X) = Cardinal.aleph0 :=
    le_antisymm hle' (aleph0_le_lindelofNum _)
  have hL : LindelofSpace (Fin 1 → X) :=
    (lindelofSpace_iff_lindelofNum_eq_aleph0 (Fin 1 → X)).mpr heq
  let e : (Fin 1 → X) ≃ₜ X := Homeomorph.funUnique (Fin 1) X
  exact LindelofSpace.of_continuous_surjective e.continuous e.surjective

/-- If $X$ is regular, $Y$ is nontrivial $T_1$, and $Q_p(X, Y)$ has countable tightness, then $X$
is a Lindelöf space. -/
theorem lindelofSpace_of_isCountablyTight_pointwiseQuasicontinuousMap
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [RegularSpace X] [Nontrivial Y] [T1Space Y]
    (ht : IsCountablyTight (PointwiseQuasicontinuousMap X Y)) :
    LindelofSpace X :=
  lindelofSpace_of_tight_pointwiseQuasicontinuousMap_eq_aleph0
    (isCountablyTight_iff_tight_eq_aleph0.mp ht)

/-- For any topological spaces $X$ and $Y$, the tightness of $C_p(X, Y)$ is at most the tightness
of $Q_p(X, Y)$: $t(C_p(X, Y)) \le t(Q_p(X, Y))$. -/
theorem tight_pointwiseContinuousMap_le (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :
    tight (PointwiseContinuousMap X Y) ≤ tight (PointwiseQuasicontinuousMap X Y) := by
  rw [tight_eq_max, tight_eq_max]
  exact max_le_max le_rfl (isEmbedding_topologicalTightness_le
    (PointwiseQuasicontinuousMap.isEmbedding_ofPointwiseContinuousMap (X := X) (Y := Y)))

/-- If $X$ is a regular $T_1$-space and $t(Q_p(X, \mathbb{R})) = \aleph_0$, then $X$ is both a
Lindelöf space and a Tychonoff ($T_{3.5}$) space. -/
theorem t35Space_of_tight_pointwiseQuasicontinuousMap_real_eq_aleph0
    {X : Type u} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    (ht : tight (PointwiseQuasicontinuousMap X ℝ) = Cardinal.aleph0) :
    LindelofSpace X ∧ T35Space X := by
  have hL : LindelofSpace X := lindelofSpace_of_tight_pointwiseQuasicontinuousMap_eq_aleph0 ht
  have hN : NormalSpace X := NormalSpace.of_regularSpace_lindelofSpace
  exact ⟨hL, T4Space.instT35Space⟩

/-- If $X$ is a regular $T_1$-space and $Q_p(X, \mathbb{R})$ has countable tightness, then $X$ is
both a Lindelöf space and a Tychonoff ($T_{3.5}$) space. -/
theorem t35Space_of_isCountablyTight_pointwiseQuasicontinuousMap_real
    {X : Type u} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    (ht : IsCountablyTight (PointwiseQuasicontinuousMap X ℝ)) :
    LindelofSpace X ∧ T35Space X :=
  t35Space_of_tight_pointwiseQuasicontinuousMap_real_eq_aleph0
    (isCountablyTight_iff_tight_eq_aleph0.mp ht)

end Papers.arxiv_2610_33506
