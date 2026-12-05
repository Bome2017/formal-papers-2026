module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Xinpeng Wen, "On three
   problems about well-filteredness of $T_0$-spaces", arXiv:2607.06308,
   https://arxiv.org/abs/2607.06308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06308.FunctionSpaces

/-!
# Scott Function Spaces $[X \to Y]_\Sigma$ and the Negative Resolution of Question B

This module formalizes the second half of Section 3 of Xiaoquan Xu and Xinpeng Wen,
*"On three problems about well-filteredness of $T_0$-spaces"* (`arXiv:2607.06308`), in Lean under
standard Lean axioms.

Building on `Papers.arxiv_2607_06308.FunctionSpaces` and
`Papers.arxiv_2607_06308.JohnstoneTop`, we show that when $Y$ is a $T_0$ $d$-space the Scott
topology on $\mathbb{C}(X, Y)$ is finer than the pointwise convergence topology and
$[X \to Y]_\Sigma$ is $H$-sober iff the Scott topology has property $S$ with respect to $H$; prove
unconditional $\mathcal{D}$-property $S$ and preservation of $d$-spaces; establish the homeomorphism
$[X \to \Sigma 2]_\Sigma \cong \Sigma \mathcal{O}(X)$ and the parametric complete-lattice upper
topology scheme; and combine $[1 \to Y]_\Sigma \cong \Sigma \Omega Y$ with $(\mathbb{J}_\top, \tau)$
to resolve Question B in the negative.

## Main declarations

- `isOpen_scott_pointwiseSubbasic_of_isDSpace`, `scott_specContinuousMap_le_pointwiseTopology`,
  `hasPropertyS_scott_of_isHSober_scottFunctionSpace`,
  `isHSober_scottFunctionSpace_iff_hasPropertyS_scott`: comparison with the pointwise topology and
  $H$-sobriety characterization for $[X \to Y]_\Sigma$ when $Y$ is a $T_0$ $d$-space.
- `hasPropertyS_directed_scott`, `isDSpace_scottFunctionSpace`: unconditional $\mathcal{D}$-property
  $S$ for the Scott topology on $\mathbb{C}(X, Y)$ and $d$-space preservation for
  $[X \to Y]_\Sigma$.
- `isOpen_singleton_true_withUpperSet_bool`, `indicatorWithUpperSetBool`,
  `specContinuousMapWithUpperSetBoolOrderIsoOpens`,
  `scottFunctionSpaceWithUpperSetBoolHomeomorphOpens`,
  `not_quasiSober_scottFunctionSpace_withUpperSet_bool`,
  `not_hasPropertyS_irreducible_scott_withUpperSet_bool`: identification
  $[X \to \Sigma 2]_\Sigma \cong \Sigma \mathcal{O}(X)$ and failure of $\mathcal{R}$-property $S$
  when $\Sigma \mathcal{O}(X)$ is non-sober.
- `scottFunctionSpacePUnitWithUpperHomeomorph`,
  `not_quasiSober_scottFunctionSpace_punit_withUpper`,
  `not_hasPropertyS_irreducible_scott_punit_withUpper`,
  `completeLattice_withUpper_scottFunctionSpace_not_quasiSober`: parametric complete-lattice
  upper-topology scheme ($[1 \to (L, \upsilon(L))]_\Sigma \cong \Sigma L$) for Example 3.8.
- `not_isWellFilteredSpace_scottFunctionSpace_punit`, `not_hasPropertyS_wdSystem_scott_punit`,
  `not_hasPropertyS_rudinSystem_scott_punit`, `JohnstoneTopSpace`,
  `not_isWellFilteredSpace_withScott_specialization_johnstoneTopSpace`,
  `not_isWellFilteredSpace_scottFunctionSpace_johnstoneTopSpace`,
  `not_hasPropertyS_wdSystem_scott_johnstoneTopSpace`,
  `not_hasPropertyS_rudinSystem_scott_johnstoneTopSpace`,
  `exists_quasiSober_and_wellFiltered_not_wellFiltered_scottFunctionSpace`: reduction of
  Question B to Question C and unconditional negative resolution of Question B.

## Source correspondence

Cites `On_three_problems_about_well-filteredness_of_T0-spaces.tex`
(`arXiv:2607.06308v1`, Section 3, lines 434–528):
- Theorem 3.5 (`\label{theor-Scott-functions-H-sober-1}`, lines 434–440):
  `isOpen_scott_pointwiseSubbasic_of_isDSpace`, `scott_specContinuousMap_le_pointwiseTopology`,
  `hasPropertyS_scott_of_isHSober_scottFunctionSpace`,
  `isHSober_scottFunctionSpace_iff_hasPropertyS_scott`.
- Proposition 3.6 (`\label{prop-Scott-is-S-with-respect-to-D}`, lines 442–443):
  `hasPropertyS_directed_scott`, `isDSpace_scottFunctionSpace`.
- Proposition 3.7 (`\label{prop-Scott-is-not-S-with-respect-to-R}`, lines 446–451):
  `isOpen_singleton_true_withUpperSet_bool`, `indicatorWithUpperSetBool`,
  `specContinuousMapWithUpperSetBoolOrderIsoOpens`,
  `scottFunctionSpaceWithUpperSetBoolHomeomorphOpens`,
  `not_quasiSober_scottFunctionSpace_withUpperSet_bool`,
  `not_hasPropertyS_irreducible_scott_withUpperSet_bool`.
- Example 3.8 (`\label{exam-Scott-not-S-with-respect-to-R}`, lines 454–459):
  `scottFunctionSpacePUnitWithUpperHomeomorph`,
  `not_quasiSober_scottFunctionSpace_punit_withUpper`,
  `not_hasPropertyS_irreducible_scott_punit_withUpper`,
  `completeLattice_withUpper_scottFunctionSpace_not_quasiSober`.
- Remark 3.9 (`\label{rem-problem-3-and-problem-2}`, lines 482–483) and Question B negative
  resolution (line 527): `not_isWellFilteredSpace_scottFunctionSpace_punit`,
  `not_hasPropertyS_wdSystem_scott_punit`, `not_hasPropertyS_rudinSystem_scott_punit`,
  `JohnstoneTopSpace`, `not_isWellFilteredSpace_withScott_specialization_johnstoneTopSpace`,
  `not_isWellFilteredSpace_scottFunctionSpace_johnstoneTopSpace`,
  `not_hasPropertyS_wdSystem_scott_johnstoneTopSpace`,
  `not_hasPropertyS_rudinSystem_scott_johnstoneTopSpace`,
  `exists_quasiSober_and_wellFiltered_not_wellFiltered_scottFunctionSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Order Set TopologicalSpace Topology

universe u

namespace Papers.arxiv_2607_06308

/-! ### 1. Scott Function Space $H$-Sobriety When $Y$ Is a $d$-Space -/

section ScottFunctionSpaceHSobriety

/-- When $Y$ is a $T_0$ $d$-space, every subbasic evaluation set `pointwiseSubbasic x V`
($V \in \mathcal{O}(Y)$) is Scott-open in `SpecContinuousMap X Y`. -/
theorem isOpen_scott_pointwiseSubbasic_of_isDSpace (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsDSpace Y] (x : X) {V : Set Y}
    (hV : IsOpen V) :
    @IsOpen (SpecContinuousMap X Y) (Topology.scott (SpecContinuousMap X Y) Set.univ)
      (SpecContinuousMap.pointwiseSubbasic x V) := by
  change IsOpen (Topology.WithScott.ofScott ⁻¹' SpecContinuousMap.pointwiseSubbasic x V)
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  refine ⟨fun f g hfg hfV ↦ (SpecContinuousMap.le_iff_specializes.mp hfg x).mem_open hV hfV,
    fun 𝒟 h𝒟ne h𝒟dir h hhlub hhV ↦ ?_⟩
  let 𝒟₀ : Set (SpecContinuousMap X Y) := Topology.WithScott.ofScott '' 𝒟
  have hex : ∀ z : X, ∃ y : Y,
      closure ((fun f : SpecContinuousMap X Y ↦ f z) '' 𝒟₀) = closure {y} := fun z ↦ by
    have hDz : TopologicalSpace.IsDirectedSet ((fun f : SpecContinuousMap X Y ↦ f z) '' 𝒟₀) := by
      refine ⟨(h𝒟ne.image _).image _, ?_⟩
      rintro _ ⟨_, ⟨f₁, hf₁, rfl⟩, rfl⟩ _ ⟨_, ⟨f₂, hf₂, rfl⟩, rfl⟩
      obtain ⟨f₃, hf₃, h₁₃, h₂₃⟩ := h𝒟dir f₁ hf₁ f₂ hf₂
      exact ⟨(Topology.WithScott.ofScott f₃) z, ⟨_, ⟨f₃, hf₃, rfl⟩, rfl⟩,
        SpecContinuousMap.le_iff_specializes.mp h₁₃ z,
        SpecContinuousMap.le_iff_specializes.mp h₂₃ z⟩
    obtain ⟨y, hy⟩ := TopologicalSpace.IsDSpace.exists_isGenericPoint_of_isDirectedSet hDz
    exact ⟨y, hy.def.symm⟩
  choose g₀ hg₀ using hex
  have hpre : ∀ W : Set Y, IsOpen W → g₀ ⁻¹' W = ⋃ f ∈ 𝒟₀, f ⁻¹' W :=
    closure_eval_image_eq_iff_preimage_eq_biUnion.mp hg₀
  let g : SpecContinuousMap X Y := ⟨⟨g₀, continuous_of_preimage_eq_biUnion hpre⟩⟩
  have hglub : IsLUB 𝒟₀ g := isLUB_specContinuousMap_of_preimage_eq_biUnion hpre
  have hhlub' : IsLUB 𝒟₀ (Topology.WithScott.ofScott h) :=
    ⟨by rintro _ ⟨f, hf𝒟, rfl⟩; exact hhlub.1 hf𝒟,
      fun b hb ↦ hhlub.2 fun f hf𝒟 ↦ hb ⟨f, hf𝒟, rfl⟩⟩
  have hhg : Topology.WithScott.ofScott h = g := hhlub'.unique hglub
  have hx_mem : x ∈ ⋃ f ∈ 𝒟₀, f ⁻¹' V := by rw [← hpre V hV]; change g x ∈ V; rwa [← hhg]
  obtain ⟨_, ⟨f, hf𝒟, rfl⟩, hfV⟩ := Set.mem_iUnion₂.mp hx_mem; exact ⟨f, hf𝒟, hfV⟩

/-- When $Y$ is a $T_0$ $d$-space, the Scott topology on `SpecContinuousMap X Y` is finer than
`SpecContinuousMap.pointwiseTopology X Y`. -/
theorem scott_specContinuousMap_le_pointwiseTopology (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsDSpace Y] :
    Topology.scott (SpecContinuousMap X Y) Set.univ ≤
      SpecContinuousMap.pointwiseTopology X Y := by
  rw [SpecContinuousMap.pointwiseTopology_eq_generateFrom]
  exact le_generateFrom fun _ ⟨x, V, hV, hS⟩ ↦
    hS ▸ isOpen_scott_pointwiseSubbasic_of_isDSpace X Y x hV

private lemma isHSober_scottFunctionSpace_iff_scott {H : TopologicalSpace.SubsetSelection.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y] :
    @TopologicalSpace.SubsetSelection.IsHSober H (ScottFunctionSpace X Y) _
        (t0Space_scottFunctionSpace X Y) ↔
      @TopologicalSpace.SubsetSelection.IsHSober H (SpecContinuousMap X Y)
        (Topology.scott (SpecContinuousMap X Y) Set.univ)
        (isOrderCompatible_scott (SpecContinuousMap X Y)).t0Space := by
  let _ : TopologicalSpace (SpecContinuousMap X Y) :=
    Topology.scott (SpecContinuousMap X Y) Set.univ
  have : Topology.IsScott (SpecContinuousMap X Y) Set.univ := ⟨rfl⟩
  let _ : T0Space (SpecContinuousMap X Y) :=
    (isOrderCompatible_scott (SpecContinuousMap X Y)).t0Space
  let _ : T0Space (ScottFunctionSpace X Y) := t0Space_scottFunctionSpace X Y
  exact TopologicalSpace.SubsetSelection.isHSober_congr
    (Topology.IsScott.withScottHomeomorph (α := SpecContinuousMap X Y))

/-- If $Y$ is a $T_0$ $d$-space and $[X \to Y]_\Sigma$ is $H$-sober, then the Scott topology on
$\mathbb{C}(X, Y)$ has property $S$ with respect to $H$. -/
theorem hasPropertyS_scott_of_isHSober_scottFunctionSpace
    {H : TopologicalSpace.SubsetSelection.{u}} (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsDSpace Y]
    (hSober : @TopologicalSpace.SubsetSelection.IsHSober H (ScottFunctionSpace X Y) _
      (t0Space_scottFunctionSpace X Y)) :
    HasPropertyS H X Y (Topology.scott (SpecContinuousMap X Y) Set.univ) :=
  hasPropertyS_of_isHSober (isOrderCompatible_scott (SpecContinuousMap X Y))
    (scott_specContinuousMap_le_pointwiseTopology X Y)
    (isHSober_scottFunctionSpace_iff_scott.mp hSober)

/-- **Scott Function Space $H$-Sobriety Characterization**: if $Y$ is an $H$-sober $T_0$ $d$-space,
$[X \to Y]_\Sigma$ is $H$-sober iff the Scott topology on $\mathbb{C}(X, Y)$ has property $S$ with
respect to $H$. -/
theorem isHSober_scottFunctionSpace_iff_hasPropertyS_scott
    {H : TopologicalSpace.SubsetSelection.{u}} (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsDSpace Y] (hY : H.IsHSober Y) :
    @TopologicalSpace.SubsetSelection.IsHSober H (ScottFunctionSpace X Y) _
        (t0Space_scottFunctionSpace X Y) ↔
      HasPropertyS H X Y (Topology.scott (SpecContinuousMap X Y) Set.univ) :=
  isHSober_scottFunctionSpace_iff_scott.trans
    (isHSober_iff_hasPropertyS hY (isOrderCompatible_scott (SpecContinuousMap X Y))
      (scott_specContinuousMap_le_pointwiseTopology X Y))

end ScottFunctionSpaceHSobriety

/-! ### 2. Unconditional $\mathcal{D}$-Property $S$ and Preservation of $d$-Spaces -/

section ScottPropertySDirected

/-- For any topological space $X$ and $T_0$-space $Y$, the Scott topology on $\mathbb{C}(X, Y)$ has
property $S$ with respect to $\mathcal{D}$ (`SubsetSelection.directed`). -/
theorem hasPropertyS_directed_scott (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space Y] :
    HasPropertyS TopologicalSpace.SubsetSelection.directed X Y
      (Topology.scott (SpecContinuousMap X Y) Set.univ) := by
  have hcompat := isOrderCompatible_scott (SpecContinuousMap X Y)
  refine ⟨hcompat, ?_⟩
  let _ : TopologicalSpace (SpecContinuousMap X Y) :=
    Topology.scott (SpecContinuousMap X Y) Set.univ
  have : Topology.IsScott (SpecContinuousMap X Y) Set.univ := ⟨rfl⟩
  let _ : T0Space (SpecContinuousMap X Y) := hcompat.t0Space
  intro ℱ hℱ g hpre
  obtain ⟨hℱne, hℱspec⟩ := TopologicalSpace.SubsetSelection.mem_directed_sets_iff.mp hℱ
  have hℱdir : DirectedOn (· ≤ ·) ℱ := fun f₁ hf₁ f₂ hf₂ ↦ by
    obtain ⟨f₃, hf₃, h₃₁, h₃₂⟩ := hℱspec f₁ hf₁ f₂ hf₂
    rw [specializes_iff_mem_closure, hcompat.2] at h₃₁ h₃₂; exact ⟨f₃, hf₃, h₃₁, h₃₂⟩
  have hlub : IsLUB ℱ g := isLUB_specContinuousMap_of_preimage_eq_biUnion hpre
  rw [mem_closure_iff]; intro W hW hgW
  have hinacc : DirSupInacc W := dirSupInaccOn_univ.mp
    ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hW).2
  obtain ⟨f, hfℱ, hfW⟩ := hinacc hℱne hℱdir hlub hgW; exact ⟨f, hfW, hfℱ⟩

/-- When $Y$ is a $T_0$ $d$-space, the Scott function space $[X \to Y]_\Sigma$ is a $d$-space. -/
theorem isDSpace_scottFunctionSpace (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space Y] [TopologicalSpace.IsDSpace Y] :
    TopologicalSpace.IsDSpace (ScottFunctionSpace X Y) := by
  let _ : T0Space (ScottFunctionSpace X Y) := t0Space_scottFunctionSpace X Y
  have hY : TopologicalSpace.SubsetSelection.directed.IsHSober Y :=
    (isHSober_directed_iff_isDSpace Y).mpr ‹_›
  exact (isHSober_directed_iff_isDSpace (ScottFunctionSpace X Y)).mp
    ((isHSober_scottFunctionSpace_iff_hasPropertyS_scott X Y hY).mpr
      (hasPropertyS_directed_scott X Y))

end ScottPropertySDirected

/-! ### 3. Sierpiński Function Space $[X \to \Sigma 2]_\Sigma \cong \Sigma \mathcal{O}(X)$ -/

section SierpinskiFunctionSpace

/-- The singleton `{toUpperSet true}` is open in `Topology.WithUpperSet Bool`. -/
theorem isOpen_singleton_true_withUpperSet_bool :
    IsOpen ({Topology.WithUpperSet.toUpperSet true} : Set (Topology.WithUpperSet Bool)) := by
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
  intro a b hab ha; rw [Set.mem_singleton_iff] at ha ⊢; subst ha
  rcases hb : Topology.WithUpperSet.ofUpperSet b with _ | _
  · change true ≤ Topology.WithUpperSet.ofUpperSet b at hab
    rw [hb] at hab; exact absurd hab (by decide)
  · exact Topology.WithUpperSet.ofUpperSet_inj.mp hb

/-- Continuous indicator map $X \to \Sigma 2$ (`WithUpperSet Bool`) of $U \in \mathcal{O}(X)$. -/
noncomputable def indicatorWithUpperSetBool {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) : SpecContinuousMap X (Topology.WithUpperSet Bool) :=
  ⟨⟨fun x ↦ Topology.WithUpperSet.toUpperSet (@decide (x ∈ U) (Classical.propDecidable _)), by
    classical
    rw [continuous_def]; intro W hW
    have hWup : IsUpperSet W := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hW
    by_cases hfalse : Topology.WithUpperSet.toUpperSet false ∈ W
    · convert isOpen_univ (X := X); ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hWup (Bool.false_le _) hfalse
    · by_cases htrue : Topology.WithUpperSet.toUpperSet true ∈ W
      · convert U.isOpen using 1; ext x; simp only [Set.mem_preimage, SetLike.mem_coe]
        rcases hd : decide (x ∈ U) with _ | _
        · exact ⟨fun h ↦ False.elim (hfalse h),
            fun hxU ↦ False.elim (Bool.false_ne_true (hd.symm.trans (decide_eq_true hxU)))⟩
        · exact ⟨fun _ ↦ of_decide_eq_true hd, fun _ ↦ htrue⟩
      · convert isOpen_empty (X := X); ext x
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rcases hd : decide (x ∈ U) with _ | _
        · exact hfalse
        · exact htrue⟩⟩

/-- Order isomorphism $\mathbb{C}(X, \Sigma 2) \cong \mathcal{O}(X)$ sending $f$ to
$f^{-1}(\{\mathrm{toUpperSet}\;\mathrm{true}\})$. -/
noncomputable def specContinuousMapWithUpperSetBoolOrderIsoOpens (X : Type*)
    [TopologicalSpace X] :
    SpecContinuousMap X (Topology.WithUpperSet Bool) ≃o TopologicalSpace.Opens X where
  toFun f := ⟨f ⁻¹' {Topology.WithUpperSet.toUpperSet true},
    isOpen_singleton_true_withUpperSet_bool.preimage (map_continuous f)⟩
  invFun := indicatorWithUpperSetBool
  left_inv f := by
    ext x
    change Topology.WithUpperSet.toUpperSet
      (@decide (f x = Topology.WithUpperSet.toUpperSet true) (Classical.propDecidable _)) = f x
    rcases hb : Topology.WithUpperSet.ofUpperSet (f x) with _ | _
    · have hfx : f x = Topology.WithUpperSet.toUpperSet false :=
        Topology.WithUpperSet.ofUpperSet_inj.mp hb
      rw [hfx]; simp
    · have hfx : f x = Topology.WithUpperSet.toUpperSet true :=
        Topology.WithUpperSet.ofUpperSet_inj.mp hb
      rw [hfx]; simp
  right_inv U := by
    ext x
    change Topology.WithUpperSet.toUpperSet (@decide (x ∈ U) (Classical.propDecidable _)) =
      Topology.WithUpperSet.toUpperSet true ↔ x ∈ U
    simp [Topology.WithUpperSet.toUpperSet.injective.eq_iff]
  map_rel_iff' := by
    intro f g; rw [SpecContinuousMap.le_iff_mem_closure]; constructor
    · intro hsub x
      rw [Topology.IsUpperSet.closure_singleton, Set.mem_Iic]
      change Topology.WithUpperSet.ofUpperSet (f x) ≤ Topology.WithUpperSet.ofUpperSet (g x)
      rcases hb : Topology.WithUpperSet.ofUpperSet (f x) with _ | _
      · exact Bool.false_le _
      · rw [hsub (Topology.WithUpperSet.ofUpperSet_inj.mp hb)]; exact le_rfl
    · intro hle x hfx
      change f x = Topology.WithUpperSet.toUpperSet true at hfx
      have hmem := hle x
      rw [Topology.IsUpperSet.closure_singleton, Set.mem_Iic, hfx] at hmem
      change true ≤ Topology.WithUpperSet.ofUpperSet (g x) at hmem
      rcases hb : Topology.WithUpperSet.ofUpperSet (g x) with _ | _
      · rw [hb] at hmem; exact absurd hmem (by decide)
      · exact Topology.WithUpperSet.ofUpperSet_inj.mp hb
@[simp, grind =] theorem coe_specContinuousMapWithUpperSetBoolOrderIsoOpens_apply {X : Type*}
    [TopologicalSpace X] (f : SpecContinuousMap X (Topology.WithUpperSet Bool)) :
    (specContinuousMapWithUpperSetBoolOrderIsoOpens X f : Set X) =
      f ⁻¹' {Topology.WithUpperSet.toUpperSet true} := rfl

/-- Homeomorphism $[X \to \Sigma 2]_\Sigma \cong \Sigma \mathcal{O}(X)$. -/
noncomputable def scottFunctionSpaceWithUpperSetBoolHomeomorphOpens (X : Type*)
    [TopologicalSpace X] :
    ScottFunctionSpace X (Topology.WithUpperSet Bool) ≃ₜ
      Topology.WithScott (TopologicalSpace.Opens X) :=
  withScottHomeomorphOfOrderIso (specContinuousMapWithUpperSetBoolOrderIsoOpens X)

private lemma quasiSober_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) [QuasiSober A] : QuasiSober B := by
  refine ⟨fun {F} hFirr hFcl ↦ ?_⟩
  have hpre_irr : IsIrreducible (e ⁻¹' F) := by
    have heq : e ⁻¹' F = e.symm '' F := by
      ext x; refine ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
      change e x ∈ F; rw [← hxy, e.apply_symm_apply]; exact hy
    rw [heq]; exact hFirr.image e.symm e.symm.continuous.continuousOn
  obtain ⟨a, ha⟩ := QuasiSober.sober hpre_irr (hFcl.preimage e.continuous)
  refine ⟨e a, ?_⟩
  have himg := ha.image e.continuous
  rwa [e.surjective.image_preimage F, hFcl.closure_eq] at himg

/-- When $\Sigma \mathcal{O}(X)$ is non-sober, $[X \to \Sigma 2]_\Sigma$ is non-sober. -/
theorem not_quasiSober_scottFunctionSpace_withUpperSet_bool {X : Type*} [TopologicalSpace X]
    (hX : ¬ QuasiSober (Topology.WithScott (TopologicalSpace.Opens X))) :
    ¬ QuasiSober (ScottFunctionSpace X (Topology.WithUpperSet Bool)) :=
  fun hQS ↦ hX (@quasiSober_of_homeomorph _ _ _ _
    (scottFunctionSpaceWithUpperSetBoolHomeomorphOpens X) hQS)

local instance : T0Space (Topology.WithUpperSet Bool) := t0Space_withUpperSet Bool

/-- When $\Sigma \mathcal{O}(X)$ is non-sober, the Scott topology on $\mathbb{C}(X, \Sigma 2)$ fails
property $S$ with respect to $\mathcal{R}$. -/
theorem not_hasPropertyS_irreducible_scott_withUpperSet_bool {X : Type} [TopologicalSpace X]
    (hX : ¬ QuasiSober (Topology.WithScott (TopologicalSpace.Opens X))) :
    ¬ HasPropertyS TopologicalSpace.SubsetSelection.irreducible X (Topology.WithUpperSet Bool)
        (Topology.scott (SpecContinuousMap X (Topology.WithUpperSet Bool)) Set.univ) := by
  intro hS
  have : Finite (Topology.WithUpperSet Bool) :=
    Finite.of_equiv Bool Topology.WithUpperSet.toUpperSet
  have : QuasiSober (Topology.WithUpperSet Bool) :=
    TopologicalSpace.quasiSober_of_finite
  have : TopologicalSpace.IsWellFilteredSpace (Topology.WithUpperSet Bool) :=
    TopologicalSpace.IsWellFilteredSpace.of_quasiSober
  have : TopologicalSpace.IsDSpace (Topology.WithUpperSet Bool) :=
    TopologicalSpace.IsDSpace.of_isWellFilteredSpace
  have hY : TopologicalSpace.SubsetSelection.irreducible.IsHSober (Topology.WithUpperSet Bool) :=
    (isHSober_irreducible_iff_quasiSober _).mpr ‹_›
  let _ : T0Space (ScottFunctionSpace X (Topology.WithUpperSet Bool)) :=
    t0Space_scottFunctionSpace X (Topology.WithUpperSet Bool)
  exact not_quasiSober_scottFunctionSpace_withUpperSet_bool hX
    ((isHSober_irreducible_iff_quasiSober _).mp
      ((isHSober_scottFunctionSpace_iff_hasPropertyS_scott X (Topology.WithUpperSet Bool) hY).mpr
        hS))

end SierpinskiFunctionSpace

/-! ### 4. Parametric Non-Sobriety Scheme on Complete Lattices Equipped with the Upper Topology -/

section CompleteLatticeUpperFunctionSpace

/-- For any poset $L$, $[1 \to (L, \upsilon(L))]_\Sigma \cong \Sigma L$. -/
def scottFunctionSpacePUnitWithUpperHomeomorph (L : Type u) [PartialOrder L] :
    ScottFunctionSpace PUnit.{u + 1} (Topology.WithUpper L) ≃ₜ Topology.WithScott L :=
  withScottHomeomorphOfOrderIso
    { toFun := fun f ↦ Topology.WithUpper.ofUpper (f PUnit.unit)
      invFun := fun y ↦ SpecContinuousMap.const PUnit.{u + 1} (Topology.WithUpper.toUpper y)
      left_inv := fun f ↦ by ext ⟨⟩; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {f g} ↦ by
        rw [SpecContinuousMap.le_iff_mem_closure]
        refine ⟨fun h ⟨⟩ ↦ ?_, fun h ↦ ?_⟩
        · rw [Topology.IsUpper.closure_singleton, Set.mem_Iic]; exact h
        · have hm := h PUnit.unit; rwa [Topology.IsUpper.closure_singleton, Set.mem_Iic] at hm }

/-- If $\Sigma L$ is non-sober, then $[1 \to (L, \upsilon(L))]_\Sigma$ is non-sober. -/
theorem not_quasiSober_scottFunctionSpace_punit_withUpper {L : Type u} [PartialOrder L]
    (hL : ¬ QuasiSober (Topology.WithScott L)) :
    ¬ QuasiSober (ScottFunctionSpace PUnit.{u + 1} (Topology.WithUpper L)) :=
  fun hQS ↦ hL (@quasiSober_of_homeomorph _ _ _ _
    (scottFunctionSpacePUnitWithUpperHomeomorph L) hQS)

/-- If $L$ is a complete lattice with $\Sigma L$ non-sober, the Scott topology on
$\mathbb{C}(1, (L, \upsilon(L)))$ fails property $S$ with respect to $\mathcal{R}$. -/
theorem not_hasPropertyS_irreducible_scott_punit_withUpper {L : Type u} [CompleteLattice L]
    (hL : ¬ QuasiSober (Topology.WithScott L)) :
    ¬ HasPropertyS TopologicalSpace.SubsetSelection.irreducible
        PUnit.{u + 1} (Topology.WithUpper L)
        (Topology.scott
          (SpecContinuousMap PUnit.{u + 1} (Topology.WithUpper L)) Set.univ) := by
  intro hS
  have : QuasiSober (Topology.WithUpper L) := quasiSober_withUpper_of_completeLattice L
  have : TopologicalSpace.IsWellFilteredSpace (Topology.WithUpper L) :=
    isWellFilteredSpace_withUpper_of_completeLattice L
  have : TopologicalSpace.IsDSpace (Topology.WithUpper L) :=
    TopologicalSpace.IsDSpace.of_isWellFilteredSpace
  have hY : TopologicalSpace.SubsetSelection.irreducible.IsHSober (Topology.WithUpper L) :=
    (isHSober_irreducible_iff_quasiSober _).mpr ‹_›
  let _ : T0Space (ScottFunctionSpace PUnit.{u + 1} (Topology.WithUpper L)) :=
    t0Space_scottFunctionSpace PUnit.{u + 1} (Topology.WithUpper L)
  exact not_quasiSober_scottFunctionSpace_punit_withUpper hL
    ((isHSober_irreducible_iff_quasiSober _).mp
      ((isHSober_scottFunctionSpace_iff_hasPropertyS_scott
        PUnit.{u + 1} (Topology.WithUpper L) hY).mpr hS))

/-- **Example 3.8**: for any complete lattice $L$
whose Scott space $\Sigma L$ is non-sober (such as Isbell's 1982 complete lattice,
J. Isbell, *Completion of a construction of Johnstone*, Proc. Amer. Math. Soc. 85 (1982),
333–334, passed explicitly via `hL`), taking $X = 1$ (`PUnit.{u + 1}`) and
$Y = (L, \upsilon(L))$ (`Topology.WithUpper L`) yields two sober $T_0$-spaces whose Scott
function space $[X \to Y]_\Sigma \cong \Sigma L$ is non-sober and whose Scott topology on
$\mathbb{C}(X, Y)$ fails property $S$ with respect to $\mathcal{R}$
(`SubsetSelection.irreducible`). -/
theorem completeLattice_withUpper_scottFunctionSpace_not_quasiSober {L : Type u} [CompleteLattice L]
    (hL : ¬ QuasiSober (Topology.WithScott L)) :
    (T0Space PUnit.{u + 1} ∧ QuasiSober PUnit.{u + 1}) ∧
      (T0Space (Topology.WithUpper L) ∧ QuasiSober (Topology.WithUpper L)) ∧
      Nonempty (ScottFunctionSpace PUnit.{u + 1} (Topology.WithUpper L) ≃ₜ Topology.WithScott L) ∧
      ¬ QuasiSober (ScottFunctionSpace PUnit.{u + 1} (Topology.WithUpper L)) ∧
      ¬ HasPropertyS TopologicalSpace.SubsetSelection.irreducible
          PUnit.{u + 1} (Topology.WithUpper L)
          (Topology.scott
            (SpecContinuousMap PUnit.{u + 1} (Topology.WithUpper L)) Set.univ) :=
  ⟨⟨inferInstance, TopologicalSpace.quasiSober_of_finite⟩,
    ⟨inferInstance, quasiSober_withUpper_of_completeLattice L⟩,
    ⟨scottFunctionSpacePUnitWithUpperHomeomorph L⟩,
    not_quasiSober_scottFunctionSpace_punit_withUpper hL,
    not_hasPropertyS_irreducible_scott_punit_withUpper hL⟩

end CompleteLatticeUpperFunctionSpace

/-! ### 5. Reduction of Question B to Question C and Unconditional Negative Answer to Question B -/

section QuestionBNegativeResolution

private lemma isWellFilteredSpace_of_homeomorph_symm {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) [TopologicalSpace.IsWellFilteredSpace A] :
    TopologicalSpace.IsWellFilteredSpace B := by
  refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
  have hK' : ∀ K' ∈ (fun K ↦ e.symm '' K) '' ℱ, IsCompactSaturated K' := by
    rintro _ ⟨K, hKmem, rfl⟩; exact e.symm.isCompactSaturated_image.mpr (hK K hKmem)
  have hsub' : ⋂₀ ((fun K ↦ e.symm '' K) '' ℱ) ⊆ e.symm '' U := fun a ha ↦ by
    refine ⟨e a, hsub fun K hKmem ↦ ?_, e.symm_apply_apply a⟩
    obtain ⟨b, hbK, heq⟩ := ha (e.symm '' K) ⟨K, hKmem, rfl⟩; simpa [← heq] using hbK
  obtain ⟨_, ⟨K, hKmem, rfl⟩, hKU⟩ :=
    TopologicalSpace.IsWellFilteredSpace.exists_subset_of_sInter_subset
      (hℱ.image e.symm) hK' (e.symm.isOpenMap U hU) hsub'
  exact ⟨K, hKmem, (Set.image_subset_image_iff e.symm.injective).mp hKU⟩

/-- If $\Sigma \Omega Y$ is not well-filtered, then $[1 \to Y]_\Sigma$ is not well-filtered. -/
theorem not_isWellFilteredSpace_scottFunctionSpace_punit {Y : Type u} [TopologicalSpace Y]
    (hY : ¬ TopologicalSpace.IsWellFilteredSpace (Topology.WithScott (Specialization Y))) :
    ¬ TopologicalSpace.IsWellFilteredSpace (ScottFunctionSpace PUnit.{u + 1} Y) :=
  fun hWF ↦ hY (@isWellFilteredSpace_of_homeomorph_symm _ _ _ _
    (scottFunctionSpacePUnitHomeomorph Y) hWF)

/-- If $Y$ is a well-filtered $T_0$-space and $\Sigma \Omega Y$ is not well-filtered, the Scott
topology on $\mathbb{C}(1, Y)$ fails property $S$ with respect to `wdSystem`. -/
theorem not_hasPropertyS_wdSystem_scott_punit {Y : Type u} [TopologicalSpace Y] [T0Space Y]
    [TopologicalSpace.IsWellFilteredSpace Y]
    (hY : ¬ TopologicalSpace.IsWellFilteredSpace (Topology.WithScott (Specialization Y))) :
    ¬ HasPropertyS wdSystem PUnit.{u + 1} Y
        (Topology.scott (SpecContinuousMap PUnit.{u + 1} Y) Set.univ) := by
  intro hS
  have : TopologicalSpace.IsDSpace Y := TopologicalSpace.IsDSpace.of_isWellFilteredSpace
  have hYsob : wdSystem.IsHSober Y := (isHSober_wdSystem_iff_isWellFilteredSpace Y).mpr ‹_›
  let _ : T0Space (ScottFunctionSpace PUnit.{u + 1} Y) :=
    t0Space_scottFunctionSpace PUnit.{u + 1} Y
  exact not_isWellFilteredSpace_scottFunctionSpace_punit hY
    ((isHSober_wdSystem_iff_isWellFilteredSpace _).mp
      ((isHSober_scottFunctionSpace_iff_hasPropertyS_scott PUnit.{u + 1} Y hYsob).mpr hS))

/-- If $Y$ is a well-filtered $T_0$-space and $\Sigma \Omega Y$ is not well-filtered, the Scott
topology on $\mathbb{C}(1, Y)$ fails property $S$ with respect to `rudinSystem`. -/
theorem not_hasPropertyS_rudinSystem_scott_punit {Y : Type u} [TopologicalSpace Y] [T0Space Y]
    [TopologicalSpace.IsWellFilteredSpace Y]
    (hY : ¬ TopologicalSpace.IsWellFilteredSpace (Topology.WithScott (Specialization Y))) :
    ¬ HasPropertyS rudinSystem PUnit.{u + 1} Y
        (Topology.scott (SpecContinuousMap PUnit.{u + 1} Y) Set.univ) := by
  intro hS
  have : TopologicalSpace.IsDSpace Y := TopologicalSpace.IsDSpace.of_isWellFilteredSpace
  have hYsob : rudinSystem.IsHSober Y := (isHSober_rudinSystem_iff_isWellFilteredSpace Y).mpr ‹_›
  let _ : T0Space (ScottFunctionSpace PUnit.{u + 1} Y) :=
    t0Space_scottFunctionSpace PUnit.{u + 1} Y
  exact not_isWellFilteredSpace_scottFunctionSpace_punit hY
    ((isHSober_rudinSystem_iff_isWellFilteredSpace _).mp
      ((isHSober_scottFunctionSpace_iff_hasPropertyS_scott PUnit.{u + 1} Y hYsob).mpr hS))

/-- The space $(\mathbb{J}_\top, \tau)$ (`WithTop JohnstoneDcpo` equipped with
`johnstoneTopTopology`). -/
def JohnstoneTopSpace : Type := WithTop JohnstoneDcpo
/-- Partial order on `JohnstoneTopSpace` inherited from `WithTop JohnstoneDcpo`. -/
instance instPartialOrderJohnstoneTopSpace : PartialOrder JohnstoneTopSpace :=
  inferInstanceAs (PartialOrder (WithTop JohnstoneDcpo))
/-- Topological structure `johnstoneTopTopology` on `JohnstoneTopSpace`. -/
instance instTopologicalSpaceJohnstoneTopSpace : TopologicalSpace JohnstoneTopSpace :=
  johnstoneTopTopology
/-- `JohnstoneTopSpace` is $T_0$. -/
instance instT0SpaceJohnstoneTopSpace : T0Space JohnstoneTopSpace := t0Space_johnstoneTopTopology
/-- `JohnstoneTopSpace` is quasi-sober (hence sober). -/
instance instQuasiSoberJohnstoneTopSpace : QuasiSober JohnstoneTopSpace :=
  quasiSober_johnstoneTopTopology
/-- `JohnstoneTopSpace` is well-filtered. -/
instance instIsWellFilteredSpaceJohnstoneTopSpace :
    TopologicalSpace.IsWellFilteredSpace JohnstoneTopSpace :=
  isWellFilteredSpace_johnstoneTopTopology

/-- The specialization Scott space $\Sigma \Omega(\mathbb{J}_\top, \tau)$ of `JohnstoneTopSpace` is
not well-filtered. -/
theorem not_isWellFilteredSpace_withScott_specialization_johnstoneTopSpace :
    ¬ TopologicalSpace.IsWellFilteredSpace
        (Topology.WithScott (Specialization JohnstoneTopSpace)) := by
  intro hWF
  have hcompat : IsOrderCompatible JohnstoneTopSpace inferInstance :=
    isOrderCompatible_johnstoneTopTopology
  let e : Topology.WithScott (Specialization JohnstoneTopSpace) ≃ₜ
      Topology.WithScott (WithTop JohnstoneDcpo) :=
    withScottHomeomorphOfOrderIso (orderIsoSpecializationOfIsOrderCompatible hcompat).symm
  exact not_isWellFilteredSpace_withScott_withTop_johnstoneDcpo
    (@isWellFilteredSpace_of_homeomorph_symm _ _ _ _ e hWF)

/-- Concrete negative answer to Question B: $[1 \to (\mathbb{J}_\top, \tau)]_\Sigma$ is not
well-filtered, although `PUnit` and `JohnstoneTopSpace` are sober $T_0$-spaces. -/
theorem not_isWellFilteredSpace_scottFunctionSpace_johnstoneTopSpace :
    ¬ TopologicalSpace.IsWellFilteredSpace (ScottFunctionSpace PUnit.{1} JohnstoneTopSpace) :=
  not_isWellFilteredSpace_scottFunctionSpace_punit
    not_isWellFilteredSpace_withScott_specialization_johnstoneTopSpace

/-- Concrete negative answer to Question B for `wdSystem`: the Scott topology on
$\mathbb{C}(1, (\mathbb{J}_\top, \tau))$ fails property $S$ with respect to `wdSystem`. -/
theorem not_hasPropertyS_wdSystem_scott_johnstoneTopSpace :
    ¬ HasPropertyS wdSystem PUnit.{1} JohnstoneTopSpace
        (Topology.scott (SpecContinuousMap PUnit.{1} JohnstoneTopSpace) Set.univ) :=
  not_hasPropertyS_wdSystem_scott_punit
    not_isWellFilteredSpace_withScott_specialization_johnstoneTopSpace

/-- Concrete negative answer to Question B for `rudinSystem`: the Scott topology on
$\mathbb{C}(1, (\mathbb{J}_\top, \tau))$ fails property $S$ with respect to `rudinSystem`. -/
theorem not_hasPropertyS_rudinSystem_scott_johnstoneTopSpace :
    ¬ HasPropertyS rudinSystem PUnit.{1} JohnstoneTopSpace
        (Topology.scott (SpecContinuousMap PUnit.{1} JohnstoneTopSpace) Set.univ) :=
  not_hasPropertyS_rudinSystem_scott_punit
    not_isWellFilteredSpace_withScott_specialization_johnstoneTopSpace

/-- **Unconditional Negative Answer to Question B**: there exist a sober $T_0$-space $X$ and a sober
(hence well-filtered) $T_0$-space $Y$ such that $[X \to Y]_\Sigma$ (`ScottFunctionSpace X Y`) is not
well-filtered, and the Scott topology on $\mathbb{C}(X, Y)$ fails property $S$ with respect to both
$\mathsf{WD}$ (`wdSystem`) and $\mathsf{RD}$ (`rudinSystem`). -/
theorem exists_quasiSober_and_wellFiltered_not_wellFiltered_scottFunctionSpace :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : T0Space X) (_ : T0Space Y),
      QuasiSober X ∧ QuasiSober Y ∧ TopologicalSpace.IsWellFilteredSpace Y ∧
      ¬ TopologicalSpace.IsWellFilteredSpace (ScottFunctionSpace X Y) ∧
      ¬ HasPropertyS wdSystem X Y (Topology.scott (SpecContinuousMap X Y) Set.univ) ∧
      ¬ HasPropertyS rudinSystem X Y (Topology.scott (SpecContinuousMap X Y) Set.univ) :=
  ⟨PUnit.{1}, JohnstoneTopSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    TopologicalSpace.quasiSober_of_finite, inferInstance, inferInstance,
    not_isWellFilteredSpace_scottFunctionSpace_johnstoneTopSpace,
    not_hasPropertyS_wdSystem_scott_johnstoneTopSpace,
    not_hasPropertyS_rudinSystem_scott_johnstoneTopSpace⟩

end QuestionBNegativeResolution

end Papers.arxiv_2607_06308
