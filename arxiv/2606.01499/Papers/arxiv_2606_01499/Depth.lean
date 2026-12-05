module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.SimplePreservation

/-!
# Realizing Arbitrary Countable Ordinal Depth

This module completes Section 4 of Ethan Akin, *Realizing Arbitrary Depth* (`arXiv:2606.01499v2`),
constructing the transfinite sequences $(Y^\alpha, g^\alpha)$ and $(X^\alpha, f^\alpha)$ of
totally simple systems and proving the main realization theorem (`theo0.02`):

1. **Attachment-union hierarchy** $(Y^\alpha, g^\alpha)$ (`eq3.06`): $Y^0 = \{e\}$,
   $Y^{\alpha + 1} = aY^\alpha$ via a full asymptotic chain, and
   $Y^\alpha = \bigvee_{\beta < \alpha} Y^\beta$ for countable limit ordinals $\alpha$.
   Every $(Y^\alpha, g^\alpha)$ ($\alpha < \omega_1$) is totally simple with
   $\theta_{\mathrm{BL}}(Y^\alpha) = \alpha$ for $\alpha < \omega$ and
   $\theta_{\mathrm{BL}}(Y^\alpha) = \omega$ for $\omega \le \alpha < \omega_1$ (because
   $1 + \alpha = \alpha$ for infinite $\alpha$).
2. **Stretched-suspension-union hierarchy** $(X^\alpha, f^\alpha)$ (`eq3.07`--`eq3.08`):
   $X^0 = \{e\}$, $X^{\alpha + 1} = sX^\alpha$, and
   $X^\alpha = \bigvee_{\beta < \alpha} X^\beta$ for countable limit ordinals $\alpha$.
   Every $(X^\alpha, f^\alpha)$ ($\alpha < \omega_1$) is totally simple and satisfies
   $\theta_{\mathrm{BL}}(X^\alpha) = \theta_{\mathrm{BL}\pm}(X^\alpha) =
   \theta_{\mathrm{BN}}(X^\alpha) = \alpha$ and $\theta_{\mathrm{CB}}(X^\alpha) = \alpha + 1$.
3. **Main realization theorem** (`theo0.02`): `realize_arbitrary_depth`, showing that for every
   countable ordinal $\theta$, there exists a dynamical system $(X, f)$ on a compact metrizable
   space such that every stage $(X_\alpha, f|_{X_\alpha})$ ($\alpha < \theta$) is a nontrivial
   simple system, $X_\theta = \{e\}$, and
   $\theta = \theta_{\mathrm{BN}}(X) = \theta_{\mathrm{BL}\pm}(X) = \theta_{\mathrm{BL}}(X)$
   with $\theta_{\mathrm{CB}}(X) = \theta + 1$.

## Main declarations

- `ySpace`, `yHomeo`, `yBase`, `isTotallySimple_yHomeo`, `depthBL_yHomeo_of_lt_omega0`,
  `depthBL_yHomeo_omega0`, `depthBL_yHomeo_of_omega0_le`: the $(Y^\alpha, g^\alpha)$ hierarchy.
- `xSpace`, `xHomeo`, `xBase`, `isTotallySimple_xHomeo`, `depthBL_xHomeo_eq`,
  `depths_xHomeo_eq`: the $(X^\alpha, f^\alpha)$ hierarchy and its four depth values.
- `realize_arbitrary_depth`, `realize_arbitrary_depth_of_card_le`: Theorem `theo0.02`.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- `eq3.06`: `ySpace`, `yHomeo`, `yBase`, `depthBL_yHomeo_of_lt_omega0`,
  `depthBL_yHomeo_of_omega0_le`.
- `eq3.07`--`eq3.08`: `xSpace`, `xHomeo`, `xBase`, `depthBL_xHomeo_eq`, `depths_xHomeo_eq`.
- `theo0.02`: `realize_arbitrary_depth`, `realize_arbitrary_depth_of_card_le`.

-/

public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Ordinal
open scoped Topology

universe u

/-- Pointed compact metrizable totally simple dynamical system `(space, homeo, base)`,
used as the recursion state for building the hierarchies $(Y^\alpha, g^\alpha)$ and
$(X^\alpha, f^\alpha)$. -/
structure TotallySimpleSpace : Type (u + 1) where
  /-- Underlying state space. -/
  space : Type u
  /-- Topology on `space`. -/
  top : TopologicalSpace space
  /-- Compactness of `space`. -/
  compact : CompactSpace space
  /-- Metrizability of `space`. -/
  metrizable : MetrizableSpace space
  /-- Dynamics homeomorphism on `space`. -/
  homeo : space ≃ₜ space
  /-- Distinguished fixed basepoint of `space`. -/
  base : space
  /-- Proof that `(space, homeo, base)` is totally simple. -/
  tot : IsTotallySimple homeo base

attribute [local instance] TotallySimpleSpace.top TotallySimpleSpace.compact
  TotallySimpleSpace.metrizable

section RecursionCombinators

private lemma depthBL_congr_rec {s₁ s₂ : TotallySimpleSpace.{u}} (h : s₁ = s₂) :
    depthBL s₁.homeo = depthBL s₂.homeo := by
  subst h; rfl

private lemma depthBL_eq_zero_of_subsingleton {Y : Type u} [TopologicalSpace Y] [Subsingleton Y]
    (g : Y ≃ₜ Y) : depthBL g = 0 := by
  rw [depthBL_def]
  apply nonpos_iff_eq_zero.mp
  rw [ordinalDepth_le_iff (blStep_subset g)]
  change transfiniteBL g (0 + 1) = transfiniteBL g 0
  rw [transfiniteBL_def g (0 + 1), transfiniteSet_add_one, transfiniteSet_zero,
    transfiniteBL_def g 0, transfiniteSet_zero]
  refine Subset.antisymm (blStep_subset g Set.univ) ?_
  intro y _
  refine ⟨mem_univ y, subset_closure (mem_iUnion₂.mpr ⟨y, mem_univ y, ?_⟩)⟩
  exact Dynamics.uniformlyRecurrentSet_subset_recurrentSet g
    (Dynamics.periodicPts_subset_uniformlyRecurrentSet g ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)

private def totallySimpleUnit : TotallySimpleSpace.{u} where
  space := ULift.{u} Unit
  top := inferInstance
  compact := Finite.compactSpace
  metrizable := by
    let _ : MetricSpace (ULift.{u} Unit) :=
      MetricSpace.induced (fun _ ↦ (0 : ℝ)) (fun a b _ ↦ Subsingleton.elim a b) inferInstance
    infer_instance
  homeo := Homeomorph.refl _
  base := ULift.up ()
  tot := isTotallySimple_of_subsingleton _ _

private lemma depthBL_totallySimpleUnit : depthBL (totallySimpleUnit.{u}).homeo = 0 := by
  have _ : Subsingleton (totallySimpleUnit.{u}).space :=
    inferInstanceAs (Subsingleton (ULift.{u} Unit))
  exact depthBL_eq_zero_of_subsingleton _

private noncomputable def totallySimpleAttach (s : TotallySimpleSpace.{u}) :
    TotallySimpleSpace.{u} :=
  have _ : Nonempty s.space := ⟨s.base⟩
  have _ : Countable s.space := s.tot.isSimple.countable
  have hct : IsChainTransitive s.homeo := s.tot.isSimple.isChainTransitive
  have hchain : ∃ x : ℤ → s.space, IsFullAsymptoticChain s.homeo x :=
    (isChainTransitive_iff_exists_isFullAsymptoticChain s.homeo).mp hct
  let x := Classical.choose hchain
  have hx : IsFullAsymptoticChain s.homeo x := Classical.choose_spec hchain
  { space := AttachmentSpace x
    top := inferInstance
    compact := inferInstance
    metrizable := inferInstance
    homeo := attachmentHomeo s.homeo hx.1
    base := attachmentEmbed x s.base
    tot := isTotallySimple_attachmentHomeo s.tot hx }

private lemma depthBL_totallySimpleAttach (s : TotallySimpleSpace.{u}) :
    depthBL (totallySimpleAttach s).homeo = 1 + depthBL s.homeo := by
  have _ : Nonempty s.space := ⟨s.base⟩
  have _ : Countable s.space := s.tot.isSimple.countable
  have hct : IsChainTransitive s.homeo := s.tot.isSimple.isChainTransitive
  have hchain : ∃ x : ℤ → s.space, IsFullAsymptoticChain s.homeo x :=
    (isChainTransitive_iff_exists_isFullAsymptoticChain s.homeo).mp hct
  let hx : IsFullAsymptoticChain s.homeo (Classical.choose hchain) := Classical.choose_spec hchain
  exact depthBL_attachmentHomeo_eq s.tot.isSimple.fix_base s.tot.isSimple.recurrentSet_eq hx

private noncomputable def totallySimpleStretch (s : TotallySimpleSpace.{u}) :
    TotallySimpleSpace.{u} :=
  let _ := Classical.propDecidable (Nontrivial s.space)
  if hnt : Nontrivial s.space then
    have _ : Nontrivial s.space := hnt
    have _ : Countable s.space := s.tot.isSimple.countable
    have hnot : ¬ IsOpen ({s.base} : Set s.space) :=
      s.tot.isSimple.not_isOpen_singleton_base_of_nontrivial
    let hpart := exists_clopenPartition_of_countable s.base hnot
    let P := Classical.choose hpart
    { space := StretchedSpace P
      top := inferInstance
      compact := inferInstance
      metrizable := inferInstance
      homeo := stretchedHomeo s.homeo s.tot.isSimple.fix_base P
      base := stretchedBase P
      tot := isTotallySimple_stretchedHomeo s.tot s.tot.isSimple.fix_base P }
  else
    { space := TrivialStretchedSpace s.base
      top := inferInstance
      compact := inferInstance
      metrizable := metrizableSpace_trivialStretchedSpace s.base
      homeo := trivialStretchedHomeo s.base
      base := trivialStretchedBase s.base
      tot := isTotallySimple_trivialStretchedHomeo s.base }

private lemma depthBL_totallySimpleStretch (s : TotallySimpleSpace.{u}) :
    depthBL (totallySimpleStretch s).homeo = depthBL s.homeo + 1 := by
  classical
  by_cases hnt : Nontrivial s.space
  · have heq : totallySimpleStretch s =
        (have _ : Nontrivial s.space := hnt
        have _ : Countable s.space := s.tot.isSimple.countable
        have hnot : ¬ IsOpen ({s.base} : Set s.space) :=
          s.tot.isSimple.not_isOpen_singleton_base_of_nontrivial
        let hpart := exists_clopenPartition_of_countable s.base hnot
        let P := Classical.choose hpart
        { space := StretchedSpace P
          top := inferInstance
          compact := inferInstance
          metrizable := inferInstance
          homeo := stretchedHomeo s.homeo s.tot.isSimple.fix_base P
          base := stretchedBase P
          tot := isTotallySimple_stretchedHomeo s.tot s.tot.isSimple.fix_base P }) := by
      dsimp only [totallySimpleStretch]
      exact dite_eq_left hnt
    rw [depthBL_congr_rec heq]
    have _ : Countable s.space := s.tot.isSimple.countable
    exact depthBL_stretchedHomeo_eq s.tot s.tot.isSimple.fix_base _
  · have heq : totallySimpleStretch s =
        { space := TrivialStretchedSpace s.base
          top := inferInstance
          compact := inferInstance
          metrizable := metrizableSpace_trivialStretchedSpace s.base
          homeo := trivialStretchedHomeo s.base
          base := trivialStretchedBase s.base
          tot := isTotallySimple_trivialStretchedHomeo s.base } := by
      dsimp only [totallySimpleStretch]
      exact dite_eq_right hnt
    rw [depthBL_congr_rec heq]
    have _ : Subsingleton s.space := not_nontrivial_iff_subsingleton.mp hnt
    rw [depthBL_trivialStretchedHomeo_eq, depthBL_eq_zero_of_subsingleton s.homeo, zero_add]

private noncomputable def totallySimpleUnion {I : Type u} [Countable I]
    (F : I → TotallySimpleSpace.{u}) : TotallySimpleSpace.{u} where
  space := PointedUnion (fun i ↦ (F i).space) (fun i ↦ (F i).base)
  top := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  homeo := pointedUnionHomeo (fun i ↦ (F i).homeo) (fun i ↦ (F i).tot.isSimple.fix_base)
  base := pointedBase
  tot := isTotallySimple_pointedUnionHomeo (fun i ↦ (F i).tot.isSimple.fix_base)
    (fun i ↦ (F i).tot)

private lemma depthBL_totallySimpleUnion {I : Type u} [Countable I]
    (F : I → TotallySimpleSpace.{u}) :
    depthBL (totallySimpleUnion F).homeo = ⨆ i : I, depthBL (F i).homeo :=
  depthBL_pointedUnionHomeo_eq (fun i ↦ (F i).homeo) (fun i ↦ (F i).tot.isSimple.fix_base)

end RecursionCombinators

section YHierarchy

/-- Recursive state package for the attachment-union hierarchy $(Y^\alpha, g^\alpha)$
(`eq3.06`). -/
noncomputable def ySpaceRec (α : Ordinal.{u}) : TotallySimpleSpace.{u} :=
  Ordinal.limitRecOn α totallySimpleUnit (fun _ s ↦ totallySimpleAttach s) fun o _ ih ↦
    if ho : o < (Cardinal.aleph 1).ord then
      have _ : Countable o.ToType :=
        Cardinal.countable_toType_of_lt_omega_one (Cardinal.ord_aleph 1 ▸ ho)
      totallySimpleUnion (fun i : o.ToType ↦ ih i.toOrd.1 i.toOrd.2)
    else totallySimpleUnit

private lemma ySpaceRec_zero : ySpaceRec.{u} 0 = totallySimpleUnit.{u} :=
  Ordinal.limitRecOn_zero _ _ _

private lemma ySpaceRec_add_one (α : Ordinal.{u}) :
    ySpaceRec.{u} (α + 1) = totallySimpleAttach (ySpaceRec.{u} α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma ySpaceRec_limit {o : Ordinal.{u}} (ho_lim : Order.IsSuccLimit o)
    (ho : o < (Cardinal.aleph 1).ord) :
    ySpaceRec.{u} o =
      @totallySimpleUnion.{u} o.ToType
        (Cardinal.countable_toType_of_lt_omega_one (Cardinal.ord_aleph 1 ▸ ho))
        (fun i : o.ToType ↦ ySpaceRec.{u} i.toOrd.1) := by
  rw [ySpaceRec, Ordinal.limitRecOn_limit _ _ _ _ ho_lim, dite_eq_left ho]
  rfl

/-- State space $Y^\alpha$ of the attachment-union hierarchy (`eq3.06`) for
$\alpha : \mathrm{Ordinal}$. -/
@[expose] noncomputable def ySpace (α : Ordinal.{u}) : Type u :=
  (ySpaceRec α).space

/-- Topology on `ySpace α`. -/
noncomputable instance instTopologicalSpaceYSpace (α : Ordinal.{u}) :
    TopologicalSpace (ySpace α) :=
  (ySpaceRec α).top

/-- Compactness of `ySpace α`. -/
instance instCompactSpaceYSpace (α : Ordinal.{u}) : CompactSpace (ySpace α) :=
  (ySpaceRec α).compact

/-- Metrizability of `ySpace α`. -/
instance instMetrizableSpaceYSpace (α : Ordinal.{u}) : MetrizableSpace (ySpace α) :=
  (ySpaceRec α).metrizable

/-- Homeomorphism $g^\alpha : Y^\alpha \simeqₜ Y^\alpha$ of the attachment-union hierarchy. -/
@[expose] noncomputable def yHomeo (α : Ordinal.{u}) : ySpace α ≃ₜ ySpace α :=
  (ySpaceRec α).homeo

/-- Distinguished basepoint of `ySpace α`. -/
@[expose] noncomputable def yBase (α : Ordinal.{u}) : ySpace α :=
  (ySpaceRec α).base

/-- Every system `(ySpace α, yHomeo α)` is totally simple with basepoint `yBase α`. -/
theorem isTotallySimple_yHomeo (α : Ordinal.{u}) :
    IsTotallySimple (yHomeo α) (yBase α) :=
  (ySpaceRec α).tot

/-- Basepoint fixation `yHomeo α (yBase α) = yBase α`. -/
theorem yHomeo_base (α : Ordinal.{u}) : yHomeo α (yBase α) = yBase α :=
  (isTotallySimple_yHomeo α).isSimple.fix_base

/-- For every finite ordinal $n : \mathbb{N}$, $\theta_{\mathrm{BL}}(Y^n, g^n) = n$. -/
theorem depthBL_yHomeo_nat (n : ℕ) : depthBL (yHomeo (n : Ordinal.{u})) = n := by
  induction n with
  | zero =>
    change depthBL (ySpaceRec.{u} 0).homeo = 0
    rw [depthBL_congr_rec ySpaceRec_zero]
    exact depthBL_totallySimpleUnit
  | succ n ih =>
    change depthBL (ySpaceRec.{u} ((n : Ordinal.{u}) + 1)).homeo = (n : Ordinal.{u}) + 1
    rw [depthBL_congr_rec (ySpaceRec_add_one (n : Ordinal.{u})), depthBL_totallySimpleAttach]
    change 1 + depthBL (yHomeo (n : Ordinal.{u})) = (n : Ordinal.{u}) + 1
    rw [ih, Nat.cast_add_one_comm]

/-- For every ordinal $\alpha < \omega$, $\theta_{\mathrm{BL}}(Y^\alpha, g^\alpha) = \alpha$. -/
theorem depthBL_yHomeo_of_lt_omega0 {α : Ordinal.{u}} (hα : α < ω) :
    depthBL (yHomeo α) = α := by
  rcases Ordinal.lt_omega0.mp hα with ⟨n, rfl⟩
  exact depthBL_yHomeo_nat n

/-- For every countable ordinal $\alpha \ge \omega$, $\theta_{\mathrm{BL}}(Y^\alpha, g^\alpha) =
\omega$. -/
theorem depthBL_yHomeo_of_omega0_le {α : Ordinal.{u}} (hω : ω ≤ α)
    (hα : α < (Cardinal.aleph 1).ord) : depthBL (yHomeo α) = ω := by
  induction α using Ordinal.limitRecOn with
  | zero => exact False.elim (not_lt_of_ge hω Ordinal.omega0_pos)
  | add_one γ ih =>
    have hωγ : ω ≤ γ := by
      by_contra hlt
      exact not_lt_of_ge hω (Ordinal.isSuccLimit_omega0.add_one_lt (not_le.mp hlt))
    have hγlt : γ < (Cardinal.aleph 1).ord := lt_trans (Order.lt_succ γ) hα
    change depthBL (ySpaceRec.{u} (γ + 1)).homeo = ω
    rw [depthBL_congr_rec (ySpaceRec_add_one γ), depthBL_totallySimpleAttach]
    change 1 + depthBL (yHomeo γ) = ω
    rw [ih hωγ hγlt, Ordinal.one_add_omega0]
  | limit γ hγ ih =>
    have _ : Countable γ.ToType :=
      Cardinal.countable_toType_of_lt_omega_one (Cardinal.ord_aleph 1 ▸ hα)
    have _ : Nonempty γ.ToType := Ordinal.nonempty_toType_iff.mpr hγ.bot_lt.ne'
    have hdep : depthBL (yHomeo γ) =
        ⨆ i : γ.ToType, depthBL (yHomeo i.toOrd.1) := by
      change depthBL (ySpaceRec.{u} γ).homeo = _
      rw [depthBL_congr_rec (ySpaceRec_limit hγ hα)]
      exact depthBL_totallySimpleUnion (fun i : γ.ToType ↦ ySpaceRec i.toOrd.1)
    rw [hdep]
    have hbdd : BddAbove (Set.range fun i : γ.ToType ↦ depthBL (yHomeo i.toOrd.1)) :=
      ⟨ω, by
        rintro _ ⟨i, rfl⟩
        dsimp only
        have hilt : i.toOrd.1 < γ := i.toOrd.2
        rcases lt_or_ge i.toOrd.1 ω with hlt | hge
        · rw [depthBL_yHomeo_of_lt_omega0 hlt]; exact hlt.le
        · rw [ih i.toOrd.1 hilt hge (hilt.trans hα)]⟩
    have hle : (⨆ i : γ.ToType, depthBL (yHomeo i.toOrd.1)) ≤ ω := by
      refine ciSup_le fun i ↦ ?_
      have hilt : i.toOrd.1 < γ := i.toOrd.2
      rcases lt_or_ge i.toOrd.1 ω with hlt | hge
      · rw [depthBL_yHomeo_of_lt_omega0 hlt]; exact hlt.le
      · rw [ih i.toOrd.1 hilt hge (hilt.trans hα)]
    have hge : ω ≤ ⨆ i : γ.ToType, depthBL (yHomeo i.toOrd.1) := by
      rcases hω.eq_or_lt with rfl | hωlt
      · refine Ordinal.omega0_le.mpr fun n ↦ ?_
        let i : (ω : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨n, Ordinal.natCast_lt_omega0 n⟩
        have hieq : (i.toOrd : Ordinal.{u}) = n := by
          simp [i]
        have hle_i : depthBL (yHomeo i.toOrd.1) ≤
            ⨆ j : (ω : Ordinal.{u}).ToType, depthBL (yHomeo j.toOrd.1) := le_ciSup hbdd i
        rw [hieq, depthBL_yHomeo_nat n] at hle_i
        exact hle_i
      · let i : γ.ToType := Ordinal.ToType.mk ⟨ω, hωlt⟩
        have hieq : (i.toOrd : Ordinal.{u}) = ω := by
          simp [i]
        have hle_i : depthBL (yHomeo i.toOrd.1) ≤
            ⨆ j : γ.ToType, depthBL (yHomeo j.toOrd.1) := le_ciSup hbdd i
        rw [hieq, ih ω hωlt le_rfl (hωlt.trans hα)] at hle_i
        exact hle_i
    exact le_antisymm hle hge

/-- At $\alpha = \omega$, $\theta_{\mathrm{BL}}(Y^\omega, g^\omega) = \omega$. -/
theorem depthBL_yHomeo_omega0 : depthBL (yHomeo (ω : Ordinal.{u})) = ω := by
  have hω_lt : (ω : Ordinal.{u}) < (Cardinal.aleph 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  exact depthBL_yHomeo_of_omega0_le le_rfl hω_lt

end YHierarchy

section XHierarchy

/-- Recursive state package for the stretched-suspension-union hierarchy $(X^\alpha, f^\alpha)$
(`eq3.07`). -/
noncomputable def xSpaceRec (α : Ordinal.{u}) : TotallySimpleSpace.{u} :=
  Ordinal.limitRecOn α totallySimpleUnit (fun _ s ↦ totallySimpleStretch s) fun o _ ih ↦
    if ho : o < (Cardinal.aleph 1).ord then
      have _ : Countable o.ToType :=
        Cardinal.countable_toType_of_lt_omega_one (Cardinal.ord_aleph 1 ▸ ho)
      totallySimpleUnion (fun i : o.ToType ↦ ih i.toOrd.1 i.toOrd.2)
    else totallySimpleUnit

private lemma xSpaceRec_zero : xSpaceRec.{u} 0 = totallySimpleUnit.{u} :=
  Ordinal.limitRecOn_zero _ _ _

private lemma xSpaceRec_add_one (α : Ordinal.{u}) :
    xSpaceRec.{u} (α + 1) = totallySimpleStretch (xSpaceRec.{u} α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma xSpaceRec_limit {o : Ordinal.{u}} (ho_lim : Order.IsSuccLimit o)
    (ho : o < (Cardinal.aleph 1).ord) :
    xSpaceRec.{u} o =
      @totallySimpleUnion.{u} o.ToType
        (Cardinal.countable_toType_of_lt_omega_one (Cardinal.ord_aleph 1 ▸ ho))
        (fun i : o.ToType ↦ xSpaceRec.{u} i.toOrd.1) := by
  rw [xSpaceRec, Ordinal.limitRecOn_limit _ _ _ _ ho_lim, dite_eq_left ho]
  rfl

/-- State space $X^\alpha$ of the stretched-suspension-union hierarchy (`eq3.07`) for
$\alpha : \mathrm{Ordinal}$. -/
@[expose] noncomputable def xSpace (α : Ordinal.{u}) : Type u :=
  (xSpaceRec α).space

/-- Topology on `xSpace α`. -/
noncomputable instance instTopologicalSpaceXSpace (α : Ordinal.{u}) :
    TopologicalSpace (xSpace α) :=
  (xSpaceRec α).top

/-- Compactness of `xSpace α`. -/
instance instCompactSpaceXSpace (α : Ordinal.{u}) : CompactSpace (xSpace α) :=
  (xSpaceRec α).compact

/-- Metrizability of `xSpace α`. -/
instance instMetrizableSpaceXSpace (α : Ordinal.{u}) : MetrizableSpace (xSpace α) :=
  (xSpaceRec α).metrizable

/-- Homeomorphism $f^\alpha : X^\alpha \simeqₜ X^\alpha$ of the stretched-suspension-union
hierarchy. -/
@[expose] noncomputable def xHomeo (α : Ordinal.{u}) : xSpace α ≃ₜ xSpace α :=
  (xSpaceRec α).homeo

/-- Distinguished basepoint of `xSpace α`. -/
@[expose] noncomputable def xBase (α : Ordinal.{u}) : xSpace α :=
  (xSpaceRec α).base

/-- Every system `(xSpace α, xHomeo α)` is totally simple with basepoint `xBase α`. -/
theorem isTotallySimple_xHomeo (α : Ordinal.{u}) :
    IsTotallySimple (xHomeo α) (xBase α) :=
  (xSpaceRec α).tot

/-- Basepoint fixation `xHomeo α (xBase α) = xBase α`. -/
theorem xHomeo_base (α : Ordinal.{u}) : xHomeo α (xBase α) = xBase α :=
  (isTotallySimple_xHomeo α).isSimple.fix_base

/-- For every countable ordinal $\alpha < \omega_1$,
$\theta_{\mathrm{BL}}(X^\alpha, f^\alpha) = \alpha$. -/
theorem depthBL_xHomeo_eq {α : Ordinal.{u}} (hα : α < (Cardinal.aleph 1).ord) :
    depthBL (xHomeo α) = α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    change depthBL (xSpaceRec.{u} 0).homeo = 0
    rw [depthBL_congr_rec xSpaceRec_zero]
    exact depthBL_totallySimpleUnit
  | add_one γ ih =>
    change depthBL (xSpaceRec.{u} (γ + 1)).homeo = γ + 1
    rw [depthBL_congr_rec (xSpaceRec_add_one γ), depthBL_totallySimpleStretch]
    change depthBL (xHomeo γ) + 1 = γ + 1
    rw [ih (lt_trans (Order.lt_succ γ) hα)]
  | limit γ hγ ih =>
    have _ : Countable γ.ToType :=
      Cardinal.countable_toType_of_lt_omega_one (Cardinal.ord_aleph 1 ▸ hα)
    have _ : Nonempty γ.ToType := Ordinal.nonempty_toType_iff.mpr hγ.bot_lt.ne'
    have hdep : depthBL (xHomeo γ) =
        ⨆ i : γ.ToType, depthBL (xHomeo i.toOrd.1) := by
      change depthBL (xSpaceRec.{u} γ).homeo = _
      rw [depthBL_congr_rec (xSpaceRec_limit hγ hα)]
      exact depthBL_totallySimpleUnion (fun i : γ.ToType ↦ xSpaceRec i.toOrd.1)
    rw [hdep]
    have hcongr : ∀ i : γ.ToType, depthBL (xHomeo i.toOrd.1) = i.toOrd.1 := fun i ↦
      ih i.toOrd.1 i.toOrd.2 (i.toOrd.2.trans hα)
    simp_rw [hcongr]
    have hbdd : BddAbove (Set.range fun i : γ.ToType ↦ (i.toOrd : Ordinal.{u})) :=
      ⟨γ, by rintro _ ⟨i, rfl⟩; exact i.toOrd.2.le⟩
    have hle : (⨆ i : γ.ToType, (i.toOrd : Ordinal.{u})) ≤ γ :=
      ciSup_le fun i ↦ i.toOrd.2.le
    have hge : γ ≤ ⨆ i : γ.ToType, (i.toOrd : Ordinal.{u}) := by
      by_contra hlt
      have hsucc : (⨆ i : γ.ToType, (i.toOrd : Ordinal.{u})) + 1 < γ :=
        hγ.add_one_lt (not_le.mp hlt)
      let i : γ.ToType :=
        Ordinal.ToType.mk ⟨(⨆ j : γ.ToType, (j.toOrd : Ordinal.{u})) + 1, hsucc⟩
      have hieq : (i.toOrd : Ordinal.{u}) = (⨆ j : γ.ToType, (j.toOrd : Ordinal.{u})) + 1 := by
        simp [i]
      have hle_i := le_ciSup hbdd i
      rw [hieq] at hle_i
      exact not_lt_of_ge hle_i (Order.lt_succ _)
    exact le_antisymm hle hge

/-- All four depth invariants of $(X^\theta, f^\theta)$ (`eq3.08`) for countable
$\theta < \omega_1$: $\theta_{\mathrm{BL}} = \theta_{\mathrm{BL}\pm} = \theta_{\mathrm{BN}} =
\theta$ and $\theta_{\mathrm{CB}} = \theta + 1$. -/
theorem depths_xHomeo_eq {θ : Ordinal.{u}} (hθ : θ < (Cardinal.aleph 1).ord) :
    depthBL (xHomeo θ) = θ ∧
      depthBLPM (xHomeo θ) = θ ∧
      depthBN (xHomeo θ) = θ ∧
      depthCB (xSpace θ) = θ + 1 := by
  have hbl : depthBL (xHomeo θ) = θ := depthBL_xHomeo_eq hθ
  have heqs := (isTotallySimple_xHomeo θ).depth_eqs
  refine ⟨hbl, ?_, ?_, ?_⟩
  · rw [← heqs.1, hbl]
  · rw [← heqs.2.1, hbl]
  · rw [heqs.2.2, hbl]

end XHierarchy

section MainTheorem

/-- **Realizing Arbitrary Depth (`theo0.02`)**: for every countable ordinal $\theta < \omega_1$,
there exists a dynamical system $(X, f)$ on a compact metrizable space $X$ with fixed basepoint
$e \in X$ such that $(X, f)$ is totally simple, every stage $(X_\alpha, f|_{X_\alpha})$ for
$\alpha < \theta$ is a nontrivial simple system, $X_\theta = \{e\}$, and
$\theta = \theta_{\mathrm{BN}}(X, f) = \theta_{\mathrm{BL}\pm}(X, f) = \theta_{\mathrm{BL}}(X, f)$
while $\theta_{\mathrm{CB}}(X) = \theta + 1$. -/
theorem realize_arbitrary_depth {θ : Ordinal.{u}} (hθ : θ < (Cardinal.aleph 1).ord) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (f : X ≃ₜ X) (e : X),
      IsTotallySimple f e ∧
        (∀ α < θ, ∃ (h : IsClosedInvariant f (transfiniteBL f α))
          (he : e ∈ transfiniteBL f α),
          Nontrivial (transfiniteBL f α) ∧ IsSimple (restrictHomeo f h.2) ⟨e, he⟩) ∧
        transfiniteBL f θ = {e} ∧
        depthBL f = θ ∧ depthBLPM f = θ ∧ depthBN f = θ ∧ depthCB X = θ + 1 := by
  refine ⟨xSpace θ, inferInstance, inferInstance, inferInstance, xHomeo θ, xBase θ,
    isTotallySimple_xHomeo θ, ?_, ?_, depths_xHomeo_eq hθ⟩
  · intro α hα
    have hS := isClosedInvariant_transfiniteBL (xHomeo θ) α
    have heS := mem_transfiniteBL_of_isFixedPt (xHomeo_base θ) α
    have hα_lt : α < depthBL (xHomeo θ) := (depthBL_xHomeo_eq hθ).symm ▸ hα
    exact ⟨hS, heS, (isTotallySimple_xHomeo θ).nontrivial_transfiniteBL_of_lt hα_lt,
      (isTotallySimple_xHomeo θ).isSimple_restrict α hS heS⟩
  · have hbl := (isTotallySimple_xHomeo θ).transfiniteBL_depthBL.1
    rwa [depthBL_xHomeo_eq hθ] at hbl

/-- Equivalent formulation of `realize_arbitrary_depth` parameterized by `θ.card ≤ ℵ₀`. -/
theorem realize_arbitrary_depth_of_card_le {θ : Ordinal.{u}} (hθ : θ.card ≤ Cardinal.aleph0) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
      (f : X ≃ₜ X) (e : X),
      IsTotallySimple f e ∧
        (∀ α < θ, ∃ (h : IsClosedInvariant f (transfiniteBL f α))
          (he : e ∈ transfiniteBL f α),
          Nontrivial (transfiniteBL f α) ∧ IsSimple (restrictHomeo f h.2) ⟨e, he⟩) ∧
        transfiniteBL f θ = {e} ∧
        depthBL f = θ ∧ depthBLPM f = θ ∧ depthBN f = θ ∧ depthCB X = θ + 1 := by
  have hθ' : θ < (Cardinal.aleph 1).ord := by
    rw [Cardinal.ord_aleph, ← zero_add (1 : Ordinal)]
    exact (Ordinal.card_le_aleph_iff (y := 0)).mp (Cardinal.aleph_zero.symm ▸ hθ)
  exact realize_arbitrary_depth hθ'

end MainTheorem

end Papers.arxiv_2606_01499
