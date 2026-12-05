module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2606_05520.Extensions

import Mathlib.Tactic.Abel

/-!
# Factor-System Classification and Second Cohomology of Linear Cycle Sets

This module formalizes the converse characterization of built extensions, the equivalence criterion
via normalized $1$-cochains, surjectivity onto $\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$, and
the second cohomology group $\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I)$ with its canonical
bijection $\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I) \simeq
\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$ from Subsections 1.3--1.4 of `arXiv:2606.05520v1`.
All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.isAdmissibleAction_and_isFactorSystem_of_builtExtension`,
  `Papers.arxiv_2606_05520.builtExtension_equiv_iff`,
  `Papers.arxiv_2606_05520.Extension.exists_builtExtension_equiv`: converse characterization of
  $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$, equivalence criterion via normalized
  $1$-cochains, and surjectivity onto $\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$.
- `Papers.arxiv_2606_05520.Cochain1`, `Papers.arxiv_2606_05520.Cochain2`,
  `Papers.arxiv_2606_05520.Cocycle2`, `Papers.arxiv_2606_05520.coboundary1Cochain2`,
  `Papers.arxiv_2606_05520.coboundary1Hom`, `Papers.arxiv_2606_05520.H2`,
  `Papers.arxiv_2606_05520.H2.mk`, `Papers.arxiv_2606_05520.h2EquivExt`: normalized cochains,
  $2$-cocycles, coboundaries, the second cohomology group
  $\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I)$, and its canonical bijection with
  $\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$.

## Source correspondence

- Subsection 1.3 (`lines 382--416`, equations `(1.5)--(1.8)`):
  `isAdmissibleAction_and_isFactorSystem_of_builtExtension`, `builtExtension_equiv_iff`,
  `Extension.exists_builtExtension_equiv`.
- Subsection 1.4 (`lines 417--424`): `Cochain1`, `Cochain2`, `Cocycle2`, `coboundary1Hom`,
  `H2`, `h2EquivExt`.
-/

public section

namespace Papers.arxiv_2606_05520

open LeftBrace (LinearCycleSet TrivialLinearCycleSet LinearCycleSetHom LinearCycleSetEquiv)

universe u v

private lemma eq_of_sub_eq_cohom {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : c = d) (hab : a - b = c - d) : a = b := by
  rw [h, sub_self] at hab
  exact sub_eq_zero.mp hab

private lemma eq_of_sub_eq₂ {G : Type*} [AddCommGroup G] {a b c₁ d₁ c₂ d₂ : G}
    (h₁ : c₁ = d₁) (h₂ : c₂ = d₂) (hab : a - b = (c₁ + c₂) - (d₁ + d₂)) : a = b := by
  rw [h₁, h₂, sub_self] at hab
  exact sub_eq_zero.mp hab

section BuiltExtensionClassification

variable {I : Type u} {H : Type v} [AddCommGroup I] [LinearCycleSet H]

/-- Converse characterization of built extensions: if `BuiltExtCarrier I H` carries a
`LinearCycleSet` structure with zero `(0, 0)`, addition `builtAdd β`, and cycle product
`builtLcdot actH actI f` forming an extension of $H$ by `TrivialLinearCycleSet I` via
$\iota(y) = (y, 0)$ and $\pi(y, h) = h$ with induced actions $(\blackdiamond, \Yleft)$, then
`(actH, actI)` is an admissible action pair and `(β, f)` is a factor system. -/
theorem isAdmissibleAction_and_isFactorSystem_of_builtExtension
    {actH : H → I → I} {actI : I → H → I} {β f : H → H → I}
    (E : Extension (TrivialLinearCycleSet I) H)
    (hB : E.B = BuiltExtCarrier I H)
    (hZero : hB ▸ (0 : E.B) = builtZero)
    (hAdd : ∀ p q : E.B, hB ▸ (p + q) = builtAdd β (hB ▸ p) (hB ▸ q))
    (hLcdot : ∀ p q : E.B,
      hB ▸ LinearCycleSet.lcdot p q = builtLcdot actH actI f (hB ▸ p) (hB ▸ q))
    (hIota : ∀ y : TrivialLinearCycleSet I, hB ▸ E.ι y = ⟨y.toAdd, 0⟩)
    (hPi : ∀ p : E.B, E.π p = (hB ▸ p).snd)
    (hInd : E.HasInducedActions (liftActH actH) (liftActI actI)) :
    IsAdmissibleAction actH actI ∧ IsFactorSystem actH actI β f := by
  rcases E with @⟨B, instB, ι, π, hι_inj, hπ_surj, hexact⟩
  dsimp only at hB hZero hAdd hLcdot hIota hPi hInd
  subst hB
  dsimp only at hZero hAdd hLcdot hIota hPi
  have hβ0_l : ∀ l : H, β 0 l = 0 := fun l ↦ by
    have h1 : (0 : BuiltExtCarrier I H) + ⟨0, l⟩ = ⟨0, l⟩ := zero_add _
    rw [hAdd, hZero] at h1
    simpa [builtAdd_apply] using congrArg BuiltExtCarrier.fst h1
  have hβ0_r : ∀ h : H, β h 0 = 0 := fun h ↦ by
    have h1 : (⟨0, h⟩ : BuiltExtCarrier I H) + 0 = ⟨0, h⟩ := add_zero _
    rw [hAdd, hZero] at h1
    simpa [builtAdd_apply] using congrArg BuiltExtCarrier.fst h1
  have hβ_comm : ∀ h l : H, β h l = β l h := fun h l ↦ by
    have h1 : (⟨0, h⟩ : BuiltExtCarrier I H) + ⟨0, l⟩ = ⟨0, l⟩ + ⟨0, h⟩ := add_comm _ _
    rw [hAdd, hAdd] at h1
    simpa [builtAdd_apply] using congrArg BuiltExtCarrier.fst h1
  have hβ_assoc : ∀ h l m : H, β h l + β (h + l) m = β l m + β h (l + m) := fun h l m ↦ by
    have h1 : ((⟨0, h⟩ : BuiltExtCarrier I H) + ⟨0, l⟩) + ⟨0, m⟩ =
        ⟨0, h⟩ + (⟨0, l⟩ + ⟨0, m⟩) := add_assoc _ _ _
    rw [hAdd, hAdd, hAdd, hAdd] at h1
    simpa [builtAdd_apply] using congrArg BuiltExtCarrier.fst h1
  let s : H → BuiltExtCarrier I H := fun h ↦ ⟨0, h⟩
  have hs_norm : Extension.IsNormalizedSection
      (@Extension.mk _ _ _ _ (BuiltExtCarrier I H) instB ι π hι_inj hπ_surj hexact) s :=
    Extension.isNormalizedSection_iff.mpr ⟨fun h ↦ hPi ⟨0, h⟩, hZero.symm⟩
  have hs0 : s 0 = 0 := hZero.symm
  obtain ⟨hsH, hsI⟩ := Extension.hasInducedActions_iff.mp hInd s hs_norm
  have h_zero_actH : ∀ y : I, actH 0 y = y := fun y ↦ by
    have h1 := hsH 0 (TrivialLinearCycleSet.ofAdd y)
    rw [hs0, LinearCycleSet.zero_lcdot, hIota, hIota] at h1
    exact (congrArg BuiltExtCarrier.fst h1).symm
  have h_actH_zero : ∀ h : H, actH h 0 = 0 := fun h ↦ by
    have h1 := hsH h 0
    rw [map_zero, LinearCycleSet.lcdot_zero, hZero, hIota] at h1
    exact (congrArg BuiltExtCarrier.fst h1).symm
  have h_zero_actI : ∀ h : H, actI 0 h = 0 := fun h ↦ by
    have h1 := hsI 0 h
    rw [map_zero, LinearCycleSet.zero_lcdot, sub_self, hZero, hIota] at h1
    exact (congrArg BuiltExtCarrier.fst h1).symm
  have h_actI_zero_r : ∀ y : I, actI y 0 = 0 := fun y ↦ by
    have h1 := hsI (TrivialLinearCycleSet.ofAdd y) 0
    rw [hs0, LinearCycleSet.lcdot_zero, sub_zero, hZero, hIota] at h1
    exact (congrArg BuiltExtCarrier.fst h1).symm
  have hf0_r : ∀ h : H, f h 0 = 0 := fun h ↦ by
    have h1 : LinearCycleSet.lcdot (⟨0, h⟩ : BuiltExtCarrier I H) 0 = 0 :=
      LinearCycleSet.lcdot_zero _
    rw [hZero, hLcdot] at h1
    simpa [builtLcdot_apply, h_actH_zero, h_zero_actI] using congrArg BuiltExtCarrier.fst h1
  have hf0_l : ∀ l : H, f 0 l = 0 := fun l ↦ by
    have h1 : LinearCycleSet.lcdot (0 : BuiltExtCarrier I H) ⟨0, l⟩ = ⟨0, l⟩ :=
      LinearCycleSet.zero_lcdot _
    rw [hZero, hLcdot] at h1
    simpa [builtLcdot_apply, h_actH_zero, h_zero_actI] using congrArg BuiltExtCarrier.fst h1
  have h_bij_actH : ∀ h : H, Function.Bijective (actH h) := fun h ↦ by
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
    · have h1 : LinearCycleSet.lcdot (⟨0, h⟩ : BuiltExtCarrier I H) ⟨z₁, 0⟩ =
          LinearCycleSet.lcdot (⟨0, h⟩ : BuiltExtCarrier I H) ⟨z₂, 0⟩ := by
        rw [hLcdot, hLcdot]; simp [builtLcdot_apply, hz]
      exact congrArg BuiltExtCarrier.fst ((LinearCycleSet.bijective_lcdot ⟨0, h⟩).injective h1)
    · obtain ⟨⟨z, l⟩, hzl⟩ := (LinearCycleSet.bijective_lcdot (⟨0, h⟩ : BuiltExtCarrier I H)).2
        ⟨w, 0⟩
      rw [hLcdot] at hzl
      have hl0 : l = 0 := (LinearCycleSet.bijective_lcdot h).injective
        (by simpa [builtLcdot_apply] using congrArg BuiltExtCarrier.snd hzl)
      subst hl0
      have hw : actH h z = w := by
        simpa [builtLcdot_apply, hf0_r, h_actH_zero, h_zero_actI] using
          congrArg BuiltExtCarrier.fst hzl
      exact ⟨z, hw⟩
  have hlcdot_add_eq : ∀ y : I, ∀ h : H, ∀ z₁ z₂ : I, ∀ l₁ l₂ : H,
      actH h (z₁ + z₂ + β l₁ l₂) + f h (l₁ + l₂) +
          actI (actH h y) (LinearCycleSet.lcdot h (l₁ + l₂)) =
        actH h z₁ + f h l₁ + actI (actH h y) (LinearCycleSet.lcdot h l₁) +
          (actH h z₂ + f h l₂ + actI (actH h y) (LinearCycleSet.lcdot h l₂)) +
          β (LinearCycleSet.lcdot h l₁) (LinearCycleSet.lcdot h l₂) := fun y h z₁ z₂ l₁ l₂ ↦ by
    have h1 := LinearCycleSet.lcdot_add (⟨y, h⟩ : BuiltExtCarrier I H) ⟨z₁, l₁⟩ ⟨z₂, l₂⟩
    rw [hAdd, hLcdot, hLcdot, hLcdot, hAdd] at h1
    exact congrArg BuiltExtCarrier.fst h1
  have h_actH_add : ∀ h : H, ∀ z₁ z₂ : I, actH h (z₁ + z₂) = actH h z₁ + actH h z₂ :=
    fun h z₁ z₂ ↦ by
      simpa [hβ0_l, hf0_r, h_actH_zero, h_zero_actI] using hlcdot_add_eq 0 h z₁ z₂ 0 0
  have h_lcdot_add_compat : ∀ h l₁ l₂ : H,
      actH h (β l₁ l₂) + f h (l₁ + l₂) =
        f h l₁ + f h l₂ + β (LinearCycleSet.lcdot h l₁) (LinearCycleSet.lcdot h l₂) :=
    fun h l₁ l₂ ↦ by simpa [h_actH_zero, h_zero_actI] using hlcdot_add_eq 0 h 0 0 l₁ l₂
  have h_actI_add : ∀ y : I, ∀ l₁ l₂ : H, actI y (l₁ + l₂) = actI y l₁ + actI y l₂ := by
    intro y l₁ l₂
    have h1 := hlcdot_add_eq y 0 0 0 l₁ l₂
    simp only [zero_add, h_zero_actH, hf0_l, LinearCycleSet.zero_lcdot] at h1
    exact eq_of_sub_eq_cohom h1 (by abel)
  have hadd_lcdot_eq : ∀ y₁ y₂ z : I, ∀ h₁ h₂ l : H,
      actH (h₁ + h₂) z + f (h₁ + h₂) l +
          actI (actH (h₁ + h₂) (y₁ + y₂ + β h₁ h₂)) (LinearCycleSet.lcdot (h₁ + h₂) l) =
        actH (LinearCycleSet.lcdot h₁ h₂)
            (actH h₁ z + f h₁ l + actI (actH h₁ y₁) (LinearCycleSet.lcdot h₁ l)) +
          f (LinearCycleSet.lcdot h₁ h₂) (LinearCycleSet.lcdot h₁ l) +
          actI (actH (LinearCycleSet.lcdot h₁ h₂)
            (actH h₁ y₂ + f h₁ h₂ + actI (actH h₁ y₁) (LinearCycleSet.lcdot h₁ h₂)))
            (LinearCycleSet.lcdot (h₁ + h₂) l) := fun y₁ y₂ z h₁ h₂ l ↦ by
    have h1 := LinearCycleSet.add_lcdot (⟨y₁, h₁⟩ : BuiltExtCarrier I H) ⟨y₂, h₂⟩ ⟨z, l⟩
    rw [hAdd, hLcdot, hLcdot, hLcdot, hLcdot] at h1
    simpa [builtLcdot_apply, LinearCycleSet.add_lcdot] using congrArg BuiltExtCarrier.fst h1
  have h_add_lcdot_compat : ∀ h₁ h₂ l : H,
      f (h₁ + h₂) l + actI (actH (h₁ + h₂) (β h₁ h₂)) (LinearCycleSet.lcdot (h₁ + h₂) l) =
        actH (LinearCycleSet.lcdot h₁ h₂) (f h₁ l) +
          f (LinearCycleSet.lcdot h₁ h₂) (LinearCycleSet.lcdot h₁ l) +
          actI (actH (LinearCycleSet.lcdot h₁ h₂) (f h₁ h₂))
            (LinearCycleSet.lcdot (h₁ + h₂) l) :=
    fun h₁ h₂ l ↦ by simpa [h_actH_zero, h_zero_actI] using hadd_lcdot_eq 0 0 0 h₁ h₂ l
  have h_add_actH : ∀ h₁ h₂ : H, ∀ z : I,
      actH (h₁ + h₂) z = actH (LinearCycleSet.lcdot h₁ h₂) (actH h₁ z) :=
    fun h₁ h₂ z ↦ by simpa [hf0_r, h_actH_zero, h_actI_zero_r] using hadd_lcdot_eq 0 0 z h₁ h₂ 0
  have h_add_actI : ∀ y₁ y₂ : I, ∀ l : H, actI (y₁ + y₂) l = actI y₁ l + actI y₂ l :=
    fun y₁ y₂ l ↦ by
      simpa [hβ0_l, hf0_l, h_zero_actH, h_actH_zero, h_actI_zero_r] using
        hadd_lcdot_eq y₁ y₂ 0 0 0 l
  have h_actI_lcdot : ∀ m n : H, ∀ w : I,
      actI (actH m w) (LinearCycleSet.lcdot m n) =
        actH m (actI w n) + actI (actH m (actI w m)) (LinearCycleSet.lcdot m n) := by
    intro m n w
    have h1 := hadd_lcdot_eq w 0 0 0 m n
    simp only [zero_add, add_zero, hβ0_l, hf0_l, h_zero_actH, h_actH_zero,
      LinearCycleSet.zero_lcdot] at h1
    exact eq_of_sub_eq_cohom h1 (by abel)
  exact ⟨⟨h_zero_actH, h_actH_add, h_bij_actH, h_add_actH, h_actI_zero_r, h_zero_actI,
    h_add_actI, h_actI_add, h_actI_lcdot⟩,
    ⟨hβ0_r, hβ0_l, hf0_r, hf0_l, hβ_comm, hβ_assoc, h_lcdot_add_compat, h_add_lcdot_compat⟩⟩

/-- Equivalence criterion for built extensions: two extensions
$I \times_{\beta, f}^{\blackdiamond, \Yleft} H$ and
$I \times_{\beta', f'}^{\blackdiamond, \Yleft} H$ are equivalent if and only if there exists a
normalized map $\varphi : H \to I$ ($\varphi(0) = 0$) satisfying the group and cycle coboundary
identities. -/
theorem builtExtension_equiv_iff
    {actH : H → I → I} {actI : I → H → I} {β f β' f' : H → H → I}
    (hAct : IsAdmissibleAction actH actI)
    (hFS : IsFactorSystem actH actI β f)
    (hFS' : IsFactorSystem actH actI β' f') :
    (builtExtension hAct hFS).Equiv (builtExtension hAct hFS') ↔
      ∃ φ : H → I, φ 0 = 0 ∧
        (∀ h l : H, φ h - φ (h + l) + φ l = β h l - β' h l) ∧
        (∀ h l : H, φ (LinearCycleSet.lcdot h l) + f h l =
          actH h (φ l) + f' h l +
            actI (actH h (φ h)) (LinearCycleSet.lcdot h l)) := by
  let E := builtExtension hAct hFS
  let E' := builtExtension hAct hFS'
  rw [Extension.equiv_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ, hπ, hι⟩
    let φ : H → I := fun h ↦ (Φ ⟨0, h⟩).fst
    have hφ0 : φ 0 = 0 := congrArg BuiltExtCarrier.fst (map_zero Φ)
    have hΦ_snd : ∀ p : BuiltExtCarrier I H, (Φ p).snd = p.snd := fun p ↦
      congrArg (fun g : LinearCycleSetHom E.B H ↦ g p) hπ
    have hΦ_ι : ∀ y : I, Φ ⟨y, 0⟩ = ⟨y, 0⟩ := fun y ↦
      congrArg (fun g : LinearCycleSetHom (TrivialLinearCycleSet I) E'.B ↦
        g (TrivialLinearCycleSet.ofAdd y)) hι
    have hΦ_add : ∀ p q : BuiltExtCarrier I H,
        Φ (builtAdd β p q) = builtAdd β' (Φ p) (Φ q) := fun p q ↦ Φ.map_add' p q
    have hΦ_lcdot : ∀ p q : BuiltExtCarrier I H,
        Φ (builtLcdot actH actI f p q) = builtLcdot actH actI f' (Φ p) (Φ q) :=
      fun p q ↦ Φ.map_lcdot' p q
    have hΦ_eq : ∀ y : I, ∀ h : H, Φ ⟨y, h⟩ = ⟨y + φ h, h⟩ := fun y h ↦ by
      have hp : (⟨y, h⟩ : BuiltExtCarrier I H) = builtAdd β ⟨y, 0⟩ ⟨0, h⟩ := BuiltExtCarrier.ext
        (by simp [builtAdd_apply, hFS.zero_β h]) (zero_add h).symm
      rw [hp, hΦ_add, hΦ_ι y]
      have hwh : Φ ⟨0, h⟩ = ⟨φ h, h⟩ := BuiltExtCarrier.ext rfl (hΦ_snd ⟨0, h⟩)
      rw [hwh]
      exact BuiltExtCarrier.ext
        (by simp [builtAdd_apply, hFS'.zero_β h]) (zero_add h)
    refine ⟨φ, hφ0, fun h l ↦ ?_, fun h l ↦ ?_⟩
    · have hadd := hΦ_add ⟨0, h⟩ ⟨0, l⟩
      have hlhs : Φ (builtAdd β ⟨0, h⟩ ⟨0, l⟩) = ⟨β h l + φ (h + l), h + l⟩ := by
        simp only [builtAdd_apply, zero_add]
        exact hΦ_eq (β h l) (h + l)
      have hrhs : builtAdd β' (Φ ⟨0, h⟩) (Φ ⟨0, l⟩) = ⟨φ h + φ l + β' h l, h + l⟩ := by
        rw [hΦ_eq 0 h, hΦ_eq 0 l]
        simp [builtAdd_apply]
      rw [hlhs, hrhs] at hadd
      have hfst : φ h + φ l + β' h l = β h l + φ (h + l) :=
        (congrArg BuiltExtCarrier.fst hadd).symm
      exact eq_of_sub_eq_cohom hfst (by abel)
    · have hlcdot := hΦ_lcdot ⟨0, h⟩ ⟨0, l⟩
      have hlhs : Φ (builtLcdot actH actI f ⟨0, h⟩ ⟨0, l⟩) =
          ⟨f h l + φ (LinearCycleSet.lcdot h l), LinearCycleSet.lcdot h l⟩ := by
        simp only [builtLcdot_apply, hAct.actH_zero, hAct.zero_actI, zero_add, add_zero]
        exact hΦ_eq (f h l) (LinearCycleSet.lcdot h l)
      have hrhs : builtLcdot actH actI f' (Φ ⟨0, h⟩) (Φ ⟨0, l⟩) =
          ⟨actH h (φ l) + f' h l + actI (actH h (φ h)) (LinearCycleSet.lcdot h l),
            LinearCycleSet.lcdot h l⟩ := by
        rw [hΦ_eq 0 h, hΦ_eq 0 l, zero_add, zero_add]
        rfl
      rw [hlhs, hrhs] at hlcdot
      exact (add_comm (φ (LinearCycleSet.lcdot h l)) (f h l)).trans
        (congrArg BuiltExtCarrier.fst hlcdot)
  · rintro ⟨φ, hφ0, hβ_eq, hf_eq⟩
    let Φ : LinearCycleSetHom E.B E'.B :=
      { toFun := fun p ↦ ⟨p.fst + φ p.snd, p.snd⟩
        map_zero' := BuiltExtCarrier.ext (by change (0 : I) + φ 0 = 0; rw [hφ0, add_zero]) rfl
        map_add' := fun p q ↦ BuiltExtCarrier.ext (by
          change p.fst + q.fst + β p.snd q.snd + φ (p.snd + q.snd) =
            (p.fst + φ p.snd) + (q.fst + φ q.snd) + β' p.snd q.snd
          exact eq_of_sub_eq_cohom (hβ_eq p.snd q.snd).symm (by abel)) rfl
        map_lcdot' := fun p q ↦ BuiltExtCarrier.ext (by
          change actH p.snd q.fst + f p.snd q.snd +
              actI (actH p.snd p.fst) (LinearCycleSet.lcdot p.snd q.snd) +
              φ (LinearCycleSet.lcdot p.snd q.snd) =
            actH p.snd (q.fst + φ q.snd) + f' p.snd q.snd +
              actI (actH p.snd (p.fst + φ p.snd)) (LinearCycleSet.lcdot p.snd q.snd)
          rw [hAct.actH_add, hAct.actH_add, hAct.add_actI]
          exact eq_of_sub_eq_cohom (hf_eq p.snd q.snd) (by abel)) rfl }
    refine ⟨Φ, LinearCycleSetHom.ext fun _ ↦ rfl, LinearCycleSetHom.ext fun y ↦ ?_⟩
    exact BuiltExtCarrier.ext (by change y.toAdd + φ 0 = y.toAdd; rw [hφ0, add_zero]) rfl

/-- Every extension $E$ of $H$ by `TrivialLinearCycleSet I` with induced actions `(actH, actI)`
implies `IsAdmissibleAction actH actI` and is equivalent to `builtExtension hAct hFS` for some
factor system `(β, f)`. -/
theorem Extension.exists_builtExtension_equiv
    {actH : H → I → I} {actI : I → H → I}
    (E : Extension (TrivialLinearCycleSet I) H)
    (hE : E.HasInducedActions (liftActH actH) (liftActI actI)) :
    ∃ (hAct : IsAdmissibleAction actH actI) (β f : H → H → I)
      (hFS : IsFactorSystem actH actI β f),
      E.Equiv (builtExtension hAct hFS) := by
  obtain ⟨s, hs⟩ := E.exists_isNormalizedSection
  obtain ⟨hs_pi, hs_zero⟩ := Extension.isNormalizedSection_iff.mp hs
  obtain ⟨bfLifted, ⟨hbf_add, hbf_lcdot⟩, _⟩ :=
    E.existsUnique_section_factors TrivialLinearCycleSet.isTrivial hE hs
  let β : H → H → I := fun h l ↦ (bfLifted.1 h l).toAdd
  let f : H → H → I := fun h l ↦ (bfLifted.2 h l).toAdd
  let toB : BuiltExtCarrier I H → E.B := fun p ↦ E.ι (TrivialLinearCycleSet.ofAdd p.fst) + s p.snd
  have hbij_toB : Function.Bijective toB := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨_, _, huniq⟩ := E.existsUnique_decomp hs (toB p₁)
      have hprod := (huniq (TrivialLinearCycleSet.ofAdd p₂.fst, p₂.snd) hp).trans
        (huniq (TrivialLinearCycleSet.ofAdd p₁.fst, p₁.snd) rfl).symm
      exact BuiltExtCarrier.ext
        (congrArg TrivialLinearCycleSet.toAdd (congrArg Prod.fst hprod)).symm
        (congrArg Prod.snd hprod).symm
    · obtain ⟨⟨y, h⟩, hb, _⟩ := E.existsUnique_decomp hs b
      exact ⟨⟨y.toAdd, h⟩, hb.symm⟩
  let e : BuiltExtCarrier I H ≃ E.B := Equiv.ofBijective toB hbij_toB
  have he_zero : e builtZero = 0 := by
    change E.ι (TrivialLinearCycleSet.ofAdd 0) + s 0 = 0
    rw [hs_zero, add_zero]
    exact map_zero E.ι
  have he_add : ∀ p q : BuiltExtCarrier I H, e (builtAdd β p q) = e p + e q := fun p q ↦
    (hbf_add (TrivialLinearCycleSet.ofAdd p.fst) (TrivialLinearCycleSet.ofAdd q.fst)
      p.snd q.snd).symm
  have he_lcdot : ∀ p q : BuiltExtCarrier I H,
      e (builtLcdot actH actI f p q) = LinearCycleSet.lcdot (e p) (e q) := fun p q ↦
    (hbf_lcdot (TrivialLinearCycleSet.ofAdd p.fst) (TrivialLinearCycleSet.ofAdd q.fst)
      p.snd q.snd).symm
  let negBuilt : BuiltExtCarrier I H → BuiltExtCarrier I H := fun p ↦ e.symm (-e p)
  let nsmulBuilt := @nsmulRec (BuiltExtCarrier I H) ⟨builtZero⟩ ⟨builtAdd β⟩
  let grpBuilt : AddCommGroup (BuiltExtCarrier I H) :=
    { zero := builtZero
      add := builtAdd β
      neg := negBuilt
      sub := fun p q ↦ builtAdd β p (negBuilt q)
      nsmul := nsmulBuilt
      zsmul := @zsmulRec (BuiltExtCarrier I H) ⟨builtZero⟩ ⟨builtAdd β⟩ ⟨negBuilt⟩ nsmulBuilt
      add_assoc := fun p q r ↦ e.injective (by
        change e (builtAdd β (builtAdd β p q) r) = e (builtAdd β p (builtAdd β q r))
        rw [he_add, he_add, he_add, he_add, add_assoc])
      zero_add := fun p ↦ e.injective (by
        change e (builtAdd β builtZero p) = e p; rw [he_add, he_zero, zero_add])
      add_zero := fun p ↦ e.injective (by
        change e (builtAdd β p builtZero) = e p; rw [he_add, he_zero, add_zero])
      neg_add_cancel := fun p ↦ e.injective (by
        change e (builtAdd β (negBuilt p) p) = e builtZero
        rw [he_add, e.apply_symm_apply, neg_add_cancel, he_zero])
      sub_eq_add_neg := fun _ _ ↦ rfl
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl
      add_comm := fun p q ↦ e.injective (by
        change e (builtAdd β p q) = e (builtAdd β q p); rw [he_add, he_add, add_comm]) }
  let instBuilt : LinearCycleSet (BuiltExtCarrier I H) :=
    { toAddCommGroup := grpBuilt
      lcdot := builtLcdot actH actI f
      bijective_lcdot := fun p ↦ by
        refine ⟨fun q₁ q₂ hq ↦ e.injective ?_, fun r ↦ ?_⟩
        · apply (LinearCycleSet.bijective_lcdot (e p)).injective
          rw [← he_lcdot, ← he_lcdot, hq]
        · obtain ⟨b, hb⟩ := (LinearCycleSet.bijective_lcdot (e p)).surjective (e r)
          exact ⟨e.symm b, e.injective (by rw [he_lcdot, e.apply_symm_apply, hb])⟩
      lcdot_add := fun p q₁ q₂ ↦ e.injective (by
        change e (builtLcdot actH actI f p (builtAdd β q₁ q₂)) =
          e (builtAdd β (builtLcdot actH actI f p q₁) (builtLcdot actH actI f p q₂))
        rw [he_lcdot, he_add, LinearCycleSet.lcdot_add, ← he_lcdot, ← he_lcdot, ← he_add])
      add_lcdot := fun p₁ p₂ q ↦ e.injective (by
        change e (builtLcdot actH actI f (builtAdd β p₁ p₂) q) =
          e (builtLcdot actH actI f (builtLcdot actH actI f p₁ p₂)
            (builtLcdot actH actI f p₁ q))
        rw [he_lcdot, he_add, LinearCycleSet.add_lcdot, ← he_lcdot, ← he_lcdot, ← he_lcdot]) }
  let φHom : @LinearCycleSetHom (BuiltExtCarrier I H) E.B instBuilt E.instB :=
    @LinearCycleSetHom.mk (BuiltExtCarrier I H) E.B instBuilt E.instB
      (@AddMonoidHom.mk (BuiltExtCarrier I H) E.B grpBuilt.toAddZero inferInstance
        (@ZeroHom.mk (BuiltExtCarrier I H) E.B ⟨builtZero⟩ inferInstance e he_zero) he_add)
      he_lcdot
  let ι₀ : @LinearCycleSetHom (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
      inferInstance instBuilt :=
    @LinearCycleSetHom.mk (TrivialLinearCycleSet I) (BuiltExtCarrier I H) inferInstance instBuilt
      (@AddMonoidHom.mk (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
        inferInstance grpBuilt.toAddZero
        (@ZeroHom.mk (TrivialLinearCycleSet I) (BuiltExtCarrier I H)
          inferInstance ⟨builtZero⟩ (fun y ↦ ⟨y.toAdd, 0⟩) rfl)
        (fun y z ↦ e.injective (by
          change e ⟨(y + z).toAdd, 0⟩ = e (builtAdd β ⟨y.toAdd, 0⟩ ⟨z.toAdd, 0⟩)
          rw [he_add]
          change E.ι (y + z) + s 0 = (E.ι y + s 0) + (E.ι z + s 0)
          rw [hs_zero, add_zero, add_zero, add_zero, map_add])))
      (fun y z ↦ e.injective (by
        change e ⟨z.toAdd, 0⟩ = e (builtLcdot actH actI f ⟨y.toAdd, 0⟩ ⟨z.toAdd, 0⟩)
        rw [he_lcdot]
        change E.ι z + s 0 = LinearCycleSet.lcdot (E.ι y + s 0) (E.ι z + s 0)
        rw [hs_zero, add_zero, add_zero, ← E.ι.map_lcdot, TrivialLinearCycleSet.lcdot_eq]))
  let π₀ : @LinearCycleSetHom (BuiltExtCarrier I H) H instBuilt inferInstance :=
    @LinearCycleSetHom.mk (BuiltExtCarrier I H) H instBuilt inferInstance
      (@AddMonoidHom.mk (BuiltExtCarrier I H) H grpBuilt.toAddZero inferInstance
        (@ZeroHom.mk (BuiltExtCarrier I H) H ⟨builtZero⟩ inferInstance BuiltExtCarrier.snd rfl)
        (fun _ _ ↦ rfl))
      (fun _ _ ↦ rfl)
  let E₀ : Extension (TrivialLinearCycleSet I) H :=
    { B := BuiltExtCarrier I H
      instB := instBuilt
      ι := ι₀
      π := π₀
      injective_ι := fun y₁ y₂ hy ↦ TrivialLinearCycleSet.ext (congrArg BuiltExtCarrier.fst hy)
      surjective_π := fun h ↦ ⟨⟨0, h⟩, rfl⟩
      exact := fun b ↦ by
        let _ : LinearCycleSet (BuiltExtCarrier I H) := instBuilt
        rw [LinearCycleSetHom.mem_range, LinearCycleSetHom.mem_ker]
        exact ⟨by rintro ⟨y, rfl⟩; rfl,
          fun hb ↦ ⟨TrivialLinearCycleSet.ofAdd b.fst, BuiltExtCarrier.ext rfl hb.symm⟩⟩ }
  have hEquiv₀ : E₀.Equiv E := by
    rw [Extension.equiv_iff]
    refine ⟨φHom, LinearCycleSetHom.ext fun p ↦ ?_, LinearCycleSetHom.ext fun y ↦ ?_⟩
    · change E.π (E.ι (TrivialLinearCycleSet.ofAdd p.fst) + s p.snd) = p.snd
      rw [map_add, E.π_ι_apply, zero_add, hs_pi p.snd]
    · change E.ι y + s 0 = E.ι y
      rw [hs_zero, add_zero]
  have hInd₀ : E₀.HasInducedActions (liftActH actH) (liftActI actI) :=
    hEquiv₀.symm.hasInducedActions hE
  obtain ⟨hAct, hFS⟩ :=
    isAdmissibleAction_and_isFactorSystem_of_builtExtension E₀ rfl rfl
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hInd₀
  let idHom : LinearCycleSetHom E₀.B (builtExtension hAct hFS).B :=
    @LinearCycleSetHom.mk E₀.B (builtExtension hAct hFS).B E₀.instB (builtExtension hAct hFS).instB
      (@AddMonoidHom.mk E₀.B (builtExtension hAct hFS).B E₀.instB.toAddZero
        (builtExtension hAct hFS).instB.toAddZero
        (@ZeroHom.mk E₀.B (builtExtension hAct hFS).B ⟨builtZero⟩ ⟨builtZero⟩ id rfl)
        (fun _ _ ↦ rfl))
      (fun _ _ ↦ rfl)
  have hEquiv₁ : E₀.Equiv (builtExtension hAct hFS) :=
    Extension.equiv_iff.mpr
      ⟨idHom, LinearCycleSetHom.ext fun _ ↦ rfl, LinearCycleSetHom.ext fun _ ↦ rfl⟩
  exact ⟨hAct, β, f, hFS, hEquiv₀.symm.trans hEquiv₁⟩

end BuiltExtensionClassification

/-! ### Cohomology $\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I)$ and bijection with extensions -/

/-- Normalized $1$-cochains $\widehat{C}_N^1(H, I) = \{\varphi : H \to I \mid \varphi(0) = 0\}$. -/
structure Cochain1 (H : Type v) (I : Type u) [Zero H] [AddCommGroup I] : Type (max u v) where
  /-- Underlying function $H \to I$. -/
  toFun : H → I
  /-- Normalization at $0$: $\varphi(0) = 0$. -/
  map_zero' : toFun 0 = 0

namespace Cochain1

variable {H : Type v} {I : Type u} [Zero H] [AddCommGroup I]

/-- `FunLike` instance for normalized $1$-cochains. -/
instance instFunLike : FunLike (Cochain1 H I) H I where
  coe := toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

/-- Extensionality for `Cochain1 H I`. -/
@[ext]
theorem ext {φ ψ : Cochain1 H I} (h : ∀ x : H, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Every normalized $1$-cochain vanishes at $0 \in H$. -/
@[simp, grind =]
theorem map_zero (φ : Cochain1 H I) : φ 0 = 0 := φ.map_zero'

/-- Pointwise `AddCommGroup` structure on `Cochain1 H I`. -/
instance instAddCommGroup : AddCommGroup (Cochain1 H I) where
  zero := ⟨0, rfl⟩
  add φ ψ := ⟨fun h ↦ φ h + ψ h, by simp⟩
  neg φ := ⟨fun h ↦ -φ h, by simp⟩
  sub φ ψ := ⟨fun h ↦ φ h - ψ h, by simp⟩
  nsmul n φ := ⟨fun h ↦ n • φ h, by simp⟩
  zsmul n φ := ⟨fun h ↦ n • φ h, by simp⟩
  add_assoc φ ψ χ := ext fun h ↦ add_assoc (φ h) (ψ h) (χ h)
  zero_add φ := ext fun h ↦ zero_add (φ h)
  add_zero φ := ext fun h ↦ add_zero (φ h)
  neg_add_cancel φ := ext fun h ↦ neg_add_cancel (φ h)
  sub_eq_add_neg φ ψ := ext fun h ↦ sub_eq_add_neg (φ h) (ψ h)
  nsmul_zero φ := ext fun h ↦ zero_nsmul (φ h)
  nsmul_succ n φ := ext fun h ↦ succ_nsmul (φ h) n
  zsmul_zero' φ := ext fun h ↦ zero_zsmul (φ h)
  zsmul_succ' n φ := ext fun h ↦ SubNegMonoid.zsmul_succ' n (φ h)
  zsmul_neg' n φ := ext fun h ↦ SubNegMonoid.zsmul_neg' n (φ h)
  add_comm φ ψ := ext fun h ↦ add_comm (φ h) (ψ h)

/-- Evaluation of $0 \in \widehat{C}_N^1(H, I)$. -/
@[simp, grind =]
theorem zero_apply (h : H) : (0 : Cochain1 H I) h = 0 := rfl

/-- Evaluation of a sum in $\widehat{C}_N^1(H, I)$. -/
@[simp, grind =]
theorem add_apply (φ ψ : Cochain1 H I) (h : H) : (φ + ψ) h = φ h + ψ h := rfl

/-- Evaluation of a negation in $\widehat{C}_N^1(H, I)$. -/
@[simp, grind =]
theorem neg_apply (φ : Cochain1 H I) (h : H) : (-φ) h = -φ h := rfl

/-- Evaluation of a difference in $\widehat{C}_N^1(H, I)$. -/
@[simp, grind =]
theorem sub_apply (φ ψ : Cochain1 H I) (h : H) : (φ - ψ) h = φ h - ψ h := rfl

/-- Evaluation of an $\mathbb{N}$-multiple in $\widehat{C}_N^1(H, I)$. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (φ : Cochain1 H I) (h : H) : (n • φ) h = n • φ h := rfl

/-- Evaluation of a $\mathbb{Z}$-multiple in $\widehat{C}_N^1(H, I)$. -/
@[simp, grind =]
theorem zsmul_apply (n : ℤ) (φ : Cochain1 H I) (h : H) : (n • φ) h = n • φ h := rfl

end Cochain1

/-- Normalized $2$-cochains $\widehat{C}_N^2(H, I)$ consisting of pairs
$(\beta, g : H \to H \to I)$ vanishing whenever either argument is $0$. -/
structure Cochain2 (H : Type v) (I : Type u) [Zero H] [AddCommGroup I] : Type (max u v) where
  /-- First component $\beta : H \to H \to I$. -/
  fst : H → H → I
  /-- Second component $g : H \to H \to I$ (corresponding to $-f$). -/
  snd : H → H → I
  /-- Right normalization $\beta(h, 0) = 0$. -/
  fst_zero_right : ∀ h : H, fst h 0 = 0
  /-- Left normalization $\beta(0, l) = 0$. -/
  zero_fst : ∀ l : H, fst 0 l = 0
  /-- Right normalization $g(h, 0) = 0$. -/
  snd_zero_right : ∀ h : H, snd h 0 = 0
  /-- Left normalization $g(0, l) = 0$. -/
  zero_snd : ∀ l : H, snd 0 l = 0

attribute [local simp, local grind =]
  Cochain2.fst_zero_right Cochain2.zero_fst Cochain2.snd_zero_right Cochain2.zero_snd

namespace Cochain2

variable {H : Type v} {I : Type u} [Zero H] [AddCommGroup I]

/-- Extensionality for `Cochain2 H I`. -/
@[ext]
theorem ext {c₁ c₂ : Cochain2 H I}
    (hfst : ∀ h l : H, c₁.fst h l = c₂.fst h l)
    (hsnd : ∀ h l : H, c₁.snd h l = c₂.snd h l) : c₁ = c₂ := by
  have h₁ : c₁.fst = c₂.fst := funext fun h ↦ funext (hfst h)
  have h₂ : c₁.snd = c₂.snd := funext fun h ↦ funext (hsnd h)
  cases c₁; cases c₂; dsimp only at h₁ h₂; subst h₁ h₂; rfl

/-- Pointwise `AddCommGroup` structure on `Cochain2 H I`. -/
instance instAddCommGroup : AddCommGroup (Cochain2 H I) where
  zero := ⟨0, 0, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  add c₁ c₂ := ⟨fun h l ↦ c₁.fst h l + c₂.fst h l, fun h l ↦ c₁.snd h l + c₂.snd h l,
    fun h ↦ by simp, fun l ↦ by simp, fun h ↦ by simp, fun l ↦ by simp⟩
  neg c := ⟨fun h l ↦ -c.fst h l, fun h l ↦ -c.snd h l,
    fun h ↦ by simp, fun l ↦ by simp, fun h ↦ by simp, fun l ↦ by simp⟩
  sub c₁ c₂ := ⟨fun h l ↦ c₁.fst h l - c₂.fst h l, fun h l ↦ c₁.snd h l - c₂.snd h l,
    fun h ↦ by simp, fun l ↦ by simp, fun h ↦ by simp, fun l ↦ by simp⟩
  nsmul n c := ⟨fun h l ↦ n • c.fst h l, fun h l ↦ n • c.snd h l,
    fun h ↦ by simp, fun l ↦ by simp, fun h ↦ by simp, fun l ↦ by simp⟩
  zsmul n c := ⟨fun h l ↦ n • c.fst h l, fun h l ↦ n • c.snd h l,
    fun h ↦ by simp, fun l ↦ by simp, fun h ↦ by simp, fun l ↦ by simp⟩
  add_assoc c₁ c₂ c₃ := ext (fun _ _ ↦ add_assoc _ _ _) (fun _ _ ↦ add_assoc _ _ _)
  zero_add c := ext (fun _ _ ↦ zero_add _) (fun _ _ ↦ zero_add _)
  add_zero c := ext (fun _ _ ↦ add_zero _) (fun _ _ ↦ add_zero _)
  neg_add_cancel c := ext (fun _ _ ↦ neg_add_cancel _) (fun _ _ ↦ neg_add_cancel _)
  sub_eq_add_neg c₁ c₂ := ext (fun _ _ ↦ sub_eq_add_neg _ _) (fun _ _ ↦ sub_eq_add_neg _ _)
  nsmul_zero c := ext (fun _ _ ↦ zero_nsmul _) (fun _ _ ↦ zero_nsmul _)
  nsmul_succ n c := ext (fun _ _ ↦ succ_nsmul _ n) (fun _ _ ↦ succ_nsmul _ n)
  zsmul_zero' c := ext (fun _ _ ↦ zero_zsmul _) (fun _ _ ↦ zero_zsmul _)
  zsmul_succ' n c := ext (fun _ _ ↦ SubNegMonoid.zsmul_succ' n _)
    (fun _ _ ↦ SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n c := ext (fun _ _ ↦ SubNegMonoid.zsmul_neg' n _)
    (fun _ _ ↦ SubNegMonoid.zsmul_neg' n _)
  add_comm c₁ c₂ := ext (fun _ _ ↦ add_comm _ _) (fun _ _ ↦ add_comm _ _)

/-- First component of $0 \in \widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem zero_fst_apply (h l : H) : (0 : Cochain2 H I).fst h l = 0 := rfl

/-- Second component of $0 \in \widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem zero_snd_apply (h l : H) : (0 : Cochain2 H I).snd h l = 0 := rfl

/-- First component of a sum in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem add_fst_apply (c₁ c₂ : Cochain2 H I) (h l : H) :
    (c₁ + c₂).fst h l = c₁.fst h l + c₂.fst h l := rfl

/-- Second component of a sum in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem add_snd_apply (c₁ c₂ : Cochain2 H I) (h l : H) :
    (c₁ + c₂).snd h l = c₁.snd h l + c₂.snd h l := rfl

/-- First component of a negation in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem neg_fst_apply (c : Cochain2 H I) (h l : H) : (-c).fst h l = -c.fst h l := rfl

/-- Second component of a negation in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem neg_snd_apply (c : Cochain2 H I) (h l : H) : (-c).snd h l = -c.snd h l := rfl

/-- First component of a difference in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem sub_fst_apply (c₁ c₂ : Cochain2 H I) (h l : H) :
    (c₁ - c₂).fst h l = c₁.fst h l - c₂.fst h l := rfl

/-- Second component of a difference in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem sub_snd_apply (c₁ c₂ : Cochain2 H I) (h l : H) :
    (c₁ - c₂).snd h l = c₁.snd h l - c₂.snd h l := rfl

/-- First component of an $\mathbb{N}$-multiple in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem nsmul_fst_apply (n : ℕ) (c : Cochain2 H I) (h l : H) :
    (n • c).fst h l = n • c.fst h l := rfl

/-- Second component of an $\mathbb{N}$-multiple in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem nsmul_snd_apply (n : ℕ) (c : Cochain2 H I) (h l : H) :
    (n • c).snd h l = n • c.snd h l := rfl

/-- First component of a $\mathbb{Z}$-multiple in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem zsmul_fst_apply (n : ℤ) (c : Cochain2 H I) (h l : H) :
    (n • c).fst h l = n • c.fst h l := rfl

/-- Second component of a $\mathbb{Z}$-multiple in $\widehat{C}_N^2(H, I)$. -/
@[simp, grind =]
theorem zsmul_snd_apply (n : ℤ) (c : Cochain2 H I) (h l : H) :
    (n • c).snd h l = n • c.snd h l := rfl

end Cochain2

section Cohomology

variable {I : Type u} {H : Type v} [AddCommGroup I] [LinearCycleSet H]
  {actH : H → I → I} {actI : I → H → I}

/-- Subgroup of normalized $2$-cocycles $\widehat{Z}_N^2(H, I) \le \widehat{C}_N^2(H, I)$,
consisting of pairs $(\beta, g)$ such that $(\beta, -g)$ is a factor system relative to
$(\blackdiamond, \Yleft)$. -/
@[expose] def Cocycle2 (hAct : IsAdmissibleAction actH actI) : AddSubgroup (Cochain2 H I) where
  carrier := {c : Cochain2 H I | IsFactorSystem actH actI c.fst (-c.snd)}
  zero_mem' := by
    have h0 : -(0 : Cochain2 H I).snd = 0 := funext fun _ ↦ funext fun _ ↦ neg_zero
    change IsFactorSystem actH actI (0 : Cochain2 H I).fst (-(0 : Cochain2 H I).snd)
    rw [h0]
    exact hAct.zero_isFactorSystem
  add_mem' {c₁ c₂} hc₁ hc₂ := by
    refine ⟨by simp, by simp, fun h ↦ by simp, fun l ↦ by simp,
      fun h l ↦ by simp only [Cochain2.add_fst_apply, hc₁.β_comm h l, hc₂.β_comm h l],
      fun h l m ↦ ?_, fun h l₁ l₂ ↦ ?_, fun h₁ h₂ l ↦ ?_⟩
    · simp only [Cochain2.add_fst_apply]
      exact eq_of_sub_eq₂ (hc₁.β_assoc h l m) (hc₂.β_assoc h l m) (by abel)
    · simp only [Cochain2.add_fst_apply, Pi.neg_apply, Cochain2.add_snd_apply, neg_add_rev,
        hAct.actH_add]
      have eq₁ := hc₁.lcdot_add_compat h l₁ l₂
      have eq₂ := hc₂.lcdot_add_compat h l₁ l₂
      simp only [Pi.neg_apply] at eq₁ eq₂
      exact eq_of_sub_eq₂ eq₁ eq₂ (by abel)
    · simp only [Cochain2.add_fst_apply, Pi.neg_apply, Cochain2.add_snd_apply, neg_add_rev,
        hAct.actH_add, hAct.add_actI]
      have eq₁ := hc₁.add_lcdot_compat h₁ h₂ l
      have eq₂ := hc₂.add_lcdot_compat h₁ h₂ l
      simp only [Pi.neg_apply] at eq₁ eq₂
      exact eq_of_sub_eq₂ eq₁ eq₂ (by abel)
  neg_mem' {c} hc := by
    refine ⟨by simp, by simp, fun h ↦ by simp, fun l ↦ by simp,
      fun h l ↦ by simp only [Cochain2.neg_fst_apply, hc.β_comm h l],
      fun h l m ↦ ?_, fun h l₁ l₂ ↦ ?_, fun h₁ h₂ l ↦ ?_⟩
    · simp only [Cochain2.neg_fst_apply]
      exact eq_of_sub_eq_cohom (hc.β_assoc h l m).symm (by abel)
    · simp only [Cochain2.neg_fst_apply, Pi.neg_apply, Cochain2.neg_snd_apply, neg_neg,
        hAct.actH_neg]
      have eq₁ := hc.lcdot_add_compat h l₁ l₂
      simp only [Pi.neg_apply] at eq₁
      exact eq_of_sub_eq_cohom eq₁.symm (by abel)
    · simp only [Cochain2.neg_fst_apply, Pi.neg_apply, Cochain2.neg_snd_apply, neg_neg,
        hAct.actH_neg, hAct.neg_actI]
      have eq₁ := hc.add_lcdot_compat h₁ h₂ l
      simp only [Pi.neg_apply, hAct.actH_neg, hAct.neg_actI] at eq₁
      exact eq_of_sub_eq_cohom eq₁.symm (by abel)

/-- Membership characterization for `Cocycle2 hAct`. -/
@[simp, grind =]
theorem mem_cocycle2_iff (hAct : IsAdmissibleAction actH actI) {c : Cochain2 H I} :
    c ∈ Cocycle2 hAct ↔ IsFactorSystem actH actI c.fst (-c.snd) :=
  Iff.rfl

/-- Normalized $2$-cochain $(\partial + D)(\varphi)$ of a normalized $1$-cochain $\varphi$. -/
@[expose] def coboundary1Cochain2 (hAct : IsAdmissibleAction actH actI)
    (φ : Cochain1 H I) : Cochain2 H I where
  fst h l := φ h - φ (h + l) + φ l
  snd h l := φ (LinearCycleSet.lcdot h l) - actH h (φ l) -
    actI (actH h (φ h)) (LinearCycleSet.lcdot h l)
  fst_zero_right h := by simp
  zero_fst l := by simp
  snd_zero_right h := by simp [hAct.actH_zero, hAct.actI_zero_right]
  zero_snd l := by simp [hAct.zero_actH, hAct.zero_actI]

/-- Every coboundary `coboundary1Cochain2 hAct φ` is a $2$-cocycle. -/
theorem coboundary1Cochain2_mem_cocycle2 (hAct : IsAdmissibleAction actH actI)
    (φ : Cochain1 H I) : coboundary1Cochain2 hAct φ ∈ Cocycle2 hAct := by
  rw [mem_cocycle2_iff]
  refine ⟨by simp, by simp, fun h ↦ by simp [coboundary1Cochain2, hAct.actH_zero,
      hAct.actI_zero_right], fun l ↦ by simp [coboundary1Cochain2, hAct.zero_actH, hAct.zero_actI],
    fun h l ↦ by simp only [coboundary1Cochain2, add_comm h l]; abel,
    fun h l m ↦ by simp only [coboundary1Cochain2, add_assoc]; abel,
    fun h l₁ l₂ ↦ ?_, fun h₁ h₂ l ↦ ?_⟩
  · simp only [coboundary1Cochain2, Pi.neg_apply, LinearCycleSet.lcdot_add,
      hAct.actH_add, hAct.actH_sub, hAct.actI_add]
    abel
  · simp only [coboundary1Cochain2, Pi.neg_apply]
    set m := LinearCycleSet.lcdot h₁ h₂
    set n := LinearCycleSet.lcdot h₁ l
    have hmn : LinearCycleSet.lcdot (h₁ + h₂) l = LinearCycleSet.lcdot m n :=
      LinearCycleSet.add_lcdot h₁ h₂ l
    rw [hmn, hAct.actH_add, hAct.actH_sub, hAct.add_actI, hAct.sub_actI,
      hAct.add_actH h₁ h₂ (φ l), hAct.add_actH h₁ h₂ (φ h₁), hAct.add_actH h₁ h₂ (φ h₂)]
    have hneg1 : -(φ n - actH h₁ (φ l) - actI (actH h₁ (φ h₁)) n) =
        -φ n + actH h₁ (φ l) + actI (actH h₁ (φ h₁)) n := by abel
    have hneg3 : -(φ m - actH h₁ (φ h₂) - actI (actH h₁ (φ h₁)) m) =
        -φ m + actH h₁ (φ h₂) + actI (actH h₁ (φ h₁)) m := by abel
    rw [hneg1, hneg3, hAct.actH_add, hAct.actH_add, hAct.actH_neg,
      hAct.actH_add, hAct.actH_add, hAct.actH_neg, hAct.add_actI, hAct.add_actI, hAct.neg_actI]
    refine eq_of_sub_eq_cohom (hAct.actI_lcdot m n (actH h₁ (φ h₁))) ?_
    abel

/-- Extract the factor-system proof from an element of `Cocycle2 hAct`. -/
theorem Cocycle2.isFactorSystem {hAct : IsAdmissibleAction actH actI} (z : Cocycle2 hAct) :
    IsFactorSystem actH actI z.1.fst (-z.1.snd) :=
  z.2

/-- Coboundary group homomorphism $\partial + D : \widehat{C}_N^1(H, I) \to \widehat{Z}_N^2(H, I)$
into $2$-cocycles. -/
@[expose] def coboundary1Hom (hAct : IsAdmissibleAction actH actI) :
    Cochain1 H I →+ Cocycle2 hAct where
  toFun φ := ⟨coboundary1Cochain2 hAct φ, coboundary1Cochain2_mem_cocycle2 hAct φ⟩
  map_zero' := by
    apply Subtype.ext; ext h l
    · simp [coboundary1Cochain2]
    · simp [coboundary1Cochain2, hAct.actH_zero, hAct.zero_actI]
  map_add' φ ψ := by
    apply Subtype.ext; ext h l
    · simp only [AddSubgroup.coe_add, Cochain2.add_fst_apply, coboundary1Cochain2,
        Cochain1.add_apply]; abel
    · simp only [AddSubgroup.coe_add, Cochain2.add_snd_apply, coboundary1Cochain2,
        Cochain1.add_apply, hAct.actH_add, hAct.add_actI]; abel

/-- First coordinate of `(coboundary1Hom hAct φ : Cochain2 H I)`. -/
@[simp, grind =]
theorem coboundary1Hom_coe_fst (hAct : IsAdmissibleAction actH actI)
    (φ : Cochain1 H I) (h l : H) :
    ((coboundary1Hom hAct φ : Cocycle2 hAct) : Cochain2 H I).fst h l =
      φ h - φ (h + l) + φ l := rfl

/-- Second coordinate of `(coboundary1Hom hAct φ : Cochain2 H I)`. -/
@[simp, grind =]
theorem coboundary1Hom_coe_snd (hAct : IsAdmissibleAction actH actI)
    (φ : Cochain1 H I) (h l : H) :
    ((coboundary1Hom hAct φ : Cocycle2 hAct) : Cochain2 H I).snd h l =
      φ (LinearCycleSet.lcdot h l) - actH h (φ l) -
        actI (actH h (φ h)) (LinearCycleSet.lcdot h l) := rfl

/-- The second cohomology group $\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I) =
\widehat{Z}_N^2(H, I) \mathbin{/} \mathrm{im}(\partial + D)$ of a linear cycle set $H$ with
coefficients in the trivial linear cycle set $I$. -/
@[expose] def H2 (hAct : IsAdmissibleAction actH actI) : Type (max u v) :=
  Cocycle2 hAct ⧸ (coboundary1Hom hAct).range

/-- Definitional equality for `H2`. -/
theorem H2_def (hAct : IsAdmissibleAction actH actI) :
    H2 hAct = (Cocycle2 hAct ⧸ (coboundary1Hom hAct).range) := rfl

/-- Canonical `AddCommGroup` structure on `H2 hAct`. -/
instance instAddCommGroupH2 (hAct : IsAdmissibleAction actH actI) : AddCommGroup (H2 hAct) :=
  QuotientAddGroup.Quotient.addCommGroup (coboundary1Hom hAct).range

/-- Canonical quotient homomorphism $\widehat{Z}_N^2(H, I) \to
\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I)$. -/
@[expose] def H2.mk (hAct : IsAdmissibleAction actH actI) : Cocycle2 hAct →+ H2 hAct :=
  QuotientAddGroup.mk' (coboundary1Hom hAct).range

/-- Two $2$-cocycles represent the same class in `H2 hAct` if and only if their difference lies in
the range of `coboundary1Hom hAct`. -/
theorem H2.mk_eq_mk_iff (hAct : IsAdmissibleAction actH actI) {z₁ z₂ : Cocycle2 hAct} :
    H2.mk hAct z₁ = H2.mk hAct z₂ ↔ z₁ - z₂ ∈ (coboundary1Hom hAct).range := by
  change (QuotientAddGroup.mk z₁ : Cocycle2 hAct ⧸ (coboundary1Hom hAct).range) =
      QuotientAddGroup.mk z₂ ↔ _
  rw [QuotientAddGroup.eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hneg := (coboundary1Hom hAct).range.neg_mem h
    have heq : -(-z₁ + z₂) = z₁ - z₂ := by abel
    rwa [heq] at hneg
  · have hneg := (coboundary1Hom hAct).range.neg_mem h
    have heq : -(z₁ - z₂) = -z₁ + z₂ := by abel
    rwa [heq] at hneg

private noncomputable def h2ToExt (hAct : IsAdmissibleAction actH actI) :
    H2 hAct → ExtWithActions (TrivialLinearCycleSet I) H (liftActH actH) (liftActI actI) :=
  Quotient.lift
    (fun z : Cocycle2 hAct ↦
      ExtWithActions.mk (builtExtension hAct (Cocycle2.isFactorSystem z))
        (builtExtension_hasInducedActions hAct (Cocycle2.isFactorSystem z)))
    (fun z₁ z₂ hrel ↦ by
      rw [ExtWithActions.mk_eq_mk_iff, builtExtension_equiv_iff]
      obtain ⟨φ, hφ⟩ := (H2.mk_eq_mk_iff hAct).mp (Quotient.sound hrel)
      refine ⟨φ, φ.map_zero, fun h l ↦ ?_, fun h l ↦ ?_⟩
      · exact congrArg (fun z : Cocycle2 hAct ↦ (z : Cochain2 H I).fst h l) hφ
      · have hsnd := congrArg (fun z : Cocycle2 hAct ↦ (z : Cochain2 H I).snd h l) hφ
        simp only [coboundary1Hom_coe_snd, AddSubgroup.coe_sub, Cochain2.sub_snd_apply] at hsnd
        change φ (LinearCycleSet.lcdot h l) + -z₁.1.snd h l =
          actH h (φ l) + -z₂.1.snd h l + actI (actH h (φ h)) (LinearCycleSet.lcdot h l)
        refine eq_of_sub_eq_cohom hsnd ?_
        abel)

private theorem bijective_h2ToExt (hAct : IsAdmissibleAction actH actI) :
    Function.Bijective (h2ToExt hAct) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    obtain ⟨z₁, rfl⟩ := Quotient.exists_rep x₁
    obtain ⟨z₂, rfl⟩ := Quotient.exists_rep x₂
    change H2.mk hAct z₁ = H2.mk hAct z₂
    rw [H2.mk_eq_mk_iff]
    have heq : (builtExtension hAct (Cocycle2.isFactorSystem z₁)).Equiv
        (builtExtension hAct (Cocycle2.isFactorSystem z₂)) :=
      ExtWithActions.mk_eq_mk_iff.mp hx
    rw [builtExtension_equiv_iff] at heq
    obtain ⟨φ, hφ0, hβ, hf⟩ := heq
    refine ⟨⟨φ, hφ0⟩, Subtype.ext ?_⟩
    ext h l
    · exact hβ h l
    · simp only [coboundary1Hom_coe_snd, AddSubgroup.coe_sub, Cochain2.sub_snd_apply]
      change φ (LinearCycleSet.lcdot h l) - actH h (φ l) -
          actI (actH h (φ h)) (LinearCycleSet.lcdot h l) = z₁.1.snd h l - z₂.1.snd h l
      have hf_hl := hf h l
      change φ (LinearCycleSet.lcdot h l) + -z₁.1.snd h l =
        actH h (φ l) + -z₂.1.snd h l + actI (actH h (φ h)) (LinearCycleSet.lcdot h l) at hf_hl
      refine eq_of_sub_eq_cohom hf_hl ?_
      abel
  · intro q
    obtain ⟨⟨E, hE⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨hAct', β, f, hFS, hequiv⟩ := E.exists_builtExtension_equiv hE
    cases Subsingleton.elim hAct' hAct
    let c : Cochain2 H I :=
      { fst := β
        snd := -f
        fst_zero_right := hFS.β_zero_right
        zero_fst := hFS.zero_β
        snd_zero_right := fun h ↦ by simp [hFS.f_zero_right]
        zero_snd := fun l ↦ by simp [hFS.zero_f] }
    have hc : c ∈ Cocycle2 hAct := by
      rw [mem_cocycle2_iff]
      have hneg : -c.snd = f := neg_neg f
      rwa [hneg]
    refine ⟨H2.mk hAct ⟨c, hc⟩, ?_⟩
    change ExtWithActions.mk (builtExtension hAct (Cocycle2.isFactorSystem ⟨c, hc⟩))
      (builtExtension_hasInducedActions hAct (Cocycle2.isFactorSystem ⟨c, hc⟩)) =
      ExtWithActions.mk E hE
    rw [ExtWithActions.mk_eq_mk_iff]
    have hBuiltEquiv : (builtExtension hAct (Cocycle2.isFactorSystem ⟨c, hc⟩)).Equiv
        (builtExtension hAct hFS) := by
      rw [builtExtension_equiv_iff]
      refine ⟨0, rfl, fun h l ↦ by simp [c], fun h l ↦ ?_⟩
      change 0 + -(-f h l) = actH h 0 + f h l + actI (actH h 0) (LinearCycleSet.lcdot h l)
      simp [hAct.actH_zero, hAct.zero_actI]
    exact hBuiltEquiv.trans hequiv.symm

/-- Canonical bijection $\mathrm{H}^2_{\blackdiamond, \Yleft}(H, I) \simeq
\mathrm{Ext}_{\blackdiamond, \Yleft}(H; I)$ sending the cohomology class of a $2$-cocycle
$(\beta, -f)$ to the equivalence class of $I \times_{\beta, f}^{\blackdiamond, \Yleft} H$. -/
noncomputable def h2EquivExt (hAct : IsAdmissibleAction actH actI) :
    H2 hAct ≃ ExtWithActions (TrivialLinearCycleSet I) H (liftActH actH) (liftActI actI) :=
  Equiv.ofBijective (h2ToExt hAct) (bijective_h2ToExt hAct)

/-- Evaluation of `h2EquivExt` on the cohomology class `H2.mk hAct z` of a $2$-cocycle `z`. -/
@[simp]
theorem h2EquivExt_mk (hAct : IsAdmissibleAction actH actI) (z : Cocycle2 hAct) :
    h2EquivExt hAct (H2.mk hAct z) =
      ExtWithActions.mk (builtExtension hAct (Cocycle2.isFactorSystem z))
        (builtExtension_hasInducedActions hAct (Cocycle2.isFactorSystem z)) := by
  rw [h2EquivExt, Equiv.ofBijective_apply]
  rfl

/-- Evaluation of `h2EquivExt` on `QuotientAddGroup.mk z`. -/
theorem h2EquivExt_quotientMk (hAct : IsAdmissibleAction actH actI) (z : Cocycle2 hAct) :
    h2EquivExt hAct (QuotientAddGroup.mk z : H2 hAct) =
      ExtWithActions.mk (builtExtension hAct (Cocycle2.isFactorSystem z))
        (builtExtension_hasInducedActions hAct (Cocycle2.isFactorSystem z)) :=
  h2EquivExt_mk hAct z

end Cohomology

end Papers.arxiv_2606_05520
