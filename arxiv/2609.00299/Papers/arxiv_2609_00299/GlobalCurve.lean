module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.FiniteCurveSheaf
public import Papers.arxiv_2609_00299.TwistorLine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Global Absolute Curve $\bar{\mathscr{C}}$ and Frobenius Rigidity

Formalizes Section 7.1 of Alain Connes and Caterina Consani, *The Absolute Twistor Line
and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*:

1. Artin gluing of $\mathcal{O}_{\bar{\mathscr{C}}}$ along $\mathbf{F}_{1^2}$ on
   `GlobalCurveSpace`, its sheaf property, generic specialization (`globalCurveToGeneric`), and
   prime evaluation (`globalCurveEvalPrime`).
2. Explicit filtered-colimit stalk isomorphisms at $\eta_{\mathrm{global}}$
   (`globalCurveGenericStalkIsoF12`, $\cong \mathbf{F}_{1^2}$) and at finite primes $(p)$
   (`globalCurvePrimeStalkIso`, $\cong \mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$).
3. Odd Frobenius endomorphisms (`bombelliFrobenius`, `xAlgTopFrobenius`, `cInftyFrobenius`,
   `globalCurveFrobenius`) and the even-exponent obstruction.

## Main declarations

- `finPreimage`, `infPreimage`, `cInftyGenericOpen`, `cInftyToF12`, `cInftyToF12Iso`: component
  preimages on `GlobalCurveSpace` and generic specialization $\mathcal{O}_\infty(V) \cong
  \mathbf{F}_{1^2}$.
- `globalCurveObj`, `globalCurveMap`, `globalCurvePresheaf`, `isSheaf_globalCurvePresheaf`,
  `globalCurveSheaf`, `globalCurveObjIsoFinCurve`: Artin-glued structure sheaf
  $\mathcal{O}_{\bar{\mathscr{C}}}$ on `TopCat.of GlobalCurveSpace`.
- `globalCurveToGeneric`, `globalCurveToGeneric_eq_cInfty`, `globalCurveSheaf_map_comp_toGeneric`,
  `globalCurveEvalPrime`, `globalCurveEvalPrime_comp_aug`, `globalCurveSheaf_map_comp_evalPrime`:
  generic specialization and finite-prime evaluation morphisms.
- `globalCurveGenericStalkCocone`, `isColimitGlobalCurveGenericStalkCocone`,
  `globalCurveGenericStalkIsoF12`, `globalCurvePrimeStalkCocone`,
  `isColimitGlobalCurvePrimeStalkCocone`, `globalCurvePrimeStalkIso`: explicit filtered-colimit
  stalk isomorphisms at `etaGlobal` ($\cong \mathbf{F}_{1^2}$) and at `toFin (primePoint p hp)`
  ($\cong \mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$).
- `bombelliFrobenius`, `xAlgTopFrobenius`, `cInftyFrobenius`, `cInftyFrobeniusHom`,
  `globalCurveFrobenius`, `globalCurveFrobeniusHom`,
  `not_exists_even_pow_globalCurveTop_endomorphism`, `not_exists_sq_globalCurveTop_endomorphism`:
  odd Frobenius sheaf action and even-exponent obstruction.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 7.1):
- Definition 7.1 (`CC.tex:1064-1078`): `finPreimage`, `infPreimage`, `cInftyToF12`,
  `globalCurveObj`, `globalCurvePresheaf`, `isSheaf_globalCurvePresheaf`, `globalCurveSheaf`,
  `globalCurveToGeneric`, `globalCurveEvalPrime`, `globalCurveGenericStalkIsoF12`,
  `globalCurvePrimeStalkIso`.
- Definition 7.2 (`CC.tex:1102-1111`): `bombelliFrobenius`, `cInftyFrobenius`,
  `globalCurveFrobenius`,
  `globalCurveFrobeniusHom`, `not_exists_even_pow_globalCurveTop_endomorphism`,
  `not_exists_sq_globalCurveTop_endomorphism`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory TopologicalSpace SegalGammaSet
open CommSAlgebraOver (pullback pullbackFst pullbackSnd pullbackLift pullbackLift_comp_fst
  pullbackLift_comp_snd pullbackFst_comp_eq_pullbackSnd_comp fixedSubalgebra fixedSubalgebraι
  fixedSubalgebraLift fixedSubalgebraι_comp_eq fixedSubalgebraLift_comp_ι)
open scoped Papers.arxiv_2609_00299

universe u

/-! ### 1. Component preimages and generic specialization on $\mathscr{C}_\infty$ -/

/-- Preimage of an open subset of `GlobalCurveSpace` along `toFin`. -/
def finPreimage (U : Opens (TopCat.of GlobalCurveSpace)) :
    Opens (TopCat.of (PrimeSpectrum ℤ)) := Opens.comap ⟨toFin, continuous_toFin⟩ U

theorem finPreimage_def (U : Opens (TopCat.of GlobalCurveSpace)) :
    finPreimage U = Opens.comap ⟨toFin, continuous_toFin⟩ U := by rfl

@[simp, grind =] theorem mem_finPreimage_iff {U : Opens (TopCat.of GlobalCurveSpace)}
    {x : PrimeSpectrum ℤ} : x ∈ finPreimage U ↔ toFin x ∈ U := Iff.rfl

/-- Preimage of an open subset of `GlobalCurveSpace` along `toInf`. -/
def infPreimage (U : Opens (TopCat.of GlobalCurveSpace)) : Opens (TopCat.of Prop) :=
  Opens.comap ⟨toInf, continuous_toInf⟩ U

theorem infPreimage_def (U : Opens (TopCat.of GlobalCurveSpace)) :
    infPreimage U = Opens.comap ⟨toInf, continuous_toInf⟩ U := by rfl

@[simp, grind =] theorem mem_infPreimage_iff {U : Opens (TopCat.of GlobalCurveSpace)}
    {q : Prop} : q ∈ infPreimage U ↔ toInf q ∈ U := Iff.rfl

/-- Every nonempty open set of `GlobalCurveSpace` pulls back to an open containing `botPoint`. -/
theorem botPoint_mem_finPreimage_of_nonempty {U : Opens (TopCat.of GlobalCurveSpace)}
    (hU : (U : Set GlobalCurveSpace).Nonempty) : botPoint ∈ finPreimage U := by
  rw [mem_finPreimage_iff, toFin_botPoint]; exact etaGlobal_mem_of_isOpen_nonempty U.isOpen hU

/-- Every nonempty open set of `GlobalCurveSpace` has nonempty finite preimage. -/
theorem finPreimage_nonempty_of_nonempty {U : Opens (TopCat.of GlobalCurveSpace)}
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    ((finPreimage U : Opens (TopCat.of (PrimeSpectrum ℤ))) : Set (PrimeSpectrum ℤ)).Nonempty :=
  ⟨botPoint, botPoint_mem_finPreimage_of_nonempty hU⟩

/-- Every nonempty open set of `GlobalCurveSpace` pulls back to an open containing `True`. -/
theorem true_mem_infPreimage_of_nonempty {U : Opens (TopCat.of GlobalCurveSpace)}
    (hU : (U : Set GlobalCurveSpace).Nonempty) : (True : Prop) ∈ infPreimage U := by
  rw [mem_infPreimage_iff, toInf_true]; exact etaGlobal_mem_of_isOpen_nonempty U.isOpen hU

theorem finPreimage_mono {V U : Opens (TopCat.of GlobalCurveSpace)} (hVU : V ≤ U) :
    finPreimage V ≤ finPreimage U := fun _ hx ↦ hVU hx

theorem infPreimage_mono {V U : Opens (TopCat.of GlobalCurveSpace)} (hVU : V ≤ U) :
    infPreimage V ≤ infPreimage U := fun _ hx ↦ hVU hx

@[simp] theorem finPreimage_top : finPreimage ⊤ = ⊤ := Opens.ext rfl
@[simp] theorem finPreimage_bot : finPreimage ⊥ = ⊥ := Opens.ext rfl
@[simp] theorem infPreimage_top : infPreimage ⊤ = ⊤ := Opens.ext rfl
@[simp] theorem infPreimage_bot : infPreimage ⊥ = ⊥ := Opens.ext rfl
@[simp] theorem finPreimage_inf (U V : Opens (TopCat.of GlobalCurveSpace)) :
    finPreimage (U ⊓ V) = finPreimage U ⊓ finPreimage V := Opens.ext rfl
@[simp] theorem infPreimage_inf (U V : Opens (TopCat.of GlobalCurveSpace)) :
    infPreimage (U ⊓ V) = infPreimage U ⊓ infPreimage V := Opens.ext rfl

/-- The minimal open neighborhood `cInftyGenericOpen = {True}` of `η_∞` in `Prop`. -/
abbrev cInftyGenericOpen : Opens (TopCat.of Prop) := ⟨{True}, isOpen_singleton_true⟩

theorem cInftyGenericOpen_def : cInftyGenericOpen = ⟨{True}, isOpen_singleton_true⟩ := by rfl

/-- Every open neighborhood of `True` in Sierpiński space contains `cInftyGenericOpen`. -/
theorem cInftyGenericOpen_le_of_true_mem {V : Opens (TopCat.of Prop)} (hV : (True : Prop) ∈ V) :
    cInftyGenericOpen ≤ V := fun p hp ↦ (hp : p = True) ▸ hV

/-- Generic-point specialization $\mathcal{O}_\infty(V) \longrightarrow \mathbf{F}_{1^2}$ on every
open neighborhood $V \subseteq \mathrm{Prop}$ of `True`. -/
def cInftyToF12 (V : Opens (TopCat.of Prop)) (hV : (True : Prop) ∈ V) :
    cInftySheaf.{u}.obj.obj (Opposite.op V) ⟶ f12Base.{u} :=
  cInftySheaf.{u}.obj.map (homOfLE (cInftyGenericOpen_le_of_true_mem hV)).op ≫
    cInftyGenericStalkIsoF12.{u}.hom

theorem cInftyToF12_def (V : Opens (TopCat.of Prop)) (hV : (True : Prop) ∈ V) :
    cInftyToF12.{u} V hV =
      cInftySheaf.{u}.obj.map (homOfLE (cInftyGenericOpen_le_of_true_mem hV)).op ≫
        cInftyGenericStalkIsoF12.{u}.hom := by rfl

@[simp, grind =] theorem cInftySheaf_map_comp_cInftyToF12 {W V : Opens (TopCat.of Prop)}
    (f : W ⟶ V) (hW : (True : Prop) ∈ W) :
    cInftySheaf.{u}.obj.map f.op ≫ cInftyToF12.{u} W hW = cInftyToF12.{u} V (leOfHom f hW) := by
  dsimp only [cInftyToF12]
  rw [← Category.assoc, ← cInftySheaf.{u}.obj.map_comp, ← op_comp]; congr 2

private lemma sierpinski_open_cases (V : Opens (TopCat.of Prop)) :
    V = ⊥ ∨ V = cInftyGenericOpen ∨ V = ⊤ := by
  rcases (isOpen_sierpinski_iff V.1).1 V.isOpen with h | h | h
  exacts [Or.inl (Opens.ext h), Or.inr (Or.inl (Opens.ext h)), Or.inr (Or.inr (Opens.ext h))]

private lemma eq_top_of_true_mem_false_mem {V : Opens (TopCat.of Prop)} (hT : (True : Prop) ∈ V)
    (hF : (False : Prop) ∈ V) : V = ⊤ := by
  rcases sierpinski_open_cases V with rfl | rfl | rfl
  exacts [False.elim hT, False.elim (by change False = True at hF; simp at hF), rfl]

private lemma eq_cInftyGenericOpen_of_true_mem_false_not_mem {V : Opens (TopCat.of Prop)}
    (hT : (True : Prop) ∈ V) (hF : (False : Prop) ∉ V) : V = cInftyGenericOpen := by
  rcases sierpinski_open_cases V with rfl | rfl | rfl
  exacts [False.elim hT, rfl, False.elim (hF trivial)]

private lemma eq_bot_of_true_not_mem {V : Opens (TopCat.of Prop)} (hT : (True : Prop) ∉ V) :
    V = ⊥ := by
  rcases sierpinski_open_cases V with rfl | rfl | rfl
  exacts [rfl, False.elim (hT (by change True ∈ ({True} : Set Prop); rfl)), False.elim (hT trivial)]

/-- Canonical isomorphism $\mathcal{O}_\infty(V) \cong \mathbf{F}_{1^2}$ on every open
neighborhood $V$ of `True`. -/
def cInftyToF12Iso (V : Opens (TopCat.of Prop)) (hV : (True : Prop) ∈ V) :
    cInftySheaf.{u}.obj.obj (Opposite.op V) ≅ f12Base.{u} where
  hom := cInftyToF12.{u} V hV
  inv := spmBaseOverInitialHom (cInftySheaf.{u}.obj.obj (Opposite.op V))
  hom_inv_id := by
    by_cases hF : (False : Prop) ∈ V
    · have htop : V = ⊤ := eq_top_of_true_mem_false_mem hV hF; subst htop
      have hinit : cInftyTopIsoF12.{u}.inv ≫ cInftyToF12.{u} ⊤ hV =
          cInftyTopIsoF12.{u}.inv ≫ cInftyTopIsoF12.{u}.hom :=
        (spmBaseOver_hom_eq_initialHom _ _).trans (spmBaseOver_hom_eq_initialHom _ _).symm
      have heq : cInftyToF12.{u} ⊤ hV = cInftyTopIsoF12.{u}.hom := by
        rw [← Category.id_comp (cInftyToF12.{u} ⊤ hV), ← cInftyTopIsoF12.{u}.hom_inv_id,
          Category.assoc, hinit, ← Category.assoc, cInftyTopIsoF12.{u}.hom_inv_id, Category.id_comp]
      rw [heq, ← spmBaseOver_hom_eq_initialHom _ cInftyTopIsoF12.{u}.inv]
      exact cInftyTopIsoF12.{u}.hom_inv_id
    · have hgen : V = cInftyGenericOpen := eq_cInftyGenericOpen_of_true_mem_false_not_mem hV hF
      subst hgen; dsimp only [cInftyToF12]
      rw [Subsingleton.elim (homOfLE (cInftyGenericOpen_le_of_true_mem hV)) (𝟙 _), op_id,
        cInftySheaf.{u}.obj.map_id, Category.id_comp,
        ← spmBaseOver_hom_eq_initialHom _ cInftyGenericStalkIsoF12.{u}.inv]
      exact cInftyGenericStalkIsoF12.{u}.hom_inv_id
  inv_hom_id := (spmBaseOver_hom_eq_initialHom f12Base.{u} _).trans
    (spmBaseOver_hom_eq_initialHom f12Base.{u} _).symm

/-- On every open neighborhood `V` of `True` in Sierpiński space, `cInftyToF12 V hV` is an
isomorphism onto $\mathbf{F}_{1^2}$. -/
instance isIso_cInftyToF12 (V : Opens (TopCat.of Prop)) (hV : (True : Prop) ∈ V) :
    IsIso (cInftyToF12.{u} V hV) := (cInftyToF12Iso.{u} V hV).isIso_hom

@[simp, grind =] theorem cInftyToF12Iso_hom (V : Opens (TopCat.of Prop))
    (hV : (True : Prop) ∈ V) : (cInftyToF12Iso.{u} V hV).hom = cInftyToF12.{u} V hV := by rfl

@[simp, grind =] theorem cInftyToF12Iso_inv (V : Opens (TopCat.of Prop))
    (hV : (True : Prop) ∈ V) : (cInftyToF12Iso.{u} V hV).inv =
      spmBaseOverInitialHom (cInftySheaf.{u}.obj.obj (Opposite.op V)) := by rfl

/-! ### 2. Artin gluing structure sheaf $\mathcal{O}_{\bar{\mathscr{C}}}$ (Definition 7.1) -/

private lemma globalPullback_hom_ext {A B C D : CommSAlgebraOver spmSAlgebraU.{u}}
    {f : A ⟶ C} {g : B ⟶ C} {u v : D ⟶ pullback f g}
    (hfst : u ≫ pullbackFst f g = v ≫ pullbackFst f g)
    (hsnd : u ≫ pullbackSnd f g = v ≫ pullbackSnd f g) : u = v :=
  CommSAlgebraOver.hom_ext fun k x ↦ Subtype.ext (Prod.ext
    (congrArg (fun ψ : D ⟶ A ↦ ψ.toHom.toHom.app k x) hfst)
    (congrArg (fun ψ : D ⟶ B ↦ ψ.toHom.toHom.app k x) hsnd))

private lemma eqToHom_conj_comp_global {A B C A' B' C' : CommSAlgebraOver spmSAlgebraU.{u}}
    (hA : A' = A) (hB' : B = B') (hB : B' = B) (hC' : C = C') (f : A ⟶ B) (g : B ⟶ C) :
    (eqToHom hA ≫ f ≫ eqToHom hB') ≫ (eqToHom hB ≫ g ≫ eqToHom hC') =
      eqToHom hA ≫ (f ≫ g) ≫ eqToHom hC' := by subst hA hB hC'; simp

private lemma eqToHom_conj_id_global {A B : CommSAlgebraOver spmSAlgebraU.{u}}
    (h : A = B) (f : B ⟶ B) (hf : f = 𝟙 B) :
    eqToHom h ≫ f ≫ eqToHom h.symm = 𝟙 A := by subst h; rw [hf]; simp

/-- Artin-glued section algebra $\mathcal{O}_{\bar{\mathscr{C}}}(U)$ on $U \subseteq
|\bar{\mathscr{C}}|$: fiber product over $\mathbf{F}_{1^2}$ for nonempty $U$, and
`f12TerminalAlg` for $\varnothing$. -/
def globalCurveObj (U : Opens (TopCat.of GlobalCurveSpace)) :
    CommSAlgebraOver spmSAlgebraU.{u} := by
  classical
  exact if hU : (U : Set GlobalCurveSpace).Nonempty then
    pullback (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
      (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU))
  else f12TerminalAlg.{u}

theorem globalCurveObj_of_nonempty {U : Opens (TopCat.of GlobalCurveSpace)}
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveObj.{u} U =
      pullback (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
        (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU)) := by
  classical exact dite_eq_left hU

theorem globalCurveObj_of_empty {U : Opens (TopCat.of GlobalCurveSpace)}
    (hU : ¬ (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveObj.{u} U = f12TerminalAlg.{u} := by classical exact dite_eq_right hU

@[simp] theorem globalCurveObj_bot : globalCurveObj.{u} ⊥ = f12TerminalAlg.{u} :=
  globalCurveObj_of_empty (by simp)

private lemma eq_of_global_empty {A : CommSAlgebraOver spmSAlgebraU.{u}}
    {V : Opens (TopCat.of GlobalCurveSpace)} (hV : ¬ (V : Set GlobalCurveSpace).Nonempty)
    (φ ψ : A ⟶ globalCurveObj.{u} V) : φ = ψ := by
  simpa using congrArg (· ≫ eqToHom (globalCurveObj_of_empty hV).symm)
    ((eq_f12TerminalHom (φ ≫ eqToHom (globalCurveObj_of_empty hV))).trans
      (eq_f12TerminalHom (ψ ≫ eqToHom (globalCurveObj_of_empty hV))).symm)

/-- Restriction morphism `globalCurveObj U ⟶ globalCurveObj V` for $V \le U$. -/
def globalCurveMap {V U : Opens (TopCat.of GlobalCurveSpace)} (hVU : V ≤ U) :
    globalCurveObj.{u} U ⟶ globalCurveObj.{u} V := by
  classical
  exact if hV : (V : Set GlobalCurveSpace).Nonempty then
    eqToHom (globalCurveObj_of_nonempty (hV.mono (SetLike.coe_subset_coe.2 hVU))) ≫
      pullbackLift (finCurveToF12.{u} (finPreimage V) (finPreimage_nonempty_of_nonempty hV))
        (cInftyToF12.{u} (infPreimage V) (true_mem_infPreimage_of_nonempty hV))
        (pullbackFst _ _ ≫ finCurveSheaf.{u}.obj.map (homOfLE (finPreimage_mono hVU)).op)
        (pullbackSnd _ _ ≫ cInftySheaf.{u}.obj.map (homOfLE (infPreimage_mono hVU)).op)
        (by rw [Category.assoc, finCurveSheaf_map_comp_finCurveToF12, Category.assoc,
          cInftySheaf_map_comp_cInftyToF12, pullbackFst_comp_eq_pullbackSnd_comp]) ≫
      eqToHom (globalCurveObj_of_nonempty hV).symm
  else f12TerminalHom (globalCurveObj.{u} U) ≫ eqToHom (globalCurveObj_of_empty hV).symm

theorem globalCurveMap_of_nonempty {V U : Opens (TopCat.of GlobalCurveSpace)} (hVU : V ≤ U)
    (hV : (V : Set GlobalCurveSpace).Nonempty) :
    globalCurveMap.{u} hVU =
      eqToHom (globalCurveObj_of_nonempty (hV.mono (SetLike.coe_subset_coe.2 hVU))) ≫
        pullbackLift (finCurveToF12.{u} (finPreimage V) (finPreimage_nonempty_of_nonempty hV))
          (cInftyToF12.{u} (infPreimage V) (true_mem_infPreimage_of_nonempty hV))
          (pullbackFst _ _ ≫ finCurveSheaf.{u}.obj.map (homOfLE (finPreimage_mono hVU)).op)
          (pullbackSnd _ _ ≫ cInftySheaf.{u}.obj.map (homOfLE (infPreimage_mono hVU)).op)
          (by rw [Category.assoc, finCurveSheaf_map_comp_finCurveToF12, Category.assoc,
            cInftySheaf_map_comp_cInftyToF12, pullbackFst_comp_eq_pullbackSnd_comp]) ≫
        eqToHom (globalCurveObj_of_nonempty hV).symm := by classical exact dite_eq_left hV

theorem globalCurveMap_of_empty {V U : Opens (TopCat.of GlobalCurveSpace)} (hVU : V ≤ U)
    (hV : ¬ (V : Set GlobalCurveSpace).Nonempty) :
    globalCurveMap.{u} hVU =
      f12TerminalHom (globalCurveObj.{u} U) ≫ eqToHom (globalCurveObj_of_empty hV).symm := by
  classical exact dite_eq_right hV

private theorem globalCurveMap_id (U : Opens (TopCat.of GlobalCurveSpace)) :
    globalCurveMap.{u} (le_refl U) = 𝟙 (globalCurveObj.{u} U) := by
  by_cases hU : (U : Set GlobalCurveSpace).Nonempty
  · rw [globalCurveMap_of_nonempty (le_refl U) hU]
    refine eqToHom_conj_id_global (globalCurveObj_of_nonempty hU) _ (globalPullback_hom_ext ?_ ?_)
    · rw [pullbackLift_comp_fst, Category.id_comp, Subsingleton.elim (homOfLE _) (𝟙 _), op_id,
        finCurveSheaf.{u}.obj.map_id, Category.comp_id]
    · rw [pullbackLift_comp_snd, Category.id_comp, Subsingleton.elim (homOfLE _) (𝟙 _), op_id,
        cInftySheaf.{u}.obj.map_id, Category.comp_id]
  · exact eq_of_global_empty hU _ _

private theorem globalCurveMap_comp {W V U : Opens (TopCat.of GlobalCurveSpace)}
    (hWV : W ≤ V) (hVU : V ≤ U) :
    globalCurveMap.{u} (hWV.trans hVU) = globalCurveMap.{u} hVU ≫ globalCurveMap.{u} hWV := by
  by_cases hW : (W : Set GlobalCurveSpace).Nonempty
  · rw [globalCurveMap_of_nonempty (hWV.trans hVU) hW,
      globalCurveMap_of_nonempty hVU (hW.mono (SetLike.coe_subset_coe.2 hWV)),
      globalCurveMap_of_nonempty hWV hW, eqToHom_conj_comp_global]
    congr 2; apply globalPullback_hom_ext
    · simp only [Category.assoc, pullbackLift_comp_fst]
      rw [← Category.assoc, pullbackLift_comp_fst, Category.assoc,
        ← finCurveSheaf.{u}.obj.map_comp]; congr 2
    · simp only [Category.assoc, pullbackLift_comp_snd]
      rw [← Category.assoc, pullbackLift_comp_snd, Category.assoc,
        ← cInftySheaf.{u}.obj.map_comp]; congr 2
  · exact eq_of_global_empty hW _ _

/-- Structure presheaf $\mathcal{O}_{\bar{\mathscr{C}}}$ of the global absolute curve on
`TopCat.of GlobalCurveSpace`. -/
def globalCurvePresheaf :
    TopCat.Presheaf (CommSAlgebraOver spmSAlgebraU.{u}) (TopCat.of GlobalCurveSpace) where
  obj U := globalCurveObj.{u} U.unop
  map f := globalCurveMap.{u} (leOfHom f.unop)
  map_id U := globalCurveMap_id U.unop
  map_comp f g := globalCurveMap_comp (leOfHom g.unop) (leOfHom f.unop)

private def globalCurvePresheafIsoFin (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurvePresheaf.{u}.obj (Opposite.op U) ≅
      finCurveSheaf.{u}.obj.obj (Opposite.op (finPreimage U)) :=
  let hT := true_mem_infPreimage_of_nonempty hU
  (eqToIso (globalCurveObj_of_nonempty hU)).trans
    { hom := pullbackFst _ _
      inv := pullbackLift _ _ (𝟙 _)
        (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU) ≫
          (cInftyToF12Iso.{u} (infPreimage U) hT).inv)
        (by rw [Category.id_comp, Category.assoc, ← cInftyToF12Iso_hom (infPreimage U) hT,
          (cInftyToF12Iso.{u} (infPreimage U) hT).inv_hom_id, Category.comp_id])
      hom_inv_id := globalPullback_hom_ext
        (by rw [Category.assoc, pullbackLift_comp_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullbackLift_comp_snd, ← Category.assoc,
          pullbackFst_comp_eq_pullbackSnd_comp, Category.assoc,
          ← cInftyToF12Iso_hom (infPreimage U) hT,
          (cInftyToF12Iso.{u} (infPreimage U) hT).hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := pullbackLift_comp_fst _ _ _ _ _ }

private lemma globalCurvePresheaf_map_comp_isoFin {V U : Opens (TopCat.of GlobalCurveSpace)}
    (f : V ⟶ U) (hV : (V : Set GlobalCurveSpace).Nonempty) :
    globalCurvePresheaf.{u}.map f.op ≫ (globalCurvePresheafIsoFin.{u} V hV).hom =
      (globalCurvePresheafIsoFin.{u} U (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f)))).hom ≫
        finCurveSheaf.{u}.obj.map (homOfLE (finPreimage_mono (leOfHom f))).op := by
  dsimp only [globalCurvePresheafIsoFin, globalCurvePresheaf]
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom,
    globalCurveMap_of_nonempty (leOfHom f) hV]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    pullbackLift_comp_fst]

private lemma finCurve_eq_of_empty (E : CommSAlgebraOver spmSAlgebraU.{u})
    {W : Opens (TopCat.of (PrimeSpectrum ℤ))} (hW : ¬ (W : Set (PrimeSpectrum ℤ)).Nonempty)
    (φ ψ : E ⟶ finCurveSheaf.{u}.obj.obj (Opposite.op W)) : φ = ψ := by
  have hbot : W = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.1 hW); subst hbot
  simpa using congrArg (· ≫ eqToHom finCurveSheaf_obj_bot.{u}.symm)
    ((eq_f12TerminalHom (φ ≫ eqToHom finCurveSheaf_obj_bot.{u})).trans
      (eq_f12TerminalHom (ψ ≫ eqToHom finCurveSheaf_obj_bot.{u})).symm)

/-- The Artin-glued structure presheaf `globalCurvePresheaf` on `TopCat.of GlobalCurveSpace` is a
sheaf, deduced directly from the sheaf condition on `finCurveSheaf`. -/
theorem isSheaf_globalCurvePresheaf : TopCat.Presheaf.IsSheaf globalCurvePresheaf.{u} := by
  intro E U S hS x hx
  by_cases hU : (U : Set GlobalCurveSpace).Nonempty
  · rw [Opens.mem_grothendieckTopology] at hS
    let S_fin : Sieve (finPreimage U) :=
      { arrows := fun W _ ↦ ∃ (V : Opens _) (f : V ⟶ U), S f ∧ W ≤ finPreimage V
        downward_closed := fun ⟨V, f, hf, hWV⟩ g ↦ ⟨V, f, hf, (leOfHom g).trans hWV⟩ }
    have hS_fin : S_fin ∈ Opens.grothendieckTopology _ (finPreimage U) := by
      rw [Opens.mem_grothendieckTopology]; intro p hp
      obtain ⟨V, f, hf, hpV⟩ := hS (toFin p) hp
      exact ⟨finPreimage V, homOfLE (finPreimage_mono (leOfHom f)), ⟨V, f, hf, le_rfl⟩, hpV⟩
    let piece {W : Opens _} (V : Opens _) (f : V ⟶ U) (hf : S f)
        (hV : (V : Set GlobalCurveSpace).Nonempty) (hWV : W ≤ finPreimage V) :
        E ⟶ finCurveSheaf.{u}.obj.obj (Opposite.op W) :=
      x f hf ≫ (globalCurvePresheafIsoFin.{u} V hV).hom ≫
        finCurveSheaf.{u}.obj.map (homOfLE hWV).op
    have hpiece_eq : ∀ {W : Opens _} (_ : (W : Set (PrimeSpectrum ℤ)).Nonempty)
        (V₁ V₂ : Opens _) (f₁ : V₁ ⟶ U) (hf₁ : S f₁) (hV₁ : (V₁ : Set GlobalCurveSpace).Nonempty)
        (h₁ : W ≤ finPreimage V₁) (f₂ : V₂ ⟶ U) (hf₂ : S f₂)
        (hV₂ : (V₂ : Set GlobalCurveSpace).Nonempty) (h₂ : W ≤ finPreimage V₂),
        piece V₁ f₁ hf₁ hV₁ h₁ = piece V₂ f₂ hf₂ hV₂ h₂ := by
      intro W ⟨w, hw⟩ V₁ V₂ f₁ hf₁ _ h₁ f₂ hf₂ _ h₂
      have hV₁₂ : ((V₁ ⊓ V₂ : Opens _) : Set GlobalCurveSpace).Nonempty := ⟨toFin w, h₁ hw, h₂ hw⟩
      have hW₁₂ : W ≤ finPreimage (V₁ ⊓ V₂) := by rw [finPreimage_inf]; exact le_inf h₁ h₂
      have hcomp := congrArg (· ≫ (globalCurvePresheafIsoFin.{u} (V₁ ⊓ V₂) hV₁₂).hom ≫
          finCurveSheaf.{u}.obj.map (homOfLE hW₁₂).op)
        (hx (homOfLE inf_le_left) (homOfLE inf_le_right) hf₁ hf₂ (Subsingleton.elim _ _))
      have hside {V : Opens _} (f : V ⟶ U) (hf : S f) (hV : (V : Set GlobalCurveSpace).Nonempty)
          (hWV : W ≤ finPreimage V) (h12 : V₁ ⊓ V₂ ≤ V) :
          (x f hf ≫ globalCurvePresheaf.{u}.map (homOfLE h12).op) ≫
            (globalCurvePresheafIsoFin.{u} (V₁ ⊓ V₂) hV₁₂).hom ≫
            finCurveSheaf.{u}.obj.map (homOfLE hW₁₂).op = piece V f hf hV hWV := by
        dsimp only [piece]; rw [Category.assoc, ← Category.assoc (globalCurvePresheaf.{u}.map _),
          globalCurvePresheaf_map_comp_isoFin (homOfLE h12) hV₁₂, Category.assoc,
          ← finCurveSheaf.{u}.obj.map_comp, ← op_comp]; congr 3
      exact (hside f₁ hf₁ _ h₁ inf_le_left).symm.trans
        (hcomp.trans (hside f₂ hf₂ _ h₂ inf_le_right))
    classical
    let y : Presieve.FamilyOfElements (finCurveSheaf.{u}.obj ⋙ coyoneda.obj (Opposite.op E))
        S_fin.arrows := fun {W} _ hg ↦
      if hW : (W : Set (PrimeSpectrum ℤ)).Nonempty then
        piece hg.choose hg.choose_spec.choose hg.choose_spec.choose_spec.1
          (hW.elim fun w hw ↦ ⟨toFin w, hg.choose_spec.choose_spec.2 hw⟩)
          hg.choose_spec.choose_spec.2
      else f12TerminalHom E ≫ eqToHom (by
        have hbot : W = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.1 hW)
        rw [hbot, finCurveSheaf_obj_bot.{u}] :
          finCurveSheaf.{u}.obj.obj (Opposite.op W) = f12TerminalAlg.{u}).symm
    have hy : y.Compatible := fun {W₁ W₂ Z} k₁ k₂ g₁ g₂ hg₁ hg₂ _ ↦ by
      by_cases hZ : (Z : Set (PrimeSpectrum ℤ)).Nonempty
      · change y g₁ hg₁ ≫ _ = y g₂ hg₂ ≫ _
        dsimp only [y]
        rw [dite_eq_left (hZ.mono (SetLike.coe_subset_coe.2 (leOfHom k₁))),
          dite_eq_left (hZ.mono (SetLike.coe_subset_coe.2 (leOfHom k₂)))]
        dsimp only [piece]
        rw [Category.assoc, Category.assoc, ← finCurveSheaf.{u}.obj.map_comp, ← op_comp,
          Category.assoc, Category.assoc, ← finCurveSheaf.{u}.obj.map_comp, ← op_comp]
        exact hpiece_eq hZ _ _ _ _ _ _ _ _ _ _
      · exact finCurve_eq_of_empty E hZ _ _
    have hfinSheaf := finCurveSheaf.{u}.2 E S_fin hS_fin
    let t := hfinSheaf.amalgamate y hy ≫ (globalCurvePresheafIsoFin.{u} U hU).inv
    refine ⟨t, fun V f hf ↦ ?_, fun s hs ↦ ?_⟩
    · by_cases hV : (V : Set GlobalCurveSpace).Nonempty
      · have hg_fin : S_fin (homOfLE (finPreimage_mono (leOfHom f))) := ⟨V, f, hf, le_rfl⟩
        have hfinV := finPreimage_nonempty_of_nonempty hV
        refine (cancel_mono (globalCurvePresheafIsoFin.{u} V hV).hom).1 ?_
        change (t ≫ globalCurvePresheaf.{u}.map f.op) ≫ _ = _
        dsimp only [t]; rw [Category.assoc, globalCurvePresheaf_map_comp_isoFin f hV,
          ← Category.assoc, Category.assoc (hfinSheaf.amalgamate y hy),
          (globalCurvePresheafIsoFin.{u} U hU).inv_hom_id, Category.comp_id]
        refine (hfinSheaf.valid_glue hy _ hg_fin).trans ?_
        dsimp only [y]; rw [dite_eq_left hfinV, hpiece_eq hfinV _ V _ _ _ _ f hf hV le_rfl]
        dsimp only [piece]; rw [Subsingleton.elim (homOfLE (le_refl _)) (𝟙 _), op_id,
          finCurveSheaf.{u}.obj.map_id, Category.comp_id]
      · exact eq_of_global_empty hV _ _
    · have hs_fin : s ≫ (globalCurvePresheafIsoFin.{u} U hU).hom = hfinSheaf.amalgamate y hy :=
        hfinSheaf.isSeparatedFor.ext fun W g hg ↦ by
          rw [hfinSheaf.valid_glue hy g hg]
          by_cases hW : (W : Set (PrimeSpectrum ℤ)).Nonempty
          · dsimp only [y]; rw [dite_eq_left hW]
            have hV : (hg.choose : Set GlobalCurveSpace).Nonempty :=
              hW.elim fun w hw ↦ ⟨toFin w, hg.choose_spec.choose_spec.2 hw⟩
            change (s ≫ (globalCurvePresheafIsoFin.{u} U hU).hom) ≫
              finCurveSheaf.{u}.obj.map g.op = _
            rw [Subsingleton.elim g (homOfLE hg.choose_spec.choose_spec.2 ≫
                homOfLE (finPreimage_mono (leOfHom hg.choose_spec.choose))), op_comp,
              finCurveSheaf.{u}.obj.map_comp, Category.assoc,
              ← Category.assoc (globalCurvePresheafIsoFin.{u} U _).hom,
              ← globalCurvePresheaf_map_comp_isoFin hg.choose_spec.choose hV, ← Category.assoc s,
              ← Category.assoc s, show s ≫ globalCurvePresheaf.{u}.map hg.choose_spec.choose.op =
                x hg.choose_spec.choose hg.choose_spec.choose_spec.1 from
                hs _ hg.choose_spec.choose_spec.1, Category.assoc]
          · exact finCurve_eq_of_empty E hW _ _
      simpa [t, Category.assoc, (globalCurvePresheafIsoFin.{u} U hU).hom_inv_id] using
        congrArg (· ≫ (globalCurvePresheafIsoFin.{u} U hU).inv) hs_fin
  · exact ⟨f12TerminalHom E ≫ eqToHom (globalCurveObj_of_empty hU).symm,
      fun V f _ ↦ eq_of_global_empty (fun hVne ↦ hU (hVne.mono (SetLike.coe_subset_coe.2
        (leOfHom f)))) _ _, fun _ _ ↦ eq_of_global_empty hU _ _⟩

/-- The Artin-glued structure sheaf $\mathcal{O}_{\bar{\mathscr{C}}}$ of the global absolute
curve $\bar{\mathscr{C}} = (\overline{\mathrm{Spec}\,\mathbf{Z}})_{\mathbf{F}_{1^2}}$. -/
def globalCurveSheaf :
    TopCat.Sheaf (CommSAlgebraOver spmSAlgebraU.{u}) (TopCat.of GlobalCurveSpace) :=
  ⟨globalCurvePresheaf.{u}, isSheaf_globalCurvePresheaf.{u}⟩

@[simp] theorem globalCurveSheaf_obj_of_nonempty {U : Opens (TopCat.of GlobalCurveSpace)}
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.obj (Opposite.op U) =
      pullback (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
        (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU)) :=
  globalCurveObj_of_nonempty hU

@[simp] theorem globalCurveSheaf_obj_bot :
    globalCurveSheaf.{u}.obj.obj (Opposite.op ⊥) = f12TerminalAlg.{u} := globalCurveObj_bot

/-- Restriction map of `globalCurveSheaf` on nonempty $V \le U$. -/
theorem globalCurveSheaf_map_of_nonempty {V U : Opens (TopCat.of GlobalCurveSpace)} (f : V ⟶ U)
    (hV : (V : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.map f.op =
      eqToHom (globalCurveSheaf_obj_of_nonempty
          (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f)))) ≫
        pullbackLift (finCurveToF12.{u} (finPreimage V) (finPreimage_nonempty_of_nonempty hV))
          (cInftyToF12.{u} (infPreimage V) (true_mem_infPreimage_of_nonempty hV))
          (pullbackFst _ _ ≫ finCurveSheaf.{u}.obj.map (homOfLE (finPreimage_mono (leOfHom f))).op)
          (pullbackSnd _ _ ≫ cInftySheaf.{u}.obj.map (homOfLE (infPreimage_mono (leOfHom f))).op)
          (by rw [Category.assoc, finCurveSheaf_map_comp_finCurveToF12, Category.assoc,
            cInftySheaf_map_comp_cInftyToF12, pullbackFst_comp_eq_pullbackSnd_comp]) ≫
        eqToHom (globalCurveSheaf_obj_of_nonempty hV).symm :=
  globalCurveMap_of_nonempty (leOfHom f) hV

/-- Canonical isomorphism identifying sections of `globalCurveSheaf` over any nonempty open $U$
with sections of `finCurveSheaf` over `finPreimage U`. -/
def globalCurveObjIsoFinCurve (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.obj (Opposite.op U) ≅
      finCurveSheaf.{u}.obj.obj (Opposite.op (finPreimage U)) :=
  globalCurvePresheafIsoFin.{u} U hU

@[simp] theorem globalCurveObjIsoFinCurve_hom (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    (globalCurveObjIsoFinCurve.{u} U hU).hom =
      eqToHom (globalCurveSheaf_obj_of_nonempty hU) ≫ pullbackFst
        (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
        (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU)) := by rfl

/-- Naturality of `(globalCurveObjIsoFinCurve U hU).hom` under open inclusions. -/
theorem globalCurveSheaf_map_comp_isoFinCurve {V U : Opens (TopCat.of GlobalCurveSpace)}
    (f : V ⟶ U) (hV : (V : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.map f.op ≫ (globalCurveObjIsoFinCurve.{u} V hV).hom =
      (globalCurveObjIsoFinCurve.{u} U (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f)))).hom ≫
        finCurveSheaf.{u}.obj.map (homOfLE (finPreimage_mono (leOfHom f))).op :=
  globalCurvePresheaf_map_comp_isoFin f hV

/-- Generic-point specialization $\mathcal{O}_{\bar{\mathscr{C}}}(U) \longrightarrow
\mathbf{F}_{1^2}$ on every nonempty open subset $U \subseteq |\bar{\mathscr{C}}|$. -/
def globalCurveToGeneric (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ f12Base.{u} :=
  (globalCurveObjIsoFinCurve.{u} U hU).hom ≫
    finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU)

/-- `globalCurveToGeneric` agrees with `cInftyToF12` via the Artin pullback square. -/
theorem globalCurveToGeneric_eq_cInfty (U : Opens (TopCat.of GlobalCurveSpace))
    (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveToGeneric.{u} U hU =
      eqToHom (globalCurveSheaf_obj_of_nonempty hU) ≫
        pullbackSnd (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
          (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU)) ≫
        cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU) := by
  rw [globalCurveToGeneric, globalCurveObjIsoFinCurve_hom, Category.assoc,
    pullbackFst_comp_eq_pullbackSnd_comp]

@[simp, grind =] theorem globalCurveSheaf_map_comp_toGeneric
    {V U : Opens (TopCat.of GlobalCurveSpace)} (f : V ⟶ U)
    (hV : (V : Set GlobalCurveSpace).Nonempty) :
    globalCurveSheaf.{u}.obj.map f.op ≫ globalCurveToGeneric.{u} V hV =
      globalCurveToGeneric.{u} U (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f))) := by
  dsimp only [globalCurveToGeneric]
  rw [← Category.assoc, globalCurveSheaf_map_comp_isoFinCurve f hV, Category.assoc,
    finCurveSheaf_map_comp_finCurveToF12]

/-- Prime stalk evaluation $\mathcal{O}_{\bar{\mathscr{C}}}(U) \longrightarrow
\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$ for $(p) \in U$. -/
def globalCurveEvalPrime (U : Opens (TopCat.of GlobalCurveSpace)) (p : ℕ) (hp : p.Prime)
    (hU : toFin (primePoint p hp) ∈ U) :
    globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ finPrimeStalkAlg.{u} p :=
  (globalCurveObjIsoFinCurve.{u} U ⟨toFin (primePoint p hp), hU⟩).hom ≫
    finCurveEvalPrime.{u} (finPreimage U) p hp (mem_finPreimage_iff.2 hU)

@[simp, grind =] theorem globalCurveEvalPrime_comp_aug
    (U : Opens (TopCat.of GlobalCurveSpace)) (p : ℕ) (hp : p.Prime)
    (hU : toFin (primePoint p hp) ∈ U) :
    globalCurveEvalPrime.{u} U p hp hU ≫ finPrimeStalkAug.{u} p =
      globalCurveToGeneric.{u} U ⟨toFin (primePoint p hp), hU⟩ := by
  dsimp only [globalCurveEvalPrime, globalCurveToGeneric]
  rw [Category.assoc, finCurveEvalPrime_comp_aug]

@[simp, grind =] theorem globalCurveSheaf_map_comp_evalPrime
    {V U : Opens (TopCat.of GlobalCurveSpace)} (f : V ⟶ U) (p : ℕ) (hp : p.Prime)
    (hV : toFin (primePoint p hp) ∈ V) :
    globalCurveSheaf.{u}.obj.map f.op ≫ globalCurveEvalPrime.{u} V p hp hV =
      globalCurveEvalPrime.{u} U p hp (leOfHom f hV) := by
  dsimp only [globalCurveEvalPrime]
  rw [← Category.assoc, globalCurveSheaf_map_comp_isoFinCurve f ⟨toFin (primePoint p hp), hV⟩,
    Category.assoc, finCurveSheaf_map_comp_evalPrime]

/-! ### 3. Explicit filtered-colimit stalk isomorphisms at $\eta_{\mathrm{global}}$ and $(p)$ -/

private def pushfinOpen (W : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    Opens (TopCat.of GlobalCurveSpace) :=
  ⟨toFin '' W, isOpenEmbedding_toFin.isOpenMap W W.isOpen⟩

private lemma mem_pushfinOpen (W : Opens (TopCat.of (PrimeSpectrum ℤ))) (x : PrimeSpectrum ℤ)
    (hx : x ∈ W) : toFin x ∈ pushfinOpen W :=
  ⟨x, hx, rfl⟩

private lemma finPreimage_pushfinOpen (W : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    finPreimage (pushfinOpen W) = W :=
  Opens.ext (Set.preimage_image_eq (W : Set (PrimeSpectrum ℤ)) toFin_injective)

private lemma pushfinNhds_mem (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace) (hz₀ : toFin x₀ = z₀)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀) : z₀ ∈ pushfinOpen W.1 :=
  hz₀ ▸ mem_pushfinOpen W.1 x₀ W.2

private def pushfinNhds (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace) (hz₀ : toFin x₀ = z₀)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀) :
    OpenNhds (X := TopCat.of GlobalCurveSpace) z₀ :=
  ⟨pushfinOpen W.1, pushfinNhds_mem x₀ z₀ hz₀ W⟩

private abbrev pushfinIncOpen (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace) (hz₀ : toFin x₀ = z₀)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀) : Opens (TopCat.of GlobalCurveSpace) :=
  (OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) z₀).obj (pushfinNhds x₀ z₀ hz₀ W)

private lemma pushfinNhds_nonempty (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace)
    (hz₀ : toFin x₀ = z₀) (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀) :
    (pushfinIncOpen x₀ z₀ hz₀ W : Set GlobalCurveSpace).Nonempty :=
  ⟨z₀, (pushfinNhds x₀ z₀ hz₀ W).2⟩

private lemma finPreimage_inclusion_pushfinNhds (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace)
    (hz₀ : toFin x₀ = z₀) (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀) :
    finPreimage (pushfinIncOpen x₀ z₀ hz₀ W) =
      (OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).obj W := by
  change finPreimage (pushfinOpen W.1) = W.1
  exact finPreimage_pushfinOpen W.1

private def pushfinNhdsFunctor (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace)
    (hz₀ : toFin x₀ = z₀) :
    (OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀)ᵒᵖ ⥤
      (OpenNhds (X := TopCat.of GlobalCurveSpace) z₀)ᵒᵖ where
  obj W := Opposite.op (pushfinNhds x₀ z₀ hz₀ W.unop)
  map f :=
    let hle : pushfinNhds x₀ z₀ hz₀ _ ≤ pushfinNhds x₀ z₀ hz₀ _ :=
      Set.image_mono (leOfHom f.unop)
    (homOfLE hle).op

private lemma final_pushfinNhdsFunctor (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace)
    (hz₀ : toFin x₀ = z₀) :
    (pushfinNhdsFunctor x₀ z₀ hz₀).Final := by
  refine Functor.Final.mk fun U ↦ ?_
  let W₀ : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀ :=
    ⟨finPreimage U.unop.1, by rw [mem_finPreimage_iff, hz₀]; exact U.unop.2⟩
  have hW₀ : pushfinNhds x₀ z₀ hz₀ W₀ ≤ U.unop := Set.image_preimage_subset toFin U.unop.1
  have : Nonempty (StructuredArrow U (pushfinNhdsFunctor x₀ z₀ hz₀)) :=
    ⟨StructuredArrow.mk (homOfLE hW₀).op⟩
  refine isConnected_of_zigzag fun A B ↦ ?_
  let W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀ := A.right.unop ⊓ B.right.unop
  have hWA : pushfinNhds x₀ z₀ hz₀ W ≤ pushfinNhds x₀ z₀ hz₀ A.right.unop :=
    Set.image_mono inf_le_left
  have hWU : pushfinNhds x₀ z₀ hz₀ W ≤ U.unop := hWA.trans (leOfHom A.hom.unop)
  let C : StructuredArrow U (pushfinNhdsFunctor x₀ z₀ hz₀) := StructuredArrow.mk (homOfLE hWU).op
  have fAC : A ⟶ C := StructuredArrow.homMk (homOfLE inf_le_left).op (Subsingleton.elim _ _)
  have fBC : B ⟶ C := StructuredArrow.homMk (homOfLE inf_le_right).op (Subsingleton.elim _ _)
  exact ⟨[C, B],
    List.IsChain.cons_cons (Or.inl ⟨fAC⟩)
      (List.IsChain.cons_cons (Or.inr ⟨fBC⟩) (List.IsChain.singleton B)), rfl⟩

private lemma finCurve_map_eqToHom {A B A' B' : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hA : A = A') (hB : B = B') (f : A ⟶ B) (f' : A' ⟶ B') :
    finCurveSheaf.{u}.obj.map f.op ≫
        eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V)) hA) =
      eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V)) hB) ≫
        finCurveSheaf.{u}.obj.map f'.op := by
  subst hA hB
  rw [Subsingleton.elim f f', eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

private lemma pushfinSheafNatIso_naturality (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace)
    (hz₀ : toFin x₀ = z₀) (W₁ W₂ : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀)
    (g : W₂ ⟶ W₁) :
    let fInf : pushfinNhds x₀ z₀ hz₀ W₂ ⟶ pushfinNhds x₀ z₀ hz₀ W₁ :=
      homOfLE (Set.image_mono (leOfHom g) :
        pushfinNhds x₀ z₀ hz₀ W₂ ≤ pushfinNhds x₀ z₀ hz₀ W₁)
    globalCurveSheaf.{u}.obj.map
        ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) z₀).map fInf).op ≫
      ((globalCurveObjIsoFinCurve.{u} (pushfinIncOpen x₀ z₀ hz₀ W₂)
          (pushfinNhds_nonempty x₀ z₀ hz₀ W₂)).hom ≫
        eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
          (finPreimage_inclusion_pushfinNhds x₀ z₀ hz₀ W₂))) =
    ((globalCurveObjIsoFinCurve.{u} (pushfinIncOpen x₀ z₀ hz₀ W₁)
          (pushfinNhds_nonempty x₀ z₀ hz₀ W₁)).hom ≫
        eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
          (finPreimage_inclusion_pushfinNhds x₀ z₀ hz₀ W₁))) ≫
      finCurveSheaf.{u}.obj.map
        ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).map g).op := by
  intro fInf
  rw [← Category.assoc, globalCurveSheaf_map_comp_isoFinCurve, Category.assoc]
  exact congrArg (_ ≫ ·) (finCurve_map_eqToHom
    (finPreimage_inclusion_pushfinNhds x₀ z₀ hz₀ W₂)
    (finPreimage_inclusion_pushfinNhds x₀ z₀ hz₀ W₁) _ _)

private def pushfinSheafNatIso (x₀ : PrimeSpectrum ℤ) (z₀ : GlobalCurveSpace)
    (hz₀ : toFin x₀ = z₀) :
    pushfinNhdsFunctor x₀ z₀ hz₀ ⋙
        (OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) z₀).op ⋙
        globalCurveSheaf.{u}.obj ≅
      (OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).op ⋙
        finCurveSheaf.{u}.obj :=
  NatIso.ofComponents
    (fun W ↦
      (globalCurveObjIsoFinCurve.{u} (pushfinIncOpen x₀ z₀ hz₀ W.unop)
          (pushfinNhds_nonempty x₀ z₀ hz₀ W.unop)).trans
        (eqToIso (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
          (finPreimage_inclusion_pushfinNhds x₀ z₀ hz₀ W.unop))))
    (fun {W₁ W₂} f ↦ pushfinSheafNatIso_naturality x₀ z₀ hz₀ W₁.unop W₂.unop f.unop)

private noncomputable def isColimit_of_pushfin {x₀ : PrimeSpectrum ℤ} {z₀ : GlobalCurveSpace}
    (hz₀ : toFin x₀ = z₀)
    {c : Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) z₀).op ⋙
        globalCurveSheaf.{u}.obj)}
    {cFin : Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).op ⋙
        finCurveSheaf.{u}.obj)}
    (hcFin : Limits.IsColimit cFin) (hpt : cFin.pt = c.pt)
    (hι : ∀ W : (OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀)ᵒᵖ,
      (pushfinSheafNatIso.{u} x₀ z₀ hz₀).hom.app W ≫ (cFin.ι.app W ≫ eqToHom hpt) =
        (c.whisker (pushfinNhdsFunctor x₀ z₀ hz₀)).ι.app W) :
    Limits.IsColimit c := by
  have := final_pushfinNhdsFunctor x₀ z₀ hz₀
  have hcomp : ∀ W : (OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀)ᵒᵖ,
      cFin.ι.app W ≫ eqToHom hpt =
        (pushfinSheafNatIso.{u} x₀ z₀ hz₀).inv.app W ≫
          (c.whisker (pushfinNhdsFunctor x₀ z₀ hz₀)).ι.app W := by
    intro W
    change cFin.ι.app W ≫ eqToHom hpt =
      ((pushfinSheafNatIso.{u} x₀ z₀ hz₀).app W).inv ≫
        (c.whisker (pushfinNhdsFunctor x₀ z₀ hz₀)).ι.app W
    rw [Iso.eq_inv_comp]
    exact hι W
  have e : cFin ≅
      (Limits.Cocone.precompose (pushfinSheafNatIso.{u} x₀ z₀ hz₀).inv).obj
        (c.whisker (pushfinNhdsFunctor x₀ z₀ hz₀)) :=
    Limits.Cocone.ext (eqToIso hpt) hcomp
  exact (Functor.Final.isColimitWhiskerEquiv (pushfinNhdsFunctor x₀ z₀ hz₀) c)
    ((Limits.IsColimit.precomposeInvEquiv (pushfinSheafNatIso.{u} x₀ z₀ hz₀)
      (c.whisker (pushfinNhdsFunctor x₀ z₀ hz₀))) (Limits.IsColimit.ofIsoColimit hcFin e))

/-- Generic stalk cocone over `(OpenNhds etaGlobal).op ⋙ globalCurveSheaf.obj` with apex
`f12Base`. -/
@[expose] def globalCurveGenericStalkCocone :
    Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) etaGlobal).op ⋙
        globalCurveSheaf.{u}.obj) where
  pt := f12Base.{u}
  ι :=
    { app := fun U ↦ globalCurveToGeneric.{u} U.unop.1 ⟨etaGlobal, U.unop.2⟩
      naturality := fun _ V f ↦
        (globalCurveSheaf_map_comp_toGeneric
          ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) etaGlobal).map f.unop)
          ⟨etaGlobal, V.unop.2⟩).trans (Category.comp_id _).symm }

@[simp] theorem globalCurveGenericStalkCocone_pt :
    globalCurveGenericStalkCocone.{u}.pt = f12Base.{u} := by rfl

@[simp, grind =] theorem globalCurveGenericStalkCocone_ι_app
    (U : OpenNhds (X := TopCat.of GlobalCurveSpace) etaGlobal) :
    globalCurveGenericStalkCocone.{u}.ι.app (Opposite.op U) =
      globalCurveToGeneric.{u} U.1 ⟨etaGlobal, U.2⟩ := by rfl

private lemma comp_eqToHom_refl {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    f ≫ eqToHom (rfl : Y = Y) = f := by
  rw [eqToHom_refl, Category.comp_id]

private lemma eqToHom_finCurveGeneric (V₁ V₂ : Opens (TopCat.of (PrimeSpectrum ℤ)))
    (hV : V₁ = V₂) (h₁ : (V₁ : Set (PrimeSpectrum ℤ)).Nonempty)
    (h₂ : (V₂ : Set (PrimeSpectrum ℤ)).Nonempty) :
    eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V)) hV) ≫
      finCurveToF12.{u} V₂ h₂ =
    finCurveToF12.{u} V₁ h₁ := by
  subst hV; rw [eqToHom_refl, Category.id_comp]

private lemma finCurveToF12_inclusion_congr
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) botPoint) :
    eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
        (finPreimage_inclusion_pushfinNhds botPoint etaGlobal toFin_botPoint W)) ≫
      finCurveGenericStalkCocone.{u}.ι.app (Opposite.op W) ≫
      eqToHom (rfl : f12Base.{u} = f12Base.{u}) =
    finCurveToF12.{u} (finPreimage (pushfinIncOpen botPoint etaGlobal toFin_botPoint W))
      (finPreimage_nonempty_of_nonempty
        (pushfinNhds_nonempty botPoint etaGlobal toFin_botPoint W)) := by
  have h0 : finCurveGenericStalkCocone.{u}.ι.app (Opposite.op W) ≫
      eqToHom (rfl : f12Base.{u} = f12Base.{u}) =
      finCurveGenericStalkCocone.{u}.ι.app (Opposite.op W) :=
    comp_eqToHom_refl _
  rw [h0, finCurveGenericStalkCocone_ι_app]
  exact eqToHom_finCurveGeneric
    (finPreimage (pushfinIncOpen botPoint etaGlobal toFin_botPoint W))
    ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) botPoint).obj W)
    (finPreimage_inclusion_pushfinNhds botPoint etaGlobal toFin_botPoint W)
    (finPreimage_nonempty_of_nonempty
      (pushfinNhds_nonempty botPoint etaGlobal toFin_botPoint W))
    ⟨botPoint, W.2⟩

private lemma globalCurveGenericStalkCocone_whisker_app
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) botPoint) :
    (globalCurveGenericStalkCocone.{u}.whisker
        (pushfinNhdsFunctor botPoint etaGlobal toFin_botPoint)).ι.app (Opposite.op W) =
      (globalCurveObjIsoFinCurve.{u} (pushfinIncOpen botPoint etaGlobal toFin_botPoint W)
          (pushfinNhds_nonempty botPoint etaGlobal toFin_botPoint W)).hom ≫
        finCurveToF12.{u} (finPreimage (pushfinIncOpen botPoint etaGlobal toFin_botPoint W))
          (finPreimage_nonempty_of_nonempty
            (pushfinNhds_nonempty botPoint etaGlobal toFin_botPoint W)) := rfl

private lemma pushfin_generic_eq
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) botPoint) :
    (pushfinSheafNatIso.{u} botPoint etaGlobal toFin_botPoint).hom.app (Opposite.op W) ≫
      (finCurveGenericStalkCocone.{u}.ι.app (Opposite.op W) ≫
        eqToHom (rfl : f12Base.{u} = f12Base.{u})) =
    (globalCurveGenericStalkCocone.{u}.whisker
      (pushfinNhdsFunctor botPoint etaGlobal toFin_botPoint)).ι.app (Opposite.op W) := by
  change ((globalCurveObjIsoFinCurve.{u} (pushfinIncOpen botPoint etaGlobal toFin_botPoint W)
        (pushfinNhds_nonempty botPoint etaGlobal toFin_botPoint W)).hom ≫
      eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
        (finPreimage_inclusion_pushfinNhds botPoint etaGlobal toFin_botPoint W))) ≫
    finCurveGenericStalkCocone.{u}.ι.app (Opposite.op W) ≫
    eqToHom (rfl : f12Base.{u} = f12Base.{u}) = _
  rw [globalCurveGenericStalkCocone_whisker_app, Category.assoc, finCurveToF12_inclusion_congr W]

/-- `globalCurveGenericStalkCocone` is a colimit cocone, showing the generic stalk of
`globalCurveSheaf` at `etaGlobal` is canonically `f12Base` (`CC.tex:1058, 1073-1076`). -/
def isColimitGlobalCurveGenericStalkCocone :
    Limits.IsColimit globalCurveGenericStalkCocone.{u} :=
  isColimit_of_pushfin toFin_botPoint isColimitFinCurveGenericStalkCocone.{u} rfl
    fun ⟨W⟩ ↦ pushfin_generic_eq W

/-- Scoped `HasColimit` instance for the generic stalk diagram at `etaGlobal`. -/
scoped instance instHasColimitGlobalCurveGenericStalk :
    Limits.HasColimit
      ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) etaGlobal).op ⋙
        globalCurveSheaf.{u}.obj) :=
  ⟨⟨globalCurveGenericStalkCocone.{u}, isColimitGlobalCurveGenericStalkCocone.{u}⟩⟩

/-- Canonical isomorphism identifying the filtered-colimit stalk of `globalCurveSheaf` at
`etaGlobal` ($\eta_{\mathrm{global}}$) with `f12Base` ($\mathbf{F}_{1^2}$,
`CC.tex:1058, 1073-1076`). -/
def globalCurveGenericStalkIsoF12 :
    Limits.colimit
        ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) etaGlobal).op ⋙
          globalCurveSheaf.{u}.obj) ≅
      f12Base.{u} :=
  (Limits.colimit.isColimit _).coconePointUniqueUpToIso
    isColimitGlobalCurveGenericStalkCocone.{u}

@[simp, grind =] theorem globalCurveGenericStalkIsoF12_ι_hom
    (U : Opens (TopCat.of GlobalCurveSpace)) (hU : etaGlobal ∈ U) :
    Limits.colimit.ι
        ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) etaGlobal).op ⋙
          globalCurveSheaf.{u}.obj) (Opposite.op ⟨U, hU⟩) ≫
        globalCurveGenericStalkIsoF12.{u}.hom =
      globalCurveToGeneric.{u} U ⟨etaGlobal, hU⟩ :=
  (Limits.colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    isColimitGlobalCurveGenericStalkCocone.{u} (Opposite.op ⟨U, hU⟩)

/-- Prime stalk cocone over `(OpenNhds (toFin (primePoint p hp))).op ⋙ globalCurveSheaf.obj`
with apex `finPrimeStalkAlg p`. -/
@[expose] def globalCurvePrimeStalkCocone (p : ℕ) (hp : p.Prime) :
    Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) (toFin (primePoint p hp))).op ⋙
        globalCurveSheaf.{u}.obj) where
  pt := finPrimeStalkAlg.{u} p
  ι :=
    { app := fun U ↦ globalCurveEvalPrime.{u} U.unop.1 p hp U.unop.2
      naturality := fun _ V f ↦
        (globalCurveSheaf_map_comp_evalPrime
          ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace)
            (toFin (primePoint p hp))).map f.unop)
          p hp V.unop.2).trans (Category.comp_id _).symm }

@[simp] theorem globalCurvePrimeStalkCocone_pt (p : ℕ) (hp : p.Prime) :
    (globalCurvePrimeStalkCocone.{u} p hp).pt = finPrimeStalkAlg.{u} p := by rfl

@[simp, grind =] theorem globalCurvePrimeStalkCocone_ι_app (p : ℕ) (hp : p.Prime)
    (U : OpenNhds (X := TopCat.of GlobalCurveSpace) (toFin (primePoint p hp))) :
    (globalCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op U) =
      globalCurveEvalPrime.{u} U.1 p hp U.2 := by rfl

private lemma mem_finPreimage_inclusion_pushfinNhds (p : ℕ) (hp : p.Prime)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)) :
    primePoint p hp ∈
      finPreimage (pushfinIncOpen (primePoint p hp) (toFin (primePoint p hp)) rfl W) := by
  rw [finPreimage_inclusion_pushfinNhds]
  exact W.2

private lemma eqToHom_finCurvePrime (p : ℕ) (hp : p.Prime)
    (V₁ V₂ : Opens (TopCat.of (PrimeSpectrum ℤ)))
    (hV : V₁ = V₂) (h₁ : primePoint p hp ∈ V₁) (h₂ : primePoint p hp ∈ V₂) :
    eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V)) hV) ≫
      finCurveEvalPrime.{u} V₂ p hp h₂ =
    finCurveEvalPrime.{u} V₁ p hp h₁ := by
  subst hV; rw [eqToHom_refl, Category.id_comp]

private lemma finCurveEvalPrime_inclusion_congr (p : ℕ) (hp : p.Prime)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)) :
    eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
        (finPreimage_inclusion_pushfinNhds (primePoint p hp) (toFin (primePoint p hp)) rfl W)) ≫
      (finCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op W) ≫
      eqToHom (rfl : finPrimeStalkAlg.{u} p = finPrimeStalkAlg.{u} p) =
    finCurveEvalPrime.{u}
      (finPreimage (pushfinIncOpen (primePoint p hp) (toFin (primePoint p hp)) rfl W))
      p hp (mem_finPreimage_inclusion_pushfinNhds p hp W) := by
  have h0 : (finCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op W) ≫
      eqToHom (rfl : finPrimeStalkAlg.{u} p = finPrimeStalkAlg.{u} p) =
      (finCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op W) :=
    comp_eqToHom_refl _
  rw [h0, finCurvePrimeStalkCocone_ι_app]
  exact eqToHom_finCurvePrime p hp
    (finPreimage (pushfinIncOpen (primePoint p hp) (toFin (primePoint p hp)) rfl W))
    ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)).obj W)
    (finPreimage_inclusion_pushfinNhds (primePoint p hp) (toFin (primePoint p hp)) rfl W)
    (mem_finPreimage_inclusion_pushfinNhds p hp W) W.2

private lemma globalCurvePrimeStalkCocone_whisker_app (p : ℕ) (hp : p.Prime)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)) :
    ((globalCurvePrimeStalkCocone.{u} p hp).whisker
        (pushfinNhdsFunctor (primePoint p hp) (toFin (primePoint p hp)) rfl)).ι.app
        (Opposite.op W) =
      (globalCurveObjIsoFinCurve.{u}
          (pushfinIncOpen (primePoint p hp) (toFin (primePoint p hp)) rfl W)
          (pushfinNhds_nonempty (primePoint p hp) (toFin (primePoint p hp)) rfl W)).hom ≫
        finCurveEvalPrime.{u}
          (finPreimage (pushfinIncOpen (primePoint p hp) (toFin (primePoint p hp)) rfl W))
          p hp (mem_finPreimage_inclusion_pushfinNhds p hp W) := rfl

private lemma pushfin_prime_eq (p : ℕ) (hp : p.Prime)
    (W : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)) :
    (pushfinSheafNatIso.{u} (primePoint p hp) (toFin (primePoint p hp)) rfl).hom.app
        (Opposite.op W) ≫
      ((finCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op W) ≫
        eqToHom (rfl : finPrimeStalkAlg.{u} p = finPrimeStalkAlg.{u} p)) =
    ((globalCurvePrimeStalkCocone.{u} p hp).whisker
      (pushfinNhdsFunctor (primePoint p hp) (toFin (primePoint p hp)) rfl)).ι.app
      (Opposite.op W) := by
  change ((globalCurveObjIsoFinCurve.{u}
        (pushfinIncOpen (primePoint p hp) (toFin (primePoint p hp)) rfl W)
        (pushfinNhds_nonempty (primePoint p hp) (toFin (primePoint p hp)) rfl W)).hom ≫
      eqToHom (congrArg (fun V ↦ finCurveSheaf.{u}.obj.obj (Opposite.op V))
        (finPreimage_inclusion_pushfinNhds (primePoint p hp) (toFin (primePoint p hp)) rfl W))) ≫
    (finCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op W) ≫
    eqToHom (rfl : finPrimeStalkAlg.{u} p = finPrimeStalkAlg.{u} p) = _
  rw [globalCurvePrimeStalkCocone_whisker_app, Category.assoc,
    finCurveEvalPrime_inclusion_congr p hp W]

/-- `globalCurvePrimeStalkCocone p hp` is a colimit cocone, showing the stalk of
`globalCurveSheaf` at `toFin (primePoint p hp)` is canonically
$\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$ (`CC.tex:160-216`). -/
def isColimitGlobalCurvePrimeStalkCocone (p : ℕ) (hp : p.Prime) :
    Limits.IsColimit (globalCurvePrimeStalkCocone.{u} p hp) :=
  isColimit_of_pushfin (rfl : toFin (primePoint p hp) = _)
    (isColimitFinCurvePrimeStalkCocone.{u} p hp) rfl
    fun ⟨W⟩ ↦ pushfin_prime_eq p hp W

/-- Scoped `HasColimit` instance for the prime stalk diagram at `toFin (primePoint p hp)`. -/
scoped instance instHasColimitGlobalCurvePrimeStalk (p : ℕ) (hp : p.Prime) :
    Limits.HasColimit
      ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) (toFin (primePoint p hp))).op ⋙
        globalCurveSheaf.{u}.obj) :=
  ⟨⟨globalCurvePrimeStalkCocone.{u} p hp, isColimitGlobalCurvePrimeStalkCocone.{u} p hp⟩⟩

/-- Canonical isomorphism identifying the filtered-colimit stalk of `globalCurveSheaf` at
`toFin (primePoint p hp)` with `finPrimeStalkAlg p`
($\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$, `CC.tex:160-216`). -/
def globalCurvePrimeStalkIso (p : ℕ) (hp : p.Prime) :
    Limits.colimit
        ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) (toFin (primePoint p hp))).op ⋙
          globalCurveSheaf.{u}.obj) ≅
      finPrimeStalkAlg.{u} p :=
  (Limits.colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitGlobalCurvePrimeStalkCocone.{u} p hp)

@[simp, grind =] theorem globalCurvePrimeStalkIso_ι_hom (p : ℕ) (hp : p.Prime)
    (U : Opens (TopCat.of GlobalCurveSpace)) (hU : toFin (primePoint p hp) ∈ U) :
    Limits.colimit.ι
        ((OpenNhds.inclusion (X := TopCat.of GlobalCurveSpace) (toFin (primePoint p hp))).op ⋙
          globalCurveSheaf.{u}.obj) (Opposite.op ⟨U, hU⟩) ≫
        (globalCurvePrimeStalkIso.{u} p hp).hom =
      globalCurveEvalPrime.{u} U p hp hU :=
  (Limits.colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (isColimitGlobalCurvePrimeStalkCocone.{u} p hp) (Opposite.op ⟨U, hU⟩)

/-! ### 4. Odd Bombelli Frobenius, `cInftyFrobenius`, and `globalCurveFrobeniusHom` -/

private lemma ulift_exp_eq {α : Type*} (x : ULift.{u} (WithZero (Multiplicative α))) :
    x = 0 ∨ ∃ a : α, x = ULift.up (WithZero.exp a) := by
  rcases x with ⟨x⟩; cases x with
  | zero => exact Or.inl rfl
  | coe a => exact Or.inr ⟨Multiplicative.toAdd a,
    ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])⟩

private lemma ulift_exp_pow {α : Type*} [AddMonoid α] (a : α) (n : ℕ) :
    (ULift.up (WithZero.exp a) : ULift.{u} (WithZero (Multiplicative α))) ^ n =
      ULift.up (WithZero.exp (n • a)) :=
  ULift.ext (by change (WithZero.exp a) ^ n = WithZero.exp (n • a); rw [← WithZero.exp_nsmul])

private def globalObj1Mk {M : Type u} [CommMonoidWithZero M]
    (c : BombelliMu4.{u}) (m : M) : (bombelliAlg M).toSAlgebra.Obj1 :=
  ⟨SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) (0 : Fin 1).succ⟩

private lemma globalObj1Mk_mul {M : Type u} [CommMonoidWithZero M]
    (c₁ c₂ : BombelliMu4.{u}) (m₁ m₂ : M) :
    globalObj1Mk c₁ m₁ * globalObj1Mk c₂ m₂ = globalObj1Mk (c₁ * c₂) (m₁ * m₂) := by
  apply SAlgebra.Obj1.ext
  change SphericalElem.mul (SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) (0 : Fin 1).succ)
    (SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) (0 : Fin 1).succ) = _
  rw [SphericalElem.mul_mk, MonoidWithZeroSmash.smashMk_mul_smashMk]; rfl

private lemma smashMk_pow {M N : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N]
    (x : M) (y : N) : ∀ n : ℕ,
    (MonoidWithZeroSmash.smashMk x y) ^ n = MonoidWithZeroSmash.smashMk (x ^ n) (y ^ n)
  | 0 => by simp [MonoidWithZeroSmash.smashMk_one_one]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, smashMk_pow x y n, MonoidWithZeroSmash.smashMk_mul_smashMk]

private lemma signToBombelliMu4_pow_odd (c : SignType) {n : ℕ} (hn : Odd n) :
    signToBombelliMu4.{u} c ^ n = signToBombelliMu4.{u} c := by
  cases c with
  | zero => exact zero_pow hn.pos.ne'
  | pos => exact (one_pow n : (1 : BombelliMu4.{u}) ^ n = 1)
  | neg => obtain ⟨r, rfl⟩ := hn
           change signToBombelliMu4.{u} (-1 : SignType) ^ (2 * r + 1) = signToBombelliMu4.{u} (-1)
           rw [signToBombelliMu4_neg_one, pow_add, pow_one, pow_mul, mu4Eps_sq, one_pow, one_mul]

private lemma f12AlgEps_pow_odd (A : CommSAlgebraOver spmSAlgebraU.{u}) {n : ℕ} (hn : Odd n) :
    f12AlgEps A ^ n = f12AlgEps A := by
  let _ : CommMonoidWithZero A.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  obtain ⟨r, rfl⟩ := hn; rw [pow_add, pow_one, pow_mul, f12AlgEps_sq, one_pow, one_mul]

/-- Powers of `bombelliGenM` commute with monomial powers:
`bombelliGenM (m ^ n) = bombelliGenM m ^ n`. -/
@[grind =] theorem bombelliGenM_pow (M : Type u) [CommMonoidWithZero M] (m : M) :
    ∀ n : ℕ, bombelliGenM (m ^ n) = bombelliGenM m ^ n
  | 0 => SAlgebra.Obj1.ext (by
    rw [pow_zero, pow_zero, bombelliGenM_val, SAlgebra.Obj1.one_val]
    exact congrArg (SphericalElem.mk · (0 : Fin 1).succ) MonoidWithZeroSmash.smashMk_one_one)
  | n + 1 => by
    have hmk (x : M) : bombelliGenM x = globalObj1Mk (1 : BombelliMu4.{u}) x :=
      SAlgebra.Obj1.ext (bombelliGenM_val x)
    rw [pow_succ, pow_succ, ← bombelliGenM_pow M m n, hmk, hmk, hmk, globalObj1Mk_mul, one_mul]

/-- Odd Frobenius endomorphism $F_n$ on `bombelliAlg M` acting as $x \mapsto x^n$ on level $1$
for odd $n$. -/
def bombelliFrobenius (M : Type u) [CommMonoidWithZero M] (n : ℕ) (hn : Odd n) :
    bombelliAlg M ⟶ bombelliAlg M :=
  CommSAlgebraOver.homMk
    (sphericalMap (powMonoidWithZeroHom (M₀ := MonoidWithZeroSmash BombelliMu4.{u} M) hn.pos.ne'))
    (SAlgebra.hom_ext fun k ⟨w⟩ ↦ by
      obtain ⟨c, i, rfl⟩ := SpmElem.exists_mkSign w
      change (sphericalMap _).toHom.app k ((bombelliAlg M).structureHom.toHom.app k _) =
        (bombelliAlg M).structureHom.toHom.app k (ULift.up (SpmElem.mkSign c i))
      rw [bombelliAlg_structureHom_mkSign, sphericalMap_toHom_app_mk, powMonoidWithZeroHom_apply,
        smashMk_pow, one_pow, signToBombelliMu4_pow_odd c hn])

@[simp, grind =] theorem bombelliFrobenius_app_mk (M : Type u) [CommMonoidWithZero M]
    (n : ℕ) (hn : Odd n) {k : ℕ} (c : BombelliMu4.{u}) (m : M) (i : Fin (k + 1)) :
    (bombelliFrobenius M n hn).toHom.toHom.app k
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk (c ^ n) (m ^ n)) i := by
  change (sphericalMap _).toHom.app k (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) = _
  rw [sphericalMap_toHom_app_mk, powMonoidWithZeroHom_apply, smashMk_pow]

@[simp, grind =] theorem bombelliFrobenius_one (M : Type u) [CommMonoidWithZero M] :
    bombelliFrobenius M 1 odd_one = 𝟙 (bombelliAlg M) :=
  CommSAlgebraOver.hom_ext fun _ x ↦ by
    obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
    rw [bombelliFrobenius_app_mk, pow_one, pow_one]; rfl

@[simp, grind =] theorem bombelliFrobenius_mul (M : Type u) [CommMonoidWithZero M] {m n : ℕ}
    (hm : Odd m) (hn : Odd n) :
    bombelliFrobenius M (m * n) (hm.mul hn) =
      bombelliFrobenius M m hm ≫ bombelliFrobenius M n hn :=
  CommSAlgebraOver.hom_ext fun k x ↦ by
    obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
    obtain ⟨c, a, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
    change (bombelliFrobenius M (m * n) (hm.mul hn)).toHom.toHom.app k _ =
      (bombelliFrobenius M n hn).toHom.toHom.app k ((bombelliFrobenius M m hm).toHom.toHom.app k _)
    simp only [bombelliFrobenius_app_mk, pow_mul]; rfl

@[simp, grind =] theorem bombelliFrobenius_genM (M : Type u) [CommMonoidWithZero M]
    (n : ℕ) (hn : Odd n) (m : M) :
    (bombelliFrobenius M n hn).toHom.toObj1Hom (bombelliGenM m) = bombelliGenM (m ^ n) :=
  SAlgebra.Obj1.ext (by
    change (bombelliFrobenius M n hn).toHom.toHom.app 1 (bombelliGenM m).val = (bombelliGenM _).val
    rw [bombelliGenM_val, bombelliGenM_val, bombelliFrobenius_app_mk, one_pow])

@[simp, grind =] theorem bombelliFrobenius_genJ (M : Type u) [CommMonoidWithZero M]
    (n : ℕ) (hn : Odd n) :
    (bombelliFrobenius M n hn).toHom.toObj1Hom (bombelliGenJ M) = bombelliGenJ M ^ n := by
  have hpow (r : ℕ) : bombelliGenJ M ^ r = globalObj1Mk (mu4J.{u} ^ r) (1 : M) := by
    induction r with
    | zero => exact SAlgebra.Obj1.ext (by
        rw [pow_zero, SAlgebra.Obj1.one_val]
        exact congrArg (SphericalElem.mk · (0 : Fin 1).succ)
          MonoidWithZeroSmash.smashMk_one_one.symm)
    | succ r ih => rw [pow_succ, ih, show bombelliGenJ M = globalObj1Mk mu4J.{u} (1 : M) from
        SAlgebra.Obj1.ext (bombelliGenJ_val M), globalObj1Mk_mul, mul_one, ← pow_succ]
  apply SAlgebra.Obj1.ext
  change (bombelliFrobenius M n hn).toHom.toHom.app 1 (bombelliGenJ M).val = _
  rw [bombelliGenJ_val, bombelliFrobenius_app_mk, one_pow, hpow n]; rfl

/-- Explicit residue-modulo-4 evaluation of `bombelliFrobenius` on $J$. -/
theorem bombelliFrobenius_genJ_eq_ite (M : Type u) [CommMonoidWithZero M] (n : ℕ) (hn : Odd n) :
    (bombelliFrobenius M n hn).toHom.toObj1Hom (bombelliGenJ M) =
      if n % 4 = 1 then bombelliGenJ M else f12AlgEps (bombelliAlg M) * bombelliGenJ M := by
  let _ : CommMonoidWithZero (bombelliAlg M).toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 (bombelliAlg M).toSAlgebra (bombelliAlg M).isComm
  have hj4 : bombelliGenJ M ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, bombelliGenJ_sq, f12AlgEps_sq]
  have hmod : bombelliGenJ M ^ n = bombelliGenJ M ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hj4, one_pow, one_mul]
  rw [bombelliFrobenius_genJ, hmod]; rcases odd_mod_four_eq_one_or_three hn with h1 | h3
  · simp [h1]
  · simp only [h3, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, bombelliGenJ_sq]

/-- Naturality of `bombelliFrobenius` with respect to `bombelliMap φ twist`. -/
theorem bombelliFrobenius_naturality_map {M N : Type u} [CommMonoidWithZero M]
    [CommMonoidWithZero N] (φ : M →*₀ N) (twist : Bool) (n : ℕ) (hn : Odd n) :
    bombelliFrobenius M n hn ≫ bombelliMap φ twist =
      bombelliMap φ twist ≫ bombelliFrobenius N n hn := by
  apply CommSAlgebraOver.hom_ext; intro k x
  obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
  obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
  change (bombelliMap φ twist).toHom.toHom.app k ((bombelliFrobenius M n hn).toHom.toHom.app k _) =
    (bombelliFrobenius N n hn).toHom.toHom.app k ((bombelliMap φ twist).toHom.toHom.app k _)
  rcases ulift_exp_eq c with rfl | ⟨a, rfl⟩
  · have hz : SphericalElem.mk (MonoidWithZeroSmash.smashMk (0 : BombelliMu4.{u}) m) i =
        (bombelliAlg M).toSAlgebra.zero k := by
      rw [MonoidWithZeroSmash.smashMk_zero_left, SphericalElem.mk_zero_left]; rfl
    rw [hz]; simp only [SModule.app_zero]
  · rw [bombelliFrobenius_app_mk, ulift_exp_pow]; cases twist <;>
      simp [bombelliMap_app_mk_false, bombelliMap_app_mk_true, ulift_exp_pow] <;> rfl

@[simp, grind =] theorem bombelliFrobenius_comm_xRhoPlus (n : ℕ) (hn : Odd n) :
    bombelliFrobenius ZGe0Mon.{u} n hn ≫ xRhoPlus.{u} =
      xRhoPlus.{u} ≫ bombelliFrobenius ZIntMon.{u} n hn := by
  rw [xRhoPlus_def]; exact bombelliFrobenius_naturality_map zGe0ToZ.{u} false n hn

@[simp, grind =] theorem bombelliFrobenius_comm_xRhoMinus (n : ℕ) (hn : Odd n) :
    bombelliFrobenius ZLe0Mon.{u} n hn ≫ xRhoMinus.{u} =
      xRhoMinus.{u} ≫ bombelliFrobenius ZIntMon.{u} n hn := by
  rw [xRhoMinus_def]; exact bombelliFrobenius_naturality_map zLe0ToZ.{u} true n hn

private lemma bombelliHomEquiv_comp_frob {M N : Type u} [CommMonoidWithZero M]
    [CommMonoidWithZero N] (n : ℕ) (hn : Odd n) (Ψ : bombelliAlg M ⟶ bombelliAlg N) (m : M) :
    (bombelliHomEquiv M (bombelliAlg N) (bombelliFrobenius M n hn ≫ Ψ)).1 m =
      (bombelliHomEquiv M (bombelliAlg N) Ψ).1 m ^ n := by
  rw [bombelliHomEquiv_comp_right, MonoidWithZeroHom.comp_apply]
  have h1 : ∀ (K : Type u) [CommMonoidWithZero K] (Φ : bombelliAlg M ⟶ bombelliAlg K),
      (bombelliHomEquiv M (bombelliAlg K) Φ).1 m = Φ.toHom.toObj1Hom (bombelliGenM m) :=
    fun _ _ _ ↦ SAlgebra.Obj1.ext (by
      rw [bombelliHomEquiv_apply_fst, SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val])
  rw [h1 M _, bombelliFrobenius_genM, bombelliGenM_pow, map_pow, h1 N Ψ]

@[simp, grind =] theorem bombelliFrobenius_comm_alphaPlusHom (n : ℕ) (hn : Odd n) :
    bombelliFrobenius ZLe0Mon.{u} n hn ≫ alphaPlusHom.{u} =
      alphaPlusHom.{u} ≫ bombelliFrobenius ZGe0Mon.{u} n hn := by
  let _ : CommMonoidWithZero xAlgPlus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgPlus.{u}.toSAlgebra xAlgPlus.{u}.isComm
  apply (bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u}).injective; apply Prod.ext
  · apply (zGe0HomEquiv xAlgPlus.{u}.toSAlgebra.Obj1).injective
    rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, bombelliHomEquiv_comp_frob,
      bombelliHomEquiv_comp_right, MonoidWithZeroHom.comp_apply,
      show coordTPlus.{u} = coordTMinus.{u} from rfl, alphaPlusHom_coordTMinus, mul_pow,
      f12AlgEps_pow_odd _ hn, ← bombelliGenM_pow, map_mul, f12AlgEps_map, bombelliFrobenius_genM]
  · apply Subtype.ext; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change alphaPlusHom.{u}.toHom.toObj1Hom ((bombelliFrobenius ZLe0Mon.{u} n hn).toHom.toObj1Hom
        (bombelliGenJ ZLe0Mon.{u})) = (bombelliFrobenius ZGe0Mon.{u} n hn).toHom.toObj1Hom
      (alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u}))
    rw [bombelliFrobenius_genJ, alphaPlusHom_genJ, map_pow, alphaPlusHom_genJ,
      bombelliFrobenius_genJ]

@[simp, grind =] theorem bombelliFrobenius_comm_alphaMinusHom (n : ℕ) (hn : Odd n) :
    bombelliFrobenius ZGe0Mon.{u} n hn ≫ alphaMinusHom.{u} =
      alphaMinusHom.{u} ≫ bombelliFrobenius ZLe0Mon.{u} n hn := by
  let _ : CommMonoidWithZero xAlgMinus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgMinus.{u}.toSAlgebra xAlgMinus.{u}.isComm
  apply (bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u}).injective; apply Prod.ext
  · apply (zGe0HomEquiv xAlgMinus.{u}.toSAlgebra.Obj1).injective
    rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, bombelliHomEquiv_comp_frob,
      bombelliHomEquiv_comp_right, MonoidWithZeroHom.comp_apply, alphaMinusHom_coordTPlus, mul_pow,
      f12AlgEps_pow_odd _ hn, ← bombelliGenM_pow, map_mul, f12AlgEps_map, bombelliFrobenius_genM]
  · apply Subtype.ext; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change alphaMinusHom.{u}.toHom.toObj1Hom ((bombelliFrobenius ZGe0Mon.{u} n hn).toHom.toObj1Hom
        (bombelliGenJ ZGe0Mon.{u})) = (bombelliFrobenius ZLe0Mon.{u} n hn).toHom.toObj1Hom
      (alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u}))
    rw [bombelliFrobenius_genJ, alphaMinusHom_genJ, map_pow, alphaMinusHom_genJ,
      bombelliFrobenius_genJ]

@[simp, grind =] theorem bombelliFrobenius_comm_alphaGenericEndo (n : ℕ) (hn : Odd n) :
    bombelliFrobenius ZIntMon.{u} n hn ≫ alphaGenericEndo.{u} =
      alphaGenericEndo.{u} ≫ bombelliFrobenius ZIntMon.{u} n hn := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  apply (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}).injective; apply Prod.ext
  · apply (zIntHomEquiv xAlgGeneric.{u}.toSAlgebra.Obj1).injective; apply Units.ext
    rw [zIntHomEquiv_apply_val, zIntHomEquiv_apply_val, bombelliHomEquiv_comp_frob,
      bombelliHomEquiv_comp_right, MonoidWithZeroHom.comp_apply, alphaGenericEndo_coordTGen,
      mul_pow, f12AlgEps_pow_odd _ hn, ← bombelliGenM_pow, map_mul, f12AlgEps_map,
      bombelliFrobenius_genM]
  · apply Subtype.ext; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change alphaGenericEndo.{u}.toHom.toObj1Hom ((bombelliFrobenius ZIntMon.{u} n
        hn).toHom.toObj1Hom (bombelliGenJ ZIntMon.{u})) =
      (bombelliFrobenius ZIntMon.{u} n hn).toHom.toObj1Hom
        (alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}))
    rw [bombelliFrobenius_genJ, alphaGenericEndo_genJ, map_pow, alphaGenericEndo_genJ, mul_pow,
      f12AlgEps_pow_odd _ hn, map_mul, f12AlgEps_map, bombelliFrobenius_genJ]

/-- Odd Frobenius endomorphism on `xAlgTop`. -/
def xAlgTopFrobenius (n : ℕ) (hn : Odd n) : xAlgTop.{u} ⟶ xAlgTop.{u} :=
  pullbackLift xRhoPlus.{u} xRhoMinus.{u}
    (pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ bombelliFrobenius ZGe0Mon.{u} n hn)
    (pullbackSnd xRhoPlus.{u} xRhoMinus.{u} ≫ bombelliFrobenius ZLe0Mon.{u} n hn)
    (by rw [Category.assoc, bombelliFrobenius_comm_xRhoPlus, Category.assoc,
      bombelliFrobenius_comm_xRhoMinus, ← Category.assoc, ← Category.assoc,
      pullbackFst_comp_eq_pullbackSnd_comp])

@[simp, grind =] theorem xAlgTopFrobenius_comp_fst (n : ℕ) (hn : Odd n) :
    xAlgTopFrobenius.{u} n hn ≫ pullbackFst xRhoPlus.{u} xRhoMinus.{u} =
      pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ bombelliFrobenius ZGe0Mon.{u} n hn :=
  pullbackLift_comp_fst _ _ _ _ _

@[simp, grind =] theorem xAlgTopFrobenius_comp_snd (n : ℕ) (hn : Odd n) :
    xAlgTopFrobenius.{u} n hn ≫ pullbackSnd xRhoPlus.{u} xRhoMinus.{u} =
      pullbackSnd xRhoPlus.{u} xRhoMinus.{u} ≫ bombelliFrobenius ZLe0Mon.{u} n hn :=
  pullbackLift_comp_snd _ _ _ _ _

@[simp, grind =] theorem xAlgTopFrobenius_one :
    xAlgTopFrobenius.{u} 1 odd_one = 𝟙 xAlgTop.{u} := globalPullback_hom_ext
  (by rw [xAlgTopFrobenius_comp_fst, bombelliFrobenius_one, Category.comp_id, Category.id_comp])
  (by rw [xAlgTopFrobenius_comp_snd, bombelliFrobenius_one, Category.comp_id, Category.id_comp])

@[simp, grind =] theorem xAlgTopFrobenius_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    xAlgTopFrobenius.{u} (m * n) (hm.mul hn) =
      xAlgTopFrobenius.{u} m hm ≫ xAlgTopFrobenius.{u} n hn := globalPullback_hom_ext
  (by rw [xAlgTopFrobenius_comp_fst, Category.assoc, xAlgTopFrobenius_comp_fst, ← Category.assoc,
    xAlgTopFrobenius_comp_fst, Category.assoc, bombelliFrobenius_mul])
  (by rw [xAlgTopFrobenius_comp_snd, Category.assoc, xAlgTopFrobenius_comp_snd, ← Category.assoc,
    xAlgTopFrobenius_comp_snd, Category.assoc, bombelliFrobenius_mul])

@[simp, grind =] theorem xAlgTopFrobenius_comm_alphaTopEndo (n : ℕ) (hn : Odd n) :
    xAlgTopFrobenius.{u} n hn ≫ alphaTopEndo.{u} =
      alphaTopEndo.{u} ≫ xAlgTopFrobenius.{u} n hn := globalPullback_hom_ext
  (by rw [Category.assoc, alphaTopEndo_comp_fst, ← Category.assoc, xAlgTopFrobenius_comp_snd,
    Category.assoc, bombelliFrobenius_comm_alphaPlusHom, ← Category.assoc, ← alphaTopEndo_comp_fst,
    Category.assoc, Category.assoc, xAlgTopFrobenius_comp_fst])
  (by rw [Category.assoc, alphaTopEndo_comp_snd, ← Category.assoc, xAlgTopFrobenius_comp_fst,
    Category.assoc, bombelliFrobenius_comm_alphaMinusHom, ← Category.assoc, ← alphaTopEndo_comp_snd,
    Category.assoc, Category.assoc, xAlgTopFrobenius_comp_snd])

private def fixedSingleFrob {A : CommSAlgebraOver spmSAlgebraU.{u}} (α f : A ⟶ A)
    (hcomm : f ≫ α = α ≫ f) : fixedSubalgebra A {α} ⟶ fixedSubalgebra A {α} :=
  fixedSubalgebraLift A {α} (fixedSubalgebraι A {α} ≫ f) fun _ hφ ↦ by
    subst hφ; rw [Category.assoc, hcomm, ← Category.assoc, fixedSubalgebraι_comp_eq _ _ rfl]

/-- Odd Frobenius endomorphism on sections of `cInftySheaf` over $U \subseteq \mathrm{Prop}$. -/
def cInftyFrobenius (n : ℕ) (hn : Odd n) (U : Opens (TopCat.of Prop)) :
    cInftySheaf.{u}.obj.obj (Opposite.op U) ⟶ cInftySheaf.{u}.obj.obj (Opposite.op U) := by
  classical
  exact if hT : (True : Prop) ∈ U then
    if hF : (False : Prop) ∈ U then
      let h := by rw [eq_top_of_true_mem_false_mem hT hF, cInftySheaf_obj_top.{u}]
      eqToHom h ≫ fixedSingleFrob alphaTopEndo.{u} (xAlgTopFrobenius.{u} n hn)
        (xAlgTopFrobenius_comm_alphaTopEndo n hn) ≫ eqToHom h.symm
    else
      let h := by
        rw [eq_cInftyGenericOpen_of_true_mem_false_not_mem hT hF, cInftyGenericOpen_def,
          cInftySheaf_obj_true.{u}]
      eqToHom h ≫ fixedSingleFrob alphaGenericEndo.{u} (bombelliFrobenius ZIntMon.{u} n hn)
        (bombelliFrobenius_comm_alphaGenericEndo n hn) ≫ eqToHom h.symm
  else 𝟙 (cInftySheaf.{u}.obj.obj (Opposite.op U))

/-- Since $\mathcal{O}_\infty(U)$ collapses to $\mathbf{F}_{1^2}$ or `*`, `cInftyFrobenius` is
the identity. -/
@[simp, grind =] theorem cInftyFrobenius_eq_id (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of Prop)) :
    cInftyFrobenius.{u} n hn U = 𝟙 (cInftySheaf.{u}.obj.obj (Opposite.op U)) := by
  by_cases hT : (True : Prop) ∈ U
  · let e := cInftyToF12Iso.{u} U hT
    have hinit : e.inv ≫ cInftyFrobenius.{u} n hn U = e.inv ≫ 𝟙 _ := by
      rw [cInftyToF12Iso_inv]
      exact (spmBaseOver_hom_eq_initialHom _ _).trans (spmBaseOver_hom_eq_initialHom _ _).symm
    rw [← Category.id_comp (cInftyFrobenius.{u} n hn U), ← e.hom_inv_id, Category.assoc, hinit,
      ← Category.assoc, e.hom_inv_id, Category.id_comp]
  · have hbot : U = ⊥ := eq_bot_of_true_not_mem hT; subst hbot
    simpa using congrArg (· ≫ eqToHom cInftySheaf_obj_bot.{u}.symm)
      ((eq_f12TerminalHom (cInftyFrobenius.{u} n hn ⊥ ≫ eqToHom cInftySheaf_obj_bot.{u})).trans
        (eq_f12TerminalHom (𝟙 _ ≫ eqToHom cInftySheaf_obj_bot.{u})).symm)

theorem cInftyFrobenius_comp_cInftyToF12 (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of Prop)) (hU : (True : Prop) ∈ U) :
    cInftyFrobenius.{u} n hn U ≫ cInftyToF12.{u} U hU = cInftyToF12.{u} U hU := by
  rw [cInftyFrobenius_eq_id, Category.id_comp]

/-- Odd Frobenius endomorphism on `cInftySheaf` as a sheaf morphism. -/
def cInftyFrobeniusHom (n : ℕ) (hn : Odd n) : cInftySheaf.{u} ⟶ cInftySheaf.{u} :=
  ⟨{ app := fun U ↦ cInftyFrobenius.{u} n hn U.unop, naturality := fun _ _ _ ↦ by simp }⟩

@[simp] theorem cInftyFrobeniusHom_hom_app (n : ℕ) (hn : Odd n) (U : Opens (TopCat.of Prop)) :
    (cInftyFrobeniusHom.{u} n hn).hom.app (Opposite.op U) = cInftyFrobenius.{u} n hn U := by rfl

/-- Odd Frobenius endomorphism on sections of `globalCurveSheaf`, gluing `finCurveFrobenius` and
`cInftyFrobenius` over $\mathbf{F}_{1^2}$. -/
def globalCurveFrobenius (n : ℕ) (hn : Odd n) (U : Opens (TopCat.of GlobalCurveSpace)) :
    globalCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶
      globalCurveSheaf.{u}.obj.obj (Opposite.op U) := by
  classical
  exact if hU : (U : Set GlobalCurveSpace).Nonempty then
    eqToHom (globalCurveSheaf_obj_of_nonempty hU) ≫
      pullbackLift (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
        (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU))
        (pullbackFst _ _ ≫ finCurveFrobenius.{u} n hn (finPreimage U))
        (pullbackSnd _ _ ≫ cInftyFrobenius.{u} n hn (infPreimage U))
        (by rw [Category.assoc, finCurveFrobenius_comp_finCurveToF12, Category.assoc,
          cInftyFrobenius_comp_cInftyToF12, pullbackFst_comp_eq_pullbackSnd_comp]) ≫
      eqToHom (globalCurveSheaf_obj_of_nonempty hU).symm
  else 𝟙 (globalCurveSheaf.{u}.obj.obj (Opposite.op U))

theorem globalCurveFrobenius_of_nonempty (n : ℕ) (hn : Odd n)
    {U : Opens (TopCat.of GlobalCurveSpace)} (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveFrobenius.{u} n hn U =
      eqToHom (globalCurveSheaf_obj_of_nonempty hU) ≫
        pullbackLift (finCurveToF12.{u} (finPreimage U) (finPreimage_nonempty_of_nonempty hU))
          (cInftyToF12.{u} (infPreimage U) (true_mem_infPreimage_of_nonempty hU))
          (pullbackFst _ _ ≫ finCurveFrobenius.{u} n hn (finPreimage U))
          (pullbackSnd _ _ ≫ cInftyFrobenius.{u} n hn (infPreimage U))
          (by rw [Category.assoc, finCurveFrobenius_comp_finCurveToF12, Category.assoc,
            cInftyFrobenius_comp_cInftyToF12, pullbackFst_comp_eq_pullbackSnd_comp]) ≫
        eqToHom (globalCurveSheaf_obj_of_nonempty hU).symm := by classical exact dite_eq_left hU

theorem globalCurveFrobenius_of_empty (n : ℕ) (hn : Odd n)
    {U : Opens (TopCat.of GlobalCurveSpace)} (hU : ¬ (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveFrobenius.{u} n hn U = 𝟙 (globalCurveSheaf.{u}.obj.obj (Opposite.op U)) := by
  classical exact dite_eq_right hU

@[simp, grind =] theorem globalCurveFrobenius_one (U : Opens (TopCat.of GlobalCurveSpace)) :
    globalCurveFrobenius.{u} 1 odd_one U =
      𝟙 (globalCurveSheaf.{u}.obj.obj (Opposite.op U)) := by
  by_cases hU : (U : Set GlobalCurveSpace).Nonempty
  · rw [globalCurveFrobenius_of_nonempty 1 odd_one hU]
    refine eqToHom_conj_id_global (globalCurveSheaf_obj_of_nonempty hU) _
      (globalPullback_hom_ext ?_ ?_) <;> simp [finCurveFrobenius_one, cInftyFrobenius_eq_id]
  · exact globalCurveFrobenius_of_empty 1 odd_one hU

@[simp, grind =] theorem globalCurveFrobenius_mul {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (U : Opens (TopCat.of GlobalCurveSpace)) :
    globalCurveFrobenius.{u} (m * n) (hm.mul hn) U =
      globalCurveFrobenius.{u} m hm U ≫ globalCurveFrobenius.{u} n hn U := by
  by_cases hU : (U : Set GlobalCurveSpace).Nonempty
  · rw [globalCurveFrobenius_of_nonempty (m * n) (hm.mul hn) hU,
      globalCurveFrobenius_of_nonempty m hm hU, globalCurveFrobenius_of_nonempty n hn hU,
      eqToHom_conj_comp_global]
    congr 2; apply globalPullback_hom_ext
    · simp only [Category.assoc, pullbackLift_comp_fst]
      rw [← Category.assoc, pullbackLift_comp_fst, Category.assoc, finCurveFrobenius_mul hm hn]
    · simp only [Category.assoc, pullbackLift_comp_snd, cInftyFrobenius_eq_id, Category.comp_id]
  · rw [globalCurveFrobenius_of_empty (m * n) (hm.mul hn) hU,
      globalCurveFrobenius_of_empty m hm hU, globalCurveFrobenius_of_empty n hn hU,
      Category.id_comp]

/-- Naturality of `globalCurveFrobenius` with respect to restriction maps of `globalCurveSheaf`. -/
theorem globalCurveFrobenius_naturality (n : ℕ) (hn : Odd n)
    {V U : Opens (TopCat.of GlobalCurveSpace)} (f : V ⟶ U) :
    globalCurveFrobenius.{u} n hn U ≫ globalCurveSheaf.{u}.obj.map f.op =
      globalCurveSheaf.{u}.obj.map f.op ≫ globalCurveFrobenius.{u} n hn V := by
  by_cases hV : (V : Set GlobalCurveSpace).Nonempty
  · rw [globalCurveFrobenius_of_nonempty n hn (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f))),
      globalCurveFrobenius_of_nonempty n hn hV, globalCurveSheaf_map_of_nonempty f hV,
      eqToHom_conj_comp_global, eqToHom_conj_comp_global]
    congr 2; apply globalPullback_hom_ext
    · rw [Category.assoc, pullbackLift_comp_fst, ← Category.assoc, pullbackLift_comp_fst,
        Category.assoc, Category.assoc, pullbackLift_comp_fst,
        ← Category.assoc _ _ (finCurveFrobenius n hn _), pullbackLift_comp_fst, Category.assoc,
        finCurveFrobenius_naturality]
    · simp only [Category.assoc, pullbackLift_comp_snd, cInftyFrobenius_eq_id, Category.comp_id]
      rw [← Category.assoc, pullbackLift_comp_snd]
  · exact eq_of_global_empty hV _ _

/-- Odd Frobenius endomorphism on `globalCurveSheaf` as a sheaf morphism. -/
def globalCurveFrobeniusHom (n : ℕ) (hn : Odd n) :
    globalCurveSheaf.{u} ⟶ globalCurveSheaf.{u} :=
  ⟨{ app := fun U ↦ globalCurveFrobenius.{u} n hn U.unop
     naturality := fun _ _ f ↦ (globalCurveFrobenius_naturality n hn f.unop).symm }⟩

@[simp] theorem globalCurveFrobeniusHom_hom_app (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of GlobalCurveSpace)) :
    (globalCurveFrobeniusHom.{u} n hn).hom.app (Opposite.op U) =
      globalCurveFrobenius.{u} n hn U := by rfl

/-- Compatibility of `globalCurveFrobenius` with `globalCurveObjIsoFinCurve`. -/
theorem globalCurveFrobenius_comp_isoFinCurve (n : ℕ) (hn : Odd n)
    {U : Opens (TopCat.of GlobalCurveSpace)} (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveFrobenius.{u} n hn U ≫ (globalCurveObjIsoFinCurve.{u} U hU).hom =
      (globalCurveObjIsoFinCurve.{u} U hU).hom ≫ finCurveFrobenius.{u} n hn (finPreimage U) := by
  rw [globalCurveObjIsoFinCurve_hom, globalCurveFrobenius_of_nonempty n hn hU]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    pullbackLift_comp_fst]

@[simp, grind =] theorem globalCurveFrobenius_comp_toGeneric (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of GlobalCurveSpace)) (hU : (U : Set GlobalCurveSpace).Nonempty) :
    globalCurveFrobenius.{u} n hn U ≫ globalCurveToGeneric.{u} U hU =
      globalCurveToGeneric.{u} U hU := by
  dsimp only [globalCurveToGeneric]
  rw [← Category.assoc, globalCurveFrobenius_comp_isoFinCurve n hn hU, Category.assoc,
    finCurveFrobenius_comp_finCurveToF12]

@[simp, grind =] theorem globalCurveFrobenius_comp_evalPrime (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of GlobalCurveSpace)) (p : ℕ) (hp : p.Prime)
    (hU : toFin (primePoint p hp) ∈ U) :
    globalCurveFrobenius.{u} n hn U ≫ globalCurveEvalPrime.{u} U p hp hU =
      globalCurveEvalPrime.{u} U p hp hU ≫ spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn := by
  dsimp only [globalCurveEvalPrime]
  rw [← Category.assoc, globalCurveFrobenius_comp_isoFinCurve n hn ⟨toFin (primePoint p hp), hU⟩,
    Category.assoc, finCurveFrobenius_comp_evalPrime]
  rfl

/-- Even-exponent obstruction: no endomorphism of `globalCurveSheaf.obj.obj (Opposite.op ⊤)`
acts as $x \mapsto x^n$ on level $1$ for any even $n$ (since $\epsilon^n = 1 \neq \epsilon$). -/
theorem not_exists_even_pow_globalCurveTop_endomorphism {n : ℕ} (hn : Even n) :
    ¬ ∃ φ : globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤) ⟶
        globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤),
      ∀ x : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.Obj1,
        φ.toHom.toObj1Hom x = x ^ n := by
  let _ : CommMonoidWithZero (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 _ (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).isComm
  rintro ⟨φ, hφ⟩; obtain ⟨m, rfl⟩ := hn
  have heq : f12AlgEps (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)) = 1 :=
    (f12AlgEps_map φ).symm.trans ((hφ _).trans (by rw [← two_mul, pow_mul, f12AlgEps_sq, one_pow]))
  have h1 := congrArg (globalCurveToGeneric.{u} ⊤ ⟨etaGlobal, trivial⟩).toHom.toObj1Hom heq
  rw [f12AlgEps_map, map_one] at h1
  have hval := congrArg SAlgebra.Obj1.val h1
  rw [f12AlgEps_val] at hval
  exact f12Eps_ne_one hval

/-- Even-exponent squaring obstruction on `globalCurveSheaf.obj.obj (Opposite.op ⊤)`. -/
theorem not_exists_sq_globalCurveTop_endomorphism :
    ¬ ∃ φ : globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤) ⟶
        globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤),
      ∀ x : (globalCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.Obj1,
        φ.toHom.toObj1Hom x = x * x := fun ⟨φ, hφ⟩ ↦
  not_exists_even_pow_globalCurveTop_endomorphism even_two ⟨φ, fun x ↦ by rw [sq]; exact hφ x⟩

end Papers.arxiv_2609_00299

end
