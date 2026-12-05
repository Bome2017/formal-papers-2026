module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   César López-Pastor, Tatiana Pedraza, and Jesús Rodríguez-López,
   "Quasi-pseudometric modular spaces as Q-categories", arXiv:2604.27588 (v1),
   https://arxiv.org/abs/2604.27588 (Filomat 39, no. 19 (2025), 6693-6710,
   DOI: 10.2298/FIL2519693L). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.CompleteLattice.ValueQuantale.QuantaleCat
public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2604_27588.IsotoneQuantale
public import Papers.arxiv_2604_27588.ModularSpace

/-!
# Equivalence Between Quasi-Pseudometric Modular Spaces and $\nabla$-Categories

Formalization of the main categorical isomorphism, left-regularization square, and topological
coincidence results from Section 5 of *Quasi-pseudometric modular spaces as
$\mathscr{Q}$-categories* (`arXiv:2604.27588v1`):

- Strict categorical isomorphism $\nabla\text{-}\mathsf{Cat} \cong \mathsf{QPMod}_n$
  (`nablaCatToQPModN`, `qpmodNToNablaCat`, `nablaCatEquivQPModN`).
- Strict categorical isomorphism $\nabla_L\text{-}\mathsf{Cat} \cong \mathsf{LQPMod}_n$
  (`nablaLCatToLQPModN`, `lqpmodNToNablaLCat`, `nablaLCatEquivLQPModN`).
- Left-regularization functor $\mathscr{U} : \nabla\text{-}\mathsf{Cat} \to
  \nabla_L\text{-}\mathsf{Cat}$ (`nablaLeftRegFunctor`), inclusion
  $\nabla_L\text{-}\mathsf{Cat} \hookrightarrow \nabla\text{-}\mathsf{Cat}$ (`nablaLCatInclusion`),
  the commutative squares with $\mathscr{L}$ and $\mathscr{I}$, and the disproof of left-adjointness
  of $\mathscr{L}$ and $\mathscr{U}$ on nonexpansive morphisms
  (`isEmpty_leftRegularizationFunctorN_adj`, `isEmpty_nablaLeftRegFunctor_adj`).
- Coincidence of the modular topology $\mathcal{T}(w)$ with the centered-ball topology over $\nabla$
  for arbitrary quasi-pseudometric modulars (`modularTopology_eq_nablaCat_centeredBallTopology`) and
  with Flagg's open-ball topology over $\nabla_L$ for left-continuous quasi-pseudometric modulars
  (`modularTopology_eq_nablaLCat_topology`), alongside the counterexample on `nonOpenBallModular`
  showing that over non-unital $\nabla$ the Flagg open-ball family is not a topological basis and
  generates a strictly finer topology (`nablaCat_topology_nonOpenBallModular_ne`,
  `not_isTopologicalBasis_nablaCat_openBallFamily_nonOpenBallModular`).

## Main declarations

- `Papers.arxiv_2604_27588.nablaCatToQPModN`, `Papers.arxiv_2604_27588.qpmodNToNablaCat`,
  `Papers.arxiv_2604_27588.nablaCatToQPModN_comp_qpmodNToNablaCat`,
  `Papers.arxiv_2604_27588.qpmodNToNablaCat_comp_nablaCatToQPModN`,
  `Papers.arxiv_2604_27588.nablaCatEquivQPModN`:
  strict isomorphism and equivalence between `Quantale.QuantaleCat Nabla` and `QPModN`.
- `Papers.arxiv_2604_27588.nablaLCatToLQPModN`, `Papers.arxiv_2604_27588.lqpmodNToNablaLCat`,
  `Papers.arxiv_2604_27588.nablaLCatToLQPModN_comp_lqpmodNToNablaLCat`,
  `Papers.arxiv_2604_27588.lqpmodNToNablaLCat_comp_nablaLCatToLQPModN`,
  `Papers.arxiv_2604_27588.nablaLCatEquivLQPModN`:
  strict isomorphism and equivalence between `Quantale.QuantaleCat NablaL` and `LQPModN`.
- `Papers.arxiv_2604_27588.nablaLeftRegFunctor`,
  `Papers.arxiv_2604_27588.nablaLCatInclusion`,
  `Papers.arxiv_2604_27588.nablaLeftRegFunctor_comp_nablaLCatToLQPModN`,
  `Papers.arxiv_2604_27588.qpmodNToNablaCat_comp_nablaLeftRegFunctor`,
  `Papers.arxiv_2604_27588.nablaLCatInclusion_comp_nablaCatToQPModN`,
  `Papers.arxiv_2604_27588.isModularNonexpansive_id_leftRegularization`,
  `Papers.arxiv_2604_27588.isEmpty_leftRegularizationFunctorN_adj`,
  `Papers.arxiv_2604_27588.isEmpty_nablaLeftRegFunctor_adj`:
  commutative left-regularization squares and failure of reflective adjunctions on nonexpansive
  maps.
- `Papers.arxiv_2604_27588.nablaCatOfModular`, `Papers.arxiv_2604_27588.nablaLCatOfModular`,
  `Papers.arxiv_2604_27588.nablaCatOfModular_openBall_stepFunction`,
  `Papers.arxiv_2604_27588.nablaLCatOfModular_openBall_stepFunctionL`,
  `Papers.arxiv_2604_27588.exists_modularBall_subset_nablaCat_openBall`,
  `Papers.arxiv_2604_27588.exists_modularBall_subset_nablaLCat_openBall`,
  `Papers.arxiv_2604_27588.modularTopology_eq_nablaCat_centeredBallTopology`,
  `Papers.arxiv_2604_27588.nablaCatToQPModN_topology_eq`,
  `Papers.arxiv_2604_27588.modularTopology_eq_nablaLCat_topology`,
  `Papers.arxiv_2604_27588.modularTopology_eq_nablaLCat_centeredBallTopology`,
  `Papers.arxiv_2604_27588.nablaLCatToLQPModN_topology_eq`,
  `Papers.arxiv_2604_27588.nablaCat_topology_nonOpenBallModular_ne`,
  `Papers.arxiv_2604_27588.not_isTopologicalBasis_nablaCat_openBallFamily_nonOpenBallModular`:
  topological coincidence and non-unital basis counterexample.

## Source correspondence

Corresponds to Section 5 of `arXiv:2604.27588v1` (`ModularQPM.tex`):
- Theorem 5.6: `nablaCatToQPModN`, `qpmodNToNablaCat`,
  `nablaCatToQPModN_comp_qpmodNToNablaCat`, `qpmodNToNablaCat_comp_nablaCatToQPModN`,
  `nablaCatEquivQPModN`.
- Theorem 5.7: `nablaLCatToLQPModN`, `lqpmodNToNablaLCat`,
  `nablaLCatToLQPModN_comp_lqpmodNToNablaLCat`, `lqpmodNToNablaLCat_comp_nablaLCatToLQPModN`,
  `nablaLCatEquivLQPModN`.
- Theorem 5.8 (and Remark 2.19): `nablaLeftRegFunctor`, `nablaLCatInclusion`,
  `nablaLeftRegFunctor_comp_nablaLCatToLQPModN`, `qpmodNToNablaCat_comp_nablaLeftRegFunctor`,
  `nablaLCatInclusion_comp_nablaCatToQPModN`, `isModularNonexpansive_id_leftRegularization`,
  `isEmpty_leftRegularizationFunctorN_adj`, `isEmpty_nablaLeftRegFunctor_adj`.
- Theorem 5.9: `nablaCatOfModular`, `nablaLCatOfModular`,
  `nablaCatOfModular_openBall_stepFunction`, `nablaLCatOfModular_openBall_stepFunctionL`,
  `exists_modularBall_subset_nablaCat_openBall`, `exists_modularBall_subset_nablaLCat_openBall`,
  `modularTopology_eq_nablaCat_centeredBallTopology`, `nablaCatToQPModN_topology_eq`,
  `modularTopology_eq_nablaLCat_topology`, `modularTopology_eq_nablaLCat_centeredBallTopology`,
  `nablaLCatToLQPModN_topology_eq`, `nablaCat_topology_nonOpenBallModular_ne`,
  `not_isTopologicalBasis_nablaCat_openBallFamily_nonOpenBallModular`.
-/

@[expose] public section

namespace Papers.arxiv_2604_27588

open CategoryTheory PaperLib
open scoped ENNReal

universe u

private theorem quantaleFunctor_heq_of_eq {Q : Type*} [Semigroup Q] [CompleteLattice Q]
    {A₁ A₂ B₁ B₂ : Quantale.QuantaleCat.{u} Q} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (g₁ : A₁ ⟶ B₁) (g₂ : A₂ ⟶ B₂) (hfun : g₁.toFun ≍ g₂.toFun) : g₁ ≍ g₂ := by
  subst hA
  subst hB
  exact heq_of_eq (Quantale.QuantaleFunctor.ext (congrFun (eq_of_heq hfun)))

private theorem nonexpansiveHom_heq_of_eq {A₁ A₂ B₁ B₂ : QPModSpace.{u}}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (g₁ : NonexpansiveHom A₁ B₁) (g₂ : NonexpansiveHom A₂ B₂)
    (hfun : g₁.toFun ≍ g₂.toFun) : g₁ ≍ g₂ := by
  subst hA
  subst hB
  exact heq_of_eq (NonexpansiveHom.ext (congrFun (eq_of_heq hfun)))

/-! ### Theorem 5.6: Isomorphism between $\nabla$-$\mathsf{Cat}$ and $\mathsf{QPMod}_n$ -/

section NablaCatEquivQPModN

/-- Functor $\mathscr{E}_\nabla : \nabla\text{-}\mathsf{Cat} \to \mathsf{QPMod}_n$ sending a
$\nabla$-category $(X, a)$ to the quasi-pseudometric modular space $(X, w_a)$ with
$w_a(t, x, y) = a(x, y)(t)$, leaving morphisms unchanged. -/
def nablaCatToQPModN : Quantale.QuantaleCat.{u} Nabla ⥤ QPModN.{u} where
  obj X :=
    { space :=
        { carrier := X
          modular := fun t x y ↦ (X.hom x y).eval t
          isModular := isQuasiPseudometricModular_iff.mpr
            ⟨fun t x ↦ by
              rw [Quantale.QuantaleCat.hom_self, Nabla.eval_top],
            fun t s x y z ↦ by
              have hle := Nabla.le_iff_forall_eval.mp (X.mul_le_hom x y z) (posAdd t s)
              rw [Nabla.eval_mul, Nabla.convEq_def] at hle
              exact hle.trans (iInf_le (fun q :
                {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = (posAdd t s).1} ↦
                  (X.hom x z).eval q.1.1 + (X.hom z y).eval q.1.2)
                ⟨⟨t, s⟩, val_posAdd t s⟩)⟩ } }
  map {X Y} f :=
    { toFun := f.toFun
      nonexpansive := isModularNonexpansive_iff.mpr fun t x y ↦
        Nabla.le_iff_forall_eval.mp (f.map_hom_le x y) t }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `nablaCatToQPModN` on modular values. -/
@[simp, grind =]
theorem nablaCatToQPModN_obj_modular (X : Quantale.QuantaleCat.{u} Nabla)
    (t : Set.Ioi (0 : ℝ)) (x y : X) :
    (nablaCatToQPModN.obj X).space.modular t x y = (X.hom x y).eval t := rfl

/-- Morphism action of `nablaCatToQPModN` on points. -/
@[simp, grind =]
theorem nablaCatToQPModN_map_apply {X Y : Quantale.QuantaleCat.{u} Nabla} (f : X ⟶ Y) (x : X) :
    (nablaCatToQPModN.map f).toFun x = f.toFun x := rfl

/-- Functor $\mathscr{E}_{\mathsf{Mod}} : \mathsf{QPMod}_n \to \nabla\text{-}\mathsf{Cat}$ sending a
quasi-pseudometric modular space $(X, w)$ to $(X, a_w)$ with $a_w(x, y)(t) = w(t, x, y)$, leaving
morphisms unchanged. -/
def qpmodNToNablaCat : QPModN.{u} ⥤ Quantale.QuantaleCat.{u} Nabla where
  obj X :=
    { carrier := X
      hom := fun x y ↦
        Nabla.ofAntitone (fun t ↦ X.space.modular t x y) (X.space.isModular.antitone x y)
      top_le_self := fun x ↦ Nabla.le_iff_forall_eval.mpr fun t ↦ by
        rw [Nabla.eval_ofAntitone, Nabla.eval_top, X.space.isModular.self t x]
      mul_le_hom := fun x y z ↦ Nabla.le_iff_forall_eval.mpr fun t ↦ by
        rw [Nabla.eval_ofAntitone, Nabla.eval_mul, Nabla.convEq_def]
        refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
        have hadd : posAdd r s = t := Subtype.ext hrs
        exact (congrArg (fun u ↦ X.space.modular u x y) hadd.symm).trans_le
          (X.space.isModular.triangle r s x y z) }
  map {X Y} f :=
    { toFun := f.toFun
      le_hom := fun x y ↦ Nabla.le_iff_forall_eval.mpr fun t ↦ by
        rw [Nabla.eval_ofAntitone, Nabla.eval_ofAntitone]
        exact f.nonexpansive t x y }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `qpmodNToNablaCat` on hom-objects. -/
@[simp, grind =]
theorem qpmodNToNablaCat_obj_hom (X : QPModN.{u}) (x y : X) :
    (qpmodNToNablaCat.obj X).hom x y =
      Nabla.ofAntitone (fun t ↦ X.space.modular t x y) (X.space.isModular.antitone x y) := rfl

/-- Morphism action of `qpmodNToNablaCat` on points. -/
@[simp, grind =]
theorem qpmodNToNablaCat_map_apply {X Y : QPModN.{u}} (f : X ⟶ Y) (x : X) :
    (qpmodNToNablaCat.map f).toFun x = f.toFun x := rfl

private theorem nablaCat_obj_roundtrip (X : Quantale.QuantaleCat.{u} Nabla) :
    (nablaCatToQPModN ⋙ qpmodNToNablaCat).obj X = X := by
  cases X with
  | mk carrier hom top_le_self mul_le_hom =>
    change Quantale.QuantaleCat.mk carrier
      (fun x y ↦ Nabla.ofAntitone (fun t ↦ (hom x y).eval t) _) _ _ =
      Quantale.QuantaleCat.mk carrier hom top_le_self mul_le_hom
    congr 1

private theorem qpmodN_obj_roundtrip (X : QPModN.{u}) :
    (qpmodNToNablaCat ⋙ nablaCatToQPModN).obj X = X := by
  cases X with
  | mk sp =>
    cases sp with
    | mk carrier modular isMod => rfl

/-- Strict isomorphism law `nablaCatToQPModN ⋙ qpmodNToNablaCat = 𝟭 _`. -/
theorem nablaCatToQPModN_comp_qpmodNToNablaCat :
    nablaCatToQPModN.{u} ⋙ qpmodNToNablaCat.{u} = 𝟭 (Quantale.QuantaleCat.{u} Nabla) :=
  Functor.hext nablaCat_obj_roundtrip fun _ _ _ ↦
    quantaleFunctor_heq_of_eq (nablaCat_obj_roundtrip _) (nablaCat_obj_roundtrip _) _ _ HEq.rfl

/-- Strict isomorphism law `qpmodNToNablaCat ⋙ nablaCatToQPModN = 𝟭 QPModN`. -/
theorem qpmodNToNablaCat_comp_nablaCatToQPModN :
    qpmodNToNablaCat.{u} ⋙ nablaCatToQPModN.{u} = 𝟭 QPModN.{u} :=
  Functor.hext qpmodN_obj_roundtrip fun _ _ _ ↦
    nonexpansiveHom_heq_of_eq (congrArg QPModN.space (qpmodN_obj_roundtrip _))
      (congrArg QPModN.space (qpmodN_obj_roundtrip _)) _ _ HEq.rfl

/-- Equivalence of categories $\nabla\text{-}\mathsf{Cat} \simeq \mathsf{QPMod}_n$. -/
noncomputable def nablaCatEquivQPModN : Quantale.QuantaleCat.{u} Nabla ≌ QPModN.{u} where
  functor := nablaCatToQPModN
  inverse := qpmodNToNablaCat
  unitIso := NatIso.ofComponents
    (fun _ ↦
      { hom :=
          { toFun := id
            le_hom := fun _ _ ↦ Nabla.le_iff_forall_eval.mpr fun _ ↦ le_rfl }
        inv :=
          { toFun := id
            le_hom := fun _ _ ↦ Nabla.le_iff_forall_eval.mpr fun _ ↦ le_rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := { toFun := id, nonexpansive := fun _ _ _ ↦ le_rfl }
        inv := { toFun := id, nonexpansive := fun _ _ _ ↦ le_rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

end NablaCatEquivQPModN

/-! ### Theorem 5.7: Isomorphism between $\nabla_L$-$\mathsf{Cat}$ and $\mathsf{LQPMod}_n$ -/

section NablaLCatEquivLQPModN

/-- Functor $\mathscr{E}_{\nabla_L} : \nabla_L\text{-}\mathsf{Cat} \to \mathsf{LQPMod}_n$ sending a
$\nabla_L$-category $(X, a)$ to the left-continuous quasi-pseudometric modular space $(X, w_a)$
with $w_a(t, x, y) = a(x, y)(t)$, leaving morphisms unchanged. -/
noncomputable def nablaLCatToLQPModN : Quantale.QuantaleCat.{u} NablaL ⥤ LQPModN.{u} where
  obj X :=
    let w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞ := fun t x y ↦ (X.hom x y).eval t
    have hw : IsQuasiPseudometricModular w := isQuasiPseudometricModular_iff.mpr
      ⟨fun t x ↦ by
        change (X.hom x x).eval t = 0
        rw [Quantale.QuantaleCat.hom_self, NablaL.eval_top],
      fun t s x y z ↦ by
        have hle := NablaL.le_iff_forall_eval.mp (X.mul_le_hom x y z) (posAdd t s)
        rw [NablaL.eval_mul, Nabla.convEq_def] at hle
        exact hle.trans (iInf_le (fun q :
          {q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) // q.1.1 + q.2.1 = (posAdd t s).1} ↦
            (X.hom x z).toNabla.eval q.1.1 + (X.hom z y).toNabla.eval q.1.2)
          ⟨⟨t, s⟩, val_posAdd t s⟩)⟩
    { space :=
        { carrier := X
          modular := w
          isModular := hw
          isLeftContinuous := (isLeftContinuousModular_iff_iInf hw).mpr fun x y t ↦
            (X.hom x y).eval_eq_iInf_lt t } }
  map {X Y} f :=
    { toFun := f.toFun
      nonexpansive := isModularNonexpansive_iff.mpr fun t x y ↦
        NablaL.le_iff_forall_eval.mp (f.map_hom_le x y) t }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `nablaLCatToLQPModN` on modular values. -/
@[simp, grind =]
theorem nablaLCatToLQPModN_obj_modular (X : Quantale.QuantaleCat.{u} NablaL)
    (t : Set.Ioi (0 : ℝ)) (x y : X) :
    (nablaLCatToLQPModN.obj X).space.modular t x y = (X.hom x y).eval t := rfl

/-- Morphism action of `nablaLCatToLQPModN` on points. -/
@[simp, grind =]
theorem nablaLCatToLQPModN_map_apply {X Y : Quantale.QuantaleCat.{u} NablaL} (f : X ⟶ Y)
    (x : X) : (nablaLCatToLQPModN.map f).toFun x = f.toFun x := rfl

/-- Inverse functor $\mathsf{LQPMod}_n \to \nabla_L\text{-}\mathsf{Cat}$ sending a left-continuous
quasi-pseudometric modular space $(X, w)$ to $(X, a_w)$ with $a_w(x, y)(t) = w(t, x, y)$. -/
def lqpmodNToNablaLCat : LQPModN.{u} ⥤ Quantale.QuantaleCat.{u} NablaL where
  obj X :=
    { carrier := X
      hom := fun x y ↦
        { toNabla :=
            Nabla.ofAntitone (fun t ↦ X.space.modular t x y) (X.space.isModular.antitone x y)
          isLeftContinuous := (Nabla.isLeftContinuous_iff _).mpr fun t ↦ by
            simp only [Nabla.eval_ofAntitone]
            exact (isLeftContinuousModular_iff_iInf X.space.isModular).mp
              X.space.isLeftContinuous x y t }
      top_le_self := fun x ↦ NablaL.le_iff_forall_eval.mpr fun t ↦ by
        rw [NablaL.eval_top, NablaL.eval_def, Nabla.eval_ofAntitone, X.space.isModular.self t x]
      mul_le_hom := fun x y z ↦ NablaL.le_iff_forall_eval.mpr fun t ↦ by
        rw [NablaL.eval_def, Nabla.eval_ofAntitone, NablaL.eval_mul, Nabla.convEq_def]
        refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
        have hadd : posAdd r s = t := Subtype.ext hrs
        exact (congrArg (fun u ↦ X.space.modular u x y) hadd.symm).trans_le
          (X.space.isModular.triangle r s x y z) }
  map {X Y} f :=
    { toFun := f.toFun
      le_hom := fun x y ↦ NablaL.le_iff_forall_eval.mpr fun t ↦ by
        rw [NablaL.eval_def, Nabla.eval_ofAntitone, NablaL.eval_def, Nabla.eval_ofAntitone]
        exact f.nonexpansive t x y }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `lqpmodNToNablaLCat` on hom-objects via `eval`. -/
@[simp, grind =]
theorem lqpmodNToNablaLCat_obj_hom_eval (X : LQPModN.{u}) (x y : X) (t : Set.Ioi (0 : ℝ)) :
    ((lqpmodNToNablaLCat.obj X).hom x y).eval t = X.space.modular t x y := rfl

/-- Morphism action of `lqpmodNToNablaLCat` on points. -/
@[simp, grind =]
theorem lqpmodNToNablaLCat_map_apply {X Y : LQPModN.{u}} (f : X ⟶ Y) (x : X) :
    (lqpmodNToNablaLCat.map f).toFun x = f.toFun x := rfl

private theorem nablaLCat_obj_roundtrip (X : Quantale.QuantaleCat.{u} NablaL) :
    (nablaLCatToLQPModN ⋙ lqpmodNToNablaLCat).obj X = X := by
  cases X with
  | mk carrier hom top_le_self mul_le_hom =>
    change Quantale.QuantaleCat.mk (Q := NablaL) carrier
      (fun x y ↦ ⟨Nabla.ofAntitone (fun t ↦ (hom x y).eval t) _, _⟩) _ _ =
      Quantale.QuantaleCat.mk (Q := NablaL) carrier hom top_le_self mul_le_hom
    congr 1

private theorem lqpmodN_obj_roundtrip (X : LQPModN.{u}) :
    (lqpmodNToNablaLCat ⋙ nablaLCatToLQPModN).obj X = X := by
  cases X with
  | mk sp =>
    cases sp with
    | mk toQP isLC =>
      cases toQP with
      | mk carrier modular isMod => rfl

/-- Strict isomorphism law `nablaLCatToLQPModN ⋙ lqpmodNToNablaLCat = 𝟭 _`. -/
theorem nablaLCatToLQPModN_comp_lqpmodNToNablaLCat :
    nablaLCatToLQPModN.{u} ⋙ lqpmodNToNablaLCat.{u} = 𝟭 (Quantale.QuantaleCat.{u} NablaL) :=
  Functor.hext nablaLCat_obj_roundtrip fun _ _ _ ↦
    quantaleFunctor_heq_of_eq (nablaLCat_obj_roundtrip _) (nablaLCat_obj_roundtrip _) _ _ HEq.rfl

/-- Strict isomorphism law `lqpmodNToNablaLCat ⋙ nablaLCatToLQPModN = 𝟭 LQPModN`. -/
theorem lqpmodNToNablaLCat_comp_nablaLCatToLQPModN :
    lqpmodNToNablaLCat.{u} ⋙ nablaLCatToLQPModN.{u} = 𝟭 LQPModN.{u} :=
  Functor.hext lqpmodN_obj_roundtrip fun _ _ _ ↦
    nonexpansiveHom_heq_of_eq
      (congrArg (LQPModSpace.toQPModSpace ∘ LQPModN.space) (lqpmodN_obj_roundtrip _))
      (congrArg (LQPModSpace.toQPModSpace ∘ LQPModN.space) (lqpmodN_obj_roundtrip _)) _ _ HEq.rfl

/-- Equivalence of categories $\nabla_L\text{-}\mathsf{Cat} \simeq \mathsf{LQPMod}_n$. -/
noncomputable def nablaLCatEquivLQPModN : Quantale.QuantaleCat.{u} NablaL ≌ LQPModN.{u} where
  functor := nablaLCatToLQPModN
  inverse := lqpmodNToNablaLCat
  unitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := { toFun := id, le_hom := fun _ _ ↦ NablaL.le_iff_forall_eval.mpr fun _ ↦ le_rfl }
        inv := { toFun := id, le_hom := fun _ _ ↦ NablaL.le_iff_forall_eval.mpr fun _ ↦ le_rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := { toFun := id, nonexpansive := fun _ _ _ ↦ le_rfl }
        inv := { toFun := id, nonexpansive := fun _ _ _ ↦ le_rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ ↦ rfl)
  functor_unitIso_comp _ := NonexpansiveHom.ext fun _ ↦ rfl

end NablaLCatEquivLQPModN

/-! ### Theorem 5.8: Commutative Left-Regularization Square and Remark 2.19 -/

section CommutativeSquare

/-- Left-regularization functor $\mathscr{U} : \nabla\text{-}\mathsf{Cat} \to
\nabla_L\text{-}\mathsf{Cat}$ mapping $(X, a)$ to $(X, \widetilde{a})$ and leaving morphisms
unchanged. -/
noncomputable def nablaLeftRegFunctor :
    Quantale.QuantaleCat.{u} Nabla ⥤ Quantale.QuantaleCat.{u} NablaL where
  obj X :=
    { carrier := X
      hom := fun x y ↦ NablaL.ofLeftReg (X.hom x y)
      top_le_self := fun x ↦ NablaL.le_iff_toNabla.mpr <| by
        rw [NablaL.toNabla_top, NablaL.toNabla_ofLeftReg, X.hom_self]
        exact (Nabla.le_leftReg_iff Nabla.isLeftContinuous_top).mpr le_rfl
      mul_le_hom := fun x y z ↦ NablaL.le_iff_toNabla.mpr <| by
        rw [NablaL.toNabla_mul, NablaL.toNabla_ofLeftReg, NablaL.toNabla_ofLeftReg,
          NablaL.toNabla_ofLeftReg]
        refine (Nabla.le_leftReg_iff
          (Nabla.isLeftContinuous_mul (Nabla.isLeftContinuous_leftReg _)
            (Nabla.isLeftContinuous_leftReg _))).mpr ?_
        exact (mul_le_mul' (Nabla.leftReg_le _) (Nabla.leftReg_le _)).trans (X.mul_le_hom x y z) }
  map {X Y} f :=
    { toFun := f.toFun
      le_hom := fun x y ↦ NablaL.le_iff_toNabla.mpr <| by
        rw [NablaL.toNabla_ofLeftReg, NablaL.toNabla_ofLeftReg]
        exact Nabla.leftReg_mono (f.map_hom_le x y) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `nablaLeftRegFunctor` on hom-objects via `eval`. -/
@[simp, grind =]
theorem nablaLeftRegFunctor_obj_hom_eval (X : Quantale.QuantaleCat.{u} Nabla) (x y : X)
    (t : Set.Ioi (0 : ℝ)) :
    ((nablaLeftRegFunctor.obj X).hom x y).eval t =
      ⨅ s : {s : Set.Ioi (0 : ℝ) // s < t}, (X.hom x y).eval s.1 := rfl

/-- Morphism action of `nablaLeftRegFunctor` on points. -/
@[simp, grind =]
theorem nablaLeftRegFunctor_map_apply {X Y : Quantale.QuantaleCat.{u} Nabla} (f : X ⟶ Y)
    (x : X) : (nablaLeftRegFunctor.map f).toFun x = f.toFun x := rfl

/-- Full inclusion functor $\nabla_L\text{-}\mathsf{Cat} \hookrightarrow
\nabla\text{-}\mathsf{Cat}$. -/
def nablaLCatInclusion : Quantale.QuantaleCat.{u} NablaL ⥤ Quantale.QuantaleCat.{u} Nabla where
  obj X :=
    { carrier := X
      hom := fun x y ↦ (X.hom x y).toNabla
      top_le_self := fun x ↦ by
        rw [← NablaL.toNabla_top]
        exact NablaL.le_iff_toNabla.mp (X.top_le_self x)
      mul_le_hom := fun x y z ↦ by
        rw [← NablaL.toNabla_mul]
        exact NablaL.le_iff_toNabla.mp (X.mul_le_hom x y z) }
  map f :=
    { toFun := f.toFun
      le_hom := fun x y ↦ NablaL.le_iff_toNabla.mp (f.map_hom_le x y) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `nablaLCatInclusion` is faithful. -/
instance instFaithfulNablaLCatInclusion : nablaLCatInclusion.{u}.Faithful where
  map_injective h := Quantale.QuantaleFunctor.ext fun x ↦
    congrArg (fun k : _ ↦ k.toFun x) h

/-- `nablaLCatInclusion` is full. -/
instance instFullNablaLCatInclusion : nablaLCatInclusion.{u}.Full where
  map_surjective f := ⟨{ toFun := f.toFun, le_hom := f.le_hom }, rfl⟩

/-- **Left-Regularization Commutative Square.** Left regularization commutes strictly with the
categorical isomorphisms:
`nablaLeftRegFunctor ⋙ nablaLCatToLQPModN = nablaCatToQPModN ⋙ leftRegularizationFunctorN`. -/
theorem nablaLeftRegFunctor_comp_nablaLCatToLQPModN :
    nablaLeftRegFunctor.{u} ⋙ nablaLCatToLQPModN.{u} =
      nablaCatToQPModN.{u} ⋙ leftRegularizationFunctorN.{u} := by
  have hobj : ∀ X : Quantale.QuantaleCat.{u} Nabla,
      (nablaLeftRegFunctor.{u} ⋙ nablaLCatToLQPModN.{u}).obj X =
        (nablaCatToQPModN.{u} ⋙ leftRegularizationFunctorN.{u}).obj X := fun _ ↦ rfl
  refine Functor.hext hobj fun X Y _ ↦ ?_
  exact nonexpansiveHom_heq_of_eq
    (congrArg (LQPModSpace.toQPModSpace ∘ LQPModN.space) (hobj X))
    (congrArg (LQPModSpace.toQPModSpace ∘ LQPModN.space) (hobj Y)) _ _ HEq.rfl

private theorem qpmodN_nablaLeftReg_obj (X : QPModN.{u}) :
    (qpmodNToNablaCat.{u} ⋙ nablaLeftRegFunctor.{u}).obj X =
      (leftRegularizationFunctorN.{u} ⋙ lqpmodNToNablaLCat.{u}).obj X := by
  change Quantale.QuantaleCat.mk (Q := NablaL) X.space.carrier _ _ _ =
    Quantale.QuantaleCat.mk (Q := NablaL) X.space.carrier _ _ _
  congr 1

/-- Inverse form of the left-regularization commutative square:
`qpmodNToNablaCat ⋙ nablaLeftRegFunctor = leftRegularizationFunctorN ⋙ lqpmodNToNablaLCat`. -/
theorem qpmodNToNablaCat_comp_nablaLeftRegFunctor :
    qpmodNToNablaCat.{u} ⋙ nablaLeftRegFunctor.{u} =
      leftRegularizationFunctorN.{u} ⋙ lqpmodNToNablaLCat.{u} :=
  Functor.hext qpmodN_nablaLeftReg_obj fun X Y _ ↦
    quantaleFunctor_heq_of_eq (qpmodN_nablaLeftReg_obj X) (qpmodN_nablaLeftReg_obj Y) _ _ HEq.rfl

/-- Commutation of the full subcategory inclusions:
`nablaLCatInclusion ⋙ nablaCatToQPModN = nablaLCatToLQPModN ⋙ lqpmodNInclusion`. -/
theorem nablaLCatInclusion_comp_nablaCatToQPModN :
    nablaLCatInclusion.{u} ⋙ nablaCatToQPModN.{u} =
      nablaLCatToLQPModN.{u} ⋙ lqpmodNInclusion.{u} := by
  have hobj : ∀ X : Quantale.QuantaleCat.{u} NablaL,
      (nablaLCatInclusion.{u} ⋙ nablaCatToQPModN.{u}).obj X =
        (nablaLCatToLQPModN.{u} ⋙ lqpmodNInclusion.{u}).obj X := fun _ ↦ rfl
  refine Functor.hext hobj fun X Y _ ↦ ?_
  exact nonexpansiveHom_heq_of_eq
    (congrArg QPModN.space (hobj X)) (congrArg QPModN.space (hobj Y)) _ _ HEq.rfl

/-- For every quasi-pseudometric modular $w$, the identity map $(X, \widetilde{w}) \to (X, w)$ is
always nonexpansive (since $w \le \widetilde{w}$). -/
theorem isModularNonexpansive_id_leftRegularization {X : Type*}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w) :
    IsModularNonexpansive (leftRegularization w) w id :=
  fun t x y ↦ le_leftRegularization hw t x y

private theorem not_hom_card_four_le_two
    {α : Type*} (g₀ g₁ g₂ g₃ : α) (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h03 : g₀ ≠ g₃)
    (h12 : g₁ ≠ g₂) (h13 : g₁ ≠ g₃) (h23 : g₂ ≠ g₃) (phi : α → Bool)
    (hphi : Function.Injective phi) : False := by
  have hcol : phi g₀ = phi g₁ ∨ phi g₀ = phi g₂ ∨ phi g₀ = phi g₃ ∨
      phi g₁ = phi g₂ ∨ phi g₁ = phi g₃ ∨ phi g₂ = phi g₃ := by
    cases phi g₀ <;> cases phi g₁ <;> cases phi g₂ <;> cases phi g₃ <;> decide
  rcases hcol with h | h | h | h | h | h
  · exact h01 (hphi h)
  · exact h02 (hphi h)
  · exact h03 (hphi h)
  · exact h12 (hphi h)
  · exact h13 (hphi h)
  · exact h23 (hphi h)

private noncomputable abbrev stepBoolQPModN : QPModN.{0} :=
  ⟨⟨Bool, stepModular Bool,
    (isMetricModular_stepModular Bool).isQuasiMetricModular.isQuasiPseudometricModular⟩⟩

private theorem stepBool_leftReg_all_nonexpansive (g : Bool → Bool) :
    IsModularNonexpansive (leftRegularization (stepModular Bool))
      (leftRegularization (stepModular Bool)) g := by
  intro t x y
  rw [leftRegularization_stepModular, leftRegularization_stepModular]
  classical
  by_cases hgx : g x = g y
  · simp [hgx]
  · have hxy : x ≠ y := fun h ↦ hgx (congrArg g h)
    simp [hgx, hxy]

private theorem stepBool_to_leftReg_const
    (f : stepBoolQPModN ⟶
      lqpmodNInclusion.{0}.obj (leftRegularizationFunctorN.{0}.obj stepBoolQPModN)) :
    f.toFun true = f.toFun false := by
  let t₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let bT : Bool := f.toFun true
  let bF : Bool := f.toFun false
  have h1 : leftRegularization (stepModular Bool) t₁ bT bF ≤
      stepModular Bool t₁ true false := f.nonexpansive t₁ true false
  rw [leftRegularization_stepModular, stepModular_def] at h1
  classical
  change bT = bF
  by_contra hne
  have hle1 : t₁.1 ≤ 1 := le_rfl
  have hlt1 : ¬ t₁.1 < 1 := lt_irrefl 1
  simp only [hne, Bool.true_eq_false, ↓reduceIte, hle1, hlt1] at h1
  exact one_ne_zero (le_bot_iff.mp h1)

/-- Unlike $\mathscr{L} : \mathsf{QPMod} \to \mathsf{LQPMod}$, the left-regularization functor
`leftRegularizationFunctorN` on nonexpansive morphisms admits no adjunction
$\mathscr{L} \dashv \mathscr{I}$ (`LQPModN` is not reflective in `QPModN` via $\mathscr{L}$). -/
theorem isEmpty_leftRegularizationFunctorN_adj :
    IsEmpty (leftRegularizationFunctorN.{0} ⊣ lqpmodNInclusion.{0}) := ⟨fun adj ↦ by
  let Y := leftRegularizationFunctorN.{0}.obj stepBoolQPModN
  let mkHom (g : Bool → Bool) : Y ⟶ Y :=
    { toFun := g
      nonexpansive := stepBool_leftReg_all_nonexpansive g }
  let g₀ := mkHom (fun _ ↦ true)
  let g₁ := mkHom (fun _ ↦ false)
  let g₂ := mkHom id
  let g₃ := mkHom not
  have hphi_inj : Function.Injective
      (fun g : Y ⟶ Y ↦ (adj.homEquiv stepBoolQPModN Y g).toFun true) := by
    intro a b hab
    apply (adj.homEquiv stepBoolQPModN Y).injective
    apply NonexpansiveHom.ext
    intro x
    cases x
    · change (adj.homEquiv stepBoolQPModN Y a).toFun false =
        (adj.homEquiv stepBoolQPModN Y b).toFun false
      exact (stepBool_to_leftReg_const (adj.homEquiv stepBoolQPModN Y a)).symm.trans
        (hab.trans (stepBool_to_leftReg_const (adj.homEquiv stepBoolQPModN Y b)))
    · exact hab
  exact not_hom_card_four_le_two g₀ g₁ g₂ g₃
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y ⟶ Y ↦ k.toFun true) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y ⟶ Y ↦ k.toFun false) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y ⟶ Y ↦ k.toFun true) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y ⟶ Y ↦ k.toFun true) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y ⟶ Y ↦ k.toFun false) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y ⟶ Y ↦ k.toFun true) h))
    _ hphi_inj⟩

/-- The $\nabla$-category left-regularization functor `nablaLeftRegFunctor` also admits no left
adjunction to the inclusion `nablaLCatInclusion`. -/
theorem isEmpty_nablaLeftRegFunctor_adj :
    IsEmpty (nablaLeftRegFunctor.{0} ⊣ nablaLCatInclusion.{0}) := ⟨fun adj ↦ by
  let X₀ := qpmodNToNablaCat.{0}.obj stepBoolQPModN
  let Y₀ := nablaLeftRegFunctor.{0}.obj X₀
  let mkHom (g : Bool → Bool) : Y₀ ⟶ Y₀ :=
    { toFun := g
      le_hom := fun x y ↦ NablaL.le_iff_forall_eval.mpr fun t ↦
        stepBool_leftReg_all_nonexpansive g t x y }
  let g₀ := mkHom (fun _ ↦ true)
  let g₁ := mkHom (fun _ ↦ false)
  let g₂ := mkHom id
  let g₃ := mkHom not
  have hphi_inj : Function.Injective (fun g : Y₀ ⟶ Y₀ ↦ (adj.homEquiv X₀ Y₀ g).toFun true) := by
    intro a b hab
    apply (adj.homEquiv X₀ Y₀).injective
    apply Quantale.QuantaleFunctor.ext
    intro x
    have hconst : ∀ (h : X₀ ⟶ nablaLCatInclusion.{0}.obj Y₀),
        h.toFun true = h.toFun false := fun h ↦ by
      let t₁ : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
      let bT : Bool := h.toFun true
      let bF : Bool := h.toFun false
      have h1 : ((nablaLCatInclusion.{0}.obj Y₀).hom bT bF).eval t₁ ≤
          (X₀.hom true false).eval t₁ :=
        Nabla.le_iff_forall_eval.mp (h.map_hom_le true false) t₁
      have hL : (X₀.hom true false).eval t₁ = 0 := by
        change stepModular Bool t₁ true false = 0
        rw [stepModular_def]
        classical
        simp [t₁]
      have hR : ((nablaLCatInclusion.{0}.obj Y₀).hom bT bF).eval t₁ =
          leftRegularization (stepModular Bool) t₁ bT bF := rfl
      have h2 : leftRegularization (stepModular Bool) t₁ bT bF ≤ 0 :=
        hR.symm.trans_le (h1.trans_eq hL)
      rw [leftRegularization_stepModular] at h2
      classical
      change bT = bF
      by_contra hne
      have hle1 : t₁.1 ≤ 1 := le_rfl
      simp only [hne, ↓reduceIte, hle1] at h2
      exact one_ne_zero (le_bot_iff.mp h2)
    cases x
    · change (adj.homEquiv X₀ Y₀ a).toFun false = (adj.homEquiv X₀ Y₀ b).toFun false
      exact (hconst _).symm.trans (hab.trans (hconst _))
    · exact hab
  exact not_hom_card_four_le_two g₀ g₁ g₂ g₃
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y₀ ⟶ Y₀ ↦ k.toFun true) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y₀ ⟶ Y₀ ↦ k.toFun false) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y₀ ⟶ Y₀ ↦ k.toFun true) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y₀ ⟶ Y₀ ↦ k.toFun true) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y₀ ⟶ Y₀ ↦ k.toFun false) h))
    (fun h ↦ Bool.noConfusion (congrArg (fun k : Y₀ ⟶ Y₀ ↦ k.toFun true) h))
    _ hphi_inj⟩

end CommutativeSquare

/-! ### Theorem 5.9: Topological Coincidence and Non-Unital Open-Ball Counterexample -/

section TopologicalCoincidence

/-- Construct the $\nabla$-category $(X, a_w)$ associated to a quasi-pseudometric modular $w$
on `X`. -/
abbrev nablaCatOfModular {X : Type u} {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) : Quantale.QuantaleCat.{u} Nabla where
  carrier := X
  hom x y := Nabla.ofAntitone (fun t ↦ w t x y) (hw.antitone x y)
  top_le_self x := Nabla.le_iff_forall_eval.mpr fun t ↦ by
    rw [Nabla.eval_ofAntitone, Nabla.eval_top, hw.self t x]
  mul_le_hom x y z := Nabla.le_iff_forall_eval.mpr fun t ↦ by
    rw [Nabla.eval_ofAntitone, Nabla.eval_mul, Nabla.convEq_def]
    refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    have hadd : posAdd r s = t := Subtype.ext hrs
    exact (congrArg (fun u ↦ w u x y) hadd.symm).trans_le (hw.triangle r s x y z)

/-- Hom-object formula for `nablaCatOfModular`. -/
theorem nablaCatOfModular_hom {X : Type u} {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (x y : X) :
    (nablaCatOfModular hw).hom x y = Nabla.ofAntitone (fun t ↦ w t x y) (hw.antitone x y) := rfl

/-- Construct the $\nabla_L$-category $(X, a_w)$ associated to a left-continuous quasi-pseudometric
modular $w$ on `X`. -/
abbrev nablaLCatOfModular {X : Type u} {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (hlc : IsLeftContinuousModular w) :
    Quantale.QuantaleCat.{u} NablaL where
  carrier := X
  hom x y :=
    { toNabla := Nabla.ofAntitone (fun t ↦ w t x y) (hw.antitone x y)
      isLeftContinuous := (Nabla.isLeftContinuous_iff _).mpr fun t ↦ by
        simp only [Nabla.eval_ofAntitone]
        exact (isLeftContinuousModular_iff_iInf hw).mp hlc x y t }
  top_le_self x := NablaL.le_iff_forall_eval.mpr fun t ↦ by
    rw [NablaL.eval_top, NablaL.eval_def, Nabla.eval_ofAntitone, hw.self t x]
  mul_le_hom x y z := NablaL.le_iff_forall_eval.mpr fun t ↦ by
    rw [NablaL.eval_def, Nabla.eval_ofAntitone, NablaL.eval_mul, Nabla.convEq_def]
    refine le_iInf fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_
    have hadd : posAdd r s = t := Subtype.ext hrs
    exact (congrArg (fun u ↦ w u x y) hadd.symm).trans_le (hw.triangle r s x y z)

/-- Evaluation of hom-objects in `nablaLCatOfModular`. -/
theorem eval_nablaLCatOfModular_hom {X : Type u} {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (hlc : IsLeftContinuousModular w)
    (x y : X) (t : Set.Ioi (0 : ℝ)) :
    ((nablaLCatOfModular hw hlc).hom x y).eval t = w t x y := rfl

/-- On `(nablaCatOfModular hw)`, Flagg's open ball of radius `Nabla.stepFunction t ε` centered at
`x` coincides with the modular ball $W^w_{t, \varepsilon}(x)$. -/
theorem nablaCatOfModular_openBall_stepFunction {X : Type u} {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (x : X) (t ε : Set.Ioi (0 : ℝ)) :
    (nablaCatOfModular hw).openBall x (Nabla.stepFunction t ε) = modularBall w t ε x := by
  ext y
  rw [Quantale.QuantaleCat.mem_openBall_iff, Nabla.stepFunction_wellBelow_iff,
    nablaCatOfModular_hom, Nabla.eval_ofAntitone, mem_modularBall]

/-- On `(nablaLCatOfModular hw hlc)`, Flagg's open ball of radius `NablaL.stepFunctionL t ε`
centered at `x` coincides with the modular ball $W^w_{t, \varepsilon}(x)$. -/
theorem nablaLCatOfModular_openBall_stepFunctionL {X : Type u} {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞}
    (hw : IsQuasiPseudometricModular w) (hlc : IsLeftContinuousModular w)
    (x : X) (t ε : Set.Ioi (0 : ℝ)) :
    (nablaLCatOfModular hw hlc).openBall x (NablaL.stepFunctionL t ε) = modularBall w t ε x := by
  ext y
  rw [Quantale.QuantaleCat.mem_openBall_iff, NablaL.stepFunctionL_wellBelow_iff,
    eval_nablaLCatOfModular_hom, mem_modularBall]

/-- For every `g : Nabla` well below `⊤` (including `g = ⊥`), every Flagg open ball
`(nablaCatOfModular hw).openBall x g` contains a modular ball $W^w_{t, \varepsilon}(x)$. -/
theorem exists_modularBall_subset_nablaCat_openBall {X : Type u}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w)
    (x : X) {g : Nabla} (hg : Order.WellBelow g (⊤ : Nabla)) :
    ∃ t ε : Set.Ioi (0 : ℝ), modularBall w t ε x ⊆ (nablaCatOfModular hw).openBall x g := by
  rcases eq_or_ne g ⊥ with rfl | hgbot
  · refine ⟨⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, fun y hy ↦ ?_⟩
    rw [mem_modularBall, ENNReal.ofReal_one] at hy
    rw [Quantale.QuantaleCat.mem_openBall_iff, Order.bot_wellBelow_iff]
    intro heq
    have h1 := congrArg (fun f : Nabla ↦ f.eval ⟨1, zero_lt_one⟩) heq
    rw [nablaCatOfModular_hom, Nabla.eval_ofAntitone, Nabla.eval_bot] at h1
    exact not_top_lt (h1.symm.trans_lt hy)
  · obtain ⟨⟨s, hs⟩, hinf⟩ := (Nabla.wellBelow_top_iff g).mp hg
    have hinf_ne_top : (⨅ u : Set.Ioi (0 : ℝ), g.eval u) ≠ ⊤ := by
      by_contra htop
      apply hgbot
      refine Nabla.ext_eval fun t ↦ ?_
      rw [Nabla.eval_bot]
      exact top_unique ((htop.symm).trans_le (iInf_le _ t)).ge
    let ε : Set.Ioi (0 : ℝ) :=
      ⟨(⨅ u : Set.Ioi (0 : ℝ), g.eval u).toReal, ENNReal.toReal_pos hinf.ne' hinf_ne_top⟩
    have hε_eq : ENNReal.ofReal ε.1 = ⨅ u : Set.Ioi (0 : ℝ), g.eval u :=
      ENNReal.ofReal_toReal hinf_ne_top
    let t₀ : Set.Ioi (0 : ℝ) := posHalf s
    have hle : g ≤ Nabla.stepFunction t₀ ε := Nabla.le_iff_forall_eval.mpr fun t ↦ by
      rw [Nabla.eval_stepFunction]
      split_ifs with hlt
      · rw [hs t (lt_trans hlt (posHalf_lt s))]
      · rw [hε_eq]
        exact iInf_le _ t
    refine ⟨t₀, ε, fun y hy ↦ ?_⟩
    rw [← nablaCatOfModular_openBall_stepFunction hw x t₀ ε] at hy
    exact (nablaCatOfModular hw).openBall_anti x hle hy

/-- For every `g : NablaL` well below `⊤` (including `g = ⊥`), every Flagg open ball
`(nablaLCatOfModular hw hlc).openBall x g` contains a modular ball $W^w_{t, \varepsilon}(x)$. -/
theorem exists_modularBall_subset_nablaLCat_openBall {X : Type u}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w)
    (hlc : IsLeftContinuousModular w) (x : X) {g : NablaL}
    (hg : Order.WellBelow g (⊤ : NablaL)) :
    ∃ t ε : Set.Ioi (0 : ℝ),
      modularBall w t ε x ⊆ (nablaLCatOfModular hw hlc).openBall x g := by
  rcases eq_or_ne g ⊥ with rfl | hgbot
  · refine ⟨⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, fun y hy ↦ ?_⟩
    rw [mem_modularBall, ENNReal.ofReal_one] at hy
    rw [Quantale.QuantaleCat.mem_openBall_iff, Order.bot_wellBelow_iff]
    intro heq
    have h1 := congrArg (fun f : NablaL ↦ f.eval ⟨1, zero_lt_one⟩) heq
    rw [eval_nablaLCatOfModular_hom, NablaL.eval_bot] at h1
    exact not_top_lt (h1.symm.trans_lt hy)
  · obtain ⟨⟨s, hs⟩, hinf⟩ :=
      (Nabla.wellBelow_top_iff g.toNabla).mp ((NablaL.wellBelow_top_iff g).mp hg)
    have hinf_ne_top : (⨅ u : Set.Ioi (0 : ℝ), g.eval u) ≠ ⊤ := by
      by_contra htop
      apply hgbot
      refine NablaL.ext_eval fun t ↦ ?_
      rw [NablaL.eval_bot]
      exact top_unique ((htop.symm).trans_le (iInf_le _ t)).ge
    let ε : Set.Ioi (0 : ℝ) :=
      ⟨(⨅ u : Set.Ioi (0 : ℝ), g.eval u).toReal, ENNReal.toReal_pos hinf.ne' hinf_ne_top⟩
    have hε_eq : ENNReal.ofReal ε.1 = ⨅ u : Set.Ioi (0 : ℝ), g.eval u :=
      ENNReal.ofReal_toReal hinf_ne_top
    let t₀ : Set.Ioi (0 : ℝ) := posHalf s
    have hle : g ≤ NablaL.stepFunctionL t₀ ε := NablaL.le_iff_forall_eval.mpr fun t ↦ by
      rw [NablaL.eval_stepFunctionL]
      split_ifs with hlt
      · exact (hs t (lt_of_le_of_lt hlt (posHalf_lt s))).ge
      · rw [hε_eq]
        exact iInf_le _ t
    refine ⟨t₀, ε, fun y hy ↦ ?_⟩
    rw [← nablaLCatOfModular_openBall_stepFunctionL hw hlc x t₀ ε] at hy
    exact (nablaLCatOfModular hw hlc).openBall_anti x hle hy

/-- **Topological Coincidence (Arbitrary Modulars via Centered Balls).** For every
quasi-pseudometric modular $w$ on `X`, the modular topology $\mathcal{T}(w)$ coincides with the
centered-ball topology `(nablaCatOfModular hw).centeredBallTopology` of the corresponding
$\nabla$-category. -/
theorem modularTopology_eq_nablaCat_centeredBallTopology {X : Type u}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w) :
    modularTopology hw = (nablaCatOfModular hw).centeredBallTopology := by
  ext U
  refine (isOpen_modularTopology_iff hw (s := U)).trans ?_
  refine Iff.trans ?_
    (Quantale.QuantaleCat.isOpen_centeredBallTopology_iff (nablaCatOfModular hw) U).symm
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨t, ε, hsub⟩ ↦ ?_, fun ⟨g, hg, hsub⟩ ↦ ?_⟩
  · refine ⟨Nabla.stepFunction t ε, Nabla.stepFunction_wellBelow_top t ε, ?_⟩
    rwa [nablaCatOfModular_openBall_stepFunction]
  · obtain ⟨t, ε, hsub'⟩ := exists_modularBall_subset_nablaCat_openBall hw x hg
    exact ⟨t, ε, hsub'.trans hsub⟩

/-- Centered-ball topological coincidence stated for an arbitrary `X : QuantaleCat Nabla`. -/
theorem nablaCatToQPModN_topology_eq (X : Quantale.QuantaleCat.{u} Nabla) :
    modularTopology (nablaCatToQPModN.obj X).space.isModular = X.centeredBallTopology := by
  ext U
  refine (isOpen_modularTopology_iff (nablaCatToQPModN.obj X).space.isModular (s := U)).trans ?_
  refine Iff.trans ?_ (Quantale.QuantaleCat.isOpen_centeredBallTopology_iff X U).symm
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨t, ε, hsub⟩ ↦ ?_, fun ⟨g, hg, hsub⟩ ↦ ?_⟩
  · refine ⟨Nabla.stepFunction t ε, Nabla.stepFunction_wellBelow_top t ε, fun y hy ↦ hsub ?_⟩
    exact mem_modularBall.mpr
      ((Nabla.stepFunction_wellBelow_iff t ε (X.hom x y)).mp
        ((Quantale.QuantaleCat.mem_openBall_iff X x y (Nabla.stepFunction t ε)).mp hy))
  · obtain ⟨t, ε, hsub'⟩ := exists_modularBall_subset_nablaCat_openBall
      (nablaCatToQPModN.obj X).space.isModular x hg
    refine ⟨t, ε, fun y hy ↦ hsub ?_⟩
    have hy' : Order.WellBelow g (X.hom x y) :=
      (congrArg (Order.WellBelow g) (Nabla.ext_eval fun _ ↦ rfl)).mp
        ((Quantale.QuantaleCat.mem_openBall_iff _ x y g).mp (hsub' hy))
    exact (Quantale.QuantaleCat.mem_openBall_iff X x y g).mpr hy'

/-- **Topological Coincidence (Left-Continuous Modulars over $\nabla_L$).** For every
left-continuous quasi-pseudometric modular $w$ on `X`, the modular topology $\mathcal{T}(w)$
coincides with Flagg's open-ball topology `(nablaLCatOfModular hw hlc).topology` over the
CI-value quantale $\nabla_L$. -/
theorem modularTopology_eq_nablaLCat_topology {X : Type u}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w)
    (hlc : IsLeftContinuousModular w) :
    modularTopology hw = (nablaLCatOfModular hw hlc).topology := by
  ext U
  refine (isOpen_modularTopology_iff hw (s := U)).trans ?_
  refine Iff.trans ?_ (Quantale.QuantaleCat.isOpen_topology_iff (nablaLCatOfModular hw hlc) U).symm
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨t, ε, hsub⟩ ↦ ?_, fun ⟨g, hg, hsub⟩ ↦ ?_⟩
  · refine ⟨NablaL.stepFunctionL t ε, NablaL.stepFunctionL_wellBelow_top t ε, ?_⟩
    rwa [nablaLCatOfModular_openBall_stepFunctionL]
  · obtain ⟨t, ε, hsub'⟩ := exists_modularBall_subset_nablaLCat_openBall hw hlc x hg
    exact ⟨t, ε, hsub'.trans hsub⟩

/-- Over $\nabla_L$, the centered-ball topology coincides with both `modularTopology` and Flagg's
open-ball topology. -/
theorem modularTopology_eq_nablaLCat_centeredBallTopology {X : Type u}
    {w : Set.Ioi (0 : ℝ) → X → X → ℝ≥0∞} (hw : IsQuasiPseudometricModular w)
    (hlc : IsLeftContinuousModular w) :
    modularTopology hw = (nablaLCatOfModular hw hlc).centeredBallTopology :=
  (modularTopology_eq_nablaLCat_topology hw hlc).trans
    (nablaLCatOfModular hw hlc).centeredBallTopology_eq_topology.symm

/-- Flagg open-ball topological coincidence stated for an arbitrary `X : QuantaleCat NablaL`. -/
theorem nablaLCatToLQPModN_topology_eq (X : Quantale.QuantaleCat.{u} NablaL) :
    modularTopology (nablaLCatToLQPModN.obj X).space.isModular = X.topology := by
  ext U
  refine (isOpen_modularTopology_iff (nablaLCatToLQPModN.obj X).space.isModular (s := U)).trans ?_
  refine Iff.trans ?_ (Quantale.QuantaleCat.isOpen_topology_iff X U).symm
  refine forall₂_congr fun x _ ↦ ⟨fun ⟨t, ε, hsub⟩ ↦ ?_, fun ⟨g, hg, hsub⟩ ↦ ?_⟩
  · refine ⟨NablaL.stepFunctionL t ε, NablaL.stepFunctionL_wellBelow_top t ε, fun y hy ↦ hsub ?_⟩
    exact mem_modularBall.mpr
      ((NablaL.stepFunctionL_wellBelow_iff t ε (X.hom x y)).mp
        ((Quantale.QuantaleCat.mem_openBall_iff X x y (NablaL.stepFunctionL t ε)).mp hy))
  · obtain ⟨t, ε, hsub'⟩ := exists_modularBall_subset_nablaLCat_openBall
      (nablaLCatToLQPModN.obj X).space.isModular
      (nablaLCatToLQPModN.obj X).space.isLeftContinuous x hg
    refine ⟨t, ε, fun y hy ↦ hsub ?_⟩
    have hy' : Order.WellBelow g (X.hom x y) :=
      (congrArg (Order.WellBelow g) (NablaL.ext_eval fun _ ↦ rfl)).mp
        ((Quantale.QuantaleCat.mem_openBall_iff _ x y g).mp (hsub' hy))
    exact (Quantale.QuantaleCat.mem_openBall_iff X x y g).mpr hy'

/-- Counterexample showing that over non-unital `Nabla`, the generated open-ball topology
`(nablaCatOfModular _).topology` can be strictly finer than `modularTopology`: for
`nonOpenBallModular`, the modular ball $W_{1, 1/2}(x)$ equals the open ball
`openBall .x (Nabla.stepFunction 1 (1/2))`, hence is open in `(nablaCatOfModular _).topology`, yet
is not open in `modularTopology`. -/
theorem nablaCat_topology_nonOpenBallModular_ne :
    (nablaCatOfModular
        isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular
        ).topology ≠
      modularTopology
        isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular := by
  intro heq
  let hw := isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular
  let U : Set NonOpenBallPt :=
    modularBall nonOpenBallModular ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩ .x
  have hmem : U ∈ (nablaCatOfModular hw).openBallFamily :=
    ⟨.x, Nabla.stepFunction ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩,
      Nabla.stepFunction_wellBelow_top _ _,
      (nablaCatOfModular_openBall_stepFunction hw .x ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩).symm⟩
  have hopen_top : @IsOpen NonOpenBallPt (nablaCatOfModular hw).topology U := by
    rw [Quantale.QuantaleCat.topology_def]
    exact TopologicalSpace.isOpen_generateFrom_of_mem hmem
  rw [heq] at hopen_top
  exact not_isOpen_nonOpenBallModular hopen_top

/-- Counterexample showing that over non-unital `Nabla`, Flagg's open-ball family
`openBallFamily` on `nablaCatOfModular` for `nonOpenBallModular` is not a topological basis for its
generated topology: $W_{1, 1/2}(x) \cap W_{1/2, 1/2}(y) = \{y\}$ contains no $\nabla$-open ball
around $y$. -/
theorem not_isTopologicalBasis_nablaCat_openBallFamily_nonOpenBallModular :
    ¬ @TopologicalSpace.IsTopologicalBasis NonOpenBallPt
        (nablaCatOfModular
          isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular
          ).topology
        (nablaCatOfModular
          isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular
          ).openBallFamily := by
  intro hbasis
  let hw := isMetricModular_nonOpenBallModular.isQuasiMetricModular.isQuasiPseudometricModular
  let Xcat := nablaCatOfModular hw
  let U₁ : Set NonOpenBallPt :=
    modularBall nonOpenBallModular ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩ .x
  let U₂ : Set NonOpenBallPt :=
    modularBall nonOpenBallModular ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ .y
  have hU₁ : U₁ ∈ Xcat.openBallFamily :=
    ⟨.x, Nabla.stepFunction ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩,
      Nabla.stepFunction_wellBelow_top _ _,
      (nablaCatOfModular_openBall_stepFunction hw .x ⟨1, zero_lt_one⟩ ⟨1 / 2, by norm_num⟩).symm⟩
  have hU₂ : U₂ ∈ Xcat.openBallFamily :=
    ⟨.y, Nabla.stepFunction ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩,
      Nabla.stepFunction_wellBelow_top _ _,
      (nablaCatOfModular_openBall_stepFunction hw .y ⟨1 / 2, by norm_num⟩
        ⟨1 / 2, by norm_num⟩).symm⟩
  have hy₁ : NonOpenBallPt.y ∈ U₁ := by
    rw [mem_modularBall, nonOpenBallModular_def]
    dsimp only
    simp only [lt_self_iff_false, ↓reduceIte]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hy₂ : NonOpenBallPt.y ∈ U₂ := by
    rw [mem_modularBall, nonOpenBallModular_def]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  let _ : TopologicalSpace NonOpenBallPt := Xcat.topology
  obtain ⟨B, hB, hyB, hBsub⟩ := hbasis.exists_subset_inter U₁ hU₁ U₂ hU₂ .y ⟨hy₁, hy₂⟩
  obtain ⟨z, r, hr, rfl⟩ := (Quantale.QuantaleCat.mem_openBallFamily_iff Xcat B).mp hB
  have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  cases z with
  | x =>
    have hx_mem : NonOpenBallPt.x ∈ U₂ := (hBsub (Xcat.mem_openBall_self .x hr)).2
    rw [mem_modularBall, nonOpenBallModular_def] at hx_mem
    dsimp only at hx_mem
    have hlt1 : ((⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ))).1 < 1 := by norm_num
    simp only [hlt1, ↓reduceIte] at hx_mem
    exact not_lt_of_ge hhalf_lt.le hx_mem
  | z n =>
    have hz_mem : NonOpenBallPt.z n ∈ U₁ := (hBsub (Xcat.mem_openBall_self (.z n) hr)).1
    rw [mem_modularBall, nonOpenBallModular_def] at hz_mem
    dsimp only at hz_mem
    have hle1 : ((⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))).1 ≤ 1 := le_rfl
    simp only [hle1, ↓reduceIte] at hz_mem
    exact not_lt_of_ge hhalf_lt.le hz_mem
  | y =>
    obtain ⟨t, ε, hsub⟩ := exists_modularBall_subset_nablaCat_openBall hw .y hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ε.2
    let n₀ : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hn₀_lt : (1 : ℝ) / (n₀ : ℝ) < ε.1 := by
      simpa only [n₀, PNat.mk_coe, Nat.cast_add, Nat.cast_one] using hk
    have hzn₀_mem : NonOpenBallPt.z n₀ ∈ modularBall nonOpenBallModular t ε .y := by
      rw [mem_modularBall, nonOpenBallModular_def]
      dsimp only
      split_ifs
      · exact (ENNReal.ofReal_lt_ofReal_iff ε.2).mpr hn₀_lt
      · exact ENNReal.ofReal_pos.mpr ε.2
    have hzn₀_U₁ : NonOpenBallPt.z n₀ ∈ U₁ := (hBsub (hsub hzn₀_mem)).1
    rw [mem_modularBall, nonOpenBallModular_def] at hzn₀_U₁
    dsimp only at hzn₀_U₁
    have hle1 : ((⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))).1 ≤ 1 := le_rfl
    simp only [hle1, ↓reduceIte] at hzn₀_U₁
    exact not_lt_of_ge hhalf_lt.le hzn₀_U₁

end TopologicalCoincidence

end Papers.arxiv_2604_27588
