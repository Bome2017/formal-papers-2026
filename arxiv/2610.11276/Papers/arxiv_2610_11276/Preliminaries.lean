module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeo Koshitani and Taro Sakurai,
"Reciprocity for projective and injective direct summands", arXiv:2610.11276 (v1),
https://arxiv.org/abs/2610.11276.
Original paper copyright (c) 2026 Shigeo Koshitani and Taro Sakurai, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_11276/README.md.
-/

public import Papers.arxiv_2610_11276.Defs

/-!
# Preliminaries: Skew Bimodules, Stable/Costable Hom Spaces, and Core Summands

This module formalizes the stable and costable Hom spaces from Section 1 together with all results
of Section 2 of `arXiv:2610.11276v1` (*Reciprocity for projective and injective direct summands*,
by Shigeo Koshitani and Taro Sakurai).

## Main declarations

- `Papers.arxiv_2610_11276.projFactorSubmodule`, `Papers.arxiv_2610_11276.StableHom`,
  `Papers.arxiv_2610_11276.injFactorSubmodule`, `Papers.arxiv_2610_11276.CostableHom`:
  the subspaces $\mathrm{PHom}_B(X, Y)$ and $\mathrm{IHom}_A(X, Y)$ of morphisms factoring through
  projective or injective right modules, and the stable and costable quotient spaces
  $\underline{\mathrm{Hom}}_B(X, Y)$ and $\overline{\mathrm{Hom}}_A(X, Y)$.
- `Papers.arxiv_2610_11276.projective_rightTensor_of_injective`: if $M$ is a skew
  $(A, B)$-bimodule and $J$ is a finitely generated injective right $A$-module, then
  $J \otimes_A M$ is a projective right $B$-module.
- `Papers.arxiv_2610_11276.injective_rightHom_of_projective`: if $M$ is a skew
  $(A, B)$-bimodule and $Q$ is a finitely generated projective right $B$-module, then
  $\mathrm{Hom}_B(M, Q)$ is an injective right $A$-module.
- `Papers.arxiv_2610_11276.isSkewBimodule_iff_projective_and_injective`: converse characterization
  of skew $(A, B)$-bimodules via preservation of finitely generated injective/projective modules.
- `Papers.arxiv_2610_11276.IsInjectiveFree`, `Papers.arxiv_2610_11276.projFree`,
  `Papers.arxiv_2610_11276.injFree`: injective-free modules, Artinian injective-free / injective
  decompositions, and canonical projective-free and injective-free summands $\mathrm{pf}(Y)$ and
  $\mathrm{if}(X)$.
- `Papers.arxiv_2610_11276.stableHomEquivProjFreeHom`: for a finitely generated right $B$-module
  $Y$ and simple right $B$-module $T$,
  $\underline{\mathrm{Hom}}_B(Y, T) \simeq_F \mathrm{Hom}_B(\mathrm{pf}(Y), T)$.
- `Papers.arxiv_2610_11276.costableHomEquivInjFreeHom`: for a simple right $A$-module $S$ and
  finitely generated right $A$-module $X$,
  $\overline{\mathrm{Hom}}_A(S, X) \simeq_F \mathrm{Hom}_A(S, \mathrm{if}(X))$.

## Source correspondence

- Section 1 (`st-cat.tex`, lines 185–194): `projFactorSubmodule`, `StableHom`,
  `injFactorSubmodule`, `CostableHom`.
-  (`st-cat.tex`, lines 214–233): `projective_rightTensor_of_injective`.
-  (`st-cat.tex`, lines 235–262): `injective_rightHom_of_projective`,
  `rightHomSelfEquivDualLeftTensor`.
-  (`st-cat.tex`, lines 264–276):
  `isSkewBimodule_iff_projective_and_injective`.
- Section 2 core decompositions (`st-cat.tex`, lines 278–284): `IsInjectiveFree`,
  `exists_isCompl_isInjectiveFree_injective`, `projFree`, `injFree`.
-  (`st-cat.tex`, lines 285–325): `stableHomEquivProjFreeHom`.
-  (`st-cat.tex`, lines 328–364): `costableHomEquivInjFreeHom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11276

open MulOpposite TauCeti

universe u

/-! ### Stable and costable Hom spaces -/

section StableAndCostableHom

/-- The `F`-subspace $\mathrm{PHom}_B(X, Y) \le \mathrm{Hom}_B(X, Y)$ of right `B`-linear maps
factoring through some projective right `B`-module. -/
def projFactorSubmodule (F B X Y : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup X] [Module Bᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] :
    have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
    Submodule F (X →ₗ[Bᵐᵒᵖ] Y) := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  refine
    { carrier := {f | ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module Bᵐᵒᵖ Q)
        (_ : Module.Projective Bᵐᵒᵖ Q) (g : X →ₗ[Bᵐᵒᵖ] Q) (h : Q →ₗ[Bᵐᵒᵖ] Y), h ∘ₗ g = f}
      zero_mem' := ⟨Fin 0 → Bᵐᵒᵖ, inferInstance, inferInstance, inferInstance, 0, 0, by simp⟩
      add_mem' := fun {f₁ f₂} ⟨Q₁, _, _, _, g₁, h₁, hf₁⟩ ⟨Q₂, _, _, _, g₂, h₂, hf₂⟩ ↦
        ⟨Q₁ × Q₂, inferInstance, inferInstance, inferInstance, g₁.prod g₂, h₁.coprod h₂, by
          ext x
          simpa using congrArg₂ (· + ·) (LinearMap.congr_fun hf₁ x) (LinearMap.congr_fun hf₂ x)⟩
      smul_mem' := fun c {f} ⟨Q, _, _, _, g, h, hf⟩ ↦
        ⟨Q, inferInstance, inferInstance, inferInstance, g,
          { toFun := fun q ↦ c • h q
            map_add' := fun q₁ q₂ ↦ by rw [map_add, smul_add]
            map_smul' := fun b q ↦ by
              simp only [RingHom.id_apply, LinearMap.map_smul, smul_comm c b (h q)] },
          by
            ext x
            simpa using congrArg (c • ·) (LinearMap.congr_fun hf x)⟩ }

/-- Membership characterization for `projFactorSubmodule F B X Y`. -/
theorem mem_projFactorSubmodule_iff {F B X Y : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup X] [Module Bᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (f : X →ₗ[Bᵐᵒᵖ] Y) :
    f ∈ projFactorSubmodule F B X Y ↔
      ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module Bᵐᵒᵖ Q) (_ : Module.Projective Bᵐᵒᵖ Q)
        (g : X →ₗ[Bᵐᵒᵖ] Q) (h : Q →ₗ[Bᵐᵒᵖ] Y), h ∘ₗ g = f :=
  Iff.rfl

/-- If `X` is finitely generated over `Bᵐᵒᵖ`, then any map in `projFactorSubmodule F B X Y`
factors through a finite free right `B`-module `Fin n → B` (and hence through a finitely generated
projective right `B`-module). -/
theorem exists_fin_factor_of_mem_projFactorSubmodule {F B X Y : Type u}
    [Field F] [Ring B] [Algebra F B]
    [AddCommGroup X] [Module Bᵐᵒᵖ X] [Module.Finite Bᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    {f : X →ₗ[Bᵐᵒᵖ] Y} (hf : f ∈ projFactorSubmodule F B X Y) :
    ∃ (n : ℕ) (g : X →ₗ[Bᵐᵒᵖ] (Fin n → Bᵐᵒᵖ)) (h : (Fin n → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] Y), h ∘ₗ g = f := by
  classical
  rcases hf with ⟨Q, _, _, hQ, g₀, h₀, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hQ
  obtain ⟨m, pX, hpX⟩ := Module.Finite.exists_fin' Bᵐᵒᵖ X
  let S : Finset Q := Finset.univ.biUnion fun i : Fin m ↦ (s (g₀ (pX (Pi.single i 1)))).support
  have hsupp_sum : ∀ (u : Finset (Fin m)) (v : Fin m → Bᵐᵒᵖ),
      (∑ i ∈ u, s (g₀ (pX (v i • Pi.single i 1)))).support ⊆ S := fun u v ↦ by
    classical
    induction u using Finset.cons_induction with
    | empty => simp
    | cons i u hi ih =>
      rw [Finset.sum_cons]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ih)
      intro q hq
      rw [pX.map_smul, g₀.map_smul, s.map_smul] at hq
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rw [Finsupp.mem_support_iff] at hq ⊢
      intro h0
      exact hq (by simp [h0])
  have hsupp : ∀ x : X, (s (g₀ x)).support ⊆ S := fun x ↦ by
    obtain ⟨v, rfl⟩ := hpX x
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : Bᵐᵒᵖ) := by
      ext j
      simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum]
    exact hsupp_sum Finset.univ v
  let eFin : S ≃ Fin S.card := S.equivFin
  let g₁ : X →ₗ[Bᵐᵒᵖ] (Fin S.card → Bᵐᵒᵖ) :=
    { toFun := fun x k ↦ s (g₀ x) (eFin.symm k).1
      map_add' := fun x₁ x₂ ↦ by ext k; simp
      map_smul' := fun b x ↦ by ext k; simp }
  let h₁ : (Fin S.card → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] Y :=
    ∑ k : Fin S.card, (LinearMap.toSpanSingleton Bᵐᵒᵖ Y (h₀ (eFin.symm k).1)).comp
      (LinearMap.proj k)
  refine ⟨S.card, g₁, h₁, LinearMap.ext fun x ↦ ?_⟩
  have hsx := LinearMap.congr_fun hs (g₀ x)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply, LinearMap.id_apply] at hsx
  simp only [id_eq] at hsx
  have hsumS : ∑ q ∈ S, (s (g₀ x) q) • q = g₀ x := by
    calc
      ∑ q ∈ S, (s (g₀ x) q) • q
          = ∑ q ∈ (s (g₀ x)).support, (s (g₀ x) q) • q :=
            (Finset.sum_subset (hsupp x) fun q _ hq ↦ by
              rw [Finsupp.notMem_support_iff.mp hq, zero_smul]).symm
      _ = (s (g₀ x)).sum (fun q a ↦ a • q) := rfl
      _ = g₀ x := hsx
  calc
    h₁ (g₁ x) = ∑ k : Fin S.card, (s (g₀ x) (eFin.symm k).1) • h₀ (eFin.symm k).1 := by
      simp [h₁, g₁]
    _ = ∑ q : S, (s (g₀ x) q.1) • h₀ q.1 :=
      Equiv.sum_comp eFin.symm fun q : S ↦ (s (g₀ x) q.1) • h₀ q.1
    _ = ∑ q ∈ S, (s (g₀ x) q) • h₀ q := Finset.sum_coe_sort S fun q ↦ (s (g₀ x) q) • h₀ q
    _ = h₀ (∑ q ∈ S, (s (g₀ x) q) • q) := by simp [map_sum, map_smul]
    _ = (h₀ ∘ₗ g₀) x := by rw [hsumS, LinearMap.comp_apply]

/-- The **stable Hom space**
$\underline{\mathrm{Hom}}_B(X, Y) = \mathrm{Hom}_B(X, Y) / \mathrm{PHom}_B(X, Y)$ over a field
`F`. -/
def StableHom (F B X Y : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup X] [Module Bᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] : Type u :=
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  (X →ₗ[Bᵐᵒᵖ] Y) ⧸ projFactorSubmodule F B X Y

namespace StableHom

variable {F B X Y : Type u} [Field F] [Ring B] [Algebra F B]
  [AddCommGroup X] [Module Bᵐᵒᵖ X]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]

/-- Additive group structure on `StableHom F B X Y`. -/
instance instAddCommGroup : AddCommGroup (StableHom F B X Y) := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  exact inferInstanceAs (AddCommGroup ((X →ₗ[Bᵐᵒᵖ] Y) ⧸ projFactorSubmodule F B X Y))

/-- Vector space structure over `F` on `StableHom F B X Y`. -/
instance instModuleBase : Module F (StableHom F B X Y) := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  exact inferInstanceAs (Module F ((X →ₗ[Bᵐᵒᵖ] Y) ⧸ projFactorSubmodule F B X Y))

variable (F B X Y) in
/-- Canonical `F`-linear quotient projection
$\mathrm{Hom}_B(X, Y) \to \underline{\mathrm{Hom}}_B(X, Y)$. -/
def mkQ :
    have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
    (X →ₗ[Bᵐᵒᵖ] Y) →ₗ[F] StableHom F B X Y :=
  let _ : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  (projFactorSubmodule F B X Y).mkQ

@[simp]
theorem mkQ_eq_zero_iff (f : X →ₗ[Bᵐᵒᵖ] Y) :
    mkQ F B X Y f = 0 ↔ f ∈ projFactorSubmodule F B X Y := by
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  exact Submodule.Quotient.mk_eq_zero (projFactorSubmodule F B X Y)

/-- Bifunctoriality of `StableHom F B X Y` in `X` (contravariantly) and `Y` (covariantly). -/
def map {X' Y' : Type u}
    [AddCommGroup X'] [Module Bᵐᵒᵖ X']
    [AddCommGroup Y'] [Module F Y'] [Module Bᵐᵒᵖ Y'] [IsScalarTower F Bᵐᵒᵖ Y']
    (u : X' →ₗ[Bᵐᵒᵖ] X) (v : Y →ₗ[Bᵐᵒᵖ] Y') :
    StableHom F B X Y →ₗ[F] StableHom F B X' Y' :=
  let _ : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  let _ : SMulCommClass Bᵐᵒᵖ F Y' := SMulCommClass.symm F Bᵐᵒᵖ Y'
  Submodule.mapQ (projFactorSubmodule F B X Y) (projFactorSubmodule F B X' Y')
    { toFun := fun f ↦ v ∘ₗ f ∘ₗ u
      map_add' := fun f₁ f₂ ↦ by ext x'; simp
      map_smul' := fun c f ↦ by
        ext x'
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply]
        rw [← IsScalarTower.algebraMap_smul Bᵐᵒᵖ c (f (u x')), v.map_smul,
          IsScalarTower.algebraMap_smul] }
    (fun _ ⟨Q, _, _, _, g, h, hf⟩ ↦
      ⟨Q, inferInstance, inferInstance, inferInstance, g ∘ₗ u, v ∘ₗ h, by
        subst hf; ext x'; rfl⟩)

@[simp]
theorem map_mkQ {X' Y' : Type u}
    [AddCommGroup X'] [Module Bᵐᵒᵖ X']
    [AddCommGroup Y'] [Module F Y'] [Module Bᵐᵒᵖ Y'] [IsScalarTower F Bᵐᵒᵖ Y']
    (u : X' →ₗ[Bᵐᵒᵖ] X) (v : Y →ₗ[Bᵐᵒᵖ] Y') (f : X →ₗ[Bᵐᵒᵖ] Y) :
    map u v (mkQ F B X Y f) = mkQ F B X' Y' (v ∘ₗ f ∘ₗ u) :=
  (rfl)

end StableHom

/-- The `F`-subspace $\mathrm{IHom}_A(X, Y) \le \mathrm{Hom}_A(X, Y)$ of right `A`-linear maps
factoring through some injective right `A`-module. -/
def injFactorSubmodule (F A X Y : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Aᵐᵒᵖ Y] [IsScalarTower F Aᵐᵒᵖ Y] :
    have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
    Submodule F (X →ₗ[Aᵐᵒᵖ] Y) := by
  have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  refine
    { carrier := {f | ∃ (J : Type u) (_ : AddCommGroup J) (_ : Module Aᵐᵒᵖ J)
        (_ : Module.Injective Aᵐᵒᵖ J) (g : X →ₗ[Aᵐᵒᵖ] J) (h : J →ₗ[Aᵐᵒᵖ] Y), h ∘ₗ g = f}
      zero_mem' := ⟨PUnit.{u + 1}, inferInstance, inferInstance,
        Module.Baer.injective fun _ _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩, 0, 0, by simp⟩
      add_mem' := fun {f₁ f₂} ⟨J₁, _, _, hJ₁, g₁, h₁, hf₁⟩ ⟨J₂, _, _, hJ₂, g₂, h₂, hf₂⟩ ↦
        ⟨J₁ × J₂, inferInstance, inferInstance,
          Module.Baer.injective fun I f ↦ by
            obtain ⟨k₁, hk₁⟩ := (Module.Baer.of_injective hJ₁) I (LinearMap.fst Aᵐᵒᵖ J₁ J₂ ∘ₗ f)
            obtain ⟨k₂, hk₂⟩ := (Module.Baer.of_injective hJ₂) I (LinearMap.snd Aᵐᵒᵖ J₁ J₂ ∘ₗ f)
            exact ⟨k₁.prod k₂, fun r hr ↦ Prod.ext (hk₁ r hr) (hk₂ r hr)⟩,
          g₁.prod g₂, h₁.coprod h₂, by
            ext x
            simpa using
              congrArg₂ (· + ·) (LinearMap.congr_fun hf₁ x) (LinearMap.congr_fun hf₂ x)⟩
      smul_mem' := fun c {f} ⟨J, _, _, _, g, h, hf⟩ ↦
        ⟨J, inferInstance, inferInstance, inferInstance, g,
          { toFun := fun j ↦ c • h j
            map_add' := fun j₁ j₂ ↦ by rw [map_add, smul_add]
            map_smul' := fun a j ↦ by
              simp only [RingHom.id_apply, LinearMap.map_smul, smul_comm c a (h j)] },
          by
            ext x
            simpa using congrArg (c • ·) (LinearMap.congr_fun hf x)⟩ }

/-- Membership characterization for `injFactorSubmodule F A X Y`. -/
theorem mem_injFactorSubmodule_iff {F A X Y : Type u} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Aᵐᵒᵖ Y] [IsScalarTower F Aᵐᵒᵖ Y]
    (f : X →ₗ[Aᵐᵒᵖ] Y) :
    f ∈ injFactorSubmodule F A X Y ↔
      ∃ (J : Type u) (_ : AddCommGroup J) (_ : Module Aᵐᵒᵖ J) (_ : Module.Injective Aᵐᵒᵖ J)
        (g : X →ₗ[Aᵐᵒᵖ] J) (h : J →ₗ[Aᵐᵒᵖ] Y), h ∘ₗ g = f :=
  Iff.rfl

/-- Every morphism in `injFactorSubmodule F A X Y` factors through `injectiveHull F A X`, which is
finitely generated whenever `A` is finite-dimensional over `F` and `X` is finitely generated over
`Aᵐᵒᵖ`. -/
theorem factors_through_injectiveHull_of_mem_injFactorSubmodule {F A X Y : Type u}
    [Field F] [Ring A] [Algebra F A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Aᵐᵒᵖ Y] [IsScalarTower F Aᵐᵒᵖ Y]
    {f : X →ₗ[Aᵐᵒᵖ] Y} (hf : f ∈ injFactorSubmodule F A X Y) :
    ∃ h : injectiveHull F A X →ₗ[Aᵐᵒᵖ] Y, h ∘ₗ injectiveHullι F A X = f := by
  rcases hf with ⟨J, _, _, hJ, g, h, rfl⟩
  obtain ⟨k, hk⟩ := Module.Injective.extension_property Aᵐᵒᵖ J X (injectiveHull F A X)
    (injectiveHullι F A X) (isInjectiveEnvelope_injectiveHullι F A X).injective g
  exact ⟨h ∘ₗ k, by rw [LinearMap.comp_assoc, hk]⟩

/-- The **costable Hom space**
$\overline{\mathrm{Hom}}_A(X, Y) = \mathrm{Hom}_A(X, Y) / \mathrm{IHom}_A(X, Y)$ over a field
`F`. -/
def CostableHom (F A X Y : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module F Y] [Module Aᵐᵒᵖ Y] [IsScalarTower F Aᵐᵒᵖ Y] : Type u :=
  have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  (X →ₗ[Aᵐᵒᵖ] Y) ⧸ injFactorSubmodule F A X Y

namespace CostableHom

variable {F A X Y : Type u} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup X] [Module Aᵐᵒᵖ X]
  [AddCommGroup Y] [Module F Y] [Module Aᵐᵒᵖ Y] [IsScalarTower F Aᵐᵒᵖ Y]

/-- Additive group structure on `CostableHom F A X Y`. -/
instance instAddCommGroup : AddCommGroup (CostableHom F A X Y) := by
  have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  exact inferInstanceAs (AddCommGroup ((X →ₗ[Aᵐᵒᵖ] Y) ⧸ injFactorSubmodule F A X Y))

/-- Vector space structure over `F` on `CostableHom F A X Y`. -/
instance instModuleBase : Module F (CostableHom F A X Y) := by
  have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  exact inferInstanceAs (Module F ((X →ₗ[Aᵐᵒᵖ] Y) ⧸ injFactorSubmodule F A X Y))

variable (F A X Y) in
/-- Canonical `F`-linear quotient projection
$\mathrm{Hom}_A(X, Y) \to \overline{\mathrm{Hom}}_A(X, Y)$. -/
def mkQ :
    have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
    (X →ₗ[Aᵐᵒᵖ] Y) →ₗ[F] CostableHom F A X Y :=
  let _ : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  (injFactorSubmodule F A X Y).mkQ

@[simp]
theorem mkQ_eq_zero_iff (f : X →ₗ[Aᵐᵒᵖ] Y) :
    mkQ F A X Y f = 0 ↔ f ∈ injFactorSubmodule F A X Y := by
  have : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  exact Submodule.Quotient.mk_eq_zero (injFactorSubmodule F A X Y)

/-- Bifunctoriality of `CostableHom F A X Y` in `X` (contravariantly) and `Y` (covariantly). -/
def map {X' Y' : Type u}
    [AddCommGroup X'] [Module Aᵐᵒᵖ X']
    [AddCommGroup Y'] [Module F Y'] [Module Aᵐᵒᵖ Y'] [IsScalarTower F Aᵐᵒᵖ Y']
    (u : X' →ₗ[Aᵐᵒᵖ] X) (v : Y →ₗ[Aᵐᵒᵖ] Y') :
    CostableHom F A X Y →ₗ[F] CostableHom F A X' Y' :=
  let _ : SMulCommClass Aᵐᵒᵖ F Y := SMulCommClass.symm F Aᵐᵒᵖ Y
  let _ : SMulCommClass Aᵐᵒᵖ F Y' := SMulCommClass.symm F Aᵐᵒᵖ Y'
  Submodule.mapQ (injFactorSubmodule F A X Y) (injFactorSubmodule F A X' Y')
    { toFun := fun f ↦ v ∘ₗ f ∘ₗ u
      map_add' := fun f₁ f₂ ↦ by ext x'; simp
      map_smul' := fun c f ↦ by
        ext x'
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply]
        rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (f (u x')), v.map_smul,
          IsScalarTower.algebraMap_smul] }
    (fun _ ⟨J, _, _, _, g, h, hf⟩ ↦
      ⟨J, inferInstance, inferInstance, inferInstance, g ∘ₗ u, v ∘ₗ h, by
        subst hf; ext x'; rfl⟩)

@[simp]
theorem map_mkQ {X' Y' : Type u}
    [AddCommGroup X'] [Module Aᵐᵒᵖ X']
    [AddCommGroup Y'] [Module F Y'] [Module Aᵐᵒᵖ Y'] [IsScalarTower F Aᵐᵒᵖ Y']
    (u : X' →ₗ[Aᵐᵒᵖ] X) (v : Y →ₗ[Aᵐᵒᵖ] Y') (f : X →ₗ[Aᵐᵒᵖ] Y) :
    map u v (mkQ F A X Y f) = mkQ F A X' Y' (v ∘ₗ f ∘ₗ u) :=
  (rfl)

end CostableHom

end StableAndCostableHom

/-! ### Skew bimodule mapping properties (Section 2, Lemmas 2.1–2.2 and Remark 2.3) -/

section SkewBimoduleLemmas

/-- Finite-product commutation for `StandardDual` of a finite power of a left `A`-module. -/
noncomputable def piStandardDualEquiv (F A E : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup E] [Module F E] [Module A E] [IsScalarTower F A E] (d : ℕ) :
    StandardDual F (Fin d → E) ≃ₗ[Aᵐᵒᵖ] (Fin d → StandardDual F E) :=
  LinearEquiv.ofLinearMap
    { toFun := fun ψ i ↦ (StandardDual.equivDual F E).symm
        ((StandardDual.equivDual F (Fin d → E) ψ).comp (LinearMap.single F (fun _ : Fin d ↦ E) i))
      map_add' := fun ψ₁ ψ₂ ↦ funext fun i ↦ StandardDual.ext fun e ↦ by simp
      map_smul' := fun a ψ ↦ funext fun i ↦ StandardDual.ext fun e ↦ by
        simp [StandardDual.smul_op_apply, Pi.single_smul] }
    { toFun := fun v ↦ (StandardDual.equivDual F (Fin d → E)).symm
        (∑ i : Fin d, (StandardDual.equivDual F E (v i)).comp
          (LinearMap.proj i : (Fin d → E) →ₗ[F] E))
      map_add' := fun v₁ v₂ ↦ StandardDual.ext fun x ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a v ↦ StandardDual.ext fun x ↦ by
        simp [StandardDual.smul_op_apply] }
    (LinearMap.ext fun v ↦ funext fun j ↦ StandardDual.ext fun e ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.single_apply,
        LinearMap.proj_apply, LinearMap.id_apply]
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, map_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same])
    (LinearMap.ext fun ψ ↦ StandardDual.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.single_apply,
        LinearMap.proj_apply, LinearMap.id_apply]
      rw [← map_sum, Finset.univ_sum_single])

/-- Finite-product commutation in the left factor of `RightTensor`. -/
def piRightTensorEquiv (F A B E M : Type u) [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B]
    [AddCommGroup E] [Module F E] [Module Aᵐᵒᵖ E] [IsScalarTower F Aᵐᵒᵖ E]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] (d : ℕ) :
    RightTensor F A (Fin d → E) M ≃ₗ[Bᵐᵒᵖ] (Fin d → RightTensor F A E M) :=
  let fwd : RightTensor F A (Fin d → E) M →ₗ[Bᵐᵒᵖ] (Fin d → RightTensor F A E M) :=
    RightTensor.lift
      { toFun := fun v ↦
          { toFun := fun m i ↦ RightTensor.tmul F A (v i) m
            map_add' := fun m₁ m₂ ↦ by ext i; simp [RightTensor.tmul_add]
            map_smul' := fun b m ↦ by ext i; simp }
        map_add' := fun v₁ v₂ ↦ by ext m i; simp [RightTensor.add_tmul]
        map_smul' := fun c v ↦ by ext m i; simp }
      (fun a v m ↦ by ext i; exact RightTensor.balance a (v i) m)
  let bwd : (Fin d → RightTensor F A E M) →ₗ[Bᵐᵒᵖ] RightTensor F A (Fin d → E) M :=
    ∑ i : Fin d, (RightTensor.map (LinearMap.single Aᵐᵒᵖ (fun _ : Fin d ↦ E) i)
      (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl)).comp (LinearMap.proj i)
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun w ↦ funext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hterm : ∀ i : Fin d,
          fwd (RightTensor.map (LinearMap.single Aᵐᵒᵖ (fun _ : Fin d ↦ E) i)
            (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl) (w i)) =
            Pi.single i (w i) := fun i ↦ by
        let lhs : RightTensor F A E M →ₗ[Bᵐᵒᵖ] (Fin d → RightTensor F A E M) :=
          fwd.comp (RightTensor.map (LinearMap.single Aᵐᵒᵖ (fun _ : Fin d ↦ E) i)
            (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl))
        let rhs : RightTensor F A E M →ₗ[Bᵐᵒᵖ] (Fin d → RightTensor F A E M) :=
          LinearMap.single Bᵐᵒᵖ (fun _ : Fin d ↦ RightTensor F A E M) i
        have hEq : lhs = rhs := RightTensor.hom_ext fun e m ↦ by
          ext k
          by_cases hik : i = k
          · subst hik; simp [lhs, rhs, fwd]
          · simp [lhs, rhs, fwd, Pi.single_eq_of_ne (Ne.symm hik)]
        exact DFunLike.congr_fun hEq (w i)
      have hbwd : fwd (bwd w) = ∑ i : Fin d, Pi.single i (w i) := by
        simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
          hterm]
      rw [hbwd]
      exact congrFun (Finset.univ_sum_single w) j)
    (RightTensor.hom_ext fun v m ↦ by
      simp only [fwd, bwd, LinearMap.comp_apply, RightTensor.lift_tmul, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.sum_apply, LinearMap.proj_apply, RightTensor.map_tmul,
        LinearMap.single_apply, LinearMap.id_apply]
      have hv : ∑ i : Fin d, Pi.single i (v i) = v := Finset.univ_sum_single v
      have hadd : ∀ s : Finset (Fin d),
          ∑ i ∈ s, RightTensor.tmul F A ((Pi.single i (v i) : Fin d → E)) m =
            RightTensor.tmul F A (∑ i ∈ s, Pi.single i (v i)) m := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, RightTensor.add_tmul, ih]
      rw [hadd, hv])

/-- **Skew Tensor Preservation of Injectives**: over finite-dimensional `F`-algebras `A` and `B`,
if `M` is a skew `(A, B)`-bimodule and `J` is a finitely generated injective right `A`-module, then
$J \otimes_A M$ (`RightTensor F A J M`) is a projective right `B`-module. -/
theorem projective_rightTensor_of_injective {F A B J M : Type u}
    [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B]
    [AddCommGroup J] [Module F J] [Module Aᵐᵒᵖ J] [IsScalarTower F Aᵐᵒᵖ J]
    [Module.Finite Aᵐᵒᵖ J] [Module.Injective Aᵐᵒᵖ J]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (hM : IsSkewBimodule F A B M) :
    Module.Projective Bᵐᵒᵖ (RightTensor F A J M) := by
  have hAop : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have hJfd : FiniteDimensional F J := Module.Finite.trans Aᵐᵒᵖ J
  have hJdualProj : Module.Projective A (StandardDual F J) :=
    (StandardDual.equivDual F J).moduleProjective_of_dual_injective StandardDual.smul_left_apply
  have hJdualFin : Module.Finite A (StandardDual F J) :=
    Module.Finite.of_restrictScalars_finite F A (StandardDual F J)
  obtain ⟨d, f, g, -, -, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective A (StandardDual F J)
  let eJ := StandardDual.bidualEquivRight F A J
  let ePi := piStandardDualEquiv F A A d
  let ιJ : J →ₗ[Aᵐᵒᵖ] (Fin d → StandardDual F A) :=
    ePi.toLinearMap ∘ₗ StandardDual.mapLeft f ∘ₗ eJ.toLinearMap
  let ρJ : (Fin d → StandardDual F A) →ₗ[Aᵐᵒᵖ] J :=
    eJ.symm.toLinearMap ∘ₗ StandardDual.mapLeft g ∘ₗ ePi.symm.toLinearMap
  have hsplitJ : ρJ ∘ₗ ιJ = LinearMap.id := by
    ext j
    apply eJ.injective
    have hgf : StandardDual.mapLeft (F := F) g ∘ₗ StandardDual.mapLeft (F := F) f =
        LinearMap.id := by
      change MatlisDual.map (R := F) (E := F) g ∘ₗ MatlisDual.map (R := F) (E := F) f =
        LinearMap.id
      rw [← MatlisDual.map_comp, hfg, MatlisDual.map_id]
    calc
      eJ (ρJ (ιJ j))
          = (StandardDual.mapLeft g ∘ₗ StandardDual.mapLeft f) (eJ j) := by
            simp [ιJ, ρJ]
      _ = eJ j := by rw [hgf, LinearMap.id_apply]
  let eTensorPi := piRightTensorEquiv F A B (StandardDual F A) M d
  let ιT : RightTensor F A J M →ₗ[Bᵐᵒᵖ] (Fin d → RightTensor F A (StandardDual F A) M) :=
    eTensorPi.toLinearMap ∘ₗ
      RightTensor.map ιJ (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl)
  let ρT : (Fin d → RightTensor F A (StandardDual F A) M) →ₗ[Bᵐᵒᵖ] RightTensor F A J M :=
    RightTensor.map ρJ (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl) ∘ₗ
      eTensorPi.symm.toLinearMap
  have hsplitT : ρT ∘ₗ ιT = LinearMap.id := RightTensor.hom_ext fun j m ↦ by
    simp only [ιT, ρT, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      RightTensor.map_tmul, LinearMap.id_apply]
    rw [← LinearMap.comp_apply ρJ ιJ j, hsplitJ, LinearMap.id_apply]
  have _ : Module.Projective Bᵐᵒᵖ (RightTensor F A (StandardDual F A) M) := hM.2
  have _ : Module.Projective Bᵐᵒᵖ (Fin d → RightTensor F A (StandardDual F A) M) :=
    .of_equiv' DFinsupp.linearEquivFunOnFintype
  exact Module.Projective.of_split ιT ρT hsplitT

/-- Ground-field lift of a `B`-balanced bilinear map on `LeftTensor F B M N`. -/
def leftTensorLiftBase {F B M N P : Type u} [CommRing F] [Semiring B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module B N]
    [AddCommGroup P] [Module F P]
    (f : M →ₗ[F] N →ₗ[F] P) (hf : ∀ (b : B) (m : M) (n : N), f (op b • m) n = f m (b • n)) :
    LeftTensor F B M N →ₗ[F] P :=
  BalancedTensorProduct.lift f hf

@[simp]
theorem leftTensorLiftBase_tmul {F B M N P : Type u} [CommRing F] [Semiring B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module B N]
    [AddCommGroup P] [Module F P]
    (f : M →ₗ[F] N →ₗ[F] P) (hf : ∀ (b : B) (m : M) (n : N), f (op b • m) n = f m (b • n))
    (m : M) (n : N) :
    leftTensorLiftBase f hf (LeftTensor.tmul F B m n) = f m n :=
  BalancedTensorProduct.lift_tmul f hf m n

/-- Extensionality on pure tensors for elements of `StandardDual F (LeftTensor F B M N)`. -/
theorem standardDualLeftTensor_ext {F B M N : Type u} [CommRing F] [Semiring B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module B N]
    {ψ₁ ψ₂ : StandardDual F (LeftTensor F B M N)}
    (h : ∀ (m : M) (n : N),
      StandardDual.equivDual F (LeftTensor F B M N) ψ₁ (LeftTensor.tmul F B m n) =
        StandardDual.equivDual F (LeftTensor F B M N) ψ₂ (LeftTensor.tmul F B m n)) :
    ψ₁ = ψ₂ :=
  (StandardDual.equivDual F (LeftTensor F B M N)).injective (BalancedTensorProduct.hom_ext h)

/-- Evaluation of `ψ : StandardDual F (LeftTensor F B M N)` at a fixed first factor `m : M` as an
element of `StandardDual F N`. -/
def evalStandardDualLeftTensor {F B M N : Type u} [CommRing F] [Semiring B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module B N]
    (ψ : StandardDual F (LeftTensor F B M N)) (m : M) : StandardDual F N :=
  (StandardDual.equivDual F N).symm
    { toFun := fun n ↦
        StandardDual.equivDual F (LeftTensor F B M N) ψ (LeftTensor.tmul F B m n)
      map_add' := fun n₁ n₂ ↦ by
        have hadd : LeftTensor.tmul F B m (n₁ + n₂) =
            LeftTensor.tmul F B m n₁ + LeftTensor.tmul F B m n₂ :=
          BalancedTensorProduct.tmul_add F B m n₁ n₂
        rw [hadd, map_add]
      map_smul' := fun c n ↦ by
        have hsmul : LeftTensor.tmul F B m (c • n) = c • LeftTensor.tmul F B m n :=
          BalancedTensorProduct.tmul_smul F B c m n
        simp only [RingHom.id_apply, hsmul, map_smul] }

@[simp]
theorem evalStandardDualLeftTensor_apply {F B M N : Type u} [CommRing F] [Semiring B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module B N]
    (ψ : StandardDual F (LeftTensor F B M N)) (m : M) (n : N) :
    StandardDual.equivDual F N (evalStandardDualLeftTensor ψ m) n =
      StandardDual.equivDual F (LeftTensor F B M N) ψ (LeftTensor.tmul F B m n) := by
  simp [evalStandardDualLeftTensor]

/-- Right `A`-linear isomorphism
$\mathrm{Hom}_B(M, B) \simeq_A (M \otimes_B B^*)^*$ over a finite-dimensional `F`-algebra `B`. -/
noncomputable def rightHomSelfEquivDualLeftTensor (F A B M : Type u)
    [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    RightHom F B M B ≃ₗ[Aᵐᵒᵖ] StandardDual F (LeftTensor F B M (StandardDual F B)) := by
  let evB := StandardDual.bidualEquivRight F B B
  let toFun (f : RightHom F B M B) : StandardDual F (LeftTensor F B M (StandardDual F B)) :=
    (StandardDual.equivDual F (LeftTensor F B M (StandardDual F B))).symm
      (leftTensorLiftBase
        { toFun := fun m ↦
            { toFun := fun β ↦
                StandardDual.equivDual F B β (RightHom.equivLinearMap F B M B f m)
              map_add' := fun β₁ β₂ ↦ by simp
              map_smul' := fun c β ↦ by simp }
          map_add' := fun m₁ m₂ ↦ by ext β; simp
          map_smul' := fun c m ↦ by
            ext β
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              smul_eq_mul]
            rw [← IsScalarTower.algebraMap_smul Bᵐᵒᵖ c m,
              (RightHom.equivLinearMap F B M B f).map_smul,
              IsScalarTower.algebraMap_smul, map_smul, smul_eq_mul] }
        (fun b m β ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smul,
            StandardDual.smul_left_apply]))
  let invFun (ψ : StandardDual F (LeftTensor F B M (StandardDual F B))) : RightHom F B M B :=
    (RightHom.equivLinearMap F B M B).symm
      { toFun := fun m ↦ evB.symm (evalStandardDualLeftTensor ψ m)
        map_add' := fun m₁ m₂ ↦ by
          apply evB.injective
          ext β
          simp only [map_add, LinearEquiv.apply_symm_apply, LinearMap.add_apply,
            evalStandardDualLeftTensor_apply]
          have htmul : LeftTensor.tmul F B (m₁ + m₂) β =
              LeftTensor.tmul F B m₁ β + LeftTensor.tmul F B m₂ β :=
            BalancedTensorProduct.add_tmul F B m₁ m₂ β
          rw [htmul, map_add]
        map_smul' := fun b m ↦ by
          apply evB.injective
          ext β
          simp only [RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply,
            StandardDual.smul_op_apply, evalStandardDualLeftTensor_apply]
          rw [← op_unop b, LeftTensor.balance, op_unop] }
  refine LinearEquiv.ofLinearMap
    { toFun := toFun
      map_add' := fun f₁ f₂ ↦ standardDualLeftTensor_ext fun m β ↦ by
        simp [toFun]
      map_smul' := fun a f ↦ standardDualLeftTensor_ext fun m β ↦ by
        simp [toFun, StandardDual.smul_op_apply, LeftTensor.smul_tmul] }
    { toFun := invFun
      map_add' := fun ψ₁ ψ₂ ↦ RightHom.ext fun m ↦ by
        apply evB.injective
        ext β
        simp [invFun]
      map_smul' := fun a ψ ↦ RightHom.ext fun m ↦ by
        apply evB.injective
        ext β
        simp [invFun, StandardDual.smul_op_apply, LeftTensor.smul_tmul] }
    (LinearMap.ext fun ψ ↦ standardDualLeftTensor_ext fun m β ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        toFun, invFun, leftTensorLiftBase_tmul, LinearEquiv.apply_symm_apply]
      rw [← StandardDual.bidualEquivRight_apply F B B]
      change StandardDual.equivDual F (StandardDual F B)
          (evB (evB.symm (evalStandardDualLeftTensor ψ m))) β = _
      rw [LinearEquiv.apply_symm_apply, evalStandardDualLeftTensor_apply])
    (LinearMap.ext fun f ↦ RightHom.ext fun m ↦ by
      apply evB.injective
      ext β
      simp [toFun, invFun, evB])

/-- **Skew Hom Preservation of Projectives**: if `B` is finite-dimensional over `F`, `M` is a skew
`(A, B)`-bimodule, and `Q` is a finitely generated projective right `B`-module, then
$\mathrm{Hom}_B(M, Q)$ (`RightHom F B M Q`) is an injective right `A`-module. -/
theorem injective_rightHom_of_projective {F A B M Q : Type u}
    [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup Q] [Module F Q] [Module Bᵐᵒᵖ Q] [IsScalarTower F Bᵐᵒᵖ Q]
    [Module.Finite Bᵐᵒᵖ Q] [Module.Projective Bᵐᵒᵖ Q]
    (hM : IsSkewBimodule F A B M) :
    Module.Injective Aᵐᵒᵖ (RightHom F B M Q) := by
  have _ : Module.Projective A (LeftTensor F B M (StandardDual F B)) := hM.1
  have hBInj : Module.Injective Aᵐᵒᵖ (RightHom F B M B) :=
    ((Module.Baer.of_injective
      (inferInstance :
        Module.Injective Aᵐᵒᵖ (StandardDual F (LeftTensor F B M (StandardDual F B))))).of_equiv
      (rightHomSelfEquivDualLeftTensor F A B M).symm).injective
  let eOp : Bᵐᵒᵖ ≃ₗ[Bᵐᵒᵖ] B :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b x ↦ by simp [MulOpposite.smul_eq_mul_unop] }
  obtain ⟨d, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective Bᵐᵒᵖ Q
  let ιH : RightHom F B M Q →ₗ[Aᵐᵒᵖ] (Fin d → RightHom F B M B) :=
    { toFun := fun f i ↦ RightHom.mapRight A (eOp.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ s) f
      map_add' := fun f₁ f₂ ↦ by ext i m; simp
      map_smul' := fun a f ↦ by ext i m; simp }
  let ρH : (Fin d → RightHom F B M B) →ₗ[Aᵐᵒᵖ] RightHom F B M Q :=
    ∑ i : Fin d, (RightHom.mapRight A
      (p ∘ₗ LinearMap.single Bᵐᵒᵖ (fun _ : Fin d ↦ Bᵐᵒᵖ) i ∘ₗ eOp.symm.toLinearMap)).comp
      (LinearMap.proj i)
  have hsplit : Function.LeftInverse ρH ιH := fun f ↦ RightHom.ext fun m ↦ by
    simp only [ιH, ρH, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      RightHom.mapRight_apply, map_sum]
    have hsum : ∑ i : Fin d,
        p (LinearMap.single Bᵐᵒᵖ (fun _ : Fin d ↦ Bᵐᵒᵖ) i
          (eOp.symm (eOp (s (RightHom.equivLinearMap F B M Q f m) i)))) =
        RightHom.equivLinearMap F B M Q f m := by
      simp only [LinearEquiv.symm_apply_apply, LinearMap.single_apply]
      rw [← map_sum, Finset.univ_sum_single]
      exact LinearMap.congr_fun hps (RightHom.equivLinearMap F B M Q f m)
    exact hsum
  have hPiInj : Module.Injective Aᵐᵒᵖ (Fin d → RightHom F B M B) := Module.Injective.pi Aᵐᵒᵖ _
  exact ((Module.Baer.of_injective hPiInj).of_leftInverse ιH ρH hsplit).injective

/-- **Converse Characterization of Skew Bimodules**: over finite-dimensional `F`-algebras `A` and
`B`, an `(A, B)`-bimodule `M` is skew if and only if $J \mapsto J \otimes_A M$ sends finitely
generated injective right `A`-modules to projective right `B`-modules and
$Q \mapsto \mathrm{Hom}_B(M, Q)$ sends finitely generated projective right `B`-modules to
injective right `A`-modules (provided $M \otimes_B B^*$ is finitely generated over `A`, as holds
for every finitely generated `(A, B)`-bimodule `M`). -/
theorem isSkewBimodule_iff_projective_and_injective {F A B M : Type u}
    [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [FiniteDimensional F M] :
    IsSkewBimodule F A B M ↔
      (∀ (J : Type u) [AddCommGroup J] [Module F J] [Module Aᵐᵒᵖ J]
        [IsScalarTower F Aᵐᵒᵖ J] [Module.Finite Aᵐᵒᵖ J] [Module.Injective Aᵐᵒᵖ J],
        Module.Projective Bᵐᵒᵖ (RightTensor F A J M)) ∧
      (∀ (Q : Type u) [AddCommGroup Q] [Module F Q] [Module Bᵐᵒᵖ Q]
        [IsScalarTower F Bᵐᵒᵖ Q] [Module.Finite Bᵐᵒᵖ Q] [Module.Projective Bᵐᵒᵖ Q],
        Module.Injective Aᵐᵒᵖ (RightHom F B M Q)) := by
  refine ⟨fun hM ↦ ⟨fun J _ _ _ _ _ _ ↦ projective_rightTensor_of_injective hM,
    fun Q _ _ _ _ _ _ ↦ injective_rightHom_of_projective hM⟩, fun ⟨hT, hH⟩ ↦ ⟨?_, ?_⟩⟩
  · have hBop : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
    have hBB : Module.Finite Bᵐᵒᵖ B := Module.Finite.of_restrictScalars_finite F Bᵐᵒᵖ B
    let eOp : Bᵐᵒᵖ ≃ₗ[Bᵐᵒᵖ] B :=
      { toFun := MulOpposite.unop
        invFun := MulOpposite.op
        left_inv := MulOpposite.op_unop
        right_inv := MulOpposite.unop_op
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun b x ↦ by simp [MulOpposite.smul_eq_mul_unop] }
    have hBproj : Module.Projective Bᵐᵒᵖ B := Module.Projective.of_equiv eOp
    have hHB : Module.Injective Aᵐᵒᵖ (RightHom F B M B) := hH B
    have hDualInj : Module.Injective Aᵐᵒᵖ (StandardDual F (LeftTensor F B M (StandardDual F B))) :=
      ((Module.Baer.of_injective hHB).of_equiv
        (rightHomSelfEquivDualLeftTensor F A B M)).injective
    let L := LeftTensor F B M (StandardDual F B)
    have hLfd : FiniteDimensional F L :=
      Module.Finite.of_surjective (BalancedTensorProduct.mkQ F B (M := M) (N := StandardDual F B))
        (BalancedTensorProduct.mkQ_surjective F B)
    have hLdualProj : Module.Projective A (StandardDual F (StandardDual F L)) :=
      (StandardDual.equivDual F (StandardDual F L)).moduleProjective_of_dual_injective
        StandardDual.smul_left_apply
    exact Module.Projective.of_equiv (StandardDual.bidualEquivLeft F A L).symm
  · have hAstarFin : Module.Finite Aᵐᵒᵖ (StandardDual F A) :=
      Module.Finite.of_restrictScalars_finite F Aᵐᵒᵖ (StandardDual F A)
    exact hT (StandardDual F A)

end SkewBimoduleLemmas

/-! ### Projective-free and injective-free core summands (Section 2, Lemmas 2.4–2.5) -/

section CoreSummandsAndStableLemmas

/-- A module `M` over a ring `R` is **injective-free** (`IsInjectiveFree R M`) if every
complemented injective submodule `C` of `M` is trivial (`C = ⊥`). -/
def IsInjectiveFree (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ C : Submodule R M, (∃ D : Submodule R M, IsCompl C D) → Module.Injective R C → C = ⊥

/-- Isomorphism invariance of `IsInjectiveFree`. -/
theorem IsInjectiveFree.of_equiv {R M N : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : IsInjectiveFree R M) (e : M ≃ₗ[R] N) :
    IsInjectiveFree R N := by
  intro C ⟨D, hCD⟩ hCinj
  have hCD' := (Submodule.orderIsoMapComap e.symm).isCompl hCD
  let eqC := C.equivMapOfInjective (e.symm : N →ₗ[R] M) e.symm.injective
  have hMapInj : Module.Injective R ↥(C.map (e.symm : N →ₗ[R] M)) :=
    ((Module.Baer.of_injective hCinj).of_equiv eqC).injective
  have hbot := hM _ ⟨_, hCD'⟩ hMapInj
  exact (Submodule.orderIsoMapComap e.symm).injective
    (by simpa only [Submodule.orderIsoMapComap_apply, map_bot] using hbot)

/-- Any injective split retract of an injective-free module over a ring is a subsingleton. -/
theorem IsInjectiveFree.subsingleton_of_split {R M J : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup J] [Module R J] [Module.Injective R J]
    (hM : IsInjectiveFree R M) {i : J →ₗ[R] M} {r : M →ₗ[R] J}
    (hri : r ∘ₗ i = LinearMap.id) : Subsingleton J := by
  have hinj : Function.Injective i :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hri x)
  have hcompl : IsCompl (LinearMap.range i) (LinearMap.ker (i.rangeRestrict ∘ₗ r)) :=
    LinearMap.isCompl_of_proj fun ⟨_, x, rfl⟩ ↦ Subtype.ext (congrArg i (DFunLike.congr_fun hri x))
  have hRangeInj : Module.Injective R ↥(LinearMap.range i) :=
    ((Module.Baer.of_injective ‹Module.Injective R J›).of_equiv
      (LinearEquiv.ofInjective i hinj)).injective
  have hbot : LinearMap.range i = ⊥ := hM _ ⟨_, hcompl⟩ hRangeInj
  refine ⟨fun x y ↦ hinj ?_⟩
  exact ((Submodule.mem_bot R).mp (hbot ▸ ⟨x, rfl⟩)).trans
    ((Submodule.mem_bot R).mp (hbot ▸ ⟨y, rfl⟩)).symm

private lemma isCompl_map_subtype_sup_aux {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    {U V : Submodule R M} (hUV : IsCompl U V) {C D : Submodule R U} (hCD : IsCompl C D) :
    IsCompl (C.map U.subtype) (D.map U.subtype ⊔ V) := by
  have hCD_sup : C.map U.subtype ⊔ D.map U.subtype = U := by
    rw [← Submodule.map_sup, hCD.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hCD_disj : Disjoint (C.map U.subtype) (D.map U.subtype) := by
    rw [disjoint_iff, ← Submodule.map_inf U.subtype U.injective_subtype, hCD.disjoint.eq_bot,
      Submodule.map_bot]
  refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxC, hxDV⟩ ↦ ?_),
    codisjoint_iff.mpr (by rw [← sup_assoc, hCD_sup, hUV.sup_eq_top])⟩
  rcases Submodule.mem_sup.mp hxDV with ⟨d, hd, v, hv, hdv⟩
  have hv0 : v ∈ U ⊓ V := ⟨eq_sub_of_add_eq' hdv ▸
    U.sub_mem (Submodule.map_subtype_le U C hxC) (Submodule.map_subtype_le U D hd), hv⟩
  rw [hUV.disjoint.eq_bot, Submodule.mem_bot] at hv0
  subst hv0; rw [add_zero] at hdv
  have hx0 : x ∈ C.map U.subtype ⊓ D.map U.subtype := ⟨hxC, hdv ▸ hd⟩
  rwa [hCD_disj.eq_bot] at hx0

/-- **Internal Injective-Free / Injective Decomposition**: every Artinian `R`-module `M` admits
complementary submodules `U₀` and `J` (`IsCompl U₀ J`) such that `U₀` is injective-free and `J`
is injective. -/
theorem exists_isCompl_isInjectiveFree_injective {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] :
    ∃ U₀ J : Submodule R M, IsCompl U₀ J ∧ IsInjectiveFree R U₀ ∧ Module.Injective R J := by
  let S : Set (Submodule R M) :=
    {U₀ : Submodule R M | ∃ J : Submodule R M, IsCompl U₀ J ∧ Module.Injective R J}
  have hbotInj : Module.Injective R ↥(⊥ : Submodule R M) :=
    Module.Baer.injective fun _ _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨U₀, ⟨J, hcompl, hinj⟩, hmin⟩ := IsArtinian.set_has_minimal S ⟨⊤, ⟨⊥, isCompl_top_bot,
    hbotInj⟩⟩
  refine ⟨U₀, J, hcompl, fun C ⟨D, hCD⟩ hC_inj ↦ ?_, hinj⟩
  by_contra hC_ne
  let D' : Submodule R M := D.map U₀.subtype
  let C' : Submodule R M := C.map U₀.subtype
  have hC'inj : Module.Injective R C' :=
    ((Module.Baer.of_injective hC_inj).of_equiv
      (C.equivMapOfInjective U₀.subtype U₀.injective_subtype)).injective
  have hCJ_disj : Disjoint C' J := hcompl.disjoint.mono_left (Submodule.map_subtype_le U₀ C)
  let cop : (C' × J) →ₗ[R] ↥(C' ⊔ J) :=
    (C'.subtype.coprod J.subtype).codRestrict (C' ⊔ J) fun p ↦ Submodule.add_mem_sup p.1.2 p.2.2
  have hcop_bij : Function.Bijective cop := by
    refine ⟨fun ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hval : (c₁ : M) + j₁ = c₂ + j₂ := congrArg Subtype.val h
      have hc0 : (c₁ : M) - c₂ ∈ C' ⊓ J := ⟨C'.sub_mem c₁.2 c₂.2,
        sub_eq_sub_iff_add_eq_add.mpr (hval.trans (add_comm _ _)) ▸ J.sub_mem j₂.2 j₁.2⟩
      rw [hCJ_disj.eq_bot, Submodule.mem_bot] at hc0
      have hc_val : (c₁ : M) = c₂ := sub_eq_zero.mp hc0
      exact Prod.ext (Subtype.ext hc_val) (Subtype.ext (add_left_cancel (hc_val ▸ hval)))
    · rcases Submodule.mem_sup.mp hz with ⟨c, hc, j, hj, rfl⟩
      exact ⟨(⟨c, hc⟩, ⟨j, hj⟩), rfl⟩
  have hProdInj : Module.Injective R (C' × J) := by
    refine Module.Baer.injective fun I f ↦ ?_
    obtain ⟨k₁, hk₁⟩ := (Module.Baer.of_injective hC'inj) I (LinearMap.fst R C' J ∘ₗ f)
    obtain ⟨k₂, hk₂⟩ := (Module.Baer.of_injective hinj) I (LinearMap.snd R C' J ∘ₗ f)
    exact ⟨k₁.prod k₂, fun r hr ↦ Prod.ext (hk₁ r hr) (hk₂ r hr)⟩
  have hDC_disj : Disjoint D' C' := by
    rw [disjoint_iff, ← Submodule.map_inf U₀.subtype U₀.injective_subtype,
      hCD.symm.disjoint.eq_bot, Submodule.map_bot]
  have hD'_lt : D' < U₀ := by
    refine lt_of_le_of_ne (Submodule.map_subtype_le U₀ D) fun hEq ↦ hC_ne ?_
    refine (Submodule.eq_bot_iff _).mpr fun c hc ↦ ?_
    have hc0 : (c : M) ∈ D' ⊓ C' := ⟨hEq.symm ▸ c.2, Submodule.mem_map_of_mem hc⟩
    rw [hDC_disj.eq_bot, Submodule.mem_bot] at hc0
    exact Subtype.ext hc0
  exact hmin D' ⟨C' ⊔ J, isCompl_map_subtype_sup_aux hcompl hCD.symm,
    ((Module.Baer.of_injective hProdInj).of_equiv
      (LinearEquiv.ofBijective cop hcop_bij)).injective⟩ hD'_lt

/-- For an Artinian and Noetherian injective-free module `U₀`, the Krull–Schmidt multiplicity of
every injective module `J` in `U₀` vanishes. -/
theorem indecomposableMultiplicity_eq_zero_of_isInjectiveFree {R U₀ J : Type u} [Ring R]
    [AddCommGroup U₀] [Module R U₀] [IsNoetherian R U₀] [IsArtinian R U₀]
    [AddCommGroup J] [Module R J] [Module.Injective R J] (hU₀ : IsInjectiveFree R U₀) :
    indecomposableMultiplicity R U₀ J = 0 := by
  obtain ⟨s, hs, hsi, hsup⟩ :=
    exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R U₀)
  rw [← decompositionMultiplicity_eq_indecomposableMultiplicity_of_supIndep hs hsi hsup,
    decompositionMultiplicity_def]
  have : IsEmpty {Q : Submodule R U₀ // Q ∈ s ∧ Nonempty (↥Q ≃ₗ[R] J)} := ⟨fun ⟨Q, hQs, ⟨eQJ⟩⟩ ↦
    (Submodule.nontrivial_iff_ne_bot.mp (hs Q hQs).nontrivial)
      (hU₀ Q ⟨(s.erase Q).sup id, hsi.isCompl_sup_erase hsup hQs⟩
        (((Module.Baer.of_injective ‹Module.Injective R J›).of_equiv eQJ.symm).injective))⟩
  exact Nat.card_of_isEmpty

/-- If `X ≃ₗ[R] U₀ × J₀` with `U₀` injective-free and `X, U₀, J₀` of finite length, then for every
injective `R`-module `J`, `indecomposableMultiplicity R X J = indecomposableMultiplicity R J₀ J`. -/
theorem indecomposableMultiplicity_eq_of_isInjectiveFree_prod {R X U₀ J₀ J : Type u} [Ring R]
    [AddCommGroup X] [Module R X] [IsNoetherian R X] [IsArtinian R X]
    [AddCommGroup U₀] [Module R U₀] [IsNoetherian R U₀] [IsArtinian R U₀]
    [AddCommGroup J₀] [Module R J₀] [IsNoetherian R J₀] [IsArtinian R J₀]
    [AddCommGroup J] [Module R J] [Module.Injective R J]
    (hU₀ : IsInjectiveFree R U₀) (e : X ≃ₗ[R] (U₀ × J₀)) :
    indecomposableMultiplicity R X J = indecomposableMultiplicity R J₀ J := by
  rw [indecomposableMultiplicity_eq_of_linearEquiv (N := J) e,
    indecomposableMultiplicity_prod,
    indecomposableMultiplicity_eq_zero_of_isInjectiveFree hU₀, zero_add]

section ChosenProjFreeAndInjFree

/-- Every finitely generated right `B`-module over a finite-dimensional `F`-algebra `B` is
Artinian over `Bᵐᵒᵖ`. -/
theorem isArtinian_right_of_finite (F B Y : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] : IsArtinian Bᵐᵒᵖ Y := by
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F Y := Module.Finite.trans Bᵐᵒᵖ Y
  exact isArtinian_of_tower F inferInstance

/-- Every finitely generated right `B`-module over a finite-dimensional `F`-algebra `B` is
Noetherian over `Bᵐᵒᵖ`. -/
theorem isNoetherian_right_of_finite (F B Y : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] : IsNoetherian Bᵐᵒᵖ Y := by
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F Y := Module.Finite.trans Bᵐᵒᵖ Y
  exact isNoetherian_of_tower F inferInstance

/-- Canonical **projective-free summand** $\mathrm{pf}(Y)$ of a finitely generated right `B`-module
`Y` over a finite-dimensional `F`-algebra `B`. -/
noncomputable def projFree (F B Y : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] : Type u :=
  have := isArtinian_right_of_finite F B Y
  ↥(Module.exists_isCompl_isProjectiveFree_projective (R := Bᵐᵒᵖ) (M := Y)).choose

/-- Canonical **projective summand** of a finitely generated right `B`-module `Y` complementary to
`projFree F B Y`. -/
noncomputable def projPart (F B Y : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] : Type u :=
  have := isArtinian_right_of_finite F B Y
  ↥(Module.exists_isCompl_isProjectiveFree_projective (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose

namespace projFree

variable {F B Y : Type u} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]

/-- Additive group structure on `projFree F B Y`. -/
noncomputable instance instAddCommGroup : AddCommGroup (projFree F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (AddCommGroup
    ↥(Module.exists_isCompl_isProjectiveFree_projective (R := Bᵐᵒᵖ) (M := Y)).choose)

/-- Right `B`-module structure on `projFree F B Y`. -/
noncomputable instance instModuleRight : Module Bᵐᵒᵖ (projFree F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (Module Bᵐᵒᵖ
    ↥(Module.exists_isCompl_isProjectiveFree_projective (R := Bᵐᵒᵖ) (M := Y)).choose)

/-- Ground-field module structure on `projFree F B Y`. -/
noncomputable instance instModuleBase : Module F (projFree F B Y) :=
  Module.compHom (projFree F B Y) (algebraMap F Bᵐᵒᵖ)

/-- Scalar tower compatibility on `projFree F B Y`. -/
instance instIsScalarTower : IsScalarTower F Bᵐᵒᵖ (projFree F B Y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end projFree

namespace projPart

variable {F B Y : Type u} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]

/-- Additive group structure on `projPart F B Y`. -/
noncomputable instance instAddCommGroup : AddCommGroup (projPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (AddCommGroup
    ↥(Module.exists_isCompl_isProjectiveFree_projective (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose)

/-- Right `B`-module structure on `projPart F B Y`. -/
noncomputable instance instModuleRight : Module Bᵐᵒᵖ (projPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (Module Bᵐᵒᵖ
    ↥(Module.exists_isCompl_isProjectiveFree_projective (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose)

/-- Ground-field module structure on `projPart F B Y`. -/
noncomputable instance instModuleBase : Module F (projPart F B Y) :=
  Module.compHom (projPart F B Y) (algebraMap F Bᵐᵒᵖ)

/-- Scalar tower compatibility on `projPart F B Y`. -/
instance instIsScalarTower : IsScalarTower F Bᵐᵒᵖ (projPart F B Y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end projPart

section ProjFreeProps

variable (F B Y : Type u) [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]

/-- `projFree F B Y` is projective-free over `Bᵐᵒᵖ`. -/
theorem isProjectiveFree_projFree : Module.IsProjectiveFree Bᵐᵒᵖ (projFree F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact (Module.exists_isCompl_isProjectiveFree_projective
    (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose_spec.2.1

/-- `projPart F B Y` is projective over `Bᵐᵒᵖ`. -/
instance instProjectiveProjPart : Module.Projective Bᵐᵒᵖ (projPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact (Module.exists_isCompl_isProjectiveFree_projective
    (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose_spec.2.2

/-- Canonical decomposition $Y \simeq_B \mathrm{pf}(Y) \oplus P$ into projective-free and
projective summands. -/
noncomputable def projFreeProdEquiv : Y ≃ₗ[Bᵐᵒᵖ] (projFree F B Y × projPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact (Submodule.prodEquivOfIsCompl _ _
    (Module.exists_isCompl_isProjectiveFree_projective
      (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose_spec.1).symm

/-- `projFree F B Y` is finitely generated over `Bᵐᵒᵖ`. -/
instance instFiniteProjFree : Module.Finite Bᵐᵒᵖ (projFree F B Y) :=
  Module.Finite.of_surjective
    (LinearMap.fst Bᵐᵒᵖ (projFree F B Y) (projPart F B Y) ∘ₗ (projFreeProdEquiv F B Y).toLinearMap)
    (Prod.fst_surjective.comp (projFreeProdEquiv F B Y).surjective)

/-- `projPart F B Y` is finitely generated over `Bᵐᵒᵖ`. -/
instance instFiniteProjPart : Module.Finite Bᵐᵒᵖ (projPart F B Y) :=
  Module.Finite.of_surjective
    (LinearMap.snd Bᵐᵒᵖ (projFree F B Y) (projPart F B Y) ∘ₗ (projFreeProdEquiv F B Y).toLinearMap)
    (Prod.snd_surjective.comp (projFreeProdEquiv F B Y).surjective)

end ProjFreeProps

/-- Canonical **injective-free summand** $\mathrm{if}(Y)$ of a finitely generated right `B`-module
`Y` over a finite-dimensional `F`-algebra `B`. -/
noncomputable def injFree (F B Y : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] : Type u :=
  have := isArtinian_right_of_finite F B Y
  ↥(exists_isCompl_isInjectiveFree_injective (R := Bᵐᵒᵖ) (M := Y)).choose

/-- Canonical **injective summand** of a finitely generated right `B`-module `Y` complementary to
`injFree F B Y`. -/
noncomputable def injPart (F B Y : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y] : Type u :=
  have := isArtinian_right_of_finite F B Y
  ↥(exists_isCompl_isInjectiveFree_injective (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose

namespace injFree

variable {F B Y : Type u} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]

/-- Additive group structure on `injFree F B Y`. -/
noncomputable instance instAddCommGroup : AddCommGroup (injFree F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (AddCommGroup
    ↥(exists_isCompl_isInjectiveFree_injective (R := Bᵐᵒᵖ) (M := Y)).choose)

/-- Right `B`-module structure on `injFree F B Y`. -/
noncomputable instance instModuleRight : Module Bᵐᵒᵖ (injFree F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (Module Bᵐᵒᵖ
    ↥(exists_isCompl_isInjectiveFree_injective (R := Bᵐᵒᵖ) (M := Y)).choose)

/-- Ground-field module structure on `injFree F B Y`. -/
noncomputable instance instModuleBase : Module F (injFree F B Y) :=
  Module.compHom (injFree F B Y) (algebraMap F Bᵐᵒᵖ)

/-- Scalar tower compatibility on `injFree F B Y`. -/
instance instIsScalarTower : IsScalarTower F Bᵐᵒᵖ (injFree F B Y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end injFree

namespace injPart

variable {F B Y : Type u} [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]

/-- Additive group structure on `injPart F B Y`. -/
noncomputable instance instAddCommGroup : AddCommGroup (injPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (AddCommGroup
    ↥(exists_isCompl_isInjectiveFree_injective (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose)

/-- Right `B`-module structure on `injPart F B Y`. -/
noncomputable instance instModuleRight : Module Bᵐᵒᵖ (injPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact inferInstanceAs (Module Bᵐᵒᵖ
    ↥(exists_isCompl_isInjectiveFree_injective (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose)

/-- Ground-field module structure on `injPart F B Y`. -/
noncomputable instance instModuleBase : Module F (injPart F B Y) :=
  Module.compHom (injPart F B Y) (algebraMap F Bᵐᵒᵖ)

/-- Scalar tower compatibility on `injPart F B Y`. -/
instance instIsScalarTower : IsScalarTower F Bᵐᵒᵖ (injPart F B Y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end injPart

section InjFreeProps

variable (F B Y : Type u) [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]

/-- `injFree F B Y` is injective-free over `Bᵐᵒᵖ`. -/
theorem isInjectiveFree_injFree : IsInjectiveFree Bᵐᵒᵖ (injFree F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact (exists_isCompl_isInjectiveFree_injective
    (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose_spec.2.1

/-- `injPart F B Y` is injective over `Bᵐᵒᵖ`. -/
instance instInjectiveInjPart : Module.Injective Bᵐᵒᵖ (injPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact (exists_isCompl_isInjectiveFree_injective
    (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose_spec.2.2

/-- Canonical decomposition $Y \simeq_B \mathrm{if}(Y) \oplus J$ into injective-free and injective
summands. -/
noncomputable def injFreeProdEquiv : Y ≃ₗ[Bᵐᵒᵖ] (injFree F B Y × injPart F B Y) := by
  have := isArtinian_right_of_finite F B Y
  exact (Submodule.prodEquivOfIsCompl _ _
    (exists_isCompl_isInjectiveFree_injective
      (R := Bᵐᵒᵖ) (M := Y)).choose_spec.choose_spec.1).symm

/-- `injFree F B Y` is finitely generated over `Bᵐᵒᵖ`. -/
instance instFiniteInjFree : Module.Finite Bᵐᵒᵖ (injFree F B Y) :=
  Module.Finite.of_surjective
    (LinearMap.fst Bᵐᵒᵖ (injFree F B Y) (injPart F B Y) ∘ₗ (injFreeProdEquiv F B Y).toLinearMap)
    (Prod.fst_surjective.comp (injFreeProdEquiv F B Y).surjective)

/-- `injPart F B Y` is finitely generated over `Bᵐᵒᵖ`. -/
instance instFiniteInjPart : Module.Finite Bᵐᵒᵖ (injPart F B Y) :=
  Module.Finite.of_surjective
    (LinearMap.snd Bᵐᵒᵖ (injFree F B Y) (injPart F B Y) ∘ₗ (injFreeProdEquiv F B Y).toLinearMap)
    (Prod.snd_surjective.comp (injFreeProdEquiv F B Y).surjective)

end InjFreeProps

end ChosenProjFreeAndInjFree

/-- **Stable Hom into a Simple Module**: for a finitely generated right `B`-module `Y` and a simple
right `B`-module `T` over a finite-dimensional `F`-algebra `B`, there is a canonical `F`-linear
isomorphism $\underline{\mathrm{Hom}}_B(Y, T) \simeq_F \mathrm{Hom}_B(\mathrm{pf}(Y), T)$. -/
noncomputable def stableHomEquivProjFreeHom (F B Y T : Type u)
    [Field F] [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y] [Module.Finite Bᵐᵒᵖ Y]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T]
    [IsSimpleModule Bᵐᵒᵖ T] :
    have : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
    StableHom F B Y T ≃ₗ[F] (projFree F B Y →ₗ[Bᵐᵒᵖ] T) := by
  have : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
  let eY := projFreeProdEquiv F B Y
  let ι₀ : projFree F B Y →ₗ[Bᵐᵒᵖ] Y :=
    eY.symm.toLinearMap ∘ₗ LinearMap.inl Bᵐᵒᵖ (projFree F B Y) (projPart F B Y)
  let p₀ : Y →ₗ[Bᵐᵒᵖ] projFree F B Y :=
    LinearMap.fst Bᵐᵒᵖ (projFree F B Y) (projPart F B Y) ∘ₗ eY.toLinearMap
  let ι₁ : projPart F B Y →ₗ[Bᵐᵒᵖ] Y :=
    eY.symm.toLinearMap ∘ₗ LinearMap.inr Bᵐᵒᵖ (projFree F B Y) (projPart F B Y)
  let p₁ : Y →ₗ[Bᵐᵒᵖ] projPart F B Y :=
    LinearMap.snd Bᵐᵒᵖ (projFree F B Y) (projPart F B Y) ∘ₗ eY.toLinearMap
  let res : (Y →ₗ[Bᵐᵒᵖ] T) →ₗ[F] (projFree F B Y →ₗ[Bᵐᵒᵖ] T) := LinearMap.lcomp F T ι₀
  have hsurj : Function.Surjective res := fun g ↦
    ⟨g ∘ₗ p₀, LinearMap.ext fun u ↦ by simp [res, ι₀, p₀]⟩
  have hker : projFactorSubmodule F B Y T = LinearMap.ker res := by
    ext f
    constructor
    · rintro ⟨Q, _, _, hQ, g, h, rfl⟩
      rw [LinearMap.mem_ker]
      by_contra hne
      have hT : Nontrivial T := IsSimpleModule.nontrivial Bᵐᵒᵖ T
      have hsurjα : Function.Surjective (res (h ∘ₗ g)) :=
        LinearMap.surjective_of_ne_zero hne
      let hcov := isProjectiveCover_projectiveCoverπ F B T
      obtain ⟨φ, hφ⟩ := Module.projective_lifting_property
        (projectiveCoverπ F B T) h hcov.surjective
      have hcomp_surj : Function.Surjective
          (projectiveCoverπ F B T ∘ₗ (φ ∘ₗ g ∘ₗ ι₀)) := by
        have hEq : projectiveCoverπ F B T ∘ₗ (φ ∘ₗ g ∘ₗ ι₀) = res (h ∘ₗ g) := by
          rw [← LinearMap.comp_assoc, hφ]
          rfl
        rwa [hEq]
      have hψ_surj : Function.Surjective (φ ∘ₗ g ∘ₗ ι₀) :=
        hcov.isSuperfluous_ker.surjective_of_surjective_comp hcomp_surj
      obtain ⟨σ, hσ⟩ := (φ ∘ₗ g ∘ₗ ι₀).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr hψ_surj)
      have hsub : Subsingleton (projectiveCover F B T) :=
        (isProjectiveFree_projFree F B Y).subsingleton_of_split hσ
      have hP_nontriv : Nontrivial (projectiveCover F B T) := hcov.surjective.nontrivial
      exact false_of_nontrivial_of_subsingleton (projectiveCover F B T)
    · intro hf
      rw [LinearMap.mem_ker] at hf
      refine ⟨projPart F B Y, inferInstance, inferInstance, inferInstance, p₁, f ∘ₗ ι₁, ?_⟩
      ext y
      have hy : ι₀ (p₀ y) + ι₁ (p₁ y) = y := by
        apply eY.injective
        ext <;> simp [ι₀, p₀, ι₁, p₁]
      have hf0 : f (ι₀ (p₀ y)) = 0 := LinearMap.congr_fun hf (p₀ y)
      calc
        f (ι₁ (p₁ y)) = f (ι₀ (p₀ y)) + f (ι₁ (p₁ y)) := by rw [hf0, zero_add]
        _ = f (ι₀ (p₀ y) + ι₁ (p₁ y)) := (f.map_add _ _).symm
        _ = f y := by rw [hy]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (res.quotKerEquivOfSurjective hsurj)

/-- **Costable Hom from a Simple Module**: for a simple right `A`-module `S` and a finitely
generated right `A`-module `X` over a finite-dimensional `F`-algebra `A`, there is a canonical
`F`-linear isomorphism
$\overline{\mathrm{Hom}}_A(S, X) \simeq_F \mathrm{Hom}_A(S, \mathrm{if}(X))$. -/
noncomputable def costableHomEquivInjFreeHom (F A S X : Type u)
    [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup S] [Module Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X] :
    have : SMulCommClass Aᵐᵒᵖ F (injFree F A X) := SMulCommClass.symm F Aᵐᵒᵖ _
    CostableHom F A S X ≃ₗ[F] (S →ₗ[Aᵐᵒᵖ] injFree F A X) := by
  have : SMulCommClass Aᵐᵒᵖ F X := SMulCommClass.symm F Aᵐᵒᵖ X
  have : SMulCommClass Aᵐᵒᵖ F (injFree F A X) := SMulCommClass.symm F Aᵐᵒᵖ _
  let eX := injFreeProdEquiv F A X
  let ι₀ : injFree F A X →ₗ[Aᵐᵒᵖ] X :=
    eX.symm.toLinearMap ∘ₗ LinearMap.inl Aᵐᵒᵖ (injFree F A X) (injPart F A X)
  let p₀ : X →ₗ[Aᵐᵒᵖ] injFree F A X :=
    LinearMap.fst Aᵐᵒᵖ (injFree F A X) (injPart F A X) ∘ₗ eX.toLinearMap
  let ι₁ : injPart F A X →ₗ[Aᵐᵒᵖ] X :=
    eX.symm.toLinearMap ∘ₗ LinearMap.inr Aᵐᵒᵖ (injFree F A X) (injPart F A X)
  let p₁ : X →ₗ[Aᵐᵒᵖ] injPart F A X :=
    LinearMap.snd Aᵐᵒᵖ (injFree F A X) (injPart F A X) ∘ₗ eX.toLinearMap
  let proj : (S →ₗ[Aᵐᵒᵖ] X) →ₗ[F] (S →ₗ[Aᵐᵒᵖ] injFree F A X) :=
    { toFun := fun f ↦ p₀ ∘ₗ f
      map_add' := fun f₁ f₂ ↦ by ext s; simp
      map_smul' := fun c f ↦ by
        ext s
        simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply]
        rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (f s), p₀.map_smul,
          IsScalarTower.algebraMap_smul] }
  have hsurj : Function.Surjective proj := fun g ↦
    ⟨ι₀ ∘ₗ g, LinearMap.ext fun s ↦ by simp [proj, ι₀, p₀]⟩
  have hker : injFactorSubmodule F A S X = LinearMap.ker proj := by
    ext f
    constructor
    · rintro ⟨J, _, _, hJ, g, h, rfl⟩
      rw [LinearMap.mem_ker]
      by_contra hne
      have hS : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
      have hinjβ : Function.Injective (proj (h ∘ₗ g)) := by
        have hker_ne : LinearMap.ker (proj (h ∘ₗ g)) ≠ ⊤ :=
          fun htop ↦ hne (LinearMap.ker_eq_top.mp htop)
        exact LinearMap.ker_eq_bot.mp
          ((eq_bot_or_eq_top (a := LinearMap.ker (proj (h ∘ₗ g)))).resolve_right hker_ne)
      let henv := isInjectiveEnvelope_injectiveHullι F A S
      obtain ⟨ψ, hψ⟩ := Module.Injective.extension_property Aᵐᵒᵖ J S (injectiveHull F A S)
        (injectiveHullι F A S) henv.injective g
      have hcomp_inj : Function.Injective ((p₀ ∘ₗ h ∘ₗ ψ) ∘ₗ injectiveHullι F A S) := by
        have hEq : (p₀ ∘ₗ h ∘ₗ ψ) ∘ₗ injectiveHullι F A S = proj (h ∘ₗ g) := by
          ext s
          simpa [proj] using congrArg (p₀ ∘ₗ h) (LinearMap.congr_fun hψ s)
        rwa [hEq]
      have hθ_inj : Function.Injective (p₀ ∘ₗ h ∘ₗ ψ) :=
        henv.isEssential_range.injective_of_injective_comp hcomp_inj
      obtain ⟨ρ, hρ⟩ := Module.Injective.extension_property Aᵐᵒᵖ (injectiveHull F A S)
        (injectiveHull F A S) (injFree F A X) (p₀ ∘ₗ h ∘ₗ ψ) hθ_inj LinearMap.id
      have hsub : Subsingleton (injectiveHull F A S) :=
        (isInjectiveFree_injFree F A X).subsingleton_of_split hρ
      have hI_nontriv : Nontrivial (injectiveHull F A S) := henv.injective.nontrivial
      exact false_of_nontrivial_of_subsingleton (injectiveHull F A S)
    · intro hf
      rw [LinearMap.mem_ker] at hf
      refine ⟨injPart F A X, inferInstance, inferInstance, inferInstance, p₁ ∘ₗ f, ι₁, ?_⟩
      ext s
      have hs : ι₀ (p₀ (f s)) + ι₁ (p₁ (f s)) = f s := by
        apply eX.injective
        ext <;> simp [ι₀, p₀, ι₁, p₁]
      have hf0 : p₀ (f s) = 0 := LinearMap.congr_fun hf s
      calc
        ι₁ (p₁ (f s)) = ι₀ (p₀ (f s)) + ι₁ (p₁ (f s)) := by rw [hf0, map_zero, zero_add]
        _ = f s := hs
  exact (Submodule.quotEquivOfEq _ _ hker).trans (proj.quotKerEquivOfSurjective hsurj)

end CoreSummandsAndStableLemmas

end Papers.arxiv_2610_11276

end
