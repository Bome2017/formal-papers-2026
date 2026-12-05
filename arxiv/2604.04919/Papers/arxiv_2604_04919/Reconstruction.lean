module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2604_04919.Homology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Object-Level CRN Reconstruction and the Based Arrow Category

This file formalizes object-level reconstruction of chemical reaction networks from real matrices
and linear maps in chosen bases in Lean with standard Lean axioms. Given
$S \in \mathbb{R}^{V \times E}$, $\Gamma_S = (V, E, s_S, t_S)$ with
$s_S(e)(v) = \max(-S_{v, e}, 0)$ and $t_S(e)(v) = \max(S_{v, e}, 0)$ satisfies $S_{\Gamma_S} = S$,
and $\Gamma_{S_\Gamma} = \Gamma$ iff $\Gamma$ is catalyst-free. We also formalize basis pushforwards
(`basisPointedPushforward`, `basisSetPushforward`, `speciesPushforwardLin`) and the category
$[\mathbf{A}_2, \mathbf{Vect}]_R$ (`BasedArrow`) together with the canonical catalyst-free
reconstruction isomorphism `CRN.basedStoichReconIsoOfCatalystFree`.

## Main declarations

- `Papers.arxiv_2604_04919.CRN.ofStoichMatrix`, `Papers.arxiv_2604_04919.CRN.IsCatalystFree`,
  `Papers.arxiv_2604_04919.CRN.ofStoichMatrix_stoichMatrix_eq_iff`,
  `Papers.arxiv_2604_04919.CRN.ofStoichMatrixIsoOfCatalystFree`: object-level reconstruction and
  catalyst-free characterization (verified on `example1CRN`).
- `Papers.arxiv_2604_04919.basisPointedPushforward`,
  `Papers.arxiv_2604_04919.basisSetPushforward`,
  `Papers.arxiv_2604_04919.speciesPushforwardLin`: reaction and species basis pushforwards.
- `Papers.arxiv_2604_04919.BasedArrow`, `Papers.arxiv_2604_04919.BasedArrow.stoichMatrix`,
  `Papers.arxiv_2604_04919.BasedArrow.reconCRN`, `Papers.arxiv_2604_04919.BasedArrow.Hom`,
  `Papers.arxiv_2604_04919.instLargeCategoryBasedArrow`,
  `Papers.arxiv_2604_04919.CRN.basedStoichArrow`,
  `Papers.arxiv_2604_04919.CRN.basedStoichReconIsoOfCatalystFree`: the category
  $[\mathbf{A}_2, \mathbf{Vect}]_R$ and object-level stoichiometry/reconstruction correspondence.

## Source correspondence

- Chapter 4, Definition of $[\mathbf{A}_2, \mathbf{Vect}]_R$ and $\mathrm{Recon}$ (`cat_crn.tex`,
  lines 655–718): `CRN.ofStoichMatrix`, `CRN.IsCatalystFree`, `basisPointedPushforward`,
  `basisSetPushforward`, `BasedArrow`, `BasedArrow.reconCRN`.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

universe u

/-! ### Object-level CRN reconstruction and catalyst-free networks -/

private theorem max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring

/-- Characterization of when $\max(-(t - s), 0) = s$ and $\max(t - s, 0) = t$: precisely when
$s, t \ge 0$ and at least one of $s, t$ vanishes. -/
theorem max_neg_sub_and_max_sub_eq_iff {s t : ℝ} :
    (max (-(t - s)) 0 = s ∧ max (t - s) 0 = t) ↔ 0 ≤ s ∧ 0 ≤ t ∧ (s = 0 ∨ t = 0) := by
  refine ⟨fun ⟨hs_eq, ht_eq⟩ ↦ ⟨hs_eq ▸ le_max_right _ _, ht_eq ▸ le_max_right _ _, ?_⟩, ?_⟩
  · rcases le_total (t - s) 0 with h | h
    · exact Or.inr (ht_eq.symm.trans (max_eq_right h))
    · exact Or.inl (hs_eq.symm.trans (max_eq_right (neg_nonpos.mpr h)))
  · rintro ⟨hs, ht, rfl | rfl⟩
    · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
    · simp [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]

private theorem crn_mk_eq_of_eq {V E : Type u} {s₁ t₁ s₂ t₂ : Option E → V → ℝ}
    {hs₁ : s₁ none = 0} {ht₁ : t₁ none = 0} {hs₂ : s₂ none = 0} {ht₂ : t₂ none = 0}
    (hs : s₁ = s₂) (ht : t₁ = t₂) : CRN.mk V E s₁ t₁ hs₁ ht₁ = CRN.mk V E s₂ t₂ hs₂ ht₂ := by
  subst hs; subst ht; rfl

namespace CRN

/-- Reconstruct $\Gamma_S = (V, E, s_S, t_S)$ from $S : \mathrm{Matrix}\,V\,E\,\mathbb{R}$ via
$s_S(\mathrm{some}\,e)(v) = \max(-S_{v, e}, 0)$ and
$t_S(\mathrm{some}\,e)(v) = \max(S_{v, e}, 0)$. -/
@[reducible] def ofStoichMatrix {V E : Type u} (S : Matrix V E ℝ) : CRN.{u} :=
  ⟨V, E, fun o ↦ o.elim 0 fun e v ↦ max (-S v e) 0, fun o ↦ o.elim 0 fun e v ↦ max (S v e) 0,
    rfl, rfl⟩

/-- Input entry of `CRN.ofStoichMatrix S` at reaction `some e` and species `v`. -/
theorem ofStoichMatrix_s_some {V E : Type u} (S : Matrix V E ℝ) (e : E) (v : V) :
    (ofStoichMatrix S).s (some e) v = max (-S v e) 0 := rfl

/-- Output entry of `CRN.ofStoichMatrix S` at reaction `some e` and species `v`. -/
theorem ofStoichMatrix_t_some {V E : Type u} (S : Matrix V E ℝ) (e : E) (v : V) :
    (ofStoichMatrix S).t (some e) v = max (S v e) 0 := rfl

/-- Input vector of `CRN.ofStoichMatrix S` at the basepoint reaction `none`. -/
theorem ofStoichMatrix_s_none {V E : Type u} (S : Matrix V E ℝ) :
    (ofStoichMatrix S).s none = 0 := rfl

/-- Output vector of `CRN.ofStoichMatrix S` at the basepoint reaction `none`. -/
theorem ofStoichMatrix_t_none {V E : Type u} (S : Matrix V E ℝ) :
    (ofStoichMatrix S).t none = 0 := rfl

/-- Input vectors of `CRN.ofStoichMatrix S` are entrywise nonnegative. -/
theorem ofStoichMatrix_s_nonneg {V E : Type u} (S : Matrix V E ℝ) (o : Option E) (v : V) :
    0 ≤ (ofStoichMatrix S).s o v := by
  cases o with | none => exact le_refl 0 | some e => exact le_max_right (-S v e) 0

/-- Output vectors of `CRN.ofStoichMatrix S` are entrywise nonnegative. -/
theorem ofStoichMatrix_t_nonneg {V E : Type u} (S : Matrix V E ℝ) (o : Option E) (v : V) :
    0 ≤ (ofStoichMatrix S).t o v := by
  cases o with | none => exact le_refl 0 | some e => exact le_max_right (S v e) 0

/-- Reconstructed input and output entries in `CRN.ofStoichMatrix S` have disjoint support. -/
theorem ofStoichMatrix_disjoint_support {V E : Type u} (S : Matrix V E ℝ) (e : E) (v : V) :
    (ofStoichMatrix S).s (some e) v = 0 ∨ (ofStoichMatrix S).t (some e) v = 0 := by
  rcases le_total (S v e) 0 with h | h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_right (neg_nonpos.mpr h))

/-- Reconstructing a CRN from $S$ recovers $S$ as its stoichiometry matrix: $t_S - s_S = S$. -/
theorem ofStoichMatrix_stoichMatrix {V E : Type u} (S : Matrix V E ℝ) :
    (ofStoichMatrix S).stoichMatrix = S := by ext v e; exact max_sub_max_neg (S v e)

/-- Pointed stoichiometry of `some e` in `CRN.ofStoichMatrix S` equals column $e$ of $S$. -/
theorem ofStoichMatrix_pointedStoich_some {V E : Type u} (S : Matrix V E ℝ) (e : E) (v : V) :
    (ofStoichMatrix S).pointedStoich (some e) v = S v e := max_sub_max_neg (S v e)

/-- Reconstructing from `Γ.stoichMatrix` preserves `CRN.pointedStoich`. -/
theorem ofStoichMatrix_stoichMatrix_pointedStoich (Γ : CRN.{u}) (o : Option Γ.E) :
    (ofStoichMatrix Γ.stoichMatrix).pointedStoich o = Γ.pointedStoich o := by
  cases o with
  | none =>
    exact (pointedStoich_none (ofStoichMatrix Γ.stoichMatrix)).trans (pointedStoich_none Γ).symm
  | some e => ext v; exact max_sub_max_neg (Γ.stoichMatrix v e)

/-- Reconstructing from `Γ.stoichMatrix` preserves `CRN.stoichLin`. -/
theorem ofStoichMatrix_stoichMatrix_stoichLin (Γ : CRN.{u}) :
    (ofStoichMatrix Γ.stoichMatrix).stoichLin = Γ.stoichLin :=
  Finsupp.lhom_ext fun e c ↦ by
    rw [stoichLin_single, stoichLin_single, ofStoichMatrix_stoichMatrix_pointedStoich]

/-- A CRN $\Gamma$ is catalyst-free if $s, t \ge 0$ and $s(e)(v) = 0 \lor t(e)(v) = 0$. -/
def IsCatalystFree (Γ : CRN.{u}) : Prop :=
  ∀ (e : Γ.E) (v : Γ.V),
    0 ≤ Γ.s (some e) v ∧ 0 ≤ Γ.t (some e) v ∧ (Γ.s (some e) v = 0 ∨ Γ.t (some e) v = 0)

/-- Unfolding definition of `CRN.IsCatalystFree`. -/
theorem isCatalystFree_def (Γ : CRN.{u}) :
    Γ.IsCatalystFree = ∀ (e : Γ.E) (v : Γ.V),
      0 ≤ Γ.s (some e) v ∧ 0 ≤ Γ.t (some e) v ∧ (Γ.s (some e) v = 0 ∨ Γ.t (some e) v = 0) :=
  rfl

/-- Logical equivalence characterizing `CRN.IsCatalystFree`. -/
@[simp, grind =] theorem isCatalystFree_iff (Γ : CRN.{u}) :
    Γ.IsCatalystFree ↔ ∀ (e : Γ.E) (v : Γ.V),
      0 ≤ Γ.s (some e) v ∧ 0 ≤ Γ.t (some e) v ∧ (Γ.s (some e) v = 0 ∨ Γ.t (some e) v = 0) :=
  Iff.rfl

/-- Every network reconstructed via `CRN.ofStoichMatrix` is catalyst-free. -/
theorem isCatalystFree_ofStoichMatrix {V E : Type u} (S : Matrix V E ℝ) :
    (ofStoichMatrix S).IsCatalystFree := fun e v ↦
  ⟨ofStoichMatrix_s_nonneg S (some e) v, ofStoichMatrix_t_nonneg S (some e) v,
    ofStoichMatrix_disjoint_support S e v⟩

/-- The empty chemical reaction network `emptyCRN` is catalyst-free. -/
theorem isCatalystFree_emptyCRN : emptyCRN.{u}.IsCatalystFree := fun e ↦ PEmpty.elim e

/-- `ofStoichMatrix Γ.stoichMatrix = Γ` holds if and only if `Γ` is catalyst-free. -/
theorem ofStoichMatrix_stoichMatrix_eq_iff (Γ : CRN.{u}) :
    ofStoichMatrix Γ.stoichMatrix = Γ ↔ Γ.IsCatalystFree := by
  refine ⟨fun h ↦ h ▸ isCatalystFree_ofStoichMatrix Γ.stoichMatrix, fun h ↦ ?_⟩
  cases Γ with | mk V E s t hs ht =>
    refine crn_mk_eq_of_eq ?_ ?_ <;> · ext o v; cases o with
      | none => first | exact (congrFun hs v).symm | exact (congrFun ht v).symm
      | some e =>
        have hev := max_neg_sub_and_max_sub_eq_iff.mpr (h e v)
        first | exact hev.1 | exact hev.2

/-- If `Γ` is catalyst-free, reconstructing from `Γ.stoichMatrix` recovers `Γ` exactly. -/
theorem ofStoichMatrix_stoichMatrix_eq_self {Γ : CRN.{u}} (h : Γ.IsCatalystFree) :
    ofStoichMatrix Γ.stoichMatrix = Γ := (ofStoichMatrix_stoichMatrix_eq_iff Γ).mpr h

/-- Canonical isomorphism `CRN.ofStoichMatrix Γ.stoichMatrix ≅ Γ` when `Γ.IsCatalystFree`. -/
def ofStoichMatrixIsoOfCatalystFree {Γ : CRN.{u}} (h : Γ.IsCatalystFree) :
    ofStoichMatrix Γ.stoichMatrix ≅ Γ := by
  have hs : ∀ o, (ofStoichMatrix Γ.stoichMatrix).s o = Γ.s o := fun o ↦ by
    cases o with
    | none => exact Γ.s_none.symm
    | some e => ext v; exact (max_neg_sub_and_max_sub_eq_iff.mpr (h e v)).1
  have ht : ∀ o, (ofStoichMatrix Γ.stoichMatrix).t o = Γ.t o := fun o ↦ by
    cases o with
    | none => exact Γ.t_none.symm
    | some e => ext v; exact (max_neg_sub_and_max_sub_eq_iff.mpr (h e v)).2
  exact ⟨⟨LinearMap.id, 𝟙 Γ.pointedEdges, hs, ht⟩,
    ⟨LinearMap.id, 𝟙 Γ.pointedEdges, fun o ↦ (hs o).symm, fun o ↦ (ht o).symm⟩,
    by apply CRN.Hom.ext <;> rfl, by apply CRN.Hom.ext <;> rfl⟩

end CRN

/-- The multimolecular benchmark network `example1CRN` is catalyst-free. -/
theorem isCatalystFree_example1CRN : example1CRN.IsCatalystFree := by
  intro (e : Fin 6) (v : Fin 5)
  change 0 ≤ example1Source (some e) v ∧ 0 ≤ example1Target (some e) v ∧
    (example1Source (some e) v = 0 ∨ example1Target (some e) v = 0)
  rw [example1Source_some, example1Target_some]
  fin_cases e <;> fin_cases v <;> norm_num [Pi.single_apply]

/-- Reconstructing a CRN from `example1StoichMatrix` recovers `example1CRN` on the nose. -/
theorem ofStoichMatrix_example1StoichMatrix :
    CRN.ofStoichMatrix example1StoichMatrix = example1CRN :=
  example1CRN_stoichMatrix_eq ▸ CRN.ofStoichMatrix_stoichMatrix_eq_self isCatalystFree_example1CRN

/-- Explicit categorical isomorphism `CRN.ofStoichMatrix example1CRN.stoichMatrix ≅ example1CRN`. -/
def example1ReconIso : CRN.ofStoichMatrix example1CRN.stoichMatrix ≅ example1CRN :=
  CRN.ofStoichMatrixIsoOfCatalystFree isCatalystFree_example1CRN

/-! ### Basis pushforwards on reaction and species spaces -/

/-- Linear pushforward $(\varphi_1)_* : V \to_{\mathbb{R}} V'$ along a pointed map in bases `bV`
and `bV'`. -/
noncomputable def basisPointedPushforward {IV IV' V V' : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (bV : Module.Basis IV ℝ V)
    (bV' : Module.Basis IV' ℝ V') (φ₁ : (⟨Option IV, none⟩ : Pointed.{u}) ⟶ ⟨Option IV', none⟩) :
    V →ₗ[ℝ] V' := bV.constr ℝ fun i ↦ (φ₁.toFun (some i)).elim 0 fun i' ↦ bV' i'

/-- Evaluation of `basisPointedPushforward` on a basis vector `bV i`. -/
@[simp, grind =] theorem basisPointedPushforward_basis {IV IV' V V' : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (bV : Module.Basis IV ℝ V)
    (bV' : Module.Basis IV' ℝ V') (φ₁ : (⟨Option IV, none⟩ : Pointed.{u}) ⟶ ⟨Option IV', none⟩)
    (i : IV) : basisPointedPushforward bV bV' φ₁ (bV i) =
      (φ₁.toFun (some i)).elim 0 fun i' ↦ bV' i' := bV.constr_basis ℝ _ i

/-- `basisPointedPushforward` sends the identity pointed map to `LinearMap.id`. -/
@[simp, grind =] theorem basisPointedPushforward_id {IV V : Type u} [AddCommGroup V] [Module ℝ V]
    (bV : Module.Basis IV ℝ V) :
    basisPointedPushforward bV bV (𝟙 (⟨Option IV, none⟩ : Pointed.{u})) = LinearMap.id :=
  bV.ext fun i ↦ by simp

/-- `basisPointedPushforward` preserves composition of pointed maps. -/
theorem basisPointedPushforward_comp {IV IV' IV'' V V' V'' : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup V'']
    [Module ℝ V''] (bV : Module.Basis IV ℝ V) (bV' : Module.Basis IV' ℝ V')
    (bV'' : Module.Basis IV'' ℝ V'')
    (φ₁ : (⟨Option IV, none⟩ : Pointed.{u}) ⟶ ⟨Option IV', none⟩)
    (ψ₁ : (⟨Option IV', none⟩ : Pointed.{u}) ⟶ ⟨Option IV'', none⟩) :
    basisPointedPushforward bV bV'' (φ₁ ≫ ψ₁) =
      (basisPointedPushforward bV' bV'' ψ₁).comp (basisPointedPushforward bV bV' φ₁) := by
  refine bV.ext fun i ↦ ?_
  rw [basisPointedPushforward_basis, LinearMap.comp_apply, basisPointedPushforward_basis]
  change (ψ₁.toFun (φ₁.toFun (some i))).elim 0 (fun i'' ↦ bV'' i'') = _
  cases φ₁.toFun (some i) with | none => rw [ψ₁.map_point]; simp | some _ => simp

private theorem repr_comp_basisPointedPushforward {IV IV' V V' : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (bV : Module.Basis IV ℝ V)
    (bV' : Module.Basis IV' ℝ V') (φ₁ : (⟨Option IV, none⟩ : Pointed.{u}) ⟶ ⟨Option IV', none⟩) :
    bV'.repr.toLinearMap ∘ₗ basisPointedPushforward bV bV' φ₁ =
      pointedPushforward φ₁ ∘ₗ bV.repr.toLinearMap :=
  bV.ext fun i ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, basisPointedPushforward_basis,
      Module.Basis.repr_self, pointedPushforward_single]; cases φ₁.toFun (some i) <;> simp

/-- On `Finsupp.basisSingleOne`, `basisPointedPushforward` agrees with `pointedPushforward`. -/
@[simp, grind =] theorem basisPointedPushforward_basisSingleOne {IV IV' : Type u}
    (φ₁ : (⟨Option IV, none⟩ : Pointed.{u}) ⟶ ⟨Option IV', none⟩) :
    basisPointedPushforward (Finsupp.basisSingleOne (ι := IV) (R := ℝ))
        (Finsupp.basisSingleOne (ι := IV') (R := ℝ)) φ₁ = pointedPushforward φ₁ := by
  simpa using repr_comp_basisPointedPushforward
    (Finsupp.basisSingleOne (ι := IV) (R := ℝ)) (Finsupp.basisSingleOne (ι := IV') (R := ℝ)) φ₁

/-- Uniqueness of the pointed map $\varphi_1$ from `basisPointedPushforward bV bV' φ₁`. -/
theorem basisPointedPushforward_injective {IV IV' V V' : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (bV : Module.Basis IV ℝ V)
    (bV' : Module.Basis IV' ℝ V') : Function.Injective (basisPointedPushforward bV bV') := by
  intro φ₁ ψ₁ h; apply pointedPushforward_injective; refine LinearMap.ext fun (x : IV →₀ ℝ) ↦ ?_
  have h₁ := LinearMap.congr_fun (repr_comp_basisPointedPushforward bV bV' φ₁) (bV.repr.symm x)
  have h₂ := LinearMap.congr_fun (repr_comp_basisPointedPushforward bV bV' ψ₁) (bV.repr.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h₁ h₂
  rw [← h₁, ← h₂, h]

/-- Linear pushforward $(f_0)_* : W \to_{\mathbb{R}} W'$ along $f_0 : I_W \to I_{W'}$ in bases
`bW` and `bW'`. -/
noncomputable def basisSetPushforward {IW IW' W W' : Type u}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (bW : Module.Basis IW ℝ W)
    (bW' : Module.Basis IW' ℝ W') (f₀ : IW → IW') : W →ₗ[ℝ] W' := bW.constr ℝ fun j ↦ bW' (f₀ j)

/-- Evaluation of `basisSetPushforward` on a basis vector `bW j`. -/
@[simp, grind =] theorem basisSetPushforward_basis {IW IW' W W' : Type u}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (bW : Module.Basis IW ℝ W)
    (bW' : Module.Basis IW' ℝ W') (f₀ : IW → IW') (j : IW) :
    basisSetPushforward bW bW' f₀ (bW j) = bW' (f₀ j) := bW.constr_basis ℝ _ j

/-- `basisSetPushforward` sends `id` to `LinearMap.id`. -/
@[simp, grind =] theorem basisSetPushforward_id {IW W : Type u} [AddCommGroup W] [Module ℝ W]
    (bW : Module.Basis IW ℝ W) : basisSetPushforward bW bW id = LinearMap.id :=
  bW.ext fun j ↦ by simp

/-- `basisSetPushforward` preserves composition of set maps. -/
theorem basisSetPushforward_comp {IW IW' IW'' W W' W'' : Type u}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] [AddCommGroup W'']
    [Module ℝ W''] (bW : Module.Basis IW ℝ W) (bW' : Module.Basis IW' ℝ W')
    (bW'' : Module.Basis IW'' ℝ W'') (f₀ : IW → IW') (g₀ : IW' → IW'') :
    basisSetPushforward bW bW'' (g₀ ∘ f₀) =
      (basisSetPushforward bW' bW'' g₀).comp (basisSetPushforward bW bW' f₀) :=
  bW.ext fun j ↦ by simp

private theorem repr_comp_basisSetPushforward {IW IW' W W' : Type u}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (bW : Module.Basis IW ℝ W)
    (bW' : Module.Basis IW' ℝ W') (f₀ : IW → IW') :
    bW'.repr.toLinearMap ∘ₗ basisSetPushforward bW bW' f₀ =
      Finsupp.lmapDomain ℝ ℝ f₀ ∘ₗ bW.repr.toLinearMap := bW.ext fun j ↦ by simp

/-- Coordinate evaluation of `basisSetPushforward` on $w \in W$. -/
@[simp, grind =] theorem repr_basisSetPushforward {IW IW' W W' : Type u}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (bW : Module.Basis IW ℝ W)
    (bW' : Module.Basis IW' ℝ W') (f₀ : IW → IW') (w : W) :
    bW'.repr (basisSetPushforward bW bW' f₀ w) = Finsupp.lmapDomain ℝ ℝ f₀ (bW.repr w) :=
  LinearMap.congr_fun (repr_comp_basisSetPushforward bW bW' f₀) w

/-- On `Finsupp.basisSingleOne`, `basisSetPushforward` agrees with `Finsupp.lmapDomain ℝ ℝ`. -/
@[simp, grind =] theorem basisSetPushforward_basisSingleOne {IW IW' : Type u} (f₀ : IW → IW') :
    basisSetPushforward (Finsupp.basisSingleOne (ι := IW) (R := ℝ))
        (Finsupp.basisSingleOne (ι := IW') (R := ℝ)) f₀ = Finsupp.lmapDomain ℝ ℝ f₀ := by
  simpa using repr_comp_basisSetPushforward
    (Finsupp.basisSingleOne (ι := IW) (R := ℝ)) (Finsupp.basisSingleOne (ι := IW') (R := ℝ)) f₀

/-- Uniqueness of the set map $f_0$ from `basisSetPushforward bW bW' f₀`. -/
theorem basisSetPushforward_injective {IW IW' W W' : Type u}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] (bW : Module.Basis IW ℝ W)
    (bW' : Module.Basis IW' ℝ W') : Function.Injective (basisSetPushforward bW bW') := by
  intro f₀ g₀ h; funext j; apply bW'.injective; simpa using LinearMap.congr_fun h (bW j)

private theorem pi_basisFun_apply_eq_diracVec {V : Type u} [Finite V] (v : V) :
    Pi.basisFun ℝ V v = CRN.diracVec v := by
  classical rw [Module.Basis.apply_eq_iff]; ext w; rw [Pi.basisFun_repr, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact CRN.diracVec_self v
  · exact CRN.diracVec_of_ne (Ne.symm h)

/-- Species pushforward linear map $(f_0)_* : (V \to \mathbb{R}) \to_{\mathbb{R}} (V' \to
\mathbb{R})$ on finite $V$, sending $\delta_v$ to $\delta_{f_0(v)}$. -/
noncomputable def speciesPushforwardLin {V V' : Type u} [Finite V] (f₀ : V → V') :
    (V → ℝ) →ₗ[ℝ] (V' → ℝ) := (Pi.basisFun ℝ V).constr ℝ fun v ↦ CRN.diracVec (f₀ v)

/-- `speciesPushforwardLin f₀` maps `CRN.diracVec v` to `CRN.diracVec (f₀ v)`. -/
@[simp, grind =] theorem speciesPushforwardLin_diracVec {V V' : Type u} [Finite V] (f₀ : V → V')
    (v : V) : speciesPushforwardLin f₀ (CRN.diracVec v) = CRN.diracVec (f₀ v) := by
  rw [← pi_basisFun_apply_eq_diracVec, speciesPushforwardLin, Module.Basis.constr_basis]

/-- On finite species sets, `speciesPushforwardLin` agrees with `basisSetPushforward` in the
standard coordinate bases `Pi.basisFun`. -/
theorem speciesPushforwardLin_eq_basisSetPushforward {V V' : Type u} [Finite V] [Finite V']
    (f₀ : V → V') :
    speciesPushforwardLin f₀ = basisSetPushforward (Pi.basisFun ℝ V) (Pi.basisFun ℝ V') f₀ :=
  (Pi.basisFun ℝ V).ext fun v ↦ by
    simp [speciesPushforwardLin, basisSetPushforward, pi_basisFun_apply_eq_diracVec]

/-- `speciesPushforwardLin` sends `id` to `LinearMap.id`. -/
@[simp, grind =] theorem speciesPushforwardLin_id (V : Type u) [Finite V] :
    speciesPushforwardLin (id : V → V) = LinearMap.id := by
  rw [speciesPushforwardLin_eq_basisSetPushforward, basisSetPushforward_id]

/-- `speciesPushforwardLin` preserves composition of species set maps. -/
@[simp, grind =] theorem speciesPushforwardLin_comp {V V' V'' : Type u} [Finite V] [Finite V']
    (f₀ : V → V') (g₀ : V' → V'') :
    speciesPushforwardLin (g₀ ∘ f₀) = (speciesPushforwardLin g₀).comp (speciesPushforwardLin f₀) :=
  (Pi.basisFun ℝ V).ext fun v ↦ by simp [pi_basisFun_apply_eq_diracVec]

/-- Injectivity of `speciesPushforwardLin`. -/
theorem speciesPushforwardLin_injective {V V' : Type u} [Finite V] :
    Function.Injective (speciesPushforwardLin : (V → V') → ((V → ℝ) →ₗ[ℝ] (V' → ℝ))) := by
  intro f₀ g₀ h; funext v
  have hv := congrFun (LinearMap.congr_fun h (CRN.diracVec v)) (f₀ v)
  simp only [speciesPushforwardLin_diracVec, CRN.diracVec_self] at hv
  by_contra hne; rw [CRN.diracVec_of_ne hne] at hv; exact one_ne_zero hv

/-- Sum expansion of `speciesPushforwardLin f₀ x v'` over `[Fintype V]`. -/
theorem speciesPushforwardLin_apply_sum {V V' : Type u} [Fintype V] (f₀ : V → V') (x : V → ℝ)
    (v' : V') : speciesPushforwardLin f₀ x v' = ∑ v : V, x v * CRN.diracVec (f₀ v) v' := by
  have hx := Module.Basis.constr_apply_fintype ℝ (Pi.basisFun ℝ V) (fun v ↦ CRN.diracVec (f₀ v)) x
  change (Pi.basisFun ℝ V).constr ℝ (fun v ↦ CRN.diracVec (f₀ v)) x v' = _
  rw [hx, Finset.sum_apply]; exact Finset.sum_congr rfl fun v _ ↦ by simp

/-- Pointwise evaluation of `speciesPushforwardLin` agrees with `Finsupp.lmapDomain`. -/
theorem speciesPushforwardLin_apply_eq_lmapDomain {V V' : Type u} [Finite V]
    (f₀ : V → V') (x : V → ℝ) (v' : V') :
    speciesPushforwardLin f₀ x v' = Finsupp.lmapDomain ℝ ℝ f₀ ((Pi.basisFun ℝ V).repr x) v' := by
  classical
  let lhs : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v' ∘ₗ speciesPushforwardLin f₀
  let rhs : (V → ℝ) →ₗ[ℝ] ℝ :=
    Finsupp.lapply v' ∘ₗ Finsupp.lmapDomain ℝ ℝ f₀ ∘ₗ (Pi.basisFun ℝ V).repr.toLinearMap
  have h_eq : lhs = rhs := (Pi.basisFun ℝ V).ext fun v ↦ by
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.coe_proj, Function.eval,
      speciesPushforwardLin, Module.Basis.constr_basis, LinearEquiv.coe_coe,
      Module.Basis.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.lapply_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact CRN.diracVec_self (f₀ v)
    · exact CRN.diracVec_of_ne (Ne.symm h)
  exact LinearMap.congr_fun h_eq x

/-- `speciesPushforwardLin` preserves entrywise nonnegativity. -/
theorem speciesPushforwardLin_nonneg {V V' : Type u} [Finite V] (f₀ : V → V') {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (v' : V') : 0 ≤ speciesPushforwardLin f₀ x v' := by
  cases nonempty_fintype V; rw [speciesPushforwardLin_apply_sum]
  refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hx v) ?_
  by_cases h : v' = f₀ v
  · subst h; simp
  · rw [CRN.diracVec_of_ne h]

/-- For an injective species map `f₀`, evaluating `speciesPushforwardLin f₀ x` at `f₀ v` recovers
`x v`. -/
theorem speciesPushforwardLin_apply_of_injective {V V' : Type u} [Finite V] {f₀ : V → V'}
    (hf₀ : Function.Injective f₀) (x : V → ℝ) (v : V) :
    speciesPushforwardLin f₀ x (f₀ v) = x v := by
  cases nonempty_fintype V; rw [speciesPushforwardLin_apply_sum, Finset.sum_eq_single v]
  · simp
  · intro w _ hwv; rw [CRN.diracVec_of_ne (hf₀.ne hwv.symm), mul_zero]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Outside the image of `f₀`, `speciesPushforwardLin f₀ x` vanishes. -/
theorem speciesPushforwardLin_apply_of_forall_ne {V V' : Type u} [Finite V] (f₀ : V → V')
    (x : V → ℝ) {v' : V'} (hv' : ∀ v, f₀ v ≠ v') : speciesPushforwardLin f₀ x v' = 0 := by
  cases nonempty_fintype V; rw [speciesPushforwardLin_apply_sum]
  exact Finset.sum_eq_zero fun v _ ↦ by rw [CRN.diracVec_of_ne (hv' v).symm, mul_zero]

/-! ### The category $[\mathbf{A}_2, \mathbf{Vect}]_R$ (`BasedArrow`) -/

/-- An object of $[\mathbf{A}_2, \mathbf{Vect}]_R$: an $\mathbb{R}$-linear map $A : V \to W$
equipped with chosen reaction basis `bV : Module.Basis IV ℝ V` and species basis `bW`. -/
structure BasedArrow : Type (u + 1) where
  /-- Domain vector space $V$. -/ V : Type u
  /-- Codomain vector space $W$. -/ W : Type u
  /-- Additive group structure on $V$. -/ [addCommGroupV : AddCommGroup V]
  /-- Real module structure on $V$. -/ [moduleV : Module ℝ V]
  /-- Additive group structure on $W$. -/ [addCommGroupW : AddCommGroup W]
  /-- Real module structure on $W$. -/ [moduleW : Module ℝ W]
  /-- Reaction basis index type $I_V$. -/ IV : Type u
  /-- Species basis index type $I_W$. -/ IW : Type u
  /-- Chosen basis of $V$. -/ bV : Module.Basis IV ℝ V
  /-- Chosen basis of $W$. -/ bW : Module.Basis IW ℝ W
  /-- Underlying linear map $A : V \to_{\mathbb{R}} W$. -/ hom : V →ₗ[ℝ] W

attribute [scoped instance] BasedArrow.addCommGroupV BasedArrow.moduleV
  BasedArrow.addCommGroupW BasedArrow.moduleW

namespace BasedArrow

/-- Matrix $S_A \in \mathbb{R}^{I_W \times I_V}$ of `A.hom` in the chosen bases `A.bV` and
`A.bW`. -/
noncomputable def stoichMatrix (A : BasedArrow.{u}) : Matrix A.IW A.IV ℝ :=
  fun j i ↦ A.bW.repr (A.hom (A.bV i)) j

/-- Entrywise evaluation of `BasedArrow.stoichMatrix`. -/
@[simp, grind =] theorem stoichMatrix_apply (A : BasedArrow.{u}) (j : A.IW) (i : A.IV) :
    A.stoichMatrix j i = A.bW.repr (A.hom (A.bV i)) j := rfl

/-- Object-level reconstructed CRN $\mathrm{Recon}(A) = \Gamma_A$ of
$A \in [\mathbf{A}_2, \mathbf{Vect}]_R$. -/
@[reducible] noncomputable def reconCRN (A : BasedArrow.{u}) : CRN.{u} :=
  CRN.ofStoichMatrix A.stoichMatrix

/-- Input entry of `A.reconCRN` at reaction `some i` and species `j`. -/
theorem reconCRN_s_some (A : BasedArrow.{u}) (i : A.IV) (j : A.IW) :
    A.reconCRN.s (some i) j = max (-A.stoichMatrix j i) 0 := rfl

/-- Output entry of `A.reconCRN` at reaction `some i` and species `j`. -/
theorem reconCRN_t_some (A : BasedArrow.{u}) (i : A.IV) (j : A.IW) :
    A.reconCRN.t (some i) j = max (A.stoichMatrix j i) 0 := rfl

/-- Stoichiometry matrix of `A.reconCRN` equals `A.stoichMatrix`. -/
theorem reconCRN_stoichMatrix (A : BasedArrow.{u}) : A.reconCRN.stoichMatrix = A.stoichMatrix :=
  CRN.ofStoichMatrix_stoichMatrix A.stoichMatrix

/-- Every reconstructed network `A.reconCRN` is catalyst-free. -/
theorem isCatalystFree_reconCRN (A : BasedArrow.{u}) : A.reconCRN.IsCatalystFree :=
  CRN.isCatalystFree_ofStoichMatrix A.stoichMatrix

/-- Every reaction column of `A.reconCRN` has finite species support. -/
theorem finiteSupport_reconCRN_pointedStoich (A : BasedArrow.{u}) (i : A.IV) :
    (Function.support (A.reconCRN.pointedStoich (some i))).Finite := by
  refine (A.bW.repr (A.hom (A.bV i))).support.finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  rwa [Function.mem_support, CRN.ofStoichMatrix_pointedStoich_some] at hj

/-- Morphisms $(\alpha, \beta) : A \Rightarrow A'$ in $[\mathbf{A}_2, \mathbf{Vect}]_R$. -/
@[ext] structure Hom (A A' : BasedArrow.{u}) : Type u where
  /-- Domain linear map $\alpha : V \to_{\mathbb{R}} V'$. -/ α : A.V →ₗ[ℝ] A'.V
  /-- Codomain linear map $\beta : W \to_{\mathbb{R}} W'$. -/ β : A.W →ₗ[ℝ] A'.W
  /-- Commuting square condition $\beta \circ A = A' \circ \alpha$. -/
  comm : β ∘ₗ A.hom = A'.hom ∘ₗ α
  /-- Witness that $\alpha$ is a pointed-map pushforward in the chosen reaction bases. -/
  isPushforward_α : ∃ φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩,
    α = basisPointedPushforward A.bV A'.bV φ₁
  /-- Witness that $\beta$ is a set-map pushforward in the chosen species bases. -/
  isPushforward_β : ∃ f₀ : A.IW → A'.IW, β = basisSetPushforward A.bW A'.bW f₀

namespace Hom

/-- Construct a `BasedArrow.Hom` from $\varphi_1$, $f_0$, and commutativity of their
pushforwards. -/
noncomputable def ofPushforwards {A A' : BasedArrow.{u}}
    (φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩) (f₀ : A.IW → A'.IW)
    (hcomm : basisSetPushforward A.bW A'.bW f₀ ∘ₗ A.hom =
      A'.hom ∘ₗ basisPointedPushforward A.bV A'.bV φ₁) : Hom A A' :=
  ⟨basisPointedPushforward A.bV A'.bV φ₁, basisSetPushforward A.bW A'.bW f₀,
    hcomm, ⟨φ₁, rfl⟩, ⟨f₀, rfl⟩⟩

/-- Unique underlying pointed reaction map $\varphi_1$ of a morphism in `BasedArrow`. -/
noncomputable def φ₁ {A A' : BasedArrow.{u}} (f : Hom A A') :
    (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩ := f.isPushforward_α.choose

/-- `f.α` equals the basis pushforward of `f.φ₁`. -/
theorem α_eq_basisPointedPushforward {A A' : BasedArrow.{u}} (f : Hom A A') :
    f.α = basisPointedPushforward A.bV A'.bV f.φ₁ := f.isPushforward_α.choose_spec

/-- Uniqueness characterization of `f.φ₁`. -/
theorem φ₁_eq_iff {A A' : BasedArrow.{u}} (f : Hom A A')
    (φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩) :
    f.φ₁ = φ₁ ↔ f.α = basisPointedPushforward A.bV A'.bV φ₁ :=
  ⟨fun h ↦ h ▸ f.α_eq_basisPointedPushforward, fun h ↦
    basisPointedPushforward_injective A.bV A'.bV (f.α_eq_basisPointedPushforward.symm.trans h)⟩

/-- Unique underlying species set map $f_0 : I_W \to I_{W'}$ of a morphism in `BasedArrow`. -/
noncomputable def f₀ {A A' : BasedArrow.{u}} (f : Hom A A') : A.IW → A'.IW :=
  f.isPushforward_β.choose

/-- `f.β` equals the basis pushforward of `f.f₀`. -/
theorem β_eq_basisSetPushforward {A A' : BasedArrow.{u}} (f : Hom A A') :
    f.β = basisSetPushforward A.bW A'.bW f.f₀ := f.isPushforward_β.choose_spec

/-- Uniqueness characterization of `f.f₀`. -/
theorem f₀_eq_iff {A A' : BasedArrow.{u}} (f : Hom A A') (f₀ : A.IW → A'.IW) :
    f.f₀ = f₀ ↔ f.β = basisSetPushforward A.bW A'.bW f₀ :=
  ⟨fun h ↦ h ▸ f.β_eq_basisSetPushforward, fun h ↦
    basisSetPushforward_injective A.bW A'.bW (f.β_eq_basisSetPushforward.symm.trans h)⟩

/-- Extracting `φ₁` from `ofPushforwards` recovers `φ₁`. -/
@[simp, grind =] theorem ofPushforwards_φ₁ {A A' : BasedArrow.{u}}
    (φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩) (f₀ : A.IW → A'.IW)
    (hcomm) : (ofPushforwards φ₁ f₀ hcomm).φ₁ = φ₁ := (φ₁_eq_iff _ _).mpr rfl

/-- Extracting `f₀` from `ofPushforwards` recovers `f₀`. -/
@[simp, grind =] theorem ofPushforwards_f₀ {A A' : BasedArrow.{u}}
    (φ₁ : (⟨Option A.IV, none⟩ : Pointed.{u}) ⟶ ⟨Option A'.IV, none⟩) (f₀ : A.IW → A'.IW)
    (hcomm) : (ofPushforwards φ₁ f₀ hcomm).f₀ = f₀ := (f₀_eq_iff _ _).mpr rfl

/-- Identity morphism on an object of `BasedArrow`. -/
def id (A : BasedArrow.{u}) : Hom A A :=
  ⟨LinearMap.id, LinearMap.id, (LinearMap.id_comp A.hom).trans (LinearMap.comp_id A.hom).symm,
    ⟨𝟙 (⟨Option A.IV, none⟩ : Pointed.{u}), (basisPointedPushforward_id A.bV).symm⟩,
    ⟨_root_.id, (basisSetPushforward_id A.bW).symm⟩⟩

/-- Composition of morphisms in `BasedArrow` in diagrammatic order. -/
def comp {A A' A'' : BasedArrow.{u}} (f : Hom A A') (g : Hom A' A'') : Hom A A'' :=
  ⟨g.α.comp f.α, g.β.comp f.β,
    by rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc],
    by rcases f.isPushforward_α with ⟨φ₁, hφ₁⟩; rcases g.isPushforward_α with ⟨ψ₁, hψ₁⟩
       exact ⟨φ₁ ≫ ψ₁, by rw [hφ₁, hψ₁, basisPointedPushforward_comp A.bV A'.bV A''.bV]⟩,
    by rcases f.isPushforward_β with ⟨f₀, hf₀⟩; rcases g.isPushforward_β with ⟨g₀, hg₀⟩
       exact ⟨g₀ ∘ f₀, by rw [hf₀, hg₀, basisSetPushforward_comp A.bW A'.bW A''.bW]⟩⟩

end Hom
end BasedArrow

/-- Large category structure on `BasedArrow` ($[\mathbf{A}_2, \mathbf{Vect}]_R$). -/
instance instLargeCategoryBasedArrow : LargeCategory BasedArrow.{u} where
  Hom := BasedArrow.Hom
  id := BasedArrow.Hom.id
  comp := BasedArrow.Hom.comp
  id_comp f := by exact BasedArrow.Hom.ext (LinearMap.comp_id f.α) (LinearMap.comp_id f.β)
  comp_id f := by exact BasedArrow.Hom.ext (LinearMap.id_comp f.α) (LinearMap.id_comp f.β)
  assoc f g h := by
    exact BasedArrow.Hom.ext (LinearMap.comp_assoc f.α g.α h.α) (LinearMap.comp_assoc f.β g.β h.β)

/-- Underlying pointed reaction map of `𝟙 A` in `BasedArrow`. -/
@[simp, grind =]
theorem basedArrow_id_φ₁ (A : BasedArrow.{u}) :
    BasedArrow.Hom.φ₁ (𝟙 A : A ⟶ A) = 𝟙 (⟨Option A.IV, none⟩ : Pointed.{u}) :=
  (BasedArrow.Hom.φ₁_eq_iff (𝟙 A) _).mpr (basisPointedPushforward_id A.bV).symm

/-- Underlying species set map of `𝟙 A` in `BasedArrow`. -/
@[simp, grind =]
theorem basedArrow_id_f₀ (A : BasedArrow.{u}) : BasedArrow.Hom.f₀ (𝟙 A : A ⟶ A) = id :=
  (BasedArrow.Hom.f₀_eq_iff (𝟙 A) _).mpr (basisSetPushforward_id A.bW).symm

/-- Underlying pointed reaction map of `f ≫ g` in `BasedArrow`. -/
@[simp, grind =]
theorem basedArrow_comp_φ₁ {A A' A'' : BasedArrow.{u}} (f : A ⟶ A') (g : A' ⟶ A'') :
    BasedArrow.Hom.φ₁ (f ≫ g) = BasedArrow.Hom.φ₁ f ≫ BasedArrow.Hom.φ₁ g := by
  rw [BasedArrow.Hom.φ₁_eq_iff, basisPointedPushforward_comp A.bV A'.bV A''.bV]
  change (BasedArrow.Hom.α g).comp (BasedArrow.Hom.α f) = _
  rw [BasedArrow.Hom.α_eq_basisPointedPushforward f, BasedArrow.Hom.α_eq_basisPointedPushforward g]

/-- Underlying species set map of `f ≫ g` in `BasedArrow`. -/
@[simp, grind =]
theorem basedArrow_comp_f₀ {A A' A'' : BasedArrow.{u}} (f : A ⟶ A') (g : A' ⟶ A'') :
    BasedArrow.Hom.f₀ (f ≫ g) = BasedArrow.Hom.f₀ g ∘ BasedArrow.Hom.f₀ f := by
  rw [BasedArrow.Hom.f₀_eq_iff, basisSetPushforward_comp A.bW A'.bW A''.bW]
  change (BasedArrow.Hom.β g).comp (BasedArrow.Hom.β f) = _
  rw [BasedArrow.Hom.β_eq_basisSetPushforward f, BasedArrow.Hom.β_eq_basisSetPushforward g]

/-- Stoichiometric arrow $S_\Gamma : C_1(\Gamma) \to C_0(\Gamma)$ of a finite-species CRN equipped
with `Finsupp.basisSingleOne` and `Pi.basisFun ℝ Γ.V` as an object of `BasedArrow`. -/
@[reducible]
noncomputable def CRN.basedStoichArrow (Γ : CRN.{u}) [Finite Γ.V] : BasedArrow.{u} :=
  ⟨Γ.E →₀ ℝ, Γ.V → ℝ, Γ.E, Γ.V, Finsupp.basisSingleOne, Pi.basisFun ℝ Γ.V, Γ.stoichLin⟩

/-- Stoichiometry matrix of `Γ.basedStoichArrow` coincides with `Γ.stoichMatrix`. -/
@[simp, grind =]
theorem CRN.basedStoichArrow_stoichMatrix (Γ : CRN.{u}) [Finite Γ.V] :
    Γ.basedStoichArrow.stoichMatrix = Γ.stoichMatrix := by ext v e; simp

/-- Canonical isomorphism `Γ.basedStoichArrow.reconCRN ≅ Γ` in `CRN` when `Γ.IsCatalystFree`. -/
noncomputable def CRN.basedStoichReconIsoOfCatalystFree {Γ : CRN.{u}} [Finite Γ.V]
    (h : Γ.IsCatalystFree) : Γ.basedStoichArrow.reconCRN ≅ Γ := by
  have hs : ∀ o, Γ.basedStoichArrow.reconCRN.s o = Γ.s o := fun o ↦ by
    cases o with
    | none => exact Γ.s_none.symm
    | some e =>
      ext v; have heq := congrFun (congrFun (CRN.basedStoichArrow_stoichMatrix Γ) v) e
      exact (congrArg (fun x ↦ max (-x) 0) heq).trans
        (max_neg_sub_and_max_sub_eq_iff.mpr (h e v)).1
  have ht : ∀ o, Γ.basedStoichArrow.reconCRN.t o = Γ.t o := fun o ↦ by
    cases o with
    | none => exact Γ.t_none.symm
    | some e =>
      ext v; have heq := congrFun (congrFun (CRN.basedStoichArrow_stoichMatrix Γ) v) e
      exact (congrArg (max · 0) heq).trans (max_neg_sub_and_max_sub_eq_iff.mpr (h e v)).2
  exact ⟨⟨LinearMap.id, 𝟙 Γ.pointedEdges, hs, ht⟩,
    ⟨LinearMap.id, 𝟙 Γ.pointedEdges, fun o ↦ (hs o).symm, fun o ↦ (ht o).symm⟩,
    by apply CRN.Hom.ext <;> rfl, by apply CRN.Hom.ext <;> rfl⟩

/-- Species linear map of `(CRN.basedStoichReconIsoOfCatalystFree h).hom` is the identity. -/
@[simp]
theorem basedStoichReconIso_hom_φ₀ {Γ : CRN.{u}} [Finite Γ.V] (h : Γ.IsCatalystFree) :
    (CRN.basedStoichReconIsoOfCatalystFree h).hom.φ₀ = LinearMap.id := rfl

/-- Species linear map of `(CRN.basedStoichReconIsoOfCatalystFree h).inv` is the identity. -/
@[simp]
theorem basedStoichReconIso_inv_φ₀ {Γ : CRN.{u}} [Finite Γ.V] (h : Γ.IsCatalystFree) :
    (CRN.basedStoichReconIsoOfCatalystFree h).inv.φ₀ = LinearMap.id := rfl

/-- Composing with `(CRN.basedStoichReconIsoOfCatalystFree h).hom.φ₁` acts as the identity. -/
theorem basedStoichReconIso_hom_φ₁_comp {Γ : CRN.{u}} [Finite Γ.V]
    (h : Γ.IsCatalystFree) {P : Pointed.{u}} (ψ : Γ.pointedEdges ⟶ P) :
    (CRN.basedStoichReconIsoOfCatalystFree h).hom.φ₁ ≫ ψ = ψ := Pointed.Hom.ext rfl

/-- Composing with `(CRN.basedStoichReconIsoOfCatalystFree h).inv.φ₁` acts as the identity. -/
theorem basedStoichReconIso_inv_φ₁_comp {Γ : CRN.{u}} [Finite Γ.V]
    (h : Γ.IsCatalystFree) {P : Pointed.{u}}
    (ψ : Γ.basedStoichArrow.reconCRN.pointedEdges ⟶ P) :
    (CRN.basedStoichReconIsoOfCatalystFree h).inv.φ₁ ≫ ψ = ψ := Pointed.Hom.ext rfl

end Papers.arxiv_2604_04919
