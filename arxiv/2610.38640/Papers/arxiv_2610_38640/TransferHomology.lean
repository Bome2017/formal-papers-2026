module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Transfer kernels and
   the Schur multiplier", arXiv:2610.38640v1, https://arxiv.org/abs/2610.38640. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import PaperLib.GroupTheory.GroupHomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Abelianization
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Delta

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.OrderOfElement

/-!
# Section 5: Homological Transfer Setup and Exact Sequences `(I)` and `(II)`

Formalization of Section 5 ("Proof of the Main Theorem") of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):
induced $G$-module $R = \mathrm{Ind}_H^G \mathbb{Z} \simeq_{\mathbb{Z}} \mathbb{Z}[G/H]$ (`indZ`,
`indZLinearEquiv`), augmentation $\varepsilon$ (`augHom`), norm $\nu$ (`normHom`), cyclic shift
$\tau$ (`tauEnd`), exactness of `(I)` and `(II)`, naturality of `schurMultiplierAddEquivH2`,
Shapiro identifications for $\varepsilon_*$, $\nu_*$, $\tau_*$, and the snake-diagram isomorphisms.
-/

public section

namespace Papers.arxiv_2610_38640

open CategoryTheory Rep Representation
open scoped TensorProduct

/-! ## 1. Induced Module `indZ`, Augmentation, Norm, and Cyclic Action -/

section RepresentationsAndMaps

/-- The trivial $\mathbb{Z}$-linear representation of $G$ on $\mathbb{Z}$. -/
abbrev trivialG (G : Type) [Group G] : Rep.{0} ℤ G := Rep.trivial ℤ G ℤ
variable {G : Type} [Group G]
/-- Restriction of the trivial $G$-module $\mathbb{Z}$ to a subgroup $H \le G$. -/
abbrev trivialH (H : Subgroup G) : Rep.{0} ℤ H := Rep.res H.subtype (trivialG G)
/-- Canonical isomorphism `Rep.trivial ℤ H ℤ ≅ trivialH H`. -/
noncomputable def trivialHIso (H : Subgroup G) : Rep.trivial ℤ H ℤ ≅ trivialH H where
  hom := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
/-- The induced $G$-module $R = \mathrm{Ind}_H^G \mathbb{Z}$. -/
noncomputable abbrev indZ (H : Subgroup G) : Rep.{0} ℤ G := Rep.ind H.subtype (trivialH H)

/-- The augmentation $\varepsilon : \mathrm{Ind}_H^G \mathbb{Z} \to \mathbb{Z}$. -/
@[expose] noncomputable def augHom (H : Subgroup G) : indZ H ⟶ trivialG G :=
  (Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).counit.app (trivialG G)
/-- Defining expression for `augHom`. -/
theorem augHom_def (H : Subgroup G) :
    augHom H = (Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).counit.app (trivialG G) := rfl
/-- Evaluation of `augHom H` on an induced generator. -/
theorem augHom_hom_mk (H : Subgroup G) (x : G) (a : ℤ) :
    (augHom H).hom (IndV.mk H.subtype (trivialH H).ρ x a) = a := by
  simp [augHom, Rep.indResAdjunction, Rep.indResHomEquiv]
/-- The norm inclusion $\nu : \mathbb{Z} \to \mathrm{Ind}_H^G \mathbb{Z}$. -/
@[expose] noncomputable def normHom (H : Subgroup G) [H.FiniteIndex] : trivialG G ⟶ indZ H :=
  let _ : DecidableRel (QuotientGroup.rightRel H) := fun _ _ ↦ Classical.propDecidable _
  (Rep.resIndAdjunction.{0, 0, 0} ℤ H).unit.app (trivialG G)
/-- Defining expression for `normHom`. -/
theorem normHom_def (H : Subgroup G) [H.FiniteIndex] : normHom H =
    (let _ : DecidableRel (QuotientGroup.rightRel H) := fun _ _ ↦ Classical.propDecidable _
    (Rep.resIndAdjunction.{0, 0, 0} ℤ H).unit.app (trivialG G)) := rfl
private lemma tprod_single_tmul {k A : Type} [CommRing k] [AddCommGroup A] [Module k A]
    (H : Subgroup G) (ρ : Representation k H A) (hρ : ∀ h a, ρ h a = a) (h : H) (x : G) (a : A) :
    Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ h
        (MonoidAlgebra.single x 1 ⊗ₜ[k] a) = MonoidAlgebra.single (h.1 * x) 1 ⊗ₜ[k] a := by
  simp only [tprod_apply, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    TensorProduct.map_tmul, ofMulAction_single, smul_eq_mul, hρ]
private noncomputable def tauMapAux {k A : Type} [CommRing k] [AddCommGroup A] [Module k A]
    (H : Subgroup G) [H.Normal] (t : G) (ρ : Representation k H A) (hρ : ∀ h a, ρ h a = a) :
    IndV H.subtype ρ →ₗ[k] IndV H.subtype ρ :=
  let σ := Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ
  let base := (Coinvariants.mk σ).comp
    ((MonoidAlgebra.mapDomainLinearMap k k (fun x : G ↦ t⁻¹ * x)).rTensor A)
  Coinvariants.lift σ base fun h ↦ by
    ext x a; let h' : H := MulAut.conjNormal t⁻¹ h
    have hconj : t⁻¹ * (h.1 * x) = h'.1 * (t⁻¹ * x) := by simp [h', mul_assoc]
    change base (σ h (MonoidAlgebra.single x 1 ⊗ₜ[k] a)) = base (MonoidAlgebra.single x 1 ⊗ₜ[k] a)
    rw [tprod_single_tmul H ρ hρ h x a]; simp only [base, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, MonoidAlgebra.mapDomainLinearMap_single, hconj,
      ← tprod_single_tmul H ρ hρ h' (t⁻¹ * x) a]
    exact Coinvariants.mk_self_apply σ h' _
private theorem tauMapAux_mk {k A : Type} [CommRing k] [AddCommGroup A] [Module k A]
    (H : Subgroup G) [H.Normal] (t : G) (ρ : Representation k H A) (hρ : ∀ h a, ρ h a = a)
    (x : G) (a : A) :
    tauMapAux H t ρ hρ (IndV.mk H.subtype ρ x a) = IndV.mk H.subtype ρ (t⁻¹ * x) a := by
  dsimp only [tauMapAux, IndV.mk, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
  rw [Coinvariants.lift_mk]; simp [LinearMap.rTensor_tmul, MonoidAlgebra.mapDomainLinearMap_single]

/-- $G$-equivariant endomorphism $\tau : R \to R$,
$\llbracket x \otimes a \rrbracket \mapsto \llbracket t^{-1} x \otimes a \rrbracket$. -/
noncomputable def tauEnd (H : Subgroup G) [H.Normal] (t : G) : indZ H ⟶ indZ H :=
  Rep.ofHom ⟨(tauMapAux H t (trivialH H).ρ (fun _ _ ↦ rfl)).toAddMonoidHom.toIntLinearMap,
    fun g ↦ IndV.hom_ext _ _ fun x ↦ LinearMap.ext fun a ↦ by
      have hmk (y : G) := tauMapAux_mk H t (trivialH H).ρ (fun _ _ ↦ rfl) y a
      change (tauMapAux H t (trivialH H).ρ (fun _ _ ↦ rfl)) ((indZ H).ρ g (IndV.mk _ _ x a)) =
        (indZ H).ρ g ((tauMapAux H t (trivialH H).ρ (fun _ _ ↦ rfl)) (IndV.mk _ _ x a))
      rw [Representation.ind_mk, hmk, hmk, Representation.ind_mk, mul_assoc]⟩
/-- Evaluation of `tauEnd H t` on an induced generator. -/
theorem tauEnd_hom_mk (H : Subgroup G) [H.Normal] (t x : G) (a : ℤ) :
    (tauEnd H t).hom (IndV.mk H.subtype (trivialH H).ρ x a) =
      IndV.mk H.subtype (trivialH H).ρ (t⁻¹ * x) a :=
  tauMapAux_mk H t (trivialH H).ρ (fun _ _ ↦ rfl) x a
/-- Iterating `tauEnd` $k$ times multiplies the group factor on the left by $t^{-k}$. -/
theorem tauEnd_hom_pow_mk (H : Subgroup G) [H.Normal] (t : G) (k : ℕ) (x : G) (a : ℤ) :
    ((tauEnd H t).hom.toLinearMap ^ k) (IndV.mk H.subtype (trivialH H).ρ x a) =
      IndV.mk H.subtype (trivialH H).ρ (t⁻¹ ^ k * x) a := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (tauEnd H t).hom (((tauEnd H t).hom.toLinearMap ^ k) (IndV.mk _ _ x a)) = _
    rw [ih, tauEnd_hom_mk, ← mul_assoc, pow_succ']
private theorem indV_mk_mul_mem (H : Subgroup G) {h : G} (hh : h ∈ H) (x : G) (a : ℤ) :
    IndV.mk H.subtype (trivialH H).ρ (h * x) a = IndV.mk H.subtype (trivialH H).ρ x a := by
  let σ := Representation.tprod ((Representation.leftRegular ℤ G).comp H.subtype) (trivialH H).ρ
  change Coinvariants.mk σ (MonoidAlgebra.single (h * x) 1 ⊗ₜ[ℤ] a) = _
  rw [← tprod_single_tmul H (trivialH H).ρ (fun _ _ ↦ rfl) ⟨h, hh⟩ x a]
  exact Coinvariants.mk_self_apply σ ⟨h, hh⟩ (MonoidAlgebra.single x 1 ⊗ₜ[ℤ] a)
/-- When $|G/H| = p$, the $p$-th power of `tauEnd` is the identity on $R$. -/
theorem tauEnd_pow_card [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ}
    (hcard : Nat.card (G ⧸ H) = p) (t : G) : (tauEnd H t).hom.toLinearMap ^ p = 1 := by
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  refine IndV.hom_ext _ _ fun x ↦ LinearMap.ext fun a ↦ ?_
  have hpow : t⁻¹ ^ p ∈ H := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard,
    Nat.card_eq_fintype_card, pow_card_eq_one]
  exact (tauEnd_hom_pow_mk H t p x a).trans (indV_mk_mul_mem H hpow x a)
private lemma ker_augHom_le_comap (H : Subgroup G) (g : G) :
    LinearMap.ker (augHom H).hom.toLinearMap ≤
      (LinearMap.ker (augHom H).hom.toLinearMap).comap ((indZ H).ρ g) := fun r hr ↦ by
  rw [Submodule.mem_comap, LinearMap.mem_ker]; have hhr : (augHom H).hom r = 0 := hr
  change (augHom H).hom ((indZ H).ρ g r) = 0; rw [Rep.hom_comm_apply (augHom H) g r, hhr, map_zero]
/-- The augmentation ideal $I = \ker(\varepsilon : R \to \mathbb{Z})$. -/
noncomputable def augIdealRep (H : Subgroup G) : Rep.{0} ℤ G :=
  Rep.subrepresentation (indZ H) (LinearMap.ker (augHom H).hom.toLinearMap) (ker_augHom_le_comap H)
/-- The canonical inclusion $j : I \hookrightarrow R$ of the augmentation ideal. -/
noncomputable def augKernelι (H : Subgroup G) : augIdealRep H ⟶ indZ H :=
  Rep.subtype (indZ H) (LinearMap.ker (augHom H).hom.toLinearMap) (ker_augHom_le_comap H)
/-- The inclusion `augKernelι H` is injective. -/
theorem augKernelι_injective (H : Subgroup G) : Function.Injective (augKernelι H).hom :=
  Subtype.coe_injective
@[reassoc (attr := simp)] theorem augKernelι_comp_augHom (H : Subgroup G) :
    augKernelι H ≫ augHom H = 0 :=
  Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ LinearMap.mem_ker.mp x.2
/-- The endomorphism $\tau - 1 : R \to R$. -/
@[expose] noncomputable def tauSubIdHom (H : Subgroup G) [H.Normal] (t : G) : indZ H ⟶ indZ H :=
  tauEnd H t - 𝟙 (indZ H)
@[reassoc (attr := simp)] theorem tauSubIdHom_comp_augHom (H : Subgroup G) [H.Normal] (t : G) :
    tauSubIdHom H t ≫ augHom H = 0 := by
  refine Rep.hom_ext <| IntertwiningMap.ext <| IndV.hom_ext _ _ fun x ↦ LinearMap.ext fun a ↦ ?_
  change (augHom H).hom ((tauEnd H t).hom (IndV.mk _ _ x a) - IndV.mk _ _ x a) = 0
  rw [map_sub, tauEnd_hom_mk, augHom_hom_mk, augHom_hom_mk, sub_self]
/-- The $G$-equivariant map $\pi : R \to I$ given by $\tau - 1$. -/
noncomputable def piProjHom (H : Subgroup G) [H.Normal] (t : G) : indZ H ⟶ augIdealRep H :=
  Rep.ofHom ⟨(tauSubIdHom H t).hom.toLinearMap.codRestrict _ fun r ↦ LinearMap.mem_ker.mpr
      (congrArg (fun f : indZ H ⟶ trivialG G ↦ f.hom r) (tauSubIdHom_comp_augHom H t)),
    fun g ↦ LinearMap.ext fun r ↦ Subtype.ext (Rep.hom_comm_apply (tauSubIdHom H t) g r)⟩
@[reassoc (attr := simp)] theorem piProjHom_comp_augKernelι (H : Subgroup G) [H.Normal] (t : G) :
    piProjHom H t ≫ augKernelι H = tauSubIdHom H t := by ext r; rfl

end RepresentationsAndMaps

/-! ## 2. Coordinate Equivalence `R ≃ₗ[ℤ] (G ⧸ H → ℤ)` and Exactness of `(I)` and `(II)` -/

section ExactSequences
variable {G : Type} [Group G]

private noncomputable def indZToFunAux {k : Type} [CommRing k] (H : Subgroup G) [H.Normal]
    [DecidableEq (G ⧸ H)] (ρ : Representation k H k) (hρ : ∀ h a, ρ h a = a) :
    IndV H.subtype ρ →ₗ[k] (G ⧸ H → k) :=
  let σ := Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ
  let φ : MonoidAlgebra k G →ₗ[k] (G ⧸ H → k) := Finsupp.lsum k (fun g : G ↦
    LinearMap.toSpanSingleton k (G ⧸ H → k) (Pi.single (g : G ⧸ H) (1 : k))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  Coinvariants.lift σ (TensorProduct.lift ((LinearMap.lsmul k (G ⧸ H → k)).flip.comp φ)) fun h ↦ by
    ext x a; have hq : ((h.1 * x : G) : G ⧸ H) = (x : G ⧸ H) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul]
    simp only [φ, σ, LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
    simp [hq, hρ]
private theorem indZToFunAux_mk {k : Type} [CommRing k] (H : Subgroup G) [H.Normal]
    [DecidableEq (G ⧸ H)] (ρ : Representation k H k) (hρ : ∀ h a, ρ h a = a) (x : G) (a : k) :
    indZToFunAux H ρ hρ (IndV.mk H.subtype ρ x a) = Pi.single (x : G ⧸ H) a := by
  ext q; dsimp only [indZToFunAux, IndV.mk]
  rw [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply, Coinvariants.lift_mk]
  simp [TensorProduct.lift.tmul, smul_eq_mul, Pi.single_apply]
private noncomputable def indZToFun (H : Subgroup G) [H.Normal] : (indZ H).V →ₗ[ℤ] (G ⧸ H → ℤ) :=
  let _ : DecidableEq (G ⧸ H) := fun u v ↦ Classical.propDecidable (u = v)
  (indZToFunAux H (trivialH H).ρ (fun _ _ ↦ rfl)).toAddMonoidHom.toIntLinearMap
private theorem indZToFun_mk (H : Subgroup G) [H.Normal] [d : DecidableEq (G ⧸ H)] (x : G)
    (a : ℤ) : indZToFun H (IndV.mk H.subtype (trivialH H).ρ x a) = Pi.single (x : G ⧸ H) a := by
  obtain rfl : d = fun u v ↦ Classical.propDecidable (u = v) := Subsingleton.elim _ _
  exact @indZToFunAux_mk G _ ℤ _ H _ (fun u v ↦ Classical.propDecidable (u = v))
    (trivialH H).ρ (fun _ _ ↦ rfl) x a

/-- $\mathbb{Z}$-linear equivalence $R \simeq_{\mathbb{Z}} (G/H \to \mathbb{Z})$. -/
noncomputable def indZLinearEquiv (H : Subgroup G) [H.Normal] [Finite G] :
    (indZ H).V ≃ₗ[ℤ] (G ⧸ H → ℤ) :=
  let _ := Classical.propDecidable; let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let inv : (G ⧸ H → ℤ) →ₗ[ℤ] (indZ H).V :=
    { toFun := fun f ↦ ∑ q : G ⧸ H, IndV.mk H.subtype (trivialH H).ρ q.out (f q)
      map_add' := fun f g ↦ by simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← smul_eq_mul c (f q)]
        exact (IndV.mk H.subtype (trivialH H).ρ q.out).toAddMonoidHom.map_zsmul c (f q) }
  LinearEquiv.ofLinearMap (indZToFun H) inv
    (LinearMap.ext fun f ↦ funext fun q ↦ by
      change indZToFun H (∑ c : G ⧸ H, IndV.mk H.subtype _ c.out (f c)) q = f q
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q (fun c _ hc ↦ by
          rw [indZToFun_mk, QuotientGroup.out_eq', Pi.single_eq_of_ne (Ne.symm hc)]) (by simp),
        indZToFun_mk, QuotientGroup.out_eq', Pi.single_eq_same])
    (IndV.hom_ext _ _ fun x ↦ LinearMap.ext fun a ↦ by
      change inv (indZToFun H (IndV.mk H.subtype _ x a)) = IndV.mk H.subtype _ x a
      rw [indZToFun_mk]; simp only [inv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (x : G ⧸ H) (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, map_zero])
        (by simp), Pi.single_eq_same]
      have hx : (x : G ⧸ H).out * x⁻¹ ∈ H := by rw [← QuotientGroup.eq_one_iff,
        QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.mk_inv, mul_inv_cancel]
      simpa [mul_assoc] using indV_mk_mul_mem H hx x a)
/-- Evaluation of `indZLinearEquiv H` on an induced generator. -/
theorem indZLinearEquiv_mk (H : Subgroup G) [H.Normal] [Finite G] [DecidableEq (G ⧸ H)]
    (x : G) (a : ℤ) :
    indZLinearEquiv H (IndV.mk H.subtype (trivialH H).ρ x a) = Pi.single (x : G ⧸ H) a :=
  indZToFun_mk H x a
/-- Under `indZLinearEquiv H`, the augmentation $\varepsilon$ is the sum over $G/H$. -/
theorem augHom_eq_sum_indZLinearEquiv (H : Subgroup G) [H.Normal] [Finite G]
    [Fintype (G ⧸ H)] (r : indZ H) : (augHom H).hom r = ∑ q : G ⧸ H, indZLinearEquiv H r q := by
  classical
  let s : indZ H := ∑ q : G ⧸ H, IndV.mk H.subtype (trivialH H).ρ q.out (indZLinearEquiv H r q)
  have hs : s = r := (indZLinearEquiv H).injective <| funext fun q ↦ by
    simp only [s, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q (fun c _ hc ↦ by
        rw [indZLinearEquiv_mk, QuotientGroup.out_eq', Pi.single_eq_of_ne (Ne.symm hc)])
      (by simp), indZLinearEquiv_mk, QuotientGroup.out_eq', Pi.single_eq_same]
  conv_lhs => rw [← hs]
  exact (map_sum (augHom H).hom _ Finset.univ).trans (Finset.sum_congr rfl fun q _ ↦
    augHom_hom_mk H q.out _)
/-- Under `indZLinearEquiv H`, `tauEnd H t` shifts coordinates by `(t : G ⧸ H)`. -/
@[simp] theorem indZLinearEquiv_tauEnd (H : Subgroup G) [H.Normal] [Finite G] (t : G) (r : indZ H)
    (q : G ⧸ H) :
    indZLinearEquiv H ((tauEnd H t).hom r) q = indZLinearEquiv H r ((t : G ⧸ H) * q) := by
  classical
  have hlin : LinearMap.proj q ∘ₗ (indZLinearEquiv H).toLinearMap ∘ₗ (tauEnd H t).hom.toLinearMap =
      LinearMap.proj ((t : G ⧸ H) * q) ∘ₗ (indZLinearEquiv H).toLinearMap :=
    IndV.hom_ext _ _ fun x ↦ LinearMap.ext fun a ↦ by
      change indZLinearEquiv H ((tauEnd H t).hom (IndV.mk _ _ x a)) q =
        indZLinearEquiv H (IndV.mk _ _ x a) ((t : G ⧸ H) * q)
      rw [tauEnd_hom_mk, indZLinearEquiv_mk, indZLinearEquiv_mk, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv]
      by_cases h : q = (t : G ⧸ H)⁻¹ * (x : G ⧸ H)
      · rw [h, Pi.single_eq_same, mul_inv_cancel_left, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e ↦ h (by rw [← e, inv_mul_cancel_left])]
  exact LinearMap.congr_fun hlin r
/-- Under `indZLinearEquiv H`, `tauSubIdHom H t` acts by `f ↦ (q ↦ f (tH * q) - f q)`. -/
@[simp] theorem indZLinearEquiv_tauSubIdHom (H : Subgroup G) [H.Normal] [Finite G] (t : G)
    (r : indZ H) (q : G ⧸ H) :
    indZLinearEquiv H ((tauSubIdHom H t).hom r) q =
      indZLinearEquiv H r ((t : G ⧸ H) * q) - indZLinearEquiv H r q := by
  change indZLinearEquiv H ((tauEnd H t).hom r - r) q = _
  rw [map_sub, Pi.sub_apply, indZLinearEquiv_tauEnd]

/-- Short complex `(I)`: $0 \to I \xrightarrow{j} R \xrightarrow{\varepsilon} \mathbb{Z} \to 0$. -/
@[expose] noncomputable def shortComplexI (H : Subgroup G) : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (augKernelι H) (augHom H) (augKernelι_comp_augHom H)
/-- Exactness of sequence `(I)`. -/
theorem shortComplexI_shortExact (H : Subgroup G) : (shortComplexI H).ShortExact where
  exact := by
    rw [← (shortComplexI H).exact_map_iff_of_faithful (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)),
      ShortComplex.moduleCat_exact_iff]
    exact fun r hr ↦ ⟨⟨r, LinearMap.mem_ker.mpr hr⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective (augKernelι H)).mpr (augKernelι_injective H)
  epi_g := (Rep.epi_iff_surjective (augHom H)).mpr fun a ↦
    ⟨IndV.mk H.subtype (trivialH H).ρ 1 a, augHom_hom_mk H 1 a⟩

section SequenceII

/-- Under `indZLinearEquiv H`, `normHom H z` is the constant function `fun _ ↦ z`. -/
@[simp] theorem indZLinearEquiv_normHom [Finite G] (H : Subgroup G) [H.Normal] (z : ℤ)
    (q : G ⧸ H) : indZLinearEquiv H ((normHom H).hom z) q = z := by
  let _ := Classical.propDecidable; let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : DecidableRel (QuotientGroup.rightRel H) := fun _ _ ↦ Classical.propDecidable _
  let e : Quotient (QuotientGroup.rightRel H) ≃ G ⧸ H :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).trans (Equiv.inv (G ⧸ H))
  have hco : (Rep.indCoindIso.{0} (trivialH H)).inv.hom (((Rep.resCoindAdjunction.{0, 0} ℤ
      H.subtype).unit.app (trivialG G)).hom z) = Rep.coindToInd (trivialH H) _ :=
    LinearMap.congr_fun (Rep.indCoindIso_inv_hom_toLinearMap.{0} (trivialH H)) _
  rw [normHom_def, Rep.resIndAdjunction_unit_app, Rep.hom_comp, IntertwiningMap.comp_apply, hco,
    Rep.coindToInd_apply, map_sum, Finset.sum_apply]
  refine (Finset.sum_congr (g := fun c ↦ (Pi.single (e c) z : G ⧸ H → ℤ) q) rfl fun c _ ↦ by
    induction c using Quotient.inductionOn with
    | h g =>
      have he : e (Quotient.mk _ g) = (g : G ⧸ H) := by
        change ((g⁻¹ : G) : G ⧸ H)⁻¹ = _; rw [QuotientGroup.mk_inv, inv_inv]
      change indZLinearEquiv H (IndV.mk H.subtype _ g z) q = _
      rw [indZLinearEquiv_mk, he]).trans ?_
  let _ : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  convert (Fintype.sum_equiv e (fun c ↦ (Pi.single (e c) z : G ⧸ H → ℤ) q)
    (fun c ↦ (Pi.single c z : G ⧸ H → ℤ) q) (fun _ ↦ rfl)).trans _
  rw [Finset.sum_pi_single]; simp
@[reassoc (attr := simp)] theorem normHom_comp_piProjHom [Finite G] (H : Subgroup G) [H.Normal]
    (t : G) : normHom H ≫ piProjHom H t = 0 := by
  refine Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun z ↦ Subtype.ext ?_
  change (tauSubIdHom H t).hom ((normHom H).hom z) = 0
  apply (indZLinearEquiv H).injective; rw [map_zero]; ext q
  rw [indZLinearEquiv_tauSubIdHom, indZLinearEquiv_normHom, indZLinearEquiv_normHom, sub_self]; rfl
/-- Short complex `(II)`: $0 \to \mathbb{Z} \xrightarrow{\nu} R \xrightarrow{\pi} I \to 0$. -/
@[expose] noncomputable def shortComplexII [Finite G] (H : Subgroup G) [H.Normal] (t : G) :
    ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (normHom H) (piProjHom H t) (normHom_comp_piProjHom H t)
/-- Exactness of sequence `(II)`. -/
theorem shortComplexII_shortExact [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) : (shortComplexII H t).ShortExact where
  exact := by
    rw [← (shortComplexII H t).exact_map_iff_of_faithful
      (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)), ShortComplex.moduleCat_exact_iff]
    intro r hr; dsimp only [shortComplexII, ShortComplex.map_X₁, ShortComplex.map_X₂,
      ShortComplex.map_X₃, ShortComplex.map_f, ShortComplex.map_g, Rep.forget₂_moduleCat_obj,
      Rep.forget₂_moduleCat_map] at r hr ⊢
    have hstep (q : G ⧸ H) : indZLinearEquiv H r ((t : G ⧸ H) * q) = indZLinearEquiv H r q := by
      have h0 := congrArg (fun f ↦ f q) (congrArg (indZLinearEquiv H) (congrArg Subtype.val hr))
      change indZLinearEquiv H ((tauSubIdHom H t).hom r) q = indZLinearEquiv H 0 q at h0
      rwa [indZLinearEquiv_tauSubIdHom, map_zero, Pi.zero_apply, sub_eq_zero] at h0
    have hinv (q : G ⧸ H) : indZLinearEquiv H r ((t : G ⧸ H)⁻¹ * q) = indZLinearEquiv H r q := by
      simpa [mul_inv_cancel_left] using (hstep ((t : G ⧸ H)⁻¹ * q)).symm
    have hzpow (n : ℤ) : indZLinearEquiv H r ((t : G ⧸ H) ^ n) = indZLinearEquiv H r 1 := by
      induction n using Int.induction_on with
      | zero => simp | succ _ ih => rw [add_comm, zpow_add, zpow_one, hstep, ih]
      | pred _ ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, hinv, ih]
    refine ⟨indZLinearEquiv H r 1, (indZLinearEquiv H).injective (funext fun q ↦ ?_)⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top q)
    change indZLinearEquiv H ((normHom H).hom _) _ = _; rw [indZLinearEquiv_normHom, hzpow]
  mono_f := (Rep.mono_iff_injective (normHom H)).mpr fun z₁ z₂ hz ↦ by
    have hq := congrArg (fun f ↦ f (1 : G ⧸ H)) (congrArg (indZLinearEquiv H) hz)
    rwa [indZLinearEquiv_normHom, indZLinearEquiv_normHom] at hq
  epi_g := (Rep.epi_iff_surjective (piProjHom H t)).mpr fun ⟨y, hy⟩ ↦ by
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite _; set p := Nat.card (G ⧸ H)
    set τ : G ⧸ H := (t : G ⧸ H)
    have hord : orderOf τ = p := by
      rw [← Nat.card_zpowers, hgen, Nat.card_congr Subgroup.topEquiv.toEquiv]
    let eqv : Fin p ≃ G ⧸ H := Equiv.ofBijective (fun i : Fin p ↦ τ ^ i.1)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext
        ((hord ▸ pow_injOn_Iio_orderOf (x := τ)) i.isLt j.isLt hij),
        by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩)
    let f : G ⧸ H → ℤ := indZLinearEquiv H y
    have hsum : ∑ i : Fin p, f (eqv i) = 0 := by
      rw [Fintype.sum_equiv eqv _ f (fun _ ↦ rfl), ← augHom_eq_sum_indZLinearEquiv]
      exact LinearMap.mem_ker.mp hy
    let gFin : Fin p → ℤ := fun i ↦ ∑ j ∈ Finset.Iio i, f (eqv j)
    refine ⟨(indZLinearEquiv H).symm (gFin ∘ eqv.symm),
      Subtype.ext ((indZLinearEquiv H).injective (funext fun q ↦ ?_))⟩
    obtain ⟨i, rfl⟩ := eqv.surjective q
    change indZLinearEquiv H ((tauSubIdHom H t).hom ((indZLinearEquiv H).symm _)) _ = f (eqv i)
    rw [indZLinearEquiv_tauSubIdHom, LinearEquiv.apply_symm_apply]
    change gFin (eqv.symm (τ * eqv i)) - gFin (eqv.symm (eqv i)) = f (eqv i)
    rw [eqv.symm_apply_apply]
    by_cases hi : i.1 + 1 < p
    · have hmul : τ * eqv i = eqv ⟨i.1 + 1, hi⟩ := by simp [eqv, pow_succ']
      rw [hmul, eqv.symm_apply_apply]; dsimp only [gFin]
      rw [show Finset.Iio (⟨i.1 + 1, hi⟩ : Fin p) = insert i (Finset.Iio i) from
        Finset.ext fun j ↦ by simp [Fin.lt_def], Finset.sum_insert Finset.notMem_Iio_self]; ring
    · have hmul : τ * eqv i = eqv ⟨0, Nat.card_pos⟩ := by
        change τ * τ ^ i.1 = τ ^ 0
        rw [← pow_succ', (Nat.le_antisymm i.isLt (Nat.not_lt.mp hi) : i.1 + 1 = p), ← hord,
          pow_orderOf_eq_one, pow_zero]
      rw [show (Finset.univ : Finset (Fin p)) = insert i (Finset.Iio i) from Finset.ext fun j ↦
        by simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff]; omega,
        Finset.sum_insert Finset.notMem_Iio_self] at hsum
      have hzero : gFin ⟨0, Nat.card_pos⟩ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_Iio.mp hj) (Fin.not_lt_zero j)
      rw [hmul, eqv.symm_apply_apply, hzero]; dsimp only [gFin]; linarith
end SequenceII
end ExactSequences

/-! ## 3. Naturality of `schurMultiplierAddEquivH2` and Homology Identifications `(H1)`–`(H3)` -/
section HomologyIdentifications
/-- Functorial induced map $H_n(G, \varphi) : H_n(G, A) \to H_n(G, B)$. -/
@[expose] noncomputable def homMap {G : Type} [Group G] {A B : Rep.{0} ℤ G} (φ : A ⟶ B) (n : ℕ) :
    groupHomology A n ⟶ groupHomology B n := (groupHomology.functor ℤ G n).map φ
/-- Defining expression for `homMap`. -/
theorem homMap_def {G : Type} [Group G] {A B : Rep.{0} ℤ G} (φ : A ⟶ B) (n : ℕ) :
    homMap φ n = (groupHomology.functor ℤ G n).map φ := rfl

private lemma indIso_inv_comp_homMap {H G : Type} [Group H] [Group G] (f : H →* G)
    {A : Rep.{0} ℤ H} {B C : Rep.{0} ℤ G} (φ : A ⟶ Rep.res f B) (ψ : B ⟶ C) (n : ℕ) :
    groupHomology.map f φ n ≫ homMap ψ n =
      groupHomology.map f (Rep.ofHom ⟨ψ.hom.toLinearMap.comp φ.hom.toLinearMap, fun h ↦ by
        ext a; change ψ.hom (φ.hom (A.ρ h a)) = C.ρ (f h) (ψ.hom (φ.hom a))
        rw [Rep.hom_comm_apply φ h a]; exact Rep.hom_comm_apply ψ (f h) (φ.hom a)⟩) n := by
  have hψ : homMap ψ n = groupHomology.map (MonoidHom.id G)
      (Rep.ofHom ⟨ψ.hom.toLinearMap, fun g ↦ ψ.hom.2 g⟩ : B ⟶ Rep.res (MonoidHom.id G) C) n :=
    (groupHomology.functor_map (k := ℤ) (G := G) n ψ).trans (groupHomology.map_congr rfl rfl n)
  rw [hψ, ← groupHomology.map_comp]; exact groupHomology.map_congr rfl (by ext a; rfl) n
/-- Canonical compatibility morphism `Rep.trivial ℤ K ℤ ⟶ Rep.res f (Rep.trivial ℤ G ℤ)`. -/
@[expose] noncomputable def trivResHom {K G : Type} [Group K] [Group G] (f : K →* G) :
    Rep.trivial ℤ K ℤ ⟶ Rep.res f (Rep.trivial ℤ G ℤ) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
/-- Naturality of `Group.schurMultiplierAddEquivH2` with respect to $f : K \to^* G$. -/
theorem schurMultiplierAddEquivH2_naturality {K G : Type} [Group K] [Group G] (f : K →* G)
    (x : Group.SchurMultiplier K) :
    Group.schurMultiplierAddEquivH2 G (Group.SchurMultiplier.map f x) =
      (groupHomology.map f (trivResHom f) 2).hom (Group.schurMultiplierAddEquivH2 K x) := by
  obtain ⟨z, rfl⟩ := Group.SchurMultiplier.mk_surjective x
  rw [Group.SchurMultiplier.map_mk, Group.schurMultiplierAddEquivH2_mk,
    Group.schurMultiplierAddEquivH2_mk, groupHomology.H2π_comp_map_apply]
  congr 1; apply Subtype.ext
  change Group.barC₂Map f z.1 = (groupHomology.mapCycles₂ f (trivResHom f) _).1
  rw [groupHomology.coe_mapCycles₂, Group.barC₂Map_def]
  exact (LinearMap.congr_fun (Finsupp.mapRange.linearMap_id (α := G × G) (M := ℤ)) _).symm
/-- Identification $H_1(G, \mathbb{Z}) \simeq_{\mathbb{Z}} G^{\mathrm{ab}}$. -/
@[expose] noncomputable def h1GLinearEquiv (G : Type) [Group G] :
    groupHomology (trivialG G) 1 ≃ₗ[ℤ] Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (trivialG G)).toIntLinearEquiv.trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G)))
/-- Identification $H_1(H, \mathbb{Z}) \simeq_{\mathbb{Z}} H^{\mathrm{ab}}$ on `trivialH H`. -/
@[expose] noncomputable def h1HLinearEquiv {G : Type} [Group G] (H : Subgroup G) :
    groupHomology (trivialH H) 1 ≃ₗ[ℤ] Additive (Group.Abelianization H) :=
  (groupHomology.H1AddEquivOfIsTrivial (trivialH H)).toIntLinearEquiv.trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization H)))
private lemma rid_tensor_map {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N)
    (s : M ⊗[ℤ] ℤ) : TensorProduct.rid ℤ N
      (TensorProduct.map f (LinearMap.id : ℤ →ₗ[ℤ] ℤ) s) = f (TensorProduct.rid ℤ M s) := by
  induction s using TensorProduct.inductionOn <;> simp [*]

section ShapiroAndTransfer
variable {G : Type} [Group G]

/-- Shapiro isomorphism $H_2(G, R) \simeq+ M(H)$ for $R = \mathrm{Ind}_H^G \mathbb{Z}$. -/
noncomputable def h2IndZEquiv (H : Subgroup G) :
    groupHomology (indZ H) 2 ≃+ Group.SchurMultiplier H :=
  let _ := Classical.propDecidable
  ((groupHomology.indIso H (trivialH H) 2).toLinearEquiv.toAddEquiv.trans
    ((groupHomology.functor ℤ H 2).mapIso (trivialHIso H).symm).toLinearEquiv.toAddEquiv).trans
    (Group.schurMultiplierAddEquivH2 H).symm
/-- Under `h2IndZEquiv H`, $\varepsilon_*$ is `Group.SchurMultiplier.map H.subtype`. -/
theorem schurMultiplierAddEquivH2_map_augHom (H : Subgroup G) (y : groupHomology (indZ H) 2) :
    (Group.schurMultiplierAddEquivH2 G).symm ((homMap (augHom H) 2).hom y) =
      Group.SchurMultiplier.map H.subtype (h2IndZEquiv H y) := by
  classical
  obtain ⟨x, rfl⟩ := (h2IndZEquiv H).symm.surjective y; rw [AddEquiv.apply_symm_apply]
  have hcomp : groupHomology.map (MonoidHom.id H) (trivialHIso H).hom 2 ≫
      (groupHomology.indIso H (trivialH H) 2).inv ≫ homMap (augHom H) 2 =
      groupHomology.map H.subtype (trivResHom H.subtype) 2 := by
    rw [homMap_def, groupHomology.functor_map, augHom_def,
      TauCeti.groupHomology.indIso_inv_comp_map_counit, ← groupHomology.map_comp]
    exact groupHomology.map_congr rfl (by ext; rfl) 2
  have happly : (homMap (augHom H) 2).hom ((h2IndZEquiv H).symm x) =
      (groupHomology.map H.subtype (trivResHom H.subtype) 2).hom
        (Group.schurMultiplierAddEquivH2 H x) := congrArg (fun f :
      groupHomology (Rep.trivial ℤ H ℤ) 2 ⟶ groupHomology (trivialG G) 2 ↦
      f.hom (Group.schurMultiplierAddEquivH2 H x)) hcomp
  rw [happly, ← schurMultiplierAddEquivH2_naturality H.subtype x, AddEquiv.symm_apply_apply]

/-- Shapiro $\mathbb{Z}$-linear isomorphism $H_1(G, R) \simeq_{\mathbb{Z}} H^{\mathrm{ab}}$. -/
@[expose] noncomputable def h1IndZLinearEquiv (H : Subgroup G) :
    groupHomology (indZ H) 1 ≃ₗ[ℤ] Additive (Group.Abelianization H) :=
  let _ := Classical.propDecidable
  (groupHomology.indIso H (trivialH H) 1).toLinearEquiv.trans (h1HLinearEquiv H)
/-- $\mathbb{Z}$-linear Verlagerung $G^{\mathrm{ab}} \to_{\mathbb{Z}} H^{\mathrm{ab}}$. -/
@[expose] noncomputable def verLinHom (H : Subgroup G) [H.FiniteIndex] :
    Additive (Group.Abelianization G) →ₗ[ℤ] Additive (Group.Abelianization H) :=
  (Group.Abelianization.lift
    (Group.Abelianization.of : H →* Group.Abelianization H).transfer).toAdditive.toIntLinearMap
@[simp] theorem verLinHom_of (H : Subgroup G) [H.FiniteIndex] (g : G) :
    verLinHom H (Additive.ofMul (Group.Abelianization.of g)) =
      Additive.ofMul ((Group.Abelianization.of : H →* Group.Abelianization H).transfer g) := by
  simp [verLinHom]

private lemma normHom_congr (H : Subgroup G) [H.FiniteIndex]
    [d : DecidableRel (QuotientGroup.rightRel H)] :
    normHom H = (Rep.resIndAdjunction.{0, 0, 0} ℤ H).unit.app (trivialG G) := by
  rw [normHom_def]; exact congrArg (fun dec : DecidableRel (QuotientGroup.rightRel H) ↦
    let _ := dec; (Rep.resIndAdjunction.{0, 0, 0} ℤ H).unit.app (trivialG G))
    (Subsingleton.elim _ d)
private lemma map_normHom_comp_indIso_hom (H : Subgroup G) [H.FiniteIndex] (n : ℕ) :
    let _ := Classical.propDecidable
    homMap (normHom H) n ≫ (groupHomology.indIso H (trivialH H) n).hom =
      TauCeti.groupHomology.transfer (trivialG G) H n := by
  classical
  have h1 := TauCeti.groupHomology.transfer_comp_indIso_inv (trivialG G) H n
  rw [← normHom_congr H] at h1
  exact ((Iso.comp_inv_eq (groupHomology.indIso H (trivialH H) n)).mp h1).symm
/-- Under `h1GLinearEquiv G` and `h1IndZLinearEquiv H`, $\nu_*$ is `verLinHom H`. -/
theorem h1IndZLinearEquiv_map_normHom (H : Subgroup G) [H.FiniteIndex]
    (x : groupHomology (trivialG G) 1) :
    h1IndZLinearEquiv H ((homMap (normHom H) 1).hom x) = verLinHom H (h1GLinearEquiv G x) := by
  let _ := Classical.propDecidable
  have happly : (groupHomology.indIso H (trivialH H) 1).hom.hom ((homMap (normHom H) 1).hom x) =
      (TauCeti.groupHomology.transfer (trivialG G) H 1).hom x := by
    simpa [ModuleCat.hom_comp] using congrArg
      (fun f : groupHomology (trivialG G) 1 ⟶ _ ↦ f.hom x) (map_normHom_comp_indIso_hom H 1)
  change h1HLinearEquiv H ((groupHomology.indIso H (trivialH H) 1).hom.hom _) = _
  rw [happly]; change TensorProduct.rid ℤ _ (groupHomology.H1AddEquivOfIsTrivial (trivialH H)
    ((TauCeti.groupHomology.transfer (trivialG G) H 1).hom x)) = _
  rw [TauCeti.groupHomology.H1AddEquivOfIsTrivial_transfer]; exact rid_tensor_map (verLinHom H) _
/-- In degree $0$, $\nu_* : H_0(G, \mathbb{Z}) \to H_0(G, R)$ is multiplication by $|G/H|$. -/
theorem h0_map_normHom_mul_card [Finite G] (H : Subgroup G) (z : ℤ) :
    (groupHomology.H0IsoOfIsTrivial (trivialH H)).hom.hom
        ((groupHomology.indIso H (trivialH H) 0).hom.hom ((homMap (normHom H) 0).hom
          ((groupHomology.H0IsoOfIsTrivial (trivialG G)).inv.hom z))) =
      (Nat.card (G ⧸ H) : ℤ) * z := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let isoG := groupHomology.H0IsoOfIsTrivial (trivialG G)
  let isoH := groupHomology.H0IsoOfIsTrivial (trivialH H)
  have happly : (groupHomology.indIso H (trivialH H) 0).hom.hom
      ((homMap (normHom H) 0).hom (isoG.inv.hom z)) =
      (TauCeti.groupHomology.transfer (trivialG G) H 0).hom (groupHomology.H0π (trivialG G) z) := by
    simpa [isoG, ModuleCat.hom_comp, groupHomology.H0IsoOfIsTrivial_inv_eq_π] using congrArg
      (fun f : groupHomology (trivialG G) 0 ⟶ _ ↦ f.hom (isoG.inv.hom z))
      (map_normHom_comp_indIso_hom H 0)
  rw [happly, TauCeti.groupHomology.transfer_zero_H0π]
  have hrel : Representation.relTransfer (trivialG G).ρ H z = Nat.card (G ⧸ H) • z := by
    rw [Representation.relTransfer_apply]; simp [Finset.sum_const, Nat.card_eq_fintype_card]
  rw [hrel, ← groupHomology.H0IsoOfIsTrivial_inv_eq_π (A := trivialH H)]
  change (isoH.inv ≫ isoH.hom).hom _ = _
  rw [Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply, nsmul_eq_mul]
/-- The degree-$0$ norm map $\nu_* : H_0(G, \mathbb{Z}) \to H_0(G, R)$ is a monomorphism. -/
theorem mono_map_normHom_zero [Finite G] (H : Subgroup G) : Mono (homMap (normHom H) 0) := by
  classical
  let isoG := groupHomology.H0IsoOfIsTrivial (trivialG G)
  rw [ModuleCat.mono_iff_injective]; intro z₁ z₂ hz
  apply (ModuleCat.mono_iff_injective isoG.hom).1 inferInstance
  apply mul_right_injective₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G ⧸ H)).ne'); dsimp only
  rw [← h0_map_normHom_mul_card H _, ← h0_map_normHom_mul_card H _]
  have hw (z : groupHomology (trivialG G) 0) : isoG.inv.hom (isoG.hom.hom z) = z :=
    congrArg (fun f : groupHomology (trivialG G) 0 ⟶ _ ↦ f.hom z) isoG.hom_inv_id
  rw [hw z₁, hw z₂, hz]

/-- Conjugation $\bar h \mapsto \overline{t^{-1} h t}$ on $H^{\mathrm{ab}}$. -/
@[expose] noncomputable def tauLinEnd (H : Subgroup G) [H.Normal] (t : G) :
    Additive (Group.Abelianization H) →ₗ[ℤ] Additive (Group.Abelianization H) :=
  (Group.Abelianization.map (groupHomology.normalConjHom H t⁻¹)).toAdditive.toIntLinearMap
/-- Endomorphism $\tau - 1$ on `Additive (Abelianization H)`. -/
@[expose] noncomputable def tauSubIdLinEnd (H : Subgroup G) [H.Normal] (t : G) :
    Additive (Group.Abelianization H) →ₗ[ℤ] Additive (Group.Abelianization H) :=
      tauLinEnd H t - LinearMap.id
@[simp] theorem tauLinEnd_of (H : Subgroup G) [H.Normal] (t : G) (h : H) :
    tauLinEnd H t (Additive.ofMul (Group.Abelianization.of h)) =
      Additive.ofMul (Group.Abelianization.of (groupHomology.normalConjHom H t⁻¹ h)) := rfl
/-- Through Shapiro's isomorphism, `tauEnd H t` corresponds to conjugation by $t^{-1}$. -/
theorem indIso_inv_comp_map_tauEnd (H : Subgroup G) [H.Normal] (t : G) (n : ℕ) :
    (groupHomology.indIso H (trivialH H) n).inv ≫ homMap (tauEnd H t) n =
      groupHomology.conjActMap (trivialG G) H t⁻¹ n ≫
        (groupHomology.indIso H (trivialH H) n).inv := by
  classical
  let η := (Rep.indResAdjunction.{0, 0, 0, 0} ℤ H.subtype).unit.app (trivialH H)
  rw [TauCeti.groupHomology.indIso_inv, indIso_inv_comp_homMap]
  have hR : groupHomology.conjActMap (trivialG G) H t⁻¹ n ≫ groupHomology.map H.subtype η n =
      groupHomology.map (H.subtype.comp (groupHomology.normalConjHom H t⁻¹))
        (groupHomology.normalConjResHom (trivialG G) H t⁻¹ ≫
          (Rep.resFunctor (groupHomology.normalConjHom H t⁻¹)).map η) n := by
    rw [groupHomology.conjActMap_def]; exact (groupHomology.map_comp _ _ _ _ n).symm
  rw [hR]; refine groupHomology.map_eq_of_conj (h := t) (fun x ↦ by simp [mul_assoc]) (fun a ↦ ?_) n
  have hunit (b : ℤ) : η.hom b = IndV.mk H.subtype (trivialH H).ρ 1 b := by
    simp [η, Rep.indResAdjunction, Rep.indResHomEquiv]
  change (tauEnd H t).hom (η.hom a) =
    (indZ H).ρ t (η.hom ((groupHomology.normalConjResHom (trivialG G) H t⁻¹).hom a))
  rw [hunit a, groupHomology.normalConjResHom_hom_apply, Rep.trivial_ρ_apply, hunit a,
    tauEnd_hom_mk, Representation.ind_mk, mul_one, one_mul]
/-- Under `h1IndZLinearEquiv H`, `tauEnd H t` on $H_1(G, R)$ is `tauLinEnd H t`. -/
theorem h1IndZLinearEquiv_map_tauEnd (H : Subgroup G) [H.Normal] (t : G)
    (y : groupHomology (indZ H) 1) :
    h1IndZLinearEquiv H ((homMap (tauEnd H t) 1).hom y) =
      tauLinEnd H t (h1IndZLinearEquiv H y) := by
  classical
  let iso := groupHomology.indIso H (trivialH H) 1
  obtain ⟨z, rfl⟩ := iso.symm.toLinearEquiv.surjective y
  have h1 : (homMap (tauEnd H t) 1).hom (iso.inv.hom z) =
      iso.inv.hom ((groupHomology.conjActMap (trivialG G) H t⁻¹ 1).hom z) := by
    simpa [ModuleCat.hom_comp] using congrArg
      (fun f : groupHomology (trivialH H) 1 ⟶ _ ↦ f.hom z) (indIso_inv_comp_map_tauEnd H t 1)
  have hcanc (w : groupHomology (trivialH H) 1) : iso.hom.hom (iso.inv.hom w) = w :=
    congrArg (fun f : groupHomology (trivialH H) 1 ⟶ _ ↦ f.hom w) iso.inv_hom_id
  change h1HLinearEquiv H (iso.hom.hom ((homMap (tauEnd H t) 1).hom (iso.inv.hom z))) =
    tauLinEnd H t (h1HLinearEquiv H (iso.hom.hom (iso.inv.hom z)))
  rw [h1, hcanc, hcanc]; change TensorProduct.rid ℤ _ (groupHomology.H1AddEquivOfIsTrivial
    (trivialH H) ((groupHomology.conjActMap (trivialG G) H t⁻¹ 1).hom z)) = _
  rw [groupHomology.H1AddEquivOfIsTrivial_conjActMap]; exact rid_tensor_map (tauLinEnd H t) _
/-- Under `h1IndZLinearEquiv H`, `tauSubIdHom H t` on $H_1(G, R)$ is `tauSubIdLinEnd H t`. -/
theorem h1IndZLinearEquiv_map_tauSubIdHom (H : Subgroup G) [H.Normal] (t : G)
    (y : groupHomology (indZ H) 1) :
    h1IndZLinearEquiv H ((homMap (tauSubIdHom H t) 1).hom y) =
      tauSubIdLinEnd H t (h1IndZLinearEquiv H y) := by
  have hm : homMap (tauEnd H t - 𝟙 (indZ H)) 1 = homMap (tauEnd H t) 1 - homMap (𝟙 (indZ H)) 1 :=
    (congrArg (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1).map
      (Functor.map_sub (F := groupHomology.chainsFunctor ℤ G))).trans (Functor.map_sub
        (F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 1))
  have hsub : homMap (tauSubIdHom H t) 1 = homMap (tauEnd H t) 1 - 𝟙 (groupHomology (indZ H) 1) :=
    by rw [tauSubIdHom, hm]; congr 1; exact (groupHomology.functor ℤ G 1).map_id (indZ H)
  rw [hsub, ModuleCat.hom_sub, LinearMap.sub_apply, map_sub, h1IndZLinearEquiv_map_tauEnd]; rfl

end ShapiroAndTransfer
end HomologyIdentifications

/-! ## 4. Exact-Sequence Summaries for `(I)`, `(II)`, and the Snake Diagram -/

section ExactSequenceSummaries
variable {G : Type} [Group G]

private noncomputable def deltaI (H : Subgroup G) :
    groupHomology (trivialG G) 2 ⟶ groupHomology (augIdealRep H) 1 :=
  groupHomology.δ (shortComplexI_shortExact H) 2 1 rfl
/-- Connecting homomorphism $\partial : M(G) \to H_1(G, I)$ of sequence `(I)`. -/
noncomputable def schurDelta (H : Subgroup G) :
    Group.SchurMultiplier G →ₗ[ℤ] groupHomology (augIdealRep H) 1 :=
  (deltaI H).hom ∘ₗ (Group.schurMultiplierAddEquivH2 G).toIntLinearEquiv.toLinearMap
/-- The map $j_* : H_1(G, I) \to H^{\mathrm{ab}}$ read through `h1IndZLinearEquiv H`. -/
noncomputable def jStarH1 (H : Subgroup G) :
    groupHomology (augIdealRep H) 1 →ₗ[ℤ] Additive (Group.Abelianization H) :=
  (h1IndZLinearEquiv H).toLinearMap ∘ₗ (homMap (augKernelι H) 1).hom
/-- The map $\pi_* : H^{\mathrm{ab}} \to H_1(G, I)$ read through `h1IndZLinearEquiv H`. -/
noncomputable def piStarH1 (H : Subgroup G) [H.Normal] (t : G) :
    Additive (Group.Abelianization H) →ₗ[ℤ] groupHomology (augIdealRep H) 1 :=
  (homMap (piProjHom H t) 1).hom ∘ₗ (h1IndZLinearEquiv H).symm.toLinearMap

/-- Exactness of `(I)` at $M(G)$: $\mathrm{im}(M(H) \to M(G)) = \ker(\partial)$. -/
theorem range_schurMultiplier_map_eq_ker_schurDelta (H : Subgroup G) :
    LinearMap.range (Group.SchurMultiplier.map H.subtype) = LinearMap.ker (schurDelta H) := by
  have hex : LinearMap.range (homMap (augHom H) 2).hom = LinearMap.ker (deltaI H).hom :=
    (groupHomology.mapShortComplex₃_exact (shortComplexI_shortExact H) (i := 2) (j := 1)
      rfl).moduleCat_range_eq_ker
  ext x; rw [LinearMap.mem_ker, schurDelta, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change x ∈ LinearMap.range (Group.SchurMultiplier.map H.subtype) ↔
    (deltaI H).hom (Group.schurMultiplierAddEquivH2 G x) = 0
  rw [← LinearMap.mem_ker, ← hex, LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨(h2IndZEquiv H).symm a, (Group.schurMultiplierAddEquivH2 G).symm.injective
      (by rw [schurMultiplierAddEquivH2_map_augHom, AddEquiv.apply_symm_apply, ha,
        AddEquiv.symm_apply_apply])⟩,
    fun ⟨y, hy⟩ ↦ ⟨h2IndZEquiv H y, by
      rw [← schurMultiplierAddEquivH2_map_augHom, hy, AddEquiv.symm_apply_apply]⟩⟩
/-- Exactness of `(I)` at $H_1(G, I)$: $\mathrm{im}(\partial) = \ker(j_*)$. -/
theorem range_schurDelta_eq_ker_jStarH1 (H : Subgroup G) :
    LinearMap.range (schurDelta H) = LinearMap.ker (jStarH1 H) := by
  have hex : LinearMap.range (deltaI H).hom = LinearMap.ker (homMap (augKernelι H) 1).hom :=
    (groupHomology.mapShortComplex₁_exact (shortComplexI_shortExact H) (i := 2) (j := 1)
      rfl).moduleCat_range_eq_ker
  ext z; refine Iff.trans (b := z ∈ LinearMap.range (deltaI H).hom) ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨(Group.schurMultiplierAddEquivH2 G).symm y, by simp [schurDelta, hy]⟩⟩ ?_
  rw [hex]; simp [jStarH1]

/-- Isomorphism $\mathrm{coker}(M(H) \to M(G)) \simeq+ \ker(j_*)$ from `(I)`. -/
noncomputable def cokerSchurInclusionEquiv (H : Subgroup G) :
    (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) ≃+
      LinearMap.ker (jStarH1 H) :=
  let ψ : (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) →+
      LinearMap.ker (jStarH1 H) :=
    QuotientAddGroup.lift (LinearMap.range (Group.SchurMultiplier.map H.subtype)).toAddSubgroup
      { toFun := fun x ↦ ⟨schurDelta H x,
          (range_schurDelta_eq_ker_jStarH1 H) ▸ LinearMap.mem_range_self _ x⟩
        map_zero' := Subtype.ext (map_zero (schurDelta H))
        map_add' := fun x y ↦ Subtype.ext (map_add (schurDelta H) x y) }
      fun x hx ↦ Subtype.ext (LinearMap.mem_ker.mp
        ((range_schurMultiplier_map_eq_ker_schurDelta H) ▸ hx))
  AddEquiv.ofBijective ψ ⟨(injective_iff_map_eq_zero ψ).mpr fun q hq ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hx : schurDelta H x = 0 := congrArg Subtype.val hq
      rwa [Submodule.Quotient.mk_eq_zero, range_schurMultiplier_map_eq_ker_schurDelta],
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx⟩ : y ∈ LinearMap.range (schurDelta H) :=
        (range_schurDelta_eq_ker_jStarH1 H) ▸ hy
      exact ⟨Submodule.Quotient.mk x, Subtype.ext hx⟩⟩
/-- Linear isomorphism $\mathrm{coker}(M(H) \to M(G)) \simeq_{\mathbb{Z}} \ker(j_*)$ from `(I)`. -/
noncomputable def cokerSchurInclusionLinearEquiv (H : Subgroup G) :
    (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) ≃ₗ[ℤ]
      LinearMap.ker (jStarH1 H) := (cokerSchurInclusionEquiv H).toIntLinearEquiv

/-- The connecting map $\partial' : H_1(G, I) \to H_0(G, \mathbb{Z})$ of `(II)` is zero. -/
theorem deltaII_eq_zero [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    groupHomology.δ (shortComplexII_shortExact H t hgen) 1 0 rfl = 0 := by
  let δ := groupHomology.δ (shortComplexII_shortExact H t hgen) 1 0 rfl
  have hex : LinearMap.range δ.hom = LinearMap.ker (homMap (normHom H) 0).hom :=
    (groupHomology.mapShortComplex₁_exact (shortComplexII_shortExact H t hgen) (i := 1) (j := 0)
      rfl).moduleCat_range_eq_ker
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  have hy' : δ.hom y ∈ LinearMap.range δ.hom := ⟨y, rfl⟩
  rw [hex] at hy'; have hy : (homMap (normHom H) 0).hom (δ.hom y) = 0 := hy'
  exact (ModuleCat.mono_iff_injective (homMap (normHom H) 0)).mp (mono_map_normHom_zero H)
    (hy.trans (map_zero _).symm)
/-- Exactness of `(II)` at $H_1(G, I)$: $\pi_* : H^{\mathrm{ab}} \to H_1(G, I)$ is surjective. -/
theorem piStarH1_surjective [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) : Function.Surjective (piStarH1 H t) := by
  have hex : LinearMap.range (homMap (piProjHom H t) 1).hom =
      LinearMap.ker (groupHomology.δ (shortComplexII_shortExact H t hgen) 1 0 rfl).hom :=
    (groupHomology.mapShortComplex₃_exact (shortComplexII_shortExact H t hgen) (i := 1) (j := 0)
      rfl).moduleCat_range_eq_ker
  rw [deltaII_eq_zero H t hgen, ModuleCat.hom_zero, LinearMap.ker_zero] at hex
  intro y; obtain ⟨z, hz⟩ : y ∈ LinearMap.range (homMap (piProjHom H t) 1).hom := hex.symm ▸ trivial
  exact ⟨h1IndZLinearEquiv H z, by dsimp [piStarH1]; rw [LinearEquiv.symm_apply_apply, hz]⟩
/-- Exactness of `(II)` at $H^{\mathrm{ab}}$: $\mathrm{im}(\mathrm{Ver}) = \ker(\pi_*)$. -/
theorem range_verLinHom_eq_ker_piStarH1 [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    LinearMap.range (verLinHom H) = LinearMap.ker (piStarH1 H t) := by
  have hex : LinearMap.range (homMap (normHom H) 1).hom =
      LinearMap.ker (homMap (piProjHom H t) 1).hom :=
    (groupHomology.mapShortComplex₂_exact (shortComplexII_shortExact H t hgen)
      1).moduleCat_range_eq_ker
  ext a; rw [LinearMap.mem_ker, piStarH1, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change _ ↔ (homMap (piProjHom H t) 1).hom ((h1IndZLinearEquiv H).symm a) = 0
  rw [← LinearMap.mem_ker, ← hex, LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(h1GLinearEquiv G).symm g, (h1IndZLinearEquiv H).injective (by
      simp only [h1IndZLinearEquiv_map_normHom, LinearEquiv.apply_symm_apply, hg])⟩,
    fun ⟨x, hx⟩ ↦ ⟨h1GLinearEquiv G x,
      by rw [← h1IndZLinearEquiv_map_normHom, hx, LinearEquiv.apply_symm_apply]⟩⟩
/-- Linear equiv $H^{\mathrm{ab}} / \mathrm{Ver}(G^{\mathrm{ab}}) \simeq_{\mathbb{Z}} H_1(G, I)$. -/
noncomputable def abHQuotVerLinearEquivH1AugIdeal [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    (Additive (Group.Abelianization H) ⧸ LinearMap.range (verLinHom H)) ≃ₗ[ℤ]
      groupHomology (augIdealRep H) 1 :=
  (Submodule.quotEquivOfEq _ _ (range_verLinHom_eq_ker_piStarH1 H t hgen)).trans
    ((piStarH1 H t).quotKerEquivOfSurjective (piStarH1_surjective H t hgen))
/-- Additive isomorphism $H^{\mathrm{ab}} / \mathrm{Ver}(G^{\mathrm{ab}}) \simeq+ H_1(G, I)$. -/
noncomputable def abHQuotVerAddEquivH1AugIdeal [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    (Additive (Group.Abelianization H) ⧸ LinearMap.range (verLinHom H)) ≃+
      groupHomology (augIdealRep H) 1 := (abHQuotVerLinearEquivH1AugIdeal H t hgen).toAddEquiv

/-- Compatibility of the diagram in `(I)` and `(II)`: $j_* \circ \pi_* = \tau - 1$. -/
theorem jStarH1_comp_piStarH1 (H : Subgroup G) [H.Normal] (t : G) :
    jStarH1 H ∘ₗ piStarH1 H t = tauSubIdLinEnd H t := by
  refine LinearMap.ext fun a ↦ ?_
  change (h1IndZLinearEquiv H) ((homMap (piProjHom H t) 1 ≫ homMap (augKernelι H) 1).hom
      ((h1IndZLinearEquiv H).symm a)) = _
  have hcomp : homMap (piProjHom H t) 1 ≫ homMap (augKernelι H) 1 =
      homMap (piProjHom H t ≫ augKernelι H) 1 := ((groupHomology.functor ℤ G 1).map_comp _ _).symm
  rw [hcomp, piProjHom_comp_augKernelι]
  have hτ := h1IndZLinearEquiv_map_tauSubIdHom H t ((h1IndZLinearEquiv H).symm a)
  rwa [LinearEquiv.apply_symm_apply] at hτ
/-- The image of the Verlagerung lies in $A^\tau = \ker(\tau - 1)$. -/
theorem verLinHom_mem_ker_tauSubId [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) (x : Additive (Group.Abelianization G)) :
    verLinHom H x ∈ LinearMap.ker (tauSubIdLinEnd H t) := by
  have hker : verLinHom H x ∈ LinearMap.ker (piStarH1 H t) :=
    (range_verLinHom_eq_ker_piStarH1 H t hgen) ▸ LinearMap.mem_range_self (verLinHom H) x
  rw [LinearMap.mem_ker, ← jStarH1_comp_piStarH1 H t, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hker, map_zero]
/-- The Verlagerung restricted in codomain to $A^\tau = \ker(\tau - 1)$. -/
noncomputable def verToTauFixed [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    Additive (Group.Abelianization G) →ₗ[ℤ] LinearMap.ker (tauSubIdLinEnd H t) :=
  (verLinHom H).codRestrict _ (verLinHom_mem_ker_tauSubId H t hgen)

/-- The snake-lemma map $A^\tau \to \mathrm{coker}(M(H) \to M(G))$. -/
noncomputable def tauFixedToCokerSchur (H : Subgroup G) [H.Normal] (t : G) :
    LinearMap.ker (tauSubIdLinEnd H t) →ₗ[ℤ]
      (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a ↦ (cokerSchurInclusionEquiv H).symm ⟨piStarH1 H t a.1, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, jStarH1_comp_piStarH1]
        exact LinearMap.mem_ker.mp a.2⟩
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add]; congr 1; apply Subtype.ext; simp }
/-- Surjectivity of `tauFixedToCokerSchur`. -/
theorem tauFixedToCokerSchur_surjective [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) : Function.Surjective (tauFixedToCokerSchur H t) := by
  intro q; let y := (cokerSchurInclusionEquiv H) q
  obtain ⟨a, ha⟩ := piStarH1_surjective H t hgen y.1
  have hker : a ∈ LinearMap.ker (tauSubIdLinEnd H t) := by
    rw [LinearMap.mem_ker, ← jStarH1_comp_piStarH1 H t, LinearMap.comp_apply, ha]
    exact LinearMap.mem_ker.mp y.2
  refine ⟨⟨a, hker⟩, (cokerSchurInclusionEquiv H).injective ?_⟩; simp [tauFixedToCokerSchur, y, ha]
/-- Exactness at $A^\tau$: $\mathrm{im}(\mathrm{Ver}) = \ker(A^\tau \to Q)$. -/
theorem range_verToTauFixed_eq_ker_tauFixedToCokerSchur [Finite G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    LinearMap.range (verToTauFixed H t hgen) = LinearMap.ker (tauFixedToCokerSchur H t) := by
  ext ⟨a, ha⟩; rw [LinearMap.mem_ker, LinearMap.mem_range]
  have hpi : tauFixedToCokerSchur H t ⟨a, ha⟩ = 0 ↔ piStarH1 H t a = 0 := by
    simp [tauFixedToCokerSchur, Subtype.ext_iff]
  rw [hpi, ← LinearMap.mem_ker, ← range_verLinHom_eq_ker_piStarH1 H t hgen, LinearMap.mem_range]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
/-- The kernel of `verToTauFixed` equals the kernel of `verLinHom H`. -/
theorem ker_verToTauFixed_eq_ker_verLinHom [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    LinearMap.ker (verToTauFixed H t hgen) = LinearMap.ker (verLinHom H) := by
  ext g; simp [verToTauFixed]

/-- Snake isomorphism $A^\tau / \mathrm{Ver}(G^{\mathrm{ab}}) \simeq_{\mathbb{Z}}
\mathrm{coker}(M(H) \to M(G))$. -/
noncomputable def tauFixedQuotVerLinearEquivCokerSchur [Finite G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    (LinearMap.ker (tauSubIdLinEnd H t) ⧸ LinearMap.range (verToTauFixed H t hgen)) ≃ₗ[ℤ]
      (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) :=
  (Submodule.quotEquivOfEq _ _ (range_verToTauFixed_eq_ker_tauFixedToCokerSchur H t hgen)).trans
    ((tauFixedToCokerSchur H t).quotKerEquivOfSurjective (tauFixedToCokerSchur_surjective H t hgen))
/-- Additive isomorphism $A^\tau / \mathrm{Ver}(G^{\mathrm{ab}}) \simeq+
\mathrm{coker}(M(H) \to M(G))$. -/
noncomputable def tauFixedQuotVerAddEquivCokerSchur [Finite G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    (LinearMap.ker (tauSubIdLinEnd H t) ⧸ LinearMap.range (verToTauFixed H t hgen)) ≃+
      (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) :=
  (tauFixedQuotVerLinearEquivCokerSchur H t hgen).toAddEquiv

end ExactSequenceSummaries
end Papers.arxiv_2610_38640
