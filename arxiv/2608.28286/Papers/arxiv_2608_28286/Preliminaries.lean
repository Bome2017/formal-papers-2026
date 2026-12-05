module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyabrata Mandal, "Norm Principles for
   ${\rm Go}(q)$ and ${\rm Spin}(q)$", arXiv:2608.28286, https://arxiv.org/abs/2608.28286, DOI:
   https://doi.org/10.64837/GSA.11.3.5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.Round
public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.FundamentalIdeal

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation

/-!
# Preliminaries for Norm Principles of $\mathrm{GO}(q)$ and $\mathrm{Spin}(q)$

This module formalizes Section 1 (the norm principle predicate and the field norm on units) and
Section 2 (Preliminaries) of Priyabrata Mandal, *"Norm Principles for ${\rm GO}(q)$ and
${\rm Spin}(q)$"* (`arXiv:2608.28286`), together with the Witt-ring characterization of the
canonical similarity factor group `QuadraticMap.similarityFactorGroup` ($G(q)$) and the product
sets $D^m(q)$ used in Section 3.

## Main declarations

* `Papers.arxiv_2608_28286.NormPrincipleHolds`: the norm principle inclusion
  $N_{K/F}(\phi_K(G(K))) \subseteq \phi(G(F))$ (Section 1, eq. (1)).
* `Papers.arxiv_2608_28286.fieldNormUnit`: the field norm homomorphism
  $N_{K/F} : K^\times \to F^\times$.
* `Papers.arxiv_2608_28286.mem_unitValueSet_iff_sq_mul`: Lemma 2.1.
* `Papers.arxiv_2608_28286.inv_mem_unitValueSet`, `Papers.arxiv_2608_28286.IsGroupForm`:
  Remark 2.2 on square-class cosets, inverses, and group forms.
* `Papers.arxiv_2608_28286.wittRing_rankOne_add_neg`: equation,
  $\langle a \rangle \perp \langle -a \rangle = 0$ in $W(F)$.
* `Papers.arxiv_2608_28286.wittRingEquivAnisotropic`: Theorem 2.4, the bijection between $W(F)$
  and isometry classes of anisotropic regular quadratic forms over $F$.
* `Papers.arxiv_2608_28286.square_le_similarityFactorGroup` and
  `Papers.arxiv_2608_28286.mem_similarityFactorGroup_iff_oneFoldPfister_mul_eq_zero`:
  properties of $G(q)$ (`QuadraticMap.similarityFactorGroup`) including the Witt-ring
  characterization $\langle 1, -\alpha \rangle \cdot [q] = 0 \in W(F)$.
* `Papers.arxiv_2608_28286.unitValueSetPow`: the $m$-fold product set $D^m(q) \subseteq F^\times$.
-/

public section

namespace Papers.arxiv_2608_28286

open TauCeti

/-! ### Section 1: Norm principle and field norm on units -/

/-- The norm principle for a pair of homomorphisms `φ_F : G_F →* T_F`, `φ_K : G_K →* T_K` with
respect to a norm homomorphism `N : T_K →* T_F`: the image `N (φ_K (G_K))` is contained in
`φ_F (G_F)` (`sn-article.tex:141-145`, eq. (1)). -/
def NormPrincipleHolds {G_F G_K T_F T_K : Type*}
    [Monoid G_F] [Monoid G_K] [Monoid T_F] [Monoid T_K]
    (φ_F : G_F →* T_F) (φ_K : G_K →* T_K) (N : T_K →* T_F) : Prop :=
  ∀ g : G_K, N (φ_K g) ∈ Set.range φ_F

lemma normPrincipleHolds_def {G_F G_K T_F T_K : Type*}
    [Monoid G_F] [Monoid G_K] [Monoid T_F] [Monoid T_K]
    (φ_F : G_F →* T_F) (φ_K : G_K →* T_K) (N : T_K →* T_F) :
    NormPrincipleHolds φ_F φ_K N = ∀ g : G_K, N (φ_K g) ∈ Set.range φ_F := by
  rfl

@[simp]
lemma normPrincipleHolds_iff {G_F G_K T_F T_K : Type*}
    [Monoid G_F] [Monoid G_K] [Monoid T_F] [Monoid T_K]
    (φ_F : G_F →* T_F) (φ_K : G_K →* T_K) (N : T_K →* T_F) :
    NormPrincipleHolds φ_F φ_K N ↔ ∀ g : G_K, N (φ_K g) ∈ Set.range φ_F := by
  rfl

theorem normPrincipleHolds_iff_image_subset {G_F G_K T_F T_K : Type*}
    [Monoid G_F] [Monoid G_K] [Monoid T_F] [Monoid T_K]
    (φ_F : G_F →* T_F) (φ_K : G_K →* T_K) (N : T_K →* T_F) :
    NormPrincipleHolds φ_F φ_K N ↔ N '' Set.range φ_K ⊆ Set.range φ_F := by
  constructor
  · rintro h _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact h g
  · intro h g
    exact h ⟨φ_K g, ⟨g, rfl⟩, rfl⟩

/-- The field norm homomorphism $N_{K/F} : K^\times \to F^\times$ induced by `Algebra.norm F`
(`sn-article.tex:129`). -/
noncomputable def fieldNormUnit (F K : Type*) [Field F] [Field K] [Algebra F K] : Kˣ →* Fˣ :=
  Units.map (Algebra.norm F (S := K))

lemma fieldNormUnit_def (F K : Type*) [Field F] [Field K] [Algebra F K] :
    fieldNormUnit F K = Units.map (Algebra.norm F (S := K)) := by
  rfl

@[simp]
theorem coe_fieldNormUnit {F K : Type*} [Field F] [Field K] [Algebra F K] (x : Kˣ) :
    ((fieldNormUnit F K x : Fˣ) : F) = Algebra.norm F (x : K) := by
  rfl

@[simp]
theorem fieldNormUnit_self (F : Type*) [Field F] (x : Fˣ) :
    fieldNormUnit F F x = x := by
  ext
  simp [Algebra.norm_self]

theorem fieldNormUnit_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (a : Fˣ) :
    fieldNormUnit F K (Units.map (algebraMap F K).toMonoidHom a) = a ^ Module.finrank F K := by
  ext
  simp [Algebra.norm_algebraMap]

theorem fieldNormUnit_trans {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [FiniteDimensional F E] [FiniteDimensional E K] (x : Kˣ) :
    fieldNormUnit F E (fieldNormUnit E K x) = fieldNormUnit F K x := by
  ext
  simpa using (Algebra.norm_norm (R := F) (S := E) (a := (x : K)))

/-! ### Section 2: Represented values $D(q)$, Lemma 2.1, and Remark 2.2 -/

/-- **Lemma 2.1** (, `sn-article.tex:228-234`):
For a quadratic space $(V, q)$ over $F$ and $\alpha, x \in F^\times$,
$x \in D(q)$ if and only if $\alpha^2 x \in D(q)$. -/
theorem mem_unitValueSet_iff_sq_mul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (α x : Fˣ) :
    x ∈ q.unitValueSet ↔ α ^ 2 * x ∈ q.unitValueSet := by
  constructor
  · intro hx
    rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff] at hx ⊢
    rcases hx with ⟨v, hv⟩
    refine ⟨(α : F) • v, ?_⟩
    rw [QuadraticMap.map_smul, smul_eq_mul, hv]
    simp [sq, mul_assoc]
  · intro hx
    rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff] at hx ⊢
    rcases hx with ⟨v, hv⟩
    refine ⟨((α⁻¹ : Fˣ) : F) • v, ?_⟩
    rw [QuadraticMap.map_smul, smul_eq_mul, hv]
    simp [sq, mul_assoc]

/-- **Remark 2.2** (`sn-article.tex:235-239`): every element in $D(q)$ has its inverse in $D(q)$,
since $x^{-1} = (x^{-1})^2 \cdot x$. -/
theorem inv_mem_unitValueSet {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} {x : Fˣ} (hx : x ∈ q.unitValueSet) :
    x⁻¹ ∈ q.unitValueSet := by
  have h : x⁻¹ = (x⁻¹) ^ 2 * x := by group
  rw [h]
  exact (mem_unitValueSet_iff_sq_mul q x⁻¹ x).mp hx

theorem inv_mem_unitValueSet_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (x : Fˣ) :
    x⁻¹ ∈ q.unitValueSet ↔ x ∈ q.unitValueSet :=
  ⟨fun h => by simpa using inv_mem_unitValueSet h, inv_mem_unitValueSet⟩

/-- **Remark 2.2** (`sn-article.tex:237`): $D(q)$ is a union of cosets of $F^{\times 2}$ in
$F^\times$. -/
theorem unitValueSet_eq_biUnion_squareCosets {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    q.unitValueSet = ⋃ x ∈ q.unitValueSet, (fun α : Fˣ => α ^ 2 * x) '' Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · intro hy
    exact ⟨y, hy, 1, by simp⟩
  · rintro ⟨x, hx, α, rfl⟩
    exact (mem_unitValueSet_iff_sq_mul q α x).mp hx

/-- A quadratic form $q$ over $F$ is a *group form* if $D(q)$ forms a subgroup of $F^\times$
(`sn-article.tex:237`, Remark 2.2). -/
def IsGroupForm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) : Prop :=
  ∃ H : Subgroup Fˣ, (H : Set Fˣ) = q.unitValueSet

lemma isGroupForm_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    IsGroupForm q = ∃ H : Subgroup Fˣ, (H : Set Fˣ) = q.unitValueSet := by
  rfl

@[simp]
lemma isGroupForm_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    IsGroupForm q ↔ ∃ H : Subgroup Fˣ, (H : Set Fˣ) = q.unitValueSet := by
  rfl

theorem isGroupForm_iff_nonempty_and_mul_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    IsGroupForm q ↔
      q.unitValueSet.Nonempty ∧
        ∀ ⦃a b : Fˣ⦄, a ∈ q.unitValueSet → b ∈ q.unitValueSet → a * b ∈ q.unitValueSet := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨⟨1, hH ▸ H.one_mem⟩, fun a b ha hb => ?_⟩
    rw [← hH] at ha hb ⊢
    exact H.mul_mem ha hb
  · rintro ⟨⟨x, hx⟩, hmul⟩
    have h1 : (1 : Fˣ) ∈ q.unitValueSet := by
      simpa using hmul hx (inv_mem_unitValueSet hx)
    refine ⟨{
      carrier := q.unitValueSet
      one_mem' := h1
      mul_mem' := fun ha hb => hmul ha hb
      inv_mem' := fun ha => inv_mem_unitValueSet ha
    }, rfl⟩

/-! ### Section 2: Witt ring and Theorem 2.4 -/

/-- Equation (, `sn-article.tex:296-298`):
for any $a \in F^\times$, $\langle a \rangle \perp \langle -a \rangle = 0$ in $W(F)$. -/
theorem wittRing_rankOne_add_neg {F : Type*} [Field F] [Invertible (2 : F)] (a : Fˣ) :
    wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩) +
      wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -a⟩) = 0 := by
  rw [wittClass_rankOne_neg, add_neg_cancel]

/-- Consequence of equation (, `sn-article.tex:299`):
$-\langle a \rangle = \langle -a \rangle$ in $W(F)$. -/
theorem neg_wittClass_rankOne {F : Type*} [Field F] [Invertible (2 : F)] (a : Fˣ) :
    -wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => a⟩) =
      wittClass (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -a⟩) :=
  (wittClass_rankOne_neg a).symm

/-- Every element of $W(F)$ is represented by a regular quadratic form class `[q]`
(`sn-article.tex:295-299`). -/
theorem wittRing_exists_eq_wittClass {F : Type*} [Field F] [Invertible (2 : F)] (z : WittRing F) :
    ∃ c : RegularFormClass F, z = wittClass c := by
  obtain ⟨c, hc⟩ := wittClass_surjective (K := F) z
  exact ⟨c, hc.symm⟩

/-- **Theorem 2.4** (`sn-article.tex:291-300`):
The elements of the Witt ring $W(F)$ are in one-to-one correspondence with the isometry classes
of all anisotropic regular quadratic forms over $F$. -/
noncomputable def wittRingEquivAnisotropic (F : Type*) [Field F] [Invertible (2 : F)] :
    WittRing F ≃ { c : RegularFormClass F // c.Anisotropic } :=
  (Equiv.ofBijective (fun c : { c : RegularFormClass F // c.Anisotropic } => wittClass c.1)
    ⟨fun c₁ c₂ h => Subtype.ext (eq_of_anisotropic_of_anisotropic_of_wittClass_eq c₁.2 c₂.2 h),
     fun z => by
      obtain ⟨c, rfl⟩ := wittRing_exists_eq_wittClass z
      exact ⟨⟨c.anisotropicPart, c.anisotropic_anisotropicPart⟩, wittClass_anisotropicPart c⟩⟩).symm

@[simp]
theorem wittRingEquivAnisotropic_symm_apply {F : Type*} [Field F] [Invertible (2 : F)]
    (c : { c : RegularFormClass F // c.Anisotropic }) :
    (wittRingEquivAnisotropic F).symm c = wittClass c.1 := by
  rfl

@[simp]
theorem wittRingEquivAnisotropic_wittClass {F : Type*} [Field F] [Invertible (2 : F)]
    (c : RegularFormClass F) :
    (wittRingEquivAnisotropic F (wittClass c)).1 = c.anisotropicPart := by
  have h : (wittRingEquivAnisotropic F).symm
      ⟨c.anisotropicPart, c.anisotropic_anisotropicPart⟩ = wittClass c :=
    wittClass_anisotropicPart c
  have h' := congrArg (wittRingEquivAnisotropic F) h
  rw [Equiv.apply_symm_apply] at h'
  exact congrArg Subtype.val h'.symm

theorem wittRingEquivAnisotropic_wittClass_of_anisotropic {F : Type*} [Field F]
    [Invertible (2 : F)] {c : RegularFormClass F} (hc : c.Anisotropic) :
    (wittRingEquivAnisotropic F (wittClass c)).1 = c := by
  rw [wittRingEquivAnisotropic_wittClass, RegularFormClass.anisotropicPart_eq_self hc]

/-! ### Section 3.1 preparation: Group of similarity factors $G(q)$ -/

/-- Every square lies in $G(q)$, i.e. $F^{\times 2} \subseteq G(q)$ (`sn-article.tex:353`). -/
theorem square_le_similarityFactorGroup {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    Subgroup.square Fˣ ≤ QuadraticMap.similarityFactorGroup q := by
  rintro _ ⟨α, rfl⟩
  simpa [sq] using QuadraticMap.sq_mem_similarityFactorGroup q α

private theorem smul_equivalent_of_equivalent {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W} (α : F) (h : q₁.Equivalent q₂) :
    (α • q₁).Equivalent (α • q₂) := by
  rcases h with ⟨e⟩
  refine ⟨{
    toLinearEquiv := e.toLinearEquiv
    map_app' := fun v => by
      simp [e.map_app]
  }⟩

private theorem nondegenerate_smul_unit {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {q : QuadraticForm F V} (hq : q.Nondegenerate) (α : Fˣ) :
    ((α : F) • q).Nondegenerate := by
  have hpol : ∀ v w : V,
      QuadraticMap.polar (((α : F) • q : QuadraticForm F V)) v w =
        (α : F) * QuadraticMap.polar q v w := fun v w => by
    simp only [QuadraticMap.polar, smul_apply, smul_eq_mul]
    ring
  have hker : LinearMap.ker ((α : F) • q).polarBilin = LinearMap.ker q.polarBilin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply,
      LinearMap.zero_apply, hpol]
    exact ⟨fun h w => (mul_eq_zero.mp (h w)).resolve_left α.ne_zero,
      fun h w => by simp [h w]⟩
  refine ⟨by rw [QuadraticMap.radical_smul α.isUnit q, hq.radical_eq_bot], ?_⟩
  rw [hker]
  exact hq.rank_rad_polar_le

private theorem formClass_smul_unit {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) (α : Fˣ) :
    formClass ((α : F) • q) (nondegenerate_smul_unit hq α) =
      Quotient.mk (regularFormSetoid F) ⟨1, fun _ => α⟩ * formClass q hq := by
  obtain ⟨p, hp⟩ := exists_presentedForm_equivalent q hq
  rw [formClass_mk q hq p hp]
  have hsmul : ((α : F) • q).Equivalent (presentedForm ⟨p.1, fun i => α * p.2 i⟩) := by
    refine (smul_equivalent_of_equivalent (α : F) hp).trans ⟨{
      toLinearEquiv := LinearEquiv.refl F (Fin p.1 → F)
      map_app' := fun x => by
        simp [presentedForm_apply, Finset.mul_sum, mul_assoc]
    }⟩
  rw [formClass_mk ((α : F) • q) (nondegenerate_smul_unit hq α) ⟨p.1, fun i => α * p.2 i⟩ hsmul]
  rw [RegularFormClass.mk_mul_mk]
  have hfst : (RegularFormPresentation.tmul ⟨1, fun _ => α⟩ p).1 = 1 * p.1 :=
    RegularFormPresentation.fst_tmul ⟨1, fun _ => α⟩ p
  let eIdx : Fin p.1 ≃ Fin (RegularFormPresentation.tmul ⟨1, fun _ => α⟩ p).1 :=
    ((Equiv.uniqueProd (Fin p.1) (Fin 1)).symm.trans
      (finProdFinEquiv (m := 1) (n := p.1))).trans (finCongr hfst.symm)
  have hprod : (presentedForm ⟨p.1, fun i => α * p.2 i⟩).Equivalent
      (presentedForm (RegularFormPresentation.tmul ⟨1, fun _ => α⟩ p)) := by
    refine ⟨{
      toLinearEquiv := LinearEquiv.funCongrLeft F F eIdx.symm
      map_app' := fun x => by
        simp only [presentedForm_apply]
        rw [← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hval : (RegularFormPresentation.tmul ⟨1, fun _ => α⟩ p).2 (eIdx i) = α * p.2 i := by
          simpa [eIdx] using
            RegularFormPresentation.tmul_apply ⟨1, fun _ => α⟩ p 0 i
        rw [hval]
        simp [LinearEquiv.funCongrLeft]
    }⟩
  exact (RegularFormClass.mk_eq_mk_iff).mpr hprod

/-- Witt-ring criterion for similarity factors (`sn-article.tex:373, 386`):
for a regular quadratic form $q$ over $F$ ($\mathrm{char}\,F \ne 2$) and $\alpha \in F^\times$,
$\alpha \in G(q)$ if and only if $\langle 1, -\alpha \rangle \otimes_F q = 0$ in $W(F)$. -/
theorem mem_similarityFactorGroup_iff_oneFoldPfister_mul_eq_zero
    {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) (α : Fˣ) :
    α ∈ QuadraticMap.similarityFactorGroup q ↔
      oneFoldPfisterClass α * wittClass (formClass q hq) = 0 := by
  rw [QuadraticMap.mem_similarityFactorGroup_iff]
  have hpf : oneFoldPfisterClass α * wittClass (formClass q hq) =
      wittClass (formClass q hq +
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -α⟩ * formClass q hq) := by
    rw [oneFoldPfisterClass_eq, add_mul, one_mul, map_add, map_mul]
  constructor
  · intro hα
    rw [hpf]
    have hsmul : Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -α⟩ * formClass q hq =
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -1⟩ * formClass q hq := by
      rw [← formClass_smul_unit q hq (-α), ← formClass_smul_unit q hq (-1), formClass_eq_iff]
      have h1 : ((-α : Fˣ) : F) • q = (-1 : F) • ((α : F) • q) := by
        ext v; simp
      have h2 : (((-1 : Fˣ) : F) • q) = (-1 : F) • q := by
        ext v; simp
      rw [h1, h2]
      exact smul_equivalent_of_equivalent (-1 : F) hα
    rw [hsmul, RegularFormClass.add_neg_one_mul, map_nsmul, wittClass_hyperbolicClass, smul_zero]
  · intro h0
    rw [hpf, wittClass_eq_zero_iff] at h0
    set c := formClass q hq +
      Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -α⟩ * formClass q hq with hc_def
    have hwitt : c = c.wittIndex • hyperbolicClass F := by
      simpa [h0] using c.wittDecomposition
    have hrank_c : c.rank = 2 * (formClass q hq).rank := by
      rw [hc_def, RegularFormClass.rank_add]
      have hr : RegularFormClass.rank
          (Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -α⟩ * formClass q hq) =
          (formClass q hq).rank := by
        rw [← formClass_smul_unit q hq (-α), rank_formClass, rank_formClass]
      rw [hr, two_mul]
    have hidx : c.wittIndex = (formClass q hq).rank := by
      have h1 : c.rank = 2 * c.wittIndex := by
        simpa [h0] using c.rank_eq_two_mul_wittIndex_add
      omega
    have heq : formClass q hq +
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -α⟩ * formClass q hq =
        formClass q hq +
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -1⟩ * formClass q hq := by
      rw [RegularFormClass.add_neg_one_mul, ← hidx, ← hwitt]
    have hcancel : Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -α⟩ * formClass q hq =
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ => -1⟩ * formClass q hq :=
      add_left_cancel heq
    rw [← formClass_smul_unit q hq (-α), ← formClass_smul_unit q hq (-1), formClass_eq_iff]
      at hcancel
    have hneg := smul_equivalent_of_equivalent (-1 : F) hcancel
    have hL : (-1 : F) • (((-α : Fˣ) : F) • q) = (α : F) • q := by
      ext v; simp
    have hR : (-1 : F) • (((-1 : Fˣ) : F) • q) = q := by
      ext v; simp
    rw [hL, hR] at hneg
    exact hneg

/-! ### Section 3.2 preparation: Product sets $D^m(q)$ -/

/-- The set $D^m(q) \subseteq F^\times$ of products of $m$ elements of $D(q)$
(`sn-article.tex:403, 407`). -/
def unitValueSetPow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (m : ℕ) : Set Fˣ :=
  { y : Fˣ | ∃ f : Fin m → Fˣ, (∀ i, f i ∈ q.unitValueSet) ∧ ∏ i, f i = y }

lemma unitValueSetPow_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (m : ℕ) :
    unitValueSetPow q m =
      { y : Fˣ | ∃ f : Fin m → Fˣ, (∀ i, f i ∈ q.unitValueSet) ∧ ∏ i, f i = y } := by
  rfl

@[simp]
lemma mem_unitValueSetPow_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (m : ℕ) (y : Fˣ) :
    y ∈ unitValueSetPow q m ↔ ∃ f : Fin m → Fˣ, (∀ i, f i ∈ q.unitValueSet) ∧ ∏ i, f i = y := by
  rfl

@[simp]
theorem unitValueSetPow_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    unitValueSetPow q 0 = {1} := by
  ext y
  simp only [mem_unitValueSetPow_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩

@[simp]
theorem unitValueSetPow_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) :
    unitValueSetPow q 1 = q.unitValueSet := by
  ext y
  simp only [mem_unitValueSetPow_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf 0
  · intro hy
    exact ⟨fun _ => y, fun _ => hy, by simp⟩

theorem mul_mem_unitValueSetPow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} {m n : ℕ} {x y : Fˣ}
    (hx : x ∈ unitValueSetPow q m) (hy : y ∈ unitValueSetPow q n) :
    x * y ∈ unitValueSetPow q (m + n) := by
  rcases hx with ⟨f, hf, rfl⟩
  rcases hy with ⟨g, hg, rfl⟩
  refine ⟨Fin.append f g,
    fun i => Fin.addCases (fun j => by simpa using hf j) (fun j => by simpa using hg j) i, ?_⟩
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem inv_mem_unitValueSetPow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} {m : ℕ} {y : Fˣ} (hy : y ∈ unitValueSetPow q m) :
    y⁻¹ ∈ unitValueSetPow q m := by
  rcases hy with ⟨f, hf, rfl⟩
  refine ⟨fun i => (f i)⁻¹, fun i => inv_mem_unitValueSet (hf i), ?_⟩
  simp

theorem inv_mem_unitValueSetPow_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (m : ℕ) (y : Fˣ) :
    y⁻¹ ∈ unitValueSetPow q m ↔ y ∈ unitValueSetPow q m :=
  ⟨fun h => by simpa using inv_mem_unitValueSetPow h, inv_mem_unitValueSetPow⟩

theorem unitValueSetPow_eq_of_equivalent {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W} (h : q₁.Equivalent q₂) (m : ℕ) :
    unitValueSetPow q₁ m = unitValueSetPow q₂ m := by
  ext y
  simp [mem_unitValueSetPow_iff, h.unitValueSet_eq]

/-- If $D(q)$ is nonempty, then every square $c^2 \in F^{\times 2}$ lies in $D^2(q)$
(`sn-article.tex:407-409`). -/
theorem sq_mem_unitValueSetPow_two {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hne : q.unitValueSet.Nonempty) (c : Fˣ) :
    c ^ 2 ∈ unitValueSetPow q 2 := by
  rcases hne with ⟨d, hd⟩
  have h1 : d ∈ unitValueSetPow q 1 := by simpa using hd
  have h2 : (c * d⁻¹) ^ 2 * d ∈ unitValueSetPow q 1 := by
    rw [unitValueSetPow_one]
    exact (mem_unitValueSet_iff_sq_mul q (c * d⁻¹) d).mp hd
  have hprod : d * ((c * d⁻¹) ^ 2 * d) = c ^ 2 := by
    ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    have hd0 : (d : F) ≠ 0 := d.ne_zero
    field_simp [hd0]
  simpa [hprod] using mul_mem_unitValueSetPow h1 h2

/-- If $D(q)$ is nonempty, then $c^{2m} \in D^{2m}(q)$ for every $c \in F^\times$ and $m \in \N$
(`sn-article.tex:409`). -/
theorem even_pow_mem_unitValueSetPow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hne : q.unitValueSet.Nonempty) (c : Fˣ) (m : ℕ) :
    c ^ (2 * m) ∈ unitValueSetPow q (2 * m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h2 : c ^ 2 ∈ unitValueSetPow q 2 := sq_mem_unitValueSetPow_two hne c
    have hmul := mul_mem_unitValueSetPow ih h2
    have hpow : c ^ (2 * k) * c ^ 2 = c ^ (2 * (k + 1)) := by
      rw [← pow_add]
      ring_nf
    have hdim : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [hpow, hdim] at hmul
    exact hmul

/-- If $D(q)$ is nonempty, then $1 \in D^{2m}(q)$ for all $m \in \mathbb{N}$. -/
theorem one_mem_unitValueSetPow_two_mul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hne : q.unitValueSet.Nonempty) (m : ℕ) :
    (1 : Fˣ) ∈ unitValueSetPow q (2 * m) := by
  simpa using even_pow_mem_unitValueSetPow hne 1 m

/-- If $D(q)$ is nonempty and $y \in D^k(q)$, then $y \in D^{k + 2m}(q)$. -/
theorem mem_unitValueSetPow_add_two_mul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hne : q.unitValueSet.Nonempty) {k : ℕ} {y : Fˣ}
    (hy : y ∈ unitValueSetPow q k) (m : ℕ) :
    y ∈ unitValueSetPow q (k + 2 * m) := by
  simpa using mul_mem_unitValueSetPow hy (one_mem_unitValueSetPow_two_mul hne m)

/-- If $q$ is regular and isotropic over $F$, then $D(q) = F^\times$ and $D^n(q) = F^\times$
for every $n \ge 1$ (`sn-article.tex:406`). -/
theorem unitValueSetPow_eq_univ_of_not_anisotropic {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {q : QuadraticForm F V}
    (hq : q.Nondegenerate) (hiso : ¬q.Anisotropic) {n : ℕ} (hn : 1 ≤ n) :
    unitValueSetPow q n = Set.univ := by
  have huniv : ∀ a : Fˣ, a ∈ q.unitValueSet := fun a => by
    rw [QuadraticMap.mem_unitValueSet]
    exact QuadraticMap.represents_of_nondegenerate_of_not_anisotropic q hq hiso (a : F)
  ext y
  simp only [Set.mem_univ, iff_true, mem_unitValueSetPow_iff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun i => if i = (0 : Fin (k + 1)) then y else 1, fun i => huniv _, ?_⟩
  rw [Finset.prod_eq_single (0 : Fin (k + 1))]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Papers.arxiv_2608_28286
