module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, "A divisorial domain with
   non-Pr\"ufer normalization", arXiv:2611.11357 (v1), https://arxiv.org/abs/2611.11357.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain
public import Papers.arxiv_2611_11357.Derivation
public import Papers.arxiv_2611_11357.DoubleAnnihilator

import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Submodule.Essential

/-!
# Quotient Rings of $R$ and Divisoriality of All Nonzero Ideals

This module formalizes Section 3 (`prop:quotient` and the divisoriality assertion of `thm:main`)
of Viet-Hoang Tran's paper *"A divisorial domain with non-Prüfer normalization"*
(`arXiv:2611.11357v1`).

For $0 \ne c \in \mathfrak{m}_R$:
1. Multiplication by $c$ on the injective hull $E = E_S(k)$ is surjective
   (`surjective_smul_hullModule`).
2. The natural ring homomorphism $B = R / cR \to A = S / cS$ (`quotientHom`) is surjective
   (`quotientHom_surjective`), its kernel $J$ is square-zero (`sq_ker_quotientHom_eq_bot`), and
   $J$ is isomorphic as an $A$-module to $E[c]$ (`ker_quotientHom_equiv_torsionBySet`), which is an
   injective envelope of the residue field $k$ over $A$ (`exists_isInjectiveEnvelope_torsionBySet`),
   yielding an injective envelope of the residue field of $A$ into $J$
   (`exists_isInjectiveEnvelope_ker_quotientHom`).
3. Applying the double-annihilator theorem
   (`DoubleAnnihilator.annihilator_annihilator_eq_of_squareZero`) to $B = R / cR$ shows that
   whence every nonzero ideal of $R$ is divisorial (`isDivisorial_coeIdeal_RingR`) and $R$ is a
   divisorial domain (`isDivisorialDomain_RingR`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11357

open IsLocalRing
open scoped nonZeroDivisors

universe u

section QuotientProposition

/-- Multiplication by any nonzero `c : RingR p` on `hullModule p` is surjective. -/
theorem surjective_smul_hullModule (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0) :
    Function.Surjective fun e : hullModule p ↦ (c : powerSeriesRing p) • e := by
  intro e
  have hinj : Module.Injective (powerSeriesRing p) (hullModule p) :=
    (hullEmbed_isInjectiveEnvelope p).moduleInjective
  have hcS : (c : powerSeriesRing p) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
  let f : powerSeriesRing p →ₗ[powerSeriesRing p] powerSeriesRing p :=
    LinearMap.mulLeft (powerSeriesRing p) (c : powerSeriesRing p)
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ mul_left_cancel₀ hcS h
  let g : powerSeriesRing p →ₗ[powerSeriesRing p] hullModule p :=
    LinearMap.toSpanSingleton (powerSeriesRing p) (hullModule p) e
  obtain ⟨h, hh⟩ := Module.Injective.extension_property (powerSeriesRing p) (hullModule p)
    (powerSeriesRing p) (powerSeriesRing p) f hf_inj g
  refine ⟨h 1, ?_⟩
  calc (c : powerSeriesRing p) • h 1
      = h ((c : powerSeriesRing p) • (1 : powerSeriesRing p)) := (map_smul h _ _).symm
    _ = h (f 1) := by simp [f]
    _ = g 1 := LinearMap.congr_fun hh 1
    _ = e := by simp [g]

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- The natural ring homomorphism $B = R / cR \to A = S / cS$ induced by the inclusion
$R \hookrightarrow S$. -/
@[expose]
def quotientHom (p : ℕ) [Fact p.Prime] (c : RingR p) :
    RingR p ⧸ Ideal.span {c} →+* powerSeriesRing p ⧸ Ideal.span {(c : powerSeriesRing p)} :=
  Ideal.Quotient.lift (Ideal.span {c})
    ((Ideal.Quotient.mk (Ideal.span {(c : powerSeriesRing p)})).comp (subringR p).subtype)
    fun r hr ↦ by
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨a, rfl⟩ := hr
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(a : powerSeriesRing p), rfl⟩

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
theorem quotientHom_def (p : ℕ) [Fact p.Prime] (c : RingR p) :
    quotientHom p c =
      Ideal.Quotient.lift (Ideal.span {c})
        ((Ideal.Quotient.mk (Ideal.span {(c : powerSeriesRing p)})).comp (subringR p).subtype)
        (fun r hr ↦ by
          rw [Ideal.mem_span_singleton] at hr
          obtain ⟨a, rfl⟩ := hr
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ⟨(a : powerSeriesRing p), rfl⟩) :=
  rfl

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
@[simp]
theorem quotientHom_mk (p : ℕ) [Fact p.Prime] (c r : RingR p) :
    quotientHom p c (Ideal.Quotient.mk (Ideal.span {c}) r) =
      Ideal.Quotient.mk (Ideal.span {(c : powerSeriesRing p)}) (r : powerSeriesRing p) :=
  Ideal.Quotient.lift_mk _ _ _

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
theorem mem_ker_quotientHom_iff (p : ℕ) [Fact p.Prime] (c r : RingR p) :
    Ideal.Quotient.mk (Ideal.span {c}) r ∈ RingHom.ker (quotientHom p c) ↔
      (r : powerSeriesRing p) ∈ Ideal.span {(c : powerSeriesRing p)} := by
  rw [RingHom.mem_ker, quotientHom_mk, Ideal.Quotient.eq_zero_iff_mem]

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- For $c \ne 0$ in $R$, the homomorphism $R / cR \to S / cS$ is surjective. -/
theorem quotientHom_surjective (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0) :
    Function.Surjective (quotientHom p c) := by
  intro y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨e, he⟩ := surjective_smul_hullModule p hc0 (chosenDerivation p s)
  dsimp only at he
  obtain ⟨t, ht⟩ := chosenDerivation_surjective p e
  have hmem : s - (c : powerSeriesRing p) * t ∈ subringR p := by
    rw [mem_subringR_iff, map_sub, Derivation.leibniz,
      (mem_subringR_iff p _).mp c.prop, smul_zero, add_zero, ht, he, sub_self]
  refine ⟨Ideal.Quotient.mk (Ideal.span {c}) ⟨s - (c : powerSeriesRing p) * t, hmem⟩, ?_⟩
  rw [quotientHom_mk, Ideal.Quotient.eq]
  change (s - (c : powerSeriesRing p) * t) - s ∈ Ideal.span {(c : powerSeriesRing p)}
  rw [sub_sub_cancel_left]
  exact Submodule.neg_mem _ (Ideal.mul_mem_right t _ (Ideal.mem_span_singleton_self _))

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- Any two elements of $J = \ker(R / cR \to S / cS)$ multiply to zero. -/
theorem mul_ker_quotientHom_eq_zero (p : ℕ) [Fact p.Prime] (c : RingR p)
    (x₁ x₂ : RingHom.ker (quotientHom p c)) : x₁.1 * x₂.1 = 0 := by
  obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective x₁.1
  obtain ⟨r₂, hr₂⟩ := Ideal.Quotient.mk_surjective x₂.1
  have hx₁ := (mem_ker_quotientHom_iff p c r₁).mp (hr₁ ▸ x₁.2)
  have hx₂ := (mem_ker_quotientHom_iff p c r₂).mp (hr₂ ▸ x₂.2)
  rw [Ideal.mem_span_singleton] at hx₁ hx₂
  obtain ⟨s₁, hs₁⟩ := hx₁
  obtain ⟨s₂, hs₂⟩ := hx₂
  have hδc : chosenDerivation p (c : powerSeriesRing p) = 0 :=
    (mem_subringR_iff p _).mp c.prop
  have hδ₁ : (c : powerSeriesRing p) • chosenDerivation p s₁ = 0 := by
    have h0 : chosenDerivation p (r₁ : powerSeriesRing p) = 0 :=
      (mem_subringR_iff p _).mp r₁.prop
    rw [hs₁, Derivation.leibniz, hδc, smul_zero, add_zero] at h0
    exact h0
  have hδ₂ : (c : powerSeriesRing p) • chosenDerivation p s₂ = 0 := by
    have h0 : chosenDerivation p (r₂ : powerSeriesRing p) = 0 :=
      (mem_subringR_iff p _).mp r₂.prop
    rw [hs₂, Derivation.leibniz, hδc, smul_zero, add_zero] at h0
    exact h0
  have hmem : (c : powerSeriesRing p) * s₁ * s₂ ∈ subringR p := by
    rw [mem_subringR_iff, mul_assoc, Derivation.leibniz, hδc, smul_zero, add_zero,
      Derivation.leibniz, smul_add, smul_comm (c : powerSeriesRing p) s₁,
      smul_comm (c : powerSeriesRing p) s₂, hδ₁, hδ₂, smul_zero, smul_zero, add_zero]
  let u : RingR p := ⟨(c : powerSeriesRing p) * s₁ * s₂, hmem⟩
  have hmul : r₁ * r₂ = c * u := Subtype.ext <| by
    change (r₁ : powerSeriesRing p) * (r₂ : powerSeriesRing p) =
      (c : powerSeriesRing p) * ((c : powerSeriesRing p) * s₁ * s₂)
    rw [hs₁, hs₂]
    ring
  rw [← hr₁, ← hr₂, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hmul]
  exact ⟨u, rfl⟩

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- The kernel $J = \ker(R / cR \to S / cS)$ satisfies $J^2 = 0$. -/
theorem sq_ker_quotientHom_eq_bot (p : ℕ) [Fact p.Prime] (c : RingR p) :
    (RingHom.ker (quotientHom p c)) ^ 2 = ⊥ := by
  have h2 : (RingHom.ker (quotientHom p c)) ^ 2 =
      RingHom.ker (quotientHom p c) * RingHom.ker (quotientHom p c) :=
    (Submodule.pow_succ (RingHom.ker (quotientHom p c)) (n := 1)).trans (by rw [Submodule.pow_one])
  rw [eq_bot_iff, h2, Ideal.mul_le]
  intro x₁ hx₁ x₂ hx₂
  rw [Ideal.mem_bot]
  exact mul_ker_quotientHom_eq_zero p c ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩

private theorem injective_torsionBySet_quotient {S : Type u} [CommRing S] (I : Ideal S)
    {W : Type u} [AddCommGroup W] [Module S W] [Module.Injective S W] :
    let WI := Submodule.torsionBySet S W (I : Set S)
    let : Module (S ⧸ I) WI := (Submodule.torsionBySet_isTorsionBySet (I : Set S)).module
    Module.Injective (S ⧸ I) WI := by
  intro WI
  let hWI : Module.IsTorsionBySet S WI I := Submodule.torsionBySet_isTorsionBySet (I : Set S)
  let : Module (S ⧸ I) WI := hWI.module
  have : IsScalarTower S (S ⧸ I) WI := hWI.isScalarTower
  refine ⟨fun {X Y} _ _ _ _ g hg h ↦ ?_⟩
  let : Module S X := Module.compHom X (Ideal.Quotient.mk I)
  let : Module S Y := Module.compHom Y (Ideal.Quotient.mk I)
  have : IsScalarTower S (S ⧸ I) X :=
    ⟨fun b r x ↦ by
      change (Ideal.Quotient.mk I b * r) • x = (Ideal.Quotient.mk I b) • (r • x)
      rw [mul_smul]⟩
  have : IsScalarTower S (S ⧸ I) Y :=
    ⟨fun b r y ↦ by
      change (Ideal.Quotient.mk I b * r) • y = (Ideal.Quotient.mk I b) • (r • y)
      rw [mul_smul]⟩
  let gS : X →ₗ[S] Y := g.restrictScalars S
  have hgS : Function.Injective gS := hg
  let hS : X →ₗ[S] W := WI.subtype ∘ₗ (h.restrictScalars S : X →ₗ[S] WI)
  obtain ⟨k, hk⟩ := Module.Injective.extension_property S W X Y gS hgS hS
  have hk_mem : ∀ y : Y, k y ∈ WI := by
    intro y
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨j, hj⟩
    have hj_zero : (j • y : Y) = 0 := by
      change (Ideal.Quotient.mk I j) • y = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_smul]
    calc j • k y = k (j • y) := (map_smul k j y).symm
      _ = k 0 := by rw [hj_zero]
      _ = 0 := map_zero k
  let k' : Y →ₗ[S ⧸ I] WI :=
    { toFun := fun y ↦ ⟨k y, hk_mem y⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (k.map_add y₁ y₂)
      map_smul' := fun r y ↦ Subtype.ext <| by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
        change k ((Ideal.Quotient.mk I b) • y) =
          ((Ideal.Quotient.mk I b • ⟨k y, hk_mem y⟩ : WI) : W)
        have h1 : (Ideal.Quotient.mk I b) • y = b • y := rfl
        rw [h1, map_smul, hWI.mk_smul]
        rfl }
  refine ⟨k', fun x ↦ Subtype.ext (LinearMap.congr_fun hk x)⟩

private def residueFieldEquivQuotientRing {S : Type*} [CommRing S] {I : Ideal S}
    [IsLocalRing (S ⧸ I)] [IsLocalRing S] (_hloc : IsLocalHom (Ideal.Quotient.mk I)) :
    ResidueField S ≃ₗ[S] ResidueField (S ⧸ I) :=
  let π : S →+* S ⧸ I := Ideal.Quotient.mk I
  let f : ResidueField S →+* ResidueField (S ⧸ I) := ResidueField.map π
  have hf_bij : Function.Bijective f := by
    refine ⟨f.injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨residue S b, ResidueField.map_residue π b⟩
  let e : ResidueField S ≃+* ResidueField (S ⧸ I) := RingEquiv.ofBijective f hf_bij
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun b x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, map_mul]
      congr 1 }

/-- For $c \in \mathfrak{m}_R$, the ideal $(c)S$ is proper in $S$. -/
theorem span_coe_ne_top (p : ℕ) [Fact p.Prime] {c : RingR p}
    (hcm : c ∈ maximalIdeal (RingR p)) :
    Ideal.span {(c : powerSeriesRing p)} ≠ ⊤ := by
  have hcS : (c : powerSeriesRing p) ∈ maximalIdeal (powerSeriesRing p) := by
    rw [maximalIdeal_RingR p, Ideal.mem_comap] at hcm
    exact hcm
  intro htop
  exact (maximalIdeal.isMaximal (powerSeriesRing p)).ne_top
    (eq_top_iff.mpr (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcS)))

/-- For $0 \ne c \in \mathfrak{m}_R$, the $c$-torsion submodule $E[c]$ of $E = E_S(k)$ is an
injective envelope of the residue field of $A = S / cS$ over $A$. -/
theorem exists_isInjectiveEnvelope_torsionBySet (p : ℕ) [Fact p.Prime] {c : RingR p}
    (hcm : c ∈ maximalIdeal (RingR p)) :
    let I := Ideal.span {(c : powerSeriesRing p)}
    let A := powerSeriesRing p ⧸ I
    let Ec := Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (I : Set (powerSeriesRing p))
    have : IsLocalRing A := isLocalRing_quotient (span_coe_ne_top p hcm)
    let : Module A Ec :=
      (Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))).module
    ∃ ι : ResidueField A →ₗ[A] Ec, TauCeti.IsInjectiveEnvelope ι := by
  intro I A Ec
  have hI_top : I ≠ ⊤ := span_coe_ne_top p hcm
  have : IsLocalRing A := isLocalRing_quotient hI_top
  have hloc : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : Module.Injective (powerSeriesRing p) (hullModule p) :=
    (hullEmbed_isInjectiveEnvelope p).moduleInjective
  let hEc : Module.IsTorsionBySet (powerSeriesRing p) Ec I :=
    Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))
  let : Module A Ec := hEc.module
  have : IsScalarTower (powerSeriesRing p) A Ec := hEc.isScalarTower
  have : Module.Injective A Ec := injective_torsionBySet_quotient I
  let eκ : ResidueField (powerSeriesRing p) ≃ₗ[powerSeriesRing p] ResidueField A :=
    residueFieldEquivQuotientRing hloc
  have hbz_eq : ∀ (b : powerSeriesRing p) (z : ResidueField A),
      (Ideal.Quotient.mk I b) • z = b • z := fun b z ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    congr 1
  have hι_mem : ∀ z : ResidueField A, hullEmbed p (eκ.symm z) ∈ Ec := by
    intro z
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨j, hj⟩
    change j • hullEmbed p (eκ.symm z) = 0
    have hjz : (Ideal.Quotient.mk I j) • z = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj]
      exact zero_smul A z
    rw [← map_smul, ← map_smul, ← hbz_eq j z, hjz, map_zero, map_zero]
  let ι : ResidueField A →ₗ[A] Ec :=
    { toFun := fun z ↦ ⟨hullEmbed p (eκ.symm z), hι_mem z⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp only [map_add]; rfl)
      map_smul' := fun r z ↦ Subtype.ext <| by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
        change hullEmbed p (eκ.symm ((Ideal.Quotient.mk I b) • z)) =
          ((Ideal.Quotient.mk I b • ⟨hullEmbed p (eκ.symm z), hι_mem z⟩ : Ec) : hullModule p)
        rw [hbz_eq b z, map_smul, map_smul, hEc.mk_smul]
        rfl }
  have hinj : Function.Injective ι := by
    intro z₁ z₂ hz
    exact eκ.symm.injective
      ((hullEmbed_isInjectiveEnvelope p).injective (congrArg Subtype.val hz))
  have hess : TauCeti.IsEssential (LinearMap.range ι) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx
    have hxE : (x : hullModule p) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    obtain ⟨b, hb_mem, hb_ne⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp
        (hullEmbed_isInjectiveEnvelope p).isEssential_range) (x : hullModule p) hxE
    obtain ⟨u, hu⟩ := hb_mem
    refine ⟨Ideal.Quotient.mk I b, ⟨eκ u, Subtype.ext ?_⟩, ?_⟩
    · change hullEmbed p (eκ.symm (eκ u)) = ((Ideal.Quotient.mk I b • x : Ec) : hullModule p)
      rw [LinearEquiv.symm_apply_apply, hEc.mk_smul]
      exact hu
    · intro h0
      apply hb_ne
      have := congrArg Subtype.val h0
      rw [hEc.mk_smul] at this
      exact this
  exact ⟨ι, ⟨inferInstance, hinj, hess⟩⟩

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- Natural $A$-module structure on $J = \ker(R / cR \to S / cS)$ via `quotientHom p c`. -/
@[instance_reducible]
def moduleKerQuotientHom (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0) :
    Module (powerSeriesRing p ⧸ Ideal.span {(c : powerSeriesRing p)})
      (RingHom.ker (quotientHom p c)) where
  smul a x :=
    let b := (quotientHom_surjective p hc0 a).choose
    ⟨b * x.1, Ideal.mul_mem_left _ b x.2⟩
  one_smul x := Subtype.ext <| by
    have hb : quotientHom p c (quotientHom_surjective p hc0 1).choose = 1 :=
      (quotientHom_surjective p hc0 1).choose_spec
    have hker : (quotientHom_surjective p hc0 1).choose - 1 ∈ RingHom.ker (quotientHom p c) := by
      rw [RingHom.mem_ker, (quotientHom p c).map_sub, hb, (quotientHom p c).map_one, sub_self]
    have h0 := mul_ker_quotientHom_eq_zero p c ⟨_, hker⟩ x
    change (quotientHom_surjective p hc0 1).choose * x.1 = x.1
    have hsub : ((quotientHom_surjective p hc0 1).choose - 1) * x.1 = 0 := h0
    rw [sub_mul, one_mul, sub_eq_zero] at hsub
    exact hsub
  mul_smul a₁ a₂ x := Subtype.ext <| by
    let b₁ := (quotientHom_surjective p hc0 a₁).choose
    let b₂ := (quotientHom_surjective p hc0 a₂).choose
    let b₁₂ := (quotientHom_surjective p hc0 (a₁ * a₂)).choose
    have hb₁ : quotientHom p c b₁ = a₁ := (quotientHom_surjective p hc0 a₁).choose_spec
    have hb₂ : quotientHom p c b₂ = a₂ := (quotientHom_surjective p hc0 a₂).choose_spec
    have hb₁₂ : quotientHom p c b₁₂ = a₁ * a₂ :=
      (quotientHom_surjective p hc0 (a₁ * a₂)).choose_spec
    have hker : b₁₂ - b₁ * b₂ ∈ RingHom.ker (quotientHom p c) := by
      rw [RingHom.mem_ker, (quotientHom p c).map_sub, (quotientHom p c).map_mul,
        hb₁₂, hb₁, hb₂, sub_self]
    have h0 : (b₁₂ - b₁ * b₂) * x.1 = 0 := mul_ker_quotientHom_eq_zero p c ⟨_, hker⟩ x
    change b₁₂ * x.1 = b₁ * (b₂ * x.1)
    rw [sub_mul, sub_eq_zero] at h0
    rw [h0, mul_assoc]
  smul_zero a := Subtype.ext (mul_zero _)
  smul_add a x y := Subtype.ext (mul_add _ _ _)
  add_smul a₁ a₂ x := Subtype.ext <| by
    let b₁ := (quotientHom_surjective p hc0 a₁).choose
    let b₂ := (quotientHom_surjective p hc0 a₂).choose
    let b₁₂ := (quotientHom_surjective p hc0 (a₁ + a₂)).choose
    have hb₁ : quotientHom p c b₁ = a₁ := (quotientHom_surjective p hc0 a₁).choose_spec
    have hb₂ : quotientHom p c b₂ = a₂ := (quotientHom_surjective p hc0 a₂).choose_spec
    have hb₁₂ : quotientHom p c b₁₂ = a₁ + a₂ :=
      (quotientHom_surjective p hc0 (a₁ + a₂)).choose_spec
    have hker : b₁₂ - (b₁ + b₂) ∈ RingHom.ker (quotientHom p c) := by
      rw [RingHom.mem_ker, (quotientHom p c).map_sub, (quotientHom p c).map_add,
        hb₁₂, hb₁, hb₂, sub_self]
    have h0 : (b₁₂ - (b₁ + b₂)) * x.1 = 0 := mul_ker_quotientHom_eq_zero p c ⟨_, hker⟩ x
    change b₁₂ * x.1 = b₁ * x.1 + b₂ * x.1
    rw [sub_mul, sub_eq_zero] at h0
    rw [h0, add_mul]
  zero_smul x := Subtype.ext <| by
    have hb : quotientHom p c (quotientHom_surjective p hc0 0).choose = 0 :=
      (quotientHom_surjective p hc0 0).choose_spec
    have hker : (quotientHom_surjective p hc0 0).choose ∈ RingHom.ker (quotientHom p c) := by
      rw [RingHom.mem_ker, hb]
    exact mul_ker_quotientHom_eq_zero p c ⟨_, hker⟩ x

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
theorem moduleKerQuotientHom_smul (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    (b : RingR p ⧸ Ideal.span {c}) (x : RingHom.ker (quotientHom p c)) :
    let instM : Module (powerSeriesRing p ⧸ Ideal.span {(c : powerSeriesRing p)})
        (RingHom.ker (quotientHom p c)) := moduleKerQuotientHom p hc0
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ instM.toSMul) (quotientHom p c b) x).1 = b * x.1 := by
  let b' := (quotientHom_surjective p hc0 (quotientHom p c b)).choose
  have hb' : quotientHom p c b' = quotientHom p c b :=
    (quotientHom_surjective p hc0 (quotientHom p c b)).choose_spec
  have hker : b' - b ∈ RingHom.ker (quotientHom p c) := by
    rw [RingHom.mem_ker, (quotientHom p c).map_sub, hb', sub_self]
  have h0 : (b' - b) * x.1 = 0 := mul_ker_quotientHom_eq_zero p c ⟨_, hker⟩ x
  change b' * x.1 = b * x.1
  rwa [sub_mul, sub_eq_zero] at h0

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem exists_mul_mem_subringR_of_mem_ker (p : ℕ) [Fact p.Prime] {c : RingR p}
    (x : RingHom.ker (quotientHom p c)) :
    ∃ s : powerSeriesRing p, ∃ hmem : (c : powerSeriesRing p) * s ∈ subringR p,
      Ideal.Quotient.mk (Ideal.span {c}) ⟨(c : powerSeriesRing p) * s, hmem⟩ = x.1 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.1
  have hrI : (r : powerSeriesRing p) ∈ Ideal.span {(c : powerSeriesRing p)} :=
    (mem_ker_quotientHom_iff p c r).mp (hr ▸ x.2)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hrI
  have hmem : (c : powerSeriesRing p) * s ∈ subringR p := hs ▸ r.prop
  refine ⟨s, hmem, ?_⟩
  have hr_eq : (⟨(c : powerSeriesRing p) * s, hmem⟩ : RingR p) = r := Subtype.ext hs.symm
  rw [hr_eq, hr]

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem chosenDerivation_eq_of_eq_mk (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    {s₁ s₂ : powerSeriesRing p}
    {h₁ : (c : powerSeriesRing p) * s₁ ∈ subringR p}
    {h₂ : (c : powerSeriesRing p) * s₂ ∈ subringR p}
    (heq : Ideal.Quotient.mk (Ideal.span {c}) ⟨(c : powerSeriesRing p) * s₁, h₁⟩ =
      Ideal.Quotient.mk (Ideal.span {c}) ⟨(c : powerSeriesRing p) * s₂, h₂⟩) :
    chosenDerivation p s₁ = chosenDerivation p s₂ := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
  obtain ⟨u, hu⟩ := heq
  have huS := congrArg Subtype.val hu
  change (c : powerSeriesRing p) * s₁ - (c : powerSeriesRing p) * s₂ =
    (c : powerSeriesRing p) * (u : powerSeriesRing p) at huS
  rw [← mul_sub] at huS
  have hcS : (c : powerSeriesRing p) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
  have hsub : s₁ - s₂ = (u : powerSeriesRing p) := mul_left_cancel₀ hcS huS
  have h0 : chosenDerivation p (s₁ - s₂) = 0 := by
    rw [hsub]
    exact (mem_subringR_iff p _).mp u.prop
  rw [map_sub, sub_eq_zero] at h0
  exact h0

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem chosenDerivation_mem_torsionBySet (p : ℕ) [Fact p.Prime] {c : RingR p}
    {s : powerSeriesRing p} (hmem : (c : powerSeriesRing p) * s ∈ subringR p) :
    chosenDerivation p s ∈
      Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
        (Ideal.span {(c : powerSeriesRing p)} : Set (powerSeriesRing p)) := by
  rw [Submodule.torsionBySet_ideal_span_singleton_eq, Submodule.mem_torsionBy_iff]
  have h0 : chosenDerivation p ((c : powerSeriesRing p) * s) = 0 :=
    (mem_subringR_iff p _).mp hmem
  rwa [Derivation.leibniz, (mem_subringR_iff p _).mp c.prop, smul_zero, add_zero] at h0

private def linearEquivOfBijectiveFun {A J Ec : Type*} [CommRing A]
    [AddCommGroup J] (instJ : Module A J) [AddCommGroup Ec] [Module A Ec]
    (toFun : J → Ec)
    (hadd : ∀ x₁ x₂, toFun (x₁ + x₂) = toFun x₁ + toFun x₂)
    (hsmul : ∀ (a : A) (x : J),
      toFun (@HSMul.hSMul A J J (@instHSMul A J instJ.toSMul) a x) = a • toFun x)
    (hinj : Function.Injective toFun)
    (hsurj : Function.Surjective toFun) :
    @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _ J Ec _ _ instJ _ :=
  let _ : Module A J := instJ
  LinearEquiv.ofBijective
    { toFun := toFun
      map_add' := hadd
      map_smul' := fun a x ↦ by rw [RingHom.id_apply]; exact hsmul a x }
    ⟨hinj, hsurj⟩

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private noncomputable def kerQuotientWit (p : ℕ) [Fact p.Prime] {c : RingR p}
    (x : RingHom.ker (quotientHom p c)) : powerSeriesRing p :=
  (exists_mul_mem_subringR_of_mem_ker p x).choose

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientWit_mem (p : ℕ) [Fact p.Prime] {c : RingR p}
    (x : RingHom.ker (quotientHom p c)) :
    (c : powerSeriesRing p) * kerQuotientWit p x ∈ subringR p :=
  (exists_mul_mem_subringR_of_mem_ker p x).choose_spec.choose

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientWit_eq (p : ℕ) [Fact p.Prime] {c : RingR p}
    (x : RingHom.ker (quotientHom p c)) :
    Ideal.Quotient.mk (Ideal.span {c})
      ⟨(c : powerSeriesRing p) * kerQuotientWit p x, kerQuotientWit_mem p x⟩ = x.1 :=
  (exists_mul_mem_subringR_of_mem_ker p x).choose_spec.choose_spec

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private def kerQuotientToFun (p : ℕ) [Fact p.Prime] {c : RingR p}
    (x : RingHom.ker (quotientHom p c)) :
    Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (Ideal.span {(c : powerSeriesRing p)} : Set (powerSeriesRing p)) :=
  ⟨chosenDerivation p (kerQuotientWit p x),
    chosenDerivation_mem_torsionBySet p (kerQuotientWit_mem p x)⟩

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientToFun_add (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    (x₁ x₂ : RingHom.ker (quotientHom p c)) :
    kerQuotientToFun p (x₁ + x₂) = kerQuotientToFun p x₁ + kerQuotientToFun p x₂ :=
  Subtype.ext <| by
    change chosenDerivation p (kerQuotientWit p (x₁ + x₂)) =
      chosenDerivation p (kerQuotientWit p x₁) + chosenDerivation p (kerQuotientWit p x₂)
    rw [← map_add]
    have hadd_mem : (c : powerSeriesRing p) * (kerQuotientWit p x₁ + kerQuotientWit p x₂) ∈
        subringR p := by
      rw [mul_add]
      exact (subringR p).add_mem (kerQuotientWit_mem p x₁) (kerQuotientWit_mem p x₂)
    have hadd_eq : Ideal.Quotient.mk (Ideal.span {c})
        ⟨(c : powerSeriesRing p) * kerQuotientWit p (x₁ + x₂), kerQuotientWit_mem p (x₁ + x₂)⟩ =
        Ideal.Quotient.mk (Ideal.span {c})
          ⟨(c : powerSeriesRing p) * (kerQuotientWit p x₁ + kerQuotientWit p x₂), hadd_mem⟩ := by
      rw [kerQuotientWit_eq p (x₁ + x₂)]
      have : (⟨(c : powerSeriesRing p) * (kerQuotientWit p x₁ + kerQuotientWit p x₂),
          hadd_mem⟩ : RingR p) =
          ⟨(c : powerSeriesRing p) * kerQuotientWit p x₁, kerQuotientWit_mem p x₁⟩ +
            ⟨(c : powerSeriesRing p) * kerQuotientWit p x₂, kerQuotientWit_mem p x₂⟩ :=
        Subtype.ext (mul_add _ _ _)
      rw [this, (Ideal.Quotient.mk (Ideal.span {c})).map_add,
        kerQuotientWit_eq p x₁, kerQuotientWit_eq p x₂]
      rfl
    exact chosenDerivation_eq_of_eq_mk p hc0 hadd_eq

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientToFun_smul (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    (a : powerSeriesRing p ⧸ Ideal.span {(c : powerSeriesRing p)})
    (x : RingHom.ker (quotientHom p c)) :
    let instJ := moduleKerQuotientHom p hc0
    let I := Ideal.span {(c : powerSeriesRing p)}
    let Ec := Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (I : Set (powerSeriesRing p))
    let : Module (powerSeriesRing p ⧸ I) Ec :=
      (Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))).module
    kerQuotientToFun p (@HSMul.hSMul _ _ _ (@instHSMul _ _ instJ.toSMul) a x) =
      a • kerQuotientToFun p x := by
  intro instJ I Ec
  let hEc : Module.IsTorsionBySet (powerSeriesRing p) Ec I :=
    Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))
  let : Module (powerSeriesRing p ⧸ I) Ec := hEc.module
  have : IsScalarTower (powerSeriesRing p) (powerSeriesRing p ⧸ I) Ec := hEc.isScalarTower
  apply Subtype.ext
  obtain ⟨b', hb'⟩ := quotientHom_surjective p hc0 a
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective b'
  have ha_eq : a = Ideal.Quotient.mk I (b : powerSeriesRing p) := by
    rw [← hb', ← hb, quotientHom_mk]
  let smulJ := @HSMul.hSMul _ _ _ (@instHSMul _ _ instJ.toSMul)
  have hsmul_J : (smulJ a x).1 = Ideal.Quotient.mk (Ideal.span {c}) b * x.1 := by
    dsimp [smulJ, instJ]
    rw [← hb', ← hb]
    exact moduleKerQuotientHom_smul p hc0 _ x
  have hmul_mem : (c : powerSeriesRing p) * ((b : powerSeriesRing p) * kerQuotientWit p x) ∈
      subringR p := by
    have : (c : powerSeriesRing p) * ((b : powerSeriesRing p) * kerQuotientWit p x) =
        (b : powerSeriesRing p) * ((c : powerSeriesRing p) * kerQuotientWit p x) := by ring
    rw [this]
    exact (subringR p).mul_mem b.prop (kerQuotientWit_mem p x)
  have hmul_eq : Ideal.Quotient.mk (Ideal.span {c})
      ⟨(c : powerSeriesRing p) * kerQuotientWit p (smulJ a x),
        kerQuotientWit_mem p (smulJ a x)⟩ =
      Ideal.Quotient.mk (Ideal.span {c})
        ⟨(c : powerSeriesRing p) * ((b : powerSeriesRing p) * kerQuotientWit p x), hmul_mem⟩ := by
    rw [kerQuotientWit_eq p (smulJ a x), hsmul_J]
    have : (⟨(c : powerSeriesRing p) * ((b : powerSeriesRing p) * kerQuotientWit p x),
        hmul_mem⟩ : RingR p) =
        b * ⟨(c : powerSeriesRing p) * kerQuotientWit p x, kerQuotientWit_mem p x⟩ :=
      Subtype.ext (by change (c : powerSeriesRing p) * ((b : powerSeriesRing p) * _) =
        (b : powerSeriesRing p) * ((c : powerSeriesRing p) * _); ring)
    rw [this, (Ideal.Quotient.mk (Ideal.span {c})).map_mul, kerQuotientWit_eq p x]
  have hder := chosenDerivation_eq_of_eq_mk p hc0 hmul_eq
  change chosenDerivation p (kerQuotientWit p (smulJ a x)) =
    ((a • kerQuotientToFun p x : Ec) : hullModule p)
  rw [hder, Derivation.leibniz, (mem_subringR_iff p _).mp b.prop, smul_zero, add_zero,
    ha_eq, hEc.mk_smul]
  rfl

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientToFun_injective (p : ℕ) [Fact p.Prime] {c : RingR p} :
    Function.Injective (kerQuotientToFun p (c := c)) := fun x₁ x₂ hx ↦ by
  have hx0 : chosenDerivation p (kerQuotientWit p x₁ - kerQuotientWit p x₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hx
  have hw_mem : kerQuotientWit p x₁ - kerQuotientWit p x₂ ∈ subringR p :=
    (mem_subringR_iff p _).mpr hx0
  let u : RingR p := ⟨kerQuotientWit p x₁ - kerQuotientWit p x₂, hw_mem⟩
  have hsub : (⟨(c : powerSeriesRing p) * kerQuotientWit p x₁,
      kerQuotientWit_mem p x₁⟩ : RingR p) -
      ⟨(c : powerSeriesRing p) * kerQuotientWit p x₂, kerQuotientWit_mem p x₂⟩ = c * u :=
    Subtype.ext (by
      change (c : powerSeriesRing p) * kerQuotientWit p x₁ -
        (c : powerSeriesRing p) * kerQuotientWit p x₂ =
        (c : powerSeriesRing p) * (kerQuotientWit p x₁ - kerQuotientWit p x₂)
      ring)
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {c})
      ⟨(c : powerSeriesRing p) * kerQuotientWit p x₁, kerQuotientWit_mem p x₁⟩ =
      Ideal.Quotient.mk (Ideal.span {c})
        ⟨(c : powerSeriesRing p) * kerQuotientWit p x₂, kerQuotientWit_mem p x₂⟩ := by
    rw [Ideal.Quotient.eq, hsub, Ideal.mem_span_singleton]
    exact ⟨u, rfl⟩
  rw [kerQuotientWit_eq p x₁, kerQuotientWit_eq p x₂] at hmk_eq
  exact Subtype.ext hmk_eq

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientToFun_surjective (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0) :
    Function.Surjective (kerQuotientToFun p (c := c)) := fun e ↦ by
  obtain ⟨s, hs⟩ := chosenDerivation_surjective p e.1
  have hcs_mem : (c : powerSeriesRing p) * s ∈ subringR p := by
    rw [mem_subringR_iff, Derivation.leibniz, (mem_subringR_iff p _).mp c.prop, smul_zero,
      add_zero, hs]
    exact (Submodule.mem_torsionBySet_iff _ _).mp e.2
      ⟨(c : powerSeriesRing p), Ideal.mem_span_singleton_self _⟩
  let r : RingR p := ⟨(c : powerSeriesRing p) * s, hcs_mem⟩
  have hx_mem : Ideal.Quotient.mk (Ideal.span {c}) r ∈ RingHom.ker (quotientHom p c) := by
    rw [mem_ker_quotientHom_iff, Ideal.mem_span_singleton]
    exact ⟨s, rfl⟩
  let x : RingHom.ker (quotientHom p c) := ⟨Ideal.Quotient.mk (Ideal.span {c}) r, hx_mem⟩
  refine ⟨x, Subtype.ext ?_⟩
  change chosenDerivation p (kerQuotientWit p x) = e.1
  have heq : Ideal.Quotient.mk (Ideal.span {c})
      ⟨(c : powerSeriesRing p) * kerQuotientWit p x, kerQuotientWit_mem p x⟩ =
      Ideal.Quotient.mk (Ideal.span {c}) ⟨(c : powerSeriesRing p) * s, hcs_mem⟩ :=
    kerQuotientWit_eq p x
  rw [chosenDerivation_eq_of_eq_mk p hc0 heq, hs]

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- For $0 \ne c \in R$, the kernel $J = \ker(R / cR \to S / cS)$ is isomorphic as an
$A$-module (via `moduleKerQuotientHom`) to $E[c]$. -/
def ker_quotientHom_equiv_torsionBySet (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0) :
    let J := RingHom.ker (quotientHom p c)
    let I := Ideal.span {(c : powerSeriesRing p)}
    let A := powerSeriesRing p ⧸ I
    let Ec := Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (I : Set (powerSeriesRing p))
    let : Module A J := moduleKerQuotientHom p hc0
    let : Module A Ec :=
      (Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))).module
    J ≃ₗ[A] Ec := by
  intro J I A Ec
  let instJ : Module A J := moduleKerQuotientHom p hc0
  let : Module A Ec :=
    (Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))).module
  exact linearEquivOfBijectiveFun instJ (kerQuotientToFun p)
    (kerQuotientToFun_add p hc0) (kerQuotientToFun_smul p hc0)
    (kerQuotientToFun_injective p) (kerQuotientToFun_surjective p hc0)

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- Proposition `prop:quotient`: for $0 \ne c \in \mathfrak{m}_R$, the kernel
$J = \ker(R / cR \to S / cS)$ is an injective envelope of the residue field of $A = S / cS$ over
$A$. -/
theorem exists_isInjectiveEnvelope_ker_quotientHom (p : ℕ) [Fact p.Prime] {c : RingR p}
    (hc0 : c ≠ 0) (hcm : c ∈ maximalIdeal (RingR p)) :
    let J := RingHom.ker (quotientHom p c)
    let I := Ideal.span {(c : powerSeriesRing p)}
    let A := powerSeriesRing p ⧸ I
    have : IsLocalRing A := isLocalRing_quotient (span_coe_ne_top p hcm)
    let : Module A J := moduleKerQuotientHom p hc0
    ∃ ιJ : ResidueField A →ₗ[A] J, TauCeti.IsInjectiveEnvelope ιJ := by
  intro J I A
  have hI_top : I ≠ ⊤ := span_coe_ne_top p hcm
  have : IsLocalRing A := isLocalRing_quotient hI_top
  let Ec := Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
    (I : Set (powerSeriesRing p))
  let : Module A J := moduleKerQuotientHom p hc0
  let : Module A Ec :=
    (Submodule.torsionBySet_isTorsionBySet (I : Set (powerSeriesRing p))).module
  let θ : J ≃ₗ[A] Ec := ker_quotientHom_equiv_torsionBySet p hc0
  obtain ⟨ιEc, hιEc⟩ := exists_isInjectiveEnvelope_torsionBySet p hcm
  refine ⟨θ.symm.toLinearMap ∘ₗ ιEc, ?_⟩
  have hJJ : Module.Injective A J :=
    Module.Injective.of_leftInverse hιEc.moduleInjective θ.toLinearMap θ.symm.toLinearMap
      θ.left_inv
  have hinj : Function.Injective (θ.symm.toLinearMap ∘ₗ ιEc) :=
    θ.symm.injective.comp hιEc.injective
  have hess : TauCeti.IsEssential (LinearMap.range (θ.symm.toLinearMap ∘ₗ ιEc)) := by
    rw [LinearMap.range_comp, TauCeti.isEssential_map_equiv_iff θ.symm]
    exact hιEc.isEssential_range
  exact ⟨hJJ, hinj, hess⟩

end QuotientProposition

section Divisoriality

private theorem isLocalHom_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂) : IsLocalHom e.toRingHom :=
  IsLocalHom.of_surjective e.toRingHom e.surjective

private theorem isAdicComplete_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] [IsNoetherianRing R₁]
    [IsAdicComplete (maximalIdeal R₂) R₂] (e : R₁ ≃+* R₂) :
    IsAdicComplete (maximalIdeal R₁) R₁ := by
  have hloc : IsLocalHom e.toRingHom := isLocalHom_ringEquiv e
  have hm_comap : (maximalIdeal R₂).comap e.toRingHom = maximalIdeal R₁ :=
    IsLocalRing.maximalIdeal_comap e.toRingHom
  have hm_map : (maximalIdeal R₁).map e.toRingHom = maximalIdeal R₂ := by
    rw [← hm_comap]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective _
  refine
    { toIsHausdorff :=
        IsHausdorff.of_isLocalRing (maximalIdeal R₁) R₁ (maximalIdeal.isMaximal _).ne_top
      toIsPrecomplete := ⟨fun f hf ↦ ?_⟩ }
  have hf' : ∀ {m n : ℕ}, m ≤ n →
      e (f m) ≡ e (f n) [SMOD (maximalIdeal R₂ ^ m • ⊤ : Submodule R₂ R₂)] := by
    intro m n hmn
    have hmn1 := hf hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hmn1 ⊢
    rw [← map_sub, ← hm_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem e.toRingHom hmn1
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R₂) R₂) hf'
  refine ⟨e.symm L, fun n ↦ ?_⟩
  have hLn := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hLn ⊢
  have hpow : (maximalIdeal R₂ ^ n).comap e.toRingHom = maximalIdeal R₁ ^ n := by
    rw [← hm_map, ← Ideal.map_pow, Ideal.comap_map_of_surjective e.toRingHom e.surjective]
    exact sup_eq_left.mpr
      (by rw [Ideal.comap_bot_of_injective e.toRingHom e.injective]; exact bot_le)
  rw [← hpow, Ideal.mem_comap]
  simpa using hLn

private theorem isInjectiveEnvelope_of_ringEquiv_smul {R₁ R₂ : Type u}
    [CommRing R₁] [CommRing R₂]
    [IsLocalRing R₁] [IsLocalRing R₂] (e : R₁ ≃+* R₂)
    {M : Type u} [AddCommGroup M] (inst₁ : Module R₁ M) (inst₂ : Module R₂ M)
    (hsmul : ∀ (r : R₁) (m : M),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ inst₂.toSMul) (e r) m =
        @HSMul.hSMul _ _ _ (@instHSMul _ _ inst₁.toSMul) r m)
    (hι : ∃ ι : ResidueField R₂ →ₗ[R₂] M, TauCeti.IsInjectiveEnvelope ι) :
    ∃ ι : ResidueField R₁ →ₗ[R₁] M, TauCeti.IsInjectiveEnvelope ι := by
  let _ : Module R₁ M := inst₁
  let _ : Module R₂ M := inst₂
  obtain ⟨ι₂, hι₂⟩ := hι
  have hloc : IsLocalHom e.toRingHom := isLocalHom_ringEquiv e
  let f : ResidueField R₁ →+* ResidueField R₂ := ResidueField.map e.toRingHom
  have hf_bij : Function.Bijective f := by
    refine ⟨f.injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := residue_surjective y
    exact ⟨residue R₁ (e.symm a), by change residue R₂ (e (e.symm a)) = residue R₂ a; simp⟩
  let eκ : ResidueField R₁ ≃+* ResidueField R₂ := RingEquiv.ofBijective f hf_bij
  let ι₁ : ResidueField R₁ →ₗ[R₁] M :=
    { toFun := fun z ↦ ι₂ (eκ z)
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r z ↦ by
        have hz : eκ (r • z) = (e r) • eκ z := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
        rw [RingHom.id_apply, hz, map_smul, hsmul] }
  have hinj_M : Module.Injective R₁ M := by
    have hM₂ : Module.Injective R₂ M := hι₂.moduleInjective
    refine ⟨fun {X Y} _ _ _ _ g hg h ↦ ?_⟩
    let : Module R₂ X := Module.compHom X e.symm.toRingHom
    let : Module R₂ Y := Module.compHom Y e.symm.toRingHom
    let g₂ : X →ₗ[R₂] Y :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun r x ↦ g.map_smul (e.symm r) x }
    let h₂ : X →ₗ[R₂] M :=
      { toFun := h
        map_add' := h.map_add
        map_smul' := fun r x ↦ by
          have := h.map_smul (e.symm r) x
          rw [← hsmul (e.symm r) (h x), e.apply_symm_apply] at this
          exact this }
    obtain ⟨k₂, hk₂⟩ := Module.Injective.extension_property R₂ M X Y g₂ hg h₂
    let k₁ : Y →ₗ[R₁] M :=
      { toFun := k₂
        map_add' := k₂.map_add
        map_smul' := fun r y ↦ by
          have := k₂.map_smul (e r) y
          change k₂ (e.symm (e r) • y) = (e r) • k₂ y at this
          rw [e.symm_apply_apply, hsmul r (k₂ y)] at this
          exact this }
    exact ⟨k₁, fun x ↦ LinearMap.congr_fun hk₂ x⟩
  have hinj : Function.Injective ι₁ := hι₂.injective.comp eκ.injective
  have hess : TauCeti.IsEssential (LinearMap.range ι₁) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro m hm
    obtain ⟨a, ha_mem, ha_ne⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hι₂.isEssential_range) m hm
    obtain ⟨u, hu⟩ := ha_mem
    refine ⟨e.symm a, ⟨eκ.symm u, ?_⟩, ?_⟩
    · change ι₂ (eκ (eκ.symm u)) = e.symm a • m
      rw [eκ.apply_symm_apply, hu]
      have h := hsmul (e.symm a) m
      rw [e.apply_symm_apply] at h
      exact h
    · intro h0
      apply ha_ne
      have h := hsmul (e.symm a) m
      rw [e.apply_symm_apply] at h
      rw [h]
      exact h0
  exact ⟨ι₁, ⟨hinj_M, hinj, hess⟩⟩

private theorem annihilator_map_quotientMk_eq {R : Type*} [CommRing R] {B J : Ideal R} :
    (J.map (Ideal.Quotient.mk B)).annihilator = (B.colon J).map (Ideal.Quotient.mk B) := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Submodule.mem_annihilator,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, Submodule.mem_colon,
    smul_eq_mul]
  refine ⟨fun h ↦ ⟨r, fun y hy ↦ ?_, rfl⟩, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact h (Ideal.Quotient.mk B y) ⟨y, hy, rfl⟩
  · rintro ⟨r', hr', hrr'⟩ _ ⟨y, hy, rfl⟩
    rw [← hrr', ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hr' y hy

private theorem sq_eq_bot_of_mul_eq_zero {B : Type*} [CommRing B] (J : Ideal B)
    (h : ∀ x y : J, x.1 * y.1 = 0) : J ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro x₁ hx₁ x₂ hx₂
  rw [Ideal.mem_bot]
  exact h ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩

private theorem annihilator_annihilator_eq_of_surjective_smul
    {B A J_ext : Type} [CommRing B] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [AddCommGroup J_ext] [Module A J_ext]
    (f : B → A) (hone : f 1 = 1) (hmul_map : ∀ x y, f (x * y) = f x * f y)
    (hzero : f 0 = 0) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsurj : Function.Surjective f)
    (val : J_ext → B) (hval_inj : Function.Injective val)
    (hval_add : ∀ x y, val (x + y) = val x + val y)
    (hval_mem : ∀ x, f (val x) = 0)
    (hval_surj : ∀ b : B, f b = 0 → ∃ x : J_ext, val x = b)
    (hsmul : ∀ (b : B) (x : J_ext), val (f b • x) = b * val x)
    (hιA : ∃ ι : ResidueField A →ₗ[A] J_ext, TauCeti.IsInjectiveEnvelope ι)
    (L_mem : B → Prop) (hL0 : L_mem 0) (hLadd : ∀ x y, L_mem x → L_mem y → L_mem (x + y))
    (hLsmul : ∀ (r : B) {x : B}, L_mem x → L_mem (r * x))
    (b : B) (hb : ∀ y : B, (∀ z : B, L_mem z → y * z = 0) → b * y = 0) :
    L_mem b := by
  let π : B →+* A :=
    { toFun := f
      map_one' := hone
      map_mul' := hmul_map
      map_zero' := hzero
      map_add' := hadd }
  let J := RingHom.ker π
  have hmul_J : ∀ x y : J, x.1 * y.1 = 0 := by
    intro x y
    obtain ⟨x', hx'⟩ := hval_surj x.1 x.2
    have hsm : val (f y.1 • x') = y.1 * val x' := hsmul y.1 x'
    have hfy : f y.1 = 0 := y.2
    rw [hfy, zero_smul] at hsm
    have hval0 : val 0 = 0 := by
      have := hval_add 0 0
      rw [zero_add] at this
      exact left_eq_add.mp this
    rw [hval0, hx', mul_comm] at hsm
    exact hsm.symm
  have hJ2 : J ^ 2 = ⊥ := sq_eq_bot_of_mul_eq_zero J hmul_J
  let eAB : B ⧸ J ≃+* A := RingHom.quotientKerEquivOfSurjective hsurj
  have : Nontrivial (B ⧸ J) := eAB.toRingHom.domain_nontrivial
  have : IsLocalRing (B ⧸ J) := IsLocalRing.of_surjective' eAB.symm.toRingHom eAB.symm.surjective
  have : IsNoetherianRing (B ⧸ J) := isNoetherianRing_of_ringEquiv A eAB.symm
  have : IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J) := isAdicComplete_of_ringEquiv eAB
  let instBJ : Module (B ⧸ J) J := quotientModuleOfSquareZero hJ2
  have : IsScalarTower B (B ⧸ J) J := isScalarTower_quotientModuleOfSquareZero hJ2
  let eJ_fun : J_ext → J := fun x ↦ ⟨val x, hval_mem x⟩
  have heJ_bij : Function.Bijective eJ_fun := by
    refine ⟨fun x₁ x₂ h ↦ hval_inj (congrArg Subtype.val h), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hval_surj y.1 y.2
    exact ⟨x, Subtype.ext hx⟩
  let : Module A J := Module.compHom J eAB.symm.toRingHom
  let eJ : J_ext ≃ₗ[A] J :=
    { toFun := eJ_fun
      invFun := Function.surjInv heJ_bij.2
      left_inv := Function.leftInverse_surjInv heJ_bij
      right_inv := Function.rightInverse_surjInv heJ_bij.2
      map_add' := fun x₁ x₂ ↦ Subtype.ext (hval_add x₁ x₂)
      map_smul' := fun a x ↦ Subtype.ext <| by
        obtain ⟨b', rfl⟩ := hsurj a
        have h1 : eAB.symm (f b') = Ideal.Quotient.mk J b' := by
          apply eAB.injective
          rw [eAB.apply_symm_apply]
          rfl
        have h2 : (f b' • eJ_fun x : J).1 = b' * val x := by
          change ((eAB.symm (f b') • eJ_fun x : J) : B) = b' * val x
          rw [h1]
          exact congrArg Subtype.val (quotientModuleOfSquareZero_smul_mk hJ2 b' (eJ_fun x))
        rw [RingHom.id_apply]
        change val (f b' • x) = (f b' • eJ_fun x : J).1
        rw [hsmul b' x, h2] }
  obtain ⟨ι_ext, hι_ext⟩ := hιA
  have hιA' : ∃ ι : ResidueField A →ₗ[A] J, TauCeti.IsInjectiveEnvelope ι := by
    refine ⟨eJ.toLinearMap ∘ₗ ι_ext, ?_⟩
    have hJJ : Module.Injective A J :=
      Module.Injective.of_leftInverse hι_ext.moduleInjective eJ.symm.toLinearMap eJ.toLinearMap
        eJ.right_inv
    have hinj : Function.Injective (eJ.toLinearMap ∘ₗ ι_ext) :=
      eJ.injective.comp hι_ext.injective
    have hess : TauCeti.IsEssential (LinearMap.range (eJ.toLinearMap ∘ₗ ι_ext)) := by
      rw [LinearMap.range_comp, TauCeti.isEssential_map_equiv_iff eJ]
      exact hι_ext.isEssential_range
    exact ⟨hJJ, hinj, hess⟩
  have hιJ : ∃ ιJ : ResidueField (B ⧸ J) →ₗ[B ⧸ J] J, TauCeti.IsInjectiveEnvelope ιJ :=
    isInjectiveEnvelope_of_ringEquiv_smul eAB instBJ _
      (fun q x ↦ by
        obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective q
        change (eAB.symm (eAB (Ideal.Quotient.mk J b')) • x : J) = Ideal.Quotient.mk J b' • x
        rw [eAB.symm_apply_apply])
      hιA'
  let L : Ideal B :=
    { carrier := {x | L_mem x}
      zero_mem' := hL0
      add_mem' := fun hx hy ↦ hLadd _ _ hx hy
      smul_mem' := fun r _ hx ↦ hLsmul r hx }
  have hann : L.annihilator.annihilator = L :=
    annihilator_annihilator_eq_of_squareZero (B := B) (J := J) hιJ L
  change b ∈ L
  rw [← hann, Submodule.mem_annihilator]
  intro y hy
  rw [Submodule.mem_annihilator] at hy
  rw [smul_eq_mul]
  exact hb y fun z hz ↦ by
    have := hy z hz
    rwa [smul_eq_mul] at this

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private noncomputable def kerQuotientInvFun (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    (e : Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (Ideal.span {(c : powerSeriesRing p)} : Set (powerSeriesRing p))) :
    RingHom.ker (quotientHom p c) :=
  Function.surjInv (kerQuotientToFun_surjective p hc0) e

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientInvFun_apply_toFun (p : ℕ) [Fact p.Prime] {c : RingR p}
    (hc0 : c ≠ 0) (x : RingHom.ker (quotientHom p c)) :
    kerQuotientInvFun p hc0 (kerQuotientToFun p x) = x :=
  Function.leftInverse_surjInv
    ⟨kerQuotientToFun_injective p, kerQuotientToFun_surjective p hc0⟩ x

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientInvFun_inj (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0) :
    Function.Injective (kerQuotientInvFun p hc0) :=
  (Function.rightInverse_surjInv (kerQuotientToFun_surjective p hc0)).injective

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientInvFun_add (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    (e₁ e₂) :
    kerQuotientInvFun p hc0 (e₁ + e₂) =
      kerQuotientInvFun p hc0 e₁ + kerQuotientInvFun p hc0 e₂ := by
  apply kerQuotientToFun_injective p
  have hr : ∀ e', kerQuotientToFun p (kerQuotientInvFun p hc0 e') = e' :=
    fun e' ↦ Function.rightInverse_surjInv (kerQuotientToFun_surjective p hc0) e'
  rw [kerQuotientToFun_add p hc0, hr (e₁ + e₂), hr e₁, hr e₂]

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem kerQuotientInvFun_smul (p : ℕ) [Fact p.Prime] {c : RingR p} (hc0 : c ≠ 0)
    (b : RingR p ⧸ Ideal.span {c})
    (e : Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
      (Ideal.span {(c : powerSeriesRing p)} : Set (powerSeriesRing p))) :
    let I_S := Ideal.span {(c : powerSeriesRing p)}
    let : Module (powerSeriesRing p ⧸ I_S)
        (Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
          (I_S : Set (powerSeriesRing p))) :=
      (Submodule.torsionBySet_isTorsionBySet (I_S : Set (powerSeriesRing p))).module
    (kerQuotientInvFun p hc0 (quotientHom p c b • e)).1 =
      b * (kerQuotientInvFun p hc0 e).1 := by
  intro I_S instEc
  have hr : ∀ e', kerQuotientToFun p (kerQuotientInvFun p hc0 e') = e' :=
    fun e' ↦ Function.rightInverse_surjInv (kerQuotientToFun_surjective p hc0) e'
  have h1 : kerQuotientToFun p (kerQuotientInvFun p hc0 (quotientHom p c b • e)) =
      quotientHom p c b • e := hr (quotientHom p c b • e)
  let instJ := moduleKerQuotientHom p hc0
  let smulJ := @HSMul.hSMul _ _ _ (@instHSMul _ _ instJ.toSMul)
  have h2 : kerQuotientToFun p (smulJ (quotientHom p c b) (kerQuotientInvFun p hc0 e)) =
      quotientHom p c b • kerQuotientToFun p (kerQuotientInvFun p hc0 e) :=
    kerQuotientToFun_smul p hc0 (quotientHom p c b) (kerQuotientInvFun p hc0 e)
  rw [hr e] at h2
  have heq : kerQuotientInvFun p hc0 (quotientHom p c b • e) =
      smulJ (quotientHom p c b) (kerQuotientInvFun p hc0 e) :=
    kerQuotientToFun_injective p (h1.trans h2.symm)
  rw [heq]
  exact moduleKerQuotientHom_smul p hc0 b (kerQuotientInvFun p hc0 e)

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
private theorem colon_colon_eq_of_mem_maximalIdeal (p : ℕ) [Fact p.Prime] {c : RingR p}
    (hc0 : c ≠ 0) (hcm : c ∈ maximalIdeal (RingR p)) {I : Ideal (RingR p)}
    (hcI : c ∈ I) :
    (Ideal.span {c}).colon ((Ideal.span {c}).colon I : Set (RingR p)) = I := by
  let I_S := Ideal.span {(c : powerSeriesRing p)}
  let A := powerSeriesRing p ⧸ I_S
  let Ec := Submodule.torsionBySet (powerSeriesRing p) (hullModule p)
    (I_S : Set (powerSeriesRing p))
  have hI_top : I_S ≠ ⊤ := span_coe_ne_top p hcm
  have : IsLocalRing A := isLocalRing_quotient hI_top
  have := isRegularLocalRing_powerSeriesRing p
  have : IsNoetherianRing (powerSeriesRing p) := inferInstance
  have : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing I_S
  have : IsAdicComplete (maximalIdeal A) A := by
    have := isAdicComplete_powerSeriesRing p
    exact isAdicComplete_quotient I_S
  let : Module A Ec :=
    (Submodule.torsionBySet_isTorsionBySet (I_S : Set (powerSeriesRing p))).module
  refine le_antisymm ?_ (fun r hrI ↦ ?_)
  · intro r hr
    let mkC := Ideal.Quotient.mk (Ideal.span {c})
    let L_mem : (RingR p ⧸ Ideal.span {c}) → Prop := fun q ↦ ∃ a ∈ I, mkC a = q
    have hL_mk : L_mem (mkC r) := by
      refine annihilator_annihilator_eq_of_surjective_smul
        (B := RingR p ⧸ Ideal.span {c}) (A := A) (J_ext := Ec)
        (quotientHom p c) (quotientHom p c).map_one (quotientHom p c).map_mul
        (quotientHom p c).map_zero (quotientHom p c).map_add (quotientHom_surjective p hc0)
        (fun e ↦ (kerQuotientInvFun p hc0 e).1)
        (Subtype.coe_injective.comp (kerQuotientInvFun_inj p hc0))
        (fun x y ↦ congrArg Subtype.val (kerQuotientInvFun_add p hc0 x y))
        (fun x ↦ (kerQuotientInvFun p hc0 x).2)
        (fun b hb ↦ ⟨kerQuotientToFun p ⟨b, hb⟩,
          congrArg Subtype.val (kerQuotientInvFun_apply_toFun p hc0 ⟨b, hb⟩)⟩)
        (fun b x ↦ kerQuotientInvFun_smul p hc0 b x)
        (exists_isInjectiveEnvelope_torsionBySet p hcm)
        L_mem ⟨0, I.zero_mem, mkC.map_zero⟩
        (by
          intro x y hx hy
          obtain ⟨a₁, ha₁, ha₁_eq⟩ := hx
          obtain ⟨a₂, ha₂, ha₂_eq⟩ := hy
          exact ⟨a₁ + a₂, I.add_mem ha₁ ha₂, by rw [mkC.map_add, ha₁_eq, ha₂_eq]⟩)
        (by
          intro q x hx
          obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective q
          obtain ⟨a, ha, ha_eq⟩ := hx
          exact ⟨s * a, I.mul_mem_left s ha, by rw [mkC.map_mul, hs, ha_eq]⟩)
        (mkC r) (fun y hy ↦ ?_)
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective y
      have hs_col : s ∈ (Ideal.span {c}).colon I := by
        rw [Submodule.mem_colon]
        intro a ha
        have hy0 := hy (mkC a) ⟨a, ha, rfl⟩
        rw [← hs, ← mkC.map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy0
        rw [smul_eq_mul]
        exact hy0
      have hrs : r * s ∈ Ideal.span {c} := (Submodule.mem_colon.mp hr) s hs_col
      rw [← hs, ← mkC.map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact hrs
    obtain ⟨a, haI, ha_eq⟩ := hL_mk
    have hsub : r - a ∈ Ideal.span {c} := Ideal.Quotient.eq.mp ha_eq.symm
    have hCI : Ideal.span {c} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcI)
    have hsubI : r - a ∈ I := hCI hsub
    simpa using I.add_mem hsubI haI
  · rw [Submodule.mem_colon]
    intro s hs
    rw [smul_eq_mul, mul_comm]
    exact (Submodule.mem_colon.mp hs) r hrI

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- Every nonzero ideal `I` of `RingR p` is divisorial as a fractional ideal in
`FractionRing (RingR p)`. -/
theorem isDivisorial_coeIdeal_RingR (p : ℕ) [Fact p.Prime] {I : Ideal (RingR p)}
    (hI : I ≠ ⊥) :
    FractionalIdeal.IsDivisorial (I : FractionalIdeal (RingR p)⁰ (FractionRing (RingR p))) := by
  by_cases hItop : I = ⊤
  · subst hItop
    rw [FractionalIdeal.coeIdeal_top]
    exact FractionalIdeal.isDivisorial_one
  obtain ⟨c, hcI, hc0⟩ := (Submodule.ne_bot_iff I).mp hI
  have hcm : c ∈ maximalIdeal (RingR p) := le_maximalIdeal hItop hcI
  have hcc := colon_colon_eq_of_mem_maximalIdeal p hc0 hcm hcI
  let K := FractionRing (RingR p)
  let IF : FractionalIdeal (RingR p)⁰ K := (I : FractionalIdeal (RingR p)⁰ K)
  have hIF0 : IF ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI
  rw [FractionalIdeal.isDivisorial_iff]
  refine le_antisymm ?_ (FractionalIdeal.le_inv_inv IF)
  intro x hx
  have hx1 : x ∈ (1 : FractionalIdeal (RingR p)⁰ K) := by
    have hle : IF ≤ 1 := FractionalIdeal.coeIdeal_le_one
    have hle2 : (IF⁻¹)⁻¹ ≤ ((1 : FractionalIdeal (RingR p)⁰ K)⁻¹)⁻¹ :=
      FractionalIdeal.inv_inv_mono hle
    rw [inv_one, inv_one] at hle2
    exact hle2 hx
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (RingR p)⁰).mp hx1
  refine FractionalIdeal.mem_coeIdeal_of_mem (RingR p)⁰ ?_
  rw [← hcc, Submodule.mem_colon]
  intro d hd
  have hcK : algebraMap (RingR p) K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (RingR p) K)).mpr hc0
  let z : K := algebraMap (RingR p) K d / algebraMap (RingR p) K c
  have hz_inv : z ∈ IF⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hIF0]
    intro y hy
    obtain ⟨a, haI, rfl⟩ := (FractionalIdeal.mem_coeIdeal (RingR p)⁰).mp hy
    have hda : d * a ∈ Ideal.span {c} := (Submodule.mem_colon.mp hd) a haI
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hda
    have hzy : z * algebraMap (RingR p) K a = algebraMap (RingR p) K q := by
      dsimp [z]
      rw [div_mul_eq_mul_div, ← map_mul, hq, map_mul, mul_div_cancel_left₀ _ hcK]
    rw [hzy]
    exact FractionalIdeal.coe_mem_one (RingR p)⁰ q
  have hxz1 : algebraMap (RingR p) K r * z ∈ (1 : FractionalIdeal (RingR p)⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.inv_ne_zero hIF0)).mp hx z hz_inv
  obtain ⟨u, hu⟩ := (FractionalIdeal.mem_one_iff (RingR p)⁰).mp hxz1
  have hrd : algebraMap (RingR p) K (r * d) = algebraMap (RingR p) K (c * u) := by
    have h1 : algebraMap (RingR p) K r * z * algebraMap (RingR p) K c =
        algebraMap (RingR p) K u * algebraMap (RingR p) K c :=
      congrArg (· * algebraMap (RingR p) K c) hu.symm
    dsimp [z] at h1
    rw [mul_div_assoc', div_mul_cancel₀ _ hcK, ← map_mul] at h1
    rw [h1, map_mul, mul_comm]
  have hrd' : r * d = c * u := IsFractionRing.injective (RingR p) K hrd
  rw [Ideal.mem_span_singleton]
  exact ⟨u, hrd'⟩

attribute [-instance] Subalgebra.toCommSemiring Subalgebra.toSemiring Subalgebra.toRing in
/-- The local domain `RingR p` is a divisorial domain. -/
theorem isDivisorialDomain_RingR (p : ℕ) [Fact p.Prime] :
    Ring.IsDivisorialDomain (RingR p) :=
  (Ring.isDivisorialDomain_iff_forall_ideal (FractionRing (RingR p))).mpr fun _ hI ↦
    isDivisorial_coeIdeal_RingR p hI

end Divisoriality

end Papers.arxiv_2611_11357

end
