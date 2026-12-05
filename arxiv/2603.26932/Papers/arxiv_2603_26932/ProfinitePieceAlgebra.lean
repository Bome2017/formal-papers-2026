module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2603_26932.LocalPieceRings
public import Papers.arxiv_2603_26932.ProfiniteMatrixModel

import Mathlib.RingTheory.Nakayama
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Profinite Module Pieces, Base Change of Cokernels, and Product Probability Laws

This module formalizes the profinite base-change algebra, the profinite module pieces
`\widehat{𝓜}_{p, β} := 𝓜 ⊗_{\widehat{ℤ[X]}} R_{p, β}`, the `p`-adic lift invariance of condition
`\mathcal{D}_p^2`, and the countable product-measure factorization across primes and irreducible
polynomials in Sections 4.1, 4.3, 4.4, and Appendix B.2 of Nikita Lvov and Alexander Van Werde,
*On the satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`),
under standard Lean axioms.

## Main declarations

* `profinitePolyToLocalPieceAlgHom`, `profinitePolyToLocalPieceRing`,
  `profinitePolyToLocalPieceBorel`, `LocalPieceAlg`, `LocalPieceRing.profiniteAlgebra`,
  `map_profiniteHaar_profinitePolyToLocalPieceBorel`: canonical `ℤ[X]`-algebra projection
  `\widehat{ℤ[X]} →ₐ[ℤ[X]] R_{p, β}`, compatibility with `profinitePolyAlgEquiv`, continuity, and
  Haar pushforward.
* `profiniteModulePiece`, `profiniteModulePieceCongr`, `profiniteModulePieceCongrPolyPadic`,
  `matrixCokerBaseChangeEquiv`, `profiniteModulePieceMatrixCokerEquiv`,
  `profiniteModulePieceMatrixVecCokerEquiv`: `\widehat{𝓜}_{p, β} := 𝓜 ⊗_{\widehat{ℤ[X]}} R_{p, β}`
  and canonical right-exact base-change isomorphisms for `matrixCoker` and `matrixVecCoker`.
* `exists_polyPadic_X_sub_C_eq_add_mul_natCast`, `localPieceModLinearPadicIso_iff_modPolyIso`,
  `ProfiniteConditionW`, `ProfiniteConditionD1`, `ProfiniteConditionD2`: faithful definitions of
  conditions `\mathcal{W}_p`, `\mathcal{D}_p^1`, `\mathcal{D}_p^2` and independence of
  `\mathcal{D}_p^2` from the `p`-adic lift `a ∈ ℤ_[p]` of `a mod p`.
* `toReal_tprod_of_le_one`, `infinitePi_real_forall`, `infinitePi_real_all_or_unique`,
  `map_symMatrixVecPiMap_eq_infinitePi`, `map_rectMatrixVecPiMap_eq_infinitePi`,
  `primeIrred_infinitePi_map_prime`, `primeIrred_infinitePi_real_forall_primes`: countable product
  probability laws over `PrimeIrredIdx`, `MonicIrredPoly (ZMod p)`, and `Set Nat.Primes`.

## Source correspondence

* Section 4.1 (`eq:WeepyJar`, `eq:BoldAnt`, line 800): `profiniteModulePiece`,
  `matrixCokerBaseChangeEquiv`, `profiniteModulePieceMatrixCokerEquiv`.
* Section 4.3, Definition 4.7 (`def: ConditionW`) and Theorem 4.11 (`eq:AncientVine`,
  `eq:NiftyVine`): `ProfiniteConditionW`, `profiniteModulePieceMatrixVecCokerEquiv`,
  `infinitePi_real_all_or_unique`, `primeIrred_infinitePi_real_forall_primes`.
* Section 4.4, Definitions 4.12–4.13 (`def: ConditionD1`, `def: ConditionD2`) and Theorem 4.17
  (line 1347): `ProfiniteConditionD1`, `ProfiniteConditionD2`,
  `localPieceModLinearPadicIso_iff_modPolyIso`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Matrix Polynomial MeasureTheory Filter TensorProduct
open scoped ENNReal Topology Pointwise

universe u v

/-! ### Section 1: Profinite-to-local-piece `ℤ[X]`-algebra projections and scalar towers -/

/-- Canonical `ℤ[X]`-algebra projection from `ProfiniteRingCompletion (Polynomial ℤ)` to
`LocalPieceRing p β` for prime `p` and monic `β ∈ ℤ[X]`. -/
@[expose] noncomputable def profinitePolyToLocalPieceAlgHom (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) :
    ProfiniteRingCompletion (Polynomial ℤ) →ₐ[Polynomial ℤ] LocalPieceRing p β :=
  (LocalPieceRing.equivAdicCompletion p β).symm.toAlgHom.comp
    (profiniteToAdicPiece (maxIdealZX p β) (finite_poly_quot_pow p hβ))

/-- Ring homomorphism underlying `profinitePolyToLocalPieceAlgHom p β hβ`. -/
@[expose] noncomputable def profinitePolyToLocalPieceRing (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) :
    ProfiniteRingCompletion (Polynomial ℤ) →+* LocalPieceRing p β :=
  (profinitePolyToLocalPieceAlgHom p β hβ).toRingHom

@[simp] theorem profinitePolyToLocalPieceRing_algebraMap (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) (f : Polynomial ℤ) :
    profinitePolyToLocalPieceRing p β hβ
      (algebraMap (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) f) =
      algebraMap (Polynomial ℤ) (LocalPieceRing p β) f :=
  (profinitePolyToLocalPieceAlgHom p β hβ).commutes f

@[simp] theorem evalₐ_profinitePolyToLocalPieceRing (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) (k : ℕ) (r : ProfiniteRingCompletion (Polynomial ℤ)) :
    LocalPieceRing.evalₐ p β k (profinitePolyToLocalPieceRing p β hβ r) =
      profiniteProj ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩ r :=
  evalₐ_profiniteToAdicPiece (maxIdealZX p β) (finite_poly_quot_pow p hβ) k r

/-- Lift invariance of `profinitePolyToLocalPieceRing` under `localPieceRingCongr` when
`β₁ ≡ β₂ (mod p)`. -/
@[simp] theorem localPieceRingCongr_profinitePolyToLocalPieceRing (p : ℕ) [Fact p.Prime]
    {β₁ β₂ : Polynomial ℤ} (hβ₁ : β₁.Monic) (hβ₂ : β₂.Monic)
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    (r : ProfiniteRingCompletion (Polynomial ℤ)) :
    localPieceRingCongr h (profinitePolyToLocalPieceRing p β₁ hβ₁ r) =
      profinitePolyToLocalPieceRing p β₂ hβ₂ r := by
  refine LocalPieceRing.ext fun k ↦ ?_
  have hpow : (maxIdealZX p β₁) ^ k = (maxIdealZX p β₂) ^ k :=
    congr_arg (· ^ k) (maxIdealZX_eq_of_map_eq h)
  rw [evalₐ_localPieceRingCongr, evalₐ_profinitePolyToLocalPieceRing,
    evalₐ_profinitePolyToLocalPieceRing]
  let I₁ : FinIndexIdeal (Polynomial ℤ) := ⟨(maxIdealZX p β₁) ^ k, finite_poly_quot_pow p hβ₁ k⟩
  let I₂ : FinIndexIdeal (Polynomial ℤ) := ⟨(maxIdealZX p β₂) ^ k, finite_poly_quot_pow p hβ₂ k⟩
  have hcompat := profiniteProj_compat (I := I₁) (J := I₂) hpow.le r
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (profiniteProj I₁ r)
  rw [← hcompat, ← hf]; rfl

/-- Compatibility of `profinitePolyToLocalPieceRing` with `profinitePolyAlgEquiv` at
`idx : PrimeIrredIdx`. -/
theorem profinitePolyToLocalPieceRing_liftMonicPoly (idx : PrimeIrredIdx)
    (r : ProfiniteRingCompletion (Polynomial ℤ)) :
    let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
    profinitePolyToLocalPieceRing idx.1.1 (liftMonicPoly idx.2.1)
      (monic_liftMonicPoly idx.2.1) r = profinitePolyAlgEquiv r idx := by
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  rw [profinitePolyAlgEquiv_apply]
  refine LocalPieceRing.ext fun k ↦ ?_
  rw [evalₐ_profinitePolyToLocalPieceRing]
  exact (evalₐ_profiniteToAdicPiece (maxIdealZXAt idx) (finite_quot_maxIdealZXAt_pow idx) k r).symm

/-- Type wrapper equipping `LocalPieceRing p β` (`β.Monic`) with its canonical
`Algebra (ProfiniteRingCompletion (Polynomial ℤ))` instance. -/
@[expose] def LocalPieceAlg (p : ℕ) [_hp : Fact p.Prime] (β : Polynomial ℤ)
    (_hβ : β.Monic) : Type :=
  LocalPieceRing p β

namespace LocalPieceAlg

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (hβ : β.Monic)

noncomputable instance instCommRing : CommRing (LocalPieceAlg p β hβ) :=
  inferInstanceAs (CommRing (LocalPieceRing p β))

noncomputable instance instAlgebraPolyInt : Algebra (Polynomial ℤ) (LocalPieceAlg p β hβ) :=
  inferInstanceAs (Algebra (Polynomial ℤ) (LocalPieceRing p β))

noncomputable instance instAlgebraProfinitePoly :
    Algebra (ProfiniteRingCompletion (Polynomial ℤ)) (LocalPieceAlg p β hβ) :=
  (profinitePolyToLocalPieceRing p β hβ).toAlgebra

instance instIsScalarTowerPolyProfinite :
    IsScalarTower (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) (LocalPieceAlg p β hβ) :=
  IsScalarTower.of_algebraMap_eq fun f ↦ (profinitePolyToLocalPieceRing_algebraMap p β hβ f).symm

/-- Canonical `ℤ[X]`-algebra identification with `LocalPieceRing p β`. -/
@[expose] noncomputable def equivLocalPieceRing :
    LocalPieceAlg p β hβ ≃ₐ[Polynomial ℤ] LocalPieceRing p β := AlgEquiv.refl

end LocalPieceAlg

namespace LocalPieceRing

/-- Canonical `ProfiniteRingCompletion (Polynomial ℤ)`-algebra structure on `LocalPieceRing p β`
for prime `p` and monic `β ∈ ℤ[X]`. -/
@[expose, instance_reducible] noncomputable def profiniteAlgebra (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) :
    Algebra (ProfiniteRingCompletion (Polynomial ℤ)) (LocalPieceRing p β) :=
  (profinitePolyToLocalPieceRing p β hβ).toAlgebra

/-- Scalar-tower compatibility `ℤ[X] → \widehat{ℤ[X]} → LocalPieceRing p β`. -/
theorem isScalarTowerPolyProfinite (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (hβ : β.Monic) :
    let _ := profiniteAlgebra p β hβ
    IsScalarTower (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) (LocalPieceRing p β) :=
  let _ := profiniteAlgebra p β hβ
  IsScalarTower.of_algebraMap_eq fun f ↦ (profinitePolyToLocalPieceRing_algebraMap p β hβ f).symm

noncomputable instance instAlgebraProfinitePolyLift (p : ℕ) [Fact p.Prime]
    (γ : Polynomial (ZMod p)) :
    Algebra (ProfiniteRingCompletion (Polynomial ℤ)) (LocalPieceRing p (liftMonicPoly γ)) :=
  profiniteAlgebra p (liftMonicPoly γ) (monic_liftMonicPoly γ)

instance instIsScalarTowerPolyProfiniteLift (p : ℕ) [Fact p.Prime] (γ : Polynomial (ZMod p)) :
    IsScalarTower (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ))
      (LocalPieceRing p (liftMonicPoly γ)) :=
  isScalarTowerPolyProfinite p (liftMonicPoly γ) (monic_liftMonicPoly γ)

end LocalPieceRing

/-- Borel-wrapped `ℤ[X]`-algebra projection into `LocalPieceRingBorel p β hβ hirr`. -/
@[expose] noncomputable def profinitePolyToLocalPieceBorel (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    ProfiniteRingCompletion (Polynomial ℤ) →ₐ[Polynomial ℤ] LocalPieceRingBorel p β hβ hirr :=
  (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr).symm.toAlgHom.comp
    (profinitePolyToLocalPieceAlgHom p β hβ)

namespace LocalPieceRingBorel

noncomputable instance instAlgebraProfinitePoly (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Algebra (ProfiniteRingCompletion (Polynomial ℤ)) (LocalPieceRingBorel p β hβ hirr) :=
  (profinitePolyToLocalPieceBorel p β hβ hirr).toRingHom.toAlgebra

instance instIsScalarTowerPolyProfinite (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    IsScalarTower (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ))
      (LocalPieceRingBorel p β hβ hirr) :=
  IsScalarTower.of_algebraMap_eq fun f ↦
    ((profinitePolyToLocalPieceBorel p β hβ hirr).commutes f).symm

end LocalPieceRingBorel

/-- Continuity of `profinitePolyToLocalPieceBorel p β hβ hirr`. -/
theorem continuous_profinitePolyToLocalPieceBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Continuous (profinitePolyToLocalPieceBorel p β hβ hirr) := by
  rw [(LocalPieceRingBorel.isInducing_toPiFinQuotient p β hβ hirr).continuous_iff]
  refine continuous_pi fun k ↦ ?_
  have heq : (fun r ↦ (LocalPieceRingBorel.toPiFinQuotient p β hβ hirr ∘
      profinitePolyToLocalPieceBorel p β hβ hirr) r k) =
      profiniteProjFin ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩ := by
    ext r
    change LocalPieceRing.evalₐ p β k (profinitePolyToLocalPieceRing p β hβ r) =
      profiniteProj ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩ r
    exact evalₐ_profinitePolyToLocalPieceRing p β hβ k r
  rw [heq]; exact continuous_profiniteProjFin _

/-- Measurability of `profinitePolyToLocalPieceBorel p β hβ hirr`. -/
theorem measurable_profinitePolyToLocalPieceBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Measurable (profinitePolyToLocalPieceBorel p β hβ hirr) :=
  (continuous_profinitePolyToLocalPieceBorel p β hβ hirr).measurable

/-- Surjectivity of `profinitePolyToLocalPieceBorel p β hβ hirr`. -/
theorem surjective_profinitePolyToLocalPieceBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Function.Surjective (profinitePolyToLocalPieceBorel p β hβ hirr) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let idx : PrimeIrredIdx := ⟨⟨p, Fact.out⟩, ⟨β.map (Int.castRingHom (ZMod p)), hβ.map _, hirr⟩⟩
  have hmap : (liftMonicPoly idx.2.1).map (Int.castRingHom (ZMod p)) =
      β.map (Int.castRingHom (ZMod p)) := map_liftMonicPoly idx.2.1 idx.2.2.1
  intro y
  classical
  let y₀ : LocalPieceRing p β := LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr y
  let u : ∀ j : PrimeIrredIdx, LocalPieceRing j.1.1 (liftMonicPoly j.2.1) :=
    Function.update 0 idx ((localPieceRingCongr hmap).symm y₀)
  refine ⟨profinitePolyAlgEquiv.symm u, ?_⟩
  change profinitePolyToLocalPieceRing p β hβ (profinitePolyAlgEquiv.symm u) = y₀
  rw [← localPieceRingCongr_profinitePolyToLocalPieceRing p (monic_liftMonicPoly idx.2.1) hβ hmap,
    profinitePolyToLocalPieceRing_liftMonicPoly idx, profinitePolyAlgEquiv.apply_symm_apply]
  simp only [u, Function.update_self]
  exact (localPieceRingCongr hmap).apply_symm_apply y₀

/-- Pushing `profiniteHaar (Polynomial ℤ)` along `profinitePolyToLocalPieceBorel` yields
`localPieceHaar p β hβ hirr`. -/
theorem map_profiniteHaar_profinitePolyToLocalPieceBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (profiniteHaar (Polynomial ℤ)).map (profinitePolyToLocalPieceBorel p β hβ hirr) =
      localPieceHaar p β hβ hirr :=
  ((profinitePolyToLocalPieceBorel p β hβ hirr).toAddMonoidHom.measurePreserving
    (ν := localPieceHaar p β hβ hirr)
    (continuous_profinitePolyToLocalPieceBorel p β hβ hirr)
    (surjective_profinitePolyToLocalPieceBorel p β hβ hirr)
    (by rw [measure_univ, measure_univ])).map_eq

/-! ### Section 2: Profinite module pieces `\widehat{𝓜}_{p, β}` and cokernel base change -/

/-- The `(p, β)`-profinite piece `\widehat{𝓜}_{p, β} := 𝓜 ⊗_{\widehat{ℤ[X]}} R_{p, β}` of a
`ProfiniteRingCompletion (Polynomial ℤ)`-module `𝓜` (`main.tex` lines 800, 1014, 1240, 1253). -/
@[expose] def profiniteModulePiece (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (hβ : β.Monic)
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Type u :=
  TensorProduct (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜 (LocalPieceAlg p β hβ)

namespace profiniteModulePiece

section Instances

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) (hβ : β.Monic)

noncomputable instance instAddCommGroup (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    AddCommGroup (profiniteModulePiece p β hβ 𝓜) :=
  inferInstanceAs
    (AddCommGroup
      (TensorProduct (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜 (LocalPieceAlg p β hβ)))

noncomputable instance instModuleProfinite (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    Module (ProfiniteRingCompletion (Polynomial ℤ)) (profiniteModulePiece p β hβ 𝓜) :=
  inferInstanceAs
    (Module (ProfiniteRingCompletion (Polynomial ℤ))
      (TensorProduct (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜 (LocalPieceAlg p β hβ)))

noncomputable instance instModuleLocalPieceAlg (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    Module (LocalPieceAlg p β hβ) (profiniteModulePiece p β hβ 𝓜) :=
  AddEquiv.module (LocalPieceAlg p β hβ)
    (TensorProduct.comm (ProfiniteRingCompletion (Polynomial ℤ))
      (LocalPieceAlg p β hβ) 𝓜).symm.toAddEquiv

noncomputable instance instModuleLocalPieceRing (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    Module (LocalPieceRing p β) (profiniteModulePiece p β hβ 𝓜) :=
  Module.compHom (profiniteModulePiece p β hβ 𝓜)
    (LocalPieceAlg.equivLocalPieceRing p β hβ).symm.toRingHom

noncomputable instance instModulePolyInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    Module (Polynomial ℤ) (profiniteModulePiece p β hβ 𝓜) :=
  Module.compHom (profiniteModulePiece p β hβ 𝓜)
    (algebraMap (Polynomial ℤ) (LocalPieceRing p β))

noncomputable instance instModulePadicInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    Module ℤ_[p] (profiniteModulePiece p β hβ 𝓜) :=
  Module.compHom (profiniteModulePiece p β hβ 𝓜) (algebraMap ℤ_[p] (LocalPieceRing p β))

noncomputable instance instModulePolyPadicInt (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    Module (Polynomial ℤ_[p]) (profiniteModulePiece p β hβ 𝓜) :=
  Module.compHom (profiniteModulePiece p β hβ 𝓜)
    (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β))

/-- Elementary tensor `m ⊗ₜ r` inside `profiniteModulePiece p β hβ 𝓜`. -/
@[expose] noncomputable def tmul {𝓜 : Type u} [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] (m : 𝓜) (r : LocalPieceRing p β) :
    profiniteModulePiece p β hβ 𝓜 :=
  m ⊗ₜ[ProfiniteRingCompletion (Polynomial ℤ)]
    ((LocalPieceAlg.equivLocalPieceRing p β hβ).symm r)

/-- Induction principle on `profiniteModulePiece p β hβ 𝓜`. -/
@[elab_as_elim]
theorem induction_on {𝓜 : Type u} [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜]
    {motive : profiniteModulePiece p β hβ 𝓜 → Prop} (x : profiniteModulePiece p β hβ 𝓜)
    (tmul : ∀ (m : 𝓜) (r : LocalPieceRing p β), motive (tmul p β hβ m r))
    (add : ∀ x y : profiniteModulePiece p β hβ 𝓜, motive x → motive y → motive (x + y)) :
    motive x :=
  TensorProduct.inductionOn x tmul add

@[simp] theorem localPiece_smul_tmul {𝓜 : Type u} [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] (s r : LocalPieceRing p β) (m : 𝓜) :
    s • tmul p β hβ m r = tmul p β hβ m (s * r) := by rfl

@[simp] theorem profinite_smul_tmul {𝓜 : Type u} [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜]
    (c : ProfiniteRingCompletion (Polynomial ℤ)) (m : 𝓜) (r : LocalPieceRing p β) :
    c • tmul p β hβ m r = tmul p β hβ (c • m) r := by rfl

@[simp] theorem polyInt_smul_tmul {𝓜 : Type u} [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] (f : Polynomial ℤ) (m : 𝓜)
    (r : LocalPieceRing p β) :
    f • tmul p β hβ m r =
      tmul p β hβ m (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f * r) := by rfl

@[simp] theorem polyPadic_smul_tmul {𝓜 : Type u} [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] (Q : Polynomial ℤ_[p]) (m : 𝓜)
    (r : LocalPieceRing p β) :
    Q • tmul p β hβ m r =
      tmul p β hβ m (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) Q * r) := by rfl

instance instIsScalarTowerPolyIntLocalPiece (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    IsScalarTower (Polynomial ℤ) (LocalPieceRing p β) (profiniteModulePiece p β hβ 𝓜) where
  smul_assoc f s x := by
    induction x using profiniteModulePiece.induction_on with
    | tmul m r =>
        simp only [localPiece_smul_tmul, polyInt_smul_tmul, Algebra.smul_def, mul_assoc]
    | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]

instance instIsScalarTowerPolyPadicLocalPiece (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    IsScalarTower (Polynomial ℤ_[p]) (LocalPieceRing p β) (profiniteModulePiece p β hβ 𝓜) where
  smul_assoc Q s x := by
    induction x using profiniteModulePiece.induction_on with
    | tmul m r =>
        simp only [localPiece_smul_tmul, polyPadic_smul_tmul, Algebra.smul_def, mul_assoc]
    | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]

instance instIsScalarTowerPolyProfinite (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    IsScalarTower (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ))
      (profiniteModulePiece p β hβ 𝓜) where
  smul_assoc f c x := by
    induction x using profiniteModulePiece.induction_on with
    | tmul m r =>
        rw [profinite_smul_tmul, profinite_smul_tmul, polyInt_smul_tmul, Algebra.smul_def,
          mul_smul]
        have htmul : (algebraMap (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) f •
            (c • m)) ⊗ₜ[ProfiniteRingCompletion (Polynomial ℤ)]
            ((LocalPieceAlg.equivLocalPieceRing p β hβ).symm r) =
            (c • m) ⊗ₜ[ProfiniteRingCompletion (Polynomial ℤ)]
              (algebraMap (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) f •
                ((LocalPieceAlg.equivLocalPieceRing p β hβ).symm r)) :=
          TensorProduct.smul_tmul _ (c • m) _
        have hr_eq : algebraMap (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) f •
            ((LocalPieceAlg.equivLocalPieceRing p β hβ).symm r) =
            (LocalPieceAlg.equivLocalPieceRing p β hβ).symm
              (algebraMap (Polynomial ℤ) (LocalPieceRing p β) f * r) := by
          change profinitePolyToLocalPieceRing p β hβ
              (algebraMap (Polynomial ℤ) (ProfiniteRingCompletion (Polynomial ℤ)) f) * r =
            algebraMap (Polynomial ℤ) (LocalPieceRing p β) f * r
          rw [profinitePolyToLocalPieceRing_algebraMap]
        exact htmul.trans (congr_arg ((c • m) ⊗ₜ[ProfiniteRingCompletion (Polynomial ℤ)] ·) hr_eq)
    | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]

/-- Functorial `LocalPieceRing p β`-linear equivalence induced by
`e : 𝓜₁ ≃ₗ[ProfiniteRingCompletion (Polynomial ℤ)] 𝓜₂`. -/
noncomputable def mapLinearEquiv {𝓜₁ : Type u} {𝓜₂ : Type v}
    [AddCommGroup 𝓜₁] [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜₁]
    [AddCommGroup 𝓜₂] [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜₂]
    (e : 𝓜₁ ≃ₗ[ProfiniteRingCompletion (Polynomial ℤ)] 𝓜₂) :
    profiniteModulePiece p β hβ 𝓜₁ ≃ₗ[LocalPieceRing p β] profiniteModulePiece p β hβ 𝓜₂ :=
  let f : profiniteModulePiece p β hβ 𝓜₁ ≃+ profiniteModulePiece p β hβ 𝓜₂ :=
    (LinearEquiv.rTensor (LocalPieceAlg p β hβ) e).toAddEquiv
  { f with
    map_smul' := fun s x ↦ by
      change f (s • x) = s • f x
      induction x using profiniteModulePiece.induction_on with
      | tmul m r => rfl
      | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add] }

end Instances

end profiniteModulePiece

/-- Lift congruence `profiniteModulePiece p β₁ hβ₁ 𝓜 ≃ₗ[ℤ_[p][X]] profiniteModulePiece p β₂ hβ₂ 𝓜`
when `β₁ ≡ β₂ (mod p)`. -/
noncomputable def profiniteModulePieceCongrPolyPadic (p : ℕ) [Fact p.Prime]
    {β₁ β₂ : Polynomial ℤ} (hβ₁ : β₁.Monic) (hβ₂ : β₂.Monic)
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    profiniteModulePiece p β₁ hβ₁ 𝓜 ≃ₗ[Polynomial ℤ_[p]] profiniteModulePiece p β₂ hβ₂ 𝓜 := by
  let g : LocalPieceAlg p β₁ hβ₁ ≃ₗ[ProfiniteRingCompletion (Polynomial ℤ)]
      LocalPieceAlg p β₂ hβ₂ :=
    { (localPieceRingCongr h).toAddEquiv with
      map_smul' := fun c r ↦ by
        let r₀ : LocalPieceRing p β₁ := LocalPieceAlg.equivLocalPieceRing p β₁ hβ₁ r
        change localPieceRingCongr h (profinitePolyToLocalPieceRing p β₁ hβ₁ c * r₀) =
          profinitePolyToLocalPieceRing p β₂ hβ₂ c * localPieceRingCongr h r₀
        rw [map_mul, localPieceRingCongr_profinitePolyToLocalPieceRing p hβ₁ hβ₂ h c] }
  let ev : profiniteModulePiece p β₁ hβ₁ 𝓜 ≃+ profiniteModulePiece p β₂ hβ₂ 𝓜 :=
    (LinearEquiv.lTensor 𝓜 g).toAddEquiv
  refine { ev with map_smul' := fun Q x ↦ ?_ }
  change ev (Q • x) = Q • ev x
  induction x using profiniteModulePiece.induction_on with
  | tmul m r =>
      change profiniteModulePiece.tmul p β₂ hβ₂ m
          (localPieceRingCongr h (algebraMap (Polynomial ℤ_[p]) _ Q * r)) =
        profiniteModulePiece.tmul p β₂ hβ₂ m
          (algebraMap (Polynomial ℤ_[p]) _ Q * localPieceRingCongr h r)
      rw [map_mul, localPieceRingCongr_algebraMap_polyPadic]
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

/-- `ℤ[X]`-linear lift congruence `profiniteModulePiece p β₁ hβ₁ 𝓜 ≃ₗ[ℤ[X]]
profiniteModulePiece p β₂ hβ₂ 𝓜` when `β₁ ≡ β₂ (mod p)`. -/
noncomputable def profiniteModulePieceCongr (p : ℕ) [Fact p.Prime]
    {β₁ β₂ : Polynomial ℤ} (hβ₁ : β₁.Monic) (hβ₂ : β₂.Monic)
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] :
    profiniteModulePiece p β₁ hβ₁ 𝓜 ≃ₗ[Polynomial ℤ] profiniteModulePiece p β₂ hβ₂ 𝓜 :=
  let e := profiniteModulePieceCongrPolyPadic p hβ₁ hβ₂ h 𝓜
  { e.toAddEquiv with
    map_smul' := fun f x ↦ by
      change e (f • x) = f • e x
      have hf1 : (f : Polynomial ℤ) • x = (f.map (algebraMap ℤ ℤ_[p])) • x := by
        induction x using profiniteModulePiece.induction_on with
        | tmul m r =>
            rw [profiniteModulePiece.polyInt_smul_tmul, profiniteModulePiece.polyPadic_smul_tmul,
              LocalPieceRing.algebraMap_polyPadic_map_int]
        | add u v hu hv => rw [smul_add, smul_add, hu, hv]
      have hf2 : (f : Polynomial ℤ) • e x = (f.map (algebraMap ℤ ℤ_[p])) • e x := by
        induction e x using profiniteModulePiece.induction_on with
        | tmul m r =>
            rw [profiniteModulePiece.polyInt_smul_tmul, profiniteModulePiece.polyPadic_smul_tmul,
              LocalPieceRing.algebraMap_polyPadic_map_int]
        | add u v hu hv => rw [smul_add, smul_add, hu, hv]
      rw [hf1, hf2]
      exact e.map_smul (f.map (algebraMap ℤ ℤ_[p])) x }

@[simp] theorem profiniteModulePieceCongr_tmul (p : ℕ) [Fact p.Prime]
    {β₁ β₂ : Polynomial ℤ} (hβ₁ : β₁.Monic) (hβ₂ : β₂.Monic)
    (h : β₁.map (Int.castRingHom (ZMod p)) = β₂.map (Int.castRingHom (ZMod p)))
    {𝓜 : Type u} [AddCommGroup 𝓜] [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜]
    (m : 𝓜) (r : LocalPieceRing p β₁) :
    profiniteModulePieceCongr p hβ₁ hβ₂ h 𝓜 (profiniteModulePiece.tmul p β₁ hβ₁ m r) =
      profiniteModulePiece.tmul p β₂ hβ₂ m (localPieceRingCongr h r) := by rfl

/-- Canonical right-exactness base-change isomorphism `(matrixCoker X) ⊗_A B ≃ₗ[A]
matrixCoker (X.map (algebraMap A B))` for any commutative `A`-algebra `B` and `n × m` matrix `X`. -/
noncomputable def matrixCokerBaseChangeEquiv (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] {n m : ℕ} (X : Matrix (Fin n) (Fin m) A) :
    TensorProduct A (matrixCoker X) B ≃ₗ[A] matrixCoker (X.map (algebraMap A B)) := by
  let φ := algebraMap A B
  let X' := X.map φ
  let mapVec : (Fin n → A) →ₗ[A] matrixCoker X' :=
    { toFun := fun v ↦ matrixCokerMk X' (fun i ↦ φ (v i))
      map_add' := fun v₁ v₂ ↦ by
        have h : (fun i ↦ φ ((v₁ + v₂) i)) = (fun i ↦ φ (v₁ i)) + (fun i ↦ φ (v₂ i)) := by
          ext i; simp
        rw [h, map_add]
      map_smul' := fun a v ↦ by
        simp only [RingHom.id_apply]
        have h : (fun i ↦ φ ((a • v) i)) = a • (fun i ↦ φ (v i)) := by
          ext i; dsimp [φ]; simp [Algebra.smul_def]
        rw [h]; exact ((matrixCokerMk X').restrictScalars A).map_smul a _ }
  have hker_fwd : LinearMap.range (Matrix.mulVecLin X) ≤ LinearMap.ker mapVec := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    change matrixCokerMk X' (fun i ↦ φ ((X *ᵥ u) i)) = 0
    have hmv : (fun i ↦ φ ((X *ᵥ u) i)) = X' *ᵥ (fun j ↦ φ (u j)) := by
      ext i; simp [X', mulVec, dotProduct]
    rw [hmv, matrixCokerMk_mulVec]
  let qMap : matrixCoker X →ₗ[A] matrixCoker X' := Submodule.liftQ _ mapVec hker_fwd
  let fwd : TensorProduct A (matrixCoker X) B →ₗ[A] matrixCoker X' :=
    TensorProduct.lift
      { toFun := fun q ↦
          { toFun := fun b ↦ b • qMap q
            map_add' := fun b₁ b₂ ↦ add_smul b₁ b₂ (qMap q)
            map_smul' := fun a b ↦ by simp [Algebra.smul_def, mul_smul] }
        map_add' := fun q₁ q₂ ↦ LinearMap.ext fun b ↦ by simp [smul_add]
        map_smul' := fun a q ↦ LinearMap.ext fun b ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, qMap.map_smul, RingHom.id_apply,
            LinearMap.smul_apply]
          rw [← algebraMap_smul B a (qMap q), ← algebraMap_smul B a (b • qMap q),
            ← mul_smul, ← mul_smul, mul_comm] }
  let invVec : (Fin n → B) →ₗ[B] (TensorProduct A B (matrixCoker X)) :=
    { toFun := fun w ↦ ∑ i : Fin n, (w i) ⊗ₜ[A] (matrixCokerMk X (Pi.single i 1))
      map_add' := fun w₁ w₂ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun b w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (b * w i) ⊗ₜ[A] _ = b • ((w i) ⊗ₜ[A] _)
        rw [← smul_eq_mul, TensorProduct.smul_tmul'] }
  have hker_inv : LinearMap.range (Matrix.mulVecLin X') ≤ LinearMap.ker invVec := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
    change (∑ i : Fin n, ((X' *ᵥ u) i) ⊗ₜ[A] matrixCokerMk X (Pi.single i 1)) = 0
    have hexpand : ∀ i : Fin n,
        ((X' *ᵥ u) i) ⊗ₜ[A] matrixCokerMk X (Pi.single i 1) =
          ∑ j : Fin m, (u j) ⊗ₜ[A] (X i j • matrixCokerMk X (Pi.single i 1)) := fun i ↦ by
      have hmv_i : (X' *ᵥ u) i = ∑ j : Fin m, φ (X i j) * u j := by
        simp [X', mulVec, dotProduct]
      rw [hmv_i, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsmul_ij : φ (X i j) * u j = X i j • u j := (Algebra.smul_def (X i j) (u j)).symm
      rw [hsmul_ij, TensorProduct.smul_tmul]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← TensorProduct.tmul_sum]
    have hsum_mk : (∑ i : Fin n, X i j • matrixCokerMk X (Pi.single i 1)) =
        matrixCokerMk X (∑ i : Fin n, X i j • Pi.single i 1) := by
      simp_rw [← (matrixCokerMk X).map_smul]; exact (map_sum (matrixCokerMk X) _ _).symm
    have hcol : (∑ i : Fin n, X i j • (Pi.single i 1 : Fin n → A)) = X *ᵥ Pi.single j 1 := by
      ext k; simp [mulVec, dotProduct, Pi.single_apply]
    rw [hsum_mk, hcol, matrixCokerMk_mulVec, TensorProduct.tmul_zero]
  let invLeft : matrixCoker X' →ₗ[B] TensorProduct A B (matrixCoker X) :=
    Submodule.liftQ _ invVec hker_inv
  let inv : matrixCoker X' →ₗ[A] TensorProduct A (matrixCoker X) B :=
    (TensorProduct.comm A B (matrixCoker X)).toLinearMap.comp (invLeft.restrictScalars A)
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    obtain ⟨w, rfl⟩ := matrixCokerMk_surjective X' y
    have hinv_mk : inv (matrixCokerMk X' w) =
        ∑ i : Fin n, (matrixCokerMk X (Pi.single i 1)) ⊗ₜ[A] (w i) := by
      change TensorProduct.comm A B (matrixCoker X)
        (∑ i : Fin n, (w i) ⊗ₜ[A] (matrixCokerMk X (Pi.single i 1))) = _
      rw [map_sum]; rfl
    rw [hinv_mk, map_sum]
    have hterm : ∀ i : Fin n,
        fwd ((matrixCokerMk X (Pi.single i 1)) ⊗ₜ[A] (w i)) =
          matrixCokerMk X' (w i • (Pi.single i 1 : Fin n → B)) := fun i ↦ by
      change w i • matrixCokerMk X' (fun k ↦ φ ((Pi.single i 1 : Fin n → A) k)) = _
      rw [← (matrixCokerMk X').map_smul]; congr 1; ext k; simp [Pi.single_apply]
    simp_rw [hterm, ← map_sum]; congr 1; ext k; simp [Pi.single_apply]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul q b =>
        obtain ⟨v, rfl⟩ := matrixCokerMk_surjective X q
        have hfwd_mk : fwd ((matrixCokerMk X v) ⊗ₜ[A] b) =
            matrixCokerMk X' (fun i ↦ b * φ (v i)) := by
          change b • matrixCokerMk X' (fun i ↦ φ (v i)) = _
          rw [← (matrixCokerMk X').map_smul]; rfl
        have hinv_mk : inv (matrixCokerMk X' (fun i ↦ b * φ (v i))) =
            ∑ i : Fin n, (matrixCokerMk X (Pi.single i 1)) ⊗ₜ[A] (b * φ (v i)) := by
          change TensorProduct.comm A B (matrixCoker X)
            (∑ i : Fin n, (b * φ (v i)) ⊗ₜ[A] (matrixCokerMk X (Pi.single i 1))) = _
          rw [map_sum]; rfl
        rw [hfwd_mk, hinv_mk]
        have hterm : ∀ i : Fin n,
            (matrixCokerMk X (Pi.single i 1)) ⊗ₜ[A] (b * φ (v i)) =
              (v i • matrixCokerMk X (Pi.single i 1)) ⊗ₜ[A] b := fun i ↦ by
          have hb : b * φ (v i) = v i • b := by dsimp [φ]; rw [mul_comm, Algebra.smul_def]
          rw [hb, ← TensorProduct.smul_tmul]
        simp_rw [hterm, ← TensorProduct.sum_tmul, ← (matrixCokerMk X).map_smul, ← map_sum]
        have hv : (∑ i : Fin n, v i • (Pi.single i 1 : Fin n → A)) = v := by
          ext k; simp [Pi.single_apply]
        rw [hv]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]

@[simp] theorem matrixCokerBaseChangeEquiv_tmul (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] {n m : ℕ} (X : Matrix (Fin n) (Fin m) A) (v : Fin n → A) (b : B) :
    matrixCokerBaseChangeEquiv A B X ((matrixCokerMk X v) ⊗ₜ[A] b) =
      matrixCokerMk (X.map (algebraMap A B)) (fun i ↦ b * algebraMap A B (v i)) := by
  change b • matrixCokerMk (X.map (algebraMap A B)) (fun i ↦ algebraMap A B (v i)) = _
  rw [← (matrixCokerMk _).map_smul]; rfl

/-- Left-tensor `B`-linear form `B ⊗_A matrixCoker X ≃ₗ[B] matrixCoker (X.map (algebraMap A B))`. -/
noncomputable def matrixCokerTensorLeftEquiv (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] {n m : ℕ} (X : Matrix (Fin n) (Fin m) A) :
    TensorProduct A B (matrixCoker X) ≃ₗ[B] matrixCoker (X.map (algebraMap A B)) :=
  let eA := (TensorProduct.comm A B (matrixCoker X)).trans (matrixCokerBaseChangeEquiv A B X)
  { eA.toAddEquiv with
    map_smul' := fun b x ↦ by
      change eA (b • x) = b • eA x
      induction x using TensorProduct.inductionOn with
      | tmul b' q =>
          obtain ⟨v, rfl⟩ := matrixCokerMk_surjective X q
          change matrixCokerBaseChangeEquiv A B X ((matrixCokerMk X v) ⊗ₜ[A] (b * b')) =
            b • matrixCokerBaseChangeEquiv A B X ((matrixCokerMk X v) ⊗ₜ[A] b')
          rw [matrixCokerBaseChangeEquiv_tmul, matrixCokerBaseChangeEquiv_tmul,
            ← (matrixCokerMk _).map_smul]
          congr 1; funext i; simp [mul_assoc]
      | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, hx₁, hx₂, map_add, smul_add] }

/-- Base-change isomorphism `\widehat{𝓜}_{p, β} ≃ₗ[R_{p, β}] matrixCoker (M_{p, β})` for
`𝓜 = matrixCoker M` (`main.tex` line 800, line 1262). -/
noncomputable def profiniteModulePieceMatrixCokerEquiv (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) (ProfiniteRingCompletion (Polynomial ℤ))) :
    profiniteModulePiece p β hβ (matrixCoker M) ≃ₗ[LocalPieceRing p β]
      matrixCoker (M.map (profinitePolyToLocalPieceRing p β hβ)) := by
  let e0 : profiniteModulePiece p β hβ (matrixCoker M) ≃+
      matrixCoker (M.map (profinitePolyToLocalPieceRing p β hβ)) :=
    (matrixCokerBaseChangeEquiv (ProfiniteRingCompletion (Polynomial ℤ))
      (LocalPieceAlg p β hβ) M).toAddEquiv
  refine { e0 with map_smul' := fun s x ↦ ?_ }
  change e0 (s • x) = s • e0 x
  induction x using profiniteModulePiece.induction_on with
  | tmul q r =>
      obtain ⟨v, rfl⟩ := matrixCokerMk_surjective M q
      have h1 : e0 (s • profiniteModulePiece.tmul p β hβ (matrixCokerMk M v) r) =
          matrixCokerMk (M.map (profinitePolyToLocalPieceRing p β hβ))
            (fun i ↦ (s * r) * profinitePolyToLocalPieceRing p β hβ (v i)) :=
        matrixCokerBaseChangeEquiv_tmul (ProfiniteRingCompletion (Polynomial ℤ))
          (LocalPieceAlg p β hβ) M v ((LocalPieceAlg.equivLocalPieceRing p β hβ).symm (s * r))
      have h2 : e0 (profiniteModulePiece.tmul p β hβ (matrixCokerMk M v) r) =
          matrixCokerMk (M.map (profinitePolyToLocalPieceRing p β hβ))
            (fun i ↦ r * profinitePolyToLocalPieceRing p β hβ (v i)) :=
        matrixCokerBaseChangeEquiv_tmul (ProfiniteRingCompletion (Polynomial ℤ))
          (LocalPieceAlg p β hβ) M v ((LocalPieceAlg.equivLocalPieceRing p β hβ).symm r)
      rw [h1, h2, ← (matrixCokerMk (M.map (profinitePolyToLocalPieceRing p β hβ))).map_smul]
      congr 1; funext i; exact mul_assoc s r _
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]

/-- `ℤ[X]`-linear form of `profiniteModulePieceMatrixCokerEquiv`. -/
noncomputable def profiniteModulePieceMatrixCokerPolyEquiv (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) (ProfiniteRingCompletion (Polynomial ℤ))) :
    profiniteModulePiece p β hβ (matrixCoker M) ≃ₗ[Polynomial ℤ]
      matrixCoker (M.map (profinitePolyToLocalPieceRing p β hβ)) :=
  (profiniteModulePieceMatrixCokerEquiv p β hβ M).restrictScalars (Polynomial ℤ)

/-- Base-change isomorphism `\widehat{𝓜}_{p, β} ≃ₗ[R_{p, β}] matrixVecCoker (M_{p, β}) (ζ_{p, β})`
for `𝓜 = matrixVecCoker M ζ` (`main.tex` line 1022). -/
noncomputable def profiniteModulePieceMatrixVecCokerEquiv (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) (ProfiniteRingCompletion (Polynomial ℤ)))
    (ζ : Fin n → ProfiniteRingCompletion (Polynomial ℤ)) :
    profiniteModulePiece p β hβ (matrixVecCoker M ζ) ≃ₗ[LocalPieceRing p β]
      matrixVecCoker (M.map (profinitePolyToLocalPieceRing p β hβ))
        (fun i ↦ profinitePolyToLocalPieceRing p β hβ (ζ i)) :=
  let φ := profinitePolyToLocalPieceRing p β hβ
  have hmap : (concatCols M (vecToCol ζ)).map φ =
      concatCols (M.map φ) (vecToCol fun i ↦ φ (ζ i)) := by
    ext i j; simp only [map_apply, concatCols_apply]
    rcases finSumFinEquiv.symm j with j₁ | j₂ <;> rfl
  (profiniteModulePieceMatrixCokerEquiv p β hβ (concatCols M (vecToCol ζ))).trans
    (Submodule.quotEquivOfEq _ _ (congr_arg (fun A ↦ LinearMap.range (Matrix.mulVecLin A)) hmap))

/-- `ℤ[X]`-linear form of `profiniteModulePieceMatrixVecCokerEquiv`. -/
noncomputable def profiniteModulePieceMatrixVecCokerPolyEquiv (p : ℕ) [Fact p.Prime]
    (β : Polynomial ℤ) (hβ : β.Monic) {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) (ProfiniteRingCompletion (Polynomial ℤ)))
    (ζ : Fin n → ProfiniteRingCompletion (Polynomial ℤ)) :
    profiniteModulePiece p β hβ (matrixVecCoker M ζ) ≃ₗ[Polynomial ℤ]
      matrixVecCoker (M.map (profinitePolyToLocalPieceRing p β hβ))
        (fun i ↦ profinitePolyToLocalPieceRing p β hβ (ζ i)) :=
  (profiniteModulePieceMatrixVecCokerEquiv p β hβ M ζ).restrictScalars (Polynomial ℤ)

/-! ### Section 3: `p`-adic lift invariance of `\mathcal{D}_p^2` and conditions `\mathcal{W}_p`,
`\mathcal{D}_p^1`, `\mathcal{D}_p^2` -/

/-- Canonical `ℤ[X]`-linear identification between `N ⧸ (f • ⊤)` (`Submodule ℤ[X]`) and
`N ⧸ (algebraMap ℤ[X] R f • ⊤)` (`Submodule R`) for any `ℤ[X]`-tower `R`-module `N`. -/
noncomputable def quotSMulTopPolyEquivRing {R : Type u} [CommRing R] [Algebra (Polynomial ℤ) R]
    {N : Type v} [AddCommGroup N] [Module R N] [Module (Polynomial ℤ) N]
    [IsScalarTower (Polynomial ℤ) R N] (f : Polynomial ℤ) :
    (N ⧸ (f • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (N ⧸ ((algebraMap (Polynomial ℤ) R f) • (⊤ : Submodule R N))) :=
  Submodule.quotEquivOfEq (f • (⊤ : Submodule (Polynomial ℤ) N))
    (((algebraMap (Polynomial ℤ) R f) • (⊤ : Submodule R N)).restrictScalars (Polynomial ℤ))
    (by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_top, true_and, algebraMap_smul])

/-- For any `a : ℤ_[p]` and `β ∈ ℤ[X]` with `β mod p = X - C (PadicInt.toZMod a)`, the images of
`X - C a ∈ ℤ_[p][X]` and `β ∈ ℤ[X]` in `LocalPieceRing p β` differ by a multiple of `p`. -/
theorem exists_polyPadic_X_sub_C_eq_add_mul_natCast (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    {β : Polynomial ℤ}
    (hβ_mod : β.map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (PadicInt.toZMod a)) :
    ∃ c : LocalPieceRing p β,
      algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (Polynomial.X - Polynomial.C a) =
        algebraMap (Polynomial ℤ) (LocalPieceRing p β) β + (p : LocalPieceRing p β) * c := by
  let a₀ : ℤ := ((PadicInt.toZMod a).val : ℤ)
  have ha₀_mod : (a₀ : ZMod p) = PadicInt.toZMod a := by
    dsimp [a₀]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hpoly_zero : (β - (Polynomial.X - Polynomial.C a₀)).map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, ha₀_mod, hβ_mod, sub_self]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (mem_span_natCast_poly_of_map_zmod_eq_zero hpoly_zero)
  have hpadic_ker : a - (a₀ : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_intCast, ha₀_mod, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hpadic_ker
  obtain ⟨u, hu⟩ := hpadic_ker
  refine ⟨-(algebraMap (Polynomial ℤ) (LocalPieceRing p β) q +
      algebraMap ℤ_[p] (LocalPieceRing p β) u), ?_⟩
  have hXa₀ : algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β)
      (Polynomial.X - Polynomial.C (a₀ : ℤ_[p])) =
      algebraMap (Polynomial ℤ) (LocalPieceRing p β) (Polynomial.X - Polynomial.C a₀) := by
    rw [← LocalPieceRing.algebraMap_polyPadic_map_intCast p β (Polynomial.X - Polynomial.C a₀)]
    simp
  have hβ_split : algebraMap (Polynomial ℤ) (LocalPieceRing p β) β =
      algebraMap (Polynomial ℤ) (LocalPieceRing p β) (Polynomial.X - Polynomial.C a₀) +
        (p : LocalPieceRing p β) * algebraMap (Polynomial ℤ) (LocalPieceRing p β) q := by
    have hβ_eq : β = (Polynomial.X - Polynomial.C a₀) + (p : Polynomial ℤ) * q := by
      rw [← hq]; ring
    have hmap := congr_arg (algebraMap (Polynomial ℤ) (LocalPieceRing p β)) hβ_eq
    rw [map_add, map_mul, map_natCast] at hmap
    exact hmap
  have ha_split : algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β)
      (Polynomial.X - Polynomial.C a) =
      algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β)
        (Polynomial.X - Polynomial.C (a₀ : ℤ_[p])) -
        (p : LocalPieceRing p β) * algebraMap ℤ_[p] (LocalPieceRing p β) u := by
    have ha_eq : a = (a₀ : ℤ_[p]) + (p : ℤ_[p]) * u := by
      calc a = (a₀ : ℤ_[p]) + (a - (a₀ : ℤ_[p])) := by ring
        _ = (a₀ : ℤ_[p]) + (p : ℤ_[p]) * u := by rw [hu]
    rw [map_sub, map_sub, LocalPieceRing.algebraMap_polyPadic_C,
      LocalPieceRing.algebraMap_polyPadic_C, ha_eq, map_add, map_mul, map_natCast]
    ring
  rw [ha_split, hXa₀, hβ_split]; ring

private lemma ideal_sup_span_eq_maximal_iff {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) {p₀ π₀ π₁ c : R}
    (hmax : IsLocalRing.maximalIdeal R = Ideal.span {p₀, π₀})
    (hrel : π₁ = π₀ + p₀ * c) (hnotmem : π₀ ∉ I ⊔ Ideal.span {p₀}) :
    I ⊔ Ideal.span {π₁} = IsLocalRing.maximalIdeal R ↔
      I ⊔ Ideal.span {π₀} = IsLocalRing.maximalIdeal R := by
  have hp_mem : p₀ ∈ IsLocalRing.maximalIdeal R := by rw [hmax]; exact Ideal.subset_span (by simp)
  have hπ₀_mem : π₀ ∈ IsLocalRing.maximalIdeal R := by rw [hmax]; exact Ideal.subset_span (by simp)
  have hπ₁_mem : π₁ ∈ IsLocalRing.maximalIdeal R :=
    hrel ▸ add_mem hπ₀_mem ((IsLocalRing.maximalIdeal R).mul_mem_right c hp_mem)
  have hmax₁ : IsLocalRing.maximalIdeal R = Ideal.span {p₀, π₁} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr fun x hx ↦ ?_)
    · rw [hmax, Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff.mp hx, show π₀ = π₁ - p₀ * c by rw [hrel]; ring]
        exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_right c _ (Ideal.subset_span (by simp)))
    · rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hp_mem
      · exact Set.mem_singleton_iff.mp hx ▸ hπ₁_mem
  have hnotmem₁ : π₁ ∉ I ⊔ Ideal.span {p₀} := fun hmem₁ ↦ hnotmem (by
    rw [show π₀ = π₁ - p₀ * c by rw [hrel]; ring]
    exact sub_mem hmem₁ (Submodule.mem_sup_right (Ideal.mul_mem_right c _
      (Ideal.mem_span_singleton_self p₀))))
  have hstep : ∀ {α₀ α₁ d : R}, α₁ = α₀ + p₀ * d → α₀ ∉ I ⊔ Ideal.span {p₀} →
      p₀ ∈ I ⊔ Ideal.span {α₀} → p₀ ∈ I ⊔ Ideal.span {α₁} := by
    intro α₀ α₁ d hd hnot hmem
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg
    have hr_mem : r ∈ IsLocalRing.maximalIdeal R := by
      by_contra hr_not
      obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hr_not
      have hmul_mem : α₀ * (u : R) ∈ I ⊔ Ideal.span {p₀} := by
        rw [eq_sub_of_add_eq' hfg]
        exact sub_mem (Submodule.mem_sup_right (Ideal.mem_span_singleton_self p₀))
          (Submodule.mem_sup_left hf)
      have hα₀ : α₀ = (α₀ * (u : R)) * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      exact hnot (hα₀ ▸ (I ⊔ Ideal.span {p₀}).mul_mem_right (↑u⁻¹) hmul_mem)
    have h1_not : 1 + r * d ∉ IsLocalRing.maximalIdeal R := fun h1m ↦
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        ((Ideal.eq_top_iff_one _).mpr (by
          rw [show (1 : R) = (1 + r * d) - r * d by ring]
          exact sub_mem h1m ((IsLocalRing.maximalIdeal R).mul_mem_right d hr_mem)))
    obtain ⟨v, hv⟩ := IsLocalRing.notMem_maximalIdeal.mp h1_not
    have hpv : p₀ * (v : R) ∈ I ⊔ Ideal.span {α₁} := by
      rw [hv, show p₀ * (1 + r * d) = f + α₁ * r by rw [hd, ← hfg]; ring]
      exact add_mem (Submodule.mem_sup_left hf)
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
    have hp_eq : p₀ = (p₀ * (v : R)) * ↑v⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    exact hp_eq ▸ (I ⊔ Ideal.span {α₁}).mul_mem_right (↑v⁻¹) hpv
  have hiff₀ : I ⊔ Ideal.span {π₀} = IsLocalRing.maximalIdeal R ↔ p₀ ∈ I ⊔ Ideal.span {π₀} :=
    ⟨fun heq ↦ heq ▸ hp_mem, fun hp₀ ↦ le_antisymm
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).mpr hπ₀_mem))
      (by rw [hmax, Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact hp₀
          · rw [Set.mem_singleton_iff.mp hx]
            exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self π₀))⟩
  have hiff₁ : I ⊔ Ideal.span {π₁} = IsLocalRing.maximalIdeal R ↔ p₀ ∈ I ⊔ Ideal.span {π₁} :=
    ⟨fun heq ↦ heq ▸ hp_mem, fun hp₁ ↦ le_antisymm
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).mpr hπ₁_mem))
      (by rw [hmax₁, Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact hp₁
          · rw [Set.mem_singleton_iff.mp hx]
            exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self π₁))⟩
  rw [hiff₁, hiff₀]
  exact ⟨hstep (by rw [hrel]; ring : π₀ = π₁ + p₀ * (-c)) hnotmem₁, hstep hrel hnotmem⟩

/-- Lift independence of the second condition in Definition 4.13 (`def: ConditionD2`,
`main.tex` line 1249 & Theorem 4.17 line 1347): for any finitely generated `LocalPieceRing p β`-
module `N` satisfying `N / p N ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (X - C ā)^2`, the condition
`N / (X - C a) N ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (X - C ā)` depends only on `ā = PadicInt.toZMod a` and is
equivalent to `N / β N ≃ₗ[ℤ[X]] (ZMod p)[X] ⧸ (X - C ā)`. -/
theorem localPieceModLinearPadicIso_iff_modPolyIso (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    {β : Polynomial ℤ}
    (hβ_mod : β.map (Int.castRingHom (ZMod p)) =
      Polynomial.X - Polynomial.C (PadicInt.toZMod a))
    {N : Type u} [AddCommGroup N] [Module (LocalPieceRing p β) N] [Module (Polynomial ℤ) N]
    [IsScalarTower (Polynomial ℤ) (LocalPieceRing p β) N] [Module.Finite (LocalPieceRing p β) N]
    (hmod_p : Nonempty ((N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N)))
      ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ 2}))) :
    Nonempty ((N ⧸ ((algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β)
        (Polynomial.X - Polynomial.C a)) • (⊤ : Submodule (LocalPieceRing p β) N)))
      ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) ↔
    Nonempty ((N ⧸ (β • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) := by
  have hirr : Irreducible (β.map (Int.castRingHom (ZMod p))) :=
    hβ_mod ▸ Polynomial.irreducible_X_sub_C (PadicInt.toZMod a)
  let R := LocalPieceRing p β
  let _ : IsLocalRing R := isLocalRing_localPieceRing p hirr
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {(p : R), algebraMap (Polynomial ℤ) R β} :=
    maximalIdeal_localPieceRing p hirr
  obtain ⟨e_p⟩ := hmod_p
  have hp_alg : algebraMap (Polynomial ℤ) R (p : Polynomial ℤ) = (p : R) := map_natCast _ p
  let e_p' : (N ⧸ ((p : R) • (⊤ : Submodule R N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ 2}) :=
    ((Submodule.quotEquivOfEq _ _ (by rw [hp_alg])).restrictScalars (Polynomial ℤ)).symm.trans
      ((quotSMulTopPolyEquivRing (R := R) (p : Polynomial ℤ)).symm.trans e_p)
  obtain ⟨q₁, hq₁⟩ := Submodule.mkQ_surjective ((p : R) • (⊤ : Submodule R N)) (e_p'.symm 1)
  have hq₁_one : e_p' (Submodule.mkQ _ q₁) = 1 := by rw [hq₁, e_p'.apply_symm_apply]
  let Φ : R →ₗ[R] N := LinearMap.toSpanSingleton R N q₁
  have hΦ_surj : Function.Surjective Φ := by
    let Q := N ⧸ LinearMap.range Φ
    have hQ_top : (⊤ : Submodule R Q) ≤
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R Q) := by
      rintro q -
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range Φ) q
      obtain ⟨f_bar, hf_bar⟩ := Ideal.Quotient.mk_surjective (e_p' (Submodule.mkQ _ y))
      obtain ⟨f, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
        ZMod.intCast_surjective f_bar
      have he_eq : e_p' (Submodule.mkQ _ y) = e_p' (Submodule.mkQ _ (f • q₁)) := by
        have hf_smul : Submodule.mkQ ((p : R) • (⊤ : Submodule R N)) (f • q₁) =
            f • Submodule.mkQ _ q₁ := by
          rw [← algebraMap_smul R f q₁, LinearMap.map_smul, algebraMap_smul]
        rw [← hf_bar, hf_smul, e_p'.map_smul, hq₁_one, Algebra.smul_def, mul_one]; rfl
      have hdiff_mem : y - f • q₁ ∈ (p : R) • (⊤ : Submodule R N) := by
        rw [← Submodule.ker_mkQ ((p : R) • (⊤ : Submodule R N)), LinearMap.mem_ker, map_sub,
          sub_eq_zero]
        exact e_p'.injective he_eq
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at hdiff_mem
      obtain ⟨z, hz⟩ := hdiff_mem
      have hfq0 : Submodule.mkQ (LinearMap.range Φ) (f • q₁) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact ⟨algebraMap (Polynomial ℤ) R f,
          by rw [LinearMap.toSpanSingleton_apply, algebraMap_smul]⟩
      have hq_eq : Submodule.mkQ (LinearMap.range Φ) y =
          (p : R) • Submodule.mkQ (LinearMap.range Φ) z := by
        rw [← LinearMap.map_smul, hz, map_sub, hfq0, sub_zero]
      rw [hq_eq]
      exact Submodule.smul_mem_smul (by rw [hmax]; exact Ideal.subset_span (by simp))
        Submodule.mem_top
    have hjac : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
      rw [Ring.jacobson_eq_sInf_isMaximal]
      exact le_sInf fun J hJ ↦ (IsLocalRing.eq_maximalIdeal hJ).ge
    have hbot : (⊤ : Submodule R Q) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) ⊤
        Module.Finite.fg_top hQ_top hjac
    rw [← LinearMap.range_eq_top]
    refine top_unique fun y _ ↦ ?_
    have hy0 : Submodule.mkQ (LinearMap.range Φ) y = 0 :=
      (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
    exact (Submodule.ker_mkQ (LinearMap.range Φ)) ▸ LinearMap.mem_ker.mp hy0
  let I : Ideal R := LinearMap.ker Φ
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    have hq₁_0 : q₁ = 0 := by
      have h1I : (1 : R) ∈ I := htop ▸ Submodule.mem_top
      simpa [I, Φ] using LinearMap.mem_ker.mp h1I
    have h10 : (1 : Polynomial (ZMod p) ⧸ Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ 2}) =
        0 := by rw [← hq₁_one, hq₁_0, map_zero, map_zero]
    have hmon := hβ_mod ▸ Polynomial.monic_X_sub_C (PadicInt.toZMod a)
    have hdvd1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)
    have hdeg0 := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
    rw [Polynomial.natDegree_one, hmon.natDegree_pow, hβ_mod, Polynomial.natDegree_X_sub_C] at hdeg0
    omega
  have hI_le : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI_ne_top
  let π₀ : R := algebraMap (Polynomial ℤ) R β
  let π₁ : R := algebraMap (Polynomial ℤ_[p]) R (Polynomial.X - Polynomial.C a)
  obtain ⟨c, hc⟩ := exists_polyPadic_X_sub_C_eq_add_mul_natCast p a hβ_mod
  have hnotmem : π₀ ∉ I ⊔ Ideal.span {(p : R)} := by
    intro hmem
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hg
    have hβq₁ : β • q₁ ∈ (p : R) • (⊤ : Submodule R N) := by
      rw [← algebraMap_smul R β q₁, show algebraMap (Polynomial ℤ) R β = π₀ from rfl, ← hfg,
        add_smul, show f • q₁ = 0 from LinearMap.mem_ker.mp hf, zero_add, mul_smul]
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      exact ⟨s • q₁, rfl⟩
    have he0 : e_p' (Submodule.mkQ _ (β • q₁)) = 0 := by
      have h0 : Submodule.mkQ ((p : R) • (⊤ : Submodule R N)) (β • q₁) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hβq₁
      rw [h0, map_zero]
    have hmk_smul : Submodule.mkQ ((p : R) • (⊤ : Submodule R N)) (β • q₁) =
        β • Submodule.mkQ _ q₁ := by
      rw [← algebraMap_smul R β q₁, LinearMap.map_smul, algebraMap_smul]
    rw [hmk_smul, e_p'.map_smul, hq₁_one, Algebra.smul_def, mul_one] at he0
    change Ideal.Quotient.mk (Ideal.span {(β.map (Int.castRingHom (ZMod p))) ^ 2})
      (β.map (Int.castRingHom (ZMod p))) = 0 at he0
    have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he0)
    have hmon := hβ_mod ▸ Polynomial.monic_X_sub_C (PadicInt.toZMod a)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
    rw [hmon.natDegree_pow, hβ_mod, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hquot_equiv : ∀ r : R,
      Nonempty ((N ⧸ (r • (⊤ : Submodule R N))) ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) ↔
        I ⊔ Ideal.span {r} = IsLocalRing.maximalIdeal R := fun r ↦ by
    let ψ : R →ₗ[R] N ⧸ (r • (⊤ : Submodule R N)) :=
      (Submodule.mkQ (r • (⊤ : Submodule R N))).comp Φ
    have hψ_surj : Function.Surjective ψ :=
      (Submodule.mkQ_surjective (r • (⊤ : Submodule R N))).comp hΦ_surj
    have hψ_ker : LinearMap.ker ψ = I ⊔ Ideal.span {r} := by
      ext x
      simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply,
        ← LinearMap.mem_ker (f := Submodule.mkQ _), Submodule.ker_mkQ,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨t, rfl⟩ := hΦ_surj z
        change r • (t • q₁) = x • q₁ at hz
        have hmem_I : x - r * t ∈ I := by
          rw [LinearMap.mem_ker]
          change (x - r * t) • q₁ = 0
          rw [sub_smul, mul_smul, hz, sub_self]
        rw [show x = (x - r * t) + t * r by ring]
        exact add_mem (Submodule.mem_sup_left hmem_I)
          (Submodule.mem_sup_right (Ideal.mul_mem_left _ t (Ideal.mem_span_singleton_self r)))
      · intro hx
        obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hj
        refine ⟨t • q₁, ?_⟩
        change r • (t • q₁) = (i + r * t) • q₁
        rw [add_smul, show i • q₁ = 0 from LinearMap.mem_ker.mp hi, zero_add, mul_smul]
    let er : (R ⧸ (I ⊔ Ideal.span {r})) ≃ₗ[R] (N ⧸ (r • (⊤ : Submodule R N))) :=
      (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective hψ_surj)
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hmon := hβ_mod ▸ Polynomial.monic_X_sub_C (PadicInt.toZMod a)
    have hcard_F : Nat.card (Polynomial (ZMod p) ⧸
        Ideal.span {β.map (Int.castRingHom (ZMod p))}) = p := by
      rw [Nat.card_congr (polyQuotMonicLinearEquiv hmon).toEquiv, Nat.card_fun, Nat.card_fin,
        Nat.card_zmod, hβ_mod, Polynomial.natDegree_X_sub_C, pow_one]
    refine ⟨fun ⟨e_iso⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have hr_mem : r ∈ IsLocalRing.maximalIdeal R := by
        by_contra hr_not
        obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hr_not
        have htop : I ⊔ Ideal.span {(u : R)} = ⊤ :=
          (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup_right
            (Ideal.mem_span_singleton.mpr ⟨↑u⁻¹, (Units.mul_inv u).symm⟩))
        have htop_sub : Subsingleton (R ⧸ (I ⊔ Ideal.span {(u : R)})) := htop ▸ inferInstance
        have hsub : Subsingleton (Polynomial (ZMod p) ⧸
            Ideal.span {β.map (Int.castRingHom (ZMod p))}) :=
          ((er.restrictScalars (Polynomial ℤ)).trans e_iso).toEquiv.subsingleton_congr.mp htop_sub
        have hcard1 : Nat.card (Polynomial (ZMod p) ⧸
            Ideal.span {β.map (Int.castRingHom (ZMod p))}) = 1 := @Nat.card_unique _ ⟨0⟩ hsub
        have := (Fact.out : p.Prime).ne_one
        omega
      have hle_Jm : I ⊔ Ideal.span {r} ≤ IsLocalRing.maximalIdeal R :=
        sup_le hI_le ((Ideal.span_singleton_le_iff_mem _).mpr hr_mem)
      refine le_antisymm hle_Jm ?_
      have hcard_m : Nat.card (R ⧸ IsLocalRing.maximalIdeal R) = p :=
        (Nat.card_congr (residueFieldEquivPolyZModQuot p hirr).toEquiv).trans hcard_F
      have hcard_J : Nat.card (R ⧸ (I ⊔ Ideal.span {r})) = p :=
        (Nat.card_congr ((er.restrictScalars (Polynomial ℤ)).trans e_iso).toEquiv).trans hcard_F
      have hfin_J : Finite (R ⧸ (I ⊔ Ideal.span {r})) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_J]; exact (Fact.out : p.Prime).ne_zero)
      have hfin_m : Finite (R ⧸ IsLocalRing.maximalIdeal R) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_m]; exact (Fact.out : p.Prime).ne_zero)
      let _ : Fintype (R ⧸ (I ⊔ Ideal.span {r})) := @Fintype.ofFinite _ hfin_J
      let _ : Fintype (R ⧸ IsLocalRing.maximalIdeal R) := @Fintype.ofFinite _ hfin_m
      have hbij : Function.Bijective (Ideal.Quotient.factor hle_Jm) :=
        (Fintype.bijective_iff_surjective_and_card _).mpr
          ⟨Ideal.Quotient.factor_surjective hle_Jm, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_J, hcard_m]⟩
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hbij.injective
        ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero _).symm))
    · refine ⟨(er.symm.restrictScalars (Polynomial ℤ)).trans
        (((Ideal.quotientEquivAlgOfEq (Polynomial ℤ) heq).toLinearEquiv).trans
          (residueFieldAlgEquivPolyZModQuot p hirr).toLinearEquiv)⟩
  have hβ_equiv : Nonempty ((N ⧸ (β • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) ↔
      Nonempty ((N ⧸ (π₀ • (⊤ : Submodule R N))) ≃ₗ[Polynomial ℤ]
        (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))})) :=
    ⟨fun ⟨e⟩ ↦ ⟨(quotSMulTopPolyEquivRing (R := R) β).symm.trans e⟩,
      fun ⟨e⟩ ↦ ⟨(quotSMulTopPolyEquivRing (R := R) β).trans e⟩⟩
  rw [hβ_equiv, hquot_equiv π₁, hquot_equiv π₀]
  exact ideal_sup_span_eq_maximal_iff hI_le hmax hc hnotmem

/-- Branch `(W1)` of Condition `\mathcal{W}_p` (Definition 4.7, `def: ConditionW`). -/
@[expose] def ProfiniteConditionW1 (p : ℕ) [Fact p.Prime] (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Prop :=
  ∀ (β : Polynomial ℤ) (hβ : β.Monic),
    Irreducible (β.map (Int.castRingHom (ZMod p))) →
      Subsingleton (profiniteModulePiece p β hβ 𝓜)

/-- Branch `(W2)` of Condition `\mathcal{W}_p` (Definition 4.7, `def: ConditionW`). -/
@[expose] def ProfiniteConditionW2 (p : ℕ) [Fact p.Prime] (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Prop :=
  ∃ a : ℤ,
    Nonempty (profiniteModulePiece p (Polynomial.X - Polynomial.C a) (Polynomial.monic_X_sub_C a) 𝓜
      ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (a : ZMod p)})) ∧
    ∀ (β : Polynomial ℤ) (hβ : β.Monic),
      Irreducible (β.map (Int.castRingHom (ZMod p))) →
      β.map (Int.castRingHom (ZMod p)) ≠ Polynomial.X - Polynomial.C (a : ZMod p) →
        Subsingleton (profiniteModulePiece p β hβ 𝓜)

/-- Condition `\mathcal{W}_p` (`def: ConditionW`, `main.tex` lines 1010–1018). -/
@[expose] def ProfiniteConditionW (p : ℕ) [Fact p.Prime] (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Prop :=
  ProfiniteConditionW1 p 𝓜 ∨ ProfiniteConditionW2 p 𝓜

/-- Single-piece `(D1)` predicate `N / p N ≅ 0 ∨ N / p N ≅ \mathbb{F}_p[X] / (β mod p)`
(`eq:DarkTea`, `main.tex` line 1242). -/
@[expose] def ProfinitePieceDarkTea (p : ℕ) (β : Polynomial ℤ) (N : Type u) [AddCommGroup N]
    [Module (Polynomial ℤ) N] : Prop :=
  Subsingleton (N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ∨
    Nonempty ((N ⧸ ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) N))) ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {β.map (Int.castRingHom (ZMod p))}))

/-- Condition `\mathcal{D}_p^1` (`def: ConditionD1`, `main.tex` lines 1238–1244). -/
@[expose] def ProfiniteConditionD1 (p : ℕ) [Fact p.Prime] (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Prop :=
  ∀ (β : Polynomial ℤ) (hβ : β.Monic),
    Irreducible (β.map (Int.castRingHom (ZMod p))) →
      ProfinitePieceDarkTea p β (profiniteModulePiece p β hβ 𝓜)

/-- Condition `\mathcal{D}_p^2` (`def: ConditionD2`, `main.tex` lines 1245–1251), using the
`p`-adic scalar action of `X - C a ∈ ℤ_[p][X]` on `\widehat{𝓜}_{p, x - a}`. -/
@[expose] def ProfiniteConditionD2 (p : ℕ) [Fact p.Prime] (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (ProfiniteRingCompletion (Polynomial ℤ)) 𝓜] : Prop :=
  ∃ a : ℤ_[p],
    let a₀ : ℤ := ((PadicInt.toZMod a).val : ℤ)
    let βₐ : Polynomial ℤ := Polynomial.X - Polynomial.C a₀
    let hβₐ : βₐ.Monic := Polynomial.monic_X_sub_C a₀
    (∀ (β : Polynomial ℤ) (hβ : β.Monic),
      Irreducible (β.map (Int.castRingHom (ZMod p))) →
      β.map (Int.castRingHom (ZMod p)) ≠ Polynomial.X - Polynomial.C (PadicInt.toZMod a) →
        ProfinitePieceDarkTea p β (profiniteModulePiece p β hβ 𝓜)) ∧
    Nonempty ((profiniteModulePiece p βₐ hβₐ 𝓜 ⧸
        ((p : Polynomial ℤ) • (⊤ : Submodule (Polynomial ℤ) (profiniteModulePiece p βₐ hβₐ 𝓜))))
      ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X - Polynomial.C (PadicInt.toZMod a)) ^ 2})) ∧
    Nonempty ((profiniteModulePiece p βₐ hβₐ 𝓜 ⧸
        ((algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p βₐ) (Polynomial.X - Polynomial.C a)) •
          (⊤ : Submodule (LocalPieceRing p βₐ) (profiniteModulePiece p βₐ hβₐ 𝓜))))
      ≃ₗ[Polynomial ℤ]
      (Polynomial (ZMod p) ⧸ Ideal.span {Polynomial.X - Polynomial.C (PadicInt.toZMod a)}))

/-! ### Section 4: Countable `Measure.infinitePi` product probability laws (`eq:AncientVine`,
`eq:NiftyVine`) -/

/-- For any family `a : ι → ℝ≥0∞` with `∀ i, a i ≤ 1`, `(∏' i, a i).toReal = ∏' i, (a i).toReal`
unconditionally (including when both infinite products equal `0`). -/
theorem toReal_tprod_of_le_one {ι : Type*} (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≤ 1) :
    (∏' i, a i).toReal = ∏' i, (a i).toReal := by
  have hanti : Antitone (fun s : Finset ι ↦ ∏ i ∈ s, a i) :=
    fun _ _ h ↦ Finset.prod_le_prod_of_subset_of_le_one h fun i _ _ ↦ ha i
  have htend : Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, a i) atTop (𝓝 (∏' i, a i)) := by
    rw [ENNReal.tprod_eq_iInf_prod ha]
    exact tendsto_atTop_iInf hanti
  have hle1 : (∏' i, a i) ≤ 1 := by
    rw [ENNReal.tprod_eq_iInf_prod ha]
    exact (iInf_le (fun s : Finset ι ↦ ∏ i ∈ s, a i) ∅).trans_eq Finset.prod_empty
  have hne_top : (∏' i, a i) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hfin_toReal : ∀ s : Finset ι, (∏ i ∈ s, a i).toReal = ∏ i ∈ s, (a i).toReal := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, ENNReal.toReal_mul, ih]
  have hreal : HasProd (fun i ↦ (a i).toReal) (∏' i, a i).toReal :=
    ((ENNReal.tendsto_toReal hne_top).comp htend).congr hfin_toReal
  exact hreal.tprod_eq.symm

/-- Real probability of `{ ω | ∀ i, ω i ∈ A i }` under `Measure.infinitePi μ` on a countable index
type `ι`. -/
theorem infinitePi_real_forall {ι : Type*} [Countable ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : ∀ i, Set (Ω i)} (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.infinitePi μ).real { ω | ∀ i, ω i ∈ A i } = ∏' i, (μ i).real (A i) := by
  have hset : { ω : ∀ i, Ω i | ∀ i, ω i ∈ A i } = Set.univ.pi A := by ext ω; simp
  rw [Measure.real, hset, Measure.infinitePi_pi_univ μ hA,
    toReal_tprod_of_le_one _ (fun _ ↦ prob_le_one)]
  rfl

/-- Real probability of `{ ω | ∀ i ∈ s, ω i ∈ A i }` under `Measure.infinitePi μ` for a countable
subset `s : Set ι`. -/
theorem infinitePi_real_forall_mem {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] {s : Set ι} (hs : s.Countable)
    {A : ∀ i, Set (Ω i)} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (Measure.infinitePi μ).real { ω | ∀ i ∈ s, ω i ∈ A i } =
      ∏' i : s, (μ i.1).real (A i.1) := by
  have hset : { ω : ∀ i, Ω i | ∀ i ∈ s, ω i ∈ A i } = s.pi A := by ext ω; simp
  rw [Measure.real, hset, Measure.infinitePi_pi_of_countable μ hs hA,
    toReal_tprod_of_le_one _ (fun _ ↦ prob_le_one)]
  rfl

/-- Abstract `eq:AncientVine` / `eq:UnripePug` product-and-sum probability formula on
`Measure.infinitePi μ`: if `idx : α → ι` is injective (`Fintype α`) and `Q a` is disjoint from
`P (idx a)`, the event `(∀ i, ω i ∈ P i) ∨ (∃ a, ω (idx a) ∈ Q a ∧ ∀ i ≠ idx a, ω i ∈ P i)` is
measurable and has probability `(∏' i, μ_i(P_i)) + ∑ a, μ_{idx a}(Q_a) * ∏'_{i ≠ idx a} μ_i(P_i)`.
-/
theorem infinitePi_real_all_or_unique {ι α : Type*} [Countable ι] [Fintype α]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {idx : α → ι} (hidx : Function.Injective idx)
    {P : ∀ i, Set (Ω i)} {Q : ∀ a : α, Set (Ω (idx a))}
    (hP : ∀ i, MeasurableSet (P i)) (hQ : ∀ a, MeasurableSet (Q a))
    (hdisj : ∀ a : α, Disjoint (P (idx a)) (Q a)) :
    MeasurableSet { ω : ∀ i, Ω i |
        (∀ i, ω i ∈ P i) ∨ ∃ a : α, ω (idx a) ∈ Q a ∧ ∀ i, i ≠ idx a → ω i ∈ P i } ∧
      (Measure.infinitePi μ).real { ω : ∀ i, Ω i |
        (∀ i, ω i ∈ P i) ∨ ∃ a : α, ω (idx a) ∈ Q a ∧ ∀ i, i ≠ idx a → ω i ∈ P i } =
        (∏' i, (μ i).real (P i)) +
          ∑ a : α, (μ (idx a)).real (Q a) *
            ∏' (i : { i : ι // i ≠ idx a }), (μ i.1).real (P i.1) := by
  classical
  let E₀ : Set (∀ i, Ω i) := { ω | ∀ i, ω i ∈ P i }
  let E : α → Set (∀ i, Ω i) := fun a ↦
    { ω | ω (idx a) ∈ Q a ∧ ∀ i, i ≠ idx a → ω i ∈ P i }
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = Set.univ.pi P := by ext ω; simp [E₀]
    rw [heq]; exact MeasurableSet.univ_pi hP
  have hE_eq_pi : ∀ a : α, E a = Set.univ.pi (fun i ↦
      if h : i = idx a then h ▸ Q a else P i) := fun a ↦ by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun ⟨hq, hp⟩ i ↦ ?_, fun hall ↦ ⟨by simpa using hall (idx a), fun i hne ↦ ?_⟩⟩
    · split_ifs with h
      · subst h; exact hq
      · exact hp i h
    · simpa [hne] using hall i
  have hE_meas : ∀ a : α, MeasurableSet (E a) := fun a ↦ by
    rw [hE_eq_pi a]; refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs with h
    · subst h; exact hQ a
    · exact hP i
  have hUnion : { ω : ∀ i, Ω i |
      (∀ i, ω i ∈ P i) ∨ ∃ a : α, ω (idx a) ∈ Q a ∧ ∀ i, i ≠ idx a → ω i ∈ P i } =
      E₀ ∪ ⋃ a : α, E a := by ext ω; simp [E₀, E]
  have hmeas_all : MeasurableSet (E₀ ∪ ⋃ a : α, E a) :=
    hE₀_meas.union (MeasurableSet.iUnion hE_meas)
  refine ⟨hUnion ▸ hmeas_all, ?_⟩
  have hdisj_0 : Disjoint E₀ (⋃ a : α, E a) := by
    rw [Set.disjoint_left]; rintro ω h0 hU
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hU
    exact Set.disjoint_left.mp (hdisj a) (h0 (idx a)) ha.1
  have hpw : ∀ a₁ ∈ (Finset.univ : Finset α), ∀ a₂ ∈ (Finset.univ : Finset α),
      a₁ ≠ a₂ → Disjoint (E a₁) (E a₂) := fun a₁ _ a₂ _ hne ↦ by
    rw [Set.disjoint_left]; rintro ω h₁ h₂
    have hidx_ne : idx a₁ ≠ idx a₂ := fun heq ↦ hne (hidx heq)
    exact Set.disjoint_left.mp (hdisj a₁) (h₂.2 (idx a₁) hidx_ne) h₁.1
  rw [hUnion, measureReal_union hdisj_0 (MeasurableSet.iUnion hE_meas),
    infinitePi_real_forall μ hP]
  have hiUnion_eq : (⋃ a : α, E a) = ⋃ a ∈ (Finset.univ : Finset α), E a := by simp
  rw [hiUnion_eq, measureReal_biUnion_finset hpw (fun a _ ↦ hE_meas a)]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprob_Ea : (Measure.infinitePi μ).real (E a) =
      ∏' i : ι, (μ i).real (if h : i = idx a then h ▸ Q a else P i) := by
    let Ea_set : ∀ i, Set (Ω i) := fun i ↦ if h : i = idx a then h ▸ Q a else P i
    have hEa_meas : ∀ i, MeasurableSet (Ea_set i) := fun i ↦ by
      dsimp only [Ea_set]; split_ifs with h
      · subst h; exact hQ a
      · exact hP i
    have hEa_set : E a = { ω | ∀ i, ω i ∈ Ea_set i } := by
      rw [hE_eq_pi a]; ext ω; simp [Ea_set]
    rw [hEa_set]
    exact infinitePi_real_forall μ hEa_meas
  rw [hprob_Ea]
  let f : ι → ℝ≥0∞ := fun i ↦ μ i (if h : i = idx a then h ▸ Q a else P i)
  have hf_le : ∀ i, f i ≤ 1 := fun _ ↦ prob_le_one
  have hf_anti : Antitone (fun T : Finset ι ↦ ∏ i ∈ T, f i) :=
    fun _ _ h ↦ Finset.prod_le_prod_of_subset_of_le_one h fun i _ _ ↦ hf_le i
  have hf_sub_anti : Antitone (fun S : Finset { i : ι // i ≠ idx a } ↦ ∏ j ∈ S, f j.1) :=
    fun _ _ h ↦ Finset.prod_le_prod_of_subset_of_le_one h fun j _ _ ↦ hf_le j.1
  have hf_split : (∏' i : ι, f i) = f (idx a) * ∏' (j : { i : ι // i ≠ idx a }), f j.1 := by
    apply tendsto_nhds_unique (f := fun S : Finset { i : ι // i ≠ idx a } ↦
      f (idx a) * ∏ j ∈ S, f j.1) (l := atTop)
    · let emb : { i : ι // i ≠ idx a } ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let liftS : Finset { i : ι // i ≠ idx a } → Finset ι := fun S ↦ insert (idx a) (S.map emb)
      have hlift : Tendsto liftS atTop atTop := by
        rw [tendsto_atTop_atTop]; intro T
        refine ⟨T.subtype (· ≠ idx a), fun S hS x hx ↦ ?_⟩
        by_cases hx0 : x = idx a
        · subst hx0; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨⟨x, hx0⟩, hS (Finset.mem_subtype.mpr hx), rfl⟩)
      have ht_all : Tendsto (fun T : Finset ι ↦ ∏ i ∈ T, f i) atTop (𝓝 (∏' i, f i)) := by
        rw [ENNReal.tprod_eq_iInf_prod hf_le]; exact tendsto_atTop_iInf hf_anti
      refine (ht_all.comp hlift).congr fun S ↦ ?_
      have hnot : idx a ∉ S.map emb := by
        intro hm; obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hm; exact hy rfl
      rw [Function.comp_apply, Finset.prod_insert hnot, Finset.prod_map]; rfl
    · have ht_sub : Tendsto (fun S : Finset { i : ι // i ≠ idx a } ↦ ∏ j ∈ S, f j.1) atTop
          (𝓝 (∏' (j : { i : ι // i ≠ idx a }), f j.1)) := by
        rw [ENNReal.tprod_eq_iInf_prod (f := fun j : { i : ι // i ≠ idx a } ↦ f j.1)
          (fun j ↦ hf_le j.1)]
        exact tendsto_atTop_iInf hf_sub_anti
      exact ENNReal.Tendsto.const_mul ht_sub (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top
        (hf_le (idx a))))
  have htoReal := congr_arg ENNReal.toReal hf_split
  rw [toReal_tprod_of_le_one f hf_le, ENNReal.toReal_mul,
    toReal_tprod_of_le_one (fun j : { i : ι // i ≠ idx a } ↦ f j.1) (fun j ↦ hf_le j.1)] at htoReal
  have hf_idx : (f (idx a)).toReal = (μ (idx a)).real (Q a) := by simp [f, Measure.real]
  have hf_sub : (fun j : { i : ι // i ≠ idx a } ↦ (f j.1).toReal) =
      fun j ↦ (μ j.1).real (P j.1) := by ext j; simp [f, j.2, Measure.real]
  rw [hf_idx, hf_sub] at htoReal
  exact htoReal

private lemma map_sumPi_infinitePi_comm {J₁ J₂ ι : Type*} [Fintype J₁] [Fintype J₂]
    {G : Type*} [MeasurableSpace G] {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ) :
    ((Measure.pi fun _ : J₁ ↦ μG).prod (Measure.pi fun _ : J₂ ↦ μG)).map
        (fun (uv : (J₁ → G) × (J₂ → G)) (i : ι) ↦
          (fun j₁ : J₁ ↦ f (uv.1 j₁) i, fun j₂ : J₂ ↦ f (uv.2 j₂) i)) =
      Measure.infinitePi (fun i : ι ↦
        (Measure.pi fun _ : J₁ ↦ μ i).prod (Measure.pi fun _ : J₂ ↦ μ i)) := by
  let J := J₁ ⊕ J₂
  let splitG := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ↦ G)
  let splitR (i : ι) := MeasurableEquiv.sumPiEquivProdPi (fun _ : J ↦ R i)
  have hsumG : (Measure.pi fun _ : J ↦ μG).map splitG =
      (Measure.pi fun _ : J₁ ↦ μG).prod (Measure.pi fun _ : J₂ ↦ μG) :=
    (measurePreserving_sumPiEquivProdPi (X := fun _ : J ↦ G) (fun _ ↦ μG)).map_eq
  have hsumR : ∀ i : ι, (Measure.pi fun _ : J ↦ μ i).map (splitR i) =
      (Measure.pi fun _ : J₁ ↦ μ i).prod (Measure.pi fun _ : J₂ ↦ μ i) :=
    fun i ↦ (measurePreserving_sumPiEquivProdPi (X := fun _ : J ↦ R i) (fun _ ↦ μ i)).map_eq
  have hmeas_pair : Measurable (fun (uv : (J₁ → G) × (J₂ → G)) (i : ι) ↦
      (fun j₁ : J₁ ↦ f (uv.1 j₁) i, fun j₂ : J₂ ↦ f (uv.2 j₂) i)) :=
    Measurable.of_eval fun i ↦
      (Measurable.of_eval fun j₁ ↦
        ((measurable_pi_apply i).comp hf).comp
          ((measurable_pi_apply j₁).comp measurable_fst)).prodMk
      (Measurable.of_eval fun j₂ ↦
        ((measurable_pi_apply i).comp hf).comp
          ((measurable_pi_apply j₂).comp measurable_snd))
  have h1 : (Measure.pi fun _ : J ↦ μG).map (fun (w : J → G) (j : J) ↦ f (w j)) =
      Measure.pi fun _ : J ↦ Measure.infinitePi μ := by
    have hsf : ∀ _ : J, SigmaFinite (μG.map f) := fun _ ↦ by rw [hmap]; infer_instance
    rw [Measure.pi_map_pi (fun _ ↦ hf.aemeasurable)]; simp only [hmap]
  let sigmaSwap : (Sigma fun _ : J ↦ ι) ≃ (Sigma fun _ : ι ↦ J) :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun q ↦ ⟨q.2, q.1⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let e1 := (MeasurableEquiv.piCurry (fun (_ : J) (i : ι) ↦ R i)).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun p : Sigma fun _ : ι ↦ J ↦ R p.1) sigmaSwap
  let e3 := MeasurableEquiv.piCurry (fun (i : ι) (_ : J) ↦ R i)
  have hmeas_g : Measurable (fun (w : J → G) (j : J) ↦ f (w j)) :=
    Measurable.of_eval fun j ↦ hf.comp (measurable_pi_apply j)
  have hswap : (Measure.pi fun _ : J ↦ μG).map (fun (w : J → G) (i : ι) (j : J) ↦ f (w j) i) =
      Measure.infinitePi (fun i : ι ↦ Measure.pi fun _ : J ↦ μ i) := by
    have hcomp : (fun (w : J → G) (i : ι) (j : J) ↦ f (w j) i) =
        e3 ∘ e2 ∘ e1 ∘ (fun (w : J → G) (j : J) ↦ f (w j)) := rfl
    rw [hcomp, ← Measure.map_map e3.measurable (e2.measurable.comp (e1.measurable.comp hmeas_g)),
      ← Measure.map_map e2.measurable (e1.measurable.comp hmeas_g),
      ← Measure.map_map e1.measurable hmeas_g, h1, ← Measure.infinitePi_eq_pi,
      Measure.infinitePi_map_piCurry_symm]
    have hcongr : (Measure.infinitePi fun p : Sigma fun _ : J ↦ ι ↦ μ p.2).map e2 =
        Measure.infinitePi (fun p : Sigma fun _ : ι ↦ J ↦ μ p.1) :=
      Measure.infinitePi_map_piCongrLeft (X := fun p : Sigma fun _ : ι ↦ J ↦ R p.1)
        (fun p : Sigma fun _ : ι ↦ J ↦ μ p.1) sigmaSwap
    rw [hcongr]; dsimp only [e3]
    rw [Measure.infinitePi_map_piCurry (fun (i : ι) (_ : J) ↦ μ i)]
    have heq : (fun i : ι ↦ Measure.infinitePi fun _ : J ↦ μ i) =
        (fun i : ι ↦ Measure.pi fun _ : J ↦ μ i) :=
      funext fun i ↦ Measure.infinitePi_eq_pi (fun _ : J ↦ μ i)
    rw [heq]
  rw [← hsumG, Measure.map_map hmeas_pair splitG.measurable]
  have hcomm : ((fun (uv : (J₁ → G) × (J₂ → G)) (i : ι) ↦
      (fun j₁ : J₁ ↦ f (uv.1 j₁) i, fun j₂ : J₂ ↦ f (uv.2 j₂) i)) ∘ splitG) =
      (fun (z : ∀ i : ι, J → R i) (i : ι) ↦ splitR i (z i)) ∘
        (fun (w : J → G) (i : ι) (j : J) ↦ f (w j) i) := rfl
  have hmeas_pre : Measurable (fun (w : J → G) (i : ι) (j : J) ↦ f (w j) i) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((measurable_pi_apply i).comp hf).comp (measurable_pi_apply j)
  have hmeas_post : Measurable (fun (z : ∀ i : ι, J → R i) (i : ι) ↦ splitR i (z i)) :=
    Measurable.of_eval fun i ↦ (splitR i).measurable.comp (measurable_pi_apply i)
  rw [hcomm, ← Measure.map_map hmeas_post hmeas_pre, hswap,
    Measure.infinitePi_map_pi _ fun i ↦ (splitR i).measurable]
  exact congr_arg Measure.infinitePi (funext hsumR)

/-- Joint entrywise `Measure.infinitePi` decomposition of
`(symMatrixMeasure μG n).prod (vecMeasure μG n)` (`main.tex` line 1022). -/
theorem map_symMatrixVecPiMap_eq_infinitePi {ι : Type*} {G : Type*} [MeasurableSpace G]
    {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ) (n : ℕ) :
    ((symMatrixMeasure μG n).prod (vecMeasure μG n)).map
        (fun (Mz : SymMatrix G n × (Fin n → G)) (i : ι) ↦
          (symMatrixPiMap f Mz.1 i, fun r : Fin n ↦ f (Mz.2 r) i)) =
      Measure.infinitePi (fun i : ι ↦ (symMatrixMeasure (μ i) n).prod (vecMeasure (μ i) n)) := by
  let eG : (UpperTriIdx n → G) × (Fin n → G) ≃ᵐ SymMatrix G n × (Fin n → G) :=
    (symUpperMeasurableEquiv G n).symm.prodCongr (MeasurableEquiv.refl (Fin n → G))
  let eR (i : ι) : (UpperTriIdx n → R i) × (Fin n → R i) ≃ᵐ SymMatrix (R i) n × (Fin n → R i) :=
    (symUpperMeasurableEquiv (R i) n).symm.prodCongr (MeasurableEquiv.refl (Fin n → R i))
  have hprodG : ((Measure.pi fun _ : UpperTriIdx n ↦ μG).prod (Measure.pi fun _ : Fin n ↦ μG)).map
      eG = (symMatrixMeasure μG n).prod (vecMeasure μG n) := by
    rw [symMatrixMeasure_def, vecMeasure_def]
    exact (MeasurePreserving.prod ⟨(symUpperMeasurableEquiv G n).symm.measurable, rfl⟩
      (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ μG))).map_eq
  have hmeas_out : Measurable (fun (Mz : SymMatrix G n × (Fin n → G)) (i : ι) ↦
      (symMatrixPiMap f Mz.1 i, fun r : Fin n ↦ f (Mz.2 r) i)) :=
    Measurable.of_eval fun i ↦
      (Measurable.subtype_mk (Measurable.of_eval_matrix _ fun _ _ ↦
        ((measurable_pi_apply i).comp hf).comp
          (Matrix.measurable_apply.comp (measurable_subtype_coe.comp measurable_fst)))).prodMk
      (Measurable.of_eval fun r ↦
        ((measurable_pi_apply i).comp hf).comp ((measurable_pi_apply r).comp measurable_snd))
  rw [← hprodG, Measure.map_map hmeas_out eG.measurable]
  have hcomm : ((fun (Mz : SymMatrix G n × (Fin n → G)) (i : ι) ↦
      (symMatrixPiMap f Mz.1 i, fun r : Fin n ↦ f (Mz.2 r) i)) ∘ eG) =
      (fun w (i : ι) ↦ eR i (w i)) ∘
        (fun (uv : (UpperTriIdx n → G) × (Fin n → G)) (i : ι) ↦
          (fun p : UpperTriIdx n ↦ f (uv.1 p) i, fun r : Fin n ↦ f (uv.2 r) i)) :=
    funext fun ⟨u, v⟩ ↦ funext fun i ↦ Prod.ext (SymMatrix.ext (Matrix.ext fun r c ↦ by
      change f (((symUpperEquiv G n).symm u).1 r c) i =
        ((symUpperEquiv (R i) n).symm (fun p ↦ f (u p) i)).1 r c
      simp only [symUpperEquiv_symm_apply]; split_ifs <;> rfl)) rfl
  have hmeas_post : Measurable (fun (w : ∀ i : ι, (UpperTriIdx n → R i) × (Fin n → R i))
      (i : ι) ↦ eR i (w i)) :=
    Measurable.of_eval fun i ↦ (eR i).measurable.comp (measurable_pi_apply i)
  have hmeas_pre : Measurable (fun (uv : (UpperTriIdx n → G) × (Fin n → G)) (i : ι) ↦
      (fun p : UpperTriIdx n ↦ f (uv.1 p) i, fun r : Fin n ↦ f (uv.2 r) i)) :=
    Measurable.of_eval fun i ↦
      (Measurable.of_eval fun p ↦
        ((measurable_pi_apply i).comp hf).comp ((measurable_pi_apply p).comp measurable_fst)).prodMk
      (Measurable.of_eval fun r ↦
        ((measurable_pi_apply i).comp hf).comp ((measurable_pi_apply r).comp measurable_snd))
  rw [hcomm, ← Measure.map_map hmeas_post hmeas_pre,
    map_sumPi_infinitePi_comm μG μ hf hmap, Measure.infinitePi_map_pi _ fun i ↦ (eR i).measurable]
  refine congr_arg Measure.infinitePi (funext fun i ↦ ?_)
  rw [symMatrixMeasure_def, vecMeasure_def]
  exact (MeasurePreserving.prod ⟨(symUpperMeasurableEquiv (R i) n).symm.measurable, rfl⟩
    (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ μ i))).map_eq

/-- Joint entrywise `Measure.infinitePi` decomposition of
`(rectMatrixMeasure μG n m).prod (vecMeasure μG n)` (Appendix B.2). -/
theorem map_rectMatrixVecPiMap_eq_infinitePi {ι : Type*} {G : Type*} [MeasurableSpace G]
    {R : ι → Type*} [∀ i, MeasurableSpace (R i)]
    (μG : Measure G) [IsProbabilityMeasure μG]
    (μ : ∀ i : ι, Measure (R i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : G → ∀ i : ι, R i} (hf : Measurable f) (hmap : μG.map f = Measure.infinitePi μ)
    (n m : ℕ) :
    ((rectMatrixMeasure μG n m).prod (vecMeasure μG n)).map
        (fun (Mz : Matrix (Fin n) (Fin m) G × (Fin n → G)) (i : ι) ↦
          (Mz.1.map (fun g ↦ f g i), fun r : Fin n ↦ f (Mz.2 r) i)) =
      Measure.infinitePi (fun i : ι ↦ (rectMatrixMeasure (μ i) n m).prod (vecMeasure (μ i) n)) := by
  let eG : (Fin n × Fin m → G) × (Fin n → G) ≃ᵐ Matrix (Fin n) (Fin m) G × (Fin n → G) :=
    (rectEntryMeasurableEquiv G n m).prodCongr (MeasurableEquiv.refl (Fin n → G))
  let eR (i : ι) : (Fin n × Fin m → R i) × (Fin n → R i) ≃ᵐ
      Matrix (Fin n) (Fin m) (R i) × (Fin n → R i) :=
    (rectEntryMeasurableEquiv (R i) n m).prodCongr (MeasurableEquiv.refl (Fin n → R i))
  have hprodG : ((Measure.pi fun _ : Fin n × Fin m ↦ μG).prod
      (Measure.pi fun _ : Fin n ↦ μG)).map eG =
      (rectMatrixMeasure μG n m).prod (vecMeasure μG n) := by
    rw [rectMatrixMeasure_def, vecMeasure_def]
    exact (MeasurePreserving.prod ⟨(rectEntryMeasurableEquiv G n m).measurable, rfl⟩
      (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ μG))).map_eq
  have hmeas_out : Measurable (fun (Mz : Matrix (Fin n) (Fin m) G × (Fin n → G)) (i : ι) ↦
      (Mz.1.map (fun g ↦ f g i), fun r : Fin n ↦ f (Mz.2 r) i)) :=
    Measurable.of_eval fun i ↦
      (Measurable.of_eval_matrix _ fun _ _ ↦
        ((measurable_pi_apply i).comp hf).comp
          (Matrix.measurable_apply.comp measurable_fst)).prodMk
      (Measurable.of_eval fun r ↦
        ((measurable_pi_apply i).comp hf).comp ((measurable_pi_apply r).comp measurable_snd))
  rw [← hprodG, Measure.map_map hmeas_out eG.measurable]
  have hcomm : ((fun (Mz : Matrix (Fin n) (Fin m) G × (Fin n → G)) (i : ι) ↦
      (Mz.1.map (fun g ↦ f g i), fun r : Fin n ↦ f (Mz.2 r) i)) ∘ eG) =
      (fun w (i : ι) ↦ eR i (w i)) ∘
        (fun (uv : (Fin n × Fin m → G) × (Fin n → G)) (i : ι) ↦
          (fun p : Fin n × Fin m ↦ f (uv.1 p) i, fun r : Fin n ↦ f (uv.2 r) i)) := rfl
  have hmeas_post : Measurable (fun (w : ∀ i : ι, (Fin n × Fin m → R i) × (Fin n → R i))
      (i : ι) ↦ eR i (w i)) :=
    Measurable.of_eval fun i ↦ (eR i).measurable.comp (measurable_pi_apply i)
  have hmeas_pre : Measurable (fun (uv : (Fin n × Fin m → G) × (Fin n → G)) (i : ι) ↦
      (fun p : Fin n × Fin m ↦ f (uv.1 p) i, fun r : Fin n ↦ f (uv.2 r) i)) :=
    Measurable.of_eval fun i ↦
      (Measurable.of_eval fun p ↦
        ((measurable_pi_apply i).comp hf).comp ((measurable_pi_apply p).comp measurable_fst)).prodMk
      (Measurable.of_eval fun r ↦
        ((measurable_pi_apply i).comp hf).comp ((measurable_pi_apply r).comp measurable_snd))
  rw [hcomm, ← Measure.map_map hmeas_post hmeas_pre,
    map_sumPi_infinitePi_comm μG μ hf hmap, Measure.infinitePi_map_pi _ fun i ↦ (eR i).measurable]
  refine congr_arg Measure.infinitePi (funext fun i ↦ ?_)
  rw [rectMatrixMeasure_def, vecMeasure_def]
  exact (MeasurePreserving.prod ⟨(rectEntryMeasurableEquiv (R i) n m).measurable, rfl⟩
    (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ μ i))).map_eq

/-- Projecting `Measure.infinitePi ν` on `PrimeIrredIdx` onto the fiber over a single prime
`p : Nat.Primes` yields `Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦ ν ⟨p, β⟩)`. -/
theorem primeIrred_infinitePi_map_prime {X : PrimeIrredIdx → Type*}
    [∀ idx, MeasurableSpace (X idx)] (ν : ∀ idx : PrimeIrredIdx, Measure (X idx))
    [∀ idx, IsProbabilityMeasure (ν idx)] (p : Nat.Primes) :
    (Measure.infinitePi ν).map (fun (ω : ∀ idx : PrimeIrredIdx, X idx)
        (β : MonicIrredPoly (ZMod p.1)) ↦ ω ⟨p, β⟩) =
      Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1) ↦ ν ⟨p, β⟩) := by
  let X' : ∀ q : Nat.Primes, MonicIrredPoly (ZMod q.1) → Type _ := fun q β ↦ X ⟨q, β⟩
  have hcomp : (fun (ω : ∀ idx : PrimeIrredIdx, X idx)
      (β : MonicIrredPoly (ZMod p.1)) ↦ ω ⟨p, β⟩) =
      (fun f : ∀ q : Nat.Primes, ∀ β : MonicIrredPoly (ZMod q.1), X' q β ↦ f p) ∘
        MeasurableEquiv.piCurry X' := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply p) (MeasurableEquiv.piCurry X').measurable,
    Measure.infinitePi_map_piCurry (fun q β ↦ ν ⟨q, β⟩),
    Measure.infinitePi_map_eval _ p]

/-- Multi-prime factorization (`eq:NiftyVine`) across any subset `sP : Set Nat.Primes`: if each
prime `p ∈ sP` has a measurable fiber event `Ep p` in `∀ β : MonicIrredPoly (ZMod p.1), X ⟨p, β⟩`,
then the joint probability over `∀ p ∈ sP` equals the product of the single-prime probabilities. -/
theorem primeIrred_infinitePi_real_forall_primes {X : PrimeIrredIdx → Type*}
    [∀ idx, MeasurableSpace (X idx)] (ν : ∀ idx : PrimeIrredIdx, Measure (X idx))
    [∀ idx, IsProbabilityMeasure (ν idx)] (sP : Set Nat.Primes)
    {Ep : ∀ p : Nat.Primes, Set (∀ β : MonicIrredPoly (ZMod p.1), X ⟨p, β⟩)}
    (hEp : ∀ p ∈ sP, MeasurableSet (Ep p)) :
    MeasurableSet { ω : ∀ idx : PrimeIrredIdx, X idx |
        ∀ p ∈ sP, (fun β : MonicIrredPoly (ZMod p.1) ↦ ω ⟨p, β⟩) ∈ Ep p } ∧
      (Measure.infinitePi ν).real { ω : ∀ idx : PrimeIrredIdx, X idx |
        ∀ p ∈ sP, (fun β : MonicIrredPoly (ZMod p.1) ↦ ω ⟨p, β⟩) ∈ Ep p } =
        ∏' p : sP, (Measure.infinitePi (fun β : MonicIrredPoly (ZMod p.1.1) ↦ ν ⟨p.1, β⟩)).real
          (Ep p.1) := by
  let X' : ∀ q : Nat.Primes, MonicIrredPoly (ZMod q.1) → Type _ := fun q β ↦ X ⟨q, β⟩
  let e := MeasurableEquiv.piCurry X'
  have hsP : sP.Countable := Set.to_countable sP
  have hmeas_pi : MeasurableSet (sP.pi Ep) := MeasurableSet.pi hsP hEp
  have hpre : e ⁻¹' (sP.pi Ep) =
      { ω : ∀ idx : PrimeIrredIdx, X idx |
        ∀ p ∈ sP, (fun β : MonicIrredPoly (ZMod p.1) ↦ ω ⟨p, β⟩) ∈ Ep p } := rfl
  refine ⟨hpre ▸ hmeas_pi.preimage e.measurable, ?_⟩
  rw [← hpre, Measure.real, ← Measure.map_apply e.measurable hmeas_pi,
    Measure.infinitePi_map_piCurry (fun q β ↦ ν ⟨q, β⟩)]
  exact infinitePi_real_forall_mem
    (fun q : Nat.Primes ↦ Measure.infinitePi (fun β : MonicIrredPoly (ZMod q.1) ↦ ν ⟨q, β⟩))
    hsP hEp

end Papers.arxiv_2603_26932

end
