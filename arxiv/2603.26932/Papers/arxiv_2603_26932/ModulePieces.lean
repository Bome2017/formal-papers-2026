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

public import Papers.arxiv_2603_26932.PadicGroupPieces

import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Henselian.Factorization

/-!
# Local Module Decomposition `𝓜_p ≃ₗ[ℤ[X]] ⨁_β 𝓜_{p, β}`

This module formalizes the `ℤ[X]`-module decomposition `𝓜_p ≃ₗ[ℤ[X]] ⨁_β 𝓜_{p, β}` and its
complete Appendix A proof in Section 2.3 (`sec: PrelimOnModules`) and Appendix A
(`apx: proofModuleMpMpbeta`) of Nikita Lvov and Alexander Van Werde, *On the satisfaction
frequency of spectral characterization conditions* (`arXiv:2603.26932v1`), under standard Lean
axioms.

## Main declarations

* `exists_monic_annihilator_of_finite_int`, `exists_monicIrred_pow_factorization`,
  `exists_hensel_monic_factorization_padic`: monic polynomial annihilators of `ℤ`-finitely
  generated `ℤ[X]`-modules, monic irreducible power factorizations over a field, and multi-factor
  Hensel lifting over `ℤ_[p]`.
* `padicPolyQuotCrtLinearEquiv`, `padicGroupPieceLazyYarnEquiv`, `maxIdealPolyPadic`,
  `adicPolyPadicEquivLocalPieceRing`, `padicQuotTensorLocalPieceEquivAdic`,
  `subsingleton_padicQuotTensorLocalPiece_of_ne`, `ghostlyForce_filtration`,
  `padicQuotTensorLocalPieceEquivSelf`: Chinese remainder decomposition of `𝓜_p`, `(p, β)`-adic
  completion bridge over `ℤ_[p][X]`, off-diagonal vanishing, cofinal ideal filtrations, and
  diagonal self-isomorphism.
* `padicGroupPieceEquivDirectSumLocalModulePiece`,
  `padicGroupPieceEquivDirectSumLocalModulePieceLift`: direct-sum decomposition
  `𝓜_p ≃ₗ[ℤ[X]] ⨁_β 𝓜_{p, β}` for `ℤ[X]`-modules finitely generated as Abelian groups.

## Source correspondence

* Section 2.3, Lemma 2.3 (`lem: ModuleMpMpbeta`, lines 465–468):
  `padicGroupPieceEquivDirectSumLocalModulePiece`,
  `padicGroupPieceEquivDirectSumLocalModulePieceLift`.
* Appendix A (`apx: proofModuleMpMpbeta`, `eqn:pCongruence`, `eq:LazyYarn`, `eq:ZombieWisp`,
  `eq:BoldFace`, `eq:GhostlyForce`, lines 1796–1862):
  `exists_monic_annihilator_of_finite_int`, `exists_monicIrred_pow_factorization`,
  `exists_hensel_monic_factorization_padic`, `padicPolyQuotCrtLinearEquiv`,
  `padicGroupPieceLazyYarnEquiv`, `adicPolyPadicEquivLocalPieceRing`,
  `padicQuotTensorLocalPieceEquivAdic`, `subsingleton_padicQuotTensorLocalPiece_of_ne`,
  `ghostlyForce_filtration`, `padicQuotTensorLocalPieceEquivSelf`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Polynomial TensorProduct DirectSum

universe u

private theorem isCoprime_span_singleton_of_isCoprime {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) : IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr ⟨u * a, Ideal.mul_mem_left _ u
    (Ideal.mem_span_singleton_self a), v * b, Ideal.mul_mem_left _ v
    (Ideal.mem_span_singleton_self b), huv⟩

/-! ### Cayley–Hamilton annihilators and Hensel factorization over `ℤ_[p][X]` -/

/-- Every `ℤ[X]`-module finitely generated as an Abelian group is annihilated by a non-constant
monic polynomial `Q ∈ ℤ[X]`. -/
theorem exists_monic_annihilator_of_finite_int (𝓜 : Type u) [AddCommGroup 𝓜]
    [Module (Polynomial ℤ) 𝓜] [Module.Finite ℤ 𝓜] :
    ∃ Q : Polynomial ℤ, Q.Monic ∧ 1 ≤ Q.natDegree ∧ ∀ v : 𝓜, Q • v = 0 := by
  let T : Module.End ℤ 𝓜 :=
    { toFun := fun v ↦ (Polynomial.X : Polynomial ℤ) • v
      map_add' := fun u v ↦ smul_add Polynomial.X u v
      map_smul' := fun n v ↦ by
        simp only [RingHom.id_apply]
        rw [← Int.cast_smul_eq_zsmul (Polynomial ℤ), ← Int.cast_smul_eq_zsmul (Polynomial ℤ),
          smul_comm] }
  have hT_pow : ∀ (k : ℕ) (v : 𝓜), (T ^ k) v = ((Polynomial.X : Polynomial ℤ) ^ k) • v := by
    intro k v; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]; rfl
  have haeval : ∀ (f : Polynomial ℤ) (v : 𝓜), Polynomial.aeval T f v = f • v := fun f v ↦ by
    induction f using Polynomial.induction_on' with
    | add g h hg hh => rw [map_add, LinearMap.add_apply, hg, hh, add_smul]
    | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, mul_apply_eq_comp, Module.algebraMap_end_apply, hT_pow, mul_smul]
        change a • (((Polynomial.X : Polynomial ℤ) ^ k) • v) =
          (algebraMap ℤ (Polynomial ℤ) a) • (((Polynomial.X : Polynomial ℤ) ^ k) • v)
        rw [eq_intCast, Int.cast_smul_eq_zsmul]
  obtain ⟨P₀, hP₀_mon, hP₀_ann⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ T
  refine ⟨P₀ * Polynomial.X, hP₀_mon.mul Polynomial.monic_X, ?_, fun v ↦ ?_⟩
  · rw [hP₀_mon.natDegree_mul Polynomial.monic_X, Polynomial.natDegree_X]; omega
  · rw [← haeval, map_mul, hP₀_ann, zero_mul, LinearMap.zero_apply]

/-- Factorization of a monic polynomial over a field `K` into positive powers of distinct monic
irreducible polynomials. -/
theorem exists_monicIrred_pow_factorization {K : Type*} [Field K] :
    ∀ {f : Polynomial K}, f.Monic →
      ∃ (s : Finset (MonicIrredPoly K)) (e : MonicIrredPoly K → ℕ),
        (∀ β ∈ s, 1 ≤ e β) ∧ f = ∏ β ∈ s, β.1 ^ e β := by
  classical
  intro f hf
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · refine ⟨∅, fun _ ↦ 0, fun _ h ↦ by simp at h, ?_⟩
        rw [Finset.prod_empty]; exact Polynomial.eq_one_of_monic_natDegree_zero hf hn
      · have hnu : ¬ IsUnit f := Polynomial.not_isUnit_of_natDegree_pos f (hn ▸ hdpos)
        obtain ⟨π, hπ_irr, q₀, hfq₀⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf.ne_zero
        let c : K := π.leadingCoeff
        have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hπ_irr.ne_zero
        let uc : (Polynomial K)ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 c hc)⁻¹
        let β₀p : Polynomial K := π * ↑uc
        have huc_coe : (↑uc : Polynomial K) = Polynomial.C c⁻¹ := rfl
        have hβ₀_mon : β₀p.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, huc_coe, Polynomial.leadingCoeff_C,
            mul_inv_cancel₀ hc]
        have hβ₀_irr : Irreducible β₀p :=
          (associated_mul_unit_right π (↑uc) uc.isUnit).irreducible hπ_irr
        let β₀ : MonicIrredPoly K := ⟨β₀p, hβ₀_mon, hβ₀_irr⟩
        let q : Polynomial K := Polynomial.C c * q₀
        have hfq : f = β₀p * q := by
          dsimp [β₀p, q]; rw [huc_coe, mul_assoc, ← mul_assoc (Polynomial.C c⁻¹),
            ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, hfq₀]
        have hq_mon : q.Monic := hβ₀_mon.of_mul_monic_left (hfq ▸ hf)
        have hβ₀_deg : 0 < β₀p.natDegree := hβ₀_irr.natDegree_pos
        have hq_deg : q.natDegree < d := by
          have hsum := hβ₀_mon.natDegree_mul hq_mon; rw [← hfq, hn] at hsum; omega
        obtain ⟨s', e', he', hq_prod⟩ := ih q.natDegree hq_deg hq_mon rfl
        have hfq' : f = β₀.1 * q := hfq
        by_cases hmem : β₀ ∈ s'
        · refine ⟨s', Function.update e' β₀ (e' β₀ + 1), fun β hβ ↦ ?_, ?_⟩
          · by_cases h : β = β₀
            · subst h; simp
            · rw [Function.update_of_ne h]; exact he' β hβ
          · rw [hfq', hq_prod, ← Finset.mul_prod_erase s' _ hmem,
              ← Finset.mul_prod_erase s' (fun β ↦ β.1 ^ Function.update e' β₀ (e' β₀ + 1) β) hmem]
            simp only [Function.update_self, pow_succ', ← mul_assoc]; congr 1
            exact Finset.prod_congr rfl fun β hβ ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
        · refine ⟨insert β₀ s', Function.update e' β₀ 1, fun β hβ ↦ ?_, ?_⟩
          · rcases Finset.mem_insert.mp hβ with rfl | hβ'
            · simp
            · rw [Function.update_of_ne (fun h : β = β₀ ↦ hmem (h ▸ hβ'))]; exact he' β hβ'
          · rw [Finset.prod_insert hmem, Function.update_self, pow_one, hfq', hq_prod]; congr 1
            exact Finset.prod_congr rfl fun β hβ ↦ by
              rw [Function.update_of_ne (fun h : β = β₀ ↦ hmem (h ▸ hβ))]

private theorem isCoprime_monicIrredPoly_of_ne {K : Type*} [Field K]
    {β₁ β₂ : MonicIrredPoly K} (hne : β₁ ≠ β₂) :
    IsCoprime β₁.1 β₂.1 := by
  rw [β₁.2.2.coprime_iff_not_dvd]; intro hdvd
  have hassoc : Associated β₁.1 β₂.1 := β₁.2.2.associated_of_dvd β₂.2.2 hdvd
  exact hne (Subtype.ext (Polynomial.eq_of_monic_of_associated β₁.2.1 β₂.2.1 hassoc))

private theorem exists_monic_mul_lift_padic (p : ℕ) [Fact p.Prime]
    {P : Polynomial ℤ_[p]} (hP : P.Monic) {g₀ h₀ : Polynomial (ZMod p)}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hmap : P.map PadicInt.toZMod = g₀ * h₀) :
    ∃ G H : Polynomial ℤ_[p], G.Monic ∧ H.Monic ∧ G * H = P ∧ IsCoprime G H ∧
      G.map PadicInt.toZMod = g₀ ∧ H.map PadicInt.toZMod = h₀ := by
  let 𝔪 := IsLocalRing.maximalIdeal ℤ_[p]
  let e : (ℤ_[p] ⧸ 𝔪) ≃+* ZMod p :=
    (Ideal.quotEquivOfEq PadicInt.ker_toZMod.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
  let ePoly : Polynomial (ℤ_[p] ⧸ 𝔪) ≃+* Polynomial (ZMod p) := Polynomial.mapEquiv e
  have hePoly_map : ∀ F : Polynomial ℤ_[p],
      ePoly (F.map (Ideal.Quotient.mk 𝔪)) = F.map PadicInt.toZMod := fun F ↦ by
    change (F.map (Ideal.Quotient.mk 𝔪)).map e.toRingHom = F.map PadicInt.toZMod
    rw [Polynomial.map_map]; rfl
  let g₀' := ePoly.symm g₀
  let h₀' := ePoly.symm h₀
  have hg₀' : g₀'.Monic := hg₀.map e.symm.toRingHom
  have hh₀' : h₀'.Monic := hh₀.map e.symm.toRingHom
  have hcop' : IsCoprime g₀' h₀' := hcop.map ePoly.symm.toRingHom
  have hmap' : P.map (Ideal.Quotient.mk 𝔪) = g₀' * h₀' := by
    apply ePoly.injective
    rw [hePoly_map, hmap, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  obtain ⟨G, H, hG, hH, hGH, hGH_cop, hG_map, hH_map⟩ :=
    𝔪.exists_monic_mul_eq hP hg₀' hh₀' hcop' hmap'
  refine ⟨G, H, hG, hH, hGH, hGH_cop, ?_, ?_⟩
  · rw [← hePoly_map, hG_map]; exact ePoly.apply_symm_apply g₀
  · rw [← hePoly_map, hH_map]; exact ePoly.apply_symm_apply h₀

/-- Multi-factor Hensel lifting over `ℤ_[p]`: lifts `P mod p = ∏_{β ∈ s} β^{e_β}` to pairwise
coprime monic factors `P = ∏_{β ∈ s} Q_β` in `ℤ_[p][X]`. -/
theorem exists_hensel_monic_factorization_padic (p : ℕ) [Fact p.Prime]
    (s : Finset (MonicIrredPoly (ZMod p))) (e : MonicIrredPoly (ZMod p) → ℕ) :
    ∀ {P : Polynomial ℤ_[p]}, P.Monic →
      P.map PadicInt.toZMod = (∏ β ∈ s, β.1 ^ e β) →
      ∃ Q_lift : MonicIrredPoly (ZMod p) → Polynomial ℤ_[p],
        (∀ β ∈ s, (Q_lift β).Monic) ∧
        (∏ β ∈ s, Q_lift β) = P ∧
        (∀ β ∈ s, (Q_lift β).map PadicInt.toZMod = β.1 ^ e β) ∧
        (s : Set (MonicIrredPoly (ZMod p))).Pairwise
          (Function.onFun IsCoprime Q_lift) := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro P hP hmap
      refine ⟨fun _ ↦ 1, fun _ h ↦ by simp at h, ?_, fun _ h ↦ by simp at h, by simp⟩
      rw [Finset.prod_empty] at hmap ⊢
      have hdeg0 : P.natDegree = 0 := by
        have := hP.natDegree_map PadicInt.toZMod
        rw [hmap, Polynomial.natDegree_one] at this; exact this.symm
      exact (Polynomial.eq_one_of_monic_natDegree_zero hP hdeg0).symm
  | insert β₀ s' hβ₀ ih =>
      intro P hP hmap
      rw [Finset.prod_insert hβ₀] at hmap
      have hg₀_mon : (β₀.1 ^ e β₀).Monic := β₀.2.1.pow (e β₀)
      have hh₀_mon : (∏ β ∈ s', β.1 ^ e β).Monic :=
        monic_prod_of_monic s' _ fun β _ ↦ β.2.1.pow (e β)
      have hcop₀ : IsCoprime (β₀.1 ^ e β₀) (∏ β ∈ s', β.1 ^ e β) :=
        IsCoprime.prod_right fun β hβ ↦
          ((isCoprime_monicIrredPoly_of_ne (fun h : β₀ = β ↦ hβ₀ (h.symm ▸ hβ))).pow_left).pow_right
      obtain ⟨G₀, H₀, hG₀, hH₀, hGH₀, hGH₀_cop, hG₀_map, hH_map⟩ :=
        exists_monic_mul_lift_padic p hP hg₀_mon hh₀_mon hcop₀ hmap
      obtain ⟨Q', hQ'_mon, hQ'_prod, hQ'_map, hQ'_pair⟩ := ih hH₀ hH_map
      let Q_lift := Function.update Q' β₀ G₀
      refine ⟨Q_lift, fun β hβ ↦ ?_, ?_, fun β hβ ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hβ with rfl | hβ'
        · simpa [Q_lift] using hG₀
        · simpa [Q_lift, Function.update_of_ne (fun h : β = β₀ ↦ hβ₀ (h ▸ hβ'))]
            using hQ'_mon β hβ'
      · rw [Finset.prod_insert hβ₀]
        have hprod_eq : (∏ β ∈ s', Q_lift β) = ∏ β ∈ s', Q' β :=
          Finset.prod_congr rfl fun β hβ ↦
            Function.update_of_ne (fun h : β = β₀ ↦ hβ₀ (h ▸ hβ)) _ _
        rw [show Q_lift β₀ = G₀ by simp [Q_lift], hprod_eq, hQ'_prod, hGH₀]
      · rcases Finset.mem_insert.mp hβ with rfl | hβ'
        · simpa [Q_lift] using hG₀_map
        · simpa [Q_lift, Function.update_of_ne (fun h : β = β₀ ↦ hβ₀ (h ▸ hβ'))]
            using hQ'_map β hβ'
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨fun β₁ hβ₁ β₂ hβ₂ hne ↦ ?_, fun β hβ _ ↦ ?_⟩
        · change IsCoprime (Q_lift β₁) (Q_lift β₂)
          dsimp only [Q_lift]
          rw [Function.update_of_ne (fun h : β₁ = β₀ ↦ hβ₀ (h ▸ hβ₁)) _ _,
            Function.update_of_ne (fun h : β₂ = β₀ ↦ hβ₀ (h ▸ hβ₂)) _ _]
          exact hQ'_pair hβ₁ hβ₂ hne
        · obtain ⟨r, hr⟩ : Q' β ∣ H₀ := by rw [← hQ'_prod]; exact Finset.dvd_prod_of_mem Q' hβ
          obtain ⟨u, v, huv⟩ := hGH₀_cop
          have hcop_G_Q : IsCoprime G₀ (Q' β) :=
            ⟨u, v * r, by rw [hr] at huv; linear_combination huv⟩
          change IsCoprime (Q_lift β₀) (Q_lift β) ∧ IsCoprime (Q_lift β) (Q_lift β₀)
          dsimp only [Q_lift]
          rw [Function.update_self,
            Function.update_of_ne (fun h : β = β₀ ↦ hβ₀ (h ▸ hβ)) _ _]
          exact ⟨hcop_G_Q, hcop_G_Q.symm⟩

/-! ### Chinese remainder splitting and `(p, β)`-adic completion over `ℤ_[p][X]` -/

private noncomputable def moduleAnnihilatorQuotLinearEquiv {A : Type*} [CommRing A]
    {N : Type u} [AddCommGroup N] [Module A N] {P : A} (hann : ∀ w : N, P • w = 0) :
    N ≃ₗ[A] TensorProduct A N (A ⧸ Ideal.span {P}) := by
  let fwd : N →ₗ[A] TensorProduct A N (A ⧸ Ideal.span {P}) :=
    { toFun := fun w ↦ w ⊗ₜ[A] 1
      map_add' := fun w₁ w₂ ↦ TensorProduct.add_tmul w₁ w₂ 1
      map_smul' := fun a w ↦ TensorProduct.smul_tmul' a w 1 }
  let inv : TensorProduct A N (A ⧸ Ideal.span {P}) →ₗ[A] N :=
    TensorProduct.lift
      { toFun := fun w ↦ Submodule.liftQ (Ideal.span {P}) (LinearMap.toSpanSingleton A N w)
          fun a ha ↦ by
            obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
            change (P * q) • w = 0; rw [mul_comm, mul_smul, hann, smul_zero]
        map_add' := fun w₁ w₂ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact smul_add a w₁ w₂
        map_smul' := fun c w ↦ LinearMap.ext fun q ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          change a • (c • w) = c • (a • w); exact smul_comm a c w }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun w ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul w q =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        change (a • w) ⊗ₜ[A] 1 = w ⊗ₜ[A] Ideal.Quotient.mk _ a
        rw [TensorProduct.smul_tmul]
        change w ⊗ₜ[A] (Ideal.Quotient.mk _ a * 1) = _
        rw [mul_one]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
  · exact one_smul A w

/-- Chinese remainder isomorphism `ℤ_[p][X] ⧸ (P) ≃ₗ[ℤ_[p][X]] ⨁_{i ∈ s} ℤ_[p][X] ⧸ (Q_i)` for
pairwise coprime factors `P = ∏_{i ∈ s} Q_i`. -/
noncomputable def padicPolyQuotCrtLinearEquiv (p : ℕ) [Fact p.Prime]
    (s : Finset (MonicIrredPoly (ZMod p))) {P : Polynomial ℤ_[p]}
    {Q_lift : MonicIrredPoly (ZMod p) → Polynomial ℤ_[p]}
    (hprod : (∏ β ∈ s, Q_lift β) = P)
    (hpair : (s : Set (MonicIrredPoly (ZMod p))).Pairwise (Function.onFun IsCoprime Q_lift)) :
    (Polynomial ℤ_[p] ⧸ Ideal.span {P}) ≃ₗ[Polynomial ℤ_[p]]
      ⨁ i : s, (Polynomial ℤ_[p] ⧸ Ideal.span {Q_lift i.1}) := by
  classical
  let J : s → Ideal (Polynomial ℤ_[p]) := fun i ↦ Ideal.span {Q_lift i.1}
  have hpairJ : Pairwise (Function.onFun IsCoprime J) := fun i j hij ↦
    isCoprime_span_singleton_of_isCoprime (hpair i.2 j.2 (fun h ↦ hij (Subtype.ext h)))
  have hpairS : (s : Set (MonicIrredPoly (ZMod p))).Pairwise
      (Function.onFun IsCoprime fun β ↦ Ideal.span {Q_lift β}) := fun _ h₁ _ h₂ hne ↦
    isCoprime_span_singleton_of_isCoprime (hpair h₁ h₂ hne)
  have hspan : Ideal.span {P} = ⨅ i : s, J i := by
    rw [← hprod, ← Ideal.prod_span_singleton, Ideal.prod_eq_iInf_of_pairwise_isCoprime hpairS]
    exact le_antisymm (le_iInf fun i ↦ iInf₂_le i.1 i.2) (le_iInf₂ fun β hβ ↦ iInf_le J ⟨β, hβ⟩)
  let eRing : (Polynomial ℤ_[p] ⧸ Ideal.span {P}) ≃+* ∀ i : s, (Polynomial ℤ_[p] ⧸ J i) :=
    (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfRingEquivPiQuotient J hpairJ)
  let eLin : (Polynomial ℤ_[p] ⧸ Ideal.span {P}) ≃ₗ[Polynomial ℤ_[p]]
      ∀ i : s, (Polynomial ℤ_[p] ⧸ J i) :=
    { eRing.toAddEquiv with
      map_smul' := fun R q ↦ by
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
        ext i; change eRing (Ideal.Quotient.mk _ (R * F)) i = R • (eRing (Ideal.Quotient.mk _ F) i)
        rw [map_mul]; rfl }
  exact eLin.trans (DirectSum.linearEquivFunOnFintype (Polynomial ℤ_[p]) s _).symm

/-- Chinese remainder splitting `𝓜_p ≃ₗ[ℤ_[p][X]] ⨁_{i ∈ s} (𝓜_p ⊗_{ℤ_[p][X]} ℤ_[p][X] ⧸ (Q_i))`
induced by an annihilator `Q ∈ ℤ[X]` factoring into pairwise coprime `Q_i ∈ ℤ_[p][X]`. -/
noncomputable def padicGroupPieceLazyYarnEquiv (p : ℕ) [Fact p.Prime]
    {𝓜 : Type u} [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜]
    {Q : Polynomial ℤ} (hann : ∀ v : 𝓜, Q • v = 0)
    (s : Finset (MonicIrredPoly (ZMod p)))
    {Q_lift : MonicIrredPoly (ZMod p) → Polynomial ℤ_[p]}
    (hprod : (∏ β ∈ s, Q_lift β) = Q.map (algebraMap ℤ ℤ_[p]))
    (hpair : (s : Set (MonicIrredPoly (ZMod p))).Pairwise (Function.onFun IsCoprime Q_lift)) :
    padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ_[p]]
      ⨁ i : s, TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜)
        (Polynomial ℤ_[p] ⧸ Ideal.span {Q_lift i.1}) := by
  classical
  have hann_p : ∀ w : padicGroupPiece p 𝓜, (Q.map (algebraMap ℤ ℤ_[p])) • w = 0 := fun w ↦ by
    rw [padicGroupPiece.map_int_poly_smul]
    induction w using padicGroupPiece.induction_on with
    | tmul m z => rw [padicGroupPiece.polyInt_smul_tmul, hann, padicGroupPiece.tmul_zero_left]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  exact (moduleAnnihilatorQuotLinearEquiv hann_p).trans
    ((LinearEquiv.lTensor (padicGroupPiece p 𝓜)
      (padicPolyQuotCrtLinearEquiv p s hprod hpair)).trans
      (TensorProduct.directSumRight (Polynomial ℤ_[p]) (Polynomial ℤ_[p])
        (padicGroupPiece p 𝓜) _))

/-- Ideal `(p, β)` in `ℤ_[p][X]` generated by `p` and the image of `β ∈ ℤ[X]`. -/
@[expose] noncomputable def maxIdealPolyPadic (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    Ideal (Polynomial ℤ_[p]) :=
  Ideal.span {(p : Polynomial ℤ_[p]), β.map (algebraMap ℤ ℤ_[p])}

theorem maxIdealPolyPadic_def (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    maxIdealPolyPadic p β = Ideal.span {(p : Polynomial ℤ_[p]), β.map (algebraMap ℤ ℤ_[p])} :=
  rfl

/-- Canonical `ℤ_[p][X]`-algebra isomorphism between the `(p, β)`-adic completion of `ℤ_[p][X]`
and `LocalPieceRing p β`. -/
noncomputable def adicPolyPadicEquivLocalPieceRing (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ) :
    AdicCompletion (maxIdealPolyPadic p β) (Polynomial ℤ_[p]) ≃ₐ[Polynomial ℤ_[p]]
      LocalPieceRing p β := by
  let I := maxIdealZX p β
  let 𝔪 := maxIdealPolyPadic p β
  let ι : Polynomial ℤ →+* Polynomial ℤ_[p] := Polynomial.mapRingHom (algebraMap ℤ ℤ_[p])
  have hmapI : I.map ι = 𝔪 := by
    dsimp only [I, 𝔪]
    rw [maxIdealZX_def, maxIdealPolyPadic_def, Ideal.map_span, Set.image_insert_eq,
      Set.image_singleton, map_natCast, Polynomial.coe_mapRingHom]
  have hker_θ : ∀ n : ℕ, I ^ n ≤ RingHom.ker ((Ideal.Quotient.mk (𝔪 ^ n)).comp ι) := fun n ↦ by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow, hmapI]
  let θ (n : ℕ) : (Polynomial ℤ ⧸ I ^ n) →+* (Polynomial ℤ_[p] ⧸ 𝔪 ^ n) :=
    Ideal.Quotient.lift (I ^ n) ((Ideal.Quotient.mk (𝔪 ^ n)).comp ι) (hker_θ n)
  let ψraw (n : ℕ) : Polynomial ℤ_[p] →+* (Polynomial ℤ ⧸ I ^ n) :=
    (LocalPieceRing.evalₐ p β n).toRingHom.comp (polyPadicToLocalPieceRing p β).toRingHom
  have hker_ψ : ∀ n : ℕ, 𝔪 ^ n ≤ RingHom.ker (ψraw n) := fun n ↦ by
    let Jn : Ideal (Polynomial ℤ ⧸ I ^ n) := I.map (Ideal.Quotient.mk (I ^ n))
    have h𝔪_le : 𝔪.map (ψraw n) ≤ Jn := by
      dsimp only [𝔪]; rw [maxIdealPolyPadic_def, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rw [map_natCast]; exact Ideal.mem_map_of_mem _ (natCast_mem_maxIdealZX p β)
      · rw [Set.mem_singleton_iff.mp hx']
        change (LocalPieceRing.evalₐ p β n)
          (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (β.map (algebraMap ℤ ℤ_[p]))) ∈ Jn
        rw [LocalPieceRing.algebraMap_polyPadic_map_int, LocalPieceRing.evalₐ_algebraMap]
        exact Ideal.mem_map_of_mem _ (poly_mem_maxIdealZX p β)
    have hpow_bot : (𝔪 ^ n).map (ψraw n) ≤ ⊥ := by
      rw [Ideal.map_pow]
      exact (Ideal.pow_right_mono h𝔪_le n).trans
        (by rw [← Ideal.map_pow, Ideal.map_quotient_self])
    exact Ideal.map_le_iff_le_comap.mp hpow_bot
  let ψ (n : ℕ) : (Polynomial ℤ_[p] ⧸ 𝔪 ^ n) →+* (Polynomial ℤ ⧸ I ^ n) :=
    Ideal.Quotient.lift (𝔪 ^ n) (ψraw n) (hker_ψ n)
  have hψθ : ∀ (n : ℕ) (q : Polynomial ℤ ⧸ I ^ n), ψ n (θ n q) = q := fun n q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change LocalPieceRing.evalₐ p β n
      (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (f.map (algebraMap ℤ ℤ_[p]))) =
      Ideal.Quotient.mk (I ^ n) f
    rw [LocalPieceRing.algebraMap_polyPadic_map_int, LocalPieceRing.evalₐ_algebraMap]
  have hθψ : ∀ (n : ℕ) (q : Polynomial ℤ_[p] ⧸ 𝔪 ^ n), θ n (ψ n q) = q := fun n q ↦ by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
    change ((θ n).comp (ψraw n)) F = Ideal.Quotient.mk (𝔪 ^ n) F
    induction F using Polynomial.induction_on' with
    | add g h hg hh => rw [map_add, map_add, hg, hh]
    | monomial k z =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
        have hX : ((θ n).comp (ψraw n)) Polynomial.X = Ideal.Quotient.mk (𝔪 ^ n) Polynomial.X := by
          change θ n (LocalPieceRing.evalₐ p β n
            (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) Polynomial.X)) = _
          rw [LocalPieceRing.algebraMap_polyPadic_X, LocalPieceRing.evalₐ_algebraMap]
          change Ideal.Quotient.mk (𝔪 ^ n) (Polynomial.X.map (algebraMap ℤ ℤ_[p])) = _
          rw [Polynomial.map_X]
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n z)
        have hC : ((θ n).comp (ψraw n)) (Polynomial.C z) =
            Ideal.Quotient.mk (𝔪 ^ n) (Polynomial.C z) := by
          change θ n (LocalPieceRing.evalₐ p β n
            (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) (Polynomial.C z))) = _
          rw [LocalPieceRing.algebraMap_polyPadic_C,
            LocalPieceRing.evalₐ_algebraMap_padicInt_of_eq p β n z ha, map_intCast]
          have hker : z - (a : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
            rw [RingHom.mem_ker, map_sub, map_intCast, ha, sub_self]
          rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
          obtain ⟨w, hw⟩ := hker
          symm
          have ha_mk : (a : Polynomial ℤ_[p] ⧸ 𝔪 ^ n) =
              Ideal.Quotient.mk (𝔪 ^ n) (Polynomial.C (a : ℤ_[p])) := by
            rw [Polynomial.C_eq_intCast, map_intCast]
          rw [ha_mk, Ideal.Quotient.eq, ← map_sub, hw, map_mul, map_pow, map_natCast]
          exact Ideal.mul_mem_right _ _
            (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n)
        rw [hX, hC]
  let fwdAdic : AdicCompletion 𝔪 (Polynomial ℤ_[p]) →+* AdicCompletion I (Polynomial ℤ) :=
    AdicCompletion.liftRingHom I (fun n ↦ (ψ n).comp (AdicCompletion.evalₐ 𝔪 n).toRingHom)
      fun {m n} hle ↦ by
        ext x; obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ 𝔪 n x)
        have htr := factor_evalₐ_of_le 𝔪 hle x
        rw [← hF, Ideal.Quotient.factor_mk] at htr
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (ψ n (AdicCompletion.evalₐ 𝔪 n x))
          = ψ m (AdicCompletion.evalₐ 𝔪 m x)
        rw [← hF, ← htr]
        have hinj : Function.Injective (θ m) := fun u v huv ↦ by rw [← hψθ m u, ← hψθ m v, huv]
        apply hinj
        have h1 : θ m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
            (ψ n (Ideal.Quotient.mk (𝔪 ^ n) F))) =
            Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
              (θ n (ψ n (Ideal.Quotient.mk (𝔪 ^ n) F))) := by
          obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ψ n (Ideal.Quotient.mk (𝔪 ^ n) F))
          rw [← hg]; rfl
        rw [h1, hθψ, hθψ, Ideal.Quotient.factor_mk]
  let invAdic : AdicCompletion I (Polynomial ℤ) →+* AdicCompletion 𝔪 (Polynomial ℤ_[p]) :=
    AdicCompletion.liftRingHom 𝔪 (fun n ↦ (θ n).comp (AdicCompletion.evalₐ I n).toRingHom)
      fun {m n} hle ↦ by
        ext x; obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
        have htr := factor_evalₐ_of_le I hle x
        rw [← hf, Ideal.Quotient.factor_mk] at htr
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (θ n (AdicCompletion.evalₐ I n x))
          = θ m (AdicCompletion.evalₐ I m x)
        rw [← hf, ← htr]; rfl
  let eRing : AdicCompletion 𝔪 (Polynomial ℤ_[p]) ≃+* LocalPieceRing p β :=
    ({ fwdAdic with
        invFun := invAdic
        left_inv := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
          change AdicCompletion.evalₐ 𝔪 n (invAdic (fwdAdic x)) = AdicCompletion.evalₐ 𝔪 n x
          rw [AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
          change θ n (AdicCompletion.evalₐ I n (fwdAdic x)) = _
          rw [AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
          exact hθψ n (AdicCompletion.evalₐ 𝔪 n x)
        right_inv := fun y ↦ AdicCompletion.ext_evalₐ fun n ↦ by
          change AdicCompletion.evalₐ I n (fwdAdic (invAdic y)) = AdicCompletion.evalₐ I n y
          rw [AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
          change ψ n (AdicCompletion.evalₐ 𝔪 n (invAdic y)) = _
          rw [AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
          exact hψθ n (AdicCompletion.evalₐ I n y) } :
      AdicCompletion 𝔪 (Polynomial ℤ_[p]) ≃+* AdicCompletion I (Polynomial ℤ)).trans
      (LocalPieceRing.equivAdicCompletion p β).symm.toRingEquiv
  refine AlgEquiv.ofRingEquiv (f := eRing) fun F ↦ LocalPieceRing.ext fun n ↦ ?_
  change AdicCompletion.evalₐ I n (fwdAdic (algebraMap _ _ F)) =
    LocalPieceRing.evalₐ p β n (algebraMap (Polynomial ℤ_[p]) (LocalPieceRing p β) F)
  rw [AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
  change ψ n (AdicCompletion.evalₐ 𝔪 n (algebraMap _ _ F)) = _
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of]
  rfl

/-- Linear isomorphism `(ℤ_[p][X] ⧸ (Q_i)) ⊗_{ℤ_[p][X]} R_{p, β} ≃ₗ[ℤ_[p][X]]
AdicCompletion (maxIdealPolyPadic p β) (ℤ_[p][X] ⧸ (Q_i))`. -/
noncomputable def padicQuotTensorLocalPieceEquivAdic (p : ℕ) [Fact p.Prime]
    (Q_i : Polynomial ℤ_[p]) (β : Polynomial ℤ) :
    TensorProduct (Polynomial ℤ_[p]) (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i}) (LocalPieceRing p β) ≃ₗ[
      Polynomial ℤ_[p]]
      AdicCompletion (maxIdealPolyPadic p β) (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i}) :=
  (LinearEquiv.lTensor (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i})
    (adicPolyPadicEquivLocalPieceRing p β).symm.toLinearEquiv).trans
    ((TensorProduct.comm (Polynomial ℤ_[p]) _ _).trans
      ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maxIdealPolyPadic p β)
        (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i})).restrictScalars (Polynomial ℤ_[p])))

private theorem mem_span_p_polyPadic_of_map_toZMod_eq_zero {p : ℕ} [Fact p.Prime]
    {F : Polynomial ℤ_[p]} (hF : F.map PadicInt.toZMod = 0) :
    F ∈ Ideal.span {(p : Polynomial ℤ_[p])} := by
  rw [Ideal.mem_span_singleton]
  have hdvd : ∀ k : ℕ, (p : ℤ_[p]) ∣ F.coeff k := fun k ↦ by
    have hk0 : PadicInt.toZMod (F.coeff k) = 0 := by
      simpa [Polynomial.coeff_map] using congr_arg (fun g ↦ g.coeff k) hF
    have hmem : F.coeff k ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rwa [← PadicInt.ker_toZMod, RingHom.mem_ker]
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  choose q hq using hdvd
  refine ⟨∑ k ∈ F.support, Polynomial.monomial k (q k), ?_⟩
  rw [(map_natCast Polynomial.C p).symm, Finset.mul_sum]
  conv_lhs => rw [F.as_sum_support]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hq k, Polynomial.C_mul_monomial]

/-- Off-diagonal vanishing: when `β mod p ≠ β_i`, the tensor product
`(ℤ_[p][X] ⧸ (Q_i)) ⊗_{ℤ_[p][X]} R_{p, β}` is trivial (`Subsingleton`). -/
theorem subsingleton_padicQuotTensorLocalPiece_of_ne (p : ℕ) [Fact p.Prime]
    {Q_i : Polynomial ℤ_[p]} {β_i β_j : MonicIrredPoly (ZMod p)} {e_i : ℕ}
    (hQi_map : Q_i.map PadicInt.toZMod = β_i.1 ^ e_i) (hne : β_i ≠ β_j)
    {β : Polynomial ℤ} (hβ_map : β.map (Int.castRingHom (ZMod p)) = β_j.1) :
    Subsingleton (TensorProduct (Polynomial ℤ_[p])
      (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i}) (LocalPieceRing p β)) := by
  let A := Polynomial ℤ_[p]
  let 𝒬 := A ⧸ Ideal.span {Q_i}
  let 𝔪 := maxIdealPolyPadic p β
  obtain ⟨u₀, v₀, huv₀⟩ : IsCoprime (β_i.1 ^ e_i) β_j.1 :=
    (isCoprime_monicIrredPoly_of_ne hne).pow_left
  have hsurj : Function.Surjective (Polynomial.mapRingHom (PadicInt.toZMod (p := p))) :=
    Polynomial.map_surjective _ (ZMod.ringHom_surjective PadicInt.toZMod)
  obtain ⟨U, hU⟩ := hsurj u₀; obtain ⟨V, hV⟩ := hsurj v₀
  have hβ_padic : (β.map (algebraMap ℤ ℤ_[p])).map PadicInt.toZMod = β_j.1 := by
    rw [Polynomial.map_map]
    have hcomp : PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p]) = Int.castRingHom (ZMod p) :=
      RingHom.ext fun z ↦ by simp
    rw [hcomp, hβ_map]
  have hdiff0 : (U * Q_i + V * β.map (algebraMap ℤ ℤ_[p]) - 1).map PadicInt.toZMod = 0 := by
    rw [Polynomial.coe_mapRingHom] at hU hV
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, hU, hV, hQi_map, hβ_padic, huv₀, sub_self]
  obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.mp (mem_span_p_polyPadic_of_map_toZMod_eq_zero hdiff0)
  have h1_mem : (1 : 𝒬) ∈ (𝔪 • ⊤ : Submodule A 𝒬) := by
    let g : A := V * β.map (algebraMap ℤ ℤ_[p]) - (p : A) * W
    have hm_mem : g ∈ 𝔪 :=
      sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    have hmk : g • (1 : 𝒬) = (1 : 𝒬) := by
      change Ideal.Quotient.mk (Ideal.span {Q_i}) g * 1 = Ideal.Quotient.mk (Ideal.span {Q_i}) 1
      rw [mul_one, Ideal.Quotient.eq]; refine Ideal.mem_span_singleton.mpr ⟨-U, ?_⟩
      dsimp only [g]; linear_combination hW
    rw [← hmk]; exact Submodule.smul_mem_smul hm_mem Submodule.mem_top
  have htop : ∀ n : ℕ, (𝔪 ^ n • ⊤ : Submodule A 𝒬) = ⊤ := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
        rw [pow_succ', Submodule.mul_smul, ih, eq_top_iff]; intro q _
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hF : Ideal.Quotient.mk (Ideal.span {Q_i}) F = F • (1 : 𝒬) := by
          change _ = Ideal.Quotient.mk (Ideal.span {Q_i}) F * 1; rw [mul_one]
        rw [hF]; exact Submodule.smul_mem _ F h1_mem
  have hsub_adic : Subsingleton (AdicCompletion 𝔪 𝒬) :=
    ⟨fun x y ↦ AdicCompletion.ext fun n ↦ by
      have : Subsingleton (𝒬 ⧸ (𝔪 ^ n • ⊤ : Submodule A 𝒬)) :=
        Submodule.Quotient.subsingleton_iff.mpr (htop n)
      exact Subsingleton.elim _ _⟩
  exact (padicQuotTensorLocalPieceEquivAdic p Q_i β).toEquiv.subsingleton

/-- Cofinal ideal filtration on `ℤ_[p][X] ⧸ (Q_i)` between `maxIdealPolyPadic p β` and
`Ideal.span {(p : ℤ_[p][X])}` when `β mod p = β_i`. -/
theorem ghostlyForce_filtration (p : ℕ) [Fact p.Prime]
    {Q_i : Polynomial ℤ_[p]} {β_i : MonicIrredPoly (ZMod p)} {e_i : ℕ}
    (hQi_map : Q_i.map PadicInt.toZMod = β_i.1 ^ e_i)
    {β : Polynomial ℤ} (hβ_map : β.map (Int.castRingHom (ZMod p)) = β_i.1) (n : ℕ) :
    ((maxIdealPolyPadic p β) ^ (n * e_i) •
        (⊤ : Submodule (Polynomial ℤ_[p]) (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i}))) ≤
      ((Ideal.span {(p : Polynomial ℤ_[p])}) ^ n • ⊤) ∧
    ((Ideal.span {(p : Polynomial ℤ_[p])}) ^ n •
        (⊤ : Submodule (Polynomial ℤ_[p]) (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i}))) ≤
      ((maxIdealPolyPadic p β) ^ n • ⊤) := by
  let A := Polynomial ℤ_[p]
  let 𝔪 := maxIdealPolyPadic p β
  let Ip : Ideal A := Ideal.span {(p : A)}
  refine ⟨?_, Submodule.smul_mono_left (Ideal.pow_right_mono
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))) n)⟩
  let βA : A := β.map (algebraMap ℤ ℤ_[p])
  have hβ_padic : βA.map PadicInt.toZMod = β_i.1 := by
    rw [Polynomial.map_map]
    have hcomp : PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p]) = Int.castRingHom (ZMod p) :=
      RingHom.ext fun z ↦ by simp
    rw [hcomp, hβ_map]
  have hdiff0 : (βA ^ e_i - Q_i).map PadicInt.toZMod = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, hβ_padic, hQi_map, sub_self]
  obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.mp (mem_span_p_polyPadic_of_map_toZMod_eq_zero hdiff0)
  have hme_le : 𝔪 ^ e_i ≤ Ip ⊔ Ideal.span {Q_i} := by
    have hpair : 𝔪 ^ e_i ≤ Ideal.span {(p : A)} ⊔ Ideal.span {βA ^ e_i} := by
      have hm_eq : 𝔪 = Ideal.span {(p : A)} + Ideal.span {βA} := by
        dsimp only [𝔪, βA]; rw [maxIdealPolyPadic_def, Ideal.span_insert, ← Submodule.add_eq_sup]
      rw [hm_eq, Commute.add_pow (Commute.all _ _)]
      refine Finset.sum_induction _ (· ≤ Ideal.span {(p : A)} ⊔ Ideal.span {βA ^ e_i})
        (fun _ _ h₁ h₂ ↦ sup_le h₁ h₂) (by simp) fun i _ ↦ Ideal.mul_le_left.trans ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp [Ideal.span_singleton_pow, le_sup_right]
      · exact le_sup_of_le_left (Ideal.mul_le_left.trans (Ideal.pow_le_self (by omega)))
    refine hpair.trans (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    rw [show βA ^ e_i = (p : A) * W + Q_i by linear_combination hW]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right W Ip (Ideal.mem_span_singleton_self _))
      (Ideal.mem_span_singleton_self _)
  have hmn_le : 𝔪 ^ (n * e_i) ≤ Ip ^ n ⊔ Ideal.span {Q_i} := by
    have hmul : n * e_i = e_i * n := mul_comm n e_i
    rw [hmul, pow_mul]
    refine (Ideal.pow_right_mono hme_le n).trans ?_
    rw [← Submodule.add_eq_sup, Commute.add_pow (Commute.all _ _)]
    refine Finset.sum_induction _ (· ≤ Ip ^ n ⊔ Ideal.span {Q_i})
      (fun _ _ h₁ h₂ ↦ sup_le h₁ h₂) (by simp) fun k hk ↦ ?_
    by_cases hkn : k = n
    · subst hkn; simp [le_sup_left]
    · have hklt : k < n + 1 := Finset.mem_range.mp hk
      exact le_sup_of_le_right (Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
        (Ideal.pow_le_self (by omega))))
  rw [Submodule.smul_le]
  intro r hr q _
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hmn_le hr)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [add_smul]
  have hb0 : (Q_i * c) • Ideal.Quotient.mk (Ideal.span {Q_i}) F = 0 := by
    change Ideal.Quotient.mk (Ideal.span {Q_i}) (Q_i * c * F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hb0, add_zero]; exact Submodule.smul_mem_smul ha Submodule.mem_top

private noncomputable def adicCompletionCofinalLinearEquiv {A : Type*} [CommRing A]
    {J K : Ideal A} {N : Type*} [AddCommGroup N] [Module A N] {e : ℕ} (he : 1 ≤ e)
    (hJK : ∀ n : ℕ, (J ^ (n * e) • ⊤ : Submodule A N) ≤ (K ^ n • ⊤))
    (hKJ : ∀ n : ℕ, (K ^ n • ⊤ : Submodule A N) ≤ (J ^ n • ⊤)) :
    AdicCompletion J N ≃ₗ[A] AdicCompletion K N := by
  let fwd : AdicCompletion J N →ₗ[A] AdicCompletion K N :=
    { toFun := fun y ↦
        ⟨fun n ↦ Submodule.factor (hJK n) (y.val (n * e)), fun {m n} hmn ↦ by
          have htr := y.property (Nat.mul_le_mul_right e hmn)
          obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (y.val (n * e))
          change Submodule.factor _ (Submodule.factor (hJK n) (y.val (n * e))) =
            Submodule.factor (hJK m) (y.val (m * e))
          rw [← htr, ← hv]; rfl⟩
      map_add' := fun x y ↦ AdicCompletion.ext fun n ↦ map_add (Submodule.factor (hJK n)) _ _
      map_smul' := fun r x ↦ AdicCompletion.ext fun n ↦ by
        change Submodule.factor (hJK n) (r • x.val (n * e)) =
          r • Submodule.factor (hJK n) (x.val (n * e))
        exact map_smul (Submodule.factor (hJK n)) r _ }
  let inv : AdicCompletion K N →ₗ[A] AdicCompletion J N :=
    { toFun := fun x ↦
        ⟨fun n ↦ Submodule.factor (hKJ n) (x.val n), fun {m n} hmn ↦ by
          have htr := x.property hmn
          obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
          change Submodule.factor _ (Submodule.factor (hKJ n) (x.val n)) =
            Submodule.factor (hKJ m) (x.val m)
          rw [← htr, ← hv]; rfl⟩
      map_add' := fun x y ↦ AdicCompletion.ext fun n ↦ map_add (Submodule.factor (hKJ n)) _ _
      map_smul' := fun r x ↦ AdicCompletion.ext fun n ↦ by
        change Submodule.factor (hKJ n) (r • x.val n) = r • Submodule.factor (hKJ n) (x.val n)
        exact map_smul (Submodule.factor (hKJ n)) r _ }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_)
    (LinearMap.ext fun y ↦ AdicCompletion.ext fun n ↦ ?_)
  · have htr := x.property (Nat.le_mul_of_pos_right n he)
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x.val (n * e))
    change Submodule.factor (hJK n) (Submodule.factor (hKJ (n * e)) (x.val (n * e))) = x.val n
    rw [← htr, ← hv]; rfl
  · have htr := y.property (Nat.le_mul_of_pos_right n he)
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (y.val (n * e))
    change Submodule.factor (hKJ n) (Submodule.factor (hJK n) (y.val (n * e))) = y.val n
    rw [← htr, ← hv]; rfl

/-- Diagonal self-isomorphism: when `β mod p = β_i`,
`(ℤ_[p][X] ⧸ (Q_i)) ⊗_{ℤ_[p][X]} R_{p, β} ≃ₗ[ℤ_[p][X]] ℤ_[p][X] ⧸ (Q_i)`. -/
noncomputable def padicQuotTensorLocalPieceEquivSelf (p : ℕ) [Fact p.Prime]
    {Q_i : Polynomial ℤ_[p]} (hQi_mon : Q_i.Monic) {β_i : MonicIrredPoly (ZMod p)} {e_i : ℕ}
    (he_i : 1 ≤ e_i) (hQi_map : Q_i.map PadicInt.toZMod = β_i.1 ^ e_i)
    {β : Polynomial ℤ} (hβ_map : β.map (Int.castRingHom (ZMod p)) = β_i.1) :
    TensorProduct (Polynomial ℤ_[p]) (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i})
      (LocalPieceRing p β) ≃ₗ[Polynomial ℤ_[p]]
      (Polynomial ℤ_[p] ⧸ Ideal.span {Q_i}) := by
  let A := Polynomial ℤ_[p]
  let 𝒬 := A ⧸ Ideal.span {Q_i}
  let Ip : Ideal A := Ideal.span {(p : A)}
  let Jp : Ideal ℤ_[p] := IsLocalRing.maximalIdeal ℤ_[p]
  have hfin : Module.Finite ℤ_[p] 𝒬 :=
    Module.Finite.equiv (polyQuotMonicLinearEquiv hQi_mon).symm
  have hcomp_zp : IsAdicComplete Jp 𝒬 := IsAdicComplete.of_finite Jp 𝒬
  have hsmul_eq : ∀ (n : ℕ) (x : 𝒬),
      x ∈ (Ip ^ n • ⊤ : Submodule A 𝒬) ↔ x ∈ (Jp ^ n • ⊤ : Submodule ℤ_[p] 𝒬) := fun n x ↦ by
    have hIp : Ip ^ n = Ideal.span {((p : A) ^ n)} := Ideal.span_singleton_pow (p : A) n
    have hJp : Jp ^ n = Ideal.span {((p : ℤ_[p]) ^ n)} := by
      change (IsLocalRing.maximalIdeal ℤ_[p]) ^ n = _
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun _ _ ↦ add_mem)
      rw [hIp, Ideal.mem_span_singleton] at hr; obtain ⟨g, rfl⟩ := hr
      rw [mul_smul]
      have hsmul_pn : ((p : A) ^ n) • (g • y) = ((p : ℤ_[p]) ^ n) • (g • y) := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      rw [hsmul_pn]
      exact Submodule.smul_mem_smul
        (hJp ▸ Ideal.mem_span_singleton_self ((p : ℤ_[p]) ^ n)) Submodule.mem_top
    · intro hx
      refine Submodule.smul_induction_on hx (fun c hc y _ ↦ ?_) (fun _ _ ↦ add_mem)
      rw [hJp, Ideal.mem_span_singleton] at hc; obtain ⟨z, rfl⟩ := hc
      have hcz : (((p : ℤ_[p]) ^ n * z) : ℤ_[p]) • y = ((p : A) ^ n * Polynomial.C z) • y := by
        rw [mul_smul, mul_smul, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul, ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
      rw [hcz]
      exact Submodule.smul_mem_smul
        (hIp ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) Submodule.mem_top
  have hcomp_A : IsAdicComplete Ip 𝒬 :=
    { haus' := fun x hx ↦ hcomp_zp.haus' x fun n ↦
        SModEq.zero.mpr ((hsmul_eq n x).mp (SModEq.zero.mp (hx n)))
      prec' := fun f hf ↦ by
        obtain ⟨L, hL⟩ := hcomp_zp.prec' f fun {m n} hmn ↦
          SModEq.sub_mem.mpr ((hsmul_eq m _).mp (SModEq.sub_mem.mp (hf hmn)))
        exact ⟨L, fun n ↦ SModEq.sub_mem.mpr ((hsmul_eq n _).mpr (SModEq.sub_mem.mp (hL n)))⟩ }
  have hghost := fun n ↦ ghostlyForce_filtration p hQi_map hβ_map n
  exact (padicQuotTensorLocalPieceEquivAdic p Q_i β).trans
    ((adicCompletionCofinalLinearEquiv he_i (fun n ↦ (hghost n).1) (fun n ↦ (hghost n).2)).trans
      (AdicCompletion.ofLinearEquiv Ip 𝒬).symm)

/-! ### Direct-sum decomposition `𝓜_p ≃ₗ[ℤ[X]] ⨁_β 𝓜_{p, β}` -/

private theorem nonempty_padicGroupPieceEquivDirectSumLocalModulePiece (p : ℕ) [Fact p.Prime]
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] [Module.Finite ℤ 𝓜]
    (rep : MonicIrredPoly (ZMod p) → Polynomial ℤ)
    (hrep : ∀ β : MonicIrredPoly (ZMod p),
      (rep β).Monic ∧ (rep β).map (Int.castRingHom (ZMod p)) = β.1) :
    Nonempty (padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ]
      ⨁ β : MonicIrredPoly (ZMod p), localModulePiece p (rep β) 𝓜) := by
  classical
  obtain ⟨Q, hQ_mon, _, hQ_ann⟩ := exists_monic_annihilator_of_finite_int 𝓜
  have hQ_padic_mon : (Q.map (algebraMap ℤ ℤ_[p])).Monic := hQ_mon.map _
  have hQ_mod_mon : (Q.map (Int.castRingHom (ZMod p))).Monic := hQ_mon.map _
  obtain ⟨s, e, he_pos, hfac⟩ := exists_monicIrred_pow_factorization hQ_mod_mon
  have hmap_eq : (Q.map (algebraMap ℤ ℤ_[p])).map PadicInt.toZMod = ∏ β ∈ s, β.1 ^ e β := by
    rw [Polynomial.map_map]
    have hcomp : PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p]) = Int.castRingHom (ZMod p) :=
      RingHom.ext fun z ↦ by simp
    rw [hcomp, hfac]
  obtain ⟨Q_lift, hQl_mon, hQl_prod, hQl_map, hQl_pair⟩ :=
    exists_hensel_monic_factorization_padic p s e hQ_padic_mon hmap_eq
  let 𝒬 (i : s) := Polynomial ℤ_[p] ⧸ Ideal.span {Q_lift i.1}
  let lazyPadic := padicGroupPieceLazyYarnEquiv p hQ_ann s hQl_prod hQl_pair
  have hsmul_tens : ∀ {R : Type} [AddCommGroup R] [Module (Polynomial ℤ_[p]) R]
      (f : Polynomial ℤ) (x : TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) R),
      f • x = (f.map (algebraMap ℤ ℤ_[p])) • x := fun f x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul v r =>
        change (f • v) ⊗ₜ[Polynomial ℤ_[p]] r =
          ((f.map (algebraMap ℤ ℤ_[p])) • v) ⊗ₜ[Polynomial ℤ_[p]] r
        rw [padicGroupPiece.map_int_poly_smul]
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, smul_add, hx₁, hx₂]
  let lazyInt : padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ]
      ⨁ i : s, TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (𝒬 i) :=
    { lazyPadic.toAddEquiv with
      map_smul' := fun f w ↦ by
        change lazyPadic (f • w) = f • lazyPadic w
        rw [← padicGroupPiece.map_int_poly_smul p f w, lazyPadic.map_smul]
        ext i; exact (hsmul_tens f _).symm }
  let pieceDecomp (β : MonicIrredPoly (ZMod p)) :
      localModulePiece p (rep β) 𝓜 ≃ₗ[Polynomial ℤ]
        ⨁ i : s, TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜)
          (TensorProduct (Polynomial ℤ_[p]) (𝒬 i) (LocalPieceRing p (rep β))) := by
    let stepPadic : TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜)
        (LocalPieceRing p (rep β)) ≃ₗ[Polynomial ℤ_[p]]
        ⨁ i : s, TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜)
          (TensorProduct (Polynomial ℤ_[p]) (𝒬 i) (LocalPieceRing p (rep β))) :=
      (LinearEquiv.rTensor (LocalPieceRing p (rep β)) lazyPadic).trans
        ((TensorProduct.directSumLeft (Polynomial ℤ_[p]) (Polynomial ℤ_[p]) _
          (LocalPieceRing p (rep β))).trans
          (DirectSum.congrLinearEquiv fun i ↦
            TensorProduct.assoc (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (𝒬 i)
              (LocalPieceRing p (rep β))))
    exact (localModulePieceEquivPadicTensor p (rep β) 𝓜).trans
      { stepPadic.toAddEquiv with
        map_smul' := fun f x ↦ by
          change stepPadic (f • x) = f • stepPadic x
          rw [hsmul_tens f x, stepPadic.map_smul]; ext i; exact (hsmul_tens f _).symm }
  have hout_sub : ∀ (β : MonicIrredPoly (ZMod p)), β ∉ s →
      Subsingleton (localModulePiece p (rep β) 𝓜) := fun β hβ ↦ by
    have : ∀ i : s, Subsingleton (TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜)
        (TensorProduct (Polynomial ℤ_[p]) (𝒬 i) (LocalPieceRing p (rep β)))) := fun i ↦ by
      have : Subsingleton (TensorProduct (Polynomial ℤ_[p]) (𝒬 i) (LocalPieceRing p (rep β))) :=
        subsingleton_padicQuotTensorLocalPiece_of_ne p (β_j := β) (hQl_map i.1 i.2)
          (fun h ↦ hβ (h ▸ i.2)) (hrep β).2
      infer_instance
    exact (pieceDecomp β).toEquiv.subsingleton
  let inEquiv (i : s) :
      TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (𝒬 i) ≃ₗ[Polynomial ℤ]
        localModulePiece p (rep i.1) 𝓜 := by
    let F (j : s) := TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜)
      (TensorProduct (Polynomial ℤ_[p]) (𝒬 j) (LocalPieceRing p (rep i.1)))
    have hother : ∀ j : s, j ≠ i → Subsingleton (F j) := fun j hji ↦ by
      have : Subsingleton (TensorProduct (Polynomial ℤ_[p]) (𝒬 j) (LocalPieceRing p (rep i.1))) :=
        subsingleton_padicQuotTensorLocalPiece_of_ne p (β_j := i.1) (hQl_map j.1 j.2)
          (fun h ↦ hji (Subtype.ext h)) (hrep i.1).2
      infer_instance
    let projSingle : (⨁ j : s, F j) ≃ₗ[Polynomial ℤ] F i :=
      LinearEquiv.ofLinearMap
        (DirectSum.component (Polynomial ℤ) s F i)
        (DirectSum.lof (Polynomial ℤ) s F i)
        (LinearMap.ext fun x ↦ DirectSum.component.lof_self (Polynomial ℤ) i x)
        (LinearMap.ext fun y ↦ DFinsupp.ext fun j ↦ by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
          by_cases hji : j = i
          · subst hji; exact DirectSum.of_eq_same j (y j)
          · have := hother j hji; exact Subsingleton.elim _ _)
    let zombieSelfPadic : F i ≃ₗ[Polynomial ℤ_[p]]
        TensorProduct (Polynomial ℤ_[p]) (padicGroupPiece p 𝓜) (𝒬 i) :=
      LinearEquiv.lTensor (padicGroupPiece p 𝓜)
        (padicQuotTensorLocalPieceEquivSelf p (hQl_mon i.1 i.2) (he_pos i.1 i.2)
          (hQl_map i.1 i.2) (hrep i.1).2)
    exact ((pieceDecomp i.1).trans (projSingle.trans
      { zombieSelfPadic.toAddEquiv with
        map_smul' := fun f x ↦ by
          change zombieSelfPadic (f • x) = f • zombieSelfPadic x
          rw [hsmul_tens f x, zombieSelfPadic.map_smul, ← hsmul_tens] })).symm
  let Gfull (β : MonicIrredPoly (ZMod p)) := localModulePiece p (rep β) 𝓜
  let gsub (i : s) := Gfull i.1
  let fwdIncl : (⨁ i : s, gsub i) →ₗ[Polynomial ℤ] ⨁ β : MonicIrredPoly (ZMod p), Gfull β :=
    DirectSum.toModule (Polynomial ℤ) s _ fun i ↦
      DirectSum.lof (Polynomial ℤ) (MonicIrredPoly (ZMod p)) Gfull i.1
  let invIncl : (⨁ β : MonicIrredPoly (ZMod p), Gfull β) →ₗ[Polynomial ℤ] ⨁ i : s, gsub i :=
    DirectSum.toModule (Polynomial ℤ) (MonicIrredPoly (ZMod p)) _ fun β ↦
      if hβ : β ∈ s then DirectSum.lof (Polynomial ℤ) s gsub ⟨β, hβ⟩ else 0
  let inclDirectSum : (⨁ i : s, gsub i) ≃ₗ[Polynomial ℤ]
      ⨁ β : MonicIrredPoly (ZMod p), Gfull β :=
    LinearEquiv.ofLinearMap fwdIncl invIncl
      (LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        induction y using DirectSum.induction_on with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂]
        | of β x =>
            rw [← DirectSum.lof_eq_of (Polynomial ℤ)]
            dsimp only [invIncl]
            rw [DirectSum.toModule_lof]
            by_cases hβ : β ∈ s
            · simp only [hβ, ↓reduceDIte]
              dsimp only [fwdIncl]
              rw [DirectSum.toModule_lof]
            · simp only [hβ, ↓reduceDIte, LinearMap.zero_apply, map_zero]
              have := hout_sub β hβ
              rw [Subsingleton.elim x 0, map_zero])
      (LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        induction x using DirectSum.induction_on with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
        | of i z =>
            rw [← DirectSum.lof_eq_of (Polynomial ℤ)]
            dsimp only [fwdIncl]
            rw [DirectSum.toModule_lof]
            dsimp only [invIncl]
            rw [DirectSum.toModule_lof]
            simp only [i.2, ↓reduceDIte])
  exact ⟨lazyInt.trans ((DirectSum.congrLinearEquiv inEquiv).trans inclDirectSum)⟩

/-- Direct-sum decomposition `𝓜_p ≃ₗ[ℤ[X]] ⨁_β 𝓜_{p, rep β}` for any `ℤ[X]`-module `𝓜`
finitely generated over `ℤ`, any prime `p`, and any family `rep` of monic lifts in `ℤ[X]` of the
monic irreducibles in `(ZMod p)[X]`. -/
noncomputable def padicGroupPieceEquivDirectSumLocalModulePiece (p : ℕ) [Fact p.Prime]
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] [Module.Finite ℤ 𝓜]
    (rep : MonicIrredPoly (ZMod p) → Polynomial ℤ)
    (hrep : ∀ β : MonicIrredPoly (ZMod p),
      (rep β).Monic ∧ (rep β).map (Int.castRingHom (ZMod p)) = β.1) :
    padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ]
      ⨁ β : MonicIrredPoly (ZMod p), localModulePiece p (rep β) 𝓜 :=
  Classical.choice (nonempty_padicGroupPieceEquivDirectSumLocalModulePiece p 𝓜 rep hrep)

/-- Canonical-representative specialization of `padicGroupPieceEquivDirectSumLocalModulePiece`
using `liftMonicPoly β.1`. -/
noncomputable def padicGroupPieceEquivDirectSumLocalModulePieceLift (p : ℕ) [Fact p.Prime]
    (𝓜 : Type u) [AddCommGroup 𝓜] [Module (Polynomial ℤ) 𝓜] [Module.Finite ℤ 𝓜] :
    padicGroupPiece p 𝓜 ≃ₗ[Polynomial ℤ]
      ⨁ β : MonicIrredPoly (ZMod p), localModulePiece p (liftMonicPoly β.1) 𝓜 :=
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  padicGroupPieceEquivDirectSumLocalModulePiece p 𝓜 (fun β ↦ liftMonicPoly β.1)
    fun β ↦ ⟨monic_liftMonicPoly β.1, map_liftMonicPoly β.1 β.2.1⟩

end Papers.arxiv_2603_26932

end
