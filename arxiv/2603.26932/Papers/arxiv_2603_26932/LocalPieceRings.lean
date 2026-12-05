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

public import Papers.arxiv_2603_26932.MaximalIdealsPoly

import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# Topological Local Piece Rings `R_{p, β}`, Profinite `ℤ[X]`, and Haar Coefficient Series

This module formalizes the topological, measure-theoretic, and coefficient-series structure of the
local piece rings `R_{p, β}` and the profinite completion `\widehat{ℤ[X]}` in Section 2.2.1 of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

* `LocalPieceRingBorel`, `LocalPieceRingBorelAt`, `localPieceHaar`,
  `isAdic_maximalIdeal_localPieceRingBorel`, `isOpen_maximalIdeal_pow_localPieceRingBorel`:
  compact Hausdorff second-countable Borel topological ring wrapper for `R_{p, β}` and its unique
  additive Haar probability measure.
* `profinitePolyAlgEquiv`, `profinitePolyBorelHomeomorph`, `map_profiniteHaar_poly_eq_infinitePi`:
  Chinese remainder isomorphism `\widehat{ℤ[X]} ≃ₐ[ℤ[X]] ∏_{p, β} R_{p, β}` and product Haar law.
* `localPieceSeriesEquiv`, `localPieceSeriesEquiv_apply`, `hasSum_localPieceSeriesTerm`,
  `map_infinitePi_padicHaar_localPieceSeriesEquiv`: homeomorphism from `ℕ → Fin (deg β) → ℤ_[p]` to
  `R_{p, β}` via `∑'_{i=0}^∞ (∑_{j < deg β} C_{i,j} X^j) β^i` and the i.i.d. `p`-adic Haar
  coefficient law.

## Source correspondence

* Equation `eq: ProfiniteZpbeta`: `LocalPieceRingBorel`, `profinitePolyAlgEquiv`,
  `profinitePolyBorelHomeomorph`, `localPieceSeriesEquiv`.
* Equation `eq: HaarElementZpbeta` and product Haar law: `localPieceHaar`,
  `map_profiniteHaar_poly_eq_infinitePi`, `map_infinitePi_padicHaar_localPieceSeriesEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_26932

open Polynomial MeasureTheory
open scoped Topology

/-! ### Topological/Borel wrapper `LocalPieceRingBorel` and Haar probability measure -/

/-- Compact Hausdorff second-countable Borel topological ring wrapper around `LocalPieceRing p β`
equipped with its `(p, β)`-adic projective-limit topology. -/
@[expose] def LocalPieceRingBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (_hβ : β.Monic) (_hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) : Type :=
  LocalPieceRing p β

namespace LocalPieceRingBorel

section Instances

variable (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
  (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))

noncomputable instance instCommRing : CommRing (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (CommRing (LocalPieceRing p β))
noncomputable instance instAlgebraPolyInt :
    Algebra (Polynomial ℤ) (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (Algebra (Polynomial ℤ) (LocalPieceRing p β))
noncomputable instance instAlgebraPadicInt : Algebra ℤ_[p] (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (Algebra ℤ_[p] (LocalPieceRing p β))
instance instIsScalarTowerIntPadic : IsScalarTower ℤ ℤ_[p] (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (IsScalarTower ℤ ℤ_[p] (LocalPieceRing p β))
noncomputable instance instAlgebraPolyPadicInt :
    Algebra (Polynomial ℤ_[p]) (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (Algebra (Polynomial ℤ_[p]) (LocalPieceRing p β))
instance instIsScalarTowerPadicPolyPadic :
    IsScalarTower ℤ_[p] (Polynomial ℤ_[p]) (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (IsScalarTower ℤ_[p] (Polynomial ℤ_[p]) (LocalPieceRing p β))
instance instIsNoetherianRing : IsNoetherianRing (LocalPieceRingBorel p β hβ hirr) :=
  inferInstanceAs (IsNoetherianRing (LocalPieceRing p β))
instance instIsLocalRing : IsLocalRing (LocalPieceRingBorel p β hβ hirr) :=
  isLocalRing_localPieceRing p hirr

/-- Canonical `ℤ[X]`-algebra equivalence with `LocalPieceRing p β`. -/
@[expose] noncomputable def equivLocalPieceRing :
    LocalPieceRingBorel p β hβ hirr ≃ₐ[Polynomial ℤ] LocalPieceRing p β := AlgEquiv.refl

/-- Projective-limit coordinate map into `∀ k : ℕ, FinQuotient ⟨(maxIdealZX p β)^k, ...⟩`. -/
@[expose] noncomputable def toPiFinQuotient :
    LocalPieceRingBorel p β hβ hirr →ₐ[Polynomial ℤ]
      ∀ k : ℕ, FinQuotient ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩ :=
  AlgHom.pi fun k ↦
    (FinQuotient.equivQuotient
      ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩).symm.toAlgHom.comp
      (LocalPieceRing.evalₐ p β k)

theorem toPiFinQuotient_injective : Function.Injective (toPiFinQuotient p β hβ hirr) :=
  fun _ _ h ↦ LocalPieceRing.ext fun k ↦ congr_fun h k

noncomputable instance instTopologicalSpace :
    TopologicalSpace (LocalPieceRingBorel p β hβ hirr) :=
  TopologicalSpace.induced (toPiFinQuotient p β hβ hirr) inferInstance

theorem isInducing_toPiFinQuotient : Topology.IsInducing (toPiFinQuotient p β hβ hirr) := ⟨rfl⟩

theorem isEmbedding_toPiFinQuotient : Topology.IsEmbedding (toPiFinQuotient p β hβ hirr) :=
  ⟨isInducing_toPiFinQuotient p β hβ hirr, toPiFinQuotient_injective p β hβ hirr⟩

theorem isClosed_range_toPiFinQuotient : IsClosed (Set.range (toPiFinQuotient p β hβ hirr)) := by
  have hrange : Set.range (toPiFinQuotient p β hβ hirr) =
      { y : ∀ k : ℕ, FinQuotient ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩ |
        ∀ (m n : ℕ) (hle : m ≤ n),
          finQuotFactor (I := ⟨(maxIdealZX p β) ^ n, finite_poly_quot_pow p hβ n⟩)
            (J := ⟨(maxIdealZX p β) ^ m, finite_poly_quot_pow p hβ m⟩)
            (Ideal.pow_le_pow_right hle) (y n) = y m } := by
    ext y; refine ⟨fun ⟨x, hx⟩ m n hle ↦ hx ▸ LocalPieceRing.factor_evalₐ p β hle x, fun hy ↦ ?_⟩
    have hsmul : ∀ k : ℕ, ((maxIdealZX p β) ^ k • ⊤ : Ideal (Polynomial ℤ)) =
        (maxIdealZX p β) ^ k := fun _ ↦ by simp
    let x : AdicCompletion (maxIdealZX p β) (Polynomial ℤ) :=
      ⟨fun k ↦ (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (hsmul k)).symm (y k),
        fun {m n} hle ↦ by
          obtain ⟨f, hf⟩ :=
            Ideal.Quotient.mk_surjective (y n : Polynomial ℤ ⧸ (maxIdealZX p β) ^ n)
          change AdicCompletion.transitionMap (maxIdealZX p β) (Polynomial ℤ) hle
            ((Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (hsmul n)).symm (y n)) =
            (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (hsmul m)).symm (y m)
          rw [← hy m n hle, ← hf]; rfl⟩
    refine ⟨x, funext fun k ↦ ?_⟩
    change AdicCompletion.evalₐ (maxIdealZX p β) k x = y k
    exact (Ideal.quotientEquivAlgOfEq (Polynomial ℤ) (hsmul k)).apply_symm_apply (y k)
  rw [hrange]; simp only [Set.ofPred_forall]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

theorem isClosedEmbedding_toPiFinQuotient :
    Topology.IsClosedEmbedding (toPiFinQuotient p β hβ hirr) :=
  ⟨isEmbedding_toPiFinQuotient p β hβ hirr, isClosed_range_toPiFinQuotient p β hβ hirr⟩

instance instT2Space : T2Space (LocalPieceRingBorel p β hβ hirr) :=
  (isEmbedding_toPiFinQuotient p β hβ hirr).t2Space
instance instCompactSpace : CompactSpace (LocalPieceRingBorel p β hβ hirr) :=
  (isClosedEmbedding_toPiFinQuotient p β hβ hirr).compactSpace
instance instSecondCountableTopology :
    SecondCountableTopology (LocalPieceRingBorel p β hβ hirr) := by
  have : ∀ k : ℕ, SecondCountableTopology
      (FinQuotient ⟨(maxIdealZX p β) ^ k, finite_poly_quot_pow p hβ k⟩) := fun _ ↦
    DiscreteTopology.secondCountableTopology_of_countable
  exact (isEmbedding_toPiFinQuotient p β hβ hirr).secondCountableTopology

instance instIsTopologicalRing : IsTopologicalRing (LocalPieceRingBorel p β hβ hirr) := by
  have hind := isInducing_toPiFinQuotient p β hβ hirr
  let φ := toPiFinQuotient p β hβ hirr
  have : ContinuousAdd (LocalPieceRingBorel p β hβ hirr) :=
    ⟨hind.continuous_iff.mpr (by
      have h : (φ ∘ fun q : LocalPieceRingBorel p β hβ hirr × _ ↦ q.1 + q.2) =
          fun q ↦ φ q.1 + φ q.2 := funext fun _ ↦ map_add φ _ _
      rw [h]
      exact (hind.continuous.comp continuous_fst).add (hind.continuous.comp continuous_snd))⟩
  have : ContinuousMul (LocalPieceRingBorel p β hβ hirr) :=
    ⟨hind.continuous_iff.mpr (by
      have h : (φ ∘ fun q : LocalPieceRingBorel p β hβ hirr × _ ↦ q.1 * q.2) =
          fun q ↦ φ q.1 * φ q.2 := funext fun _ ↦ map_mul φ _ _
      rw [h]
      exact (hind.continuous.comp continuous_fst).mul (hind.continuous.comp continuous_snd))⟩
  have : ContinuousNeg (LocalPieceRingBorel p β hβ hirr) :=
    ⟨hind.continuous_iff.mpr (by
      have h : (φ ∘ fun x : LocalPieceRingBorel p β hβ hirr ↦ -x) = fun x ↦ -φ x :=
        funext fun _ ↦ map_neg φ _
      rw [h]; exact hind.continuous.neg)⟩
  exact {}

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LocalPieceRingBorel p β hβ hirr) :=
  IsTopologicalRing.isTopologicalAddGroup
noncomputable instance instMeasurableSpace :
    MeasurableSpace (LocalPieceRingBorel p β hβ hirr) := borel (LocalPieceRingBorel p β hβ hirr)
instance instBorelSpace : BorelSpace (LocalPieceRingBorel p β hβ hirr) := ⟨rfl⟩
instance instFiniteResidueField :
    Finite (IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)) :=
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  finite_residueField_localPieceRing p hβ hirr
noncomputable instance instFintypeResidueField :
    Fintype (IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)) := Fintype.ofFinite _

end Instances

end LocalPieceRingBorel

/-- Continuity of the level-`k` projection `LocalPieceRingBorel p β hβ hirr → FinQuotient ...`. -/
theorem continuous_evalₐ_localPieceRingBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) (k : ℕ) :
    Continuous (fun x : LocalPieceRingBorel p β hβ hirr ↦
      LocalPieceRingBorel.toPiFinQuotient p β hβ hirr x k) :=
  (continuous_apply k).comp (LocalPieceRingBorel.isInducing_toPiFinQuotient p β hβ hirr).continuous

/-- Every power of the maximal ideal of `LocalPieceRingBorel p β hβ hirr` is open. -/
theorem isOpen_maximalIdeal_pow_localPieceRingBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) (k : ℕ) :
    IsOpen (((IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr) ^ k :
      Ideal (LocalPieceRingBorel p β hβ hirr)) : Set (LocalPieceRingBorel p β hβ hirr))) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  have hset : (((IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr) ^ k :
        Ideal (LocalPieceRingBorel p β hβ hirr)) : Set (LocalPieceRingBorel p β hβ hirr))) =
      (fun x : LocalPieceRingBorel p β hβ hirr ↦
        LocalPieceRingBorel.toPiFinQuotient p β hβ hirr x k) ⁻¹' {0} := by
    ext x
    change LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x ∈
      (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ k ↔
      LocalPieceRingBorel.toPiFinQuotient p β hβ hirr x k = 0
    rw [← ker_evalₐ_localPieceRing p hirr k, RingHom.mem_ker]; rfl
  rw [hset]
  exact (isOpen_discrete {0}).preimage (continuous_evalₐ_localPieceRingBorel p β hβ hirr k)

/-- The projective-limit topology on `LocalPieceRingBorel p β hβ hirr` is `𝔪`-adic. -/
theorem isAdic_maximalIdeal_localPieceRingBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    IsAdic (IsLocalRing.maximalIdeal (LocalPieceRingBorel p β hβ hirr)) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  rw [isAdic_iff]
  refine ⟨isOpen_maximalIdeal_pow_localPieceRingBorel p β hβ hirr, fun s hs ↦ ?_⟩
  rw [(LocalPieceRingBorel.isInducing_toPiFinQuotient p β hβ hirr).nhds_eq_comap,
    map_zero, nhds_pi, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨F, U, hU, hFU⟩ := Filter.mem_pi'.mp ht
  refine ⟨F.sup id, fun x hx ↦ hts (hFU fun k hk ↦ ?_)⟩
  change LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x ∈
    (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ (F.sup id) at hx
  rw [← ker_evalₐ_localPieceRing p hirr (F.sup id), RingHom.mem_ker] at hx
  change LocalPieceRing.evalₐ p β (F.sup id)
    (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) = 0 at hx
  have hle : k ≤ F.sup id := Finset.le_sup (f := id) (Finset.mem_coe.mp hk)
  have hk0 : LocalPieceRingBorel.toPiFinQuotient p β hβ hirr x k = 0 := by
    change LocalPieceRing.evalₐ p β k
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) = 0
    rw [← LocalPieceRing.factor_evalₐ p β hle _, hx, map_zero]
  rw [hk0]; exact mem_of_mem_nhds (hU k)

/-- Cardinality of the residue field of `LocalPieceRingBorel p β hβ hirr` (`Fintype.card`). -/
@[simp] theorem card_residueField_localPieceRingBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Fintype.card (IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)) =
      p ^ β.natDegree := by
  rw [← Nat.card_eq_fintype_card]
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  exact natCard_residueField_localPieceRing p hβ hirr

/-- Cardinality of the residue field of `LocalPieceRingBorel p β hβ hirr` (`Nat.card`). -/
theorem natCard_residueField_localPieceRingBorel (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Nat.card (IsLocalRing.ResidueField (LocalPieceRingBorel p β hβ hirr)) =
      p ^ β.natDegree :=
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  natCard_residueField_localPieceRing p hβ hirr

/-- The unique additive Haar probability measure on `LocalPieceRingBorel p β hβ hirr`. -/
@[expose] noncomputable def localPieceHaar (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Measure (LocalPieceRingBorel p β hβ hirr) :=
  Measure.addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (LocalPieceRingBorel p β hβ hirr))

theorem localPieceHaar_def (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    localPieceHaar p β hβ hirr =
      Measure.addHaarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (LocalPieceRingBorel p β hβ hirr)) := rfl

instance instIsAddHaarMeasureLocalPieceHaar (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (localPieceHaar p β hβ hirr).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure ⊤
instance instIsAddLeftInvariantLocalPieceHaar (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (localPieceHaar p β hβ hirr).IsAddLeftInvariant := inferInstance
instance instIsProbabilityMeasureLocalPieceHaar (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    IsProbabilityMeasure (localPieceHaar p β hβ hirr) :=
  ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩

/-- Shorthand `LocalPieceRingBorel` at an index `idx : PrimeIrredIdx`. -/
abbrev LocalPieceRingBorelAt (idx : PrimeIrredIdx) : Type :=
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  LocalPieceRingBorel idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
    (irreducible_map_liftMonicPoly idx.2)

/-! ### Profinite `ℤ[X]` decomposition and product Haar law -/

/-- Chinese remainder `ℤ[X]`-algebra isomorphism from `ProfiniteRingCompletion (Polynomial ℤ)` to
`∀ idx : PrimeIrredIdx, LocalPieceRing idx.1.1 (liftMonicPoly idx.2.1)`. -/
noncomputable def profinitePolyAlgEquiv :
    ProfiniteRingCompletion (Polynomial ℤ) ≃ₐ[Polynomial ℤ]
      ∀ idx : PrimeIrredIdx, LocalPieceRing idx.1.1 (liftMonicPoly idx.2.1) :=
  profiniteEquivPiAdic maxIdealZXAt isMaximal_maxIdealZXAt maxIdealZXAt_injective
    finite_quot_maxIdealZXAt_pow exists_primeIrredIdx_of_isMaximal

@[simp] theorem profinitePolyAlgEquiv_apply (r : ProfiniteRingCompletion (Polynomial ℤ))
    (idx : PrimeIrredIdx) :
    profinitePolyAlgEquiv r idx =
      profiniteToAdicPiece (maxIdealZXAt idx) (finite_quot_maxIdealZXAt_pow idx) r :=
  profiniteEquivPiAdic_apply maxIdealZXAt isMaximal_maxIdealZXAt maxIdealZXAt_injective
    finite_quot_maxIdealZXAt_pow exists_primeIrredIdx_of_isMaximal r idx

/-- Borel-wrapped `ℤ[X]`-algebra isomorphism from `ProfiniteRingCompletion (Polynomial ℤ)` to
`∀ idx : PrimeIrredIdx, LocalPieceRingBorelAt idx`. -/
noncomputable def profinitePolyBorelAlgEquiv :
    ProfiniteRingCompletion (Polynomial ℤ) ≃ₐ[Polynomial ℤ]
      ∀ idx : PrimeIrredIdx, LocalPieceRingBorelAt idx := profinitePolyAlgEquiv

/-- Underlying `LocalPieceRing` coordinate of `profinitePolyBorelAlgEquiv`. -/
@[simp] theorem profinitePolyBorelAlgEquiv_apply (r : ProfiniteRingCompletion (Polynomial ℤ))
    (idx : PrimeIrredIdx) :
    (profinitePolyBorelAlgEquiv r idx :
      LocalPieceRing idx.1.1 (liftMonicPoly idx.2.1)) = profinitePolyAlgEquiv r idx := by
  rfl

/-- Continuity of `profinitePolyBorelAlgEquiv`. -/
theorem continuous_profinitePolyBorelAlgEquiv : Continuous profinitePolyBorelAlgEquiv := by
  refine continuous_pi fun idx ↦ ?_
  let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
  rw [(LocalPieceRingBorel.isInducing_toPiFinQuotient idx.1.1 (liftMonicPoly idx.2.1)
    (monic_liftMonicPoly idx.2.1) (irreducible_map_liftMonicPoly idx.2)).continuous_iff]
  refine continuous_pi fun k ↦ ?_
  have heq : (fun r : ProfiniteRingCompletion (Polynomial ℤ) ↦
      (LocalPieceRingBorel.toPiFinQuotient idx.1.1 (liftMonicPoly idx.2.1)
        (monic_liftMonicPoly idx.2.1) (irreducible_map_liftMonicPoly idx.2) ∘
        fun a ↦ profinitePolyBorelAlgEquiv a idx) r k) =
      profiniteProjFin ⟨(maxIdealZXAt idx) ^ k, finite_quot_maxIdealZXAt_pow idx k⟩ := by
    ext r
    change AdicCompletion.evalₐ (maxIdealZXAt idx) k (profinitePolyAlgEquiv r idx) =
      profiniteProj ⟨(maxIdealZXAt idx) ^ k, finite_quot_maxIdealZXAt_pow idx k⟩ r
    rw [profinitePolyAlgEquiv_apply, evalₐ_profiniteToAdicPiece]
  rw [heq]; exact continuous_profiniteProjFin _

/-- Homeomorphism upgrade of `profinitePolyBorelAlgEquiv`. -/
noncomputable def profinitePolyBorelHomeomorph :
    ProfiniteRingCompletion (Polynomial ℤ) ≃ₜ
      ∀ idx : PrimeIrredIdx, LocalPieceRingBorelAt idx :=
  continuous_profinitePolyBorelAlgEquiv.homeoOfEquivCompactToT2
    (f := profinitePolyBorelAlgEquiv.toEquiv)

@[simp] theorem coe_profinitePolyBorelHomeomorph :
    (profinitePolyBorelHomeomorph :
      ProfiniteRingCompletion (Polynomial ℤ) → ∀ idx : PrimeIrredIdx, LocalPieceRingBorelAt idx) =
      profinitePolyBorelAlgEquiv := by
  rw [← Homeomorph.coe_toEquiv, profinitePolyBorelHomeomorph]; rfl

/-- Product Haar law on `ProfiniteRingCompletion (Polynomial ℤ)` (`eq: ProfiniteZpbeta`). -/
theorem map_profiniteHaar_poly_eq_infinitePi :
    (profiniteHaar (Polynomial ℤ)).map profinitePolyBorelAlgEquiv =
      Measure.infinitePi (fun idx : PrimeIrredIdx ↦
        let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
        localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
          (irreducible_map_liftMonicPoly idx.2)) := by
  let _ : ∀ idx : PrimeIrredIdx, Fact idx.1.1.Prime := fun idx ↦ ⟨idx.1.2⟩
  exact map_addHaar_eq_infinitePi _ profinitePolyBorelAlgEquiv.toAddMonoidHom
    continuous_profinitePolyBorelAlgEquiv profinitePolyBorelAlgEquiv.surjective

/-- Homeomorphism form of `map_profiniteHaar_poly_eq_infinitePi`. -/
theorem map_profiniteHaar_poly_homeomorph_eq_infinitePi :
    (profiniteHaar (Polynomial ℤ)).map profinitePolyBorelHomeomorph =
      Measure.infinitePi (fun idx : PrimeIrredIdx ↦
        let _ : Fact idx.1.1.Prime := ⟨idx.1.2⟩
        localPieceHaar idx.1.1 (liftMonicPoly idx.2.1) (monic_liftMonicPoly idx.2.1)
          (irreducible_map_liftMonicPoly idx.2)) := by
  rw [coe_profinitePolyBorelHomeomorph]; exact map_profiniteHaar_poly_eq_infinitePi

/-! ### `β`-adic coefficient series homeomorphism and i.i.d. `p`-adic Haar law -/

/-- Single `i`-th term `(∑_{j < deg β} C_{i, j} X^j) β^i` in `LocalPieceRingBorel p β hβ hirr`. -/
@[expose] noncomputable def localPieceSeriesTerm (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) (i : ℕ) :
    LocalPieceRingBorel p β hβ hirr :=
  (∑ j : Fin β.natDegree,
    algebraMap ℤ_[p] (LocalPieceRingBorel p β hβ hirr)
      (PadicIntBorel.equivPadicInt p (C i j)) *
      (algebraMap (Polynomial ℤ) (LocalPieceRingBorel p β hβ hirr) Polynomial.X) ^ (j : ℕ)) *
    (algebraMap (Polynomial ℤ) (LocalPieceRingBorel p β hβ hirr) β) ^ i

private theorem evalₐ_localPieceSeriesTerm (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) (k i : ℕ) :
    LocalPieceRing.evalₐ p β k
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
        (localPieceSeriesTerm p β hβ hirr C i)) =
      (∑ j : Fin β.natDegree,
        LocalPieceRing.evalₐ p β k
          (algebraMap ℤ_[p] (LocalPieceRing p β) (PadicIntBorel.equivPadicInt p (C i j))) *
          Ideal.Quotient.mk ((maxIdealZX p β) ^ k) (Polynomial.X ^ (j : ℕ))) *
        Ideal.Quotient.mk ((maxIdealZX p β) ^ k) (β ^ i) := by
  let termL : LocalPieceRing p β :=
    (∑ j : Fin β.natDegree,
      algebraMap ℤ_[p] (LocalPieceRing p β) (PadicIntBorel.equivPadicInt p (C i j)) *
        (algebraMap (Polynomial ℤ) (LocalPieceRing p β) Polynomial.X) ^ (j : ℕ)) *
      (algebraMap (Polynomial ℤ) (LocalPieceRing p β) β) ^ i
  change LocalPieceRing.evalₐ p β k termL = _
  dsimp only [termL]
  rw [map_mul, map_pow, LocalPieceRing.evalₐ_algebraMap, ← map_pow, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, LocalPieceRing.evalₐ_algebraMap, ← map_pow]

private theorem evalₐ_localPieceSeriesTerm_eq_zero_of_le (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) {k i : ℕ} (hki : k ≤ i) :
    LocalPieceRing.evalₐ p β k
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
        (localPieceSeriesTerm p β hβ hirr C i)) = 0 := by
  rw [evalₐ_localPieceSeriesTerm, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_pow_right hki (Ideal.pow_mem_pow (poly_mem_maxIdealZX p β) i)), mul_zero]

private noncomputable def localPieceSeriesPolyTerm (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) (l i : ℕ) : Polynomial ℤ :=
  (∑ j : Fin β.natDegree,
    Polynomial.C ((PadicInt.toZModPow l (PadicIntBorel.equivPadicInt p (C i j))).val : ℤ) *
      Polynomial.X ^ (j : ℕ)) * β ^ i

private noncomputable def localPieceSeriesCauchySeq (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) :
    AdicCompletion.AdicCauchySequence (maxIdealZX p β) (Polynomial ℤ) :=
  ⟨fun k ↦ ∑ i ∈ Finset.range k, localPieceSeriesPolyTerm p β C k i, by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      change (∑ i ∈ Finset.range m, localPieceSeriesPolyTerm p β C m i) -
        (∑ i ∈ Finset.range n, localPieceSeriesPolyTerm p β C n i) ∈ (maxIdealZX p β) ^ m
      rw [← Finset.sum_range_add_sum_Ico (localPieceSeriesPolyTerm p β C n) hmn,
        sub_add_eq_sub_sub]
      refine sub_mem ?_ ?_
      · rw [← Finset.sum_sub_distrib]; refine Ideal.sum_mem _ fun i _ ↦ ?_
        dsimp only [localPieceSeriesPolyTerm]; rw [← sub_mul, ← Finset.sum_sub_distrib]
        refine Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun j _ ↦ ?_)
        rw [← sub_mul, ← map_sub]; refine Ideal.mul_mem_right _ _ ?_
        let z : ℤ_[p] := PadicIntBorel.equivPadicInt p (C i j)
        have hcast := PadicInt.cast_toZModPow m n hmn z
        let d : ℤ := ((PadicInt.toZModPow m z).val : ℤ) - ((PadicInt.toZModPow n z).val : ℤ)
        have hdiff : (d : ZMod (p ^ m)) = 0 := by
          simp only [d, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
            ← hcast, ZMod.cast_eq_val, sub_self]
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ m)).mp hdiff
        change Polynomial.C d ∈ (maxIdealZX p β) ^ m
        rw [hq, map_mul, Polynomial.C_eq_natCast, Nat.cast_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (natCast_mem_maxIdealZX p β) m)
      · exact Ideal.sum_mem _ fun i hi ↦ Ideal.mul_mem_left _ _
          (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1
            (Ideal.pow_mem_pow (poly_mem_maxIdealZX p β) i))⟩

private noncomputable def localPieceSeriesLimit (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) : LocalPieceRingBorel p β hβ hirr :=
  AdicCompletion.mk (maxIdealZX p β) (Polynomial ℤ) (localPieceSeriesCauchySeq p β C)

private theorem evalₐ_localPieceSeriesLimit (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) (k : ℕ) :
    LocalPieceRing.evalₐ p β k
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
        (localPieceSeriesLimit p β hβ hirr C)) =
      ∑ i ∈ Finset.range k,
        LocalPieceRing.evalₐ p β k
          (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
            (localPieceSeriesTerm p β hβ hirr C i)) := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  change AdicCompletion.evalₐ (maxIdealZX p β) k
    (AdicCompletion.mk (maxIdealZX p β) (Polynomial ℤ) (localPieceSeriesCauchySeq p β C)) = _
  rw [AdicCompletion.evalₐ_mk]
  change Ideal.Quotient.mk ((maxIdealZX p β) ^ k)
    (∑ i ∈ Finset.range k, localPieceSeriesPolyTerm p β C k i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalₐ_localPieceSeriesTerm]; dsimp only [localPieceSeriesPolyTerm]
  rw [map_mul, map_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let z : ℤ_[p] := PadicIntBorel.equivPadicInt p (C i j)
  have hval : ((((PadicInt.toZModPow k z).val : ℕ) : ℤ) : ZMod (p ^ k)) =
      PadicInt.toZModPow k z := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [map_mul, LocalPieceRing.evalₐ_algebraMap_padicInt_of_eq p β k z hval,
    Polynomial.C_eq_natCast, map_natCast, Int.cast_natCast]

private theorem hasSum_localPieceSeriesLimit (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) :
    HasSum (localPieceSeriesTerm p β hβ hirr C) (localPieceSeriesLimit p β hβ hirr C) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  have hadic := isAdic_maximalIdeal_localPieceRingBorel p β hβ hirr
  rw [HasSum, (hadic.hasBasis_nhds (localPieceSeriesLimit p β hβ hirr C)).tendsto_right_iff]
  intro k _; refine Filter.eventually_atTop.mpr ⟨Finset.range k, fun F hF ↦ ?_⟩
  refine ⟨(∑ i ∈ F, localPieceSeriesTerm p β hβ hirr C i) -
    localPieceSeriesLimit p β hβ hirr C, ?_, by dsimp only; rw [add_sub_cancel]⟩
  change LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
      ((∑ i ∈ F, localPieceSeriesTerm p β hβ hirr C i) - localPieceSeriesLimit p β hβ hirr C) ∈
    (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ k
  rw [← ker_evalₐ_localPieceRing p hirr k, RingHom.mem_ker]
  change LocalPieceRing.evalₐ p β k (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
    ((∑ i ∈ F, localPieceSeriesTerm p β hβ hirr C i) - localPieceSeriesLimit p β hβ hirr C)) = 0
  rw [map_sub, map_sub, map_sum, map_sum, evalₐ_localPieceSeriesLimit, ← Finset.sum_sdiff hF]
  have hsdiff : (∑ i ∈ F \ Finset.range k, LocalPieceRing.evalₐ p β k
      (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
        (localPieceSeriesTerm p β hβ hirr C i))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      evalₐ_localPieceSeriesTerm_eq_zero_of_le p β hβ hirr C
        (not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr hlt))
  rw [hsdiff, zero_add, sub_self]

/-- Summability of the `β`-adic series in `LocalPieceRingBorel p β hβ hirr`. -/
theorem summable_localPieceSeriesTerm (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) :
    Summable (localPieceSeriesTerm p β hβ hirr C) :=
  (hasSum_localPieceSeriesLimit p β hβ hirr C).summable

private noncomputable def localPieceSeriesAddHom (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (ℕ → Fin β.natDegree → PadicIntBorel p) →+ LocalPieceRingBorel p β hβ hirr where
  toFun C := ∑' i : ℕ, localPieceSeriesTerm p β hβ hirr C i
  map_zero' := by
    have h0 : ∀ i : ℕ, localPieceSeriesTerm p β hβ hirr 0 i = 0 := fun i ↦ by
      unfold localPieceSeriesTerm
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
    simp_rw [h0, tsum_zero]
  map_add' C₁ C₂ := by
    have hadd : ∀ i : ℕ, localPieceSeriesTerm p β hβ hirr (C₁ + C₂) i =
        localPieceSeriesTerm p β hβ hirr C₁ i + localPieceSeriesTerm p β hβ hirr C₂ i := fun i ↦ by
      unfold localPieceSeriesTerm
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    simp_rw [hadd]
    exact (((hasSum_localPieceSeriesLimit p β hβ hirr C₁).add
      (hasSum_localPieceSeriesLimit p β hβ hirr C₂)).tsum_eq).trans
      (by rw [(hasSum_localPieceSeriesLimit p β hβ hirr C₁).tsum_eq,
        (hasSum_localPieceSeriesLimit p β hβ hirr C₂).tsum_eq])

private theorem localPieceSeriesAddHom_eq_limit (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) :
    localPieceSeriesAddHom p β hβ hirr C = localPieceSeriesLimit p β hβ hirr C :=
  (hasSum_localPieceSeriesLimit p β hβ hirr C).tsum_eq

private theorem continuous_localPieceSeriesAddHom (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Continuous (localPieceSeriesAddHom p β hβ hirr) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  have hadic := isAdic_maximalIdeal_localPieceRingBorel p β hβ hirr
  refine continuous_of_continuousAt_zero (localPieceSeriesAddHom p β hβ hirr) ?_
  rw [ContinuousAt, map_zero, (hadic.hasBasis_nhds_zero).tendsto_right_iff]; intro k _
  let U : Set (ℕ → Fin β.natDegree → PadicIntBorel p) :=
    Set.pi (Finset.range k : Set ℕ) fun _ ↦
      Set.pi (Set.univ : Set (Fin β.natDegree)) fun _ ↦
        (PadicIntBorel.homeomorphPadicInt p) ⁻¹'
          ((PadicInt.toZModPow (p := p) k : ℤ_[p] → ZMod (p ^ k)) ⁻¹' {0})
  have hU_open : IsOpen U :=
    isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦
      isOpen_set_pi Set.finite_univ fun _ _ ↦
        (isOpen_toZModPow_preimage p k {0}).preimage (PadicIntBorel.homeomorphPadicInt p).continuous
  have h0U : (0 : ℕ → Fin β.natDegree → PadicIntBorel p) ∈ U := fun _ _ _ _ ↦
    map_zero (PadicInt.toZModPow k)
  refine Filter.eventually_of_mem (hU_open.mem_nhds h0U) fun C hC ↦ ?_
  change LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
      (localPieceSeriesAddHom p β hβ hirr C) ∈
    (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ k
  rw [← ker_evalₐ_localPieceRing p hirr k, RingHom.mem_ker]
  change LocalPieceRing.evalₐ p β k
    (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
      (localPieceSeriesAddHom p β hβ hirr C)) = 0
  rw [localPieceSeriesAddHom_eq_limit, evalₐ_localPieceSeriesLimit]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [evalₐ_localPieceSeriesTerm]
  have hsum0 : (∑ j : Fin β.natDegree,
      LocalPieceRing.evalₐ p β k
        (algebraMap ℤ_[p] (LocalPieceRing p β) (PadicIntBorel.equivPadicInt p (C i j))) *
        Ideal.Quotient.mk ((maxIdealZX p β) ^ k) (Polynomial.X ^ (j : ℕ))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hz0 : ((0 : ℤ) : ZMod (p ^ k)) =
          PadicInt.toZModPow k (PadicIntBorel.equivPadicInt p (C i j)) := by
        rw [Int.cast_zero]; exact (hC i hi j (Set.mem_univ j)).symm
      rw [LocalPieceRing.evalₐ_algebraMap_padicInt_of_eq p β k _ hz0, Int.cast_zero, zero_mul]
  rw [hsum0, zero_mul]

private theorem finDegPoly_base_pow_dvd_eq_zero {A : Type*} [CommRing A] {γ : Polynomial A}
    (hγ : γ.Monic) :
    ∀ {M : ℕ} (a : Fin M → Fin γ.natDegree → A),
      γ ^ M ∣ (∑ i : Fin M, finDegPoly (a i) * γ ^ (i : ℕ)) → a = 0
  | 0, a, _ => funext fun i ↦ Fin.elim0 i
  | M + 1, a, hdvd => by
      rw [Fin.sum_univ_succ] at hdvd; simp only [Fin.val_zero, pow_zero, mul_one] at hdvd
      have hfactor : (∑ i : Fin M, finDegPoly (a i.succ) * γ ^ (i.succ : ℕ)) =
          γ * ∑ i : Fin M, finDegPoly (a i.succ) * γ ^ (i : ℕ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ']; ring
      rw [hfactor] at hdvd
      have hdvd0 : γ ∣ finDegPoly (a 0) :=
        (dvd_add_left (dvd_mul_right γ _)).mp
          ((dvd_pow_self γ (Nat.succ_ne_zero M)).trans hdvd)
      have ha0_poly : finDegPoly (a 0) = 0 := by
        rw [← finDegPoly_modByMonic hγ (a 0)]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hγ).mpr hdvd0
      have ha0 : a 0 = 0 := by
        ext j; simpa [coeff_finDegPoly, j.isLt] using congr_arg (fun f ↦ f.coeff j.1) ha0_poly
      rw [ha0_poly, zero_add, pow_succ'] at hdvd
      obtain ⟨q, hq⟩ := hdvd; rw [mul_assoc] at hq
      have htail : γ ^ M ∣ ∑ i : Fin M, finDegPoly (a i.succ) * γ ^ (i : ℕ) :=
        ⟨q, (Polynomial.Monic.isRegular hγ).left hq⟩
      have hasucc : (fun i : Fin M ↦ a i.succ) = 0 := finDegPoly_base_pow_dvd_eq_zero hγ _ htail
      ext i j; exact Fin.cases (congr_fun ha0 j) (fun i' ↦ congr_fun (congr_fun hasucc i') j) i

private noncomputable def finBaseSeriesAddEquivQuotPow {A : Type*} [CommRing A] [Fintype A]
    {γ : Polynomial A} (hγ : γ.Monic) (M : ℕ) :
    (Fin M → Fin γ.natDegree → A) ≃+ (Polynomial A ⧸ Ideal.span {γ ^ M}) := by
  let φ : (Fin M → Fin γ.natDegree → A) →+ (Polynomial A ⧸ Ideal.span {γ ^ M}) :=
    { toFun := fun a ↦
        Ideal.Quotient.mk (Ideal.span {γ ^ M}) (∑ i : Fin M, finDegPoly (a i) * γ ^ (i : ℕ))
      map_zero' := by simp [finDegPoly_def]
      map_add' := fun a b ↦ by
        rw [← map_add]; congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_mul]; congr 1; ext k; simp [coeff_finDegPoly]; split_ifs <;> simp }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    change Ideal.Quotient.mk (Ideal.span {γ ^ M}) _ = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
    exact finDegPoly_base_pow_dvd_eq_zero hγ a ha
  let _ : Fintype (Polynomial A ⧸ Ideal.span {γ ^ M}) :=
    Fintype.ofEquiv _ (polyQuotMonicLinearEquiv (hγ.pow M)).symm.toEquiv
  have hcard : Fintype.card (Fin M → Fin γ.natDegree → A) =
      Fintype.card (Polynomial A ⧸ Ideal.span {γ ^ M}) := by
    rw [Fintype.card_congr (polyQuotMonicLinearEquiv (hγ.pow M)).toEquiv]
    by_cases hsub : Subsingleton A
    · have : Unique (Fin M → Fin γ.natDegree → A) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
      have : Unique (Fin (γ ^ M).natDegree → A) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
      rw [Fintype.card_unique, Fintype.card_unique]
    · rw [not_subsingleton_iff_nontrivial] at hsub
      simp only [Fintype.card_fun, Fintype.card_fin, Polynomial.Monic.natDegree_pow hγ,
        ← pow_mul, mul_comm M]
  exact AddEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

private theorem bijective_localPieceSeriesAddHom (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    Function.Bijective (localPieceSeriesAddHom p β hβ hirr) := by
  let _ : IsLocalRing (LocalPieceRing p β) := isLocalRing_localPieceRing p hirr
  let K : ℕ → Ideal (Polynomial ℤ) := fun k ↦ Ideal.span {((p ^ k : ℕ) : Polynomial ℤ), β ^ k}
  have hI2k_le : ∀ k : ℕ, (maxIdealZX p β) ^ (k + k) ≤ K k := fun k ↦ by
    change (Ideal.span {(p : Polynomial ℤ), β}) ^ (k + k) ≤
      Ideal.span {((p ^ k : ℕ) : Polynomial ℤ), β ^ k}
    rw [Nat.cast_pow]; exact span_pair_pow_add_le (p : Polynomial ℤ) β k k
  have hKk_le : ∀ k : ℕ, K k ≤ (maxIdealZX p β) ^ k := fun k ↦ by
    rw [Ideal.span_le]; intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [Nat.cast_pow]; exact Ideal.pow_mem_pow (natCast_mem_maxIdealZX p β) k
    · rw [Set.mem_singleton_iff.mp hx]; exact Ideal.pow_mem_pow (poly_mem_maxIdealZX p β) k
  let πK (k : ℕ) : LocalPieceRing p β →+* Polynomial ℤ ⧸ K k :=
    (Ideal.Quotient.factor (hI2k_le k)).comp (LocalPieceRing.evalₐ p β (k + k)).toRingHom
  have hfactor_πK : ∀ (k : ℕ) (x : LocalPieceRing p β),
      Ideal.Quotient.factor (hKk_le k) (πK k x) = LocalPieceRing.evalₐ p β k x := fun k x ↦ by
    rw [← LocalPieceRing.factor_evalₐ p β (Nat.le_add_left k k) x]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (LocalPieceRing.evalₐ p β (k + k) x)
    change Ideal.Quotient.factor (hKk_le k)
      (Ideal.Quotient.factor (hI2k_le k) (LocalPieceRing.evalₐ p β (k + k) x)) = _
    rw [← hf]; rfl
  have hπK_series : ∀ (k : ℕ) (hk : 1 ≤ k) (C : ℕ → Fin β.natDegree → PadicIntBorel p),
      let _ : Fact (1 < p ^ k) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
      have hdeg : (β.map (Int.castRingHom (ZMod (p ^ k)))).natDegree = β.natDegree :=
        Polynomial.Monic.natDegree_map hβ _
      Ideal.quotEquivOfEq
        (by simp : Ideal.span {(β ^ k).map (Int.castRingHom (ZMod (p ^ k)))} =
          Ideal.span {(β.map (Int.castRingHom (ZMod (p ^ k)))) ^ k})
        (quotSpanNatPolyEquiv (p ^ k) (β ^ k)
          (πK k (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
            (localPieceSeriesAddHom p β hβ hirr C)))) =
        finBaseSeriesAddEquivQuotPow (hβ.map (Int.castRingHom (ZMod (p ^ k)))) k
          (fun i : Fin k ↦ fun j ↦
            PadicInt.toZModPow k
              (PadicIntBorel.equivPadicInt p (C i.1 (Fin.cast hdeg j)))) := by
    intro k hk C
    let _ : Fact (1 < p ^ k) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
    have hdeg : (β.map (Int.castRingHom (ZMod (p ^ k)))).natDegree = β.natDegree :=
      Polynomial.Monic.natDegree_map hβ _
    let eEq := Ideal.quotEquivOfEq
      (by simp : Ideal.span {(β ^ k).map (Int.castRingHom (ZMod (p ^ k)))} =
        Ideal.span {(β.map (Int.castRingHom (ZMod (p ^ k)))) ^ k})
    rw [localPieceSeriesAddHom_eq_limit]
    change eEq (quotSpanNatPolyEquiv (p ^ k) (β ^ k) (Ideal.Quotient.factor (hI2k_le k)
      (LocalPieceRing.evalₐ p β (k + k) (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
        (localPieceSeriesLimit p β hβ hirr C))))) = _
    rw [evalₐ_localPieceSeriesLimit, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left k k),
      map_add, map_sum, map_sum]
    have htail0 : (∑ i ∈ Finset.Ico k (k + k), Ideal.Quotient.factor (hI2k_le k)
        (LocalPieceRing.evalₐ p β (k + k) (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
          (localPieceSeriesTerm p β hβ hirr C i)))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [evalₐ_localPieceSeriesTerm, map_mul, Ideal.Quotient.factor_mk]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hi).1
        have hβi : Ideal.Quotient.mk (K k) (β ^ (k + m)) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, pow_add]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        rw [hβi, mul_zero]
    rw [htail0, add_zero, map_sum, map_sum, ← Fin.sum_univ_eq_sum_range _ k]
    change (∑ i : Fin k, _) = Ideal.Quotient.mk _ (∑ i : Fin k, _)
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalₐ_localPieceSeriesTerm, map_mul, map_mul, map_mul, Ideal.Quotient.factor_mk]
    have hβ_mk : eEq (quotSpanNatPolyEquiv (p ^ k) (β ^ k)
        (Ideal.Quotient.mk (K k) (β ^ (i : ℕ)))) =
        Ideal.Quotient.mk _ ((β.map (Int.castRingHom (ZMod (p ^ k)))) ^ (i : ℕ)) := by
      rw [quotSpanNatPolyEquiv_mk, Ideal.quotEquivOfEq_mk, Polynomial.map_pow]
    rw [hβ_mk, map_mul]; congr 1
    rw [map_sum, map_sum, map_sum, finDegPoly_def, map_sum]
    refine (Fin.sum_congr' _ hdeg).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    let z : ℤ_[p] := PadicIntBorel.equivPadicInt p (C i.1 (Fin.cast hdeg j))
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (PadicInt.toZModPow (k + k) z)
    have hcast := PadicInt.cast_toZModPow k (k + k) (Nat.le_add_left k k) z
    rw [← ha, ZMod.cast_intCast (pow_dvd_pow p (Nat.le_add_left k k))] at hcast
    rw [LocalPieceRing.evalₐ_algebraMap_padicInt_of_eq p β (k + k) z ha, map_mul,
      Ideal.Quotient.factor_mk, map_mul, map_mul]
    have hX_mk : eEq (quotSpanNatPolyEquiv (p ^ k) (β ^ k)
        (Ideal.Quotient.mk (K k) (Polynomial.X ^ (Fin.cast hdeg j : ℕ)))) =
        Ideal.Quotient.mk _ (Polynomial.X ^ (j : ℕ)) := by
      rw [quotSpanNatPolyEquiv_mk, Ideal.quotEquivOfEq_mk]; simp
    rw [hX_mk, map_mul]; congr 1
    have hC_mk : eEq (quotSpanNatPolyEquiv (p ^ k) (β ^ k) ((Ideal.Quotient.factor (hI2k_le k)) ↑a))
        = Ideal.Quotient.mk _ (Polynomial.C (a : ZMod (p ^ k))) := by
      rw [map_intCast, map_intCast, map_intCast, Polynomial.C_eq_intCast, map_intCast]
    rw [hC_mk, hcast]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro C hC; ext i j
    apply (PadicIntBorel.equivPadicInt p).injective
    change PadicIntBorel.equivPadicInt p (C i j) = 0
    refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
    let k := max (i + 1) (max n 1)
    have hk1 : 1 ≤ k := le_trans (le_max_right n 1) (le_max_right _ _)
    have hik : i < k := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    have hnk : n ≤ k := le_trans (le_max_left n 1) (le_max_right _ _)
    let _ : Fact (1 < p ^ k) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
    have hdeg : (β.map (Int.castRingHom (ZMod (p ^ k)))).natDegree = β.natDegree :=
      Polynomial.Monic.natDegree_map hβ _
    have hspec := hπK_series k hk1 C
    rw [hC, map_zero, map_zero, map_zero, map_zero] at hspec
    have ha0 : (fun i' : Fin k ↦ fun j' ↦
        PadicInt.toZModPow k (PadicIntBorel.equivPadicInt p (C i'.1 (Fin.cast hdeg j')))) = 0 :=
      (finBaseSeriesAddEquivQuotPow (hβ.map (Int.castRingHom (ZMod (p ^ k)))) k).injective
        (hspec.symm.trans (map_zero _).symm)
    have hk0 : PadicInt.toZModPow k (PadicIntBorel.equivPadicInt p (C i j)) = 0 := by
      have := congr_fun (congr_fun ha0 ⟨i, hik⟩) (Fin.cast hdeg.symm j)
      have hcast_id : Fin.cast hdeg (Fin.cast hdeg.symm j) = j := by ext; rfl
      simpa [hcast_id] using this
    rw [map_zero, ← PadicInt.cast_toZModPow n k hnk (PadicIntBorel.equivPadicInt p (C i j)), hk0,
      ZMod.cast_zero]
  · have hclosed : IsClosed (Set.range (localPieceSeriesAddHom p β hβ hirr)) :=
      (isCompact_range (continuous_localPieceSeriesAddHom p β hβ hirr)).isClosed
    have hdense : DenseRange (localPieceSeriesAddHom p β hβ hirr) := by
      have hadic := isAdic_maximalIdeal_localPieceRingBorel p β hβ hirr
      intro x; rw [mem_closure_iff_nhds_basis (hadic.hasBasis_nhds x)]; intro k _
      let k' := max k 1
      have hk'1 : 1 ≤ k' := le_max_right k 1
      have hkk' : k ≤ k' := le_max_left k 1
      let _ : Fact (1 < p ^ k') := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)⟩
      have hdeg : (β.map (Int.castRingHom (ZMod (p ^ k')))).natDegree = β.natDegree :=
        Polynomial.Monic.natDegree_map hβ _
      let target := Ideal.quotEquivOfEq
        (by simp : Ideal.span {(β ^ k').map (Int.castRingHom (ZMod (p ^ k')))} =
          Ideal.span {(β.map (Int.castRingHom (ZMod (p ^ k')))) ^ k'})
        (quotSpanNatPolyEquiv (p ^ k') (β ^ k')
          (πK k' (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x)))
      let a := (finBaseSeriesAddEquivQuotPow (hβ.map (Int.castRingHom (ZMod (p ^ k')))) k').symm
        target
      let C : ℕ → Fin β.natDegree → PadicIntBorel p := fun i j ↦
        if hi : i < k' then ((a ⟨i, hi⟩ (Fin.cast hdeg.symm j)).val : PadicIntBorel p) else 0
      have hπ_eq : πK k' (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
            (localPieceSeriesAddHom p β hβ hirr C)) =
          πK k' (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) := by
        apply (quotSpanNatPolyEquiv (p ^ k') (β ^ k')).injective
        apply (Ideal.quotEquivOfEq
          (by simp : Ideal.span {(β ^ k').map (Int.castRingHom (ZMod (p ^ k')))} =
            Ideal.span {(β.map (Int.castRingHom (ZMod (p ^ k')))) ^ k'})).injective
        rw [hπK_series k' hk'1 C]
        have ha_eq : (fun i : Fin k' ↦ fun j ↦ PadicInt.toZModPow k'
            (PadicIntBorel.equivPadicInt p (C i.1 (Fin.cast hdeg j)))) = a := by
          ext i j
          have hcast_id : Fin.cast hdeg.symm (Fin.cast hdeg j) = j := by ext; rfl
          simp only [C, i.isLt, ↓reduceDIte, hcast_id, map_natCast, ZMod.natCast_zmod_val]
        rw [ha_eq]; exact (finBaseSeriesAddEquivQuotPow _ k').apply_symm_apply target
      have heval_eq : LocalPieceRing.evalₐ p β k
          (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
            (localPieceSeriesAddHom p β hβ hirr C)) =
          LocalPieceRing.evalₐ p β k (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x) := by
        rw [← LocalPieceRing.factor_evalₐ p β hkk' _,
          ← LocalPieceRing.factor_evalₐ p β hkk'
            (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr x),
          ← hfactor_πK k', ← hfactor_πK k', hπ_eq]
      refine ⟨localPieceSeriesAddHom p β hβ hirr C, Set.mem_range_self _,
        ⟨localPieceSeriesAddHom p β hβ hirr C - x, ?_, by dsimp only; rw [add_sub_cancel]⟩⟩
      change LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
          (localPieceSeriesAddHom p β hβ hirr C - x) ∈
        (IsLocalRing.maximalIdeal (LocalPieceRing p β)) ^ k
      rw [← ker_evalₐ_localPieceRing p hirr k, RingHom.mem_ker]
      change LocalPieceRing.evalₐ p β k
        (LocalPieceRingBorel.equivLocalPieceRing p β hβ hirr
          (localPieceSeriesAddHom p β hβ hirr C - x)) = 0
      rw [map_sub, map_sub, heval_eq, sub_self]
    rw [← Set.range_eq_univ]; exact hclosed.closure_eq.symm.trans hdense.closure_eq

/-- Homeomorphism `(ℕ → Fin β.natDegree → PadicIntBorel p) ≃ₜ LocalPieceRingBorel p β hβ hirr`
realizing the `β`-adic coefficient series representation of `R_{p, β}`. -/
noncomputable def localPieceSeriesEquiv (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (ℕ → Fin β.natDegree → PadicIntBorel p) ≃ₜ LocalPieceRingBorel p β hβ hirr :=
  (continuous_localPieceSeriesAddHom p β hβ hirr).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (localPieceSeriesAddHom p β hβ hirr)
      (bijective_localPieceSeriesAddHom p β hβ hirr))

/-- Explicit `tsum` formula for `localPieceSeriesEquiv`. -/
theorem localPieceSeriesEquiv_apply (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) :
    localPieceSeriesEquiv p β hβ hirr C =
      ∑' i : ℕ,
        (∑ j : Fin β.natDegree,
          algebraMap ℤ_[p] (LocalPieceRingBorel p β hβ hirr)
            (PadicIntBorel.equivPadicInt p (C i j)) *
            (algebraMap (Polynomial ℤ) (LocalPieceRingBorel p β hβ hirr) Polynomial.X) ^ (j : ℕ)) *
          (algebraMap (Polynomial ℤ) (LocalPieceRingBorel p β hβ hirr) β) ^ i := by
  have h : (localPieceSeriesEquiv p β hβ hirr :
      (ℕ → Fin β.natDegree → PadicIntBorel p) → LocalPieceRingBorel p β hβ hirr) =
      localPieceSeriesAddHom p β hβ hirr := by
    rw [← Homeomorph.coe_toEquiv, localPieceSeriesEquiv]; rfl
  rw [congr_fun h C]; rfl

/-- `HasSum` for `localPieceSeriesTerm` converging to `localPieceSeriesEquiv`. -/
theorem hasSum_localPieceSeriesTerm (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C : ℕ → Fin β.natDegree → PadicIntBorel p) :
    HasSum (localPieceSeriesTerm p β hβ hirr C) (localPieceSeriesEquiv p β hβ hirr C) := by
  have h : localPieceSeriesEquiv p β hβ hirr C = localPieceSeriesLimit p β hβ hirr C := by
    rw [localPieceSeriesEquiv_apply]; exact localPieceSeriesAddHom_eq_limit p β hβ hirr C
  rw [h]; exact hasSum_localPieceSeriesLimit p β hβ hirr C

/-- Additivity of `localPieceSeriesEquiv`. -/
@[simp] theorem localPieceSeriesEquiv_add (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p))))
    (C₁ C₂ : ℕ → Fin β.natDegree → PadicIntBorel p) :
    localPieceSeriesEquiv p β hβ hirr (C₁ + C₂) =
      localPieceSeriesEquiv p β hβ hirr C₁ + localPieceSeriesEquiv p β hβ hirr C₂ := by
  have h : (localPieceSeriesEquiv p β hβ hirr :
      (ℕ → Fin β.natDegree → PadicIntBorel p) → LocalPieceRingBorel p β hβ hirr) =
      localPieceSeriesAddHom p β hβ hirr := by
    rw [← Homeomorph.coe_toEquiv, localPieceSeriesEquiv]; rfl
  rw [congr_fun h (C₁ + C₂), congr_fun h C₁, congr_fun h C₂, map_add]

/-- Pushing forward the i.i.d. `p`-adic Haar product measure on
`ℕ → Fin β.natDegree → PadicIntBorel p` along `localPieceSeriesEquiv` yields `localPieceHaar`. -/
theorem map_infinitePi_padicHaar_localPieceSeriesEquiv (p : ℕ) [Fact p.Prime] (β : Polynomial ℤ)
    (hβ : β.Monic) (hirr : Irreducible (β.map (Int.castRingHom (ZMod p)))) :
    (Measure.infinitePi (fun _ : ℕ ↦
      Measure.pi (fun _ : Fin β.natDegree ↦ padicHaar p))).map
      (localPieceSeriesEquiv p β hβ hirr) =
      localPieceHaar p β hβ hirr := by
  let ν : Measure (Fin β.natDegree → PadicIntBorel p) :=
    Measure.pi (fun _ : Fin β.natDegree ↦ padicHaar p)
  have hν_left : ν.IsAddLeftInvariant := by
    rw [← forall_measure_preimage_add_iff]; intro v A hA
    have hmeas_add : Measurable (v + · : (Fin β.natDegree → PadicIntBorel p) → _) :=
      (continuous_const.add continuous_id).measurable
    have heq : ν.map (v + ·) = ν := by
      refine (Measure.pi_eq fun t ht ↦ ?_).symm
      rw [Measure.map_apply hmeas_add (.univ_pi ht)]
      have hpre : (v + ·) ⁻¹' Set.univ.pi t = Set.univ.pi (fun j ↦ (v j + ·) ⁻¹' t j) := by
        ext w; simp [Set.mem_pi]
      rw [hpre, Measure.pi_pi]
      exact Finset.prod_congr rfl fun j _ ↦ measure_preimage_add (padicHaar p) (v j) (t j)
    rw [← Measure.map_apply hmeas_add hA, heq]
  have hcoe : (localPieceSeriesEquiv p β hβ hirr :
      (ℕ → Fin β.natDegree → PadicIntBorel p) → LocalPieceRingBorel p β hβ hirr) =
      localPieceSeriesAddHom p β hβ hirr := by
    rw [← Homeomorph.coe_toEquiv, localPieceSeriesEquiv]; rfl
  have hpi := map_addHaar_eq_infinitePi (fun _ : ℕ ↦ ν)
    (AddMonoidHom.id (ℕ → Fin β.natDegree → PadicIntBorel p)) continuous_id Function.surjective_id
  rw [AddMonoidHom.coe_id, Measure.map_id] at hpi
  let _ : IsProbabilityMeasure
      (Measure.addHaarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (ℕ → Fin β.natDegree → PadicIntBorel p))) :=
    ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  have hmp := (localPieceSeriesAddHom p β hβ hirr).measurePreserving
    (μ := Measure.addHaarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (ℕ → Fin β.natDegree → PadicIntBorel p)))
    (ν := localPieceHaar p β hβ hirr)
    (continuous_localPieceSeriesAddHom p β hβ hirr)
    (bijective_localPieceSeriesAddHom p β hβ hirr).surjective
    (by rw [measure_univ, measure_univ])
  rw [hcoe, ← hpi, hmp.map_eq]

end Papers.arxiv_2603_26932

end
