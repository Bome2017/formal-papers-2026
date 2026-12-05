module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2609_00820.ValuationRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.GroupWithZero.Range
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Topology.Algebra.UniformRing

/-!
# Valuation Ring Example: $k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$

This module formalizes the concrete example at the end of Section 3.2 of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **General non-idyll criterion (`not_isIdyll_integer_of_exists_v_lt_one`)**: any valued field
   admitting a nonzero element of valuation `< 1` has non-idyll valuation ring $\mathcal{O}_K$.
2. **Localized polynomial ring $R = k[t]_{(t)}$ (`LocalPoly`, `localPolyEquivIntegerRatFunc`)**:
   identification
   `Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial k)}) ≃+* 𝒪[RatFunc k]`.
3. **Completion $\widehat{R} = k\llbracket t \rrbracket$ (`completionRatFuncEquivLaurentSeries`,
   `powerSeriesEquivIntegerLaurentSeries`, `powerSeriesEquivCompletionIntegerRatFunc`,
   `localPolyToPowerSeries`)**: valuation-preserving identification
   `UniformSpace.Completion (RatFunc k) ≃+* LaurentSeries k`, yielding
   `PowerSeries k ≃+* 𝒪[UniformSpace.Completion (RatFunc k)]` compatible with the dense embedding
   $k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$.
4. **Value group $\mathbb{Z}$ and $\mathbb{N}$-indexed filtration (`addValueGroupRatFuncEquiv`,
   `nonnegValueGroupNatOrderIso`, `localPolyPrincipalUnitSubgroup`, `localPolyBandFiltration`)**:
   explicit order-additive isomorphism $\Gamma \simeq+o \mathbb{Z}$, order isomorphism
   $\mathbb{N} \simeqo \Gamma_{\ge 0}$, and explicit congruence subgroups
   $U_v^n = 1 + t^{n+1} k[t]_{(t)}$.
5. **Bridged Krasner reconstruction (`powerSeriesKrasnerEquiv`,
   `powerSeriesKrasnerEquiv_apply_localPolyToPowerSeries`, `not_isIdyll_powerSeries`)**:
   canonical band isomorphism from $k\llbracket t \rrbracket$ to
   $\varprojlim_{n \ge 0} k[t]_{(t)} / (1 + t^{n+1} k[t]_{(t)})$,
   proof that $k\llbracket t \rrbracket$ is not an idyll, and concrete witness over $\mathbb{Q}$.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - Section 3.2 Example ($k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$):
    `ValuationRingBand.LocalPoly`, `ValuationRingBand.localPolyEquivIntegerRatFunc`,
    `ValuationRingBand.completionRatFuncEquivLaurentSeries`,
    `ValuationRingBand.powerSeriesEquivCompletionIntegerRatFunc`,
    `ValuationRingBand.localPolyToPowerSeries`, `ValuationRingBand.addValueGroupRatFuncEquiv`,
    `ValuationRingBand.nonnegValueGroupNatOrderIso`,
    `ValuationRingBand.localPolyPrincipalUnitSubgroup`,
    `ValuationRingBand.localPolyBandFiltration`, `ValuationRingBand.powerSeriesKrasnerEquiv`,
    `ValuationRingBand.not_isIdyll_powerSeries`,
    `ValuationRingBand.exists_nonIdyll_valuationRing_krasnerEquiv`.
-/

public section

namespace Papers.arxiv_2609_00820

namespace ValuationRingBand

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀ ValuedField
open scoped Band Topology Valued RatFunc WithZeroTopology

universe u v

/-! ### Section 1: Non-Idyll Criterion and Base Valuation Computations -/

/-- If `(K, v)` admits a nonzero element `x` with `hv.v x < 1`, then `𝒪[K]` is not an idyll. -/
theorem not_isIdyll_integer_of_exists_v_lt_one {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] {x : K} (hx0 : x ≠ 0)
    (hx1 : hv.v x < 1) : ¬ Band.IsIdyll 𝒪[K] := by
  intro hIdyll; rw [Band.isIdyll_ofCommRing_iff] at hIdyll
  obtain ⟨u, hu⟩ := hIdyll.2 ⟨x, hx1.le⟩ (fun h0 ↦ hx0 (congrArg Subtype.val h0))
  have hval : ((u : 𝒪[K]) : K) = x := congrArg Subtype.val hu
  rw [← hval] at hx1; exact hx1.ne (v_eq_one_of_integer_unit u)

private lemma v_ratFunc_X (k : Type u) [Field k] :
    Valued.v (RatFunc.X : RatFunc k) = WithZero.exp (-1 : ℤ) := by
  have hcoe := LaurentSeries.valuation_coe_ratFunc (K := k) RatFunc.X
  have hX : ((RatFunc.X : RatFunc k) : LaurentSeries k) =
      ((PowerSeries.X : PowerSeries k) : LaurentSeries k) ^ (1 : ℕ) := by simp
  rw [← hcoe, hX, LaurentSeries.valuation_X_pow (K := k) 1, Nat.cast_one]

/-- Concrete instantiation of `integerKrasnerEquiv` on `𝒪[RatFunc k]`. -/
noncomputable def ratFuncIntegerKrasnerEquiv (k : Type u) [Field k] :
    𝒪[UniformSpace.Completion (RatFunc k)] ≃ᵇ
      (integerBandFiltration (RatFunc k)).KrasnerCompletion :=
  integerKrasnerEquiv (RatFunc k)

/-- Explicit description $U_v^n = 1 + t^{n+1} \mathcal{O}_{k(t)}$ (`band.tex`, Section 3.2). -/
theorem mem_integerUnitSubgroup_ratFunc_iff (k : Type u) [Field k] (n : ℕ)
    (γ : NonnegValueGroup (RatFunc k))
    (hγ : ValueGroup₀.embedding
      (γ.toUnit : (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀) =
        WithZero.exp (-(n : ℤ)))
    (u : (𝒪[RatFunc k])ˣ) :
    u ∈ integerUnitSubgroup (RatFunc k) γ ↔
      ∃ r : 𝒪[RatFunc k], ((u : 𝒪[RatFunc k]) : RatFunc k) =
        1 + (RatFunc.X : RatFunc k) ^ (n + 1) * (r : RatFunc k) := by
  rw [mem_integerUnitSubgroup_iff,
    (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).restrict_lt_iff_lt_embedding,
    hγ]
  have hXpow : Valued.v ((RatFunc.X : RatFunc k) ^ (n + 1)) = WithZero.exp (-(n + 1 : ℤ)) := by
    rw [map_pow, v_ratFunc_X, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
  have hXne : (RatFunc.X : RatFunc k) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) RatFunc.X_ne_zero
  refine ⟨fun hlt ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hle : Valued.v (((u : 𝒪[RatFunc k]) : RatFunc k) - 1) ≤ WithZero.exp (-(n + 1 : ℤ)) := by
      rcases eq_or_ne (Valued.v (((u : 𝒪[RatFunc k]) : RatFunc k) - 1)) 0 with h0 | hne
      · rw [h0]; exact zero_le
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne
        have hme : Valued.v (((u : 𝒪[RatFunc k]) : RatFunc k) - 1) =
            WithZero.exp (Multiplicative.toAdd m) := hm.symm
        rw [hme, WithZero.exp_lt_exp] at hlt; rw [hme, WithZero.exp_le_exp]; omega
    let q : RatFunc k := (((u : 𝒪[RatFunc k]) : RatFunc k) - 1) / (RatFunc.X : RatFunc k) ^ (n + 1)
    have hXpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v ((RatFunc.X : RatFunc k) ^ (n + 1)) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hXne)
    refine ⟨⟨q, by change Valued.v q ≤ 1; rw [map_div₀, div_le_one₀ hXpos, hXpow]; exact hle⟩, ?_⟩
    change ((u : 𝒪[RatFunc k]) : RatFunc k) = 1 + (RatFunc.X : RatFunc k) ^ (n + 1) * q
    dsimp only [q]; rw [mul_div_cancel₀ _ hXne, add_sub_cancel]
  · have hsub : ((u : 𝒪[RatFunc k]) : RatFunc k) - 1 =
        (RatFunc.X : RatFunc k) ^ (n + 1) * (r : RatFunc k) := by rw [hr, add_sub_cancel_left]
    rw [hsub, map_mul, hXpow]
    calc WithZero.exp (-(n + 1 : ℤ)) * Valued.v (r : RatFunc k)
        ≤ WithZero.exp (-(n + 1 : ℤ)) * 1 := mul_le_mul_right r.2 _
      _ = WithZero.exp (-(n + 1 : ℤ)) := mul_one _
      _ < WithZero.exp (-(n : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)

/-- `𝒪[UniformSpace.Completion (RatFunc k)]` is not an idyll. -/
theorem not_isIdyll_completion_integer_ratFunc (k : Type u) [Field k] :
    ¬ Band.IsIdyll 𝒪[UniformSpace.Completion (RatFunc k)] := by
  have hx_lt : Valued.v ((RatFunc.X : RatFunc k) : UniformSpace.Completion (RatFunc k)) < 1 := by
    rw [Valued.valuedCompletion_apply, v_ratFunc_X, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  have hx_ne : ((RatFunc.X : RatFunc k) : UniformSpace.Completion (RatFunc k)) ≠ 0 := by
    rw [Ne, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj]
    exact RatFunc.X_ne_zero
  exact not_isIdyll_integer_of_exists_v_lt_one hx_ne hx_lt

/-! ### Section 2: Localization $k[t]_{(t)}$ and Completion $k\llbracket t \rrbracket$ -/

/-- The localized polynomial ring $k[t]_{(t)} = k[X]_{(X)}$. -/
abbrev LocalPoly (k : Type u) [Field k] : Type u :=
  Localization.AtPrime (Polynomial.idealX k).asIdeal

/-- The uniformizer $t = X \in k[t]_{(t)}$. -/
noncomputable def localPolyT (k : Type u) [Field k] : LocalPoly k :=
  algebraMap (Polynomial k) (LocalPoly k) Polynomial.X

/-- Canonical ring isomorphism $k[t]_{(t)} \simeq+* \mathcal{O}_{k(t)}$ identifying the
localization at `(X)` with the valuation ring of the `X`-adic valuation on `RatFunc k`. -/
noncomputable def localPolyEquivIntegerRatFunc (k : Type u) [Field k] :
    LocalPoly k ≃+* 𝒪[RatFunc k] := by
  let v := Polynomial.idealX k
  let e₁ : LocalPoly k ≃+* v.valuationSubringAtPrime (RatFunc k) :=
    (IsLocalization.algEquiv v.asIdeal.primeCompl (LocalPoly k)
      (v.valuationSubringAtPrime (RatFunc k))).toRingEquiv
  let e₂ : v.valuationSubringAtPrime (RatFunc k) ≃+* 𝒪[RatFunc k] :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (v.valuationSubringAtPrime_eq_valuationSubring (K := RatFunc k)))
  exact e₁.trans e₂

@[simp] lemma coe_localPolyEquivIntegerRatFunc_algebraMap (k : Type u) [Field k]
    (p : Polynomial k) :
    ((localPolyEquivIntegerRatFunc k (algebraMap (Polynomial k) (LocalPoly k) p) : 𝒪[RatFunc k]) :
      RatFunc k) = algebraMap (Polynomial k) (RatFunc k) p := by
  dsimp only [localPolyEquivIntegerRatFunc]
  rw [RingEquiv.trans_apply]
  change ((IsLocalization.algEquiv (Polynomial.idealX k).asIdeal.primeCompl (LocalPoly k)
    ((Polynomial.idealX k).valuationSubringAtPrime (RatFunc k))
      (algebraMap (Polynomial k) (LocalPoly k) p) :
      (Polynomial.idealX k).valuationSubringAtPrime (RatFunc k)) : RatFunc k) = _
  rw [AlgEquiv.commutes]
  exact (IsScalarTower.algebraMap_apply (Polynomial k)
    ((Polynomial.idealX k).valuationSubringAtPrime (RatFunc k)) (RatFunc k) p).symm

@[simp] lemma coe_localPolyEquivIntegerRatFunc_T (k : Type u) [Field k] :
    ((localPolyEquivIntegerRatFunc k (localPolyT k) : 𝒪[RatFunc k]) : RatFunc k) =
      (RatFunc.X : RatFunc k) := by
  dsimp only [localPolyT]
  rw [coe_localPolyEquivIntegerRatFunc_algebraMap, RatFunc.algebraMap_X]

/-- Canonical ring isomorphism `PowerSeries k ≃+* 𝒪[LaurentSeries k]`. -/
noncomputable def powerSeriesEquivIntegerLaurentSeries (k : Type u) [Field k] :
    PowerSeries k ≃+* 𝒪[LaurentSeries k] :=
  RingEquiv.ofBijective
    ((HahnSeries.ofPowerSeries ℤ k).codRestrict 𝒪[LaurentSeries k] fun f ↦
      (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨f, rfl⟩)
    ⟨fun _ _ h ↦ HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe k y).mp hy; exact ⟨F, Subtype.ext hF⟩⟩

/-- Canonical ring isomorphism identifying the valuation completion of `RatFunc k` with
`LaurentSeries k`. -/
noncomputable def completionRatFuncEquivLaurentSeries (k : Type u) [Field k] :
    UniformSpace.Completion (RatFunc k) ≃+* LaurentSeries k :=
  let toFun : UniformSpace.Completion (RatFunc k) →+* LaurentSeries k :=
    UniformSpace.Completion.extensionHom (algebraMap (RatFunc k) (LaurentSeries k))
      LaurentSeries.continuous_coe
  let di : IsDenseInducing ((↑) : RatFunc k → LaurentSeries k) :=
    LaurentSeries.inducing_coe.isDenseInducing LaurentSeries.coe_range_dense
  let invFun : LaurentSeries k → UniformSpace.Completion (RatFunc k) :=
    di.extend ((↑) : RatFunc k → UniformSpace.Completion (RatFunc k))
  have h_to_cont : Continuous toFun := UniformSpace.Completion.continuous_extension
  have h_inv_cont : Continuous invFun :=
    (uniformContinuous_uniformly_extend LaurentSeries.inducing_coe LaurentSeries.coe_range_dense
      (UniformSpace.Completion.uniformContinuous_coe (RatFunc k))).continuous
  have h_to_coe : ∀ r : RatFunc k,
      toFun (r : UniformSpace.Completion (RatFunc k)) = (r : LaurentSeries k) := fun r ↦
    UniformSpace.Completion.extensionHom_coe (algebraMap (RatFunc k) (LaurentSeries k))
      LaurentSeries.continuous_coe r
  have h_inv_coe : ∀ r : RatFunc k,
      invFun (r : LaurentSeries k) = (r : UniformSpace.Completion (RatFunc k)) := fun r ↦
    di.extend_eq (UniformSpace.Completion.continuous_coe (RatFunc k)) r
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ UniformSpace.Completion.ext' (h_inv_cont.comp h_to_cont) continuous_id
      (fun r ↦ by simp only [Function.comp_apply, id_eq, h_to_coe, h_inv_coe]) x
    right_inv := fun y ↦ congrFun (LaurentSeries.coe_range_dense.equalizer
      (h_to_cont.comp h_inv_cont) continuous_id
      (funext fun r ↦ by simp only [Function.comp_apply, id_eq, h_inv_coe, h_to_coe])) y
    map_mul' := toFun.map_mul'
    map_add' := toFun.map_add' }

@[simp] lemma completionRatFuncEquivLaurentSeries_coe (k : Type u) [Field k] (x : RatFunc k) :
    completionRatFuncEquivLaurentSeries k (x : UniformSpace.Completion (RatFunc k)) =
      (x : LaurentSeries k) :=
  UniformSpace.Completion.extensionHom_coe (algebraMap (RatFunc k) (LaurentSeries k))
    LaurentSeries.continuous_coe x

theorem valued_completionRatFuncEquivLaurentSeries (k : Type u) [Field k]
    (x : UniformSpace.Completion (RatFunc k)) :
    Valued.v (completionRatFuncEquivLaurentSeries k x) = Valued.v x := by
  have hcontL : Continuous (fun y : LaurentSeries k ↦ (Valued.v y : WithZero (Multiplicative ℤ))) :=
    Valued.continuous_valuation_of_surjective (LaurentSeries.valuation_surjective k)
  have hcontC : Continuous (fun y : UniformSpace.Completion (RatFunc k) ↦
      (Valued.v y : WithZero (Multiplicative ℤ))) :=
    Valued.continuous_valuation_of_surjective
      (Valued.valuedCompletion_surjective_iff.mpr (RatFunc.valuation_surjective k))
  have hcomp : Continuous (completionRatFuncEquivLaurentSeries k) :=
    UniformSpace.Completion.continuous_extension
  exact UniformSpace.Completion.ext' (hcontL.comp hcomp) hcontC (fun r ↦ by
    dsimp only [Function.comp_def]
    rw [completionRatFuncEquivLaurentSeries_coe, LaurentSeries.valuation_coe_ratFunc,
      Valued.valuedCompletion_apply]) x

/-- Canonical ring isomorphism $k\llbracket t \rrbracket \simeq+* \mathcal{O}_{\widehat{k(t)}}$. -/
noncomputable def powerSeriesEquivCompletionIntegerRatFunc (k : Type u) [Field k] :
    PowerSeries k ≃+* 𝒪[UniformSpace.Completion (RatFunc k)] :=
  let eInt : 𝒪[UniformSpace.Completion (RatFunc k)] ≃+* 𝒪[LaurentSeries k] :=
    { toFun := fun x ↦ ⟨completionRatFuncEquivLaurentSeries k x, by
        change Valued.v (completionRatFuncEquivLaurentSeries k x) ≤ 1
        rw [valued_completionRatFuncEquivLaurentSeries]; exact x.2⟩
      invFun := fun y ↦ ⟨(completionRatFuncEquivLaurentSeries k).symm y, by
        change Valued.v ((completionRatFuncEquivLaurentSeries k).symm y) ≤ 1
        rw [← valued_completionRatFuncEquivLaurentSeries, RingEquiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext ((completionRatFuncEquivLaurentSeries k).symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext ((completionRatFuncEquivLaurentSeries k).apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  (powerSeriesEquivIntegerLaurentSeries k).trans eInt.symm

@[simp] lemma coe_powerSeriesEquivCompletionIntegerRatFunc (k : Type u) [Field k]
    (f : PowerSeries k) :
    completionRatFuncEquivLaurentSeries k
      ((powerSeriesEquivCompletionIntegerRatFunc k f : 𝒪[UniformSpace.Completion (RatFunc k)]) :
        UniformSpace.Completion (RatFunc k)) = (f : LaurentSeries k) := by
  dsimp only [powerSeriesEquivCompletionIntegerRatFunc]
  rw [RingEquiv.trans_apply]
  exact RingEquiv.apply_symm_apply (completionRatFuncEquivLaurentSeries k) _

@[simp] lemma powerSeriesEquivCompletionIntegerRatFunc_X (k : Type u) [Field k] :
    powerSeriesEquivCompletionIntegerRatFunc k PowerSeries.X =
      integerCoeRingHom (RatFunc k) ⟨RatFunc.X, by
        change Valued.v (RatFunc.X : RatFunc k) ≤ 1
        rw [v_ratFunc_X, ← WithZero.exp_zero, WithZero.exp_le_exp]; decide⟩ := by
  apply Subtype.ext
  apply (completionRatFuncEquivLaurentSeries k).injective
  rw [coe_powerSeriesEquivCompletionIntegerRatFunc, coe_integerCoeRingHom,
    completionRatFuncEquivLaurentSeries_coe, PowerSeries.coe_X, RatFunc.coe_X]

/-- Canonical dense embedding $k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$. -/
noncomputable def localPolyToPowerSeries (k : Type u) [Field k] :
    LocalPoly k →+* PowerSeries k :=
  (powerSeriesEquivCompletionIntegerRatFunc k).symm.toRingHom.comp
    ((integerCoeRingHom (RatFunc k)).comp (localPolyEquivIntegerRatFunc k).toRingHom)

theorem localPolyToPowerSeries_injective (k : Type u) [Field k] :
    Function.Injective (localPolyToPowerSeries k) := by
  dsimp only [localPolyToPowerSeries]
  rw [RingHom.coe_comp, RingHom.coe_comp]
  refine Function.Injective.comp (powerSeriesEquivCompletionIntegerRatFunc k).symm.injective ?_
  refine Function.Injective.comp ?_ (localPolyEquivIntegerRatFunc k).injective
  intro a b h
  apply Subtype.ext
  have hval := congrArg (fun z : 𝒪[UniformSpace.Completion (RatFunc k)] ↦
    (z : UniformSpace.Completion (RatFunc k))) h
  rw [coe_integerCoeRingHom, coe_integerCoeRingHom] at hval
  exact UniformSpace.Completion.coe_injective (RatFunc k) hval

@[simp] lemma localPolyToPowerSeries_T (k : Type u) [Field k] :
    localPolyToPowerSeries k (localPolyT k) = PowerSeries.X := by
  dsimp only [localPolyToPowerSeries]
  rw [RingHom.comp_apply, RingHom.comp_apply]
  have h1 : (localPolyEquivIntegerRatFunc k) (localPolyT k) = ⟨RatFunc.X, by
      change Valued.v (RatFunc.X : RatFunc k) ≤ 1
      rw [v_ratFunc_X, ← WithZero.exp_zero, WithZero.exp_le_exp]; decide⟩ :=
    Subtype.ext (coe_localPolyEquivIntegerRatFunc_T k)
  change (powerSeriesEquivCompletionIntegerRatFunc k).symm
      (integerCoeRingHom (RatFunc k) ((localPolyEquivIntegerRatFunc k) (localPolyT k))) = _
  rw [h1, ← powerSeriesEquivCompletionIntegerRatFunc_X, RingEquiv.symm_apply_apply]

@[simp] lemma powerSeriesEquivCompletionIntegerRatFunc_localPolyToPowerSeries (k : Type u)
    [Field k] (x : LocalPoly k) :
    powerSeriesEquivCompletionIntegerRatFunc k (localPolyToPowerSeries k x) =
      integerCoeRingHom (RatFunc k) (localPolyEquivIntegerRatFunc k x) := by
  dsimp only [localPolyToPowerSeries]
  exact (powerSeriesEquivCompletionIntegerRatFunc k).apply_symm_apply _

/-! ### Section 3: Value Group $\mathbb{Z}$, $\mathbb{N}$-Reindexing, and Congruence Filtration -/

/-- Canonical order-preserving additive isomorphism $\Gamma \simeq+o \mathbb{Z}$ for `RatFunc k`. -/
noncomputable def addValueGroupRatFuncEquiv (k : Type u) [Field k] :
    AddValueGroup (RatFunc k) ≃+o ℤ where
  toFun γ := -WithZero.log (ValueGroup₀.embedding
    (γ.toUnit : (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀))
  invFun m :=
    let hx0 : (RatFunc.X : RatFunc k) ^ m ≠ 0 := zpow_ne_zero m RatFunc.X_ne_zero
    let hx_res : (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).restrict
        ((RatFunc.X : RatFunc k) ^ m) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hx0
    AddValueGroup.ofUnit (Units.mk0 _ hx_res)
  left_inv γ := by
    apply AddValueGroup.ext; apply Units.ext; apply ValueGroup₀.embedding_injective
    rw [AddValueGroup.toUnit_ofUnit, Units.val_mk0, Valuation.embedding_restrict]
    rw [map_zpow₀, v_ratFunc_X, ← WithZero.exp_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one, neg_neg]
    exact WithZero.exp_log
      ((ValueGroup₀.embedding_injective.ne_iff' (map_zero _)).mpr (Units.ne_zero γ.toUnit))
  right_inv m := by
    dsimp only
    rw [AddValueGroup.toUnit_ofUnit, Units.val_mk0, Valuation.embedding_restrict,
      map_zpow₀, v_ratFunc_X, ← WithZero.exp_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one, WithZero.log_exp, neg_neg]
  map_add' γ₁ γ₂ := by
    rw [AddValueGroup.toUnit_add, Units.val_mul, map_mul,
      WithZero.log_mul
        ((ValueGroup₀.embedding_injective.ne_iff' (map_zero _)).mpr (Units.ne_zero γ₁.toUnit))
        ((ValueGroup₀.embedding_injective.ne_iff' (map_zero _)).mpr (Units.ne_zero γ₂.toUnit)),
      neg_add]
  map_le_map_iff' := by
    intro γ₁ γ₂
    rw [AddValueGroup.le_iff_val_toUnit_le, neg_le_neg_iff]
    have h1 : ValueGroup₀.embedding (γ₁.toUnit :
        (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀) ≠ 0 :=
      (ValueGroup₀.embedding_injective.ne_iff' (map_zero _)).mpr (Units.ne_zero γ₁.toUnit)
    have h2 : ValueGroup₀.embedding (γ₂.toUnit :
        (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀) ≠ 0 :=
      (ValueGroup₀.embedding_injective.ne_iff' (map_zero _)).mpr (Units.ne_zero γ₂.toUnit)
    rw [← (ValueGroup₀.embedding_strictMono (f := (Valued.v :
      Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom)).le_iff_le]
    constructor
    · intro h
      have h' : WithZero.exp (WithZero.log (ValueGroup₀.embedding (γ₂.toUnit :
            (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀))) ≤
          WithZero.exp (WithZero.log (ValueGroup₀.embedding (γ₁.toUnit :
            (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀))) :=
        WithZero.exp_le_exp.mpr h
      rwa [WithZero.exp_log h2, WithZero.exp_log h1] at h'
    · intro h
      rw [← WithZero.exp_log h2, ← WithZero.exp_log h1, WithZero.exp_le_exp] at h
      exact h

@[simp] lemma addValueGroupRatFuncEquiv_symm_val (k : Type u) [Field k] (m : ℤ) :
    ValueGroup₀.embedding (((addValueGroupRatFuncEquiv k).symm m).toUnit :
      (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀) =
      WithZero.exp (-m) := by
  have h : (addValueGroupRatFuncEquiv k).symm m =
      AddValueGroup.ofUnit (Units.mk0 ((Valued.v : Valuation (RatFunc k)
        (WithZero (Multiplicative ℤ))).restrict ((RatFunc.X : RatFunc k) ^ m))
        ((Valuation.ne_zero_iff _).mpr (zpow_ne_zero m RatFunc.X_ne_zero))) := rfl
  rw [h, AddValueGroup.toUnit_ofUnit, Units.val_mk0, Valuation.embedding_restrict,
    map_zpow₀, v_ratFunc_X, ← WithZero.exp_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one]

/-- Canonical order isomorphism $\mathbb{N} \simeqo \Gamma_{\ge 0}$ for `RatFunc k`. -/
noncomputable def nonnegValueGroupNatOrderIso (k : Type u) [Field k] :
    ℕ ≃o NonnegValueGroup (RatFunc k) where
  toFun n := ⟨(addValueGroupRatFuncEquiv k).symm (n : ℤ), by
    rw [← map_zero (addValueGroupRatFuncEquiv k).symm, map_le_map_iff]
    exact Int.natCast_nonneg n⟩
  invFun γ := (addValueGroupRatFuncEquiv k γ.val).toNat
  left_inv n := by
    change (addValueGroupRatFuncEquiv k ((addValueGroupRatFuncEquiv k).symm (n : ℤ))).toNat = n
    rw [(addValueGroupRatFuncEquiv k).apply_symm_apply]; exact Int.toNat_natCast n
  right_inv γ := by
    apply Subtype.ext
    have hnn : 0 ≤ addValueGroupRatFuncEquiv k γ.val := by
      rw [← map_zero (addValueGroupRatFuncEquiv k), map_le_map_iff]; exact γ.2
    change (addValueGroupRatFuncEquiv k).symm ((addValueGroupRatFuncEquiv k γ.val).toNat : ℤ) =
      γ.val
    rw [Int.toNat_of_nonneg hnn, (addValueGroupRatFuncEquiv k).symm_apply_apply]
  map_rel_iff' := by
    intro m n
    change (addValueGroupRatFuncEquiv k).symm (m : ℤ) ≤
      (addValueGroupRatFuncEquiv k).symm (n : ℤ) ↔ m ≤ n
    rw [map_le_map_iff, Nat.cast_le]

@[simp] lemma nonnegValueGroupNatOrderIso_embedding (k : Type u) [Field k] (n : ℕ) :
    ValueGroup₀.embedding ((nonnegValueGroupNatOrderIso k n).toUnit :
      (Valued.v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))).ValueGroup₀) =
      WithZero.exp (-(n : ℤ)) :=
  addValueGroupRatFuncEquiv_symm_val k (n : ℤ)

/-- The congruence subgroup $U_n = 1 + t^{n+1} k[t]_{(t)} \le (k[t]_{(t)})^\times$. -/
noncomputable def localPolyPrincipalUnitSubgroup (k : Type u) [Field k] (n : ℕ) :
    Subgroup (LocalPoly k)ˣ where
  carrier :=
    {u : (LocalPoly k)ˣ | ∃ r : LocalPoly k, (u : LocalPoly k) = 1 + localPolyT k ^ (n + 1) * r}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro u₁ u₂ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
    refine ⟨r₁ + r₂ + localPolyT k ^ (n + 1) * r₁ * r₂, ?_⟩
    rw [Units.val_mul, h₁, h₂]; ring
  inv_mem' := by
    rintro u ⟨r, hr⟩
    refine ⟨-(u⁻¹ : (LocalPoly k)ˣ) * r, ?_⟩
    have hmul : ((u⁻¹ : (LocalPoly k)ˣ) : LocalPoly k) * (u : LocalPoly k) = 1 := Units.inv_mul u
    rw [hr, mul_add, mul_one] at hmul
    calc ((u⁻¹ : (LocalPoly k)ˣ) : LocalPoly k)
        = ((u⁻¹ : (LocalPoly k)ˣ) : LocalPoly k) +
            ((u⁻¹ : (LocalPoly k)ˣ) : LocalPoly k) * (localPolyT k ^ (n + 1) * r) -
              ((u⁻¹ : (LocalPoly k)ˣ) : LocalPoly k) * (localPolyT k ^ (n + 1) * r) := by ring
      _ = 1 - ((u⁻¹ : (LocalPoly k)ˣ) : LocalPoly k) * (localPolyT k ^ (n + 1) * r) := by
          rw [hmul]
      _ = 1 + localPolyT k ^ (n + 1) * (-(u⁻¹ : (LocalPoly k)ˣ) * r) := by ring

@[simp] theorem mem_localPolyPrincipalUnitSubgroup_iff (k : Type u) [Field k] (n : ℕ)
    (u : (LocalPoly k)ˣ) :
    u ∈ localPolyPrincipalUnitSubgroup k n ↔
      ∃ r : LocalPoly k, (u : LocalPoly k) = 1 + localPolyT k ^ (n + 1) * r :=
  Iff.rfl

theorem localPolyPrincipalUnitSubgroup_antitone (k : Type u) [Field k] :
    Antitone (localPolyPrincipalUnitSubgroup k) := by
  intro m n hmn u hu
  rw [mem_localPolyPrincipalUnitSubgroup_iff] at hu ⊢
  obtain ⟨r, hr⟩ := hu
  refine ⟨localPolyT k ^ (n - m) * r, ?_⟩
  have hpow : localPolyT k ^ (n + 1) = localPolyT k ^ (m + 1) * localPolyT k ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  rw [hr, hpow, mul_assoc]

/-- The $\mathbb{N}$-indexed band filtration $(U_n)_{n \ge 0}$ on $k[t]_{(t)}$ with
$U_n = 1 + t^{n+1} k[t]_{(t)}$. -/
noncomputable def localPolyBandFiltration (k : Type u) [Field k] : BandFiltration (LocalPoly k) ℕ :=
  ⟨localPolyPrincipalUnitSubgroup k, localPolyPrincipalUnitSubgroup_antitone k⟩

lemma map_localPolyEquiv_mem_integerUnitSubgroup_iff (k : Type u) [Field k] (n : ℕ)
    (u : (LocalPoly k)ˣ) :
    Units.map (localPolyEquivIntegerRatFunc k).toMonoidHom u ∈
        integerUnitSubgroup (RatFunc k) (nonnegValueGroupNatOrderIso k n) ↔
      u ∈ localPolyPrincipalUnitSubgroup k n := by
  rw [mem_integerUnitSubgroup_ratFunc_iff k n (nonnegValueGroupNatOrderIso k n)
    (nonnegValueGroupNatOrderIso_embedding k n), mem_localPolyPrincipalUnitSubgroup_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(localPolyEquivIntegerRatFunc k).symm r, ?_⟩
    apply (localPolyEquivIntegerRatFunc k).injective
    apply Subtype.ext
    change ((Units.map (localPolyEquivIntegerRatFunc k).toMonoidHom u : 𝒪[RatFunc k]) : RatFunc k) =
      ((localPolyEquivIntegerRatFunc k (1 + localPolyT k ^ (n + 1) *
        (localPolyEquivIntegerRatFunc k).symm r) : 𝒪[RatFunc k]) : RatFunc k)
    rw [map_add, map_one, map_mul, map_pow, RingEquiv.apply_symm_apply]
    change _ = 1 + ((localPolyEquivIntegerRatFunc k (localPolyT k) : 𝒪[RatFunc k]) : RatFunc k) ^
      (n + 1) * (r : RatFunc k)
    rw [coe_localPolyEquivIntegerRatFunc_T]
    exact hr
  · rintro ⟨r, hr⟩
    refine ⟨localPolyEquivIntegerRatFunc k r, ?_⟩
    have hcongr := congrArg (fun x : LocalPoly k ↦
      ((localPolyEquivIntegerRatFunc k x : 𝒪[RatFunc k]) : RatFunc k)) hr
    change ((Units.map (localPolyEquivIntegerRatFunc k).toMonoidHom u : 𝒪[RatFunc k]) : RatFunc k) =
      1 + (RatFunc.X : RatFunc k) ^ (n + 1) * (localPolyEquivIntegerRatFunc k r : RatFunc k)
    refine hcongr.trans ?_
    rw [map_add, map_one, map_mul, map_pow]
    push_cast
    rw [coe_localPolyEquivIntegerRatFunc_T]

/-! ### Section 4: Bridged Krasner Reconstruction of $k\llbracket t \rrbracket$ -/

/-- Canonical Krasner reconstruction band isomorphism (`band.tex`, Section 3.2 Example):
$k\llbracket t \rrbracket \xrightarrow{\simeq}
\varprojlim_{n \ge 0} k[t]_{(t)} / (1 + t^{n+1} k[t]_{(t)})$. -/
noncomputable def powerSeriesKrasnerEquiv (k : Type u) [Field k] :
    PowerSeries k ≃ᵇ (localPolyBandFiltration k).KrasnerCompletion := by
  let ePower : PowerSeries k ≃ᵇ 𝒪[UniformSpace.Completion (RatFunc k)] :=
    Band.ofRingEquiv (powerSeriesEquivCompletionIntegerRatFunc k)
  let eIso := nonnegValueGroupNatOrderIso k
  let filtNat := (integerBandFiltration (RatFunc k)).comap ⟨eIso, eIso.monotone⟩
  let eNat : (integerBandFiltration (RatFunc k)).KrasnerCompletion ≃ᵇ filtNat.KrasnerCompletion :=
    ((integerBandFiltration (RatFunc k)).reindexOrderIsoEquiv eIso).symm
  let eRing : 𝒪[RatFunc k] ≃ᵇ LocalPoly k :=
    Band.ofRingEquiv (localPolyEquivIntegerRatFunc k).symm
  have hmap : ∀ n : ℕ, Subgroup.map eRing.unitsEquiv.toMonoidHom (filtNat n) =
      localPolyBandFiltration k n := by
    intro n; ext u; rw [Subgroup.mem_map]; constructor
    · rintro ⟨v, hv, rfl⟩
      change eRing.unitsEquiv v ∈ localPolyPrincipalUnitSubgroup k n
      rw [← map_localPolyEquiv_mem_integerUnitSubgroup_iff k n]
      have heq : Units.map (localPolyEquivIntegerRatFunc k).toMonoidHom (eRing.unitsEquiv v) =
          v := by
        apply Units.ext
        change (localPolyEquivIntegerRatFunc k)
          ((eRing.unitsEquiv v : (LocalPoly k)ˣ) : LocalPoly k) = (v : 𝒪[RatFunc k])
        change (localPolyEquivIntegerRatFunc k) (eRing (v : 𝒪[RatFunc k])) = (v : 𝒪[RatFunc k])
        dsimp only [eRing]
        rw [Band.ofRingEquiv_apply]
        exact (localPolyEquivIntegerRatFunc k).apply_symm_apply (v : 𝒪[RatFunc k])
      rw [heq]; exact hv
    · intro hu
      refine ⟨Units.map (localPolyEquivIntegerRatFunc k).toMonoidHom u,
        (map_localPolyEquiv_mem_integerUnitSubgroup_iff k n u).mpr hu, Units.ext ?_⟩
      change (eRing.unitsEquiv (Units.map (localPolyEquivIntegerRatFunc k).toMonoidHom u) :
        LocalPoly k) = (u : LocalPoly k)
      change eRing ((localPolyEquivIntegerRatFunc k) (u : LocalPoly k)) = (u : LocalPoly k)
      rw [Band.ofRingEquiv_apply]
      exact (localPolyEquivIntegerRatFunc k).symm_apply_apply (u : LocalPoly k)
  let eLevel : ∀ n : ℕ,
      QuotientBand 𝒪[RatFunc k] (filtNat n) ≃ᵇ
        QuotientBand (LocalPoly k) (localPolyBandFiltration k n) :=
    fun n ↦ QuotientBand.mapEquiv eRing (hmap n)
  let eLoc : filtNat.KrasnerCompletion ≃ᵇ (localPolyBandFiltration k).KrasnerCompletion :=
    filtNat.equivKrasnerCompletion (localPolyBandFiltration k) eLevel fun _ _ _ q ↦
      QuotientBand.ind (fun _ ↦ by
        dsimp only [eLevel]; rw [QuotientBand.mapEquiv_mk, QuotientBand.transition_mk,
          QuotientBand.transition_mk, QuotientBand.mapEquiv_mk]) q
  exact (ePower.trans (ratFuncIntegerKrasnerEquiv k)).trans (eNat.trans eLoc)

/-- Compatibility of `powerSeriesKrasnerEquiv` with the canonical embedding
$k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$. -/
@[simp] theorem powerSeriesKrasnerEquiv_apply_localPolyToPowerSeries (k : Type u) [Field k]
    (x : LocalPoly k) :
    powerSeriesKrasnerEquiv k (localPolyToPowerSeries k x) =
      (localPolyBandFiltration k).canonicalHom x := by
  ext n
  dsimp only [powerSeriesKrasnerEquiv]
  rw [BandEquiv.trans_apply, BandEquiv.trans_apply, BandEquiv.trans_apply,
    BandFiltration.equivKrasnerCompletion_apply]
  have h1 :
      ratFuncIntegerKrasnerEquiv k
          ((Band.ofRingEquiv (powerSeriesEquivCompletionIntegerRatFunc k))
            (localPolyToPowerSeries k x)) =
        (integerBandFiltration (RatFunc k)).canonicalHom (localPolyEquivIntegerRatFunc k x) := by
    rw [Band.ofRingEquiv_apply, powerSeriesEquivCompletionIntegerRatFunc_localPolyToPowerSeries]
    exact integerKrasnerEquiv_of_coe (RatFunc k) (localPolyEquivIntegerRatFunc k x)
  rw [h1, BandFiltration.reindexOrderIsoEquiv_symm_apply, BandFiltration.canonicalHom_apply]
  refine (QuotientBand.mapEquiv_mk (Band.ofRingEquiv (localPolyEquivIntegerRatFunc k).symm)
    _ ((localPolyEquivIntegerRatFunc k) x)).trans ?_
  rw [Band.ofRingEquiv_apply, RingEquiv.symm_apply_apply, BandFiltration.canonicalHom_apply]

/-- `PowerSeries k` ($k[[t]]$) is not an idyll, since `PowerSeries.X` is a nonzero nonunit. -/
theorem not_isIdyll_powerSeries (k : Type u) [Field k] : ¬ Band.IsIdyll (PowerSeries k) := by
  intro hIdyll; rw [Band.isIdyll_ofCommRing_iff] at hIdyll
  obtain ⟨u, hu⟩ := hIdyll.2 PowerSeries.X PowerSeries.X_ne_zero
  have h0 := congrArg (PowerSeries.constantCoeff (R := k)) (Units.mul_inv u)
  rw [map_mul, map_one, hu, PowerSeries.constantCoeff_X, zero_mul] at h0; exact zero_ne_one h0

/-- Concrete non-vacuity witness for valuation-ring Krasner reconstruction over `ℚ`
($\mathbb{Q}[t]_{(t)} \hookrightarrow \mathbb{Q}\llbracket t \rrbracket$). -/
theorem exists_nonIdyll_valuationRing_krasnerEquiv :
    ¬ Band.IsIdyll 𝒪[UniformSpace.Completion (RatFunc ℚ)] ∧
      ¬ Band.IsIdyll (PowerSeries ℚ) ∧
      Nontrivial (localPolyBandFiltration ℚ).KrasnerCompletion ∧
      ∃ e : PowerSeries ℚ ≃ᵇ (localPolyBandFiltration ℚ).KrasnerCompletion,
        ∀ x : LocalPoly ℚ,
          e (localPolyToPowerSeries ℚ x) = (localPolyBandFiltration ℚ).canonicalHom x :=
  ⟨not_isIdyll_completion_integer_ratFunc ℚ, not_isIdyll_powerSeries ℚ,
    (powerSeriesKrasnerEquiv ℚ).symm.nontrivial,
    powerSeriesKrasnerEquiv ℚ, powerSeriesKrasnerEquiv_apply_localPolyToPowerSeries ℚ⟩

end ValuationRingBand

end Papers.arxiv_2609_00820

end
