module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_2607_19427.Dictionary
public import Papers.arxiv_2607_19427.DyadicBranch

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# A 2-Isogeny Trace Contraction and Dyadic Slopes

Formalization of the power-sum recurrence, `U₂` master formula, Theorem 7.1, and Corollary 7.2
from Section 7 of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta lifts and
a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), under standard Lean axioms. The degree-two
modular equations and algebraic/differential branch identities used here are proved in
`Papers.«arxiv-2607.19427».DyadicBranch`.

## Main declarations

* `Papers.«arxiv-2607.19427».branchPowerSumPoly`, `aeval_branchPowerSumPoly`,
  `U2_Tcal_t_u_pow`: branch power-sum polynomials `P_m(u) ∈ ℤ[u]` and the monomial master `U₂`
  identity in `ℤ⟦q⟧`.
* `Papers.«arxiv-2607.19427».FcalSeriesPadic`, `FcalSubmodulePadic`,
  `U2_FcalSeriesPadic_master`, `U2_FcalSeriesPadic_eq`, `U2_FcalSeriesPadic_mem`,
  `U2_image_FcalSeriesPadic_subset`, `iterate_U2_FcalSeriesPadic_mem`,
  `dvd_coeff_FcalSeriesPadic`, `le_emultiplicity_coeff_FcalSeriesPadic`: the `2`-adic family
  `F_f = T t f(u) ∈ ℤ₂⟦q⟧`, the contraction `U₂(T t ℤ₂⟦u⟧) ⊆ 2⁵ T t ℤ₂⟦u⟧`, and the valuation
  bound `v₂(a_f(2^r m)) ≥ 5 r`.
* `Papers.«arxiv-2607.19427».f6aPadic`, `f6bPadic`, `two_pow_dvd_coeff_C6aSeriesInt`,
  `two_pow_dvd_coeff_C6bSeriesInt`, `le_emultiplicity_coeff_C6aSeriesInt`,
  `le_emultiplicity_coeff_C6bSeriesInt`, `le_padicValInt_coeff_C6aSeriesInt`,
  `le_padicValInt_coeff_C6bSeriesInt`, `c6aCoeff_dyadic`, `c6bCoeff_dyadic`: dyadic valuation
  bounds `v₂(c₆ₐ(2^r m)) ≥ 5 r` and `v₂(c₆_b(2^r m)) ≥ 5 r`.

## Source correspondence

* Degree-two modular equation and branch identities (`\label{eq:modular-equation}`,
  `\label{eq:y-equation}`, `\label{eq:Jbranch}`, `\label{eq:Jcube}`, `\label{eq:Tbranch}`):
  formalized in `Papers.«arxiv-2607.19427».DyadicBranch`.
* Power sums and master identity (`\label{eq:Pm}`, `\label{eq:U2-expanded}`,
  `\label{eq:U2-master}`): `branchPowerSumPoly`, `aeval_branchPowerSumPoly`,
  `aeval_u2SeriesInt_branchPowerSumPoly`, `X_dvd_branchPowerSumPoly`, `U2_Tcal_t_u_pow`,
  `U2_FcalSeriesPadic_master`.
* Definition (`\label{eq:Ff}`): `tSeriesPadic`, `uSeriesPadic`, `TcalSeriesPadic`,
  `FcalSeriesPadic`, `FcalSubmodulePadic`, `mem_FcalSubmodulePadic_iff`.
* Theorem 7.1 (`\label{thm:U2}`, `\label{eq:U2-contraction}`, `\label{eq:U2-valuation}`):
  `contractedSeriesPadic`, `U2_FcalSeriesPadic_eq`, `U2_FcalSeriesPadic_mem`,
  `U2_image_FcalSeriesPadic_subset`, `iterate_U2_FcalSeriesPadic_mem`,
  `dvd_coeff_FcalSeriesPadic`, `le_emultiplicity_coeff_FcalSeriesPadic`.
* Corollary 7.2 (`\label{cor:dyadic}`, `\label{eq:dyadic}`): `f6aPadic`, `f6bPadic`,
  `FcalSeriesPadic_f6aPadic`, `FcalSeriesPadic_f6bPadic`, `two_pow_dvd_coeff_C6aSeriesInt`,
  `two_pow_dvd_coeff_C6bSeriesInt`, `le_emultiplicity_coeff_C6aSeriesInt`,
  `le_emultiplicity_coeff_C6bSeriesInt`, `le_padicValInt_coeff_C6aSeriesInt`,
  `le_padicValInt_coeff_C6bSeriesInt`, `c6aCoeff_dyadic`, `c6bCoeff_dyadic`.
-/

namespace Papers.arxiv_2607_19427

open Function

public section

/-! ### 1. Power-Sum Recurrence, Master Identity, and Theorem 7.1 -/

/-- The branch power-sum polynomials `P_m(u) ∈ ℤ[u]`, satisfying `P_m(u₂) = y₀^m + y₁^m`. -/
noncomputable def branchPowerSumPoly : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => 6 * Polynomial.X + 8 * Polynomial.X ^ 2
  | m + 2 => (6 * Polynomial.X + 8 * Polynomial.X ^ 2) * branchPowerSumPoly (m + 1) +
      Polynomial.X * branchPowerSumPoly m

@[simp] theorem branchPowerSumPoly_zero : branchPowerSumPoly 0 = 2 := by
  rw [branchPowerSumPoly]
@[simp] theorem branchPowerSumPoly_one :
    branchPowerSumPoly 1 = 6 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
  rw [branchPowerSumPoly]
@[simp] theorem branchPowerSumPoly_succ_succ (m : ℕ) : branchPowerSumPoly (m + 2) =
    (6 * Polynomial.X + 8 * Polynomial.X ^ 2) * branchPowerSumPoly (m + 1) +
      Polynomial.X * branchPowerSumPoly m := by
  rw [branchPowerSumPoly]

theorem aeval_branchPowerSumPoly {R : Type*} [CommRing R] [Algebra ℤ R] {y₀ y₁ u : R}
    (hsum : y₀ + y₁ = 6 * u + 8 * u ^ 2) (hprod : y₀ * y₁ = -u) (m : ℕ) :
    Polynomial.aeval u (branchPowerSumPoly m) = y₀ ^ m + y₁ ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih => match m with
    | 0 => rw [branchPowerSumPoly_zero, map_ofNat, pow_zero, pow_zero]; norm_num
    | 1 =>
      rw [branchPowerSumPoly_one, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_X,
        map_ofNat, map_ofNat]; simpa using hsum.symm
    | k + 2 =>
      rw [branchPowerSumPoly_succ_succ, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
        map_pow, Polynomial.aeval_X, map_ofNat, map_ofNat, ih (k + 1) (by omega), ih k (by omega)]
      linear_combination (y₀ ^ (k + 1) + y₁ ^ (k + 1)) * hsum.symm -
        (y₀ ^ k + y₁ ^ k) * hprod.symm

theorem aeval_u2SeriesInt_branchPowerSumPoly (m : ℕ) :
    Polynomial.aeval u2SeriesInt (branchPowerSumPoly m) = y0SeriesInt ^ m + y1SeriesInt ^ m :=
  aeval_branchPowerSumPoly y0SeriesInt_add_y1SeriesInt y0SeriesInt_mul_y1SeriesInt m

theorem X_dvd_branchPowerSumPoly {m : ℕ} (hm : 1 ≤ m) : Polynomial.X ∣ branchPowerSumPoly m := by
  rcases m with _ | _ | k
  · omega
  · exact ⟨6 + 8 * Polynomial.X, by simp; ring⟩
  · exact dvd_add (dvd_mul_of_dvd_left ⟨6 + 8 * Polynomial.X, by ring⟩ _) (dvd_mul_right _ _)

private lemma expand_two_injective {R : Type*} [CommRing R] : Function.Injective
    (PowerSeries.expand 2 two_ne_zero : PowerSeries R →ₐ[R] PowerSeries R) := fun _ _ h ↦ by
  ext n; simpa [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (2 * n)) h

private lemma two_mul_expand_U2Series {R : Type*} [CommRing R] (g : PowerSeries R) :
    2 * PowerSeries.expand 2 two_ne_zero (U2Series g) = g + g.subst (-PowerSeries.X) := by
  ext n; rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_expand, map_add, coeff_subst_neg_X]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ two_pos, coeff_U2Series, Even.neg_one_pow ⟨k, by ring⟩]
    ring
  · rw [(Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ h ⟨k, by omega⟩).neg_one_pow]; ring

private lemma aeval_ringHom_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]
    (φ : PowerSeries R →+* PowerSeries S)
    (hC : ∀ a : ℤ, φ (PowerSeries.C (a : R)) = PowerSeries.C (a : S))
    (p : Polynomial ℤ) (u : PowerSeries R) :
    φ (Polynomial.aeval u p) = Polynomial.aeval (φ u) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    rw [IsScalarTower.algebraMap_apply ℤ R (PowerSeries R),
      IsScalarTower.algebraMap_apply ℤ S (PowerSeries S),
      PowerSeries.algebraMap_eq, PowerSeries.algebraMap_eq, eq_intCast, eq_intCast, hC a]

private lemma hasSubst_neg_X {R : Type*} [CommRing R] :
    PowerSeries.HasSubst (-PowerSeries.X : PowerSeries R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

private lemma uSeriesInt_subst_neg_X : uSeriesInt.subst (-PowerSeries.X) = 8 * y1SeriesInt := by
  rw [y1SeriesInt_def, s1SeriesInt_def, uSeriesInt_def,
    show (64 : PowerSeries ℤ) = PowerSeries.C 64 from (map_ofNat PowerSeries.C 64).symm,
    PowerSeries.subst_mul hasSubst_neg_X, PowerSeries.subst_C]; simp only [map_ofNat]; ring

/-- Monomial master `U₂` identity in `ℤ⟦q⟧`. -/
theorem U2_Tcal_t_u_pow (k : ℕ) :
    16 * (1 + uSeriesInt) * U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ k) =
      TcalSeriesInt * (8 ^ k * Polynomial.aeval uSeriesInt
        (branchPowerSumPoly (k + 1) + Polynomial.X * branchPowerSumPoly k)) := by
  apply expand_two_injective
  let exp2 : PowerSeries ℤ →+* PowerSeries ℤ :=
    (PowerSeries.expand 2 two_ne_zero : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ).toRingHom
  have hC : ∀ a : ℤ, exp2 (PowerSeries.C a) = PowerSeries.C a := fun a ↦ by simp [exp2]
  have heL : PowerSeries.expand 2 two_ne_zero
      (16 * (1 + uSeriesInt) * U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ k)) =
      8 * (1 + u2SeriesInt) * (2 * PowerSeries.expand 2 two_ne_zero
        (U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ k))) := by
    simp only [map_mul, map_add, map_one, map_ofNat, u2SeriesInt_def]; ring
  have heR : PowerSeries.expand 2 two_ne_zero
      (TcalSeriesInt * (8 ^ k * Polynomial.aeval uSeriesInt
        (branchPowerSumPoly (k + 1) + Polynomial.X * branchPowerSumPoly k))) =
      Tcal2SeriesInt * (8 ^ k * (y0SeriesInt ^ (k + 1) + y1SeriesInt ^ (k + 1) +
        u2SeriesInt * (y0SeriesInt ^ k + y1SeriesInt ^ k))) := by
    simp only [map_mul, map_pow, map_ofNat, map_add, Tcal2SeriesInt_def]
    change _ * (8 ^ k * (exp2 _ + exp2 _ * exp2 _)) = _
    rw [aeval_ringHom_map exp2 hC, aeval_ringHom_map exp2 hC, aeval_ringHom_map exp2 hC]
    simp only [exp2, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Polynomial.aeval_X,
      ← u2SeriesInt_def, aeval_u2SeriesInt_branchPowerSumPoly]
  rw [heL, heR, two_mul_expand_U2Series]
  set g := TcalSeriesInt * tSeriesInt * uSeriesInt ^ k
  have hg1 : g.subst (-PowerSeries.X) = 8 ^ k * Tcal1SeriesInt * s1SeriesInt * y1SeriesInt ^ k := by
    dsimp [g]; rw [PowerSeries.subst_mul hasSubst_neg_X, PowerSeries.subst_mul hasSubst_neg_X,
      PowerSeries.subst_pow hasSubst_neg_X, uSeriesInt_subst_neg_X, mul_pow,
      ← Tcal1SeriesInt_def, ← s1SeriesInt_def]; ring
  have hg0 : g = 8 ^ k * Tcal0SeriesInt * s0SeriesInt * y0SeriesInt ^ k := by
    dsimp [g]; rw [show uSeriesInt = 8 * y0SeriesInt by
      rw [y0SeriesInt_def, s0SeriesInt_def, uSeriesInt_def]; ring,
      mul_pow, ← Tcal0SeriesInt_def, ← s0SeriesInt_def]; ring
  rw [hg1, hg0]
  calc 8 * (1 + u2SeriesInt) * (8 ^ k * Tcal0SeriesInt * s0SeriesInt * y0SeriesInt ^ k +
          8 ^ k * Tcal1SeriesInt * s1SeriesInt * y1SeriesInt ^ k)
      = 8 ^ k * (((1 + u2SeriesInt) * Tcal0SeriesInt) * (8 * s0SeriesInt) * y0SeriesInt ^ k +
          ((1 + u2SeriesInt) * Tcal1SeriesInt) * (8 * s1SeriesInt) * y1SeriesInt ^ k) := by ring
    _ = Tcal2SeriesInt * (8 ^ k * ((y0SeriesInt - y0SeriesInt * y1SeriesInt) * y0SeriesInt ^ k +
          (y1SeriesInt - y0SeriesInt * y1SeriesInt) * y1SeriesInt ^ k)) := by
        rw [Tcal0_branch_eq, Tcal1_branch_eq, ← y0SeriesInt_def, ← y1SeriesInt_def]; ring
    _ = _ := by rw [y0SeriesInt_mul_y1SeriesInt]; ring

private noncomputable def branchContractionPoly (k : ℕ) : Polynomial ℤ :=
  (branchPowerSumPoly (k + 1) + Polynomial.X * branchPowerSumPoly k).divX

private lemma X_mul_branchContractionPoly (k : ℕ) : Polynomial.X * branchContractionPoly k =
    branchPowerSumPoly (k + 1) + Polynomial.X * branchPowerSumPoly k := by
  have hc0 : (branchPowerSumPoly (k + 1) + Polynomial.X * branchPowerSumPoly k).coeff 0 = 0 := by
    rw [Polynomial.coeff_add, Polynomial.X_dvd_iff.mp (X_dvd_branchPowerSumPoly (m := k + 1)
      (by omega)), zero_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  have h := Polynomial.X_mul_divX_add
    (branchPowerSumPoly (k + 1) + Polynomial.X * branchPowerSumPoly k)
  rwa [hc0, map_zero, add_zero] at h

private noncomputable def invOneAddUSeriesInt : PowerSeries ℤ :=
  ((isUnit_one_add_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

private lemma U2_Tcal_t_zero : U2Series (TcalSeriesInt * tSeriesInt) =
    32 * TcalSeriesInt * tSeriesInt := by
  have h := U2_Tcal_t_u_pow 0
  simp only [pow_zero, mul_one, zero_add, branchPowerSumPoly_one, branchPowerSumPoly_zero,
    map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat] at h
  refine mul_left_cancel₀ (fun h0 ↦ by
    have h0' := congrArg (PowerSeries.coeff 0) h0
    simp [PowerSeries.coeff_ofNat_mul] at h0' : (16 : PowerSeries ℤ) * (1 + uSeriesInt) ≠ 0) ?_
  calc 16 * (1 + uSeriesInt) * U2Series (TcalSeriesInt * tSeriesInt)
      = TcalSeriesInt * (1 * (6 * uSeriesInt + 8 * uSeriesInt ^ 2 + uSeriesInt * 2)) := h
    _ = 16 * (1 + uSeriesInt) * (32 * TcalSeriesInt * tSeriesInt) := by rw [uSeriesInt_def]; ring

private lemma U2_Tcal_t_u_pow_succ (m : ℕ) :
    U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ (m + 1)) =
      32 * TcalSeriesInt * tSeriesInt * invOneAddUSeriesInt *
        (8 ^ m * Polynomial.aeval uSeriesInt (branchContractionPoly (m + 1))) := by
  have h := U2_Tcal_t_u_pow (m + 1)
  rw [← X_mul_branchContractionPoly (m + 1), map_mul, Polynomial.aeval_X] at h
  have h16 : (16 : PowerSeries ℤ) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 0) h0
    rw [show (16 : PowerSeries ℤ) = PowerSeries.C 16 from (map_ofNat PowerSeries.C 16).symm,
      PowerSeries.coeff_C] at hc; norm_num at hc
  have hdiv : (1 + uSeriesInt) * U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ (m + 1)) =
      32 * TcalSeriesInt * tSeriesInt *
        (8 ^ m * Polynomial.aeval uSeriesInt (branchContractionPoly (m + 1))) :=
    mul_left_cancel₀ h16 <| by rw [← mul_assoc, h, uSeriesInt_def, pow_succ']; ring
  calc U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ (m + 1))
      = invOneAddUSeriesInt * ((1 + uSeriesInt) *
          U2Series (TcalSeriesInt * tSeriesInt * uSeriesInt ^ (m + 1))) := by
        rw [← mul_assoc, invOneAddUSeriesInt, mul_comm _ (1 + uSeriesInt),
          isUnit_one_add_uSeriesInt.mul_val_inv, one_mul]
    _ = _ := by rw [hdiv]; ring

/-! #### `2`-Adic Formal Family `F_f` and Theorem 7.1 -/

/-- Image of the Hauptmodul `q`-series `t` in `ℤ₂⟦q⟧`. -/
noncomputable def tSeriesPadic : PowerSeries ℤ_[2] :=
  PowerSeries.map (Int.castRingHom ℤ_[2]) tSeriesInt
/-- Image of the rescaled Hauptmodul `q`-series `u = 64 t` in `ℤ₂⟦q⟧`. -/
noncomputable def uSeriesPadic : PowerSeries ℤ_[2] :=
  PowerSeries.map (Int.castRingHom ℤ_[2]) uSeriesInt
/-- Image of the weight-six modular form `q`-series `T = H⁴ J` in `ℤ₂⟦q⟧`. -/
noncomputable def TcalSeriesPadic : PowerSeries ℤ_[2] :=
  PowerSeries.map (Int.castRingHom ℤ_[2]) TcalSeriesInt

theorem tSeriesPadic_def : tSeriesPadic = PowerSeries.map (Int.castRingHom ℤ_[2]) tSeriesInt := by
  rw [tSeriesPadic]
theorem uSeriesPadic_def : uSeriesPadic = PowerSeries.map (Int.castRingHom ℤ_[2]) uSeriesInt := by
  rw [uSeriesPadic]
theorem TcalSeriesPadic_def :
    TcalSeriesPadic = PowerSeries.map (Int.castRingHom ℤ_[2]) TcalSeriesInt := by
  rw [TcalSeriesPadic]

private lemma constantCoeff_uSeriesPadic : PowerSeries.constantCoeff uSeriesPadic = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [uSeriesPadic_def]
private lemma hasSubst_uSeriesPadic : PowerSeries.HasSubst uSeriesPadic :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_uSeriesPadic

/-- The `2`-adic packet family `F_f = T t f(u) ∈ ℤ₂⟦q⟧` for `f ∈ ℤ₂⟦z⟧` (`\label{eq:Ff}`). -/
noncomputable def FcalSeriesPadic (f : PowerSeries ℤ_[2]) : PowerSeries ℤ_[2] :=
  TcalSeriesPadic * tSeriesPadic * f.subst uSeriesPadic

theorem FcalSeriesPadic_def (f : PowerSeries ℤ_[2]) :
    FcalSeriesPadic f = TcalSeriesPadic * tSeriesPadic * f.subst uSeriesPadic := by
  rw [FcalSeriesPadic]

/-- The `ℤ₂`-submodule `T t ℤ₂⟦u⟧ ⊆ ℤ₂⟦q⟧`. -/
noncomputable def FcalSubmodulePadic : Submodule ℤ_[2] (PowerSeries ℤ_[2]) where
  carrier := Set.range FcalSeriesPadic
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, by
    simp only [FcalSeriesPadic_def, PowerSeries.subst_add hasSubst_uSeriesPadic, mul_add]⟩
  zero_mem' := ⟨0, by rw [FcalSeriesPadic_def, ← PowerSeries.coe_substAlgHom hasSubst_uSeriesPadic,
    map_zero, mul_zero]⟩
  smul_mem' := by rintro c _ ⟨f, rfl⟩; exact ⟨c • f, by
    simp only [FcalSeriesPadic_def, PowerSeries.subst_smul hasSubst_uSeriesPadic, mul_smul_comm]⟩

theorem mem_FcalSubmodulePadic_iff (F : PowerSeries ℤ_[2]) :
    F ∈ FcalSubmodulePadic ↔ ∃ f : PowerSeries ℤ_[2], FcalSeriesPadic f = F := by
  rw [FcalSubmodulePadic]; rfl

/-- The `2`-adic master formula (`\label{eq:U2-master}`) on `ℤ₂⟦x⟧`. -/
theorem U2_FcalSeriesPadic_master (f : PowerSeries ℤ_[2]) :
    16 * (1 + PowerSeries.expand 2 two_ne_zero uSeriesPadic) *
        PowerSeries.expand 2 two_ne_zero (U2Series (FcalSeriesPadic f)) =
      PowerSeries.expand 2 two_ne_zero TcalSeriesPadic *
        ((PowerSeries.map (Int.castRingHom ℤ_[2]) y0SeriesInt +
            PowerSeries.expand 2 two_ne_zero uSeriesPadic) *
          f.subst (8 * PowerSeries.map (Int.castRingHom ℤ_[2]) y0SeriesInt) +
         (PowerSeries.map (Int.castRingHom ℤ_[2]) y1SeriesInt +
            PowerSeries.expand 2 two_ne_zero uSeriesPadic) *
          f.subst (8 * PowerSeries.map (Int.castRingHom ℤ_[2]) y1SeriesInt)) := by
  let ι : ℤ →+* ℤ_[2] := Int.castRingHom ℤ_[2]
  let m : PowerSeries ℤ →+* PowerSeries ℤ_[2] := PowerSeries.map ι
  rw [show (16 : PowerSeries ℤ_[2]) * (1 + PowerSeries.expand 2 two_ne_zero uSeriesPadic) *
      PowerSeries.expand 2 two_ne_zero (U2Series (FcalSeriesPadic f)) =
      8 * (1 + PowerSeries.expand 2 two_ne_zero uSeriesPadic) *
        (2 * PowerSeries.expand 2 two_ne_zero (U2Series (FcalSeriesPadic f))) by ring,
    two_mul_expand_U2Series]
  have hy0s : uSeriesPadic = 8 * m y0SeriesInt := by
    rw [uSeriesPadic_def, y0SeriesInt_def, s0SeriesInt_def, uSeriesInt_def]
    simp only [map_mul, map_ofNat]; ring
  have hy1s : (uSeriesPadic.subst (-PowerSeries.X) : PowerSeries ℤ_[2]) = 8 * m y1SeriesInt := by
    rw [uSeriesPadic_def, map_subst_neg_X, uSeriesInt_subst_neg_X]
    dsimp [m, ι]; simp only [map_mul, map_ofNat]
  have hF1 : (FcalSeriesPadic f).subst (-PowerSeries.X) =
      m Tcal1SeriesInt * m s1SeriesInt * f.subst (8 * m y1SeriesInt) := by
    rw [FcalSeriesPadic_def, PowerSeries.subst_mul hasSubst_neg_X,
      PowerSeries.subst_mul hasSubst_neg_X, TcalSeriesPadic_def, tSeriesPadic_def,
      map_subst_neg_X, map_subst_neg_X, ← Tcal1SeriesInt_def, ← s1SeriesInt_def,
      PowerSeries.subst_comp_subst_apply hasSubst_uSeriesPadic hasSubst_neg_X, hy1s]
  have hF0 : FcalSeriesPadic f =
      m Tcal0SeriesInt * m s0SeriesInt * f.subst (8 * m y0SeriesInt) := by
    rw [FcalSeriesPadic_def, hy0s, TcalSeriesPadic_def, tSeriesPadic_def,
      Tcal0SeriesInt_def, s0SeriesInt_def]
  have hTb0 : (1 + m u2SeriesInt) * m Tcal0SeriesInt = m Tcal2SeriesInt * (1 - m y1SeriesInt) := by
    simpa [map_add, map_sub, map_one] using congrArg m Tcal0_branch_eq
  have hTb1 : (1 + m u2SeriesInt) * m Tcal1SeriesInt = m Tcal2SeriesInt * (1 - m y0SeriesInt) := by
    simpa [map_add, map_sub, map_one] using congrArg m Tcal1_branch_eq
  have hy01 : m y0SeriesInt * m y1SeriesInt = -m u2SeriesInt := by
    simpa [map_mul, map_neg] using congrArg m y0SeriesInt_mul_y1SeriesInt
  have h8s0 : 8 * m s0SeriesInt = m y0SeriesInt := by
    rw [y0SeriesInt_def]; simp [map_mul, map_ofNat]
  have h8s1 : 8 * m s1SeriesInt = m y1SeriesInt := by
    rw [y1SeriesInt_def]; simp [map_mul, map_ofNat]
  rw [show PowerSeries.expand 2 two_ne_zero uSeriesPadic = m u2SeriesInt by
      rw [uSeriesPadic_def, u2SeriesInt_def, PowerSeries.map_expand],
    show PowerSeries.expand 2 two_ne_zero TcalSeriesPadic = m Tcal2SeriesInt by
      rw [TcalSeriesPadic_def, Tcal2SeriesInt_def, PowerSeries.map_expand], hF1, hF0]
  calc 8 * (1 + m u2SeriesInt) * (m Tcal0SeriesInt * m s0SeriesInt * f.subst (8 * m y0SeriesInt) +
          m Tcal1SeriesInt * m s1SeriesInt * f.subst (8 * m y1SeriesInt))
      = ((1 + m u2SeriesInt) * m Tcal0SeriesInt) * (8 * m s0SeriesInt) *
            f.subst (8 * m y0SeriesInt) + ((1 + m u2SeriesInt) * m Tcal1SeriesInt) *
            (8 * m s1SeriesInt) * f.subst (8 * m y1SeriesInt) := by ring
    _ = m Tcal2SeriesInt * ((m y0SeriesInt - m y0SeriesInt * m y1SeriesInt) *
            f.subst (8 * m y0SeriesInt) + (m y1SeriesInt - m y0SeriesInt * m y1SeriesInt) *
            f.subst (8 * m y1SeriesInt)) := by rw [hTb0, hTb1, h8s0, h8s1]; ring
    _ = _ := by rw [hy01]; ring

private lemma summable_padic_eight_pow (a : ℕ → ℤ_[2]) :
    Summable fun m : ℕ ↦ a m * (8 : ℤ_[2]) ^ m := by
  refine (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 8 : ℝ) < 1)).of_norm_bounded fun m ↦ ?_
  have h8 : ‖(8 : ℤ_[2]) ^ m‖ = (1 / 8 : ℝ) ^ m := by
    rw [show (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 by norm_num, ← pow_mul, PadicInt.norm_p_pow,
      zpow_neg, zpow_natCast, pow_mul, one_div, inv_pow]; norm_num
  calc ‖a m * (8 : ℤ_[2]) ^ m‖ ≤ ‖a m‖ * ‖(8 : ℤ_[2]) ^ m‖ := norm_mul_le _ _
    _ ≤ 1 * (1 / 8 : ℝ) ^ m := mul_le_mul (PadicInt.norm_le_one _) h8.le (norm_nonneg _) zero_le_one
    _ = (1 / 8 : ℝ) ^ m := one_mul _

private lemma tsum_finset_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [T2Space E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) (g : ι → ℕ → E)
    (hg : ∀ i ∈ s, Summable (g i)) : (∑ i ∈ s, ∑' m : ℕ, g i m) = ∑' m : ℕ, ∑ i ∈ s, g i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ← (hg a (Finset.mem_insert_self a s)).tsum_add
        (summable_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]
    exact tsum_congr fun m ↦ (Finset.sum_insert (f := fun i ↦ g i m) ha).symm

private lemma isUnit_one_add_X_padic : IsUnit (1 + PowerSeries.X : PowerSeries ℤ_[2]) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- Multiplicative inverse of `1 + X` in `ℤ₂⟦X⟧`. -/
noncomputable def invOneAddXPadic : PowerSeries ℤ_[2] :=
  ((isUnit_one_add_X_padic.unit⁻¹ : (PowerSeries ℤ_[2])ˣ) : PowerSeries ℤ_[2])

private lemma subst_inv_eq {R : Type*} [CommRing R] {b a v : PowerSeries R}
    (hb : PowerSeries.HasSubst b) (ha : a * v = 1) {w : PowerSeries R}
    (hw : a.subst b * w = 1) : v.subst b = w := by
  have h1 := congrArg (PowerSeries.substAlgHom hb) ha
  simp only [map_mul, map_one, PowerSeries.coe_substAlgHom] at h1
  calc v.subst b = (w * a.subst b) * v.subst b := by rw [mul_comm w, hw, one_mul]
    _ = w := by rw [mul_assoc, h1, mul_one]

private lemma invOneAddXPadic_subst : invOneAddXPadic.subst uSeriesPadic =
    PowerSeries.map (Int.castRingHom ℤ_[2]) invOneAddUSeriesInt := by
  refine subst_inv_eq hasSubst_uSeriesPadic isUnit_one_add_X_padic.mul_val_inv ?_
  have h2 := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2]))
    isUnit_one_add_uSeriesInt.mul_val_inv
  rw [map_mul, map_add, map_one, ← uSeriesPadic_def] at h2
  have h1s : (1 + PowerSeries.X : PowerSeries ℤ_[2]).subst uSeriesPadic = 1 + uSeriesPadic := by
    rw [← PowerSeries.coe_substAlgHom hasSubst_uSeriesPadic, map_add, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hasSubst_uSeriesPadic]
  rwa [h1s]

private noncomputable def contractedPolySeriesPadic (f : PowerSeries ℤ_[2]) : PowerSeries ℤ_[2] :=
  PowerSeries.mk fun d ↦
    ∑' m : ℕ, f.coeff (m + 1) * ((branchContractionPoly (m + 1)).coeff d : ℤ_[2]) * (8 : ℤ_[2]) ^ m

/-- Explicit contracted `2`-adic series `g` satisfying `U₂(F_f) = 2⁵ • F_g`. -/
noncomputable def contractedSeriesPadic (f : PowerSeries ℤ_[2]) : PowerSeries ℤ_[2] :=
  PowerSeries.C (f.coeff 0) + contractedPolySeriesPadic f * invOneAddXPadic

private lemma coeff_mul_range {R : Type*} [CommSemiring R] (A B : PowerSeries R) (N : ℕ) :
    (A * B).coeff N = ∑ i ∈ Finset.range (N + 1), A.coeff i * B.coeff (N - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ A.coeff i * B.coeff j)]

private lemma coeff_uSeriesPadic_pow_eq_zero {d N : ℕ} (hd : N < d) :
    (uSeriesPadic ^ d).coeff N = 0 :=
  PowerSeries.coeff_of_lt_order N (lt_of_lt_of_le (Nat.cast_lt.mpr hd)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d constantCoeff_uSeriesPadic))

private lemma coeff_subst_uSeriesPadic (g : PowerSeries ℤ_[2]) (j : ℕ) :
    PowerSeries.coeff j (g.subst uSeriesPadic) =
      ∑ d ∈ Finset.range (j + 1), g.coeff d * (uSeriesPadic ^ d).coeff j := by
  rw [PowerSeries.coeff_subst' hasSubst_uSeriesPadic,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) fun d hd ↦ by
      simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hd ⊢
      by_contra hnd; apply hd
      rw [smul_eq_mul, coeff_uSeriesPadic_pow_eq_zero (not_lt.mp hnd), mul_zero]]
  rfl

private lemma coeff_aeval_uSeriesPadic (p : Polynomial ℤ) (N : ℕ) :
    (Polynomial.aeval uSeriesPadic p).coeff N =
      ∑ d ∈ Finset.range (N + 1), (p.coeff d : ℤ_[2]) * (uSeriesPadic ^ d).coeff N := by
  let M := max (p.natDegree + 1) (N + 1)
  have hp := Polynomial.as_sum_range_C_mul_X_pow' p (n := M) (by omega)
  have hae : Polynomial.aeval uSeriesPadic p =
      ∑ d ∈ Finset.range M, PowerSeries.C (p.coeff d : ℤ_[2]) * uSeriesPadic ^ d := by
    conv_lhs => rw [hp]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [IsScalarTower.algebraMap_apply ℤ ℤ_[2] (PowerSeries ℤ_[2]), PowerSeries.algebraMap_eq,
        eq_intCast]
  rw [hae, map_sum]; simp only [PowerSeries.coeff_C_mul]
  refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hnd ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hnd
  rw [coeff_uSeriesPadic_pow_eq_zero (by omega), mul_zero]

private lemma coeff_subst_contractedPolySeriesPadic (f : PowerSeries ℤ_[2]) (j : ℕ) :
    PowerSeries.coeff j ((contractedPolySeriesPadic f).subst uSeriesPadic) =
      ∑' m : ℕ, f.coeff (m + 1) * (Polynomial.aeval uSeriesPadic
        (branchContractionPoly (m + 1))).coeff j * (8 : ℤ_[2]) ^ m := by
  rw [coeff_subst_uSeriesPadic]; simp only [contractedPolySeriesPadic, PowerSeries.coeff_mk]
  have hsum : ∀ d ∈ Finset.range (j + 1), (∑' m : ℕ, f.coeff (m + 1) *
        ((branchContractionPoly (m + 1)).coeff d : ℤ_[2]) * (8 : ℤ_[2]) ^ m) *
        (uSeriesPadic ^ d).coeff j = ∑' m : ℕ, (f.coeff (m + 1) *
          ((branchContractionPoly (m + 1)).coeff d : ℤ_[2]) *
          (uSeriesPadic ^ d).coeff j * (8 : ℤ_[2]) ^ m) := fun d _ ↦ by
    rw [← (summable_padic_eight_pow fun m ↦ f.coeff (m + 1) *
      ((branchContractionPoly (m + 1)).coeff d : ℤ_[2])).tsum_mul_right]
    exact tsum_congr fun m ↦ by ring
  rw [Finset.sum_congr rfl hsum, tsum_finset_sum _ _ fun d _ ↦ summable_padic_eight_pow fun m ↦
    f.coeff (m + 1) * ((branchContractionPoly (m + 1)).coeff d : ℤ_[2]) *
      (uSeriesPadic ^ d).coeff j]
  refine tsum_congr fun m ↦ ?_; rw [coeff_aeval_uSeriesPadic, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

private lemma coeff_mul_subst_uSeriesPadic (A f : PowerSeries ℤ_[2]) (N : ℕ) :
    (A * f.subst uSeriesPadic).coeff N =
      ∑ k ∈ Finset.range (N + 1), f.coeff k * (A * uSeriesPadic ^ k).coeff N := by
  rw [coeff_mul_range]
  calc ∑ i ∈ Finset.range (N + 1), A.coeff i * PowerSeries.coeff (N - i) (f.subst uSeriesPadic)
      = ∑ i ∈ Finset.range (N + 1), A.coeff i *
          ∑ k ∈ Finset.range (N + 1), f.coeff k * (uSeriesPadic ^ k).coeff (N - i) :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (A.coeff i * ·) <| by
          rw [coeff_subst_uSeriesPadic]
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le N i)))
            fun k hk hnk ↦ ?_
          rw [Finset.mem_range] at hk hnk
          rw [coeff_uSeriesPadic_pow_eq_zero (by omega), mul_zero]
    _ = ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
          f.coeff k * (A.coeff i * (uSeriesPadic ^ k).coeff (N - i)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, coeff_mul_range]

private lemma coeff_contraction_succ (m N : ℕ) :
    (32 * (TcalSeriesPadic * tSeriesPadic *
        PowerSeries.map (Int.castRingHom ℤ_[2]) invOneAddUSeriesInt) *
      ((8 : PowerSeries ℤ_[2]) ^ m *
        Polynomial.aeval uSeriesPadic (branchContractionPoly (m + 1)))).coeff N =
      (TcalSeriesPadic * tSeriesPadic * uSeriesPadic ^ (m + 1)).coeff (2 * N) := by
  have hm := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2])) (U2_Tcal_t_u_pow_succ m)
  rw [← U2Series_map, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow,
    map_pow, map_ofNat, map_ofNat, aeval_ringHom_map (PowerSeries.map (Int.castRingHom ℤ_[2]))
      (fun a ↦ by simp)] at hm
  have hN := congrArg (PowerSeries.coeff N) hm; rw [coeff_U2Series] at hN
  simpa [TcalSeriesPadic_def, tSeriesPadic_def, uSeriesPadic_def, map_ofNat, mul_assoc] using
    hN.symm

/-- **Theorem 7.1a (`\label{eq:U2-contraction}`)**: explicit `U₂(F_f) = 2⁵ • F_g`. -/
theorem U2_FcalSeriesPadic_eq (f : PowerSeries ℤ_[2]) :
    U2Series (FcalSeriesPadic f) = (2 : ℤ_[2]) ^ 5 • FcalSeriesPadic (contractedSeriesPadic f) := by
  set W : PowerSeries ℤ_[2] :=
    TcalSeriesPadic * tSeriesPadic * PowerSeries.map (Int.castRingHom ℤ_[2]) invOneAddUSeriesInt
  have hRHS_eq : (2 : ℤ_[2]) ^ 5 • FcalSeriesPadic (contractedSeriesPadic f) =
      32 * TcalSeriesPadic * tSeriesPadic * PowerSeries.C (f.coeff 0) +
        32 * W * (contractedPolySeriesPadic f).subst uSeriesPadic := by
    rw [PowerSeries.smul_eq_C_mul, show (2 : ℤ_[2]) ^ 5 = 32 by norm_num, map_ofNat,
      FcalSeriesPadic_def, contractedSeriesPadic, PowerSeries.subst_add hasSubst_uSeriesPadic,
      PowerSeries.subst_C, PowerSeries.subst_mul hasSubst_uSeriesPadic, invOneAddXPadic_subst]
    change 32 * (TcalSeriesPadic * tSeriesPadic * (PowerSeries.C (f.coeff 0) +
      (contractedPolySeriesPadic f).subst uSeriesPadic *
        PowerSeries.map (Int.castRingHom ℤ_[2]) invOneAddUSeriesInt)) = _; dsimp [W]; ring
  ext N; rw [hRHS_eq, coeff_U2Series, map_add]
  have hpoly : (32 * W * (contractedPolySeriesPadic f).subst uSeriesPadic).coeff N =
      ∑ m ∈ Finset.range (2 * N), f.coeff (m + 1) *
        (TcalSeriesPadic * tSeriesPadic * uSeriesPadic ^ (m + 1)).coeff (2 * N) := by
    rw [coeff_mul_range]
    have hterm : ∀ i ∈ Finset.range (N + 1), (32 * W).coeff i *
          PowerSeries.coeff (N - i) ((contractedPolySeriesPadic f).subst uSeriesPadic) =
        ∑' m : ℕ, (f.coeff (m + 1) * (32 * W).coeff i * (Polynomial.aeval uSeriesPadic
          (branchContractionPoly (m + 1))).coeff (N - i) * (8 : ℤ_[2]) ^ m) := fun i _ ↦ by
      rw [coeff_subst_contractedPolySeriesPadic,
        ← (summable_padic_eight_pow fun m ↦ f.coeff (m + 1) * (Polynomial.aeval uSeriesPadic
          (branchContractionPoly (m + 1))).coeff (N - i)).tsum_mul_left]
      exact tsum_congr fun m ↦ by ring
    rw [Finset.sum_congr rfl hterm, tsum_finset_sum _ _ fun i _ ↦ summable_padic_eight_pow fun m ↦
      f.coeff (m + 1) * (32 * W).coeff i *
        (Polynomial.aeval uSeriesPadic (branchContractionPoly (m + 1))).coeff (N - i)]
    have hmap_succ : ∀ m : ℕ, ∑ i ∈ Finset.range (N + 1), f.coeff (m + 1) * (32 * W).coeff i *
          (Polynomial.aeval uSeriesPadic (branchContractionPoly (m + 1))).coeff (N - i) *
            (8 : ℤ_[2]) ^ m = f.coeff (m + 1) *
          (TcalSeriesPadic * tSeriesPadic * uSeriesPadic ^ (m + 1)).coeff (2 * N) := fun m ↦ by
      rw [← coeff_contraction_succ m N, show 32 * W * ((8 : PowerSeries ℤ_[2]) ^ m *
          Polynomial.aeval uSeriesPadic (branchContractionPoly (m + 1))) =
        ((8 : ℤ_[2]) ^ m : ℤ_[2]) • (32 * W *
          Polynomial.aeval uSeriesPadic (branchContractionPoly (m + 1))) by
        rw [PowerSeries.smul_eq_C_mul]; simp [map_pow, map_ofNat]; ring,
        PowerSeries.coeff_smul, smul_eq_mul, coeff_mul_range, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [tsum_congr hmap_succ, tsum_eq_sum (s := Finset.range (2 * N))]
    intro m hm; rw [Finset.mem_range, not_lt] at hm
    rw [coeff_mul_range, Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_uSeriesPadic_pow_eq_zero (by rw [Finset.mem_range] at hi; omega), mul_zero],
      mul_zero]
  have hz0 : (32 * TcalSeriesPadic * tSeriesPadic * PowerSeries.C (f.coeff 0)).coeff N =
      f.coeff 0 * (TcalSeriesPadic * tSeriesPadic * uSeriesPadic ^ 0).coeff (2 * N) := by
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2])) U2_Tcal_t_zero
    rw [← U2Series_map, map_mul, map_mul, map_mul, map_ofNat] at h0
    have h0N := congrArg (PowerSeries.coeff N) h0; rw [coeff_U2Series] at h0N
    rw [mul_comm (32 * TcalSeriesPadic * tSeriesPadic), PowerSeries.coeff_C_mul,
      TcalSeriesPadic_def, tSeriesPadic_def, ← h0N, pow_zero, mul_one]
  rw [hz0, hpoly, FcalSeriesPadic_def, coeff_mul_subst_uSeriesPadic, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]; ring

/-- **Theorem 7.1a (`\label{eq:U2-contraction}`)**: existential form. -/
theorem U2_FcalSeriesPadic_mem (f : PowerSeries ℤ_[2]) :
    ∃ g : PowerSeries ℤ_[2], U2Series (FcalSeriesPadic f) = (2 : ℤ_[2]) ^ 5 • FcalSeriesPadic g :=
  ⟨contractedSeriesPadic f, U2_FcalSeriesPadic_eq f⟩
/-- **Theorem 7.1a (`\label{eq:U2-contraction}`)**: image inclusion form. -/
theorem U2_image_FcalSeriesPadic_subset :
    U2Series '' Set.range FcalSeriesPadic ⊆ ((2 : ℤ_[2]) ^ 5 • ·) '' Set.range FcalSeriesPadic := by
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩; obtain ⟨g, hg⟩ := U2_FcalSeriesPadic_mem f
  exact ⟨FcalSeriesPadic g, ⟨g, rfl⟩, hg.symm⟩
theorem iterate_U2_FcalSeriesPadic_mem (f : PowerSeries ℤ_[2]) (r : ℕ) :
    ∃ g : PowerSeries ℤ_[2],
      U2Series^[r] (FcalSeriesPadic f) = (2 : ℤ_[2]) ^ (5 * r) • FcalSeriesPadic g := by
  induction r with
  | zero => exact ⟨f, by simp⟩
  | succ r ih =>
    obtain ⟨g, hg⟩ := ih; obtain ⟨g', hg'⟩ := U2_FcalSeriesPadic_mem g; refine ⟨g', ?_⟩
    rw [iterate_succ_apply', hg, U2Series_smul, hg', smul_smul, mul_comm ((2 : ℤ_[2]) ^ (5 * r)),
      ← pow_add, show 5 + 5 * r = 5 * (r + 1) by ring]
/-- **Theorem 7.1b (`\label{eq:U2-valuation}`)**: divisibility form `(2 : ℤ₂)^{5r} ∣ a_f(2^r m)`. -/
theorem dvd_coeff_FcalSeriesPadic (f : PowerSeries ℤ_[2]) {m r : ℕ} (_hm : 1 ≤ m) (_hr : 1 ≤ r) :
    (2 : ℤ_[2]) ^ (5 * r) ∣ (FcalSeriesPadic f).coeff (2 ^ r * m) := by
  obtain ⟨g, hg⟩ := iterate_U2_FcalSeriesPadic_mem f r
  exact ⟨(FcalSeriesPadic g).coeff m, by rw [← coeff_iterate_U2Series, hg, PowerSeries.coeff_smul,
    smul_eq_mul]⟩
/-- **Theorem 7.1b (`\label{eq:U2-valuation}`)**: valuation form `v₂(a_f(2^r m)) ≥ 5 r`. -/
theorem le_emultiplicity_coeff_FcalSeriesPadic (f : PowerSeries ℤ_[2]) {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ((5 * r : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ_[2]) ((FcalSeriesPadic f).coeff (2 ^ r * m)) :=
  pow_dvd_iff_le_emultiplicity.mp (dvd_coeff_FcalSeriesPadic f hm hr)

/-! ### 2. Corollary 7.2: Dyadic Slopes for `C₆ₐ` and `C₆_b` -/

private lemma isUnit_one_sub_X_padic : IsUnit (1 - PowerSeries.X : PowerSeries ℤ_[2]) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp
/-- Multiplicative inverse of `1 - X` in `ℤ₂⟦X⟧`. -/
noncomputable def invOneSubXPadic : PowerSeries ℤ_[2] :=
  ((isUnit_one_sub_X_padic.unit⁻¹ : (PowerSeries ℤ_[2])ˣ) : PowerSeries ℤ_[2])
/-- The `2`-adic generating parameter series `(5 + 22 u + 5 u²) / (1 - u)³` for `C₆ₐ`. -/
noncomputable def f6aPadic : PowerSeries ℤ_[2] :=
  (5 + 22 * PowerSeries.X + 5 * PowerSeries.X ^ 2) * invOneSubXPadic ^ 3
/-- The `2`-adic generating parameter series `(1 - u) / (1 + u)²` for `C₆_b`. -/
noncomputable def f6bPadic : PowerSeries ℤ_[2] := (1 - PowerSeries.X) * invOneAddXPadic ^ 2

theorem f6aPadic_def :
    f6aPadic = (5 + 22 * PowerSeries.X + 5 * PowerSeries.X ^ 2) * invOneSubXPadic ^ 3 := by
  rw [f6aPadic]
theorem f6bPadic_def : f6bPadic = (1 - PowerSeries.X) * invOneAddXPadic ^ 2 := by
  rw [f6bPadic]

private lemma subst_one_sub_X_padic :
    (1 - PowerSeries.X : PowerSeries ℤ_[2]).subst uSeriesPadic = 1 - uSeriesPadic := by
  rw [← PowerSeries.coe_substAlgHom hasSubst_uSeriesPadic, map_sub, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hasSubst_uSeriesPadic]

theorem FcalSeriesPadic_f6aPadic :
    FcalSeriesPadic f6aPadic = PowerSeries.map (Int.castRingHom ℤ_[2]) C6aSeriesInt := by
  let invSubU : PowerSeries ℤ_[2] := PowerSeries.map (Int.castRingHom ℤ_[2])
    ((isUnit_one_sub_uSeriesInt.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hinv : invOneSubXPadic.subst uSeriesPadic = invSubU := by
    refine subst_inv_eq hasSubst_uSeriesPadic isUnit_one_sub_X_padic.mul_val_inv ?_
    have h2 := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2]))
      isUnit_one_sub_uSeriesInt.mul_val_inv
    rwa [map_mul, map_sub, map_one, ← uSeriesPadic_def, ← subst_one_sub_X_padic] at h2
  have hpoly : (5 + 22 * PowerSeries.X + 5 * PowerSeries.X ^ 2 :
      PowerSeries ℤ_[2]).subst uSeriesPadic =
      5 + 22 * uSeriesPadic + 5 * uSeriesPadic ^ 2 := by
    rw [← PowerSeries.coe_substAlgHom hasSubst_uSeriesPadic, map_add, map_add, map_mul, map_mul,
      map_pow, map_ofNat, map_ofNat, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hasSubst_uSeriesPadic]
  rw [FcalSeriesPadic_def, f6aPadic_def, PowerSeries.subst_mul hasSubst_uSeriesPadic,
    PowerSeries.subst_pow hasSubst_uSeriesPadic, hinv, hpoly, C6aSeriesInt_def]
  simp only [TcalSeriesPadic_def, tSeriesPadic_def, uSeriesPadic_def, invSubU, map_mul,
    map_add, map_pow, map_ofNat]; ring

theorem FcalSeriesPadic_f6bPadic :
    FcalSeriesPadic f6bPadic = PowerSeries.map (Int.castRingHom ℤ_[2]) C6bSeriesInt := by
  rw [FcalSeriesPadic_def, f6bPadic_def, PowerSeries.subst_mul hasSubst_uSeriesPadic,
    PowerSeries.subst_pow hasSubst_uSeriesPadic, invOneAddXPadic_subst, subst_one_sub_X_padic,
    C6bSeriesInt_def]
  simp only [TcalSeriesPadic_def, tSeriesPadic_def, uSeriesPadic_def, invOneAddUSeriesInt, map_mul,
    map_sub, map_pow, map_one]; ring

private lemma two_pow_dvd_int_of_padic {k : ℕ} {z : ℤ} (h : (2 : ℤ_[2]) ^ k ∣ (z : ℤ_[2])) :
    (2 : ℤ) ^ k ∣ z := by
  obtain ⟨w, hw⟩ := h
  refine (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := k)).mp ?_
  calc ‖(z : ℤ_[2])‖ = ‖(2 : ℤ_[2]) ^ k‖ * ‖w‖ := by rw [hw, norm_mul]
    _ = (2 : ℝ) ^ (-(k : ℤ)) * ‖w‖ := by
      rw [show (2 : ℤ_[2]) ^ k = ((2 : ℕ) : ℤ_[2]) ^ k by norm_num, PadicInt.norm_p_pow]; norm_num
    _ ≤ (2 : ℝ) ^ (-(k : ℤ)) := mul_le_of_le_one_right (zpow_nonneg (by norm_num) _)
      (PadicInt.norm_le_one w)

/-- **Corollary 7.2 (`\label{cor:dyadic}`, `\label{eq:dyadic}`)**: `2^{5r} ∣ c₆ₐ(2^r m)`. -/
theorem two_pow_dvd_coeff_C6aSeriesInt {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (2 : ℤ) ^ (5 * r) ∣ C6aSeriesInt.coeff (2 ^ r * m) :=
  two_pow_dvd_int_of_padic <| by
    simpa [FcalSeriesPadic_f6aPadic, eq_intCast] using dvd_coeff_FcalSeriesPadic f6aPadic hm hr
/-- **Corollary 7.2 (`\label{cor:dyadic}`, `\label{eq:dyadic}`)**: `2^{5r} ∣ c₆_b(2^r m)`. -/
theorem two_pow_dvd_coeff_C6bSeriesInt {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (2 : ℤ) ^ (5 * r) ∣ C6bSeriesInt.coeff (2 ^ r * m) :=
  two_pow_dvd_int_of_padic <| by
    simpa [FcalSeriesPadic_f6bPadic, eq_intCast] using dvd_coeff_FcalSeriesPadic f6bPadic hm hr
theorem le_emultiplicity_coeff_C6aSeriesInt {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ((5 * r : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) (C6aSeriesInt.coeff (2 ^ r * m)) :=
  pow_dvd_iff_le_emultiplicity.mp (two_pow_dvd_coeff_C6aSeriesInt hm hr)
theorem le_emultiplicity_coeff_C6bSeriesInt {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ((5 * r : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) (C6bSeriesInt.coeff (2 ^ r * m)) :=
  pow_dvd_iff_le_emultiplicity.mp (two_pow_dvd_coeff_C6bSeriesInt hm hr)
theorem le_padicValInt_coeff_C6aSeriesInt {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hne : C6aSeriesInt.coeff (2 ^ r * m) ≠ 0) :
    5 * r ≤ padicValInt 2 (C6aSeriesInt.coeff (2 ^ r * m)) :=
  ((padicValInt_dvd_iff (5 * r) (C6aSeriesInt.coeff (2 ^ r * m))).mp
    (two_pow_dvd_coeff_C6aSeriesInt hm hr)).resolve_left hne
theorem le_padicValInt_coeff_C6bSeriesInt {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hne : C6bSeriesInt.coeff (2 ^ r * m) ≠ 0) :
    5 * r ≤ padicValInt 2 (C6bSeriesInt.coeff (2 ^ r * m)) :=
  ((padicValInt_dvd_iff (5 * r) (C6bSeriesInt.coeff (2 ^ r * m))).mp
    (two_pow_dvd_coeff_C6bSeriesInt hm hr)).resolve_left hne
theorem c6aCoeff_dyadic {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ z : ℤ, c6aCoeff (2 ^ r * m) = z ∧ (2 : ℤ) ^ (5 * r) ∣ z ∧
      ((5 * r : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) z :=
  ⟨C6aSeriesInt.coeff (2 ^ r * m), c6aCoeff_eq_intCast _,
    two_pow_dvd_coeff_C6aSeriesInt hm hr, le_emultiplicity_coeff_C6aSeriesInt hm hr⟩
theorem c6bCoeff_dyadic {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ z : ℤ, c6bCoeff (2 ^ r * m) = z ∧ (2 : ℤ) ^ (5 * r) ∣ z ∧
      ((5 * r : ℕ) : ℕ∞) ≤ emultiplicity (2 : ℤ) z :=
  ⟨C6bSeriesInt.coeff (2 ^ r * m), c6bCoeff_eq_intCast _,
    two_pow_dvd_coeff_C6bSeriesInt hm hr, le_emultiplicity_coeff_C6bSeriesInt hm hr⟩

end

end Papers.arxiv_2607_19427
