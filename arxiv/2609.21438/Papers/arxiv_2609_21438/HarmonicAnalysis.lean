module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.MeasureTheory.Group.Measure

/-!
# Harmonic Analysis on the Positive Rationals and the Infinite Torus

Formalization of Subsection 7.1 of J. Fransson and A. P. Sowa,
*Entanglement-Inducing Quantum Markov Processes* (`arXiv:2609.21438v1`), together with the
Fourier-dual Hardy representation.

## Main declarations

`PosRat`, `InfiniteTorus`, `haarTorus`, `pnatToPosRat`, `primeToPosRat`, `posRatEquivFinsuppInt`,
`posRatEquivDualTorus`, `ratChar`, `pnatChar`, `torusOfAngles`, `ratChar_torusOfAngles`,
`pnatChar_torusOfAngles`, `not_memℓp_ratChar_eval`, `integral_ratChar_eq_ite`,
`integral_conj_ratChar_mul`, `fourierTransform`, `mulShift`, `fourierTransform_mulShift_ae`,
`torusTranslate`, `fourierCoeff_translate_right`, `fourierTransform_symm_torusTranslate`,
`erratum_ft_conjugation_sign`, `fockToL2PosRat`, `l2PosRatToFockProj`, `fockToL2`,
`hardySubspace`, `isClosed_hardySubspace`, `fockToHardy`, `hardyProj`,
`hardyProj_fourierTransform`, `fourierCoeff_hardyProj`, `dirichletConvSeq`,
`fourierCoeff_mul_eq_tsum`, `fourierCoeff_mul_of_mem_hardySubspace`,
`mem_hardySubspace_mul_of_memLp4`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2609_21438

/-! ### 1. Positive Rationals $\mathbb{Q}_+$ and Infinite Torus $\mathbb{T}^\omega$ -/

section PositiveRationalsAndTorus

/-- Multiplicative group $\mathbb{Q}_+$ of positive rationals (`CommGroup` from Mathlib). -/
abbrev PosRat := {q : ℚ // 0 < q}
/-- Infinite compact abelian torus $\mathbb{T}^\omega = \prod_{p \in \mathcal{P}} U(1)$. -/
abbrev InfiniteTorus := Nat.Primes → Circle
/-- Normalized Haar probability measure $d\vec{\mu}$ on $\mathbb{T}^\omega$. -/
noncomputable abbrev haarTorus : Measure InfiniteTorus := TauCeti.haarProb InfiniteTorus
theorem haarTorus_univ : haarTorus Set.univ = 1 := measure_univ

/-- Canonical multiplicative embedding $\mathbb{N}^+ \hookrightarrow \mathbb{Q}_+$. -/
def pnatToPosRat : ℕ+ →* PosRat where
  toFun n := ⟨(n : ℚ), Nat.cast_pos.mpr n.pos⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
@[simp] theorem pnatToPosRat_val (n : ℕ+) : (pnatToPosRat n : ℚ) = (n : ℚ) := by rfl
theorem pnatToPosRat_injective : Function.Injective pnatToPosRat := fun _ _ h ↦
  PNat.coe_injective (Nat.cast_injective (congrArg Subtype.val h))

/-- Canonical inclusion of a prime `p : Nat.Primes` into `PosRat`. -/
def primeToPosRat (p : Nat.Primes) : PosRat := ⟨(p : ℚ), Nat.cast_pos.mpr p.prop.pos⟩
@[simp] theorem primeToPosRat_val (p : Nat.Primes) : (primeToPosRat p : ℚ) = (p : ℚ) := by rfl

private def primeValEmb : Nat.Primes ↪ ℕ := ⟨fun p ↦ (p : ℕ), fun _ _ h ↦ Subtype.ext h⟩
private noncomputable def natPrimeExp (n : ℕ) : Nat.Primes →₀ ℤ :=
  Finsupp.comapDomain primeValEmb (n.factorization.mapRange (Nat.cast : ℕ → ℤ) (by simp))
    primeValEmb.injective.injOn
private theorem natPrimeExp_apply (n : ℕ) (p : Nat.Primes) :
    natPrimeExp n p = (n.factorization p : ℤ) := by
  rw [natPrimeExp, Finsupp.comapDomain_apply, Finsupp.mapRange_apply]; rfl
private theorem support_natPrimeExp_map {n : ℕ} (hn : n ≠ 0) :
    (natPrimeExp n).support.map primeValEmb = n.primeFactors := by
  ext p; simp only [Finset.mem_map, Finsupp.mem_support_iff, natPrimeExp_apply, Nat.cast_ne_zero,
    primeValEmb, Nat.mem_primeFactors, ne_eq]
  exact ⟨fun ⟨q, hne, hq⟩ ↦ hq ▸ ⟨q.prop, Nat.dvd_of_factorization_pos hne, hn⟩,
    fun ⟨hp, hdvd, _⟩ ↦ ⟨⟨p, hp⟩, (hp.factorization_pos_of_dvd hn hdvd).ne', rfl⟩⟩
private noncomputable def posRatExp (w : PosRat) : Nat.Primes →₀ ℤ :=
  natPrimeExp w.1.num.natAbs - natPrimeExp w.1.den
private theorem posRat_val_eq_div (w : PosRat) : w.1 = (w.1.num.natAbs : ℚ) / (w.1.den : ℚ) := by
  have hnum : (w.1.num.natAbs : ℤ) = w.1.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr w.2).le
  conv_lhs => rw [← Rat.num_div_den w.1, ← hnum, Int.cast_natCast]

private theorem posRatExp_mul (u v : PosRat) : posRatExp (u * v) = posRatExp u + posRatExp v := by
  have hnz : ∀ w : PosRat, w.1.num.natAbs ≠ 0 :=
    fun w ↦ Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr w.2).ne'
  have hq : ((u * v).1.num.natAbs : ℚ) / (u * v).1.den =
      (u.1.num.natAbs : ℚ) / u.1.den * ((v.1.num.natAbs : ℚ) / v.1.den) := by
    rw [← posRat_val_eq_div (u * v), ← posRat_val_eq_div u, ← posRat_val_eq_div v]; rfl
  have hcross : (u * v).1.num.natAbs * (u.1.den * v.1.den) =
      u.1.num.natAbs * v.1.num.natAbs * (u * v).1.den := Nat.cast_injective (R := ℚ) <| by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr u.1.den_nz, Nat.cast_ne_zero.mpr v.1.den_nz,
      Nat.cast_ne_zero.mpr (u * v).1.den_nz] at hq
    linear_combination hq
  have hmul : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → natPrimeExp (x * y) = natPrimeExp x + natPrimeExp y :=
    fun hx hy ↦ by ext p; simp [natPrimeExp_apply, Nat.factorization_mul hx hy]
  have hexp := congrArg natPrimeExp hcross
  rw [hmul (hnz (u * v)) (mul_ne_zero u.1.den_nz v.1.den_nz), hmul u.1.den_nz v.1.den_nz,
    hmul (mul_ne_zero (hnz u) (hnz v)) (u * v).1.den_nz, hmul (hnz u) (hnz v)] at hexp
  ext p
  have hp := congrArg (fun g : Nat.Primes →₀ ℤ ↦ g p) hexp
  simp only [posRatExp, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply] at hp ⊢; omega

private theorem posRatExp_prime (p : Nat.Primes) :
    posRatExp (primeToPosRat p) = Finsupp.single p 1 := by
  classical
  ext q; simp only [posRatExp, Finsupp.coe_sub, Pi.sub_apply, natPrimeExp_apply, primeToPosRat_val,
    Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, Nat.factorization_one, Finsupp.coe_zero,
    Pi.zero_apply, Nat.cast_zero, sub_zero, p.prop.factorization, Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, show (p : ℕ) ≠ (q : ℕ) from fun hc ↦ h (Subtype.ext hc)]

private def finsuppIntToPosRat (e : Nat.Primes →₀ ℤ) : PosRat :=
  e.prod fun p k ↦ primeToPosRat p ^ k
private theorem finsuppIntToPosRat_add (e₁ e₂ : Nat.Primes →₀ ℤ) :
    finsuppIntToPosRat (e₁ + e₂) = finsuppIntToPosRat e₁ * finsuppIntToPosRat e₂ :=
  Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun p a b ↦ zpow_add (primeToPosRat p) a b)
private theorem finsuppIntToPosRat_natPrimeExp {n : ℕ} (hn : n ≠ 0) :
    (finsuppIntToPosRat (natPrimeExp n) : ℚ) = (n : ℚ) := by
  classical
  let valHom : PosRat →* ℚ := ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩
  calc (finsuppIntToPosRat (natPrimeExp n) : ℚ)
      = valHom (∏ p ∈ (natPrimeExp n).support, primeToPosRat p ^ natPrimeExp n p) := rfl
    _ = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) := by
        rw [map_prod, ← support_natPrimeExp_map hn, Finset.prod_map]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        change ((primeToPosRat p ^ natPrimeExp n p : PosRat) : ℚ) = _
        rw [Positive.coe_zpow, primeToPosRat_val, natPrimeExp_apply, zpow_natCast]; rfl
    _ = (n : ℚ) := by
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn,
          Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod]
        exact Finset.prod_congr rfl fun _ _ ↦ (Nat.cast_pow _ _).symm

/-- **Prime-factorization isomorphism**:
$\mathbb{Q}_+ \simeq \bigoplus_{p \in \mathcal{P}} \mathbb{Z}$. -/
noncomputable def posRatEquivFinsuppInt : PosRat ≃* Multiplicative (Nat.Primes →₀ ℤ) where
  toFun w := Multiplicative.ofAdd (posRatExp w)
  invFun e := finsuppIntToPosRat (Multiplicative.toAdd e)
  map_mul' u v := by simp [posRatExp_mul]
  left_inv w := Subtype.ext <| by
    have hsub : finsuppIntToPosRat (posRatExp w) =
        finsuppIntToPosRat (natPrimeExp w.1.num.natAbs) /
          finsuppIntToPosRat (natPrimeExp w.1.den) := by
      rw [posRatExp, eq_div_iff_mul_eq', ← finsuppIntToPosRat_add, sub_add_cancel]
    change (finsuppIntToPosRat (posRatExp w) : ℚ) = w.1
    rw [hsub, div_eq_mul_inv]
    change (finsuppIntToPosRat (natPrimeExp w.1.num.natAbs) : ℚ) *
        ((finsuppIntToPosRat (natPrimeExp w.1.den))⁻¹ : PosRat) = w.1
    rw [Positive.coe_inv, ← div_eq_mul_inv,
      finsuppIntToPosRat_natPrimeExp (Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr w.2).ne'),
      finsuppIntToPosRat_natPrimeExp w.1.den_nz, ← posRat_val_eq_div]
  right_inv e := by
    classical
    let hom : PosRat →* Multiplicative (Nat.Primes →₀ ℤ) :=
      ⟨⟨fun w ↦ Multiplicative.ofAdd (posRatExp w),
        show Multiplicative.ofAdd (natPrimeExp 1 - natPrimeExp 1) = Multiplicative.ofAdd 0 by simp⟩,
        fun u v ↦ by simp [posRatExp_mul]⟩
    change Multiplicative.ofAdd (posRatExp (finsuppIntToPosRat (Multiplicative.toAdd e))) =
      Multiplicative.ofAdd (Multiplicative.toAdd e)
    congr 1; induction Multiplicative.toAdd e using Finsupp.induction with
    | zero => exact show natPrimeExp 1 - natPrimeExp 1 = 0 from sub_self _
    | single_add p k g _ _ ih =>
      rw [finsuppIntToPosRat_add, posRatExp_mul, ih,
        show finsuppIntToPosRat (Finsupp.single p k) = primeToPosRat p ^ k by
          simp [finsuppIntToPosRat],
        show posRatExp (primeToPosRat p ^ k) = k • posRatExp (primeToPosRat p) from
          congrArg Multiplicative.toAdd (map_zpow hom (primeToPosRat p) k),
        posRatExp_prime, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem posRatEquivFinsuppInt_apply (w : PosRat) (p : Nat.Primes) :
    Multiplicative.toAdd (posRatEquivFinsuppInt w) p =
      (w.1.num.natAbs.factorization p : ℤ) - (w.1.den.factorization p : ℤ) := by
  change (natPrimeExp w.1.num.natAbs - natPrimeExp w.1.den) p = _; simp [natPrimeExp_apply]
theorem posRatEquivFinsuppInt_symm_apply (e : Multiplicative (Nat.Primes →₀ ℤ)) :
    posRatEquivFinsuppInt.symm e =
      (Multiplicative.toAdd e).prod fun p k ↦ primeToPosRat p ^ k := by rfl
@[simp] theorem posRatEquivFinsuppInt_pnat (n : ℕ+) (p : Nat.Primes) :
    Multiplicative.toAdd (posRatEquivFinsuppInt (pnatToPosRat n)) p =
      ((n : ℕ).factorization p : ℤ) := by rw [posRatEquivFinsuppInt_apply]; simp

/-- **Pontryagin dual isomorphism**:
$\mathbb{Q}_+ \simeq \widehat{\mathbb{T}^\omega}$. -/
noncomputable def posRatEquivDualTorus : PosRat ≃* PontryaginDual InfiniteTorus :=
  let _ : TopologicalSpace (Multiplicative (Nat.Primes →₀ ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Nat.Primes →₀ ℤ)) := ⟨rfl⟩
  posRatEquivFinsuppInt.trans (PontryaginDual.finsuppIntEquivPiCircle Nat.Primes).toMulEquiv

/-- Continuous character on $\mathbb{T}^\omega$ attached to `w : PosRat`. -/
noncomputable def ratChar (w : PosRat) : PontryaginDual InfiniteTorus := posRatEquivDualTorus w
@[simp] theorem ratChar_one : ratChar 1 = 1 := map_one posRatEquivDualTorus
@[simp] theorem ratChar_mul (u v : PosRat) : ratChar (u * v) = ratChar u * ratChar v :=
  map_mul posRatEquivDualTorus u v
@[simp] theorem ratChar_inv (w : PosRat) : ratChar w⁻¹ = (ratChar w)⁻¹ :=
  map_inv posRatEquivDualTorus w
theorem ratChar_injective : Function.Injective ratChar := posRatEquivDualTorus.injective
theorem ratChar_apply (w : PosRat) (z : InfiniteTorus) :
    ratChar w z = (Multiplicative.toAdd (posRatEquivFinsuppInt w)).prod fun p k ↦ z p ^ k := by
  let _ : TopologicalSpace (Multiplicative (Nat.Primes →₀ ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Nat.Primes →₀ ℤ)) := ⟨rfl⟩
  exact PontryaginDual.finsuppIntEquivPiCircle_apply (posRatEquivFinsuppInt w) z
@[simp] theorem ratChar_prime (p : Nat.Primes) (z : InfiniteTorus) :
    ratChar (primeToPosRat p) z = z p := by
  rw [ratChar_apply, show Multiplicative.toAdd (posRatEquivFinsuppInt (primeToPosRat p)) =
    Finsupp.single p 1 from posRatExp_prime p]; simp

/-- Continuous character on $\mathbb{T}^\omega$ attached to `n : ℕ+`. -/
noncomputable def pnatChar (n : ℕ+) : PontryaginDual InfiniteTorus := ratChar (pnatToPosRat n)
theorem pnatChar_def (n : ℕ+) : pnatChar n = ratChar (pnatToPosRat n) := by rfl
@[simp] theorem pnatChar_one : pnatChar 1 = 1 := by rw [pnatChar, map_one, ratChar_one]
@[simp] theorem pnatChar_mul (m n : ℕ+) : pnatChar (m * n) = pnatChar m * pnatChar n := by
  rw [pnatChar, map_mul, ratChar_mul]; rfl

/-- Prime-factorization formula for `(pnatChar n z : ℂ)`. -/
theorem pnatChar_apply (n : ℕ+) (z : InfiniteTorus) :
    (pnatChar n z : ℂ) =
      (n : ℕ).factorization.prod fun p k ↦ if hp : p.Prime then (z ⟨p, hp⟩ : ℂ) ^ k else 1 := by
  classical
  let coeHom : Circle →* ℂ := ⟨⟨Subtype.val, rfl⟩, Circle.coe_mul⟩
  have hexp : Multiplicative.toAdd (posRatEquivFinsuppInt (pnatToPosRat n)) =
      natPrimeExp (n : ℕ) := by ext p; rw [posRatEquivFinsuppInt_pnat, natPrimeExp_apply]
  rw [pnatChar, ratChar_apply, hexp, Finsupp.prod]
  change coeHom (∏ p ∈ (natPrimeExp (n : ℕ)).support, z p ^ natPrimeExp (n : ℕ) p) = _
  rw [map_prod, Nat.prod_factorization_eq_prod_primeFactors, ← support_natPrimeExp_map n.ne_zero,
    Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  change ((z p ^ natPrimeExp (n : ℕ) p : Circle) : ℂ) = _
  rw [natPrimeExp_apply, zpow_natCast, Circle.coe_pow]
  have hp : (⟨(p : ℕ), p.prop⟩ : Nat.Primes) = p := Subtype.ext rfl
  change (z p : ℂ) ^ (n : ℕ).factorization p =
    if hp' : (p : ℕ).Prime then (z ⟨(p : ℕ), hp'⟩ : ℂ) ^ (n : ℕ).factorization p else 1
  simp only [p.prop, ↓reduceDIte, hp]

/-- Angle parameterization $\vec{\mu} \mapsto (e^{2\pi i \mu_p})_{p \in \mathcal{P}}$. -/
noncomputable def torusOfAngles (μ : Nat.Primes → ℝ) : InfiniteTorus :=
  fun p ↦ Circle.exp (2 * Real.pi * μ p)
@[simp] theorem torusOfAngles_apply (μ : Nat.Primes → ℝ) (p : Nat.Primes) :
    torusOfAngles μ p = Circle.exp (2 * Real.pi * μ p) := by rfl

/-- Evaluation of `ratChar w` in angle coordinates: $e^{2\pi i \vec{w} \cdot \vec{\mu}}$. -/
theorem ratChar_torusOfAngles (w : PosRat) (μ : Nat.Primes → ℝ) :
    (ratChar w (torusOfAngles μ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        (Multiplicative.toAdd (posRatEquivFinsuppInt w)).sum
          fun p k ↦ ((k : ℝ) * μ p : ℂ)) := by
  let coeHom : Circle →* ℂ := ⟨⟨Subtype.val, rfl⟩, Circle.coe_mul⟩
  rw [ratChar_apply, Finsupp.prod, Finsupp.sum, Finset.mul_sum, Complex.exp_sum]
  change coeHom (∏ p ∈ _, _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  change ((Circle.exp (2 * Real.pi * μ p) ^ _ : Circle) : ℂ) = _
  rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring

/-- Evaluation of `pnatChar n` in angle coordinates: $e^{2\pi i \vec{n} \cdot \vec{\mu}}$. -/
theorem pnatChar_torusOfAngles (n : ℕ+) (μ : Nat.Primes → ℝ) :
    (pnatChar n (torusOfAngles μ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ p ∈ (n : ℕ).primeFactors,
          if hp : p.Prime then (((n : ℕ).factorization p : ℝ) * μ ⟨p, hp⟩ : ℂ) else 0) := by
  rw [pnatChar_apply, Nat.prod_factorization_eq_prod_primeFactors, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · let q : Nat.Primes := ⟨p, hp⟩
    change (torusOfAngles μ q : ℂ) ^ (n : ℕ).factorization p = _
    rw [torusOfAngles_apply, Circle.coe_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · simp

/-- Characters on $\mathbb{Q}_+$ are not square-summable (Sec. 7.1, line 1477). -/
theorem not_memℓp_ratChar_eval (z : InfiniteTorus) :
    ¬ Memℓp (fun w : PosRat ↦ (ratChar w z : ℂ)) 2 := fun hmem ↦ by
  have hconst : Summable (fun _ : ℕ+ ↦ (1 : ℝ)) :=
    ((show Summable (fun w : PosRat ↦ ‖(ratChar w z : ℂ)‖ ^ (2 : ℝ)) by
      simpa [Memℓp, ENNReal.toReal_ofNat] using hmem).comp_injective
        pnatToPosRat_injective).congr fun _ ↦ by simp [Circle.norm_coe]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_cofinite_zero)

end PositiveRationalsAndTorus

/-! ### 2. Character Orthonormality, Fourier Transform, Parseval & Shift Laws -/

section FourierTransformAndShifts

/-- **Haar integral of a single rational character**. -/
theorem integral_ratChar_eq_ite (w : PosRat) :
    ∫ z : InfiniteTorus, (ratChar w z : ℂ) ∂haarTorus = if w = 1 then 1 else 0 := by
  classical
  rw [show haarTorus = TauCeti.haarProb InfiniteTorus from rfl,
    PontryaginDual.integral_eq_ite (ratChar w)]
  simp [show ratChar w = 1 ↔ w = 1 from by rw [← ratChar_one]; exact ratChar_injective.eq_iff]

/-- **Haar orthonormality of rational characters**. -/
theorem integral_conj_ratChar_mul (u v : PosRat) :
    ∫ z : InfiniteTorus, star (ratChar u z : ℂ) * (ratChar v z : ℂ) ∂haarTorus =
      if u = v then 1 else 0 := by
  classical
  rw [show haarTorus = TauCeti.haarProb InfiniteTorus from rfl,
    PontryaginDual.integral_conj_mul_eq_ite (ratChar u) (ratChar v)]
  simp [ratChar_injective.eq_iff]

private noncomputable def lpCongrLeft {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun f := ⟨f ∘ e.symm, show Memℓp (f ∘ e.symm) 2 from (memℓp_gen_iff (by norm_num)).mpr <|
    e.symm.summable_iff.mpr <| (memℓp_gen_iff (by norm_num)).mp (lp.memℓp f)⟩
  invFun g := ⟨g ∘ e, show Memℓp (g ∘ e) 2 from (memℓp_gen_iff (by norm_num)).mpr <|
    e.summable_iff.mpr <| (memℓp_gen_iff (by norm_num)).mp (lp.memℓp g)⟩
  left_inv f := by ext a; simp
  right_inv g := by ext b; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1; exact e.symm.tsum_eq fun a ↦ ‖f a‖ ^ (2 : ℝ≥0∞).toReal

/-- **Unitary Fourier transform**:
$\mathcal{F} : \ell^2(\mathbb{Q}_+) \xrightarrow{\sim} L^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
noncomputable def fourierTransform :
    lp (fun _ : PosRat ↦ ℂ) 2 ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 haarTorus :=
  (lpCongrLeft posRatEquivDualTorus.toEquiv).trans
    (PontryaginDual.hilbertBasis InfiniteTorus).repr.symm

@[simp] theorem fourierTransform_single (w : PosRat) :
    fourierTransform (lp.single 2 w 1) = PontryaginDual.toLp (ratChar w) := by
  classical
  have hsingle : lpCongrLeft posRatEquivDualTorus.toEquiv (lp.single 2 w (1 : ℂ)) =
      lp.single 2 (ratChar w) 1 := by
    ext χ; change (lp.single 2 w (1 : ℂ) : PosRat → ℂ) (posRatEquivDualTorus.symm χ) =
      (lp.single 2 (ratChar w) (1 : ℂ) : PontryaginDual InfiniteTorus → ℂ) χ
    simp only [lp.single_apply, Pi.single_apply, posRatEquivDualTorus.symm_apply_eq]; rfl
  change (PontryaginDual.hilbertBasis InfiniteTorus).repr.symm
      (lpCongrLeft posRatEquivDualTorus.toEquiv (lp.single 2 w 1)) = _
  rw [hsingle, HilbertBasis.repr_symm_single, PontryaginDual.coe_hilbertBasis]

@[simp] theorem fourierTransform_symm_apply (F : MeasureTheory.Lp ℂ 2 haarTorus) (w : PosRat) :
    (fourierTransform.symm F) w = PontryaginDual.fourierCoeff F (ratChar w) := by
  change (PontryaginDual.hilbertBasis InfiniteTorus).repr F (posRatEquivDualTorus w) = _
  rw [PontryaginDual.hilbertBasis_repr_apply]; rfl

theorem hasSum_fourierTransform (f : lp (fun _ : PosRat ↦ ℂ) 2) :
    HasSum (fun w : PosRat ↦ f w • PontryaginDual.toLp (ratChar w)) (fourierTransform f) :=
  (posRatEquivDualTorus.toEquiv.hasSum_iff.mpr <|
    (PontryaginDual.hilbertBasis InfiniteTorus).hasSum_repr_symm
      (lpCongrLeft posRatEquivDualTorus.toEquiv f)).congr_fun fun w ↦ by
    simp only [Function.comp_apply, PontryaginDual.coe_hilbertBasis]
    exact congrArg₂ (· • ·) (by simp [lpCongrLeft]) rfl

/-- **Parseval's identity**: $\|\hat{f}\|_{L^2} = \|f\|_{\ell^2}$. -/
theorem norm_fourierTransform (f : lp (fun _ : PosRat ↦ ℂ) 2) : ‖fourierTransform f‖ = ‖f‖ :=
  fourierTransform.norm_map f

/-- Unitary multiplication-shift operator $f \mapsto (w \mapsto f(u w))$. -/
noncomputable def mulShift (u : PosRat) :
    lp (fun _ : PosRat ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : PosRat ↦ ℂ) 2 :=
  lpCongrLeft (Equiv.mulLeft u⁻¹)
@[simp] theorem mulShift_apply (u : PosRat) (f : lp (fun _ : PosRat ↦ ℂ) 2) (w : PosRat) :
    mulShift u f w = f (u * w) := by change f ((Equiv.mulLeft u⁻¹).symm w) = f (u * w); simp

/-- **Multiplication-shift law** under the primary `\label{FT_def2}` convention. -/
theorem fourierTransform_mulShift_ae (u : PosRat) (f : lp (fun _ : PosRat ↦ ℂ) 2) :
    (fourierTransform (mulShift u f) : InfiniteTorus → ℂ) =ᵐ[haarTorus]
      fun z ↦ (ratChar u⁻¹ z : ℂ) * (fourierTransform f : InfiniteTorus → ℂ) z := by
  set F := fourierTransform f
  have hmem : MemLp (fun z : InfiniteTorus ↦ (ratChar u⁻¹ z : ℂ) * (F : InfiniteTorus → ℂ) z) 2
      haarTorus := (Lp.memLp F).norm.mono'
    ((continuous_subtype_val.comp (map_continuous (ratChar u⁻¹))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun z ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
  have hF'_eq : fourierTransform (mulShift u f) = hmem.toLp _ := by
    apply fourierTransform.symm.injective; ext w
    rw [LinearIsometryEquiv.symm_apply_apply, mulShift_apply, fourierTransform_symm_apply,
      PontryaginDual.fourierCoeff_def,
      show f (u * w) = PontryaginDual.fourierCoeff F (ratChar (u * w)) by
        rw [← fourierTransform_symm_apply, LinearIsometryEquiv.symm_apply_apply],
      PontryaginDual.fourierCoeff_def]
    refine (integral_congr_ae ?_).symm; filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz, ratChar_mul, PontryaginDual.mul_apply, Circle.coe_mul, star_mul',
      ratChar_inv, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, Complex.star_def]; ring
  rw [hF'_eq]; exact hmem.coeFn_toLp

/-- Isometric right-translation operator $F \mapsto (z \mapsto F(z \nu^{-1}))$. -/
noncomputable def torusTranslate (ν : InfiniteTorus) :
    MeasureTheory.Lp ℂ 2 haarTorus →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 haarTorus :=
  Lp.compMeasurePreservingₗᵢ ℂ (· * ν⁻¹) (measurePreserving_mul_right haarTorus ν⁻¹)
theorem norm_torusTranslate (ν : InfiniteTorus) (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    ‖torusTranslate ν F‖ = ‖F‖ := (torusTranslate ν).norm_map F

/-- **Translation-shift law** under the primary `\label{FT_def2}` convention. -/
theorem fourierCoeff_translate_right (F : MeasureTheory.Lp ℂ 2 haarTorus)
    (ν : InfiniteTorus) (w : PosRat) :
    PontryaginDual.fourierCoeff (fun z ↦ (F : InfiniteTorus → ℂ) (z * ν⁻¹)) (ratChar w) =
      (ratChar w ν⁻¹ : ℂ) * PontryaginDual.fourierCoeff F (ratChar w) := by
  rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def, ← integral_const_mul,
    ← integral_mul_right_eq_self (μ := haarTorus)
      (fun z : InfiniteTorus ↦ star (ratChar w z : ℂ) * (F : InfiniteTorus → ℂ) (z * ν⁻¹)) ν]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  rw [mul_inv_cancel_right, map_mul, Circle.coe_mul, star_mul', map_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]; ring

theorem fourierTransform_symm_torusTranslate (ν : InfiniteTorus)
    (F : MeasureTheory.Lp ℂ 2 haarTorus) (w : PosRat) :
    (fourierTransform.symm (torusTranslate ν F)) w =
      (ratChar w ν⁻¹ : ℂ) * (fourierTransform.symm F) w := by
  rw [fourierTransform_symm_apply, fourierTransform_symm_apply, ← fourierCoeff_translate_right,
    PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_compMeasurePreserving F
    (measurePreserving_mul_right haarTorus ν⁻¹)] with z hz
  change star (ratChar w z : ℂ) * (Lp.compMeasurePreserving (· * ν⁻¹)
    (measurePreserving_mul_right haarTorus ν⁻¹) F : InfiniteTorus → ℂ) z = _; rw [hz]; rfl

/-- **Erratum witness (Sec. 7.1, lines 1455, 1463, 1494)**: under the conjugated transform
$\sum f(w)\,\overline{\chi(w)}$, multiplying by $u$ scales by $\chi(u)$ rather
than $\chi(u^{-1})$, witnessed at $f = \delta_2$, $u = 2$, $\chi(2) = i$. -/
theorem erratum_ft_conjugation_sign :
    let u : PosRat := pnatToPosRat 2
    let f : lp (fun _ : PosRat ↦ ℂ) 2 := lp.single 2 u 1
    let g : lp (fun _ : PosRat ↦ ℂ) 2 := mulShift u f
    let z : InfiniteTorus := fun _ ↦ Circle.exp (Real.pi / 2)
    let fHatConj : ℂ := ∑' w : PosRat, f w * star (ratChar w z : ℂ)
    let gHatConj : ℂ := ∑' w : PosRat, g w * star (ratChar w z : ℂ)
    gHatConj = (ratChar u z : ℂ) * fHatConj ∧ gHatConj ≠ (ratChar u⁻¹ z : ℂ) * fHatConj := by
  intro u f g z fHatConj gHatConj
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hchar_u : (ratChar u z : ℂ) = Complex.I := by
    rw [show u = primeToPosRat p2 from Subtype.ext rfl, ratChar_prime]
    change (Circle.exp (Real.pi / 2) : ℂ) = Complex.I
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hchar_uinv : (ratChar u⁻¹ z : ℂ) = -Complex.I := by
    rw [ratChar_inv, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, hchar_u]; simp
  have hfHat : fHatConj = -Complex.I := by
    rw [show fHatConj = _ from tsum_eq_single u (fun w hw ↦ by simp [f, hw])]; simp [f, hchar_u]
  have hgHat : gHatConj = 1 := by
    rw [show gHatConj = _ from tsum_eq_single (1 : PosRat) fun w hw ↦ by
      simp [g, f, show u * w ≠ u from fun hc ↦ hw (mul_left_cancel (hc.trans (mul_one u).symm))]]
    simp [g, f]
  rw [hfHat, hgHat, hchar_u, hchar_uinv]
  exact ⟨by simp [Complex.I_mul_I], by simp [Complex.I_mul_I]; norm_num⟩

end FourierTransformAndShifts

/-! ### 3. Hardy Subspace $H^2(\mathbb{T}^\omega)$, Projection $P_+$, and Dirichlet Convolution -/

section HardySubspaceAndDirichlet

/-- Isometric embedding $\ell^2(\mathbb{N}^+) \hookrightarrow \ell^2(\mathbb{Q}_+)$ extending by
zero off the positive integers. -/
noncomputable def fockToL2PosRat :
    lp (fun _ : ℕ+ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : PosRat ↦ ℂ) 2 where
  toFun x := ⟨Function.extend pnatToPosRat x 0,
    show Memℓp (Function.extend pnatToPosRat x 0) 2 from (memℓp_gen_iff (by norm_num)).mpr <|
      (pnatToPosRat_injective.summable_iff fun w hw ↦ by
        rw [Function.extend_apply' _ _ _ hw]; simp).mp <|
      ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)).congr fun n ↦ by
        simp [Function.comp_apply, pnatToPosRat_injective.extend_apply]⟩
  map_add' x y := by
    ext w; change Function.extend pnatToPosRat (fun n ↦ x n + y n) 0 w =
      Function.extend pnatToPosRat x 0 w + Function.extend pnatToPosRat y 0 w
    by_cases hw : w ∈ Set.range pnatToPosRat
    · rcases hw with ⟨n, rfl⟩; simp only [pnatToPosRat_injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hw, Pi.zero_apply, add_zero]
  map_smul' c x := by
    ext w; change Function.extend pnatToPosRat (fun n ↦ c • x n) 0 w =
      c • Function.extend pnatToPosRat x 0 w
    by_cases hw : w ∈ Set.range pnatToPosRat
    · rcases hw with ⟨n, rfl⟩; simp only [pnatToPosRat_injective.extend_apply]
    · simp only [Function.extend_apply' _ _ _ hw, Pi.zero_apply, smul_zero]
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]; congr 1
    have hzero : ∀ w ∉ Set.range pnatToPosRat,
        ‖Function.extend pnatToPosRat (x : ℕ+ → ℂ) 0 w‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun w hw ↦ by
      rw [Function.extend_apply' _ _ _ hw]; simp
    exact ((pnatToPosRat_injective.hasSum_iff hzero).mp <|
      ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)).hasSum.congr_fun fun n ↦ by
        simp [Function.comp_apply, pnatToPosRat_injective.extend_apply]).tsum_eq

@[simp] theorem fockToL2PosRat_apply_pnat (x : lp (fun _ : ℕ+ ↦ ℂ) 2) (n : ℕ+) :
    fockToL2PosRat x (pnatToPosRat n) = x n := pnatToPosRat_injective.extend_apply x 0 n
theorem fockToL2PosRat_apply_of_not_mem (x : lp (fun _ : ℕ+ ↦ ℂ) 2) {w : PosRat}
    (hw : w ∉ Set.range pnatToPosRat) : fockToL2PosRat x w = 0 :=
  Function.extend_apply' _ _ _ hw
@[simp] theorem fockToL2PosRat_single (n : ℕ+) (c : ℂ) :
    fockToL2PosRat (lp.single 2 n c) = lp.single 2 (pnatToPosRat n) c := by
  ext w; by_cases hw : w ∈ Set.range pnatToPosRat
  · rcases hw with ⟨m, rfl⟩
    rw [fockToL2PosRat_apply_pnat, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]; simp [pnatToPosRat_injective.eq_iff]
  · rw [fockToL2PosRat_apply_of_not_mem _ hw, lp.single_apply, Pi.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨n, h.symm⟩ hw]

/-- Bounded restriction projection $P_+ : \ell^2(\mathbb{Q}_+) \to \ell^2(\mathbb{N}^+)$. -/
noncomputable def l2PosRatToFockProj :
    lp (fun _ : PosRat ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ f (pnatToPosRat n),
        show Memℓp (fun n ↦ f (pnatToPosRat n)) 2 from (memℓp_gen_iff (by norm_num)).mpr <|
          ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f)).comp_injective pnatToPosRat_injective⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
        (tsum_comp_le_tsum_of_inj ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f))
          (fun _ ↦ by positivity) pnatToPosRat_injective) (by positivity)

@[simp] theorem l2PosRatToFockProj_apply (f : lp (fun _ : PosRat ↦ ℂ) 2) (n : ℕ+) :
    l2PosRatToFockProj f n = f (pnatToPosRat n) := by rfl
@[simp] theorem l2PosRatToFockProj_comp_fockToL2PosRat (x : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    l2PosRatToFockProj (fockToL2PosRat x) = x := by ext n; simp

/-- Isometric Fourier representation $\ell^2(\mathbb{N}^+) \hookrightarrow
L^2(\mathbb{T}^\omega)$. -/
noncomputable def fockToL2 : lp (fun _ : ℕ+ ↦ ℂ) 2 →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 haarTorus :=
  fourierTransform.toLinearIsometry.comp fockToL2PosRat
theorem fourierTransform_comp_embed :
    (fourierTransform : lp (fun _ : PosRat ↦ ℂ) 2 → MeasureTheory.Lp ℂ 2 haarTorus) ∘
      fockToL2PosRat = fockToL2 := by rfl
@[simp] theorem fockToL2_single (n : ℕ+) :
    fockToL2 (lp.single 2 n 1) = PontryaginDual.toLp (pnatChar n) := by
  change fourierTransform (fockToL2PosRat (lp.single 2 n 1)) = _
  rw [fockToL2PosRat_single, fourierTransform_single, pnatChar]
theorem hasSum_fockToL2 (x : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    HasSum (fun n : ℕ+ ↦ x n • PontryaginDual.toLp (pnatChar n)) (fockToL2 x) :=
  ((pnatToPosRat_injective.hasSum_iff fun w hw ↦ by
    rw [fockToL2PosRat_apply_of_not_mem _ hw, zero_smul]).mpr
    (hasSum_fourierTransform (fockToL2PosRat x))).congr_fun fun n ↦ by
      simp [Function.comp_apply, pnatChar]

/-- **Hardy subspace** $H^2(\mathbb{T}^\omega, d\vec{\mu}) \subset
L^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
noncomputable def hardySubspace : Submodule ℂ (MeasureTheory.Lp ℂ 2 haarTorus) where
  carrier := {F | ∀ w : PosRat, w ∉ Set.range pnatToPosRat →
    PontryaginDual.fourierCoeff F (ratChar w) = 0}
  zero_mem' w _ := by rw [← fourierTransform_symm_apply, map_zero]; rfl
  add_mem' hF hG w hw := by
    rw [← fourierTransform_symm_apply, map_add, lp.coeFn_add, Pi.add_apply,
      fourierTransform_symm_apply, fourierTransform_symm_apply, hF w hw, hG w hw, add_zero]
  smul_mem' c _ hF w hw := by
    rw [← fourierTransform_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      fourierTransform_symm_apply, hF w hw, smul_zero]

theorem mem_hardySubspace_iff (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    F ∈ hardySubspace ↔ ∀ w : PosRat, w ∉ Set.range pnatToPosRat →
      PontryaginDual.fourierCoeff F (ratChar w) = 0 := by rfl
theorem fockToL2_mem_hardySubspace (x : lp (fun _ : ℕ+ ↦ ℂ) 2) : fockToL2 x ∈ hardySubspace := by
  intro w hw; rw [← fourierTransform_symm_apply]
  change (fourierTransform.symm (fourierTransform (fockToL2PosRat x))) w = 0
  rw [LinearIsometryEquiv.symm_apply_apply, fockToL2PosRat_apply_of_not_mem x hw]
theorem isClosed_hardySubspace :
    IsClosed (hardySubspace : Set (MeasureTheory.Lp ℂ 2 haarTorus)) := by
  have heq : (hardySubspace : Set (MeasureTheory.Lp ℂ 2 haarTorus)) =
      ⋂ w : {w : PosRat // w ∉ Set.range pnatToPosRat},
        (fun F : MeasureTheory.Lp ℂ 2 haarTorus ↦ (fourierTransform.symm F) w.1) ⁻¹' {0} := by
    ext F; simp only [SetLike.mem_coe, mem_hardySubspace_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.forall, fourierTransform_symm_apply]
  rw [heq]; exact isClosed_iInter fun w ↦ isClosed_singleton.preimage <|
    ((lp.evalCLM ℂ (E := fun _ : PosRat ↦ ℂ) 2 w.1).continuous).comp
      fourierTransform.symm.continuous

local instance instHasOrthogonalProjectionHardySubspace : hardySubspace.HasOrthogonalProjection :=
  have : IsClosed (hardySubspace : Set (MeasureTheory.Lp ℂ 2 haarTorus)) := isClosed_hardySubspace
  have : CompleteSpace hardySubspace := this.completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace hardySubspace

/-- **Unitary equivalence** $\ell^2(\mathbb{N}^+) \simeq H^2(\mathbb{T}^\omega, d\vec{\mu})$. -/
noncomputable def fockToHardy : lp (fun _ : ℕ+ ↦ ℂ) 2 ≃ₗᵢ[ℂ] hardySubspace where
  toFun x := ⟨fockToL2 x, fockToL2_mem_hardySubspace x⟩
  invFun F := l2PosRatToFockProj (fourierTransform.symm F.1)
  left_inv x := by
    change l2PosRatToFockProj (fourierTransform.symm (fourierTransform (fockToL2PosRat x))) = x
    rw [LinearIsometryEquiv.symm_apply_apply, l2PosRatToFockProj_comp_fockToL2PosRat]
  right_inv F := Subtype.ext <| by
    change fourierTransform (fockToL2PosRat (l2PosRatToFockProj (fourierTransform.symm F.1))) = F.1
    have heq : fockToL2PosRat (l2PosRatToFockProj (fourierTransform.symm F.1)) =
        fourierTransform.symm F.1 := by
      ext w; by_cases hw : w ∈ Set.range pnatToPosRat
      · rcases hw with ⟨n, rfl⟩; simp
      · rw [fockToL2PosRat_apply_of_not_mem _ hw, fourierTransform_symm_apply, F.2 w hw]
    rw [heq, LinearIsometryEquiv.apply_symm_apply]
  map_add' x y := Subtype.ext (map_add fockToL2 x y)
  map_smul' c x := Subtype.ext (map_smul fockToL2 c x)
  norm_map' x := fockToL2.norm_map x

@[simp] theorem fockToHardy_apply_coe (x : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    (fockToHardy x : MeasureTheory.Lp ℂ 2 haarTorus) = fockToL2 x := by rfl
@[simp] theorem fockToHardy_symm_apply (F : hardySubspace) (n : ℕ+) :
    fockToHardy.symm F n =
      PontryaginDual.fourierCoeff (F : MeasureTheory.Lp ℂ 2 haarTorus) (pnatChar n) := by
  change l2PosRatToFockProj (fourierTransform.symm F.1) n = _
  rw [l2PosRatToFockProj_apply, fourierTransform_symm_apply, pnatChar]
theorem hardySubspace_eq_range_fockToL2 :
    hardySubspace = LinearMap.range fockToL2.toLinearMap := by
  ext F; exact ⟨fun hF ↦ ⟨fockToHardy.symm ⟨F, hF⟩,
      congrArg Subtype.val (fockToHardy.apply_symm_apply ⟨F, hF⟩)⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ fockToL2_mem_hardySubspace x⟩

/-- **Wiener–Hopf–Toeplitz orthogonal projection** $P_+$ onto `hardySubspace`. -/
noncomputable def hardyProj :
    MeasureTheory.Lp ℂ 2 haarTorus →L[ℂ] MeasureTheory.Lp ℂ 2 haarTorus :=
  hardySubspace.starProjection
@[simp] theorem hardyProj_mem (F : MeasureTheory.Lp ℂ 2 haarTorus) : hardyProj F ∈ hardySubspace :=
  hardySubspace.starProjection_apply_mem F

/-- **Commuting diagram for $P_+$**. -/
theorem hardyProj_fourierTransform (f : lp (fun _ : PosRat ↦ ℂ) 2) :
    hardyProj (fourierTransform f) = fockToL2 (l2PosRatToFockProj f) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (fockToL2_mem_hardySubspace (l2PosRatToFockProj f)) fun G hG ↦ ?_
  have hsub : fourierTransform f - fockToL2 (l2PosRatToFockProj f) =
      fourierTransform (f - fockToL2PosRat (l2PosRatToFockProj f)) := by rw [map_sub]; rfl
  rw [hsub, ← LinearIsometryEquiv.apply_symm_apply fourierTransform G,
    fourierTransform.inner_map_map, lp.inner_eq_tsum]
  refine (tsum_congr fun w ↦ ?_).trans tsum_zero
  by_cases hw : w ∈ Set.range pnatToPosRat
  · rcases hw with ⟨n, rfl⟩; simp
  · rw [fourierTransform_symm_apply, hG w hw, inner_zero_right]

theorem fourierCoeff_hardyProj (F : MeasureTheory.Lp ℂ 2 haarTorus) (w : PosRat)
    [Decidable (w ∈ Set.range pnatToPosRat)] :
    PontryaginDual.fourierCoeff (hardyProj F) (ratChar w) =
      if w ∈ Set.range pnatToPosRat then PontryaginDual.fourierCoeff F (ratChar w) else 0 := by
  rw [← fourierTransform_symm_apply]
  conv_lhs => rw [← LinearIsometryEquiv.apply_symm_apply fourierTransform F,
    hardyProj_fourierTransform]
  change (fourierTransform.symm (fourierTransform
      (fockToL2PosRat (l2PosRatToFockProj (fourierTransform.symm F))))) w = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  split_ifs with hw
  · rcases hw with ⟨n, rfl⟩
    rw [fockToL2PosRat_apply_pnat, l2PosRatToFockProj_apply, fourierTransform_symm_apply]
  · exact fockToL2PosRat_apply_of_not_mem _ hw

@[simp] theorem fourierCoeff_hardyProj_pnat (F : MeasureTheory.Lp ℂ 2 haarTorus) (n : ℕ+) :
    PontryaginDual.fourierCoeff (hardyProj F) (pnatChar n) =
      PontryaginDual.fourierCoeff F (pnatChar n) := by
  classical
  simp [pnatChar, fourierCoeff_hardyProj]

theorem fourierCoeff_hardyProj_of_not_mem (F : MeasureTheory.Lp ℂ 2 haarTorus) {w : PosRat}
    (hw : w ∉ Set.range pnatToPosRat) :
    PontryaginDual.fourierCoeff (hardyProj F) (ratChar w) = 0 :=
  hardyProj_mem F w hw

@[simp] theorem hardyProj_idem (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    hardyProj (hardyProj F) = hardyProj F :=
  Submodule.starProjection_eq_self_iff.mpr (hardyProj_mem F)
theorem hardyProj_eq_self_iff (F : MeasureTheory.Lp ℂ 2 haarTorus) :
    hardyProj F = F ↔ F ∈ hardySubspace := Submodule.starProjection_eq_self_iff
theorem inner_hardyProj_left (F G : MeasureTheory.Lp ℂ 2 haarTorus) :
    ⟪hardyProj F, G⟫_ℂ = ⟪F, hardyProj G⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right hardySubspace F G

/-- Complex-sequence Dirichlet convolution $(x * y)(n) = \sum_{d \mid n} x(n / d)\,y(d)$. -/
def dirichletConvSeq (x y : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  ∑ d ∈ (n : ℕ).divisors,
    if h : 0 < d ∧ 0 < (n : ℕ) / d then x ⟨(n : ℕ) / d, h.2⟩ * y ⟨d, h.1⟩ else 0

theorem dirichletConvSeq_def (x y : ℕ+ → ℂ) (n : ℕ+) :
    dirichletConvSeq x y n =
      ∑ d ∈ (n : ℕ).divisors,
        if h : 0 < d ∧ 0 < (n : ℕ) / d then x ⟨(n : ℕ) / d, h.2⟩ * y ⟨d, h.1⟩ else 0 := by rfl

/-- **Fourier-convolution theorem on $\mathbb{T}^\omega$**. -/
theorem fourierCoeff_mul_eq_tsum (F G : MeasureTheory.Lp ℂ 2 haarTorus) (w : PosRat) :
    PontryaginDual.fourierCoeff (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z)
        (ratChar w) =
      ∑' u : PosRat,
        PontryaginDual.fourierCoeff F (ratChar (w * u⁻¹)) *
          PontryaginDual.fourierCoeff G (ratChar u) := by
  set Hfun : InfiniteTorus → ℂ := fun z ↦ (ratChar w z : ℂ) * star ((F : InfiniteTorus → ℂ) z)
  have hmem_H : MemLp Hfun 2 haarTorus := (Lp.memLp F).norm.mono'
    ((continuous_subtype_val.comp (map_continuous (ratChar w))).aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)))
    (Eventually.of_forall fun z ↦ by simp [Hfun, Circle.norm_coe])
  let H := hmem_H.toLp Hfun
  have hinner : ⟪H, G⟫_ℂ =
      PontryaginDual.fourierCoeff (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z)
        (ratChar w) := by
    rw [L2.inner_def, PontryaginDual.fourierCoeff_def]; refine integral_congr_ae ?_
    filter_upwards [hmem_H.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, mul_comm]
    simp only [Hfun, Complex.star_def, map_mul, starRingEnd_self_apply]; ring
  rw [← hinner, ← fourierTransform.symm.inner_map_map H G, lp.inner_eq_tsum]
  refine tsum_congr fun u ↦ ?_
  rw [fourierTransform_symm_apply, fourierTransform_symm_apply, RCLike.inner_apply, mul_comm]
  congr 1; rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def, ← integral_conj]
  refine integral_congr_ae ?_; filter_upwards [hmem_H.coeFn_toLp] with z hz
  rw [hz, ratChar_mul, ratChar_inv, PontryaginDual.mul_apply, PontryaginDual.inv_apply,
    Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [Hfun, Complex.star_def, map_mul, starRingEnd_self_apply]; ring

theorem fourierCoeff_mul_of_mem_hardySubspace_not_mem {F G : MeasureTheory.Lp ℂ 2 haarTorus}
    (hF : F ∈ hardySubspace) (hG : G ∈ hardySubspace) {w : PosRat}
    (hw : w ∉ Set.range pnatToPosRat) :
    PontryaginDual.fourierCoeff (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z)
        (ratChar w) = 0 := by
  rw [fourierCoeff_mul_eq_tsum]; refine (tsum_congr fun u ↦ ?_).trans tsum_zero
  by_cases hu : u ∈ Set.range pnatToPosRat
  · rcases hu with ⟨m, rfl⟩
    rw [hF _ fun ⟨k, hk⟩ ↦ hw ⟨k * m, by rw [map_mul, hk, inv_mul_cancel_right]⟩, zero_mul]
  · rw [hG _ hu, mul_zero]

/-- **Dirichlet convolution in $H^2(\mathbb{T}^\omega)$**. -/
theorem fourierCoeff_mul_of_mem_hardySubspace {F G : MeasureTheory.Lp ℂ 2 haarTorus}
    (hF : F ∈ hardySubspace) (hG : G ∈ hardySubspace) (n : ℕ+) :
    PontryaginDual.fourierCoeff (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z)
        (pnatChar n) =
      dirichletConvSeq (fun m ↦ PontryaginDual.fourierCoeff F (pnatChar m))
        (fun m ↦ PontryaginDual.fourierCoeff G (pnatChar m)) n := by
  classical
  rw [pnatChar, fourierCoeff_mul_eq_tsum, dirichletConvSeq]
  let emb : {d // d ∈ (n : ℕ).divisors} → PosRat :=
    fun d ↦ pnatToPosRat (⟨d.1, Nat.pos_of_mem_divisors d.2⟩ : ℕ+)
  have hemb_inj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg PNat.val (pnatToPosRat_injective h))
  rw [tsum_eq_sum (s := (n : ℕ).divisors.attach.image emb) fun u huS ↦ ?_]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), ← Finset.sum_attach (n : ℕ).divisors]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    have hq_pos : 0 < (n : ℕ) / d.1 :=
      Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors d.2)) hd_pos
    let dp : ℕ+ := ⟨d.1, hd_pos⟩; let qp : ℕ+ := ⟨(n : ℕ) / d.1, hq_pos⟩
    have hquot : pnatToPosRat n * (emb d)⁻¹ = pnatToPosRat qp := by
      change pnatToPosRat n * (pnatToPosRat dp)⁻¹ = pnatToPosRat qp
      rw [mul_inv_eq_iff_eq_mul, ← map_mul]
      exact congrArg pnatToPosRat (PNat.eq (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors d.2)).symm)
    simp only [hd_pos, hq_pos, and_self, ↓reduceDIte, hquot]; rfl
  · by_cases hu : u ∈ Set.range pnatToPosRat
    · rcases hu with ⟨b, rfl⟩
      by_cases ha : pnatToPosRat n * (pnatToPosRat b)⁻¹ ∈ Set.range pnatToPosRat
      · rcases ha with ⟨a, ha⟩; exfalso; apply huS
        have hab : (a : ℕ) * (b : ℕ) = (n : ℕ) := congrArg PNat.val <|
          pnatToPosRat_injective (by rw [map_mul, ha, inv_mul_cancel_right] :
            pnatToPosRat (a * b) = pnatToPosRat n)
        exact Finset.mem_image.mpr ⟨⟨b, Nat.mem_divisors.mpr ⟨⟨a, by rw [mul_comm, hab]⟩,
          n.ne_zero⟩⟩, Finset.mem_attach _ _, rfl⟩
      · rw [hF _ ha, zero_mul]
    · rw [hG _ hu, mul_zero]

/-- **Product closure of $H^2(\mathbb{T}^\omega) \cap L^4(\mathbb{T}^\omega)$**: multiplication
in $H^2 \cap L^4$ yields a function in $H^2$ whose
Fourier coefficients are given by Dirichlet convolution. -/
theorem mem_hardySubspace_mul_of_memLp4 {F G : MeasureTheory.Lp ℂ 2 haarTorus}
    (hF : F ∈ hardySubspace) (hG : G ∈ hardySubspace)
    (hF4 : MemLp (F : InfiniteTorus → ℂ) 4 haarTorus)
    (hG4 : MemLp (G : InfiniteTorus → ℂ) 4 haarTorus) :
    ∃ FG : MeasureTheory.Lp ℂ 2 haarTorus,
      (FG : InfiniteTorus → ℂ) =ᵐ[haarTorus]
        (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z) ∧
      FG ∈ hardySubspace ∧
      ∀ n : ℕ+, PontryaginDual.fourierCoeff FG (pnatChar n) =
        dirichletConvSeq (fun m ↦ PontryaginDual.fourierCoeff F (pnatChar m))
          (fun m ↦ PontryaginDual.fourierCoeff G (pnatChar m)) n := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 :=
    ⟨by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  have hmem2 : MemLp (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z) 2 haarTorus :=
    hF4.mul hG4
  have hfc : ∀ χ : PontryaginDual InfiniteTorus,
      PontryaginDual.fourierCoeff (hmem2.toLp _ : InfiniteTorus → ℂ) χ =
        PontryaginDual.fourierCoeff
          (fun z ↦ (F : InfiniteTorus → ℂ) z * (G : InfiniteTorus → ℂ) z) χ := fun χ ↦ by
    rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
    refine integral_congr_ae ?_; filter_upwards [hmem2.coeFn_toLp] with z hz; rw [hz]
  refine ⟨hmem2.toLp _, hmem2.coeFn_toLp,
    fun w hw ↦ (hfc _).trans (fourierCoeff_mul_of_mem_hardySubspace_not_mem hF hG hw),
    fun n ↦ (hfc _).trans (fourierCoeff_mul_of_mem_hardySubspace hF hG n)⟩

end HardySubspaceAndDirichlet

end Papers.arxiv_2609_21438

end
