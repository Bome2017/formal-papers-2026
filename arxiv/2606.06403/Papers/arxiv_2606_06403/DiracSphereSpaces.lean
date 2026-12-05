module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IndexTheory.SphereThreeDirac.Spectrum
public import Papers.arxiv_2606_06403.SpinTarget

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Lens-Space Dirac Eigenspaces and Spherical Realization (`arXiv:2606.06403`, `§2.2`)

This module constructs the unique odd-`p` spin deck lift `oddSpinDeckGen p = exp(i π (p + 1) / p)`
(under standard Lean axioms), constructs the genuine polynomial and continuous spherical Dirac
eigenspaces `DiracHarmonicEigenspacePlus`/`Minus` and `DiracSphereEigenspacePlus`/`Minus` on
`L(p, q) = S³ / ℤ_p` (`E_k^±(p, q)`), proves analytic `ℤ_p`-invariant eigenvector completeness
(`diracDiffOp_zpInvariant_eigenvector_classification`), equips them with genuine `T²` and
`Spin(2)` representations (`diracTorusRepPlus`/`Minus`, `diracSpin2RepPlus`/`Minus`,
`diracSphereTorusRepPlus`/`Minus`, `diracSphereSpin2RepPlus`/`Minus`), and establishes the
`T²`-equivariant isomorphism `diracHarmonicEquivSpherePlus`/`Minus`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Complex SphereThreeDirac

/-! ### 1. Unique odd-`p` spin deck generator and weight congruence (`§2.2`) -/

/-- Canonical odd-`p` spin deck generator `ζ_p = exp(i π (p + 1) / p) ∈ Circle` lifting
`exp(2πi / p) ∈ SO(2)` across `u ↦ u²`. -/
def oddSpinDeckGen (p : ℕ) : Circle :=
  Circle.exp (Real.pi * ((p + 1 : ℕ) : ℝ) / (p : ℝ))

theorem oddSpinDeckGen_def (p : ℕ) :
    oddSpinDeckGen p = Circle.exp (Real.pi * ((p + 1 : ℕ) : ℝ) / (p : ℝ)) := (rfl)

@[simp]
theorem oddSpinDeckGen_coe (p : ℕ) :
    (oddSpinDeckGen p : ℂ) =
      Complex.exp ((Real.pi * ((p + 1 : ℕ) : ℝ) / (p : ℝ) : ℝ) * Complex.I) := by
  rw [oddSpinDeckGen_def, Circle.coe_exp]

private theorem odd_pos {p : ℕ} (hp : Odd p) : 0 < p := by rcases hp with ⟨k, rfl⟩; omega

private theorem odd_succ_eq_two_mul_half {p : ℕ} (hp : Odd p) :
    2 * ((p + 1) / 2) = p + 1 := by rcases hp with ⟨k, rfl⟩; omega

/-- For odd `p`, `oddSpinDeckGen p = exp(2πi ((p + 1) / 2) / p)`. -/
theorem oddSpinDeckGen_eq_exp_half {p : ℕ} (hp : Odd p) :
    oddSpinDeckGen p = Circle.exp (2 * Real.pi * (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) := by
  rw [oddSpinDeckGen_def]
  congr 1
  have hcast : ((p + 1 : ℕ) : ℝ) = 2 * (((p + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (odd_succ_eq_two_mul_half hp).symm
  rw [hcast]; ring

/-- For odd `p`, `(oddSpinDeckGen p) ^ p = 1`, defining the canonical spin lift of `ℤ_p`. -/
theorem oddSpinDeckGen_pow_p {p : ℕ} (hp : Odd p) : oddSpinDeckGen p ^ p = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (odd_pos hp).ne'
  rw [oddSpinDeckGen_eq_exp_half hp, ← Circle.exp_nsmul, Circle.exp_eq_one]
  refine ⟨((p + 1) / 2 : ℕ), ?_⟩
  rw [nsmul_eq_mul, Int.cast_natCast]; field_simp

/-- The square `(oddSpinDeckGen p)^2` equals `exp(2πi / p)`. -/
theorem oddSpinDeckGen_sq {p : ℕ} (hp0 : 0 < p) :
    ((oddSpinDeckGen p ^ 2 : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  rw [oddSpinDeckGen_def, ← Circle.exp_nsmul, Circle.coe_exp]
  have hex : (((2 : ℕ) • (Real.pi * ((p + 1 : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I / (p : ℂ) := by
    rw [nsmul_eq_mul]; push_cast; field_simp
  rw [hex, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- The square `((oddSpinDeckGen p ^ q.val.val)^2)` equals `exp(2πi q / p)`. -/
theorem oddSpinDeckGen_sq_pow {p : ℕ} (hp0 : 0 < p) (q : (ZMod p)ˣ) :
    (((oddSpinDeckGen p ^ q.val.val) ^ 2 : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (q.val.val : ℂ) / (p : ℂ)) := by
  rw [← pow_mul, mul_comm q.val.val 2, pow_mul, Circle.coe_pow, Circle.coe_pow,
    ← Circle.coe_pow (oddSpinDeckGen p) 2, oddSpinDeckGen_sq hp0, ← Complex.exp_nat_mul]
  congr 1; ring

/-- Uniqueness of the odd-`p` spin structure lift: any `ζ : Circle` with `ζ^p = 1` and
`ζ^2 = exp(2πi / p)` equals `oddSpinDeckGen p`. -/
theorem oddSpinDeckGen_unique {p : ℕ} (hp : Odd p) {ζ : Circle} (hζp : ζ ^ p = 1)
    (hζ2 : (ζ : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) :
    ζ = oddSpinDeckGen p := by
  have h1 : ζ ^ (p + 1) = ζ := by rw [pow_succ, hζp, one_mul]
  refine Circle.coe_injective ?_
  calc (ζ : ℂ) = ((ζ ^ (p + 1) : Circle) : ℂ) := by rw [h1]
    _ = (ζ : ℂ) ^ (2 * ((p + 1) / 2)) := by rw [odd_succ_eq_two_mul_half hp, Circle.coe_pow]
    _ = ((ζ : ℂ) ^ 2) ^ ((p + 1) / 2) := by rw [pow_mul]
    _ = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) ^ ((p + 1) / 2) := by rw [hζ2]
    _ = Complex.exp ((((p + 1) / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ))) := by
      rw [← Complex.exp_nat_mul]
    _ = (oddSpinDeckGen p : ℂ) := by
      rw [oddSpinDeckGen_eq_exp_half hp, Circle.coe_exp]; congr 1; push_cast; ring

/-- The inverse linear torus action of `(oddSpinDeckGen p, oddSpinDeckGen p ^ q.val.val)` on
`ℂ²` coincides with `lensRotation p ![1, q] (ofAdd (-1))`. -/
theorem invLinearAct_oddSpinDeckGen {p : ℕ} [NeZero p] (q : (ZMod p)ˣ) :
    invLinearAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) =
      TauCeti.lensRotation p ![1, q] (Multiplicative.ofAdd (-1 : ZMod p)) := by
  have hp0 : 0 < p := NeZero.pos p
  ext z i; fin_cases i
  · simp only [Fin.zero_eta, invLinearAct_apply_zero]
    rw [TauCeti.lensRotation_apply, Matrix.cons_val_zero, toAdd_ofAdd, Units.val_one, mul_neg,
      mul_one]
    have h1 : (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp
    congr 1
    rw [inv_pow, ← Circle.coe_pow, oddSpinDeckGen_sq hp0, ← Complex.exp_neg, h1,
      ZMod.toCircle_intCast]
    congr 1; push_cast; ring
  · simp only [Fin.mk_one, invLinearAct_apply_one]
    rw [TauCeti.lensRotation_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      toAdd_ofAdd, mul_neg, mul_one]
    have hq : -(q : ZMod p) = ((-(q.val.val : ℤ) : ℤ) : ZMod p) := by simp
    congr 1
    rw [inv_pow, ← Circle.coe_pow, oddSpinDeckGen_sq_pow hp0 q, ← Complex.exp_neg, hq,
      ZMod.toCircle_intCast]
    congr 1; push_cast; ring

/-- The inverse sphere action of `(oddSpinDeckGen p, oddSpinDeckGen p ^ q.val.val)` on `S³`
coincides with `lensRotation p ![1, q] (ofAdd (-1)) • ζ`. -/
theorem invSphereAct_oddSpinDeckGen {p : ℕ} [NeZero p] (q : (ZMod p)ˣ) (ζ : S3Point) :
    invSphereAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) ζ =
      TauCeti.lensRotation p ![1, q] (Multiplicative.ofAdd (-1 : ZMod p)) • ζ :=
  Subtype.ext (by
    rw [invSphereAct_coe, LinearIsometryEquiv.coe_smul_unitSphere, invLinearAct_oddSpinDeckGen q])

/-- **Spin-weight congruence equivalence (`§2.2`).**
For odd `p`, `q ∈ (ℤ/pℤ)ˣ`, and `a₁, a₂ ∈ ℤ`, the spin deck character evaluates to `1` at weight
`(a₁, a₂)` iff `a₁ + q a₂ ≡ 0 (mod p)`. -/
theorem oddSpinDeckGen_weight_eq_one_iff {p : ℕ} (hp : Odd p) (q : (ZMod p)ˣ) (a₁ a₂ : ℤ) :
    (oddSpinDeckGen p : ℂ) ^ a₁ * ((oddSpinDeckGen p ^ q.val.val : Circle) : ℂ) ^ a₂ = 1 ↔
      (a₁ : ZMod p) + (q : ZMod p) * (a₂ : ZMod p) = 0 := by
  have : NeZero p := ⟨(odd_pos hp).ne'⟩
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (odd_pos hp).ne'
  let z := oddSpinDeckGen p
  let A : ℤ := a₁ + (q.val.val : ℤ) * a₂
  have hpow : (z : ℂ) ^ a₁ * ((z ^ q.val.val : Circle) : ℂ) ^ a₂ = ((z ^ A : Circle) : ℂ) := by
    rw [Circle.coe_pow, ← zpow_natCast, ← zpow_mul, Circle.coe_zpow,
      ← zpow_add₀ (Circle.coe_ne_zero z)]
  have hAZ : (A : ZMod p) = (a₁ : ZMod p) + (q : ZMod p) * (a₂ : ZMod p) := by simp [A]
  rw [hpow, ← hAZ, Circle.coe_eq_one, show z =
      Circle.exp (2 * Real.pi * (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) from
      oddSpinDeckGen_eq_exp_half hp, ← Circle.exp_zsmul, Circle.exp_eq_one]
  let m : ℕ := (p + 1) / 2
  have h2m : (2 : ZMod p) * (m : ZMod p) = 1 := by
    have hnat : 2 * m = p + 1 := odd_succ_eq_two_mul_half hp
    simpa [Nat.cast_mul, ZMod.natCast_self] using congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul] at hn
    have hreal : (A : ℝ) * (m : ℝ) = (n : ℝ) * (p : ℝ) := by
      have h1 := congrArg (· * (p : ℝ)) hn
      have h2 : (2 * Real.pi) * ((A : ℝ) * (m : ℝ)) = (2 * Real.pi) * ((n : ℝ) * (p : ℝ)) := by
        calc (2 * Real.pi) * ((A : ℝ) * (m : ℝ))
            = (A : ℝ) * (2 * Real.pi * (m : ℝ) / (p : ℝ)) * (p : ℝ) := by field_simp
          _ = (n : ℝ) * (2 * Real.pi) * (p : ℝ) := h1
          _ = (2 * Real.pi) * ((n : ℝ) * (p : ℝ)) := by ring
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2
    have hint : A * (m : ℤ) = n * (p : ℤ) := Int.cast_injective (by exact_mod_cast hreal)
    have hzmod : (A : ZMod p) * (m : ZMod p) = 0 := by
      rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨n, by linarith⟩
    calc (A : ZMod p) = (A : ZMod p) * ((2 : ZMod p) * (m : ZMod p)) := by rw [h2m, mul_one]
      _ = ((A : ZMod p) * (m : ZMod p)) * (2 : ZMod p) := by ring
      _ = 0 := by rw [hzmod, zero_mul]
  · intro hA
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA
    refine ⟨n * (m : ℤ), ?_⟩
    rw [zsmul_eq_mul, show (A : ℝ) = (p : ℝ) * (n : ℝ) from by exact_mod_cast hn]
    push_cast; field_simp; ring

/-! ### 2. `L(p, q)` Dirac eigenspaces, spherical realization, and representations (`§2.2`) -/

/-- Lifted `ℤ_p`-deck transformation operator on `PolySpinor` for `L(p, q)` (odd `p`). -/
def lensSpinDeckOp (p : ℕ) (q : (ZMod p)ˣ) : PolySpinor →ₗ[ℂ] PolySpinor :=
  spinTorusPolyAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val)

theorem lensSpinDeckOp_def (p : ℕ) (q : (ZMod p)ˣ) :
    lensSpinDeckOp p q = spinTorusPolyAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) :=
  (rfl)

/-- Application formula for the lifted `ℤ_p`-deck operator `lensSpinDeckOp p q`. -/
theorem lensSpinDeckOp_apply (p : ℕ) (q : (ZMod p)ˣ) (x : PolySpinor) :
    lensSpinDeckOp p q x =
      spinTorusPolyAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) x := (rfl)

/-- Positive polynomial Dirac eigenspace `E_k^+(p, q)` on `L(p, q)` at `k + 3 / 2`. -/
def DiracHarmonicEigenspacePlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Submodule ℂ PolySpinor :=
  HarmonicDiracPlus k ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id)

theorem DiracHarmonicEigenspacePlus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    DiracHarmonicEigenspacePlus p q k =
      HarmonicDiracPlus k ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id) := (rfl)

/-- Membership in `DiracHarmonicEigenspacePlus p q k` means membership in `HarmonicDiracPlus k`
and `ℤ_p`-invariance under `lensSpinDeckOp p q`. -/
theorem mem_DiracHarmonicEigenspacePlus_iff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) {x : PolySpinor} :
    x ∈ DiracHarmonicEigenspacePlus p q k ↔
      x ∈ HarmonicDiracPlus k ∧ lensSpinDeckOp p q x = x := by
  rw [DiracHarmonicEigenspacePlus_def, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Negative polynomial Dirac eigenspace `E_k^-(p, q)` on `L(p, q)` at `-(k + 3 / 2)`. -/
def DiracHarmonicEigenspaceMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Submodule ℂ PolySpinor :=
  HarmonicDiracMinus k ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id)

theorem DiracHarmonicEigenspaceMinus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    DiracHarmonicEigenspaceMinus p q k =
      HarmonicDiracMinus k ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id) := (rfl)

/-- Membership in `DiracHarmonicEigenspaceMinus p q k` means membership in `HarmonicDiracMinus k`
and `ℤ_p`-invariance under `lensSpinDeckOp p q`. -/
theorem mem_DiracHarmonicEigenspaceMinus_iff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) {x : PolySpinor} :
    x ∈ DiracHarmonicEigenspaceMinus p q k ↔
      x ∈ HarmonicDiracMinus k ∧ lensSpinDeckOp p q x = x := by
  rw [DiracHarmonicEigenspaceMinus_def, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Alias for the genuine positive Dirac eigenspace `E_k^+(p, q)` on `L(p, q)`. -/
abbrev DiracEigenspacePlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Submodule ℂ PolySpinor :=
  DiracHarmonicEigenspacePlus p q k

/-- Alias for the genuine negative Dirac eigenspace `E_k^-(p, q)` on `L(p, q)`. -/
abbrev DiracEigenspaceMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Submodule ℂ PolySpinor :=
  DiracHarmonicEigenspaceMinus p q k

instance instFiniteDimensionalDiracHarmonicEigenspacePlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    FiniteDimensional ℂ (DiracHarmonicEigenspacePlus p q k) := by
  rw [DiracHarmonicEigenspacePlus_def]; exact Submodule.finiteDimensional_of_le inf_le_left

instance instFiniteDimensionalDiracHarmonicEigenspaceMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    FiniteDimensional ℂ (DiracHarmonicEigenspaceMinus p q k) := by
  rw [DiracHarmonicEigenspaceMinus_def]; exact Submodule.finiteDimensional_of_le inf_le_left

/-- Spherical positive Dirac eigenspace `ℰ_k^+(p, q) ⊂ C(S³, ℂ²)` of `ℤ_p`-invariant spinors. -/
def DiracSphereEigenspacePlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Submodule ℂ C(S3Point, ℂ × ℂ) :=
  (DiracHarmonicEigenspacePlus p q k).map sphereSpinorEval

theorem DiracSphereEigenspacePlus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    DiracSphereEigenspacePlus p q k = (DiracHarmonicEigenspacePlus p q k).map sphereSpinorEval :=
  (rfl)

/-- Membership in `DiracSphereEigenspacePlus p q k` as the `sphereSpinorEval`-image of
`DiracHarmonicEigenspacePlus p q k`. -/
theorem mem_DiracSphereEigenspacePlus_iff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    {φ : C(S3Point, ℂ × ℂ)} :
    φ ∈ DiracSphereEigenspacePlus p q k ↔
      ∃ x ∈ DiracHarmonicEigenspacePlus p q k, sphereSpinorEval x = φ := by
  rw [DiracSphereEigenspacePlus_def, Submodule.mem_map]

/-- Spherical negative Dirac eigenspace `ℰ_k^-(p, q) ⊂ C(S³, ℂ²)` of `ℤ_p`-invariant spinors. -/
def DiracSphereEigenspaceMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) : Submodule ℂ C(S3Point, ℂ × ℂ) :=
  (DiracHarmonicEigenspaceMinus p q k).map sphereSpinorEval

theorem DiracSphereEigenspaceMinus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    DiracSphereEigenspaceMinus p q k =
      (DiracHarmonicEigenspaceMinus p q k).map sphereSpinorEval := (rfl)

/-- Membership in `DiracSphereEigenspaceMinus p q k` as the `sphereSpinorEval`-image of
`DiracHarmonicEigenspaceMinus p q k`. -/
theorem mem_DiracSphereEigenspaceMinus_iff (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    {φ : C(S3Point, ℂ × ℂ)} :
    φ ∈ DiracSphereEigenspaceMinus p q k ↔
      ∃ x ∈ DiracHarmonicEigenspaceMinus p q k, sphereSpinorEval x = φ := by
  rw [DiracSphereEigenspaceMinus_def, Submodule.mem_map]

private theorem finiteDimensional_map_sphereSpinorEval (S : Submodule ℂ PolySpinor)
    [FiniteDimensional ℂ S] : FiniteDimensional ℂ ↥(S.map sphereSpinorEval) := by
  rw [show S.map sphereSpinorEval = LinearMap.range (sphereSpinorEval.comp S.subtype) by
    ext φ; simp [Submodule.mem_map]]
  exact LinearMap.finiteDimensional_range _

instance instFiniteDimensionalDiracSphereEigenspacePlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    FiniteDimensional ℂ (DiracSphereEigenspacePlus p q k) := by
  rw [DiracSphereEigenspacePlus_def]; exact finiteDimensional_map_sphereSpinorEval _

instance instFiniteDimensionalDiracSphereEigenspaceMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    FiniteDimensional ℂ (DiracSphereEigenspaceMinus p q k) := by
  rw [DiracSphereEigenspaceMinus_def]; exact finiteDimensional_map_sphereSpinorEval _

/-- `sphereSpinorEval` is injective on `⨆ r ∈ Finset.antidiagonal K, BiharmonicSpinor r.1 r.2`,
since every component polynomial is homogeneous of total degree `K`. -/
theorem sphereSpinorEval_injOn_antidiag (K : ℕ) :
    Set.InjOn sphereSpinorEval
      ((⨆ r ∈ Finset.antidiagonal K, BiharmonicSpinor r.1 r.2 : Submodule ℂ PolySpinor) :
        Set PolySpinor) := by
  let H := MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin 2) ℂ K
  have hle : (⨆ r ∈ Finset.antidiagonal K, BiharmonicSpinor r.1 r.2) ≤ H.prod H := by
    refine iSup₂_le fun r hr x hx ↦ ?_
    have hrK : r.1 + r.2 = K := Finset.mem_antidiagonal.mp hr
    rw [mem_BiharmonicSpinor_iff] at hx
    exact ⟨(MvPolynomial.mem_homogeneousSubmodule K _).mpr
        (hrK ▸ (MvPolynomial.mem_biharmonicSubmodule_iff.mp hx.1).1.isHomogeneous),
      (MvPolynomial.mem_homogeneousSubmodule K _).mpr
        (hrK ▸ (MvPolynomial.mem_biharmonicSubmodule_iff.mp hx.2).1.isHomogeneous)⟩
  intro x hx y hy hxy
  have hsub : x - y ∈ H.prod H := hle (Submodule.sub_mem _ hx hy)
  have heval0 : sphereSpinorEval (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hc1 : MvPolynomial.complexSphereEval 2 (x - y).1 = 0 := by
    ext ζ; simpa [sphereSpinorEval_apply] using congrArg (fun f : C(S3Point, ℂ × ℂ) ↦ (f ζ).1)
      heval0
  have hc2 : MvPolynomial.complexSphereEval 2 (x - y).2 = 0 := by
    ext ζ; simpa [sphereSpinorEval_apply] using congrArg (fun f : C(S3Point, ℂ × ℂ) ↦ (f ζ).2)
      heval0
  exact sub_eq_zero.mp (Prod.ext
    (MvPolynomial.IsHomogeneous.eq_zero_of_complexSphereEval_eq_zero (m := 2) (d := K)
      ((MvPolynomial.mem_homogeneousSubmodule K _).mp hsub.1) hc1)
    (MvPolynomial.IsHomogeneous.eq_zero_of_complexSphereEval_eq_zero (m := 2) (d := K)
      ((MvPolynomial.mem_homogeneousSubmodule K _).mp hsub.2) hc2))

/-- `sphereSpinorEval` is injective on `HarmonicDiracPlus k`. -/
theorem sphereSpinorEval_injOn_harmonicDiracPlus (k : ℕ) :
    Set.InjOn sphereSpinorEval (HarmonicDiracPlus k : Set PolySpinor) :=
  (sphereSpinorEval_injOn_antidiag k).mono (by rw [HarmonicDiracPlus_def]; exact inf_le_left)

/-- `sphereSpinorEval` is injective on `HarmonicDiracMinus k`. -/
theorem sphereSpinorEval_injOn_harmonicDiracMinus (k : ℕ) :
    Set.InjOn sphereSpinorEval (HarmonicDiracMinus k : Set PolySpinor) :=
  (sphereSpinorEval_injOn_antidiag (k + 1)).mono
    (by rw [HarmonicDiracMinus_def]; exact inf_le_left)

private def equivMapSphereSpinor (S : Submodule ℂ PolySpinor)
    (hinj : Set.InjOn sphereSpinorEval (S : Set PolySpinor)) :
    S ≃ₗ[ℂ] S.map sphereSpinorEval :=
  (LinearEquiv.ofInjective (sphereSpinorEval.comp S.subtype)
      (fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 hxy))).trans
    (LinearEquiv.ofEq _ _ (by ext φ; simp [LinearMap.mem_range, Submodule.mem_map]))

/-- Linear isomorphism `DiracHarmonicEigenspacePlus p q k ≃ₗ[ℂ] DiracSphereEigenspacePlus p q k`
induced by `sphereSpinorEval`. -/
def diracHarmonicEquivSpherePlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    DiracHarmonicEigenspacePlus p q k ≃ₗ[ℂ] DiracSphereEigenspacePlus p q k :=
  equivMapSphereSpinor _ ((sphereSpinorEval_injOn_harmonicDiracPlus k).mono
    (by rw [DiracHarmonicEigenspacePlus_def]; exact inf_le_left))

@[simp]
theorem diracHarmonicEquivSpherePlus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    (x : DiracHarmonicEigenspacePlus p q k) :
    (diracHarmonicEquivSpherePlus p q k x : C(S3Point, ℂ × ℂ)) = sphereSpinorEval x.1 := (rfl)

/-- Linear isomorphism `DiracHarmonicEigenspaceMinus p q k ≃ₗ[ℂ] DiracSphereEigenspaceMinus p q k`
induced by `sphereSpinorEval`. -/
def diracHarmonicEquivSphereMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    DiracHarmonicEigenspaceMinus p q k ≃ₗ[ℂ] DiracSphereEigenspaceMinus p q k :=
  equivMapSphereSpinor _ ((sphereSpinorEval_injOn_harmonicDiracMinus k).mono
    (by rw [DiracHarmonicEigenspaceMinus_def]; exact inf_le_left))

@[simp]
theorem diracHarmonicEquivSphereMinus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    (x : DiracHarmonicEigenspaceMinus p q k) :
    (diracHarmonicEquivSphereMinus p q k x : C(S3Point, ℂ × ℂ)) = sphereSpinorEval x.1 := (rfl)

private theorem invLinearAct_one :
    invLinearAct 1 1 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℂ (Fin 2)) := by
  ext z i; fin_cases i <;> simp

private theorem invLinearAct_mul (u₁ v₁ u₂ v₂ : Circle) (z : EuclideanSpace ℂ (Fin 2)) :
    invLinearAct (u₁ * u₂) (v₁ * v₂) z = invLinearAct u₂ v₂ (invLinearAct u₁ v₁ z) := by
  ext i; fin_cases i <;> (simp [Circle.coe_mul, mul_pow]; ring)

private theorem continuous_invSphereAct (u v : Circle) : Continuous (invSphereAct u v) :=
  continuous_induced_rng.mpr (by
    change Continuous (fun ζ : S3Point ↦ (invSphereAct u v ζ : EuclideanSpace ℂ (Fin 2)))
    simp_rw [invSphereAct_coe]; exact (invLinearAct u v).continuous.comp continuous_subtype_val)

private theorem torusScalarPolyAct_one : torusScalarPolyAct 1 1 = AlgHom.id ℂ Poly4 := by
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  rcases s with r | r <;> fin_cases r <;> simp

private theorem torusScalarPolyAct_mul (u₁ v₁ u₂ v₂ : Circle) (p : Poly4) :
    torusScalarPolyAct (u₁ * u₂) (v₁ * v₂) p =
      torusScalarPolyAct u₁ v₁ (torusScalarPolyAct u₂ v₂ p) := by
  have hhom : torusScalarPolyAct (u₁ * u₂) (v₁ * v₂) =
      (torusScalarPolyAct u₁ v₁).comp (torusScalarPolyAct u₂ v₂) := by
    apply MvPolynomial.algHom_ext; intro s
    rcases s with r | r <;> fin_cases r <;>
      simp [smul_smul, Circle.coe_mul, mul_pow, mul_comm]
  exact AlgHom.congr_fun hhom p

/-- The identity element `(1, 1) ∈ T²` acts trivially via `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_one : spinTorusPolyAct 1 1 = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;>
    simp [spinTorusPolyAct_apply, torusScalarPolyAct_one]

/-- Multiplicativity of the polynomial spinor `T²`-action `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_mul (u₁ v₁ u₂ v₂ : Circle) (x : PolySpinor) :
    spinTorusPolyAct (u₁ * u₂) (v₁ * v₂) x =
      spinTorusPolyAct u₁ v₁ (spinTorusPolyAct u₂ v₂ x) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [spinTorusPolyAct_apply, map_smul, torusScalarPolyAct_mul, smul_smul,
      Circle.coe_mul, mul_inv] <;> congr 1 <;> ring

/-- Commutativity of the polynomial spinor `T²`-action `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_comm (u₁ v₁ u₂ v₂ : Circle) (x : PolySpinor) :
    spinTorusPolyAct u₁ v₁ (spinTorusPolyAct u₂ v₂ x) =
      spinTorusPolyAct u₂ v₂ (spinTorusPolyAct u₁ v₁ x) := by
  rw [← spinTorusPolyAct_mul, ← spinTorusPolyAct_mul, mul_comm u₁ u₂, mul_comm v₁ v₂]

private theorem spinTorusPolyAct_mem_antidiag {K : ℕ} {x : PolySpinor} (u v : Circle)
    (hx : x ∈ ⨆ r ∈ Finset.antidiagonal K, BiharmonicSpinor r.1 r.2) :
    spinTorusPolyAct u v x ∈ ⨆ r ∈ Finset.antidiagonal K, BiharmonicSpinor r.1 r.2 := by
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hx
  rw [← hy, map_sum]
  exact Submodule.sum_mem _ fun r hr ↦ Submodule.mem_iSup_of_mem r
    (Submodule.mem_iSup_of_mem hr (spinTorusPolyAct_mem_biharmonicSpinor u v (y r).2))

/-- `HarmonicDiracPlus k` is invariant under `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_mem_harmonicDiracPlus {k : ℕ} {x : PolySpinor} (u v : Circle)
    (hx : x ∈ HarmonicDiracPlus k) : spinTorusPolyAct u v x ∈ HarmonicDiracPlus k := by
  rw [mem_HarmonicDiracPlus_iff] at hx ⊢
  exact ⟨spinTorusPolyAct_mem_antidiag u v hx.1,
    by rw [diracPolyOp_spinTorusPolyAct, hx.2, map_smul]⟩

/-- `HarmonicDiracMinus k` is invariant under `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_mem_harmonicDiracMinus {k : ℕ} {x : PolySpinor} (u v : Circle)
    (hx : x ∈ HarmonicDiracMinus k) : spinTorusPolyAct u v x ∈ HarmonicDiracMinus k := by
  rw [mem_HarmonicDiracMinus_iff] at hx ⊢
  exact ⟨spinTorusPolyAct_mem_antidiag u v hx.1,
    by rw [diracPolyOp_spinTorusPolyAct, hx.2, map_smul]⟩

/-- `DiracHarmonicEigenspacePlus p q k` is invariant under `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_mem_diracEigenspacePlus {p : ℕ} {q : (ZMod p)ˣ} {k : ℕ}
    {x : PolySpinor} (u v : Circle) (hx : x ∈ DiracHarmonicEigenspacePlus p q k) :
    spinTorusPolyAct u v x ∈ DiracHarmonicEigenspacePlus p q k := by
  rw [mem_DiracHarmonicEigenspacePlus_iff] at hx ⊢
  exact ⟨spinTorusPolyAct_mem_harmonicDiracPlus u v hx.1,
    by rw [lensSpinDeckOp_apply, spinTorusPolyAct_comm, ← lensSpinDeckOp_apply, hx.2]⟩

/-- `DiracHarmonicEigenspaceMinus p q k` is invariant under `spinTorusPolyAct`. -/
theorem spinTorusPolyAct_mem_diracEigenspaceMinus {p : ℕ} {q : (ZMod p)ˣ} {k : ℕ}
    {x : PolySpinor} (u v : Circle) (hx : x ∈ DiracHarmonicEigenspaceMinus p q k) :
    spinTorusPolyAct u v x ∈ DiracHarmonicEigenspaceMinus p q k := by
  rw [mem_DiracHarmonicEigenspaceMinus_iff] at hx ⊢
  exact ⟨spinTorusPolyAct_mem_harmonicDiracMinus u v hx.1,
    by rw [lensSpinDeckOp_apply, spinTorusPolyAct_comm, ← lensSpinDeckOp_apply, hx.2]⟩

/-- Exact characterization of `DiracSphereEigenspacePlus p q k` as the `ℤ_p`-invariant
subspace of `SphereDiracPlus k`. -/
theorem diracSphereEigenspacePlus_eq_zpInvariant (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    (φ : C(S3Point, ℂ × ℂ)) :
    φ ∈ DiracSphereEigenspacePlus p q k ↔
      φ ∈ SphereDiracPlus k ∧
        spinTorusCircleAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) ⇑φ = ⇑φ := by
  constructor
  · intro hφ
    obtain ⟨x, hx, rfl⟩ := (mem_DiracSphereEigenspacePlus_iff p q k).mp hφ
    rw [mem_DiracHarmonicEigenspacePlus_iff] at hx
    refine ⟨mem_SphereDiracPlus_iff.mpr ⟨x, hx.1, rfl⟩, funext fun ζ ↦ ?_⟩
    rw [← sphereSpinorEval_spinTorusPolyAct, ← lensSpinDeckOp_apply, hx.2]
  · rintro ⟨hφ, hinv⟩
    obtain ⟨x, hx, rfl⟩ := mem_SphereDiracPlus_iff.mp hφ
    refine (mem_DiracSphereEigenspacePlus_iff p q k).mpr
      ⟨x, (mem_DiracHarmonicEigenspacePlus_iff p q k).mpr ⟨hx, ?_⟩, rfl⟩
    rw [lensSpinDeckOp_apply]
    refine sphereSpinorEval_injOn_harmonicDiracPlus k
      (spinTorusPolyAct_mem_harmonicDiracPlus _ _ hx) hx (ContinuousMap.ext fun ζ ↦ ?_)
    rw [sphereSpinorEval_spinTorusPolyAct]; exact congrFun hinv ζ

/-- Exact characterization of `DiracSphereEigenspaceMinus p q k` as the `ℤ_p`-invariant
subspace of `SphereDiracMinus k`. -/
theorem diracSphereEigenspaceMinus_eq_zpInvariant (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    (φ : C(S3Point, ℂ × ℂ)) :
    φ ∈ DiracSphereEigenspaceMinus p q k ↔
      φ ∈ SphereDiracMinus k ∧
        spinTorusCircleAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) ⇑φ = ⇑φ := by
  constructor
  · intro hφ
    obtain ⟨x, hx, rfl⟩ := (mem_DiracSphereEigenspaceMinus_iff p q k).mp hφ
    rw [mem_DiracHarmonicEigenspaceMinus_iff] at hx
    refine ⟨mem_SphereDiracMinus_iff.mpr ⟨x, hx.1, rfl⟩, funext fun ζ ↦ ?_⟩
    rw [← sphereSpinorEval_spinTorusPolyAct, ← lensSpinDeckOp_apply, hx.2]
  · rintro ⟨hφ, hinv⟩
    obtain ⟨x, hx, rfl⟩ := mem_SphereDiracMinus_iff.mp hφ
    refine (mem_DiracSphereEigenspaceMinus_iff p q k).mpr
      ⟨x, (mem_DiracHarmonicEigenspaceMinus_iff p q k).mpr ⟨hx, ?_⟩, rfl⟩
    rw [lensSpinDeckOp_apply]
    refine sphereSpinorEval_injOn_harmonicDiracMinus k
      (spinTorusPolyAct_mem_harmonicDiracMinus _ _ hx) hx (ContinuousMap.ext fun ζ ↦ ?_)
    rw [sphereSpinorEval_spinTorusPolyAct]; exact congrFun hinv ζ

/-- Every `φ ∈ DiracSphereEigenspacePlus p q k` satisfies `diracDiffOp φ = (k + 3/2) • φ` and
is `ℤ_p`-invariant on `S³`. -/
theorem diracDiffOp_eig_of_mem_diracSphereEigenspacePlus {p : ℕ} {q : (ZMod p)ˣ} {k : ℕ}
    {φ : C(S3Point, ℂ × ℂ)} (hφ : φ ∈ DiracSphereEigenspacePlus p q k) :
    spinTorusCircleAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) ⇑φ = ⇑φ ∧
      ∃ dφ : Fin 3 → S3Point → ℂ × ℂ,
        HasFlowDeriv φ dφ ∧ ∀ ζ : S3Point, diracDiffOp dφ φ ζ = ((k : ℂ) + 3 / 2) • φ ζ := by
  obtain ⟨x, hx, rfl⟩ := (mem_DiracSphereEigenspacePlus_iff p q k).mp hφ
  have hinv := ((diracSphereEigenspacePlus_eq_zpInvariant p q k (sphereSpinorEval x)).mp
    ((mem_DiracSphereEigenspacePlus_iff p q k).mpr ⟨x, hx, rfl⟩)).2
  rw [mem_DiracHarmonicEigenspacePlus_iff, mem_HarmonicDiracPlus_iff] at hx
  refine ⟨hinv, fun a ↦ sphereSpinorEval (spinorPolyFlowDeriv a x),
    hasFlowDeriv_sphereSpinorEval x, fun ζ ↦ ?_⟩
  rw [diracDiffOp_sphereSpinorEval, hx.1.2, map_smul, ContinuousMap.smul_apply]

/-- Every `φ ∈ DiracSphereEigenspaceMinus p q k` satisfies `diracDiffOp φ = -(k + 3/2) • φ` and
is `ℤ_p`-invariant on `S³`. -/
theorem diracDiffOp_eig_of_mem_diracSphereEigenspaceMinus {p : ℕ} {q : (ZMod p)ˣ} {k : ℕ}
    {φ : C(S3Point, ℂ × ℂ)} (hφ : φ ∈ DiracSphereEigenspaceMinus p q k) :
    spinTorusCircleAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) ⇑φ = ⇑φ ∧
      ∃ dφ : Fin 3 → S3Point → ℂ × ℂ,
        HasFlowDeriv φ dφ ∧ ∀ ζ : S3Point,
          diracDiffOp dφ φ ζ = (-((k : ℂ) + 3 / 2)) • φ ζ := by
  obtain ⟨x, hx, rfl⟩ := (mem_DiracSphereEigenspaceMinus_iff p q k).mp hφ
  have hinv := ((diracSphereEigenspaceMinus_eq_zpInvariant p q k (sphereSpinorEval x)).mp
    ((mem_DiracSphereEigenspaceMinus_iff p q k).mpr ⟨x, hx, rfl⟩)).2
  rw [mem_DiracHarmonicEigenspaceMinus_iff, mem_HarmonicDiracMinus_iff] at hx
  refine ⟨hinv, fun a ↦ sphereSpinorEval (spinorPolyFlowDeriv a x),
    hasFlowDeriv_sphereSpinorEval x, fun ζ ↦ ?_⟩
  rw [diracDiffOp_sphereSpinorEval, hx.1.2, map_smul, ContinuousMap.smul_apply]

/-- **Analytic `ℤ_p`-invariant eigenvector completeness on `L(p, q)`**: every nonzero `C¹`
`ℤ_p`-invariant eigenvector of `diracDiffOp` on `S³` belongs to `DiracSphereEigenspacePlus p q k`
(eigenvalue `k + 3 / 2`) or `DiracSphereEigenspaceMinus p q k` (eigenvalue `-(k + 3 / 2)`). -/
theorem diracDiffOp_zpInvariant_eigenvector_classification (p : ℕ) (q : (ZMod p)ˣ)
    {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ} {lam : ℂ}
    (hψ_cont : Continuous ψ) (hdψ_cont : ∀ a, Continuous (dψ a))
    (hψ : HasFlowDeriv ψ dψ) (hne : ψ ≠ 0)
    (hinv : spinTorusCircleAct (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val) ψ = ψ)
    (heig : ∀ ζ, diracDiffOp dψ ψ ζ = lam • ψ ζ) :
    (∃ k : ℕ, lam = (k : ℂ) + 3 / 2 ∧
        (⟨ψ, hψ_cont⟩ : C(S3Point, ℂ × ℂ)) ∈ DiracSphereEigenspacePlus p q k) ∨
      (∃ k : ℕ, lam = -((k : ℂ) + 3 / 2) ∧
        (⟨ψ, hψ_cont⟩ : C(S3Point, ℂ × ℂ)) ∈ DiracSphereEigenspaceMinus p q k) := by
  rcases diracDiffOp_eigenvector_classification hψ_cont hdψ_cont hψ hne heig with
    ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
  · exact Or.inl ⟨k, rfl, (diracSphereEigenspacePlus_eq_zpInvariant p q k _).mpr ⟨hk, hinv⟩⟩
  · exact Or.inr ⟨k, rfl, (diracSphereEigenspaceMinus_eq_zpInvariant p q k _).mpr ⟨hk, hinv⟩⟩

/-- Canonical embedding `Spin(2) →* T²` given by `u ↦ (u, 1)` (rotating `z₁`). -/
def spin2ToTorus : Spin2 →* CoordTorus2 := MonoidHom.prod spin2FundChar 1

@[simp]
theorem spin2ToTorus_apply (g : Spin2) : spin2ToTorus g = (spin2FundChar g, 1) := (rfl)

private def restrictTorusRep {M : Type*} [AddCommGroup M] [Module ℂ M]
    (act : Circle → Circle → M →ₗ[ℂ] M) (hone : act 1 1 = LinearMap.id)
    (hmul : ∀ u₁ v₁ u₂ v₂ x, act (u₁ * u₂) (v₁ * v₂) x = act u₁ v₁ (act u₂ v₂ x))
    (S : Submodule ℂ M) (hS : ∀ u v : Circle, ∀ x ∈ S, act u v x ∈ S) :
    Representation ℂ CoordTorus2 S where
  toFun g :=
    { toFun := fun x ↦ ⟨act g.1 g.2 x.1, hS g.1 g.2 x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change act 1 1 x.1 = x.1; rw [hone, LinearMap.id_apply])
  map_mul' g h := LinearMap.ext fun x ↦ Subtype.ext (hmul g.1 g.2 h.1 h.2 x.1)

/-- Genuine `T²`-representation on `DiracEigenspacePlus p q k`. -/
def diracTorusRepPlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ CoordTorus2 (DiracEigenspacePlus p q k) :=
  restrictTorusRep spinTorusPolyAct spinTorusPolyAct_one spinTorusPolyAct_mul
    (DiracEigenspacePlus p q k) (fun u v _ hx ↦ spinTorusPolyAct_mem_diracEigenspacePlus u v hx)

@[simp]
theorem diracTorusRepPlus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : CoordTorus2)
    (x : DiracEigenspacePlus p q k) :
    ((diracTorusRepPlus p q k g x : DiracEigenspacePlus p q k) : PolySpinor) =
      spinTorusPolyAct g.1 g.2 x.1 := (rfl)

/-- Genuine `T²`-representation on `DiracEigenspaceMinus p q k`. -/
def diracTorusRepMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ CoordTorus2 (DiracEigenspaceMinus p q k) :=
  restrictTorusRep spinTorusPolyAct spinTorusPolyAct_one spinTorusPolyAct_mul
    (DiracEigenspaceMinus p q k) (fun u v _ hx ↦ spinTorusPolyAct_mem_diracEigenspaceMinus u v hx)

@[simp]
theorem diracTorusRepMinus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : CoordTorus2)
    (x : DiracEigenspaceMinus p q k) :
    ((diracTorusRepMinus p q k g x : DiracEigenspaceMinus p q k) : PolySpinor) =
      spinTorusPolyAct g.1 g.2 x.1 := (rfl)

/-- Genuine `Spin(2)`-representation on `DiracEigenspacePlus p q k` rotating `z₁`. -/
def diracSpin2RepPlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ Spin2 (DiracEigenspacePlus p q k) :=
  (diracTorusRepPlus p q k).comp spin2ToTorus

theorem diracSpin2RepPlus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    diracSpin2RepPlus p q k = (diracTorusRepPlus p q k).comp spin2ToTorus := (rfl)

@[simp]
theorem diracSpin2RepPlus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : Spin2)
    (x : DiracEigenspacePlus p q k) :
    ((diracSpin2RepPlus p q k g x : DiracEigenspacePlus p q k) : PolySpinor) =
      spinTorusPolyAct (spin2FundChar g) 1 x.1 := (rfl)

/-- Genuine `Spin(2)`-representation on `DiracEigenspaceMinus p q k` rotating `z₁`. -/
def diracSpin2RepMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ Spin2 (DiracEigenspaceMinus p q k) :=
  (diracTorusRepMinus p q k).comp spin2ToTorus

theorem diracSpin2RepMinus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    diracSpin2RepMinus p q k = (diracTorusRepMinus p q k).comp spin2ToTorus := (rfl)

@[simp]
theorem diracSpin2RepMinus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : Spin2)
    (x : DiracEigenspaceMinus p q k) :
    ((diracSpin2RepMinus p q k g x : DiracEigenspaceMinus p q k) : PolySpinor) =
      spinTorusPolyAct (spin2FundChar g) 1 x.1 := (rfl)

/-- Continuous `T²`-action on `C(S3Point, ℂ × ℂ)` induced by `spinTorusCircleAct`. -/
def spinTorusContinuousAct (u v : Circle) : C(S3Point, ℂ × ℂ) →ₗ[ℂ] C(S3Point, ℂ × ℂ) where
  toFun φ :=
    ⟨spinTorusCircleAct u v ⇑φ, by
      have hcomp : Continuous (fun ζ : S3Point ↦ φ (invSphereAct u v ζ)) :=
        φ.continuous.comp (continuous_invSphereAct u v)
      have hfun : spinTorusCircleAct u v ⇑φ = fun ζ : S3Point ↦
          (((u : ℂ)⁻¹ * (v : ℂ)) * (φ (invSphereAct u v ζ)).1,
            ((u : ℂ) * (v : ℂ)⁻¹) * (φ (invSphereAct u v ζ)).2) := by
        funext ζ; simp [spinTorusCircleAct_def]
      rw [hfun]
      exact (continuous_const.mul (continuous_fst.comp hcomp)).prodMk
        (continuous_const.mul (continuous_snd.comp hcomp))⟩
  map_add' φ ψ := by ext ζ <;> simp [spinTorusCircleAct_def, mul_add]
  map_smul' c φ := by
    ext ζ <;>
      simp only [ContinuousMap.coe_smul, ContinuousMap.coe_mk, spinTorusCircleAct_def,
        Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      ring

@[simp]
theorem spinTorusContinuousAct_apply (u v : Circle) (φ : C(S3Point, ℂ × ℂ)) (ζ : S3Point) :
    spinTorusContinuousAct u v φ ζ = spinTorusCircleAct u v ⇑φ ζ := (rfl)

/-- Polynomial evaluation `sphereSpinorEval` intertwines `spinTorusPolyAct` with
`spinTorusContinuousAct`. -/
theorem spinTorusContinuousAct_sphereSpinorEval (u v : Circle) (x : PolySpinor) :
    spinTorusContinuousAct u v (sphereSpinorEval x) =
      sphereSpinorEval (spinTorusPolyAct u v x) :=
  ContinuousMap.ext fun ζ ↦ (sphereSpinorEval_spinTorusPolyAct u v x ζ).symm

private theorem spinTorusContinuousAct_one : spinTorusContinuousAct 1 1 = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ ContinuousMap.ext fun ζ ↦ ?_
  have hinv : invSphereAct 1 1 ζ = ζ := Subtype.ext (by simp [invSphereAct_coe, invLinearAct_one])
  simp [spinTorusCircleAct_def, hinv]

private theorem spinTorusContinuousAct_mul (u₁ v₁ u₂ v₂ : Circle) (φ : C(S3Point, ℂ × ℂ)) :
    spinTorusContinuousAct (u₁ * u₂) (v₁ * v₂) φ =
      spinTorusContinuousAct u₁ v₁ (spinTorusContinuousAct u₂ v₂ φ) := by
  ext1 ζ
  have hinv : invSphereAct (u₁ * u₂) (v₁ * v₂) ζ = invSphereAct u₂ v₂ (invSphereAct u₁ v₁ ζ) :=
    Subtype.ext (by simp [invSphereAct_coe, invLinearAct_mul])
  refine Prod.ext ?_ ?_ <;>
    simp only [spinTorusContinuousAct_apply, spinTorusCircleAct_fst, spinTorusCircleAct_snd,
      smul_eq_mul, Circle.coe_mul, hinv] <;> ring

/-- Genuine geometric `T²`-representation on `DiracSphereEigenspacePlus p q k`. -/
def diracSphereTorusRepPlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ CoordTorus2 (DiracSphereEigenspacePlus p q k) :=
  restrictTorusRep spinTorusContinuousAct spinTorusContinuousAct_one spinTorusContinuousAct_mul
    (DiracSphereEigenspacePlus p q k) fun u v _ hφ ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_DiracSphereEigenspacePlus_iff p q k).mp hφ
      exact (mem_DiracSphereEigenspacePlus_iff p q k).mpr
        ⟨spinTorusPolyAct u v x, spinTorusPolyAct_mem_diracEigenspacePlus u v hx,
          (spinTorusContinuousAct_sphereSpinorEval u v x).symm⟩

/-- Underlying `C(S3Point, ℂ × ℂ)` evaluation of `diracSphereTorusRepPlus p q k`. -/
theorem diracSphereTorusRepPlus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : CoordTorus2)
    (φ : DiracSphereEigenspacePlus p q k) :
    ((diracSphereTorusRepPlus p q k g φ : DiracSphereEigenspacePlus p q k) :
        C(S3Point, ℂ × ℂ)) =
      spinTorusContinuousAct g.1 g.2 φ.1 := (rfl)

/-- Genuine geometric `T²`-representation on `DiracSphereEigenspaceMinus p q k`. -/
def diracSphereTorusRepMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ CoordTorus2 (DiracSphereEigenspaceMinus p q k) :=
  restrictTorusRep spinTorusContinuousAct spinTorusContinuousAct_one spinTorusContinuousAct_mul
    (DiracSphereEigenspaceMinus p q k) fun u v _ hφ ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_DiracSphereEigenspaceMinus_iff p q k).mp hφ
      exact (mem_DiracSphereEigenspaceMinus_iff p q k).mpr
        ⟨spinTorusPolyAct u v x, spinTorusPolyAct_mem_diracEigenspaceMinus u v hx,
          (spinTorusContinuousAct_sphereSpinorEval u v x).symm⟩

/-- Underlying `C(S3Point, ℂ × ℂ)` evaluation of `diracSphereTorusRepMinus p q k`. -/
theorem diracSphereTorusRepMinus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : CoordTorus2)
    (φ : DiracSphereEigenspaceMinus p q k) :
    ((diracSphereTorusRepMinus p q k g φ : DiracSphereEigenspaceMinus p q k) :
        C(S3Point, ℂ × ℂ)) =
      spinTorusContinuousAct g.1 g.2 φ.1 := (rfl)

/-- Genuine geometric `Spin(2)`-representation on `DiracSphereEigenspacePlus p q k`. -/
def diracSphereSpin2RepPlus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ Spin2 (DiracSphereEigenspacePlus p q k) :=
  (diracSphereTorusRepPlus p q k).comp spin2ToTorus

theorem diracSphereSpin2RepPlus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    diracSphereSpin2RepPlus p q k = (diracSphereTorusRepPlus p q k).comp spin2ToTorus := (rfl)

/-- Underlying `C(S3Point, ℂ × ℂ)` evaluation of `diracSphereSpin2RepPlus p q k`. -/
theorem diracSphereSpin2RepPlus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : Spin2)
    (φ : DiracSphereEigenspacePlus p q k) :
    ((diracSphereSpin2RepPlus p q k g φ : DiracSphereEigenspacePlus p q k) :
        C(S3Point, ℂ × ℂ)) =
      spinTorusContinuousAct (spin2FundChar g) 1 φ.1 := (rfl)

/-- Genuine geometric `Spin(2)`-representation on `DiracSphereEigenspaceMinus p q k`. -/
def diracSphereSpin2RepMinus (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    Representation ℂ Spin2 (DiracSphereEigenspaceMinus p q k) :=
  (diracSphereTorusRepMinus p q k).comp spin2ToTorus

theorem diracSphereSpin2RepMinus_def (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    diracSphereSpin2RepMinus p q k = (diracSphereTorusRepMinus p q k).comp spin2ToTorus := (rfl)

/-- Underlying `C(S3Point, ℂ × ℂ)` evaluation of `diracSphereSpin2RepMinus p q k`. -/
theorem diracSphereSpin2RepMinus_apply (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) (g : Spin2)
    (φ : DiracSphereEigenspaceMinus p q k) :
    ((diracSphereSpin2RepMinus p q k g φ : DiracSphereEigenspaceMinus p q k) :
        C(S3Point, ℂ × ℂ)) =
      spinTorusContinuousAct (spin2FundChar g) 1 φ.1 := (rfl)

/-- `diracHarmonicEquivSpherePlus p q k` intertwines the polynomial and geometric
`T²`-representations `diracTorusRepPlus` and `diracSphereTorusRepPlus`. -/
theorem diracHarmonicEquivSpherePlus_intertwines (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    (g : CoordTorus2) (x : DiracEigenspacePlus p q k) :
    diracHarmonicEquivSpherePlus p q k (diracTorusRepPlus p q k g x) =
      diracSphereTorusRepPlus p q k g (diracHarmonicEquivSpherePlus p q k x) :=
  Subtype.ext <| (spinTorusContinuousAct_sphereSpinorEval g.1 g.2 x.1).symm

/-- `diracHarmonicEquivSphereMinus p q k` intertwines the polynomial and geometric
`T²`-representations `diracTorusRepMinus` and `diracSphereTorusRepMinus`. -/
theorem diracHarmonicEquivSphereMinus_intertwines (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ)
    (g : CoordTorus2) (x : DiracEigenspaceMinus p q k) :
    diracHarmonicEquivSphereMinus p q k (diracTorusRepMinus p q k g x) =
      diracSphereTorusRepMinus p q k g (diracHarmonicEquivSphereMinus p q k x) :=
  Subtype.ext <| (spinTorusContinuousAct_sphereSpinorEval g.1 g.2 x.1).symm

end Papers.arxiv_2606_06403
