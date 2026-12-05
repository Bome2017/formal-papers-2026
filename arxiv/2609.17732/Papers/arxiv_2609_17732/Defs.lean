module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artyom Kuninets, Ekaterina Malygina,
   Evgeniy Melnichuk, "A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes
   with Arbitrary Divisors", arXiv:2609.17732 (v1), https://arxiv.org/abs/2609.17732. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.TorsionBounds
public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import PaperLib.InformationTheory.Coding.SchurProductExt
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion

/-!
# Definitions for the Structural Attack on Elliptic-Code McEliece (`arXiv:2609.17732v1`)

Core definitions and foundational APIs for the formalization of Kuninets, Malygina, and Melnichuk
(`arXiv:2609.17732v1`):

1. **Elliptic Goppa codes & `P`-filtration (§2.1, §3.1, §3.1.1)**:
   `ellipticPlace`, `ellipticPointDivisor`, `ellipticGoppaCode`, dimension and designed minimum
   distance bounds, `avoidingTailSupport`, `pFiltrationV`, and `pFiltrationU`.
2. **McEliece elliptic cryptosystem key generation (`alg:McEliece_keygen`)**:
   `McElieceEllipticPublicKey`, `systematicGeneratorMatrix`, and `McElieceEllipticKey`.
3. **Shkuratov's attack objects (§3.2 `alg:a1`, `eq1`)**:
   `ShkuratovSystem`, `shkuratovG1`, `shkuratovG2`, `shkuratovG1Hat`, `shkuratovG2Hat`,
   `shkuratovCurveIsoX`, and `shkuratovCurveIsoY`.
4. **Riemann–Roch bases, involution, and fibre polynomials (§3.3, §3.4, App. A.1)**:
   `tangentSlope`, `rrDoublePoleFn`, `rrDoublePoleEval`, `rrInvolution`, `fibreQuadraticPoly`,
   `taylorExpandSeq`, `singlePointNumeratorPoly`, `singlePointBasisFn`, `chordLinearPoly`, and
   `doublePointBasisFn`.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti.AlgebraicGeometry

/-! ### 1. Elliptic Goppa codes and P-filtration -/

section EllipticGoppaCodes

variable {F ι : Type*} [Field F]

/-- The degree-one place of `W.toAffine.FunctionField` corresponding to a rational point
`Q : W.toAffine.Point`. -/
def ellipticPlace (W : WeierstrassCurve F) [W.IsElliptic] (Q : W.toAffine.Point) :
    TauCeti.Place F W.toAffine.FunctionField :=
  (W.toAffine.pointEquivDegreeOnePlace Q).1

/-- Definitional unfolding of `ellipticPlace`. -/
theorem ellipticPlace_def (W : WeierstrassCurve F) [W.IsElliptic] (Q : W.toAffine.Point) :
    ellipticPlace W Q = (W.toAffine.pointEquivDegreeOnePlace Q).1 := by rfl

/-- Every `ellipticPlace W Q` has residue degree `1`. -/
@[simp, grind =]
theorem ellipticPlace_degree (W : WeierstrassCurve F) [W.IsElliptic] (Q : W.toAffine.Point) :
    (ellipticPlace W Q).degree = 1 :=
  (W.toAffine.pointEquivDegreeOnePlace Q).2

/-- Distinct rational points determine distinct places of `W.toAffine.FunctionField`. -/
theorem ellipticPlace_injective (W : WeierstrassCurve F) [W.IsElliptic] :
    Function.Injective (ellipticPlace W) :=
  fun _ _ h ↦ (W.toAffine.pointEquivDegreeOnePlace).injective (Subtype.ext h)

/-- The point at infinity `0` maps to `TauCeti.Place.infinity W.toAffine`. -/
@[simp, grind =]
theorem ellipticPlace_zero (W : WeierstrassCurve F) [W.IsElliptic] :
    ellipticPlace W 0 = TauCeti.Place.infinity W.toAffine :=
  WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero W.toAffine

/-- A nonsingular affine point `(x, y)` maps to the normalized place of `(X - x, Y - y)`. -/
@[simp, grind =]
theorem ellipticPlace_some (W : WeierstrassCurve F) [W.IsElliptic] {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    ellipticPlace W (.some x y h) =
      TauCeti.Place.ofPrime F W.toAffine.FunctionField
        (WeierstrassCurve.Affine.CoordinateRing.pointPlace h.left) :=
  WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_some W.toAffine h

/-- The evaluation divisor `D = ∑ i, P_i` on `W` attached to a family `P : ι → W.toAffine.Point`.
-/
def ellipticPointDivisor (W : WeierstrassCurve F) [W.IsElliptic] [Fintype ι]
    (P : ι → W.toAffine.Point) : TauCeti.Divisor F W.toAffine.FunctionField :=
  TauCeti.Divisor.goppaEvalDivisor (ellipticPlace W ∘ P)

/-- Definitional unfolding of `ellipticPointDivisor`. -/
theorem ellipticPointDivisor_def (W : WeierstrassCurve F) [W.IsElliptic] [Fintype ι]
    (P : ι → W.toAffine.Point) :
    ellipticPointDivisor W P = TauCeti.Divisor.goppaEvalDivisor (ellipticPlace W ∘ P) := by rfl

/-- Every `ellipticPointDivisor W P` is effective. -/
@[simp]
theorem ellipticPointDivisor_nonneg (W : WeierstrassCurve F) [W.IsElliptic] [Fintype ι]
    (P : ι → W.toAffine.Point) : 0 ≤ ellipticPointDivisor W P :=
  TauCeti.Divisor.goppaEvalDivisor_nonneg _

/-- The degree of `ellipticPointDivisor W P` equals `Fintype.card ι`. -/
@[simp, grind =]
theorem degree_ellipticPointDivisor (W : WeierstrassCurve F) [W.IsElliptic] [Fintype ι]
    (P : ι → W.toAffine.Point) :
    TauCeti.Divisor.degree (ellipticPointDivisor W P) = Fintype.card ι :=
  TauCeti.Divisor.degree_goppaEvalDivisor fun i ↦ ellipticPlace_degree W (P i)

/-- The elliptic Goppa code `C_L(D, G)` on `W` attached to `P : ι → W.toAffine.Point` and divisor
`G` avoiding `P`. -/
def ellipticGoppaCode (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) : TauCeti.LinearCode F ι :=
  TauCeti.Divisor.goppaEvalCode (fun i ↦ ellipticPlace_degree W (P i)) hG

/-- Definitional unfolding of `ellipticGoppaCode`. -/
theorem ellipticGoppaCode_def (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) :
    ellipticGoppaCode W P G hG =
      TauCeti.Divisor.goppaEvalCode (fun i ↦ ellipticPlace_degree W (P i)) hG := by rfl

/-- Membership in `ellipticGoppaCode W P G hG` is evaluation of a function in `L(G)`. -/
@[simp, grind =]
theorem mem_ellipticGoppaCode_iff (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (c : ι → F) :
    c ∈ ellipticGoppaCode W P G hG ↔
      ∃ f : TauCeti.riemannRochSpace G,
        TauCeti.Divisor.goppaEvalLinearMap (fun i ↦ ellipticPlace_degree W (P i)) hG f = c :=
  TauCeti.Divisor.mem_goppaEvalCode_iff

/-- For an elliptic Goppa code with `0 < deg G < |ι|`, `(dim C_L(D, G) : ℤ) = deg G`. -/
theorem intCast_finrank_ellipticGoppaCode_of_degree_lt (W : WeierstrassCurve F) [W.IsElliptic]
    [Fintype ι] {P : ι → W.toAffine.Point} (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hpos : 0 < TauCeti.Divisor.degree G)
    (hlt : TauCeti.Divisor.degree G < Fintype.card ι) :
    (Module.finrank F (ellipticGoppaCode W P G hG) : ℤ) = TauCeti.Divisor.degree G := by
  have h := TauCeti.Divisor.finrank_goppaEvalCode_of_nonspecial W.toAffine.isFunctionField
    W.toAffine.isIntegrallyClosedIn_functionField ((ellipticPlace_injective W).comp hPinj)
    (fun i ↦ ellipticPlace_degree W (P i)) hG (by
      rw [W.toAffine.genus_functionField]; omega) hlt
  rw [W.toAffine.genus_functionField] at h
  rw [ellipticGoppaCode_def]
  omega

/-- For an elliptic Goppa code with `0 < deg G < |ι|`, `dim C_L(D, G) = (deg G).toNat`. -/
theorem finrank_ellipticGoppaCode_of_degree_lt (W : WeierstrassCurve F) [W.IsElliptic]
    [Fintype ι] {P : ι → W.toAffine.Point} (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hpos : 0 < TauCeti.Divisor.degree G)
    (hlt : TauCeti.Divisor.degree G < Fintype.card ι) :
    Module.finrank F (ellipticGoppaCode W P G hG) = (TauCeti.Divisor.degree G).toNat := by
  have h := intCast_finrank_ellipticGoppaCode_of_degree_lt W hPinj hG hpos hlt
  omega

/-- Designed minimum Hamming distance of an elliptic Goppa code: `|ι| - deg G ≤ d(C_L(D, G))`. -/
theorem sub_degree_le_hammingMinDist_ellipticGoppaCode [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] [Fintype ι] {P : ι → W.toAffine.Point} (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
    (hne : ellipticGoppaCode W P G hG ≠ ⊥) :
    (Fintype.card ι : ℤ) - TauCeti.Divisor.degree G ≤
      (Set.hammingMinDist (ellipticGoppaCode W P G hG : Set (ι → F)) : ℤ) :=
  TauCeti.Divisor.sub_degree_le_hammingMinDist_goppaEvalCode W.toAffine.isFunctionField
    ((ellipticPlace_injective W).comp hPinj) (fun i ↦ ellipticPlace_degree W (P i)) hG hne

/-- The divisor `m • P_{i₀}` vanishes at `P_j` for every `j ≠ i₀`. -/
theorem avoidingTailSupport_zero (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P) (i₀ : ι) (m : ℤ)
    (j : ({i₀}ᶜ : Set ι)) :
    (m • WeilDivisor.ofPoint (ellipticPlace W (P i₀))).coeff
      (ellipticPlace W (P j.1)) = 0 := by
  have hne : ellipticPlace W (P j.1) ≠ ellipticPlace W (P i₀) :=
    (ellipticPlace_injective W).ne (hPinj.ne j.2)
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]

/-- If `G` avoids `P`, then `G + m • P_{i₀}` vanishes at `P_j` for every `j ≠ i₀`. -/
theorem avoidingTailSupport (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) (m : ℤ)
    (j : ({i₀}ᶜ : Set ι)) :
    (G + m • WeilDivisor.ofPoint (ellipticPlace W (P i₀))).coeff
      (ellipticPlace W (P j.1)) = 0 := by
  rw [WeilDivisor.coeff_add, hG j.1, avoidingTailSupport_zero W P hPinj i₀ m j, add_zero]

/-- The `P`-filtration sequence `V_m = C_L(D - P_{i₀}, G + m P_{i₀})` on `({i₀}ᶜ : Set ι) → F`.
-/
def pFiltrationV (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) (m : ℤ) :
    TauCeti.LinearCode F ({i₀}ᶜ : Set ι) :=
  ellipticGoppaCode W (P ∘ Subtype.val)
    (G + m • WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
    (avoidingTailSupport W P hPinj hG i₀ m)

/-- Definitional unfolding of `pFiltrationV`. -/
theorem pFiltrationV_def (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) (m : ℤ) :
    pFiltrationV W P hPinj G hG i₀ m = ellipticGoppaCode W (P ∘ Subtype.val)
      (G + m • WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
      (avoidingTailSupport W P hPinj hG i₀ m) := by rfl

/-- Membership characterization for `pFiltrationV`. -/
@[simp, grind =]
theorem mem_pFiltrationV_iff (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (G : TauCeti.Divisor F W.toAffine.FunctionField)
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) (m : ℤ)
    (c : ({i₀}ᶜ : Set ι) → F) :
    c ∈ pFiltrationV W P hPinj G hG i₀ m ↔
      ∃ f : TauCeti.riemannRochSpace
          (G + m • WeilDivisor.ofPoint (ellipticPlace W (P i₀))),
        TauCeti.Divisor.goppaEvalLinearMap
          (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
          (avoidingTailSupport W P hPinj hG i₀ m) f = c :=
  mem_ellipticGoppaCode_iff W (P ∘ Subtype.val)
    (G + m • WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
    (avoidingTailSupport W P hPinj hG i₀ m) c

/-- The auxiliary `P`-filtration sequence `U_m = C_L(D - P_{i₀}, m P_{i₀})` on
`({i₀}ᶜ : Set ι) → F`. -/
def pFiltrationU (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (i₀ : ι) (m : ℤ) :
    TauCeti.LinearCode F ({i₀}ᶜ : Set ι) :=
  ellipticGoppaCode W (P ∘ Subtype.val)
    (m • WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
    (avoidingTailSupport_zero W P hPinj i₀ m)

/-- Definitional unfolding of `pFiltrationU`. -/
theorem pFiltrationU_def (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (i₀ : ι) (m : ℤ) :
    pFiltrationU W P hPinj i₀ m = ellipticGoppaCode W (P ∘ Subtype.val)
      (m • WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
      (avoidingTailSupport_zero W P hPinj i₀ m) := by rfl

/-- Membership characterization for `pFiltrationU`. -/
@[simp, grind =]
theorem mem_pFiltrationU_iff (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) (i₀ : ι) (m : ℤ) (c : ({i₀}ᶜ : Set ι) → F) :
    c ∈ pFiltrationU W P hPinj i₀ m ↔
      ∃ f : TauCeti.riemannRochSpace
          (m • WeilDivisor.ofPoint (ellipticPlace W (P i₀))),
        TauCeti.Divisor.goppaEvalLinearMap
          (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
          (avoidingTailSupport_zero W P hPinj i₀ m) f = c :=
  mem_ellipticGoppaCode_iff W (P ∘ Subtype.val)
    (m • WeilDivisor.ofPoint (ellipticPlace W (P i₀)))
    (avoidingTailSupport_zero W P hPinj i₀ m) c

end EllipticGoppaCodes

/-! ### 2. McEliece elliptic cryptosystem key generation (`alg:McEliece_keygen`) -/

section McElieceKeygen

/-- Public key `(E, G_pub, t)` of the McEliece cryptosystem on elliptic codes
(`alg:McEliece_keygen`), recording the systematic information coordinates `infoSet` and the
non-identity block `G_pub`. -/
structure McElieceEllipticPublicKey (F ι : Type*) [Field F] [Fintype ι] where
  /-- Public elliptic curve `W / F`. -/
  W : WeierstrassCurve F
  [isElliptic : W.IsElliptic]
  /-- Systematic information coordinates `infoSet ⊆ ι`. -/
  infoSet : Finset ι
  /-- Non-identity parity block `G_pub` of `(I_k | G_pub)`. -/
  G_pub : Matrix ↥(infoSet : Set ι) ↥((infoSet : Set ι)ᶜ) F
  /-- Target error-correction capability `t`. -/
  t : ℕ

instance instIsEllipticMcElieceEllipticPublicKey {F ι : Type*} [Field F] [Fintype ι]
    (pk : McElieceEllipticPublicKey F ι) : pk.W.IsElliptic :=
  pk.isElliptic

/-- The full systematic generator matrix `(I_k | G_pub)` in the original coordinate order `ι`,
reconstructed from a public key `pk`. -/
def systematicGeneratorMatrix {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (pk : McElieceEllipticPublicKey F ι) : Matrix ↥(pk.infoSet : Set ι) ι F :=
  fun (r : ↥(pk.infoSet : Set ι)) (i : ι) ↦
    if hi : i ∈ pk.infoSet then
      if (r : ι) = i then 1 else 0
    else pk.G_pub r ⟨i, hi⟩

/-- Definitional unfolding of `systematicGeneratorMatrix`. -/
theorem systematicGeneratorMatrix_def {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (pk : McElieceEllipticPublicKey F ι) :
    systematicGeneratorMatrix pk =
      fun (r : ↥(pk.infoSet : Set ι)) (i : ι) ↦
        if hi : i ∈ pk.infoSet then
          if (r : ι) = i then 1 else 0
        else pk.G_pub r ⟨i, hi⟩ := by rfl

/-- On information coordinates `i ∈ pk.infoSet`, `systematicGeneratorMatrix pk` equals the
identity matrix. -/
@[simp, grind =]
theorem systematicGeneratorMatrix_apply_mem {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (pk : McElieceEllipticPublicKey F ι) (r : ↥(pk.infoSet : Set ι)) {i : ι}
    (hi : i ∈ pk.infoSet) :
    systematicGeneratorMatrix pk r i =
      (1 : Matrix ↥(pk.infoSet : Set ι) ↥(pk.infoSet : Set ι) F) r ⟨i, hi⟩ := by
  simp only [systematicGeneratorMatrix_def, Matrix.one_apply, Subtype.ext_iff]
  split_ifs <;> rfl

/-- On complementary coordinates `i ∉ pk.infoSet`, `systematicGeneratorMatrix pk` equals
`pk.G_pub`. -/
@[simp, grind =]
theorem systematicGeneratorMatrix_apply_notMem {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (pk : McElieceEllipticPublicKey F ι) (r : ↥(pk.infoSet : Set ι)) {i : ι}
    (hi : i ∉ pk.infoSet) :
    systematicGeneratorMatrix pk r i = pk.G_pub r ⟨i, hi⟩ := by
  simp only [systematicGeneratorMatrix_def]
  split_ifs
  rfl

/-- Splitting `systematicGeneratorMatrix pk` along `infoSet` and its complement yields
`(I | G_pub)`. -/
@[grind =]
theorem systematicGeneratorMatrix_submatrix_sumCompl {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (pk : McElieceEllipticPublicKey F ι)
    [DecidablePred (· ∈ (pk.infoSet : Set ι))] :
    (systematicGeneratorMatrix pk).submatrix id (Equiv.Set.sumCompl (pk.infoSet : Set ι)) =
      Matrix.fromCols (1 : Matrix ↥(pk.infoSet : Set ι) ↥(pk.infoSet : Set ι) F) pk.G_pub := by
  ext r (j | j)
  · simp only [Matrix.submatrix_apply, id_eq, Equiv.Set.sumCompl_apply_inl,
      Matrix.fromCols_apply_inl, systematicGeneratorMatrix_apply_mem pk r
        (j.2 : (j : ι) ∈ pk.infoSet)]
  · simp only [Matrix.submatrix_apply, id_eq, Equiv.Set.sumCompl_apply_inr,
      Matrix.fromCols_apply_inr, systematicGeneratorMatrix_apply_notMem pk r
        (j.2 : (j : ι) ∉ pk.infoSet)]

/-- Complete key pair linking the public key `(W, infoSet, G_pub, t)` with the private divisors
`(D, G)` of `alg:McEliece_keygen`. -/
structure McElieceEllipticKey (F ι : Type*) [Field F] [Fintype ι] where
  /-- Public key `(W, infoSet, G_pub, t)`. -/
  pub : McElieceEllipticPublicKey F ι
  /-- Secret ordered evaluation points `P : ι → W(F)` defining `D = ∑ i, P i`. -/
  P : ι → pub.W.toAffine.Point
  hPinj : Function.Injective P
  /-- Secret effective divisor `G` on `W` disjoint from the support of `D`. -/
  G : TauCeti.Divisor F pub.W.toAffine.FunctionField
  hG_nonneg : 0 ≤ G
  hG : let _ := pub.isElliptic; ∀ i, G.coeff (ellipticPlace pub.W (P i)) = 0
  hInfo : let _ := pub.isElliptic
    TauCeti.IsInformationSet (ellipticGoppaCode pub.W P G hG) (pub.infoSet : Set ι)
  hPub : pub.G_pub = hInfo.generatorMatrix.submatrix id Subtype.val

/-- The systematic generator matrix reconstructed from `key.pub` equals `key.hInfo.generatorMatrix`.
-/
theorem systematicGeneratorMatrix_eq_generatorMatrix {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (key : McElieceEllipticKey F ι) :
    systematicGeneratorMatrix key.pub = key.hInfo.generatorMatrix := by
  classical
  ext r i
  by_cases hi : i ∈ key.pub.infoSet
  · have hsub := congrFun (congrFun key.hInfo.generatorMatrix_submatrix r) ⟨i, hi⟩
    rw [systematicGeneratorMatrix_apply_mem key.pub r hi]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, Subtype.ext_iff] at hsub ⊢
    by_cases hr : (r : ι) = i
    · simp only [hr, ↓reduceIte] at hsub ⊢
      exact hsub.symm
    · simp only [hr, ↓reduceIte] at hsub ⊢
      exact hsub.symm
  · rw [systematicGeneratorMatrix_apply_notMem key.pub r hi, key.hPub]
    rfl

/-- The systematic generator matrix reconstructed from `key.pub` generates the secret elliptic
Goppa code `ellipticGoppaCode key.pub.W key.P key.G key.hG`. -/
theorem generatedBy_systematicGeneratorMatrix {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (key : McElieceEllipticKey F ι) :
    (systematicGeneratorMatrix key.pub).generatedBy =
      ellipticGoppaCode key.pub.W key.P key.G key.hG := by
  rw [systematicGeneratorMatrix_eq_generatorMatrix key, key.hInfo.generatedBy_generatorMatrix]

end McElieceKeygen

/-! ### 3. Shkuratov's attack objects (§3.2 `alg:a1`, `eq1`) -/

section Shkuratov

/-- Parameters for the algebraic analysis of Shkuratov's attack (§3.2, `alg:a1`, `eq1`). -/
structure ShkuratovSystem (F : Type*) [Field F] where
  /-- Elliptic curve `W / F` in Weierstrass form. -/
  W : WeierstrassCurve F
  /-- Affine `x`-coordinate `x₀` of the anchor point `P_i = (x₀, y₀)`. -/
  x₀ : F
  /-- Constant numerator offset `a₀` in `g₁` and `g₂`. -/
  a₀ : F
  /-- Linear `(x - x₀)` numerator coefficient `a₁` in `g₁` and `g₂`. -/
  a₁ : F
  /-- Quadratic `(x - x₀)²` numerator coefficient `a₂` in `g₂`. -/
  a₂ : F
  /-- Scalar multiplier `a` on `g₁` in `ĝ₁ = a • g₁ + b`. -/
  a : F
  /-- Additive constant `b` in `ĝ₁ = a • g₁ + b`. -/
  b : F
  /-- Scalar multiplier `c` on `g₂` in `ĝ₂ = c • g₂ + l • g₁ + e`. -/
  c : F
  /-- Coefficient `l` of `g₁` in `ĝ₂ = c • g₂ + l • g₁ + e`. -/
  l : F
  /-- Additive constant `e` in `ĝ₂ = c • g₂ + l • g₁ + e`. -/
  e : F
  /-- Shift parameter `c₁` in `ĝ₂ + c₂ = (ĝ₁ + c₁) / (c₃(x - x₀))`. -/
  c₁ : F
  /-- Shift parameter `c₂` in `ĝ₂ + c₂ = (ĝ₁ + c₁) / (c₃(x - x₀))`. -/
  c₂ : F
  /-- Nonzero `x`-scaling `c₃` in `x' = c₃(x - x₀)`. -/
  c₃ : F
  ha : a ≠ 0
  hc : c ≠ 0
  hc₃ : c₃ ≠ 0

variable {F : Type*} [Field F]

/-- Basis function `g₁ = (y + a₀ + a₁(x - x₀)) / (x - x₀)²` in `W.toAffine.FunctionField`. -/
def shkuratovG1 (S : ShkuratovSystem F) : S.W.toAffine.FunctionField :=
  (S.W.toAffine.genericY + algebraMap F _ S.a₀ +
    S.a₁ • (S.W.toAffine.genericX - algebraMap F _ S.x₀)) /
    (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2

/-- Definitional unfolding of `shkuratovG1`. -/
theorem shkuratovG1_def (S : ShkuratovSystem F) :
    shkuratovG1 S =
      (S.W.toAffine.genericY + algebraMap F _ S.a₀ +
        S.a₁ • (S.W.toAffine.genericX - algebraMap F _ S.x₀)) /
        (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2 := by rfl

/-- Basis function `g₂ = (y + a₀ + a₁(x - x₀) + a₂(x - x₀)²) / (x - x₀)³` in
`W.toAffine.FunctionField`. -/
def shkuratovG2 (S : ShkuratovSystem F) : S.W.toAffine.FunctionField :=
  (S.W.toAffine.genericY + algebraMap F _ S.a₀ +
    S.a₁ • (S.W.toAffine.genericX - algebraMap F _ S.x₀) +
    S.a₂ • (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2) /
    (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 3

/-- Definitional unfolding of `shkuratovG2`. -/
theorem shkuratovG2_def (S : ShkuratovSystem F) :
    shkuratovG2 S =
      (S.W.toAffine.genericY + algebraMap F _ S.a₀ +
        S.a₁ • (S.W.toAffine.genericX - algebraMap F _ S.x₀) +
        S.a₂ • (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2) /
        (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 3 := by rfl

/-- Linear combination `ĝ₁ = a • g₁ + b` in `W.toAffine.FunctionField`. -/
def shkuratovG1Hat (S : ShkuratovSystem F) : S.W.toAffine.FunctionField :=
  S.a • shkuratovG1 S + algebraMap F _ S.b

/-- Definitional unfolding of `shkuratovG1Hat`. -/
theorem shkuratovG1Hat_def (S : ShkuratovSystem F) :
    shkuratovG1Hat S = S.a • shkuratovG1 S + algebraMap F _ S.b := by rfl

/-- Linear combination `ĝ₂ = c • g₂ + l • g₁ + e` in `W.toAffine.FunctionField`. -/
def shkuratovG2Hat (S : ShkuratovSystem F) : S.W.toAffine.FunctionField :=
  S.c • shkuratovG2 S + S.l • shkuratovG1 S + algebraMap F _ S.e

/-- Definitional unfolding of `shkuratovG2Hat`. -/
theorem shkuratovG2Hat_def (S : ShkuratovSystem F) :
    shkuratovG2Hat S = S.c • shkuratovG2 S + S.l • shkuratovG1 S + algebraMap F _ S.e := by rfl

/-- Isomorphism coordinate `x' = c₃ • (x - x₀)` from §3.2 (`alg:a1`). -/
def shkuratovCurveIsoX (S : ShkuratovSystem F) : S.W.toAffine.FunctionField :=
  S.c₃ • (S.W.toAffine.genericX - algebraMap F _ S.x₀)

/-- Definitional unfolding of `shkuratovCurveIsoX`. -/
theorem shkuratovCurveIsoX_def (S : ShkuratovSystem F) :
    shkuratovCurveIsoX S = S.c₃ • (S.W.toAffine.genericX - algebraMap F _ S.x₀) := by rfl

/-- Isomorphism coordinate `y' = a * c₃² • (y + a₀ + a₁(x - x₀)) + b * c₃² • (x - x₀)²` from
§3.2 (`alg:a1`). -/
def shkuratovCurveIsoY (S : ShkuratovSystem F) : S.W.toAffine.FunctionField :=
  (S.a * S.c₃ ^ 2) •
    (S.W.toAffine.genericY + algebraMap F _ S.a₀ +
      S.a₁ • (S.W.toAffine.genericX - algebraMap F _ S.x₀)) +
    (S.b * S.c₃ ^ 2) • (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2

/-- Definitional unfolding of `shkuratovCurveIsoY`. -/
theorem shkuratovCurveIsoY_def (S : ShkuratovSystem F) :
    shkuratovCurveIsoY S =
      (S.a * S.c₃ ^ 2) •
        (S.W.toAffine.genericY + algebraMap F _ S.a₀ +
          S.a₁ • (S.W.toAffine.genericX - algebraMap F _ S.x₀)) +
        (S.b * S.c₃ ^ 2) • (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2 := by rfl

/-- Product identity `ĝ₁ * (x')² = y'` verifying the coordinate transformation in `alg:a1`. -/
theorem shkuratovG1Hat_mul_shkuratovCurveIsoX_sq (S : ShkuratovSystem F) :
    shkuratovG1Hat S * shkuratovCurveIsoX S ^ 2 = shkuratovCurveIsoY S := by
  have hx0 : S.W.toAffine.genericX - algebraMap F _ S.x₀ ≠ 0 :=
    sub_ne_zero.mpr (S.W.toAffine.genericX_ne_algebraMap S.x₀)
  rw [shkuratovG1Hat_def, shkuratovG1_def, shkuratovCurveIsoX_def, shkuratovCurveIsoY_def]
  simp only [Algebra.smul_def, map_mul, map_pow]
  field_simp [hx0]

end Shkuratov

/-! ### 4. Riemann–Roch basis functions, involution, and fibre polynomials (§3.3–3.4, App. A.1) -/

section RiemannRochBases

variable {F : Type*} [Field F]

/-- Tangent slope `γ = (3α² + 2a₂α + a₄ - a₁β') / (2β' + a₁α + a₃)` at `(α, β')` on `W`. -/
def tangentSlope (W : WeierstrassCurve F) (α β' : F) : F :=
  (3 * α ^ 2 + 2 * W.a₂ * α + W.a₄ - W.a₁ * β') / (2 * β' + W.a₁ * α + W.a₃)

/-- Definitional unfolding of `tangentSlope`. -/
theorem tangentSlope_def (W : WeierstrassCurve F) (α β' : F) :
    tangentSlope W α β' =
      (3 * α ^ 2 + 2 * W.a₂ * α + W.a₄ - W.a₁ * β') / (2 * β' + W.a₁ * α + W.a₃) := by rfl

/-- Non-constant basis element `f₂^(P)` of `L(2P)` (`eq:U2_basis`) for `P = (α, β)` with
`-P = (α, W.toAffine.negY α β)`. -/
def rrDoublePoleFn [DecidableEq F] (W : WeierstrassCurve F) (α β : F) :
    W.toAffine.FunctionField :=
  if W.toAffine.negY α β = β then
    1 / (W.toAffine.genericX - algebraMap F _ α)
  else
    (W.toAffine.genericY - algebraMap F _ (W.toAffine.negY α β) -
      algebraMap F _ (tangentSlope W α (W.toAffine.negY α β)) *
        (W.toAffine.genericX - algebraMap F _ α)) /
      (W.toAffine.genericX - algebraMap F _ α) ^ 2

/-- Definitional unfolding of `rrDoublePoleFn`. -/
theorem rrDoublePoleFn_def [DecidableEq F] (W : WeierstrassCurve F) (α β : F) :
    rrDoublePoleFn W α β =
      if W.toAffine.negY α β = β then
        1 / (W.toAffine.genericX - algebraMap F _ α)
      else
        (W.toAffine.genericY - algebraMap F _ (W.toAffine.negY α β) -
          algebraMap F _ (tangentSlope W α (W.toAffine.negY α β)) *
            (W.toAffine.genericX - algebraMap F _ α)) /
          (W.toAffine.genericX - algebraMap F _ α) ^ 2 := by rfl

/-- When `(α, β)` is `2`-torsion (`-P = P`), `rrDoublePoleFn W α β = 1 / (x - α)`. -/
theorem rrDoublePoleFn_of_twoTorsion [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (h : W.toAffine.negY α β = β) :
    rrDoublePoleFn W α β = 1 / (W.toAffine.genericX - algebraMap F _ α) := by
  rw [rrDoublePoleFn_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- When `(α, β)` is not `2`-torsion (`-P ≠ P`), `rrDoublePoleFn W α β` is the tangent-line
quotient `(y - β' - γ(x - α)) / (x - α)²`. -/
theorem rrDoublePoleFn_of_not_twoTorsion [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (h : W.toAffine.negY α β ≠ β) :
    rrDoublePoleFn W α β =
      (W.toAffine.genericY - algebraMap F _ (W.toAffine.negY α β) -
        algebraMap F _ (tangentSlope W α (W.toAffine.negY α β)) *
          (W.toAffine.genericX - algebraMap F _ α)) /
        (W.toAffine.genericX - algebraMap F _ α) ^ 2 := by
  rw [rrDoublePoleFn_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Scalar evaluation formula for `f₂^(P)` at an affine point `(x, y)`. -/
def rrDoublePoleEval [DecidableEq F] (W : WeierstrassCurve F) (α β x y : F) : F :=
  if W.toAffine.negY α β = β then
    1 / (x - α)
  else
    (y - W.toAffine.negY α β - tangentSlope W α (W.toAffine.negY α β) * (x - α)) /
      (x - α) ^ 2

/-- Definitional unfolding of `rrDoublePoleEval`. -/
theorem rrDoublePoleEval_def [DecidableEq F] (W : WeierstrassCurve F) (α β x y : F) :
    rrDoublePoleEval W α β x y =
      if W.toAffine.negY α β = β then
        1 / (x - α)
      else
        (y - W.toAffine.negY α β - tangentSlope W α (W.toAffine.negY α β) * (x - α)) /
          (x - α) ^ 2 := by rfl

/-- Scalar evaluation of `f₂^(P)` when `P` is `2`-torsion. -/
theorem rrDoublePoleEval_of_twoTorsion [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (x y : F) (h : W.toAffine.negY α β = β) :
    rrDoublePoleEval W α β x y = 1 / (x - α) := by
  rw [rrDoublePoleEval_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Scalar evaluation of `f₂^(P)` when `P` is not `2`-torsion. -/
theorem rrDoublePoleEval_of_not_twoTorsion [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (x y : F) (h : W.toAffine.negY α β ≠ β) :
    rrDoublePoleEval W α β x y =
      (y - W.toAffine.negY α β - tangentSlope W α (W.toAffine.negY α β) * (x - α)) /
        (x - α) ^ 2 := by
  rw [rrDoublePoleEval_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Quadratic polynomial `λ² X² + (2λγ - 1) X + (2λβ' + γ² - 3α)` (`eq:quadratic_fibre`) whose
roots `d = x - α` cut out the fibres of `f₂^(P)`. -/
def fibreQuadraticPoly (α β' γ lam : F) : F[X] :=
  Polynomial.C (lam ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * lam * γ - 1) * Polynomial.X +
    Polynomial.C (2 * lam * β' + γ ^ 2 - 3 * α)

/-- Definitional unfolding of `fibreQuadraticPoly`. -/
theorem fibreQuadraticPoly_def (α β' γ lam : F) :
    fibreQuadraticPoly α β' γ lam =
      Polynomial.C (lam ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * lam * γ - 1) * Polynomial.X +
        Polynomial.C (2 * lam * β' + γ ^ 2 - 3 * α) := by rfl

/-- Evaluation formula for `fibreQuadraticPoly`. -/
@[simp, grind =]
theorem fibreQuadraticPoly_eval (α β' γ lam d : F) :
    (fibreQuadraticPoly α β' γ lam).eval d =
      lam ^ 2 * d ^ 2 + (2 * lam * γ - 1) * d + (2 * lam * β' + γ ^ 2 - 3 * α) := by
  rw [fibreQuadraticPoly_def]
  simp

/-- Taylor expansion coefficients `c_j` of `y = β' + ∑_{j ≥ 1} c_j (x - α)^j` at `(α, β')` on
`W` (`alg:R-R_single_char_2_3`, generalized to full Weierstrass form). -/
def taylorExpandSeq (W : WeierstrassCurve F) (α β' : F) : ℕ → F
  | 0 => 0
  | 1 => tangentSlope W α β'
  | j + 2 =>
    let rhs : F := if j = 0 then 3 * α + W.a₂ else if j = 1 then 1 else 0
    (rhs - W.a₁ * taylorExpandSeq W α β' (j + 1) -
      ∑ i ∈ (Finset.Ico 1 (j + 2)).attach,
        taylorExpandSeq W α β' i.1 * taylorExpandSeq W α β' (j + 2 - i.1)) /
      (2 * β' + W.a₁ * α + W.a₃)
termination_by n => n
decreasing_by
  all_goals
    (try have hi := Finset.mem_Ico.mp i.2)
    omega

/-- Zero-th Taylor coefficient `c₀ = 0`. -/
@[simp, grind =]
theorem taylorExpandSeq_zero (W : WeierstrassCurve F) (α β' : F) :
    taylorExpandSeq W α β' 0 = 0 := by
  rw [taylorExpandSeq]

/-- First Taylor coefficient `c₁ = tangentSlope W α β'`. -/
@[simp, grind =]
theorem taylorExpandSeq_one (W : WeierstrassCurve F) (α β' : F) :
    taylorExpandSeq W α β' 1 = tangentSlope W α β' := by
  rw [taylorExpandSeq]

/-- Recurrence for `c_j` when `j ≥ 2` (`alg:R-R_single_char_2_3`). -/
theorem taylorExpandSeq_of_two_le (W : WeierstrassCurve F) (α β' : F) {j : ℕ} (hj : 2 ≤ j) :
    taylorExpandSeq W α β' j =
      (((if j = 2 then 3 * α + W.a₂ else if j = 3 then 1 else 0) -
          W.a₁ * taylorExpandSeq W α β' (j - 1) -
          ∑ i ∈ Finset.Ico 1 j,
            taylorExpandSeq W α β' i * taylorExpandSeq W α β' (j - i)) /
        (2 * β' + W.a₁ * α + W.a₃)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [taylorExpandSeq]
  have hm2 : (m + 2 = 2) ↔ (m = 0) := by omega
  have hm3 : (m + 2 = 3) ↔ (m = 1) := by omega
  have hsub : m + 2 - 1 = m + 1 := by omega
  simp only [hm2, hm3, hsub]
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (m + 2))
    fun i ↦ taylorExpandSeq W α β' i * taylorExpandSeq W α β' (m + 2 - i)

/-- Numerator polynomial `A_s(X) = -β' - ∑_{j=1}^{s-1} c_j (X - α)^j` (`alg:R-R_single_char_2_3`,
`lem:R-R_single`). -/
def singlePointNumeratorPoly (W : WeierstrassCurve F) (α β' : F) (s : ℕ) : F[X] :=
  -Polynomial.C β' -
    ∑ j ∈ Finset.Ico 1 s,
      Polynomial.C (taylorExpandSeq W α β' j) * (Polynomial.X - Polynomial.C α) ^ j

/-- Definitional unfolding of `singlePointNumeratorPoly`. -/
theorem singlePointNumeratorPoly_def (W : WeierstrassCurve F) (α β' : F) (s : ℕ) :
    singlePointNumeratorPoly W α β' s =
      -Polynomial.C β' -
        ∑ j ∈ Finset.Ico 1 s,
          Polynomial.C (taylorExpandSeq W α β' j) * (Polynomial.X - Polynomial.C α) ^ j := by rfl

/-- Evaluation formula for `singlePointNumeratorPoly`. -/
@[simp, grind =]
theorem singlePointNumeratorPoly_eval (W : WeierstrassCurve F) (α β' : F) (s : ℕ) (x : F) :
    (singlePointNumeratorPoly W α β' s).eval x =
      -β' - ∑ j ∈ Finset.Ico 1 s, taylorExpandSeq W α β' j * (x - α) ^ j := by
  rw [singlePointNumeratorPoly_def, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom x, map_sum]
  simp

/-- Single-point Riemann–Roch basis function `f_s` for `L(k P)` (`lem:R-R_single`,
`th:R-R_Arbitrary`). -/
def singlePointBasisFn [DecidableEq F] (W : WeierstrassCurve F) (α β : F) (s : ℕ) :
    W.toAffine.FunctionField :=
  if W.toAffine.negY α β = β then
    if s % 2 = 0 then
      1 / (W.toAffine.genericX - algebraMap F _ α) ^ (s / 2)
    else
      (W.toAffine.genericY - algebraMap F _ β) /
        (W.toAffine.genericX - algebraMap F _ α) ^ ((s + 1) / 2)
  else
    (W.toAffine.genericY +
      algebraMap F[X] _ (singlePointNumeratorPoly W α (W.toAffine.negY α β) s)) /
      (W.toAffine.genericX - algebraMap F _ α) ^ s

/-- Definitional unfolding of `singlePointBasisFn`. -/
theorem singlePointBasisFn_def [DecidableEq F] (W : WeierstrassCurve F) (α β : F) (s : ℕ) :
    singlePointBasisFn W α β s =
      if W.toAffine.negY α β = β then
        if s % 2 = 0 then
          1 / (W.toAffine.genericX - algebraMap F _ α) ^ (s / 2)
        else
          (W.toAffine.genericY - algebraMap F _ β) /
            (W.toAffine.genericX - algebraMap F _ α) ^ ((s + 1) / 2)
      else
        (W.toAffine.genericY +
          algebraMap F[X] _ (singlePointNumeratorPoly W α (W.toAffine.negY α β) s)) /
          (W.toAffine.genericX - algebraMap F _ α) ^ s := by rfl

/-- Single-point basis function for `P ∈ E[2]` and even `s`. -/
theorem singlePointBasisFn_of_twoTorsion_even [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (h : W.toAffine.negY α β = β) {s : ℕ} (hs : Even s) :
    singlePointBasisFn W α β s = 1 / (W.toAffine.genericX - algebraMap F _ α) ^ (s / 2) := by
  have hmod : s % 2 = 0 := Nat.even_iff.mp hs
  rw [singlePointBasisFn_def, ite_eq_left_of_eq_true _ _ (eq_true h),
    ite_eq_left_of_eq_true _ _ (eq_true hmod)]

/-- Single-point basis function for `P ∈ E[2]` and odd `s`. -/
theorem singlePointBasisFn_of_twoTorsion_odd [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (h : W.toAffine.negY α β = β) {s : ℕ} (hs : Odd s) :
    singlePointBasisFn W α β s =
      (W.toAffine.genericY - algebraMap F _ β) /
        (W.toAffine.genericX - algebraMap F _ α) ^ ((s + 1) / 2) := by
  have hmod : s % 2 ≠ 0 := by rw [Nat.odd_iff.mp hs]; decide
  rw [singlePointBasisFn_def, ite_eq_left_of_eq_true _ _ (eq_true h),
    ite_eq_right_of_eq_false _ _ (eq_false hmod)]

/-- Single-point basis function for `P ∉ E[2]`. -/
theorem singlePointBasisFn_of_not_twoTorsion [DecidableEq F] (W : WeierstrassCurve F) {α β : F}
    (h : W.toAffine.negY α β ≠ β) (s : ℕ) :
    singlePointBasisFn W α β s =
      (W.toAffine.genericY +
        algebraMap F[X] _ (singlePointNumeratorPoly W α (W.toAffine.negY α β) s)) /
        (W.toAffine.genericX - algebraMap F _ α) ^ s := by
  rw [singlePointBasisFn_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- At `s = 2`, `singlePointBasisFn` coincides with `rrDoublePoleFn`. -/
theorem singlePointBasisFn_two [DecidableEq F] (W : WeierstrassCurve F) (α β : F) :
    singlePointBasisFn W α β 2 = rrDoublePoleFn W α β := by
  by_cases h : W.toAffine.negY α β = β
  · rw [singlePointBasisFn_of_twoTorsion_even W h even_two, rrDoublePoleFn_of_twoTorsion W h]
    norm_num
  · rw [singlePointBasisFn_of_not_twoTorsion W h 2, rrDoublePoleFn_of_not_twoTorsion W h,
      singlePointNumeratorPoly_def]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton, taylorExpandSeq_one, pow_one]
    simp only [map_sub, map_neg, map_mul, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField,
      ← W.toAffine.genericX_eq_algebraMap]
    ring

/-- Linear polynomial `B_{i,j}(X)` (`th:R-R_Arbitrary`) cutting out the chord through
`-P_i` and `-P_j`. -/
def chordLinearPoly (W : WeierstrassCurve F) (α₁ β₁ α₂ β₂ : F) : F[X] :=
  Polynomial.C ((β₂ - β₁) / (α₂ - α₁) + W.a₁) * Polynomial.X +
    Polynomial.C ((β₁ + W.a₁ * α₁ + W.a₃) - ((β₂ - β₁) / (α₂ - α₁) + W.a₁) * α₁)

/-- Definitional unfolding of `chordLinearPoly`. -/
theorem chordLinearPoly_def (W : WeierstrassCurve F) (α₁ β₁ α₂ β₂ : F) :
    chordLinearPoly W α₁ β₁ α₂ β₂ =
      Polynomial.C ((β₂ - β₁) / (α₂ - α₁) + W.a₁) * Polynomial.X +
        Polynomial.C ((β₁ + W.a₁ * α₁ + W.a₃) - ((β₂ - β₁) / (α₂ - α₁) + W.a₁) * α₁) := by rfl

/-- Evaluation formula for `chordLinearPoly`. -/
@[simp, grind =]
theorem chordLinearPoly_eval (W : WeierstrassCurve F) (α₁ β₁ α₂ β₂ x : F) :
    (chordLinearPoly W α₁ β₁ α₂ β₂).eval x =
      ((β₂ - β₁) / (α₂ - α₁) + W.a₁) * x +
        ((β₁ + W.a₁ * α₁ + W.a₃) - ((β₂ - β₁) / (α₂ - α₁) + W.a₁) * α₁) := by
  rw [chordLinearPoly_def]
  simp

/-- Double-point basis function `g_{i,j}` (`th:R-R_Arbitrary`) with simple poles at `P_i` and
`P_j`. -/
def doublePointBasisFn [DecidableEq F] (W : WeierstrassCurve F) (α₁ β₁ α₂ β₂ : F) :
    W.toAffine.FunctionField :=
  if α₁ = α₂ then
    1 / (W.toAffine.genericX - algebraMap F _ α₁)
  else
    (W.toAffine.genericY + algebraMap F[X] _ (chordLinearPoly W α₁ β₁ α₂ β₂)) /
      ((W.toAffine.genericX - algebraMap F _ α₁) * (W.toAffine.genericX - algebraMap F _ α₂))

/-- Definitional unfolding of `doublePointBasisFn`. -/
theorem doublePointBasisFn_def [DecidableEq F] (W : WeierstrassCurve F) (α₁ β₁ α₂ β₂ : F) :
    doublePointBasisFn W α₁ β₁ α₂ β₂ =
      if α₁ = α₂ then
        1 / (W.toAffine.genericX - algebraMap F _ α₁)
      else
        (W.toAffine.genericY + algebraMap F[X] _ (chordLinearPoly W α₁ β₁ α₂ β₂)) /
          ((W.toAffine.genericX - algebraMap F _ α₁) *
            (W.toAffine.genericX - algebraMap F _ α₂)) := by rfl

/-- When `α₁ = α₂`, `doublePointBasisFn W α₁ β₁ α₂ β₂ = 1 / (x - α₁)`. -/
theorem doublePointBasisFn_of_eq [DecidableEq F] (W : WeierstrassCurve F)
    {α₁ β₁ α₂ β₂ : F} (h : α₁ = α₂) :
    doublePointBasisFn W α₁ β₁ α₂ β₂ = 1 / (W.toAffine.genericX - algebraMap F _ α₁) := by
  rw [doublePointBasisFn_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- When `α₁ ≠ α₂`, `doublePointBasisFn W α₁ β₁ α₂ β₂` is `(y + B_{i,j}(x)) / ((x - α₁)(x - α₂))`.
-/
theorem doublePointBasisFn_of_ne [DecidableEq F] (W : WeierstrassCurve F)
    {α₁ β₁ α₂ β₂ : F} (h : α₁ ≠ α₂) :
    doublePointBasisFn W α₁ β₁ α₂ β₂ =
      (W.toAffine.genericY + algebraMap F[X] _ (chordLinearPoly W α₁ β₁ α₂ β₂)) /
        ((W.toAffine.genericX - algebraMap F _ α₁) *
          (W.toAffine.genericX - algebraMap F _ α₂)) := by
  rw [doublePointBasisFn_def, ite_eq_right_of_eq_false _ _ (eq_false h)]

end RiemannRochBases

section Involution

variable {F : Type*} [Field F] [DecidableEq F]

/-- The elliptic involution `τ_P(R) = [2]P ⊖ R` (`lem:involution`). -/
def rrInvolution (W : WeierstrassCurve F) (P R : W.toAffine.Point) : W.toAffine.Point :=
  (2 : ℤ) • P - R

/-- Definitional unfolding of `rrInvolution`. -/
theorem rrInvolution_def (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    rrInvolution W P = fun R ↦ (2 : ℤ) • P - R := by rfl

/-- Pointwise evaluation formula for `rrInvolution`. -/
@[simp, grind =]
theorem rrInvolution_apply (W : WeierstrassCurve F) (P R : W.toAffine.Point) :
    rrInvolution W P R = (2 : ℤ) • P - R := by rfl

/-- `rrInvolution W P` is an involution: `τ_P(τ_P(R)) = R`. -/
@[grind =]
theorem rrInvolution_rrInvolution (W : WeierstrassCurve F) (P R : W.toAffine.Point) :
    rrInvolution W P (rrInvolution W P R) = R := by
  simp only [rrInvolution_apply, sub_sub_cancel]

end Involution

end Papers.arxiv_2609_17732

end
