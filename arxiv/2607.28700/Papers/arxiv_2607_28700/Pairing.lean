module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Bridging
   the Gap Between PHE and FHE: A Performance and Trade-off Analysis of The Somewhat Homomorphic
   BGN Cryptosystem", arXiv:2607.28700, https://arxiv.org/abs/2607.28700. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2607_28700.Curve

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Galois

/-!
# Quadratic Extension Field, Distortion Map, and Modified Weil Pairing (`arXiv:2607.28700`, §2.3)

This module constructs the quadratic extension field `𝔽_{p²} = 𝔽_p[i]` (`i² = -1`), the distortion
automorphism `φ(x, y) = (-x, i·y)` on the supersingular elliptic curve `E : y² = x³ + x`, and the
modified Weil pairing `ê : E(𝔽_p)[n] × E(𝔽_p)[n] → μ_n(𝔽_{p²}) ⊆ 𝔽_{p²}^*` used for Layer-2
homomorphic multiplication in Section 2.3 (Equation (8), `main.tex:206-239`) of `arXiv:2607.28700`.

## Main definitions

* `Papers.arxiv_2607_28700.BGNTargetField`: the quadratic extension `𝔽_p[i]` represented as
  `QuadraticAlgebra (ZMod p) (-1) 0` (complex coordinates `(a, b) = a + b · i` with `i² = -1`,
  `main.tex:211`).
* `Papers.arxiv_2607_28700.distortionAut`: the distortion group automorphism
  `φ(x, y) = (-x, i · y)` on `E(𝔽_{p²})` (`main.tex:238`).
* `Papers.arxiv_2607_28700.modifiedWeilPairing` and `modifiedWeilPairingMul`: the non-degenerate
  bilinear map `ê(P, Q) = e_n(ι(P), φ(ι(Q)))` landing in `rootsOfUnity n (BGNTargetField p)`
  (Equation (8), `main.tex:209`), obtained by Galois descent from `TauCeti.Isogeny.weilPairing`.

## Main results

* `Papers.arxiv_2607_28700.card_targetField`: `#𝔽_{p²} = p²`.
* `Papers.arxiv_2607_28700.isPrimitiveRoot_modifiedWeilPairingMul_self`: for any point
  `G ∈ E(𝔽_p)` of odd order `n` coprime to `p`, `ê(G, G)` is a primitive `n`-th root of unity in
  `𝔽_{p²}`, so `orderOf (ê(G, G)) = n` (non-degeneracy of the modified pairing, `main.tex:207-218`).
-/

public section

namespace Papers.arxiv_2607_28700

open WeierstrassCurve

/-- The quadratic extension field `𝔽_{p²} = 𝔽_p[i]` with `i² = -1`, represented as complex pairs
`(a, b) = a + b · i` (`main.tex:211`). -/
abbrev BGNTargetField (p : ℕ) :=
  QuadraticAlgebra (ZMod p) (-1) 0

/-- The distinguished square root of `-1` in `BGNTargetField p` (`i = ⟨0, 1⟩`). -/
@[expose]
def targetI (p : ℕ) : BGNTargetField p :=
  QuadraticAlgebra.omega

/-- The defining relation `i² = -1` in `BGNTargetField p` (`main.tex:211`). -/
@[simp]
theorem targetI_sq (p : ℕ) : (targetI p) ^ 2 = -1 := by
  simp [targetI, QuadraticAlgebra.omega_pow_two_eq_add]

/-- Every element of `BGNTargetField p` has complex-coordinate form `a + b · i`. -/
theorem targetField_re_add_im_mul_i {p : ℕ} (z : BGNTargetField p) :
    algebraMap (ZMod p) (BGNTargetField p) z.re +
      algebraMap (ZMod p) (BGNTargetField p) z.im * targetI p = z := by
  simpa only [targetI, Algebra.smul_def, mul_one] using QuadraticAlgebra.re_smul_add_im_smul z

/-- The quadratic extension `BGNTargetField p` has exact cardinality `p²`. -/
theorem card_targetField (p : ℕ) : Nat.card (BGNTargetField p) = p ^ 2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod p) 0), Nat.card_prod, Nat.card_zmod, sq]

/-- For a prime `p ≡ 3 (mod 4)`, `-1` is not a square in `ZMod p`, supplying the `Fact` needed by
Mathlib's `Field (QuadraticAlgebra (ZMod p) (-1) 0)` instance. -/
theorem fact_not_isSquare_neg_one {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    Fact (¬ IsSquare (-1 : ZMod p)) :=
  ⟨by rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr hp3⟩

/-- Transporting an elliptic curve group along a curve equality `V = W`. -/
private def pointAddEquivOfEq {F : Type*} [Field F] [DecidableEq F]
    {V W : WeierstrassCurve F} (h : V = W) :
    V.toAffine.Point ≃+ W.toAffine.Point :=
  h ▸ AddEquiv.refl _

private lemma pointAddEquivOfEq_some {F : Type*} [Field F] [DecidableEq F]
    {V W : WeierstrassCurve F} (h : V = W) {x y : F} (hns : V.toAffine.Nonsingular x y) :
    pointAddEquivOfEq h (.some x y hns) = .some x y (h ▸ hns) := by
  subst h
  rfl

/-- Over `BGNTargetField p` (when `-1` is not a square in `ZMod p`), `bgnCurve` base-changed to
`𝔽_{p²}` is an elliptic curve. -/
theorem isElliptic_bgnCurve_targetField (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (-1 : ZMod p))] :
    ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).IsElliptic := by
  have hp3 : p % 4 = 3 := by
    have hns : ¬ IsSquare (-1 : ZMod p) := Fact.out
    rwa [ZMod.exists_sq_eq_neg_one_iff, not_ne_iff] at hns
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2'
    omega
  rw [WeierstrassCurve.baseChange, bgnCurve_map]
  apply isElliptic_bgnCurve
  have h2K : (2 : BGNTargetField p) = algebraMap (ZMod p) (BGNTargetField p) 2 := by
    rw [map_ofNat]
  rw [h2K]
  exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap (ZMod p) (BGNTargetField p)).injective
    (mem_nonZeroDivisors_of_ne_zero h2p)

/-- The Weierstrass variable change `u = -i, r = s = t = 0` that fixes `y² = x³ + x` and induces
the distortion map `(x, y) ↦ (-x, i · y)`. -/
private def distortionVC (p : ℕ) : WeierstrassCurve.VariableChange (BGNTargetField p) where
  u :=
    { val := -targetI p
      inv := targetI p
      val_inv := by
        have h := targetI_sq p
        rw [sq] at h
        calc (-targetI p) * targetI p = -(targetI p * targetI p) := neg_mul _ _
          _ = -(-1) := by rw [h]
          _ = 1 := neg_neg 1
      inv_val := by
        have h := targetI_sq p
        rw [sq] at h
        calc targetI p * (-targetI p) = -(targetI p * targetI p) := mul_neg _ _
          _ = -(-1) := by rw [h]
          _ = 1 := neg_neg 1 }
  r := 0
  s := 0
  t := 0

private lemma distortionVC_u_sq (p : ℕ) : ((distortionVC p).u : BGNTargetField p) ^ 2 = -1 := by
  change (-targetI p) ^ 2 = -1
  rw [neg_sq, targetI_sq]

private lemma distortionVC_u_cube (p : ℕ) :
    ((distortionVC p).u : BGNTargetField p) ^ 3 = targetI p := by
  change (-targetI p) ^ 3 = targetI p
  calc (-targetI p) ^ 3 = (-targetI p) ^ 2 * (-targetI p) := by ring
    _ = (-1) * (-targetI p) := by rw [neg_sq, targetI_sq]
    _ = targetI p := by ring

private lemma distortionVC_smul_bgnCurve (p : ℕ) :
    distortionVC p • ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)) =
      (bgnCurve (ZMod p)).baseChange (BGNTargetField p) := by
  have huinv4 : targetI p ^ 4 = 1 := by
    calc targetI p ^ 4 = (targetI p ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [targetI_sq]
      _ = 1 := by ring
  rw [WeierstrassCurve.baseChange, bgnCurve_map]
  apply WeierstrassCurve.ext
  · simp [WeierstrassCurve.variableChange_a₁, distortionVC, bgnCurve_a₁]
  · simp [WeierstrassCurve.variableChange_a₂, distortionVC, bgnCurve_a₁, bgnCurve_a₂]
  · simp [WeierstrassCurve.variableChange_a₃, distortionVC, bgnCurve_a₁, bgnCurve_a₃]
  · simp [WeierstrassCurve.variableChange_a₄, distortionVC, bgnCurve_a₁, bgnCurve_a₂,
      bgnCurve_a₃, bgnCurve_a₄, huinv4]
  · simp [WeierstrassCurve.variableChange_a₆, distortionVC, bgnCurve_a₁, bgnCurve_a₂,
      bgnCurve_a₃, bgnCurve_a₄, bgnCurve_a₆]

/-- The distortion automorphism `φ : E(𝔽_{p²}) ≃+ E(𝔽_{p²})` sending `(x, y) ↦ (-x, i · y)`
(`main.tex:238`). -/
noncomputable def distortionAut (p : ℕ) [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))] :
    ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point ≃+
      ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point :=
  (pointAddEquivOfEq (distortionVC_smul_bgnCurve p).symm).trans
    (WeierstrassCurve.Affine.Point.addEquivVariableChange
      ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)) (distortionVC p))

/-- Coordinate formula for the distortion automorphism: `φ(x, y) = (-x, i · y)`. -/
theorem distortionAut_some (p : ℕ) [Fact p.Prime] [Fact (¬ IsSquare (-1 : ZMod p))]
    {x y : BGNTargetField p}
    (h : ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Nonsingular x y) :
    ∃ h' : ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Nonsingular
      (-x) (targetI p * y),
      distortionAut p (.some x y h) = .some (-x) (targetI p * y) h' := by
  have h1 :
      distortionAut p (.some x y h) =
        WeierstrassCurve.Affine.Point.equivVariableChange
          ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)) (distortionVC p)
          (.some x y ((distortionVC_smul_bgnCurve p).symm ▸ h)) := by
    simp only [distortionAut, AddEquiv.trans_apply, pointAddEquivOfEq_some,
      WeierstrassCurve.Affine.Point.coe_addEquivVariableChange]
  rw [h1, WeierstrassCurve.Affine.Point.equivVariableChange_some]
  have hx : ((distortionVC p).u : BGNTargetField p) ^ 2 * x + (distortionVC p).r = -x := by
    rw [distortionVC_u_sq]
    simp [distortionVC]
  have hy :
      ((distortionVC p).u : BGNTargetField p) ^ 3 * y +
        ((distortionVC p).u : BGNTargetField p) ^ 2 * (distortionVC p).s * x +
        (distortionVC p).t = targetI p * y := by
    rw [distortionVC_u_cube]
    simp [distortionVC]
  refine ⟨?_, ?_⟩
  · rw [← hx, ← hy]
    exact (WeierstrassCurve.Affine.variableChange_nonsingular _ _ _ _).mpr
      ((distortionVC_smul_bgnCurve p).symm ▸ h)
  · simp only [hx, hy]

/-- Conjugation (`starAlgEquiv`, i.e., `p`-Frobenius on `𝔽_{p²}`) negates `φ(ι(P))` for every
`𝔽_p`-rational point `P ∈ E(𝔽_p)`. -/
private lemma star_map_distortionAut_mapAlong {p : ℕ} [Fact p.Prime]
    [Fact (¬ IsSquare (-1 : ZMod p))]
    (P : (bgnCurve (ZMod p)).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map
        (W' := (bgnCurve (ZMod p)).toAffine)
        (QuadraticAlgebra.starAlgEquiv (R := ZMod p) (a := -1) (b := 0)).toAlgHom
        (distortionAut p
          (WeierstrassCurve.Affine.Point.mapAlong
            (algebraMap (ZMod p) (BGNTargetField p))
            (algebraMap (ZMod p) (BGNTargetField p)).injective P)) =
      -(distortionAut p
        (WeierstrassCurve.Affine.Point.mapAlong
          (algebraMap (ZMod p) (BGNTargetField p))
          (algebraMap (ZMod p) (BGNTargetField p)).injective P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · have hz : WeierstrassCurve.Affine.Point.mapAlong
        (algebraMap (ZMod p) (BGNTargetField p))
        (algebraMap (ZMod p) (BGNTargetField p)).injective
        (0 : (bgnCurve (ZMod p)).toAffine.Point) =
        (0 : ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point) :=
      WeierstrassCurve.Affine.Point.mapAlong_zero _ _
    rw [← WeierstrassCurve.Affine.Point.zero_def, hz, map_zero, map_zero, neg_zero]
  · have hs :
        WeierstrassCurve.Affine.Point.mapAlong
          (algebraMap (ZMod p) (BGNTargetField p))
          (algebraMap (ZMod p) (BGNTargetField p)).injective (.some x y h) =
          (.some (algebraMap (ZMod p) (BGNTargetField p) x)
            (algebraMap (ZMod p) (BGNTargetField p) y)
            ((WeierstrassCurve.Affine.map_nonsingular (bgnCurve (ZMod p)).toAffine
              (algebraMap (ZMod p) (BGNTargetField p)).injective x y).mpr h) :
            ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point) :=
      WeierstrassCurve.Affine.Point.mapAlong_some _ _ h
    rw [hs]
    obtain ⟨h', hd⟩ := distortionAut_some p
      (h := ((WeierstrassCurve.Affine.map_nonsingular (bgnCurve (ZMod p)).toAffine
        (algebraMap (ZMod p) (BGNTargetField p)).injective x y).mpr h :
        ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Nonsingular _ _))
    rw [hd, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hstar_alg : ∀ c : ZMod p,
        (QuadraticAlgebra.starAlgEquiv (R := ZMod p) (a := -1) (b := 0)).toAlgHom
          (algebraMap (ZMod p) (BGNTargetField p) c) =
          algebraMap (ZMod p) (BGNTargetField p) c :=
      fun c ↦ AlgHom.commutes _ c
    have hstar_i :
        (QuadraticAlgebra.starAlgEquiv (R := ZMod p) (a := -1) (b := 0)).toAlgHom (targetI p) =
          -targetI p := by
      change star (QuadraticAlgebra.omega : BGNTargetField p) = -QuadraticAlgebra.omega
      ext <;> simp [QuadraticAlgebra.omega]
    have hnegY :
        ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.negY
          (-algebraMap (ZMod p) (BGNTargetField p) x)
          (targetI p * algebraMap (ZMod p) (BGNTargetField p) y) =
          -(targetI p * algebraMap (ZMod p) (BGNTargetField p) y) := by
      simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, bgnCurve_map,
        bgnCurve_a₁, bgnCurve_a₃]
    rw [hnegY]
    constructor
    · rw [map_neg, hstar_alg]
    · rw [map_mul, hstar_i, hstar_alg, neg_mul]

/-- The distortion automorphism restricted to `n`-torsion points of `E(𝔽_{p²})`. -/
private noncomputable def distortionTorsion (p n : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (-1 : ZMod p))] :
    AddSubgroup.torsionBy
        ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point (n : ℤ) ≃+
      AddSubgroup.torsionBy
        ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point (n : ℤ) where
  toFun P := ⟨distortionAut p P.1, by
    change (n : ℤ) • distortionAut p P.1 = 0
    have hP : (n : ℤ) • P.1 = 0 := P.2
    rw [← map_zsmul, hP, map_zero]⟩
  invFun P := ⟨(distortionAut p).symm P.1, by
    change (n : ℤ) • (distortionAut p).symm P.1 = 0
    have hP : (n : ℤ) • P.1 = 0 := P.2
    rw [← map_zsmul, hP, map_zero]⟩
  left_inv P := Subtype.ext ((distortionAut p).left_inv P.1)
  right_inv P := Subtype.ext ((distortionAut p).right_inv P.1)
  map_add' P Q := Subtype.ext (map_add (distortionAut p) P.1 Q.1)

/-- The base-change inclusion on `n`-torsion points `E(𝔽_p)[n] →+ E(𝔽_{p²})[n]`. -/
private noncomputable def baseChangeTorsion (p n : ℕ) [Fact p.Prime]
    [Fact (¬ IsSquare (-1 : ZMod p))] :
    AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ) →+
      AddSubgroup.torsionBy
        ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).toAffine.Point (n : ℤ) where
  toFun P :=
    ⟨WeierstrassCurve.Affine.Point.mapAlong
        (algebraMap (ZMod p) (BGNTargetField p))
        (algebraMap (ZMod p) (BGNTargetField p)).injective P.1, by
      change (n : ℤ) •
        WeierstrassCurve.Affine.Point.mapAlong
          (algebraMap (ZMod p) (BGNTargetField p))
          (algebraMap (ZMod p) (BGNTargetField p)).injective P.1 = 0
      have hP : (n : ℤ) • P.1 = 0 := P.2
      rw [← WeierstrassCurve.Affine.Point.mapAlong_zsmul, hP,
        WeierstrassCurve.Affine.Point.mapAlong_zero]⟩
  map_zero' := Subtype.ext (WeierstrassCurve.Affine.Point.mapAlong_zero _ _)
  map_add' P Q := Subtype.ext (WeierstrassCurve.Affine.Point.mapAlong_add _ _ P.1 Q.1)

private lemma natCast_ne_zero_targetField {p n : ℕ} [Fact p.Prime]
    [Fact (¬ IsSquare (-1 : ZMod p))] (hn : n.Coprime p) :
    (n : BGNTargetField p) ≠ 0 := by
  have hnp : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have h1 : p ∣ 1 := by
      rw [← hn.gcd_eq_one]
      exact Nat.dvd_gcd hdvd dvd_rfl
    exact (Fact.out : Nat.Prime p).not_dvd_one h1
  have hcast : (n : BGNTargetField p) = algebraMap (ZMod p) (BGNTargetField p) (n : ZMod p) := by
    simp
  rw [hcast]
  exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap (ZMod p) (BGNTargetField p)).injective
    (mem_nonZeroDivisors_of_ne_zero hnp)

private lemma neZero_of_coprime_prime {p n : ℕ} [Fact p.Prime] (hn : n.Coprime p) :
    NeZero n := by
  refine ⟨fun h0 ↦ ?_⟩
  subst h0
  exact (Fact.out : Nat.Prime p).ne_one (by simpa using hn)

/-- Lift an `n`-torsion point from `W` over `K` to `W⁄(SeparableClosure K)` using a fixed
`DecidableEq` instance on `SeparableClosure K`. -/
private noncomputable def sepClosureTorsionMap {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) (n : ℕ) [DecidableEq (SeparableClosure K)] :
    AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) →+
      AddSubgroup.torsionBy (W.baseChange (SeparableClosure K)).toAffine.Point (n : ℤ) :=
  W.torsionMapAlong (algebraMap K (SeparableClosure K)) (n : ℤ)

/-- Galois descent of `TauCeti.Isogeny.weilPairing` from `SeparableClosure K` to `K`: the pairing
value of two `K`-rational `n`-torsion points is fixed by every `K`-automorphism of `Kˢ`, so it
descends uniquely into `μ_n(K)`. -/
private lemma exists_descendWeilPairingVal {K : Type*} [Field K] [DecidableEq K]
    [DecidableEq (SeparableClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
    (P Q : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :
    ∃ u : rootsOfUnity n K,
      algebraMap K (SeparableClosure K) ((u : Kˣ) : K) =
        (((TauCeti.Isogeny.weilPairing (W.baseChange (SeparableClosure K)) n
          (by rwa [← map_natCast (algebraMap K (SeparableClosure K)), map_ne_zero])
          (sepClosureTorsionMap W n P) (sepClosureTorsionMap W n Q)).toMul :
          (SeparableClosure K)ˣ) : SeparableClosure K) := by
  let Ks := SeparableClosure K
  have hnKs : (n : Ks) ≠ 0 := by rwa [← map_natCast (algebraMap K Ks), map_ne_zero]
  let ι := sepClosureTorsionMap W n
  let ζ : rootsOfUnity n Ks :=
    (TauCeti.Isogeny.weilPairing (W.baseChange Ks) n hnKs (ι P) (ι Q)).toMul
  have hfixed : ∀ σ : Ks ≃ₐ[K] Ks, σ ((ζ : Ksˣ) : Ks) = ((ζ : Ksˣ) : Ks) := by
    intro σ
    have hfix : ∀ R : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ),
        Multiplicative.toAdd (W.torsionGaloisAction n σ) (ι R) = ι R := by
      intro R
      apply Subtype.ext
      rw [WeierstrassCurve.torsionGaloisAction_apply_coe,
        WeierstrassCurve.pointGaloisAction_apply]
      have hιR : ((ι R : (W.baseChange Ks).toAffine.Point)) =
          WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K Ks) R.1 := by
        change (W.torsionMapAlong (algebraMap K Ks) (n : ℤ) R :
            (W.map (algebraMap K Ks)).toAffine.Point) = _
        rw [WeierstrassCurve.coe_torsionMapAlong_apply,
          WeierstrassCurve.Affine.Point.mapAlong_eq_map]
      rw [hιR]
      exact (WeierstrassCurve.Affine.Point.map_map (W' := W.toAffine) _ _ R.1).trans (by
        rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId K Ks)) (Algebra.ofId K Ks)])
    have hgal := W.weilPairing_torsionGaloisAction n hnKs σ (ι P) (ι Q)
    rw [hfix P, hfix Q] at hgal
    simpa [ζ] using congrArg (fun x ↦ (((Additive.toMul x : rootsOfUnity n Ks) : Ksˣ) : Ks))
      hgal.symm
  obtain ⟨z, hz_map⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfixed
  have hz_pow : z ^ n = 1 := by
    apply (algebraMap K Ks).injective
    rw [map_pow, map_one, hz_map]
    exact_mod_cast (mem_rootsOfUnity' n _).mp ζ.2
  refine ⟨rootsOfUnity.mkOfPowEq z hz_pow, ?_⟩
  simpa [rootsOfUnity.val_mkOfPowEq_coe] using hz_map

private noncomputable def descendWeilPairingVal {K : Type*} [Field K] [DecidableEq K]
    [DecidableEq (SeparableClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
    (P Q : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :
    rootsOfUnity n K :=
  (exists_descendWeilPairingVal W n hn P Q).choose

private lemma algebraMap_descendWeilPairingVal {K : Type*} [Field K] [DecidableEq K]
    [DecidableEq (SeparableClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
    (P Q : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :
    algebraMap K (SeparableClosure K) ((descendWeilPairingVal W n hn P Q : Kˣ) : K) =
      (((TauCeti.Isogeny.weilPairing (W.baseChange (SeparableClosure K)) n
        (by rwa [← map_natCast (algebraMap K (SeparableClosure K)), map_ne_zero])
        (sepClosureTorsionMap W n P) (sepClosureTorsionMap W n Q)).toMul :
        (SeparableClosure K)ˣ) : SeparableClosure K) :=
  (exists_descendWeilPairingVal W n hn P Q).choose_spec

/-- Bilinear `AddMonoidHom` packaging of the Galois-descended rational Weil pairing on `E(K)[n]`. -/
private noncomputable def rationalWeilPairingOn {K : Type*} [Field K] [DecidableEq K]
    [DecidableEq (SeparableClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) :
    AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) →+
      AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) →+
        Additive (rootsOfUnity n K) where
  toFun P :=
    { toFun := fun Q ↦ Additive.ofMul (descendWeilPairingVal W n hn P Q)
      map_zero' := by
        apply Additive.toMul.injective
        apply Subtype.ext
        apply Units.ext
        apply (algebraMap K (SeparableClosure K)).injective
        simp only [toMul_ofMul, toMul_zero, OneMemClass.coe_one, Units.val_one, map_one]
        rw [algebraMap_descendWeilPairingVal, map_zero, map_zero, toMul_zero, OneMemClass.coe_one,
          Units.val_one]
      map_add' := fun Q₁ Q₂ ↦ by
        apply Additive.toMul.injective
        apply Subtype.ext
        apply Units.ext
        apply (algebraMap K (SeparableClosure K)).injective
        simp only [toMul_ofMul, toMul_add, Subgroup.coe_mul, Units.val_mul, map_mul]
        rw [algebraMap_descendWeilPairingVal, algebraMap_descendWeilPairingVal,
          algebraMap_descendWeilPairingVal, map_add, map_add, toMul_add, Subgroup.coe_mul,
          Units.val_mul] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro Q
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply (algebraMap K (SeparableClosure K)).injective
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply, toMul_ofMul,
      toMul_zero, OneMemClass.coe_one, Units.val_one, map_one]
    rw [algebraMap_descendWeilPairingVal, map_zero, map_zero, AddMonoidHom.zero_apply, toMul_zero,
      OneMemClass.coe_one, Units.val_one]
  map_add' P₁ P₂ := by
    apply AddMonoidHom.ext
    intro Q
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply (algebraMap K (SeparableClosure K)).injective
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, toMul_ofMul, toMul_add,
      Subgroup.coe_mul, Units.val_mul, map_mul]
    rw [algebraMap_descendWeilPairingVal, algebraMap_descendWeilPairingVal,
      algebraMap_descendWeilPairingVal, map_add, map_add, AddMonoidHom.add_apply, toMul_add,
      Subgroup.coe_mul, Units.val_mul]

private lemma rationalWeilPairingOn_self {K : Type*} [Field K] [DecidableEq K]
    [DecidableEq (SeparableClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
    (P : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :
    rationalWeilPairingOn W n hn P P = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (SeparableClosure K)).injective
  simp only [rationalWeilPairingOn, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, toMul_zero,
    OneMemClass.coe_one, Units.val_one, map_one]
  rw [algebraMap_descendWeilPairingVal, TauCeti.Isogeny.weilPairing_self, toMul_zero,
    OneMemClass.coe_one, Units.val_one]

/-- Equation (8) (`main.tex:209`): the modified Weil pairing
`ê : E(𝔽_p)[n] →+ E(𝔽_p)[n] →+ Additive (μ_n(𝔽_{p²}))`, defined as
`ê(P, Q) = e_n(ι(P), φ(ι(Q)))` by Galois descent from `TauCeti.Isogeny.weilPairing` composed with
the distortion automorphism `φ(x, y) = (-x, i · y)`. -/
noncomputable def modifiedWeilPairing {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) :
    AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ) →+
      AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ) →+
        Additive (rootsOfUnity n (BGNTargetField p)) := by
  have _ : Fact (¬ IsSquare (-1 : ZMod p)) := fact_not_isSquare_neg_one hp3
  have _ : NeZero n := neZero_of_coprime_prime hn
  let _ : DecidableEq (SeparableClosure (BGNTargetField p)) := Classical.decEq _
  let _ : ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)).IsElliptic :=
    isElliptic_bgnCurve_targetField p
  exact ((rationalWeilPairingOn ((bgnCurve (ZMod p)).baseChange (BGNTargetField p)) n
      (natCast_ne_zero_targetField hn)).compl₂
        ((distortionTorsion p n).toAddMonoidHom.comp (baseChangeTorsion p n))).comp
    (baseChangeTorsion p n)

/-- Multiplicative form of the modified Weil pairing
`ê : E(𝔽_p)[n] × E(𝔽_p)[n] → μ_n(𝔽_{p²}) ⊆ 𝔽_{p²}^*` (Equation (8), `main.tex:209`). -/
noncomputable def modifiedWeilPairingMul {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (P Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    rootsOfUnity n (BGNTargetField p) :=
  Additive.toMul (modifiedWeilPairing hp3 hn P Q)

/-- Left additivity (bilinearity in the first argument) of `modifiedWeilPairingMul`. -/
@[simp]
theorem modifiedWeilPairingMul_add_left {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (P₁ P₂ Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn (P₁ + P₂) Q =
      modifiedWeilPairingMul hp3 hn P₁ Q * modifiedWeilPairingMul hp3 hn P₂ Q := by
  simp [modifiedWeilPairingMul]

/-- Right additivity (bilinearity in the second argument) of `modifiedWeilPairingMul`. -/
@[simp]
theorem modifiedWeilPairingMul_add_right {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (P Q₁ Q₂ : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn P (Q₁ + Q₂) =
      modifiedWeilPairingMul hp3 hn P Q₁ * modifiedWeilPairingMul hp3 hn P Q₂ := by
  simp [modifiedWeilPairingMul]

/-- Pairing with zero on the left gives `1`. -/
@[simp]
theorem modifiedWeilPairingMul_zero_left {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn 0 Q = 1 := by
  simp [modifiedWeilPairingMul]

/-- Pairing with zero on the right gives `1`. -/
@[simp]
theorem modifiedWeilPairingMul_zero_right {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (P : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn P 0 = 1 := by
  simp [modifiedWeilPairingMul]

/-- Left `ℕ`-scalar bilinearity: `ê(k • P, Q) = ê(P, Q)^k`. -/
theorem modifiedWeilPairingMul_nsmul_left {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) (k : ℕ)
    (P Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn (k • P) Q = (modifiedWeilPairingMul hp3 hn P Q) ^ k := by
  simp [modifiedWeilPairingMul]

/-- Right `ℕ`-scalar bilinearity: `ê(P, k • Q) = ê(P, Q)^k`. -/
theorem modifiedWeilPairingMul_nsmul_right {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) (k : ℕ)
    (P Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn P (k • Q) = (modifiedWeilPairingMul hp3 hn P Q) ^ k := by
  simp [modifiedWeilPairingMul]

/-- Left `ℤ`-scalar bilinearity: `ê(k • P, Q) = ê(P, Q)^k`. -/
theorem modifiedWeilPairingMul_zsmul_left {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) (k : ℤ)
    (P Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn (k • P) Q = (modifiedWeilPairingMul hp3 hn P Q) ^ k := by
  simp [modifiedWeilPairingMul]

/-- Right `ℤ`-scalar bilinearity: `ê(P, k • Q) = ê(P, Q)^k`. -/
theorem modifiedWeilPairingMul_zsmul_right {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) (k : ℤ)
    (P Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    modifiedWeilPairingMul hp3 hn P (k • Q) = (modifiedWeilPairingMul hp3 hn P Q) ^ k := by
  simp [modifiedWeilPairingMul]

/-- Every output of `modifiedWeilPairingMul` is an `n`-th root of unity in `𝔽_{p²}`
(`main.tex:218`, `e(G, G)^n = 1`). -/
theorem modifiedWeilPairingMul_pow_n {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (P Q : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) :
    (modifiedWeilPairingMul hp3 hn P Q) ^ n = 1 := by
  apply Subtype.ext
  apply Units.ext
  simpa using (mem_rootsOfUnity' n _).mp (modifiedWeilPairingMul hp3 hn P Q).2

/-- Symmetry of the modified Weil pairing on multiples of a single generator `G`
(`main.tex:216-220`). -/
theorem modifiedWeilPairingMul_zsmul_comm {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p)
    (G : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ)) (a b : ℤ) :
    modifiedWeilPairingMul hp3 hn (a • G) (b • G) =
      modifiedWeilPairingMul hp3 hn (b • G) (a • G) := by
  rw [modifiedWeilPairingMul_zsmul_left, modifiedWeilPairingMul_zsmul_right,
    modifiedWeilPairingMul_zsmul_left, modifiedWeilPairingMul_zsmul_right,
    ← zpow_mul, ← zpow_mul, mul_comm a b]

/-- Helper: `Nat.card (AddSubgroup.torsionBy W.toAffine.Point n)` is independent of
`DecidableEq`. -/
private lemma natCard_torsionBy_point_congr' {F : Type*} [Field F] (W : WeierstrassCurve F)
    (n : ℤ) (d₁ d₂ : DecidableEq F) :
    (let _ := d₁; Nat.card (AddSubgroup.torsionBy W.toAffine.Point n)) =
      (let _ := d₂; Nat.card (AddSubgroup.torsionBy W.toAffine.Point n)) := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Non-degeneracy of the modified Weil pairing (`main.tex:207-218`): for any point `G ∈ E(𝔽_p)` of
odd order `n` coprime to `p`, the target generator `g = ê(G, G)` is a primitive `n`-th root of unity
in `𝔽_{p²}`, and hence has exact multiplicative order `n`. -/
theorem isPrimitiveRoot_modifiedWeilPairingMul_self {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) (hodd : Odd n)
    (G : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ))
    (hG : addOrderOf (G : (bgnCurve (ZMod p)).toAffine.Point) = n) :
    IsPrimitiveRoot
      (((modifiedWeilPairingMul hp3 hn G G : (BGNTargetField p)ˣ) : BGNTargetField p)) n := by
  have _ : Fact (¬ IsSquare (-1 : ZMod p)) := fact_not_isSquare_neg_one hp3
  let W₀ := bgnCurve (ZMod p)
  let K := BGNTargetField p
  let W := W₀.baseChange K
  let _ : W.IsElliptic := isElliptic_bgnCurve_targetField p
  let Ks := SeparableClosure K
  let _ : DecidableEq Ks := Classical.decEq Ks
  have hn_pos : 0 < n := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  let G' : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) := baseChangeTorsion p n G
  let φG' : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) := distortionTorsion p n G'
  have hG'_ord : addOrderOf (G' : W.toAffine.Point) = n := by
    have hinj := WeierstrassCurve.Affine.Point.mapAlong_injective (W := W₀)
      (f := algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective
    let fHom : W₀.toAffine.Point →+ W.toAffine.Point :=
      { toFun := WeierstrassCurve.Affine.Point.mapAlong (algebraMap (ZMod p) K)
          (algebraMap (ZMod p) K).injective
        map_zero' := WeierstrassCurve.Affine.Point.mapAlong_zero _ _
        map_add' := fun x y ↦ WeierstrassCurve.Affine.Point.mapAlong_add _ _ x y }
    have h1 := addOrderOf_injective fHom hinj G.1
    change addOrderOf (G' : W.toAffine.Point) = addOrderOf G.1 at h1
    rw [h1, hG]
  let spanMap : ZMod n × ZMod n → AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) :=
    fun ab ↦ ab.1.val • G' + ab.2.val • φG'
  have hspan_inj : Function.Injective spanMap := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have hdiff : ((a₁.val : ℤ) - (a₂.val : ℤ)) • (G' : W.toAffine.Point) +
        ((b₁.val : ℤ) - (b₂.val : ℤ)) • (φG' : W.toAffine.Point) = 0 := by
      have hv : a₁.val • (G' : W.toAffine.Point) + b₁.val • (φG' : W.toAffine.Point) =
          a₂.val • (G' : W.toAffine.Point) + b₂.val • (φG' : W.toAffine.Point) :=
        congrArg Subtype.val hEq
      simp only [sub_smul, natCast_zsmul]
      have hsub := sub_eq_zero.mpr hv
      abel_nf at hsub ⊢
      exact hsub
    let σ := (QuadraticAlgebra.starAlgEquiv (R := ZMod p) (a := -1) (b := 0)).toAlgHom
    have hσG' : WeierstrassCurve.Affine.Point.map (W' := W₀.toAffine) σ (G' : W.toAffine.Point) =
        (G' : W.toAffine.Point) := by
      have hG'_map : (G' : W.toAffine.Point) =
          WeierstrassCurve.Affine.Point.map (W' := W₀.toAffine) (Algebra.ofId (ZMod p) K) G.1 :=
        WeierstrassCurve.Affine.Point.mapAlong_eq_map G.1
      rw [hG'_map]
      exact (WeierstrassCurve.Affine.Point.map_map (W' := W₀.toAffine) _ _ G.1).trans (by
        rw [Subsingleton.elim (σ.comp (Algebra.ofId (ZMod p) K)) (Algebra.ofId (ZMod p) K)])
    have hσφG' : WeierstrassCurve.Affine.Point.map (W' := W₀.toAffine) σ (φG' : W.toAffine.Point) =
        -(φG' : W.toAffine.Point) :=
      star_map_distortionAut_mapAlong G.1
    have hconj := congrArg (WeierstrassCurve.Affine.Point.map (W' := W₀.toAffine) σ) hdiff
    simp only [map_add, map_zsmul, map_zero, hσG', hσφG', smul_neg] at hconj
    have h2a : (2 * ((a₁.val : ℤ) - (a₂.val : ℤ))) • (G' : W.toAffine.Point) = 0 := by
      have hadd := congrArg₂ (· + ·) hdiff hconj
      simp only [add_zero] at hadd
      calc (2 * ((a₁.val : ℤ) - (a₂.val : ℤ))) • (G' : W.toAffine.Point)
          = ((a₁.val : ℤ) - (a₂.val : ℤ)) • (G' : W.toAffine.Point) +
              ((a₁.val : ℤ) - (a₂.val : ℤ)) • (G' : W.toAffine.Point) := by
              rw [two_mul, add_smul]
        _ = (((a₁.val : ℤ) - (a₂.val : ℤ)) • (G' : W.toAffine.Point) +
              ((b₁.val : ℤ) - (b₂.val : ℤ)) • (φG' : W.toAffine.Point)) +
            (((a₁.val : ℤ) - (a₂.val : ℤ)) • (G' : W.toAffine.Point) +
              -(((b₁.val : ℤ) - (b₂.val : ℤ)) • (φG' : W.toAffine.Point))) := by abel
        _ = 0 := hadd
    have hdvd2a : (n : ℤ) ∣ 2 * ((a₁.val : ℤ) - (a₂.val : ℤ)) := by
      have h1 := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h2a
      rwa [hG'_ord] at h1
    have hcop2 : IsCoprime (n : ℤ) 2 := by
      exact_mod_cast (Nat.coprime_two_right.mpr hodd)
    have hdvda : (n : ℤ) ∣ (a₁.val : ℤ) - (a₂.val : ℤ) :=
      hcop2.dvd_of_dvd_mul_left hdvd2a
    have ha : a₁ = a₂ := by
      have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub (a₂.val : ℤ) (a₁.val : ℤ) n).mpr hdvda
      simpa using hz.symm
    subst ha
    simp only [sub_self, zero_smul, zero_add] at hdiff
    have hdiff_G' : ((b₁.val : ℤ) - (b₂.val : ℤ)) • (G' : W.toAffine.Point) = 0 := by
      apply (distortionAut p).injective
      rw [map_zsmul, map_zero]
      exact hdiff
    have hdvdb : (n : ℤ) ∣ (b₁.val : ℤ) - (b₂.val : ℤ) := by
      have h1 := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hdiff_G'
      rwa [hG'_ord] at h1
    have hb : b₁ = b₂ := by
      have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub (b₂.val : ℤ) (b₁.val : ℤ) n).mpr hdvdb
      simpa using hz.symm
    exact Prod.ext rfl hb
  have hnK : (n : K) ≠ 0 := natCast_ne_zero_targetField hn
  have hnKs : (n : Ks) ≠ 0 := by rwa [← map_natCast (algebraMap K Ks), map_ne_zero]
  have hnKs_int : ((n : ℤ) : Ks) ≠ 0 := by simpa using hnKs
  have hcardKs :
      Nat.card (AddSubgroup.torsionBy (W.baseChange Ks).toAffine.Point (n : ℤ)) = n ^ 2 := by
    have h1 := (W.baseChange Ks).natCard_torsionBy hnKs_int
    rw [Int.natAbs_natCast] at h1
    exact (natCard_torsionBy_point_congr' (W.baseChange Ks) (n : ℤ) _ _).trans h1
  have hfinKs : Finite (AddSubgroup.torsionBy (W.baseChange Ks).toAffine.Point (n : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardKs]; exact pow_ne_zero 2 hn_pos.ne')
  have hle_n2 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) ≤ n ^ 2 := by
    rw [← hcardKs]
    exact Nat.card_le_card_of_injective (sepClosureTorsionMap W n)
      (W.torsionMapAlong_injective (algebraMap K Ks) (n : ℤ))
  have _ : Finite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :=
    Finite.of_injective (sepClosureTorsionMap W n)
      (W.torsionMapAlong_injective (algebraMap K Ks) (n : ℤ))
  have hge_n2 : n ^ 2 ≤ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) := by
    have hcardZ : Nat.card (ZMod n × ZMod n) = n ^ 2 := by
      rw [Nat.card_prod, Nat.card_zmod, sq]
    rw [← hcardZ]
    exact Nat.card_le_card_of_injective spanMap hspan_inj
  have hcardK : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) = n ^ 2 :=
    le_antisymm hle_n2 hge_n2
  have hspan_surj : Function.Surjective spanMap :=
    (hspan_inj.bijective_of_nat_card_le (by rw [hcardK, Nat.card_prod, Nat.card_zmod, sq])).2
  have hmap_bij : Function.Bijective (sepClosureTorsionMap W n) :=
    W.torsionMapAlong_bijective_of_natCard (algebraMap K Ks) (by simpa using hnK)
      (by simpa [Int.natAbs_natCast] using hcardK)
  apply IsPrimitiveRoot.coe_units_iff.mpr
  apply IsPrimitiveRoot.coe_submonoidClass_iff.mpr
  refine ⟨modifiedWeilPairingMul_pow_n hp3 hn G G, fun d hd ↦ ?_⟩
  have hpair_zero :
      rationalWeilPairingOn W n hnK (d • G') φG' = 0 := by
    have h1 : d • (modifiedWeilPairing hp3 hn G G) = 0 := by
      apply Additive.toMul.injective
      simpa [modifiedWeilPairingMul] using hd
    simpa [modifiedWeilPairing, G', φG'] using h1
  have hpair_all_K : ∀ Q : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ),
      rationalWeilPairingOn W n hnK (d • G') Q = 0 := by
    intro Q
    obtain ⟨⟨a, b⟩, rfl⟩ := hspan_surj Q
    have h1 : rationalWeilPairingOn W n hnK (d • G') G' = 0 := by
      rw [map_nsmul, AddMonoidHom.nsmul_apply, rationalWeilPairingOn_self, smul_zero]
    change rationalWeilPairingOn W n hnK (d • G') (a.val • G' + b.val • φG') = 0
    rw [map_add, AddMonoidHom.map_nsmul (rationalWeilPairingOn W n hnK (d • G')),
      AddMonoidHom.map_nsmul (rationalWeilPairingOn W n hnK (d • G')),
      h1, hpair_zero, smul_zero, smul_zero, add_zero]
  have hpair_all_Ks : ∀ Q' : AddSubgroup.torsionBy (W.baseChange Ks).toAffine.Point (n : ℤ),
      TauCeti.Isogeny.weilPairing (W.baseChange Ks) n hnKs
        (sepClosureTorsionMap W n (d • G')) Q' = 0 := by
    intro Q'
    obtain ⟨Q, rfl⟩ := hmap_bij.2 Q'
    have h0 := hpair_all_K Q
    have hval := congrArg
      (fun x : Additive (rootsOfUnity n K) ↦ algebraMap K Ks ((x.toMul : Kˣ) : K)) h0
    simp only [rationalWeilPairingOn, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, toMul_zero,
      OneMemClass.coe_one, Units.val_one, map_one] at hval
    rw [algebraMap_descendWeilPairingVal] at hval
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact hval
  have hdG'_Ks : sepClosureTorsionMap W n (d • G') = 0 :=
    TauCeti.Isogeny.weilPairing_nondegenerate (W.baseChange Ks) n hnKs hpair_all_Ks
  have hdG' : d • G' = 0 := by
    apply hmap_bij.1
    rw [hdG'_Ks, map_zero]
  have hdG'_val : d • (G' : W.toAffine.Point) = 0 := congrArg Subtype.val hdG'
  rw [← hG'_ord]
  exact addOrderOf_dvd_of_nsmul_eq_zero hdG'_val

/-- Exact multiplicative order of the target generator `ê(G, G)` inside `μ_n(𝔽_{p²})`. -/
theorem orderOf_modifiedWeilPairingMul_self {p n : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hn : n.Coprime p) (hodd : Odd n)
    (G : AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (n : ℤ))
    (hG : addOrderOf (G : (bgnCurve (ZMod p)).toAffine.Point) = n) :
    orderOf (modifiedWeilPairingMul hp3 hn G G) = n := by
  have hprim := isPrimitiveRoot_modifiedWeilPairingMul_self hp3 hn hodd G hG
  have hprim_sub : IsPrimitiveRoot (modifiedWeilPairingMul hp3 hn G G) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (IsPrimitiveRoot.coe_units_iff.mp hprim)
  exact hprim_sub.eq_orderOf.symm

end Papers.arxiv_2607_28700
