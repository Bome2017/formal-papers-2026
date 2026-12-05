module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeonhak Kim, Suhri Kim, "POKEx:
   Performance analysis of POKE-key exchange and SIDH-variants", arXiv:2608.06826,
   https://arxiv.org/abs/2608.06826, DOI: https://doi.org/10.1109/ACCESS.2026.3660893. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06826.PokeINDCPA
public import Papers.arxiv_2608_06826.PokexKEM
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses for POKÉ and POKEx

Constructs a genuine finite-field supersingular elliptic-curve instantiation of `PokeSetup` and
`PokeIsogenyWitness` on the paper's starting curve `E₀ : y² = x³ + x` (`j = 1728`, characteristic
`p = 11 ≡ 3 (mod 4)`), with full rational `2³`-, `3¹`-, and `5¹`-torsion bases over a finite
extension `F / 𝔽₁₁` and a genuine separable degree-7 Vélu isogeny `ψ : E₀ → E_A` (`q = 1`,
`deg ψ = 1 · (2³ - 1) = 7`), certifying unconditional joint non-vacuity of:

* `PokeSetup` and `PokeIsogenyWitness` (`witness_pokeSetup_and_isogeny`),
* POKÉ PKE perfect correctness and POKEx KEM correctness + Theorem 2
  (`witness_poke_and_pokex_theorem_2`),
* Theorem 1 ROM IND-CPA reduction to C-POKE (`witness_theorem_1_poke_indCpa`),
* the Algorithm 1 / Figure 2 swapped-kernel discrepancy (`witness_alg1_swapped_kernel_discrepancy`),
* the Kani `[-d₁]` kernel sign discrepancy (`witness_kani_neg_d1_discrepancy`), and
* the M-SIDH Bob Weil-pairing exponent discrepancy (`witness_msidh_bob_exponent_discrepancy`).

## Main results

* `Papers.arxiv_2608_06826.witness_pokeSetup_and_isogeny`: genuine finite-field supersingular
  `PokeSetup F 11 3 1 1 256` on `E₀ = pokeStartingCurve F` (`j = 1728`) together with a separable
  degree-7 `PokeIsogenyWitness` (`q = 1`).
* `Papers.arxiv_2608_06826.witness_poke_and_pokex_theorem_2`: joint non-vacuity witness for
  `poke_decrypt_encryptDet`, `poke_deltaCorrect_zero`, `pokex_decaps_encap_eq`, and
  `theorem_2_pokex_indCca_le` with non-zero plaintext, non-trivial encryption coins, and a
  `(qG = 1, qH = 1)`-query adversary.
* `Papers.arxiv_2608_06826.witness_theorem_1_poke_indCpa`: joint non-vacuity witness for
  `theorem_1_poke_indCpa_rom_le_cpoke` with a `(q₁ = 1, q₂ = 1)`-query ROM IND-CPA adversary.
* `Papers.arxiv_2608_06826.witness_alg1_swapped_kernel_discrepancy`: finite-field instantiation
  of `poke_alg1_swapped_kernel_counterexample`.
* `Papers.arxiv_2608_06826.witness_kani_neg_d1_discrepancy`: finite-field instantiation of
  `kani_neg_d1_counterexample` (`d₁ = 1, d₂ = 2, N = 3`).
* `Papers.arxiv_2608_06826.witness_msidh_bob_exponent_discrepancy`: algebraic-closure
  instantiation of `msidh_bob_exponent_counterexample` (`A = 2, B = 3, α = -1 ∈ μ₂(3)`).
-/

public section

namespace Papers.arxiv_2608_06826

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

section FiniteFieldConstruction

private local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The finite coordinates of an affine point on a Weierstrass curve. -/
private noncomputable def pointCoords {K : Type} [Field K] {W : WeierstrassCurve.Affine K} :
    W.Point → Finset K
  | .zero => ∅
  | .some (x := x) (y := y) _ => by
      classical
      exact {x, y}

/-- Pull back a point of `W₀ / K` whose coordinates lie in an intermediate field `F ⊆ K`. -/
private noncomputable def liftPoint {W₀ : WeierstrassCurve (ZMod 11)}
    {F : IntermediateField (ZMod 11) (AlgebraicClosure (ZMod 11))}
    (P : (W₀.toAffine⁄(AlgebraicClosure (ZMod 11))).Point)
    (hP : ∀ c ∈ pointCoords P, c ∈ F) :
    (W₀.toAffine⁄F).Point :=
  match P with
  | .zero => .zero
  | .some (x := x) (y := y) hns =>
    have hx : x ∈ F := hP x (by classical simp [pointCoords])
    have hy : y ∈ F := hP y (by classical simp [pointCoords])
    .some ⟨x, hx⟩ ⟨y, hy⟩
      ((W₀.toAffine.baseChange_nonsingular F.val.injective ⟨x, hx⟩ ⟨y, hy⟩).mp hns)

/-- `liftPoint` is a right inverse to `Point.map F.val`. -/
private theorem map_liftPoint {W₀ : WeierstrassCurve (ZMod 11)}
    {F : IntermediateField (ZMod 11) (AlgebraicClosure (ZMod 11))}
    [DecidableEq F] [DecidableEq (AlgebraicClosure (ZMod 11))]
    (P : (W₀.toAffine⁄(AlgebraicClosure (ZMod 11))).Point)
    (hP : ∀ c ∈ pointCoords P, c ∈ F) :
    Point.map F.val (liftPoint P hP) = P := by
  cases P with
  | zero => exact map_zero (Point.map F.val)
  | some hns =>
    simp [liftPoint, Point.map_some]

/-- Lift a `ZMod N`-basis of `N`-torsion over `AlgebraicClosure (ZMod 11)` to any intermediate
field `F` containing the coordinates of both basis points. -/
private noncomputable def liftTorsionBasis {W₀ : WeierstrassCurve (ZMod 11)}
    {F : IntermediateField (ZMod 11) (AlgebraicClosure (ZMod 11))}
    {N : ℕ} [DecidableEq F] [DecidableEq (AlgebraicClosure (ZMod 11))]
    (bK : Module.Basis (Fin 2) (ZMod N)
      (AddSubgroup.torsionBy (W₀.toAffine⁄(AlgebraicClosure (ZMod 11))).Point (N : ℤ)))
    (h0 : ∀ c ∈ pointCoords (bK 0).1, c ∈ F)
    (h1 : ∀ c ∈ pointCoords (bK 1).1, c ∈ F) :
    Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ)) := by
  let p0_val : (W₀.toAffine⁄F).Point := liftPoint (bK 0).1 h0
  let p1_val : (W₀.toAffine⁄F).Point := liftPoint (bK 1).1 h1
  have hp0_mem : p0_val ∈ AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    apply Point.map_injective (W' := W₀.toAffine) F.val
    rw [map_nsmul, map_liftPoint, map_zero (Point.map F.val)]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (bK 0).2
  have hp1_mem : p1_val ∈ AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    apply Point.map_injective (W' := W₀.toAffine) F.val
    rw [map_nsmul, map_liftPoint, map_zero (Point.map F.val)]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (bK 1).2
  let p0 : AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ) := ⟨p0_val, hp0_mem⟩
  let p1 : AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ) := ⟨p1_val, hp1_mem⟩
  let jAdd : AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ) →+
      AddSubgroup.torsionBy (W₀.toAffine⁄(AlgebraicClosure (ZMod 11))).Point (N : ℤ) :=
    { toFun := fun P => ⟨Point.map F.val P.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q => Subtype.ext (map_add _ _ _) }
  let j : AddSubgroup.torsionBy (W₀.toAffine⁄F).Point (N : ℤ) →ₗ[ZMod N]
      AddSubgroup.torsionBy (W₀.toAffine⁄(AlgebraicClosure (ZMod 11))).Point (N : ℤ) :=
    { jAdd with map_smul' := ZMod.map_smul jAdd }
  have hj_inj : Function.Injective j := fun P Q h =>
    Subtype.ext (Point.map_injective (W' := W₀.toAffine) F.val (congrArg Subtype.val h))
  have hj_surj : Function.Surjective j := by
    intro y
    refine ⟨bK.repr y 0 • p0 + bK.repr y 1 • p1, ?_⟩
    rw [map_add, map_smul, map_smul]
    have hj0 : j p0 = bK 0 := Subtype.ext (map_liftPoint (bK 0).1 h0)
    have hj1 : j p1 = bK 1 := Subtype.ext (map_liftPoint (bK 1).1 h1)
    rw [hj0, hj1]
    have hsum := bK.sum_repr y
    rw [Fin.sum_univ_two] at hsum
    exact hsum
  exact bK.map (LinearEquiv.ofBijective j ⟨hj_inj, hj_surj⟩).symm

/-- Construct a genuine finite field `F` of characteristic `11`, a supersingular `PokeSetup` on
`E₀ = pokeStartingCurve F` with `a = 3, b = 1, c = 1, n = 256`, and a separable degree-7
`PokeIsogenyWitness` (`q = 1`). -/
private theorem exists_finiteField_pokeSetup_and_witness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (S : PokeSetup F 11 3 1 1 256) (w : PokeIsogenyWitness S),
      w.q = 1 ∧ w.ψ.degree = 7 ∧ S.E₀ = pokeStartingCurve F := by
  classical
  let K := AlgebraicClosure (ZMod 11)
  have hcharK : CharP K 11 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 11) K).injective 11
  have : CharP K 11 := hcharK
  have hneK (m : ℕ) (hndvd : ¬(11 ∣ m)) : (m : K) ≠ 0 := by
    intro h0
    exact hndvd ((CharP.cast_eq_zero_iff K 11 m).mp h0)
  let W₀ : WeierstrassCurve (ZMod 11) := pokeStartingCurve (ZMod 11)
  have hWK : W₀.baseChange K = pokeStartingCurve K := pokeStartingCurve_baseChange (ZMod 11) K
  have hEllK : (W₀.baseChange K).IsElliptic := by
    rw [hWK]
    exact pokeStartingCurve_isElliptic K (hneK 2 (by decide))
  let : (W₀.baseChange K).IsElliptic := hEllK
  obtain ⟨b8⟩ := (W₀.baseChange K).nonempty_basis_torsionBy 8 (hneK 8 (by decide))
  obtain ⟨b3⟩ := (W₀.baseChange K).nonempty_basis_torsionBy 3 (hneK 3 (by decide))
  obtain ⟨b5⟩ := (W₀.baseChange K).nonempty_basis_torsionBy 5 (hneK 5 (by decide))
  obtain ⟨b7⟩ := (W₀.baseChange K).nonempty_basis_torsionBy 7 (hneK 7 (by decide))
  let coords : Finset K :=
    pointCoords (b8 0).1 ∪ pointCoords (b8 1).1 ∪
    pointCoords (b3 0).1 ∪ pointCoords (b3 1).1 ∪
    pointCoords (b5 0).1 ∪ pointCoords (b5 1).1 ∪
    pointCoords (b7 0).1 ∪ pointCoords (b7 1).1
  let F : IntermediateField (ZMod 11) K := IntermediateField.adjoin (ZMod 11) (coords : Set K)
  have hfinDim : FiniteDimensional (ZMod 11) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : FiniteDimensional (ZMod 11) F := hfinDim
  have : Finite F := Module.finite_of_finite (ZMod 11)
  let : Fintype F := Fintype.ofFinite F
  have hcharF : CharP F 11 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 11) F).injective 11
  have : CharP F 11 := hcharF
  have hneF (m : ℕ) (hndvd : ¬(11 ∣ m)) : (m : F) ≠ 0 := by
    intro h0
    exact hndvd ((CharP.cast_eq_zero_iff F 11 m).mp h0)
  have hWF : W₀.baseChange F = pokeStartingCurve F := pokeStartingCurve_baseChange (ZMod 11) F
  have hsub : ∀ c ∈ coords, c ∈ F := fun c hc =>
    IntermediateField.subset_adjoin (ZMod 11) (coords : Set K) hc
  have hsplit {s t : Finset K} (h : ∀ c ∈ s ∪ t, c ∈ F) :
      (∀ c ∈ s, c ∈ F) ∧ (∀ c ∈ t, c ∈ F) :=
    ⟨fun c hc => h c (Finset.mem_union_left t hc),
     fun c hc => h c (Finset.mem_union_right s hc)⟩
  obtain ⟨h7_pre, -⟩ := hsplit hsub
  obtain ⟨h5_pre, h70⟩ := hsplit h7_pre
  obtain ⟨h50_pre, h51⟩ := hsplit h5_pre
  obtain ⟨h3_pre, h50⟩ := hsplit h50_pre
  obtain ⟨h30_pre, h31⟩ := hsplit h3_pre
  obtain ⟨h8_pre, h30⟩ := hsplit h30_pre
  obtain ⟨h80, h81⟩ := hsplit h8_pre
  let b8F := liftTorsionBasis (F := F) b8 h80 h81
  let b3F := liftTorsionBasis (F := F) b3 h30 h31
  let b5F := liftTorsionBasis (F := F) b5 h50 h51
  have hEllF : (pokeStartingCurve F).IsElliptic :=
    pokeStartingCurve_isElliptic F (hneF 2 (by decide))
  have : (pokeStartingCurve F).IsElliptic := hEllF
  have hSS : (pokeStartingCurve F).IsSupersingular 11 :=
    pokeStartingCurve_isSupersingular (F := F) (p := 11) (by decide) (by decide)
  -- Cast the torsion bases along `hWF : W₀.baseChange F = pokeStartingCurve F`.
  let b2' : Module.Basis (Fin 2) (ZMod (2 ^ 3))
      (AddSubgroup.torsionBy (pokeStartingCurve F).toAffine.Point ((2 ^ 3 : ℕ) : ℤ)) :=
    hWF ▸ b8F
  let b3' : Module.Basis (Fin 2) (ZMod (3 ^ 1))
      (AddSubgroup.torsionBy (pokeStartingCurve F).toAffine.Point ((3 ^ 1 : ℕ) : ℤ)) :=
    hWF ▸ b3F
  let b5' : Module.Basis (Fin 2) (ZMod (5 ^ 1))
      (AddSubgroup.torsionBy (pokeStartingCurve F).toAffine.Point ((5 ^ 1 : ℕ) : ℤ)) :=
    hWF ▸ b5F
  let S : PokeSetup F 11 3 1 1 256 :=
    { hp := by decide
      hchar := hcharF
      ha := by decide
      hb := by decide
      hc := by decide
      h2 := hneF 2 (by decide)
      h3 := hneF 3 (by decide)
      h5 := hneF 5 (by decide)
      E₀ := pokeStartingCurve F
      isElliptic := hEllF
      isSupersingular := hSS
      basis2 := b2'
      basis3 := b3'
      basis5 := b5' }
  -- Construct a genuine separable degree-7 Vélu isogeny `ψ : E₀ → E_A` (`q = 1`).
  let T7_WF : (W₀.toAffine⁄F).Point := liftPoint (b7 0).1 h70
  have hord_T7_K : addOrderOf (b7 0).1 = 7 := by
    have hord_sub : addOrderOf (b7 0) = 7 := by
      refine (addOrderOf_eq_iff (by decide : 0 < 7)).mpr ⟨?_, fun m hm hpos h0 => ?_⟩
      · exact AddSubgroup.torsionBy.nsmul (b7 0)
      · have hcoord := congrArg (fun x => b7.repr x 0) h0
        simp only [map_nsmul, map_zero, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_eq_same, nsmul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] at hcoord
        have hdvd : 7 ∣ m := (ZMod.natCast_eq_zero_iff m 7).mp hcoord
        exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd) hm
    rw [AddSubgroup.addOrderOf_coe, hord_sub]
  have hord_T7_WF : addOrderOf T7_WF = 7 := by
    have hinj := Point.map_injective (W' := W₀.toAffine) F.val
    refine (addOrderOf_eq_iff (by decide : 0 < 7)).mpr ⟨?_, fun m hm hpos h0 => ?_⟩
    · apply hinj
      rw [map_nsmul, map_liftPoint, map_zero (Point.map F.val)]
      exact AddSubgroup.torsionBy.nsmul_iff.mp (b7 0).2
    · have h0K : m • (b7 0).1 = 0 := by
        rw [← map_liftPoint (b7 0).1 h70, ← map_nsmul, h0, map_zero (Point.map F.val)]
      exact Nat.not_lt.mpr
        (Nat.le_of_dvd hpos (hord_T7_K ▸ addOrderOf_dvd_of_nsmul_eq_zero h0K)) hm
  let T7_F : (pokeStartingCurve F).toAffine.Point := hWF ▸ T7_WF
  have hord_T7_F : addOrderOf T7_F = 7 := by
    have h : ∀ (W : WeierstrassCurve F) (heq : W₀.baseChange F = W),
        addOrderOf (heq ▸ T7_WF : W.toAffine.Point) = 7 := by
      rintro _ rfl
      exact hord_T7_WF
    exact h (pokeStartingCurve F) hWF
  have : Finite ((pokeStartingCurve F).toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let H7 : AddSubgroup ((pokeStartingCurve F).toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples T7_F).map
      (Point.equivBaseChangeSelf (pokeStartingCurve F).toAffine).toAddMonoidHom
  let E_A : WeierstrassCurve F := veluCurve (pokeStartingCurve F).toAffine H7
  let ψ : Isogeny (pokeStartingCurve F).toAffine E_A.toAffine :=
    veluIsogeny (pokeStartingCurve F).toAffine H7
  have hdeg7 : ψ.degree = 7 := by
    rw [degree_veluIsogeny]
    calc Nat.card H7
        = Nat.card (AddSubgroup.zmultiples T7_F) :=
          Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
            (Point.equivBaseChangeSelf (pokeStartingCurve F).toAffine).injective).symm.toEquiv
      _ = addOrderOf T7_F := Nat.card_zmultiples T7_F
      _ = 7 := hord_T7_F
  let w : PokeIsogenyWitness S :=
    { q := 1
      hq_pos := by decide
      hq_lt := by decide
      hcop := by decide
      E_A := E_A
      isElliptic := isElliptic_veluCurve (pokeStartingCurve F).toAffine H7
      ψ := ψ
      hdeg := by simpa using hdeg7 }
  exact ⟨F, inferInstance, inferInstance, inferInstance, S, w, rfl, hdeg7, rfl⟩

end FiniteFieldConstruction

/-! ### Public Unconditional Non-Vacuity Witnesses -/

/-- **Non-vacuity of `PokeSetup` and `PokeIsogenyWitness`**: there exists a genuine finite field `F`
of prime characteristic `p = 11 ≡ 3 (mod 4)`, a supersingular `PokeSetup F 11 3 1 1 256` on the
paper's starting curve `E₀ : y² = x³ + x` (`j = 1728`), and a genuine separable degree-7 isogeny
witness `w` (`q = 1, deg ψ = 7`). -/
theorem witness_pokeSetup_and_isogeny :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (S : PokeSetup F 11 3 1 1 256) (w : PokeIsogenyWitness S),
      let _ : S.E₀.IsElliptic := S.isElliptic
      w.q = 1 ∧ w.ψ.degree = 7 ∧ S.E₀ = pokeStartingCurve F ∧ S.E₀.j = 1728 := by
  obtain ⟨F, hF, hFin, hDec, S, w, hq, hdeg, hE₀⟩ := exists_finiteField_pokeSetup_and_witness
  refine ⟨F, hF, hFin, hDec, S, w, hq, hdeg, hE₀, ?_⟩
  have hEq : ∀ (W : WeierstrassCurve F) (hW : W.IsElliptic), W = pokeStartingCurve F →
      @WeierstrassCurve.j F _ W hW = 1728 := by
    rintro W hW rfl
    exact pokeStartingCurve_j F S.h2
  exact hEq S.E₀ S.isElliptic hE₀

/-- **Joint non-vacuity of POKÉ perfect correctness, POKEx correctness, and Theorem 2**:
instantiates `poke_decrypt_encryptDet`, `poke_deltaCorrect_zero`, `pokex_decaps_encap_eq`, and
`theorem_2_pokex_indCca_le` simultaneously on the genuine finite-field supersingular `PokeSetup`
with non-zero plaintext `m ≠ 0`, non-trivial coins `r.δ = 1`, and a non-trivial `(qG = 1, qH = 1)`-
query IND-CCA adversary. -/
theorem witness_poke_and_pokex_theorem_2 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (S : PokeSetup F 11 3 1 1 256) (w : PokeIsogenyWitness S)
      (kdf : PokeSharedSecret F → BitString 256)
      (G : BitString 256 → PokeCoins 3 1 1)
      (H : BitString 256 × PokeCiphertext F 256 → BitString 256)
      (m : BitString 256) (r : PokeCoins 3 1 1)
      (B : RandomizedROAdversary (PokePublicKey F) (BitString 256) (PokeCoins 3 1 1)
        (PokeCiphertext F 256) (BitString 256)),
      m ≠ 0 ∧ r.δ ≠ 0 ∧
      (pokeExplicitCoinPKE S (pure w) kdf).DeltaCorrect 0 ∧
      (∀ pk dk, (pk, dk) ∈ (ProbComp.eval (pokexKeyGen S (pure w) kdf)).support →
        let ct := encT (pokeExplicitCoinPKE S (pure w) kdf) G pk m
        pokexDecap S (pure w) kdf G H dk ct = H (m, ct)) ∧
      B.QueryBounds 1 1 ∧
      ∃ A : TwoStage (PokePublicKey F) (MessagePair (BitString 256)) (PokeCiphertext F 256) Bool
          (PokePublicKey F × BitString 256),
        foHiddenBitIndCcaAdvantage (pokexScheme S (pure w) kdf) B ≤
          (2 * (1 : ℝ) + 1 + 1) / (2 : ℝ) ^ 256 +
            3 * pkeHiddenBitIndCpaAdvantage (pokeExplicitCoinPKE S (pure w) kdf) A := by
  obtain ⟨F, hF, hFin, hDec, S, w, _, _, _⟩ := exists_finiteField_pokeSetup_and_witness
  let kdf : PokeSharedSecret F → BitString 256 := fun _ => fun _ => true
  let m : BitString 256 := fun _ => true
  let r : PokeCoins 3 1 1 := ⟨1, 1, 1⟩
  let G : BitString 256 → PokeCoins 3 1 1 := fun _ => r
  let H : BitString 256 × PokeCiphertext F 256 → BitString 256 := fun p => p.1
  let detB : ROAdversary (PokePublicKey F) (BitString 256) (PokeCoins 3 1 1)
      (PokeCiphertext F 256) (BitString 256) := fun ch => do
    let _ ← OracleComp.query (ROQuery.G m)
    let k ← OracleComp.query (ROQuery.H (false, m, ch.ct))
    return decide (k = ch.key)
  let B := RandomizedROAdversary.ofDeterministic detB
  have hB : B.QueryBounds 1 1 := by
    intro _ ch
    constructor
    · refine OracleComp.IsCostBounded.liftBind (ROQuery.G m) _ 0 fun _ => ?_
      refine OracleComp.IsCostBounded.liftBind (ROQuery.H (false, m, ch.ct)) _ 0 fun _ => ?_
      exact OracleComp.IsCostBounded.pure _ 0
    · refine OracleComp.IsCostBounded.liftBind (ROQuery.G m) _ 1 fun _ => ?_
      refine OracleComp.IsCostBounded.liftBind (ROQuery.H (false, m, ch.ct)) _ 0 fun _ => ?_
      exact OracleComp.IsCostBounded.pure _ 0
  have hm_ne : m ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, by decide⟩
    exact Bool.noConfusion h
  have hδ_ne : r.δ ≠ 0 := by decide
  refine ⟨F, hF, hFin, hDec, S, w, kdf, G, H, m, r, B, hm_ne, hδ_ne,
    poke_deltaCorrect_zero S (pure w) kdf,
    fun pk dk hkey => pokex_decaps_encap_eq S (pure w) kdf G H hkey m,
    hB, ?_⟩
  simpa using theorem_2_pokex_indCca_le S (pure w) kdf B hB

/-- **Joint non-vacuity of Theorem 1 (`theorem_1_poke_indCpa_rom_le_cpoke`)**: instantiates the
ROM IND-CPA reduction to C-POKE on the genuine finite-field supersingular `PokeSetup` with a
non-trivial `(q₁ = 1, q₂ = 1)`-query adversary issuing one `KDF` query in each stage. -/
theorem witness_theorem_1_poke_indCpa :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (S : PokeSetup F 11 3 1 1 256) (w : PokeIsogenyWitness S)
      (A : PokeRomCpaAdversary F 256),
      A.QueryBounds 1 1 ∧
      pokeIndCpaRomAdvantage S (pure w) A ≤
        ((1 + 1 : ℕ) : ℝ) * cpokeAdvantage S (pure w) (pokeIndCpaToCPoke A (1 + 1)) := by
  obtain ⟨F, hF, hFin, hDec, S, w, _, _, _⟩ := exists_finiteField_pokeSetup_and_witness
  let m₀ : BitString 256 := fun _ => false
  let m₁ : BitString 256 := fun _ => true
  let A : PokeRomCpaAdversary F 256 :=
    { Coins := Unit
      coins := pure ()
      State := BitString 256
      choose := fun _ pk => do
        let pad ← OracleComp.query (spec := KdfSpec F 256) ⟨pk.E_A, pk.X_A, pk.Y_A⟩
        return (⟨m₀, m₁⟩, pad)
      distinguish := fun _ pad ct => do
        let pad' ← OracleComp.query (spec := KdfSpec F 256) ⟨ct.header.E_AB, 0, 0⟩
        return decide (ct.payload = m₁ + pad + pad') }
  have hA : A.QueryBounds 1 1 := by
    constructor
    · intro _ pk
      exact OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
    · intro _ _ ct
      exact OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨F, hF, hFin, hDec, S, w, A, hA, theorem_1_poke_indCpa_rom_le_cpoke S (pure w) A hA⟩

/-- **Finite-field witness of the Algorithm 1 / Figure 2 swapped-kernel discrepancy**:
instantiates `poke_alg1_swapped_kernel_counterexample` on the genuine finite-field supersingular
`PokeSetup` and degree-7 isogeny witness. -/
theorem witness_alg1_swapped_kernel_discrepancy :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (S : PokeSetup F 11 3 1 1 256) (w : PokeIsogenyWitness S)
      (γ₃ : (ZMod (3 ^ 1))ˣ),
      let _ : S.E₀.IsElliptic := S.isElliptic
      let _ : w.E_A.IsElliptic := w.isElliptic
      let f := (Hom.ofIsogeny w.ψ).pointMap
      let R_A_swapped := γ₃.val.val • f S.S₀.1
      let S_A_swapped := γ₃.val.val • f S.R₀.1
      AddSubgroup.zmultiples (R_A_swapped + (0 : ZMod (3 ^ 1)).val • S_A_swapped) ≠
        (AddSubgroup.zmultiples (S.R₀ + (0 : ZMod (3 ^ 1)) • S.S₀).1).map
          (Hom.ofIsogeny w.ψ).pointMapHom := by
  obtain ⟨F, hF, hFin, hDec, S, w, _, _, _⟩ := exists_finiteField_pokeSetup_and_witness
  exact ⟨F, hF, hFin, hDec, S, w, 1, poke_alg1_swapped_kernel_counterexample S w 1⟩

/-- **Finite-field witness of the Kani `[-d₁]` kernel sign discrepancy (`main.tex:198`)**:
instantiates `kani_neg_d1_counterexample` on the supersingular curve `E₀ : y² = x³ + x` over a
finite extension `F / 𝔽₁₁` with a genuine separable degree-2 Vélu isogeny `γ : E₀ → E₂` and a
nonzero 3-torsion point `T ∈ E₀[3]` (`d₁ = 1, d₂ = 2, N = 3`). -/
theorem witness_kani_neg_d1_discrepancy :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (E₀ E₂ : WeierstrassCurve.Affine F) (_ : E₀.IsElliptic) (_ : E₂.IsElliptic)
      (γ : Isogeny E₀ E₂) (T : E₀.Point),
      γ.degree = 2 ∧ (1 + γ.degree) • T = 0 ∧ T ≠ 0 ∧
      kaniMap (Isogeny.id E₀) γ (Isogeny.id E₂) γ (-((1 : ℕ) • T),
        (Hom.ofIsogeny (γ.comp (Isogeny.id E₀))).pointMap T) ≠ 0 := by
  obtain ⟨F, hF, hFin, hDec, S, _, _, _, _⟩ := exists_finiteField_pokeSetup_and_witness
  let : S.E₀.IsElliptic := S.isElliptic
  let : Finite (S.E₀.toAffine⁄F).toAffine.Point := finite_point_of_finite _
  let P2_sub : AddSubgroup.torsionBy S.E₀.toAffine.Point ((2 ^ 3 : ℕ) : ℤ) :=
    (4 : ℕ) • S.basis2 0
  have hord2 : addOrderOf P2_sub.1 = 2 := by
    have hord_sub : addOrderOf P2_sub = 2 := by
      refine (addOrderOf_eq_iff (by decide : 0 < 2)).mpr ⟨?_, fun m hm hpos h0 => ?_⟩
      · change (2 : ℕ) • ((4 : ℕ) • S.basis2 0) = 0
        rw [← mul_nsmul]
        exact AddSubgroup.torsionBy.nsmul (S.basis2 0)
      · have hm1 : m = 1 := by omega
        subst hm1
        have hcoord := congrArg (fun x => S.basis2.repr x 0) h0
        simp only [one_nsmul, P2_sub, map_nsmul, map_zero, Module.Basis.repr_self,
          Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one,
          Finsupp.coe_zero, Pi.zero_apply] at hcoord
        exact absurd hcoord (by decide)
    rw [AddSubgroup.addOrderOf_coe, hord_sub]
  let H2 : AddSubgroup (S.E₀.toAffine⁄F).toAffine.Point :=
    (AddSubgroup.zmultiples P2_sub.1).map
      (Point.equivBaseChangeSelf S.E₀.toAffine).toAddMonoidHom
  let E₂ : WeierstrassCurve F := veluCurve S.E₀.toAffine H2
  let γ : Isogeny S.E₀.toAffine E₂.toAffine := veluIsogeny S.E₀.toAffine H2
  have hEll2 : E₂.IsElliptic := isElliptic_veluCurve S.E₀.toAffine H2
  have hdeg2 : γ.degree = 2 := by
    rw [degree_veluIsogeny]
    calc Nat.card H2
        = Nat.card (AddSubgroup.zmultiples P2_sub.1) :=
          Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
            (Point.equivBaseChangeSelf S.E₀.toAffine).injective).symm.toEquiv
      _ = addOrderOf P2_sub.1 := Nat.card_zmultiples P2_sub.1
      _ = 2 := hord2
  have hR0_ne : (S.basis3 0).1 ≠ 0 := by
    intro h0
    have hsub : S.basis3 0 = 0 := Subtype.ext h0
    have hcoord := congrArg (fun x => S.basis3.repr x 0) hsub
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hcoord
    exact absurd hcoord (by decide)
  have hR0_3 : (1 + γ.degree) • (S.basis3 0).1 = 0 := by
    rw [hdeg2]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (S.basis3 0).2
  exact ⟨F, hF, hFin, hDec, S.E₀.toAffine, E₂.toAffine, S.isElliptic, hEll2, γ, (S.basis3 0).1,
    hdeg2, hR0_3, hR0_ne, kani_neg_d1_counterexample γ hdeg2 hR0_ne⟩

/-- **Algebraic-closure witness of the M-SIDH Bob Weil-pairing exponent discrepancy
(`main.tex:220`)**: instantiates `msidh_bob_exponent_counterexample` on `E₀ : y² = x³ + x` over
`AlgebraicClosure (ZMod 11)` with `B = 3`, nontrivial mask `α = -1 ∈ μ₂(3)`, a separable degree-2
Vélu isogeny `φ : E₀ → E_A` (`Nat.Coprime 2 3`), and a `3`-torsion pair `(P, Q)` with nontrivial
Weil pairing `e₃(P, Q) ≠ 0`. -/
theorem witness_msidh_bob_exponent_discrepancy :
    ∃ (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : IsSepClosed K)
      (E E_A : WeierstrassCurve K) (_ : E.IsElliptic) (_ : E_A.IsElliptic)
      (φ : Isogeny E.toAffine E_A.toAffine) (h3 : (3 : K) ≠ 0)
      (α : msidhMaskGroup 3)
      (P Q : AddSubgroup.torsionBy E.toAffine.Point ((3 : ℕ) : ℤ)),
      φ.degree = 2 ∧ α.1 ≠ 1 ∧ weilPairing E 3 h3 P Q ≠ 0 ∧
      let P' : AddSubgroup.torsionBy E_A.toAffine.Point ((3 : ℕ) : ℤ) :=
        ⟨(Hom.ofIsogeny φ).pointMap P.1, by
          rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul,
            AddSubgroup.torsionBy.nsmul_iff.mp P.2, Hom.pointMap_zero]⟩
      let Q' : AddSubgroup.torsionBy E_A.toAffine.Point ((3 : ℕ) : ℤ) :=
        ⟨(Hom.ofIsogeny φ).pointMap Q.1, by
          rw [AddSubgroup.torsionBy.nsmul_iff, ← Hom.pointMap_nsmul,
            AddSubgroup.torsionBy.nsmul_iff.mp Q.2, Hom.pointMap_zero]⟩
      weilPairing E_A 3 h3 ((α.1 : ZMod 3) • P') ((α.1 : ZMod 3) • Q') ≠
        (3 : ℕ) • weilPairing E 3 h3 P Q := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let K := AlgebraicClosure (ZMod 11)
  have : CharP K 11 := charP_of_injective_algebraMap (algebraMap (ZMod 11) K).injective 11
  have hneK (m : ℕ) (hndvd : ¬(11 ∣ m)) : (m : K) ≠ 0 := fun h0 =>
    hndvd ((CharP.cast_eq_zero_iff K 11 m).mp h0)
  let E : WeierstrassCurve K := pokeStartingCurve K
  have hEll : E.IsElliptic := pokeStartingCurve_isElliptic K (hneK 2 (by decide))
  let : E.IsElliptic := hEll
  have h2 : (2 : K) ≠ 0 := hneK 2 (by decide)
  have h3 : (3 : K) ≠ 0 := hneK 3 (by decide)
  obtain ⟨b2⟩ := E.nonempty_basis_torsionBy 2 h2
  obtain ⟨b3⟩ := E.nonempty_basis_torsionBy 3 h3
  have hord2 : addOrderOf (b2 0).1 = 2 := by
    have hord_sub : addOrderOf (b2 0) = 2 := by
      refine (addOrderOf_eq_iff (by decide : 0 < 2)).mpr ⟨?_, fun m hm hpos h0 => ?_⟩
      · exact AddSubgroup.torsionBy.nsmul (b2 0)
      · have hm1 : m = 1 := by omega
        subst hm1
        have hcoord := congrArg (fun x => b2.repr x 0) h0
        simp only [one_nsmul, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
          Finsupp.coe_zero, Pi.zero_apply] at hcoord
        exact absurd hcoord (by decide)
    rw [AddSubgroup.addOrderOf_coe, hord_sub]
  have hfin_zmult : Finite (AddSubgroup.zmultiples (b2 0).1) := by
    refine Finite.of_surjective
      (fun i : Fin 2 => (⟨(i.val : ℤ) • (b2 0).1, ⟨i.val, rfl⟩⟩ :
        AddSubgroup.zmultiples (b2 0).1)) ?_
    rintro ⟨_, k, rfl⟩
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have h2z : (2 : ℤ) • (b2 0).1 = 0 := by
      have h2n : (2 : ℕ) • (b2 0).1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp (b2 0).2
      exact_mod_cast h2n
    have hrem : k • (b2 0).1 = (k % 2) • (b2 0).1 := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
      rw [add_zsmul, mul_zsmul, zsmul_comm, h2z, smul_zero, add_zero]
    rcases hk with h0 | h1
    · refine ⟨⟨0, by decide⟩, Subtype.ext ?_⟩
      simp [hrem, h0]
    · refine ⟨⟨1, by decide⟩, Subtype.ext ?_⟩
      simp [hrem, h1]
  let H2 : AddSubgroup (E.toAffine⁄K).toAffine.Point :=
    (AddSubgroup.zmultiples (b2 0).1).map
      (Point.equivBaseChangeSelf E.toAffine).toAddMonoidHom
  have : Finite H2 := Finite.of_equiv _
    (AddSubgroup.equivMapOfInjective _ _ (Point.equivBaseChangeSelf E.toAffine).injective).toEquiv
  let E_A : WeierstrassCurve K := veluCurve E.toAffine H2
  let φ : Isogeny E.toAffine E_A.toAffine := veluIsogeny E.toAffine H2
  have hEllA : E_A.IsElliptic := isElliptic_veluCurve E.toAffine H2
  have hdeg2 : φ.degree = 2 := by
    rw [degree_veluIsogeny]
    calc Nat.card H2
        = Nat.card (AddSubgroup.zmultiples (b2 0).1) :=
          Nat.card_congr (AddSubgroup.equivMapOfInjective _ _
            (Point.equivBaseChangeSelf E.toAffine).injective).symm.toEquiv
      _ = addOrderOf (b2 0).1 := Nat.card_zmultiples (b2 0).1
      _ = 2 := hord2
  have hP_ne : b3 0 ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun x => b3.repr x 0) h0
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hcoord
    exact absurd hcoord (by decide)
  have hQ_ex : ∃ Q : AddSubgroup.torsionBy E.toAffine.Point ((3 : ℕ) : ℤ),
      weilPairing E 3 h3 (b3 0) Q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne (weilPairing_nondegenerate (W := E) (N := 3) (hN := h3) hall)
  obtain ⟨Q, hpair_ne⟩ := hQ_ex
  let α : msidhMaskGroup 3 := ⟨-1, (mem_msidhMaskGroup_iff (-1 : (ZMod 3)ˣ)).mpr (by simp)⟩
  have hα_ne : α.1 ≠ 1 := by decide
  have hcop : Nat.Coprime φ.degree 3 := by rw [hdeg2]; decide
  exact ⟨K, inferInstance, inferInstance, inferInstance, E, E_A, hEll, hEllA, φ, h3, α, b3 0, Q,
    hdeg2, hα_ne, hpair_ne,
    msidh_bob_exponent_counterexample φ 3 h3 α (b3 0) Q hcop hpair_ne⟩

end Papers.arxiv_2608_06826
