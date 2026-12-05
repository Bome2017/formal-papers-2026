module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.RingTheory.GaloisRing
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Galois Rings of Length Two and Smith Normal Form Multiplicities

This module sets up the length-two unramified Galois ring `Rhat = GR(p^2, d) = GaloisRing p 2 f`
(reusing `CslibFrontier.Foundations.RingTheory.GaloisRing`), establishes the canonical
`F`-linear isomorphism `Rhat / p Rhat ≅ p Rhat` (`mulP` and `divP`), proves existence of
irreducible defining polynomials of every degree `d ≥ 1` modulo `p`, defines Smith normal form
multiplicities modulo `p^2`, proves their uniqueness over `GR(p^2, d)` and `ℤ/p^2ℤ`, and
proves Lemma 2.1 (`\label{lem:extend}` in `arXiv:2607.05800`, `main.tex:361-369`).

## Main definitions

* `Papers.arxiv_2607_05800.ResField`: the residue field `𝔽_p[X]/(f)` of `GaloisRing p 2 f`.
* `Papers.arxiv_2607_05800.mulP` / `divP`: the canonical isomorphism `F ≃ p Rhat`.
* `Papers.arxiv_2607_05800.liftRing`: an explicit section of `GaloisRing.residue p 2 f`.
* `Papers.arxiv_2607_05800.snfDiag` / `HasSNFMultiplicities`: Smith normal form
  `diag(1^{r₀}, p^{r₁}, 0^{r₂})` modulo `p^2`.

## Main results

* `Papers.arxiv_2607_05800.exists_monic_irreducible_mod_p`: existence of `GR(p^2, d)` for every
  prime `p` and degree `d ≥ 1`.
* `Papers.arxiv_2607_05800.HasSNFMultiplicities.unique_galoisRing`: uniqueness of Smith
  multiplicities over `GR(p^2, d)`.
* `Papers.arxiv_2607_05800.snf_extend_scalars`: Lemma 2.1 (`lem:extend`), invariance of Smith
  multiplicities under scalar extension from `ℤ/p^2ℤ` to `GR(p^2, d)`.
-/

public section

namespace Papers.arxiv_2607_05800

open Polynomial

/-- The residue field `𝔽_p[X]/(f)` of `GaloisRing p 2 f`. -/
abbrev ResField (p : ℕ) (f : ℤ[X]) : Type :=
  AdjoinRoot (f.map (Int.castRingHom (ZMod p)))

/-- Scalar extension homomorphism `ℤ/p^2ℤ →+* GR(p^2, d)`. -/
@[expose] noncomputable def zmodToGaloisRing (p : ℕ) (f : ℤ[X]) :
    ZMod (p ^ 2) →+* GaloisRing p 2 f :=
  AdjoinRoot.of (f.map (Int.castRingHom (ZMod (p ^ 2))))

section Existence

/-- For every prime `p` and every degree `d ≥ 1`, there exists a monic integer polynomial `f` of
degree `d` whose reduction modulo `p` is irreducible over `𝔽_p`. -/
theorem exists_monic_irreducible_mod_p (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 1 ≤ d) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
      Irreducible (f.map (Int.castRingHom (ZMod p))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p d)
  let g : (ZMod p)[X] := minpoly (ZMod p) α
  have hg_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have hg_monic : g.Monic := minpoly.monic hg_int
  have hg_irr : Irreducible g := minpoly.irreducible hg_int
  have hg_deg : g.natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank hg_int
    rw [hα, IntermediateField.finrank_top'] at h1
    rw [← h1, GaloisField.finrank p (by omega : d ≠ 0)]
  let f : ℤ[X] := X ^ d + ∑ i : Fin d, C ((g.coeff (i : ℕ)).val : ℤ) * X ^ (i : ℕ)
  have hsum_deg :
      (∑ i : Fin d, C ((g.coeff (i : ℕ)).val : ℤ) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr ?_
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  have hf_monic : f.Monic :=
    (Polynomial.monic_X_pow d).add_of_left (by simpa [Polynomial.degree_X_pow] using hsum_deg)
  have hf_deg : f.natDegree = d := by
    have hdeg : f.degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow d
      · simpa [Polynomial.degree_X_pow] using hsum_deg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hf_map : f.map (Int.castRingHom (ZMod p)) = g := by
    ext k
    have hmap_f : f.map (Int.castRingHom (ZMod p)) =
        X ^ d + ∑ i : Fin d, C (g.coeff (i : ℕ)) * X ^ (i : ℕ) := by
      rw [show f = X ^ d + ∑ i : Fin d, C ((g.coeff (i : ℕ)).val : ℤ) * X ^ (i : ℕ) from rfl]
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp
    rw [hmap_f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k < d
    · have hk_ne : k ≠ d := Nat.ne_of_lt hkd
      rw [ite_eq_right (fun h => absurd h hk_ne), zero_add]
      rw [Finset.sum_eq_single ⟨k, hkd⟩]
      · simp
      · intro b _ hb
        have hbk : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hbk]
      · simp
    · have hsum0 : ∑ x : Fin d, g.coeff (x : ℕ) * (if k = (x : ℕ) then (1 : ZMod p) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hx : k ≠ (x : ℕ) := by omega
        simp [hx]
      rw [hsum0, add_zero]
      by_cases hkeq : k = d
      · subst hkeq
        rw [ite_eq_left rfl, ← hg_deg]
        exact hg_monic.coeff_natDegree.symm
      · rw [ite_eq_right (fun h => absurd h hkeq)]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  exact ⟨f, hf_monic, hf_deg, hf_map ▸ hg_irr⟩

/-- For `d = 1` with `f = X`, the Galois ring `GaloisRing p 2 X` is canonically isomorphic to
`ℤ/p^2ℤ`. -/
noncomputable def galoisRingXEquiv (p : ℕ) : GaloisRing p 2 (X : ℤ[X]) ≃+* ZMod (p ^ 2) := by
  have hX : (X : ℤ[X]).map (Int.castRingHom (ZMod (p ^ 2))) = (X : (ZMod (p ^ 2))[X]) := by
    simp
  let toF : GaloisRing p 2 (X : ℤ[X]) →+* ZMod (p ^ 2) :=
    AdjoinRoot.lift (RingHom.id (ZMod (p ^ 2))) 0 (by simp [hX])
  let invF : ZMod (p ^ 2) →+* GaloisRing p 2 (X : ℤ[X]) := AdjoinRoot.of _
  have hroot : AdjoinRoot.root ((X : ℤ[X]).map (Int.castRingHom (ZMod (p ^ 2)))) = 0 := by
    have h := AdjoinRoot.eval₂_root ((X : ℤ[X]).map (Int.castRingHom (ZMod (p ^ 2))))
    simpa [hX] using h
  refine RingEquiv.ofRingHom toF invF (RingHom.ext fun x => ?_) (RingHom.ext fun x => ?_)
  · simp [toF, invF]
  · induction x using AdjoinRoot.induction_on with
    | ih P =>
      simp only [RingHom.comp_apply, RingHom.id_apply, toF, invF]
      rw [AdjoinRoot.lift_mk, Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
      have hP : AdjoinRoot.mk ((X : ℤ[X]).map (Int.castRingHom (ZMod (p ^ 2)))) P =
          AdjoinRoot.of _ (P.eval 0) := by
        have h1 : AdjoinRoot.mk ((X : ℤ[X]).map (Int.castRingHom (ZMod (p ^ 2)))) P =
            Polynomial.aeval
              (AdjoinRoot.root ((X : ℤ[X]).map (Int.castRingHom (ZMod (p ^ 2))))) P :=
          (AdjoinRoot.aeval_eq P).symm
        rw [h1, hroot, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero]
        rfl
      exact hP.symm

/-- `galoisRingXEquiv` sends the scalar inclusion `zmodToGaloisRing p X a` back to `a`. -/
@[simp]
theorem galoisRingXEquiv_zmodToGaloisRing (p : ℕ) (a : ZMod (p ^ 2)) :
    galoisRingXEquiv p (zmodToGaloisRing p X a) = a := by
  simp [galoisRingXEquiv, zmodToGaloisRing]

end Existence

section LengthTwoAlgebra

variable (p : ℕ) (f : ℤ[X])

/-- In `GaloisRing p 2 f`, `p^2 = 0`. -/
@[simp]
theorem galoisRing_p_sq_eq_zero : (p : GaloisRing p 2 f) ^ 2 = 0 := by
  have h : ((p ^ 2 : ℕ) : GaloisRing p 2 f) = 0 := by
    rw [← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
  simpa [Nat.cast_pow] using h

/-- In `GaloisRing p 2 f`, `p * p = 0`. -/
@[simp]
theorem galoisRing_p_mul_p : (p : GaloisRing p 2 f) * (p : GaloisRing p 2 f) = 0 := by
  simpa [sq] using galoisRing_p_sq_eq_zero p f

variable [Fact p.Prime]

/-- In `ℤ/p^2ℤ`, `p * a = 0` iff `a` vanishes modulo `p`. -/
private theorem zmod_p_mul_eq_zero_iff (a : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * a = 0 ↔
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) a = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff, sq]
  exact mul_dvd_mul_iff_left hp_pos.ne'

/-- In `GaloisRing p 2 f` (for monic `f`), `p * x = 0` iff `x` reduces to `0` modulo `p`. -/
theorem galoisRing_p_mul_eq_zero_iff (hf : f.Monic) (x : GaloisRing p 2 f) :
    (p : GaloisRing p 2 f) * x = 0 ↔ GaloisRing.residue p 2 f x = 0 := by
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by
    have := (Fact.out : p.Prime).one_lt; nlinarith)
  have hf_mod : (f.map (Int.castRingHom (ZMod (p ^ 2)))).Monic := hf.map _
  constructor
  · intro hpx
    let P := AdjoinRoot.modByMonicHom hf_mod x
    have hxP : AdjoinRoot.mk _ P = x := AdjoinRoot.mk_leftInverse hf_mod x
    have hdegP : P.degree < (f.map (Int.castRingHom (ZMod (p ^ 2)))).degree := by
      obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
      change (AdjoinRoot.modByMonicHom hf_mod (AdjoinRoot.mk _ Q)).degree < _
      rw [AdjoinRoot.modByMonicHom_mk]
      exact Polynomial.degree_modByMonic_lt Q hf_mod
    have hmk : AdjoinRoot.mk (f.map (Int.castRingHom (ZMod (p ^ 2))))
        (C (p : ZMod (p ^ 2)) * P) = 0 := by
      rw [map_mul, AdjoinRoot.mk_C, map_natCast, hxP, hpx]
    rw [AdjoinRoot.mk_eq_zero] at hmk
    have hzero : C (p : ZMod (p ^ 2)) * P = 0 := by
      by_contra hne
      have hdeg_le : (C (p : ZMod (p ^ 2)) * P).degree ≤ P.degree := by
        have h1 := Polynomial.degree_mul_le (C (p : ZMod (p ^ 2))) P
        have h2 : (C (p : ZMod (p ^ 2))).degree + P.degree ≤ 0 + P.degree :=
          add_le_add_left Polynomial.degree_C_le P.degree
        simpa using h1.trans h2
      exact hf_mod.not_dvd_of_degree_lt hne (hdeg_le.trans_lt hdegP) hmk
    have hPmap : P.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) = 0 := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      have hcoeff : (p : ZMod (p ^ 2)) * P.coeff i = 0 := by
        have := congrArg (fun q => q.coeff i) hzero
        simpa [Polynomial.coeff_C_mul] using this
      exact (zmod_p_mul_eq_zero_iff p (P.coeff i)).mp hcoeff
    rw [← hxP, GaloisRing.residue_mk, hPmap, map_zero]
  · intro hres
    have hmem : x ∈ RingHom.ker (GaloisRing.residue p 2 f) := hres
    rw [GaloisRing.ker_residue hf, Ideal.mem_span_singleton] at hmem
    obtain ⟨y, rfl⟩ := hmem
    rw [← mul_assoc, galoisRing_p_mul_p, zero_mul]

/-- Explicit lift section from `ResField p f` to `GaloisRing p 2 f`, reducing each residue class
modulo `f` and lifting its coefficients in `{0, …, p - 1}` to `ℤ/p^2ℤ`. -/
noncomputable def liftRing (hf : f.Monic) (x : ResField p f) : GaloisRing p 2 f :=
  let P := AdjoinRoot.modByMonicHom (hf.map (Int.castRingHom (ZMod p))) x
  AdjoinRoot.mk _ (∑ i ∈ P.support, C ((P.coeff i).val : ZMod (p ^ 2)) * X ^ i)

/-- Reducing `liftRing p f hf x` modulo `p` recovers `x`. -/
@[simp]
theorem residue_liftRing (hf : f.Monic) (x : ResField p f) :
    GaloisRing.residue p 2 f (liftRing p f hf x) = x := by
  let P := AdjoinRoot.modByMonicHom (hf.map (Int.castRingHom (ZMod p))) x
  change GaloisRing.residue p 2 f
    (AdjoinRoot.mk _ (∑ i ∈ P.support, C ((P.coeff i).val : ZMod (p ^ 2)) * X ^ i)) = x
  rw [GaloisRing.residue_mk]
  have hmap : (∑ i ∈ P.support, C ((P.coeff i).val : ZMod (p ^ 2)) * X ^ i).map
      (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) = P := by
    rw [Polynomial.map_sum]
    have hterm : ∀ i ∈ P.support,
        (C ((P.coeff i).val : ZMod (p ^ 2)) * X ^ i).map
          (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) =
          C (P.coeff i) * X ^ i := by
      intro i _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_natCast, ZMod.natCast_zmod_val]
    rw [Finset.sum_congr rfl hterm]
    exact (Polynomial.as_sum_support_C_mul_X_pow P).symm
  rw [hmap]
  exact AdjoinRoot.mk_leftInverse (hf.map (Int.castRingHom (ZMod p))) x

/-- `liftRing` sends `0` to `0`. -/
@[simp]
theorem liftRing_zero (hf : f.Monic) : liftRing p f hf 0 = 0 := by
  simp [liftRing]

/-- Canonical multiplication by `p` as a map `ResField p f → GaloisRing p 2 f`
(`x̄ ↦ p * lift(x̄)`). -/
noncomputable def mulP (hf : f.Monic) (x : ResField p f) : GaloisRing p 2 f :=
  (p : GaloisRing p 2 f) * liftRing p f hf x

/-- On any element `y` of `GaloisRing p 2 f`, `mulP (residue y) = p * y`. -/
@[simp]
theorem mulP_residue (hf : f.Monic) (y : GaloisRing p 2 f) :
    mulP p f hf (GaloisRing.residue p 2 f y) = (p : GaloisRing p 2 f) * y := by
  rw [mulP, ← sub_eq_zero, ← mul_sub]
  rw [galoisRing_p_mul_eq_zero_iff p f hf, map_sub, residue_liftRing, sub_self]

/-- `mulP` always lands in the kernel of reduction modulo `p`. -/
@[simp]
theorem residue_mulP (hf : f.Monic) (x : ResField p f) :
    GaloisRing.residue p 2 f (mulP p f hf x) = 0 := by
  rw [mulP, map_mul, map_natCast, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero,
    zero_mul]

/-- `mulP` is injective: `p x = p y` implies `x = y` in the residue field. -/
theorem mulP_injective (hf : f.Monic) : Function.Injective (mulP p f hf) := by
  intro x y h
  have hsub : (p : GaloisRing p 2 f) * (liftRing p f hf x - liftRing p f hf y) = 0 := by
    rw [mul_sub, ← mulP, ← mulP, h, sub_self]
  rw [galoisRing_p_mul_eq_zero_iff p f hf, map_sub, residue_liftRing, residue_liftRing,
    sub_eq_zero] at hsub
  exact hsub

/-- `mulP` maps `0` to `0`. -/
@[simp]
theorem mulP_zero (hf : f.Monic) : mulP p f hf 0 = 0 := by
  rw [mulP, liftRing_zero, mul_zero]

/-- `mulP` maps `1` to `p`. -/
@[simp]
theorem mulP_one (hf : f.Monic) : mulP p f hf 1 = (p : GaloisRing p 2 f) := by
  have h := mulP_residue p f hf 1
  simpa using h

/-- `mulP` is additive. -/
theorem mulP_add (hf : f.Monic) (x y : ResField p f) :
    mulP p f hf (x + y) = mulP p f hf x + mulP p f hf y := by
  have h := mulP_residue p f hf (liftRing p f hf x + liftRing p f hf y)
  rw [map_add, residue_liftRing, residue_liftRing, mul_add] at h
  exact h

/-- `mulP` preserves negation. -/
theorem mulP_neg (hf : f.Monic) (x : ResField p f) :
    mulP p f hf (-x) = -mulP p f hf x := by
  have h := mulP_residue p f hf (-liftRing p f hf x)
  rw [map_neg, residue_liftRing, mul_neg] at h
  exact h

/-- `mulP` preserves subtraction. -/
theorem mulP_sub (hf : f.Monic) (x y : ResField p f) :
    mulP p f hf (x - y) = mulP p f hf x - mulP p f hf y := by
  rw [sub_eq_add_neg, mulP_add, mulP_neg, sub_eq_add_neg]

/-- Multiplying `mulP x` on the left by `a ∈ GR(p^2, d)` equals `mulP (residue a * x)`. -/
theorem mul_mulP (hf : f.Monic) (a : GaloisRing p 2 f) (x : ResField p f) :
    a * mulP p f hf x = mulP p f hf (GaloisRing.residue p 2 f a * x) := by
  have h := mulP_residue p f hf (a * liftRing p f hf x)
  rw [map_mul, residue_liftRing] at h
  rw [h, mulP]
  ring

/-- Multiplying `mulP x` on the right by `a ∈ GR(p^2, d)` equals `mulP (x * residue a)`. -/
theorem mulP_mul (hf : f.Monic) (x : ResField p f) (a : GaloisRing p 2 f) :
    mulP p f hf x * a = mulP p f hf (x * GaloisRing.residue p 2 f a) := by
  rw [mul_comm, mul_mulP, mul_comm]

/-- Unambiguous division by `p` modulo `p` for elements of `p Rhat` (`z / p mod p`).
Returns `0` outside `p Rhat`. -/
noncomputable def divP (hf : f.Monic) (z : GaloisRing p 2 f) : ResField p f :=
  @dite _ (GaloisRing.residue p 2 f z = 0) (Classical.propDecidable _)
    (fun h =>
      have hmem : z ∈ Ideal.span {(p : GaloisRing p 2 f)} := by
        rw [← GaloisRing.ker_residue hf]; exact h
      GaloisRing.residue p 2 f (Ideal.mem_span_singleton.mp hmem).choose)
    (fun _ => 0)

/-- For `z ∈ p Rhat`, `mulP (divP z) = z`. -/
theorem mulP_divP (hf : f.Monic) {z : GaloisRing p 2 f} (hz : GaloisRing.residue p 2 f z = 0) :
    mulP p f hf (divP p f hf z) = z := by
  classical
  simp only [divP, dite_eq_left hz, mulP_residue]
  have hmem : z ∈ Ideal.span {(p : GaloisRing p 2 f)} := by
    rw [← GaloisRing.ker_residue hf]; exact hz
  exact (Ideal.mem_span_singleton.mp hmem).choose_spec.symm

/-- `divP` is the left inverse of `mulP`. -/
@[simp]
theorem divP_mulP (hf : f.Monic) (x : ResField p f) :
    divP p f hf (mulP p f hf x) = x :=
  mulP_injective p f hf (mulP_divP p f hf (residue_mulP p f hf x))

/-- `divP (p * y) = residue y` for every `y ∈ GR(p^2, d)`. -/
@[simp]
theorem divP_p_mul (hf : f.Monic) (y : GaloisRing p 2 f) :
    divP p f hf ((p : GaloisRing p 2 f) * y) = GaloisRing.residue p 2 f y := by
  rw [← mulP_residue p f hf y, divP_mulP]

/-- `divP 0 = 0`. -/
@[simp]
theorem divP_zero (hf : f.Monic) : divP p f hf 0 = 0 := by
  simpa using divP_mulP p f hf 0

/-- Outside `p Rhat`, `divP` returns `0`. -/
theorem divP_eq_zero_of_residue_ne_zero (hf : f.Monic) {z : GaloisRing p 2 f}
    (hz : GaloisRing.residue p 2 f z ≠ 0) : divP p f hf z = 0 := by
  classical
  simp only [divP, dite_eq_right hz]

/-- `divP` is additive on `p Rhat`. -/
theorem divP_add (hf : f.Monic) {z₁ z₂ : GaloisRing p 2 f}
    (h₁ : GaloisRing.residue p 2 f z₁ = 0) (h₂ : GaloisRing.residue p 2 f z₂ = 0) :
    divP p f hf (z₁ + z₂) = divP p f hf z₁ + divP p f hf z₂ := by
  apply mulP_injective p f hf
  rw [mulP_add, mulP_divP p f hf (by rw [map_add, h₁, h₂, add_zero]),
    mulP_divP p f hf h₁, mulP_divP p f hf h₂]

/-- `divP` respects negation on `p Rhat`. -/
theorem divP_neg (hf : f.Monic) {z : GaloisRing p 2 f} (hz : GaloisRing.residue p 2 f z = 0) :
    divP p f hf (-z) = -divP p f hf z := by
  apply mulP_injective p f hf
  rw [mulP_neg, mulP_divP p f hf (by rw [map_neg, hz, neg_zero]), mulP_divP p f hf hz]

/-- `divP` respects subtraction on `p Rhat`. -/
theorem divP_sub (hf : f.Monic) {z₁ z₂ : GaloisRing p 2 f}
    (h₁ : GaloisRing.residue p 2 f z₁ = 0) (h₂ : GaloisRing.residue p 2 f z₂ = 0) :
    divP p f hf (z₁ - z₂) = divP p f hf z₁ - divP p f hf z₂ := by
  rw [sub_eq_add_neg, divP_add p f hf h₁ (by rw [map_neg, h₂, neg_zero]), divP_neg p f hf h₂,
    sub_eq_add_neg]

/-- `divP (a * z) = residue a * divP z` when `z ∈ p Rhat`. -/
theorem divP_mul_left (hf : f.Monic) (a : GaloisRing p 2 f) {z : GaloisRing p 2 f}
    (hz : GaloisRing.residue p 2 f z = 0) :
    divP p f hf (a * z) = GaloisRing.residue p 2 f a * divP p f hf z := by
  apply mulP_injective p f hf
  rw [← mul_mulP, mulP_divP p f hf (by rw [map_mul, hz, mul_zero]), mulP_divP p f hf hz]

/-- `divP (z * a) = divP z * residue a` when `z ∈ p Rhat`. -/
theorem divP_mul_right (hf : f.Monic) {z : GaloisRing p 2 f}
    (hz : GaloisRing.residue p 2 f z = 0) (a : GaloisRing p 2 f) :
    divP p f hf (z * a) = divP p f hf z * GaloisRing.residue p 2 f a := by
  rw [mul_comm, divP_mul_left p f hf a hz, mul_comm]

/-- `divP` distributes over finite sums of elements in `p Rhat`. -/
theorem divP_sum {ι : Type*} (hf : f.Monic) (s : Finset ι) (g : ι → GaloisRing p 2 f)
    (hg : ∀ i ∈ s, GaloisRing.residue p 2 f (g i) = 0) :
    divP p f hf (∑ i ∈ s, g i) = ∑ i ∈ s, divP p f hf (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : GaloisRing.residue p 2 f (g a) = 0 := hg a (Finset.mem_insert_self a s)
    have hs0 : GaloisRing.residue p 2 f (∑ i ∈ s, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [divP_add p f hf ha0 hs0, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

/-- Cardinality of `GaloisRing p 2 f` is `(p ^ deg f) ^ 2`. -/
theorem natCard_galoisRing (hf : f.Monic) :
    Nat.card (GaloisRing p 2 f) = (p ^ f.natDegree) ^ 2 := by
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr (by
    have := (Fact.out : p.Prime).one_lt; nlinarith)
  have hf_mod : (f.map (Int.castRingHom (ZMod (p ^ 2)))).Monic := hf.map _
  let b := (AdjoinRoot.powerBasis' hf_mod).basis
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hf.natDegree_map, ← pow_mul, mul_comm 2, pow_mul]

/-- Cardinality of `p Rhat` equals `p ^ deg f`. -/
theorem natCard_range_p_mul (hf : f.Monic) :
    Nat.card (Set.range fun y : GaloisRing p 2 f => (p : GaloisRing p 2 f) * y) =
      p ^ f.natDegree := by
  let e : ResField p f ≃ Set.range (fun y : GaloisRing p 2 f => (p : GaloisRing p 2 f) * y) :=
    Equiv.ofBijective
      (fun x => ⟨mulP p f hf x, liftRing p f hf x, rfl⟩)
      ⟨fun x y h => mulP_injective p f hf (congrArg Subtype.val h),
       fun ⟨z, y, hy⟩ => ⟨GaloisRing.residue p 2 f y, Subtype.ext (by simp [hy])⟩⟩
  rw [← Nat.card_congr e, GaloisRing.natCard_adjoinRoot hf]

/-- `GaloisRing p 2 f` is finite for monic `f`. -/
theorem finite_galoisRing (hf : f.Monic) : Finite (GaloisRing p 2 f) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_galoisRing p f hf]
  positivity [((Fact.out : p.Prime).pos)]

/-- `ResField p f` is finite for monic `f`. -/
theorem finite_resField (hf : f.Monic) : Finite (ResField p f) := by
  apply Nat.finite_of_card_ne_zero
  rw [GaloisRing.natCard_adjoinRoot hf]
  positivity [((Fact.out : p.Prime).pos)]

end LengthTwoAlgebra

section SmithNormalForm

/-- The canonical Smith normal form diagonal matrix `diag(1^{r₀}, p^{r₁}, 0^{r₂})` of size
`n × n` over a commutative ring `R`. -/
def snfDiag (p n r₀ r₁ : ℕ) {R : Type*} [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n =>
    if (i : ℕ) < r₀ then (1 : R)
    else if (i : ℕ) < r₀ + r₁ then (p : R)
    else 0

/-- Entry formula for `snfDiag`. -/
theorem snfDiag_apply (p n r₀ r₁ : ℕ) {R : Type*} [CommRing R] (i j : Fin n) :
    snfDiag p n r₀ r₁ (R := R) i j =
      if i = j then
        if (i : ℕ) < r₀ then (1 : R)
        else if (i : ℕ) < r₀ + r₁ then (p : R)
        else 0
      else 0 := by
  simp [snfDiag, Matrix.diagonal_apply]

/-- `A` has Smith normal form multiplicities `(r₀, r₁, r₂)` modulo `p^2` over `R`:
`r₀ + r₁ + r₂ = n` and `U * A * V = diag(1^{r₀}, p^{r₁}, 0^{r₂})` for `U, V ∈ GL_n(R)`. -/
def HasSNFMultiplicities (p : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (r₀ r₁ r₂ : ℕ) : Prop :=
  r₀ + r₁ + r₂ = n ∧
    ∃ U V : Matrix.GeneralLinearGroup (Fin n) R,
      (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) = snfDiag p n r₀ r₁

/-- Characterization of `HasSNFMultiplicities`. -/
theorem hasSNFMultiplicities_iff {p n r₀ r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} :
    HasSNFMultiplicities p A r₀ r₁ r₂ ↔
      r₀ + r₁ + r₂ = n ∧
        ∃ U V : Matrix.GeneralLinearGroup (Fin n) R,
          (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) =
            snfDiag p n r₀ r₁ :=
  Iff.rfl

/-- Constructor for `HasSNFMultiplicities`. -/
theorem HasSNFMultiplicities.mk {p n r₀ r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hsum : r₀ + r₁ + r₂ = n)
    (U V : Matrix.GeneralLinearGroup (Fin n) R)
    (hUV : (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) =
      snfDiag p n r₀ r₁) :
    HasSNFMultiplicities p A r₀ r₁ r₂ :=
  ⟨hsum, U, V, hUV⟩

/-- The sum of Smith multiplicities equals the matrix dimension `n`. -/
theorem HasSNFMultiplicities.sum_eq {p n r₀ r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : HasSNFMultiplicities p A r₀ r₁ r₂) :
    r₀ + r₁ + r₂ = n :=
  hA.1

/-- `HasSNFMultiplicities` is preserved by multiplying on the left and right by units in `GL_n`. -/
theorem HasSNFMultiplicities.mul_equiv {p n r₀ r₁ r₂ : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : HasSNFMultiplicities p A r₀ r₁ r₂)
    (P Q : Matrix.GeneralLinearGroup (Fin n) R) :
    HasSNFMultiplicities p ((P : Matrix (Fin n) (Fin n) R) * A * (Q : Matrix (Fin n) (Fin n) R))
      r₀ r₁ r₂ := by
  rcases hA with ⟨hsum, U, V, hUV⟩
  refine ⟨hsum, U * P⁻¹, Q⁻¹ * V, ?_⟩
  have hPinv : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      (P : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast Units.inv_mul P
  have hQinv : (Q : Matrix (Fin n) (Fin n) R) *
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast Units.mul_inv Q
  have h1 : ((U * P⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      ((P : Matrix (Fin n) (Fin n) R) * A * (Q : Matrix (Fin n) (Fin n) R)) *
      ((Q⁻¹ * V : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) := by
    simp only [Units.val_mul]
    calc
      (U : Matrix (Fin n) (Fin n) R) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          ((P : Matrix (Fin n) (Fin n) R) * A * (Q : Matrix (Fin n) (Fin n) R)) *
          (((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
            (V : Matrix (Fin n) (Fin n) R))
        = (U : Matrix (Fin n) (Fin n) R) *
            (((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
              (P : Matrix (Fin n) (Fin n) R)) * A *
            ((Q : Matrix (Fin n) (Fin n) R) *
              ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R)) *
            (V : Matrix (Fin n) (Fin n) R) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) R) * A * (V : Matrix (Fin n) (Fin n) R) := by
            rw [hPinv, hQinv, Matrix.mul_one, Matrix.mul_one]
  rw [h1, hUV]

/-- `HasSNFMultiplicities` is preserved under any ring homomorphism `φ : R →+* S`. -/
theorem HasSNFMultiplicities.map {p n r₀ r₁ r₂ : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {A : Matrix (Fin n) (Fin n) R} (hA : HasSNFMultiplicities p A r₀ r₁ r₂) :
    HasSNFMultiplicities p (A.map φ) r₀ r₁ r₂ := by
  rcases hA with ⟨hsum, U, V, hUV⟩
  refine ⟨hsum, Matrix.GeneralLinearGroup.map φ U, Matrix.GeneralLinearGroup.map φ V, ?_⟩
  change (U : Matrix (Fin n) (Fin n) R).map φ * A.map φ * (V : Matrix (Fin n) (Fin n) R).map φ = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, hUV]
  ext i j
  simp only [snfDiag, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- `snfDiag` commutes with entrywise matrix maps. -/
theorem snfDiag_map {p n r₀ r₁ : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (snfDiag p n r₀ r₁ (R := R)).map φ = snfDiag p n r₀ r₁ (R := S) := by
  ext i j
  simp only [snfDiag, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Cardinality of `Set.range (U * A * V).mulVec` equals `Nat.card (Set.range A.mulVec)` for
invertible `U, V`. -/
private theorem natCard_range_mulVec_equiv {n : ℕ} {R : Type*} [CommRing R]
    (U V : Matrix.GeneralLinearGroup (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    Nat.card (Set.range ((U : Matrix (Fin n) (Fin n) R) * A *
      (V : Matrix (Fin n) (Fin n) R)).mulVec) = Nat.card (Set.range A.mulVec) := by
  have hVinv : (V : Matrix (Fin n) (Fin n) R) *
      ((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast Units.mul_inv V
  have hUinv : ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      (U : Matrix (Fin n) (Fin n) R) = 1 := by
    exact_mod_cast Units.inv_mul U
  have hV : Set.range ((A * (V : Matrix (Fin n) (Fin n) R)).mulVec) = Set.range A.mulVec := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(V : Matrix (Fin n) (Fin n) R).mulVec x, by rw [Matrix.mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R).mulVec x,
        ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVinv, Matrix.mul_one]
  have hU_inj : Function.Injective (U : Matrix (Fin n) (Fin n) R).mulVec := by
    intro x y h
    have := congrArg
      ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R).mulVec h
    simpa [Matrix.mulVec_mulVec, hUinv] using this
  have hrange : Set.range (((U : Matrix (Fin n) (Fin n) R) * A *
      (V : Matrix (Fin n) (Fin n) R)).mulVec) =
      (U : Matrix (Fin n) (Fin n) R).mulVec '' Set.range A.mulVec := by
    rw [Matrix.mul_assoc, ← hV]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(A * (V : Matrix (Fin n) (Fin n) R)).mulVec x, ⟨x, rfl⟩,
        by rw [Matrix.mulVec_mulVec]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by rw [Matrix.mulVec_mulVec]⟩
  rw [hrange]
  exact Nat.card_congr (Equiv.Set.image _ _ hU_inj).symm

/-- Cardinality of the image of `snfDiag p n r₀ r₁` over `GaloisRing p 2 f` is
`(p ^ deg f) ^ (2 * r₀ + r₁)`. -/
private theorem natCard_range_snfDiag {p n r₀ r₁ r₂ : ℕ} {f : ℤ[X]} [Fact p.Prime] (hf : f.Monic)
    (hsum : r₀ + r₁ + r₂ = n) :
    Nat.card (Set.range (snfDiag p n r₀ r₁ (R := GaloisRing p 2 f)).mulVec) =
      (p ^ f.natDegree) ^ (2 * r₀ + r₁) := by
  let R := GaloisRing p 2 f
  have : Finite R := finite_galoisRing p f hf
  let S : Fin n → Set R := fun i =>
    if (i : ℕ) < r₀ then Set.univ
    else if (i : ℕ) < r₀ + r₁ then Set.range (fun y : R => (p : R) * y)
    else {0}
  have hrange : Set.range (snfDiag p n r₀ r₁ (R := R)).mulVec = Set.univ.pi S := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩ i _
      simp only [snfDiag, Matrix.mulVec_diagonal, S]
      split_ifs with h1 h2
      · trivial
      · exact ⟨x i, rfl⟩
      · simp
    · intro hv
      have hchoose : ∀ i : Fin n, ∃ c : R,
          (if (i : ℕ) < r₀ then (1 : R)
           else if (i : ℕ) < r₀ + r₁ then (p : R) else 0) * c = v i := by
        intro i
        have hi := hv i trivial
        simp only [S] at hi
        split_ifs at hi ⊢ with h1 h2
        · exact ⟨v i, one_mul _⟩
        · obtain ⟨y, hy⟩ := hi
          exact ⟨y, hy⟩
        · exact ⟨0, by rw [zero_mul, Set.mem_singleton_iff.mp hi]⟩
      choose x hx using hchoose
      exact ⟨x, funext fun i => by simpa [snfDiag, Matrix.mulVec_diagonal] using hx i⟩
  rw [hrange, Nat.card_congr (Equiv.Set.univPi S), Nat.card_pi]
  have hfactor : ∀ i : Fin n, Nat.card (S i) =
      if (i : ℕ) < r₀ then (p ^ f.natDegree) ^ 2
      else if (i : ℕ) < r₀ + r₁ then p ^ f.natDegree
      else 1 := by
    intro i
    simp only [S]
    split_ifs with h1 h2
    · rw [Nat.card_congr (Equiv.Set.univ R), natCard_galoisRing p f hf]
    · exact natCard_range_p_mul p f hf
    · exact Nat.card_unique
  simp_rw [hfactor]
  have hprod : (∏ i : Fin n,
      if (i : ℕ) < r₀ then (p ^ f.natDegree) ^ 2
      else if (i : ℕ) < r₀ + r₁ then p ^ f.natDegree
      else 1) = (p ^ f.natDegree) ^ (2 * r₀ + r₁) := by
    have hsplit : ∀ i : Fin n,
        (if (i : ℕ) < r₀ then (p ^ f.natDegree) ^ 2
         else if (i : ℕ) < r₀ + r₁ then p ^ f.natDegree
         else 1) =
        (p ^ f.natDegree) ^ (if (i : ℕ) < r₀ then 2 else if (i : ℕ) < r₀ + r₁ then 1 else 0) := by
      intro i; split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hcard0 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < r₀).card = r₀ := by
      let e : Fin r₀ ↪ Fin n := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by
        exact congrArg (fun x : Fin n => x.1) h)⟩
      have hset : (Finset.univ.filter fun i : Fin n => (i : ℕ) < r₀) = Finset.univ.map e := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      rw [hset, Finset.card_map, Finset.card_fin]
    have hcard1 : (Finset.univ.filter fun i : Fin n => r₀ ≤ (i : ℕ) ∧ (i : ℕ) < r₀ + r₁).card =
        r₁ := by
      let e : Fin r₁ ↪ Fin n :=
        ⟨fun i => ⟨r₀ + i.1, by omega⟩, fun a b h => Fin.ext (by
          have : r₀ + a.1 = r₀ + b.1 := congrArg (fun x : Fin n => x.1) h; omega)⟩
      have hset : (Finset.univ.filter fun i : Fin n => r₀ ≤ (i : ℕ) ∧ (i : ℕ) < r₀ + r₁) =
          Finset.univ.map e := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨i.1 - r₀, by omega⟩, Fin.ext (by change r₀ + (i.1 - r₀) = i.1; omega)⟩
        · rintro ⟨j, rfl⟩; change r₀ ≤ r₀ + j.1 ∧ r₀ + j.1 < r₀ + r₁; omega
      rw [hset, Finset.card_map, Finset.card_fin]
    calc
      ∑ i : Fin n, (if (i : ℕ) < r₀ then 2 else if (i : ℕ) < r₀ + r₁ then 1 else 0)
        = ∑ i : Fin n, ((if (i : ℕ) < r₀ then 2 else 0) +
            (if r₀ ≤ (i : ℕ) ∧ (i : ℕ) < r₀ + r₁ then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> omega
      _ = (∑ i : Fin n, if (i : ℕ) < r₀ then 2 else 0) +
          (∑ i : Fin n, if r₀ ≤ (i : ℕ) ∧ (i : ℕ) < r₀ + r₁ then 1 else 0) :=
          Finset.sum_add_distrib
      _ = 2 * r₀ + r₁ := by
          simp [Finset.sum_ite, hcard0, hcard1, mul_comm]
  exact hprod

/-- Cardinality of the image of `p • snfDiag p n r₀ r₁` over `GaloisRing p 2 f` is
`(p ^ deg f) ^ r₀`. -/
private theorem natCard_range_p_smul_snfDiag {p n r₀ r₁ r₂ : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hf : f.Monic) (hsum : r₀ + r₁ + r₂ = n) :
    Nat.card (Set.range ((p : GaloisRing p 2 f) •
      snfDiag p n r₀ r₁ (R := GaloisRing p 2 f)).mulVec) = (p ^ f.natDegree) ^ r₀ := by
  let R := GaloisRing p 2 f
  have : Finite R := finite_galoisRing p f hf
  have hsmul : (p : R) • snfDiag p n r₀ r₁ (R := R) =
      Matrix.diagonal fun i : Fin n => if (i : ℕ) < r₀ then (p : R) else 0 := by
    ext i j
    simp only [Matrix.smul_apply, snfDiag, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hij h1 h2
    · rw [mul_one]
    · rw [galoisRing_p_mul_p]
    · rw [mul_zero]
    · rw [mul_zero]
  rw [hsmul]
  let S : Fin n → Set R := fun i =>
    if (i : ℕ) < r₀ then Set.range (fun y : R => (p : R) * y) else {0}
  have hrange : Set.range (Matrix.diagonal fun i : Fin n =>
      if (i : ℕ) < r₀ then (p : R) else 0).mulVec = Set.univ.pi S := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩ i _
      simp only [Matrix.mulVec_diagonal, S]
      split_ifs
      · exact ⟨x i, rfl⟩
      · simp
    · intro hv
      have hchoose : ∀ i : Fin n, ∃ c : R,
          (if (i : ℕ) < r₀ then (p : R) else 0) * c = v i := by
        intro i
        have hi := hv i trivial
        simp only [S] at hi
        split_ifs at hi ⊢ with h1
        · obtain ⟨y, hy⟩ := hi; exact ⟨y, hy⟩
        · exact ⟨0, by rw [zero_mul, Set.mem_singleton_iff.mp hi]⟩
      choose x hx using hchoose
      exact ⟨x, funext fun i => by simpa [Matrix.mulVec_diagonal] using hx i⟩
  rw [hrange, Nat.card_congr (Equiv.Set.univPi S), Nat.card_pi]
  have hfactor : ∀ i : Fin n, Nat.card (S i) =
      if (i : ℕ) < r₀ then p ^ f.natDegree else 1 := by
    intro i
    simp only [S]
    split_ifs
    · exact natCard_range_p_mul p f hf
    · exact Nat.card_unique
  simp_rw [hfactor]
  have hcard0 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < r₀).card = r₀ := by
    let e : Fin r₀ ↪ Fin n := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by
      exact congrArg (fun x : Fin n => x.1) h)⟩
    have hset : (Finset.univ.filter fun i : Fin n => (i : ℕ) < r₀) = Finset.univ.map e := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hset, Finset.card_map, Finset.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard0]

/-- **Uniqueness of Smith normal form multiplicities over `GR(p^2, d)`.**
If `A` admits two Smith decompositions over `GaloisRing p 2 f` (for monic `f` of degree `d ≥ 1`),
their multiplicities `(r₀, r₁, r₂)` coincide. -/
theorem HasSNFMultiplicities.unique_galoisRing {p n r₀ r₁ r₂ r₀' r₁' r₂' : ℕ} {f : ℤ[X]}
    [Fact p.Prime] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)}
    (h1 : HasSNFMultiplicities p A r₀ r₁ r₂) (h2 : HasSNFMultiplicities p A r₀' r₁' r₂') :
    r₀ = r₀' ∧ r₁ = r₁' ∧ r₂ = r₂' := by
  have hq : 1 < p ^ f.natDegree := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hcard_full : ∀ (a b c : ℕ), HasSNFMultiplicities p A a b c →
      Nat.card (Set.range A.mulVec) = (p ^ f.natDegree) ^ (2 * a + b) := by
    rintro a b c ⟨hsum, U, V, hUV⟩
    rw [← natCard_range_mulVec_equiv U V A, hUV]
    exact natCard_range_snfDiag hf hsum
  have hcard_p : ∀ (a b c : ℕ), HasSNFMultiplicities p A a b c →
      Nat.card (Set.range ((p : GaloisRing p 2 f) • A).mulVec) = (p ^ f.natDegree) ^ a := by
    rintro a b c ⟨hsum, U, V, hUV⟩
    rw [← natCard_range_mulVec_equiv U V ((p : GaloisRing p 2 f) • A)]
    have hsm : (U : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
        ((p : GaloisRing p 2 f) • A) * (V : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) =
        (p : GaloisRing p 2 f) • snfDiag p n a b := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hUV]
    rw [hsm]
    exact natCard_range_p_smul_snfDiag hf hsum
  have hr0_pow : (p ^ f.natDegree) ^ r₀ = (p ^ f.natDegree) ^ r₀' := by
    rw [← hcard_p _ _ _ h1, hcard_p _ _ _ h2]
  have hr0 : r₀ = r₀' := Nat.pow_right_injective hq hr0_pow
  have hfull_pow : (p ^ f.natDegree) ^ (2 * r₀ + r₁) = (p ^ f.natDegree) ^ (2 * r₀' + r₁') := by
    rw [← hcard_full _ _ _ h1, hcard_full _ _ _ h2]
  have h2r0r1 : 2 * r₀ + r₁ = 2 * r₀' + r₁' := Nat.pow_right_injective hq hfull_pow
  have hr1 : r₁ = r₁' := by omega
  have hr2 : r₂ = r₂' := by have := h1.1; have := h2.1; omega
  exact ⟨hr0, hr1, hr2⟩

/-- **Uniqueness of Smith normal form multiplicities over `ℤ/p^2ℤ`.** -/
theorem HasSNFMultiplicities.unique_zmod {p n r₀ r₁ r₂ r₀' r₁' r₂' : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))}
    (h1 : HasSNFMultiplicities p A r₀ r₁ r₂) (h2 : HasSNFMultiplicities p A r₀' r₁' r₂') :
    r₀ = r₀' ∧ r₁ = r₁' ∧ r₂ = r₂' :=
  (h1.map (zmodToGaloisRing p X)).unique_galoisRing Polynomial.monic_X
    (by simp) (h2.map (zmodToGaloisRing p X))

/-- **Lemma 2.1 (`lem:extend`, `main.tex:361-369`)**: Extending scalars from `R = ℤ/p^2ℤ` to
`Rhat = GR(p^2, d)` preserves the Smith normal form multiplicities `(r₀, r₁, r₂)`. -/
theorem snf_extend_scalars {p n r₀ r₁ r₂ : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))}
    (hA : HasSNFMultiplicities p A r₀ r₁ r₂) :
    HasSNFMultiplicities p (A.map (zmodToGaloisRing p f)) r₀ r₁ r₂ ∧
      ∀ r₀' r₁' r₂', HasSNFMultiplicities p (A.map (zmodToGaloisRing p f)) r₀' r₁' r₂' →
        r₀' = r₀ ∧ r₁' = r₁ ∧ r₂' = r₂ := by
  have hext := hA.map (zmodToGaloisRing p f)
  exact ⟨hext, fun r₀' r₁' r₂' h' => h'.unique_galoisRing hf hd hext⟩

end SmithNormalForm

end Papers.arxiv_2607_05800
