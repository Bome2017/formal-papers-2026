module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.Computability
public import Papers.arxiv_2607_02751.ModularAlgorithm
public import Papers.arxiv_2607_02751.QBarDecidability

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.IsGaloisGroup.Dedekind
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Unconditional Non-Degenerate Witnesses (`arXiv:2607.02751`)

This module constructs concrete, unconditional, non-degenerate joint-hypothesis witnesses under
standard Lean axioms for the paper's main definitions, structures, and theorems:

- Noncommutative quantum plane `ℚ(t)[x; σ]` (`m = 2` via `witness_hm2`, `ω = -1`, `σ(t) = -t`,
  `x * t = -t * x ≠ t * x`) with concrete skew polynomials `g_t = x - t` and
  `g_t2 = x^2 + t^2 = (x - t) * (x - t)` and central bound `π_t = χ + T`, plus the commutative
  base `m = 1` (`witness_hω1`) for the unconditional `EigenringOracle` witness.
- Joint witnesses for **Fact 3.1** (`fact_degrees`), **Corollary 3.2** (`cor_maxdeg`),
  **Proposition 4.2** (`prop_centralcorrect`), **Proposition 4.3** (`prop_normprefilter`),
  **Definition 5.1 / Proposition 5.2** (`IsGoodCentralSpec`, `prop_specialized` at `a = 2`),
  **Definition 6.1 / Proposition 6.2** (`IsGoodPrime`, `prop_splitmod` at the inert prime `q = (5)`
  in `ℚ(√2)`), **Algorithm 6.3** (`algOneSpecialization_sound`), **Definition 7.1**
  (`IsBCompatible` on two distinct Kummer specializations `a = 2, 3`), **Algorithm 8.1 /
  Theorem 8.2** (`thm_algFull_correct`), **Proposition 10.1** (`prop_algstatus`),
  **Proposition 10.2** (`EigenringOracle`, `prop_conditionaldec`), **Theorem 12.1**
  (`thm_qbarsplit`), and **Theorem 12.2** (`thm_qbardec`).
-/

public section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial NumberField

section NonDegenerateWitnesses

noncomputable section

/-! ### Base Noncommutative Quantum Plane (`K = ℚ`, `m = 2`, `ω = -1`) -/

/-- `0 < 2`. -/
theorem witness_hm2 : 0 < (2 : ℕ) := by decide

/-- `-1 ∈ ℚ` is a primitive square root of unity. -/
theorem witness_hω2 : IsPrimitiveRoot (-1 : ℚ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl => ?_⟩
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by omega⟩
  · exfalso
    have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow] at hl
    norm_num at hl

private theorem dilationAut_neg_one_X {K : Type*} [Field K] (hω : IsPrimitiveRoot (-1 : K) 2) :
    dilationAutOverBase hω witness_hm2 (RatFunc.X : RatFunc K) = -(RatFunc.X : RatFunc K) := by
  rw [dilationAutOverBase_apply, dilationAut_X, map_neg, map_one, neg_one_mul]

/-- `x * t ≠ t * x` in `QuantumPlaneRing ℚ witness_hω2 witness_hm2` (genuine noncommutativity). -/
theorem witness_noncommutative_quantum_plane :
    (OreExtension.X : QuantumPlaneRing ℚ witness_hω2 witness_hm2) *
        OreExtension.C (RatFunc.X : RatFunc ℚ) ≠
      OreExtension.C (RatFunc.X : RatFunc ℚ) *
        (OreExtension.X : QuantumPlaneRing ℚ witness_hω2 witness_hm2) := by
  intro heq
  have hmul : (OreExtension.X : QuantumPlaneRing ℚ witness_hω2 witness_hm2) *
      OreExtension.C (RatFunc.X : RatFunc ℚ) =
      OreExtension.C (-RatFunc.X : RatFunc ℚ) *
        (OreExtension.X : QuantumPlaneRing ℚ witness_hω2 witness_hm2) := by
    rw [X_mul_C_eq, dilationAut_neg_one_X witness_hω2]
  rw [hmul] at heq
  have hc1 := congrArg (fun p : QuantumPlaneRing ℚ witness_hω2 witness_hm2 => p.coeff 1) heq
  rw [OreExtension.coeff_C_mul, OreExtension.coeff_C_mul, OreExtension.coeff_X] at hc1
  simp only [↓reduceIte, mul_one] at hc1
  have h2X : (2 : RatFunc ℚ) * RatFunc.X = 0 := by
    have : (RatFunc.X : RatFunc ℚ) + RatFunc.X = 0 := by
      calc (RatFunc.X : RatFunc ℚ) + RatFunc.X = -RatFunc.X + RatFunc.X := by rw [hc1]
        _ = 0 := neg_add_cancel _
    linear_combination this
  have hX0 : (RatFunc.X : RatFunc ℚ) = 0 :=
    (mul_eq_zero.mp h2X).resolve_left (by norm_num)
  exact RatFunc.X_ne_zero hX0

/-- Concrete noncommutative skew polynomial `g_t = x - t ∈ ℚ(t)[x; σ]`. -/
def witnessGt : QuantumPlaneRing ℚ witness_hω2 witness_hm2 :=
  OreExtension.X - OreExtension.C (RatFunc.X : RatFunc ℚ)

/-- Concrete reducible noncommutative skew polynomial `g_t2 = x^2 + t^2 = (x - t)^2`. -/
def witnessGt2 : QuantumPlaneRing ℚ witness_hω2 witness_hm2 :=
  witnessGt * witnessGt

/-- Concrete central polynomial `π_t = χ + T ∈ ℚ(T)[χ]`. -/
def witnessPiT : QuantumPlaneCenter ℚ 2 :=
  Polynomial.X + Polynomial.C (centralBaseEquivRatFunc ℚ witness_hm2 RatFunc.X)

private theorem witnessGt_coeff (n : ℕ) :
    witnessGt.coeff n = if n = 1 then 1 else if n = 0 then -(RatFunc.X : RatFunc ℚ) else 0 := by
  unfold witnessGt
  rw [OreExtension.coeff_sub, OreExtension.coeff_X, OreExtension.coeff_C]
  split_ifs <;> simp_all

private theorem witnessGt_monic_degX : IsMonic witnessGt ∧ degX witnessGt = 1 := by
  have hle : degX witnessGt ≤ 1 := by
    rw [degX_le_iff]; intro n hn; rw [witnessGt_coeff]; split_ifs <;> first | rfl | omega
  have h1 : witnessGt.coeff 1 = 1 := by rw [witnessGt_coeff]; rfl
  have hge : 1 ≤ degX witnessGt := le_degX_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
  have hdeg : degX witnessGt = 1 := le_antisymm hle hge
  exact ⟨by rw [isMonic_iff, ← coeff_degX, hdeg, h1], hdeg⟩

theorem witnessPiT_monic : witnessPiT.Monic :=
  Polynomial.monic_X_add_C _

private theorem witnessPiT_natDegree : witnessPiT.natDegree = 1 :=
  Polynomial.natDegree_X_add_C _

theorem witnessPiT_irreducible : Irreducible witnessPiT :=
  Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree
    witnessPiT_monic.ne_zero, witnessPiT_natDegree]; rfl)

theorem witnessPiT_ne_X : witnessPiT ≠ Polynomial.X := by
  intro heq
  have h0 := congrArg
    (fun p : QuantumPlaneCenter ℚ 2 => ((p.coeff 0 : CentralBase ℚ 2) : RatFunc ℚ)) heq
  simp only [witnessPiT, Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    zero_add, ZeroMemClass.coe_zero] at h0
  rw [centralBaseEquivRatFunc_X ℚ witness_hm2] at h0
  exact pow_ne_zero 2 RatFunc.X_ne_zero h0

private theorem qpCentralEmbed_X_add_T {K : Type*} [Field K] (hω : IsPrimitiveRoot (-1 : K) 2) :
    qpCentralEmbed hω witness_hm2
        (Polynomial.X + Polynomial.C (centralBaseEquivRatFunc K witness_hm2 RatFunc.X)) =
      (OreExtension.X - OreExtension.C (RatFunc.X : RatFunc K)) *
        (OreExtension.X - OreExtension.C (RatFunc.X : RatFunc K)) := by
  have hXt : (OreExtension.X : QuantumPlaneRing K hω witness_hm2) *
      OreExtension.C (RatFunc.X : RatFunc K) =
      -(OreExtension.C (RatFunc.X : RatFunc K) *
        (OreExtension.X : QuantumPlaneRing K hω witness_hm2)) := by
    rw [X_mul_C_eq, dilationAut_neg_one_X hω, map_neg, neg_mul]
  have hmul : (OreExtension.X - OreExtension.C (RatFunc.X : RatFunc K)) *
      (OreExtension.X - OreExtension.C (RatFunc.X : RatFunc K)) =
      (OreExtension.X : QuantumPlaneRing K hω witness_hm2) ^ 2 +
        OreExtension.C ((RatFunc.X : RatFunc K) ^ 2) := by
    calc (OreExtension.X - OreExtension.C RatFunc.X) *
          (OreExtension.X - OreExtension.C RatFunc.X)
        = OreExtension.X * OreExtension.X - OreExtension.X * OreExtension.C RatFunc.X -
            OreExtension.C RatFunc.X * OreExtension.X +
            OreExtension.C RatFunc.X * OreExtension.C RatFunc.X := by noncomm_ring
      _ = OreExtension.X ^ 2 + OreExtension.C ((RatFunc.X : RatFunc K) ^ 2) := by
            rw [hXt, ← sq, ← OreExtension.C_mul, ← sq]; abel
  rw [hmul, map_add, qpCentralEmbed_X, qpCentralEmbed_C]
  congr 1
  exact congrArg OreExtension.C (centralBaseEquivRatFunc_X K witness_hm2)

private theorem qpCentralEmbed_witnessPiT :
    qpCentralEmbed witness_hω2 witness_hm2 witnessPiT = witnessGt * witnessGt :=
  qpCentralEmbed_X_add_T witness_hω2

private theorem monicBound_witnessGt :
    monicBound (isCyclicFixed_dilationAut witness_hω2 witness_hm2) witnessGt = witnessPiT := by
  let h := isCyclicFixed_dilationAut witness_hω2 witness_hm2
  have hdvd : monicBound h witnessGt ∣ witnessPiT :=
    monicBound_dvd_of_central_isRightDvd h witnessGt_monic_degX.1.ne_zero
      (isRightDvd_iff.mpr ⟨witnessGt, qpCentralEmbed_witnessPiT⟩)
  have hnu : ¬ IsUnit (monicBound h witnessGt) := by
    intro hu
    have h1 := Polynomial.eq_of_monic_of_associated
      (monicBound_monic h witnessGt_monic_degX.1.ne_zero)
      Polynomial.monic_one (associated_one_iff_isUnit.mpr hu)
    have h0 := (monicBound_eq_one_iff h witnessGt_monic_degX.1.ne_zero).mp h1
    have hdeg1 := witnessGt_monic_degX.2
    omega
  rcases hdvd with ⟨q, hq⟩
  rcases witnessPiT_irreducible.isUnit_or_isUnit hq with hbu | hqu
  · exact absurd hbu hnu
  · exact Polynomial.eq_of_monic_of_associated
      (monicBound_monic h witnessGt_monic_degX.1.ne_zero) witnessPiT_monic
      ⟨hqu.unit, by rw [hq]; rfl⟩

private theorem witnessGt2_monic_degX : IsMonic witnessGt2 ∧ degX witnessGt2 = 2 := by
  have hM : IsMonic witnessGt2 := witnessGt_monic_degX.1.mul witnessGt_monic_degX.1
  have hdeg : degX witnessGt2 = 2 := by
    unfold witnessGt2
    rw [degX_mul witnessGt_monic_degX.1.ne_zero witnessGt_monic_degX.1.ne_zero,
      witnessGt_monic_degX.2]
  exact ⟨hM, hdeg⟩

private theorem monicBound_witnessGt2 :
    monicBound (isCyclicFixed_dilationAut witness_hω2 witness_hm2) witnessGt2 = witnessPiT := by
  let h := isCyclicFixed_dilationAut witness_hω2 witness_hm2
  have hdvd : monicBound h witnessGt2 ∣ witnessPiT :=
    monicBound_dvd_of_central_isRightDvd h witnessGt2_monic_degX.1.ne_zero
      (isRightDvd_iff.mpr ⟨1, by rw [one_mul]; exact qpCentralEmbed_witnessPiT⟩)
  have hnu : ¬ IsUnit (monicBound h witnessGt2) := by
    intro hu
    have h1 := Polynomial.eq_of_monic_of_associated
      (monicBound_monic h witnessGt2_monic_degX.1.ne_zero)
      Polynomial.monic_one (associated_one_iff_isUnit.mpr hu)
    have h0 := (monicBound_eq_one_iff h witnessGt2_monic_degX.1.ne_zero).mp h1
    have h2 := witnessGt2_monic_degX.2
    omega
  rcases hdvd with ⟨q, hq⟩
  rcases witnessPiT_irreducible.isUnit_or_isUnit hq with hbu | hqu
  · exact absurd hbu hnu
  · exact Polynomial.eq_of_monic_of_associated
      (monicBound_monic h witnessGt2_monic_degX.1.ne_zero) witnessPiT_monic
      ⟨hqu.unit, by rw [hq]; rfl⟩

/-! ### Witnesses for Sections 3–4 (`fact_degrees`, `cor_maxdeg`, `prop_centralcorrect`,
`prop_normprefilter`) -/

/-- Joint non-degenerate witness for **Fact 3.1** (`fact_degrees`) on the reducible degree-2
noncommutative skew polynomial `x^2 + t^2 = (x - t)^2` with irreducible monic bound `χ + T`. -/
theorem witness_fact_degrees :
    have h := isCyclicFixed_dilationAut witness_hω2 witness_hm2
    have hX : ¬ Polynomial.X ∣ witnessPiT :=
      (not_X_dvd_iff_ne_X_of_monic_irreducible witnessPiT_monic witnessPiT_irreducible).mpr
        witnessPiT_ne_X
    cyclicIndex h witnessPiT_irreducible hX = 1 ∧
    ∀ a p b : QuantumPlaneRing ℚ witness_hω2 witness_hm2,
      witnessGt2 = a * p * b → Irreducible p → degX p = 1 := by
  have hfact := fact_degrees witness_hω2 witness_hm2 witnessGt2_monic_degX.1.ne_zero
    monicBound_witnessGt2 witnessPiT_irreducible witnessPiT_ne_X
  have hgt_irr : Irreducible witnessGt :=
    cor_maxdeg witness_hω2 witness_hm2 witnessGt_monic_degX.1 monicBound_witnessGt
      witnessPiT_irreducible witnessPiT_ne_X (by
        rw [degX_qpCentralEmbed,
          witnessPiT_natDegree, witnessGt_monic_degX.2])
  have hdeg1 := hfact.2.2.2.2.1 1 witnessGt witnessGt (by simp [witnessGt2]) hgt_irr
  rw [witnessGt_monic_degX.2, witnessPiT_natDegree, one_mul] at hdeg1
  exact ⟨hdeg1.symm, fun a p b heq hirr => by
    have hd := hfact.2.2.2.2.1 a p b heq hirr
    rw [witnessPiT_natDegree, one_mul, ← hdeg1] at hd
    exact hd⟩

/-- Joint non-degenerate witness for **Corollary 3.2** (`cor_maxdeg`) on `g = x - t`,
`π = χ + T`. -/
theorem witness_cor_maxdeg : Irreducible witnessGt :=
  cor_maxdeg witness_hω2 witness_hm2 witnessGt_monic_degX.1 monicBound_witnessGt
    witnessPiT_irreducible witnessPiT_ne_X (by
      rw [degX_qpCentralEmbed,
        witnessPiT_natDegree, witnessGt_monic_degX.2])

/-- Joint non-degenerate witness for **Proposition 4.2** (`prop_centralcorrect`) on
`f = x^2 + t^2`. -/
theorem witness_prop_centralcorrect :
    (algCentral witness_hω2 witness_hm2 witnessGt2).prod = witnessGt2 ∧
    ∀ g ∈ algCentral witness_hω2 witness_hm2 witnessGt2,
      g = (OreExtension.X : QuantumPlaneRing ℚ witness_hω2 witness_hm2) ∨
        (IsMonic g ∧
          Irreducible (monicBound (isCyclicFixed_dilationAut witness_hω2 witness_hm2) g) ∧
          monicBound (isCyclicFixed_dilationAut witness_hω2 witness_hm2) g ≠ Polynomial.X) :=
  prop_centralcorrect witness_hω2 witness_hm2 witnessGt2_monic_degX.1

/-- Joint non-degenerate witness for **Proposition 4.3** (`prop_normprefilter`) on `g = x - t`:
the monic associate of `Norm(x - t)` is `χ + T`, which is irreducible in `ℚ(T)[χ]`. -/
theorem witness_prop_normprefilter :
    commMonicAssociate (qpReducedNorm witness_hω2 witness_hm2 witnessGt) = witnessPiT ∧
    Irreducible witnessGt := by
  let h := isCyclicFixed_dilationAut witness_hω2 witness_hm2
  have hdvd :
      witnessPiT ∣ commMonicAssociate (qpReducedNorm witness_hω2 witness_hm2 witnessGt) := by
    rw [← monicBound_witnessGt]
    exact monicBound_dvd_commMonicAssociate_qpReducedNorm witness_hω2 witness_hm2
      witnessGt_monic_degX.1.ne_zero
  have hnr0 : qpReducedNorm witness_hω2 witness_hm2 witnessGt ≠ 0 :=
    reducedNorm_ne_zero h witnessGt_monic_degX.1.ne_zero
  have hmon : (commMonicAssociate (qpReducedNorm witness_hω2 witness_hm2 witnessGt)).Monic :=
    commMonicAssociate_monic hnr0
  have hdeg_nr : (qpReducedNorm witness_hω2 witness_hm2 witnessGt).natDegree = 1 := by
    have hdn := natDegree_reducedNorm h witnessGt_monic_degX.1.ne_zero
    rw [witnessGt_monic_degX.2] at hdn
    exact hdn
  have hdeg_ma :
      (commMonicAssociate (qpReducedNorm witness_hω2 witness_hm2 witnessGt)).natDegree = 1 := by
    rcases associated_commMonicAssociate hnr0 with ⟨u, hu⟩
    have hu0 : (u : QuantumPlaneCenter ℚ 2) ≠ 0 := Units.ne_zero u
    have hu_deg : (u : QuantumPlaneCenter ℚ 2).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [← hu, Polynomial.natDegree_mul hnr0 hu0, hdeg_nr, hu_deg, add_zero]
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun hz => hmon.ne_zero (by rw [hq, hz, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul witnessPiT_monic.ne_zero hq0
    rw [← hq, hdeg_ma, witnessPiT_natDegree] at hmul
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, witnessPiT_monic.leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have : q.coeff 0 = 1 := by rwa [Polynomial.leadingCoeff, hq_deg] at hq_lc
    rw [this, map_one]
  have heq : commMonicAssociate (qpReducedNorm witness_hω2 witness_hm2 witnessGt) = witnessPiT := by
    rw [hq, hq1, mul_one]
  exact ⟨heq, prop_normprefilter witness_hω2 witness_hm2 witnessGt_monic_degX.1
    (heq ▸ witnessPiT_irreducible)⟩

/-! ### Irreducibility of `y^2 - p` over `ℚ` for Prime `p` -/

private theorem rat_sq_ne_prime {p : ℕ} (hp : p.Prime) (r : ℚ) : r ^ 2 ≠ (p : ℚ) := by
  intro heq
  have hnum_div : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq : (r.num : ℚ) ^ 2 = (p : ℚ) * (r.den : ℚ) ^ 2 := by
    rw [← hnum_div, div_pow] at heq
    exact (div_eq_iff (pow_ne_zero 2 hden0)).mp heq
  have hz : r.num ^ 2 = (p : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : r.num.natAbs ^ 2 = p * r.den ^ 2 := by
    have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((p * r.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, hz]
    exact_mod_cast h1
  have hfac := congrArg (fun n : ℕ => n.factorization p) hn
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 r.den_nz), Finsupp.add_apply,
    hp.factorization_self, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  omega

private theorem irreducible_kummerPoly_two_prime {p : ℕ} (hp : p.Prime) :
    Irreducible (kummerPoly ℚ 2 (p : ℚ)) := by
  have hdeg : (kummerPoly ℚ 2 (p : ℚ)).natDegree = 2 :=
    kummerPoly_natDegree ℚ witness_hm2 (p : ℚ)
  have hne0 : kummerPoly ℚ 2 (p : ℚ) ≠ 0 :=
    (kummerPoly_monic ℚ witness_hm2 (p : ℚ)).ne_zero
  rw [irreducible_iff]
  refine ⟨fun hu => by
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg => ?_⟩
  have hf0 : f ≠ 0 := fun hz => hne0 (by rw [hfg, hz, zero_mul])
  have hg0 : g ≠ 0 := fun hz => hne0 (by rw [hfg, hz, mul_zero])
  have hsum : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
  by_cases hf : f.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hf0, hf]; rfl))
  · by_cases hg : g.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, hg]; rfl))
    · exfalso
      have hf1 : f.natDegree = 1 := by omega
      have hlin : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf1)
      have hc1 : f.coeff 1 ≠ 0 := by
        rw [← hf1]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
      let r : ℚ := -(f.coeff 0) / f.coeff 1
      have hfr : f.eval r = 0 := by
        rw [hlin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_C]
        dsimp [r]
        field_simp [hc1]
        ring
      have hkr : (kummerPoly ℚ 2 (p : ℚ)).eval r = 0 := by
        rw [hfg, Polynomial.eval_mul, hfr, zero_mul]
      rw [eval_kummerPoly] at hkr
      exact rat_sq_ne_prime hp r (sub_eq_zero.mp hkr)

/-! ### Witnesses for Sections 5–6 (`IsGoodCentralSpec`, `prop_specialized`, `IsGoodPrime`,
`prop_splitmod`) -/

/-- Algebraic integer `a = 2 ∈ 𝓞 ℚ`. -/
def witnessA2 : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm 2

private theorem witnessA2_coe : (witnessA2 : ℚ) = 2 := by
  change (Rat.ringOfIntegersEquiv.symm 2 : ℚ) = 2
  rw [Rat.ringOfIntegersEquiv_symm_apply_coe]
  norm_num

private theorem evalRatFuncAt_zero' (a : ℚ) : evalRatFuncAt ℚ a 0 = 0 := by
  rw [evalRatFuncAt_eq_div]; simp

private theorem evalRatFuncAt_one' (a : ℚ) : evalRatFuncAt ℚ a 1 = 1 := by
  rw [evalRatFuncAt_eq_div]; simp

private theorem evalRatFuncAt_neg_one' (a : ℚ) : evalRatFuncAt ℚ a (-1) = -1 := by
  rw [evalRatFuncAt_eq_div, show (-1 : RatFunc ℚ) = RatFunc.C (-1) by simp,
    RatFunc.num_C, RatFunc.denom_C]
  simp

private theorem evalRatFuncAt_X' (a : ℚ) : evalRatFuncAt ℚ a RatFunc.X = a := by
  rw [evalRatFuncAt_eq_div]; simp

private theorem basisCoord_neg_X :
    ∀ j : Fin 2, basisCoord ℚ witness_hm2 (-(RatFunc.X : RatFunc ℚ)) j =
      if (j : ℕ) = 1 then -1 else 0 := by
  intro j
  refine basisCoord_unique ℚ witness_hm2
    (r := fun k : Fin 2 => if (k : ℕ) = 1 then -1 else 0) ?_ j
  rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin 2)]
  · simp
  · intro k _ hk
    have hk1 : (k : ℕ) ≠ 1 := fun h1 => hk (Fin.ext h1)
    simp [hk1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem hasReg1_zero : HasRegularDenom ℚ (1 : ℚ[X]) 0 := by
  rw [hasRegularDenom_iff]; exact ⟨0, by simp⟩

private theorem hasReg1_one : HasRegularDenom ℚ (1 : ℚ[X]) 1 := by
  rw [hasRegularDenom_iff]; exact ⟨0, by simp⟩

private theorem hasReg1_neg_one : HasRegularDenom ℚ (1 : ℚ[X]) (-1) := by
  rw [hasRegularDenom_iff, show (-1 : RatFunc ℚ) = RatFunc.C (-1) by simp, RatFunc.denom_C]
  exact ⟨0, by simp⟩

private theorem hasReg1_X : HasRegularDenom ℚ (1 : ℚ[X]) RatFunc.X := by
  rw [hasRegularDenom_iff]; exact ⟨0, by simp⟩

private theorem witnessGt_hasCoeffsIn_one : HasCoeffsIn (1 : ℚ[X]) witnessGt := by
  rw [hasCoeffsIn_iff]
  intro i
  rw [mem_localizedBase_iff]
  intro j
  rw [witnessGt_coeff]
  split_ifs with h1 h0
  · rw [basisCoord_one]
    split_ifs
    · exact hasReg1_one
    · exact hasReg1_zero
  · rw [basisCoord_neg_X]
    split_ifs
    · exact hasReg1_neg_one
    · exact hasReg1_zero
  · rw [basisCoord_zero]
    exact hasReg1_zero

private theorem specCentralPoly_witnessPiT (a : ℚ) :
    specCentralPoly ℚ witness_hm2 a witnessPiT = Polynomial.X + Polynomial.C a := by
  ext n
  rw [coeff_specCentralPoly, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  unfold witnessPiT
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceIte, Nat.one_ne_zero, add_zero, map_one, evalRatFuncAt_one']
  · by_cases h0 : n = 0
    · subst h0
      simp only [Nat.one_ne_zero, ↓reduceIte, zero_add, AlgEquiv.symm_apply_apply, evalRatFuncAt_X']
    · have h1' : (1 : ℕ) ≠ n := fun h => h1 h.symm
      simp only [h1', h0, ↓reduceIte, add_zero, map_zero, evalRatFuncAt_zero']

/-- Joint non-degenerate witness for **Definition 5.1** (`IsGoodCentralSpec`) on `(x - t, x - t,
χ + T)` at `a = 2 ∈ 𝓞 ℚ`. -/
theorem witness_isGoodCentralSpec :
    IsGoodCentralSpec witness_hω2 witness_hm2 witnessGt witnessGt witnessPiT witnessA2 := by
  have hpi : specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT =
      Polynomial.X + Polynomial.C 2 := by
    rw [witnessA2_coe, specCentralPoly_witnessPiT]
  refine ⟨⟨1, by simp, witnessGt_hasCoeffsIn_one, witnessGt_hasCoeffsIn_one, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasCentralCoeffsIn_iff]
    intro i
    unfold witnessPiT
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · omega
    · simp only [add_zero, map_one]; exact hasReg1_one
    · simp only [zero_add, AlgEquiv.symm_apply_apply]; exact hasReg1_X
    · simp only [add_zero, map_zero]; exact hasReg1_zero
  · rw [hpi, Polynomial.natDegree_X_add_C, witnessPiT_natDegree]
  · rw [hpi]
    exact (Polynomial.discr_ne_zero_iff (Polynomial.monic_X_add_C (2 : ℚ)).ne_zero).mpr
      (Polynomial.separable_X_add_C 2)
  · rw [hpi]
    exact Polynomial.irreducible_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_add_C (2 : ℚ)).ne_zero,
        Polynomial.natDegree_X_add_C]; rfl)
  · rw [hpi]
    intro heq
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) heq
    simp at h0
  · rw [witnessA2_coe]
    exact irreducible_kummerPoly_two_prime Nat.prime_two

/-- Joint non-degenerate witness for **Proposition 5.2** (`prop_specialized`) at `a = 2 ∈ 𝓞 ℚ`. -/
theorem witness_prop_specialized :
    have : Fact (Irreducible (kummerPoly ℚ 2 (witnessA2 : ℚ))) :=
      ⟨witness_isGoodCentralSpec.s4_kummer⟩
    have ha : IsCyclicFixed ℚ (sigmaA witness_hω2 witness_hm2 (witnessA2 : ℚ)) 2 :=
      isCyclicFixed_sigmaA witness_hω2 witness_hm2 witness_isGoodCentralSpec.s4_kummer
    monicBound ha (specSkewPoly witness_hω2 witness_hm2 (a := (witnessA2 : ℚ)) witnessGt) =
      specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT :=
  (prop_specialized witness_hω2 witness_hm2 witnessGt_monic_degX.1
    (by rw [witnessGt_monic_degX.2]; decide) witnessPiT_monic
    qpCentralEmbed_witnessPiT witness_isGoodCentralSpec).1

/-- Prime ideal `q₅ = (5) ⊂ 𝓞 ℚ`. -/
def witnessQ5 : Ideal (𝓞 ℚ) :=
  Ideal.span {Rat.ringOfIntegersEquiv.symm 5}

/-- Ring isomorphism `𝓞 ℚ ⧸ (5) ≃+* ZMod 5`. -/
private def witnessQ5EquivZMod : (𝓞 ℚ ⧸ witnessQ5) ≃+* ZMod 5 := by
  have hmap : witnessQ5.map Rat.ringOfIntegersEquiv.toRingHom = Ideal.span {(5 : ℤ)} := by
    rw [witnessQ5, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  exact (Ideal.quotientEquiv witnessQ5 (Ideal.span {(5 : ℤ)}) Rat.ringOfIntegersEquiv
    hmap.symm).trans (Int.quotientSpanNatEquivZMod 5)

private theorem witnessQ5EquivZMod_mk (z : ℤ) :
    witnessQ5EquivZMod (Ideal.Quotient.mk witnessQ5 (Rat.ringOfIntegersEquiv.symm z)) =
      (z : ZMod 5) := by
  change Int.quotientSpanNatEquivZMod 5
    (Ideal.Quotient.mk (Ideal.span {(5 : ℤ)})
      (Rat.ringOfIntegersEquiv (Rat.ringOfIntegersEquiv.symm z))) = _
  rw [RingEquiv.apply_symm_apply]
  change (Int.castRingHom (ZMod 5)) z = (z : ZMod 5)
  simp

theorem witnessQ5_isMaximal : witnessQ5.IsMaximal := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine (Ideal.Quotient.maximal_ideal_iff_isField_quotient witnessQ5).mpr ?_
  refine ⟨⟨0, 1, fun h => (zero_ne_one (α := ZMod 5))
      (by simpa using congrArg witnessQ5EquivZMod h)⟩,
    mul_comm, fun {x} hx => ?_⟩
  have hx' : witnessQ5EquivZMod x ≠ 0 :=
    fun hz => hx (witnessQ5EquivZMod.injective (by simpa using hz))
  refine ⟨witnessQ5EquivZMod.symm (witnessQ5EquivZMod x)⁻¹, witnessQ5EquivZMod.injective ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply, mul_inv_cancel₀ hx', map_one]

theorem witnessQ5_isPrime : witnessQ5.IsPrime := witnessQ5_isMaximal.isPrime

theorem witnessQ5_ne_bot : witnessQ5 ≠ ⊥ := by
  intro hbot
  have hmem : Rat.ringOfIntegersEquiv.symm 5 ∈ witnessQ5 := Ideal.subset_span rfl
  rw [hbot, Ideal.mem_bot] at hmem
  have h5 := congrArg Rat.ringOfIntegersEquiv hmem
  simp at h5

private theorem ringChar_witnessQ5 : ringChar (𝓞 ℚ ⧸ witnessQ5) = 5 := by
  have hcp : CharP (𝓞 ℚ ⧸ witnessQ5) 5 := ⟨fun n => by
    rw [← witnessQ5EquivZMod.injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (ZMod 5) 5]⟩
  exact ringChar.eq (𝓞 ℚ ⧸ witnessQ5) 5

private theorem theta_isIntegral_witnessA2 :
    IsIntegral ℤ (theta ℚ 2 (witnessA2 : ℚ)) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 (by decide), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, theta_pow, witnessA2_coe]
  change (algebraMap ℚ (KummerField ℚ 2 2)) 2 - (algebraMap ℤ (KummerField ℚ 2 2)) 2 = 0
  rw [map_ofNat, map_ofNat, sub_self]

/-- Joint non-degenerate witness for **Definition 6.1** (`IsGoodPrime`): `q = (5) ⊂ 𝓞 ℚ` is a
good inert prime for `(x - t, x - t, χ + T)` at `a = 2` (since `2` is a non-square mod `5`). -/
theorem witness_isGoodPrime :
    let _ : witnessQ5.IsPrime := witnessQ5_isPrime
    IsGoodPrime witness_hω2 witness_hm2 witnessGt witnessGt witnessPiT witnessA2
      witness_isGoodCentralSpec witnessQ5 := by
  let _ : witnessQ5.IsMaximal := witnessQ5_isMaximal
  let _ : witnessQ5.IsPrime := witnessQ5_isPrime
  let _ : Fact (Irreducible (kummerPoly ℚ 2 (witnessA2 : ℚ))) :=
    ⟨witness_isGoodCentralSpec.s4_kummer⟩
  let _ : NumberField (KummerField ℚ 2 (witnessA2 : ℚ)) :=
    numberField_kummerField witness_isGoodCentralSpec.s4_kummer
  let L₂ := KummerField ℚ 2 (witnessA2 : ℚ)
  have ha_irr := witness_isGoodCentralSpec.s4_kummer
  have hcycA : IsCyclicFixed ℚ (sigmaA witness_hω2 witness_hm2 (witnessA2 : ℚ)) 2 :=
    isCyclicFixed_sigmaA witness_hω2 witness_hm2 ha_irr
  have hfinKL : FiniteDimensional ℚ L₂ := (AdjoinRoot.powerBasis ha_irr.ne_zero).finite
  have hgal : IsGalois ℚ L₂ := by
    apply IsGalois.of_fixedField_eq_bot
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hfix := hx (sigmaA witness_hω2 witness_hm2 (witnessA2 : ℚ)) trivial
    rw [IntermediateField.mem_bot]
    exact (hcycA.fixed_eq x).mp hfix
  obtain ⟨_, hfinO, hflatO, hgalO⟩ :=
    TauCeti.IsIntegralClosure.isDomain_and_finite_and_flat_and_isGaloisGroup
      (A := 𝓞 ℚ) (K := ℚ) (M := L₂) (B := 𝓞 L₂)
  have hfin_kq : Finite (𝓞 ℚ ⧸ witnessQ5) :=
    Ideal.finiteQuotientOfFreeOfNeBot witnessQ5 witnessQ5_ne_bot
  have hfin_res : Finite witnessQ5.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField witnessQ5).2
  have hperf_res : PerfectField witnessQ5.ResidueField := inferInstance
  have hsep_res : Algebra.HasSeparableResidueFieldsAt (𝓞 ℚ) (𝓞 L₂) witnessQ5 := inferInstance
  have hcardG : Nat.card (L₂ ≃ₐ[ℚ] L₂) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hcycA.finrank_eq]
  have hprod := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (G := L₂ ≃ₐ[ℚ] L₂) witnessQ5 (𝓞 L₂)
  rw [hcardG] at hprod
  have hne_card : (witnessQ5.primesOver (𝓞 L₂)).ncard ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hprod; omega
  have hnonempty : (witnessQ5.primesOver (𝓞 L₂)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero hne_card
  obtain ⟨P, hP_prime, hP_over⟩ := hnonempty
  have hP_ne_bot : P ≠ ⊥ := liesOver_ne_bot witnessQ5_ne_bot
  have hP_max : P.IsMaximal := Ideal.IsPrime.isMaximal hP_prime hP_ne_bot
  have hf_ne_one : Ideal.inertiaDegIn witnessQ5 (𝓞 L₂) ≠ 1 := by
    intro hf1
    have hdim1 : Module.finrank (𝓞 ℚ ⧸ witnessQ5) (𝓞 L₂ ⧸ P) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := witnessQ5) (q := P),
        ← Ideal.inertiaDegIn_eq_inertiaDeg witnessQ5 P (L₂ ≃ₐ[ℚ] L₂), hf1]
    let _ : Field (𝓞 ℚ ⧸ witnessQ5) := Ideal.Quotient.field witnessQ5
    let _ : Field (𝓞 L₂ ⧸ P) := Ideal.Quotient.field P
    have hsurj : Function.Surjective (algebraMap (𝓞 ℚ ⧸ witnessQ5) (𝓞 L₂ ⧸ P)) := by
      have hfin_ext : FiniteDimensional (𝓞 ℚ ⧸ witnessQ5) (𝓞 L₂ ⧸ P) :=
        Module.finite_of_finrank_pos (by omega)
      have hspan : Submodule.span (𝓞 ℚ ⧸ witnessQ5) {(1 : 𝓞 L₂ ⧸ P)} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hdim1, finrank_span_singleton one_ne_zero]
      intro y
      have hy : y ∈ Submodule.span (𝓞 ℚ ⧸ witnessQ5) {(1 : 𝓞 L₂ ⧸ P)} := by rw [hspan]; trivial
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
      exact ⟨c, by rwa [Algebra.smul_def, mul_one] at hc⟩
    let θO : 𝓞 L₂ := ⟨theta ℚ 2 (witnessA2 : ℚ), theta_isIntegral_witnessA2⟩
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk P θO)
    rcases Ideal.Quotient.mk_surjective c with ⟨n, rfl⟩
    have hθsq : θO ^ 2 = algebraMap (𝓞 ℚ) (𝓞 L₂) witnessA2 := by
      apply Subtype.ext
      change theta ℚ 2 (witnessA2 : ℚ) ^ 2 = algebraMap ℚ L₂ (witnessA2 : ℚ)
      exact theta_pow ℚ 2 (witnessA2 : ℚ)
    have hsq : algebraMap (𝓞 ℚ ⧸ witnessQ5) (𝓞 L₂ ⧸ P) (Ideal.Quotient.mk witnessQ5 n ^ 2) =
        algebraMap (𝓞 ℚ ⧸ witnessQ5) (𝓞 L₂ ⧸ P) (Ideal.Quotient.mk witnessQ5 witnessA2) := by
      rw [map_pow, hc, ← map_pow, hθsq]
      rfl
    have hq_eq : Ideal.Quotient.mk witnessQ5 n ^ 2 = Ideal.Quotient.mk witnessQ5 witnessA2 :=
      (algebraMap (𝓞 ℚ ⧸ witnessQ5) (𝓞 L₂ ⧸ P)).injective hsq
    have hz_eq := congrArg witnessQ5EquivZMod hq_eq
    rw [map_pow, witnessA2, witnessQ5EquivZMod_mk] at hz_eq
    have hno_sq : ∀ x : ZMod 5, x ^ 2 ≠ (2 : ZMod 5) := by decide
    exact hno_sq (witnessQ5EquivZMod (Ideal.Quotient.mk witnessQ5 n)) (by simpa using hz_eq)
  have hf_ne0 : Ideal.inertiaDegIn witnessQ5 (𝓞 L₂) ≠ 0 := by
    intro hz; rw [hz, mul_zero, mul_zero] at hprod; omega
  have he_ne0 : Ideal.ramificationIdxIn witnessQ5 (𝓞 L₂) ≠ 0 := by
    intro hz; rw [hz, zero_mul, mul_zero] at hprod; omega
  have hcard_ge : 1 ≤ (witnessQ5.primesOver (𝓞 L₂)).ncard := Nat.pos_of_ne_zero hne_card
  have he_ge : 1 ≤ Ideal.ramificationIdxIn witnessQ5 (𝓞 L₂) := Nat.pos_of_ne_zero he_ne0
  have hf_ge : 2 ≤ Ideal.inertiaDegIn witnessQ5 (𝓞 L₂) := by omega
  have hmul_ge : 2 ≤ Ideal.ramificationIdxIn witnessQ5 (𝓞 L₂) *
      Ideal.inertiaDegIn witnessQ5 (𝓞 L₂) := by nlinarith
  have hf2 : Ideal.inertiaDegIn witnessQ5 (𝓞 L₂) = 2 := by nlinarith
  have he1 : Ideal.ramificationIdxIn witnessQ5 (𝓞 L₂) = 1 := by nlinarith
  have hcard1 : (witnessQ5.primesOver (𝓞 L₂)).ncard = 1 := by nlinarith
  have hgt_reg : ∀ (p : Ideal (𝓞 L₂)) [p.IsPrime] [p.LiesOver witnessQ5] (i : ℕ),
      (specSkewPoly witness_hω2 witness_hm2 (a := (witnessA2 : ℚ)) witnessGt).coeff i ∈
        IntegralAtPrime p := by
    intro p _ _ i
    rw [coeff_specSkewPoly, witnessGt_coeff]
    split_ifs with h1 h0
    · rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 2)]
      · simp only [basisCoord_one, ↓reduceIte, evalRatFuncAt_one', map_one, pow_zero, mul_one]
        exact Subring.one_mem _
      · intro j _ hj
        have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [basisCoord_one, hj0, evalRatFuncAt_zero']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin 2)]
      · simp only [basisCoord_neg_X, ↓reduceIte, evalRatFuncAt_neg_one', map_neg,
          map_one, pow_one, neg_mul, one_mul]
        rw [mem_integralAtPrime_iff]
        let θO : 𝓞 L₂ := ⟨theta ℚ 2 (witnessA2 : ℚ), theta_isIntegral_witnessA2⟩
        refine ⟨-θO, 1, Ideal.IsPrime.one_notMem inferInstance, ?_⟩
        change (1 : L₂) * -theta ℚ 2 (witnessA2 : ℚ) = -theta ℚ 2 (witnessA2 : ℚ)
        rw [one_mul]
      · intro j _ hj
        have hj1 : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
        simp [basisCoord_neg_X, hj1, evalRatFuncAt_zero']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun j _ => by simp [basisCoord_zero, evalRatFuncAt_zero']]
      exact Subring.zero_mem _
  have hpi_a : specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT =
      Polynomial.X + Polynomial.C 2 := by
    rw [witnessA2_coe, specCentralPoly_witnessPiT]
  have hpi_reg : ∀ i : ℕ,
      (specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT).coeff i ∈
        IntegralAtPrime witnessQ5 := by
    intro i
    rw [hpi_a, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · omega
    · rw [add_zero]; exact Subring.one_mem _
    · rw [zero_add, mem_integralAtPrime_iff]
      exact ⟨witnessA2, 1, Ideal.IsPrime.one_notMem inferInstance, by simp [witnessA2_coe]⟩
    · rw [add_zero]; exact Subring.zero_mem _
  have hred_pi :
      redCentralPoly witnessQ5 (specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT) =
      Polynomial.X + Polynomial.C (Ideal.Quotient.mk witnessQ5 witnessA2) := by
    let _ : Field (𝓞 ℚ ⧸ witnessQ5) := Ideal.Quotient.field witnessQ5
    ext n
    rw [coeff_redCentralPoly witnessQ5 _ n (hpi_reg n), Polynomial.coeff_add,
      Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases h1 : n = 1
    · subst h1
      have hc : (specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT).coeff 1 = 1 := by
        rw [hpi_a]; simp
      have hsub : (⟨_, hpi_reg 1⟩ : IntegralAtPrime witnessQ5) = 1 := Subtype.ext hc
      rw [hsub, map_one]; simp
    · by_cases h0 : n = 0
      · subst h0
        have hc : (specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT).coeff 0 = 2 := by
          rw [hpi_a]; simp
        have hred0 := redAtPrime_eq witnessQ5
          ⟨(specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT).coeff 0, hpi_reg 0⟩
          (n := witnessA2) (d := 1) (Ideal.IsPrime.one_notMem inferInstance)
          (by change (1 : ℚ) * (specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT).coeff 0 =
              (witnessA2 : ℚ)
              rw [one_mul, hc, witnessA2_coe])
        rw [hred0, map_one, inv_one, mul_one]; simp
      · have hc : (specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT).coeff n = 0 := by
          rw [hpi_a, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
          have h1' : (1 : ℕ) ≠ n := fun h => h1 h.symm
          simp [h1', h0]
        have hsub : (⟨_, hpi_reg n⟩ : IntegralAtPrime witnessQ5) = 0 := Subtype.ext hc
        have h1' : (1 : ℕ) ≠ n := fun h => h1 h.symm
        rw [hsub, map_zero]; simp [h1', h0]
  refine ⟨witnessQ5_ne_bot, by rw [ringChar_witnessQ5]; decide, he1, hcard1, hf2,
    hgt_reg, hgt_reg, hpi_reg, ?_, ?_, ?_, ?_⟩
  · dsimp only
    let _ : Field (𝓞 ℚ ⧸ witnessQ5) := Ideal.Quotient.field witnessQ5
    rw [hred_pi]
    exact (Polynomial.discr_ne_zero_iff
      (Polynomial.monic_X_add_C (Ideal.Quotient.mk witnessQ5 witnessA2)).ne_zero).mpr
      (Polynomial.separable_X_add_C _)
  · dsimp only
    rw [hred_pi, hpi_a, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
  · dsimp only
    let _ : Field (𝓞 ℚ ⧸ witnessQ5) := Ideal.Quotient.field witnessQ5
    rw [hred_pi]
    exact Polynomial.irreducible_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree
        (Polynomial.monic_X_add_C (Ideal.Quotient.mk witnessQ5 witnessA2)).ne_zero,
        Polynomial.natDegree_X_add_C]; rfl)
  · dsimp only
    rw [hred_pi]
    intro heq
    have h0 := congrArg (fun p : (𝓞 ℚ ⧸ witnessQ5)[X] => p.coeff 0) heq
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_add] at h0
    have hz := congrArg witnessQ5EquivZMod h0
    rw [witnessA2, witnessQ5EquivZMod_mk, map_zero] at hz
    exact (by decide : (2 : ZMod 5) ≠ 0) (by simpa using hz)

/-- Joint non-degenerate witness for **Proposition 6.2** (`prop_splitmod`) at `a = 2`, `q = (5)`. -/
theorem witness_prop_splitmod :
    let _ : witnessQ5.IsMaximal := witnessQ5_isMaximal
    let _ : witnessQ5.IsPrime := witnessQ5_isPrime
    let _ : Fact (Irreducible (kummerPoly ℚ 2 (witnessA2 : ℚ))) :=
      ⟨witness_isGoodCentralSpec.s4_kummer⟩
    let _ : Algebra ℚ (KummerField ℚ 2 (witnessA2 : ℚ)) := AdjoinRoot.instAlgebra _
    let _ : NumberField (KummerField ℚ 2 (witnessA2 : ℚ)) :=
      numberField_kummerField witness_isGoodCentralSpec.s4_kummer
    let _ : Field (𝓞 ℚ ⧸ witnessQ5) := Ideal.Quotient.field witnessQ5
    have hgp : IsGoodPrime witness_hω2 witness_hm2 witnessGt witnessGt witnessPiT witnessA2
        witness_isGoodCentralSpec witnessQ5 := witness_isGoodPrime
    ∀ (p : Ideal (𝓞 (KummerField ℚ 2 (witnessA2 : ℚ)))) [p.IsPrime] [p.LiesOver witnessQ5],
      let _ : p.IsMaximal :=
        Ideal.IsPrime.isMaximal inferInstance (liesOver_ne_bot witnessQ5_ne_bot)
      let _ : Field (𝓞 (KummerField ℚ 2 (witnessA2 : ℚ)) ⧸ p) := Ideal.Quotient.field p
      ∀ p₁ h p₂ : RedSkewRing witness_hω2 witness_hm2 witnessQ5 p hgp.p1_inert_card,
        redSkewPoly witness_hω2 witness_hm2 witnessQ5 p hgp.p1_inert_card
          (specSkewPoly witness_hω2 witness_hm2 (a := (witnessA2 : ℚ)) witnessGt) = p₁ * h * p₂ →
        Irreducible h → degX h = 1 := by
  intro _ _ _ _ _ _ hgp p _ _ _ _ p₁ h p₂ heq hirr
  have hsp := (prop_splitmod witness_hω2 witness_hm2 witnessGt_monic_degX.1
    (by rw [witnessGt_monic_degX.2]; decide) witnessPiT_monic qpCentralEmbed_witnessPiT
    witness_isGoodCentralSpec witnessQ5 hgp p).2 p₁ h p₂ heq hirr
  rwa [witnessPiT_natDegree] at hsp

/-! ### Witnesses for Sections 6.2–8 (`algOneSpecialization`, `IsBCompatible`,
`thm_algFull_correct`) -/

/-- Joint non-degenerate witness for **Algorithm 6.3** (`algOneSpecialization_sound`) on
`g = x - t` at `a = 2`. -/
theorem witness_algOneSpecialization_sound :
    let _ : Fact (Irreducible (kummerPoly ℚ 2 (witnessA2 : ℚ))) :=
      ⟨witness_isGoodCentralSpec.s4_kummer⟩
    let g_a := specSkewPoly witness_hω2 witness_hm2 (a := (witnessA2 : ℚ)) witnessGt
    IsMonic g_a ∧ degX g_a = 1 ∧ Irreducible g_a := by
  let _ : Fact (Irreducible (kummerPoly ℚ 2 (witnessA2 : ℚ))) :=
    ⟨witness_isGoodCentralSpec.s4_kummer⟩
  let budget : OneSpecBudget := ⟨1, 5, 4⟩
  set g_a := specSkewPoly witness_hω2 witness_hm2 (a := (witnessA2 : ℚ)) witnessGt
  have ha : IsCyclicFixed ℚ (sigmaA witness_hω2 witness_hm2 (witnessA2 : ℚ)) 2 :=
    isCyclicFixed_sigmaA witness_hω2 witness_hm2 witness_isGoodCentralSpec.s4_kummer
  have hX_a : ¬ Polynomial.X ∣ specCentralPoly ℚ witness_hm2 (witnessA2 : ℚ) witnessPiT :=
    (not_X_dvd_iff_ne_X_of_monic_irreducible
      (specCentralPoly_monic_of_good witnessPiT_monic witness_isGoodCentralSpec)
      witness_isGoodCentralSpec.s3_irred).mpr witness_isGoodCentralSpec.s3_ne_X
  have hprop := prop_specialized witness_hω2 witness_hm2 witnessGt_monic_degX.1
    (by rw [witnessGt_monic_degX.2]; decide) witnessPiT_monic qpCentralEmbed_witnessPiT
    witness_isGoodCentralSpec
  have ⟨hg_a_M, hg_a_deg⟩ :=
    isMonic_and_degX_specSkewPoly witness_hω2 witness_hm2 (a := (witnessA2 : ℚ))
      witnessGt_monic_degX.1
  rw [witnessGt_monic_degX.2] at hg_a_deg
  have hg_a_M' : IsMonic g_a := hg_a_M
  have hg_a_deg' : degX g_a = 1 := hg_a_deg
  have hda1 : cyclicIndex ha witness_isGoodCentralSpec.s3_irred hX_a = 1 := by
    have hrm := hprop.2.2.2.2.1
    obtain ⟨hs_irr, hprod_irr, hmem_irr⟩ :=
      exists_monic_irreducible_factorization g_a hg_a_M'
    cases hs_irr with
    | nil =>
      rw [List.prod_nil] at hprod_irr
      have h0 : degX g_a = 0 := by rw [hprod_irr, degX_one]
      omega
    | cons r t =>
      rw [List.prod_cons] at hprod_irr
      have hr_deg := hprop.2.2.2.2.2.2 1 r t.prod
        (by change g_a = 1 * r * t.prod; rw [one_mul, hprod_irr])
        (hmem_irr r List.mem_cons_self).2
      have ht0 : t.prod ≠ 0 :=
        (isMonic_list_prod fun p hp => (hmem_irr p (List.mem_cons_of_mem r hp)).1).ne_zero
      have hsum : degX g_a = degX r + degX t.prod := by
        rw [hprod_irr, degX_mul (hmem_irr r List.mem_cons_self).1.ne_zero ht0]
      rw [hg_a_deg', hr_deg, witnessPiT_natDegree, one_mul] at hsum
      have hpos : 0 < cyclicIndex ha witness_isGoodCentralSpec.s3_irred hX_a := by
        by_contra h0; have : cyclicIndex ha witness_isGoodCentralSpec.s3_irred hX_a = 0 := by omega
        rw [this, mul_zero] at hrm; omega
      omega
  have hdeg_eq : degX g_a = witnessPiT.natDegree *
      cyclicIndex ha witness_isGoodCentralSpec.s3_irred hX_a := by
    rw [hg_a_deg, witnessPiT_natDegree, hda1]
  have hres := algOneSpecialization_of_degX_eq witness_hω2 witness_hm2
    (cyclicIndex ha witness_isGoodCentralSpec.s3_irred hX_a) (by omega)
    (by rw [witnessPiT_natDegree]; decide) budget (fun _ _ => []) hdeg_eq
  have hsound := algOneSpecialization_sound witness_hω2 witness_hm2 witnessGt_monic_degX.1
    (by rw [witnessGt_monic_degX.2]; decide) witnessPiT_monic qpCentralEmbed_witnessPiT
    witness_isGoodCentralSpec budget (fun _ _ => []) [g_a] hres
  have hga := hsound.2 g_a List.mem_cons_self
  exact ⟨hga.1, hg_a_deg, hga.2.2⟩

/-- Joint non-degenerate witness for **Definition 7.1** (`IsBCompatible`) on two distinct
Kummer specializations `pts = ![2, 3]` with candidate degree `e = 1` and bound `B = 1`. -/
theorem witness_isBCompatible :
    let pts : Fin 2 → ℚ := ![2, 3]
    have h_irr : ∀ i : Fin 2, Irreducible (kummerPoly ℚ 2 (pts i)) := fun i => by
      fin_cases i
      · exact irreducible_kummerPoly_two_prime Nat.prime_two
      · exact irreducible_kummerPoly_two_prime Nat.prime_three
    IsBCompatible witness_hω2 witness_hm2 pts h_irr
      (fun i =>
        have : Fact (Irreducible (kummerPoly ℚ 2 (pts i))) := ⟨h_irr i⟩
        specSkewPoly witness_hω2 witness_hm2 (a := pts i) witnessGt) 1 1 := by
  intro pts h_irr
  refine isBCompatible_of_specSkewPoly witness_hω2 witness_hm2 pts h_irr witnessGt 1 1 ?_
  intro ℓ hℓ j
  have hℓ0 : ℓ = 0 := by omega
  subst hℓ0
  have hgc : witnessGt.coeff 0 = -(RatFunc.X : RatFunc ℚ) := by rw [witnessGt_coeff]; rfl
  rw [hgc, basisCoord_neg_X]
  split_ifs
  · rw [show (-1 : RatFunc ℚ) = RatFunc.C (-1) by simp, RatFunc.num_C, RatFunc.denom_C]
    exact ⟨by simp, by simp, fun i => by simp⟩
  · exact ⟨by simp, by simp, fun i => by simp⟩

/-- Joint non-degenerate witness for **Algorithm 8.1** and **Theorem 8.2** (`thm_algFull_correct`)
on the noncommutative skew polynomial `F_in = x - t`. -/
theorem witness_thm_algFull_correct :
    let budget : GlobalBudget ℚ := ⟨[witnessA2], fun _ => ⟨1, 5, 4⟩, ⟨2, 1, 2, 4⟩⟩
    let proposeLift : QuantumPlaneRing ℚ witness_hω2 witness_hm2 → (e : ℕ) → LiftBudget →
        List (Fin e → Fin 2 → RatFunc ℚ) := fun _ _ _ => []
    algFull witness_hω2 witness_hm2 budget proposeLift witnessGt = some (1, [witnessGt]) ∧
      witnessGt = OreExtension.C (1 : RatFunc ℚ) * ([witnessGt] : List _).prod ∧
      ∀ h ∈ ([witnessGt] : List _),
        IsMonic h ∧ Irreducible h ∧ IsCertifiedIrreducible witness_hω2 witness_hm2 h := by
  let budget : GlobalBudget ℚ := ⟨[witnessA2], fun _ => ⟨1, 5, 4⟩, ⟨2, 1, 2, 4⟩⟩
  let proposeLift : QuantumPlaneRing ℚ witness_hω2 witness_hm2 → (e : ℕ) → LiftBudget →
      List (Fin e → Fin 2 → RatFunc ℚ) := fun _ _ _ => []
  have hcert : IsCertifiedIrreducible witness_hω2 witness_hm2 witnessGt :=
    isCertifiedIrreducible_of_maxdeg witness_hω2 witness_hm2 witnessGt_monic_degX.1
      (monicBound_witnessGt ▸ witnessPiT_irreducible)
      (monicBound_witnessGt ▸ witnessPiT_ne_X)
      (by
        rw [monicBound_witnessGt, degX_qpCentralEmbed,
          witnessPiT_natDegree, witnessGt_monic_degX.2])
  have hfull : algFull witness_hω2 witness_hm2 budget proposeLift witnessGt =
      some (1, [witnessGt]) :=
    algFull_of_monic_certified witness_hω2 witness_hm2 budget proposeLift hcert
  have hthm := thm_algFull_correct witness_hω2 witness_hm2 budget proposeLift
    witnessGt_monic_degX.1.ne_zero hfull
  exact ⟨hfull, hthm.2.1, hthm.2.2⟩

/-! ### Witnesses for Section 10 (`prop_algstatus`, `EigenringOracle`, `prop_conditionaldec`) -/

/-- Joint non-degenerate witness for **Proposition 10.1** (`prop_algstatus`) on the noncommutative
quantum plane `(ℚ, effectiveRat, ω = -1, m = 2)`. -/
theorem witness_prop_algstatus :
    let ER := effectiveRatFunc effectiveRat
    @Computable (List ER.Code) (List (List ER.Code))
        (@Primcodable.list _ ER.prim) (@Primcodable.list _ (@Primcodable.list _ ER.prim))
        (effAlgCentral effectiveRat witness_hω2 witness_hm2) ∧
      @Computable (List ER.Code) Bool (@Primcodable.list _ ER.prim) _
        (effNormPrefilter effectiveRat witness_hω2 witness_hm2) := by
  have h := prop_algstatus effectiveRat witness_hω2 witness_hm2
  exact ⟨h.1.2.2.2.2.2.2.1, h.2.1.2.2.1⟩

theorem witness_hm1 : 0 < (1 : ℕ) := zero_lt_one

theorem witness_hω1 : IsPrimitiveRoot (1 : ℚ) 1 := IsPrimitiveRoot.one

/-- Unconditional inhabitant of `EigenringOracle` over `(ℚ, effectiveRat, ω = 1, m = 1)`: every
monic skew polynomial `g ∈ ℚ(t)[x]` with irreducible monic bound `π ≠ χ` has `deg_x(g) = deg_χ(π)`
and is therefore irreducible with division-algebra eigenring `E_g`. -/
def witnessEigenringOracle : EigenringOracle effectiveRat witness_hω1 witness_hm1 where
  decide := fun _ => none
  comp_decide := by
    let _ : Primcodable (effectiveRatFunc effectiveRat).Code := (effectiveRatFunc effectiveRat).prim
    exact Computable.const none
  spec_none := by
    intro g π h gv hgM hπ hπ_irr hπ_ne_X _
    have hfact := fact_degrees witness_hω1 witness_hm1 hgM.ne_zero hπ hπ_irr hπ_ne_X
    have hX : ¬ Polynomial.X ∣ π :=
      (not_X_dvd_iff_ne_X_of_monic_irreducible
        (hπ ▸ monicBound_monic h hgM.ne_zero) hπ_irr).mpr hπ_ne_X
    have hdiv_d : (π.natDegree * cyclicIndex h hπ_irr hX) ∣ degX gv := hfact.2.2.2.1
    have hd1 : cyclicIndex h hπ_irr hX = 1 := by
      have hrm := hfact.2.2.1
      have hdpos := hfact.2.1
      have hle : cyclicIndex h hπ_irr hX ≤ 1 :=
        Nat.le_of_dvd zero_lt_one ⟨1 / cyclicIndex h hπ_irr hX, by rw [mul_comm]; exact hrm.symm⟩
      omega
    have hdeg_le : degX gv ≤ π.natDegree := by
      have hdvd_π : IsRightDvd gv (qpCentralEmbed witness_hω1 witness_hm1 π) :=
        hπ ▸ monicBound_isRightDvd h gv
      rcases isRightDvd_iff.mp hdvd_π with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hq
        exact (map_ne_zero_iff _ (centralEmbed_injective witness_hm1)).mpr hπ_irr.ne_zero hq
      have hdeg_emb : degX (qpCentralEmbed witness_hω1 witness_hm1 π) = π.natDegree := by
        rw [degX_qpCentralEmbed, one_mul]
      rw [hq, degX_mul hq0 hgM.ne_zero] at hdeg_emb
      omega
    have hdeg_pos : 0 < degX gv :=
      degX_pos_of_irreducible_monicBound h hgM.ne_zero hπ hπ_irr
    have hdeg_ge : π.natDegree ≤ degX gv := by
      rw [hd1, mul_one] at hdiv_d
      exact Nat.le_of_dvd hdeg_pos hdiv_d
    have hirr : Irreducible gv :=
      hfact.2.2.2.2.2.2.2.1.mpr (by rw [hd1, mul_one]; exact le_antisymm hdeg_le hdeg_ge)
    exact hfact.2.2.2.2.2.2.2.2.mp hirr
  spec_some := by
    intro g b π _ _ _ _ _ _ hsome
    cases hsome

/-- Joint non-degenerate witness for **Proposition 10.2** (`prop_conditionaldec`) using the
unconditional `witnessEigenringOracle`. -/
theorem witness_prop_conditionaldec :
    let ER := effectiveRatFunc effectiveRat
    @Computable (List ER.Code) (ER.Code × List (List ER.Code))
      (@Primcodable.list _ ER.prim)
      (@Primcodable.prod _ _ ER.prim (@Primcodable.list _ (@Primcodable.list _ ER.prim)))
      (algFactorCond witnessEigenringOracle) :=
  (prop_conditionaldec effectiveRat witness_hω1 witness_hm1 witnessEigenringOracle).1

/-! ### Witnesses for Section 12 (`thm_qbarsplit` and `thm_qbardec`) -/

theorem witness_hω2_qbar : IsPrimitiveRoot (-1 : AlgebraicClosure ℚ) 2 := by
  have h := witness_hω2.map_of_injective (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  simpa using h

/-- Joint non-degenerate witness for **Theorem 12.1** (`thm_qbarsplit`) in `ℚ̄(t)[x; σ]` (`m = 2`,
`ω = -1`) on `g = x^2 + t^2` with irreducible monic bound `π = χ + T`. -/
theorem witness_thm_qbarsplit :
    let g : QuantumPlaneRing (AlgebraicClosure ℚ) witness_hω2_qbar witness_hm2 :=
      (OreExtension.X - OreExtension.C (RatFunc.X : RatFunc (AlgebraicClosure ℚ))) *
      (OreExtension.X - OreExtension.C (RatFunc.X : RatFunc (AlgebraicClosure ℚ)))
    let π : QuantumPlaneCenter (AlgebraicClosure ℚ) 2 :=
      Polynomial.X +
        Polynomial.C (centralBaseEquivRatFunc (AlgebraicClosure ℚ) witness_hm2 RatFunc.X)
    have h := isCyclicFixed_dilationAut witness_hω2_qbar witness_hm2
    monicBound h g = π ∧
    Irreducible π ∧
    ¬ Irreducible g := by
  let k := AlgebraicClosure ℚ
  let gt : QuantumPlaneRing k witness_hω2_qbar witness_hm2 :=
    OreExtension.X - OreExtension.C (RatFunc.X : RatFunc k)
  let g := gt * gt
  let π : QuantumPlaneCenter k 2 :=
    Polynomial.X + Polynomial.C (centralBaseEquivRatFunc k witness_hm2 RatFunc.X)
  have hgt_coeff : ∀ n, gt.coeff n =
      if n = 1 then 1 else if n = 0 then -(RatFunc.X : RatFunc k) else 0 := by
    intro n; unfold gt; rw [OreExtension.coeff_sub, OreExtension.coeff_X, OreExtension.coeff_C]
    split_ifs <;> simp_all
  have hgtM : IsMonic gt ∧ degX gt = 1 := by
    have hle : degX gt ≤ 1 := by
      rw [degX_le_iff]; intro n hn; rw [hgt_coeff]; split_ifs <;> first | rfl | omega
    have h1 : gt.coeff 1 = 1 := by rw [hgt_coeff]; rfl
    have hge : 1 ≤ degX gt := le_degX_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have hdeg := le_antisymm hle hge
    exact ⟨by rw [isMonic_iff, ← coeff_degX, hdeg, h1], hdeg⟩
  have hgM : IsMonic g := hgtM.1.mul hgtM.1
  have hgdeg : degX g = 2 := by rw [degX_mul hgtM.1.ne_zero hgtM.1.ne_zero, hgtM.2]
  have hπM : π.Monic := Polynomial.monic_X_add_C _
  have hπdeg : π.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have hπ_irr : Irreducible π :=
    Polynomial.irreducible_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hπM.ne_zero, hπdeg]; rfl)
  have hπ_ne_X : π ≠ Polynomial.X := by
    intro heq
    have h0 := congrArg (fun p : QuantumPlaneCenter k 2 => p.coeff 0) heq
    simp only [π, Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_add] at h0
    have hX0 : (RatFunc.X : RatFunc k) = 0 := by
      have := congrArg (centralBaseEquivRatFunc k witness_hm2).symm h0
      simpa using this
    exact RatFunc.X_ne_zero hX0
  have hemp : qpCentralEmbed witness_hω2_qbar witness_hm2 π = g :=
    qpCentralEmbed_X_add_T witness_hω2_qbar
  have hmb : monicBound (isCyclicFixed_dilationAut witness_hω2_qbar witness_hm2) g = π := by
    let h := isCyclicFixed_dilationAut witness_hω2_qbar witness_hm2
    have hdvd : monicBound h g ∣ π :=
      monicBound_dvd_of_central_isRightDvd h hgM.ne_zero
        (isRightDvd_iff.mpr ⟨1, by rw [one_mul]; exact hemp⟩)
    have hnu : ¬ IsUnit (monicBound h g) := by
      intro hu
      have h1 := Polynomial.eq_of_monic_of_associated (monicBound_monic h hgM.ne_zero)
        Polynomial.monic_one (associated_one_iff_isUnit.mpr hu)
      have h0 := (monicBound_eq_one_iff h hgM.ne_zero).mp h1
      omega
    rcases hdvd with ⟨q, hq⟩
    rcases hπ_irr.isUnit_or_isUnit hq with hbu | hqu
    · exact absurd hbu hnu
    · exact Polynomial.eq_of_monic_of_associated (monicBound_monic h hgM.ne_zero) hπM
        ⟨hqu.unit, by rw [hq]; rfl⟩
  refine ⟨hmb, hπ_irr, fun hirr => ?_⟩
  have hdeg1 := (thm_qbarsplit.{0} witness_hω2_qbar witness_hm2 hgM hmb hπ_irr hπ_ne_X
    ).2.2.2.2.2.mp hirr
  omega

/-- Joint non-degenerate witness for **Theorem 12.2** (`thm_qbardec`): instantiates the total
computable algorithm `algFactorQBar` on the concrete valid input `(P₀ = Y - 1, ω₀ = -1,
f₀ = x^2 + t^2)` over `ℚ ⊂ ℚ̄` with `m = 2`. -/
theorem witness_thm_qbardec :
    let P₀ : RawAlgElem := [effectiveRat.neg effectiveRat.one, effectiveRat.one]
    let ω₀ : RawAlgElem := [effectiveRat.neg effectiveRat.one]
    let f₀ : RawAlgSkew := [([[], [], rawAlgOne], rawPolyOne), rawRfZero, rawRfOne]
    let out := algFactorQBar witness_hm2 (P₀, ω₀, f₀)
    (polyVal effectiveRat out.1).Monic ∧
    Irreducible (polyVal effectiveRat out.1) ∧
    Nonempty (AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AdjoinRoot (polyVal effectiveRat out.1)) ∧
    Nonempty (AdjoinRoot (polyVal effectiveRat out.1) →ₐ[ℚ] AlgebraicClosure ℚ) ∧
    ∀ h ∈ out.2.2, rawSkewValid out.1 h = true := by
  let P₀ : RawAlgElem := [effectiveRat.neg effectiveRat.one, effectiveRat.one]
  let ω₀ : RawAlgElem := [effectiveRat.neg effectiveRat.one]
  let f₀ : RawAlgSkew := [([[], [], rawAlgOne], rawPolyOne), rawRfZero, rawRfOne]
  have hP₀_val : polyVal effectiveRat P₀ = Polynomial.X - Polynomial.C 1 := by
    simp [P₀, polyVal_cons, polyVal_nil, effectiveRat.val_neg, effectiveRat.val_one]; ring
  have hP₀M : (polyVal effectiveRat P₀).Monic := by
    rw [hP₀_val]; exact Polynomial.monic_X_sub_C 1
  have hP₀irr : Irreducible (polyVal effectiveRat P₀) := by
    rw [hP₀_val]
    exact Polynomial.irreducible_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_sub_C (1 : ℚ)).ne_zero,
        Polynomial.natDegree_X_sub_C]; rfl)
  let ι₀ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AlgebraicClosure ℚ :=
    AdjoinRoot.liftAlgHom (polyVal effectiveRat P₀) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) 1
      (by rw [hP₀_val]; simp)
  have hω₀_val : rawAlgVal ι₀ ω₀ = -1 := by
    rw [rawAlgVal_eq]
    simp [ω₀, polyVal_cons, polyVal_nil, effectiveRat.val_neg, effectiveRat.val_one]
  have hω_prim : IsPrimitiveRoot (rawAlgVal ι₀ ω₀) 2 := by
    rw [hω₀_val]; exact witness_hω2_qbar
  have hf₀_v : rawSkewValid P₀ f₀ = true := by
    rw [rawSkewValid_iff]
    intro r hr
    simp only [f₀, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [rawRfValid_iff hP₀irr ι₀, rawPolyVal_one]; exact one_ne_zero
    · exact rawRfValid_zero hP₀irr ι₀
    · exact rawRfValid_one hP₀irr ι₀
  have hrf_one : rawRfVal ι₀ rawRfOne = 1 := rawRfVal_one ι₀
  have hf₀_M : IsMonic (rawSkewVal hω_prim witness_hm2 ι₀ f₀) := by
    have hle : degX (rawSkewVal hω_prim witness_hm2 ι₀ f₀) ≤ 2 := by
      rw [degX_le_iff]; intro n hn
      rw [rawSkewVal_coeff]
      have hge3 : f₀.length ≤ n := by simp [f₀]; omega
      rw [list_getD_of_le f₀ rawRfZero hge3, rawRfVal_zero]
    have h2 : (rawSkewVal hω_prim witness_hm2 ι₀ f₀).coeff 2 = 1 := by
      rw [rawSkewVal_coeff]; simpa [f₀] using hrf_one
    have hge : 2 ≤ degX (rawSkewVal hω_prim witness_hm2 ι₀ f₀) :=
      le_degX_of_coeff_ne_zero (by rw [h2]; exact one_ne_zero)
    have hdeg := le_antisymm hle hge
    rw [isMonic_iff, ← coeff_degX, hdeg, h2]
  obtain ⟨hPM, hPirr, φ, _, ⟨ι, hι⟩, hall⟩ :=
    (thm_qbardec witness_hm2).2 P₀ ω₀ f₀ hP₀M hP₀irr ι₀ hω_prim hf₀_v hf₀_M
  exact ⟨hPM, hPirr, ⟨φ⟩, ⟨ι⟩, fun h hh => ((hall ι hι).1 h hh).1⟩

end

end NonDegenerateWitnesses

end Papers.arxiv_2607_02751
