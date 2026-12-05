module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marmsoler, "Isabelle/STARK: A
   Formalization of zk-STARK in Isabelle/HOL", arXiv:2608.01965,
   https://arxiv.org/abs/2608.01965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.FRI.Protocol
public import CslibFrontier.Foundations.Data.Hamming
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement

/-!
# Proth Domains, Algebraic Constraints, Composition Polynomial, and Query Geometry

Formalizes the finite-field domain structure, exact multiplicative orders, shifted evaluation
cosets, domain alignment, trace powers, query-sampler preimage bounds, multivariate polynomial AIR
constraints, polynomial constraint quotients, the randomized composition polynomial `cp`,
`honestTraceValid`, `existsValidTrace`, bad-`α` cardinality bounds, AIR query-disagreement bounds,
and `Cslib.Crypto.Protocols.FRI.FRIParams` instantiations corresponding to `Core/Stark.thy`,
`Completeness/Completeness_Core.thy`, `Completeness/Completeness_Algebra.thy`, and
`Soundness/Soundness_Core_Base.thy` of `arXiv:2608.01965` (Sections 2.1–2.3, 2.6, 4, and 7).

## Main definitions

* `Papers.arxiv_2608_01965.StarkDomain`: Proth/power-of-two finite-field trace and shifted
  evaluation domains (`ω`, `g`, `h`, `evalDomain`, `shiftedIdx`, `tracePowersOf`).
* `Papers.arxiv_2608_01965.QuerySampler`: finite-field `toNat` modulo projection sampler.
* `Papers.arxiv_2608_01965.Constraint`, `StarkSpec`, `constraintPoly`, `vanishingPoly`,
  `constraintQuotient`, `compositionPoly`, `verifierAirRhs`, `honestTraceValid`,
  `existsValidTrace`, `badAlphaSet`.
* `Papers.arxiv_2608_01965.traceFRIParams`, `compFRIParams`: canonical
  `Cslib.Crypto.Protocols.FRI.FRIParams` bridges for trace and composition FRI.

## Main results

* `StarkDomain.isPrimitiveRoot_h`, `StarkDomain.isPrimitiveRoot_g`,
  `StarkDomain.g_pow_mul_evalDomain`, `StarkDomain.evalDomain_injective`: domain geometry.
* `QuerySampler.card_rawPreimage_le`, `QuerySampler.card_fiber_eq_of_dvd`,
  `QuerySampler.map_projectQuery_uniformOfFintype`: raw preimage and exact uniformity theorems.
* `natDegree_compositionPoly_le_maxDegree`, `eval_compositionPoly_eq_verifierAirRhs`:
  honest composition algebra (`Completeness_Algebra`).
* `card_badAlphaSet_le`: random linear combination bad-`α` bound (`≤ constraints.length - 1`).
* `card_airPassingIndices_le`: low-degree AIR query disagreement bound.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped BigOperators ENNReal
open Finset Polynomial Cslib.Code Cslib.Crypto.Protocols.FRI Cslib.Probability

/-! ### Proth / power-of-two STARK domain geometry -/

/-- Power-of-two finite-field trace and shifted evaluation domain parameters
(`Core/Stark.thy: stark`, Section 2.6 and Section 4). -/
structure StarkDomain (F : Type) [Field F] where
  /-- Field characteristic is not `2`. -/
  h2 : (2 : F) ≠ 0
  /-- Multiplicative order of the primitive generator `ω` (e.g. `|F| - 1` in a Proth field). -/
  primOrder : ℕ
  /-- Positivity of `primOrder`. -/
  hPrimOrderPos : 0 < primOrder
  /-- Primitive generator `ω` of exact multiplicative order `primOrder`. -/
  ω : F
  /-- Exact-order witness for `ω`. -/
  hω : IsPrimitiveRoot ω primOrder
  /-- Base-2 logarithm of the trace length (`traceLen = 2 ^ logTraceLen`). -/
  logTraceLen : ℕ
  /-- Base-2 logarithm of the evaluation domain length (`evalLen = 2 ^ logEvalLen`). -/
  logEvalLen : ℕ
  /-- Nontrivial trace length (`traceLen ≥ 2`). -/
  hLogTracePos : 1 ≤ logTraceLen
  /-- Evaluation domain is at least as large as the trace domain. -/
  hLogLe : logTraceLen ≤ logEvalLen
  /-- Evaluation domain length divides `primOrder`. -/
  hEvalDiv : 2 ^ logEvalLen ∣ primOrder
  /-- Nonzero coset shift separating evaluation points from trace roots. -/
  shift : F
  /-- Nonzeroness of the coset shift. -/
  hShiftNe : shift ≠ 0
  /-- Disjointness of the shifted evaluation coset from the trace subgroup. -/
  hCosetDisjoint :
    ∀ (i : Fin (2 ^ logEvalLen)) (j : Fin (2 ^ logTraceLen)),
      shift * (ω ^ (primOrder / 2 ^ logEvalLen)) ^ i.val ≠
        (ω ^ (primOrder / 2 ^ logTraceLen)) ^ j.val

namespace StarkDomain

variable {F : Type} [Field F] (dom : StarkDomain F)

/-- Trace domain length `2 ^ logTraceLen`. -/
@[expose] def traceLen : ℕ := 2 ^ dom.logTraceLen

/-- Evaluation domain length `2 ^ logEvalLen`. -/
@[expose] def evalLen : ℕ := 2 ^ dom.logEvalLen

theorem traceLen_eq : dom.traceLen = 2 ^ dom.logTraceLen := rfl

theorem evalLen_eq : dom.evalLen = 2 ^ dom.logEvalLen := rfl

/-- Blowup / scaling factor `2 ^ (logEvalLen - logTraceLen)`. -/
@[expose] def scaleFactor : ℕ := 2 ^ (dom.logEvalLen - dom.logTraceLen)

/-- Evaluation-domain generator `h = ω ^ (primOrder / evalLen)`. -/
@[expose] def h : F := dom.ω ^ (dom.primOrder / dom.evalLen)

/-- Trace-domain generator `g = ω ^ (primOrder / traceLen)`. -/
@[expose] def g : F := dom.ω ^ (dom.primOrder / dom.traceLen)

theorem traceLen_pos : 0 < dom.traceLen := Nat.pow_pos (by omega)

theorem evalLen_pos : 0 < dom.evalLen := Nat.pow_pos (by omega)

theorem scaleFactor_pos : 0 < dom.scaleFactor := Nat.pow_pos (by omega)

theorem traceLen_le_evalLen : dom.traceLen ≤ dom.evalLen :=
  Nat.pow_le_pow_right (by omega) dom.hLogLe

theorem traceLen_mul_scaleFactor : dom.traceLen * dom.scaleFactor = dom.evalLen := by
  unfold traceLen scaleFactor evalLen
  rw [← pow_add, Nat.add_sub_of_le dom.hLogLe]

theorem traceLen_dvd_evalLen : dom.traceLen ∣ dom.evalLen :=
  ⟨dom.scaleFactor, dom.traceLen_mul_scaleFactor.symm⟩

theorem traceLen_dvd_primOrder : dom.traceLen ∣ dom.primOrder :=
  dom.traceLen_dvd_evalLen.trans dom.hEvalDiv

theorem g_eq_h_pow_scaleFactor : dom.g = dom.h ^ dom.scaleFactor := by
  unfold g h
  rw [← pow_mul]
  congr 1
  rcases dom.hEvalDiv with ⟨q, hq⟩
  have hE : 0 < dom.evalLen := dom.evalLen_pos
  have hT : 0 < dom.traceLen := dom.traceLen_pos
  have hq' : dom.primOrder = dom.evalLen * q := hq
  have hqE : dom.primOrder / dom.evalLen = q := by
    rw [hq']; exact Nat.mul_div_right q hE
  have hqT : dom.primOrder / dom.traceLen = q * dom.scaleFactor := by
    rw [hq', ← dom.traceLen_mul_scaleFactor, mul_assoc, Nat.mul_div_right _ hT, mul_comm]
  rw [hqE, hqT]

/-- Exact multiplicative order of `ω` (`Core/Stark.thy: exact_order`). -/
theorem orderOf_ω : orderOf dom.ω = dom.primOrder :=
  dom.hω.eq_orderOf.symm

/-- `h` is a primitive `evalLen`-th root of unity. -/
theorem isPrimitiveRoot_h : IsPrimitiveRoot dom.h dom.evalLen := by
  unfold h
  rcases dom.hEvalDiv with ⟨q, hq⟩
  have hE : 0 < dom.evalLen := dom.evalLen_pos
  have hq' : dom.primOrder = dom.evalLen * q := hq
  have hqpos : 0 < q := by
    have hp := dom.hPrimOrderPos
    rw [hq'] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hqE : dom.primOrder / dom.evalLen = q := by
    rw [hq']; exact Nat.mul_div_right q hE
  rw [hqE, IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← pow_mul, mul_comm, ← hq', dom.hω.pow_eq_one]
  · rw [← pow_mul] at hl
    have hdvd := dom.hω.dvd_of_pow_eq_one (q * l) hl
    rw [hq', mul_comm dom.evalLen q] at hdvd
    exact (Nat.mul_dvd_mul_iff_left hqpos).mp hdvd

/-- `g` is a primitive `traceLen`-th root of unity. -/
theorem isPrimitiveRoot_g : IsPrimitiveRoot dom.g dom.traceLen := by
  rw [dom.g_eq_h_pow_scaleFactor, IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← pow_mul, mul_comm, dom.traceLen_mul_scaleFactor, dom.isPrimitiveRoot_h.pow_eq_one]
  · rw [← pow_mul] at hl
    have hdvd := dom.isPrimitiveRoot_h.dvd_of_pow_eq_one (dom.scaleFactor * l) hl
    rw [← dom.traceLen_mul_scaleFactor, mul_comm dom.traceLen dom.scaleFactor] at hdvd
    exact (Nat.mul_dvd_mul_iff_left dom.scaleFactor_pos).mp hdvd

theorem orderOf_h : orderOf dom.h = dom.evalLen :=
  dom.isPrimitiveRoot_h.eq_orderOf.symm

theorem orderOf_g : orderOf dom.g = dom.traceLen :=
  dom.isPrimitiveRoot_g.eq_orderOf.symm

/-- Trace domain evaluation point `g ^ j`. -/
@[expose] def traceDomain (j : Fin dom.traceLen) : F := dom.g ^ j.val

/-- Shifted evaluation domain point `shift * h ^ i` (`Core/Stark.thy: eval_domain`), defined
directly via `Cslib.Crypto.Protocols.FRI.cosetPoint`. -/
@[expose] def evalDomain (i : Fin dom.evalLen) : F :=
  cosetPoint dom.shift dom.h dom.evalLen i

theorem traceDomain_injective : Function.Injective dom.traceDomain := by
  intro j₁ j₂ heq
  exact Fin.ext (dom.isPrimitiveRoot_g.pow_inj j₁.isLt j₂.isLt heq)

theorem evalDomain_injective : Function.Injective dom.evalDomain :=
  cosetPoint_injective dom.hShiftNe dom.isPrimitiveRoot_h

theorem evalDomain_ne_zero (i : Fin dom.evalLen) : dom.evalDomain i ≠ 0 :=
  cosetPoint_ne_zero dom.hShiftNe dom.isPrimitiveRoot_h dom.evalLen_pos.ne' i

theorem evalDomain_ne_traceDomain (i : Fin dom.evalLen) (j : Fin dom.traceLen) :
    dom.evalDomain i ≠ dom.traceDomain j :=
  dom.hCosetDisjoint i j

/-- Scaled index offset `(i + s * scaleFactor) % evalLen` in the evaluation domain. -/
@[expose] def shiftedIdx (i : Fin dom.evalLen) (s : ℕ) : Fin dom.evalLen :=
  ⟨(i.val + s * dom.scaleFactor) % dom.evalLen, Nat.mod_lt _ dom.evalLen_pos⟩

theorem shiftedIdx_zero (i : Fin dom.evalLen) : dom.shiftedIdx i 0 = i :=
  Fin.ext (by simp [shiftedIdx, Nat.mod_eq_of_lt i.isLt])

theorem shiftedIdx_injective (s : ℕ) : Function.Injective (fun i ↦ dom.shiftedIdx i s) := by
  intro i₁ i₂ heq
  have hv : (i₁.val + s * dom.scaleFactor) % dom.evalLen =
      (i₂.val + s * dom.scaleFactor) % dom.evalLen := congrArg Fin.val heq
  have hmod := Nat.ModEq.add_right_cancel' (s * dom.scaleFactor) hv
  exact Fin.ext (by
    rw [← Nat.mod_eq_of_lt i₁.isLt, ← Nat.mod_eq_of_lt i₂.isLt]
    exact hmod)

theorem shiftedIdx_bijective (s : ℕ) : Function.Bijective (fun i ↦ dom.shiftedIdx i s) :=
  Finite.injective_iff_bijective.mp (dom.shiftedIdx_injective s)

/-- **Domain alignment identity** (Section 4 and Section 5.2): multiplying `evalDomain i` by
`g ^ s` yields `evalDomain (shiftedIdx i s)`. -/
theorem g_pow_mul_evalDomain (i : Fin dom.evalLen) (s : ℕ) :
    dom.g ^ s * dom.evalDomain i = dom.evalDomain (dom.shiftedIdx i s) := by
  have hpow : dom.h ^ ((i.val + s * dom.scaleFactor) % dom.evalLen) =
      dom.h ^ (i.val + s * dom.scaleFactor) := by
    have hdiv := Nat.div_add_mod (i.val + s * dom.scaleFactor) dom.evalLen
    conv_rhs =>
      rw [← hdiv, pow_add, pow_mul, dom.isPrimitiveRoot_h.pow_eq_one, one_pow, one_mul]
  unfold evalDomain cosetPoint shiftedIdx
  rw [hpow, dom.g_eq_h_pow_scaleFactor, ← pow_mul, mul_comm dom.scaleFactor s, pow_add]
  ring

/-- Shifted trace polynomial `T(g ^ s * X)` (`Core/Stark.thy: trace_powers_of`). -/
@[expose] noncomputable def tracePowersOf (T : F[X]) (s : ℕ) : F[X] :=
  T.comp (Polynomial.C (dom.g ^ s) * Polynomial.X)

theorem eval_tracePowersOf (T : F[X]) (s : ℕ) (x : F) :
    (dom.tracePowersOf T s).eval x = T.eval (dom.g ^ s * x) := by
  simp [tracePowersOf, Polynomial.eval_comp]

theorem natDegree_tracePowersOf_le (T : F[X]) (s : ℕ) :
    (dom.tracePowersOf T s).natDegree ≤ T.natDegree := by
  unfold tracePowersOf
  have h1 : (Polynomial.C (dom.g ^ s) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  exact (Polynomial.natDegree_comp_le).trans (by simpa using Nat.mul_le_mul_left T.natDegree h1)

/-- Evaluate a polynomial `P` on the shifted evaluation domain `dom.evalDomain`. -/
@[expose] def evalTable (P : F[X]) : Fin dom.evalLen → F :=
  fun i ↦ P.eval (dom.evalDomain i)

theorem evalTable_apply (P : F[X]) (i : Fin dom.evalLen) :
    dom.evalTable P i = P.eval (dom.evalDomain i) := rfl

theorem evalDomain_eq_cosetEval_zero :
    dom.evalDomain = cosetEval dom.shift dom.h dom.logEvalLen 0 := by
  funext i
  simp [evalDomain, cosetEval, evalLen]

theorem evalTable_mem_reedSolomon {P : F[X]} {k : ℕ} (hdeg : P.degree < k) :
    dom.evalTable P ∈ reedSolomon dom.evalDomain k :=
  eval_mem_reedSolomon dom.evalDomain hdeg

end StarkDomain

/-! ### Query sampler: `toNat` projection, raw preimage bound, and exact uniformity -/

/-- Finite-field query sampler projecting field elements into `Fin evalLen` via an injective
enumeration `toNat : F → ℕ` (Section 4 and Appendix C.4). -/
structure QuerySampler (F : Type) [Fintype F] where
  /-- Injection from `F` into `{0, ..., |F| - 1}`. -/
  toNat : F → ℕ
  /-- Range bound `< |F|`. -/
  toNat_lt : ∀ x : F, toNat x < Fintype.card F
  /-- Injectivity of `toNat`. -/
  toNat_injective : Function.Injective toNat

namespace QuerySampler

variable {F : Type} [Fintype F] (sampler : QuerySampler F)

/-- Project a field element into `Fin evalLen` via `toNat x % evalLen`. -/
@[expose] def projectQuery {evalLen : ℕ} (hPos : 0 < evalLen) (x : F) : Fin evalLen :=
  ⟨sampler.toNat x % evalLen, Nat.mod_lt _ hPos⟩

/-- Raw preimage in `F` of a subset `S ⊆ Fin evalLen` under `projectQuery`. -/
@[expose] def rawPreimage {evalLen : ℕ} (hPos : 0 < evalLen)
    (S : Finset (Fin evalLen)) : Finset F :=
  Finset.univ.filter fun x ↦ sampler.projectQuery hPos x ∈ S

/-- Universal upper bound on the raw preimage size of an `m`-element subset of `Fin evalLen`
inside a field of size `cardF`: `m * ⌈cardF / evalLen⌉`. -/
@[expose] def rawPreimageUpper (cardF evalLen m : ℕ) : ℕ :=
  m * ((cardF + evalLen - 1) / evalLen)

private theorem card_fiber_le {evalLen : ℕ} (hPos : 0 < evalLen) (r : Fin evalLen) :
    (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r).card ≤
      (Fintype.card F + evalLen - 1) / evalLen := by
  let f : F → ℕ := fun x ↦ sampler.toNat x / evalLen
  have hinj : Set.InjOn f (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r) := by
    intro x hx y hy hxy
    have hrx : sampler.toNat x % evalLen = r.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
    have hry : sampler.toNat y % evalLen = r.val := congrArg Fin.val (Finset.mem_filter.mp hy).2
    apply sampler.toNat_injective
    have hx' := Nat.div_add_mod (sampler.toNat x) evalLen
    have hy' := Nat.div_add_mod (sampler.toNat y) evalLen
    dsimp [f] at hxy
    rw [hxy] at hx'
    omega
  have hmaps : Set.MapsTo f (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r)
      (Finset.range ((Fintype.card F + evalLen - 1) / evalLen)) := by
    intro x _
    rw [Finset.mem_coe, Finset.mem_range]
    have hlt := sampler.toNat_lt x
    have hdiv := Nat.div_add_mod (sampler.toNat x) evalLen
    have hq : evalLen * (sampler.toNat x / evalLen) + evalLen ≤ Fintype.card F + evalLen - 1 := by
      omega
    have hsucc : (sampler.toNat x / evalLen + 1) * evalLen ≤ Fintype.card F + evalLen - 1 := by
      linarith
    exact (Nat.le_div_iff_mul_le hPos).mpr hsucc
  calc (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r).card
      ≤ (Finset.range ((Fintype.card F + evalLen - 1) / evalLen)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (Fintype.card F + evalLen - 1) / evalLen := Finset.card_range _

/-- **General raw preimage cardinality bound** (Section 7.7 and Appendix C.4): for every finite
field `F` and every subset `S ⊆ Fin evalLen`, `(rawPreimage S).card ≤ S.card * ⌈|F| / evalLen⌉`. -/
theorem card_rawPreimage_le {evalLen : ℕ} (hPos : 0 < evalLen)
    (S : Finset (Fin evalLen)) :
    (sampler.rawPreimage hPos S).card ≤ rawPreimageUpper (Fintype.card F) evalLen S.card := by
  classical
  have hsub : sampler.rawPreimage hPos S ⊆
      S.biUnion (fun r ↦ Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨sampler.projectQuery hPos x, (Finset.mem_filter.mp hx).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc (sampler.rawPreimage hPos S).card
      ≤ (S.biUnion fun r ↦ Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ S, (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ S, ((Fintype.card F + evalLen - 1) / evalLen) :=
        Finset.sum_le_sum fun r _ ↦ sampler.card_fiber_le hPos r
    _ = rawPreimageUpper (Fintype.card F) evalLen S.card := by
        simp [rawPreimageUpper]

/-- Exact fiber cardinality when `evalLen ∣ |F|` (Section 4 query-sampler uniformity condition). -/
theorem card_fiber_eq_of_dvd {evalLen : ℕ} (hPos : 0 < evalLen) (hdvd : evalLen ∣ Fintype.card F)
    (r : Fin evalLen) :
    (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r).card =
      Fintype.card F / evalLen := by
  classical
  have hceil : (Fintype.card F + evalLen - 1) / evalLen = Fintype.card F / evalLen := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.mul_div_right q hPos]
    have h1 : evalLen * q + evalLen - 1 = (evalLen - 1) + evalLen * q := by omega
    rw [h1, Nat.add_mul_div_left _ _ hPos, Nat.div_eq_of_lt (by omega), zero_add]
  have hle_all : ∀ r' : Fin evalLen,
      (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r').card ≤
        Fintype.card F / evalLen := fun r' ↦
    hceil ▸ sampler.card_fiber_le hPos r'
  have hsum : ∑ r' : Fin evalLen,
      (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r').card =
      Fintype.card F := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun x _ h1 h2 ↦
      hab (h1.symm.trans h2))]
    have huniv : (Finset.univ.biUnion fun r' : Fin evalLen ↦
        Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r') = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨sampler.projectQuery hPos x, rfl⟩
    rw [huniv, Finset.card_univ]
  have hsum_ub : ∑ _r' : Fin evalLen, (Fintype.card F / evalLen) = Fintype.card F := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_div_cancel' hdvd]
  by_contra hne
  have hlt : (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r).card <
      Fintype.card F / evalLen := lt_of_le_of_ne (hle_all r) hne
  have hsum_lt : (∑ r' : Fin evalLen,
      (Finset.univ.filter fun x : F ↦ sampler.projectQuery hPos x = r').card) <
      ∑ _r' : Fin evalLen, (Fintype.card F / evalLen) :=
    Finset.sum_lt_sum (fun r' _ ↦ hle_all r') ⟨r, Finset.mem_univ r, hlt⟩
  omega

/-- Exact uniformity of `projectQuery` on `Fin evalLen` when `evalLen ∣ |F|` (Section 4). -/
theorem map_projectQuery_uniformOfFintype [Nonempty F] {evalLen : ℕ} (hPos : 0 < evalLen)
    (hdvd : evalLen ∣ Fintype.card F) :
    have : Nonempty (Fin evalLen) := ⟨⟨0, hPos⟩⟩
    (PMF.uniformOfFintype F).map (sampler.projectQuery hPos) =
      PMF.uniformOfFintype (Fin evalLen) := by
  have : Nonempty (Fin evalLen) := ⟨⟨0, hPos⟩⟩
  ext r
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply, PMF.uniformOfFintype_apply,
    Fintype.card_fin]
  have hnat : Nat.card {x : F // sampler.projectQuery hPos x = r} = Fintype.card F / evalLen := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact sampler.card_fiber_eq_of_dvd hPos hdvd r
  rw [hnat]
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 0 < q := by
    have hc : 0 < Fintype.card F := Fintype.card_pos
    rw [hq] at hc
    exact Nat.pos_of_mul_pos_left hc
  rw [hq, Nat.mul_div_right q hPos, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hPos.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top _), mul_one]

/-- Probability bound for a batch of `numQueries` independent uniform field draws all projecting
into `S ⊆ Fin evalLen`. -/
theorem toOuterMeasure_batch_projectQuery_le [Nonempty F]
    {evalLen numQueries : ℕ} (hPos : 0 < evalLen) (S : Finset (Fin evalLen)) :
    (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure
        {vs | ∀ t : Fin numQueries, sampler.projectQuery hPos (vs t) ∈ S} ≤
      ((rawPreimageUpper (Fintype.card F) evalLen S.card : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) ^ numQueries := by
  classical
  let P : Finset F := sampler.rawPreimage hPos S
  have hcard :
      (Finset.univ.filter fun vs : Fin numQueries → F ↦
        ∀ t : Fin numQueries, sampler.projectQuery hPos (vs t) ∈ S).card =
      P.card ^ numQueries := by
    have heq : (Finset.univ.filter fun vs : Fin numQueries → F ↦
        ∀ t : Fin numQueries, sampler.projectQuery hPos (vs t) ∈ S) =
        Fintype.piFinset (fun _ : Fin numQueries ↦ P) := by
      ext vs
      simp [P, rawPreimage]
    rw [heq, Fintype.card_piFinset_const]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv,
    Fintype.card_fun, Fintype.card_fin]
  have hset_card :
      (Finset.univ.filter fun x : Fin numQueries → F ↦
        x ∈ {vs | ∀ t : Fin numQueries, sampler.projectQuery hPos (vs t) ∈ S}).card =
      P.card ^ numQueries := by
    simpa using hcard
  rw [hset_card, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.inv_pow, ← mul_pow]
  exact pow_le_pow_left'
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sampler.card_rawPreimage_le hPos S)) zero_le) _

end QuerySampler

/-! ### Algebraic constraints, quotients, composition polynomial, and soundness algebra -/

/-- Multivariate polynomial AIR constraint over `numSteps` shifted trace columns
(`Core/Stark.thy`, Section 2.2 and Section 4). -/
structure Constraint (F : Type) [Field F] (numSteps : ℕ) where
  /-- Algebraic relation in `(T(X), T(g X), ..., T(g^(numSteps - 1) X))`. -/
  poly : MvPolynomial (Fin numSteps) F
  /-- Trace-domain root indices where the constraint must vanish. -/
  rootIndices : List ℕ
  /-- Declared degree bound for the quotient polynomial `C(X) / Z_R(X)`. -/
  quotientDegBound : ℕ

/-- Univariate constraint polynomial obtained by substituting shifted trace polynomials
`T(g ^ s * X)` into `c.poly`. -/
@[expose] noncomputable def constraintPoly {F : Type} [Field F] (dom : StarkDomain F)
    {numSteps : ℕ} (c : Constraint F numSteps) (T : F[X]) : F[X] :=
  MvPolynomial.aeval (fun s : Fin numSteps ↦ dom.tracePowersOf T s.val) c.poly

theorem constraintPoly_eq_aeval {F : Type} [Field F] (dom : StarkDomain F) {numSteps : ℕ}
    (c : Constraint F numSteps) (T : F[X]) :
    constraintPoly dom c T =
      MvPolynomial.aeval (fun s : Fin numSteps ↦ dom.tracePowersOf T s.val) c.poly := rfl

theorem eval_constraintPoly {F : Type} [Field F] (dom : StarkDomain F) {numSteps : ℕ}
    (c : Constraint F numSteps) (T : F[X]) (x : F) :
    (constraintPoly dom c T).eval x =
      MvPolynomial.eval (fun s : Fin numSteps ↦ T.eval (dom.g ^ s.val * x)) c.poly := by
  unfold constraintPoly
  induction c.poly using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp, StarkDomain.eval_tracePowersOf]

/-- Vanishing polynomial `∏_{j ∈ roots} (X - g ^ j)` for a finite set of root indices. -/
@[expose] noncomputable def vanishingPoly {F : Type} [Field F] (dom : StarkDomain F)
    (roots : List ℕ) : F[X] :=
  ∏ j ∈ roots.toFinset, (Polynomial.X - Polynomial.C (dom.g ^ j))

/-- Full trace-domain vanishing polynomial `Z_all(X) = ∏_{j < traceLen} (X - g ^ j)`. -/
@[expose] noncomputable def allTraceVanishingPoly {F : Type} [Field F] (dom : StarkDomain F) :
    F[X] :=
  ∏ j ∈ Finset.range dom.traceLen, (Polynomial.X - Polynomial.C (dom.g ^ j))

/-- Cofactor polynomial `W_R(X) = ∏_{j ∈ [0, traceLen) \ R} (X - g ^ j)` clearing denominators
to `allTraceVanishingPoly`. -/
@[expose] noncomputable def cofactorPoly {F : Type} [Field F] (dom : StarkDomain F)
    (roots : List ℕ) : F[X] :=
  ∏ j ∈ (Finset.range dom.traceLen).filter (· ∉ roots.toFinset),
    (Polynomial.X - Polynomial.C (dom.g ^ j))

theorem vanishingPoly_monic {F : Type} [Field F] (dom : StarkDomain F) (roots : List ℕ) :
    (vanishingPoly dom roots).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem allTraceVanishingPoly_monic {F : Type} [Field F] (dom : StarkDomain F) :
    (allTraceVanishingPoly dom).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem cofactorPoly_monic {F : Type} [Field F] (dom : StarkDomain F) (roots : List ℕ) :
    (cofactorPoly dom roots).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem natDegree_vanishingPoly {F : Type} [Field F] (dom : StarkDomain F) (roots : List ℕ) :
    (vanishingPoly dom roots).natDegree = roots.toFinset.card := by
  unfold vanishingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

theorem natDegree_allTraceVanishingPoly {F : Type} [Field F] (dom : StarkDomain F) :
    (allTraceVanishingPoly dom).natDegree = dom.traceLen := by
  unfold allTraceVanishingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

theorem natDegree_cofactorPoly {F : Type} [Field F] (dom : StarkDomain F)
    {roots : List ℕ} (hsub : ∀ j ∈ roots, j < dom.traceLen) :
    (cofactorPoly dom roots).natDegree = dom.traceLen - roots.toFinset.card := by
  unfold cofactorPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hs : roots.toFinset ⊆ Finset.range dom.traceLen := fun j hj ↦
    Finset.mem_range.mpr (hsub j (List.mem_toFinset.mp hj))
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range dom.traceLen)
    (p := fun j ↦ j ∈ roots.toFinset)
  have hfilt : (Finset.range dom.traceLen).filter (fun j ↦ j ∈ roots.toFinset) =
      roots.toFinset := by
    ext j
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hj ↦ hs hj
  rw [hfilt, Finset.card_range] at hpart
  omega

theorem vanishingPoly_mul_cofactorPoly {F : Type} [Field F] (dom : StarkDomain F)
    {roots : List ℕ} (hsub : ∀ j ∈ roots, j < dom.traceLen) :
    vanishingPoly dom roots * cofactorPoly dom roots = allTraceVanishingPoly dom := by
  unfold vanishingPoly cofactorPoly allTraceVanishingPoly
  have hs : roots.toFinset ⊆ Finset.range dom.traceLen := fun j hj ↦
    Finset.mem_range.mpr (hsub j (List.mem_toFinset.mp hj))
  have hfilt : (Finset.range dom.traceLen).filter (fun j ↦ j ∈ roots.toFinset) =
      roots.toFinset := by
    ext j
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hj ↦ hs hj
  conv_lhs =>
    arg 1
    rw [← hfilt]
  exact Finset.prod_filter_mul_prod_filter_not (Finset.range dom.traceLen)
    (fun j ↦ j ∈ roots.toFinset) (fun j ↦ Polynomial.X - Polynomial.C (dom.g ^ j))

theorem eval_vanishingPoly_ne_zero {F : Type} [Field F] (dom : StarkDomain F)
    {roots : List ℕ} (hsub : ∀ j ∈ roots, j < dom.traceLen) (i : Fin dom.evalLen) :
    (vanishingPoly dom roots).eval (dom.evalDomain i) ≠ 0 := by
  unfold vanishingPoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  exact dom.evalDomain_ne_traceDomain i ⟨j, hsub j (List.mem_toFinset.mp hj)⟩

theorem eval_allTraceVanishingPoly_ne_zero {F : Type} [Field F] (dom : StarkDomain F)
    (i : Fin dom.evalLen) :
    (allTraceVanishingPoly dom).eval (dom.evalDomain i) ≠ 0 := by
  unfold allTraceVanishingPoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  exact dom.evalDomain_ne_traceDomain i ⟨j, Finset.mem_range.mp hj⟩

theorem vanishingPoly_dvd_iff {F : Type} [Field F] (dom : StarkDomain F)
    {roots : List ℕ} (hsub : ∀ j ∈ roots, j < dom.traceLen) (P : F[X]) :
    vanishingPoly dom roots ∣ P ↔ ∀ j ∈ roots, P.eval (dom.g ^ j) = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ j hj
    rw [Polynomial.eval_mul, vanishingPoly, Polynomial.eval_prod]
    have hzero :
        (∏ r ∈ roots.toFinset, (Polynomial.X - Polynomial.C (dom.g ^ r)).eval (dom.g ^ j)) = 0 :=
      Finset.prod_eq_zero (List.mem_toFinset.mpr hj) (by simp)
    rw [hzero, zero_mul]
  · intro hroots
    have haux : ∀ (S : Finset ℕ) (P' : F[X]), (∀ j ∈ S, j < dom.traceLen) →
        (∀ j ∈ S, P'.eval (dom.g ^ j) = 0) →
        (∏ j ∈ S, (Polynomial.X - Polynomial.C (dom.g ^ j))) ∣ P' := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _ _; simp
      | @insert a S ha ih =>
          intro P' hS_lt hS_zero
          rw [Finset.prod_insert ha]
          have hlin : (Polynomial.X - Polynomial.C (dom.g ^ a)) ∣ P' :=
            Polynomial.dvd_iff_isRoot.mpr (hS_zero a (Finset.mem_insert_self a S))
          obtain ⟨Q, hQ⟩ := hlin
          have hQ_zero : ∀ j ∈ S, Q.eval (dom.g ^ j) = 0 := by
            intro j hj
            have h0 := hS_zero j (Finset.mem_insert_of_mem hj)
            rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at h0
            have hne : dom.g ^ j - dom.g ^ a ≠ 0 := by
              rw [sub_ne_zero]
              intro heq
              have := dom.traceDomain_injective
                (a₁ := ⟨j, hS_lt j (Finset.mem_insert_of_mem hj)⟩)
                (a₂ := ⟨a, hS_lt a (Finset.mem_insert_self a S)⟩) heq
              exact ha (Fin.mk.inj this ▸ hj)
            exact (mul_eq_zero.mp h0).resolve_left hne
          obtain ⟨R, hR⟩ := ih Q (fun j hj ↦ hS_lt j (Finset.mem_insert_of_mem hj)) hQ_zero
          exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
    exact haux roots.toFinset P (fun j hj ↦ hsub j (List.mem_toFinset.mp hj))
      (fun j hj ↦ hroots j (List.mem_toFinset.mp hj))

/-- Polynomial constraint quotient `C(X) /ₘ Z_R(X)` (kept strictly as polynomial division, separate
from pointwise field division, Section 2.2 and Section 2.6). -/
@[expose] noncomputable def constraintQuotient {F : Type} [Field F] (dom : StarkDomain F)
    {numSteps : ℕ} (c : Constraint F numSteps) (T : F[X]) : F[X] :=
  constraintPoly dom c T /ₘ vanishingPoly dom c.rootIndices

/-- Cleared-denominator numerator polynomial `C(X) * W_R(X)`. -/
@[expose] noncomputable def clearedConstraintPoly {F : Type} [Field F] (dom : StarkDomain F)
    {numSteps : ℕ} (c : Constraint F numSteps) (T : F[X]) : F[X] :=
  constraintPoly dom c T * cofactorPoly dom c.rootIndices

/-- Algebraic STARK specification (`Core/Stark.thy`, Section 4). -/
structure StarkSpec (F : Type) [Field F] (dom : StarkDomain F) (numSteps : ℕ) where
  /-- List of algebraic constraints. -/
  constraints : List (Constraint F numSteps)
  /-- Declared maximum quotient degree (`Core/Stark.thy: maxDegree`). -/
  maxDegree : ℕ
  /-- Base-2 logarithm of the composition FRI Reed–Solomon dimension (`2 ^ compDegLog`). -/
  compDegLog : ℕ
  /-- `maxDegree` strictly below `2 ^ compDegLog`. -/
  hMaxDegLt : maxDegree < 2 ^ compDegLog
  /-- Composition FRI dimension fits inside `evalLen`. -/
  hCompLogLe : compDegLog ≤ dom.logEvalLen
  /-- Every constraint's declared quotient degree is at most `maxDegree`. -/
  hQuotBound : ∀ c ∈ constraints, c.quotientDegBound ≤ maxDegree
  /-- Root index lists contain no duplicates. -/
  hRootsNodup : ∀ c ∈ constraints, c.rootIndices.Nodup
  /-- Every declared root index lies inside `[0, traceLen)`. -/
  hRootsLt : ∀ c ∈ constraints, ∀ j ∈ c.rootIndices, j < dom.traceLen
  /-- Specification-side degree soundness (Section 4): for any low-degree trace polynomial `T`,
  every constraint polynomial has degree at most `quotientDegBound + rootIndices.length`. -/
  hDegSound :
    ∀ c ∈ constraints, ∀ T : F[X], T.degree < dom.traceLen →
      (constraintPoly dom c T).natDegree ≤ c.quotientDegBound + c.rootIndices.length

/-- Composition polynomial `cp(X) = ∑ k, α ^ k * Q_k(X)` (`Core/Stark.thy: cp`). -/
@[expose] noncomputable def compositionPoly {F : Type} [Field F] {dom : StarkDomain F}
    {numSteps : ℕ} (spec : StarkSpec F dom numSteps) (T : F[X]) (α : F) : F[X] :=
  ∑ k : Fin spec.constraints.length,
    Polynomial.C (α ^ k.val) * constraintQuotient dom spec.constraints[k] T

/-- Verifier-side pointwise AIR composition expression evaluated from opened trace values at
evaluation index `i`. -/
@[expose] noncomputable def verifierAirRhs {F : Type} [Field F] {dom : StarkDomain F}
    {numSteps : ℕ} (spec : StarkSpec F dom numSteps) (α : F) (i : Fin dom.evalLen)
    (traceVals : Fin numSteps → F) : F :=
  ∑ k : Fin spec.constraints.length,
    α ^ k.val *
      (MvPolynomial.eval traceVals spec.constraints[k].poly /
        (vanishingPoly dom spec.constraints[k].rootIndices).eval (dom.evalDomain i))

/-- Honest trace algebraic validity predicate (`Completeness/Completeness_Core.thy:
honest_trace_valid`): `T` has degree `< traceLen` and every constraint vanishes on its declared
roots. -/
@[expose] def honestTraceValid {F : Type} [Field F] {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (T : F[X]) : Prop :=
  T.degree < dom.traceLen ∧
    ∀ c ∈ spec.constraints, ∀ j ∈ c.rootIndices, (constraintPoly dom c T).eval (dom.g ^ j) = 0

/-- Existence of a valid trace (`Soundness/Soundness_Core_Base.thy: exists_valid_trace`). -/
@[expose] def existsValidTrace {F : Type} [Field F] {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) : Prop :=
  ∃ T : F[X], honestTraceValid spec T

section CompletenessAlgebra

variable {F : Type} [Field F] {dom : StarkDomain F} {numSteps : ℕ}
  (spec : StarkSpec F dom numSteps)

theorem constraintQuotient_mul_vanishingPoly {T : F[X]} (hvalid : honestTraceValid spec T)
    {c : Constraint F numSteps} (hc : c ∈ spec.constraints) :
    constraintQuotient dom c T * vanishingPoly dom c.rootIndices = constraintPoly dom c T := by
  have hdvd : vanishingPoly dom c.rootIndices ∣ constraintPoly dom c T :=
    (vanishingPoly_dvd_iff dom (spec.hRootsLt c hc) _).mpr (hvalid.2 c hc)
  have hmod : constraintPoly dom c T %ₘ vanishingPoly dom c.rootIndices = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (vanishingPoly_monic dom c.rootIndices)).mpr hdvd
  have hdm := Polynomial.modByMonic_add_div (constraintPoly dom c T)
    (vanishingPoly dom c.rootIndices)
  rw [hmod, zero_add, mul_comm] at hdm
  exact hdm

theorem natDegree_constraintQuotient_le {T : F[X]} (hvalid : honestTraceValid spec T)
    {c : Constraint F numSteps} (hc : c ∈ spec.constraints) :
    (constraintQuotient dom c T).natDegree ≤ c.quotientDegBound := by
  by_cases hq : constraintQuotient dom c T = 0
  · simp [hq]
  · have hmul := constraintQuotient_mul_vanishingPoly spec hvalid hc
    have hZne : vanishingPoly dom c.rootIndices ≠ 0 :=
      (vanishingPoly_monic dom c.rootIndices).ne_zero
    have hdeg_mul : (constraintPoly dom c T).natDegree =
        (constraintQuotient dom c T).natDegree + (vanishingPoly dom c.rootIndices).natDegree := by
      rw [← hmul, Polynomial.natDegree_mul hq hZne]
    have hZdeg : (vanishingPoly dom c.rootIndices).natDegree = c.rootIndices.length := by
      rw [natDegree_vanishingPoly, List.toFinset_card_of_nodup (spec.hRootsNodup c hc)]
    have hsound := spec.hDegSound c hc T hvalid.1
    omega

/-- Honest composition polynomial respects `spec.maxDegree`
(`Completeness/Completeness_Algebra.thy`). -/
theorem natDegree_compositionPoly_le_maxDegree {T : F[X]} (hvalid : honestTraceValid spec T)
    (α : F) :
    (compositionPoly spec T α).natDegree ≤ spec.maxDegree := by
  unfold compositionPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_constraintQuotient_le spec hvalid (List.getElem_mem k.isLt)).trans
    (spec.hQuotBound _ (List.getElem_mem k.isLt))

theorem degree_compositionPoly_lt_compDim {T : F[X]} (hvalid : honestTraceValid spec T) (α : F) :
    (compositionPoly spec T α).degree < (2 ^ spec.compDegLog : ℕ) := by
  by_cases h0 : compositionPoly spec T α = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    exact_mod_cast lt_of_le_of_lt (natDegree_compositionPoly_le_maxDegree spec hvalid α)
      spec.hMaxDegLt

/-- Honest composition polynomial agrees pointwise on `evalDomain` with the verifier's AIR
composition check (`Completeness/Completeness_Algebra.thy`). -/
theorem eval_compositionPoly_eq_verifierAirRhs {T : F[X]} (hvalid : honestTraceValid spec T)
    (α : F) (i : Fin dom.evalLen) :
    (compositionPoly spec T α).eval (dom.evalDomain i) =
      verifierAirRhs spec α i (fun s ↦ T.eval (dom.evalDomain (dom.shiftedIdx i s.val))) := by
  unfold compositionPoly verifierAirRhs
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : spec.constraints[k] ∈ spec.constraints := List.getElem_mem k.isLt
  have hmul := congrArg (Polynomial.eval (dom.evalDomain i))
    (constraintQuotient_mul_vanishingPoly spec hvalid hc)
  rw [Polynomial.eval_mul] at hmul
  have hZne := eval_vanishingPoly_ne_zero dom (spec.hRootsLt _ hc) i
  have hqeval : (constraintQuotient dom spec.constraints[k] T).eval (dom.evalDomain i) =
      (constraintPoly dom spec.constraints[k] T).eval (dom.evalDomain i) /
        (vanishingPoly dom spec.constraints[k].rootIndices).eval (dom.evalDomain i) :=
    eq_div_of_mul_eq hZne hmul
  rw [Polynomial.eval_mul, Polynomial.eval_C, hqeval, eval_constraintPoly]
  have harg : (fun s : Fin numSteps ↦ T.eval (dom.g ^ s.val * dom.evalDomain i)) =
      (fun s : Fin numSteps ↦ T.eval (dom.evalDomain (dom.shiftedIdx i s.val))) :=
    funext fun s ↦ by rw [dom.g_pow_mul_evalDomain i s.val]
  rw [harg]

end CompletenessAlgebra

/-! ### Soundness algebra: bad-`α` randomization bound & AIR query disagreement bound -/

section SoundnessAlgebra

variable {F : Type} [Field F] {dom : StarkDomain F} {numSteps : ℕ}
  (spec : StarkSpec F dom numSteps)

/-- Cleared-denominator randomized constraint combination `∑ k, α ^ k * C_k(X) * W_k(X)`. -/
@[expose] noncomputable def clearedCompositionPoly (T : F[X]) (α : F) : F[X] :=
  ∑ k : Fin spec.constraints.length,
    Polynomial.C (α ^ k.val) * clearedConstraintPoly dom spec.constraints[k] T

/-- Set of bad composition challenges `α ∈ F` for which `allTraceVanishingPoly` divides
`clearedCompositionPoly spec T α` even when `T` is invalid. -/
noncomputable def badAlphaSet [Fintype F] (T : F[X]) : Finset F := by
  classical
  exact Finset.univ.filter fun α : F ↦
    allTraceVanishingPoly dom ∣ clearedCompositionPoly spec T α

private theorem finset_sum_modByMonic {ι : Type*} (s : Finset ι) (f : ι → F[X]) (q : F[X]) :
    (∑ i ∈ s, f i) %ₘ q = ∑ i ∈ s, (f i %ₘ q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_modByMonic]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

private theorem C_mul_modByMonic (a : F) (p : F[X]) {q : F[X]} (hq : q.Monic) :
    (Polynomial.C a * p) %ₘ q = Polynomial.C a * (p %ₘ q) := by
  have h1 : Polynomial.C a * p = Polynomial.C a * (p %ₘ q) + q * (Polynomial.C a * (p /ₘ q)) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div p q]
    ring
  have hzero : q * (Polynomial.C a * (p /ₘ q)) %ₘ q = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_right q _)
  rw [h1, Polynomial.add_modByMonic, hzero, add_zero]
  by_cases ha : a = 0
  · simp [ha]
  · refine (Polynomial.modByMonic_eq_self_iff hq).mpr ?_
    calc (Polynomial.C a * (p %ₘ q)).degree
        = (p %ₘ q).degree := Polynomial.degree_C_mul ha
      _ < q.degree := Polynomial.degree_modByMonic_lt p hq

/-- **Composition `α`-randomization cardinality bound** (`Soundness/Soundness_Core_Base.thy`,
Section 2.3 and Section 7.2): for any invalid low-degree trace polynomial `T`, at most
`spec.constraints.length - 1` challenges `α ∈ F` satisfy `allTraceVanishingPoly ∣ clearedComp`. -/
theorem card_badAlphaSet_le [Fintype F] {T : F[X]}
    (hdeg : T.degree < dom.traceLen) (hinvalid : ¬ honestTraceValid spec T) :
    (badAlphaSet spec T).card ≤ spec.constraints.length - 1 := by
  classical
  have hfail : ∃ k₀ : Fin spec.constraints.length,
      ∃ j₀ ∈ spec.constraints[k₀].rootIndices,
        (constraintPoly dom spec.constraints[k₀] T).eval (dom.g ^ j₀) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    refine hinvalid ⟨hdeg, fun c hc j hj ↦ ?_⟩
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hc
    exact hnone ⟨idx, hlt⟩ j hj
  rcases hfail with ⟨k₀, j₀, hj₀, hne₀⟩
  let Z : F[X] := allTraceVanishingPoly dom
  have hZmon : Z.Monic := allTraceVanishingPoly_monic dom
  let R : Fin spec.constraints.length → F[X] := fun k ↦
    clearedConstraintPoly dom spec.constraints[k] T %ₘ Z
  have hRk₀ : R k₀ ≠ 0 := by
    intro h0
    have hdvdZ : Z ∣ clearedConstraintPoly dom spec.constraints[k₀] T :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hZmon).mp h0
    have hc₀ : spec.constraints[k₀] ∈ spec.constraints := List.getElem_mem k₀.isLt
    have hfac := vanishingPoly_mul_cofactorPoly dom (spec.hRootsLt _ hc₀)
    rw [show Z = allTraceVanishingPoly dom from rfl, ← hfac] at hdvdZ
    unfold clearedConstraintPoly at hdvdZ
    have hdvdV : vanishingPoly dom spec.constraints[k₀].rootIndices ∣
        constraintPoly dom spec.constraints[k₀] T :=
      (mul_dvd_mul_iff_right (cofactorPoly_monic dom _).ne_zero).mp hdvdZ
    exact hne₀ ((vanishingPoly_dvd_iff dom (spec.hRootsLt _ hc₀) _).mp hdvdV j₀ hj₀)
  obtain ⟨d, hd_ne⟩ : ∃ d : ℕ, (R k₀).coeff d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hRk₀ (by ext n; simpa using hall n)
  let P : F[X] := ∑ k : Fin spec.constraints.length, Polynomial.monomial k.val ((R k).coeff d)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff k₀.val = (R k₀).coeff d := by
      simp [P, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj]
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hd_ne hcoeff.symm
  have hsub : badAlphaSet spec T ⊆ P.roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have hdvd : Z ∣ clearedCompositionPoly spec T α := by
      unfold badAlphaSet at hα
      exact (Finset.mem_filter.mp hα).2
    have hmod0 : clearedCompositionPoly spec T α %ₘ Z = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hZmon).mpr hdvd
    have hmod_eq : clearedCompositionPoly spec T α %ₘ Z =
        ∑ k : Fin spec.constraints.length, Polynomial.C (α ^ k.val) * R k := by
      unfold clearedCompositionPoly
      rw [finset_sum_modByMonic]
      refine Finset.sum_congr rfl fun k _ ↦ C_mul_modByMonic (α ^ k.val) _ hZmon
    rw [hmod_eq] at hmod0
    have hcoeff0 := congrArg (fun p : F[X] ↦ p.coeff d) hmod0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff0
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm _ (α ^ _)]
    exact hcoeff0
  calc (badAlphaSet spec T).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ spec.constraints.length - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt k.isLt)

theorem natDegree_clearedCompositionPoly_le {T : F[X]} (hdeg : T.degree < dom.traceLen) (α : F) :
    (clearedCompositionPoly spec T α).natDegree ≤ spec.maxDegree + dom.traceLen := by
  unfold clearedCompositionPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hc : spec.constraints[k] ∈ spec.constraints := List.getElem_mem k.isLt
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := spec.hDegSound _ hc T hdeg
  have h2 := natDegree_cofactorPoly dom (spec.hRootsLt _ hc)
  have h3 := List.toFinset_card_of_nodup (spec.hRootsNodup _ hc)
  have h4 := spec.hQuotBound _ hc
  have h5 : spec.constraints[k].rootIndices.length ≤ dom.traceLen := by
    rw [← h3]
    have hs : spec.constraints[k].rootIndices.toFinset ⊆ Finset.range dom.traceLen := fun j hj ↦
      Finset.mem_range.mpr (spec.hRootsLt _ hc j (List.mem_toFinset.mp hj))
    exact (Finset.card_le_card hs).trans (by simp)
  omega

/-- **AIR Query Disagreement Bound** (`Soundness/Soundness_Core_Base.thy: query_error_bound`,
Section 7.3 and Section 7.7): when `T` is invalid, `α ∉ badAlphaSet spec T`, `Q` has degree
`< 2 ^ compDegLog`, `f_T` is within distance `e_T` of `T`, and `f_C` is within distance `e_C` of
`Q`, at most `numSteps * e_T + e_C + (2 ^ compDegLog - 1) + traceLen` evaluation points pass the
verifier's AIR check. -/
theorem card_airPassingIndices_le [Fintype F] [DecidableEq F]
    {T Q : F[X]} {fT fC : Fin dom.evalLen → F} {α : F} {eT eC : ℕ}
    (hTdeg : T.degree < dom.traceLen)
    (hα : α ∉ badAlphaSet spec T)
    (hQdeg : Q.degree < (2 ^ spec.compDegLog : ℕ))
    (hfT : hammingDist fT (dom.evalTable T) ≤ eT)
    (hfC : hammingDist fC (dom.evalTable Q) ≤ eC) :
    (Finset.univ.filter fun i : Fin dom.evalLen ↦
      fC i = verifierAirRhs spec α i (fun s ↦ fT (dom.shiftedIdx i s.val))).card ≤
      numSteps * eT + eC + (2 ^ spec.compDegLog - 1) + dom.traceLen := by
  classical
  let Z : F[X] := allTraceVanishingPoly dom
  let P_lhs : F[X] := Q * Z
  let P_rhs : F[X] := clearedCompositionPoly spec T α
  have hne : P_lhs ≠ P_rhs := by
    intro heq
    have hdvd : Z ∣ P_rhs := ⟨Q, by rw [← heq, mul_comm]⟩
    exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩)
  have hD_lhs : P_lhs.natDegree ≤ (2 ^ spec.compDegLog - 1) + dom.traceLen := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hQn : Q.natDegree ≤ 2 ^ spec.compDegLog - 1 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have := (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr hQdeg
        omega
    rw [natDegree_allTraceVanishingPoly]
    omega
  have hD_rhs : P_rhs.natDegree ≤ (2 ^ spec.compDegLog - 1) + dom.traceLen := by
    have h1 : P_rhs.natDegree ≤ spec.maxDegree + dom.traceLen :=
      natDegree_clearedCompositionPoly_le spec hTdeg α
    have h2 := spec.hMaxDegLt
    omega
  let S_pass := Finset.univ.filter fun i : Fin dom.evalLen ↦
    fC i = verifierAirRhs spec α i (fun s ↦ fT (dom.shiftedIdx i s.val))
  let S_badT : Fin numSteps → Finset (Fin dom.evalLen) := fun s ↦
    Finset.univ.filter fun i : Fin dom.evalLen ↦
      fT (dom.shiftedIdx i s.val) ≠ T.eval (dom.evalDomain (dom.shiftedIdx i s.val))
  let S_badC : Finset (Fin dom.evalLen) :=
    Finset.univ.filter fun i : Fin dom.evalLen ↦ fC i ≠ Q.eval (dom.evalDomain i)
  let S_poly : Finset (Fin dom.evalLen) :=
    Finset.univ.filter fun i : Fin dom.evalLen ↦
      P_lhs.eval (dom.evalDomain i) = P_rhs.eval (dom.evalDomain i)
  have hcover : S_pass ⊆ (Finset.univ.biUnion S_badT) ∪ S_badC ∪ S_poly := by
    intro i hi
    by_cases hT : ∃ s : Fin numSteps, i ∈ S_badT s
    · rcases hT with ⟨s, hs⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hs⟩))
    · by_cases hC : i ∈ S_badC
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hC)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        push Not at hT
        have hTeq : ∀ s : Fin numSteps,
            fT (dom.shiftedIdx i s.val) = T.eval (dom.evalDomain (dom.shiftedIdx i s.val)) :=
          fun s ↦ by
            have := hT s
            simp only [S_badT, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
        have hCeq : fC i = Q.eval (dom.evalDomain i) := by
          simp only [S_badC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hC
          exact hC
        have hair : Q.eval (dom.evalDomain i) =
            verifierAirRhs spec α i (fun s ↦ T.eval (dom.evalDomain (dom.shiftedIdx i s.val))) := by
          have hp := (Finset.mem_filter.mp hi).2
          rw [hCeq] at hp
          simpa only [hTeq] using hp
        simp only [P_lhs, P_rhs, Polynomial.eval_mul, clearedCompositionPoly,
          Polynomial.eval_finsetSum, Polynomial.eval_C, clearedConstraintPoly]
        rw [hair, verifierAirRhs, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc : spec.constraints[k] ∈ spec.constraints := List.getElem_mem k.isLt
        have hfac := congrArg (Polynomial.eval (dom.evalDomain i))
          (vanishingPoly_mul_cofactorPoly dom (spec.hRootsLt _ hc))
        rw [Polynomial.eval_mul] at hfac
        have hZne := eval_vanishingPoly_ne_zero dom (spec.hRootsLt _ hc) i
        have hevalC : MvPolynomial.eval (fun s : Fin numSteps ↦
            T.eval (dom.evalDomain (dom.shiftedIdx i s.val))) spec.constraints[k].poly =
            (constraintPoly dom spec.constraints[k] T).eval (dom.evalDomain i) := by
          rw [eval_constraintPoly]
          have harg : (fun s : Fin numSteps ↦ T.eval (dom.evalDomain (dom.shiftedIdx i s.val))) =
              (fun s : Fin numSteps ↦ T.eval (dom.g ^ s.val * dom.evalDomain i)) :=
            funext fun s ↦ by rw [dom.g_pow_mul_evalDomain i s.val]
          rw [harg]
        rw [hevalC, show Z = allTraceVanishingPoly dom from rfl, ← hfac, mul_assoc]
        congr 1
        field_simp [hZne]
  have hbadT_card : ∀ s : Fin numSteps, (S_badT s).card ≤ eT := fun s ↦ by
    let e := Equiv.ofBijective (fun i : Fin dom.evalLen ↦ dom.shiftedIdx i s.val)
      (dom.shiftedIdx_bijective s.val)
    have hcard_eq : (S_badT s).card = hammingDist fT (dom.evalTable T) := by
      unfold hammingDist S_badT StarkDomain.evalTable
      refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hshift : dom.shiftedIdx (e.symm j) s.val = j := e.apply_symm_apply j
        rw [hshift]
        exact (Finset.mem_filter.mp hj).2
    exact hcard_eq ▸ hfT
  have hbadC_card : S_badC.card ≤ eC := hfC
  have hpoly_card : S_poly.card ≤ (2 ^ spec.compDegLog - 1) + dom.traceLen :=
    card_filter_eval_eq_eval_le dom.evalDomain_injective hD_lhs hD_rhs hne
  calc S_pass.card
      ≤ ((Finset.univ.biUnion S_badT) ∪ S_badC ∪ S_poly).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ.biUnion S_badT).card + S_badC.card + S_poly.card := by
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (∑ s : Fin numSteps, (S_badT s).card) + eC + ((2 ^ spec.compDegLog - 1) + dom.traceLen) :=
        Nat.add_le_add (Nat.add_le_add Finset.card_biUnion_le hbadC_card) hpoly_card
    _ ≤ (∑ _s : Fin numSteps, eT) + eC + ((2 ^ spec.compDegLog - 1) + dom.traceLen) :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum fun s _ ↦ hbadT_card s) _) _
    _ = numSteps * eT + eC + (2 ^ spec.compDegLog - 1) + dom.traceLen := by
        simp [Nat.add_assoc]

end SoundnessAlgebra

/-! ### Canonical `Cslib.Crypto.Protocols.FRI.FRIParams` bridges -/

section FRIBridges

variable {F : Type} [Field F]

/-- Binary 2-to-1 `Cslib.Crypto.Protocols.FRI.FRIParams` for Trace FRI (folding from degree
`< traceLen = 2 ^ logTraceLen` down to constant functions `kFinal = 1`). -/
@[expose] def traceFRIParams (dom : StarkDomain F) (numQueries : ℕ) : FRIParams F where
  d := dom.logEvalLen
  m := dom.logTraceLen
  kFinal := 1
  q := numQueries
  g := dom.shift
  ω := dom.h
  hm := dom.hLogLe
  hkPos := le_rfl
  hkLe := Nat.one_le_two_pow
  hg := dom.hShiftNe
  h2 := dom.h2
  hω := dom.isPrimitiveRoot_h

/-- Binary 2-to-1 `Cslib.Crypto.Protocols.FRI.FRIParams` for Composition FRI (folding from degree
`< 2 ^ compDegLog` down to constant functions `kFinal = 1`). -/
@[expose] def compFRIParams {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (numQueries : ℕ) : FRIParams F where
  d := dom.logEvalLen
  m := spec.compDegLog
  kFinal := 1
  q := numQueries
  g := dom.shift
  ω := dom.h
  hm := spec.hCompLogLe
  hkPos := le_rfl
  hkLe := Nat.one_le_two_pow
  hg := dom.hShiftNe
  h2 := dom.h2
  hω := dom.isPrimitiveRoot_h

theorem traceFRIParams_d (dom : StarkDomain F) (numQueries : ℕ) :
    (traceFRIParams dom numQueries).d = dom.logEvalLen := rfl

theorem traceFRIParams_m (dom : StarkDomain F) (numQueries : ℕ) :
    (traceFRIParams dom numQueries).m = dom.logTraceLen := rfl

theorem traceFRIParams_friDim_zero (dom : StarkDomain F) (numQueries : ℕ) :
    (traceFRIParams dom numQueries).dim 0 = dom.traceLen := by
  simp [traceFRIParams, FRIParams.dim, StarkDomain.traceLen]

theorem traceFRIParams_eval_zero (dom : StarkDomain F) (numQueries : ℕ)
    (i : Fin (2 ^ dom.logEvalLen)) :
    (traceFRIParams dom numQueries).eval 0 i = dom.evalDomain i := by
  simp [traceFRIParams, FRIParams.eval, cosetEval, cosetPoint, StarkDomain.evalDomain,
    StarkDomain.evalLen]

theorem compFRIParams_d {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (numQueries : ℕ) :
    (compFRIParams spec numQueries).d = dom.logEvalLen := rfl

theorem compFRIParams_m {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (numQueries : ℕ) :
    (compFRIParams spec numQueries).m = spec.compDegLog := rfl

theorem compFRIParams_friDim_zero {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (numQueries : ℕ) :
    (compFRIParams spec numQueries).dim 0 = 2 ^ spec.compDegLog := by
  simp [compFRIParams, FRIParams.dim]

theorem compFRIParams_eval_zero {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (numQueries : ℕ)
    (i : Fin (2 ^ dom.logEvalLen)) :
    (compFRIParams spec numQueries).eval 0 i = dom.evalDomain i := by
  simp [compFRIParams, FRIParams.eval, cosetEval, cosetPoint, StarkDomain.evalDomain,
    StarkDomain.evalLen]

theorem traceFRIParams_dim_zero (dom : StarkDomain F) (numQueries : ℕ) :
    (traceFRIParams dom numQueries).toSmooth.dim 0 = dom.traceLen := by
  rw [(traceFRIParams dom numQueries).toSmooth_dim (Nat.zero_le _)]
  simp [traceFRIParams, FRIParams.dim, StarkDomain.traceLen]

theorem compFRIParams_dim_zero {dom : StarkDomain F} {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (numQueries : ℕ) :
    (compFRIParams spec numQueries).toSmooth.dim 0 = 2 ^ spec.compDegLog := by
  rw [(compFRIParams spec numQueries).toSmooth_dim (Nat.zero_le _)]
  simp [compFRIParams, FRIParams.dim]

end FRIBridges

end Papers.arxiv_2608_01965
