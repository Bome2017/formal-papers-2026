module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2607_01340.Attacks

import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_01340.Binomial
import Papers.arxiv_2607_01340.Defs

/-!
# Counterexamples and Non-Vacuity Witnesses for Section 2 Attack Propositions

Concrete 0-`sorry` counterexamples (satisfying all standing hypotheses of Section 2) and
non-degenerate joint-hypothesis witnesses for the cited `[BDM:2025:GARB]` propositions in
Section 2 (`main.tex:406-586`) of Blanco-Chacón, Martín Sánchez-Ledesma, and Durán Díaz,
*Extensions of root-based attacks against PLWE via isomorphisms of rings* (`arXiv:2607.01340`).

## Main results

* `Papers.arxiv_2607_01340.counterexample_extended_ssa_uniform_literal`: concrete disproof of
  the unguarded literal Part 2 of Proposition `Extended_SSA_Success` (`main.tex:416-420`) on
  $q = 3$, $f(x) = x^2 + 2$, $\Sigma = \{0, 1\}$, $M = M_0 = T = 1$ ($1/9 < 2/3$).
* `Papers.arxiv_2607_01340.counterexample_extended_sva_uniform_literal`: concrete disproof of
  the unguarded literal Part 2 of Proposition `Extended_SVA_Success` (`main.tex:513-517`) on
  $q = 5$, $f(x) = x^2 + 4$, $M = M_0 = T = 1$ ($2/25 < 3/5$).
* `Papers.arxiv_2607_01340.counterexample_usva_actual_samples`: concrete disproof of both
  literal equalities of Proposition `USVA_Success` (`main.tex:565-586`) on actual samples in
  $R_{5,0} \times R_5$ for $q = 5$, $f(x) = x^2 + 4$, $\ell = 1$, $\delta = 1/5$, $T = 4$
  (uniform: $22/25 \ne 2072/3125$; PLWE: $7/50 \ne 2322/6250$).
* `Papers.arxiv_2607_01340.witness_section2_repaired_bounds`: non-degenerate joint-hypothesis
  witness on $q = 5$, $f(x) = x^2 + 4$, $M_0 = 5$ verifying that the repaired side condition
  $(q + 1)(|S_q|/q)^{M_0} \le 1$ is satisfied ($1458/3125 \le 1$) alongside all Section 2
  standing hypotheses.
* `Papers.arxiv_2607_01340.witness_section2_plwe_success_hypotheses`: joint witness of a
  non-degenerate error distribution $\chi$ and lookup table satisfying `hTable`, `hS`, `hΦ`,
  `table.card < q`, and the repaired small-table bound simultaneously.
-/

open scoped Polynomial BigOperators

public section

namespace Papers.arxiv_2607_01340

private theorem irreducible_int_X_sq_add_pos (c : ℤ) (hc : 0 < c) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C c : ℤ[X]) := by
  set f : ℤ[X] := Polynomial.X ^ 2 + Polynomial.C c
  have hmon : f.Monic := by
    have h := Polynomial.monic_X_pow_add_C c (by decide : 2 ≠ 0)
    simpa [f] using h
  have hdeg : f.natDegree = 2 := by
    simp only [f]
    compute_degree!
  have hfne : f ≠ 0 := hmon.ne_zero
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h ↦ hfne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hfne (by rw [hab, h, mul_zero])
  have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha_deg : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
    have hlc : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha_deg]
    rw [hlc]
    exact (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlead⟩).map Polynomial.C
  · by_cases hb_deg : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
      have hlc : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb_deg]
      rw [hlc]
      have hlead' : b.leadingCoeff * a.leadingCoeff = 1 := by linarith
      exact (isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, hlead'⟩).map Polynomial.C
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
        have hsum_a := Polynomial.as_sum_range_C_mul_X_pow a
        rw [ha1, Finset.sum_range_succ, Finset.sum_range_one] at hsum_a
        simpa [add_comm] using hsum_a
      have hl_sq : a.coeff 1 * a.coeff 1 = 1 := by
        have hlu : IsUnit (a.coeff 1) := by
          have hlc : a.coeff 1 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha1]
          rw [hlc]
          exact isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlead⟩
        rcases Int.isUnit_iff.mp hlu with h1 | hm1
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      let r : ℤ := -(a.coeff 1 * a.coeff 0)
      have har : a.eval r = 0 := by
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r]
        calc
          a.coeff 1 * -(a.coeff 1 * a.coeff 0) + a.coeff 0
            = (1 - a.coeff 1 * a.coeff 1) * a.coeff 0 := by ring
          _ = 0 := by rw [hl_sq]; ring
      have hfr : f.eval r = 0 := by
        rw [hab, Polynomial.eval_mul, har, zero_mul]
      simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hfr
      nlinarith [sq_nonneg r]

private theorem smallValuesInterval_five :
    smallValuesInterval 5 = ({0, 1, 4} : Finset (ZMod 5)) := by
  ext x
  rw [mem_smallValuesInterval_int_iff]
  revert x
  decide

private theorem evalQuotHom_base_surjective {q : ℕ} [Fact (Nat.Prime q)]
    (f : (ZMod q)[X]) (α : ZMod q) (hα : Polynomial.aeval α f = 0) :
    Function.Surjective (evalQuotHom f α hα) := by
  intro c
  refine ⟨Ideal.Quotient.mk _ (Polynomial.C c), ?_⟩
  simp [evalQuotHom_mk]

private theorem evalBaseSubring_base_eq_top {q : ℕ} [Fact (Nat.Prime q)]
    (f : (ZMod q)[X]) (α : ZMod q) (hα : Polynomial.aeval α f = 0) :
    evalBaseSubring f α hα = ⊤ := by
  ext x
  simp only [Subring.mem_top, iff_true, mem_evalBaseSubring_iff]
  exact ⟨evalQuotHom f α hα x, rfl⟩

private theorem evalBaseVal_base {q : ℕ} [Fact (Nat.Prime q)]
    (f : (ZMod q)[X]) (α : ZMod q) (hα : Polynomial.aeval α f = 0)
    (a : evalBaseSubring f α hα) :
    evalBaseVal f α hα a = evalQuotHom f α hα a.1 :=
  (evalBaseVal_spec f α hα a).symm

private theorem candidateEvalError_base_one {q : ℕ} [Fact (Nat.Prime q)]
    (f : (ZMod q)[X]) (α : ZMod q) (hα : Polynomial.aeval α f = 0)
    (sample : evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))
    (g : ZMod q) :
    candidateEvalError f α hα 1 sample g =
      evalQuotHom f α hα sample.2 - evalQuotHom f α hα sample.1.1 * g := by
  simp only [candidateEvalError_apply, evalBaseVal_base, Nat.cast_one, inv_one, one_mul,
    Algebra.trace_self, LinearMap.id_coe, id_eq]

private theorem evalPair_uniform_pushforward {q : ℕ} [Fact (Nat.Prime q)]
    (f : (ZMod q)[X]) (α : ZMod q) (hα : Polynomial.aeval α f = 0)
    [Fintype ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))]
    [Fintype (evalBaseSubring f α hα)] :
    (Cslib.Probability.PMF.uniformOfFintype
      (evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])))).map
        (fun sample ↦ (evalQuotHom f α hα sample.1.1, evalQuotHom f α hα sample.2)) =
      Cslib.Probability.PMF.uniformOfFintype (ZMod q × ZMod q) := by
  let h1 : evalBaseSubring f α hα →+ ZMod q :=
    (evalQuotHom f α hα).toAddMonoidHom.comp (evalBaseSubring f α hα).subtype.toAddMonoidHom
  have h1_surj : Function.Surjective h1 := fun c ↦ by
    refine ⟨⟨Ideal.Quotient.mk _ (Polynomial.C c), ?_⟩, ?_⟩
    · rw [evalBaseSubring_base_eq_top]; trivial
    · simp [h1, evalQuotHom_mk]
  let h2 : ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →+ ZMod q :=
    (evalQuotHom f α hα).toAddMonoidHom
  have h2_surj : Function.Surjective h2 := evalQuotHom_base_surjective f α hα
  let hpair : (evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) →+
      (ZMod q × ZMod q) := AddMonoidHom.prodMap h1 h2
  have hpair_surj : Function.Surjective hpair := h1_surj.prodMap h2_surj
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom hpair hpair_surj

private theorem single_sample_extended_ssa_uniform_iff {q : ℕ} [Fact (Nat.Prime q)]
    (f : (ZMod q)[X]) (α : ZMod q) (hα : Polynomial.aeval α f = 0)
    (table : Finset (ZMod q))
    (S : Fin 1 → evalBaseSubring f α hα × ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X]))) :
    extendedSmallSetAttack f α hα 1 table 1 1 1 S = .uniform ↔
      ∀ g : ZMod q, evalQuotHom f α hα (S 0).2 - evalQuotHom f α hα (S 0).1.1 * g ∉ table := by
  rw [extendedSmallSetAttack_eq_uniform_iff]
  constructor
  · intro hlt
    have hnot : ¬ (smallSetAttack f α hα 1 table (extractBlocks 1 1 S 0) ≠ .notPlwe) := by
      intro hne
      have hmem : (0 : Fin (1 / 1)) ∈ Finset.univ.filter fun j : Fin (1 / 1) ↦
          smallSetAttack f α hα 1 table (extractBlocks 1 1 S j) ≠ .notPlwe :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin (1 / 1) ↦
          smallSetAttack f α hα 1 table (extractBlocks 1 1 S j) ≠ .notPlwe).card :=
        Finset.card_pos.mpr ⟨0, hmem⟩
      omega
    rw [smallSetAttack_ne_notPlwe_iff, Finset.not_nonempty_iff_eq_empty] at hnot
    intro g hmem
    have hg : g ∈ smallSetCandidates f α hα 1 table (extractBlocks 1 1 S 0) := by
      rw [mem_smallSetCandidates_iff]
      intro i
      fin_cases i
      simpa [extractBlocks_apply, candidateEvalError_base_one] using hmem
    rw [hnot] at hg
    exact (Finset.notMem_empty g hg).elim
  · intro hall
    by_contra hge
    push Not at hge
    have hpos : 0 < (Finset.univ.filter fun j : Fin (1 / 1) ↦
        smallSetAttack f α hα 1 table (extractBlocks 1 1 S j) ≠ .notPlwe).card := by
      omega
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    have hj0 : j = 0 := Fin.ext (by have := j.2; omega)
    subst hj0
    have hne := (Finset.mem_filter.mp hj).2
    rw [smallSetAttack_ne_notPlwe_iff] at hne
    rcases hne with ⟨g, hg⟩
    rw [mem_smallSetCandidates_iff] at hg
    have hg0 := hg 0
    exact hall g (by simpa [extractBlocks_apply, candidateEvalError_base_one] using hg0)

private theorem isIdealFactor_X_sq_add_two_mod3 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    IsIdealFactor (Polynomial.X ^ 2 + Polynomial.C 2 : ℤ[X]) 1 (1 : ZMod 3) := by
  intro _
  rw [isIdealFactor_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hd : (Polynomial.X ^ 2 + Polynomial.C 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    omega
  · simpa [pow_one] using Polynomial.irreducible_X_sub_C (1 : ZMod 3)
  · refine ⟨Polynomial.X + 1, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_ofNat, pow_one, Polynomial.C_1]
    have h2 : Polynomial.C (2 : ZMod 3) = -1 := by
      rw [← Polynomial.C_1, ← Polynomial.C_neg]
      exact congrArg Polynomial.C (ZMod.val_injective 3 rfl)
    rw [h2]
    ring

private theorem isIdealFactor_X_sq_add_four_mod5 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsIdealFactor (Polynomial.X ^ 2 + Polynomial.C 4 : ℤ[X]) 1 (1 : ZMod 5) := by
  intro _
  rw [isIdealFactor_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have hd : (Polynomial.X ^ 2 + Polynomial.C 4 : ℤ[X]).natDegree = 2 := by compute_degree!
    omega
  · simpa [pow_one] using Polynomial.irreducible_X_sub_C (1 : ZMod 5)
  · refine ⟨Polynomial.X + 1, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_ofNat, pow_one, Polynomial.C_1]
    have h4 : Polynomial.C (4 : ZMod 5) = -1 := by
      rw [← Polynomial.C_1, ← Polynomial.C_neg]
      exact congrArg Polynomial.C (ZMod.val_injective 5 rfl)
    rw [h4]
    ring

/-- Counterexample to the unguarded literal Part 2 of Proposition `Extended_SSA_Success`
(`main.tex:416-420`, `arXiv:2607.01340`): for $q = 3$, $f(x) = x^2 + 2 \in \mathbb{Z}[x]$ (monic,
irreducible over $\mathbb{Z}$, with $1$-ideal factor $x - 1$ mod $3$), `table = {0, 1}`
($|\mathrm{table}| = 2 < 3$), and $M = M_0 = T = 1$, the actual probability that Algorithm 2
returns `UNIFORM` on a uniform sample is $1/9$, strictly below the literal claimed bound
$F(0, 1, 1 - (2/3)^1) = 2/3$. -/
public theorem counterexample_extended_ssa_uniform_literal :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let fZ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.C 2
    let fq : (ZMod 3)[X] := fZ.map (Int.castRingHom (ZMod 3))
    have hα : Polynomial.aeval (1 : ZMod 3) fq = 0 := by
      simp only [fq, fZ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Int.coe_castRingHom, Int.cast_ofNat, map_add, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, one_pow]
      exact ZMod.val_injective 3 rfl
    have hfne : fq ≠ 0 := by
      intro h0
      have h2 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 2) h0
      simp [fq, fZ] at h2
    have _ : Finite ((ZMod 3)[X] ⧸ Ideal.span ({fq} : Set (ZMod 3)[X])) :=
      finite_polyQuot_of_ne_zero hfne
    let _ : Fintype ((ZMod 3)[X] ⧸ Ideal.span ({fq} : Set (ZMod 3)[X])) :=
      Fintype.ofFinite _
    let _ : Fintype (evalBaseSubring fq (1 : ZMod 3) hα) :=
      Fintype.ofFinite _
    let table : Finset (ZMod 3) := {0, 1}
    fZ.Monic ∧ Irreducible fZ ∧ IsIdealFactor fZ 1 (1 : ZMod 3) ∧ table.card < 3 ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring fq (1 : ZMod 3) hα ×
              ((ZMod 3)[X] ⧸ Ideal.span ({fq} : Set (ZMod 3)[X]))))).toOuterMeasure
        {S | extendedSmallSetAttack fq (1 : ZMod 3) hα 1 table 1 1 1 S = .uniform}).toReal =
        1 / 9 ∧
      (1 : ℝ) / 9 < binomCdf ((1 : ℤ) - 1) (1 / 1) (1 - ((table.card : ℝ) / 3) ^ 1) := by
  intro _ fZ fq hα hfne _ _ _ table
  have hmon : fZ.Monic := by
    have h := Polynomial.monic_X_pow_add_C (2 : ℤ) (by decide : 2 ≠ 0)
    simpa [fZ] using h
  have hirr : Irreducible fZ := irreducible_int_X_sq_add_pos 2 (by decide)
  have hid : IsIdealFactor fZ 1 (1 : ZMod 3) := isIdealFactor_X_sq_add_two_mod3
  have hcardTable : table.card = 2 := by decide
  have hprob : ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
      Cslib.Probability.PMF.uniformOfFintype
        (evalBaseSubring fq (1 : ZMod 3) hα ×
          ((ZMod 3)[X] ⧸ Ideal.span ({fq} : Set (ZMod 3)[X]))))).toOuterMeasure
      {S | extendedSmallSetAttack fq (1 : ZMod 3) hα 1 table 1 1 1 S = .uniform}).toReal =
      1 / 9 := by
    let μ := Cslib.Probability.PMF.uniformOfFintype
      (evalBaseSubring fq (1 : ZMod 3) hα × ((ZMod 3)[X] ⧸ Ideal.span ({fq} : Set (ZMod 3)[X])))
    have hproj : (Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μ)).map (fun S ↦ S 0) = μ :=
      Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 1 ↦ μ) 0
    let ev : evalBaseSubring fq (1 : ZMod 3) hα ×
        ((ZMod 3)[X] ⧸ Ideal.span ({fq} : Set (ZMod 3)[X])) → ZMod 3 × ZMod 3 :=
      fun sample ↦ (evalQuotHom fq (1 : ZMod 3) hα sample.1.1,
        evalQuotHom fq (1 : ZMod 3) hα sample.2)
    have hset : {S : Fin 1 → _ |
          extendedSmallSetAttack fq (1 : ZMod 3) hα 1 table 1 1 1 S = .uniform} =
        (ev ∘ fun S ↦ S 0) ⁻¹' {p : ZMod 3 × ZMod 3 | ∀ g : ZMod 3, p.2 - p.1 * g ∉ table} := by
      ext S
      exact single_sample_extended_ssa_uniform_iff fq (1 : ZMod 3) hα table S
    rw [hset, ← toOuterMeasure_map_toReal, ← PMF.map_comp, hproj,
      evalPair_uniform_pushforward fq (1 : ZMod 3) hα,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hfilt : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦
        ∀ g : ZMod 3, p.2 - p.1 * g ∉ table).card = 1 := by
      decide
    simp only [Set.mem_ofPred_eq, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
      ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, hfilt]
    norm_num
  refine ⟨hmon, hirr, hid, by omega, hprob, ?_⟩
  rw [hcardTable, binomCdf_of_nonneg (by omega)]
  simp only [Nat.div_self (by decide : 0 < 1), Int.sub_self, Int.toNat_zero, zero_add,
    Finset.sum_range_one, binomPmf_eq, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Nat.sub_zero, pow_one]
  norm_num

/-- The monic $\mathbb{Z}$-irreducible polynomial $x^2 + 4$ used in the $q = 5$ counterexamples
and non-vacuity witness for Section 2. -/
@[nolint defsWithUnderscore]
public noncomputable def witnessPolyMod5Int : ℤ[X] := Polynomial.X ^ 2 + Polynomial.C 4

/-- Reduction of `witnessPolyMod5Int` modulo $5$: $(x^2 + 4) \bmod 5 = (x - 1)(x + 1)$. -/
@[nolint defsWithUnderscore]
public noncomputable def witnessPolyMod5 : (ZMod 5)[X] :=
  witnessPolyMod5Int.map (Int.castRingHom (ZMod 5))

/-- Root verification: `1` is a root of `witnessPolyMod5` in $\mathbb{F}_5$. -/
public theorem witnessPolyMod5_aeval_one :
    Polynomial.aeval (1 : ZMod 5) witnessPolyMod5 = 0 := by
  simp only [witnessPolyMod5, witnessPolyMod5Int, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_ofNat, map_add, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, one_pow]
  exact ZMod.val_injective 5 rfl

/-- Nonzeroness of `witnessPolyMod5` over $\mathbb{F}_5$. -/
public theorem witnessPolyMod5_ne_zero : witnessPolyMod5 ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 2) h0
  simp only [witnessPolyMod5, witnessPolyMod5Int, Polynomial.coeff_map, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C_succ, add_zero, map_one,
    Polynomial.coeff_zero] at h2
  have hv := congrArg ZMod.val h2
  change (1 : ℕ) = 0 at hv
  omega

private theorem witnessPolyMod5Int_standing :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    witnessPolyMod5Int.Monic ∧ Irreducible witnessPolyMod5Int ∧
      IsIdealFactor witnessPolyMod5Int 1 (1 : ZMod 5) := by
  intro _
  refine ⟨?_, irreducible_int_X_sq_add_pos 4 (by decide), isIdealFactor_X_sq_add_four_mod5⟩
  have h := Polynomial.monic_X_pow_add_C (4 : ℤ) (by decide : 2 ≠ 0)
  simpa [witnessPolyMod5Int] using h

/-- Counterexample to the unguarded literal Part 2 of Proposition `Extended_SVA_Success`
(`main.tex:513-517`, `arXiv:2607.01340`): for $q = 5$, $f(x) = x^2 + 4 \in \mathbb{Z}[x]$ (monic,
irreducible over $\mathbb{Z}$, with $1$-ideal factor $x - 1$ mod $5$) and $M = M_0 = T = 1$,
$|S_5| / 5 = 3/5 = \frac{1}{2} + \frac{1}{10}$, yet the actual probability that Algorithm 4 returns
`UNIFORM` on a uniform sample is $2/25$, strictly below $F(0, 1, 1 - 3/5) = 3/5$. -/
public theorem counterexample_extended_sva_uniform_literal :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have _ : Finite ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      finite_polyQuot_of_ne_zero witnessPolyMod5_ne_zero
    let _ : Fintype ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      Fintype.ofFinite _
    let _ : Fintype (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one) :=
      Fintype.ofFinite _
    witnessPolyMod5Int.Monic ∧ Irreducible witnessPolyMod5Int ∧
      IsIdealFactor witnessPolyMod5Int 1 (1 : ZMod 5) ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
              ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X]))))).toOuterMeasure
        {S | extendedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
          1 1 1 1 S = .uniform}).toReal = 2 / 25 ∧
      (2 : ℝ) / 25 < binomCdf ((1 : ℤ) - 1) (1 / 1) (1 - ((1 : ℝ) / 2 + 1 / (2 * 5)) ^ 1) := by
  intro _ _ _ _
  rcases witnessPolyMod5Int_standing with ⟨hmon, hirr, hid⟩
  have hprob : ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
      Cslib.Probability.PMF.uniformOfFintype
        (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
          ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X]))))).toOuterMeasure
      {S | extendedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
        1 1 1 1 S = .uniform}).toReal = 2 / 25 := by
    let μ := Cslib.Probability.PMF.uniformOfFintype
      (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
        ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])))
    have hproj : (Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μ)).map (fun S ↦ S 0) = μ :=
      Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 1 ↦ μ) 0
    let ev : evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
        ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) → ZMod 5 × ZMod 5 :=
      fun sample ↦ (evalQuotHom witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one sample.1.1,
        evalQuotHom witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one sample.2)
    have hset : {S : Fin 1 → _ |
          extendedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
            1 1 1 1 S = .uniform} =
        (ev ∘ fun S ↦ S 0) ⁻¹'
          {p : ZMod 5 × ZMod 5 | ∀ g : ZMod 5, p.2 - p.1 * g ∉ smallValuesInterval 5} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
        extendedSmallValuesAttack_eq_extendedSmallSetAttack]
      exact single_sample_extended_ssa_uniform_iff witnessPolyMod5 (1 : ZMod 5)
        witnessPolyMod5_aeval_one (smallValuesInterval 5) S
    rw [hset, ← toOuterMeasure_map_toReal, ← PMF.map_comp, hproj,
      evalPair_uniform_pushforward witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hfilt : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 ↦
        ∀ g : ZMod 5, p.2 - p.1 * g ∉ smallValuesInterval 5).card = 2 := by
      rw [smallValuesInterval_five]
      decide
    simp only [Set.mem_ofPred_eq, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
      ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, hfilt]
    norm_num
  refine ⟨hmon, hirr, hid, hprob, ?_⟩
  rw [binomCdf_of_nonneg (by omega)]
  simp only [Nat.div_self (by decide : 0 < 1), Int.sub_self, Int.toNat_zero, zero_add,
    Finset.sum_range_one, binomPmf_eq, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Nat.sub_zero, pow_one]
  norm_num

/-- Counterexample to BOTH literal equalities of Proposition `USVA_Success` (`main.tex:565-586`,
`arXiv:2607.01340`) when evaluated on actual samples in $R_{q,0} \times R_q$: for $q = 5$,
$f(x) = x^2 + 4 \in \mathbb{Z}[x]$ ($1$-ideal factor $x - 1$), $\ell = 1$, $\delta = 1/5$, and
Algorithm 5's threshold $T = \lceil \frac{1}{2}(5 + 2/5 + 4/5) \rceil = 4$:
1. On a uniform sample in $R_{5,0} \times R_5$, Algorithm 5 returns `UNIFORM` with probability
   $22/25 \ne 2072/3125 = F(3, 5, 3/5)$.
2. On a PLWE sample with error distribution $\chi$ satisfying
   $\mathrm{P}(\Phi_1(e) \in S_5) = \frac{1}{2} + \frac{1}{5} = \frac{7}{10}$, Algorithm 5
   returns `PLWE` with probability $7/50 \ne 2322/6250$, the claimed closed-form sum. -/
public theorem counterexample_usva_actual_samples :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have _ : Finite ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      finite_polyQuot_of_ne_zero witnessPolyMod5_ne_zero
    let _ : Fintype ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      Fintype.ofFinite _
    let _ : Fintype (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one) :=
      Fintype.ofFinite _
    let χ : PMF ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      (bernoulliPMF ((7 : ℝ) / 10) (by norm_num) (by norm_num)).map fun b ↦
        if b then 0 else Ideal.Quotient.mk _ (Polynomial.C (2 : ZMod 5))
    witnessPolyMod5Int.Monic ∧ Irreducible witnessPolyMod5Int ∧
      IsIdealFactor witnessPolyMod5Int 1 (1 : ZMod 5) ∧
      (χ.toOuterMeasure {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1
        e ∈ smallValuesInterval 5}).toReal = (1 : ℝ) / 2 + 1 / 5 ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
          Cslib.Probability.PMF.uniformOfFintype
            (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
              ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X]))))).toOuterMeasure
        {S | unboundedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
          1 1 4 S = .uniform}).toReal = 22 / 25 ∧
      (22 : ℝ) / 25 ≠ binomCdf ((4 : ℤ) - 1) (1 * 5) ((1 : ℝ) / 2 + 1 / (2 * 5)) ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
          restrictedPlweDistribution witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
            0 χ)).toOuterMeasure
        {S | unboundedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
          1 1 4 S = .plwe}).toReal = 7 / 50 ∧
      (7 : ℝ) / 50 ≠ ∑ i ∈ Finset.range (1 + 1),
        (1 - binomCdf ((4 : ℤ) - (i : ℤ) - 1) (1 * (5 - 1)) ((1 : ℝ) / 2 + 1 / (2 * 5))) *
          binomPmf 1 ((1 : ℝ) / 2 + 1 / 5) i := by
  intro _ _ _ _ χ
  rcases witnessPolyMod5Int_standing with ⟨hmon, hirr, hid⟩
  have h0S : (0 : ZMod 5) ∈ smallValuesInterval 5 := by rw [smallValuesInterval_five]; decide
  have h2S : (2 : ZMod 5) ∉ smallValuesInterval 5 := by rw [smallValuesInterval_five]; decide
  have hχ_prob : (χ.toOuterMeasure
      {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 e ∈
        smallValuesInterval 5}).toReal = (1 : ℝ) / 2 + 1 / 5 := by
    rw [toOuterMeasure_map_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hmem : ∀ b : Bool,
        ((if b then (0 : (ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X]))
          else Ideal.Quotient.mk _ (Polynomial.C (2 : ZMod 5))) ∈
          {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 e ∈
            smallValuesInterval 5}) ↔ b = true := by
      intro b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, iff_false, Set.mem_ofPred_eq,
          traceEvalMap_apply, Nat.cast_one, inv_one, one_mul, Algebra.trace_self,
          LinearMap.id_coe, id_eq, evalQuotHom_mk, Polynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact h2S
      | true =>
        simp only [↓reduceIte, iff_true, Set.mem_ofPred_eq, map_zero]
        exact h0S
    simp only [Set.mem_preimage, hmem, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
    rw [bernoulliPMF_apply_true]
    norm_num
  let ev : evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
      ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) → ZMod 5 × ZMod 5 :=
    fun sample ↦ (evalQuotHom witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one sample.1.1,
      evalQuotHom witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one sample.2)
  have hcount_eq : ∀ S : Fin 1 →
      evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
        ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])),
      usvaCount witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 1 S =
        (Finset.univ.filter fun g : ZMod 5 ↦
          (ev (S 0)).2 - (ev (S 0)).1 * g ∈ smallValuesInterval 5).card := by
    intro S
    rw [usvaCount_eq_card]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨g, i⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [ev, candidateEvalError_base_one] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext h (Subsingleton.elim _ _)
    · intro g hg
      refine ⟨(g, 0), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simpa [ev, candidateEvalError_base_one] using hg
  have hunif_prob : ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
      Cslib.Probability.PMF.uniformOfFintype
        (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
          ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X]))))).toOuterMeasure
      {S | unboundedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
        1 1 4 S = .uniform}).toReal = 22 / 25 := by
    let μ := Cslib.Probability.PMF.uniformOfFintype
      (evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one ×
        ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])))
    have hproj : (Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μ)).map (fun S ↦ S 0) = μ :=
      Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 1 ↦ μ) 0
    have hset : {S : Fin 1 → _ |
          unboundedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
            1 1 4 S = .uniform} =
        (ev ∘ fun S ↦ S 0) ⁻¹' {p : ZMod 5 × ZMod 5 |
          (Finset.univ.filter fun g : ZMod 5 ↦
            p.2 - p.1 * g ∈ smallValuesInterval 5).card < 4} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
        unboundedSmallValuesAttack_eq_uniform_iff, hcount_eq]
    rw [hset, ← toOuterMeasure_map_toReal, ← PMF.map_comp, hproj,
      evalPair_uniform_pushforward witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hfilt : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 ↦
        (Finset.univ.filter fun g : ZMod 5 ↦ p.2 - p.1 * g ∈ smallValuesInterval 5).card < 4).card =
        22 := by
      rw [smallValuesInterval_five]
      decide
    simp only [Set.mem_ofPred_eq, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
      ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, hfilt]
    norm_num
  have hplwe_prob : ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦
      restrictedPlweDistribution witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
        0 χ)).toOuterMeasure
      {S | unboundedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
        1 1 4 S = .plwe}).toReal = 7 / 50 := by
    let μP := restrictedPlweDistribution witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 0 χ
    have hproj : (Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μP)).map (fun S ↦ S 0) = μP :=
      Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 1 ↦ μP) 0
    have hset : {S : Fin 1 → _ |
          unboundedSmallValuesAttack witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one
            1 1 4 S = .plwe} =
        (ev ∘ fun S ↦ S 0) ⁻¹' {p : ZMod 5 × ZMod 5 |
          4 ≤ (Finset.univ.filter fun g : ZMod 5 ↦
            p.2 - p.1 * g ∈ smallValuesInterval 5).card} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
        unboundedSmallValuesAttack_eq_plwe_iff, hcount_eq]
    rw [hset, ← toOuterMeasure_map_toReal, ← PMF.map_comp, hproj]
    have hpush : μP.map ev =
        (Cslib.Probability.PMF.uniformOfFintype (ZMod 5)).bind fun a ↦
          (bernoulliPMF ((7 : ℝ) / 10) (by norm_num) (by norm_num)).map fun b ↦
            (a, if b then (0 : ZMod 5) else 2) := by
      change (restrictedPlweDistribution witnessPolyMod5 (1 : ZMod 5)
        witnessPolyMod5_aeval_one 0 χ).map ev = _
      rw [restrictedPlweDistribution_eq, PMF.map_bind]
      let h1 : evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one →+ ZMod 5 :=
        (evalQuotHom witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one).toAddMonoidHom.comp
          (evalBaseSubring witnessPolyMod5 (1 : ZMod 5)
            witnessPolyMod5_aeval_one).subtype.toAddMonoidHom
      have h1_surj : Function.Surjective h1 := fun c ↦ by
        refine ⟨⟨Ideal.Quotient.mk _ (Polynomial.C c), ?_⟩, ?_⟩
        · rw [evalBaseSubring_base_eq_top]; trivial
        · simp [h1, evalQuotHom_mk]
      have hinner : ∀ a : evalBaseSubring witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one,
          (χ.map fun e ↦ (a, a.1 * 0 + e)).map ev =
            (bernoulliPMF ((7 : ℝ) / 10) (by norm_num) (by norm_num)).map fun b ↦
              (h1 a, if b then (0 : ZMod 5) else 2) := by
        intro a
        dsimp only [χ]
        rw [PMF.map_comp, PMF.map_comp]
        refine congrArg (fun fn ↦
          (bernoulliPMF ((7 : ℝ) / 10) (by norm_num) (by norm_num)).map fn) (funext fun b ↦ ?_)
        cases b <;> simp [ev, h1, evalQuotHom_mk]
      simp_rw [hinner]
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_addHom h1 h1_surj, PMF.bind_map]
      rfl
    rw [hpush, toOuterMeasure_bind_toReal]
    have ht : ∀ a : ZMod 5,
        (4 ≤ (Finset.univ.filter fun g : ZMod 5 ↦
          (0 : ZMod 5) - a * g ∈ ({0, 1, 4} : Finset (ZMod 5))).card) ↔ a = 0 := by decide
    have hf : ∀ a : ZMod 5,
        ¬ (4 ≤ (Finset.univ.filter fun g : ZMod 5 ↦
          (2 : ZMod 5) - a * g ∈ ({0, 1, 4} : Finset (ZMod 5))).card) := by decide
    have hcond : ∀ a : ZMod 5,
        (((bernoulliPMF ((7 : ℝ) / 10) (by norm_num) (by norm_num)).map fun b ↦
            (a, if b then (0 : ZMod 5) else 2)).toOuterMeasure
            {p : ZMod 5 × ZMod 5 |
              4 ≤ (Finset.univ.filter fun g : ZMod 5 ↦
                p.2 - p.1 * g ∈ smallValuesInterval 5).card}).toReal =
          if a = 0 then (7 : ℝ) / 10 else 0 := by
      intro a
      rw [toOuterMeasure_map_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Fintype.sum_bool, smallValuesInterval_five]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ↓reduceIte, Bool.false_eq_true, ht a, hf a,
        add_zero]
      split_ifs
      · exact bernoulliPMF_apply_true _ _
      · rfl
    simp_rw [hcond]
    rw [Finset.sum_eq_single (0 : ZMod 5)]
    · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ↓reduceIte]
      norm_num
    · intro a _ hne
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hunif_neq : (22 : ℝ) / 25 ≠ binomCdf ((4 : ℤ) - 1) (1 * 5) ((1 : ℝ) / 2 + 1 / (2 * 5)) := by
    rw [binomCdf_of_nonneg (by omega)]
    have hto : ((4 : ℤ) - 1).toNat = 3 := by omega
    rw [hto]
    simp only [Nat.one_mul, Finset.sum_range_succ, Finset.sum_range_zero, binomPmf_eq]
    norm_num [Nat.choose]
  have hplwe_neq : (7 : ℝ) / 50 ≠ ∑ i ∈ Finset.range (1 + 1),
      (1 - binomCdf ((4 : ℤ) - (i : ℤ) - 1) (1 * (5 - 1)) ((1 : ℝ) / 2 + 1 / (2 * 5))) *
        binomPmf 1 ((1 : ℝ) / 2 + 1 / 5) i := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one]
    rw [binomCdf_of_nonneg (by omega), binomCdf_of_nonneg (by omega)]
    have h1 : ((4 : ℤ) - 0 - 1).toNat = 3 := by omega
    have h2 : ((4 : ℤ) - 1 - 1).toNat = 2 := by omega
    rw [h1, h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, binomPmf_eq]
    norm_num [Nat.choose]
  exact ⟨hmon, hirr, hid, hχ_prob, hunif_prob, hunif_neq, hplwe_prob, hplwe_neq⟩

/-- Non-degenerate joint-hypothesis witness for the repaired Section 2 bounds: on $q = 5$,
$f(x) = x^2 + 4 \in \mathbb{Z}[x]$ ($1$-ideal factor $x - 1$), and $M_0 = 5$, all standing
hypotheses hold together with surjectivity of $\Phi_1$ and the repaired side condition
$(q + 1)(\frac{1}{2} + \frac{1}{2q})^{M_0} = 1458 / 3125 \le 1$. -/
public theorem witness_section2_repaired_bounds :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    witnessPolyMod5Int.Monic ∧ Irreducible witnessPolyMod5Int ∧
      IsIdealFactor witnessPolyMod5Int 1 (1 : ZMod 5) ∧
      Function.Surjective (traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1) ∧
      ((5 : ℝ) + 1) * ((1 : ℝ) / 2 + 1 / (2 * 5)) ^ 5 ≤ 1 := by
  intro _
  rcases witnessPolyMod5Int_standing with ⟨hmon, hirr, hid⟩
  have hΦ : Function.Surjective
      (traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1) :=
    traceEvalMap_surjective witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 (by decide)
      (evalQuotHom_base_surjective witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one)
  exact ⟨hmon, hirr, hid, hΦ, by norm_num⟩

/-- Non-degenerate joint-hypothesis witness for Proposition `Extended_SSA_Success` and
Proposition `Extended_SVA_Success` (`main.tex:406-423, 504-522`): on $q = 5$,
$f(x) = x^2 + 4 \in \mathbb{Z}[x]$ ($1$-ideal factor $x - 1$), `table = smallValuesInterval 5`
($|\mathrm{table}| = 3 < 5$), $r = 1$, $M_0 = 5$, $p_0 = 9/10$, and the non-degenerate error
distribution $\chi$ assigning probability $9/10$ to $0$ and $1/10$ to $2$, all standing and
repaired hypotheses (`hTable`, `hS`, `hΦ`, `table.card < q`, and
$(q + 1)(|\mathrm{table}|/q)^{M_0} \le 1$) hold simultaneously. -/
public theorem witness_section2_plwe_success_hypotheses :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let table : Finset (ZMod 5) := smallValuesInterval 5
    let χ : PMF ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      (bernoulliPMF ((9 : ℝ) / 10) (by norm_num) (by norm_num)).map fun b ↦
        if b then 0 else Ideal.Quotient.mk _ (Polynomial.C (2 : ZMod 5))
    witnessPolyMod5Int.Monic ∧ Irreducible witnessPolyMod5Int ∧
      IsIdealFactor witnessPolyMod5Int 1 (1 : ZMod 5) ∧
      table.card < 5 ∧ (0 : ℝ) ≤ 9 / 10 ∧
      ((9 : ℝ) / 10) ^ 1 ≤
        (χ.toOuterMeasure {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5)
          witnessPolyMod5_aeval_one 1 e ∈ table}).toReal ∧
      ((9 : ℝ) / 10) ≤
        (χ.toOuterMeasure {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5)
          witnessPolyMod5_aeval_one 1 e ∈ smallValuesInterval 5}).toReal ∧
      Function.Surjective (traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1) ∧
      ((5 : ℝ) + 1) * ((table.card : ℝ) / 5) ^ 5 ≤ 1 := by
  intro _ table χ
  rcases witnessPolyMod5Int_standing with ⟨hmon, hirr, hid⟩
  have hcard : table.card = 3 := by
    dsimp only [table]
    rw [smallValuesInterval_five]
    decide
  have h0S : (0 : ZMod 5) ∈ smallValuesInterval 5 := by rw [smallValuesInterval_five]; decide
  have h2S : (2 : ZMod 5) ∉ smallValuesInterval 5 := by rw [smallValuesInterval_five]; decide
  have hχ_prob : (χ.toOuterMeasure
      {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 e ∈
        smallValuesInterval 5}).toReal = (9 : ℝ) / 10 := by
    have _ : Finite ((ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X])) :=
      finite_polyQuot_of_ne_zero witnessPolyMod5_ne_zero
    rw [toOuterMeasure_map_toReal, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hmem : ∀ b : Bool,
        ((if b then (0 : (ZMod 5)[X] ⧸ Ideal.span ({witnessPolyMod5} : Set (ZMod 5)[X]))
          else Ideal.Quotient.mk _ (Polynomial.C (2 : ZMod 5))) ∈
          {e | traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 e ∈
            smallValuesInterval 5}) ↔ b = true := by
      intro b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, iff_false, Set.mem_ofPred_eq,
          traceEvalMap_apply, Nat.cast_one, inv_one, one_mul, Algebra.trace_self,
          LinearMap.id_coe, id_eq, evalQuotHom_mk, Polynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact h2S
      | true =>
        simp only [↓reduceIte, iff_true, Set.mem_ofPred_eq, map_zero]
        exact h0S
    simp only [Set.mem_preimage, hmem, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
    exact bernoulliPMF_apply_true _ _
  have hΦ : Function.Surjective
      (traceEvalMap witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1) :=
    traceEvalMap_surjective witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one 1 (by decide)
      (evalQuotHom_base_surjective witnessPolyMod5 (1 : ZMod 5) witnessPolyMod5_aeval_one)
  refine ⟨hmon, hirr, hid, by omega, by norm_num, ?_, ?_, hΦ, ?_⟩
  · simp only [pow_one, table, hχ_prob, le_refl]
  · simp only [hχ_prob, le_refl]
  · rw [hcard]
    norm_num

end Papers.arxiv_2607_01340
