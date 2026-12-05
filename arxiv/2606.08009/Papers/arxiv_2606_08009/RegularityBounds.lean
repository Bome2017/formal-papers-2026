module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity
public import Papers.arxiv_2606_08009.ACIRegularity
public import Papers.arxiv_2606_08009.DominantIntegralClosure
public import Papers.arxiv_2606_08009.IntegralClosureProps
public import Papers.arxiv_2606_08009.SimplicialResolutions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Regularity Bounds for Integral Closures of Dominant and ACI Monomial Ideals

Over a field `k` and a finite variable index type `V`, this module proves Conjecture 0.1 links,
Theorem 1.16, the repaired Theorem 1.14,
Proposition 1.17, and a joint non-vacuity witness:

1. **Küronya–Pintye Conjecture:** connects `Ideal.HasKuronyaPintyeProperty`,
   `Ideal.KuronyaPintyeConjecture`, `Ideal.GlobalKuronyaPintyeConjecture`, and unconditional low-
   dimensional results in `0` and `1` variables (noting general `n = 4` counterexamples).
2. **Theorem 1.16:** every dominant monomial ideal (and in
   particular every complete intersection monomial ideal) satisfies `reg(Ī) ≤ reg(I)` and
   `Ideal.HasKuronyaPintyeProperty`.
3. **Repaired Theorem 1.14 and Proposition 1.17:** when `u (Fin.last q)` is
   squarefree (`∀ x, u (Fin.last q) x ≤ 1`), every minimal generator of `Ī` outside `v₀` lies in
   the integral closure of the regular-sequence subideal, `ACITupleIntegralClosureCondition` holds
   automatically, and a blockwise Lyubeznik-face analysis yields
   `reg(k[V] / Ī) ≤ max_{j < s} (deg(lcm(u₀, …, û_j, …, u_q)) - q) = reg(k[V] / I)` and hence
   `Ideal.HasKuronyaPintyeProperty I`.
4. **Joint Non-Vacuity Witness:** `jointNonvacuityIdeal` in `ℚ[x₀, …, x₄]` (`q = 3`, `s = 2`)
   jointly realizes `IsACIGeneratorTuple`, `IsMinimalLcmDivisibleACITuple`, squarefreeness of
   `u (Fin.last 3)`, `ACITupleIntegralClosureCondition`, non-integral closedness, and
   `HasKuronyaPintyeProperty`.

## Main declarations

- `Papers.arxiv_2606_08009.kuronyaPintyeConjecture_zero_or_one`: Conjecture 0.1 for `≤ 1`
  variables.
- `Papers.arxiv_2606_08009.polyReg_ofIdeal_integralClosureIdeal_le_of_isDominantMonomialIdeal`,
  `Papers.arxiv_2606_08009.hasKuronyaPintyeProperty_of_isDominantMonomialIdeal`,
  `Papers.arxiv_2606_08009.hasKuronyaPintyeProperty_of_isCompleteIntersectionMonomialIdeal`:
  Theorem 1.16 and complete-intersection corollary.
- `Papers.arxiv_2606_08009.IsACIGeneratorTuple.exists_regular_convex_of_ne_v0_sqf`,
  `Papers.arxiv_2606_08009.IsACIGeneratorTuple.aciTupleIntegralClosureCondition_of_sqf`,
  `Papers.arxiv_2606_08009.polyReg_quotient_integralClosureIdeal_le_of_aci_sqf`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_integralClosureIdeal_le_of_aci_sqf`: repaired
  Theorem 1.14.
- `Papers.arxiv_2606_08009.hasKuronyaPintyeProperty_of_aci_sqf`: repaired Proposition 1.17.
- `Papers.arxiv_2606_08009.jointNonvacuityTuple`,
  `Papers.arxiv_2606_08009.jointNonvacuityIdeal`,
  `Papers.arxiv_2606_08009.joint_nonvacuity_witness_theorem114`: concrete five-variable witness.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`):
- Conjecture 0.1 (`\label{conj}`, lines 81–83): `Ideal.HasKuronyaPintyeProperty`,
  `Ideal.KuronyaPintyeConjecture`, `Ideal.GlobalKuronyaPintyeConjecture`,
  `kuronyaPintyeConjecture_zero_or_one`.
- Theorem 1.14 (`\label{th1.14}`, lines 306–334):
  `polyReg_quotient_integralClosureIdeal_le_of_aci_sqf`,
  `polyReg_ofIdeal_integralClosureIdeal_le_of_aci_sqf`.
- Theorem 1.16 (`\label{conjecture for Dominant}`, lines 349–362):
  `polyReg_ofIdeal_integralClosureIdeal_le_of_isDominantMonomialIdeal`,
  `hasKuronyaPintyeProperty_of_isDominantMonomialIdeal`,
  `hasKuronyaPintyeProperty_of_isCompleteIntersectionMonomialIdeal`.
- Proposition 1.17 (lines 366–376): `hasKuronyaPintyeProperty_of_aci_sqf`.

## Formalization Notes

In `Manuscript.tex` (`arXiv:2606.08009`), Theorem 1.14
(`\label{th1.14}`, lines 306–334) and Proposition 1.17 (lines 366–376) omit the squarefree
hypothesis `∀ x, u (Fin.last q) x ≤ 1` on `u_{q+1}`. Counterexamples in
`RegularityCounterexamples.lean` falsify both branches of Remark 1.13 when
`u_{q+1}` has an exponent `≥ 2`. Adding `∀ x, u (Fin.last q) x ≤ 1` repairs Theorem 1.14 and
Proposition 1.17 without requiring `ACITupleIntegralClosureCondition` separately (which itself
follows automatically from `∀ x, u (Fin.last q) x ≤ 1`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

section KuronyaPintyeAndDominant
universe u
variable {V k : Type u}

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- **Conjecture 0.1** holds unconditionally for `n ≤ 1` variables (while
counterexamples exist in `n = 4` variables in general). -/
theorem kuronyaPintyeConjecture_zero_or_one {n : ℕ} (hn : n ≤ 1) :
    Ideal.KuronyaPintyeConjecture.{u} n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Ideal.kuronyaPintyeConjecture_zero
  · exact Ideal.kuronyaPintyeConjecture_one

/-- **Theorem 1.16:** every dominant monomial ideal satisfies
`Ideal.HasKuronyaPintyeProperty`, i.e., `polyReg (Ī) ≤ polyReg (I)`. -/
theorem hasKuronyaPintyeProperty_of_isDominantMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hdom : IsDominantMonomialIdeal I) :
    Ideal.HasKuronyaPintyeProperty I := by
  by_cases hbot : I = ⊥
  · subst hbot
    exact Ideal.hasKuronyaPintyeProperty_bot
  · have hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hdom.isMonomialIdeal
    have hq_ic := polyReg_quotient_integralClosureIdeal_le_of_isDominantMonomialIdeal hdom
    have hq_i := polyReg_quotient_of_isDominantMonomialIdeal hdom
    have hle_q :
        TauCeti.polyReg (TauCeti.quotientIdealObj V k I.integralClosureIdeal
          (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
          TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) := by
      have h1 :
          TauCeti.polyReg (TauCeti.quotientIdealObj V k I.integralClosureIdeal
            (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
            (((monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree : ℤ) -
              ((MvPolynomial.minimalMonomialFinset I).card : ℤ)) := hq_ic
      have h2 :
          TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) =
            (((monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree : ℤ) -
              ((MvPolynomial.minimalMonomialFinset I).card : ℤ)) := hq_i
      rw [h2]
      exact h1
    exact Ideal.hasKuronyaPintyeProperty_of_quotient_le hI hle_q

/-- **Theorem 1.16 (Regularity inequality form):** for any dominant monomial ideal `I`,
`polyReg (I.integralClosureIdeal) ≤ polyReg I`. -/
theorem polyReg_ofIdeal_integralClosureIdeal_le_of_isDominantMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hdom : IsDominantMonomialIdeal I)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I.integralClosureIdeal
      (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) :=
  (Ideal.hasKuronyaPintyeProperty_iff I).mp
    (hasKuronyaPintyeProperty_of_isDominantMonomialIdeal hdom) hI

/-- **Corollary:** every complete intersection monomial ideal satisfies
`Ideal.HasKuronyaPintyeProperty`. -/
theorem hasKuronyaPintyeProperty_of_isCompleteIntersectionMonomialIdeal [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hci : IsCompleteIntersectionMonomialIdeal k I) :
    Ideal.HasKuronyaPintyeProperty I :=
  hasKuronyaPintyeProperty_of_isDominantMonomialIdeal hci.isDominantMonomialIdeal

end KuronyaPintyeAndDominant

section SquarefreeExtraGeneratorStructure
variable {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
variable {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}

/-- When `u (Fin.last q)` is squarefree and `v₀ ≤ u (Fin.last q)` is a minimal generator of
`I.integralClosureIdeal`, every minimal generator `w ≠ v₀` of `I.integralClosureIdeal` admits a
convex representation supported strictly on `{u 0, …, u (q - 1)}`. -/
theorem IsACIGeneratorTuple.exists_regular_convex_of_ne_v0_sqf
    (hu : IsACIGeneratorTuple k I u) (hsqf : ∀ x, u (Fin.last q) x ≤ 1)
    {v₀ w : V →₀ ℕ}
    (hv₀ : v₀ ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal)
    (hv₀_le : v₀ ≤ u (Fin.last q))
    (hw : w ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal)
    (hne : w ≠ v₀) :
    ∃ c : Fin q → ℚ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1 ∧
      ∀ x : V, w x = Nat.ceil (∑ j : Fin q, c j * (u j.castSucc x : ℚ)) := by
  obtain ⟨p, hp, rfl⟩ :=
    eq_ceilExponent_of_mem_minimalMonomialExponents_integralClosureIdeal hu.isMonomialIdeal hw
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := (hu.mem_newtonPolyhedron_iff p).mp hp
  have hlast0 : lam (Fin.last q) = 0 := by
    by_contra hne0
    have hpos : 0 < lam (Fin.last q) := lt_of_le_of_ne (hlam0 (Fin.last q)) (Ne.symm hne0)
    have hv₀_le_w : v₀ ≤ MvPolynomial.ceilExponent p := by
      intro x
      by_cases hx0 : u (Fin.last q) x = 0
      · have hv0x : v₀ x = 0 := Nat.le_zero.mp ((hv₀_le x).trans_eq hx0)
        rw [hv0x]
        exact Nat.zero_le _
      · have hx1 : u (Fin.last q) x = 1 := le_antisymm (hsqf x) (Nat.pos_of_ne_zero hx0)
        have hvx1 : v₀ x ≤ 1 := (hv₀_le x).trans_eq hx1
        have hpx_pos : 0 < p x := by
          rw [← hlamp x]
          have hterm : lam (Fin.last q) * (u (Fin.last q) x : ℚ) ≤
              ∑ r, lam r * (u r x : ℚ) :=
            Finset.single_le_sum (fun r _ ↦ mul_nonneg (hlam0 r) (Nat.cast_nonneg _))
              (Finset.mem_univ (Fin.last q))
          have hmul_pos : 0 < lam (Fin.last q) * (u (Fin.last q) x : ℚ) := by
            rw [hx1, Nat.cast_one, mul_one]
            exact hpos
          exact hmul_pos.trans_le hterm
        rw [MvPolynomial.ceilExponent_apply]
        exact hvx1.trans (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpx_pos))
    exact hne (hw.eq_of_le hv₀.prop hv₀_le_w).symm
  refine ⟨lam ∘ Fin.castSucc, fun j ↦ hlam0 j.castSucc, ?_, fun x ↦ ?_⟩
  · rw [← hlam1, Fin.sum_univ_castSucc, hlast0, add_zero]
    rfl
  · rw [MvPolynomial.ceilExponent_apply, ← hlamp x, Fin.sum_univ_castSucc, hlast0, zero_mul,
      add_zero]
    rfl

omit [IsDomain k] [Finite V] in
/-- When `u (Fin.last q)` is squarefree, `ACITupleIntegralClosureCondition k I u s` holds
automatically (`v₀` witnesses the second branch whenever the first branch fails). -/
theorem IsACIGeneratorTuple.aciTupleIntegralClosureCondition_of_sqf [DecidableEq V]
    (hu : IsACIGeneratorTuple k I u) (_ : IsMinimalLcmDivisibleACITuple u s)
    (hsqf : ∀ x, u (Fin.last q) x ≤ 1) :
    ACITupleIntegralClosureCondition k I u s := by
  rw [aciTupleIntegralClosureCondition_iff_forall]
  obtain ⟨v₀, hv₀_min, hv₀_le, hv₀_ne⟩ := hu.exists_minimal_integralClosure_le_last_ne_castSucc
  intro i _ hall
  refine ⟨v₀, ⟨hv₀_min, fun ⟨j, hj⟩ ↦ hv₀_ne j hj.symm⟩, ?_, fun x hx g hg hxg ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxs hxi
    have hx1 := Finset.mem_sdiff.mp hxs
    have hxq : x ∈ (u (Fin.last q)).support := Finsupp.support_mono hv₀_le hx1.1
    exact hx1.2 (Finset.mem_inter.mpr ⟨hxi, hxq⟩)
  · have hxq : x ∈ (u (Fin.last q)).support := (Finset.mem_inter.mp hx).2
    have hv₀_le1 : v₀ x ≤ 1 := (hv₀_le x).trans (hsqf x)
    have hgx1 : 1 ≤ g x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxg)
    exact hv₀_le1.trans hgx1

end SquarefreeExtraGeneratorStructure

section RepairedTheorem114
universe u
variable {V k : Type u} [Field k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

omit [Finite V] in
private lemma finset_sup_apply_eq {ι : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma sum_finsupp_blocks_eq_degree [DecidableEq V] {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hdisj : Pairwise fun a b : Fin q ↦ Disjoint (u a.castSucc).support (u b.castSucc).support)
    {α : V →₀ ℕ} (hsupp : α.support ⊆ Finset.univ.biUnion fun j : Fin q ↦ (u j.castSucc).support) :
    α.degree = ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, α x := by
  classical
  let _ := Fintype.ofFinite V
  let U : Finset V := Finset.univ.biUnion fun j : Fin q ↦ (u j.castSucc).support
  have hdeg : α.degree = ∑ x ∈ U, α x := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.sum_subset (Finset.subset_univ U) fun x _ hxU ↦
      Finsupp.notMem_support_iff.mp fun hx ↦ hxU (hsupp hx)).symm
  rw [hdeg, Finset.sum_biUnion]
  intro a _ b _ hab
  exact hdisj hab

/-- **Repaired Theorem 1.14:** for an ACI generator tuple
`u : Fin (q + 1) → V →₀ ℕ` in `IsMinimalLcmDivisibleACITuple u s` form such that `u (Fin.last q)`
is squarefree (`∀ x, u (Fin.last q) x ≤ 1`),
`polyReg (k[V] / Ī) ≤ max_{j < s} (deg(lcm(u₀, …, û_j, …, u_{q-1}, u_q)) - q)`. -/
theorem polyReg_quotient_integralClosureIdeal_le_of_aci_sqf
    {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    (hsqf : ∀ x, u (Fin.last q) x ≤ 1)
    (hIC : I.integralClosureIdeal.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ j.1 < s
    have hS : S.Nonempty := by
      have hm' := (isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm
      exact ⟨⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 2) (hm'.1.trans hm'.2.1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (by omega : 0 < 2) hm'.1⟩⟩
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I.integralClosureIdeal hIC) ≤
      (((S.sup' hS fun j ↦
          (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - (q : ℤ) : ℤ) : WithBot ℤ) := by
  classical
  intro S hS
  have hm' := (isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm
  have hs2 : 2 ≤ s := hm'.1
  have hsq : s ≤ q := hm'.2.1
  have hq_pos : 0 < q := by omega
  have hlast_sup : u (Fin.last q) ≤ S.sup (u ∘ Fin.castSucc) := hm'.2.2.1
  have hlast_univ : u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc) :=
    hlast_sup.trans (Finset.sup_mono (Finset.filter_subset _ _))
  obtain ⟨v₀, hv₀_min, hv₀_le, hv₀_ne⟩ := hu.exists_minimal_integralClosure_le_last_ne_castSucc
  let G : Finset (V →₀ ℕ) := MvPolynomial.minimalMonomialFinset I.integralClosureIdeal
  let Uset : Finset (V →₀ ℕ) := Finset.univ.image (u ∘ Fin.castSucc)
  let Grest : Finset (V →₀ ℕ) := (G \ Uset).erase v₀
  let p : ℕ := Grest.card
  let eRest : Fin p ≃ ↥Grest := (Fintype.equivFinOfCardEq (Fintype.card_coe Grest)).symm
  let g : Fin (1 + p + q) → V →₀ ℕ := fun r ↦
    if h0 : r.1 = 0 then v₀
    else if h1 : r.1 < 1 + p then (eRest ⟨r.1 - 1, by have := r.isLt; omega⟩).1
    else u (⟨r.1 - (1 + p), by have := r.isLt; omega⟩ : Fin q).castSucc
  have hg_zero : g ⟨0, by omega⟩ = v₀ := by simp [g]
  have hg_rest : ∀ t : Fin p, g ⟨1 + t.1, by have := t.isLt; omega⟩ = (eRest t).1 := fun t ↦ by
    have ht_lt : 1 + t.1 < 1 + p + q := by have := t.isLt; omega
    have ht1 : (⟨1 + t.1, ht_lt⟩ : Fin (1 + p + q)).1 ≠ 0 := by dsimp; omega
    have ht2 : (⟨1 + t.1, ht_lt⟩ : Fin (1 + p + q)).1 < 1 + p := by
      have := t.isLt; dsimp; omega
    simp only [g, ht1, ↓reduceDIte, ht2]
    congr 2; ext; simp
  let idxU : Fin q → Fin (1 + p + q) := fun j ↦ ⟨1 + p + j.1, by have := j.isLt; omega⟩
  have hg_U : ∀ j : Fin q, g (idxU j) = u j.castSucc := fun j ↦ by
    have hj1 : (idxU j).1 ≠ 0 := by simp [idxU]
    have hj2 : ¬ (idxU j).1 < 1 + p := by simp [idxU]
    simp only [g, hj1, ↓reduceDIte, hj2, idxU]
    congr 2; ext; simp
  have hg_mem : ∀ r : Fin (1 + p + q), g r ∈ G := fun r ↦ by
    dsimp only [g]
    split_ifs with h0 h1
    · exact MvPolynomial.mem_minimalMonomialFinset_iff.mpr hv₀_min
    · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp
        (eRest ⟨r.1 - 1, by have := r.isLt; omega⟩).2).2).1
    · exact MvPolynomial.mem_minimalMonomialFinset_iff.mpr
        (hu.castSucc_mem_minimalMonomialExponents_integralClosureIdeal
          ⟨r.1 - (1 + p), by have := r.isLt; omega⟩)
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    dsimp only [g] at hab
    split_ifs at hab with ha0 ha1 hb0 hb1 hb0' hb1'
    · ext; omega
    · have hmem := (eRest ⟨b.1 - 1, by have := b.isLt; omega⟩).2
      exact False.elim ((Finset.mem_erase.mp hmem).1 hab.symm)
    · exact False.elim (hv₀_ne _ hab)
    · have hmem := (eRest ⟨a.1 - 1, by have := a.isLt; omega⟩).2
      exact False.elim ((Finset.mem_erase.mp hmem).1 hab)
    · have heq := congrArg Fin.val (eRest.injective (Subtype.ext hab))
      ext; dsimp only at heq; omega
    · have hmem := Finset.mem_sdiff.mp (Finset.mem_erase.mp
        (eRest ⟨a.1 - 1, by have := a.isLt; omega⟩).2).2
      exact False.elim (hmem.2 (hab ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact False.elim (hv₀_ne _ hab.symm)
    · have hmem := Finset.mem_sdiff.mp (Finset.mem_erase.mp
        (eRest ⟨b.1 - 1, by have := b.isLt; omega⟩).2).2
      exact False.elim (hmem.2 (hab.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · have heq := congrArg Fin.val (Fin.castSucc_injective q (hu.injective hab))
      ext; dsimp only at heq; omega
  have hg_range : Set.range g = (G : Set (V →₀ ℕ)) := by
    ext α; simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ hg_mem r, fun hα ↦ ?_⟩
    by_cases hv : α = v₀
    · subst hv; exact ⟨⟨0, by omega⟩, hg_zero⟩
    · by_cases hU : α ∈ Uset
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hU
        exact ⟨idxU j, hg_U j⟩
      · have hrest : α ∈ Grest := Finset.mem_erase.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hα, hU⟩⟩
        have ht := (eRest.symm ⟨α, hrest⟩).isLt
        exact ⟨⟨1 + (eRest.symm ⟨α, hrest⟩).1, by omega⟩,
          by simpa using hg_rest (eRest.symm ⟨α, hrest⟩)⟩
  have hIC_mon : MvPolynomial.IsMonomialIdeal I.integralClosureIdeal :=
    hu.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal
  have hspan : I.integralClosureIdeal =
      Ideal.span (Set.range fun r : Fin (1 + p + q) ↦ MvPolynomial.monomial (g r) (1 : k)) := by
    conv_lhs => rw [hIC_mon.eq_span_minimalMonomialFinset]
    congr 1; ext f; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    refine ⟨fun ⟨α, hα, hf⟩ ↦ ?_, fun ⟨r, hf⟩ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ : α ∈ Set.range g := hg_range.symm ▸ hα
      exact ⟨r, hf⟩
    · exact ⟨g r, hg_mem r, hf⟩
  have h_lcm_I : monomialLcm (MvPolynomial.minimalMonomialFinset I) =
      Finset.univ.sup (u ∘ Fin.castSucc) := by
    rw [monomialLcm_def]
    refine le_antisymm (Finset.sup_le fun α hα ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
    · obtain ⟨r, rfl⟩ := hu.range_eq.symm ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hα
      rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
      · exact Finset.le_sup (f := u ∘ Fin.castSucc) (Finset.mem_univ j)
      · exact hlast_univ
    · exact Finset.le_sup (f := id)
        (MvPolynomial.mem_minimalMonomialFinset_iff.mpr (hu.range_eq ▸ Set.mem_range_self _))
  have hg_le_univ : ∀ r : Fin (1 + p + q), g r ≤ Finset.univ.sup (u ∘ Fin.castSucc) := fun r ↦
    h_lcm_I ▸ le_monomialLcm_of_mem_minimalMonomialExponents_integralClosureIdeal
      hu.isMonomialIdeal (MvPolynomial.mem_minimalMonomialFinset_iff.mp (hg_mem r))
  have h_supp_univ : ∀ {α : V →₀ ℕ}, α ≤ Finset.univ.sup (u ∘ Fin.castSucc) →
      α.support ⊆ Finset.univ.biUnion fun j : Fin q ↦ (u j.castSucc).support := by
    intro α hle x hx
    have hpos : 0 < (Finset.univ.sup (u ∘ Fin.castSucc)) x :=
      Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) (hle x)
    rw [finset_sup_apply_eq] at hpos
    obtain ⟨j, _, hjx⟩ := Finset.lt_sup_iff.mp hpos
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.mpr hjx.ne'⟩
  have hL_ge_q : ∀ i : Fin q, i.1 < s →
      (q : ℤ) ≤ (((Finset.univ.erase i.castSucc).sup u).degree : ℤ) := fun i his ↦ by
    let L := (Finset.univ.erase i.castSucc).sup u
    have hL_le : L ≤ Finset.univ.sup (u ∘ Fin.castSucc) := Finset.sup_le fun r _ ↦ by
      rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
      · exact Finset.le_sup (f := u ∘ Fin.castSucc) (Finset.mem_univ j)
      · exact hlast_univ
    have hL_deg : L.degree = ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, L x :=
      sum_finsupp_blocks_eq_degree hu.pairwise_disjoint_support (h_supp_univ hL_le)
    have hblock : ∀ j : Fin q, 1 ≤ ∑ x ∈ (u j.castSucc).support, L x := fun j ↦ by
      by_cases hij : j = i
      · subst hij
        have hne : ¬ Disjoint (u j.castSucc).support (u (Fin.last q)).support :=
          (hu.lt_iff_not_disjoint_support hm j).mp his
        obtain ⟨x, hxj, hxq⟩ := Finset.not_disjoint_iff.mp hne
        have hxpos : 1 ≤ u (Fin.last q) x :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxq)
        have hleL : u (Fin.last q) x ≤ L x := (finset_sup_apply_eq _ u x).symm ▸
          Finset.le_sup (f := fun r ↦ u r x)
            (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩)
        exact (hxpos.trans hleL).trans
          (Finset.single_le_sum (f := fun y ↦ L y) (fun _ _ ↦ Nat.zero_le _) hxj)
      · obtain ⟨x, hxj⟩ := Finsupp.support_nonempty_iff.mpr (hu.entry_ne_zero j.castSucc)
        have hxpos : 1 ≤ u j.castSucc x :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxj)
        have hleL : u j.castSucc x ≤ L x := (finset_sup_apply_eq _ u x).symm ▸
          Finset.le_sup (f := fun r ↦ u r x)
            (Finset.mem_erase.mpr ⟨Fin.castSucc_inj.not.mpr hij, Finset.mem_univ _⟩)
        exact (hxpos.trans hleL).trans
          (Finset.single_le_sum (f := fun y ↦ L y) (fun _ _ ↦ Nat.zero_le _) hxj)
    have hsum_ge : q ≤ L.degree := by
      rw [hL_deg]
      calc q = ∑ _j : Fin q, 1 := by simp
        _ ≤ ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, L x :=
          Finset.sum_le_sum fun j _ ↦ hblock j
    exact_mod_cast hsum_ge
  let _ : Module.Finite (MvPolynomial V k)
      (TauCeti.quotientIdealObj V k I.integralClosureIdeal hIC) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I.integralClosureIdeal))
  rw [TauCeti.polyReg_le_iff]
  intro r d hd
  by_contra hne
  obtain ⟨σ, hσ_lyub, rfl, rfl⟩ :=
    exists_lyubeznikFace_of_polyBetti_quotient_ne_zero g hIC hspan hne
  by_cases hσ_empty : σ = ∅
  · subst hσ_empty
    obtain ⟨i₀, hi₀⟩ := hS
    have hq_le := hL_ge_q i₀ (Finset.mem_filter.mp hi₀).2
    have hsup_le := Finset.le_sup' (f := fun j : Fin q ↦
      (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) hi₀
    have hzero_deg : ((∅ : Finset (Fin (1 + p + q))).sup g).degree = 0 := by
      simp [bot_eq_zero, Finsupp.degree_eq_weight_one]
    rw [hzero_deg, Finset.card_empty] at hd
    omega
  · have hσ_ne : σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hσ_empty
    let Su : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦ idxU j ∈ σ
    let Imiss : Finset (Fin q) := Finset.univ \ Su
    let Srem : Finset (Fin (1 + p + q)) := σ.filter fun a ↦ a.1 < 1 + p
    have hσ_split : σ = Srem ∪ Su.image idxU := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Srem, Su]
      constructor
      · intro ha
        by_cases ha1 : a.1 < 1 + p
        · exact Or.inl ⟨ha, ha1⟩
        · refine Or.inr ⟨⟨a.1 - (1 + p), by have := a.isLt; omega⟩, ?_, ?_⟩
          · have heq : idxU ⟨a.1 - (1 + p), by have := a.isLt; omega⟩ = a := by
              ext; simp [idxU]; omega
            rwa [heq]
          · ext; simp [idxU]; omega
      · rintro (⟨ha, _⟩ | ⟨j, hj, rfl⟩) <;> assumption
    have hdisj_split : Disjoint Srem (Su.image idxU) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha2
      have := (Finset.mem_filter.mp ha1).2
      simp [idxU] at this
    have hidxU_inj : Function.Injective idxU := fun a b hab ↦ by
      have := congrArg Fin.val hab; ext; dsimp only [idxU] at this; omega
    have hcard_split : σ.card = Srem.card + Su.card := by
      rw [hσ_split, Finset.card_union_of_disjoint hdisj_split,
        Finset.card_image_of_injective _ hidxU_inj]
    have hcard_miss : Su.card + Imiss.card = q := by
      have hsub : Su ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [Imiss]; omega
    have hmiss_s : ∃ i₀ : Fin q, i₀.1 < s ∧ i₀ ∈ Imiss := by
      by_contra! hall
      have hS_sub : S ⊆ Su := fun i hi ↦ by
        by_contra hnot
        exact hall i (Finset.mem_filter.mp hi).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
      let i0 : Fin q := ⟨0, hq_pos⟩
      have hi0_mem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by dsimp [i0]; omega⟩
      have hi0_σ : idxU i0 ∈ σ := (Finset.mem_filter.mp (hS_sub hi0_mem)).2
      have h0_lt : (⟨0, by omega⟩ : Fin (1 + p + q)) < idxU i0 := by
        simp [Fin.lt_def, idxU]
      have hv₀_le_filt : v₀ ≤ (σ.filter (idxU i0 ≤ ·)).sup g := by
        refine hv₀_le.trans (hlast_sup.trans (Finset.sup_le fun j hj ↦ ?_))
        have hj_σ : idxU j ∈ σ := (Finset.mem_filter.mp (hS_sub hj)).2
        have hi0_le : idxU i0 ≤ idxU j := by simp [Fin.le_def, idxU, i0]
        rw [Function.comp_apply, ← hg_U j]
        exact Finset.le_sup (f := g) (Finset.mem_filter.mpr ⟨hj_σ, hi0_le⟩)
      exact hσ_lyub (idxU i0) hi0_σ ⟨0, by omega⟩ h0_lt (hg_zero ▸ hv₀_le_filt)
    have hi₀_exists : ∃ i₀ ∈ Imiss, i₀.1 < s ∧
        ∀ x ∈ (u i₀.castSucc).support, (σ.sup g) x ≤ u (Fin.last q) x := by
      by_cases hT : (Srem.erase ⟨0, by omega⟩).Nonempty
      · let τ : Finset (Fin (1 + p + q)) := σ.erase ⟨0, by omega⟩
        have hτ_ne : τ.Nonempty := by
          obtain ⟨a, ha⟩ := hT
          have ha_er := Finset.mem_erase.mp ha
          exact ⟨a, Finset.mem_erase.mpr ⟨ha_er.1, (Finset.mem_filter.mp ha_er.2).1⟩⟩
        let a₁ := τ.min' hτ_ne
        have ha₁_τ : a₁ ∈ τ := Finset.min'_mem τ hτ_ne
        have ha₁_σ : a₁ ∈ σ := (Finset.mem_erase.mp ha₁_τ).2
        have h0_lt_a₁ : (⟨0, by omega⟩ : Fin (1 + p + q)) < a₁ := by
          have hne0 : a₁ ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha₁_τ).1
          rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h)
        have hfilt_eq : σ.filter (a₁ ≤ ·) = τ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, τ]
          constructor
          · rintro ⟨hbσ, hba⟩
            refine ⟨fun hb0 ↦ ?_, hbσ⟩
            rw [hb0] at hba
            exact absurd hba (not_le_of_gt h0_lt_a₁)
          · rintro ⟨hb0, hbσ⟩
            exact ⟨hbσ, Finset.min'_le τ b (Finset.mem_erase.mpr ⟨hb0, hbσ⟩)⟩
        have hnot_le : ¬ (v₀ ≤ τ.sup g) := by
          have h := hσ_lyub a₁ ha₁_σ ⟨0, by omega⟩ h0_lt_a₁
          rwa [hg_zero, hfilt_eq] at h
        have hex : ∃ x : V, (τ.sup g) x < v₀ x := by
          by_contra! hall; exact hnot_le hall
        obtain ⟨x_star, hx_lt⟩ := hex
        have hv₀x_le1 : v₀ x_star ≤ 1 := (hv₀_le x_star).trans (hsqf x_star)
        have hτx0 : (τ.sup g) x_star = 0 := by omega
        have hx_last_supp : x_star ∈ (u (Fin.last q)).support :=
          Finsupp.support_mono hv₀_le (Finsupp.mem_support_iff.mpr (by omega))
        obtain ⟨i₀, hi₀_lt, hi₀_supp⟩ :=
          Set.mem_iUnion₂.mp (hu.support_last_subset_iUnion hm hx_last_supp)
        have hga_zero : ∀ a ∈ τ, g a x_star = 0 := fun a ha ↦ by
          have hle : g a x_star ≤ (τ.sup g) x_star := by
            rw [finset_sup_apply_eq]
            exact Finset.le_sup (f := fun b ↦ g b x_star) ha
          omega
        have hi₀_miss : i₀ ∈ Imiss := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, fun hi₀_Su ↦ by
          have hi₀_σ : idxU i₀ ∈ σ := (Finset.mem_filter.mp hi₀_Su).2
          have hi₀_τ : idxU i₀ ∈ τ := Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; simp [idxU] at this, hi₀_σ⟩
          have h1 := hga_zero (idxU i₀) hi₀_τ
          rw [hg_U i₀] at h1
          exact Finsupp.mem_support_iff.mp hi₀_supp h1⟩
        refine ⟨i₀, hi₀_miss, hi₀_lt, fun x hx ↦ ?_⟩
        have hτx_zero : (τ.sup g) x = 0 := by
          rw [finset_sup_apply_eq]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun a ha ↦ Nat.le_of_eq ?_)
          have hga_min := MvPolynomial.mem_minimalMonomialFinset_iff.mp (hg_mem a)
          have hdisj_a := hu.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero
            hga_min hi₀_supp hx_last_supp (hga_zero a ha)
          exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_a hx)
        rw [finset_sup_apply_eq]
        refine Finset.sup_le fun a ha ↦ ?_
        by_cases ha0 : a = ⟨0, by omega⟩
        · subst ha0; rw [hg_zero]; exact hv₀_le x
        · have ha_τ : a ∈ τ := Finset.mem_erase.mpr ⟨ha0, ha⟩
          have hga_le : g a x ≤ (τ.sup g) x := by
            rw [finset_sup_apply_eq]
            exact Finset.le_sup (f := fun b ↦ g b x) ha_τ
          rw [hτx_zero] at hga_le
          exact hga_le.trans (Nat.zero_le _)
      · obtain ⟨i₀, hi₀_lt, hi₀_miss⟩ := hmiss_s
        refine ⟨i₀, hi₀_miss, hi₀_lt, fun x hx ↦ ?_⟩
        rw [finset_sup_apply_eq]
        refine Finset.sup_le fun a ha ↦ ?_
        by_cases ha0 : a = ⟨0, by omega⟩
        · subst ha0; rw [hg_zero]; exact hv₀_le x
        · have hnot_rem : ¬ (a.1 < 1 + p) := fun hlt ↦ hT ⟨a, Finset.mem_erase.mpr
            ⟨ha0, Finset.mem_filter.mpr ⟨ha, hlt⟩⟩⟩
          have ha_U : ∃ j : Fin q, a = idxU j := ⟨⟨a.1 - (1 + p), by have := a.isLt; omega⟩, by
            ext; simp [idxU]; omega⟩
          obtain ⟨j, rfl⟩ := ha_U
          have hji : j ≠ i₀ := fun heq ↦ by
            subst heq
            exact (Finset.mem_sdiff.mp hi₀_miss).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha⟩)
          rw [hg_U j, Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hji) hx)]
          exact Nat.zero_le _
    obtain ⟨i₀, hi₀_miss, hi₀_lt, hi₀_le⟩ := hi₀_exists
    let L : V →₀ ℕ := (Finset.univ.erase i₀.castSucc).sup u
    have hL_le_univ : L ≤ Finset.univ.sup (u ∘ Fin.castSucc) := Finset.sup_le fun a _ ↦ by
      rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
      · exact Finset.le_sup (f := u ∘ Fin.castSucc) (Finset.mem_univ j)
      · exact hlast_univ
    have hsup_le_univ : σ.sup g ≤ Finset.univ.sup (u ∘ Fin.castSucc) :=
      Finset.sup_le fun a _ ↦ hg_le_univ a
    have hL_deg : L.degree = ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, L x :=
      sum_finsupp_blocks_eq_degree hu.pairwise_disjoint_support (h_supp_univ hL_le_univ)
    have hσ_deg : (σ.sup g).degree = ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, (σ.sup g) x :=
      sum_finsupp_blocks_eq_degree hu.pairwise_disjoint_support (h_supp_univ hsup_le_univ)
    have hL_on_i₀ : ∀ x ∈ (u i₀.castSucc).support, L x = u (Fin.last q) x := fun x hx ↦ by
      refine le_antisymm ?_ ?_
      · rw [finset_sup_apply_eq]
        refine Finset.sup_le fun a ha ↦ ?_
        rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
        · have hji : j ≠ i₀ := fun h ↦ (Finset.mem_erase.mp ha).1 (congrArg Fin.castSucc h)
          rw [Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hji) hx)]
          exact Nat.zero_le _
        · exact le_rfl
      · exact (finset_sup_apply_eq _ u x).symm ▸
          Finset.le_sup (f := fun a ↦ u a x)
            (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i₀).symm, Finset.mem_univ _⟩)
    have hL_on_other : ∀ j : Fin q, j ≠ i₀ → ∀ x ∈ (u j.castSucc).support, L x = u j.castSucc x :=
      fun j hji x hx ↦ by
        refine le_antisymm ?_ ?_
        · exact (hL_le_univ x).trans (by
            rw [finset_sup_apply_eq]
            simp only [Function.comp_apply]
            refine Finset.sup_le fun t _ ↦ ?_
            by_cases htj : t = j
            · subst htj; exact le_rfl
            · rw [Finsupp.notMem_support_iff.mp
                (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)]
              exact Nat.zero_le _)
        · exact (finset_sup_apply_eq _ u x).symm ▸
            Finset.le_sup (f := fun a ↦ u a x)
              (Finset.mem_erase.mpr ⟨Fin.castSucc_inj.not.mpr hji, Finset.mem_univ _⟩)
    have hσ_le_L_block : ∀ j : Fin q,
        ∑ x ∈ (u j.castSucc).support, (σ.sup g) x ≤ ∑ x ∈ (u j.castSucc).support, L x := fun j ↦ by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      by_cases hji : j = i₀
      · subst hji; rw [hL_on_i₀ x hx]; exact hi₀_le x hx
      · rw [hL_on_other j hji x hx]
        have h1 := hsup_le_univ x
        rw [finset_sup_apply_eq, finset_sup_apply_eq] at h1
        simp only [Function.comp_apply] at h1
        rw [finset_sup_apply_eq]
        exact h1.trans (Finset.sup_le fun t _ ↦ by
          by_cases htj : t = j
          · subst htj; exact le_rfl
          · rw [Finsupp.notMem_support_iff.mp
              (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)]
            exact Nat.zero_le _)
    have hmiss_deficit : ∀ j ∈ Imiss.erase i₀,
        1 + ∑ x ∈ (u j.castSucc).support, (σ.sup g) x ≤
          ∑ x ∈ (u j.castSucc).support, L x := fun j hj ↦ by
      have hj_er := Finset.mem_erase.mp hj
      have hji : j ≠ i₀ := hj_er.1
      have hj_Su : j ∉ Su := (Finset.mem_sdiff.mp hj_er.2).2
      have h_exists_lt : ∃ x ∈ (u j.castSucc).support, (σ.sup g) x < u j.castSucc x := by
        let T := Srem.erase ⟨0, by omega⟩
        have hex_coeff : ∀ a ∈ T, ∃ c : Fin q → ℚ, (∀ t, 0 ≤ c t) ∧ ∑ t, c t = 1 ∧
            ∀ x : V, g a x = Nat.ceil (∑ t : Fin q, c t * (u t.castSucc x : ℚ)) := fun a ha ↦ by
          have ha_ne0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
          have hga_min := MvPolynomial.mem_minimalMonomialFinset_iff.mp (hg_mem a)
          exact hu.exists_regular_convex_of_ne_v0_sqf hsqf hv₀_min hv₀_le hga_min
            fun heq ↦ ha_ne0 (hg_inj (heq.trans hg_zero.symm))
        choose coeff hcoeff0 hcoeff1 hcoeff_eq using hex_coeff
        by_cases hT_pos : ∃ a : Fin (1 + p + q), ∃ ha : a ∈ T, 0 < coeff a ha j
        · obtain ⟨a_star, ha_star, ha_star_pos, ha_star_max⟩ :
              ∃ a : Fin (1 + p + q), ∃ ha : a ∈ T, 0 < coeff a ha j ∧
                ∀ b (hb : b ∈ T), coeff b hb j ≤ coeff a ha j := by
            let P := T.attach
            have hP_ne : P.Nonempty := by
              obtain ⟨a, ha, _⟩ := hT_pos
              exact ⟨⟨a, ha⟩, Finset.mem_attach T ⟨a, ha⟩⟩
            obtain ⟨⟨a_star, ha_star⟩, _, hmax⟩ := Finset.exists_max_image P
              (fun x ↦ coeff x.1 x.2 j) hP_ne
            obtain ⟨a0, ha0, ha0_pos⟩ := hT_pos
            have hle_max := hmax ⟨a0, ha0⟩ (Finset.mem_attach T ⟨a0, ha0⟩)
            exact ⟨a_star, ha_star, lt_of_lt_of_le ha0_pos hle_max,
              fun b hb ↦ hmax ⟨b, hb⟩ (Finset.mem_attach T ⟨b, hb⟩)⟩
          have h_on_Bj : ∀ x ∈ (u j.castSucc).support, (σ.sup g) x = g a_star x := fun x hx ↦ by
            have hga_eq : ∀ a (ha : a ∈ T),
                g a x = Nat.ceil (coeff a ha j * (u j.castSucc x : ℚ)) := fun a ha ↦ by
              rw [hcoeff_eq a ha x]
              congr 1
              exact Finset.sum_eq_single j (fun t _ htj ↦ by
                have hut0 : u t.castSucc x = 0 := Finsupp.notMem_support_iff.mp
                  (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)
                rw [hut0, Nat.cast_zero, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h)
            refine le_antisymm ?_ ?_
            · rw [finset_sup_apply_eq]
              refine Finset.sup_le fun a ha ↦ ?_
              by_cases ha0 : a = ⟨0, by omega⟩
              · subst ha0; rw [hg_zero]
                have hvx1 : v₀ x ≤ 1 := (hv₀_le x).trans (hsqf x)
                have hux1 : (1 : ℚ) ≤ (u j.castSucc x : ℚ) :=
                  Nat.cast_le.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
                have hprod_pos : 0 < coeff a_star ha_star j * (u j.castSucc x : ℚ) :=
                  mul_pos ha_star_pos (by linarith)
                rw [hga_eq a_star ha_star]
                exact hvx1.trans (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hprod_pos))
              · by_cases ha_rem : a.1 < 1 + p
                · have haT : a ∈ T := Finset.mem_erase.mpr ⟨ha0, Finset.mem_filter.mpr ⟨ha, ha_rem⟩⟩
                  rw [hga_eq a haT, hga_eq a_star ha_star]
                  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (ha_star_max a haT)
                    (Nat.cast_nonneg _))
                · have ha_idx : a = idxU ⟨a.1 - (1 + p), by have := a.isLt; omega⟩ := by
                    ext; simp [idxU]; omega
                  let t : Fin q := ⟨a.1 - (1 + p), by have := a.isLt; omega⟩
                  have htj : t ≠ j := fun h ↦ hj_Su (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ j, by rwa [← h, ← ha_idx]⟩)
                  rw [ha_idx, hg_U t, Finsupp.notMem_support_iff.mp
                    (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)]
                  exact Nat.zero_le _
            · rw [finset_sup_apply_eq]
              exact Finset.le_sup (f := fun b ↦ g b x)
                (Finset.mem_filter.mp (Finset.mem_erase.mp ha_star).2).1
          by_contra! hall_ge
          have hu_le_g : u j.castSucc ≤ g a_star := fun x ↦ by
            by_cases hx : x ∈ (u j.castSucc).support
            · rw [← h_on_Bj x hx]; exact hall_ge x hx
            · rw [Finsupp.notMem_support_iff.mp hx]; exact Nat.zero_le _
          have hga_min := MvPolynomial.mem_minimalMonomialFinset_iff.mp (hg_mem a_star)
          have hu_mem : u j.castSucc ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal :=
            (hu.castSucc_mem_minimalMonomialExponents_integralClosureIdeal j).prop
          have heq_u := (hga_min.eq_of_le hu_mem hu_le_g).symm
          have hidx_eq : a_star = idxU j := hg_inj (heq_u.trans (hg_U j).symm)
          have hlt := (Finset.mem_filter.mp (Finset.mem_erase.mp ha_star).2).2
          rw [hidx_eq] at hlt
          simp [idxU] at hlt
        · push Not at hT_pos
          have hT_zero : ∀ a (ha : a ∈ T), coeff a ha j = 0 := fun a ha ↦
            le_antisymm (hT_pos a ha) (hcoeff0 a ha j)
          have h_on_Bj : ∀ x ∈ (u j.castSucc).support, (σ.sup g) x ≤ u (Fin.last q) x :=
            fun x hx ↦ by
              rw [finset_sup_apply_eq]
              refine Finset.sup_le fun a ha ↦ ?_
              by_cases ha0 : a = ⟨0, by omega⟩
              · subst ha0; rw [hg_zero]; exact hv₀_le x
              · by_cases ha_rem : a.1 < 1 + p
                · have haT : a ∈ T := Finset.mem_erase.mpr
                    ⟨ha0, Finset.mem_filter.mpr ⟨ha, ha_rem⟩⟩
                  rw [hcoeff_eq a haT x]
                  have hsum0 : ∑ t : Fin q, coeff a haT t * (u t.castSucc x : ℚ) = 0 :=
                    Finset.sum_eq_zero fun t _ ↦ by
                      by_cases htj : t = j
                      · subst htj; rw [hT_zero a haT, zero_mul]
                      · have hut0 : u t.castSucc x = 0 := Finsupp.notMem_support_iff.mp
                          (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)
                        rw [hut0, Nat.cast_zero, mul_zero]
                  rw [hsum0, Nat.ceil_zero]
                  exact Nat.zero_le _
                · have ha_idx : a = idxU ⟨a.1 - (1 + p), by have := a.isLt; omega⟩ := by
                    ext; simp [idxU]; omega
                  let t : Fin q := ⟨a.1 - (1 + p), by have := a.isLt; omega⟩
                  have htj : t ≠ j := fun h ↦ hj_Su (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ j, by rwa [← h, ← ha_idx]⟩)
                  rw [ha_idx, hg_U t, Finsupp.notMem_support_iff.mp
                    (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)]
                  exact Nat.zero_le _
          have hnot_le_last : ¬ (u j.castSucc ≤ u (Fin.last q)) :=
            hu.isAntichain_range (Set.mem_range_self j.castSucc)
              (Set.mem_range_self (Fin.last q))
              (fun h ↦ (Fin.castSucc_ne_last j) (hu.injective h))
          have hex : ∃ x : V, u (Fin.last q) x < u j.castSucc x := by
            by_contra! hall; exact hnot_le_last hall
          obtain ⟨x, hx_lt⟩ := hex
          have hx_supp : x ∈ (u j.castSucc).support :=
            Finsupp.mem_support_iff.mpr (by omega)
          exact ⟨x, hx_supp, lt_of_le_of_lt (h_on_Bj x hx_supp) hx_lt⟩
      obtain ⟨x_lt, hx_supp, hx_lt_val⟩ := h_exists_lt
      have h1 : ∀ x ∈ (u j.castSucc).support, (σ.sup g) x ≤ L x := fun x hx ↦ by
        rw [hL_on_other j hji x hx]
        have h1 := hsup_le_univ x
        rw [finset_sup_apply_eq, finset_sup_apply_eq] at h1
        simp only [Function.comp_apply] at h1
        rw [finset_sup_apply_eq]
        exact h1.trans (Finset.sup_le fun t _ ↦ by
          by_cases htj : t = j
          · subst htj; exact le_rfl
          · rw [Finsupp.notMem_support_iff.mp
              (Finset.disjoint_right.mp (hu.pairwise_disjoint_support htj) hx)]
            exact Nat.zero_le _)
      have h2 := Finset.sum_le_sum (s := (u j.castSucc).support.erase x_lt)
        fun x hx ↦ h1 x (Finset.mem_erase.mp hx).2
      rw [← Finset.add_sum_erase _ (fun x ↦ (σ.sup g) x) hx_supp,
        ← Finset.add_sum_erase _ (fun x ↦ L x) hx_supp, hL_on_other j hji x_lt hx_supp]
      omega
    have hi₀_extra : Srem = ∅ →
        1 + ∑ x ∈ (u i₀.castSucc).support, (σ.sup g) x ≤
          ∑ x ∈ (u i₀.castSucc).support, L x := fun hrem0 ↦ by
      have hnot_disj := (hu.lt_iff_not_disjoint_support hm i₀).mp hi₀_lt
      obtain ⟨x_star, hx_i₀, hx_last⟩ := Finset.not_disjoint_iff.mp hnot_disj
      have hσx0 : (σ.sup g) x_star = 0 := by
        rw [finset_sup_apply_eq]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun a ha ↦ Nat.le_of_eq ?_)
        have ha_not_rem : ¬ (a.1 < 1 + p) := fun hlt ↦ by
          have haS : a ∈ Srem := Finset.mem_filter.mpr ⟨ha, hlt⟩
          rw [hrem0] at haS
          exact Finset.notMem_empty a haS
        have ha_idx : a = idxU ⟨a.1 - (1 + p), by have := a.isLt; omega⟩ := by
          ext; simp [idxU]; omega
        let t : Fin q := ⟨a.1 - (1 + p), by have := a.isLt; omega⟩
        have hti₀ : t ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp hi₀_miss).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by rwa [← h, ← ha_idx]⟩)
        rw [ha_idx, hg_U t]
        exact Finsupp.notMem_support_iff.mp
          (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hti₀) hx_i₀)
      have hLx_pos : 1 ≤ L x_star := by
        rw [hL_on_i₀ x_star hx_i₀]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx_last)
      have hsum_er :
          ∑ x ∈ (u i₀.castSucc).support.erase x_star, (σ.sup g) x ≤
            ∑ x ∈ (u i₀.castSucc).support.erase x_star, L x :=
        Finset.sum_le_sum fun x hx ↦ by
          have hx' := (Finset.mem_erase.mp hx).2
          rw [hL_on_i₀ x hx']
          exact hi₀_le x hx'
      rw [← Finset.add_sum_erase _ (fun x ↦ (σ.sup g) x) hx_i₀,
        ← Finset.add_sum_erase _ (fun x ↦ L x) hx_i₀]
      omega
    have hsum_diff :
        (if Srem = ∅ then 1 else 0) + (Imiss.card - 1) + (σ.sup g).degree ≤ L.degree := by
      have hsplit_sum :
          (∑ j ∈ Imiss.erase i₀, 1) + ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, (σ.sup g) x +
            (if Srem = ∅ then 1 else 0) ≤
          ∑ j : Fin q, ∑ x ∈ (u j.castSucc).support, L x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Imiss.erase i₀)
            (fun j ↦ ∑ x ∈ (u j.castSucc).support, (σ.sup g) x),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Imiss.erase i₀)
            (fun j ↦ ∑ x ∈ (u j.castSucc).support, L x)]
        have hfilt_eq : Finset.univ.filter (· ∈ Imiss.erase i₀) = Imiss.erase i₀ := by
          ext j; simp
        have h1 : (∑ j ∈ Imiss.erase i₀, 1) +
              ∑ j ∈ Imiss.erase i₀, ∑ x ∈ (u j.castSucc).support, (σ.sup g) x ≤
            ∑ j ∈ Imiss.erase i₀, ∑ x ∈ (u j.castSucc).support, L x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j hj ↦ hmiss_deficit j hj
        have h2 : ∑ j ∈ Finset.univ.filter (· ∉ Imiss.erase i₀),
                ∑ x ∈ (u j.castSucc).support, (σ.sup g) x + (if Srem = ∅ then 1 else 0) ≤
              ∑ j ∈ Finset.univ.filter (· ∉ Imiss.erase i₀),
                ∑ x ∈ (u j.castSucc).support, L x := by
          have hi₀_in : i₀ ∈ Finset.univ.filter (· ∉ Imiss.erase i₀) := by simp
          rw [← Finset.add_sum_erase _ _ hi₀_in, ← Finset.add_sum_erase _
            (fun j ↦ ∑ x ∈ (u j.castSucc).support, L x) hi₀_in]
          have hrest_le := Finset.sum_le_sum
            (s := (Finset.univ.filter (· ∉ Imiss.erase i₀)).erase i₀)
            fun j _ ↦ hσ_le_L_block j
          by_cases hrem0 : Srem = ∅
          · have hbase := hi₀_extra hrem0
            simp only [hrem0, ↓reduceIte]; omega
          · have hbase := hσ_le_L_block i₀
            simp only [hrem0, ↓reduceIte]; omega
        rw [hfilt_eq]; omega
      have hcard_er : (Imiss.erase i₀).card = Imiss.card - 1 := Finset.card_erase_of_mem hi₀_miss
      rw [hL_deg, hσ_deg]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_er] at hsplit_sum
      omega
    have hgap : (q : ℤ) - (σ.card : ℤ) ≤ (L.degree : ℤ) - ((σ.sup g).degree : ℤ) := by
      by_cases hrem0 : Srem = ∅
      · have hsrem0 : Srem.card = 0 := by rw [hrem0, Finset.card_empty]
        simp only [hrem0, ↓reduceIte] at hsum_diff
        have hmiss_pos : 1 ≤ Imiss.card := Finset.card_pos.mpr ⟨i₀, hi₀_miss⟩
        omega
      · have hsrem_pos : 1 ≤ Srem.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hrem0)
        simp only [hrem0, ↓reduceIte] at hsum_diff
        omega
    have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_lt⟩
    have hle_sup := Finset.le_sup' (f := fun j : Fin q ↦
      (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) hi₀_S
    dsimp only [L] at hgap
    omega

/-- **Repaired Theorem 1.14 (Quotient comparison with `I`):** when `u (Fin.last q)` is
squarefree in a minimal-LCM-divisible ACI tuple, `polyReg (k[V] / Ī) ≤ polyReg (k[V] / I)`. -/
theorem polyReg_quotient_integralClosureIdeal_le_polyReg_quotient_of_aci_sqf
    {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    (hsqf : ∀ x, u (Fin.last q) x ≤ 1)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.quotientIdealObj V k I.integralClosureIdeal
      (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
      TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) := by
  have h1 := polyReg_quotient_integralClosureIdeal_le_of_aci_sqf hu hm hsqf
    (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)
  have h2 := (polyReg_quotient_of_aci_minimalLcm hI hu hm).1
  rw [h2]
  exact h1

/-- **Repaired Theorem 1.14 (Ideal regularity form):** when `u (Fin.last q)` is squarefree in a
minimal-LCM-divisible ACI tuple, `polyReg (I.integralClosureIdeal) ≤ polyReg I`. -/
theorem polyReg_ofIdeal_integralClosureIdeal_le_of_aci_sqf
    {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    (hsqf : ∀ x, u (Fin.last q) x ≤ 1)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I.integralClosureIdeal
      (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) :=
  (Ideal.hasKuronyaPintyeProperty_iff I).mp
    (Ideal.hasKuronyaPintyeProperty_of_quotient_le hI
      (polyReg_quotient_integralClosureIdeal_le_polyReg_quotient_of_aci_sqf hu hm hsqf hI))
    hI

/-- **Repaired Proposition 1.17:** if `I` is an almost complete intersection monomial ideal that is
either dominant or admits a minimal-LCM-divisible ACI tuple with squarefree extra generator
`∀ x, u (Fin.last q) x ≤ 1`, then `I` satisfies `Ideal.HasKuronyaPintyeProperty`
(`reg(Ī) ≤ reg(I)`). -/
theorem hasKuronyaPintyeProperty_of_aci_sqf
    {I : Ideal (MvPolynomial V k)}
    (haci : IsDominantMonomialIdeal I ∨
      ∃ (q s : ℕ) (u : Fin (q + 1) → V →₀ ℕ),
        IsACIGeneratorTuple k I u ∧ IsMinimalLcmDivisibleACITuple u s ∧
          ∀ x, u (Fin.last q) x ≤ 1) :
    Ideal.HasKuronyaPintyeProperty I := by
  rcases haci with hdom | ⟨q, s, u, hu, hm, hsqf⟩
  · exact hasKuronyaPintyeProperty_of_isDominantMonomialIdeal hdom
  · rw [Ideal.hasKuronyaPintyeProperty_iff]
    intro hI
    exact polyReg_ofIdeal_integralClosureIdeal_le_of_aci_sqf hu hm hsqf hI

end RepairedTheorem114

section JointNonVacuityWitness

private lemma X_eq_monomial_one5 {k : Type*} [CommSemiring k] (i : Fin 5) :
    (MvPolynomial.X i : MvPolynomial (Fin 5) k) =
      MvPolynomial.monomial (Finsupp.single i 1) (1 : k) := by
  rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin 5) k), MvPolynomial.X_pow_eq_monomial]

private lemma vec_ne5 {a b : Fin 5 →₀ ℕ} (x : Fin 5) (h : a x ≠ b x) : a ≠ b :=
  fun heq ↦ h (congrArg (fun f : Fin 5 →₀ ℕ ↦ f x) heq)

private lemma vec_not_le5 {a b : Fin 5 →₀ ℕ} (x : Fin 5) (h : b x < a x) : ¬ (a ≤ b) :=
  fun hab ↦ Nat.not_le_of_gt h (hab x)

private lemma disjoint_support5 {a b : Fin 5 →₀ ℕ} (h : ∀ x : Fin 5, a x = 0 ∨ b x = 0) :
    Disjoint a.support b.support :=
  Finset.disjoint_left.mpr fun x hxa hxb ↦
    (h x).elim (Finsupp.mem_support_iff.mp hxa) (Finsupp.mem_support_iff.mp hxb)

private lemma finset_sup_apply5 {ι : Type*} (s : Finset ι) (f : ι → Fin 5 →₀ ℕ) (v : Fin 5) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma degree_equivFunOnFinite_symm5 (f : Fin 5 → ℕ) :
    (Finsupp.equivFunOnFinite.symm f).degree = ∑ i : Fin 5, f i := by
  simp [Finsupp.degree_eq_sum]

private lemma degree_sub_monomialGcd_equivFunOnFinite_symm5 (f g : Fin 5 → ℕ) :
    (Finsupp.equivFunOnFinite.symm f -
      monomialGcd (Finsupp.equivFunOnFinite.symm f)
        (Finsupp.equivFunOnFinite.symm g)).degree =
      ∑ i : Fin 5, (f i - min (f i) (g i)) := by
  simp [Finsupp.degree_eq_sum, monomialGcd_apply]

/-- Five-variable ACI generator tuple `(x₀³ x₁, x₂² x₃, x₄², x₀ x₂)` (`q = 3`, `s = 2`) with
squarefree extra generator `u 3 = x₀ x₂`. -/
noncomputable def jointNonvacuityTuple : Fin 4 → Fin 5 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![3, 1, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 2, 1, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 2],
    Finsupp.equivFunOnFinite.symm ![1, 0, 1, 0, 0]]

lemma jointNonvacuityTuple_def :
    jointNonvacuityTuple =
      ![Finsupp.equivFunOnFinite.symm ![3, 1, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 2, 1, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 2],
        Finsupp.equivFunOnFinite.symm ![1, 0, 1, 0, 0]] := by
  unfold jointNonvacuityTuple; rfl

/-- Five-variable semidominant ACI monomial ideal `(x₀³ x₁, x₂² x₃, x₄², x₀ x₂)` in
`MvPolynomial (Fin 5) k`. -/
noncomputable def jointNonvacuityIdeal (k : Type*) [CommSemiring k] :
    Ideal (MvPolynomial (Fin 5) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1,
     MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3,
     MvPolynomial.X 4 ^ 2,
     MvPolynomial.X 0 * MvPolynomial.X 2}

lemma jointNonvacuityIdeal_def (k : Type*) [CommSemiring k] :
    jointNonvacuityIdeal k = Ideal.span
      {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1,
       MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3,
       MvPolynomial.X 4 ^ 2,
       MvPolynomial.X 0 * MvPolynomial.X 2} := by
  unfold jointNonvacuityIdeal; rfl

private lemma jointNonvacuityIdeal_eq_span_range (k : Type*) [CommSemiring k] :
    jointNonvacuityIdeal k = Ideal.span
      (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (jointNonvacuityTuple r) (1 : k)) := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 5) k) ^ 3 * MvPolynomial.X 1 =
      MvPolynomial.monomial (jointNonvacuityTuple 0) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one5]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [jointNonvacuityTuple])
  have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 5) k) ^ 2 * MvPolynomial.X 3 =
      MvPolynomial.monomial (jointNonvacuityTuple 1) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one5]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [jointNonvacuityTuple])
  have h2 : (MvPolynomial.X 4 : MvPolynomial (Fin 5) k) ^ 2 =
      MvPolynomial.monomial (jointNonvacuityTuple 2) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [jointNonvacuityTuple])
  have h3 : (MvPolynomial.X 0 : MvPolynomial (Fin 5) k) * MvPolynomial.X 2 =
      MvPolynomial.monomial (jointNonvacuityTuple 3) (1 : k) := by
    rw [X_eq_monomial_one5, X_eq_monomial_one5, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [jointNonvacuityTuple])
  rw [jointNonvacuityIdeal_def, h0, h1, h2, h3]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]

/-- **Joint Non-Vacuity Witness for Repaired Theorem 1.14 and Proposition 1.17:**
in `ℚ[x₀, …, x₄]`, `jointNonvacuityIdeal ℚ` is a non-dominant, non-integrally-closed
semidominant ACI monomial ideal (`q = 3`, `s = 2`) with squarefree extra generator `u 3 = x₀ x₂`,
satisfying `ACITupleIntegralClosureCondition`, `reg(I) = 5`, `reg(Ī) ≤ 5`, and
`Ideal.HasKuronyaPintyeProperty`. -/
theorem joint_nonvacuity_witness_theorem114 :
    let hI :=
      TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) ℚ
        (by
          rw [jointNonvacuityIdeal_eq_span_range]
          have himg :
              (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (jointNonvacuityTuple r) (1 : ℚ)) =
                (fun α : Fin 5 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
                  Set.range jointNonvacuityTuple := by ext p; simp
          rw [himg]
          exact MvPolynomial.isMonomialIdeal_span_monomial_image _)
    IsACIGeneratorTuple ℚ (jointNonvacuityIdeal ℚ) jointNonvacuityTuple ∧
      IsMinimalLcmDivisibleACITuple jointNonvacuityTuple 2 ∧
      (∀ x : Fin 5, jointNonvacuityTuple (Fin.last 3) x ≤ 1) ∧
      ACITupleIntegralClosureCondition ℚ (jointNonvacuityIdeal ℚ) jointNonvacuityTuple 2 ∧
      ¬ (jointNonvacuityIdeal ℚ).IsIntegrallyClosedIdeal ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) ℚ (jointNonvacuityIdeal ℚ) hI) = (5 : ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) ℚ
        (jointNonvacuityIdeal ℚ).integralClosureIdeal
        (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI)) ≤ (5 : ℤ) ∧
      Ideal.HasKuronyaPintyeProperty (jointNonvacuityIdeal ℚ) := by
  have himg :
      (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (jointNonvacuityTuple r) (1 : ℚ)) =
        (fun α : Fin 5 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
          Set.range jointNonvacuityTuple := by ext p; simp
  have hmon : MvPolynomial.IsMonomialIdeal (jointNonvacuityIdeal ℚ) := by
    rw [jointNonvacuityIdeal_eq_span_range, himg]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hu0 : ∀ i : Fin 3, jointNonvacuityTuple i.castSucc ≠ 0 := fun i ↦ by
    fin_cases i
    · exact vec_ne5 0 (by simp [jointNonvacuityTuple])
    · exact vec_ne5 2 (by simp [jointNonvacuityTuple])
    · exact vec_ne5 4 (by simp [jointNonvacuityTuple])
  have hdisj : Pairwise fun i j : Fin 3 ↦
      Disjoint (jointNonvacuityTuple i.castSucc).support
        (jointNonvacuityTuple j.castSucc).support := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij
            | exact disjoint_support5 fun x ↦ by fin_cases x <;> simp [jointNonvacuityTuple]
  have hcast_inj : Function.Injective (jointNonvacuityTuple ∘ Fin.castSucc) :=
    injective_of_ne_zero_of_pairwise_disjoint_support
      (u := jointNonvacuityTuple ∘ Fin.castSucc) hu0 hdisj
  have hcast_anti : IsAntichain (· ≤ ·) (Set.range (jointNonvacuityTuple ∘ Fin.castSucc)) :=
    isAntichain_range_of_ne_zero_of_pairwise_disjoint_support
      (u := jointNonvacuityTuple ∘ Fin.castSucc) hu0 hdisj
  have hlast_nle : ∀ i : Fin 3,
      ¬ (jointNonvacuityTuple (Fin.last 3) ≤ jointNonvacuityTuple i.castSucc) := fun i ↦ by
    fin_cases i
    · exact vec_not_le5 2 (by simp [jointNonvacuityTuple])
    · exact vec_not_le5 0 (by simp [jointNonvacuityTuple])
    · exact vec_not_le5 0 (by simp [jointNonvacuityTuple])
  have hcast_nle : ∀ i : Fin 3,
      ¬ (jointNonvacuityTuple i.castSucc ≤ jointNonvacuityTuple (Fin.last 3)) := fun i ↦ by
    fin_cases i
    · exact vec_not_le5 0 (by simp [jointNonvacuityTuple])
    · exact vec_not_le5 2 (by simp [jointNonvacuityTuple])
    · exact vec_not_le5 4 (by simp [jointNonvacuityTuple])
  have hinj : Function.Injective jointNonvacuityTuple := fun a b hab ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact congrArg Fin.castSucc (hcast_inj hab)
    · exact False.elim (hlast_nle i hab.symm.le)
    · exact False.elim (hlast_nle j hab.le)
    · rfl
  have hanti : IsAntichain (· ≤ ·) (Set.range jointNonvacuityTuple) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact hcast_anti (Set.mem_range_self i) (Set.mem_range_self j) hne hle
    · exact hcast_nle i hle
    · exact hlast_nle j hle
    · exact hne rfl
  have hrange : Set.range jointNonvacuityTuple =
      MvPolynomial.minimalMonomialExponents (jointNonvacuityIdeal ℚ) :=
    (hmon.eq_minimalMonomialExponents_iff (B := Set.range jointNonvacuityTuple)).mpr
      ⟨hanti, (jointNonvacuityIdeal_eq_span_range ℚ).trans (congrArg Ideal.span himg)⟩
  have hu := IsACIGeneratorTuple.of_pos (by omega) hmon hinj hrange
    (isRegular_monomial_ofFn_iff.mpr ⟨hu0, hdisj⟩)
  have hm : IsMinimalLcmDivisibleACITuple jointNonvacuityTuple 2 := by
    rw [isMinimalLcmDivisibleACITuple_iff_sup hu.injective]
    refine ⟨le_rfl, by omega, ?_, fun T hTF hTle ↦ ?_⟩
    · intro x
      have hF : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
      rw [finset_sup_apply5, hF]
      simp only [Finset.sup_insert, Finset.sup_singleton, Function.comp_apply,
        jointNonvacuityTuple]
      fin_cases x <;> simp
    · obtain ⟨i, hiF, hiT⟩ := Finset.exists_of_ssubset hTF
      have hi2 : i.1 < 2 := (Finset.mem_filter.mp hiF).2
      have hfail : ∀ x : Fin 5, x ∈ (jointNonvacuityTuple i.castSucc).support →
          0 < jointNonvacuityTuple (Fin.last 3) x → False := fun x hxi hx3 ↦ by
        have hTx0 : (T.sup (jointNonvacuityTuple ∘ Fin.castSucc)) x = 0 := by
          rw [finset_sup_apply5]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hjT ↦ ?_)
          have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
          exact Nat.le_of_eq (Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hji) hxi))
        have hle := (hTle x).trans_eq hTx0
        omega
      fin_cases i
      · exact hfail 0 (by simp [jointNonvacuityTuple]) (by simp [jointNonvacuityTuple])
      · exact hfail 2 (by simp [jointNonvacuityTuple]) (by simp [jointNonvacuityTuple])
      · exact absurd hi2 (by decide)
  have hsqf : ∀ x : Fin 5, jointNonvacuityTuple (Fin.last 3) x ≤ 1 := by
    intro x; fin_cases x <;> simp [jointNonvacuityTuple]
  have hcond := hu.aciTupleIntegralClosureCondition_of_sqf hm hsqf
  have hnot_ic : ¬ (jointNonvacuityIdeal ℚ).IsIntegrallyClosedIdeal := fun hIC ↦ by
    let b : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 1, 0, 0, 1]
    have hb_mem : b ∈ MvPolynomial.monomialUpperSet
        (jointNonvacuityIdeal ℚ).integralClosureIdeal := by
      rw [hu.mem_monomialUpperSet_integralClosureIdeal_iff]
      refine ⟨![1 / 2, 0, 1 / 2, 0], fun r ↦ by fin_cases r <;> norm_num,
        by rw [Fin.sum_univ_four]; norm_num, fun x ↦ ?_⟩
      rw [Fin.sum_univ_four]
      fin_cases x <;> dsimp [b, jointNonvacuityTuple] <;> norm_num
    have hb_in_I : MvPolynomial.monomial b (1 : ℚ) ∈ jointNonvacuityIdeal ℚ := by
      rw [← hIC.integralClosureIdeal_eq]; exact hb_mem
    rw [jointNonvacuityIdeal_eq_span_range, himg, MvPolynomial.mem_ideal_span_monomial_image]
      at hb_in_I
    have hb_supp : b ∈ (MvPolynomial.monomial b (1 : ℚ)).support := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self b
    obtain ⟨_, ⟨r, rfl⟩, hle⟩ := hb_in_I b hb_supp
    fin_cases r
    · exact absurd (hle 0) (by dsimp [b, jointNonvacuityTuple]; decide)
    · exact absurd (hle 2) (by dsimp [b, jointNonvacuityTuple]; decide)
    · exact absurd (hle 4) (by dsimp [b, jointNonvacuityTuple]; decide)
    · exact absurd (hle 2) (by dsimp [b, jointNonvacuityTuple]; decide)
  have hI_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 5) ℚ hmon
  have hreg_I_eq := (polyReg_ofIdeal_of_aci_minimalLcm hI_hom hu hm).2
  have h0 : jointNonvacuityTuple (0 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![3, 1, 0, 0, 0] := rfl
  have h1 : jointNonvacuityTuple (1 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 2, 1, 0] := rfl
  have h2 : jointNonvacuityTuple (2 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 2] := rfl
  have hl : jointNonvacuityTuple (Fin.last 3) =
      Finsupp.equivFunOnFinite.symm ![1, 0, 1, 0, 0] := rfl
  have hdeg_sum : (∑ i : Fin 3, (jointNonvacuityTuple i.castSucc).degree : ℤ) = 9 := by
    rw [Fin.sum_univ_three]
    change (((jointNonvacuityTuple (0 : Fin 3).castSucc).degree +
      (jointNonvacuityTuple (1 : Fin 3).castSucc).degree +
      (jointNonvacuityTuple (2 : Fin 3).castSucc).degree : ℕ) : ℤ) = 9
    rw [h0, h1, h2, degree_equivFunOnFinite_symm5, degree_equivFunOnFinite_symm5,
      degree_equivFunOnFinite_symm5]
    decide
  let S : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 ↦ j.1 < 2
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  have hmin_val : (S.inf' hS fun j ↦
      ((jointNonvacuityTuple j.castSucc -
        monomialGcd (jointNonvacuityTuple j.castSucc)
          (jointNonvacuityTuple (Fin.last 3))).degree : ℤ)) = 2 := by
    refine le_antisymm ?_ (Finset.le_inf' hS _ fun j hj ↦ ?_)
    · refine (Finset.inf'_le (f := fun j : Fin 3 ↦ ((jointNonvacuityTuple j.castSucc -
        monomialGcd (jointNonvacuityTuple j.castSucc)
          (jointNonvacuityTuple (Fin.last 3))).degree : ℤ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (1 : Fin 3), by decide⟩)).trans_eq ?_
      rw [h1, hl, degree_sub_monomialGcd_equivFunOnFinite_symm5]
      decide
    · have hj2 : j.1 < 2 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · change 2 ≤ (((jointNonvacuityTuple (0 : Fin 3).castSucc - monomialGcd
          (jointNonvacuityTuple (0 : Fin 3).castSucc)
          (jointNonvacuityTuple (Fin.last 3))).degree : ℤ))
        rw [h0, hl, degree_sub_monomialGcd_equivFunOnFinite_symm5]; decide
      · change 2 ≤ (((jointNonvacuityTuple (1 : Fin 3).castSucc - monomialGcd
          (jointNonvacuityTuple (1 : Fin 3).castSucc)
          (jointNonvacuityTuple (Fin.last 3))).degree : ℤ))
        rw [h1, hl, degree_sub_monomialGcd_equivFunOnFinite_symm5]; decide
      · exact absurd hj2 (by decide)
  have hreg_I : TauCeti.polyReg
      (TauCeti.ofIdealObj (Fin 5) ℚ (jointNonvacuityIdeal ℚ) hI_hom) = (5 : ℤ) := by
    change TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) ℚ (jointNonvacuityIdeal ℚ) hI_hom) = _
      at hreg_I_eq
    rw [hdeg_sum, hmin_val] at hreg_I_eq
    exact hreg_I_eq.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by push_cast))
  have hkp : Ideal.HasKuronyaPintyeProperty (jointNonvacuityIdeal ℚ) :=
    hasKuronyaPintyeProperty_of_aci_sqf (Or.inr ⟨3, 2, jointNonvacuityTuple, hu, hm, hsqf⟩)
  have hreg_ic : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 5) ℚ
      (jointNonvacuityIdeal ℚ).integralClosureIdeal
      (Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI_hom)) ≤ (5 : ℤ) :=
    ((Ideal.hasKuronyaPintyeProperty_iff _).mp hkp hI_hom).trans_eq hreg_I
  exact ⟨hu, hm, hsqf, hcond, hnot_ic, hreg_I, hreg_ic, hkp⟩

end JointNonVacuityWitness

end Papers.arxiv_2606_08009
