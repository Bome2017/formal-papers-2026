module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2604_26709.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Gröbner Bases Module (`arXiv:2604.26709`, §2.1 & §3.1)

Formalization of the algebraic foundations, soundness, certificate-based conflict explanations,
reduced Gröbner basis criterion, incompleteness without field polynomials, Rabinowitsch trick,
and Example 1 from Section 3.1 (`main.tex:204-222, 272-347`).

Reuses `TauCeti.RingTheory.MvPolynomial.Groebner.{Basic, Reduced, Buchberger}`,
`CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof` (`Cslib.Logic.PL.NS.IsProof`),
and `Mathlib.RingTheory.Nullstellensatz` (`MvPolynomial.zeroLocus`).

## Main definitions

- `groebnerExplanation`: extracts the nonzero-multiplier conflict explanation from a
  certificate `1 = ∑ gᵢ fᵢ` (`main.tex:299-302`).
- `rabinowitschPolys`: replaces polynomial disequations `hⱼ ≠ 0` by equations
  `uⱼ * hⱼ - 1 = 0` using fresh variables (`main.tex:336-338`).
- `rabinowitschExplanation`: maps a certificate for the Rabinowitsch system back to a
  conflict explanation in the original equations and disequations.

## Main results

- `one_mem_span_not_sol`: if `1 ∈ Ideal.span S`, then `{f = 0 | f ∈ S}` has no solution
  in `ZMod p` (`main.tex:204-206, 297-299`).
- `groebner_certificate_explanation_sound`: the nonzero-multiplier subset of a certificate
  `1 = ∑ gᵢ fᵢ` is a sound conflict explanation (`main.tex:299-303`).
- `isReducedGroebnerBasis_eq_singleton_one_iff`: for a reduced Gröbner basis `G` of `I`,
  `1 ∈ I ↔ G = {1}` (`main.tex:319-321`).
- `mem_ideal_iff_isRemainder_zero`: ideal membership decision via reduction by a Gröbner
  basis (`main.tex:221`).
- `groebner_incomplete_over_prime_field`, `groebner_incomplete_zmod3`: without field
  polynomials, unsatisfiability over `ZMod p` does not imply `1 ∈ Ideal.span S`
  (`main.tex:206-207, 304-311`).
- `rabinowitsch_equisatisfiable`, `rabinowitsch_certificate_explanation_sound`: exact
  equisatisfiability and explanation soundness of the Rabinowitsch trick (`main.tex:334-343`).
- `example1_unsat`, `example1_retracted_reducedGroebnerBasis`: verification of Example 1
  (`main.tex:344-346`), including the exact reduced Gröbner basis under lex `x > u > v`.
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial
open scoped MonomialOrder

section IdealAndGroebner

variable {σ : Type*} {p : ℕ}

/-- If `1 ∈ Ideal.span S`, then the polynomial equation system `{f = 0 | f ∈ S}` has no
solution over any nontrivial commutative ring `R`, in particular `ZMod p` (`main.tex:204-206`). -/
public theorem one_mem_span_not_sol [Fact p.Prime] {S : Set (MvPolynomial σ (ZMod p))}
    (h1 : (1 : MvPolynomial σ (ZMod p)) ∈ Ideal.span S) :
    ¬ ∃ α : σ → ZMod p, ∀ f ∈ S, MvPolynomial.eval α f = 0 := by
  rintro ⟨α, hα⟩
  have hker : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval α) := by
    rw [Ideal.span_le]
    intro f hf
    exact hα f hf
  have h1ker : (1 : MvPolynomial σ (ZMod p)) ∈ RingHom.ker (MvPolynomial.eval α) := hker h1
  rw [RingHom.mem_ker, map_one] at h1ker
  exact one_ne_zero h1ker

/-- Equivalent formulation via `Mathlib`'s `MvPolynomial.zeroLocus`: `1 ∈ I` implies
`zeroLocus (ZMod p) I = ∅`. -/
public theorem zeroLocus_eq_empty_of_one_mem [Fact p.Prime]
    {I : Ideal (MvPolynomial σ (ZMod p))} (h1 : (1 : MvPolynomial σ (ZMod p)) ∈ I) :
    MvPolynomial.zeroLocus (ZMod p) I = ∅ := by
  ext α
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hα
  have h0 : MvPolynomial.eval α (1 : MvPolynomial σ (ZMod p)) = 0 := hα 1 h1
  rw [map_one] at h0
  exact one_ne_zero h0

/-- Ideal membership characterization via reduction by a Gröbner basis (`main.tex:221`),
instantiating `TauCeti`'s `MonomialOrder.isGroebnerBasis_iff_isRemainder_zero`. -/
public theorem mem_ideal_iff_isRemainder_zero [Fact p.Prime] (m : MonomialOrder σ)
    {S G : Set (MvPolynomial σ (ZMod p))}
    (hG : m.IsGroebnerBasis G (Ideal.span S)) (f : MvPolynomial σ (ZMod p)) :
    f ∈ Ideal.span S ↔ m.IsRemainder f G 0 := by
  constructor
  · intro hf
    exact ((MonomialOrder.isGroebnerBasis_iff_isRemainder_zero (m := m)).mp hG).2 f hf
  · intro hrem
    rcases hrem.exists_linearCombination with ⟨g, hfg, _⟩
    rw [add_zero] at hfg
    rw [hfg]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    exact Ideal.mul_mem_left _ _ (hG.subset b.2)

/-- `{1}` is a reduced Gröbner basis of the unit ideal `⊤` over any field `k`. -/
public theorem isReducedGroebnerBasis_singleton_one {k : Type*} [Field k] (m : MonomialOrder σ) :
    m.IsReducedGroebnerBasis ({1} : Set (MvPolynomial σ k)) ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MonomialOrder.isGroebnerBasis_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    apply le_antisymm
    · intro q _
      have h1 : (1 : MvPolynomial σ k) ∈ Ideal.span (m.leadingTerm '' ({1} : Set _)) := by
        apply Ideal.subset_span
        refine ⟨1, Set.mem_singleton 1, ?_⟩
        simp [MonomialOrder.leadingTerm]
      exact (Ideal.eq_top_iff_one _).mpr h1 ▸ Submodule.mem_top
    · exact Ideal.span_mono (Set.image_mono (Set.subset_univ _))
  · intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact one_ne_zero
  · intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [MonomialOrder.Monic]
    simp
  · intro g hg c _ h hh hne
    rw [Set.mem_singleton_iff] at hg hh
    exact absurd (hh.trans hg.symm) hne

/-- Reduced Gröbner basis unsatisfiability criterion (`main.tex:319-321`):
for a reduced Gröbner basis `G` of an ideal `I` over a field `k`, `1 ∈ I ↔ G = {1}`. -/
public theorem isReducedGroebnerBasis_eq_singleton_one_iff {k : Type*} [Field k]
    (m : MonomialOrder σ) {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsReducedGroebnerBasis G I) :
    (1 : MvPolynomial σ k) ∈ I ↔ G = {1} := by
  constructor
  · intro h1
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
    subst htop
    exact hG.eq (isReducedGroebnerBasis_singleton_one m)
  · intro hEq
    subst hEq
    exact hG.isGroebnerBasis.subset (Set.mem_singleton 1)

/-- Non-emptiness / non-triviality check for certificate extraction: given a list of polynomials
`F` and certificate multipliers `P` (as in `Cslib.Logic.PL.NS.IsProof`), select the equations
`fᵢ = 0` whose corresponding multiplier `P i` is nonzero (`main.tex:299-302`). -/
public noncomputable def groebnerExplanation (F : List (MvPolynomial σ (ZMod p)))
    (P : Fin F.length → MvPolynomial σ (ZMod p)) : List (PolyLit σ p) := by
  classical
  exact ((List.finRange F.length).filter fun i ↦ decide (P i ≠ 0)).map fun i ↦
    eqZeroLit (F.get i)

/-- Soundness of certificate-based conflict explanations (`main.tex:299-303`):
if `P` certifies `1 = ∑ Pᵢ * Fᵢ` (via `Cslib.Logic.PL.NS.IsProof F P 1`), then
`groebnerExplanation F P` is a sound conflict explanation for `F.map eqZeroLit`. -/
public theorem groebner_certificate_explanation_sound [Fact p.Prime]
    (F : List (MvPolynomial σ (ZMod p)))
    (P : Fin F.length → MvPolynomial σ (ZMod p))
    (hcert : Cslib.Logic.PL.NS.IsProof F P 1) :
    IsConflictExplanation (F.map eqZeroLit) (groebnerExplanation F P) := by
  classical
  rw [isConflictExplanation_iff, conjSat_iff]
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    simp only [groebnerExplanation, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hℓ
    rcases hℓ with ⟨i, _, rfl⟩
    exact List.mem_map_of_mem (List.get_mem F i)
  · rintro ⟨α, hα⟩
    rw [satConj_iff] at hα
    have hsum : MvPolynomial.eval α (∑ i : Fin F.length, F.get i * P i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul]
      by_cases hPi : P i = 0
      · simp [hPi]
      · have hmem : eqZeroLit (F.get i) ∈ groebnerExplanation F P := by
          simp only [groebnerExplanation, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact ⟨i, hPi, rfl⟩
        have hsat := hα _ hmem
        rw [satLit_eqZeroLit] at hsat
        rw [hsat, zero_mul]
    have h1 : MvPolynomial.eval α (1 : MvPolynomial σ (ZMod p)) = 0 := by
      rw [← hcert]
      exact hsum
    rw [map_one] at h1
    exact one_ne_zero h1

end IdealAndGroebner

section Incompleteness

/-- Incompleteness of Gröbner bases without field polynomials over every prime field `ZMod p`
(`main.tex:206-207, 304-311`): the equation `x ^ p - x - 1 = 0` has no solution in `ZMod p`,
yet `1 ∉ Ideal.span {x ^ p - x - 1}`. -/
public theorem groebner_incomplete_over_prime_field (p : ℕ) [Fact p.Prime] :
    let f : MvPolynomial Unit (ZMod p) := MvPolynomial.X () ^ p - MvPolynomial.X () - 1
    (¬ ∃ α : Unit → ZMod p, MvPolynomial.eval α f = 0) ∧
    (1 : MvPolynomial Unit (ZMod p)) ∉ Ideal.span {f} := by
  intro f
  constructor
  · rintro ⟨α, hα⟩
    have hflt : (α ()) ^ p = α () := ZMod.pow_card (α ())
    have hev : MvPolynomial.eval α f = (α ()) ^ p - α () - 1 := by
      simp [f]
    rw [hev, hflt, sub_self, zero_sub] at hα
    exact neg_ne_zero.mpr one_ne_zero hα
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨g, hg⟩
    -- Evaluate `1 = f * g` in univariate `Polynomial (ZMod p)` via `aeval Polynomial.X`.
    let φ : MvPolynomial Unit (ZMod p) →+* Polynomial (ZMod p) :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
    have hφ : (1 : Polynomial (ZMod p)) = φ f * φ g := by
      have := congrArg φ hg
      simpa [φ] using this
    have hfφ : φ f = Polynomial.X ^ p - Polynomial.X - 1 := by
      simp [φ, f]
    have hdeg_f : (φ f).natDegree = p := by
      rw [hfφ]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hlt : (Polynomial.X + 1 : Polynomial (ZMod p)).natDegree <
          (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hle : (Polynomial.X + 1 : Polynomial (ZMod p)).natDegree ≤ 1 := by
          calc
            (Polynomial.X + 1 : Polynomial (ZMod p)).natDegree
                ≤ max (Polynomial.X : Polynomial (ZMod p)).natDegree
                    (1 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_add_le _ _
            _ ≤ 1 := by simp
        omega
      have heq : Polynomial.X ^ p - Polynomial.X - 1 =
          Polynomial.X ^ p - (Polynomial.X + 1 : Polynomial (ZMod p)) := by ring
      rw [heq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hne_f : φ f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_f
      exact (Fact.out : p.Prime).ne_zero hdeg_f.symm
    have hne_g : φ g ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hφ
      exact one_ne_zero hφ
    have hdeg1 : (1 : Polynomial (ZMod p)).natDegree = (φ f).natDegree + (φ g).natDegree := by
      rw [hφ, Polynomial.natDegree_mul hne_f hne_g]
    rw [Polynomial.natDegree_one, hdeg_f] at hdeg1
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    omega

/-- Concrete incompleteness instance over `ZMod 3`: `x ^ 2 + 1 = 0` has no solution in
`ZMod 3`, yet `1 ∉ Ideal.span {x ^ 2 + 1}` (`main.tex:206-207`). -/
public theorem groebner_incomplete_zmod3 :
    let f : MvPolynomial Unit (ZMod 3) := MvPolynomial.X () ^ 2 + 1
    (¬ ∃ α : Unit → ZMod 3, MvPolynomial.eval α f = 0) ∧
    (1 : MvPolynomial Unit (ZMod 3)) ∉ Ideal.span {f} := by
  intro f
  constructor
  · rintro ⟨α, hα⟩
    have hv : (α ()) ^ 2 + 1 = 0 := by simpa [f] using hα
    have : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 := by decide
    exact this (α ()) hv
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨g, hg⟩
    let φ : MvPolynomial Unit (ZMod 3) →+* Polynomial (ZMod 3) :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
    have hφ : (1 : Polynomial (ZMod 3)) = φ f * φ g := by
      have := congrArg φ hg
      simpa [φ] using this
    have hfφ : φ f = Polynomial.X ^ 2 + 1 := by simp [φ, f]
    have hdeg_f : (φ f).natDegree = 2 := by
      rw [hfφ]
      have hlt : (1 : Polynomial (ZMod 3)).natDegree <
          (Polynomial.X ^ 2 : Polynomial (ZMod 3)).natDegree := by
        simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hne_f : φ f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_f
      omega
    have hne_g : φ g ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hφ
      exact one_ne_zero hφ
    have hdeg1 : (1 : Polynomial (ZMod 3)).natDegree = (φ f).natDegree + (φ g).natDegree := by
      rw [hφ, Polynomial.natDegree_mul hne_f hne_g]
    rw [Polynomial.natDegree_one, hdeg_f] at hdeg1
    omega

end Incompleteness

section Rabinowitsch

variable {σ : Type*} {p : ℕ}

/-- Polynomial equations produced by the Rabinowitsch trick (`main.tex:336-338`):
original equations `eqs` lifted to `σ ⊕ Fin diseqs.length`, followed by `uⱼ * hⱼ - 1`
for each disequation `hⱼ ∈ diseqs`. -/
public noncomputable def rabinowitschPolys
    (eqs diseqs : List (MvPolynomial σ (ZMod p))) :
    List (MvPolynomial (σ ⊕ Fin diseqs.length) (ZMod p)) :=
  eqs.map (MvPolynomial.rename Sum.inl) ++
    (List.finRange diseqs.length).map fun j ↦
      MvPolynomial.X (Sum.inr j) * MvPolynomial.rename Sum.inl (diseqs.get j) - 1

/-- Length of `rabinowitschPolys eqs diseqs`. -/
@[simp]
public theorem rabinowitschPolys_length
    (eqs diseqs : List (MvPolynomial σ (ZMod p))) :
    (rabinowitschPolys eqs diseqs).length = eqs.length + diseqs.length := by
  simp [rabinowitschPolys]

/-- Indexing an original equation entry of `rabinowitschPolys eqs diseqs`. -/
public theorem rabinowitschPolys_get_left
    (eqs diseqs : List (MvPolynomial σ (ZMod p)))
    (i : Fin (rabinowitschPolys eqs diseqs).length) (hi : i.val < eqs.length) :
    (rabinowitschPolys eqs diseqs).get i =
      MvPolynomial.rename Sum.inl (eqs.get ⟨i.val, hi⟩) := by
  rw [List.get_eq_getElem]
  simp only [rabinowitschPolys]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_map]
  rfl

/-- Indexing a Rabinowitsch disequation entry `uⱼ * hⱼ - 1` of `rabinowitschPolys eqs diseqs`. -/
public theorem rabinowitschPolys_get_right
    (eqs diseqs : List (MvPolynomial σ (ZMod p)))
    (j : Fin diseqs.length) (i : Fin (rabinowitschPolys eqs diseqs).length)
    (hi : i.val = eqs.length + j.val) :
    (rabinowitschPolys eqs diseqs).get i =
      MvPolynomial.X (Sum.inr j) * MvPolynomial.rename Sum.inl (diseqs.get j) - 1 := by
  rw [List.get_eq_getElem]
  simp only [rabinowitschPolys]
  rw [List.getElem_append_right (by simp [hi]), List.getElem_map, List.getElem_finRange]
  have hsub : i.val - eqs.length = j.val := by omega
  simp only [List.length_map, List.get_eq_getElem, hsub, Fin.cast_mk, Fin.eta]

/-- Equisatisfiability of the Rabinowitsch trick over any prime field `ZMod p`
(`main.tex:334-343`): a system of polynomial equations `eqs` and disequations `diseqs` is
satisfiable over `ZMod p` iff the equation-only system `rabinowitschPolys eqs diseqs`
has a solution over `ZMod p`. -/
public theorem rabinowitsch_equisatisfiable [Fact p.Prime]
    (eqs diseqs : List (MvPolynomial σ (ZMod p))) :
    ConjSat (eqs.map eqZeroLit ++ diseqs.map neZeroLit) ↔
      ∃ β : σ ⊕ Fin diseqs.length → ZMod p,
        ∀ g ∈ rabinowitschPolys eqs diseqs, MvPolynomial.eval β g = 0 := by
  rw [conjSat_iff]
  constructor
  · rintro ⟨α, hα⟩
    rw [satConj_iff] at hα
    refine ⟨Sum.elim α (fun j ↦ (MvPolynomial.eval α (diseqs.get j))⁻¹), ?_⟩
    intro g hg
    simp only [rabinowitschPolys, List.mem_append, List.mem_map, List.mem_finRange,
      true_and] at hg
    rcases hg with ⟨f, hf, rfl⟩ | ⟨j, rfl⟩
    · rw [MvPolynomial.eval_rename]
      have hmem : eqZeroLit f ∈ eqs.map eqZeroLit ++ diseqs.map neZeroLit :=
        List.mem_append_left _ (List.mem_map_of_mem hf)
      have hsat := hα _ hmem
      simpa [Function.comp_def] using hsat
    · rw [map_sub, map_mul, map_one, MvPolynomial.eval_X, MvPolynomial.eval_rename]
      have hmem : neZeroLit (diseqs.get j) ∈ eqs.map eqZeroLit ++ diseqs.map neZeroLit :=
        List.mem_append_right _ (List.mem_map_of_mem (List.get_mem diseqs j))
      have hsat : MvPolynomial.eval α (diseqs.get j) ≠ 0 :=
        (satLit_neZeroLit α _).mp (hα _ hmem)
      have hcomp : (Sum.elim α (fun k ↦ (MvPolynomial.eval α (diseqs.get k))⁻¹) ∘ Sum.inl) = α :=
        rfl
      rw [hcomp, Sum.elim_inr, inv_mul_cancel₀ hsat, sub_self]
  · rintro ⟨β, hβ⟩
    refine ⟨β ∘ Sum.inl, (satConj_iff _ _).mpr ?_⟩
    intro ℓ hℓ
    simp only [List.mem_append, List.mem_map] at hℓ
    rcases hℓ with ⟨f, hf, rfl⟩ | ⟨h, hh, rfl⟩
    · rw [satLit_eqZeroLit]
      have hg : MvPolynomial.rename Sum.inl f ∈ rabinowitschPolys eqs diseqs :=
        List.mem_append_left _ (List.mem_map_of_mem hf)
      have hev := hβ _ hg
      rw [MvPolynomial.eval_rename] at hev
      exact hev
    · rw [satLit_neZeroLit]
      rcases List.get_of_mem hh with ⟨j, rfl⟩
      have hg : MvPolynomial.X (Sum.inr j) * MvPolynomial.rename Sum.inl (diseqs.get j) - 1 ∈
          rabinowitschPolys eqs diseqs := by
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hev := hβ _ hg
      rw [map_sub, map_mul, map_one, MvPolynomial.eval_X, MvPolynomial.eval_rename,
        sub_eq_zero] at hev
      intro hzero
      rw [hzero, mul_zero] at hev
      exact zero_ne_one hev

/-- Extract the original equation and disequation literals whose multipliers are nonzero
in a Rabinowitsch Nullstellensatz certificate (`main.tex:299-302, 334-343`). -/
public noncomputable def rabinowitschExplanation
    (eqs diseqs : List (MvPolynomial σ (ZMod p)))
    (P : Fin (rabinowitschPolys eqs diseqs).length →
      MvPolynomial (σ ⊕ Fin diseqs.length) (ZMod p)) : List (PolyLit σ p) := by
  classical
  let origLits : List (PolyLit σ p) := eqs.map eqZeroLit ++ diseqs.map neZeroLit
  exact ((List.finRange (rabinowitschPolys eqs diseqs).length).filter
    fun i ↦ decide (P i ≠ 0)).filterMap fun i ↦ origLits[i.val]?

/-- Soundness of conflict explanations extracted from a Rabinowitsch certificate
(`main.tex:299-303, 334-343`): the original equations and disequations with nonzero
multipliers in `1 = ∑ Pᵢ * Rᵢ` form a sound conflict explanation. -/
public theorem rabinowitsch_certificate_explanation_sound [Fact p.Prime]
    (eqs diseqs : List (MvPolynomial σ (ZMod p)))
    (P : Fin (rabinowitschPolys eqs diseqs).length →
      MvPolynomial (σ ⊕ Fin diseqs.length) (ZMod p))
    (hcert : Cslib.Logic.PL.NS.IsProof (rabinowitschPolys eqs diseqs) P 1) :
    IsConflictExplanation (eqs.map eqZeroLit ++ diseqs.map neZeroLit)
      (rabinowitschExplanation eqs diseqs P) := by
  classical
  let origLits : List (PolyLit σ p) := eqs.map eqZeroLit ++ diseqs.map neZeroLit
  have hlen : origLits.length = (rabinowitschPolys eqs diseqs).length := by
    simp [origLits]
  rw [isConflictExplanation_iff, conjSat_iff]
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    simp only [rabinowitschExplanation, List.mem_filterMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hℓ
    rcases hℓ with ⟨i, _, hi⟩
    exact List.mem_of_getElem? hi
  · rintro ⟨α, hα⟩
    rw [satConj_iff] at hα
    let β : σ ⊕ Fin diseqs.length → ZMod p :=
      Sum.elim α (fun j ↦ (MvPolynomial.eval α (diseqs.get j))⁻¹)
    have hsum : MvPolynomial.eval β
        (∑ i : Fin (rabinowitschPolys eqs diseqs).length,
          (rabinowitschPolys eqs diseqs).get i * P i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_mul]
      by_cases hPi : P i = 0
      · simp [hPi]
      · have hi_lt : i.val < origLits.length := by omega
        have hget? : origLits[i.val]? = some (origLits[i.val]'hi_lt) :=
          List.getElem?_eq_getElem hi_lt
        have hmem : origLits[i.val]'hi_lt ∈ rabinowitschExplanation eqs diseqs P := by
          simp only [rabinowitschExplanation, List.mem_filterMap, List.mem_filter,
            List.mem_finRange, true_and, decide_eq_true_eq]
          exact ⟨i, hPi, hget?⟩
        have hsat := hα _ hmem
        -- Split on whether `i` indexes an equation or a disequation.
        by_cases hlt : i.val < eqs.length
        · have horig_eq : origLits[i.val]'hi_lt = eqZeroLit (eqs[i.val]'hlt) := by
            simp only [origLits]
            rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
          have hrab_eq : (rabinowitschPolys eqs diseqs).get i =
              MvPolynomial.rename Sum.inl (eqs[i.val]'hlt) := by
            rw [List.get_eq_getElem]
            simp only [rabinowitschPolys]
            rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
          rw [horig_eq, satLit_eqZeroLit] at hsat
          rw [hrab_eq, MvPolynomial.eval_rename]
          have hcomp : β ∘ Sum.inl = α := rfl
          rw [hcomp, hsat, zero_mul]
        · have hge : eqs.length ≤ i.val := Nat.le_of_not_lt hlt
          have hj_lt : i.val - eqs.length < diseqs.length := by
            have := i.isLt
            have := rabinowitschPolys_length eqs diseqs
            omega
          let j : Fin diseqs.length := ⟨i.val - eqs.length, hj_lt⟩
          have horig_ne : origLits[i.val]'hi_lt = neZeroLit (diseqs.get j) := by
            simp only [origLits]
            rw [List.getElem_append_right (by simp [hge]), List.getElem_map]
            simp [j]
          have hrab_ne : (rabinowitschPolys eqs diseqs).get i =
              MvPolynomial.X (Sum.inr j) * MvPolynomial.rename Sum.inl (diseqs.get j) - 1 := by
            rw [List.get_eq_getElem]
            simp only [rabinowitschPolys]
            rw [List.getElem_append_right (by simp [hge]), List.getElem_map]
            simp [j]
          rw [horig_ne, satLit_neZeroLit] at hsat
          rw [hrab_ne, map_sub, map_mul, map_one, MvPolynomial.eval_X, MvPolynomial.eval_rename]
          have hcomp : β ∘ Sum.inl = α := rfl
          rw [hcomp]
          simp only [β, Sum.elim_inr]
          rw [inv_mul_cancel₀ hsat, sub_self, zero_mul]
    have h1 : MvPolynomial.eval β (1 : MvPolynomial (σ ⊕ Fin diseqs.length) (ZMod p)) = 0 := by
      rw [← hcert]
      exact hsum
    rw [map_one] at h1
    exact one_ne_zero h1

end Rabinowitsch

section Example1

variable (p : ℕ) [Fact p.Prime]

/-- Variables of Example 1 (`main.tex:344-346`) ordered `x > u > v` under `MonomialOrder.lex`
on `Fin 3` (`0 = x`, `1 = u`, `2 = v`). -/
public abbrev ex1X : Fin 3 := 0

/-- Auxiliary variable `u` for `x ≠ 0` in Example 1 (`main.tex:344-346`). -/
public abbrev ex1U : Fin 3 := 1

/-- Auxiliary variable `v` for `x ≠ 1` in Example 1 (`main.tex:344-346`). -/
public abbrev ex1V : Fin 3 := 2

/-- The three polynomials `{u*x - 1, v*(x - 1) - 1, x*(x - 1)}` from Example 1
(`main.tex:344-346`). -/
public noncomputable def example1Polys : Set (MvPolynomial (Fin 3) (ZMod p)) :=
  { MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1,
    MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1,
    MvPolynomial.X ex1X * (MvPolynomial.X ex1X - 1) }

/-- In Example 1 (`main.tex:344-346`), `1` belongs to the ideal generated by
`{u*x - 1, v*(x - 1) - 1, x*(x - 1)}` via an explicit polynomial certificate. -/
public theorem example1_one_mem_span :
    (1 : MvPolynomial (Fin 3) (ZMod p)) ∈ Ideal.span (example1Polys p) := by
  let f1 : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1
  let f2 : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1
  let f3 : MvPolynomial (Fin 3) (ZMod p) := MvPolynomial.X ex1X * (MvPolynomial.X ex1X - 1)
  have hf1 : f1 ∈ Ideal.span (example1Polys p) :=
    Ideal.subset_span (by simp [example1Polys, f1])
  have hf2 : f2 ∈ Ideal.span (example1Polys p) :=
    Ideal.subset_span (by simp [example1Polys, f2])
  have hf3 : f3 ∈ Ideal.span (example1Polys p) :=
    Ideal.subset_span (by simp [example1Polys, f3])
  have hcomb : (1 : MvPolynomial (Fin 3) (ZMod p)) =
      (MvPolynomial.X ex1U * MvPolynomial.X ex1V) * f3 +
      (-(MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1))) * f1 +
      (-1) * f2 := by
    simp only [f1, f2, f3]
    ring
  rw [hcomb]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf3)
    (Ideal.mul_mem_left _ _ hf1)) (Ideal.mul_mem_left _ _ hf2)

/-- Example 1 (`main.tex:344-346`): the asserted literals `{x ≠ 0, x ≠ 1, x*(x - 1) = 0}`
are unsatisfiable over every prime field `ZMod p`. -/
public theorem example1_unsat :
    ¬ ConjSat (p := p)
      [neZeroLit (MvPolynomial.X ()),
       neZeroLit (MvPolynomial.X () - 1),
       eqZeroLit (MvPolynomial.X () * (MvPolynomial.X () - 1))] := by
  rw [conjSat_iff]
  rintro ⟨α, hα⟩
  rw [satConj_iff] at hα
  have hne0 : α () ≠ 0 := by
    have h := (satLit_neZeroLit α _).mp (hα (neZeroLit (MvPolynomial.X ())) (by simp))
    simpa [MvPolynomial.eval_X] using h
  have hne1 : α () - 1 ≠ 0 := by
    have h := (satLit_neZeroLit α _).mp (hα (neZeroLit (MvPolynomial.X () - 1)) (by simp))
    simpa [map_sub, map_one, MvPolynomial.eval_X] using h
  have heq0 : α () * (α () - 1) = 0 := by
    have h := (satLit_eqZeroLit α _).mp
      (hα (eqZeroLit (MvPolynomial.X () * (MvPolynomial.X () - 1))) (by simp))
    simpa [map_mul, map_sub, map_one, MvPolynomial.eval_X] using h
  rcases mul_eq_zero.mp heq0 with h0 | h1
  · exact hne0 h0
  · exact hne1 h1

/-- The retracted basis `G = {u*v + u - v, v*x - v - 1, u*x - 1}` from Example 1
(`main.tex:345-346`) after retracting `x*(x - 1) = 0`. -/
public noncomputable def example1RetractedBasis : Set (MvPolynomial (Fin 3) (ZMod p)) :=
  { MvPolynomial.X ex1U * MvPolynomial.X ex1V + MvPolynomial.X ex1U - MvPolynomial.X ex1V,
    MvPolynomial.X ex1V * MvPolynomial.X ex1X - MvPolynomial.X ex1V - 1,
    MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1 }

/-- Helper: exponent `Finsupp` for a 3-variable monomial `(a, b, c)`. -/
private noncomputable def deg3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single ex1X a + Finsupp.single ex1U b + Finsupp.single ex1V c

private lemma deg3_apply_0 (a b c : ℕ) : deg3 a b c 0 = a := by
  simp [deg3, ex1X, ex1U, ex1V]

private lemma deg3_apply_1 (a b c : ℕ) : deg3 a b c 1 = b := by
  simp [deg3, ex1X, ex1U, ex1V]

private lemma deg3_apply_2 (a b c : ℕ) : deg3 a b c 2 = c := by
  simp [deg3, ex1X, ex1U, ex1V]

private lemma deg3_lex_lt {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) ∨ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ < c₂)) :
    deg3 a₁ b₁ c₁ ≺[MonomialOrder.lex] deg3 a₂ b₂ c₂ := by
  rw [MonomialOrder.lex_lt_iff]
  rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨0, fun j hj ↦ ?_, by simpa [deg3_apply_0] using h1⟩
    omega
  · refine ⟨1, fun j hj ↦ ?_, by simpa [deg3_apply_1] using h2⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [deg3_apply_0, h1]
  · refine ⟨2, fun j hj ↦ ?_, by simpa [deg3_apply_2] using h3⟩
    fin_cases j
    · simp [deg3_apply_0, h1]
    · simp [deg3_apply_1, h2]
    · exact absurd hj (by decide)

private lemma deg3_not_le {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : a₂ < a₁ ∨ b₂ < b₁ ∨ c₂ < c₁) : ¬ deg3 a₁ b₁ c₁ ≤ deg3 a₂ b₂ c₂ := by
  intro hle
  rcases h with h1 | h2 | h3
  · have := hle 0; simp [deg3_apply_0] at this; omega
  · have := hle 1; simp [deg3_apply_1] at this; omega
  · have := hle 2; simp [deg3_apply_2] at this; omega

private lemma monomial_deg3_eq (a b c : ℕ) (r : ZMod p) :
    MvPolynomial.monomial (deg3 a b c) r =
      MvPolynomial.C r * MvPolynomial.X ex1X ^ a *
      MvPolynomial.X ex1U ^ b * MvPolynomial.X ex1V ^ c := by
  simp only [deg3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma ex1_g1_eq :
    (MvPolynomial.X ex1U * MvPolynomial.X ex1V + MvPolynomial.X ex1U -
      MvPolynomial.X ex1V : MvPolynomial (Fin 3) (ZMod p)) =
      MvPolynomial.monomial (deg3 0 1 1) 1 +
      (MvPolynomial.monomial (deg3 0 1 0) 1 + MvPolynomial.monomial (deg3 0 0 1) (-1)) := by
  simp only [monomial_deg3_eq, map_one, map_neg, pow_zero, pow_one, one_mul, mul_one]
  ring

private lemma ex1_g2_eq :
    (MvPolynomial.X ex1V * MvPolynomial.X ex1X - MvPolynomial.X ex1V - 1 :
      MvPolynomial (Fin 3) (ZMod p)) =
      MvPolynomial.monomial (deg3 1 0 1) 1 +
      (MvPolynomial.monomial (deg3 0 0 1) (-1) + MvPolynomial.monomial (deg3 0 0 0) (-1)) := by
  simp only [monomial_deg3_eq, map_one, map_neg, pow_zero, pow_one, one_mul, mul_one]
  ring

private lemma ex1_g3_eq :
    (MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1 : MvPolynomial (Fin 3) (ZMod p)) =
      MvPolynomial.monomial (deg3 1 1 0) 1 + MvPolynomial.monomial (deg3 0 0 0) (-1) := by
  simp only [monomial_deg3_eq, map_one, map_neg, pow_zero, pow_one, one_mul, mul_one]
  ring

private lemma deg_and_lc_of_monomial_add {d : Fin 3 →₀ ℕ}
    {r : MvPolynomial (Fin 3) (ZMod p)}
    (hr : ∀ c ∈ r.support, c ≺[MonomialOrder.lex] d) :
    MonomialOrder.lex.degree (MvPolynomial.monomial d (1 : ZMod p) + r) = d ∧
    MonomialOrder.lex.leadingCoeff (MvPolynomial.monomial d (1 : ZMod p) + r) = 1 := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hrc : r.coeff d = 0 := by
    by_contra hne
    exact lt_irrefl _ (hr d (MvPolynomial.mem_support_iff.mpr hne))
  have hcoeff_add : ∀ (q₁ q₂ : MvPolynomial (Fin 3) (ZMod p)) (m : Fin 3 →₀ ℕ),
      (q₁ + q₂).coeff m = q₁.coeff m + q₂.coeff m := fun _ _ _ ↦ rfl
  have hd_mem : d ∈ (MvPolynomial.monomial d (1 : ZMod p) + r).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_add, MvPolynomial.coeff_monomial]
    simp only [↓reduceIte, hrc, add_zero]
    exact h1
  have hdeg : MonomialOrder.lex.degree (MvPolynomial.monomial d (1 : ZMod p) + r) = d := by
    apply MonomialOrder.lex.toSyn.injective
    apply le_antisymm
    · rw [MonomialOrder.degree_le_iff]
      intro c hc
      by_cases hcd : c = d
      · subst hcd; exact le_rfl
      · have hcr : c ∈ r.support := by
          rw [MvPolynomial.mem_support_iff] at hc ⊢
          rw [hcoeff_add, MvPolynomial.coeff_monomial] at hc
          simp only [Ne.symm hcd, ↓reduceIte, zero_add] at hc
          exact hc
        exact le_of_lt (hr c hcr)
    · exact MonomialOrder.le_degree hd_mem
  refine ⟨hdeg, ?_⟩
  rw [MonomialOrder.leadingCoeff, hdeg, hcoeff_add, MvPolynomial.coeff_monomial]
  simp only [↓reduceIte, hrc, add_zero]

private lemma support_monomial_subset (d : Fin 3 →₀ ℕ) (c : ZMod p) :
    (MvPolynomial.monomial d c).support ⊆ {d} := by
  intro x hx
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hx
  by_contra hne
  rw [Finset.mem_singleton] at hne
  simp only [Ne.symm hne, ↓reduceIte] at hx
  exact hx rfl

private lemma support_add_subset {f g : MvPolynomial (Fin 3) (ZMod p)}
    {s t : Finset (Fin 3 →₀ ℕ)} (hf : f.support ⊆ s) (hg : g.support ⊆ t) :
    (f + g).support ⊆ s ∪ t :=
  (MvPolynomial.support_add).trans (Finset.union_subset_union hf hg)

/-- Example 1 (`main.tex:345-346`): after retracting `x*(x - 1) = 0`, the set
`G = {u*v + u - v, v*x - v - 1, u*x - 1}` is the exact reduced Gröbner basis of
`⟨u*x - 1, v*(x - 1) - 1⟩` with respect to the lexicographical order `x > u > v`,
and `G ≠ {1}`. -/
public theorem example1_retracted_reducedGroebnerBasis :
    MonomialOrder.lex.IsReducedGroebnerBasis (example1RetractedBasis p)
      (Ideal.span {MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1,
                   MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1}) ∧
    example1RetractedBasis p ≠ {1} := by
  let g1 : MvPolynomial (Fin 3) (ZMod p) :=
    MvPolynomial.X ex1U * MvPolynomial.X ex1V + MvPolynomial.X ex1U - MvPolynomial.X ex1V
  let g2 : MvPolynomial (Fin 3) (ZMod p) :=
    MvPolynomial.X ex1V * MvPolynomial.X ex1X - MvPolynomial.X ex1V - 1
  let g3 : MvPolynomial (Fin 3) (ZMod p) :=
    MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1
  have hGdef : example1RetractedBasis p = {g1, g2, g3} := rfl
  -- Leading degrees and coefficients of g1, g2, g3.
  have hg1_dl : MonomialOrder.lex.degree g1 = deg3 0 1 1 ∧
      MonomialOrder.lex.leadingCoeff g1 = 1 := by
    rw [show g1 = _ from ex1_g1_eq p]
    refine deg_and_lc_of_monomial_add p fun c hc ↦ ?_
    have hsub := support_add_subset p (support_monomial_subset p (deg3 0 1 0) 1)
      (support_monomial_subset p (deg3 0 0 1) (-1)) hc
    simp only [Finset.mem_union, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl
    · exact deg3_lex_lt (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))
    · exact deg3_lex_lt (Or.inr (Or.inl ⟨rfl, by omega⟩))
  have hg2_dl : MonomialOrder.lex.degree g2 = deg3 1 0 1 ∧
      MonomialOrder.lex.leadingCoeff g2 = 1 := by
    rw [show g2 = _ from ex1_g2_eq p]
    refine deg_and_lc_of_monomial_add p fun c hc ↦ ?_
    have hsub := support_add_subset p (support_monomial_subset p (deg3 0 0 1) (-1))
      (support_monomial_subset p (deg3 0 0 0) (-1)) hc
    simp only [Finset.mem_union, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl
    · exact deg3_lex_lt (Or.inl (by omega))
    · exact deg3_lex_lt (Or.inl (by omega))
  have hg3_dl : MonomialOrder.lex.degree g3 = deg3 1 1 0 ∧
      MonomialOrder.lex.leadingCoeff g3 = 1 := by
    rw [show g3 = _ from ex1_g3_eq p]
    refine deg_and_lc_of_monomial_add p fun c hc ↦ ?_
    have hsub := support_monomial_subset p (deg3 0 0 0) (-1) hc
    simp only [Finset.mem_singleton] at hsub
    subst hsub
    exact deg3_lex_lt (Or.inl (by omega))
  have hg1_ne : g1 ≠ 0 := by
    intro h0; have := hg1_dl.2; rw [h0, MonomialOrder.leadingCoeff_zero] at this
    exact zero_ne_one this
  have hg2_ne : g2 ≠ 0 := by
    intro h0; have := hg2_dl.2; rw [h0, MonomialOrder.leadingCoeff_zero] at this
    exact zero_ne_one this
  have hg3_ne : g3 ≠ 0 := by
    intro h0; have := hg3_dl.2; rw [h0, MonomialOrder.leadingCoeff_zero] at this
    exact zero_ne_one this
  -- Supports of g1, g2, g3.
  have hsup1 : g1.support ⊆ {deg3 0 1 1, deg3 0 1 0, deg3 0 0 1} := by
    rw [show g1 = _ from ex1_g1_eq p]
    refine (support_add_subset p (support_monomial_subset p (deg3 0 1 1) 1)
      (support_add_subset p (support_monomial_subset p (deg3 0 1 0) 1)
        (support_monomial_subset p (deg3 0 0 1) (-1)))).trans ?_
    intro x hx; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    tauto
  have hsup2 : g2.support ⊆ {deg3 1 0 1, deg3 0 0 1, deg3 0 0 0} := by
    rw [show g2 = _ from ex1_g2_eq p]
    refine (support_add_subset p (support_monomial_subset p (deg3 1 0 1) 1)
      (support_add_subset p (support_monomial_subset p (deg3 0 0 1) (-1))
        (support_monomial_subset p (deg3 0 0 0) (-1)))).trans ?_
    intro x hx; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    tauto
  have hsup3 : g3.support ⊆ {deg3 1 1 0, deg3 0 0 0} := by
    rw [show g3 = _ from ex1_g3_eq p]
    refine (support_add_subset p (support_monomial_subset p (deg3 1 1 0) 1)
      (support_monomial_subset p (deg3 0 0 0) (-1))).trans ?_
    intro x hx; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    tauto
  -- Ideal equality: Ideal.span {g1, g2, g3} = Ideal.span {u*x - 1, v*(x - 1) - 1}.
  have hspan_eq : Ideal.span (example1RetractedBasis p) =
      Ideal.span {MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1,
                  MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro q hq
      have hmem3 : g3 ∈ Ideal.span {MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1,
          MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1} :=
        Ideal.subset_span (by simp [g3])
      have hmem2 : g2 ∈ Ideal.span {MvPolynomial.X ex1U * MvPolynomial.X ex1X - 1,
          MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1} := by
        have heq : g2 = MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1 := by
          simp only [g2]; ring
        rw [heq]; exact Ideal.subset_span (by simp)
      simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have hg1_comb : g1 = MvPolynomial.X ex1V * g3 + (-MvPolynomial.X ex1U) * g2 := by
          simp only [g1, g2, g3]; ring
        rw [hg1_comb]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem3) (Ideal.mul_mem_left _ _ hmem2)
      · exact hmem2
      · exact hmem3
    · rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact Ideal.subset_span (by simp [hGdef, g3])
      · have heq : MvPolynomial.X ex1V * (MvPolynomial.X ex1X - 1) - 1 = g2 := by
          simp only [g2]; ring
        rw [heq]; exact Ideal.subset_span (by simp [hGdef, g2])
  -- Helper for proving `IsRemainder s G 0` from explicit combination with bounded degrees.
  have hGB : MonomialOrder.lex.IsGroebnerBasis (example1RetractedBasis p)
      (Ideal.span (example1RetractedBasis p)) := by
    apply MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
    · intro g hg _
      simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · rw [hg1_dl.2]; exact isUnit_one
      · rw [hg2_dl.2]; exact isUnit_one
      · rw [hg3_dl.2]; exact isUnit_one
    · intro a ha b hb
      -- Helper to close `IsRemainder f G 0` via a Finsupp combination over `G`.
      have hrem_of_self : ∀ g ∈ example1RetractedBasis p,
          MonomialOrder.lex.IsRemainder g (example1RetractedBasis p) 0 := by
        intro g hg
        rw [MonomialOrder.isRemainder_iff]
        refine ⟨⟨Finsupp.single ⟨g, hg⟩ 1, by simp, fun b' ↦ ?_⟩, fun c hc ↦ by simp at hc⟩
        by_cases hbg : b' = ⟨g, hg⟩
        · subst hbg; simp
        · simp [Finsupp.single_eq_of_ne hbg]
      have hrem_of_neg_self : ∀ g ∈ example1RetractedBasis p,
          MonomialOrder.lex.IsRemainder (-g) (example1RetractedBasis p) 0 := by
        intro g hg
        rw [MonomialOrder.isRemainder_iff]
        refine ⟨⟨Finsupp.single ⟨g, hg⟩ (-1), by simp, fun b' ↦ ?_⟩, fun c hc ↦ by simp at hc⟩
        by_cases hbg : b' = ⟨g, hg⟩
        · subst hbg; simp [MonomialOrder.withBotDegree_neg]
        · simp [Finsupp.single_eq_of_ne hbg]
      -- Compute the 3 unordered S-polynomials; symmetric pairs are negatives.
      have hsup12 : deg3 0 1 1 ⊔ deg3 1 0 1 = deg3 1 1 1 := by
        ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
      have hsup13 : deg3 0 1 1 ⊔ deg3 1 1 0 = deg3 1 1 1 := by
        ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
      have hsup23 : deg3 1 0 1 ⊔ deg3 1 1 0 = deg3 1 1 1 := by
        ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
      have hs12 : MonomialOrder.lex.sPolynomial g1 g2 = g1 + g3 - g2 := by
        rw [MonomialOrder.sPolynomial_def, hg1_dl.1, hg1_dl.2, hg2_dl.1, hg2_dl.2, hsup12]
        have hsub1 : deg3 1 1 1 - deg3 0 1 1 = deg3 1 0 0 := by
          ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
        have hsub2 : deg3 1 1 1 - deg3 1 0 1 = deg3 0 1 0 := by
          ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
        rw [hsub1, hsub2, monomial_deg3_eq, monomial_deg3_eq]
        simp only [g1, g2, g3, map_one, pow_zero, pow_one, one_mul, mul_one]; ring
      have hs13 : MonomialOrder.lex.sPolynomial g1 g3 = g3 - g2 := by
        rw [MonomialOrder.sPolynomial_def, hg1_dl.1, hg1_dl.2, hg3_dl.1, hg3_dl.2, hsup13]
        have hsub1 : deg3 1 1 1 - deg3 0 1 1 = deg3 1 0 0 := by
          ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
        have hsub2 : deg3 1 1 1 - deg3 1 1 0 = deg3 0 0 1 := by
          ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
        rw [hsub1, hsub2, monomial_deg3_eq, monomial_deg3_eq]
        simp only [g1, g2, g3, map_one, pow_zero, pow_one, one_mul, mul_one]; ring
      have hs23 : MonomialOrder.lex.sPolynomial g2 g3 = -g1 := by
        rw [MonomialOrder.sPolynomial_def, hg2_dl.1, hg2_dl.2, hg3_dl.1, hg3_dl.2, hsup23]
        have hsub1 : deg3 1 1 1 - deg3 1 0 1 = deg3 0 1 0 := by
          ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
        have hsub2 : deg3 1 1 1 - deg3 1 1 0 = deg3 0 0 1 := by
          ext i; fin_cases i <;> simp [deg3_apply_0, deg3_apply_1, deg3_apply_2]
        rw [hsub1, hsub2, monomial_deg3_eq, monomial_deg3_eq]
        simp only [g1, g2, g3, map_one, pow_zero, pow_one, one_mul, mul_one]; ring
      have hs_symm : ∀ u v : MvPolynomial (Fin 3) (ZMod p),
          MonomialOrder.lex.sPolynomial u v = -MonomialOrder.lex.sPolynomial v u := by
        intro u v; simp only [MonomialOrder.sPolynomial_def, sup_comm]; ring
      have hdeg_g3_gt_g2 : deg3 1 0 1 ≺[MonomialOrder.lex] deg3 1 1 0 :=
        deg3_lex_lt (Or.inr (Or.inl ⟨rfl, by omega⟩))
      have hdeg_g3_gt_g1 : deg3 0 1 1 ≺[MonomialOrder.lex] deg3 1 1 0 :=
        deg3_lex_lt (Or.inl (by omega))
      have hdeg_s13 : MonomialOrder.lex.degree (g3 - g2) = deg3 1 1 0 := by
        rw [MonomialOrder.degree_sub_of_lt (by rw [hg2_dl.1, hg3_dl.1]; exact hdeg_g3_gt_g2),
          hg3_dl.1]
      have hne_s13 : g3 - g2 ≠ 0 := by
        intro h0
        have hlc : MonomialOrder.lex.leadingCoeff (g3 - g2) = 1 := by
          rw [MonomialOrder.leadingCoeff_sub_of_lt
            (by rw [hg2_dl.1, hg3_dl.1]; exact hdeg_g3_gt_g2), hg3_dl.2]
        rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
        exact zero_ne_one hlc
      have hdeg_s12 : MonomialOrder.lex.degree (g1 + g3 - g2) = deg3 1 1 0 := by
        have heq : g1 + g3 - g2 = (g3 - g2) + g1 := by ring
        rw [heq]
        have hlt : MonomialOrder.lex.degree g1 ≺[MonomialOrder.lex]
            MonomialOrder.lex.degree (g3 - g2) := by
          rw [hg1_dl.1, hdeg_s13]; exact hdeg_g3_gt_g1
        rw [MonomialOrder.degree_add_of_lt hlt, hdeg_s13]
      have hne_s12 : g1 + g3 - g2 ≠ 0 := by
        intro h0
        have heq : g1 + g3 - g2 = (g3 - g2) + g1 := by ring
        have hlt : MonomialOrder.lex.degree g1 ≺[MonomialOrder.lex]
            MonomialOrder.lex.degree (g3 - g2) := by
          rw [hg1_dl.1, hdeg_s13]; exact hdeg_g3_gt_g1
        have hlc : MonomialOrder.lex.leadingCoeff (g1 + g3 - g2) = 1 := by
          rw [heq, MonomialOrder.leadingCoeff_add_of_lt hlt,
            MonomialOrder.leadingCoeff_sub_of_lt
              (by rw [hg2_dl.1, hg3_dl.1]; exact hdeg_g3_gt_g2), hg3_dl.2]
        rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
        exact zero_ne_one hlc
      have hg1_mem : g1 ∈ example1RetractedBasis p := by simp [hGdef]
      have hg2_mem : g2 ∈ example1RetractedBasis p := by simp [hGdef]
      have hg3_mem : g3 ∈ example1RetractedBasis p := by simp [hGdef]
      have h12_ne : g1 ≠ g2 := by
        intro h; have := congrArg MonomialOrder.lex.degree h
        rw [hg1_dl.1, hg2_dl.1] at this
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) this
        simp [deg3_apply_0] at h0
      have h13_ne : g1 ≠ g3 := by
        intro h; have := congrArg MonomialOrder.lex.degree h
        rw [hg1_dl.1, hg3_dl.1] at this
        have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) this
        simp [deg3_apply_0] at h0
      have h23_ne : g2 ≠ g3 := by
        intro h; have := congrArg MonomialOrder.lex.degree h
        rw [hg2_dl.1, hg3_dl.1] at this
        have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) this
        simp [deg3_apply_1] at h1
      have hrem_lin3 : ∀ (c1 c2 c3 : ZMod p),
          c3 ≠ 0 →
          MonomialOrder.lex.degree (C c1 * g1 + C c2 * g2 + C c3 * g3) = deg3 1 1 0 →
          C c1 * g1 + C c2 * g2 + C c3 * g3 ≠ 0 →
          MonomialOrder.lex.IsRemainder (C c1 * g1 + C c2 * g2 + C c3 * g3)
            (example1RetractedBasis p) 0 := by
        intro c1 c2 c3 _ hdeg_tot hne_tot
        rw [MonomialOrder.isRemainder_iff]
        let coeffMap : example1RetractedBasis p →₀ MvPolynomial (Fin 3) (ZMod p) :=
          Finsupp.single ⟨g1, hg1_mem⟩ (C c1) +
          Finsupp.single ⟨g2, hg2_mem⟩ (C c2) +
          Finsupp.single ⟨g3, hg3_mem⟩ (C c3)
        refine ⟨⟨coeffMap, ?_, ?_⟩, fun c hc ↦ by simp at hc⟩
        · simp only [coeffMap, add_zero, map_add, Finsupp.linearCombination_single, smul_eq_mul]
        · intro b'
          rcases b' with ⟨bv, hbv⟩
          have hbv_cases := hbv
          simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hbv_cases
          have hwb_of_ne : ∀ {q : MvPolynomial (Fin 3) (ZMod p)}, q ≠ 0 →
              MonomialOrder.lex.withBotDegree q = ↑(MonomialOrder.lex.degree q) := by
            intro q hq
            rcases hqwb : MonomialOrder.lex.withBotDegree q with _ | a
            · exact absurd ((MonomialOrder.withBotDegree_eq_bot_iff (m := MonomialOrder.lex) q).mp
                hqwb) hq
            · have hd := MonomialOrder.degree_eq_unbotD_withBotDegree (m := MonomialOrder.lex)
                (f := q)
              rw [hqwb] at hd
              rw [hd]
              rfl
          have hwb_tot : MonomialOrder.lex.withBotDegree (C c1 * g1 + C c2 * g2 + C c3 * g3) =
              ↑(deg3 1 1 0) := by
            rw [← hdeg_tot]
            exact hwb_of_ne hne_tot
          rcases hbv_cases with rfl | rfl | rfl
          · have hval : coeffMap ⟨g1, hbv⟩ = C c1 := by
              simp [coeffMap, Subtype.mk.injEq, h12_ne, h13_ne]
            rw [hval, hwb_tot]
            by_cases hc1 : c1 = 0
            · simp [hc1]
            · have hwb_c : MonomialOrder.lex.withBotDegree (C c1 : MvPolynomial (Fin 3) (ZMod p)) =
                  (0 : WithBot (Fin 3 →₀ ℕ)) := by
                simp [MonomialOrder.withBotDegree_C, hc1]
              have hwb_g : MonomialOrder.lex.withBotDegree g1 = ↑(deg3 0 1 1) := by
                rw [← hg1_dl.1]
                exact hwb_of_ne hg1_ne
              rw [hwb_g, hwb_c]
              simpa [MonomialOrder.toWithBotSyn] using le_of_lt hdeg_g3_gt_g1
          · have hval : coeffMap ⟨g2, hbv⟩ = C c2 := by
              simp [coeffMap, Subtype.mk.injEq, h12_ne.symm, h23_ne]
            rw [hval, hwb_tot]
            by_cases hc2 : c2 = 0
            · simp [hc2]
            · have hwb_c : MonomialOrder.lex.withBotDegree (C c2 : MvPolynomial (Fin 3) (ZMod p)) =
                  (0 : WithBot (Fin 3 →₀ ℕ)) := by
                simp [MonomialOrder.withBotDegree_C, hc2]
              have hwb_g : MonomialOrder.lex.withBotDegree g2 = ↑(deg3 1 0 1) := by
                rw [← hg2_dl.1]
                exact hwb_of_ne hg2_ne
              rw [hwb_g, hwb_c]
              simpa [MonomialOrder.toWithBotSyn] using le_of_lt hdeg_g3_gt_g2
          · have hval : coeffMap ⟨g3, hbv⟩ = C c3 := by
              simp [coeffMap, Subtype.mk.injEq, h13_ne.symm, h23_ne.symm]
            rw [hval, hwb_tot]
            by_cases hc3 : c3 = 0
            · simp [hc3]
            · have hwb_c : MonomialOrder.lex.withBotDegree (C c3 : MvPolynomial (Fin 3) (ZMod p)) =
                  (0 : WithBot (Fin 3 →₀ ℕ)) := by
                simp [MonomialOrder.withBotDegree_C, hc3]
              have hwb_g : MonomialOrder.lex.withBotDegree g3 = ↑(deg3 1 1 0) := by
                rw [← hg3_dl.1]
                exact hwb_of_ne hg3_ne
              rw [hwb_g, hwb_c]
              simp [MonomialOrder.toWithBotSyn]
      simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · simp [MonomialOrder.sPolynomial_self]
      · rw [hs12]
        have heq : g1 + g3 - g2 = C 1 * g1 + C (-1) * g2 + C 1 * g3 := by simp; ring
        rw [heq]
        exact hrem_lin3 1 (-1) 1 one_ne_zero (by rw [← heq]; exact hdeg_s12)
          (by rw [← heq]; exact hne_s12)
      · rw [hs13]
        have heq : g3 - g2 = C 0 * g1 + C (-1) * g2 + C 1 * g3 := by simp; ring
        rw [heq]
        exact hrem_lin3 0 (-1) 1 one_ne_zero (by rw [← heq]; exact hdeg_s13)
          (by rw [← heq]; exact hne_s13)
      · rw [hs_symm g2 g1, hs12]
        have heq : -(g1 + g3 - g2) = C (-1) * g1 + C 1 * g2 + C (-1) * g3 := by simp; ring
        rw [heq]
        exact hrem_lin3 (-1) 1 (-1) (neg_ne_zero.mpr one_ne_zero)
          (by rw [← heq, MonomialOrder.degree_neg]; exact hdeg_s12)
          (by rw [← heq]; exact neg_ne_zero.mpr hne_s12)
      · simp [MonomialOrder.sPolynomial_self]
      · rw [hs23]
        exact hrem_of_neg_self g1 hg1_mem
      · rw [hs_symm g3 g1, hs13]
        have heq : -(g3 - g2) = C 0 * g1 + C 1 * g2 + C (-1) * g3 := by simp; ring
        rw [heq]
        exact hrem_lin3 0 1 (-1) (neg_ne_zero.mpr one_ne_zero)
          (by rw [← heq, MonomialOrder.degree_neg]; exact hdeg_s13)
          (by rw [← heq]; exact neg_ne_zero.mpr hne_s13)
      · rw [hs_symm g3 g2, hs23, neg_neg]
        exact hrem_of_self g1 hg1_mem
      · simp [MonomialOrder.sPolynomial_self]
  -- Assemble IsReducedGroebnerBasis and G ≠ {1}.
  rw [← hspan_eq]
  refine ⟨⟨hGB, ?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hg1_ne
    · exact hg2_ne
    · exact hg3_ne
  · intro g hg
    simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hg1_dl.2
    · exact hg2_dl.2
    · exact hg3_dl.2
  · intro g hg c hc h hh hne
    simp only [hGdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hg hh
    rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [hg2_dl.1]
      have hc' := hsup1 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact deg3_not_le (Or.inl (by omega))
    · rw [hg3_dl.1]
      have hc' := hsup1 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact deg3_not_le (Or.inl (by omega))
    · rw [hg1_dl.1]
      have hc' := hsup2 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact deg3_not_le (Or.inr (Or.inl (by omega)))
    · exact absurd rfl hne
    · rw [hg3_dl.1]
      have hc' := hsup2 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact deg3_not_le (Or.inr (Or.inl (by omega)))
    · rw [hg1_dl.1]
      have hc' := hsup3 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl <;> exact deg3_not_le (Or.inr (Or.inr (by omega)))
    · rw [hg2_dl.1]
      have hc' := hsup3 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl <;> exact deg3_not_le (Or.inr (Or.inr (by omega)))
    · exact absurd rfl hne
  · intro hEq
    have hmem : g3 ∈ ({1} : Set (MvPolynomial (Fin 3) (ZMod p))) := by
      rw [← hEq]; simp [hGdef]
    rw [Set.mem_singleton_iff] at hmem
    have hdeg := congrArg MonomialOrder.lex.degree hmem
    rw [hg3_dl.1, MonomialOrder.degree_one] at hdeg
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hdeg
    simp [deg3_apply_0] at h0

end Example1

end Papers.arxiv_2604_26709

end
