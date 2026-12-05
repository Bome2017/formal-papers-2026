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

public import PaperLib.RingTheory.MvPolynomial.MonomialIntegralClosure
public import Papers.arxiv_2606_08009.ACIDichotomy

import Mathlib.Data.Rat.Floor

/-!
# Integral Closure Properties of Almost Complete Intersection Monomial Ideals

Over a commutative integral domain `k` and a finite variable index type `V`, this module develops
the polyhedral and minimal-generator structure of the integral closure `I.integralClosureIdeal` of
an almost complete intersection (ACI) monomial ideal `I : Ideal (MvPolynomial V k)`:

1. **General Newton polyhedron and minimal-generator bounds**:
   properness and non-triviality preservation for `Ideal.integralClosureIdeal`, representation of
   every minimal monomial exponent of `I.integralClosureIdeal` as `MvPolynomial.ceilExponent p` for
   some `p ∈ MvPolynomial.newtonPolyhedron I`, coordinatewise and least-common-multiple bounds over
   `MvPolynomial.minimalMonomialFinset I`, and rational convex-combination characterizations of
   `MvPolynomial.newtonPolyhedron I` and `MvPolynomial.monomialUpperSet I.integralClosureIdeal`
   indexed by `Fin (q + 1)` for `IsACIGeneratorTuple k I u`.
2. **Persistence of the regular-sequence generators in `G(Ī)` and generator-count inequality**:
   every `u i.castSucc` (`i : Fin q`) remains a minimal monomial generator of
   `I.integralClosureIdeal`, some minimal generator `v₀ ≤ u (Fin.last q)` of
   `I.integralClosureIdeal` is distinct from all `u i.castSucc`, and
   `q + 1 = (MvPolynomial.minimalMonomialFinset I).card ≤
   (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal).card`.
3. **Support-pruning decomposition in `Ī` and concrete 8-variable benchmark**:
   for an ACI tuple in `IsMinimalLcmDivisibleACITuple u s` form, shifting convex weight from `u_h`
   to `u_{q+1}` eliminates variables in `supp(u_h) \ supp(u_{q+1})` without increasing exponents on
   `supp(u_h) ∩ supp(u_{q+1})`, illustrated on `example111Ideal` in `MvPolynomial (Fin 8) k`.
4. **All-or-nothing support vanishing on minimal generators of `Ī`, counterexample for
   non-minimal monomials, and 10-variable benchmark**:
   if a minimal monomial generator `u'` of `I.integralClosureIdeal` vanishes at some variable in
   `supp(u_i) ∩ supp(u_{q+1})`, then `Disjoint u'.support (u i.castSucc).support` and
   `u' ≤ (Finset.univ.erase i).sup (u ∘ Fin.castSucc)`; a counterexample on `example111Ideal ℚ`
   shows minimality of `u'` cannot be omitted, and `example113Ideal` in `MvPolynomial (Fin 10) k`
   illustrates the theorem across all minimal generators.
5. **Integral-closure support condition for regularity bounds**:
   `ACITupleIntegralClosureCondition` and `ACIIntegralClosureCondition`.

## Main declarations

- `Papers.arxiv_2606_08009.integralClosureIdeal_ne_top`,
  `Papers.arxiv_2606_08009.integralClosureIdeal_ne_bot`,
  `Papers.arxiv_2606_08009.eq_ceilExponent_of_mem_minimalMonomialExponents_integralClosureIdeal`,
  `Papers.arxiv_2606_08009.apply_le_sup_of_mem_minimalMonomialExponents_integralClosureIdeal`,
  `Papers.arxiv_2606_08009.le_monomialLcm_of_mem_minimalMonomialExponents_integralClosureIdeal`,
  `Papers.arxiv_2606_08009.monomialLcm_minimalMonomialFinset_integralClosureIdeal_le`,
  `Papers.arxiv_2606_08009.IsACIGeneratorTuple.mem_newtonPolyhedron_iff`,
  `Papers.arxiv_2606_08009.IsACIGeneratorTuple.mem_monomialUpperSet_integralClosureIdeal_iff`.
- `IsACIGeneratorTuple.castSucc_mem_minimalMonomialExponents_integralClosureIdeal`,
  `IsACIGeneratorTuple.exists_minimal_integralClosure_le_last_ne_castSucc`,
  `IsACIGeneratorTuple.card_minimalMonomialFinset`,
  `IsACIGeneratorTuple.card_minimalMonomialFinset_le_integralClosureIdeal`.
- `IsACIGeneratorTuple.exists_mem_integralClosure_le_inter_and_disjoint`,
  `IsACIGeneratorTuple.exists_minimal_integralClosure_le_inter_and_disjoint`,
  `Papers.arxiv_2606_08009.example111Tuple`, `Papers.arxiv_2606_08009.example111Ideal`,
  `Papers.arxiv_2606_08009.isACIGeneratorTuple_example111Ideal`,
  `Papers.arxiv_2606_08009.isMinimalLcmDivisibleACITuple_example111Ideal`,
  `Papers.arxiv_2606_08009.example111Ideal_support_pruning_witness_zero`,
  `Papers.arxiv_2606_08009.example111Ideal_support_pruning_witness_one`.
- `IsACIGeneratorTuple.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero`,
  `IsACIGeneratorTuple.le_erase_sup_of_mem_minimal_integralClosure_of_disjoint`,
  `IsACIGeneratorTuple.le_erase_sup_of_mem_minimal_integralClosure_of_eq_zero`,
  `Papers.arxiv_2606_08009.lemma112_nonminimal_counterexample`,
  `Papers.arxiv_2606_08009.example113Tuple`, `Papers.arxiv_2606_08009.example113Ideal`,
  `Papers.arxiv_2606_08009.isACIGeneratorTuple_example113Ideal`,
  `Papers.arxiv_2606_08009.isMinimalLcmDivisibleACITuple_example113Ideal`,
  `Papers.arxiv_2606_08009.mem_minimalMonomialExponents_integralClosure_example113`,
  `Papers.arxiv_2606_08009.example113Ideal_vanishing_of_mem_minimal_integralClosure`.
- `Papers.arxiv_2606_08009.ACITupleIntegralClosureCondition`,
  `Papers.arxiv_2606_08009.aciTupleIntegralClosureCondition_iff_forall`,
  `Papers.arxiv_2606_08009.ACIIntegralClosureCondition`,
  `Papers.arxiv_2606_08009.aciTupleIntegralClosureCondition_example113Ideal`,
  `Papers.arxiv_2606_08009.aciIntegralClosureCondition_example113Ideal`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
lines 252–305):
- Remark 1.9 (`\label{remark1.5}`, lines 252–254):
  `IsACIGeneratorTuple.castSucc_mem_minimalMonomialExponents_integralClosureIdeal`,
  `IsACIGeneratorTuple.exists_minimal_integralClosure_le_last_ne_castSucc`,
  `IsACIGeneratorTuple.card_minimalMonomialFinset`,
  `IsACIGeneratorTuple.card_minimalMonomialFinset_le_integralClosureIdeal`.
- Lemma 1.10 (`\label{lemma1.5}`, lines 257–263):
  `IsACIGeneratorTuple.exists_mem_integralClosure_le_inter_and_disjoint`,
  `IsACIGeneratorTuple.exists_minimal_integralClosure_le_inter_and_disjoint`.
- Example 1.11 (lines 267–275):
  `example111Tuple`, `example111Ideal`, `isACIGeneratorTuple_example111Ideal`,
  `isMinimalLcmDivisibleACITuple_example111Ideal`, `support_inter_example111Tuple`,
  `example111Ideal_generators_mem_integralClosure`,
  `example111Ideal_support_pruning_witness_zero`,
  `example111Ideal_support_pruning_witness_one`.
- Lemma 1.12 (`\label{lemma1.6}`, lines 277–283):
  `IsACIGeneratorTuple.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero`,
  `IsACIGeneratorTuple.le_erase_sup_of_mem_minimal_integralClosure_of_disjoint`,
  `IsACIGeneratorTuple.le_erase_sup_of_mem_minimal_integralClosure_of_eq_zero`,
  `lemma112_nonminimal_counterexample`.
- Example 1.13 (lines 287–293):
  `example113Tuple`, `example113Ideal`, `isACIGeneratorTuple_example113Ideal`,
  `isMinimalLcmDivisibleACITuple_example113Ideal`, `support_inter_example113Tuple`,
  `example113Ideal_generators_mem_integralClosure`,
  `mem_minimalMonomialExponents_integralClosure_example113`,
  `example113Ideal_vanishing_of_mem_minimal_integralClosure`.
- Remark 1.13 (`\label{remark1.13}`, lines 297–304):
  `ACITupleIntegralClosureCondition`, `aciTupleIntegralClosureCondition_iff_forall`,
  `ACIIntegralClosureCondition`, `aciTupleIntegralClosureCondition_example113Ideal`,
  `aciIntegralClosureCondition_example113Ideal`.

## Formalization Notes

In `Manuscript.tex` (`arXiv:2606.08009`, Lemma 1.12, lines 277–279), the hypothesis is written
for an arbitrary monomial `u' ∈ Ī`
rather than a minimal monomial generator `u' ∈ G(Ī)` (which is how the proof at line 282 and
Example 1.13 at line 292 state and use the conclusion). For an arbitrary monomial `u' ∈ Ī`,
multiplying a generator disjoint from `u_i` by a single variable in `supp(u_i)` refutes the literal
statement on `example111Ideal ℚ` (`lemma112_nonminimal_counterexample`); restricting `u'` to
`MvPolynomial.minimalMonomialExponents I.integralClosureIdeal` restores the intended theorem
cleanly.
-/

public section

namespace Papers.arxiv_2606_08009

/-! ### 1. General Newton Polyhedron and Minimal-Generator Bounds for `I.integralClosureIdeal` -/

section GeneralIntegralClosureHelpers

/-- The integral closure of any proper ideal `I ≠ ⊤` in a commutative ring is proper. -/
theorem integralClosureIdeal_ne_top {R : Type*} [CommRing R] {I : Ideal R} (hne : I ≠ ⊤) :
    I.integralClosureIdeal ≠ ⊤ := fun htop ↦
  hne <| (Ideal.eq_top_iff_one I).mpr <| by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
      (Ideal.integralClosureIdeal_le_radical I (htop ▸ Submodule.mem_top))
    rwa [one_pow] at hn

/-- The integral closure of any nonzero ideal `I ≠ ⊥` in a commutative ring is nonzero. -/
theorem integralClosureIdeal_ne_bot {R : Type*} [CommRing R] {I : Ideal R} (hne : I ≠ ⊥) :
    I.integralClosureIdeal ≠ ⊥ := fun hbot ↦
  hne (le_bot_iff.mp (hbot ▸ Ideal.le_integralClosureIdeal I))

section DomainFinite
variable {V k : Type*} [CommRing k] [IsDomain k] [Finite V]

/-- Every minimal monomial exponent in
`MvPolynomial.minimalMonomialExponents I.integralClosureIdeal` equals `MvPolynomial.ceilExponent p`
for some point `p ∈ MvPolynomial.newtonPolyhedron I`. -/
theorem eq_ceilExponent_of_mem_minimalMonomialExponents_integralClosureIdeal
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {b : V →₀ ℕ}
    (hb : b ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal) :
    ∃ p ∈ MvPolynomial.newtonPolyhedron I, b = MvPolynomial.ceilExponent p := by
  have hb_mem : MvPolynomial.monomial b (1 : k) ∈ I.integralClosureIdeal := hb.prop
  obtain ⟨p, hp, hle⟩ :=
    (hI.monomial_mem_integralClosureIdeal_iff_exists_newtonPolyhedron b).mp hb_mem
  have hp_mem : MvPolynomial.ceilExponent p ∈
      MvPolynomial.monomialUpperSet I.integralClosureIdeal :=
    MvPolynomial.mem_monomialUpperSet_iff.mpr <|
      (hI.monomial_mem_integralClosureIdeal_iff_exists_newtonPolyhedron _).mpr ⟨p, hp, le_rfl⟩
  exact ⟨p, hp, (hb.eq_of_le hp_mem hle).symm⟩

omit [IsDomain k] in
/-- For every `p ∈ MvPolynomial.newtonPolyhedron I` and variable `x : V`, the ceiling coordinate
`MvPolynomial.ceilExponent p x` is bounded above by the supremum of `u x` over
`u ∈ MvPolynomial.minimalMonomialFinset I`. -/
theorem ceilExponent_apply_le_sup_minimalMonomialFinset {I : Ideal (MvPolynomial V k)}
    {p : V → ℚ} (hp : p ∈ MvPolynomial.newtonPolyhedron I) (x : V) :
    MvPolynomial.ceilExponent p x ≤ (MvPolynomial.minimalMonomialFinset I).sup fun u ↦ u x := by
  obtain ⟨w, hw0, hw1, hwp⟩ := (MvPolynomial.mem_newtonPolyhedron_iff I p).mp hp
  rw [MvPolynomial.ceilExponent_apply, Nat.ceil_le, ← hwp x]
  set M : ℕ := (MvPolynomial.minimalMonomialFinset I).sup fun u ↦ u x
  calc
    ∑ g : MvPolynomial.minimalMonomialFinset I, w g * (g.1 x : ℚ)
      ≤ ∑ g : MvPolynomial.minimalMonomialFinset I, w g * (M : ℚ) := by
        refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 g)
        exact Nat.cast_le.mpr (Finset.le_sup (f := fun u : V →₀ ℕ ↦ u x) g.2)
    _ = (∑ g : MvPolynomial.minimalMonomialFinset I, w g) * (M : ℚ) := (Finset.sum_mul _ _ _).symm
    _ = (M : ℚ) := by rw [hw1, one_mul]

/-- Every minimal monomial exponent `b` of `I.integralClosureIdeal` satisfies
`b x ≤ (MvPolynomial.minimalMonomialFinset I).sup (fun u ↦ u x)` at every variable `x : V`. -/
theorem apply_le_sup_of_mem_minimalMonomialExponents_integralClosureIdeal
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {b : V →₀ ℕ}
    (hb : b ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal) (x : V) :
    b x ≤ (MvPolynomial.minimalMonomialFinset I).sup fun u ↦ u x := by
  obtain ⟨p, hp, rfl⟩ := eq_ceilExponent_of_mem_minimalMonomialExponents_integralClosureIdeal hI hb
  exact ceilExponent_apply_le_sup_minimalMonomialFinset hp x

/-- Every minimal monomial exponent `b` of `I.integralClosureIdeal` divides
`monomialLcm (MvPolynomial.minimalMonomialFinset I)`. -/
theorem le_monomialLcm_of_mem_minimalMonomialExponents_integralClosureIdeal
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {b : V →₀ ℕ}
    (hb : b ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal) :
    b ≤ monomialLcm (MvPolynomial.minimalMonomialFinset I) := fun x ↦ by
  rw [monomialLcm_apply]
  exact apply_le_sup_of_mem_minimalMonomialExponents_integralClosureIdeal hI hb x

/-- The least common multiple of all minimal monomial generators of `I.integralClosureIdeal`
divides the least common multiple of all minimal monomial generators of `I`. -/
theorem monomialLcm_minimalMonomialFinset_integralClosureIdeal_le
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) :
    monomialLcm (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal) ≤
      monomialLcm (MvPolynomial.minimalMonomialFinset I) :=
  monomialLcm_le_iff.mpr fun _ hb ↦
    le_monomialLcm_of_mem_minimalMonomialExponents_integralClosureIdeal hI
      (MvPolynomial.mem_minimalMonomialFinset_iff.mp hb)

omit [Finite V] in
private lemma degree_mono_finsupp {α β : V →₀ ℕ} (h : α ≤ β) : α.degree ≤ β.degree := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h
  simp only [Finsupp.degree_eq_weight_one, map_add]
  exact Nat.le_add_right _ _

/-- The total degree of `monomialLcm (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal)`
is at most the total degree of `monomialLcm (MvPolynomial.minimalMonomialFinset I)`. -/
theorem degree_monomialLcm_minimalMonomialFinset_integralClosureIdeal_le
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) :
    (monomialLcm (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal)).degree ≤
      (monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree :=
  degree_mono_finsupp (monomialLcm_minimalMonomialFinset_integralClosureIdeal_le hI)

/-- Every minimal monomial exponent `b` of `I.integralClosureIdeal` has total degree bounded above
by `(monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree`. -/
theorem degree_le_degree_monomialLcm_of_mem_minimalMonomialExponents_integralClosureIdeal
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {b : V →₀ ℕ}
    (hb : b ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal) :
    b.degree ≤ (monomialLcm (MvPolynomial.minimalMonomialFinset I)).degree :=
  degree_mono_finsupp (le_monomialLcm_of_mem_minimalMonomialExponents_integralClosureIdeal hI hb)

section ACIConvexCombination
variable {I : Ideal (MvPolynomial V k)} {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}

/-- Canonical bijection between `Fin (q + 1)` and `MvPolynomial.minimalMonomialFinset I` induced by
an ACI generator tuple `u`. -/
noncomputable def IsACIGeneratorTuple.equivMinimalMonomialFinset
    (h : IsACIGeneratorTuple k I u) :
    Fin (q + 1) ≃ MvPolynomial.minimalMonomialFinset I :=
  Equiv.ofBijective
    (fun r ↦ ⟨u r, MvPolynomial.mem_minimalMonomialFinset_iff.mpr
      (h.range_eq ▸ Set.mem_range_self r)⟩)
    ⟨fun _ _ hij ↦ h.injective (congrArg Subtype.val hij), fun ⟨g, hg⟩ ↦ by
      obtain ⟨r, rfl⟩ := h.range_eq.symm ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hg
      exact ⟨r, rfl⟩⟩

omit [IsDomain k] in
@[simp, grind =] lemma IsACIGeneratorTuple.equivMinimalMonomialFinset_apply_coe
    (h : IsACIGeneratorTuple k I u) (r : Fin (q + 1)) :
    (h.equivMinimalMonomialFinset r : V →₀ ℕ) = u r := by
  unfold equivMinimalMonomialFinset; rfl

omit [IsDomain k] in
/-- Rational convex-combination characterization of `MvPolynomial.newtonPolyhedron I` indexed by
`Fin (q + 1)` for an ACI generator tuple `u`. -/
theorem IsACIGeneratorTuple.mem_newtonPolyhedron_iff (h : IsACIGeneratorTuple k I u)
    (p : V → ℚ) :
    p ∈ MvPolynomial.newtonPolyhedron I ↔
      ∃ w : Fin (q + 1) → ℚ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
        ∀ x : V, ∑ r, w r * (u r x : ℚ) = p x := by
  rw [MvPolynomial.mem_newtonPolyhedron_iff]
  let e := h.equivMinimalMonomialFinset
  refine ⟨fun ⟨w, hw0, hw1, hwp⟩ ↦ ⟨w ∘ e, fun r ↦ hw0 (e r), ?_, fun x ↦ ?_⟩,
    fun ⟨w, hw0, hw1, hwp⟩ ↦ ⟨w ∘ e.symm, fun g ↦ hw0 (e.symm g), ?_, fun x ↦ ?_⟩⟩
  · simpa [Function.comp_apply] using (Equiv.sum_comp e w).trans hw1
  · simpa [e, Function.comp_apply] using
      (Equiv.sum_comp e fun g : MvPolynomial.minimalMonomialFinset I ↦ w g * (g.1 x : ℚ)).trans
        (hwp x)
  · simpa [Function.comp_apply] using (Equiv.sum_comp e.symm w).trans hw1
  · have heq := Equiv.sum_comp e.symm fun r : Fin (q + 1) ↦ w r * (u r x : ℚ)
    refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans (heq.trans (hwp x))
    have hcoe : u (e.symm g) = g.1 := congrArg Subtype.val (e.apply_symm_apply g)
    simp [Function.comp_apply, hcoe]

/-- Rational convex-combination characterization of membership in
`MvPolynomial.monomialUpperSet I.integralClosureIdeal` for an ACI generator tuple `u`. -/
theorem IsACIGeneratorTuple.mem_monomialUpperSet_integralClosureIdeal_iff
    (h : IsACIGeneratorTuple k I u) (b : V →₀ ℕ) :
    b ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal ↔
      ∃ w : Fin (q + 1) → ℚ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
        ∀ x : V, ∑ r, w r * (u r x : ℚ) ≤ (b x : ℚ) := by
  rw [MvPolynomial.mem_monomialUpperSet_iff,
    h.isMonomialIdeal.monomial_mem_integralClosureIdeal_iff_exists_newtonPolyhedron]
  refine ⟨fun ⟨p, hp, hpb⟩ ↦ ?_, fun ⟨w, hw0, hw1, hwb⟩ ↦ ?_⟩
  · obtain ⟨w, hw0, hw1, hwp⟩ := (h.mem_newtonPolyhedron_iff p).mp hp
    exact ⟨w, hw0, hw1, fun x ↦ (hwp x).le.trans ((MvPolynomial.ceilExponent_le_iff p b).mp hpb x)⟩
  · refine ⟨fun x ↦ ∑ r, w r * (u r x : ℚ),
      (h.mem_newtonPolyhedron_iff _).mpr ⟨w, hw0, hw1, fun _ ↦ rfl⟩,
      (MvPolynomial.ceilExponent_le_iff _ b).mpr hwb⟩

end ACIConvexCombination
end DomainFinite
end GeneralIntegralClosureHelpers

/-! ### 2. Persistence of Regular-Sequence Generators in `G(Ī)` and Generator-Count Bound -/

section Remark19
variable {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
variable {I : Ideal (MvPolynomial V k)} {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}

/-- Every regular-sequence entry `u i.castSucc` (`i : Fin q`) of an ACI generator tuple `u` remains
a minimal monomial exponent of `I.integralClosureIdeal`. -/
theorem IsACIGeneratorTuple.castSucc_mem_minimalMonomialExponents_integralClosureIdeal
    (h : IsACIGeneratorTuple k I u) (i : Fin q) :
    u i.castSucc ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
  have hui_I : u i.castSucc ∈ MvPolynomial.minimalMonomialExponents I :=
    h.range_eq ▸ Set.mem_range_self i.castSucc
  have hui_IC : u i.castSucc ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal :=
    Ideal.le_integralClosureIdeal I hui_I.prop
  refine ⟨hui_IC, fun b hb hbu ↦ ?_⟩
  obtain ⟨w, hw0, hw1, hwb⟩ := (h.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
  have hw_cast : ∀ j : Fin q, j ≠ i → w j.castSucc = 0 := fun j hji ↦ by
    by_contra hw_ne
    have hw_pos : 0 < w j.castSucc := lt_of_le_of_ne (hw0 j.castSucc) (Ne.symm hw_ne)
    obtain ⟨y, hyj⟩ := Finsupp.support_nonempty_iff.mpr (h.entry_ne_zero j.castSucc)
    have hyi0 : u i.castSucc y = 0 :=
      Finsupp.notMem_support_iff.mp
        (Finset.disjoint_left.mp (h.pairwise_disjoint_support hji) hyj)
    have hyj_pos : (0 : ℚ) < (u j.castSucc y : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hyj))
    have hterm : w j.castSucc * (u j.castSucc y : ℚ) ≤ ∑ r, w r * (u r y : ℚ) :=
      Finset.single_le_sum (fun r _ ↦ mul_nonneg (hw0 r) (Nat.cast_nonneg _))
        (Finset.mem_univ j.castSucc)
    have hle0 : w j.castSucc * (u j.castSucc y : ℚ) ≤ 0 :=
      hterm.trans ((hwb y).trans ((Nat.cast_le.mpr (hbu y)).trans_eq (by simp [hyi0])))
    exact not_lt_of_ge hle0 (mul_pos hw_pos hyj_pos)
  have hsum_two : w i.castSucc + w (Fin.last q) = 1 := by
    rw [← hw1, Fin.sum_univ_castSucc]
    congr 1
    exact (Finset.sum_eq_single i (fun j _ hji ↦ hw_cast j hji)
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).symm
  have hw_last : w (Fin.last q) = 0 := by
    have hnot_le : ¬ (u (Fin.last q) ≤ u i.castSucc) :=
      h.isAntichain_range (Set.mem_range_self _) (Set.mem_range_self _)
        fun heq ↦ (Fin.castSucc_ne_last i).symm (h.injective heq)
    have hex : ∃ y : V, u i.castSucc y < u (Fin.last q) y := by
      by_contra! hall; exact hnot_le hall
    obtain ⟨y, hylt⟩ := hex
    have hsum_y : ∑ r, w r * (u r y : ℚ) =
        w i.castSucc * (u i.castSucc y : ℚ) + w (Fin.last q) * (u (Fin.last q) y : ℚ) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hw_cast j hji, zero_mul])
        fun hi ↦ False.elim (hi (Finset.mem_univ i))
    have hineq : w i.castSucc * (u i.castSucc y : ℚ) + w (Fin.last q) * (u (Fin.last q) y : ℚ) ≤
        (u i.castSucc y : ℚ) :=
      hsum_y ▸ (hwb y).trans (Nat.cast_le.mpr (hbu y))
    have hylt_q : (u i.castSucc y : ℚ) < (u (Fin.last q) y : ℚ) := Nat.cast_lt.mpr hylt
    have hw_last_nonneg : 0 ≤ w (Fin.last q) := hw0 (Fin.last q)
    nlinarith
  have hwi1 : w i.castSucc = 1 := by linarith
  intro x
  have hsum_x : ∑ r, w r * (u r x : ℚ) = (u i.castSucc x : ℚ) := by
    rw [Fin.sum_univ_castSucc, hw_last, zero_mul, add_zero]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ by rw [hw_cast j hji, zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans ?_
    rw [hwi1, one_mul]
  exact Nat.cast_le.mp (hsum_x ▸ hwb x)

omit [IsDomain k] [Finite V] in
/-- There exists a minimal monomial exponent `v₀` of `I.integralClosureIdeal` dividing
`u (Fin.last q)` and distinct from `u i.castSucc` for every `i : Fin q`. -/
theorem IsACIGeneratorTuple.exists_minimal_integralClosure_le_last_ne_castSucc
    (h : IsACIGeneratorTuple k I u) :
    ∃ v₀ ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
      v₀ ≤ u (Fin.last q) ∧ ∀ i : Fin q, v₀ ≠ u i.castSucc := by
  have hlast_IC : u (Fin.last q) ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal :=
    Ideal.le_integralClosureIdeal I (h.range_eq ▸ Set.mem_range_self (Fin.last q)).prop
  obtain ⟨v₀, hv₀_min, hv₀_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hlast_IC
  refine ⟨v₀, hv₀_min, hv₀_le, fun i hveq ↦ ?_⟩
  subst hveq
  exact h.isAntichain_range (Set.mem_range_self i.castSucc) (Set.mem_range_self (Fin.last q))
    (fun heq ↦ Fin.castSucc_ne_last i (h.injective heq)) hv₀_le

omit [IsDomain k] in
/-- The cardinality of `MvPolynomial.minimalMonomialFinset I` for an ACI tuple `u : Fin (q + 1) → _`
equals `q + 1`. -/
theorem IsACIGeneratorTuple.card_minimalMonomialFinset (h : IsACIGeneratorTuple k I u) :
    (MvPolynomial.minimalMonomialFinset I).card = q + 1 := by
  have hcard := Fintype.card_congr h.equivMinimalMonomialFinset
  rwa [Fintype.card_fin, Fintype.card_coe, eq_comm] at hcard

/-- For any ACI generator tuple `u : Fin (q + 1) → V →₀ ℕ`, the minimal generator count of `I`
satisfies `q + 1 ≤ (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal).card`. -/
theorem IsACIGeneratorTuple.card_minimalMonomialFinset_le_integralClosureIdeal
    (h : IsACIGeneratorTuple k I u) :
    q + 1 ≤ (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal).card := by
  classical
  obtain ⟨v₀, hv₀_min, _, hv₀_ne⟩ := h.exists_minimal_integralClosure_le_last_ne_castSucc
  let f : Fin (q + 1) → V →₀ ℕ := Fin.snoc (u ∘ Fin.castSucc) v₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · simp only [f, Fin.snoc_castSucc, Function.comp_apply] at hab
      exact congrArg Fin.castSucc (Fin.castSucc_injective q (h.injective hab))
    · simp only [f, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at hab
      exact False.elim (hv₀_ne i hab.symm)
    · simp only [f, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at hab
      exact False.elim (hv₀_ne j hab)
    · rfl
  have hf_mem : ∀ r : Fin (q + 1),
      f r ∈ MvPolynomial.minimalMonomialFinset I.integralClosureIdeal := fun r ↦ by
    rw [MvPolynomial.mem_minimalMonomialFinset_iff]
    rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
    · simpa [f] using h.castSucc_mem_minimalMonomialExponents_integralClosureIdeal i
    · simpa [f] using hv₀_min
  calc
    q + 1 = (Finset.univ.map ⟨f, hf_inj⟩).card := by simp
    _ ≤ (MvPolynomial.minimalMonomialFinset I.integralClosureIdeal).card :=
      Finset.card_le_card fun _ hx ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx; exact hf_mem r

end Remark19

/-! ### 3. Support-Pruning Decomposition in `I.integralClosureIdeal` -/

section Lemma110

private lemma mem_support_filter_iff {α M : Type*} [Zero M] (p : α → Prop) [DecidablePred p]
    (f : α →₀ M) (x : α) : x ∈ (f.filter p).support ↔ x ∈ f.support ∧ p x := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.filter_apply]
  split_ifs with hpx <;> simp [hpx]

variable {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
variable {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}

/-- Given an ACI generator tuple `u` in `IsMinimalLcmDivisibleACITuple u s` form, an index
`h_idx : Fin q`, and any `v_exp ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal`, shifting
convex weight from `u h_idx.castSucc` to `u (Fin.last q)` produces an exponent
`u_exp ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal` that is `≤ v_exp` on
`supp(u_{h_idx}) ∩ supp(u_{q+1})`, vanishes on `supp(u_{h_idx}) \ supp(u_{q+1})`, and decomposes
additively as `u_exp = c + u'` with `Disjoint u'.support (u h_idx.castSucc).support`. -/
theorem IsACIGeneratorTuple.exists_mem_integralClosure_le_inter_and_disjoint [DecidableEq V]
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) (h_idx : Fin q)
    {v_exp : V →₀ ℕ} (hv : v_exp ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal) :
    ∃ (u_exp c u' : V →₀ ℕ),
      u_exp ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal ∧
      u_exp = c + u' ∧
      c.support ⊆ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support ∧
      (∀ x ∈ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support, c x ≤ v_exp x) ∧
      (∀ x ∈ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support, u_exp x ≤ v_exp x) ∧
      (∀ x ∈ (u h_idx.castSucc).support \ (u (Fin.last q)).support, u_exp x = 0) ∧
      Disjoint u'.support (u h_idx.castSucc).support := by
  obtain ⟨w, hw0, hw1, hwv⟩ := (h.mem_monomialUpperSet_integralClosureIdeal_iff v_exp).mp hv
  let α : Fin (q + 1) → ℚ := fun r ↦
    if r = h_idx.castSucc then 0
    else if r = Fin.last q then w h_idx.castSucc + w (Fin.last q)
    else w r
  have hα0 : ∀ r, 0 ≤ α r := fun r ↦ by
    dsimp only [α]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hw0 _) (hw0 _)
    · exact hw0 r
  have hα1 : ∑ r, α r = 1 := by
    rw [← hw1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_eq : α (Fin.last q) = w h_idx.castSucc + w (Fin.last q) := by
      simp [α, (Fin.castSucc_ne_last h_idx).symm]
    rw [hlast_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ h_idx),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ h_idx)]
    have herase : ∑ j ∈ Finset.univ.erase h_idx, α j.castSucc =
        ∑ j ∈ Finset.univ.erase h_idx, w j.castSucc :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j ≠ h_idx := Finset.ne_of_mem_erase hj
        simp [α, Fin.castSucc_inj.not.mpr hne, Fin.castSucc_ne_last j]
    have hh_eq : α h_idx.castSucc = 0 := by simp [α]
    rw [herase, hh_eq]
    ring
  let p : V → ℚ := fun x ↦ ∑ r, α r * (u r x : ℚ)
  let u_exp : V →₀ ℕ := MvPolynomial.ceilExponent p
  have hu_mem : u_exp ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal :=
    (h.mem_monomialUpperSet_integralClosureIdeal_iff u_exp).mpr
      ⟨α, hα0, hα1, fun x ↦ MvPolynomial.le_ceilExponent_cast p x⟩
  have hp_on_uh : ∀ x ∈ (u h_idx.castSucc).support,
      p x = (w h_idx.castSucc + w (Fin.last q)) * (u (Fin.last q) x : ℚ) := fun x hx ↦ by
    dsimp only [p]
    rw [Fin.sum_univ_castSucc]
    have hsum0 : ∑ j : Fin q, α j.castSucc * (u j.castSucc x : ℚ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hji : j = h_idx
        · subst hji; simp [α]
        · have hux0 : u j.castSucc x = 0 :=
            Finsupp.notMem_support_iff.mp
              (Finset.disjoint_right.mp (h.pairwise_disjoint_support hji) hx)
          simp [hux0]
    have hlast_eq : α (Fin.last q) = w h_idx.castSucc + w (Fin.last q) := by
      simp [α, (Fin.castSucc_ne_last h_idx).symm]
    rw [hsum0, zero_add, hlast_eq]
  have hu_inter : ∀ x ∈ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support,
      u_exp x ≤ v_exp x := fun x hx ↦ by
    obtain ⟨hxi, hxlast⟩ := Finset.mem_inter.mp hx
    have hd_le_a : (u (Fin.last q) x : ℚ) ≤ (u h_idx.castSucc x : ℚ) :=
      Nat.cast_le.mpr (h.one_le_and_last_le_castSucc_of_mem_support hm hxi hxlast).2
    rw [MvPolynomial.ceilExponent_apply, Nat.ceil_le, hp_on_uh x hxi]
    have hle_sum : (w h_idx.castSucc + w (Fin.last q)) * (u (Fin.last q) x : ℚ) ≤
        ∑ r, w r * (u r x : ℚ) := by
      rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase _ _ (Finset.mem_univ h_idx)]
      have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase h_idx, w j.castSucc * (u j.castSucc x : ℚ) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw0 _) (Nat.cast_nonneg _)
      have hwh : 0 ≤ w h_idx.castSucc := hw0 h_idx.castSucc
      linarith [mul_le_mul_of_nonneg_left hd_le_a hwh]
    exact hle_sum.trans (hwv x)
  have hu_diff : ∀ x ∈ (u h_idx.castSucc).support \ (u (Fin.last q)).support, u_exp x = 0 :=
    fun x hx ↦ by
      obtain ⟨hxi, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hlast0 : u (Fin.last q) x = 0 := Finsupp.notMem_support_iff.mp hxnot
      rw [MvPolynomial.ceilExponent_apply, hp_on_uh x hxi, hlast0, Nat.cast_zero, mul_zero,
        Nat.ceil_zero]
  let S : Finset V := (u h_idx.castSucc).support ∩ (u (Fin.last q)).support
  let c : V →₀ ℕ := u_exp.filter (· ∈ S)
  let u' : V →₀ ℕ := u_exp.filter (· ∉ S)
  have hdecomp : u_exp = c + u' := (Finsupp.filter_add_filter_not u_exp (· ∈ S)).symm
  have hc_supp : c.support ⊆ S := fun x hx ↦ ((mem_support_filter_iff (· ∈ S) u_exp x).mp hx).2
  have hc_le : ∀ x ∈ S, c x ≤ v_exp x := fun x hx ↦ by
    rw [Finsupp.filter_apply_pos _ _ hx]
    exact hu_inter x hx
  have hu'_disj : Disjoint u'.support (u h_idx.castSucc).support := by
    rw [Finset.disjoint_left]
    intro x hxu' hxi
    obtain ⟨hxu, hxnotS⟩ := (mem_support_filter_iff (· ∉ S) u_exp x).mp hxu'
    have hxnot_last : x ∉ (u (Fin.last q)).support := fun hxl ↦
      hxnotS (Finset.mem_inter.mpr ⟨hxi, hxl⟩)
    exact Finsupp.mem_support_iff.mp hxu (hu_diff x (Finset.mem_sdiff.mpr ⟨hxi, hxnot_last⟩))
  exact ⟨u_exp, c, u', hu_mem, hdecomp, hc_supp, hc_le, hu_inter, hu_diff, hu'_disj⟩

/-- Minimal-generator refinement of `exists_mem_integralClosure_le_inter_and_disjoint`: under the
same hypotheses, there exists a minimal monomial generator `u_min` of `I.integralClosureIdeal`
satisfying the same exponent bound on `supp(u_{h_idx}) ∩ supp(u_{q+1})`, vanishing on
`supp(u_{h_idx}) \ supp(u_{q+1})`, and decomposing as `u_min = c + u'` with `u'` support-disjoint
from `u h_idx.castSucc`. -/
theorem IsACIGeneratorTuple.exists_minimal_integralClosure_le_inter_and_disjoint [DecidableEq V]
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) (h_idx : Fin q)
    {v_exp : V →₀ ℕ} (hv : v_exp ∈ MvPolynomial.monomialUpperSet I.integralClosureIdeal) :
    ∃ (u_min c u' : V →₀ ℕ),
      u_min ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal ∧
      u_min = c + u' ∧
      c.support ⊆ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support ∧
      (∀ x ∈ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support, c x ≤ v_exp x) ∧
      (∀ x ∈ (u h_idx.castSucc).support ∩ (u (Fin.last q)).support, u_min x ≤ v_exp x) ∧
      (∀ x ∈ (u h_idx.castSucc).support \ (u (Fin.last q)).support, u_min x = 0) ∧
      Disjoint u'.support (u h_idx.castSucc).support := by
  obtain ⟨u_exp, _, _, hu_mem, _, _, _, hu_inter, hu_diff, _⟩ :=
    h.exists_mem_integralClosure_le_inter_and_disjoint hm h_idx hv
  obtain ⟨u_min, hu_min, hmin_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hu_mem
  let S : Finset V := (u h_idx.castSucc).support ∩ (u (Fin.last q)).support
  let c : V →₀ ℕ := u_min.filter (· ∈ S)
  let u' : V →₀ ℕ := u_min.filter (· ∉ S)
  have hmin_inter : ∀ x ∈ S, u_min x ≤ v_exp x := fun x hx ↦ (hmin_le x).trans (hu_inter x hx)
  have hmin_diff : ∀ x ∈ (u h_idx.castSucc).support \ (u (Fin.last q)).support, u_min x = 0 :=
    fun x hx ↦ Nat.le_zero.mp ((hmin_le x).trans_eq (hu_diff x hx))
  refine ⟨u_min, c, u', hu_min, (Finsupp.filter_add_filter_not u_min (· ∈ S)).symm,
    fun x hx ↦ ((mem_support_filter_iff (· ∈ S) u_min x).mp hx).2,
    fun x hx ↦ by rw [Finsupp.filter_apply_pos _ _ hx]; exact hmin_inter x hx,
    hmin_inter, hmin_diff, Finset.disjoint_left.mpr fun x hxu' hxi ↦ ?_⟩
  obtain ⟨hxu, hxnotS⟩ := (mem_support_filter_iff (· ∉ S) u_min x).mp hxu'
  have hxnot_last : x ∉ (u (Fin.last q)).support := fun hxl ↦
    hxnotS (Finset.mem_inter.mpr ⟨hxi, hxl⟩)
  exact Finsupp.mem_support_iff.mp hxu (hmin_diff x (Finset.mem_sdiff.mpr ⟨hxi, hxnot_last⟩))

end Lemma110

private lemma finset_sup_apply_eq {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun j ↦ f j v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

section ConcreteACIBenchmarkHelpers

private lemma X_eq_monomial_one {V k : Type*} [CommSemiring k] (i : V) :
    (MvPolynomial.X i : MvPolynomial V k) = MvPolynomial.monomial (Finsupp.single i 1) (1 : k) := by
  rw [← pow_one (MvPolynomial.X i : MvPolynomial V k), MvPolynomial.X_pow_eq_monomial]

private lemma vec_ne_at {n : ℕ} {a b : Fin n →₀ ℕ} (x : Fin n) (h : a x ≠ b x) : a ≠ b :=
  fun heq ↦ h (congrArg (fun f : Fin n →₀ ℕ ↦ f x) heq)

private lemma vec_not_le_at {n : ℕ} {a b : Fin n →₀ ℕ} (x : Fin n) (h : b x < a x) : ¬ (a ≤ b) :=
  fun hab ↦ Nat.not_le_of_gt h (hab x)

private lemma disjoint_support_of_forall_eq_zero {V : Type*} {a b : V →₀ ℕ}
    (h : ∀ x : V, a x = 0 ∨ b x = 0) : Disjoint a.support b.support :=
  Finset.disjoint_left.mpr fun x hxa hxb ↦
    (h x).elim (Finsupp.mem_support_iff.mp hxa) (Finsupp.mem_support_iff.mp hxb)

private lemma isACIGeneratorTuple_of_span_range {V k : Type*} [CommRing k] [Nontrivial k]
    {I : Ideal (MvPolynomial V k)} {q : ℕ} (hq : 1 ≤ q) {u : Fin (q + 1) → V →₀ ℕ}
    (hspan : I = Ideal.span (Set.range fun r : Fin (q + 1) ↦ MvPolynomial.monomial (u r) (1 : k)))
    (hu0 : ∀ i : Fin q, u i.castSucc ≠ 0)
    (hdisj : Pairwise fun i j : Fin q ↦ Disjoint (u i.castSucc).support (u j.castSucc).support)
    (hlast_nle : ∀ i : Fin q, ¬ (u (Fin.last q) ≤ u i.castSucc))
    (hcast_nle : ∀ i : Fin q, ¬ (u i.castSucc ≤ u (Fin.last q))) :
    IsACIGeneratorTuple k I u := by
  have hcast_inj : Function.Injective (u ∘ Fin.castSucc) :=
    injective_of_ne_zero_of_pairwise_disjoint_support (u := u ∘ Fin.castSucc) hu0 hdisj
  have hcast_anti : IsAntichain (· ≤ ·) (Set.range (u ∘ Fin.castSucc)) :=
    isAntichain_range_of_ne_zero_of_pairwise_disjoint_support (u := u ∘ Fin.castSucc) hu0 hdisj
  have hinj : Function.Injective u := fun a b hab ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact congrArg Fin.castSucc (hcast_inj hab)
    · exact False.elim (hlast_nle i hab.symm.le)
    · exact False.elim (hlast_nle j hab.le)
    · rfl
  have hanti : IsAntichain (· ≤ ·) (Set.range u) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact hcast_anti (Set.mem_range_self i) (Set.mem_range_self j) hne hle
    · exact hcast_nle i hle
    · exact hlast_nle j hle
    · exact hne rfl
  have himg : (Set.range fun r : Fin (q + 1) ↦ MvPolynomial.monomial (u r) (1 : k)) =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range u := by ext p; simp
  have hI : MvPolynomial.IsMonomialIdeal I :=
    hspan ▸ himg ▸ MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) (Set.range u)
  have hrange : Set.range u = MvPolynomial.minimalMonomialExponents I :=
    (hI.eq_minimalMonomialExponents_iff (B := Set.range u)).mpr
      ⟨hanti, hspan.trans (congrArg Ideal.span himg)⟩
  exact IsACIGeneratorTuple.of_pos hq hI hinj hrange
    (isRegular_monomial_ofFn_iff.mpr ⟨hu0, hdisj⟩)

private lemma isMinimalLcmDivisibleACITuple_of_witnesses {V : Type*} {q s : ℕ}
    {u : Fin (q + 1) → V →₀ ℕ} (hinj : Function.Injective u)
    (hdisj : Pairwise fun i j : Fin q ↦ Disjoint (u i.castSucc).support (u j.castSucc).support)
    (hs2 : 2 ≤ s) (hsq : s ≤ q)
    (hle : ∀ x : V, ∃ i : Fin q, i.1 < s ∧ u (Fin.last q) x ≤ u i.castSucc x)
    (hwit : ∀ i : Fin q, i.1 < s → ∃ x : V, 0 < u (Fin.last q) x ∧ 0 < u i.castSucc x) :
    IsMinimalLcmDivisibleACITuple u s := by
  rw [isMinimalLcmDivisibleACITuple_iff_sup hinj]
  let F : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.1 < s
  refine ⟨hs2, hsq, fun x ↦ ?_, fun T hTF hTle ↦ ?_⟩
  · obtain ⟨i, his, hxle⟩ := hle x
    rw [finset_sup_apply_eq]
    exact hxle.trans (Finset.le_sup (f := fun j : Fin q ↦ (u ∘ Fin.castSucc) j x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, his⟩))
  · obtain ⟨i, hiF, hiT⟩ := Finset.exists_of_ssubset hTF
    obtain ⟨x, hlast_pos, hi_pos⟩ := hwit i (Finset.mem_filter.mp hiF).2
    have hTx : (T.sup (u ∘ Fin.castSucc)) x ≤ 0 := by
      rw [finset_sup_apply_eq]
      refine Finset.sup_le fun j hjT ↦ Nat.le_zero.mpr ?_
      have hji : j ≠ i := fun heq ↦ hiT (heq ▸ hjT)
      exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp (hdisj hji)
        (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hi_pos)))
    exact Nat.not_le_of_gt hlast_pos ((hTle x).trans hTx)

end ConcreteACIBenchmarkHelpers

section Example111

/-- Generator exponent tuple `(![3,4,2,1,0,0,0,0], ![0,0,0,0,4,2,2,3], ![2,2,0,0,3,2,0,0])` in
`Fin 8 →₀ ℕ` for `example111Ideal`. -/
noncomputable def example111Tuple : Fin 3 → Fin 8 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![3, 4, 2, 1, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 4, 2, 2, 3],
    Finsupp.equivFunOnFinite.symm ![2, 2, 0, 0, 3, 2, 0, 0]]

lemma example111Tuple_def :
    example111Tuple =
      ![Finsupp.equivFunOnFinite.symm ![3, 4, 2, 1, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 4, 2, 2, 3],
        Finsupp.equivFunOnFinite.symm ![2, 2, 0, 0, 3, 2, 0, 0]] := by
  unfold example111Tuple; rfl

/-- Eight-variable almost complete intersection monomial ideal
`(X 0 ^ 3 * X 1 ^ 4 * X 2 ^ 2 * X 3, X 4 ^ 4 * X 5 ^ 2 * X 6 ^ 2 * X 7 ^ 3,
  X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 3 * X 5 ^ 2)` in `MvPolynomial (Fin 8) k`. -/
noncomputable def example111Ideal (k : Type*) [CommSemiring k] :
    Ideal (MvPolynomial (Fin 8) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3,
     MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 * MvPolynomial.X 7 ^ 3,
     MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 3 * MvPolynomial.X 5 ^ 2}

lemma example111Ideal_def (k : Type*) [CommSemiring k] :
    example111Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3,
       MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 * MvPolynomial.X 7 ^ 3,
       MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 3 * MvPolynomial.X 5 ^ 2} :=
  by unfold example111Ideal; rfl

private lemma example111Ideal_eq_span_range (k : Type*) [CommSemiring k] :
    example111Ideal k = Ideal.span
      (Set.range fun r : Fin 3 ↦ MvPolynomial.monomial (example111Tuple r) (1 : k)) := by
  have h0 : MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 =
      MvPolynomial.monomial (example111Tuple 0) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example111Tuple])
  have h1 : MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 *
        MvPolynomial.X 7 ^ 3 = MvPolynomial.monomial (example111Tuple 1) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example111Tuple])
  have h2 : MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 3 *
        MvPolynomial.X 5 ^ 2 = MvPolynomial.monomial (example111Tuple 2) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example111Tuple])
  rw [example111Ideal_def, h0, h1, h2]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

/-- Over any nontrivial commutative ring `k`, `example111Tuple` is an almost complete intersection
generator tuple for `example111Ideal k` (`q = 2`). -/
theorem isACIGeneratorTuple_example111Ideal (k : Type*) [CommRing k] [Nontrivial k] :
    IsACIGeneratorTuple k (example111Ideal k) example111Tuple := by
  refine isACIGeneratorTuple_of_span_range (by omega) (example111Ideal_eq_span_range k)
    (fun i ↦ ?_) (fun i j hij ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> [exact vec_ne_at 0 (by dsimp [example111Tuple]; decide);
      exact vec_ne_at 4 (by dsimp [example111Tuple]; decide)]
  · fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact disjoint_support_of_forall_eq_zero (by dsimp [example111Tuple]; decide)
    · exact disjoint_support_of_forall_eq_zero (by dsimp [example111Tuple]; decide)
    · exact False.elim (hij rfl)
  · fin_cases i <;> [exact vec_not_le_at 4 (by dsimp [example111Tuple]; decide);
      exact vec_not_le_at 0 (by dsimp [example111Tuple]; decide)]
  · fin_cases i <;> [exact vec_not_le_at 0 (by dsimp [example111Tuple]; decide);
      exact vec_not_le_at 4 (by dsimp [example111Tuple]; decide)]

/-- `example111Tuple` is in minimal-LCM-divisible normal form with `s = 2`. -/
theorem isMinimalLcmDivisibleACITuple_example111Ideal :
    IsMinimalLcmDivisibleACITuple example111Tuple 2 := by
  have h := isACIGeneratorTuple_example111Ideal ℚ
  exact isMinimalLcmDivisibleACITuple_of_witnesses h.injective h.pairwise_disjoint_support
    le_rfl le_rfl (by dsimp [example111Tuple]; decide) (by dsimp [example111Tuple]; decide)

/-- The shared variable support of `example111Tuple 0` and `example111Tuple 2` is `{0, 1}`, and
the shared variable support of `example111Tuple 1` and `example111Tuple 2` is `{4, 5}`. -/
theorem support_inter_example111Tuple :
    (example111Tuple 0).support ∩ (example111Tuple 2).support = ({0, 1} : Finset (Fin 8)) ∧
      (example111Tuple 1).support ∩ (example111Tuple 2).support = ({4, 5} : Finset (Fin 8)) := by
  refine ⟨?_, ?_⟩ <;> (ext x; fin_cases x <;> simp [example111Tuple])

private lemma mem_integralClosure_example111 {k : Type*} [CommRing k] [IsDomain k]
    {b : Fin 8 →₀ ℕ} (w : Fin 3 → ℚ)
    (hw0 : ∀ r, 0 ≤ w r := by intro r; fin_cases r <;> norm_num)
    (hw1 : w 0 + w 1 + w 2 = 1 := by norm_num)
    (hwb : ∀ x : Fin 8, w 0 * (example111Tuple 0 x : ℚ) + w 1 * (example111Tuple 1 x : ℚ) +
      w 2 * (example111Tuple 2 x : ℚ) ≤ (b x : ℚ) :=
      by intro x; fin_cases x <;> dsimp [example111Tuple] <;> norm_num) :
    b ∈ MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal :=
  ((isACIGeneratorTuple_example111Ideal k).mem_monomialUpperSet_integralClosureIdeal_iff b).mpr
    ⟨w, hw0, by rwa [Fin.sum_univ_three], fun x ↦ by rw [Fin.sum_univ_three]; exact hwb x⟩

/-- Over any commutative integral domain `k`, all seven non-generator minimal integral-closure
monomials of `example111Ideal k` belong to
`MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal`. -/
theorem example111Ideal_generators_mem_integralClosure (k : Type*) [CommRing k] [IsDomain k] :
    Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 4, 2, 1, 2] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 1, 1, 1, 3, 2, 2, 3] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 2, 1, 1, 3, 2, 2, 2] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 2, 1, 1, 2] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![2, 3, 1, 1, 2, 1, 1, 1] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![3, 3, 1, 1, 2, 1, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![3, 3, 2, 1, 1, 1, 1, 1] ∈
        MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal :=
  ⟨mem_integralClosure_example111 ![0, 1 / 2, 1 / 2],
   mem_integralClosure_example111 ![1 / 4, 3 / 4, 0],
   mem_integralClosure_example111 ![1 / 3, 2 / 3, 0],
   mem_integralClosure_example111 ![1 / 2, 1 / 2, 0],
   mem_integralClosure_example111 ![1 / 2, 1 / 4, 1 / 4],
   mem_integralClosure_example111 ![1 / 2, 0, 1 / 2],
   mem_integralClosure_example111 ![3 / 4, 1 / 4, 0]⟩

/-- First explicit support-pruning witness on `example111Ideal k`: starting from
`v₁ = ![2, 2, 1, 1, 2, 1, 1, 2]` in `I.integralClosureIdeal` (whose support contains
`(example111Tuple 0).support` with degrees `2` at `0` and `1`), the exponent
`u₁ = ![1, 1, 0, 0, 4, 2, 1, 2]` lies in `I.integralClosureIdeal`, meets
`(example111Tuple 0).support` in `{0, 1}`, and satisfies `u₁ 0 ≤ v₁ 0` and `u₁ 1 ≤ v₁ 1`. -/
theorem example111Ideal_support_pruning_witness_zero (k : Type*) [CommRing k] [IsDomain k] :
    let v₁ : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 2, 1, 1, 2]
    let u₁ : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 4, 2, 1, 2]
    v₁ ∈ MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      (example111Tuple 0).support ⊆ v₁.support ∧ v₁ 0 = 2 ∧ v₁ 1 = 2 ∧
      u₁ ∈ MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      u₁.support ∩ (example111Tuple 0).support = ({0, 1} : Finset (Fin 8)) ∧
      u₁ 0 ≤ v₁ 0 ∧ u₁ 1 ≤ v₁ 1 := by
  have hg := example111Ideal_generators_mem_integralClosure k
  refine ⟨hg.2.2.2.1, ?_, rfl, rfl, hg.1, ?_, by decide, by decide⟩
  · intro x hx; fin_cases x <;> simp [example111Tuple] at hx ⊢
  · ext x; fin_cases x <;> simp [example111Tuple]

/-- Second explicit support-pruning witness on `example111Ideal k`: starting from
`v₂ = ![3, 3, 2, 1, 1, 1, 1, 1]` in `I.integralClosureIdeal` (weights `3/4, 1/4, 0`, with
`(example111Tuple 1).support ⊆ v₂.support` and degrees `1` at `4` and `5`), shifting weight `1/4`
from `example111Tuple 1` to `example111Tuple 2` yields ceiling `![3, 4, 2, 1, 1, 1, 0, 0]` as well
as its multiple `![5, 4, 2, 1, 1, 1, 0, 0]`, both in `I.integralClosureIdeal` with support
intersection `{4, 5}` with `example111Tuple 1` and exponents `≤ v₂` on `{4, 5}`. -/
theorem example111Ideal_support_pruning_witness_one (k : Type*) [CommRing k] [IsDomain k] :
    let v₂ : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 3, 2, 1, 1, 1, 1, 1]
    let u₂ : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 4, 2, 1, 1, 1, 0, 0]
    let u₂' : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![5, 4, 2, 1, 1, 1, 0, 0]
    v₂ ∈ MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      (example111Tuple 1).support ⊆ v₂.support ∧ v₂ 4 = 1 ∧ v₂ 5 = 1 ∧
      u₂ ∈ MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      u₂.support ∩ (example111Tuple 1).support = ({4, 5} : Finset (Fin 8)) ∧
      u₂ 4 ≤ v₂ 4 ∧ u₂ 5 ≤ v₂ 5 ∧
      u₂' ∈ MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal ∧
      u₂'.support ∩ (example111Tuple 1).support = ({4, 5} : Finset (Fin 8)) ∧
      u₂' 4 ≤ v₂ 4 ∧ u₂' 5 ≤ v₂ 5 := by
  have hv₂ := (example111Ideal_generators_mem_integralClosure k).2.2.2.2.2.2
  have hu₂ : Finsupp.equivFunOnFinite.symm ![3, 4, 2, 1, 1, 1, 0, 0] ∈
      MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal :=
    mem_integralClosure_example111 ![3 / 4, 0, 1 / 4]
  have hu₂' : Finsupp.equivFunOnFinite.symm ![5, 4, 2, 1, 1, 1, 0, 0] ∈
      MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal :=
    (MvPolynomial.monomialUpperSet (example111Ideal k).integralClosureIdeal).upper
      (fun x ↦ by fin_cases x <;> decide) hu₂
  refine ⟨hv₂, ?_, rfl, rfl, hu₂, ?_, by decide, by decide, hu₂', ?_, by decide, by decide⟩
  · intro x hx; fin_cases x <;> simp [example111Tuple] at hx ⊢
  · ext x; fin_cases x <;> simp [example111Tuple]
  · ext x; fin_cases x <;> simp [example111Tuple]

end Example111

/-! ### 4. All-or-Nothing Support Vanishing on Minimal Generators of `I.integralClosureIdeal` -/

section Lemma112

variable {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
variable {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}

/-- **All-or-nothing support vanishing on minimal generators of `I.integralClosureIdeal`.**
For an ACI generator tuple `u`, if a minimal monomial exponent `u'` of `I.integralClosureIdeal`
has `u' x = 0` at some variable `x` belonging to both `(u i.castSucc).support` and
`(u (Fin.last q)).support`, then `Disjoint u'.support (u i.castSucc).support`. -/
theorem IsACIGeneratorTuple.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero
    (h : IsACIGeneratorTuple k I u) {i : Fin q} {u' : V →₀ ℕ}
    (hu' : u' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal) {x : V}
    (hxi : x ∈ (u i.castSucc).support) (hxlast : x ∈ (u (Fin.last q)).support) (hu'x : u' x = 0) :
    Disjoint u'.support (u i.castSucc).support := by
  obtain ⟨p, hp, rfl⟩ := eq_ceilExponent_of_mem_minimalMonomialExponents_integralClosureIdeal
    h.isMonomialIdeal hu'
  obtain ⟨w, hw0, _, hwp⟩ := (h.mem_newtonPolyhedron_iff p).mp hp
  have hp_nonneg : ∀ r : Fin (q + 1), 0 ≤ w r * (u r x : ℚ) :=
    fun r ↦ mul_nonneg (hw0 r) (Nat.cast_nonneg _)
  have hsum_le0 : ∑ r, w r * (u r x : ℚ) ≤ 0 := by
    rw [hwp x]
    rw [MvPolynomial.ceilExponent_apply, Nat.ceil_eq_zero] at hu'x
    exact hu'x
  have hsum_eq0 : ∑ r, w r * (u r x : ℚ) = 0 :=
    le_antisymm hsum_le0 (Finset.sum_nonneg fun r _ ↦ hp_nonneg r)
  have hterm_zero : ∀ r : Fin (q + 1), w r * (u r x : ℚ) = 0 := fun r ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hp_nonneg t)).mp hsum_eq0 r (Finset.mem_univ r)
  have hwi0 : w i.castSucc = 0 :=
    (mul_eq_zero.mp (hterm_zero i.castSucc)).resolve_right
      (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hxi))
  have hwlast0 : w (Fin.last q) = 0 :=
    (mul_eq_zero.mp (hterm_zero (Fin.last q))).resolve_right
      (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hxlast))
  rw [Finset.disjoint_left]
  intro y hy_ceil hyi
  apply Finsupp.mem_support_iff.mp hy_ceil
  rw [MvPolynomial.ceilExponent_apply, ← hwp y, Fin.sum_univ_castSucc, hwlast0, zero_mul, add_zero]
  have hsum_y0 : ∑ j : Fin q, w j.castSucc * (u j.castSucc y : ℚ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; rw [hwi0, zero_mul]
      · have huj0 : u j.castSucc y = 0 :=
          Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (h.pairwise_disjoint_support hji) hyi)
        rw [huj0, Nat.cast_zero, mul_zero]
  rw [hsum_y0, Nat.ceil_zero]

/-- Whenever `u` is in `IsMinimalLcmDivisibleACITuple u s` form and a minimal monomial exponent `u'`
of `I.integralClosureIdeal` has support disjoint from `(u i.castSucc).support`, `u'` divides the
least common multiple `(Finset.univ.erase i).sup (u ∘ Fin.castSucc)`. -/
theorem IsACIGeneratorTuple.le_erase_sup_of_mem_minimal_integralClosure_of_disjoint
    [DecidableEq (Fin q)] (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    {i : Fin q} {u' : V →₀ ℕ}
    (hu' : u' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal)
    (hdisj : Disjoint u'.support (u i.castSucc).support) :
    u' ≤ (Finset.univ.erase i).sup (u ∘ Fin.castSucc) := by
  obtain ⟨_, _, hlast_le, _⟩ := (isMinimalLcmDivisibleACITuple_iff_sup h.injective).mp hm
  intro y
  rw [finset_sup_apply_eq]
  by_cases hyi : y ∈ (u i.castSucc).support
  · rw [Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hyi)]
    exact Nat.zero_le _
  · have hui0 : u i.castSucc y = 0 := Finsupp.notMem_support_iff.mp hyi
    have hcast_le : ∀ j : Fin q, u j.castSucc y ≤
        (Finset.univ.erase i).sup fun t : Fin q ↦ (u ∘ Fin.castSucc) t y := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [hui0]; exact Nat.zero_le _
      · exact Finset.le_sup (f := fun t : Fin q ↦ (u ∘ Fin.castSucc) t y)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    refine (apply_le_sup_of_mem_minimalMonomialExponents_integralClosureIdeal
      h.isMonomialIdeal hu' y).trans (Finset.sup_le fun g hg ↦ ?_)
    obtain ⟨r, rfl⟩ := h.range_eq.symm ▸ MvPolynomial.mem_minimalMonomialFinset_iff.mp hg
    rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
    · exact hcast_le j
    · have hly := hlast_le y
      rw [finset_sup_apply_eq] at hly
      exact hly.trans (Finset.sup_le fun j _ ↦ hcast_le j)

/-- Combined consequence of all-or-nothing support vanishing: if `u` is in
`IsMinimalLcmDivisibleACITuple u s` form and a minimal monomial exponent `u'` of
`I.integralClosureIdeal` vanishes at some variable in
`(u i.castSucc).support ∩ (u (Fin.last q)).support`, then
`u' ≤ (Finset.univ.erase i).sup (u ∘ Fin.castSucc)`. -/
theorem IsACIGeneratorTuple.le_erase_sup_of_mem_minimal_integralClosure_of_eq_zero
    (h : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s) {i : Fin q}
    {u' : V →₀ ℕ} (hu' : u' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal)
    {x : V} (hxi : x ∈ (u i.castSucc).support) (hxlast : x ∈ (u (Fin.last q)).support)
    (hu'x : u' x = 0) :
    u' ≤ (Finset.univ.erase i).sup (u ∘ Fin.castSucc) :=
  h.le_erase_sup_of_mem_minimal_integralClosure_of_disjoint hm hu'
    (h.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero hu' hxi hxlast hu'x)

end Lemma112

section CounterexampleAndExample113

/-- Non-minimal counterexample showing that the `MvPolynomial.minimalMonomialExponents` hypothesis
in `IsACIGeneratorTuple.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero` is essential:
on `example111Ideal ℚ`, the non-minimal monomial exponent `u' = ![0, 0, 1, 0, 4, 2, 2, 3]` belongs
to `MvPolynomial.monomialUpperSet (example111Ideal ℚ).integralClosureIdeal` and vanishes at the
shared variable `0 ∈ (example111Tuple 0).support ∩ (example111Tuple 2).support`, yet `u' 2 = 1` so
`u'.support` is not disjoint from `(example111Tuple 0).support`. -/
theorem lemma112_nonminimal_counterexample :
    let u' : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 1, 0, 4, 2, 2, 3]
    IsACIGeneratorTuple ℚ (example111Ideal ℚ) example111Tuple ∧
      IsMinimalLcmDivisibleACITuple example111Tuple 2 ∧
      u' ∈ MvPolynomial.monomialUpperSet (example111Ideal ℚ).integralClosureIdeal ∧
      (0 : Fin 8) ∈ (example111Tuple (0 : Fin 2).castSucc).support ∧
      (0 : Fin 8) ∈ (example111Tuple (Fin.last 2)).support ∧
      u' 0 = 0 ∧
      ¬ Disjoint u'.support (example111Tuple (0 : Fin 2).castSucc).support ∧
      u' ∉ MvPolynomial.minimalMonomialExponents (example111Ideal ℚ).integralClosureIdeal := by
  let u' : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 1, 0, 4, 2, 2, 3]
  have hu' : u' ∈ MvPolynomial.monomialUpperSet (example111Ideal ℚ).integralClosureIdeal :=
    mem_integralClosure_example111 (b := Finsupp.equivFunOnFinite.symm ![0, 0, 1, 0, 4, 2, 2, 3])
      ![0, 1, 0]
  have h0 : (0 : Fin 8) ∈ (example111Tuple (0 : Fin 2).castSucc).support := by
    simp [example111Tuple]
  have h0_last : (0 : Fin 8) ∈ (example111Tuple (Fin.last 2)).support := by
    simp [example111Tuple]
  have h2u' : (2 : Fin 8) ∈ u'.support := by simp [u']
  have hndisj : ¬ Disjoint u'.support (example111Tuple (0 : Fin 2).castSucc).support := fun hd ↦
    Finset.disjoint_left.mp hd h2u' (by simp [example111Tuple])
  refine ⟨isACIGeneratorTuple_example111Ideal ℚ, isMinimalLcmDivisibleACITuple_example111Ideal,
    hu', h0, h0_last, rfl, hndisj, fun hmin ↦ hndisj <|
      (isACIGeneratorTuple_example111Ideal ℚ)
        |>.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero hmin h0 h0_last rfl⟩

/-- Generator exponent tuple
`(![3,4,2,1,0,0,0,0,0,0], ![0,0,0,0,4,2,2,3,0,0], ![0,0,0,0,0,0,0,0,2,1],`
`![2,2,0,0,3,2,0,0,0,0])` in `Fin 10 →₀ ℕ` for `example113Ideal`. -/
noncomputable def example113Tuple : Fin 4 → Fin 10 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![3, 4, 2, 1, 0, 0, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 4, 2, 2, 3, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 2, 1],
    Finsupp.equivFunOnFinite.symm ![2, 2, 0, 0, 3, 2, 0, 0, 0, 0]]

lemma example113Tuple_def :
    example113Tuple =
      ![Finsupp.equivFunOnFinite.symm ![3, 4, 2, 1, 0, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 4, 2, 2, 3, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 2, 1],
        Finsupp.equivFunOnFinite.symm ![2, 2, 0, 0, 3, 2, 0, 0, 0, 0]] := by
  unfold example113Tuple; rfl

/-- Ten-variable almost complete intersection monomial ideal
`(X 0 ^ 3 * X 1 ^ 4 * X 2 ^ 2 * X 3, X 4 ^ 4 * X 5 ^ 2 * X 6 ^ 2 * X 7 ^ 3, X 8 ^ 2 * X 9,
  X 0 ^ 2 * X 1 ^ 2 * X 4 ^ 3 * X 5 ^ 2)` in `MvPolynomial (Fin 10) k`. -/
noncomputable def example113Ideal (k : Type*) [CommSemiring k] :
    Ideal (MvPolynomial (Fin 10) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3,
     MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 * MvPolynomial.X 7 ^ 3,
     MvPolynomial.X 8 ^ 2 * MvPolynomial.X 9,
     MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 3 * MvPolynomial.X 5 ^ 2}

lemma example113Ideal_def (k : Type*) [CommSemiring k] :
    example113Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3,
       MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 * MvPolynomial.X 7 ^ 3,
       MvPolynomial.X 8 ^ 2 * MvPolynomial.X 9,
       MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 3 * MvPolynomial.X 5 ^ 2} :=
  by unfold example113Ideal; rfl

private lemma example113Ideal_eq_span_range (k : Type*) [CommSemiring k] :
    example113Ideal k = Ideal.span
      (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (example113Tuple r) (1 : k)) := by
  have h0 : MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 =
      MvPolynomial.monomial (example113Tuple 0) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example113Tuple])
  have h1 : MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 *
        MvPolynomial.X 7 ^ 3 = MvPolynomial.monomial (example113Tuple 1) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example113Tuple])
  have h2 : MvPolynomial.X 8 ^ 2 * MvPolynomial.X 9 =
      MvPolynomial.monomial (example113Tuple 2) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, X_eq_monomial_one]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example113Tuple])
  have h3 : MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 ^ 3 *
        MvPolynomial.X 5 ^ 2 = MvPolynomial.monomial (example113Tuple 3) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example113Tuple])
  rw [example113Ideal_def, h0, h1, h2, h3]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]

/-- Over any nontrivial commutative ring `k`, `example113Tuple` is an almost complete intersection
generator tuple for `example113Ideal k` (`q = 3`). -/
theorem isACIGeneratorTuple_example113Ideal (k : Type*) [CommRing k] [Nontrivial k] :
    IsACIGeneratorTuple k (example113Ideal k) example113Tuple := by
  refine isACIGeneratorTuple_of_span_range (by omega) (example113Ideal_eq_span_range k)
    (fun i ↦ ?_) (fun i j hij ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> [exact vec_ne_at 0 (by dsimp [example113Tuple]; decide);
      exact vec_ne_at 4 (by dsimp [example113Tuple]; decide);
      exact vec_ne_at 8 (by dsimp [example113Tuple]; decide)]
  · fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl)
            | exact disjoint_support_of_forall_eq_zero (by dsimp [example113Tuple]; decide)
  · fin_cases i <;> [exact vec_not_le_at 4 (by dsimp [example113Tuple]; decide);
      exact vec_not_le_at 0 (by dsimp [example113Tuple]; decide);
      exact vec_not_le_at 0 (by dsimp [example113Tuple]; decide)]
  · fin_cases i <;> [exact vec_not_le_at 0 (by dsimp [example113Tuple]; decide);
      exact vec_not_le_at 4 (by dsimp [example113Tuple]; decide);
      exact vec_not_le_at 8 (by dsimp [example113Tuple]; decide)]

/-- `example113Tuple` is in minimal-LCM-divisible normal form with `s = 2`. -/
theorem isMinimalLcmDivisibleACITuple_example113Ideal :
    IsMinimalLcmDivisibleACITuple example113Tuple 2 := by
  have h := isACIGeneratorTuple_example113Ideal ℚ
  exact isMinimalLcmDivisibleACITuple_of_witnesses h.injective h.pairwise_disjoint_support
    le_rfl (by omega) (by dsimp [example113Tuple]; decide) (by dsimp [example113Tuple]; decide)

/-- Shared variable supports of `example113Tuple 0`, `example113Tuple 1`, and `example113Tuple 2`
with `example113Tuple 3`: `{0, 1}`, `{4, 5}`, and `∅`. -/
theorem support_inter_example113Tuple :
    (example113Tuple 0).support ∩ (example113Tuple 3).support = ({0, 1} : Finset (Fin 10)) ∧
      (example113Tuple 1).support ∩ (example113Tuple 3).support = ({4, 5} : Finset (Fin 10)) ∧
      (example113Tuple 2).support ∩ (example113Tuple 3).support = (∅ : Finset (Fin 10)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext x; fin_cases x <;> simp [example113Tuple])

private lemma mem_integralClosure_example113 {k : Type*} [CommRing k] [IsDomain k]
    {b : Fin 10 →₀ ℕ} (w : Fin 4 → ℚ)
    (hw0 : ∀ r, 0 ≤ w r := by intro r; fin_cases r <;> norm_num)
    (hw1 : w 0 + w 1 + w 2 + w 3 = 1 := by norm_num)
    (hwb : ∀ x : Fin 10, w 0 * (example113Tuple 0 x : ℚ) + w 1 * (example113Tuple 1 x : ℚ) +
      w 2 * (example113Tuple 2 x : ℚ) + w 3 * (example113Tuple 3 x : ℚ) ≤ (b x : ℚ) :=
      by intro x; fin_cases x <;> dsimp [example113Tuple] <;> norm_num) :
    b ∈ MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal :=
  ((isACIGeneratorTuple_example113Ideal k).mem_monomialUpperSet_integralClosureIdeal_iff b).mpr
    ⟨w, hw0, by rwa [Fin.sum_univ_four], fun x ↦ by rw [Fin.sum_univ_four]; exact hwb x⟩

/-- Over any commutative integral domain `k`, all eleven non-generator minimal integral-closure
monomials of `example113Ideal k` belong to
`MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal`. -/
theorem example113Ideal_generators_mem_integralClosure (k : Type*) [CommRing k] [IsDomain k] :
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 2, 1, 1, 2, 1, 1] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 2, 1, 0, 0, 1, 1] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 4, 2, 1, 2, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 1, 1, 1, 3, 2, 2, 3, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![1, 2, 1, 1, 3, 2, 2, 2, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 0, 0, 0, 0, 1, 1] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 2, 1, 1, 2, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![2, 3, 1, 1, 2, 1, 1, 1, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![3, 3, 1, 1, 2, 1, 0, 0, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![3, 3, 2, 1, 1, 1, 1, 1, 0, 0] ∈
        MvPolynomial.monomialUpperSet (example113Ideal k).integralClosureIdeal :=
  ⟨mem_integralClosure_example113 ![0, 1 / 2, 1 / 2, 0],
   mem_integralClosure_example113 ![0, 0, 1 / 2, 1 / 2],
   mem_integralClosure_example113 ![0, 1 / 2, 0, 1 / 2],
   mem_integralClosure_example113 ![1 / 4, 1 / 4, 1 / 2, 0],
   mem_integralClosure_example113 ![1 / 4, 3 / 4, 0, 0],
   mem_integralClosure_example113 ![1 / 3, 2 / 3, 0, 0],
   mem_integralClosure_example113 ![1 / 2, 0, 1 / 2, 0],
   mem_integralClosure_example113 ![1 / 2, 1 / 2, 0, 0],
   mem_integralClosure_example113 ![1 / 2, 1 / 4, 0, 1 / 4],
   mem_integralClosure_example113 ![1 / 2, 0, 0, 1 / 2],
   mem_integralClosure_example113 ![3 / 4, 1 / 4, 0, 0]⟩

private lemma nat_le_of_sub_one_lt_rat {m n : ℕ} {q : ℚ} (hq : q ≤ (n : ℚ))
    (hm : m = 0 ∨ ((m - 1 : ℕ) : ℚ) < q) : m ≤ n := by
  rcases hm with rfl | hlt
  · exact Nat.zero_le n
  · have : m - 1 < n := Nat.cast_lt.mp (hlt.trans_le hq)
    omega

/-- Over any commutative integral domain `k`, the exponents `![0, 0, 0, 0, 2, 1, 1, 2, 1, 1]` and
`![2, 2, 1, 1, 0, 0, 0, 0, 1, 1]` belong to
`MvPolynomial.minimalMonomialExponents (example113Ideal k).integralClosureIdeal`. -/
theorem mem_minimalMonomialExponents_integralClosure_example113 (k : Type*) [CommRing k]
    [IsDomain k] :
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 2, 1, 1, 2, 1, 1] ∈
        MvPolynomial.minimalMonomialExponents (example113Ideal k).integralClosureIdeal ∧
      Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 0, 0, 0, 0, 1, 1] ∈
        MvPolynomial.minimalMonomialExponents (example113Ideal k).integralClosureIdeal := by
  have h := isACIGeneratorTuple_example113Ideal k
  have hg := example113Ideal_generators_mem_integralClosure k
  refine ⟨⟨hg.1, fun b hb hle ↦ ?_⟩, ⟨hg.2.2.2.2.2.2.1, fun b hb hle ↦ ?_⟩⟩
  · obtain ⟨w, hw0, hw1, hwb⟩ := (h.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc0 := (hwb 0).trans (Nat.cast_le.mpr (hle 0))
    have hc4 := (hwb 4).trans (Nat.cast_le.mpr (hle 4))
    have hc8 := (hwb 8).trans (Nat.cast_le.mpr (hle 8))
    rw [Fin.sum_univ_four] at hw1 hc0 hc4 hc8
    dsimp [example113Tuple] at hc0 hc4 hc8
    have hw0_eq : w 0 = 0 := by linarith [hw0 0, hw0 3]
    have hw3_eq : w 3 = 0 := by linarith [hw0 0, hw0 3]
    have hw1_eq : w 1 = 1 / 2 := by linarith [hw0 1, hw0 2]
    have hw2_eq : w 2 = 1 / 2 := by linarith [hw0 1, hw0 2]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_four, hw0_eq, hw1_eq, hw2_eq, hw3_eq] at hx
    exact nat_le_of_sub_one_lt_rat hx (by fin_cases x <;> dsimp [example113Tuple] <;> norm_num)
  · obtain ⟨w, hw0, hw1, hwb⟩ := (h.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc1 := (hwb 1).trans (Nat.cast_le.mpr (hle 1))
    have hc4 := (hwb 4).trans (Nat.cast_le.mpr (hle 4))
    have hc8 := (hwb 8).trans (Nat.cast_le.mpr (hle 8))
    rw [Fin.sum_univ_four] at hw1 hc1 hc4 hc8
    dsimp [example113Tuple] at hc1 hc4 hc8
    have hw1_eq : w 1 = 0 := by linarith [hw0 1, hw0 3]
    have hw3_eq : w 3 = 0 := by linarith [hw0 1, hw0 3]
    have hw0_eq : w 0 = 1 / 2 := by linarith [hw0 0, hw0 2]
    have hw2_eq : w 2 = 1 / 2 := by linarith [hw0 0, hw0 2]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_four, hw0_eq, hw1_eq, hw2_eq, hw3_eq] at hx
    exact nat_le_of_sub_one_lt_rat hx (by fin_cases x <;> dsimp [example113Tuple] <;> norm_num)

/-- All-or-nothing variable vanishing across minimal generators of
`(example113Ideal k).integralClosureIdeal`: any minimal generator vanishing at `0` or `1` vanishes
on `{0, 1, 2, 3}`, and any minimal generator vanishing at `4` or `5` vanishes on `{4, 5, 6, 7}`. -/
theorem example113Ideal_vanishing_of_mem_minimal_integralClosure {k : Type*} [CommRing k]
    [IsDomain k] {u' : Fin 10 →₀ ℕ}
    (hu' : u' ∈ MvPolynomial.minimalMonomialExponents (example113Ideal k).integralClosureIdeal) :
    ((u' 0 = 0 ∨ u' 1 = 0) →
        Disjoint u'.support ({0, 1, 2, 3} : Finset (Fin 10)) ∧
          ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 10)), u' j = 0) ∧
      ((u' 4 = 0 ∨ u' 5 = 0) →
        Disjoint u'.support ({4, 5, 6, 7} : Finset (Fin 10)) ∧
          ∀ j ∈ ({4, 5, 6, 7} : Finset (Fin 10)), u' j = 0) := by
  have h := isACIGeneratorTuple_example113Ideal k
  have hsupp0 : (example113Tuple (0 : Fin 3).castSucc).support = {0, 1, 2, 3} := by
    ext x; fin_cases x <;> simp [example113Tuple]
  have hsupp1 : (example113Tuple (1 : Fin 3).castSucc).support = {4, 5, 6, 7} := by
    ext x; fin_cases x <;> simp [example113Tuple]
  refine ⟨fun h01 ↦ ?_, fun h45 ↦ ?_⟩
  · have hd : Disjoint u'.support ({0, 1, 2, 3} : Finset (Fin 10)) := by
      rw [← hsupp0]
      rcases h01 with h0 | h1
      · exact h.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero hu'
          (by simp [example113Tuple]) (by simp [example113Tuple]) h0
      · exact h.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero hu'
          (by simp [example113Tuple]) (by simp [example113Tuple]) h1
    exact ⟨hd, fun j hj ↦ Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hj)⟩
  · have hd : Disjoint u'.support ({4, 5, 6, 7} : Finset (Fin 10)) := by
      rw [← hsupp1]
      rcases h45 with h4 | h5
      · exact h.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero hu'
          (by simp [example113Tuple]) (by simp [example113Tuple]) h4
      · exact h.disjoint_support_of_mem_minimal_integralClosure_of_eq_zero hu'
          (by simp [example113Tuple]) (by simp [example113Tuple]) h5
    exact ⟨hd, fun j hj ↦ Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hj)⟩

end CounterexampleAndExample113

/-! ### 5. Integral-Closure Support Condition for Regularity Bounds -/

section Remark113

/-- Tuple-level integral-closure support condition on
`MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \ Set.range (u ∘ Fin.castSucc)` for an
ACI generator tuple `u` in `IsMinimalLcmDivisibleACITuple u s` form: either every `i` with `i.1 < s`
admits a non-regular-sequence minimal generator of `I.integralClosureIdeal` whose support does not
contain `(u i.castSucc).support ∩ (u (Fin.last q)).support`, or for each `i` with `i.1 < s` where
every such minimal generator contains `(u i.castSucc).support ∩ (u (Fin.last q)).support`, some such
minimal generator `v''` has no other variables from `(u i.castSucc).support` and achieves the
minimum positive exponent in `G(Ī)` at every variable of
`(u i.castSucc).support ∩ (u (Fin.last q)).support`. -/
@[expose] def ACITupleIntegralClosureCondition {V : Type*} (k : Type*) [CommRing k] [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) {q : ℕ} (u : Fin (q + 1) → V →₀ ℕ) (s : ℕ) : Prop :=
  (∀ i : Fin q, i.1 < s →
      ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        ¬ ((u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support)) ∨
    (∀ i : Fin q, i.1 < s →
      (∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        (u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support) →
      ∃ v'' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        Disjoint (v''.support \ ((u i.castSucc).support ∩ (u (Fin.last q)).support))
          (u i.castSucc).support ∧
        ∀ x ∈ (u i.castSucc).support ∩ (u (Fin.last q)).support,
          ∀ g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
            x ∈ g.support → v'' x ≤ g x)

lemma aciTupleIntegralClosureCondition_def {V : Type*} (k : Type*) [CommRing k] [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) {q : ℕ} (u : Fin (q + 1) → V →₀ ℕ) (s : ℕ) :
    ACITupleIntegralClosureCondition k I u s =
      ((∀ i : Fin q, i.1 < s →
          ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
               Set.range (u ∘ Fin.castSucc),
            ¬ ((u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support)) ∨
        (∀ i : Fin q, i.1 < s →
          (∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
              Set.range (u ∘ Fin.castSucc),
            (u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support) →
          ∃ v'' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
              Set.range (u ∘ Fin.castSucc),
            Disjoint (v''.support \ ((u i.castSucc).support ∩ (u (Fin.last q)).support))
              (u i.castSucc).support ∧
            ∀ x ∈ (u i.castSucc).support ∩ (u (Fin.last q)).support,
              ∀ g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
                x ∈ g.support → v'' x ≤ g x)) := rfl

@[simp, grind =] lemma aciTupleIntegralClosureCondition_iff {V k : Type*} [CommRing k]
    [DecidableEq V] {I : Ideal (MvPolynomial V k)} {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} {s : ℕ} :
    ACITupleIntegralClosureCondition k I u s ↔
      (∀ i : Fin q, i.1 < s →
          ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
              Set.range (u ∘ Fin.castSucc),
            ¬ ((u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support)) ∨
        (∀ i : Fin q, i.1 < s →
          (∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
              Set.range (u ∘ Fin.castSucc),
            (u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support) →
          ∃ v'' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
              Set.range (u ∘ Fin.castSucc),
            Disjoint (v''.support \ ((u i.castSucc).support ∩ (u (Fin.last q)).support))
              (u i.castSucc).support ∧
            ∀ x ∈ (u i.castSucc).support ∩ (u (Fin.last q)).support,
              ∀ g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
                x ∈ g.support → v'' x ≤ g x) := Iff.rfl

/-- Per-index characterization of `ACITupleIntegralClosureCondition`: the two-case disjunction is
equivalent to the uniform per-index implication for every `i : Fin q` with `i.1 < s`. -/
theorem aciTupleIntegralClosureCondition_iff_forall {V k : Type*} [CommRing k] [DecidableEq V]
    {I : Ideal (MvPolynomial V k)} {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} {s : ℕ} :
    ACITupleIntegralClosureCondition k I u s ↔
      ∀ i : Fin q, i.1 < s →
        (∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
            Set.range (u ∘ Fin.castSucc),
          (u i.castSucc).support ∩ (u (Fin.last q)).support ⊆ v.support) →
        ∃ v'' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
            Set.range (u ∘ Fin.castSucc),
          Disjoint (v''.support \ ((u i.castSucc).support ∩ (u (Fin.last q)).support))
            (u i.castSucc).support ∧
          ∀ x ∈ (u i.castSucc).support ∩ (u (Fin.last q)).support,
            ∀ g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
              x ∈ g.support → v'' x ≤ g x := by
  refine ⟨?_, Or.inr⟩
  rintro (h1 | h2) i hi hall
  · obtain ⟨v, hv, hnot⟩ := h1 i hi
    exact False.elim (hnot (hall v hv))
  · exact h2 i hi hall

/-- Ideal-level integral-closure regularity condition for almost complete intersection monomial
ideals: either `I` is dominant, or `I` admits a minimal-LCM-divisible ACI generator tuple satisfying
`ACITupleIntegralClosureCondition`. -/
@[expose] def ACIIntegralClosureCondition {V : Type*} (k : Type*) [CommRing k] [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) : Prop :=
  IsDominantMonomialIdeal I ∨
    ∃ (q s : ℕ) (u : Fin (q + 1) → V →₀ ℕ),
      IsACIGeneratorTuple k I u ∧
      IsMinimalLcmDivisibleACITuple u s ∧
      ACITupleIntegralClosureCondition k I u s

lemma aciIntegralClosureCondition_def {V : Type*} (k : Type*) [CommRing k] [DecidableEq V]
    (I : Ideal (MvPolynomial V k)) :
    ACIIntegralClosureCondition k I =
      (IsDominantMonomialIdeal I ∨
        ∃ (q s : ℕ) (u : Fin (q + 1) → V →₀ ℕ),
          IsACIGeneratorTuple k I u ∧
          IsMinimalLcmDivisibleACITuple u s ∧
          ACITupleIntegralClosureCondition k I u s) := rfl

@[simp, grind =] lemma aciIntegralClosureCondition_iff {V k : Type*} [CommRing k] [DecidableEq V]
    {I : Ideal (MvPolynomial V k)} :
    ACIIntegralClosureCondition k I ↔
      IsDominantMonomialIdeal I ∨
        ∃ (q s : ℕ) (u : Fin (q + 1) → V →₀ ℕ),
          IsACIGeneratorTuple k I u ∧
          IsMinimalLcmDivisibleACITuple u s ∧
          ACITupleIntegralClosureCondition k I u s := Iff.rfl

/-- Over any commutative integral domain `k`, `example113Tuple` satisfies
`ACITupleIntegralClosureCondition` with `s = 2` for `example113Ideal k`. -/
theorem aciTupleIntegralClosureCondition_example113Ideal (k : Type*) [CommRing k] [IsDomain k] :
    ACITupleIntegralClosureCondition k (example113Ideal k) example113Tuple 2 := by
  obtain ⟨hg₁, hg₇⟩ := mem_minimalMonomialExponents_integralClosure_example113 k
  refine Or.inl fun i hi ↦ ?_
  fin_cases i
  · refine ⟨_, ⟨hg₁, fun ⟨j, hj⟩ ↦ ?_⟩, fun hsub ↦ ?_⟩
    · have hj8 := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 8) hj
      fin_cases j <;> simp [example113Tuple] at hj8
    · have h0 : (0 : Fin 10) ∈
          (example113Tuple (0 : Fin 3).castSucc).support ∩
            (example113Tuple (Fin.last 3)).support := by simp [example113Tuple]
      exact (by simp : (0 : Fin 10) ∉
        (Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 2, 1, 1, 2, 1, 1] : Fin 10 →₀ ℕ).support)
        (hsub h0)
  · refine ⟨_, ⟨hg₇, fun ⟨j, hj⟩ ↦ ?_⟩, fun hsub ↦ ?_⟩
    · have hj8 := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 8) hj
      fin_cases j <;> simp [example113Tuple] at hj8
    · have h4 : (4 : Fin 10) ∈
          (example113Tuple (1 : Fin 3).castSucc).support ∩
            (example113Tuple (Fin.last 3)).support := by simp [example113Tuple]
      exact (by simp : (4 : Fin 10) ∉
        (Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 0, 0, 0, 0, 1, 1] : Fin 10 →₀ ℕ).support)
        (hsub h4)
  · exact False.elim (Nat.lt_irrefl 2 hi)

/-- Over any commutative integral domain `k`, `example113Ideal k` satisfies
`ACIIntegralClosureCondition k` (via its semidominant minimal-LCM-divisible generator tuple). -/
theorem aciIntegralClosureCondition_example113Ideal (k : Type*) [CommRing k] [IsDomain k] :
    ACIIntegralClosureCondition k (example113Ideal k) :=
  Or.inr ⟨3, 2, example113Tuple, isACIGeneratorTuple_example113Ideal k,
    isMinimalLcmDivisibleACITuple_example113Ideal,
    aciTupleIntegralClosureCondition_example113Ideal k⟩

end Remark113

end Papers.arxiv_2606_08009
