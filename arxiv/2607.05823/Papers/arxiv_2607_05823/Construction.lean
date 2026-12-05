module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Large Sets of Integers with
   No Harmonic Triples", arXiv:2607.05823, https://arxiv.org/abs/2607.05823. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2607_05823.Basic
public import Papers.arxiv_2607_05823.FiniteFieldInput
public import Papers.arxiv_2607_05823.HarmonicDeletionBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Probabilistic Affine Filter, Deletion Step, and Cardinality Core

This module formalizes the probabilistic finite-field construction and deletion argument for
harmonic-triple-free subsets of `{1, ..., Y}`:

1. **Affine images in `ZMod q` (`affineImage`)**: preservation of cardinality and `ThreeAPFree`.
2. **Initial filtered set `B₀(λ, μ)` and pruned set `B(λ, μ)`**: restricting `oddCoprimeFinset q Y`
   to residues whose inverses modulo `q` lie in `affineImage R lam mu`, then deleting the largest
   element of every surviving harmonic triple `b < a < c`.
3. **Uniform counting and probability over `(ZMod q)ˣ × ZMod q`**: exact fiber count
   `card_affineHit`, uniform hitting probability `(R.card : ℝ) / q`, and exact total size of
   `B₀(λ, μ)`.
4. **Deletion bound and pigeonhole existence**: reducing every surviving harmonic triple in
   `B₀(λ, μ)` to an entry of `collapsedTriples q Y`, bounding the expected number of deletions by
   `(R.card / q) * U_q(Y)`, and extracting a good affine parameter `(lam, mu)`, plus a concrete
   witness at `q = 17, Y = 100`.
5. **Asymptotic cardinality core**: combining Bertrand prime selection (`K = 24`) and finite-field
   `3`-AP-free inputs to construct harmonic-triple-free subsets of `{1, ..., Y}` of size at least
   `(1 / 12) * Y * exp (-(C + o(1)) * √(log (log Y)))`, in both unconditional Behrend form (under
   standard Lean axioms) and EHPS form.

## Main declarations

- `affineImage`, `card_affineImage`, `threeAPFree_affineImage`.
- `filteredSet`, `prunedSet`, `harmonicTripleFree_prunedSet`.
- `affineExpectation`, `affineProb`, `card_affineHit`, `affineProb_mem_affineImage`,
  `sum_card_filteredSet`, `expectation_card_filteredSet`.
- `card_sdiff_prunedSet_le_collapsed`, `affineProb_collapsedTriple_eq_of_mem`,
  `sum_card_sdiff_le`, `expectation_card_sdiff_prunedSet_le`, `expectation_prunedSet_ge`,
  `exists_prunedSet_card_ge`, `prunedSet_witness_seventeen`.
- `exists_harmonicTripleFree_Icc_of_finiteField_bound`,
  `exists_harmonicTripleFree_Icc_of_finiteField_o_bound`,
  `exists_harmonicTripleFree_Icc_behrend`, `exists_harmonicTripleFree_Icc_behrend_o_bound`,
  `exists_harmonicTripleFree_Icc_ehps`, `exists_harmonicTripleFree_Icc_ehps_o_bound`.

## Source correspondence

- `HM_bounds.tex`, Section 3:
  - Affine images `R_{λ, μ} = λ R + μ`: `affineImage`, `threeAPFree_affineImage`.
  - Filtered and pruned sets `B₀(λ, μ)` and `B(λ, μ)`: `filteredSet`, `prunedSet`,
    `harmonicTripleFree_prunedSet`.
  - Exact hitting probability `δ = |R| / q` and `𝔼[|B₀|] = δ |V|`: `card_affineHit`,
    `affineProb_mem_affineImage`, `expectation_card_filteredSet`.
  - Deletion bound `𝔼[|B₀ \ B|] ≤ δ U_q(Y)` and pigeonhole step:
    `card_sdiff_prunedSet_le_collapsed`, `expectation_card_sdiff_prunedSet_le`,
    `expectation_prunedSet_ge`, `exists_prunedSet_card_ge`.
  - Main cardinality construction: `exists_harmonicTripleFree_Icc_ehps`,
    `exists_harmonicTripleFree_Icc_ehps_o_bound` (and unconditional Behrend counterparts).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05823

open Filter

section AffineImages

/-- The affine image `λ R + μ` of a finite subset `R ⊆ ZMod q` under `λ ∈ (ZMod q)ˣ` and
`μ ∈ ZMod q`. -/
def affineImage {q : ℕ} (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    Finset (ZMod q) :=
  R.image fun r ↦ (lam : ZMod q) * r + mu

/-- Definitional unfolding of `affineImage`. -/
theorem affineImage_def {q : ℕ} (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    affineImage R lam mu = R.image fun r ↦ (lam : ZMod q) * r + mu := rfl

/-- Membership characterization for `affineImage`. -/
@[simp, grind =]
theorem mem_affineImage_iff {q : ℕ} {R : Finset (ZMod q)} {lam : (ZMod q)ˣ} {mu z : ZMod q} :
    z ∈ affineImage R lam mu ↔ ∃ r ∈ R, (lam : ZMod q) * r + mu = z := by
  rw [affineImage_def, Finset.mem_image]

private theorem affine_map_injective {q : ℕ} (lam : (ZMod q)ˣ) (mu : ZMod q) :
    Function.Injective (fun r : ZMod q ↦ (lam : ZMod q) * r + mu) := by
  intro r₁ r₂ h
  have hmul : (lam : ZMod q) * r₁ = (lam : ZMod q) * r₂ := add_right_cancel h
  have hinv := congrArg (((lam⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) hmul
  simpa [← mul_assoc] using hinv

/-- Affine transformations preserve the cardinality of subsets of `ZMod q`. -/
theorem card_affineImage {q : ℕ} (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    (affineImage R lam mu).card = R.card := by
  rw [affineImage_def]
  exact Finset.card_image_of_injective R (affine_map_injective lam mu)

/-- Affine images of `ThreeAPFree` subsets of `ZMod q` remain `ThreeAPFree`. -/
theorem threeAPFree_affineImage {q : ℕ} {R : Finset (ZMod q)}
    (hR : ThreeAPFree (R : Set (ZMod q))) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    ThreeAPFree ((affineImage R lam mu : Finset (ZMod q)) : Set (ZMod q)) := by
  intro x hx y hy z hz hAP
  rw [Finset.mem_coe, mem_affineImage_iff] at hx hy hz
  rcases hx with ⟨r₁, hr₁, rfl⟩
  rcases hy with ⟨r₂, hr₂, rfl⟩
  rcases hz with ⟨r₃, hr₃, rfl⟩
  have hadd : (lam : ZMod q) * (r₁ + r₃) + (mu + mu) =
      (lam : ZMod q) * (r₂ + r₂) + (mu + mu) := by
    calc
      (lam : ZMod q) * (r₁ + r₃) + (mu + mu)
          = ((lam : ZMod q) * r₁ + mu) + ((lam : ZMod q) * r₃ + mu) := by ring
      _ = ((lam : ZMod q) * r₂ + mu) + ((lam : ZMod q) * r₂ + mu) := hAP
      _ = (lam : ZMod q) * (r₂ + r₂) + (mu + mu) := by ring
  have hmul : (lam : ZMod q) * (r₁ + r₃) = (lam : ZMod q) * (r₂ + r₂) := add_right_cancel hadd
  have hsum : r₁ + r₃ = r₂ + r₂ := by
    have hinv := congrArg (((lam⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) hmul
    simpa [← mul_assoc] using hinv
  rw [hR hr₁ hr₂ hr₃ hsum]

end AffineImages

section FilteredAndPrunedSets

/-- The initial filtered subset `B₀(λ, μ) ⊆ oddCoprimeFinset q Y`, consisting of odd integers
`n ∈ [1, Y]` not divisible by `q` whose modular inverse `(n : ZMod q)⁻¹` lies in
`affineImage R lam mu`. -/
def filteredSet (q Y : ℕ) (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    Finset ℕ :=
  (oddCoprimeFinset q Y).filter fun (n : ℕ) ↦ (Nat.cast n : ZMod q)⁻¹ ∈ affineImage R lam mu

/-- Definitional unfolding of `filteredSet`. -/
theorem filteredSet_def (q Y : ℕ) (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    filteredSet q Y R lam mu =
      (oddCoprimeFinset q Y).filter fun (n : ℕ) ↦
        (Nat.cast n : ZMod q)⁻¹ ∈ affineImage R lam mu := rfl

/-- Membership characterization for `filteredSet`. -/
@[simp, grind =]
theorem mem_filteredSet_iff {q Y : ℕ} {R : Finset (ZMod q)} {lam : (ZMod q)ˣ} {mu : ZMod q}
    {n : ℕ} :
    n ∈ filteredSet q Y R lam mu ↔
      n ∈ oddCoprimeFinset q Y ∧ (n : ZMod q)⁻¹ ∈ affineImage R lam mu := by
  rw [filteredSet_def, Finset.mem_filter]

/-- `filteredSet q Y R lam mu` is a subset of `oddCoprimeFinset q Y`. -/
theorem filteredSet_subset_oddCoprime (q Y : ℕ) (R : Finset (ZMod q))
    (lam : (ZMod q)ˣ) (mu : ZMod q) :
    filteredSet q Y R lam mu ⊆ oddCoprimeFinset q Y :=
  Finset.filter_subset _ _

/-- `filteredSet q Y R lam mu` is a subset of `Finset.Icc 1 Y`. -/
theorem filteredSet_subset_Icc (q Y : ℕ) (R : Finset (ZMod q))
    (lam : (ZMod q)ˣ) (mu : ZMod q) :
    filteredSet q Y R lam mu ⊆ Finset.Icc 1 Y :=
  (filteredSet_subset_oddCoprime q Y R lam mu).trans (oddCoprimeFinset_subset_Icc q Y)

/-- The pruned subset `B(λ, μ) ⊆ B₀(λ, μ)`, obtained by deleting every element `c` that is the
largest member of some ordered harmonic triple `b < a < c` in `B₀(λ, μ)`. -/
def prunedSet (q Y : ℕ) (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) : Finset ℕ :=
  (filteredSet q Y R lam mu).filter fun c ↦
    ¬ ∃ b ∈ filteredSet q Y R lam mu, ∃ a ∈ filteredSet q Y R lam mu,
      b < a ∧ a < c ∧ 2 * b * c = a * (b + c)

/-- Definitional unfolding of `prunedSet`. -/
theorem prunedSet_def (q Y : ℕ) (R : Finset (ZMod q)) (lam : (ZMod q)ˣ) (mu : ZMod q) :
    prunedSet q Y R lam mu =
      (filteredSet q Y R lam mu).filter fun c ↦
        ¬ ∃ b ∈ filteredSet q Y R lam mu, ∃ a ∈ filteredSet q Y R lam mu,
          b < a ∧ a < c ∧ 2 * b * c = a * (b + c) := rfl

/-- Membership characterization for `prunedSet` in terms of `IsHarmonicTriple`. -/
@[simp, grind =]
theorem mem_prunedSet_iff {q Y : ℕ} {R : Finset (ZMod q)} {lam : (ZMod q)ˣ} {mu : ZMod q}
    {c : ℕ} :
    c ∈ prunedSet q Y R lam mu ↔
      c ∈ filteredSet q Y R lam mu ∧
        ¬ ∃ b ∈ filteredSet q Y R lam mu, ∃ a ∈ filteredSet q Y R lam mu,
          b < a ∧ a < c ∧ IsHarmonicTriple a b c := by
  rw [prunedSet_def, Finset.mem_filter]
  refine and_congr_right fun hc ↦ not_congr ?_
  have hc_pos : 0 < c := (Finset.mem_Icc.mp (filteredSet_subset_Icc q Y R lam mu hc)).1
  constructor
  · rintro ⟨b, hb, a, ha, hba, hac, heq⟩
    have hb_pos : 0 < b := (Finset.mem_Icc.mp (filteredSet_subset_Icc q Y R lam mu hb)).1
    have ha_pos : 0 < a := lt_trans hb_pos hba
    exact ⟨b, hb, a, ha, hba, hac,
      (isHarmonicTriple_ordered_iff ha_pos hb_pos hc_pos (lt_trans hba hac)).2 ⟨hba, hac, heq⟩⟩
  · rintro ⟨b, hb, a, ha, hba, hac, htrip⟩
    have hb_pos : 0 < b := (Finset.mem_Icc.mp (filteredSet_subset_Icc q Y R lam mu hb)).1
    have ha_pos : 0 < a := lt_trans hb_pos hba
    exact ⟨b, hb, a, ha, hba, hac,
      ((isHarmonicTriple_ordered_iff ha_pos hb_pos hc_pos (lt_trans hba hac)).1 htrip).2.2⟩

/-- `prunedSet q Y R lam mu` is a subset of `filteredSet q Y R lam mu`. -/
theorem prunedSet_subset_filteredSet (q Y : ℕ) (R : Finset (ZMod q))
    (lam : (ZMod q)ˣ) (mu : ZMod q) :
    prunedSet q Y R lam mu ⊆ filteredSet q Y R lam mu :=
  Finset.filter_subset _ _

/-- `prunedSet q Y R lam mu` is a subset of `Finset.Icc 1 Y`. -/
theorem prunedSet_subset_Icc (q Y : ℕ) (R : Finset (ZMod q))
    (lam : (ZMod q)ˣ) (mu : ZMod q) :
    prunedSet q Y R lam mu ⊆ Finset.Icc 1 Y :=
  (prunedSet_subset_filteredSet q Y R lam mu).trans (filteredSet_subset_Icc q Y R lam mu)

/-- Deleting the largest element of every surviving harmonic triple leaves a harmonic-triple-free
set. -/
theorem harmonicTripleFree_prunedSet (q Y : ℕ) (R : Finset (ZMod q))
    (lam : (ZMod q)ˣ) (mu : ZMod q) :
    HarmonicTripleFree ((prunedSet q Y R lam mu : Finset ℕ) : Set ℕ) := by
  rw [harmonicTripleFree_iff_ordered]
  intro b hb a ha c hc hba hac htrip
  rw [Finset.mem_coe, mem_prunedSet_iff] at hc
  have hb0 : b ∈ filteredSet q Y R lam mu := prunedSet_subset_filteredSet q Y R lam mu hb
  have ha0 : a ∈ filteredSet q Y R lam mu := prunedSet_subset_filteredSet q Y R lam mu ha
  exact hc.2 ⟨b, hb0, a, ha0, hba, hac, htrip⟩

end FilteredAndPrunedSets

section UniformAffineCounting

/-- Uniform expectation of a real-valued function over the finite parameter space
`(ZMod q)ˣ × ZMod q`. -/
noncomputable def affineExpectation {q : ℕ} [NeZero q] (X : (ZMod q)ˣ × ZMod q → ℝ) : ℝ :=
  (∑ p : (ZMod q)ˣ × ZMod q, X p) / (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ)

/-- Definitional unfolding of `affineExpectation`. -/
theorem affineExpectation_def {q : ℕ} [NeZero q] (X : (ZMod q)ˣ × ZMod q → ℝ) :
    affineExpectation X =
      (∑ p : (ZMod q)ˣ × ZMod q, X p) / (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ) := rfl

/-- Uniform probability of an event `E` on `(ZMod q)ˣ × ZMod q`. -/
noncomputable def affineProb {q : ℕ} [NeZero q] (E : (ZMod q)ˣ × ZMod q → Prop)
    [DecidablePred E] : ℝ :=
  (((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter E).card : ℝ) /
    (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ)

/-- Definitional unfolding of `affineProb`. -/
theorem affineProb_def {q : ℕ} [NeZero q] (E : (ZMod q)ˣ × ZMod q → Prop)
    [DecidablePred E] :
    affineProb E =
      (((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter E).card : ℝ) /
        (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ) := rfl

/-- Exact fiber count: for every `z : ZMod q`, the number of affine parameters `(lam, mu)` for
which `z ∈ affineImage R lam mu` equals `Fintype.card (ZMod q)ˣ * R.card`. -/
theorem card_affineHit {q : ℕ} [NeZero q] (R : Finset (ZMod q)) (z : ZMod q) :
    ((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter fun p ↦
        z ∈ affineImage R p.1 p.2).card =
      Fintype.card (ZMod q)ˣ * R.card := by
  have hprod :
      ((Finset.univ : Finset (ZMod q)ˣ) ×ˢ R).card = Fintype.card (ZMod q)ˣ * R.card := by
    rw [Finset.card_product, Finset.card_univ]
  rw [← hprod]
  refine (Finset.card_bij (fun x _ ↦ (x.1, z - (x.1 : ZMod q) * x.2)) ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_product] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_affineImage_iff]
    exact ⟨x.2, hx.2, by ring⟩
  · intro x _ y _ hxy
    have h1 : x.1 = y.1 := (Prod.ext_iff.mp hxy).1
    have h2 : z - (x.1 : ZMod q) * x.2 = z - (y.1 : ZMod q) * y.2 := (Prod.ext_iff.mp hxy).2
    rw [h1] at h2
    have hmul : (y.1 : ZMod q) * x.2 = (y.1 : ZMod q) * y.2 := by
      have hneg : -((y.1 : ZMod q) * x.2) = -((y.1 : ZMod q) * y.2) := by
        have hsub := congrArg (-z + ·) h2
        simpa [sub_eq_add_neg, add_assoc] using hsub
      exact neg_inj.mp hneg
    have hr : x.2 = y.2 := by
      have hinv := congrArg (((y.1⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) hmul
      simpa [← mul_assoc] using hinv
    exact Prod.ext h1 hr
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases mem_affineImage_iff.mp hp.2 with ⟨r, hr, hsum⟩
    refine ⟨(p.1, r), Finset.mem_product.mpr ⟨Finset.mem_univ _, hr⟩, ?_⟩
    ext
    · rfl
    · have hmu : p.2 = z - (p.1 : ZMod q) * r := eq_sub_of_add_eq' hsum
      exact hmu.symm

private lemma card_affineParam_eq {q : ℕ} [NeZero q] :
    Fintype.card ((ZMod q)ˣ × ZMod q) = Fintype.card (ZMod q)ˣ * q := by
  rw [Fintype.card_prod, ZMod.card]

private lemma card_affineParam_pos {q : ℕ} [NeZero q] :
    0 < Fintype.card ((ZMod q)ˣ × ZMod q) :=
  Fintype.card_pos_iff.mpr ⟨(1, 0)⟩

private lemma card_units_zmod_pos {q : ℕ} [NeZero q] :
    0 < Fintype.card (ZMod q)ˣ :=
  Fintype.card_pos_iff.mpr ⟨1⟩

/-- Uniform hitting probability: for any `z : ZMod q` and `q > 0`, the probability over
`(lam, mu) ∈ (ZMod q)ˣ × ZMod q` that `z ∈ affineImage R lam mu` equals `R.card / q`. -/
theorem affineProb_mem_affineImage {q : ℕ} [NeZero q] (R : Finset (ZMod q)) (z : ZMod q) :
    affineProb (fun p : (ZMod q)ˣ × ZMod q ↦ z ∈ affineImage R p.1 p.2) =
      (R.card : ℝ) / (q : ℝ) := by
  rw [affineProb_def, card_affineHit, card_affineParam_eq]
  have hu_pos : (0 : ℝ) < (Fintype.card (ZMod q)ˣ : ℝ) := by
    exact_mod_cast card_units_zmod_pos (q := q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  push_cast
  field_simp [hu_pos.ne', hq_pos.ne']

/-- Exact double-counting identity for the initial filtered set `B₀(λ, μ)`. -/
theorem sum_card_filteredSet {q Y : ℕ} [NeZero q] (R : Finset (ZMod q)) :
    ∑ p : (ZMod q)ˣ × ZMod q, (filteredSet q Y R p.1 p.2).card =
      Fintype.card (ZMod q)ˣ * R.card * (oddCoprimeFinset q Y).card := by
  calc
    ∑ p : (ZMod q)ˣ × ZMod q, (filteredSet q Y R p.1 p.2).card
        = ∑ p : (ZMod q)ˣ × ZMod q, ∑ n ∈ oddCoprimeFinset q Y,
            if (n : ZMod q)⁻¹ ∈ affineImage R p.1 p.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [filteredSet_def, Finset.card_filter]
    _ = ∑ n ∈ oddCoprimeFinset q Y, ∑ p : (ZMod q)ˣ × ZMod q,
            if (n : ZMod q)⁻¹ ∈ affineImage R p.1 p.2 then 1 else 0 := Finset.sum_comm
    _ = ∑ n ∈ oddCoprimeFinset q Y,
            ((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter fun p ↦
              (n : ZMod q)⁻¹ ∈ affineImage R p.1 p.2).card := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.card_filter]
    _ = ∑ _n ∈ oddCoprimeFinset q Y, (Fintype.card (ZMod q)ˣ * R.card) := by
          refine Finset.sum_congr rfl fun n _ ↦ card_affineHit R (n : ZMod q)⁻¹
    _ = Fintype.card (ZMod q)ˣ * R.card * (oddCoprimeFinset q Y).card := by
          rw [Finset.sum_const, smul_eq_mul]
          ring

/-- Expected cardinality of `B₀(λ, μ)` over `(ZMod q)ˣ × ZMod q`. -/
theorem expectation_card_filteredSet {q Y : ℕ} [NeZero q] (R : Finset (ZMod q)) :
    affineExpectation (fun p ↦ ((filteredSet q Y R p.1 p.2).card : ℝ)) =
      ((R.card : ℝ) / (q : ℝ)) * ((oddCoprimeFinset q Y).card : ℝ) := by
  rw [affineExpectation_def]
  have hsum : ∑ p : (ZMod q)ˣ × ZMod q, ((filteredSet q Y R p.1 p.2).card : ℝ) =
      (Fintype.card (ZMod q)ˣ : ℝ) * (R.card : ℝ) * ((oddCoprimeFinset q Y).card : ℝ) := by
    exact_mod_cast sum_card_filteredSet (q := q) (Y := Y) R
  rw [hsum, card_affineParam_eq]
  have hu_pos : (0 : ℝ) < (Fintype.card (ZMod q)ˣ : ℝ) := by
    exact_mod_cast card_units_zmod_pos (q := q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  push_cast
  field_simp [hu_pos.ne', hq_pos.ne']

end UniformAffineCounting

section DeletionBoundAndPigeonhole

/-- Every element deleted from `B₀(λ, μ)` is the largest entry `(h + d) * h * m` of a collapsed
triple `(h, d, m) ∈ collapsedTriples q Y` whose three entries all lie in `B₀(λ, μ)`. -/
theorem mem_sdiff_prunedSet_exists_collapsedTriple {q Y : ℕ} (hq : q.Prime)
    {R : Finset (ZMod q)} (hR : ThreeAPFree (R : Set (ZMod q)))
    {lam : (ZMod q)ˣ} {mu : ZMod q} {c : ℕ}
    (hc : c ∈ filteredSet q Y R lam mu \ prunedSet q Y R lam mu) :
    ∃ t ∈ collapsedTriples q Y,
      (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R lam mu ∧
      (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R lam mu ∧
      (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R lam mu ∧
      (t.1 + t.2.1) * t.1 * t.2.2 = c := by
  rw [Finset.mem_sdiff, mem_prunedSet_iff] at hc
  rcases hc with ⟨hc0, hc_del⟩
  push Not at hc_del
  rcases hc_del hc0 with ⟨b, hb0, a, ha0, hba, hac, htrip⟩
  have hbV : b ∈ oddCoprimeFinset q Y := filteredSet_subset_oddCoprime q Y R lam mu hb0
  have haV : a ∈ oddCoprimeFinset q Y := filteredSet_subset_oddCoprime q Y R lam mu ha0
  have hcV : c ∈ oddCoprimeFinset q Y := filteredSet_subset_oddCoprime q Y R lam mu hc0
  rw [mem_oddCoprimeFinset_iff] at hbV haV hcV
  rcases hbV with ⟨hb1, -, hb_odd, hqb⟩
  rcases haV with ⟨ha1, -, -, hqa⟩
  rcases hcV with ⟨-, hcY, hc_odd, hqc⟩
  have hb_cop : Nat.Coprime b q := (hq.coprime_iff_not_dvd.mpr hqb).symm
  have ha_cop : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr hqa).symm
  have hc_cop : Nat.Coprime c q := (hq.coprime_iff_not_dvd.mpr hqc).symm
  have hb_inv : (b : ZMod q) * (b : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one b hb_cop
  have ha_inv : (a : ZMod q) * (a : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one a ha_cop
  have hc_inv : (c : ZMod q) * (c : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one c hc_cop
  rcases (isHarmonicTriple_iff_int_eq a b c).1 htrip with ⟨-, -, -, -, -, -, hint⟩
  have hcast : (2 : ZMod q) * (b : ZMod q) * (c : ZMod q) =
      (a : ZMod q) * ((b : ZMod q) + (c : ZMod q)) := by
    simpa [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod q) hint
  have hAP : (b : ZMod q)⁻¹ + (c : ZMod q)⁻¹ = (a : ZMod q)⁻¹ + (a : ZMod q)⁻¹ := by
    have hmul := congrArg (· * ((a : ZMod q)⁻¹ * (b : ZMod q)⁻¹ * (c : ZMod q)⁻¹)) hcast
    calc
      (b : ZMod q)⁻¹ + (c : ZMod q)⁻¹
          = 1 * (1 * (b : ZMod q)⁻¹ + 1 * (c : ZMod q)⁻¹) := by ring
      _ = ((a : ZMod q) * (a : ZMod q)⁻¹) *
            (((c : ZMod q) * (c : ZMod q)⁻¹) * (b : ZMod q)⁻¹ +
              ((b : ZMod q) * (b : ZMod q)⁻¹) * (c : ZMod q)⁻¹) := by
            rw [ha_inv, hb_inv, hc_inv]
      _ = (a : ZMod q) * ((b : ZMod q) + (c : ZMod q)) *
            ((a : ZMod q)⁻¹ * (b : ZMod q)⁻¹ * (c : ZMod q)⁻¹) := by ring
      _ = (2 : ZMod q) * (b : ZMod q) * (c : ZMod q) *
            ((a : ZMod q)⁻¹ * (b : ZMod q)⁻¹ * (c : ZMod q)⁻¹) := hmul.symm
      _ = 2 * ((b : ZMod q) * (b : ZMod q)⁻¹) * ((c : ZMod q) * (c : ZMod q)⁻¹) *
            (a : ZMod q)⁻¹ := by ring
      _ = (a : ZMod q)⁻¹ + (a : ZMod q)⁻¹ := by
            rw [hb_inv, hc_inv]
            ring
  have hR_aff := threeAPFree_affineImage hR lam mu
  have hbinv_mem : (b : ZMod q)⁻¹ ∈ affineImage R lam mu := (mem_filteredSet_iff.mp hb0).2
  have hainv_mem : (a : ZMod q)⁻¹ ∈ affineImage R lam mu := (mem_filteredSet_iff.mp ha0).2
  have hcinv_mem : (c : ZMod q)⁻¹ ∈ affineImage R lam mu := (mem_filteredSet_iff.mp hc0).2
  have hinv_eq : (b : ZMod q)⁻¹ = (a : ZMod q)⁻¹ :=
    hR_aff hbinv_mem hainv_mem hcinv_mem hAP
  have hab_zmod : (a : ZMod q) = (b : ZMod q) := by
    calc
      (a : ZMod q) = (a : ZMod q) * ((b : ZMod q) * (b : ZMod q)⁻¹) := by rw [hb_inv, mul_one]
      _ = (a : ZMod q) * ((b : ZMod q) * (a : ZMod q)⁻¹) := by rw [hinv_eq]
      _ = ((a : ZMod q) * (a : ZMod q)⁻¹) * (b : ZMod q) := by ring
      _ = (b : ZMod q) := by rw [ha_inv, one_mul]
  have hab_mod : a ≡ b [MOD q] := (ZMod.natCast_eq_natCast_iff a b q).mp hab_zmod
  have hqabc : ¬ q ∣ a * b * c := by
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hab | hqc'
    · rcases hq.dvd_mul.mp hab with hqa' | hqb'
      · exact hqa hqa'
      · exact hqb hqb'
    · exact hqc hqc'
  rcases (isHarmonicTriple_iff a b c).1 htrip with ⟨-, -, -, -, -, -, hrat⟩
  rcases odd_harmonicTriple_parametrization_and_dvd hb1 hba hac hb_odd hc_odd hrat with
    ⟨m, h, d, hm1, hd1, hdh, hb_eq, ha_eq, hc_eq, hparam⟩
  have hqd : q ∣ d := hparam q hq hqabc hab_mod
  have hle_Y : h * (h + d) * m ≤ Y := by
    calc
      h * (h + d) * m = (h + d) * h * m := by ring
      _ = c := hc_eq.symm
      _ ≤ Y := hcY
  refine ⟨(h, d, m), mem_collapsedTriples_iff.mpr ⟨hd1, hdh, hqd, hm1, hle_Y⟩, ?_, ?_, ?_, ?_⟩
  · simpa [← hb_eq] using hb0
  · simpa [← ha_eq] using ha0
  · simpa [← hc_eq] using hc0
  · exact hc_eq.symm

/-- Deletion upper bound for a fixed affine parameter `(lam, mu)`: the number of elements deleted
from `B₀(λ, μ)` is bounded by the number of surviving triples in `collapsedTriples q Y`. -/
theorem card_sdiff_prunedSet_le_collapsed {q Y : ℕ} (hq : q.Prime)
    {R : Finset (ZMod q)} (hR : ThreeAPFree (R : Set (ZMod q)))
    (lam : (ZMod q)ˣ) (mu : ZMod q) :
    (filteredSet q Y R lam mu \ prunedSet q Y R lam mu).card ≤
      ((collapsedTriples q Y).filter fun t ↦
        (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R lam mu ∧
        (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R lam mu ∧
        (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R lam mu).card := by
  let S := (collapsedTriples q Y).filter fun t ↦
    (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R lam mu ∧
    (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R lam mu ∧
    (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R lam mu
  have hsub :
      filteredSet q Y R lam mu \ prunedSet q Y R lam mu ⊆
        S.image fun t ↦ (t.1 + t.2.1) * t.1 * t.2.2 := by
    intro c hc
    rcases mem_sdiff_prunedSet_exists_collapsedTriple hq hR hc with
      ⟨t, ht, hbt, hat, hct, rfl⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hbt, hat, hct⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- If any of the three parametrized integers associated with `t` fails to be odd and coprime to
`q` in `[1, Y]`, then `t` survives the filter with probability zero. -/
theorem affineProb_collapsedTriple_eq_zero_of_not_mem {q Y : ℕ} [NeZero q]
    (R : Finset (ZMod q)) (t : ℕ × ℕ × ℕ)
    (hnot :
      ¬ ((t.1 - t.2.1) * t.1 * t.2.2 ∈ oddCoprimeFinset q Y ∧
         (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ oddCoprimeFinset q Y ∧
         (t.1 + t.2.1) * t.1 * t.2.2 ∈ oddCoprimeFinset q Y)) :
    affineProb (fun p : (ZMod q)ˣ × ZMod q ↦
      (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
      (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
      (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2) = 0 := by
  rw [affineProb_def]
  have hempty :
      ((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter fun p ↦
        (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
        (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
        (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_filteredSet_iff,
      Finset.notMem_empty, iff_false]
    rintro ⟨⟨hb, -⟩, ⟨ha, -⟩, ⟨hc, -⟩⟩
    exact hnot ⟨hb, ha, hc⟩
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- For every parametrized triple `t`, the probability that all three of its entries survive
`filteredSet q Y R lam mu` is at most `(R.card : ℝ) / q`. -/
theorem affineProb_collapsedTriple_le {q Y : ℕ} [NeZero q]
    (R : Finset (ZMod q)) (t : ℕ × ℕ × ℕ) :
    affineProb (fun p : (ZMod q)ˣ × ZMod q ↦
      (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
      (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
      (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2) ≤
      (R.card : ℝ) / (q : ℝ) := by
  rw [← affineProb_mem_affineImage R (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q)⁻¹]
  rw [affineProb_def, affineProb_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (mem_filteredSet_iff.mp hp.2.2.2).2⟩

/-- When `t ∈ collapsedTriples q Y` and all three parametrized entries lie in
`oddCoprimeFinset q Y`, divisibility `q ∣ t.2.1` forces all three entries to share the same
nonzero residue (and inverse residue) modulo `q`, so the probability that all three survive
`filteredSet q Y R lam mu` is exactly `(R.card : ℝ) / q`. -/
theorem affineProb_collapsedTriple_eq_of_mem {q Y : ℕ} [NeZero q]
    (R : Finset (ZMod q)) {t : ℕ × ℕ × ℕ} (ht : t ∈ collapsedTriples q Y)
    (hmem :
      (t.1 - t.2.1) * t.1 * t.2.2 ∈ oddCoprimeFinset q Y ∧
      (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ oddCoprimeFinset q Y ∧
      (t.1 + t.2.1) * t.1 * t.2.2 ∈ oddCoprimeFinset q Y) :
    affineProb (fun p : (ZMod q)ˣ × ZMod q ↦
      (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
      (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
      (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2) =
      (R.card : ℝ) / (q : ℝ) := by
  rcases mem_collapsedTriples_iff.mp ht with ⟨-, hdh, hqd, -, -⟩
  have hd0 : (t.2.1 : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff t.2.1 q).mpr hqd
  have hsub : ((t.1 - t.2.1 : ℕ) : ZMod q) = (t.1 : ZMod q) := by
    rw [Nat.cast_sub hdh.le, hd0, sub_zero]
  have hadd : ((t.1 + t.2.1 : ℕ) : ZMod q) = (t.1 : ZMod q) := by
    rw [Nat.cast_add, hd0, add_zero]
  have hb_eq : (((t.1 - t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q) =
      (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q) := by
    simp only [Nat.cast_mul, hsub, hadd]
  have ha_eq : (((t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 : ℕ) : ZMod q) =
      (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q) := by
    simp only [Nat.cast_mul, hsub, hadd]
  rw [← affineProb_mem_affineImage R (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q)⁻¹]
  rw [affineProb_def, affineProb_def]
  have hfilt :
      ((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter fun p ↦
        (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
        (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
        (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2) =
      (Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter fun p ↦
        (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q)⁻¹ ∈ affineImage R p.1 p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_filteredSet_iff, hb_eq, ha_eq]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨⟨hmem.1, h⟩, ⟨hmem.2.1, h⟩, ⟨hmem.2.2, h⟩⟩⟩
  rw [hfilt]

/-- Total number of deletions summed over all `(lam, mu) ∈ (ZMod q)ˣ × ZMod q`. -/
theorem sum_card_sdiff_le {q Y : ℕ} [NeZero q] (hq : q.Prime)
    {R : Finset (ZMod q)} (hR : ThreeAPFree (R : Set (ZMod q))) :
    ∑ p : (ZMod q)ˣ × ZMod q,
        (filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card ≤
      Fintype.card (ZMod q)ˣ * R.card * collapsedTripleCount q Y := by
  calc
    ∑ p : (ZMod q)ˣ × ZMod q,
        (filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card
        ≤ ∑ p : (ZMod q)ˣ × ZMod q,
            ((collapsedTriples q Y).filter fun t ↦
              (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
              (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
              (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2).card :=
          Finset.sum_le_sum fun p _ ↦ card_sdiff_prunedSet_le_collapsed hq hR p.1 p.2
    _ = ∑ p : (ZMod q)ˣ × ZMod q, ∑ t ∈ collapsedTriples q Y,
            if (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
               (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
               (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2
            then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ t ∈ collapsedTriples q Y, ∑ p : (ZMod q)ˣ × ZMod q,
            if (t.1 - t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
               (t.1 - t.2.1) * (t.1 + t.2.1) * t.2.2 ∈ filteredSet q Y R p.1 p.2 ∧
               (t.1 + t.2.1) * t.1 * t.2.2 ∈ filteredSet q Y R p.1 p.2
            then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ t ∈ collapsedTriples q Y, ∑ p : (ZMod q)ˣ × ZMod q,
            if (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q)⁻¹ ∈ affineImage R p.1 p.2
            then 1 else 0 := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (mem_filteredSet_iff.mp h1.2.2).2 h2
          · exact Nat.zero_le 1
          · exact le_rfl
    _ = ∑ t ∈ collapsedTriples q Y,
            ((Finset.univ : Finset ((ZMod q)ˣ × ZMod q)).filter fun p ↦
              (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q)⁻¹ ∈
                affineImage R p.1 p.2).card := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.card_filter]
    _ = ∑ _t ∈ collapsedTriples q Y, (Fintype.card (ZMod q)ˣ * R.card) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          exact card_affineHit R (((t.1 + t.2.1) * t.1 * t.2.2 : ℕ) : ZMod q)⁻¹
    _ = Fintype.card (ZMod q)ˣ * R.card * collapsedTripleCount q Y := by
          rw [Finset.sum_const, smul_eq_mul, collapsedTripleCount_def]
          ring

/-- Expected number of deleted elements over `(ZMod q)ˣ × ZMod q` is at most
`(R.card / q) * U_q(Y)`. -/
theorem expectation_card_sdiff_prunedSet_le {q Y : ℕ} [NeZero q] (hq : q.Prime)
    {R : Finset (ZMod q)} (hR : ThreeAPFree (R : Set (ZMod q))) :
    affineExpectation
        (fun p ↦ ((filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card : ℝ)) ≤
      ((R.card : ℝ) / (q : ℝ)) * (collapsedTripleCount q Y : ℝ) := by
  rw [affineExpectation_def]
  have hsum :
      ∑ p : (ZMod q)ˣ × ZMod q,
          ((filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card : ℝ) ≤
        (Fintype.card (ZMod q)ˣ : ℝ) * (R.card : ℝ) * (collapsedTripleCount q Y : ℝ) := by
    exact_mod_cast sum_card_sdiff_le (Y := Y) hq hR
  have hden_pos : (0 : ℝ) < (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ) := by
    exact_mod_cast card_affineParam_pos (q := q)
  have hu_pos : (0 : ℝ) < (Fintype.card (ZMod q)ˣ : ℝ) := by
    exact_mod_cast card_units_zmod_pos (q := q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  calc
    (∑ p : (ZMod q)ˣ × ZMod q,
        ((filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card : ℝ)) /
        (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ)
      ≤ ((Fintype.card (ZMod q)ˣ : ℝ) * (R.card : ℝ) * (collapsedTripleCount q Y : ℝ)) /
          (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ) :=
        div_le_div_of_nonneg_right hsum hden_pos.le
    _ = ((R.card : ℝ) / (q : ℝ)) * (collapsedTripleCount q Y : ℝ) := by
        rw [card_affineParam_eq]
        push_cast
        field_simp [hu_pos.ne', hq_pos.ne']

/-- Expected cardinality lower bound for the pruned set `B(λ, μ)`. -/
theorem expectation_prunedSet_ge {q Y : ℕ} [NeZero q] (hq : q.Prime)
    {R : Finset (ZMod q)} (hR : ThreeAPFree (R : Set (ZMod q))) :
    ((R.card : ℝ) / (q : ℝ)) *
        (((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ)) ≤
      affineExpectation (fun p ↦ ((prunedSet q Y R p.1 p.2).card : ℝ)) := by
  have hcard_eq : ∀ p : (ZMod q)ˣ × ZMod q,
      ((prunedSet q Y R p.1 p.2).card : ℝ) =
        ((filteredSet q Y R p.1 p.2).card : ℝ) -
          ((filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card : ℝ) := by
    intro p
    have hdisj :
        Disjoint (filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2)
          (prunedSet q Y R p.1 p.2) := Finset.sdiff_disjoint
    have hunion :
        (filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2) ∪ prunedSet q Y R p.1 p.2 =
          filteredSet q Y R p.1 p.2 := by
      rw [Finset.sdiff_union_self_eq_union,
        Finset.union_eq_left.mpr (prunedSet_subset_filteredSet q Y R p.1 p.2)]
    have hnat :
        (filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card +
            (prunedSet q Y R p.1 p.2).card =
          (filteredSet q Y R p.1 p.2).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hreal :
        ((filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card : ℝ) +
            ((prunedSet q Y R p.1 p.2).card : ℝ) =
          ((filteredSet q Y R p.1 p.2).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hexp_eq :
      affineExpectation (fun p ↦ ((prunedSet q Y R p.1 p.2).card : ℝ)) =
        affineExpectation (fun p ↦ ((filteredSet q Y R p.1 p.2).card : ℝ)) -
          affineExpectation
            (fun p ↦ ((filteredSet q Y R p.1 p.2 \ prunedSet q Y R p.1 p.2).card : ℝ)) := by
    simp only [affineExpectation_def, hcard_eq, Finset.sum_sub_distrib, sub_div]
  have h1 := expectation_card_filteredSet (Y := Y) R
  have h2 := expectation_card_sdiff_prunedSet_le (Y := Y) hq hR
  linarith

/-- Pigeonhole step: there exists an affine parameter `(lam, mu) ∈ (ZMod q)ˣ × ZMod q` whose
pruned set `prunedSet q Y R lam mu` has cardinality at least the expectation lower bound. -/
theorem exists_prunedSet_card_ge {q Y : ℕ} (hq : q.Prime)
    {R : Finset (ZMod q)} (hR : ThreeAPFree (R : Set (ZMod q))) :
    ∃ lam : (ZMod q)ˣ, ∃ mu : ZMod q,
      ((R.card : ℝ) / (q : ℝ)) *
          (((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ)) ≤
        ((prunedSet q Y R lam mu).card : ℝ) := by
  have hnz : NeZero q := ⟨hq.ne_zero⟩
  let target : ℝ :=
    ((R.card : ℝ) / (q : ℝ)) *
      (((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ))
  have hexp := expectation_prunedSet_ge (Y := Y) hq hR
  by_contra hlt
  push Not at hlt
  have hsum_lt :
      ∑ p : (ZMod q)ˣ × ZMod q, ((prunedSet q Y R p.1 p.2).card : ℝ) <
        ∑ _p : (ZMod q)ˣ × ZMod q, target :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hlt p.1 p.2
  have hconst :
      ∑ _p : (ZMod q)ˣ × ZMod q, target =
        (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ) * target := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst] at hsum_lt
  have hden_pos : (0 : ℝ) < (Fintype.card ((ZMod q)ˣ × ZMod q) : ℝ) := by
    exact_mod_cast card_affineParam_pos (q := q)
  have hexp_lt : affineExpectation (fun p ↦ ((prunedSet q Y R p.1 p.2).card : ℝ)) < target := by
    rw [affineExpectation_def, div_lt_iff₀ hden_pos]
    simpa [mul_comm] using hsum_lt
  exact absurd hexp (not_le.mpr hexp_lt)

private lemma collapsedTripleCount_seventeen_hundred : collapsedTripleCount 17 100 = 0 := by
  rw [collapsedTripleCount_eq_sum (by decide : 0 < 17)]
  refine Finset.sum_eq_zero fun h hh ↦ ?_
  have hle : h ≤ 10 := (Finset.mem_Icc.mp hh).2.trans
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide : 100 < 11 * 11)))
  have hdiv : (h - 1) / 17 = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

/-- Concrete non-degenerate witness of the affine filter and pruning construction at `q = 17` and
`Y = 100`: using the `4`-element `ThreeAPFree` set `R₁₇ ⊆ ZMod 17` produces a harmonic-triple-free
subset `B ⊆ Finset.Icc 1 100` of cardinality at least `11`. -/
theorem prunedSet_witness_seventeen :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 100 ∧ HarmonicTripleFree (B : Set ℕ) ∧ 11 ≤ B.card := by
  let R₁₇ : Finset (ZMod 17) := ({1, 2, 4, 5} : Finset ℕ).image (Nat.cast : ℕ → ZMod 17)
  have hR_free : ThreeAPFree (R₁₇ : Set (ZMod 17)) := threeAPFree_zmod_seventeen_witness.1
  have hR_card : R₁₇.card = 4 := threeAPFree_zmod_seventeen_witness.2
  have hq17 : Nat.Prime 17 := by decide
  obtain ⟨lam, mu, hcard⟩ := exists_prunedSet_card_ge (Y := 100) hq17 hR_free
  refine ⟨prunedSet 17 100 R₁₇ lam mu, prunedSet_subset_Icc 17 100 R₁₇ lam mu,
    harmonicTripleFree_prunedSet 17 100 R₁₇ lam mu, ?_⟩
  have hV : (1 / 2 - 1 / (17 : ℝ)) * (100 : ℝ) ≤ ((oddCoprimeFinset 17 100).card : ℝ) :=
    card_oddCoprimeFinset_ge (q := 17) (Y := 100) (by decide)
  rw [hR_card, collapsedTripleCount_seventeen_hundred, Nat.cast_zero, sub_zero] at hcard
  have hnum : (10 : ℝ) < ((prunedSet 17 100 R₁₇ lam mu).card : ℝ) := by
    have hmul : (4 / 17 : ℝ) * ((1 / 2 - 1 / (17 : ℝ)) * (100 : ℝ)) ≤
        ((4 : ℕ) : ℝ) / ((17 : ℕ) : ℝ) * ((oddCoprimeFinset 17 100).card : ℝ) :=
      mul_le_mul_of_nonneg_left hV (by norm_num)
    have h10 : (10 : ℝ) < (4 / 17 : ℝ) * ((1 / 2 - 1 / (17 : ℝ)) * (100 : ℝ)) := by norm_num
    exact h10.trans_le (hmul.trans hcard)
  have hnat : 10 < (prunedSet 17 100 R₁₇ lam mu).card := by exact_mod_cast hnum
  omega

end DeletionBoundAndPigeonhole

section CardinalityCore

private lemma sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y)]
  refine Real.sqrt_le_sqrt ?_
  have hxy : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy]

/-- General finite-field-to-harmonic transfer: given any constant `C ≥ 0` and any family of dense
`ThreeAPFree` subsets of `ZMod q` with density `≥ exp (-(C + ε) * √(log q))`, every sufficiently
large `Y` admits a `HarmonicTripleFree` subset `B ⊆ Finset.Icc 1 Y` of cardinality at least
`(1 / 12) * Y * exp (-(C + ε) * √(log (log Y)))`. -/
theorem exists_harmonicTripleFree_Icc_of_finiteField_bound {C : ℝ} (hC : 0 ≤ C)
    (h_ff : ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q →
      ∃ R : Finset (ZMod q), ThreeAPFree (R : Set (ZMod q)) ∧
        Real.exp (-(C + ε) * Real.sqrt (Real.log (q : ℝ))) ≤ (R.card : ℝ) / (q : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
        (1 / 12 : ℝ) * (Y : ℝ) *
            Real.exp (-(C + ε) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
          (B.card : ℝ) := by
  intro ε hε
  obtain ⟨q₀, hq₀⟩ := h_ff (ε / 2) (half_pos hε)
  let D : ℝ := (C + ε / 2) * Real.sqrt (Real.log 48)
  let thr : ℝ :=
    max (Real.exp (3 / 24))
      (max (Real.exp ((q₀ : ℝ) / 24))
        (max (Real.exp (Real.exp 1)) (Real.exp (Real.exp ((2 * D / ε) ^ 2)))))
  refine ⟨Nat.ceil thr, fun Y hY ↦ ?_⟩
  have hY_thr : thr ≤ (Y : ℝ) := (Nat.le_ceil thr).trans (by exact_mod_cast hY)
  have hY_3_24 : Real.exp (3 / 24) ≤ (Y : ℝ) :=
    (le_max_left _ _).trans hY_thr
  have hY_q0 : Real.exp ((q₀ : ℝ) / 24) ≤ (Y : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hY_thr
  have hY_ee : Real.exp (Real.exp 1) ≤ (Y : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hY_thr
  have hY_D : Real.exp (Real.exp ((2 * D / ε) ^ 2)) ≤ (Y : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hY_thr
  have hY_pos_real : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hY_ee
  have hY1 : 1 ≤ Y := by
    have h1_lt : (1 : ℝ) < (Y : ℝ) := by
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have he2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr he1
      exact (he1.trans he2).trans_le hY_ee
    exact Nat.ceil_le.mp (by exact_mod_cast h1_lt.le)
  have hlogY_ge_e : Real.exp 1 ≤ Real.log (Y : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hY_ee
    rwa [Real.log_exp] at h
  have hlogY_pos : 0 < Real.log (Y : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlogY_ge_e
  have hloglogY_ge1 : 1 ≤ Real.log (Real.log (Y : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hlogY_ge_e
    rwa [Real.log_exp] at h
  have hloglogY_nonneg : 0 ≤ Real.log (Real.log (Y : ℝ)) := by linarith
  have h24_log : 3 ≤ 24 * Real.log (Y : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hY_3_24
    rw [Real.log_exp] at h
    linarith
  obtain ⟨q, hq_prime, _, hq3, hq_lb, hq_ub⟩ := exists_prime_between_mul_log h24_log
  have hq0_le_24 : (q₀ : ℝ) ≤ 24 * Real.log (Y : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hY_q0
    rw [Real.log_exp] at h
    linarith
  have hq0_le_q : q₀ ≤ q := by exact_mod_cast hq0_le_24.trans hq_lb
  obtain ⟨R, hR_free, hR_dens⟩ := hq₀ q hq_prime hq0_le_q
  obtain ⟨lam, mu, hB_card⟩ := exists_prunedSet_card_ge (Y := Y) hq_prime hR_free
  refine ⟨prunedSet q Y R lam mu, prunedSet_subset_Icc q Y R lam mu,
    harmonicTripleFree_prunedSet q Y R lam mu, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
  have hq_le_48 : (q : ℝ) ≤ 48 * Real.log (Y : ℝ) := by linarith
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log 48 + Real.log (Real.log (Y : ℝ)) := by
    have h := Real.log_le_log hq_pos hq_le_48
    rwa [Real.log_mul (by norm_num) hlogY_pos.ne'] at h
  have hsqrt_q_le :
      Real.sqrt (Real.log (q : ℝ)) ≤
        Real.sqrt (Real.log (Real.log (Y : ℝ))) + Real.sqrt (Real.log 48) := by
    calc
      Real.sqrt (Real.log (q : ℝ))
          ≤ Real.sqrt (Real.log (Real.log (Y : ℝ)) + Real.log 48) :=
            Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (Real.log (Real.log (Y : ℝ))) + Real.sqrt (Real.log 48) :=
            sqrt_add_le hloglogY_nonneg (Real.log_nonneg (by norm_num))
  have hsq_le_loglog : (2 * D / ε) ^ 2 ≤ Real.log (Real.log (Y : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hY_D
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    positivity
  have hD_le : D ≤ (ε / 2) * Real.sqrt (Real.log (Real.log (Y : ℝ))) := by
    have hsqrt_ge : 2 * D / ε ≤ Real.sqrt (Real.log (Real.log (Y : ℝ))) :=
      Real.le_sqrt_of_sq_le hsq_le_loglog
    have hmul_eq : (ε / 2) * (2 * D / ε) = D := by field_simp [hε.ne']
    calc
      D = (ε / 2) * (2 * D / ε) := hmul_eq.symm
      _ ≤ (ε / 2) * Real.sqrt (Real.log (Real.log (Y : ℝ))) := by gcongr
  have hexp_cmp :
      Real.exp (-(C + ε) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
        Real.exp (-(C + ε / 2) * Real.sqrt (Real.log (q : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hC_half : 0 ≤ C + ε / 2 := by positivity
    have hprod :
        (C + ε / 2) * Real.sqrt (Real.log (q : ℝ)) ≤
          (C + ε / 2) * Real.sqrt (Real.log (Real.log (Y : ℝ))) + D := by
      calc
        (C + ε / 2) * Real.sqrt (Real.log (q : ℝ))
            ≤ (C + ε / 2) *
                (Real.sqrt (Real.log (Real.log (Y : ℝ))) + Real.sqrt (Real.log 48)) :=
              mul_le_mul_of_nonneg_left hsqrt_q_le hC_half
        _ = (C + ε / 2) * Real.sqrt (Real.log (Real.log (Y : ℝ))) + D := by
              dsimp [D]
              ring
    linarith
  have hnet := card_oddCoprimeFinset_sub_collapsedTripleCount_ge (K := 24) (by norm_num)
    hq3 hY1 hq_lb
  have htwelfth :
      (1 / 12 : ℝ) * (Y : ℝ) ≤
        ((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ) := by
    have hconst : (1 / 12 : ℝ) = 1 / 6 - 2 / 24 := by norm_num
    rwa [hconst]
  have hdens_nonneg : 0 ≤ (R.card : ℝ) / (q : ℝ) := by positivity
  calc
    (1 / 12 : ℝ) * (Y : ℝ) * Real.exp (-(C + ε) * Real.sqrt (Real.log (Real.log (Y : ℝ))))
        ≤ ((1 / 12 : ℝ) * (Y : ℝ)) * ((R.card : ℝ) / (q : ℝ)) := by
          gcongr
          exact hexp_cmp.trans hR_dens
    _ = ((R.card : ℝ) / (q : ℝ)) * ((1 / 12 : ℝ) * (Y : ℝ)) := by ring
    _ ≤ ((R.card : ℝ) / (q : ℝ)) *
          (((oddCoprimeFinset q Y).card : ℝ) - (collapsedTripleCount q Y : ℝ)) :=
          mul_le_mul_of_nonneg_left htwelfth hdens_nonneg
    _ ≤ ((prunedSet q Y R lam mu).card : ℝ) := hB_card

/-- Conversion from `ε`-quantified cardinality bounds to an explicit `o(1)` error function
`o : ℕ → ℝ` tending to `0` valid for all `Y ≥ 3`. -/
theorem exists_harmonicTripleFree_Icc_of_finiteField_o_bound {C : ℝ} (hC : 0 ≤ C)
    (h_eps : ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
        (1 / 12 : ℝ) * (Y : ℝ) *
            Real.exp (-(C + ε) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
          (B.card : ℝ)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ Y : ℕ, 3 ≤ Y →
        ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
          (1 / 12 : ℝ) * (Y : ℝ) *
              Real.exp (-(C + o Y) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
            (B.card : ℝ) := by
  classical
  let rawY0 : ℕ → ℕ := fun k ↦
    Classical.choose (h_eps (1 / ((k + 1 : ℕ) : ℝ)) (by positivity))
  have rawY0_spec : ∀ k Y : ℕ, rawY0 k ≤ Y →
      ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
        (1 / 12 : ℝ) * (Y : ℝ) *
            Real.exp
              (-(C + 1 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
          (B.card : ℝ) := fun k ↦
    Classical.choose_spec (h_eps (1 / ((k + 1 : ℕ) : ℝ)) (by positivity))
  have hts : ∃ thresholdSeq : ℕ → ℕ,
      thresholdSeq 0 = Nat.max 3 (rawY0 0) ∧
      (∀ k : ℕ, thresholdSeq (k + 1) = Nat.max (thresholdSeq k + 1) (rawY0 (k + 1))) ∧
      StrictMono thresholdSeq := by
    refine ⟨Nat.rec (Nat.max 3 (rawY0 0)) (fun k prev ↦ Nat.max (prev + 1) (rawY0 (k + 1))),
      rfl, fun _ ↦ rfl, ?_⟩
    exact strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  obtain ⟨thresholdSeq, thresholdSeq_zero, thresholdSeq_succ, thresholdSeq_strictMono⟩ := hts
  have exists_lt_thresholdSeq : ∀ Y : ℕ, ∃ k : ℕ, Y < thresholdSeq k := fun Y ↦
    ⟨Y + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self Y) (thresholdSeq_strictMono.id_le (Y + 1))⟩
  have thresholdSeq_bound : ∀ k Y : ℕ, thresholdSeq k ≤ Y →
      ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
        (1 / 12 : ℝ) * (Y : ℝ) *
            Real.exp
              (-(C + 1 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
          (B.card : ℝ) := by
    intro k Y hY
    cases k with
    | zero =>
      rw [thresholdSeq_zero] at hY
      exact rawY0_spec 0 Y (le_trans (le_max_right _ _) hY)
    | succ k =>
      rw [thresholdSeq_succ] at hY
      exact rawY0_spec (k + 1) Y (le_trans (le_max_right _ _) hY)
  let idx : ℕ → ℕ := fun Y ↦ Nat.find (exists_lt_thresholdSeq Y)
  let o : ℕ → ℝ := fun Y ↦
    if Y < thresholdSeq 0 then Real.log (Y : ℝ) / Real.sqrt (Real.log (Real.log (Y : ℝ)))
    else 1 / (((idx Y - 1) + 1 : ℕ) : ℝ)
  refine ⟨o, ?_, fun Y hY3 ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨thresholdSeq (K + 1), fun Y hY_ge ↦ ?_⟩
    have hnot_lt : ¬ Y < thresholdSeq 0 :=
      not_lt.mpr (le_trans (thresholdSeq_strictMono.monotone (Nat.zero_le _)) hY_ge)
    have hidx_gt : K + 1 < idx Y := by
      by_contra hle
      push Not at hle
      have hspec : Y < thresholdSeq (idx Y) := Nat.find_spec (exists_lt_thresholdSeq Y)
      have hmono := thresholdSeq_strictMono.monotone hle
      omega
    have hK_le : K + 1 ≤ idx Y - 1 + 1 := by omega
    have hdiv_lt : 1 / (((idx Y - 1) + 1 : ℕ) : ℝ) < ε := by
      refine lt_of_le_of_lt ?_ hK
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK_le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · simpa [o, hnot_lt] using hdiv_lt
    · simp only [o, hnot_lt, ↓reduceIte]
      positivity
  · by_cases hlt : Y < thresholdSeq 0
    · refine ⟨({1} : Finset ℕ), ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · simp
      · have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
        have he_lt_3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he_lt_Y : Real.exp 1 < (Y : ℝ) :=
          lt_of_lt_of_le he_lt_3 (by exact_mod_cast hY3)
        have h1_lt_logY : 1 < Real.log (Y : ℝ) := (Real.lt_log_iff_exp_lt hY_pos).mpr he_lt_Y
        have hloglog_pos : 0 < Real.log (Real.log (Y : ℝ)) := Real.log_pos h1_lt_logY
        have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log (Y : ℝ))) :=
          Real.sqrt_pos.mpr hloglog_pos
        have ho_mul : o Y * Real.sqrt (Real.log (Real.log (Y : ℝ))) = Real.log (Y : ℝ) := by
          simp only [o, hlt, ↓reduceIte]
          exact div_mul_cancel₀ _ hsqrt_pos.ne'
        have hC_nonneg : 0 ≤ C * Real.sqrt (Real.log (Real.log (Y : ℝ))) :=
          mul_nonneg hC hsqrt_pos.le
        have hexp_le :
            Real.exp (-(C + o Y) * Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
              Real.exp (-Real.log (Y : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith
        calc
          (1 / 12 : ℝ) * (Y : ℝ) *
              Real.exp (-(C + o Y) * Real.sqrt (Real.log (Real.log (Y : ℝ))))
              ≤ (1 / 12 : ℝ) * (Y : ℝ) * Real.exp (-Real.log (Y : ℝ)) := by
                gcongr
          _ = (1 / 12 : ℝ) * ((Y : ℝ) * (1 / (Y : ℝ))) := by
                rw [Real.exp_neg, Real.exp_log hY_pos, one_div]
                ring
          _ = 1 / 12 := by
                rw [mul_one_div_cancel hY_pos.ne', mul_one]
          _ ≤ (({1} : Finset ℕ).card : ℝ) := by norm_num
    · have hidx_pos : 0 < idx Y := by
        by_contra h0
        have h0eq : idx Y = 0 := by omega
        have hspec : Y < thresholdSeq (idx Y) := Nat.find_spec (exists_lt_thresholdSeq Y)
        rw [h0eq] at hspec
        omega
      have hk_le : thresholdSeq (idx Y - 1) ≤ Y := by
        have hmin := Nat.find_min (exists_lt_thresholdSeq Y) (Nat.sub_lt hidx_pos one_pos)
        exact not_lt.mp hmin
      simpa [o, hlt] using thresholdSeq_bound (idx Y - 1) Y hk_le

/-- Unconditional Behrend-exponent cardinality construction under standard Lean axioms: for
every `ε > 0`, every sufficiently large `Y` admits a `HarmonicTripleFree` subset `B ⊆ [1, Y]`
of size at least `(1 / 12) * Y * exp (-(2 * √(log 4) + ε) * √(log (log Y)))`. -/
theorem exists_harmonicTripleFree_Icc_behrend (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
        (1 / 12 : ℝ) * (Y : ℝ) *
            Real.exp (-(2 * Real.sqrt (Real.log 4) + ε) *
              Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
          (B.card : ℝ) :=
  exists_harmonicTripleFree_Icc_of_finiteField_bound (by positivity)
    exists_threeAPFree_zmod_behrend ε hε

/-- Explicit `o(1)`-exponent unconditional Behrend cardinality construction valid for all `Y ≥ 3`,
proved under standard Lean axioms. -/
theorem exists_harmonicTripleFree_Icc_behrend_o_bound :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ Y : ℕ, 3 ≤ Y →
        ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
          (1 / 12 : ℝ) * (Y : ℝ) *
              Real.exp (-(2 * Real.sqrt (Real.log 4) + o Y) *
                Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
            (B.card : ℝ) :=
  exists_harmonicTripleFree_Icc_of_finiteField_o_bound (by positivity)
    exists_harmonicTripleFree_Icc_behrend

/-- EHPS-exponent cardinality construction (`ε`-form): assuming `Behrend.EHPSRothNumberHypothesis`,
for every `ε > 0`, every sufficiently large `Y` admits a `HarmonicTripleFree` subset `B ⊆ [1, Y]`
of size at least `(1 / 12) * Y * exp (-(Behrend.ehpsConstant + ε) * √(log (log Y)))`. -/
theorem exists_harmonicTripleFree_Icc_ehps (hEHPS : Behrend.EHPSRothNumberHypothesis)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
        (1 / 12 : ℝ) * (Y : ℝ) *
            Real.exp (-(Behrend.ehpsConstant + ε) *
              Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
          (B.card : ℝ) :=
  exists_harmonicTripleFree_Icc_of_finiteField_bound Behrend.ehpsConstant_pos.le
    (exists_threeAPFree_zmod_ehps hEHPS) ε hε

/-- Explicit `o(1)`-exponent EHPS cardinality construction valid for all `Y ≥ 3`: assuming
`Behrend.EHPSRothNumberHypothesis`, there exists `o : ℕ → ℝ` tending to `0` at infinity such that
every `Y ≥ 3` admits a `HarmonicTripleFree` subset `B ⊆ [1, Y]` of size at least
`(1 / 12) * Y * exp (-(Behrend.ehpsConstant + o Y) * √(log (log Y)))`. -/
theorem exists_harmonicTripleFree_Icc_ehps_o_bound (hEHPS : Behrend.EHPSRothNumberHypothesis) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ Y : ℕ, 3 ≤ Y →
        ∃ B ⊆ Finset.Icc 1 Y, HarmonicTripleFree (B : Set ℕ) ∧
          (1 / 12 : ℝ) * (Y : ℝ) *
              Real.exp (-(Behrend.ehpsConstant + o Y) *
                Real.sqrt (Real.log (Real.log (Y : ℝ)))) ≤
            (B.card : ℝ) :=
  exists_harmonicTripleFree_Icc_of_finiteField_o_bound Behrend.ehpsConstant_pos.le
    (exists_harmonicTripleFree_Icc_ehps hEHPS)

end CardinalityCore

end Papers.arxiv_2607_05823
