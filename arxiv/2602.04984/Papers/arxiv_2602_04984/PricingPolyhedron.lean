module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Papers.arxiv_2602_04984.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Pricing ILP and Totally Unimodular Pricing Polyhedra for the $k$-VCP

Formalizes the pricing ILP (`\eqref{eq:pricing}`, `\eqref{PP_ILP}`) and its totally unimodular
polyhedral relaxations from Section 3.1.2 of Ciccarelli, Furini, Hojny,
and Lübbecke (`arXiv:2602.04984v2`):

## Main declarations

- **Pricing objective and ILP (`\eqref{eq:pricing}`, `\eqref{PP_ILP}`):** `pricingObj`,
  `IsPPILPSol`, `ppILPObj`, and `ppILP_equiv_pricing`.
- **Total unimodularity and integral extreme points:** `ppConstraintMatrix`,
  `isTotallyUnimodular_ppConstraintMatrix`, `ppRelaxedPolyhedron`, `ppFixedPolyhedron`,
  `ppVecEncode`, `ppRelaxedObj`, `extremePoints_ppRelaxedPolyhedron_subset_intPoints`,
  `integerHull_ppRelaxedPolyhedron_eq`, `extremePoints_ppFixedPolyhedron_subset_intPoints`,
  `integerHull_ppFixedPolyhedron_eq`, `mem_convexHull_int_ppFixedPolyhedron`,
  `ppRelaxed_fixed_opt_eq_pricingObj`, and `pricing_equiv_max_ppFixedPolyhedron`.

## Source correspondence

- Section 3.1.2, Equations `\eqref{eq:pricing}` and `\eqref{PP_ILP}`.

## Formalization Notes

None for the pricing ILP and polyhedral integrality results in this module.
-/

@[expose] public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section PricingAndTU
variable {V : Type*}

/-- Pricing objective (`\eqref{eq:pricing}`) for dual multipliers `(mu, pi)` and nonempty `S`. -/
def pricingObj [DecidableEq V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V))
    (S : Finset V) : ℝ := (∑ v ∈ S, mu v) - ∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C
lemma pricingObj_def [DecidableEq V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V))
    (S : Finset V) : pricingObj mu pi C' S =
      (∑ v ∈ S, mu v) - ∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C := rfl

/-- Feasibility predicate for the pricing ILP (`\eqref{PP_ILP}`). -/
def IsPPILPSol [Fintype V] (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) : Prop :=
  (∀ v : V, phi v = 0 ∨ phi v = 1) ∧ (∀ C ∈ C', psi C = 0 ∨ psi C = 1) ∧
  (1 ≤ ∑ v : V, phi v) ∧ (∀ C ∈ C', ∀ v ∈ C, phi v ≤ psi C)
lemma isPPILPSol_def [Fintype V] (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) :
    IsPPILPSol C' phi psi = ((∀ v : V, phi v = 0 ∨ phi v = 1) ∧ (∀ C ∈ C', psi C = 0 ∨ psi C = 1)
      ∧ (1 ≤ ∑ v : V, phi v) ∧ (∀ C ∈ C', ∀ v ∈ C, phi v ≤ psi C)) := rfl

/-- Objective function of `\eqref{PP_ILP}`. -/
def ppILPObj [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V))
    (phi : V → ℝ) (psi : Finset V → ℝ) : ℝ := (∑ v : V, mu v * phi v) - ∑ C ∈ C', pi C * psi C
lemma ppILPObj_def [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V))
    (phi : V → ℝ) (psi : Finset V → ℝ) :
    ppILPObj mu pi C' phi psi = (∑ v : V, mu v * phi v) - ∑ C ∈ C', pi C * psi C := rfl

private lemma sum_mul_eq_sum_filter [Fintype V] (mu : V → ℝ) {phi : V → ℝ}
    (h01 : ∀ v : V, phi v = 0 ∨ phi v = 1) :
    ∑ v : V, mu v * phi v = ∑ v ∈ Finset.univ.filter (fun v ↦ phi v = 1), mu v := by
  classical
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ ↦ by
    by_cases hv : phi v = 1 <;> [simp [hv]; simp [(h01 v).resolve_right hv]]
private lemma sum_pi_filter_le [DecidableEq V] {C' : Finset (Finset V)} (pi : Finset V → ℝ)
    (hpi : ∀ C ∈ C', 0 ≤ pi C) {S : Finset V} {psi : Finset V → ℝ}
    (h01 : ∀ C ∈ C', psi C = 0 ∨ psi C = 1) (hcov : ∀ C ∈ C', (S ∩ C).Nonempty → 1 ≤ psi C) :
    ∑ C ∈ C'.filter (fun C ↦ (S ∩ C).Nonempty), pi C ≤ ∑ C ∈ C', pi C * psi C := by
  rw [Finset.sum_filter]; refine Finset.sum_le_sum fun C hC ↦ ?_; split_ifs with hSC
  · rw [(h01 C hC).resolve_left fun h0 ↦ by linarith [hcov C hC hSC], mul_one]
  · exact mul_nonneg (hpi C hC) (by rcases h01 C hC with h | h <;> linarith)
private lemma ppILPSol_indicator [Fintype V] [DecidableEq V] (C' : Finset (Finset V))
    {S : Finset V} (hS : S.Nonempty) : IsPPILPSol C' (fun v ↦ if v ∈ S then 1 else 0)
      (fun C ↦ if (S ∩ C).Nonempty then 1 else 0) :=
  ⟨fun _ ↦ by dsimp only; split_ifs <;> simp, fun _ _ ↦ by dsimp only; split_ifs <;> simp,
    by simpa [Finset.sum_ite_mem] using (by exact_mod_cast hS.card_pos : (1 : ℝ) ≤ S.card),
    fun C _ v hvC ↦ by dsimp only; split_ifs with h1 h2 <;> first
      | exact le_rfl | exact zero_le_one | exact (h2 ⟨v, Finset.mem_inter.mpr ⟨h1, hvC⟩⟩).elim⟩
private lemma ppILPObj_indicator_eq [Fintype V] [DecidableEq V] (mu : V → ℝ) (pi : Finset V → ℝ)
    (C' : Finset (Finset V)) (S : Finset V) : ppILPObj mu pi C' (fun v ↦ if v ∈ S then 1 else 0)
      (fun C ↦ if (S ∩ C).Nonempty then 1 else 0) = pricingObj mu pi C' S := by
  rw [ppILPObj_def, pricingObj_def, sum_mul_eq_sum_filter mu fun v ↦ by split_ifs <;> simp]
  simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    (by ext v; simp : Finset.univ.filter (fun v ↦ (if v ∈ S then (1 : ℝ) else 0) = 1) = S)]

/-- Equivalence between `IsPPILPSol` and optimizing `pricingObj` over `nonemptySubsets V`
whenever `∀ C ∈ C', 0 ≤ pi C`. -/
theorem ppILP_equiv_pricing [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    (mu : V → ℝ) {pi : Finset V → ℝ} (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    (∀ S ∈ nonemptySubsets V, let phi : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
      let psi : Finset V → ℝ := fun C ↦ if (S ∩ C).Nonempty then 1 else 0
      IsPPILPSol C' phi psi ∧ ppILPObj mu pi C' phi psi = pricingObj mu pi C' S) ∧
    (∀ phi psi, IsPPILPSol C' phi psi → let S := Finset.univ.filter fun v ↦ phi v = 1
      S ∈ nonemptySubsets V ∧ ppILPObj mu pi C' phi psi ≤ pricingObj mu pi C' S) ∧
    (∀ S ∈ nonemptySubsets V, let phi : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
      let psi : Finset V → ℝ := fun C ↦ if (S ∩ C).Nonempty then 1 else 0
      ((∀ S' ∈ nonemptySubsets V, pricingObj mu pi C' S' ≤ pricingObj mu pi C' S) ↔
        (∀ phi' psi', IsPPILPSol C' phi' psi' →
          ppILPObj mu pi C' phi' psi' ≤ ppILPObj mu pi C' phi psi))) ∧
    (∀ phi psi, IsPPILPSol C' phi psi → let S := Finset.univ.filter fun v ↦ phi v = 1
      ((∀ phi' psi', IsPPILPSol C' phi' psi' →
          ppILPObj mu pi C' phi' psi' ≤ ppILPObj mu pi C' phi psi) ↔
        ((∀ S' ∈ nonemptySubsets V, pricingObj mu pi C' S' ≤ pricingObj mu pi C' S) ∧
          ppILPObj mu pi C' phi psi = pricingObj mu pi C' S))) := by
  have h1 S (hS : S ∈ nonemptySubsets V) := And.intro
    (ppILPSol_indicator C' (mem_nonemptySubsets_iff.mp hS)) (ppILPObj_indicator_eq mu pi C' S)
  have h2 phi psi (h : IsPPILPSol C' phi psi) : let S := Finset.univ.filter fun v ↦ phi v = 1
      S ∈ nonemptySubsets V ∧ ppILPObj mu pi C' phi psi ≤ pricingObj mu pi C' S := by
    obtain ⟨h01, hpsi01, hcard, hprec⟩ := h; intro S
    refine ⟨mem_nonemptySubsets_iff.mpr (by_contra fun hn ↦ by
      have h0 : ∑ v : V, phi v = 0 := Finset.sum_eq_zero fun v _ ↦
        (h01 v).resolve_right fun h1 ↦ hn ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      linarith), ?_⟩
    rw [ppILPObj_def, pricingObj_def, sum_mul_eq_sum_filter mu h01]
    linarith [sum_pi_filter_le pi hpi (S := S) (psi := psi) hpsi01 fun C hC ⟨v, hv⟩ ↦
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2 ▸ hprec C hC v (Finset.mem_inter.mp hv).2]
  refine ⟨h1, h2, fun S hS ↦ ⟨fun hm p q hs ↦ by
      linarith [hm _ (h2 p q hs).1, (h2 p q hs).2, (h1 S hS).2],
    fun hm S' hS' ↦ by linarith [hm _ _ (h1 S' hS').1, (h1 S hS).2, (h1 S' hS').2]⟩,
    fun p q hs ↦ let ⟨hS, hle⟩ := h2 p q hs; ⟨fun hm ↦ ⟨fun S' hS' ↦ by
        linarith [hm _ _ (h1 S' hS').1, (h1 S' hS').2],
      le_antisymm hle (by linarith [hm _ _ (h1 _ hS).1, (h1 _ hS).2])⟩,
      fun ⟨hm, _⟩ p' q' hs' ↦ by linarith [hm _ (h2 p' q' hs').1, (h2 p' q' hs').2]⟩⟩

/-- Constraint matrix for `φ_v - ψ_C ≤ 0` (`C ∈ C'`, `v ∈ C`) over coordinates `V ⊕ C'`. -/
def ppConstraintMatrix [DecidableEq V] (C' : Finset (Finset V)) :
    Matrix {p : C' × V // p.2 ∈ p.1.1} (V ⊕ C') ℤ := Matrix.of fun i j ↦
  Pi.single (M := fun _ ↦ ℤ) (Sum.inl i.1.2) 1 j - Pi.single (M := fun _ ↦ ℤ) (Sum.inr i.1.1) 1 j
lemma ppConstraintMatrix_def [DecidableEq V] (C' : Finset (Finset V)) : ppConstraintMatrix C' =
    Matrix.of fun (i : {p : C' × V // p.2 ∈ p.1.1}) (j : V ⊕ C') ↦
      Pi.single (M := fun _ ↦ ℤ) (Sum.inl i.1.2) 1 j -
        Pi.single (M := fun _ ↦ ℤ) (Sum.inr i.1.1) 1 j := rfl
/-- The relaxed pricing constraint matrix is totally unimodular. -/
theorem isTotallyUnimodular_ppConstraintMatrix [DecidableEq V] (C' : Finset (Finset V)) :
    (ppConstraintMatrix C').IsTotallyUnimodular :=
  ppConstraintMatrix_def C' ▸ Matrix.isTotallyUnimodular_of_single_sub_single
    (fun i : {p : C' × V // p.2 ∈ p.1.1} ↦ Sum.inl i.1.2)
    (fun i : {p : C' × V // p.2 ∈ p.1.1} ↦ Sum.inr i.1.1)

/-- Box-and-precedence LP relaxation polyhedron of `PP_ILP` without cardinality constraint. -/
def ppRelaxedPolyhedron (C' : Finset (Finset V)) : Set ((V ⊕ C') → ℝ) :=
  {z | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ ∀ (C : C') (v : V), v ∈ C.1 → z (.inl v) ≤ z (.inr C)}
lemma ppRelaxedPolyhedron_def (C' : Finset (Finset V)) : ppRelaxedPolyhedron C' =
    {z | (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ ∀ (C : C') (v : V), v ∈ C.1 → z (.inl v) ≤ z (.inr C)} := rfl
@[simp, grind =] lemma mem_ppRelaxedPolyhedron_iff {C' : Finset (Finset V)} {z : (V ⊕ C') → ℝ} :
    z ∈ ppRelaxedPolyhedron C' ↔
      (∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧ ∀ (C : C') (v : V), v ∈ C.1 → z (.inl v) ≤ z (.inr C) := Iff.rfl

/-- Vertex-fixed pricing LP relaxation polyhedron adding `φ v₀ = 1` to `ppRelaxedPolyhedron`. -/
def ppFixedPolyhedron (C' : Finset (Finset V)) (v₀ : V) : Set ((V ⊕ C') → ℝ) :=
  {z | z ∈ ppRelaxedPolyhedron C' ∧ z (.inl v₀) = 1}
lemma ppFixedPolyhedron_def (C' : Finset (Finset V)) (v₀ : V) :
    ppFixedPolyhedron C' v₀ = {z | z ∈ ppRelaxedPolyhedron C' ∧ z (.inl v₀) = 1} := rfl
@[simp, grind =] lemma mem_ppFixedPolyhedron_iff {C' : Finset (Finset V)} {v₀ : V}
    {z : (V ⊕ C') → ℝ} :
    z ∈ ppFixedPolyhedron C' v₀ ↔ z ∈ ppRelaxedPolyhedron C' ∧ z (.inl v₀) = 1 := Iff.rfl

/-- Encodes `(phi, psi)` as a vector in `(V ⊕ C') → ℝ`. -/
def ppVecEncode (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) : (V ⊕ C') → ℝ :=
  Sum.elim phi fun C ↦ psi C.1
lemma ppVecEncode_def (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ) :
    ppVecEncode C' phi psi = Sum.elim phi fun C ↦ psi C.1 := rfl
@[simp, grind =] lemma ppVecEncode_inl (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ)
    (v : V) : ppVecEncode C' phi psi (.inl v) = phi v := rfl
@[simp, grind =] lemma ppVecEncode_inr (C' : Finset (Finset V)) (phi : V → ℝ) (psi : Finset V → ℝ)
    (C : C') : ppVecEncode C' phi psi (.inr C) = psi C.1 := rfl

/-- Linear objective on `(V ⊕ C') → ℝ` corresponding to `ppILPObj`. -/
def ppRelaxedObj [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V))
    (z : (V ⊕ C') → ℝ) : ℝ := (∑ v : V, mu v * z (.inl v)) - ∑ C : C', pi C.1 * z (.inr C)
lemma ppRelaxedObj_def [Fintype V] (mu : V → ℝ) (pi : Finset V → ℝ) (C' : Finset (Finset V))
    (z : (V ⊕ C') → ℝ) : ppRelaxedObj mu pi C' z =
      (∑ v : V, mu v * z (.inl v)) - ∑ C : C', pi C.1 * z (.inr C) := rfl

private lemma ppRelaxedPolyhedron_eq_differenceBoxPolyhedron (C' : Finset (Finset V)) :
    ppRelaxedPolyhedron C' = Matrix.differenceBoxPolyhedron
        (fun i : {p : C' × V // p.2 ∈ p.1.1} ↦ Sum.inl i.1.2)
        (fun i : {p : C' × V // p.2 ∈ p.1.1} ↦ Sum.inr i.1.1)
        (fun _ ↦ ((0 : ℤ) : ℝ)) (fun _ ↦ ((0 : ℤ) : ℝ)) (fun _ ↦ ((1 : ℤ) : ℝ)) := by
  ext z; rw [mem_ppRelaxedPolyhedron_iff, Matrix.mem_differenceBoxPolyhedron_iff]
  simp only [Int.cast_zero, Int.cast_one, sub_nonpos]
  exact ⟨fun ⟨hb, hp⟩ ↦ ⟨hb, fun i ↦ hp i.1.1 i.1.2 i.2⟩,
    fun ⟨hb, hd⟩ ↦ ⟨hb, fun C v hv ↦ hd ⟨(C, v), hv⟩⟩⟩
private lemma ppFixedPolyhedron_eq_differenceBoxPolyhedron [DecidableEq V]
    (C' : Finset (Finset V)) (v₀ : V) : ppFixedPolyhedron C' v₀ = Matrix.differenceBoxPolyhedron
        (fun i : {p : C' × V // p.2 ∈ p.1.1} ↦ Sum.inl i.1.2)
        (fun i : {p : C' × V // p.2 ∈ p.1.1} ↦ Sum.inr i.1.1) (fun _ ↦ ((0 : ℤ) : ℝ))
        (fun j ↦ ((Function.update (0 : (V ⊕ C') → ℤ) (.inl v₀) 1 j : ℤ) : ℝ))
        (fun _ ↦ ((1 : ℤ) : ℝ)) := by
  ext z; rw [mem_ppFixedPolyhedron_iff, mem_ppRelaxedPolyhedron_iff,
    Matrix.mem_differenceBoxPolyhedron_iff]; simp only [Int.cast_zero, Int.cast_one, sub_nonpos]
  refine ⟨fun ⟨⟨hb, hp⟩, hf⟩ ↦ ⟨fun j ↦ ⟨?_, (hb j).2⟩, fun i ↦ hp i.1.1 i.1.2 i.2⟩,
    fun ⟨hb, hd⟩ ↦ ⟨⟨fun j ↦ ⟨?_, (hb j).2⟩, fun C v hv ↦ hd ⟨(C, v), hv⟩⟩,
      le_antisymm (hb (.inl v₀)).2 (by simpa using (hb (.inl v₀)).1)⟩⟩
  · by_cases hj : j = .inl v₀ <;> [simp [hj, hf]; simp [Function.update_of_ne hj, (hb j).1]]
  · by_cases hj : j = .inl v₀
    · have h := (hb (.inl v₀)).1; simp at h; subst hj; linarith
    · simpa [Function.update_of_ne hj] using (hb j).1

/-- Extreme points of `ppRelaxedPolyhedron C'` are integral. -/
theorem extremePoints_ppRelaxedPolyhedron_subset_intPoints [Finite V] (C' : Finset (Finset V)) :
    Set.extremePoints ℝ (ppRelaxedPolyhedron C') ⊆ intPoints (V ⊕ C') :=
  ppRelaxedPolyhedron_eq_differenceBoxPolyhedron C' ▸
    Matrix.extremePoints_differenceBoxPolyhedron_subset_intPoints _ _ _ _ _
/-- `ppRelaxedPolyhedron C'` equals its integer hull. -/
theorem integerHull_ppRelaxedPolyhedron_eq [Finite V] (C' : Finset (Finset V)) :
    integerHull (ppRelaxedPolyhedron C') = ppRelaxedPolyhedron C' :=
  ppRelaxedPolyhedron_eq_differenceBoxPolyhedron C' ▸
    Matrix.integerHull_differenceBoxPolyhedron_eq _ _ _ _ _
/-- Extreme points of `ppFixedPolyhedron C' v₀` are integral. -/
theorem extremePoints_ppFixedPolyhedron_subset_intPoints [Finite V] (C' : Finset (Finset V))
    (v₀ : V) : Set.extremePoints ℝ (ppFixedPolyhedron C' v₀) ⊆ intPoints (V ⊕ C') := by
  classical
  exact ppFixedPolyhedron_eq_differenceBoxPolyhedron C' v₀ ▸
    Matrix.extremePoints_differenceBoxPolyhedron_subset_intPoints _ _ _ _ _
/-- `ppFixedPolyhedron C' v₀` equals its integer hull. -/
theorem integerHull_ppFixedPolyhedron_eq [Finite V] (C' : Finset (Finset V)) (v₀ : V) :
    integerHull (ppFixedPolyhedron C' v₀) = ppFixedPolyhedron C' v₀ := by
  classical
  exact ppFixedPolyhedron_eq_differenceBoxPolyhedron C' v₀ ▸
    Matrix.integerHull_differenceBoxPolyhedron_eq _ _ _ _ _
/-- Every point of `ppFixedPolyhedron C' v₀` lies in the convex hull of its integer points. -/
theorem mem_convexHull_int_ppFixedPolyhedron [Finite V] {C' : Finset (Finset V)} {v₀ : V}
    {z : (V ⊕ C') → ℝ} (hz : z ∈ ppFixedPolyhedron C' v₀) :
    z ∈ convexHull ℝ (ppFixedPolyhedron C' v₀ ∩ intPoints (V ⊕ C')) := by
  rw [← integerHull_def, integerHull_ppFixedPolyhedron_eq]; exact hz

private lemma binary_mem_extremePoints_ppFixedPolyhedron {C' : Finset (Finset V)} {v₀ : V}
    {z : (V ⊕ C') → ℝ} (hz : z ∈ ppFixedPolyhedron C' v₀) (hz01 : ∀ j, z j = 0 ∨ z j = 1) :
    z ∈ Set.extremePoints ℝ (ppFixedPolyhedron C' v₀) := by
  refine ⟨hz, fun y hy w hw ⟨a, b, ha, hb, _, heq⟩ ↦ funext fun j ↦ ?_⟩
  have hj := congrFun heq j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  have hyb := (mem_ppFixedPolyhedron_iff.mp hy).1.1 j
  have hwb := (mem_ppFixedPolyhedron_iff.mp hw).1.1 j
  rcases hz01 j with h0 | h1
  · rw [h0]; by_contra h
    nlinarith [mul_pos ha (lt_of_le_of_ne hyb.1 (Ne.symm h)), mul_nonneg hb.le hwb.1]
  · rw [h1]; by_contra h
    nlinarith [mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hyb.2 h)),
      mul_nonneg hb.le (sub_nonneg.mpr hwb.2)]
private lemma ppRelaxedObj_le_pricingObj [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    (mu : V → ℝ) {pi : Finset V → ℝ} (hpi : ∀ C ∈ C', 0 ≤ pi C) {w : (V ⊕ C') → ℝ}
    (hwP : w ∈ ppRelaxedPolyhedron C') (hw01 : ∀ j, w j = 0 ∨ w j = 1) :
    ppRelaxedObj mu pi C' w ≤ pricingObj mu pi C' (Finset.univ.filter fun v ↦ w (.inl v) = 1) := by
  let psi_w : Finset V → ℝ := fun C ↦ if h : C ∈ C' then w (.inr ⟨C, h⟩) else 0
  have hpi_eq : ∑ C : C', pi C.1 * w (.inr C) = ∑ C ∈ C', pi C * psi_w C := by
    rw [← Finset.sum_coe_sort C']; exact Finset.sum_congr rfl fun C _ ↦ by simp [psi_w, C.2]
  have hpi_le := sum_pi_filter_le pi hpi (S := Finset.univ.filter fun v ↦ w (.inl v) = 1)
    (psi := psi_w) (fun C hC ↦ by simpa [psi_w, hC] using hw01 (.inr ⟨C, hC⟩))
    fun C hC ⟨v, hv⟩ ↦ by obtain ⟨hvSw, hvC⟩ := Finset.mem_inter.mp hv; simpa [psi_w, hC] using
      ((Finset.mem_filter.mp hvSw).2 ▸ (mem_ppRelaxedPolyhedron_iff.mp hwP).2 ⟨C, hC⟩ v hvC)
  rw [ppRelaxedObj_def, pricingObj_def, sum_mul_eq_sum_filter mu (fun v ↦ hw01 (.inl v)), hpi_eq]
  linarith

/-- For `∀ C ∈ C', 0 ≤ pi C` and `v₀ : V`, `ppRelaxedObj` on `ppFixedPolyhedron C' v₀` is bounded
above by the maximum of `pricingObj mu pi C'` over subsets containing `v₀`, attained at an integral
extreme point. -/
theorem ppRelaxed_fixed_opt_eq_pricingObj [Fintype V] [DecidableEq V] {C' : Finset (Finset V)}
    (mu : V → ℝ) {pi : Finset V → ℝ} (hpi : ∀ C ∈ C', 0 ≤ pi C) (v₀ : V) :
    (∀ z ∈ ppFixedPolyhedron C' v₀, ppRelaxedObj mu pi C' z ≤
        sSup (pricingObj mu pi C' '' (vertexSubsets v₀ : Set (Finset V)))) ∧
    ∃ S₀ ∈ vertexSubsets v₀,
      ∃ z₀ ∈ Set.extremePoints ℝ (ppFixedPolyhedron C' v₀) ∩ intPoints (V ⊕ C'),
        ppRelaxedObj mu pi C' z₀ = pricingObj mu pi C' S₀ ∧
        (∀ S ∈ vertexSubsets v₀, pricingObj mu pi C' S ≤ pricingObj mu pi C' S₀) ∧
        (∀ z ∈ ppFixedPolyhedron C' v₀, ppRelaxedObj mu pi C' z ≤ ppRelaxedObj mu pi C' z₀) := by
  have hne : (vertexSubsets v₀).Nonempty := ⟨{v₀}, mem_vertexSubsets_iff.mpr (by simp)⟩
  obtain ⟨S₀, hS₀mem, hS₀max⟩ := (vertexSubsets v₀).exists_max_image (pricingObj mu pi C') hne
  let M : ℝ := pricingObj mu pi C' S₀
  have hbound : ∀ z ∈ ppFixedPolyhedron C' v₀, ppRelaxedObj mu pi C' z ≤ M := fun z hz ↦
    convexHull_min (s := ppFixedPolyhedron C' v₀ ∩ intPoints (V ⊕ C'))
      (t := {w | ppRelaxedObj mu pi C' w ≤ M}) (fun w ⟨hwP, hwZ⟩ ↦ by
        have hw01 j : w j = 0 ∨ w j = 1 := by
          obtain ⟨m, hm⟩ := mem_intPoints_iff.mp hwZ j
          have hb : (0 : ℤ) ≤ m ∧ m ≤ 1 := by
            exact_mod_cast hm ▸ (mem_ppFixedPolyhedron_iff.mp hwP).1.1 j
          rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [← hm]
        exact (ppRelaxedObj_le_pricingObj mu hpi (mem_ppFixedPolyhedron_iff.mp hwP).1 hw01).trans
          (hS₀max _ (mem_vertexSubsets_iff.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (mem_ppFixedPolyhedron_iff.mp hwP).2⟩))))
      (fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ show ppRelaxedObj mu pi C' (a • w₁ + b • w₂) ≤ M by
        have hlin : ppRelaxedObj mu pi C' (a • w₁ + b • w₂) =
            a * ppRelaxedObj mu pi C' w₁ + b * ppRelaxedObj mu pi C' w₂ := by
          simp only [ppRelaxedObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]; ring
        linarith [mul_le_mul_of_nonneg_left hw₁ ha, mul_le_mul_of_nonneg_left hw₂ hb,
          show a * M + b * M = M by rw [← add_mul, hab, one_mul]])
      (mem_convexHull_int_ppFixedPolyhedron hz)
  let phi₀ : V → ℝ := fun v ↦ if v ∈ S₀ then 1 else 0
  let psi₀ : Finset V → ℝ := fun C ↦ if (S₀ ∩ C).Nonempty then 1 else 0
  let z₀ := ppVecEncode C' phi₀ psi₀
  have hz₀_01 : ∀ j : V ⊕ C', z₀ j = 0 ∨ z₀ j = 1 := fun j ↦ by
    cases j <;> simp only [z₀, ppVecEncode_inl, ppVecEncode_inr, phi₀, psi₀] <;> split_ifs <;> simp
  have hz₀_mem : z₀ ∈ ppFixedPolyhedron C' v₀ := mem_ppFixedPolyhedron_iff.mpr
    ⟨mem_ppRelaxedPolyhedron_iff.mpr ⟨fun j ↦ (hz₀_01 j).elim (fun h ↦ by simp [h])
        (fun h ↦ by simp [h]), fun C v hvC ↦ (ppILPSol_indicator C' (S := S₀)
          ⟨v₀, mem_vertexSubsets_iff.mp hS₀mem⟩).2.2.2 C C.2 v hvC⟩,
      by simp [z₀, phi₀, mem_vertexSubsets_iff.mp hS₀mem]⟩
  have hz₀_obj : ppRelaxedObj mu pi C' z₀ = M := (show ppRelaxedObj mu pi C' z₀ =
      ppILPObj mu pi C' phi₀ psi₀ by
        rw [ppRelaxedObj_def, ppILPObj_def, ← Finset.sum_coe_sort C']; rfl).trans
    (ppILPObj_indicator_eq mu pi C' S₀)
  refine ⟨fun z hz ↦ (hbound z hz).trans_eq (le_antisymm (csSup_le (hne.to_set.image _)
      fun _ ⟨_, hS, hEq⟩ ↦ hEq ▸ hS₀max _ hS) (le_csSup ⟨M, fun _ ⟨_, hS, hEq⟩ ↦
        hEq ▸ hS₀max _ hS⟩ ⟨S₀, hS₀mem, rfl⟩)).symm, S₀, hS₀mem, z₀,
    ⟨binary_mem_extremePoints_ppFixedPolyhedron hz₀_mem hz₀_01, mem_intPoints_iff.mpr fun j ↦
      (hz₀_01 j).elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩,
    hz₀_obj, hS₀max, fun z hz ↦ (hbound z hz).trans_eq hz₀_obj.symm⟩

/-- Solving the `|V|` vertex-fixed LP relaxations `ppFixedPolyhedron C' v` (`v ∈ V`) solves
`\eqref{eq:pricing}` over `nonemptySubsets V` whenever `V` is nonempty and `∀ C ∈ C', 0 ≤ pi C`. -/
theorem pricing_equiv_max_ppFixedPolyhedron [Fintype V] [DecidableEq V] [Nonempty V]
    {C' : Finset (Finset V)} (mu : V → ℝ) {pi : Finset V → ℝ} (hpi : ∀ C ∈ C', 0 ≤ pi C) :
    ∃ (v₀ : V) (S₀ : Finset V), S₀ ∈ vertexSubsets v₀ ∧
      ∃ z₀ ∈ Set.extremePoints ℝ (ppFixedPolyhedron C' v₀) ∩ intPoints (V ⊕ C'),
        ppRelaxedObj mu pi C' z₀ = pricingObj mu pi C' S₀ ∧
        (∀ S ∈ nonemptySubsets V, pricingObj mu pi C' S ≤ pricingObj mu pi C' S₀) ∧
        (∀ v : V, ∀ z ∈ ppFixedPolyhedron C' v,
          ppRelaxedObj mu pi C' z ≤ ppRelaxedObj mu pi C' z₀) := by
  obtain ⟨S₀, hS₀mem, hS₀max⟩ := (nonemptySubsets V).exists_max_image (pricingObj mu pi C')
    (let ⟨v⟩ := ‹Nonempty V›; ⟨{v}, mem_nonemptySubsets_iff.mpr ⟨v, by simp⟩⟩)
  obtain ⟨v₀, hv₀⟩ := mem_nonemptySubsets_iff.mp hS₀mem
  obtain ⟨_, S₁, hS₁mem, z₁, hz₁mem, hz₁obj, hS₁max, _⟩ :=
    ppRelaxed_fixed_opt_eq_pricingObj mu hpi v₀
  refine ⟨v₀, S₁, hS₁mem, z₁, hz₁mem, hz₁obj,
    fun S hS ↦ (hS₀max S hS).trans (hS₁max S₀ (mem_vertexSubsets_iff.mpr hv₀)), fun v z hz ↦ ?_⟩
  obtain ⟨_, S_v, hSv_mem, _, _, hz_v_obj, _, hz_v_max⟩ :=
    ppRelaxed_fixed_opt_eq_pricingObj mu hpi v
  linarith [hz₁obj, hS₁max S₀ (mem_vertexSubsets_iff.mpr hv₀), (hz_v_max z hz).trans_eq hz_v_obj,
    hS₀max S_v (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv_mem⟩)]
end PricingAndTU

end Papers.arxiv_2602_04984
