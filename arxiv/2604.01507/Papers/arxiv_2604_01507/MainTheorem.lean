module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import Papers.arxiv_2604_01507.BlockFormula
public import Papers.arxiv_2604_01507.Counterexample

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Refutation of Theorem 1.1, Repaired Galois Proof, and Classification of `C_5`

Formalizes Sections 1, 2.1, Remark 2.5 (`C_5`), and Section 5 of `arXiv:2604.01507v1` under
standard Lean axioms:

1. **Case-2 refutations of Theorem 1.1 and Section 2.1**:
   - Proves `quantumWalkCharPoly_paley29Graph_eq`, universe-polymorphic
     `not_quantumWalkCharPoly_distinguishes_srg_prime` (via `ULift (Fin 29)` under all standing
     hypotheses `6 ≤ k`, `0 < μ`, `k + 1 < p`, same vertex type, and same `(p, k, ℓ, μ)`), and
     `not_forall_srg_prime_iso_circulant` (refuting Section 2.1's claim that every prime-order
     strongly regular graph is circulant).
   - Provides the public non-vacuity witness `exists_nondegenerate_srg_prime_pair`.
2. **Section 5 Step 1 analysis, sharp repairs, and `Paley(13)` counterexample**:
   - Proves the global factorization `quantumWalkCharPoly_circulantGraph_factorization`.
   - Refutes Section 5 Step 1's claim of irreducibility over `ℂ[λ]`
     (`not_irreducible_complex_quad`), proves the sharp `ℝ[λ]` irreducibility repair
     (`irreducible_real_quad_of_abs_lt_one`) together with `abs_real_fourierCoeff_lt_one`, and
     proves the repaired restricted-eigenvalue multiset equality
     `srg_circulant_restricted_multiset_eq`.
   - Constructs the `Paley(13)` counterexample `counterexample_step1_paley13` (`S = paley13Set`,
     `S' = 2 * S`), refuting Step 1's `j`-wise block equality, Step 2's `j`-wise Fourier
     equality, and Step 3's literal `S = S'`.
3. **Galois-equivariant repaired proof (Steps 2–4), vertex-transitive classification, and `C_5`**:
   - Proves `cyclotomicRingHom_stdAddChar`, `cyclotomicRingHom_circulantAdjEig`,
     `card_darts_circulantGraph`, and `card_eq_of_quantumWalkCharPoly_circulant_eq`.
   - Proves the Galois-equivariant Step 2
     (`exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq`), repaired Step 3
     (`exists_unit_mul_eq_of_quantumWalkCharPoly_eq`), and Step 4 for all prime-order
     circulants (`circulant_iso_iff_quantumWalkCharPoly_eq`), vertex-transitive graphs of prime
     order (`vertexTransitive_iso_iff_quantumWalkCharPoly_eq`), and vertex-transitive prime-order
     SRGs (`repaired_thm_main` + `exists_nondegenerate_repaired_thm_main`).
   - Formalizes Remark 2.5 (`C_5`): `c5_iso_of_isRegularOfDegree_two`, `c5_iso_of_isSRGWith`,
     `cycleGraph_five_isVertexTransitive`, `c5_iso_iff_quantumWalkCharPoly_eq`, and
     `iso_cycleGraph_five_iff_quantumWalkCharPoly_eq`.

## Main declarations

- `Papers.arxiv_2604_01507.quantumWalkCharPoly_paley29Graph_eq`,
  `Papers.arxiv_2604_01507.not_quantumWalkCharPoly_distinguishes_srg_prime`,
  `Papers.arxiv_2604_01507.not_forall_srg_prime_iso_circulant`,
  `Papers.arxiv_2604_01507.exists_nondegenerate_srg_prime_pair`.
- `Papers.arxiv_2604_01507.quantumWalkCharPoly_circulantGraph_factorization`,
  `Papers.arxiv_2604_01507.not_irreducible_complex_quad`,
  `Papers.arxiv_2604_01507.irreducible_real_quad_of_abs_lt_one`,
  `Papers.arxiv_2604_01507.abs_real_fourierCoeff_lt_one`,
  `Papers.arxiv_2604_01507.srg_circulant_restricted_multiset_eq`,
  `Papers.arxiv_2604_01507.counterexample_step1_paley13`.
- `Papers.arxiv_2604_01507.cyclotomicRingHom_stdAddChar`,
  `Papers.arxiv_2604_01507.cyclotomicRingHom_circulantAdjEig`,
  `Papers.arxiv_2604_01507.card_darts_circulantGraph`,
  `Papers.arxiv_2604_01507.card_eq_of_quantumWalkCharPoly_circulant_eq`,
  `Papers.arxiv_2604_01507.exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq`,
  `Papers.arxiv_2604_01507.exists_unit_mul_eq_of_quantumWalkCharPoly_eq`,
  `Papers.arxiv_2604_01507.circulant_iso_iff_quantumWalkCharPoly_eq`,
  `Papers.arxiv_2604_01507.vertexTransitive_iso_iff_quantumWalkCharPoly_eq`,
  `Papers.arxiv_2604_01507.repaired_thm_main`,
  `Papers.arxiv_2604_01507.exists_nondegenerate_repaired_thm_main`.
- `Papers.arxiv_2604_01507.c5_iso_of_isRegularOfDegree_two`,
  `Papers.arxiv_2604_01507.c5_iso_of_isSRGWith`,
  `Papers.arxiv_2604_01507.cycleGraph_five_isVertexTransitive`,
  `Papers.arxiv_2604_01507.c5_iso_iff_quantumWalkCharPoly_eq`,
  `Papers.arxiv_2604_01507.iso_cycleGraph_five_iff_quantumWalkCharPoly_eq`.

## Source correspondence

Corresponds to Theorem 1.1, Section 2.1, Remark 2.5, and Section 5 of `arXiv:2604.01507v1`:
- Theorem 1.1 & Section 2.1 refutation:
  `quantumWalkCharPoly_paley29Graph_eq`, `not_quantumWalkCharPoly_distinguishes_srg_prime`,
  `not_forall_srg_prime_iso_circulant`, `exists_nondegenerate_srg_prime_pair`.
- Section 5 Step 1 & `Paley(13)` counterexample:
  `quantumWalkCharPoly_circulantGraph_factorization`, `not_irreducible_complex_quad`,
  `irreducible_real_quad_of_abs_lt_one`, `abs_real_fourierCoeff_lt_one`,
  `srg_circulant_restricted_multiset_eq`, `counterexample_step1_paley13`.
- Repaired Steps 2–4 and vertex-transitive prime-order theorem:
  `cyclotomicRingHom_stdAddChar`, `cyclotomicRingHom_circulantAdjEig`,
  `card_darts_circulantGraph`, `card_eq_of_quantumWalkCharPoly_circulant_eq`,
  `exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq`,
  `exists_unit_mul_eq_of_quantumWalkCharPoly_eq`, `circulant_iso_iff_quantumWalkCharPoly_eq`,
  `vertexTransitive_iso_iff_quantumWalkCharPoly_eq`, `repaired_thm_main`,
  `exists_nondegenerate_repaired_thm_main`.
- Remark 2.5 (`\label{rem:small}`, `C_5`): `c5_iso_of_isRegularOfDegree_two`,
  `c5_iso_of_isSRGWith`, `cycleGraph_five_isVertexTransitive`,
  `c5_iso_iff_quantumWalkCharPoly_eq`, `iso_cycleGraph_five_iff_quantumWalkCharPoly_eq`.

## Formalization Notes

See `README.md#formalization-notes` for the refuted claims in Theorem 1.1, Section 2.1
(non-circulant prime-order SRGs at `p = 29`), and Section 5
(Step 1 complex irreducibility, `j`-wise block equality, Step 2 `j`-wise Fourier equality, and
Step 3 `S = S'`), together with the Galois-equivariant and vertex-transitive repairs proved here.
-/

public section

open Finset Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2604_01507

/-! ### 1. Case-2 Refutations of Theorem 1.1 and Section 2.1 -/

section Disproofs

private def comapUliftIso {V : Type*} (G : SimpleGraph V) :
    SimpleGraph.comap ULift.down G ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private def commonNeighborsIsoEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    G.commonNeighbors u v ≃ H.commonNeighbors (e u) (e v) where
  toFun := fun ⟨x, hx⟩ ↦ ⟨e x, ⟨e.map_rel_iff.mpr hx.1, e.map_rel_iff.mpr hx.2⟩⟩
  invFun := fun ⟨y, hy⟩ ↦
    ⟨e.symm y,
      ⟨e.map_rel_iff.mp
         (by simpa only [e.apply_symm_apply] using (H.mem_neighborSet _ _).mp hy.1),
       e.map_rel_iff.mp
         (by simpa only [e.apply_symm_apply] using (H.mem_neighborSet _ _).mp hy.2)⟩⟩
  left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
  right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)

private lemma isSRGWith_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {n k ℓ μ : ℕ} (hH : H.IsSRGWith n k ℓ μ) :
    G.IsSRGWith n k ℓ μ := by
  classical
  refine
    { card := (Fintype.card_congr e.toEquiv).trans hH.card
      regular := fun v ↦ ?_
      of_adj := fun u v huv ↦ ?_
      of_not_adj := fun u v hne hnadj ↦ ?_ }
  · have hdeg : G.degree v = H.degree (e v) := by
      rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ e w) (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun y hy ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact e.map_rel_iff.mpr hw
      · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        rw [← e.apply_symm_apply y] at hy
        exact e.map_rel_iff.mp hy
    exact hdeg.trans (hH.regular (e v))
  · exact (Fintype.card_congr (commonNeighborsIsoEquiv e u v)).trans
      (hH.of_adj (e u) (e v) (e.map_rel_iff.mpr huv))
  · exact (Fintype.card_congr (commonNeighborsIsoEquiv e u v)).trans
      (hH.of_not_adj (e.injective.ne hne) (mt e.map_rel_iff.mp hnadj))

/-- `paley29Graph` and `nonVT29Graph` have identical quantum walk characteristic polynomials. -/
theorem quantumWalkCharPoly_paley29Graph_eq :
    quantumWalkCharPoly paley29Graph = quantumWalkCharPoly nonVT29Graph := by
  rw [quantumWalkCharPoly_eq_groverMatrix_charpoly, quantumWalkCharPoly_eq_groverMatrix_charpoly,
    groverMatrix_charpoly_paley29Graph_eq]

/-- **Case-2 Refutation of Theorem 1.1**: across every universe `V : Type*`,
the quantum walk characteristic polynomial does not distinguish all prime-order strongly regular
graphs of the same order and common degree `k ≥ 6` (even with `0 < μ`, `k + 1 < p`, and equal
parameters `(p, k, ℓ, μ)`), witnessed via `ULift (Fin 29)` by `paley29Graph` and `nonVT29Graph`.
-/
theorem not_quantumWalkCharPoly_distinguishes_srg_prime :
    ¬ (∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
        {p k ℓ μ : ℕ} [Fact p.Prime],
        6 ≤ k → 0 < μ → k + 1 < p →
        G.IsSRGWith p k ℓ μ → G'.IsSRGWith p k ℓ μ →
        (Nonempty (G ≃g G') ↔ quantumWalkCharPoly G = quantumWalkCharPoly G')) := by
  classical
  intro h
  let G : SimpleGraph (ULift (Fin 29)) := SimpleGraph.comap ULift.down paley29Graph
  let G' : SimpleGraph (ULift (Fin 29)) := SimpleGraph.comap ULift.down nonVT29Graph
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e₁ : G ≃g paley29Graph := comapUliftIso paley29Graph
  let e₂ : G' ≃g nonVT29Graph := comapUliftIso nonVT29Graph
  have hG : G.IsSRGWith 29 14 6 7 := isSRGWith_of_iso e₁ paley29Graph_isSRGWith
  have hG' : G'.IsSRGWith 29 14 6 7 := isSRGWith_of_iso e₂ nonVT29Graph_isSRGWith
  have hpoly : quantumWalkCharPoly G = quantumWalkCharPoly G' := by
    rw [Iso.quantumWalkCharPoly_eq e₁, Iso.quantumWalkCharPoly_eq e₂,
      quantumWalkCharPoly_paley29Graph_eq]
  obtain ⟨e⟩ := (h G G' (by decide) (by decide) (by decide) hG hG').mpr hpoly
  exact isEmpty_iso_paley29Graph_nonVT29Graph.false ((e₁.symm.trans e).trans e₂)

/-- **Case-2 Refutation of Section 2.1**: across every universe `V : Type*`, not every prime-order
strongly regular graph (even with `6 ≤ k`, `0 < μ`, `k + 1 < p`) is isomorphic to a circulant
graph over `ZMod p`, witnessed via `ULift (Fin 29)` by `nonVT29Graph`. -/
theorem not_forall_srg_prime_iso_circulant :
    ¬ (∀ {V : Type*} [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        {p k ℓ μ : ℕ} [Fact p.Prime],
        6 ≤ k → 0 < μ → k + 1 < p → G.IsSRGWith p k ℓ μ →
        ∃ S : Set (ZMod p), Nonempty (G ≃g SimpleGraph.circulantGraph S)) := by
  classical
  intro h
  let G' : SimpleGraph (ULift (Fin 29)) := SimpleGraph.comap ULift.down nonVT29Graph
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let e₂ : G' ≃g nonVT29Graph := comapUliftIso nonVT29Graph
  have hG' : G'.IsSRGWith 29 14 6 7 := isSRGWith_of_iso e₂ nonVT29Graph_isSRGWith
  obtain ⟨S, ⟨e⟩⟩ := h G' (by decide) (by decide) (by decide) hG'
  exact not_exists_circulant_set_iso_nonVT29Graph ⟨S, ⟨e₂.symm.trans e⟩⟩

/-- **Non-vacuity witness**: all standing hypotheses of Theorem 1.1 (`Nat.Prime p`, `6 ≤ k`,
`0 < μ`, `k + 1 < p`, same vertex type `V`, and equal SRG parameters `(p, k, ℓ, μ)`) are jointly
inhabited in every universe by a vertex-transitive graph `G` and a non-isomorphic graph `G'`
sharing the same `quantumWalkCharPoly`. -/
theorem exists_nondegenerate_srg_prime_pair :
    ∃ (V : Type*) (_ : Fintype V) (_ : DecidableEq V)
      (G G' : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : DecidableRel G'.Adj)
      (p k ℓ μ : ℕ),
      Nat.Prime p ∧ 6 ≤ k ∧ 0 < μ ∧ k + 1 < p ∧
        G.IsSRGWith p k ℓ μ ∧ G'.IsSRGWith p k ℓ μ ∧
        G.IsVertexTransitive ∧
        quantumWalkCharPoly G = quantumWalkCharPoly G' ∧
        IsEmpty (G ≃g G') := by
  let G : SimpleGraph (ULift (Fin 29)) := SimpleGraph.comap ULift.down paley29Graph
  let G' : SimpleGraph (ULift (Fin 29)) := SimpleGraph.comap ULift.down nonVT29Graph
  let e₁ : G ≃g paley29Graph := comapUliftIso paley29Graph
  let e₂ : G' ≃g nonVT29Graph := comapUliftIso nonVT29Graph
  refine ⟨ULift (Fin 29), inferInstance, inferInstance, G, G', inferInstance,
    inferInstance, 29, 14, 6, 7, by decide, by decide, by decide, by decide,
    isSRGWith_of_iso e₁ paley29Graph_isSRGWith,
    isSRGWith_of_iso e₂ nonVT29Graph_isSRGWith,
    (SimpleGraph.Iso.isVertexTransitive_iff e₁).mpr paley29Graph_isVertexTransitive, ?_, ?_⟩
  · rw [Iso.quantumWalkCharPoly_eq e₁, Iso.quantumWalkCharPoly_eq e₂,
      quantumWalkCharPoly_paley29Graph_eq]
  · exact ⟨fun e ↦ isEmpty_iso_paley29Graph_nonVT29Graph.false ((e₁.symm.trans e).trans e₂)⟩

end Disproofs

/-! ### 2. Section 5 Step 1: Factorization, Irreducibility, Multiset Split, and `Paley(13)` -/

section StepOne

private lemma quad_degree_eq_two {K : Type*} [Field K] (a : K) :
    (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 : Polynomial K).degree = 2 := by
  have h1 : (Polynomial.C (-a) * Polynomial.X + 1 : Polynomial K).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le (-a)).trans_lt (by decide)
    · exact Polynomial.degree_one_le.trans_lt (by decide)
  have heq : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 : Polynomial K) =
      Polynomial.X ^ 2 + (Polynomial.C (-a) * Polynomial.X + 1) := by
    rw [map_neg]; ring
  rw [heq, Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
  rfl

private lemma quad_natDegree_eq_two {K : Type*} [Field K] (a : K) :
    (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 : Polynomial K).natDegree = 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (quad_degree_eq_two a)

private lemma monic_quad {K : Type*} [Field K] (a : K) :
    (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 : Polynomial K).Monic := by
  have hdeg : (Polynomial.C (-a) * Polynomial.X + 1 : Polynomial K).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le (-a)).trans_lt (by decide)
    · exact Polynomial.degree_one_le.trans_lt (by decide)
  have heq : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 : Polynomial K) =
      Polynomial.X ^ 2 + (Polynomial.C (-a) * Polynomial.X + 1) := by
    rw [map_neg]; ring
  rw [heq]
  exact (Polynomial.monic_X_pow 2).add_of_left hdeg

/-- Global block factorization of `quantumWalkCharPoly (SimpleGraph.circulantGraph S)` for prime
`p`, symmetric loopless `S`, and `2 ≤ S.card`. -/
theorem quantumWalkCharPoly_circulantGraph_factorization {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) :
    quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
      (Polynomial.X - 1) ^ (S.card / 2 + 1) * (Polynomial.X + 1) ^ (S.card / 2 - 1) *
        ∏ j ∈ Finset.univ.erase (0 : ZMod p),
          ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
            (Polynomial.X ^ 2 -
              Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1)) := by
  rw [quantumWalkCharPoly_circulantGraph_eq_prod hS,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    charpoly_walkBlock_zero hS hk]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact charpoly_walkBlock hS hk (Finset.mem_erase.mp hj).1

/-- Refutation of Section 5 Step 1's claim of complex irreducibility: for every `c : ℂ`, the
quadratic polynomial `X ^ 2 - C (2 * c) * X + 1` is reducible over `ℂ`. -/
theorem not_irreducible_complex_quad (c : ℂ) :
    ¬ Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1) := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1
  have hdeg : P.degree = 2 := quad_degree_eq_two (2 * c)
  have hnat : P.natDegree = 2 := quad_natDegree_eq_two (2 * c)
  have hne0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by rw [hdeg]; decide)
  have hmem : r ∈ P.roots := (Polynomial.mem_roots hne0).mpr hr
  intro hirr
  have hzero := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hnat]) (by rw [hnat]; decide)).mp hirr
  rw [hzero] at hmem
  exact Multiset.notMem_zero r hmem

/-- Sharp repair over `ℝ[λ]`: whenever `|c| < 1`, the quadratic polynomial
`X ^ 2 - C (2 * c) * X + 1` is irreducible over `ℝ`. -/
theorem irreducible_real_quad_of_abs_lt_one {c : ℝ} (hc : |c| < 1) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1) := by
  have hnat :
      (Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1 : Polynomial ℝ).natDegree = 2 :=
    quad_natDegree_eq_two (2 * c)
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hnat]; decide) fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hx
  have hcsq : c ^ 2 < 1 := by nlinarith [abs_lt.mp hc]
  nlinarith [sq_nonneg (x - c)]

/-- For a prime `p`, symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, and any `j ≠ 0`,
the normalized real Fourier coefficient satisfies `|(circulantAdjEig p S j).re / S.card| < 1`. -/
theorem abs_real_fourierCoeff_lt_one {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) {j : ZMod p} (hj : j ≠ 0) :
    |(circulantAdjEig p S j).re / (S.card : ℝ)| < 1 := by
  obtain ⟨z, hz_root, hz1, hzNeg1, hz_re⟩ :=
    exists_isRoot_charpoly_walkBlock_ne_pm_one hS hk hj
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_isRoot_charpoly_walkBlock hS hz_root
  have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hnorm, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
    exact h
  have hre_lt : z.re ^ 2 < 1 := by
    rcases lt_or_eq_of_le (by nlinarith [sq_nonneg z.im] : z.re ^ 2 ≤ 1) with hlt | heq
    · exact hlt
    · exfalso
      have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
      rcases sq_eq_one_iff.mp heq with hre | hre
      · exact hz1 (Complex.ext hre him)
      · exact hzNeg1 (Complex.ext hre (by simpa using him))
  have hreq : z.re = (circulantAdjEig p S j).re / (S.card : ℝ) := by
    have h := congrArg Complex.re hz_re
    simpa [Complex.div_ofReal_re] using h
  rw [← hreq]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma roots_count_quad_unit {c : ℝ} (hc : c ^ 2 < 1) (c' : ℂ) :
    (Polynomial.X ^ 2 - Polynomial.C (2 * c') * Polynomial.X + 1).roots.count
        ((c : ℂ) + Complex.I * (Real.sqrt (1 - c ^ 2) : ℂ)) =
      if c' = (c : ℂ) then 1 else 0 := by
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  let z₁ : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
  let z₂ : ℂ := (c : ℂ) - Complex.I * (s : ℂ)
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [z₁, z₂, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub] at him
    linarith
  have hz₁_ne0 : z₁ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [z₁, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, Complex.zero_im] at him
    linarith
  have hz₁_quad : z₁ ^ 2 - 2 * (c : ℂ) * z₁ + 1 = 0 := by
    have hs2c : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by exact_mod_cast hs_sq
    dsimp only [z₁]
    ring_nf
    rw [Complex.I_sq, hs2c]
    ring
  split_ifs with hcc
  · subst hcc
    have hfac : Polynomial.X ^ 2 - Polynomial.C (2 * (c : ℂ)) * Polynomial.X + 1 =
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) := by
      have hs2c : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by exact_mod_cast hs_sq
      have hprod : z₁ * z₂ = 1 := by
        dsimp only [z₁, z₂]
        ring_nf
        rw [Complex.I_sq, hs2c]
        ring
      have hsum : z₁ + z₂ = 2 * (c : ℂ) := by dsimp only [z₁, z₂]; ring
      calc Polynomial.X ^ 2 - Polynomial.C (2 * (c : ℂ)) * Polynomial.X + 1
          = Polynomial.X ^ 2 - Polynomial.C (z₁ + z₂) * Polynomial.X +
              Polynomial.C (z₁ * z₂) := by rw [hsum, hprod, map_one]
        _ = (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) := by
              rw [map_add, map_mul]; ring
    rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z₁)
      (Polynomial.X_sub_C_ne_zero z₂)), Multiset.count_add, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Multiset.count_singleton_self,
      Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_singleton] using hz₁_ne_z₂)]
  · have hnotroot :
        ¬ (Polynomial.X ^ 2 - Polynomial.C (2 * c') * Polynomial.X + 1).IsRoot z₁ := by
      intro hroot
      rw [Polynomial.IsRoot.def] at hroot
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hroot
      have hdiff : 2 * ((c : ℂ) - c') * z₁ = 0 := by linear_combination hroot - hz₁_quad
      rcases mul_eq_zero.mp hdiff with h2c | hz0
      · rcases mul_eq_zero.mp h2c with h2 | hsub
        · norm_num at h2
        · exact hcc (sub_eq_zero.mp hsub).symm
      · exact hz₁_ne0 hz0
    have hne0 :
        (Polynomial.X ^ 2 - Polynomial.C (2 * c') * Polynomial.X + 1 : Polynomial ℂ) ≠ 0 :=
      (monic_quad (2 * c')).ne_zero
    exact Multiset.count_eq_zero.mpr (fun hmem ↦ hnotroot ((Polynomial.mem_roots hne0).mp hmem))

private lemma card_finset_eq_of_isSRGWith {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) {k ℓ μ : ℕ}
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ) :
    S.card = k := by
  have h1 := isRegularOfDegree_circulantGraph hS 0
  have h2 := hSRG.regular 0
  exact h1.symm.trans (by convert h2)

private lemma count_restricted_fourier_eq_roots_count {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) {k ℓ μ : ℕ}
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ)
    (hk : 2 ≤ k) (hμ : 0 < μ) (hkn : k + 1 < p)
    {θ : ℝ} (hθ : θ = SimpleGraph.srgEigPos k ℓ μ ∨ θ = SimpleGraph.srgEigNeg k ℓ μ) :
    let c : ℝ := θ / (k : ℝ)
    let z : ℂ := (c : ℂ) + Complex.I * (Real.sqrt (1 - c ^ 2) : ℂ)
    (Finset.univ.erase (0 : ZMod p) |>.filter fun j ↦
      circulantAdjEig p S j = (θ : ℂ)).card =
      (quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p)))).roots.count z := by
  intro c z
  have hcard : S.card = k := card_finset_eq_of_isSRGWith hS hSRG
  have hc_lt : c ^ 2 < 1 := by
    obtain ⟨⟨j₁, hj₁, heig₁⟩, ⟨j₂, hj₂, heig₂⟩⟩ :=
      exists_circulantAdjEig_eq_srgEigPos_and_srgEigNeg hS hSRG hμ hkn
    rcases hθ with rfl | rfl
    · have h1 := abs_real_fourierCoeff_lt_one hS (hcard ▸ hk) hj₁
      have hre : (circulantAdjEig p S j₁).re = SimpleGraph.srgEigPos k ℓ μ := by
        simpa using congrArg Complex.re heig₁
      rw [hre, hcard] at h1
      nlinarith [abs_lt.mp h1]
    · have h2 := abs_real_fourierCoeff_lt_one hS (hcard ▸ hk) hj₂
      have hre : (circulantAdjEig p S j₂).re = SimpleGraph.srgEigNeg k ℓ μ := by
        simpa using congrArg Complex.re heig₂
      rw [hre, hcard] at h2
      nlinarith [abs_lt.mp h2]
  have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hz1 : z ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, Complex.one_im] at him
    linarith
  have hzNeg1 : z ≠ -1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, Complex.neg_im, Complex.one_im,
      neg_zero] at him
    linarith
  have hpoly_eq :
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
        (Polynomial.X - 1) ^ (S.card / 2 + 1) * (Polynomial.X + 1) ^ (S.card / 2 - 1) *
          ∏ j ∈ Finset.univ.erase (0 : ZMod p),
            ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
              (Polynomial.X ^ 2 -
                Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1)) :=
    quantumWalkCharPoly_circulantGraph_factorization hS (hcard ▸ hk)
  have hXsub_monic : (Polynomial.X - (1 : Polynomial ℂ)).Monic := Polynomial.monic_X_sub_C 1
  have hXadd_monic : (Polynomial.X + (1 : Polynomial ℂ)).Monic := by
    rw [show (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1 : ℂ) by
      rw [map_neg, Polynomial.C_1]; ring]
    exact Polynomial.monic_X_sub_C (-1)
  have hblock_monic : ∀ j : ZMod p,
      ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1)).Monic :=
    fun j ↦ ((hXsub_monic.pow _).mul (hXadd_monic.pow _)).mul (monic_quad _)
  have hprod_monic : (∏ j ∈ Finset.univ.erase (0 : ZMod p),
      ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X + 1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ hblock_monic j
  have hA_monic : ((Polynomial.X - (1 : Polynomial ℂ)) ^ (S.card / 2 + 1) *
      (Polynomial.X + (1 : Polynomial ℂ)) ^ (S.card / 2 - 1)).Monic :=
    (hXsub_monic.pow _).mul (hXadd_monic.pow _)
  have hcount_Xsub : (Polynomial.X - (1 : Polynomial ℂ)).roots.count z = 0 := by
    rw [← Polynomial.C_1, Polynomial.roots_X_sub_C]
    exact Multiset.count_eq_zero.mpr (by simpa using hz1)
  have hcount_Xadd : (Polynomial.X + (1 : Polynomial ℂ)).roots.count z = 0 := by
    rw [show (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1 : ℂ) by
      rw [map_neg, Polynomial.C_1]; ring, Polynomial.roots_X_sub_C]
    exact Multiset.count_eq_zero.mpr (by simpa using hzNeg1)
  rw [hpoly_eq, Polynomial.roots_mul (mul_ne_zero hA_monic.ne_zero hprod_monic.ne_zero),
    Multiset.count_add, Polynomial.roots_mul
      (mul_ne_zero (hXsub_monic.pow _).ne_zero (hXadd_monic.pow _).ne_zero),
    Multiset.count_add, Polynomial.roots_pow, Polynomial.roots_pow, Multiset.count_nsmul,
    Multiset.count_nsmul, hcount_Xsub, hcount_Xadd, mul_zero, mul_zero, zero_add, zero_add]
  rw [Polynomial.roots_prod _ _ hprod_monic.ne_zero, Multiset.count_bind]
  change #({j ∈ Finset.univ.erase (0 : ZMod p) | circulantAdjEig p S j = (θ : ℂ)}) =
    ∑ j ∈ Finset.univ.erase (0 : ZMod p),
      ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X +
          1)).roots.count z
  have hterm : ∀ j ∈ Finset.univ.erase (0 : ZMod p),
      ((Polynomial.X - 1) ^ ((S.card - 2) / 2) * (Polynomial.X + 1) ^ ((S.card - 2) / 2) *
        (Polynomial.X ^ 2 -
          Polynomial.C (2 * circulantAdjEig p S j / (S.card : ℂ)) * Polynomial.X +
          1)).roots.count z =
        if circulantAdjEig p S j = (θ : ℂ) then 1 else 0 := by
    intro j _
    have hB_monic : ((Polynomial.X - (1 : Polynomial ℂ)) ^ ((S.card - 2) / 2) *
        (Polynomial.X + (1 : Polynomial ℂ)) ^ ((S.card - 2) / 2)).Monic :=
      (hXsub_monic.pow _).mul (hXadd_monic.pow _)
    rw [Polynomial.roots_mul (mul_ne_zero hB_monic.ne_zero (monic_quad _).ne_zero),
      Multiset.count_add,
      Polynomial.roots_mul
        (mul_ne_zero (hXsub_monic.pow _).ne_zero (hXadd_monic.pow _).ne_zero),
      Multiset.count_add, Polynomial.roots_pow, Polynomial.roots_pow, Multiset.count_nsmul,
      Multiset.count_nsmul, hcount_Xsub, hcount_Xadd, mul_zero, zero_add, zero_add,
      mul_div_assoc, roots_count_quad_unit hc_lt]
    have hdiv_iff : circulantAdjEig p S j / (S.card : ℂ) = (c : ℂ) ↔
        circulantAdjEig p S j = (θ : ℂ) := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hcard]
      dsimp only [c]
      rw [Complex.ofReal_div, Complex.ofReal_natCast, div_left_inj₀ hk_ne]
    simp only [hdiv_iff]
  rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]

/-- **Repaired Section 5 Step 1**: for strongly regular circulant graphs `Cay(ZMod p, S)` and
`Cay(ZMod p, S')` of prime order `p` (`2 ≤ k`, `0 < μ`, `k + 1 < p`), equality of
`quantumWalkCharPoly` implies equality of the restricted-eigenvalue multiplicities among nonzero
Fourier frequencies `j ∈ univ.erase 0`. -/
theorem srg_circulant_restricted_multiset_eq {p : ℕ} [Fact p.Prime] {S S' : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hS' : IsSymmLoopless p S') {k ℓ μ : ℕ}
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ)
    (hSRG' : (SimpleGraph.circulantGraph (S' : Set (ZMod p))).IsSRGWith p k ℓ μ)
    (hk : 2 ≤ k) (hμ : 0 < μ) (hkn : k + 1 < p)
    (hpoly : quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p)))) :
    (Finset.univ.erase (0 : ZMod p) |>.filter fun j ↦
      circulantAdjEig p S j = (SimpleGraph.srgEigPos k ℓ μ : ℂ)).card =
    (Finset.univ.erase (0 : ZMod p) |>.filter fun j ↦
      circulantAdjEig p S' j = (SimpleGraph.srgEigPos k ℓ μ : ℂ)).card ∧
    (Finset.univ.erase (0 : ZMod p) |>.filter fun j ↦
      circulantAdjEig p S j = (SimpleGraph.srgEigNeg k ℓ μ : ℂ)).card =
    (Finset.univ.erase (0 : ZMod p) |>.filter fun j ↦
      circulantAdjEig p S' j = (SimpleGraph.srgEigNeg k ℓ μ : ℂ)).card := by
  refine ⟨?_, ?_⟩
  · rw [count_restricted_fourier_eq_roots_count hS hSRG hk hμ hkn (Or.inl rfl),
      count_restricted_fourier_eq_roots_count hS' hSRG' hk hμ hkn (Or.inl rfl), hpoly]
  · rw [count_restricted_fourier_eq_roots_count hS hSRG hk hμ hkn (Or.inr rfl),
      count_restricted_fourier_eq_roots_count hS' hSRG' hk hμ hkn (Or.inr rfl), hpoly]

private lemma isSymmLoopless_paley13Double :
    IsSymmLoopless 13 (paley13Set.image (fun x ↦ (2 : ZMod 13) * x)) := by
  rw [isSymmLoopless_iff]
  decide

private lemma paley13_union_double :
    paley13Set ∪ paley13Set.image (fun x ↦ (2 : ZMod 13) * x) = Finset.univ.erase 0 := by
  decide

private lemma paley13_disjoint_double :
    Disjoint paley13Set (paley13Set.image (fun x ↦ (2 : ZMod 13) * x)) := by
  decide

private lemma paley13_ne_double :
    paley13Set ≠ paley13Set.image (fun x ↦ (2 : ZMod 13) * x) := by
  decide

private lemma paley13_card_eq : paley13Set.card = 6 := by decide

private lemma paley13Double_card_eq :
    (paley13Set.image (fun x ↦ (2 : ZMod 13) * x)).card = 6 := by
  decide

private lemma zmod13_two_ne_zero : (2 : ZMod 13) ≠ 0 := by decide

private lemma zmod13_one_ne_zero : (1 : ZMod 13) ≠ 0 := by decide

/-- **`Paley(13)` Counterexample to literal Steps 1–3 of Section 5**: taking `S = paley13Set` and
`S' = 2 * S` over `ZMod 13`, both `Cay(ZMod 13, S)` and `Cay(ZMod 13, S')` are `srg(13, 6, 2, 3)`
with identical `quantumWalkCharPoly`, yet `circulantAdjEig 13 S 1 ≠ circulantAdjEig 13 S' 1`,
`(walkBlock 13 S 1).charpoly ≠ (walkBlock 13 S' 1).charpoly`, and `S ≠ S'`. -/
theorem counterexample_step1_paley13 :
    let S : Finset (ZMod 13) := paley13Set
    let S' : Finset (ZMod 13) := paley13Set.image (fun x ↦ (2 : ZMod 13) * x)
    (IsSymmLoopless 13 S ∧ IsSymmLoopless 13 S') ∧
      ((SimpleGraph.circulantGraph (S : Set (ZMod 13))).IsSRGWith 13 6 2 3 ∧
        (SimpleGraph.circulantGraph (S' : Set (ZMod 13))).IsSRGWith 13 6 2 3) ∧
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod 13))) =
        quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod 13))) ∧
      circulantAdjEig 13 S 1 ≠ circulantAdjEig 13 S' 1 ∧
      (walkBlock 13 S 1).charpoly ≠ (walkBlock 13 S' 1).charpoly ∧
      S ≠ S' := by
  intro S S'
  have hS : IsSymmLoopless 13 S := isSymmLoopless_paley13Set
  have hS' : IsSymmLoopless 13 S' := isSymmLoopless_paley13Double
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let t2 : (ZMod 13)ˣ := Units.mk0 2 zmod13_two_ne_zero
  have hiso : Nonempty (SimpleGraph.circulantGraph (S : Set (ZMod 13)) ≃g
      SimpleGraph.circulantGraph (S' : Set (ZMod 13))) :=
    (circulantGraph_iso_iff_exists_unit_mul hS hS').mpr ⟨t2, rfl⟩
  obtain ⟨e⟩ := hiso
  have hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod 13))).IsSRGWith 13 6 2 3 :=
    isSRGWith_paley13
  have hSRG' : (SimpleGraph.circulantGraph (S' : Set (ZMod 13))).IsSRGWith 13 6 2 3 :=
    isSRGWith_of_iso e.symm hSRG
  have hpoly : quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod 13))) =
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod 13))) :=
    Iso.quantumWalkCharPoly_eq e
  have ha_ne : circulantAdjEig 13 S 1 ≠ circulantAdjEig 13 S' 1 := by
    intro heq
    have hsum_all : (∑ x : ZMod 13, (ZMod.stdAddChar x : ℂ)) = 0 := by
      have h :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 13 zmod13_one_ne_zero)
      simpa only [AddChar.mulShift_apply, one_mul] using h
    have ha_sum : circulantAdjEig 13 S 1 + circulantAdjEig 13 S' 1 = -1 := by
      have h1 : circulantAdjEig 13 S 1 = ∑ x ∈ S, (ZMod.stdAddChar x : ℂ) := by
        rw [circulantAdjEig_def]; simp only [one_mul]
      have h2 : circulantAdjEig 13 S' 1 = ∑ x ∈ S', (ZMod.stdAddChar x : ℂ) := by
        rw [circulantAdjEig_def]; simp only [one_mul]
      rw [h1, h2, ← Finset.sum_union paley13_disjoint_double, paley13_union_double]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod 13)), hsum_all,
        AddChar.map_zero_eq_one, zero_sub]
    have ha_val : circulantAdjEig 13 S 1 = -1 / 2 := by
      linear_combination (1 / 2 : ℂ) * (ha_sum + heq)
    have hquad := circulantAdjEig_sq_add_smul hS hSRG zmod13_one_ne_zero
    rw [ha_val] at hquad
    norm_num at hquad
  have hblock_ne : (walkBlock 13 S 1).charpoly ≠ (walkBlock 13 S' 1).charpoly := by
    intro hchar
    have hcardS : S.card = 6 := paley13_card_eq
    have hcardS' : S'.card = 6 := paley13Double_card_eq
    have hcoeff := recovery_fourierCoeff_of_charpoly_eq hS (by rw [hcardS]; omega)
      zmod13_one_ne_zero hS' (by rw [hcardS']; omega) zmod13_one_ne_zero hchar
    rw [hcardS, hcardS'] at hcoeff
    exact ha_ne ((div_left_inj₀ (by norm_num : (6 : ℂ) ≠ 0)).mp hcoeff)
  exact ⟨⟨hS, hS'⟩, ⟨hSRG, hSRG'⟩, hpoly, ha_ne, hblock_ne, paley13_ne_double⟩

end StepOne

/-! ### 3. Galois-Equivariant Steps 2–4, Vertex-Transitive Classification, and `C_5` -/

section RepairedTheorem

/-- The global cyclotomic field automorphism `Complex.cyclotomicRingHom p u` maps
`ZMod.stdAddChar y` to `ZMod.stdAddChar ((u : ZMod p) * y)`. -/
theorem cyclotomicRingHom_stdAddChar {p : ℕ} [NeZero p] (u : (ZMod p)ˣ) (y : ZMod p) :
    Complex.cyclotomicRingHom p u (ZMod.stdAddChar y : ℂ) =
      ZMod.stdAddChar ((u : ZMod p) * y) := by
  have hpz : p • y = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hc : (ZMod.toCircle y) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hpz, AddChar.map_zero_eq_one]
  have hz : (ZMod.stdAddChar y : ℂ) ^ p = 1 := by
    simpa [ZMod.stdAddChar_apply] using congrArg (fun w : Circle ↦ (w : ℂ)) hc
  rw [Complex.cyclotomicRingHom_apply_of_pow_eq_one u hz]
  calc (ZMod.stdAddChar y : ℂ) ^ (u : ZMod p).val
      = ZMod.stdAddChar ((u : ZMod p).val • y) := (AddChar.map_nsmul_eq_pow _ _ _).symm
    _ = ZMod.stdAddChar ((u : ZMod p) * y) := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Applying `Complex.cyclotomicRingHom p u` to `circulantAdjEig p S j` permutes the frequency
`j` to `(u : ZMod p) * j`. -/
theorem cyclotomicRingHom_circulantAdjEig {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (u : (ZMod p)ˣ) (j : ZMod p) :
    Complex.cyclotomicRingHom p u (circulantAdjEig p S j) =
      circulantAdjEig p S ((u : ZMod p) * j) := by
  rw [circulantAdjEig_def, circulantAdjEig_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cyclotomicRingHom_stdAddChar, mul_assoc]

/-- The number of darts of `SimpleGraph.circulantGraph (S : Set (ZMod p))` for symmetric loopless
`S` equals `p * S.card`. -/
theorem card_darts_circulantGraph {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S)
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj] :
    Fintype.card (SimpleGraph.circulantGraph (S : Set (ZMod p))).Dart = p * S.card := by
  let e : ZMod p × S ≃ (SimpleGraph.circulantGraph (S : Set (ZMod p))).Dart :=
    { toFun := fun x ↦ ⟨(x.1, x.1 + x.2.1), (circulantGraph_adj_iff hS x.1 (x.1 + x.2.1)).mpr
        (by rw [add_sub_cancel_left]; exact x.2.2)⟩
      invFun := fun d ↦ ⟨d.fst, ⟨d.snd - d.fst, (circulantGraph_adj_iff hS d.fst d.snd).mp d.adj⟩⟩
      left_inv := fun x ↦ Prod.ext rfl (Subtype.ext (add_sub_cancel_left x.1 x.2.1))
      right_inv := fun d ↦ SimpleGraph.Dart.ext _ _ (Prod.ext rfl (add_sub_cancel d.fst d.snd)) }
  rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card, Fintype.card_coe]

/-- Equal quantum walk characteristic polynomials of two circulant graphs over `ZMod p` force
equal connection-set cardinalities `S.card = S'.card`. -/
theorem card_eq_of_quantumWalkCharPoly_circulant_eq {p : ℕ} [NeZero p]
    {S S' : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hS' : IsSymmLoopless p S')
    (hpoly : quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p)))) :
    S.card = S'.card := by
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [quantumWalkCharPoly_eq_groverMatrix_charpoly, quantumWalkCharPoly_eq_groverMatrix_charpoly,
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim,
    card_darts_circulantGraph hS, card_darts_circulantGraph hS'] at hdeg
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hdeg

/-- **Repaired Section 5 Step 2 (Galois-equivariant Fourier recovery)**: for prime `p`, symmetric
loopless `S, S' : Finset (ZMod p)` with `2 ≤ S.card`, equal quantum walk characteristic
polynomials imply `∃ t : (ZMod p)ˣ, ∀ j, circulantAdjEig p S j = circulantAdjEig p S' (t * j)`.
-/
theorem exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq {p : ℕ} [Fact p.Prime]
    {S S' : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hS' : IsSymmLoopless p S')
    (hk : 2 ≤ S.card)
    (hpoly : quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p)))) :
    ∃ t : (ZMod p)ˣ, ∀ j : ZMod p,
      circulantAdjEig p S j = circulantAdjEig p S' ((t : ZMod p) * j) := by
  have hcard : S.card = S'.card := card_eq_of_quantumWalkCharPoly_circulant_eq hS hS' hpoly
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  obtain ⟨z, hz_root, hz1, hzNeg1, _⟩ :=
    exists_isRoot_charpoly_walkBlock_ne_pm_one hS hk h1ne
  have hz_global : (quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p)))).IsRoot
      z := by
    rw [quantumWalkCharPoly_circulantGraph_eq_prod hS, Polynomial.IsRoot.def,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : ZMod p)) hz_root.eq_zero
  have hz_global' : (quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p)))).IsRoot
      z := hpoly ▸ hz_global
  rw [quantumWalkCharPoly_circulantGraph_eq_prod hS', Polynomial.IsRoot.def,
    Polynomial.eval_prod] at hz_global'
  obtain ⟨t₀, _, ht₀_root⟩ := Finset.prod_eq_zero_iff.mp hz_global'
  obtain ⟨ht₀_ne, hz_rec'⟩ :=
    recovery_fourierCoeff_of_root hS' (hcard ▸ hk) ht₀_root hz1 hzNeg1
  obtain ⟨_, hz_rec⟩ := recovery_fourierCoeff_of_root hS hk hz_root hz1 hzNeg1
  have h1_eq : circulantAdjEig p S 1 = circulantAdjEig p S' t₀ := by
    have hdiv := hz_rec.symm.trans hz_rec'
    rw [← hcard] at hdiv
    have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_left_inj₀ hcard_ne).mp hdiv
  let t : (ZMod p)ˣ := Units.mk0 t₀ ht₀_ne
  refine ⟨t, fun j ↦ ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [mul_zero, circulantAdjEig_zero, circulantAdjEig_zero, hcard]
  · let u : (ZMod p)ˣ := Units.mk0 j hj
    have hmap := congrArg (Complex.cyclotomicRingHom p u) h1_eq
    rw [cyclotomicRingHom_circulantAdjEig, cyclotomicRingHom_circulantAdjEig] at hmap
    simpa only [u, t, Units.val_mk0, mul_one, mul_comm j t₀] using hmap

private lemma zmod2_eq_zero_or_one (y : ZMod 2) : y = 0 ∨ y = 1 := by
  revert y
  decide

/-- **Repaired Section 5 Step 3**: for any prime `p` and symmetric loopless
`S, S' : Finset (ZMod p)`, equality of quantum walk characteristic polynomials implies
`S' = t • S` for some `t : (ZMod p)ˣ`. -/
theorem exists_unit_mul_eq_of_quantumWalkCharPoly_eq {p : ℕ} [Fact p.Prime]
    {S S' : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hS' : IsSymmLoopless p S')
    (hpoly : quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p)))) :
    ∃ t : (ZMod p)ˣ, S' = S.image (fun s ↦ (t : ZMod p) * s) := by
  have hcard : S.card = S'.card := card_eq_of_quantumWalkCharPoly_circulant_eq hS hS' hpoly
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hk
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS'0 : S' = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨1, by simp [hS0, hS'0]⟩
  · have hp2 : p = 2 := by
      by_contra hpne2
      have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hpne2)
      obtain ⟨m, hm⟩ := even_card_of_isSymmLoopless hp_gt hS
      omega
    subst hp2
    have hsub1 : ∀ {T : Finset (ZMod 2)}, IsSymmLoopless 2 T → T.card = 1 → T = {1} := by
      intro T hT hTc
      have hsub : T ⊆ ({1} : Finset (ZMod 2)) := by
        intro x hx
        rcases zmod2_eq_zero_or_one x with rfl | rfl
        · exact absurd hx hT.1
        · exact Finset.mem_singleton_self 1
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hTc])
    rw [hsub1 hS h1, hsub1 hS' (hcard.symm.trans h1)]
    exact ⟨1, by simp⟩
  · obtain ⟨t, ht⟩ := exists_unit_mul_fourier_eq_of_quantumWalkCharPoly_eq hS hS' (by omega) hpoly
    refine ⟨t⁻¹, (finset_eq_of_circulantAdjEig_eq ?_).symm⟩
    funext j
    rw [circulantAdjEig_def, Finset.sum_image (fun s₁ _ s₂ _ h ↦
      mul_left_cancel₀ (t⁻¹ : (ZMod p)ˣ).ne_zero h)]
    have hsum : (∑ s ∈ S, (ZMod.stdAddChar (j * (((t⁻¹ : (ZMod p)ˣ) : ZMod p) * s)) : ℂ)) =
        circulantAdjEig p S (((t⁻¹ : (ZMod p)ˣ) : ZMod p) * j) := by
      rw [circulantAdjEig_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact congrArg (fun w : ZMod p ↦ (ZMod.stdAddChar w : ℂ)) (by ring)
    rw [hsum, ht (((t⁻¹ : (ZMod p)ˣ) : ZMod p) * j)]
    simp only [Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ t.ne_zero, one_mul]

/-- **Repaired Step 4 for prime-order circulants**: for every prime `p` and symmetric loopless
`S, S' : Finset (ZMod p)`, `Cay(ZMod p, S) ≃g Cay(ZMod p, S')` if and only if
`quantumWalkCharPoly (Cay(ZMod p, S)) = quantumWalkCharPoly (Cay(ZMod p, S'))`. -/
theorem circulant_iso_iff_quantumWalkCharPoly_eq {p : ℕ} [Fact p.Prime]
    {S S' : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hS' : IsSymmLoopless p S') :
    Nonempty (SimpleGraph.circulantGraph (S : Set (ZMod p)) ≃g
      SimpleGraph.circulantGraph (S' : Set (ZMod p))) ↔
      quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
        quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p))) := by
  constructor
  · rintro ⟨e⟩
    exact Iso.quantumWalkCharPoly_eq e
  · intro hpoly
    exact (circulantGraph_iso_iff_exists_unit_mul hS hS').mpr
      (exists_unit_mul_eq_of_quantumWalkCharPoly_eq hS hS' hpoly)

/-- **Prime-order vertex-transitive completeness**: any two vertex-transitive simple graphs
`G, G'` of prime order `p` are isomorphic if and only if
`quantumWalkCharPoly G = quantumWalkCharPoly G'`. -/
theorem vertexTransitive_iso_iff_quantumWalkCharPoly_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {p : ℕ} [Fact p.Prime]
    (hV : Fintype.card V = p) (hW : Fintype.card W = p)
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hvt : G.IsVertexTransitive) (hvt' : G'.IsVertexTransitive) :
    Nonempty (G ≃g G') ↔ quantumWalkCharPoly G = quantumWalkCharPoly G' := by
  constructor
  · rintro ⟨e⟩
    exact Iso.quantumWalkCharPoly_eq e
  · intro hpoly
    obtain ⟨S, hS, ⟨e₁⟩⟩ := exists_circulantGraph_iso_of_isVertexTransitive hV G hvt
    obtain ⟨S', hS', ⟨e₂⟩⟩ := exists_circulantGraph_iso_of_isVertexTransitive hW G' hvt'
    have hpoly' : quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod p))) =
        quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod p))) := by
      rw [← Iso.quantumWalkCharPoly_eq e₁, ← Iso.quantumWalkCharPoly_eq e₂, hpoly]
    obtain ⟨e⟩ := (circulant_iso_iff_quantumWalkCharPoly_eq hS hS').mpr hpoly'
    exact ⟨(e₁.trans e).trans e₂.symm⟩

/-- **Repaired Theorem 1.1**: two vertex-transitive strongly regular graphs `G, G'` of prime order
`p` are isomorphic if and only if `quantumWalkCharPoly G = quantumWalkCharPoly G'`. -/
theorem repaired_thm_main {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {p k ℓ μ k' ℓ' μ' : ℕ} [Fact p.Prime]
    (hG : G.IsSRGWith p k ℓ μ) (hG' : G'.IsSRGWith p k' ℓ' μ')
    (hvt : G.IsVertexTransitive) (hvt' : G'.IsVertexTransitive) :
    Nonempty (G ≃g G') ↔ quantumWalkCharPoly G = quantumWalkCharPoly G' :=
  vertexTransitive_iso_iff_quantumWalkCharPoly_eq hG.card hG'.card G G' hvt hvt'

/-- **Non-vacuity witness for `repaired_thm_main`**: `Paley(13)` and
`Cay(ZMod 13, 2 * paley13Set)` are non-degenerate vertex-transitive `srg(13, 6, 2, 3)` graphs with
distinct connection sets (`6 ≤ k`, `0 < μ`, `k + 1 < p`) sharing the same `quantumWalkCharPoly`
and hence isomorphic. -/
theorem exists_nondegenerate_repaired_thm_main :
    ∃ (S S' : Finset (ZMod 13)),
      Nat.Prime 13 ∧ 6 ≤ 6 ∧ 0 < 3 ∧ 6 + 1 < 13 ∧ S ≠ S' ∧
        (SimpleGraph.circulantGraph (S : Set (ZMod 13))).IsSRGWith 13 6 2 3 ∧
        (SimpleGraph.circulantGraph (S' : Set (ZMod 13))).IsSRGWith 13 6 2 3 ∧
        (SimpleGraph.circulantGraph (S : Set (ZMod 13))).IsVertexTransitive ∧
        (SimpleGraph.circulantGraph (S' : Set (ZMod 13))).IsVertexTransitive ∧
        quantumWalkCharPoly (SimpleGraph.circulantGraph (S : Set (ZMod 13))) =
          quantumWalkCharPoly (SimpleGraph.circulantGraph (S' : Set (ZMod 13))) ∧
        Nonempty (SimpleGraph.circulantGraph (S : Set (ZMod 13)) ≃g
          SimpleGraph.circulantGraph (S' : Set (ZMod 13))) := by
  obtain ⟨_, ⟨hSRG, hSRG'⟩, hpoly, _, _, hSne⟩ := counterexample_step1_paley13
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hvt := SimpleGraph.circulantGraph_isVertexTransitive (paley13Set : Set (ZMod 13))
  have hvt' := SimpleGraph.circulantGraph_isVertexTransitive
    ((paley13Set.image (fun x ↦ (2 : ZMod 13) * x) : Finset (ZMod 13)) : Set (ZMod 13))
  exact ⟨paley13Set, paley13Set.image (fun x ↦ (2 : ZMod 13) * x),
    by decide, by decide, by decide, by decide, hSne, hSRG, hSRG', hvt, hvt', hpoly,
    (repaired_thm_main _ _ hSRG hSRG' hvt hvt').mpr hpoly⟩

end RepairedTheorem

/-! ### 4. Remark 2.5 (`C_5`, `p = 5`, `k = 2`) -/

section RemarkTwoFour

/-- Any `2`-regular simple graph on a `5`-element vertex type `V` is isomorphic to
`SimpleGraph.cycleGraph 5`. -/
theorem c5_iso_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 5) (hreg : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 5) := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hdeg0 : (G.neighborFinset v₀).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₀]
  obtain ⟨v₁, v₄, hv₁₄, hN0⟩ := Finset.card_eq_two.mp hdeg0
  have hv₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp (hN0 ▸ by simp)
  have hv₀₄ : G.Adj v₀ v₄ := (G.mem_neighborFinset v₀ v₄).mp (hN0 ▸ by simp)
  have hv₁₀ : v₁ ≠ v₀ := hv₀₁.ne'
  have hv₄₀ : v₄ ≠ v₀ := hv₀₄.ne'
  let R : Finset V := Finset.univ \ {v₀, v₁, v₄}
  have hcard3 : ({v₀, v₁, v₄} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv₁₀.symm, hv₄₀.symm]), Finset.card_pair hv₁₄]
  have hRcard : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hcard3]
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.mp hRcard
  have ha_mem : a ∈ R := hR ▸ by simp
  have hb_mem : b ∈ R := hR ▸ by simp
  have ha_not : a ≠ v₀ ∧ a ≠ v₁ ∧ a ≠ v₄ := by
    have h := (Finset.mem_sdiff.mp ha_mem).2
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  have hb_not : b ≠ v₀ ∧ b ≠ v₁ ∧ b ≠ v₄ := by
    have h := (Finset.mem_sdiff.mp hb_mem).2
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  have hn14 : ¬ G.Adj v₁ v₄ := by
    intro h14
    have hN1 : G.neighborFinset v₁ = {v₀, v₄} := (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hv₀₁.symm
        · exact h14)
      (by rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₁,
        Finset.card_pair hv₄₀.symm])).symm
    have hN4 : G.neighborFinset v₄ = {v₀, v₁} := (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hv₀₄.symm
        · exact h14.symm)
      (by rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₄,
        Finset.card_pair hv₁₀.symm])).symm
    have hNa_sub : G.neighborFinset a ⊆ {b} := by
      intro x hx
      rw [G.mem_neighborFinset] at hx
      have hxa : x ≠ a := hx.ne'
      have hx0 : x ≠ v₀ := fun h ↦ by
        have haN0 : a ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ a).mpr (h ▸ hx.symm)
        rw [hN0] at haN0
        simp [ha_not.2.1, ha_not.2.2] at haN0
      have hx1 : x ≠ v₁ := fun h ↦ by
        have haN1 : a ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ a).mpr (h ▸ hx.symm)
        rw [hN1] at haN1
        simp [ha_not.1, ha_not.2.2] at haN1
      have hx4 : x ≠ v₄ := fun h ↦ by
        have haN4 : a ∈ G.neighborFinset v₄ := (G.mem_neighborFinset v₄ a).mpr (h ▸ hx.symm)
        rw [hN4] at haN4
        simp [ha_not.1, ha_not.2.1] at haN4
      have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hx1, hx4]⟩
      rw [hR] at hxR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
      rcases hxR with rfl | rfl
      · exact absurd rfl hxa
      · exact Finset.mem_singleton_self _
    have hle : (G.neighborFinset a).card ≤ 1 :=
      (Finset.card_le_card hNa_sub).trans (Finset.card_singleton b).le
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq a] at hle
    omega
  have hv₀N1 : v₀ ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ v₀).mpr hv₀₁.symm
  have hcard1e : ((G.neighborFinset v₁).erase v₀).card = 1 := by
    rw [Finset.card_erase_of_mem hv₀N1, G.card_neighborFinset_eq_degree, hreg.degree_eq v₁]
  obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hcard1e
  have hv₂_mem : v₂ ∈ (G.neighborFinset v₁).erase v₀ := hv₂_eq ▸ Finset.mem_singleton_self v₂
  have hv₂₀ : v₂ ≠ v₀ := (Finset.mem_erase.mp hv₂_mem).1
  have hv₁₂ : G.Adj v₁ v₂ := (G.mem_neighborFinset v₁ v₂).mp (Finset.mem_erase.mp hv₂_mem).2
  have hv₂₁ : v₂ ≠ v₁ := hv₁₂.ne'
  have hv₂₄ : v₂ ≠ v₄ := fun h ↦ hn14 (h ▸ hv₁₂)
  have hv₂R : v₂ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₂, by simp [hv₂₀, hv₂₁, hv₂₄]⟩
  have hN1 : G.neighborFinset v₁ = {v₀, v₂} := by
    rw [← Finset.insert_erase hv₀N1, hv₂_eq, Finset.pair_comm]
  have hv₀N4 : v₀ ∈ G.neighborFinset v₄ := (G.mem_neighborFinset v₄ v₀).mpr hv₀₄.symm
  have hcard4e : ((G.neighborFinset v₄).erase v₀).card = 1 := by
    rw [Finset.card_erase_of_mem hv₀N4, G.card_neighborFinset_eq_degree, hreg.degree_eq v₄]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hcard4e
  have hv₃_mem : v₃ ∈ (G.neighborFinset v₄).erase v₀ := hv₃_eq ▸ Finset.mem_singleton_self v₃
  have hv₃₀ : v₃ ≠ v₀ := (Finset.mem_erase.mp hv₃_mem).1
  have hv₄₃ : G.Adj v₄ v₃ := (G.mem_neighborFinset v₄ v₃).mp (Finset.mem_erase.mp hv₃_mem).2
  have hv₃₄ : v₃ ≠ v₄ := hv₄₃.ne'
  have hv₃₁ : v₃ ≠ v₁ := fun h ↦ hn14 (h ▸ hv₄₃).symm
  have hv₃R : v₃ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₃, by simp [hv₃₀, hv₃₁, hv₃₄]⟩
  have hN4 : G.neighborFinset v₄ = {v₀, v₃} := by
    rw [← Finset.insert_erase hv₀N4, hv₃_eq, Finset.pair_comm]
  have hv₂₃ : v₂ ≠ v₃ := by
    intro h23
    have hv₄₂ : G.Adj v₄ v₂ := h23 ▸ hv₄₃
    have hN2 : G.neighborFinset v₂ = {v₁, v₄} := (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hv₁₂.symm
        · exact hv₄₂.symm)
      (by rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₂,
        Finset.card_pair hv₁₄])).symm
    have hc_exists : ∃ c ∈ R, c ≠ v₂ := by
      rw [hR] at hv₂R ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂R
      rcases hv₂R with rfl | rfl
      · exact ⟨b, by simp, hab.symm⟩
      · exact ⟨a, by simp, hab⟩
    obtain ⟨c, hcR, hcv₂⟩ := hc_exists
    have hc_not : c ≠ v₀ ∧ c ≠ v₁ ∧ c ≠ v₄ := by
      have h := (Finset.mem_sdiff.mp hcR).2
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using h
    have hNc_empty : G.neighborFinset c = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false, G.mem_neighborFinset]
      intro hcx
      have hxc : x ≠ c := hcx.ne'
      have hx0 : x ≠ v₀ := fun h ↦ by
        have hcN0 : c ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ c).mpr (h ▸ hcx.symm)
        rw [hN0] at hcN0
        simp [hc_not.2.1, hc_not.2.2] at hcN0
      have hx1 : x ≠ v₁ := fun h ↦ by
        have hcN1 : c ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ c).mpr (h ▸ hcx.symm)
        rw [hN1] at hcN1
        simp [hc_not.1, hcv₂] at hcN1
      have hx4 : x ≠ v₄ := fun h ↦ by
        have hcN4 : c ∈ G.neighborFinset v₄ := (G.mem_neighborFinset v₄ c).mpr (h ▸ hcx.symm)
        rw [hN4] at hcN4
        simp [hc_not.1, h23 ▸ hcv₂] at hcN4
      have hx2 : x ≠ v₂ := fun h ↦ by
        have hcN2 : c ∈ G.neighborFinset v₂ := (G.mem_neighborFinset v₂ c).mpr (h ▸ hcx.symm)
        rw [hN2] at hcN2
        simp [hc_not.2.1, hc_not.2.2] at hcN2
      have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx0, hx1, hx4]⟩
      have hR2 : R = {v₂, c} := by
        rw [hR] at hv₂R hcR ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂R hcR
        rcases hv₂R with rfl | rfl <;> rcases hcR with rfl | rfl
        · exact absurd rfl hcv₂
        · rfl
        · exact Finset.pair_comm _ _
        · exact absurd rfl hcv₂
      rw [hR2] at hxR
      simp [hx2, hxc] at hxR
    have hcardc := G.card_neighborFinset_eq_degree c
    rw [hNc_empty, Finset.card_empty, hreg.degree_eq c] at hcardc
    omega
  have hv₁N2 : v₁ ∈ G.neighborFinset v₂ := (G.mem_neighborFinset v₂ v₁).mpr hv₁₂.symm
  have hcard2e : ((G.neighborFinset v₂).erase v₁).card = 1 := by
    rw [Finset.card_erase_of_mem hv₁N2, G.card_neighborFinset_eq_degree, hreg.degree_eq v₂]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard2e
  have hw_mem : w ∈ (G.neighborFinset v₂).erase v₁ := hw_eq ▸ Finset.mem_singleton_self w
  have hw₁ : w ≠ v₁ := (Finset.mem_erase.mp hw_mem).1
  have hv₂w : G.Adj v₂ w := (G.mem_neighborFinset v₂ w).mp (Finset.mem_erase.mp hw_mem).2
  have hw₂ : w ≠ v₂ := hv₂w.ne'
  have hw₀ : w ≠ v₀ := fun h ↦ by
    have hv₂N0 : v₂ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ v₂).mpr (h ▸ hv₂w.symm)
    rw [hN0] at hv₂N0
    simp [hv₂₁, hv₂₄] at hv₂N0
  have hw₄ : w ≠ v₄ := fun h ↦ by
    have hv₂N4 : v₂ ∈ G.neighborFinset v₄ := (G.mem_neighborFinset v₄ v₂).mpr (h ▸ hv₂w.symm)
    rw [hN4] at hv₂N4
    simp [hv₂₀, hv₂₃] at hv₂N4
  have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw₀, hw₁, hw₄]⟩
  have hR_eq : R = {v₂, v₃} := by
    rw [hR] at hv₂R hv₃R ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂R hv₃R
    rcases hv₂R with rfl | rfl <;> rcases hv₃R with rfl | rfl
    · exact absurd rfl hv₂₃
    · rfl
    · exact Finset.pair_comm _ _
    · exact absurd rfl hv₂₃
  have hw_eq_v3 : w = v₃ := by
    rw [hR_eq] at hwR
    simp only [Finset.mem_insert, Finset.mem_singleton, hw₂, false_or] at hwR
    exact hwR
  have hv₂₃_adj : G.Adj v₂ v₃ := hw_eq_v3 ▸ hv₂w
  let f : Fin 5 → V := fun i ↦ match i with
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hf_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp only [f] at h
    all_goals first
      | rfl
      | exact absurd h hv₁₀.symm
      | exact absurd h hv₂₀.symm
      | exact absurd h hv₃₀.symm
      | exact absurd h hv₄₀.symm
      | exact absurd h hv₁₀
      | exact absurd h hv₂₁.symm
      | exact absurd h hv₃₁.symm
      | exact absurd h hv₁₄
      | exact absurd h hv₂₀
      | exact absurd h hv₂₁
      | exact absurd h hv₂₃
      | exact absurd h hv₂₄
      | exact absurd h hv₃₀
      | exact absurd h hv₃₁
      | exact absurd h hv₂₃.symm
      | exact absurd h hv₃₄
      | exact absurd h hv₄₀
      | exact absurd h hv₁₄.symm
      | exact absurd h hv₂₄.symm
      | exact absurd h hv₃₄.symm
  let e : Fin 5 ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hV]⟩)
  have he_adj : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j → G.Adj (e i) (e j) := by
    intro i j hij
    change (SimpleGraph.cycleGraph 5).Adj i j at hij
    rw [SimpleGraph.cycleGraph_adj] at hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceSub,
      Fin.reduceEq, or_self] at hij <;>
      simp only [e, Equiv.ofBijective_apply, f]
    all_goals first | exact hv₀₁ | exact hv₀₄ | exact hv₀₁.symm | exact hv₁₂ |
      exact hv₁₂.symm | exact hv₂₃_adj | exact hv₂₃_adj.symm | exact hv₄₃.symm |
      exact hv₀₄.symm | exact hv₄₃
  have he_iso : SimpleGraph.cycleGraph 5 ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        have hsub : ((SimpleGraph.cycleGraph 5).neighborFinset i).map e.toEmbedding ⊆
            G.neighborFinset (e i) := by
          intro x hx
          obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hx
          rw [SimpleGraph.mem_neighborFinset] at hj' ⊢
          exact he_adj i j' hj'
        have heq_set : ((SimpleGraph.cycleGraph 5).neighborFinset i).map e.toEmbedding =
            G.neighborFinset (e i) := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_map, G.card_neighborFinset_eq_degree,
            (SimpleGraph.cycleGraph 5).card_neighborFinset_eq_degree,
            SimpleGraph.cycleGraph_degree_three_le, hreg.degree_eq (e i)])
        have hmem : j ∈ (SimpleGraph.cycleGraph 5).neighborFinset i ↔
            e j ∈ G.neighborFinset (e i) := by
          rw [← heq_set, Finset.mem_map]
          exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨j', hj', he⟩ ↦ e.injective he ▸ hj'⟩
        simpa only [SimpleGraph.mem_neighborFinset] using hmem.symm }
  exact ⟨he_iso.symm⟩

/-- Every `srg(5, 2, ℓ, μ)` is isomorphic to `SimpleGraph.cycleGraph 5`. -/
theorem c5_iso_of_isSRGWith {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ μ : ℕ} (hG : G.IsSRGWith 5 2 ℓ μ) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 5) :=
  c5_iso_of_isRegularOfDegree_two G hG.card hG.regular

/-- `SimpleGraph.cycleGraph 5` is vertex-transitive. -/
theorem cycleGraph_five_isVertexTransitive : (SimpleGraph.cycleGraph 5).IsVertexTransitive := by
  rw [SimpleGraph.cycleGraph_eq_circulantGraph 4]
  exact SimpleGraph.circulantGraph_isVertexTransitive {(1 : Fin 5)}

/-- Any two `2`-regular simple graphs of order `5` are isomorphic if and only if they have the
same quantum walk characteristic polynomial. -/
theorem c5_iso_iff_quantumWalkCharPoly_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hV : Fintype.card V = 5) (hW : Fintype.card W = 5)
    (hG : G.IsRegularOfDegree 2) (hG' : G'.IsRegularOfDegree 2) :
    Nonempty (G ≃g G') ↔ quantumWalkCharPoly G = quantumWalkCharPoly G' := by
  obtain ⟨e₁⟩ := c5_iso_of_isRegularOfDegree_two G hV hG
  obtain ⟨e₂⟩ := c5_iso_of_isRegularOfDegree_two G' hW hG'
  exact ⟨fun ⟨e⟩ ↦ Iso.quantumWalkCharPoly_eq e, fun _ ↦ ⟨e₁.trans e₂.symm⟩⟩

/-- Any `2`-regular simple graph `G` on `5` vertices is isomorphic to `SimpleGraph.cycleGraph 5`
if and only if `quantumWalkCharPoly G = quantumWalkCharPoly (SimpleGraph.cycleGraph 5)`. -/
theorem iso_cycleGraph_five_iff_quantumWalkCharPoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 5) (hG : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph 5) ↔
      quantumWalkCharPoly G = quantumWalkCharPoly (SimpleGraph.cycleGraph 5) :=
  c5_iso_iff_quantumWalkCharPoly_eq G (SimpleGraph.cycleGraph 5) hV (Fintype.card_fin 5)
    hG SimpleGraph.isSRGWith_cycleGraph_five.regular

end RemarkTwoFour

end Papers.arxiv_2604_01507
