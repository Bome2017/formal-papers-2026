module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.WorkedExamplesPart1
public import Papers.arxiv_2609_09222.WorkedExamplesPart2
public import Papers.arxiv_2609_09222.ElementaryAbelian

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit-Degree Dimension Sums for Remaining Figure 2 and Grid Examples

This module complements `Papers.arxiv_2609_09222.WorkedExamplesPart2` by explicitly verifying
the `(rational, quadratic, higher, total)` Galois-orbit dimension decompositions from Figure 2
and Appendix A for all remaining non-cyclic and Cartesian-product graphs in `arXiv:2609.09222`:

- Hamming cubes $Q_k$ for all $k \ge 1$, and explicitly $Q_2, Q_3, Q_4, Q_5$:
  `(k + 1, 0, 0, k + 1)`;
- $\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}, S)$: `(7, 0, 0, 7)`;
- $\mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}, S)$: `(2, 4, 0, 6)`;
- $C_4 \,\square\, C_6$: `(9, 0, 0, 9)`;
- $C_5 \,\square\, C_5$: `(2, 4, 0, 6)`.

## Main declarations

- `Papers.arxiv_2609_09222.fig_dim_bars_hamming`: `(k + 1, 0, 0, k + 1)` for all $Q_k$
  ($k \ge 1$).
- `Papers.arxiv_2609_09222.fig_dim_bars_Qk_small`: explicit rows for $Q_2, Q_3, Q_4, Q_5$.
- `Papers.arxiv_2609_09222.fig_dim_bars_Z6Z2`: `(7, 0, 0, 7)` for
  $\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.
- `Papers.arxiv_2609_09222.fig_dim_bars_Z5Z2`: `(2, 4, 0, 6)` for
  $\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.
- `Papers.arxiv_2609_09222.fig_dim_bars_C4_box_C6`: `(9, 0, 0, 9)` for $C_4 \,\square\, C_6$.
- `Papers.arxiv_2609_09222.fig_dim_bars_C5_box_C5`: `(2, 4, 0, 6)` for $C_5 \,\square\, C_5$.
-/

namespace Papers.arxiv_2609_09222

public section

open Polynomial SimpleGraph

private lemma orbitDimSums_of_equiv_fin_rat_dim {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] {m : ℕ}
    (e : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (Fin m → ℚ)) :
    (orbitPartition ℚ G S).card = m ∧
      rationalOrbitDimSum G S = m ∧
      quadraticOrbitDimSum G S = 0 ∧
      higherOrbitDimSum G S = 0 := by
  obtain ⟨hcard, hrat, hquad, hhigh⟩ := orbitDimSums_of_algEquiv hS e
  refine ⟨by simpa using hcard, by rw [hrat]; simp [Module.finrank_self],
    by rw [hquad]; simp [Module.finrank_self], by rw [hhigh]; simp [Module.finrank_self]⟩

private lemma irreducible_quad_odd_coeffs_rat {b c : ℤ}
    (hb : (b : ZMod 2) = 1) (hc : (c : ZMod 2) = 1) :
    Irreducible (X ^ 2 + C (b : ℚ) * X + C (c : ℚ) : ℚ[X]) := by
  let p : ℚ[X] := X ^ 2 + C (b : ℚ) * X + C (c : ℚ)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    have hlt : (C (b : ℚ) * X + C (c : ℚ) : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (C (b : ℚ) * X : ℚ[X]).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
      have h2 : (C (c : ℚ) : ℚ[X]).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; omega
      exact lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) (by omega)
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun r hr ↦ ?_
  change (X ^ 2 + C (b : ℚ) * X + C (c : ℚ) : ℚ[X]).eval r = 0 at hr
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] at hr
  have hq : (r.num : ℚ) ^ 2 + (b : ℚ) * (r.num : ℚ) * (r.den : ℚ) +
      (c : ℚ) * (r.den : ℚ) ^ 2 = 0 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (r.den : ℚ) ^ 2) hr
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [← Rat.num_div_den r] at h1
    field_simp at h1
    linarith
  have hz : r.num ^ 2 + b * r.num * (r.den : ℤ) + c * (r.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hq
  have hz2 : ((r.num : ZMod 2)) ^ 2 + (b : ZMod 2) * (r.num : ZMod 2) * (r.den : ZMod 2) +
      (c : ZMod 2) * (r.den : ZMod 2) ^ 2 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) hz
    simpa [map_add, map_mul, map_pow, map_zero] using h
  rw [hb, hc] at hz2
  have hpair : (r.num : ZMod 2) = 0 ∧ (r.den : ZMod 2) = 0 := by
    generalize (r.num : ZMod 2) = u at hz2
    generalize (r.den : ZMod 2) = v at hz2
    fin_cases u <;> fin_cases v <;> first | exact ⟨rfl, rfl⟩ | exact absurd hz2 (by decide)
  have h2_num : 2 ∣ r.num.natAbs := by
    rw [← ZMod.natCast_eq_zero_iff]
    rcases Int.natAbs_eq r.num with h | h
    · have h0 := hpair.1
      rw [h, Int.cast_natCast] at h0
      exact h0
    · have h0 := hpair.1
      rw [h, Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h0
      exact h0
  have h2_den : 2 ∣ r.den := (ZMod.natCast_eq_zero_iff r.den 2).mp hpair.2
  exact absurd (Nat.dvd_gcd h2_num h2_den) (by rw [r.reduced]; decide)

private lemma orbitDimSums_of_two_quad_factors {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj]
    (e : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])})) :
    (orbitPartition ℚ G S).card = 4 ∧
      rationalOrbitDimSum G S = 2 ∧
      quadraticOrbitDimSum G S = 4 ∧
      higherOrbitDimSum G S = 0 := by
  let p₁ : ℚ[X] := X ^ 2 - X - 1
  let p₂ : ℚ[X] := X ^ 2 + 3 * X + 1
  have hp₁ : p₁ = X ^ 2 + C ((-1 : ℤ) : ℚ) * X + C ((-1 : ℤ) : ℚ) := by
    dsimp [p₁]; rw [map_neg, map_one]; ring
  have hp₂ : p₂ = X ^ 2 + C ((3 : ℤ) : ℚ) * X + C ((1 : ℤ) : ℚ) := by
    dsimp [p₂]; rw [map_ofNat, map_one]
  have hirr₁ : Irreducible p₁ := by
    rw [hp₁]; exact irreducible_quad_odd_coeffs_rat (b := -1) (c := -1) (by decide) (by decide)
  have hirr₂ : Irreducible p₂ := by
    rw [hp₂]; exact irreducible_quad_odd_coeffs_rat (b := 3) (c := 1) (by decide) (by decide)
  have hdeg₁ : p₁.natDegree = 2 := by dsimp [p₁]; compute_degree!
  have hdeg₂ : p₂.natDegree = 2 := by dsimp [p₂]; compute_degree!
  have : Fact (Irreducible p₁) := ⟨hirr₁⟩
  have : Fact (Irreducible p₂) := ⟨hirr₂⟩
  let F : Fin 4 → Type
    | ⟨0, _⟩ => ℚ
    | ⟨1, _⟩ => ℚ
    | ⟨2, _⟩ => ℚ[X] ⧸ Ideal.span {p₁}
    | ⟨3, _⟩ => ℚ[X] ⧸ Ideal.span {p₂}
  let _ : ∀ i : Fin 4, Field (F i) := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => Ideal.Quotient.field (Ideal.span {p₁})
    | ⟨3, _⟩ => Ideal.Quotient.field (Ideal.span {p₂})
  let _ : ∀ i : Fin 4, Algebra ℚ (F i) := fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => inferInstance
  let e' : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (∀ i : Fin 4, F i) :=
    e.trans (fourFactorProdAlgEquiv ℚ (F := F)).symm
  obtain ⟨hcard, hrat, hquad, hhigh⟩ := orbitDimSums_of_algEquiv hS e'
  have hfin_F : ∀ i : Fin 4, Module.finrank ℚ (F i) = match i with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2
    | ⟨0, _⟩ | ⟨1, _⟩ => Module.finrank_self ℚ
    | ⟨2, _⟩ => by
      dsimp [F]
      change Module.finrank ℚ (AdjoinRoot p₁) = 2
      rw [(AdjoinRoot.powerBasis hirr₁.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg₁]
    | ⟨3, _⟩ => by
      dsimp [F]
      change Module.finrank ℚ (AdjoinRoot p₂) = 2
      rw [(AdjoinRoot.powerBasis hirr₂.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg₂]
  refine ⟨by simpa using hcard, by rw [hrat]; simp only [hfin_F]; decide,
    by rw [hquad]; simp only [hfin_F]; decide, by rw [hhigh]; simp only [hfin_F]; decide⟩

/-- Figure 2 and Appendix A general formula
for the Hamming cubes $Q_k$ ($k \ge 1$): $k + 1$ rational orbits, $0$ quadratic or higher orbits,
and total dimension $k + 1$. -/
theorem fig_dim_bars_hamming (k : ℕ) (hk : 1 ≤ k) :
    let S := elemStandardConnectionSet 2 k
    (orbitPartition ℚ (Fin k → ZMod 2) S).card = k + 1 ∧
      rationalOrbitDimSum (Fin k → ZMod 2) S = k + 1 ∧
      quadraticOrbitDimSum (Fin k → ZMod 2) S = 0 ∧
      higherOrbitDimSum (Fin k → ZMod 2) S = 0 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 2)))) = k + 1 := by
  intro S
  have hS : IsSymmetricConnectionSet (S : Set (Fin k → ZMod 2)) :=
    isSymmetricConnectionSet_elemStandardConnectionSet (by decide)
  obtain ⟨⟨e⟩, _⟩ := thm_hamming hk
  obtain ⟨horb, hrat, hquad, hhigh⟩ := orbitDimSums_of_equiv_fin_rat_dim hS e
  have hdim : Module.finrank ℚ
      (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 2)))) = k + 1 := by
    rw [e.toLinearEquiv.finrank_eq]; simp
  exact ⟨horb, hrat, hquad, hhigh, hdim⟩

/-- Figure 2: explicit `(rational, quadratic, higher, total)` bar entries
for Hamming cubes $Q_2, Q_3, Q_4, Q_5$: `(3, 0, 0, 3)`, `(4, 0, 0, 4)`, `(5, 0, 0, 5)`, and
`(6, 0, 0, 6)`. -/
theorem fig_dim_bars_Qk_small :
    (let S₂ := elemStandardConnectionSet 2 2
     rationalOrbitDimSum (Fin 2 → ZMod 2) S₂ = 3 ∧
       quadraticOrbitDimSum (Fin 2 → ZMod 2) S₂ = 0 ∧
       higherOrbitDimSum (Fin 2 → ZMod 2) S₂ = 0 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₂ : Set (Fin 2 → ZMod 2)))) = 3) ∧
    (let S₃ := elemStandardConnectionSet 2 3
     rationalOrbitDimSum (Fin 3 → ZMod 2) S₃ = 4 ∧
       quadraticOrbitDimSum (Fin 3 → ZMod 2) S₃ = 0 ∧
       higherOrbitDimSum (Fin 3 → ZMod 2) S₃ = 0 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₃ : Set (Fin 3 → ZMod 2)))) = 4) ∧
    (let S₄ := elemStandardConnectionSet 2 4
     rationalOrbitDimSum (Fin 4 → ZMod 2) S₄ = 5 ∧
       quadraticOrbitDimSum (Fin 4 → ZMod 2) S₄ = 0 ∧
       higherOrbitDimSum (Fin 4 → ZMod 2) S₄ = 0 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₄ : Set (Fin 4 → ZMod 2)))) = 5) ∧
    (let S₅ := elemStandardConnectionSet 2 5
     rationalOrbitDimSum (Fin 5 → ZMod 2) S₅ = 6 ∧
       quadraticOrbitDimSum (Fin 5 → ZMod 2) S₅ = 0 ∧
       higherOrbitDimSum (Fin 5 → ZMod 2) S₅ = 0 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₅ : Set (Fin 5 → ZMod 2)))) = 6) := by
  have h2 := fig_dim_bars_hamming 2 (by decide)
  have h3 := fig_dim_bars_hamming 3 (by decide)
  have h4 := fig_dim_bars_hamming 4 (by decide)
  have h5 := fig_dim_bars_hamming 5 (by decide)
  exact ⟨⟨h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩,
    ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩,
    ⟨h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2⟩,
    ⟨h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩⟩

/-- Figure 2 and Appendix A entry for
$\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$: `(7, 0, 0, 7)` and $7$ Galois orbits. -/
theorem fig_dim_bars_Z6Z2 :
    let G := ZMod 6 × ZMod 2
    let S : Finset G := {((1 : ZMod 6), (0 : ZMod 2)), ((-1 : ZMod 6), (0 : ZMod 2)),
      ((0 : ZMod 6), (1 : ZMod 2))}
    (orbitPartition ℚ G S).card = 7 ∧
      rationalOrbitDimSum G S = 7 ∧
      quadraticOrbitDimSum G S = 0 ∧
      higherOrbitDimSum G S = 0 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 7 := by
  intro G S
  have hS : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  obtain ⟨⟨e⟩, hfin, _⟩ := example_Z6Z2
  obtain ⟨horb, hrat, hquad, hhigh⟩ := orbitDimSums_of_equiv_fin_rat_dim hS e
  exact ⟨horb, hrat, hquad, hhigh, hfin⟩

/-- Figure 2 and Appendix A entry for
$\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$: `(2, 4, 0, 6)` and $4$ Galois orbits. -/
theorem fig_dim_bars_Z5Z2 :
    let G := ZMod 5 × ZMod 2
    let S : Finset G := {((1 : ZMod 5), (0 : ZMod 2)), ((-1 : ZMod 5), (0 : ZMod 2)),
      ((0 : ZMod 5), (1 : ZMod 2))}
    (orbitPartition ℚ G S).card = 4 ∧
      rationalOrbitDimSum G S = 2 ∧
      quadraticOrbitDimSum G S = 4 ∧
      higherOrbitDimSum G S = 0 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 6 := by
  intro G S
  have hS : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  obtain ⟨⟨e⟩, hfin, _⟩ := example_Z5Z2
  obtain ⟨horb, hrat, hquad, hhigh⟩ := orbitDimSums_of_two_quad_factors hS e
  exact ⟨horb, hrat, hquad, hhigh, hfin⟩

/-- Figure 2 and Appendix A entry for
$C_4 \,\square\, C_6$: `(9, 0, 0, 9)` and $9$ Galois orbits. -/
theorem fig_dim_bars_C4_box_C6 :
    let S₄ : Finset (ZMod 4) := {(1 : ZMod 4), -1}
    let S₆ : Finset (ZMod 6) := {(1 : ZMod 6), -1}
    let S := cartesianConnectionSet S₄ S₆
    (orbitPartition ℚ (ZMod 4 × ZMod 6) S).card = 9 ∧
      rationalOrbitDimSum (ZMod 4 × ZMod 6) S = 9 ∧
      quadraticOrbitDimSum (ZMod 4 × ZMod 6) S = 0 ∧
      higherOrbitDimSum (ZMod 4 × ZMod 6) S = 0 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 6)))) = 9 := by
  intro S₄ S₆ S
  have hS₄ : IsSymmetricConnectionSet (S₄ : Set (ZMod 4)) :=
    isSymmetricConnectionSet_of_finset S₄ (by decide) (by decide)
  have hS₆ : IsSymmetricConnectionSet (S₆ : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S₆ (by decide) (by decide)
  have hS : IsSymmetricConnectionSet (S : Set (ZMod 4 × ZMod 6)) :=
    isSymmetricConnectionSet_cartesianConnectionSet hS₄ hS₆
  obtain ⟨_, _, ⟨e⟩, hfin, _, _⟩ := example_C4_box_C6
  obtain ⟨horb, hrat, hquad, hhigh⟩ := orbitDimSums_of_equiv_fin_rat_dim hS e
  exact ⟨horb, hrat, hquad, hhigh, hfin⟩

/-- Appendix A orbit-degree breakdown for $C_5 \,\square\, C_5$:
`(2, 4, 0, 6)` and $4$ Galois orbits. -/
theorem fig_dim_bars_C5_box_C5 :
    let G := ZMod 5 × ZMod 5
    let S : Finset G := {((1 : ZMod 5), (0 : ZMod 5)), ((-1 : ZMod 5), (0 : ZMod 5)),
      ((0 : ZMod 5), (1 : ZMod 5)), ((0 : ZMod 5), (-1 : ZMod 5))}
    (orbitPartition ℚ G S).card = 4 ∧
      rationalOrbitDimSum G S = 2 ∧
      quadraticOrbitDimSum G S = 4 ∧
      higherOrbitDimSum G S = 0 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 6 := by
  intro G S
  have hS : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  obtain ⟨⟨e⟩, hfin, _⟩ := example_C5_box_C5
  obtain ⟨horb, hrat, hquad, hhigh⟩ := orbitDimSums_of_two_quad_factors hS e
  exact ⟨horb, hrat, hquad, hhigh, hfin⟩

end

end Papers.arxiv_2609_09222
