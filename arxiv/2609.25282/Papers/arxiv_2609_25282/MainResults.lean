module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25282.SporadicExamples

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Main Results: Infinite Family of Intransitive DSRGs with Rank-Six WL-Closure

Formalizes Theorem `\label{thm:main}` (Section 1) and Section 3.5 (`\Gamma_p`, Theorem
`\label{thm:main-infinite-family}`, and infinitude via Dirichlet's theorem) of Štefan Gyürki,
*"An infinite family of intransitive directed strongly regular graphs with rank 6
Weisfeiler--Leman closure"* (`arXiv:2609.25282`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25282.gammaP_isProperDSRGWith`
- `Papers.arxiv_2609_25282.gammaP_isDSRGWith`
- `Papers.arxiv_2609_25282.gammaP_not_isVertexTransitive`
- `Papers.arxiv_2609_25282.gammaP_isAssociationScheme`
- `Papers.arxiv_2609_25282.gammaP_not_isCommAssociationScheme`
- `Papers.arxiv_2609_25282.gammaP_coherentClosure_eq`
- `Papers.arxiv_2609_25282.gammaP_wlRank_eq_six`
- `Papers.arxiv_2609_25282.gammaP_not_isSchurianScheme`
- `Papers.arxiv_2609_25282.thm_main_infinite_family`
- `Papers.arxiv_2609_25282.exists_prime_mod_eight_eq_five_gt`
- `Papers.arxiv_2609_25282.infinitely_many_intransitive_dsrg_wlRank_six`
- `Papers.arxiv_2609_25282.thm_main`
- `Papers.arxiv_2609_25282.thm_main_nonvacuous_witness`

## Source correspondence

- `MScript35.tex` (`arXiv:2609.25282`):
  - Theorem `\label{thm:main}` (lines 84--95): `thm_main`,
    `infinitely_many_intransitive_dsrg_wlRank_six`.
  - Section 3.5 & Theorem `\label{thm:main-infinite-family}` (lines 534--569):
    `thm_main_infinite_family`, `exists_prime_mod_eight_eq_five_gt`.
-/

public section

namespace Papers.arxiv_2609_25282

open AssociationScheme Digraph

/-! ### 1. The Doubled Szekeres Digraph `Γ_p` and Theorem `thm:main-infinite-family` -/

/-- For every prime `p ≡ 5 (mod 8)`, `Γ_p` is a proper DSRG with parameters
`(4p + 2, 2p, p, p - 1, p)`. -/
theorem gammaP_isProperDSRGWith (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (gammaP p).IsProperDSRGWith (4 * p + 2) (2 * p) p (p - 1) p := by
  have hdrt := isDoublyRegularTournament_szekeresTournament p hp8
  have h := isProperDSRGWith_paperDoublingDigraph hdrt
  have h1 : 8 * ((p - 1) / 2) + 6 = 4 * p + 2 := by omega
  have h2 : 4 * ((p - 1) / 2) + 2 = 2 * p := by omega
  have h3 : 2 * ((p - 1) / 2) + 1 = p := by omega
  have h4 : 2 * ((p - 1) / 2) = p - 1 := by omega
  rwa [h1, h2, h3, h4] at h

/-- For every prime `p ≡ 5 (mod 8)`, `Γ_p` is a DSRG with parameters
`(4p + 2, 2p, p, p - 1, p)`. -/
theorem gammaP_isDSRGWith (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (gammaP p).IsDSRGWith (4 * p + 2) (2 * p) p (p - 1) p :=
  (gammaP_isProperDSRGWith p hp8).isDSRGWith

/-- For every prime `p ≡ 5 (mod 8)` with `p ≥ 13`, `Γ_p` is intransitive. -/
theorem gammaP_not_isVertexTransitive (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hp13 : 13 ≤ p) : ¬ (gammaP p).IsVertexTransitive :=
  not_isVertexTransitive_paperDoublingDigraph (isDoublyRegularTournament_szekeresTournament p hp8)
    (not_isVertexTransitive_szekeresTournament p hp8 hp13)

/-- For every prime `p ≡ 5 (mod 8)`, `X(S_p)` is a homogeneous association scheme of rank `6`. -/
theorem gammaP_isAssociationScheme (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    IsAssociationScheme (0 : Fin 6) (gammaPScheme p) :=
  isAssociationScheme_schemeMatrix (isDoublyRegularTournament_szekeresTournament p hp8)

/-- For every prime `p ≡ 5 (mod 8)`, `X(S_p)` is noncommutative. -/
theorem gammaP_not_isCommAssociationScheme (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ¬ IsCommAssociationScheme (0 : Fin 6) (gammaPScheme p) :=
  not_isCommAssociationScheme_schemeMatrix (isDoublyRegularTournament_szekeresTournament p hp8)

/-- For every prime `p ≡ 5 (mod 8)`, the coherent closure of `{(gammaP p).adjMatrix ℂ}` equals
the Bose--Mesner coherent algebra of `X(S_p)`. -/
theorem gammaP_coherentClosure_eq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    coherentClosure {(gammaP p).adjMatrix ℂ} =
      (gammaP_isAssociationScheme p hp8).boseMesnerCoherentAlgebra :=
  coherentClosure_paperDoublingDigraph_eq (isDoublyRegularTournament_szekeresTournament p hp8)

/-- For every prime `p ≡ 5 (mod 8)`, the Weisfeiler--Leman rank of `Γ_p` equals `6`. -/
theorem gammaP_wlRank_eq_six (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (gammaP p).wlRank = 6 :=
  wlRank_paperDoublingDigraph_eq_six (isDoublyRegularTournament_szekeresTournament p hp8)

/-- For every prime `p ≡ 5 (mod 8)` with `p ≥ 13`, `X(S_p)` is non-Schurian. -/
theorem gammaP_not_isSchurianScheme (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hp13 : 13 ≤ p) : ¬ IsSchurianScheme (gammaPScheme p) :=
  not_isSchurianScheme_schemeMatrix (isDoublyRegularTournament_szekeresTournament p hp8)
    (not_isVertexTransitive_szekeresTournament p hp8 hp13)

/-- **Theorem `thm:main-infinite-family` (`MScript35.tex` lines 543--552)**:
for every prime `p ≡ 5 (mod 8)` with `p ≥ 13`, `Γ_p` is an intransitive proper DSRG with
parameters `(4p + 2, 2p, p, p - 1, p)` whose Weisfeiler--Leman closure is the homogeneous
noncommutative non-Schurian association scheme `X(S_p)` of rank `6` (attaining the minimum
possible rank `6` for any association scheme admitting a proper DSRG merging). -/
theorem thm_main_infinite_family (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (hp13 : 13 ≤ p) :
    (gammaP p).IsProperDSRGWith (4 * p + 2) (2 * p) p (p - 1) p ∧
      ¬ (gammaP p).IsVertexTransitive ∧
      IsAssociationScheme (0 : Fin 6) (gammaPScheme p) ∧
      ¬ IsCommAssociationScheme (0 : Fin 6) (gammaPScheme p) ∧
      coherentClosure {(gammaP p).adjMatrix ℂ} =
        (gammaP_isAssociationScheme p hp8).boseMesnerCoherentAlgebra ∧
      (gammaP p).wlRank = 6 ∧
      ¬ IsSchurianScheme (gammaPScheme p) :=
  ⟨gammaP_isProperDSRGWith p hp8,
    gammaP_not_isVertexTransitive p hp8 hp13,
    gammaP_isAssociationScheme p hp8,
    gammaP_not_isCommAssociationScheme p hp8,
    gammaP_coherentClosure_eq p hp8,
    gammaP_wlRank_eq_six p hp8,
    gammaP_not_isSchurianScheme p hp8 hp13⟩

/-! ### 2. Infinitude via Dirichlet's Theorem and Theorem `thm:main` -/

/-- By Dirichlet's theorem on primes in arithmetic progressions, for every `N : ℕ` there exists a
prime `p > N` with `p ≡ 5 (mod 8)` and `13 ≤ p`. -/
theorem exists_prime_mod_eight_eq_five_gt (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ 13 ≤ p ∧ N < p := by
  have hunit : IsUnit (5 : ZMod 8) := by
    refine isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  obtain ⟨p, hpgt, hpPrime, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := (5 : ZMod 8)) hunit (max N 12)
  have hp8 : p % 8 = 5 := by
    have hval := congrArg ZMod.val hpmod
    simpa [ZMod.val_natCast, show (5 : ZMod 8).val = 5 from rfl] using hval
  exact ⟨p, hpPrime, hp8, by omega, by omega⟩

/-- **Infinitude consequence of Theorem `thm:main` and Theorem `thm:main-infinite-family`
(`MScript35.tex` lines 90--95, 549--565)**: for every `N : ℕ`, there exists a prime `p ≡ 5 (mod 8)`
with `p ≥ 13` and vertex count `4p + 2 > N` such that `Γ_p` is an intransitive proper DSRG with
parameters `(4p + 2, 2p, p, p - 1, p)` whose WL-closure is a homogeneous noncommutative
non-Schurian association scheme of rank `6`. -/
theorem infinitely_many_intransitive_dsrg_wlRank_six (N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (hp8 : p % 8 = 5), 13 ≤ p ∧ N < 4 * p + 2 ∧
      (gammaP p).IsProperDSRGWith (4 * p + 2) (2 * p) p (p - 1) p ∧
      ¬ (gammaP p).IsVertexTransitive ∧
      IsAssociationScheme (0 : Fin 6) (gammaPScheme p) ∧
      ¬ IsCommAssociationScheme (0 : Fin 6) (gammaPScheme p) ∧
      coherentClosure {(gammaP p).adjMatrix ℂ} =
        (gammaP_isAssociationScheme p hp8).boseMesnerCoherentAlgebra ∧
      (gammaP p).wlRank = 6 ∧
      ¬ IsSchurianScheme (gammaPScheme p) := by
  obtain ⟨p, hpPrime, hp8, hp13, hpN⟩ := exists_prime_mod_eight_eq_five_gt N
  have : Fact p.Prime := ⟨hpPrime⟩
  have hmain := thm_main_infinite_family p hp8 hp13
  exact ⟨p, ⟨hpPrime⟩, hp8, hp13, by omega, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1,
    hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2⟩

/-- **Theorem `thm:main` (`MScript35.tex` lines 84--93)**: for every prime `p ≡ 5 (mod 8)` with
`p ≥ 13`, there exists a finite vertex type `W` and an intransitive proper DSRG `Γ : Digraph W`
with parameters `(4p + 2, 2p, p, p - 1, p)` whose Weisfeiler--Leman closure is a homogeneous
noncommutative association scheme of rank `6` (attaining the minimum possible rank `6` for any
association scheme admitting a proper DSRG merging). -/
theorem thm_main (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 5) (hp13 : 13 ≤ p) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (Γ : Digraph W)
      (R : Fin 6 → Matrix W W ℂ) (hR : IsAssociationScheme (0 : Fin 6) R),
      Γ.IsProperDSRGWith (4 * p + 2) (2 * p) p (p - 1) p ∧
      ¬ Γ.IsVertexTransitive ∧
      ¬ IsCommAssociationScheme (0 : Fin 6) R ∧
      coherentClosure {Γ.adjMatrix ℂ} = hR.boseMesnerCoherentAlgebra ∧
      Γ.wlRank = 6 ∧
      ¬ IsSchurianScheme R := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨SzekeresVertex p × Fin 2, inferInstance, inferInstance, gammaP p, gammaPScheme p,
    gammaP_isAssociationScheme p hp8, ?_⟩
  have hmain := thm_main_infinite_family p hp8 hp13
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2⟩

/-- Unconditional non-vacuity witness for `thm_main`: `p = 13` satisfies `Nat.Prime 13`,
`13 % 8 = 5`, and `13 ≤ 13`, yielding a concrete `54`-vertex intransitive proper DSRG
`(54, 26, 13, 12, 13)` with rank-`6` noncommutative non-Schurian WL-closure. -/
theorem thm_main_nonvacuous_witness :
    Nat.Prime 13 ∧ 13 % 8 = 5 ∧ 13 ≤ 13 ∧
      (gammaP 13).IsProperDSRGWith 54 26 13 12 13 ∧
      ¬ (gammaP 13).IsVertexTransitive ∧
      (gammaP 13).wlRank = 6 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨by decide, by decide, by decide, gammaP_isProperDSRGWith 13 (by decide),
    gammaP_not_isVertexTransitive 13 (by decide) (by decide), gammaP_wlRank_eq_six 13 (by decide)⟩

end Papers.arxiv_2609_25282
