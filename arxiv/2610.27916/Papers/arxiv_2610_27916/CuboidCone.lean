module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha
   Asloob Qureshi, "On the Fluctuations of Associated Primes and Depths of Powers of Monomial
   Ideals", arXiv:2610.27916, https://arxiv.org/abs/2610.27916. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27916.Defs

import Mathlib.Tactic.FinCases

/-!
# The Cuboid Ideal `Q₁₀`, Minimal Primes, Rational Cone Hilbert Basis, and Symbolic Powers

This module formalizes the minimal prime decomposition, rational cone Hilbert basis, and symbolic
power formula for the edge ideal `I(Q₁₀)` in `K[a, b, c, d, e, f, g, h, z, w]` (indexed by
`Fin 10`) from Section 4 and Appendix A of *On the Fluctuations of Associated Primes and Depths of
Powers of Monomial Ideals* (`arXiv:2610.27916`), proved under standard Lean axioms without external
computer algebra.

## Main declarations

- `Papers.arxiv_2610_27916.cuboidGenSupport`, `Papers.arxiv_2610_27916.cuboidGenExp`,
  `Papers.arxiv_2610_27916.cuboidQ10`, `Papers.arxiv_2610_27916.cuboidMinSupport`,
  `Papers.arxiv_2610_27916.cuboidUExp`, `Papers.arxiv_2610_27916.cuboidU`,
  `Papers.arxiv_2610_27916.InCuboidCone`, `Papers.arxiv_2610_27916.IsCuboidConeIrreducible`
- `Papers.arxiv_2610_27916.isSquarefreeMonomialIdeal_cuboidQ10`,
  `Papers.arxiv_2610_27916.isMonomialIdeal_cuboidQ10`,
  `Papers.arxiv_2610_27916.cuboidQ10_ne_top`, `Papers.arxiv_2610_27916.minimalPrimes_cuboidQ10`,
  `Papers.arxiv_2610_27916.monomial_one_mem_minimalSymbolicPow_cuboidQ10_iff`
- `Papers.arxiv_2610_27916.cuboidCone_hilbertBasis`,
  `Papers.arxiv_2610_27916.inCuboidCone_iff_exists_decomp`,
  `Papers.arxiv_2610_27916.isCuboidConeIrreducible_iff`,
  `Papers.arxiv_2610_27916.minimalSymbolicPow_cuboidQ10`

## Source correspondence

Cites `MANUSCRIPT-CNQ.tex` (`arXiv:2610.27916`):
- Section 4 (lines 983–1039): `cuboidGenSupport`, `cuboidQ10`, `cuboidMinSupport`,
  `minimalPrimes_cuboidQ10`.
- Section 4 (lines 1041–1083) and Appendix A (lines 1155–1262): `InCuboidCone`,
  `monomial_one_mem_minimalSymbolicPow_cuboidQ10_iff`, `cuboidU`, `cuboidCone_hilbertBasis`,
  `isCuboidConeIrreducible_iff`.
- Section 4 (, lines 1083–1091): `minimalSymbolicPow_cuboidQ10`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27916

open MvPolynomial

/-! ### 1. Core Definitions for the Cuboid `Q₁₀` -/

section CoreDefs

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Fin 10 →₀ ℕ) (j : Fin 10) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma support_monomial_one {K : Type*} [CommSemiring K] [Nontrivial K] (α : Fin 10 →₀ ℕ) :
    (monomial α (1 : K)).support = {α} := by
  classical
  rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]

/-- The 16 row supports `g₁, …, g₁₆` of the incidence matrix of `Q₁₀`, where `Fin 10` indexes
`(a, b, c, d, e, f, g, h, z, w) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9)`. -/
def cuboidGenSupport (i : Fin 16) : Finset (Fin 10) :=
  match i.1 with
  | 0 => {1, 3, 5, 7, 8} | 1 => {0, 3, 5, 7, 8} | 2 => {0, 2, 5, 7, 8} | 3 => {0, 2, 4, 7, 8}
  | 4 => {0, 2, 4, 6, 8} | 5 => {1, 2, 4, 6, 8} | 6 => {1, 3, 4, 6, 8} | 7 => {1, 3, 5, 6, 8}
  | 8 => {1, 3, 4, 7, 9} | 9 => {1, 2, 5, 7, 9} | 10 => {1, 2, 5, 6, 9} | 11 => {1, 2, 4, 7, 9}
  | 12 => {0, 3, 5, 6, 9} | 13 => {0, 3, 4, 7, 9} | 14 => {0, 3, 4, 6, 9} | _ => {0, 2, 5, 6, 9}

lemma cuboidGenSupport_def (i : Fin 16) :
    cuboidGenSupport i = match i.1 with
    | 0 => {1, 3, 5, 7, 8} | 1 => {0, 3, 5, 7, 8} | 2 => {0, 2, 5, 7, 8} | 3 => {0, 2, 4, 7, 8}
    | 4 => {0, 2, 4, 6, 8} | 5 => {1, 2, 4, 6, 8} | 6 => {1, 3, 4, 6, 8} | 7 => {1, 3, 5, 6, 8}
    | 8 => {1, 3, 4, 7, 9} | 9 => {1, 2, 5, 7, 9} | 10 => {1, 2, 5, 6, 9} | 11 => {1, 2, 4, 7, 9}
    | 12 => {0, 3, 5, 6, 9} | 13 => {0, 3, 4, 7, 9} | 14 => {0, 3, 4, 6, 9}
    | _ => {0, 2, 5, 6, 9} := by rfl

/-- The `{0, 1}`-exponent vector `γ_i ∈ ℕ¹⁰` of the `i`-th generator `g_i` of `Q₁₀`. -/
noncomputable def cuboidGenExp (i : Fin 16) : Fin 10 →₀ ℕ :=
  (cuboidGenSupport i).sum fun j ↦ Finsupp.single j 1

lemma cuboidGenExp_def (i : Fin 16) :
    cuboidGenExp i = (cuboidGenSupport i).sum fun j ↦ Finsupp.single j 1 := by rfl

@[simp]
lemma cuboidGenExp_apply (i : Fin 16) (j : Fin 10) :
    cuboidGenExp i j = if j ∈ cuboidGenSupport i then 1 else 0 := by
  rw [cuboidGenExp_def, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

lemma squarefreeMonomial_cuboidGenSupport (K : Type*) [CommSemiring K] (i : Fin 16) :
    squarefreeMonomial K (cuboidGenSupport i) = monomial (cuboidGenExp i) (1 : K) := by
  rw [squarefreeMonomial_eq_monomial, cuboidGenExp_def]

lemma cuboidGenExp_le_iff {i : Fin 16} {α : Fin 10 →₀ ℕ} :
    cuboidGenExp i ≤ α ↔ ∀ j ∈ cuboidGenSupport i, 1 ≤ α j := by
  refine ⟨fun h j hj ↦ by simpa [hj] using h j, fun h j ↦ ?_⟩
  rw [cuboidGenExp_apply]; split_ifs with hj
  · exact h j hj
  · exact Nat.zero_le _

/-- The edge ideal `I(Q₁₀) ⊂ K[a, b, c, d, e, f, g, h, z, w]` generated by the 16 squarefree
degree-5 monomials corresponding to the rows of the incidence matrix of `Q₁₀`. -/
noncomputable def cuboidQ10 (K : Type*) [CommSemiring K] : Ideal (MvPolynomial (Fin 10) K) :=
  Ideal.span (Set.range fun i : Fin 16 ↦ squarefreeMonomial K (cuboidGenSupport i))

lemma cuboidQ10_def (K : Type*) [CommSemiring K] :
    cuboidQ10 K =
      Ideal.span (Set.range fun i : Fin 16 ↦ squarefreeMonomial K (cuboidGenSupport i)) := by rfl

lemma cuboidQ10_eq_span_monomial (K : Type*) [CommSemiring K] :
    cuboidQ10 K =
      Ideal.span ((fun α : Fin 10 →₀ ℕ ↦ monomial α (1 : K)) '' Set.range cuboidGenExp) := by
  rw [cuboidQ10_def]; congr 1; ext f; simp [squarefreeMonomial_cuboidGenSupport]

lemma monomial_cuboidGenExp_mem_cuboidQ10 (K : Type*) [CommSemiring K] (i : Fin 16) :
    monomial (cuboidGenExp i) (1 : K) ∈ cuboidQ10 K := by
  rw [cuboidQ10_def, ← squarefreeMonomial_cuboidGenSupport]; exact Ideal.subset_span ⟨i, rfl⟩

/-- The 21 supports of the minimal primes of `I(Q₁₀)` (`\mathcal{F}`): the 5 complementary pairs
`ab, cd, ef, gh, zw` followed by the 16 four-element supports. -/
def cuboidMinSupport (r : Fin 21) : Finset (Fin 10) :=
  match r.1 with
  | 0 => {0, 1} | 1 => {2, 3} | 2 => {4, 5} | 3 => {6, 7} | 4 => {8, 9}
  | 5 => {0, 2, 4, 8} | 6 => {1, 3, 5, 8} | 7 => {1, 3, 6, 8} | 8 => {1, 4, 6, 8}
  | 9 => {2, 4, 6, 8} | 10 => {0, 2, 7, 8} | 11 => {0, 5, 7, 8} | 12 => {3, 5, 7, 8}
  | 13 => {0, 3, 4, 9} | 14 => {1, 2, 5, 9} | 15 => {0, 3, 6, 9} | 16 => {0, 5, 6, 9}
  | 17 => {2, 5, 6, 9} | 18 => {1, 2, 7, 9} | 19 => {1, 4, 7, 9} | _ => {3, 4, 7, 9}

lemma cuboidMinSupport_def (r : Fin 21) :
    cuboidMinSupport r = match r.1 with
    | 0 => {0, 1} | 1 => {2, 3} | 2 => {4, 5} | 3 => {6, 7} | 4 => {8, 9}
    | 5 => {0, 2, 4, 8} | 6 => {1, 3, 5, 8} | 7 => {1, 3, 6, 8} | 8 => {1, 4, 6, 8}
    | 9 => {2, 4, 6, 8} | 10 => {0, 2, 7, 8} | 11 => {0, 5, 7, 8} | 12 => {3, 5, 7, 8}
    | 13 => {0, 3, 4, 9} | 14 => {1, 2, 5, 9} | 15 => {0, 3, 6, 9} | 16 => {0, 5, 6, 9}
    | 17 => {2, 5, 6, 9} | 18 => {1, 2, 7, 9} | 19 => {1, 4, 7, 9}
    | _ => {3, 4, 7, 9} := by rfl

/-- The all-ones exponent vector `(1, …, 1) : Fin 10 →₀ ℕ` corresponding to `u = abcdefghzw`. -/
noncomputable def cuboidUExp : Fin 10 →₀ ℕ :=
  Finset.univ.sum fun j : Fin 10 ↦ Finsupp.single j 1

lemma cuboidUExp_def :
    cuboidUExp = Finset.univ.sum fun j : Fin 10 ↦ Finsupp.single j 1 := by rfl

@[simp]
lemma cuboidUExp_apply (j : Fin 10) : cuboidUExp j = 1 := by
  rw [cuboidUExp_def, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The monomial `u = abcdefghzw` in `MvPolynomial (Fin 10) K`. -/
noncomputable def cuboidU (K : Type*) [CommSemiring K] : MvPolynomial (Fin 10) K :=
  monomial cuboidUExp (1 : K)

lemma cuboidU_def (K : Type*) [CommSemiring K] :
    cuboidU K = monomial cuboidUExp (1 : K) := by rfl

lemma cuboidU_eq_squarefreeMonomial (K : Type*) [CommSemiring K] :
    cuboidU K = squarefreeMonomial K (Finset.univ : Finset (Fin 10)) := by
  rw [cuboidU_def, squarefreeMonomial_eq_monomial, cuboidUExp_def]

lemma cuboidU_pow (K : Type*) [CommSemiring K] (m : ℕ) :
    cuboidU K ^ m = monomial (m • cuboidUExp) (1 : K) := by
  induction m with
  | zero => rw [pow_zero, zero_smul, monomial_zero', map_one]
  | succ m ih => rw [pow_succ, ih, cuboidU_def, monomial_mul_monomial, mul_one, add_smul, one_smul]

/-- Membership of `(α, k) ∈ ℕ¹⁰ × ℕ` in the rational cone `C` defining the symbolic Rees algebra
of `I(Q₁₀)`: `∑_{i ∈ F} α_i ≥ k` for every `F ∈ \mathcal{F}`. -/
def InCuboidCone (α : Fin 10 →₀ ℕ) (k : ℕ) : Prop :=
  ∀ r : Fin 21, k ≤ ∑ i ∈ cuboidMinSupport r, α i

lemma inCuboidCone_def (α : Fin 10 →₀ ℕ) (k : ℕ) :
    InCuboidCone α k = (∀ r : Fin 21, k ≤ ∑ i ∈ cuboidMinSupport r, α i) := by rfl

@[simp]
lemma inCuboidCone_iff (α : Fin 10 →₀ ℕ) (k : ℕ) :
    InCuboidCone α k ↔ ∀ r : Fin 21, k ≤ ∑ i ∈ cuboidMinSupport r, α i := by rfl

/-- Irreducibility of an integral cone point `(α, k) ∈ C ∩ ℕ¹¹` (i.e., membership in the unique
minimal Hilbert basis of the pointed affine monoid `C ∩ ℕ¹¹`). -/
def IsCuboidConeIrreducible (α : Fin 10 →₀ ℕ) (k : ℕ) : Prop :=
  InCuboidCone α k ∧ (α ≠ 0 ∨ k ≠ 0) ∧
    ∀ α₁ α₂ : Fin 10 →₀ ℕ, ∀ k₁ k₂ : ℕ,
      InCuboidCone α₁ k₁ → InCuboidCone α₂ k₂ → α = α₁ + α₂ → k = k₁ + k₂ →
        (α₁ = 0 ∧ k₁ = 0) ∨ (α₂ = 0 ∧ k₂ = 0)

lemma isCuboidConeIrreducible_def (α : Fin 10 →₀ ℕ) (k : ℕ) :
    IsCuboidConeIrreducible α k =
      (InCuboidCone α k ∧ (α ≠ 0 ∨ k ≠ 0) ∧
        ∀ α₁ α₂ : Fin 10 →₀ ℕ, ∀ k₁ k₂ : ℕ,
          InCuboidCone α₁ k₁ → InCuboidCone α₂ k₂ → α = α₁ + α₂ → k = k₁ + k₂ →
            (α₁ = 0 ∧ k₁ = 0) ∨ (α₂ = 0 ∧ k₂ = 0)) := by rfl

theorem isSquarefreeMonomialIdeal_cuboidQ10 (K : Type*) [CommSemiring K] :
    IsSquarefreeMonomialIdeal (cuboidQ10 K) := by
  rw [isSquarefreeMonomialIdeal_iff]
  exact ⟨Set.range cuboidGenSupport, by rw [cuboidQ10_def]; congr 1; ext f; simp⟩

theorem isMonomialIdeal_cuboidQ10 (K : Type*) [CommSemiring K] :
    IsMonomialIdeal (cuboidQ10 K) :=
  (isSquarefreeMonomialIdeal_cuboidQ10 K).isMonomialIdeal

private lemma cuboidGenSupport_nonempty : ∀ i : Fin 16, (cuboidGenSupport i).Nonempty := by decide

theorem cuboidQ10_ne_top (K : Type*) [CommSemiring K] [Nontrivial K] :
    cuboidQ10 K ≠ ⊤ := by
  intro htop
  have hle : cuboidQ10 K ≤ coordVarIdeal K (Set.univ : Set (Fin 10)) := by
    rw [cuboidQ10_eq_span_monomial, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_coordVarIdeal_iff]
    intro m hm; rw [support_monomial_one, Finset.mem_singleton] at hm; subst hm
    obtain ⟨j, hj⟩ := cuboidGenSupport_nonempty i
    exact ⟨j, Set.mem_univ j, by simp [hj]⟩
  have h1 := ((mem_coordVarIdeal_iff K).mp
    ((htop ▸ hle) (Submodule.mem_top : (1 : MvPolynomial (Fin 10) K) ∈ ⊤))) 0 (by
    rw [support_one]
    exact Finset.mem_singleton_self 0)
  obtain ⟨_, _, hj⟩ := h1; exact hj rfl

end CoreDefs

/-! ### 2. Minimal Primes of `Q₁₀` and Symbolic Power Monomial Membership -/

section MinimalPrimes

private lemma cuboidMinSupport_hits_p :
    ∀ p : Fin 5, ∀ t : Fin 16,
      (cuboidGenSupport t ∩ cuboidMinSupport ⟨p.1, by omega⟩).Nonempty := by decide
private lemma cuboidMinSupport_hits_z :
    ∀ s : Fin 8, ∀ t : Fin 16,
      (cuboidGenSupport t ∩ cuboidMinSupport ⟨s.1 + 5, by omega⟩).Nonempty := by decide
private lemma cuboidMinSupport_hits_w :
    ∀ s : Fin 8, ∀ t : Fin 16,
      (cuboidGenSupport t ∩ cuboidMinSupport ⟨s.1 + 13, by omega⟩).Nonempty := by decide

private lemma cuboidMinSupport_hits (r : Fin 21) (i : Fin 16) :
    (cuboidGenSupport i ∩ cuboidMinSupport r).Nonempty := by
  by_cases h1 : r.1 < 5
  · exact cuboidMinSupport_hits_p ⟨r.1, h1⟩ i
  · by_cases h2 : r.1 < 13
    · have hr : r = ⟨(r.1 - 5) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; exact cuboidMinSupport_hits_z ⟨r.1 - 5, by omega⟩ i
    · have hr : r = ⟨(r.1 - 13) + 13, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; exact cuboidMinSupport_hits_w ⟨r.1 - 13, by omega⟩ i

private lemma cuboidMinSupport_min_p :
    ∀ p : Fin 5, ∀ x ∈ cuboidMinSupport ⟨p.1, by omega⟩,
      ∃ i : Fin 16,
        ¬ (cuboidGenSupport i ∩ (cuboidMinSupport ⟨p.1, by omega⟩).erase x).Nonempty := by decide
private lemma cuboidMinSupport_min_z :
    ∀ s : Fin 8, ∀ x ∈ cuboidMinSupport ⟨s.1 + 5, by omega⟩,
      ∃ i : Fin 16,
        ¬ (cuboidGenSupport i ∩ (cuboidMinSupport ⟨s.1 + 5, by omega⟩).erase x).Nonempty := by
  decide
private lemma cuboidMinSupport_min_w :
    ∀ s : Fin 8, ∀ x ∈ cuboidMinSupport ⟨s.1 + 13, by omega⟩,
      ∃ i : Fin 16,
        ¬ (cuboidGenSupport i ∩ (cuboidMinSupport ⟨s.1 + 13, by omega⟩).erase x).Nonempty := by
  decide

private lemma cuboidMinSupport_minimal (r : Fin 21) :
    ∀ x ∈ cuboidMinSupport r,
      ∃ i : Fin 16, ¬ (cuboidGenSupport i ∩ (cuboidMinSupport r).erase x).Nonempty := by
  by_cases h1 : r.1 < 5
  · exact cuboidMinSupport_min_p ⟨r.1, h1⟩
  · by_cases h2 : r.1 < 13
    · have hr : r = ⟨(r.1 - 5) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; exact cuboidMinSupport_min_z ⟨r.1 - 5, by omega⟩
    · have hr : r = ⟨(r.1 - 13) + 13, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr]; exact cuboidMinSupport_min_w ⟨r.1 - 13, by omega⟩

/-- Encode a pair-free subset of `Fin 10` (containing at most one element of each complementary
pair `{2p, 2p+1}`) by five ternary choices `c0, c1, c2, c3, c4 : Fin 3`. -/
private def pairFreeSet (c0 c1 c2 c3 c4 : Fin 3) : Finset (Fin 10) :=
  let pick (p : Fin 5) : Fin 3 :=
    match p.1 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4
  Finset.univ.filter fun x : Fin 10 ↦
    (pick ⟨x.1 / 2, by omega⟩ = 1 ∧ x.1 % 2 = 0) ∨
    (pick ⟨x.1 / 2, by omega⟩ = 2 ∧ x.1 % 2 = 1)

private lemma pairFree_hits_0 :
    ∀ c0 c1 c2 c3 : Fin 3,
      (∀ i : Fin 16, (cuboidGenSupport i ∩ pairFreeSet c0 c1 c2 c3 0).Nonempty) →
      ∃ r : Fin 16, cuboidMinSupport ⟨r.1 + 5, by omega⟩ ⊆ pairFreeSet c0 c1 c2 c3 0 := by decide
private lemma pairFree_hits_1 :
    ∀ c0 c1 c2 c3 : Fin 3,
      (∀ i : Fin 16, (cuboidGenSupport i ∩ pairFreeSet c0 c1 c2 c3 1).Nonempty) →
      ∃ r : Fin 16, cuboidMinSupport ⟨r.1 + 5, by omega⟩ ⊆ pairFreeSet c0 c1 c2 c3 1 := by decide
private lemma pairFree_hits_2 :
    ∀ c0 c1 c2 c3 : Fin 3,
      (∀ i : Fin 16, (cuboidGenSupport i ∩ pairFreeSet c0 c1 c2 c3 2).Nonempty) →
      ∃ r : Fin 16, cuboidMinSupport ⟨r.1 + 5, by omega⟩ ⊆ pairFreeSet c0 c1 c2 c3 2 := by decide

private lemma exists_cuboidMinSupport_subset_of_hits (S : Finset (Fin 10))
    (hS : ∀ i : Fin 16, (cuboidGenSupport i ∩ S).Nonempty) :
    ∃ r : Fin 21, cuboidMinSupport r ⊆ S := by
  by_cases hp : ∃ p : Fin 5, cuboidMinSupport ⟨p.1, by omega⟩ ⊆ S
  · obtain ⟨p, hp⟩ := hp; exact ⟨⟨p.1, by omega⟩, hp⟩
  · push Not at hp
    have hmiss : ∀ p : Fin 5,
        ¬ ((⟨2 * p.1, by omega⟩ : Fin 10) ∈ S ∧ (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ∈ S) := by
      intro p ⟨h0, h1⟩; apply hp p
      fin_cases p <;> intro x hx <;>
        simp only [cuboidMinSupport, Finset.mem_insert, Finset.mem_singleton] at hx <;>
        rcases hx with rfl | rfl <;> assumption
    let c : Fin 5 → Fin 3 := fun p ↦
      if (⟨2 * p.1, by omega⟩ : Fin 10) ∈ S then 1
      else if (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ∈ S then 2
      else 0
    have hSeq : S = pairFreeSet (c 0) (c 1) (c 2) (c 3) (c 4) := by
      ext x
      have hpick :
          (match (⟨x.1 / 2, by omega⟩ : Fin 5).1 with
            | 0 => c 0 | 1 => c 1 | 2 => c 2 | 3 => c 3 | _ => c 4) =
          c ⟨x.1 / 2, by omega⟩ := by
        rcases (by omega : x.1 / 2 = 0 ∨ x.1 / 2 = 1 ∨ x.1 / 2 = 2 ∨
          x.1 / 2 = 3 ∨ x.1 / 2 = 4) with h | h | h | h | h <;> simp [h]
      simp only [pairFreeSet, Finset.mem_filter, Finset.mem_univ, true_and, hpick]
      set p : Fin 5 := ⟨x.1 / 2, by omega⟩
      have hm := hmiss p
      rcases (by omega : x.1 % 2 = 0 ∨ x.1 % 2 = 1) with h0 | h1
      · have hx0 : x = ⟨2 * p.1, by omega⟩ := Fin.ext (by dsimp [p]; omega)
        simp only [h0, Nat.zero_ne_one, and_false, or_false, and_true, c]
        rw [hx0]
        by_cases ha : (⟨2 * p.1, by omega⟩ : Fin 10) ∈ S
        · simp [ha]
        · by_cases hb : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ∈ S <;> simp [ha, hb]
      · have hx1 : x = ⟨2 * p.1 + 1, by omega⟩ := Fin.ext (by dsimp [p]; omega)
        simp only [h1, one_ne_zero, and_false, false_or, and_true, c]
        rw [hx1]
        by_cases ha : (⟨2 * p.1, by omega⟩ : Fin 10) ∈ S
        · have hb : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ∉ S := fun hb ↦ hm ⟨ha, hb⟩
          simp [ha, hb]
        · by_cases hb : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ∈ S <;> simp [ha, hb]
    rw [hSeq] at hS ⊢
    generalize h4 : c 4 = v4 at hS ⊢
    fin_cases v4
    · obtain ⟨r, hr⟩ := pairFree_hits_0 (c 0) (c 1) (c 2) (c 3) hS
      exact ⟨⟨r.1 + 5, by omega⟩, hr⟩
    · obtain ⟨r, hr⟩ := pairFree_hits_1 (c 0) (c 1) (c 2) (c 3) hS
      exact ⟨⟨r.1 + 5, by omega⟩, hr⟩
    · obtain ⟨r, hr⟩ := pairFree_hits_2 (c 0) (c 1) (c 2) (c 3) hS
      exact ⟨⟨r.1 + 5, by omega⟩, hr⟩

private lemma cuboidQ10_le_coordVarIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    (S : Finset (Fin 10)) :
    cuboidQ10 K ≤ coordVarIdeal K (S : Set (Fin 10)) ↔
      ∀ i : Fin 16, (cuboidGenSupport i ∩ S).Nonempty := by
  rw [cuboidQ10_eq_span_monomial, Ideal.span_le]
  constructor
  · intro h i
    have hmem : monomial (cuboidGenExp i) (1 : K) ∈ coordVarIdeal K (S : Set (Fin 10)) :=
      h ⟨cuboidGenExp i, ⟨i, rfl⟩, rfl⟩
    rw [mem_coordVarIdeal_iff] at hmem
    obtain ⟨j, hjS, hjne⟩ := hmem (cuboidGenExp i)
      (by rw [support_monomial_one]; exact Finset.mem_singleton_self _)
    exact ⟨j, Finset.mem_inter.mpr ⟨by by_contra hnot; simp [hnot] at hjne, hjS⟩⟩
  · rintro h _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_coordVarIdeal_iff]
    intro m hm
    rw [support_monomial_one, Finset.mem_singleton] at hm; subst hm
    obtain ⟨j, hj⟩ := h i; rw [Finset.mem_inter] at hj
    exact ⟨j, hj.2, by simp [hj.1]⟩

private lemma coordVarIdeal_le_coordVarIdeal_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    {S T : Finset (Fin 10)} :
    coordVarIdeal K (S : Set (Fin 10)) ≤ coordVarIdeal K (T : Set (Fin 10)) ↔ S ⊆ T := by
  refine ⟨fun h j hjS ↦ ?_, fun h ↦ coordVarIdeal_mono K (Finset.coe_subset.mpr h)⟩
  have hXj : (X j : MvPolynomial (Fin 10) K) ∈ coordVarIdeal K (T : Set (Fin 10)) :=
    h (by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨j, hjS, rfl⟩)
  rw [mem_coordVarIdeal_iff] at hXj
  obtain ⟨t, htT, htne⟩ := hXj (Finsupp.single j 1)
    (by rw [X, support_monomial_one]; exact Finset.mem_singleton_self _)
  have htj : t = j := by
    by_contra hne
    rw [Finsupp.single_apply] at htne
    split_ifs at htne with heq
    · exact hne heq.symm
    · exact htne rfl
  exact htj ▸ htT

/-- The minimal primes of `I(Q₁₀)` are precisely the 21 coordinate variable ideals `P_F` for
`F ∈ \mathcal{F}` (Section 4, lines 1024–1036). -/
theorem minimalPrimes_cuboidQ10 (K : Type*) [CommRing K] [IsDomain K] [IsNoetherianRing K] :
    (cuboidQ10 K).minimalPrimes =
      Set.range fun r : Fin 21 ↦ coordVarIdeal K (cuboidMinSupport r : Set (Fin 10)) := by
  ext P
  constructor
  · intro hP
    obtain ⟨S, rfl⟩ :=
      (isMonomialIdeal_cuboidQ10 K).minimalPrimes_subset_range_coordVarIdeal
        (cuboidQ10_ne_top K) hP
    obtain ⟨r, hrsub⟩ := exists_cuboidMinSupport_subset_of_hits S
      ((cuboidQ10_le_coordVarIdeal_iff S).mp hP.1.2)
    have hQle : coordVarIdeal K (cuboidMinSupport r : Set (Fin 10)) ≤
        coordVarIdeal K (S : Set (Fin 10)) :=
      coordVarIdeal_mono K (Finset.coe_subset.mpr hrsub)
    have hPleQ := hP.2 ⟨isPrime_coordVarIdeal K _,
      (cuboidQ10_le_coordVarIdeal_iff _).mpr (cuboidMinSupport_hits r)⟩ hQle
    exact ⟨r, le_antisymm hQle hPleQ⟩
  · rintro ⟨r, rfl⟩
    refine ⟨⟨isPrime_coordVarIdeal K _,
      (cuboidQ10_le_coordVarIdeal_iff _).mpr (cuboidMinSupport_hits r)⟩, ?_⟩
    intro Q ⟨hQprime, hQge⟩ hQle
    classical
    let S : Finset (Fin 10) := Finset.univ.filter fun j ↦ (X j : MvPolynomial (Fin 10) K) ∈ Q
    have hS_le_Q : coordVarIdeal K (S : Set (Fin 10)) ≤ Q := by
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨j, hjS, rfl⟩; exact (Finset.mem_filter.mp hjS).2
    have hS_sub : S ⊆ cuboidMinSupport r :=
      (coordVarIdeal_le_coordVarIdeal_iff (K := K)).mp (hS_le_Q.trans hQle)
    have hS_hits : ∀ i : Fin 16, (cuboidGenSupport i ∩ S).Nonempty := fun i ↦ by
      have hprod : ∏ j ∈ cuboidGenSupport i, (X j : MvPolynomial (Fin 10) K) ∈ Q := by
        apply hQge; rw [cuboidQ10_def]; refine Ideal.subset_span ⟨i, ?_⟩
        dsimp only; rw [squarefreeMonomial_def]
      obtain ⟨j, hjg, hjQ⟩ := hQprime.prod_mem_iff.mp hprod
      exact ⟨j, Finset.mem_inter.mpr ⟨hjg, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjQ⟩⟩⟩
    have hMin_sub : cuboidMinSupport r ⊆ S := fun x hx ↦ by
      by_contra hxnot
      have hS_sub_erase : S ⊆ (cuboidMinSupport r).erase x := fun y hy ↦
        Finset.mem_erase.mpr ⟨fun hyx ↦ hxnot (hyx ▸ hy), hS_sub hy⟩
      obtain ⟨i, hi⟩ := cuboidMinSupport_minimal r x hx
      obtain ⟨j, hj⟩ := hS_hits i; rw [Finset.mem_inter] at hj
      exact hi ⟨j, Finset.mem_inter.mpr ⟨hj.1, hS_sub_erase hj.2⟩⟩
    exact (coordVarIdeal_mono K (Finset.coe_subset.mpr hMin_sub)).trans hS_le_Q

/-- Every symbolic power `(cuboidQ10 K).minimalSymbolicPow k` is a monomial ideal. -/
theorem isMonomialIdeal_minimalSymbolicPow_cuboidQ10 (K : Type*)
    [CommRing K] [IsDomain K] [IsNoetherianRing K] (k : ℕ) :
    IsMonomialIdeal ((cuboidQ10 K).minimalSymbolicPow k) := by
  rw [Ideal.minimalSymbolicPow_def]
  refine isMonomialIdeal_iInf fun ⟨P, hP⟩ ↦ ?_
  have hp : P ∈ (cuboidQ10 K).minimalPrimes := hP
  rw [minimalPrimes_cuboidQ10 K] at hp
  obtain ⟨r, rfl⟩ := hp
  have : (coordVarIdeal K (cuboidMinSupport r : Set (Fin 10))).IsPrime :=
    isPrime_coordVarIdeal K _
  have hsym := symbolicPow_coordVarIdeal (R := K) (cuboidMinSupport r : Set (Fin 10)) k
  dsimp at hsym ⊢
  rw [hsym]
  exact (isMonomialIdeal_coordVarIdeal K _).pow k

/-- A monomial `x ^ α` belongs to the `k`-th symbolic power `I(Q₁₀)^{(k)}` if and only if
`(α, k)` lies in the rational cone `C` (Section 4, lines 1037–1059). -/
theorem monomial_one_mem_minimalSymbolicPow_cuboidQ10_iff
    {K : Type*} [CommRing K] [IsDomain K] [IsNoetherianRing K]
    {α : Fin 10 →₀ ℕ} {k : ℕ} :
    monomial α (1 : K) ∈ (cuboidQ10 K).minimalSymbolicPow k ↔ InCuboidCone α k := by
  rw [Ideal.mem_minimalSymbolicPow_iff_forall, inCuboidCone_iff]
  constructor
  · intro h r
    have : (coordVarIdeal K (cuboidMinSupport r : Set (Fin 10))).IsPrime :=
      isPrime_coordVarIdeal K _
    have hr :
        coordVarIdeal K (cuboidMinSupport r : Set (Fin 10)) ∈ (cuboidQ10 K).minimalPrimes := by
      rw [minimalPrimes_cuboidQ10 K]; exact ⟨r, rfl⟩
    have hmem := h (coordVarIdeal K (cuboidMinSupport r : Set (Fin 10))) hr
    rw [symbolicPow_coordVarIdeal] at hmem
    exact (monomial_one_mem_pow_coordVarIdeal_finset_iff (R := K)).mp hmem
  · intro h P hP hPmem
    rw [minimalPrimes_cuboidQ10 K] at hPmem
    obtain ⟨r, rfl⟩ := hPmem
    rw [symbolicPow_coordVarIdeal]
    exact (monomial_one_mem_pow_coordVarIdeal_finset_iff (R := K)).mpr (h r)

end MinimalPrimes

/-! ### 3. Rational Cone `C ∩ ℕ¹¹` and its 27-Element Hilbert Basis -/

section HilbertBasis

lemma inCuboidCone_zero (α : Fin 10 →₀ ℕ) : InCuboidCone α 0 := fun _ ↦ Nat.zero_le _

lemma inCuboidCone_of_le {α β : Fin 10 →₀ ℕ} {k : ℕ} (hα : InCuboidCone α k) (hle : α ≤ β) :
    InCuboidCone β k :=
  fun r ↦ (hα r).trans (Finset.sum_le_sum fun j _ ↦ hle j)

lemma inCuboidCone_add {α β : Fin 10 →₀ ℕ} {k l : ℕ}
    (hα : InCuboidCone α k) (hβ : InCuboidCone β l) :
    InCuboidCone (α + β) (k + l) := fun r ↦ by
  have hsum : ∑ i ∈ cuboidMinSupport r, (α + β) i =
      (∑ i ∈ cuboidMinSupport r, α i) + ∑ i ∈ cuboidMinSupport r, β i := by
    rw [← Finset.sum_add_distrib]; rfl
  rw [hsum]; exact Nat.add_le_add (hα r) (hβ r)

lemma inCuboidCone_nsmul {α : Fin 10 →₀ ℕ} {k : ℕ} (n : ℕ) (hα : InCuboidCone α k) :
    InCuboidCone (n • α) (n * k) := by
  induction n with
  | zero => rw [zero_smul, zero_mul]; exact inCuboidCone_zero 0
  | succ n ih => rw [add_smul, one_smul, add_mul, one_mul]; exact inCuboidCone_add ih hα

lemma inCuboidCone_cuboidGenExp (i : Fin 16) : InCuboidCone (cuboidGenExp i) 1 := fun r ↦ by
  obtain ⟨j, hj⟩ := cuboidMinSupport_hits r i; rw [Finset.mem_inter] at hj
  calc 1 = cuboidGenExp i j := by simp [hj.1]
    _ ≤ ∑ t ∈ cuboidMinSupport r, cuboidGenExp i t :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj.2

private lemma cuboidMinSupport_card_ge_two :
    ∀ r : Fin 21, 2 ≤ (cuboidMinSupport r).card := by decide

lemma inCuboidCone_cuboidUExp : InCuboidCone cuboidUExp 2 := fun r ↦ by
  simpa using cuboidMinSupport_card_ge_two r

/-! #### Step A: Reduction to equal pair-sums (`InCuboidConeH`) -/

private def InCuboidConeH (α : Fin 10 →₀ ℕ) (k : ℕ) : Prop :=
  InCuboidCone α k ∧
    α 0 + α 1 = k ∧ α 2 + α 3 = k ∧ α 4 + α 5 = k ∧ α 6 + α 7 = k ∧ α 8 + α 9 = k

private def facetsContaining (x : Fin 10) : List (Fin 21) :=
  (List.finRange 21).filter fun r ↦ decide (5 ≤ r.1) && decide (x ∈ cuboidMinSupport r)

private lemma pair_merge_0 : ∀ a ∈ facetsContaining 0, ∀ b ∈ facetsContaining 1,
    ∃ r2 : Fin 21, cuboidMinSupport r2 ⊆
      (cuboidMinSupport a).erase 0 ∪ (cuboidMinSupport b).erase 1 := by decide
private lemma pair_merge_1 : ∀ a ∈ facetsContaining 2, ∀ b ∈ facetsContaining 3,
    ∃ r2 : Fin 21, cuboidMinSupport r2 ⊆
      (cuboidMinSupport a).erase 2 ∪ (cuboidMinSupport b).erase 3 := by decide
private lemma pair_merge_2 : ∀ a ∈ facetsContaining 4, ∀ b ∈ facetsContaining 5,
    ∃ r2 : Fin 21, cuboidMinSupport r2 ⊆
      (cuboidMinSupport a).erase 4 ∪ (cuboidMinSupport b).erase 5 := by decide
private lemma pair_merge_3 : ∀ a ∈ facetsContaining 6, ∀ b ∈ facetsContaining 7,
    ∃ r2 : Fin 21, cuboidMinSupport r2 ⊆
      (cuboidMinSupport a).erase 6 ∪ (cuboidMinSupport b).erase 7 := by decide
private lemma pair_merge_4 : ∀ a ∈ facetsContaining 8, ∀ b ∈ facetsContaining 9,
    ∃ r2 : Fin 21, cuboidMinSupport r2 ⊆
      (cuboidMinSupport a).erase 8 ∪ (cuboidMinSupport b).erase 9 := by decide

private lemma cuboidPair_unique :
    ∀ (q : Fin 5) (r : Fin 21), r.1 < 5 →
      ((⟨2 * q.1, by omega⟩ : Fin 10) ∈ cuboidMinSupport r ∨
       (⟨2 * q.1 + 1, by omega⟩ : Fin 10) ∈ cuboidMinSupport r) →
      r = ⟨q.1, by omega⟩ := by decide

private lemma cuboidCone_pair_merge (p : Fin 5) {r0 r1 : Fin 21}
    (hr0 : 5 ≤ r0.1) (hr1 : 5 ≤ r1.1)
    (h0 : (⟨2 * p.1, by omega⟩ : Fin 10) ∈ cuboidMinSupport r0)
    (h1 : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ∈ cuboidMinSupport r1) :
    ∃ r2 : Fin 21,
      cuboidMinSupport r2 ⊆
        (cuboidMinSupport r0).erase ⟨2 * p.1, by omega⟩ ∪
        (cuboidMinSupport r1).erase ⟨2 * p.1 + 1, by omega⟩ := by
  have hm : ∀ {x : Fin 10} {r : Fin 21}, 5 ≤ r.1 → x ∈ cuboidMinSupport r →
      r ∈ facetsContaining x := fun hr hx ↦ by simp [facetsContaining, hr, hx]
  fin_cases p
  · exact pair_merge_0 r0 (hm hr0 h0) r1 (hm hr1 h1)
  · exact pair_merge_1 r0 (hm hr0 h0) r1 (hm hr1 h1)
  · exact pair_merge_2 r0 (hm hr0 h0) r1 (hm hr1 h1)
  · exact pair_merge_3 r0 (hm hr0 h0) r1 (hm hr1 h1)
  · exact pair_merge_4 r0 (hm hr0 h0) r1 (hm hr1 h1)

private lemma sum_sub_single_eq (α : Fin 10 →₀ ℕ) (S : Finset (Fin 10)) (e : Fin 10)
    (he : 1 ≤ α e) :
    ∑ i ∈ S, (α - Finsupp.single e (1 : ℕ)) i =
      if e ∈ S then (∑ i ∈ S, α i) - 1 else ∑ i ∈ S, α i := by
  have hne_val : ∀ i : Fin 10, i ≠ e → (α - Finsupp.single e (1 : ℕ)) i = α i := fun i hne ↦ by
    rw [Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · exact absurd h.symm hne
    · simp
  split_ifs with hmem
  · have hadd := Finset.add_sum_erase S (fun i ↦ (α - Finsupp.single e (1 : ℕ)) i) hmem
    have hadd' := Finset.add_sum_erase S (fun i ↦ α i) hmem
    have herase :
        ∑ i ∈ S.erase e, (α - Finsupp.single e (1 : ℕ)) i = ∑ i ∈ S.erase e, α i :=
      Finset.sum_congr rfl fun i hi ↦ hne_val i (Finset.mem_erase.mp hi).1
    have hval : (α - Finsupp.single e (1 : ℕ)) e = α e - 1 := by simp [Finsupp.tsub_apply]
    omega
  · exact Finset.sum_congr rfl fun i hi ↦ hne_val i (fun h ↦ hmem (h ▸ hi))

private lemma cuboidCone_can_dec_pair (α : Fin 10 →₀ ℕ) (k : ℕ) (h : InCuboidCone α k) (p : Fin 5)
    (hgt : k + 1 ≤ α ⟨2 * p.1, by omega⟩ + α ⟨2 * p.1 + 1, by omega⟩) :
    (1 ≤ α ⟨2 * p.1, by omega⟩ ∧
      InCuboidCone (α - Finsupp.single ⟨2 * p.1, by omega⟩ (1 : ℕ)) k) ∨
    (1 ≤ α ⟨2 * p.1 + 1, by omega⟩ ∧
      InCuboidCone (α - Finsupp.single ⟨2 * p.1 + 1, by omega⟩ (1 : ℕ)) k) := by
  set e0 : Fin 10 := ⟨2 * p.1, by omega⟩
  set e1 : Fin 10 := ⟨2 * p.1 + 1, by omega⟩
  have hdec_of_large : ∀ e : Fin 10, k + 1 ≤ α e →
      InCuboidCone (α - Finsupp.single e (1 : ℕ)) k := fun e he r ↦ by
    rw [sum_sub_single_eq α (cuboidMinSupport r) e (by omega)]
    split_ifs with hm
    · have := Finset.single_le_sum (f := fun i ↦ α i) (fun _ _ ↦ Nat.zero_le _) hm; omega
    · exact h r
  by_contra hnone; push Not at hnone; obtain ⟨hno0, hno1⟩ := hnone
  have hpos0 : 1 ≤ α e0 := by by_contra h0; exact hno1 (by omega) (hdec_of_large e1 (by omega))
  have hpos1 : 1 ≤ α e1 := by by_contra h1; exact hno0 (by omega) (hdec_of_large e0 (by omega))
  have htight : ∀ (e : Fin 10), 1 ≤ α e → ¬ InCuboidCone (α - Finsupp.single e (1 : ℕ)) k →
      ∃ r : Fin 21, e ∈ cuboidMinSupport r ∧ ∑ i ∈ cuboidMinSupport r, α i = k := by
    intro e he hnot; rw [inCuboidCone_iff] at hnot; push Not at hnot
    obtain ⟨r, hr⟩ := hnot; rw [sum_sub_single_eq α (cuboidMinSupport r) e he] at hr
    have hin : e ∈ cuboidMinSupport r := by
      by_contra hnot'; simp only [hnot', ite_false] at hr; exact absurd (h r) (not_le.mpr hr)
    simp only [hin, ite_true] at hr; exact ⟨r, hin, by have := h r; omega⟩
  obtain ⟨r0, h0in, hsum0⟩ := htight e0 hpos0 (hno0 hpos0)
  obtain ⟨r1, h1in, hsum1⟩ := htight e1 hpos1 (hno1 hpos1)
  have hpair_sum : ∑ i ∈ cuboidMinSupport ⟨p.1, by omega⟩, α i = α e0 + α e1 := by
    fin_cases p <;> simp [cuboidMinSupport, e0, e1]
  have hr0_ge : 5 ≤ r0.1 := by
    by_contra hlt
    rw [cuboidPair_unique p r0 (by omega) (Or.inl h0in), hpair_sum] at hsum0; omega
  have hr1_ge : 5 ≤ r1.1 := by
    by_contra hlt
    rw [cuboidPair_unique p r1 (by omega) (Or.inr h1in), hpair_sum] at hsum1; omega
  obtain ⟨r2, hr2⟩ := cuboidCone_pair_merge p hr0_ge hr1_ge h0in h1in
  have h2ge : k ≤ ∑ i ∈ cuboidMinSupport r2, α i := h r2
  have h2sub : ∑ i ∈ cuboidMinSupport r2, α i ≤
      ∑ i ∈ (cuboidMinSupport r0).erase e0 ∪ (cuboidMinSupport r1).erase e1, α i :=
    Finset.sum_le_sum_of_subset hr2
  have hunion := Finset.sum_union_inter (s₁ := (cuboidMinSupport r0).erase e0)
    (s₂ := (cuboidMinSupport r1).erase e1) (f := fun i ↦ α i)
  have he0_split := Finset.add_sum_erase (cuboidMinSupport r0) (fun i ↦ α i) h0in
  have he1_split := Finset.add_sum_erase (cuboidMinSupport r1) (fun i ↦ α i) h1in
  omega

private lemma cuboidCone_reduce_pairSums (α : Fin 10 →₀ ℕ) (k : ℕ) (h : InCuboidCone α k) :
    ∃ α' ≤ α, InCuboidConeH α' k := by
  suffices hgen : ∀ N : ℕ, ∀ β : Fin 10 →₀ ℕ, (∑ j : Fin 10, β j) = N → InCuboidCone β k →
      ∃ α' ≤ β, InCuboidConeH α' k from hgen (∑ j : Fin 10, α j) α rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro β hN hβ
    have hpair_ge : ∀ p : Fin 5, k ≤ β ⟨2 * p.1, by omega⟩ + β ⟨2 * p.1 + 1, by omega⟩ := fun p ↦ by
      have := hβ ⟨p.1, by omega⟩; fin_cases p <;> simpa [cuboidMinSupport] using this
    by_cases hall : ∀ p : Fin 5, β ⟨2 * p.1, by omega⟩ + β ⟨2 * p.1 + 1, by omega⟩ = k
    · exact ⟨β, le_rfl, hβ, hall 0, hall 1, hall 2, hall 3, hall 4⟩
    · push Not at hall; obtain ⟨p, hp⟩ := hall
      have hgt : k + 1 ≤ β ⟨2 * p.1, by omega⟩ + β ⟨2 * p.1 + 1, by omega⟩ := by
        have := hpair_ge p; omega
      have hstep : ∀ e : Fin 10, 1 ≤ β e → InCuboidCone (β - Finsupp.single e (1 : ℕ)) k →
          ∃ α' ≤ β, InCuboidConeH α' k := fun e he hdec ↦ by
        have hlt : ∑ j : Fin 10, (β - Finsupp.single e (1 : ℕ)) j < N := by
          rw [sum_sub_single_eq β Finset.univ e he,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ e) h), hN]
          have := hN ▸ Finset.single_le_sum (f := fun j : Fin 10 ↦ β j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
          omega
        obtain ⟨α', hα'le, hα'H⟩ := ih _ hlt (β - Finsupp.single e (1 : ℕ)) rfl hdec
        exact ⟨α', hα'le.trans tsub_le_self, hα'H⟩
      rcases cuboidCone_can_dec_pair β k hβ p hgt with ⟨he, hdec⟩ | ⟨he, hdec⟩
      · exact hstep _ he hdec
      · exact hstep _ he hdec

/-! #### Step B: The Symmetry Group `Aut(Q₁₀)` -/

private def CanStep (α : Fin 10 →₀ ℕ) (k : ℕ) : Prop :=
  (∃ i : Fin 16, cuboidGenExp i ≤ α ∧ InCuboidConeH (α - cuboidGenExp i) (k - 1)) ∨
  (2 ≤ k ∧ cuboidUExp ≤ α ∧ InCuboidConeH (α - cuboidUExp) (k - 2))

private def IsCuboidSym (σ : Equiv.Perm (Fin 10)) : Prop :=
  (∀ i : Fin 16, ∃ i' : Fin 16, ∀ j : Fin 10, j ∈ cuboidGenSupport i ↔ σ j ∈ cuboidGenSupport i') ∧
  (∀ r : Fin 21, ∃ r' : Fin 21, ∀ j : Fin 10, j ∈ cuboidMinSupport r ↔ σ j ∈ cuboidMinSupport r') ∧
  (∀ p : Fin 5, ∃ p' : Fin 5, ∀ j : Fin 10,
    j ∈ cuboidMinSupport ⟨p.1, by omega⟩ ↔ σ j ∈ cuboidMinSupport ⟨p'.1, by omega⟩)

private lemma isCuboidSym_trans {σ τ : Equiv.Perm (Fin 10)}
    (hσ : IsCuboidSym σ) (hτ : IsCuboidSym τ) : IsCuboidSym (σ.trans τ) :=
  ⟨fun i ↦ let ⟨i', hi'⟩ := hσ.1 i; let ⟨i'', hi''⟩ := hτ.1 i';
      ⟨i'', fun j ↦ (hi' j).trans (hi'' (σ j))⟩,
   fun r ↦ let ⟨r', hr'⟩ := hσ.2.1 r; let ⟨r'', hr''⟩ := hτ.2.1 r';
      ⟨r'', fun j ↦ (hr' j).trans (hr'' (σ j))⟩,
   fun p ↦ let ⟨p', hp'⟩ := hσ.2.2 p; let ⟨p'', hp''⟩ := hτ.2.2 p';
      ⟨p'', fun j ↦ (hp' j).trans (hp'' (σ j))⟩⟩

private lemma cuboidGenSupport_inj : Function.Injective cuboidGenSupport := by decide
private lemma cuboidMinSupport_inj : Function.Injective cuboidMinSupport := by decide
private lemma cuboidPairSupport_inj :
    Function.Injective (fun p : Fin 5 ↦ cuboidMinSupport ⟨p.1, by omega⟩) := by decide

private lemma isCuboidSym_symm {σ : Equiv.Perm (Fin 10)} (hσ : IsCuboidSym σ) :
    IsCuboidSym σ.symm := by
  have hbij : ∀ {n : ℕ} (S : Fin n → Finset (Fin 10)), Function.Injective S →
      (∀ i, ∃ i', ∀ j, j ∈ S i ↔ σ j ∈ S i') →
      ∀ i, ∃ i', ∀ j, j ∈ S i ↔ σ.symm j ∈ S i' := by
    intro n S hSinj hmap; choose f hf using hmap
    have hfinj : Function.Injective f := fun a b hab ↦ hSinj (by
      ext j; rw [hf a j, hab, ← hf b j])
    intro i; obtain ⟨i', hi'⟩ := (Finite.injective_iff_surjective.mp hfinj) i
    exact ⟨i', fun j ↦ by
      have := hf i' (σ.symm j); rw [hi', Equiv.apply_symm_apply] at this; exact this.symm⟩
  exact ⟨hbij cuboidGenSupport cuboidGenSupport_inj hσ.1,
    hbij cuboidMinSupport cuboidMinSupport_inj hσ.2.1,
    hbij (fun p : Fin 5 ↦ cuboidMinSupport ⟨p.1, by omega⟩) cuboidPairSupport_inj hσ.2.2⟩

private def σ1Fn (j : Fin 10) : Fin 10 :=
  match j.1 with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | 6 => 7 | 7 => 6 | 8 => 9 | _ => 8
private def σ2Fn (j : Fin 10) : Fin 10 :=
  match j.1 with
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 7 | 4 => 5 | 5 => 4 | 6 => 2 | 7 => 3 | 8 => 9 | _ => 8
private def σ3Fn (j : Fin 10) : Fin 10 :=
  match j.1 with
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4 | 8 => 8 | _ => 9

private def σ1 : Equiv.Perm (Fin 10) := ⟨σ1Fn, σ1Fn, by decide, by decide⟩
private def σ2 : Equiv.Perm (Fin 10) := ⟨σ2Fn, σ2Fn, by decide, by decide⟩
private def σ3 : Equiv.Perm (Fin 10) := ⟨σ3Fn, σ3Fn, by decide, by decide⟩

private def σ1Gen (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => 10 | 1 => 15 | 2 => 12 | 3 => 14 | 4 => 13 | 5 => 8 | 6 => 11 | 7 => 9
  | 8 => 5 | 9 => 7 | 10 => 0 | 11 => 6 | 12 => 2 | 13 => 4 | 14 => 3 | _ => 1
private def σ1Min (r : Fin 21) : Fin 21 :=
  match r.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 13 | 6 => 14
  | 7 => 18 | 8 => 19 | 9 => 20 | 10 => 15 | 11 => 16 | 12 => 17 | 13 => 5
  | 14 => 6 | 15 => 10 | 16 => 11 | 17 => 12 | 18 => 7 | 19 => 8 | _ => 9
private def σ2Gen (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => 8 | 1 => 13 | 2 => 14 | 3 => 12 | 4 => 15 | 5 => 10 | 6 => 9 | 7 => 11
  | 8 => 0 | 9 => 6 | 10 => 5 | 11 => 7 | 12 => 3 | 13 => 1 | 14 => 2 | _ => 4
private def σ2Min (r : Fin 21) : Fin 21 :=
  match r.1 with
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 16 | 6 => 19
  | 7 => 18 | 8 => 14 | 9 => 17 | 10 => 15 | 11 => 13 | 12 => 20 | 13 => 11
  | 14 => 8 | 15 => 10 | 16 => 5 | 17 => 9 | 18 => 7 | 19 => 6 | _ => 12
private def σ2Pair (p : Fin 5) : Fin 5 :=
  match p.1 with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 4
private def σ3Gen (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | 6 => 0 | 7 => 7
  | 8 => 8 | 9 => 14 | 10 => 12 | 11 => 13 | 12 => 10 | 13 => 11 | 14 => 9 | _ => 15
private def σ3Min (r : Fin 21) : Fin 21 :=
  match r.1 with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 10 | 6 => 7
  | 7 => 6 | 8 => 12 | 9 => 11 | 10 => 5 | 11 => 9 | 12 => 8 | 13 => 18
  | 14 => 15 | 15 => 14 | 16 => 17 | 17 => 16 | 18 => 13 | 19 => 20 | _ => 19
private def σ3Pair (p : Fin 5) : Fin 5 :=
  match p.1 with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4

private lemma isCuboidSym_σ1 : IsCuboidSym σ1 :=
  ⟨fun i ↦ ⟨σ1Gen i, by revert i; decide⟩, fun r ↦ ⟨σ1Min r, by revert r; decide⟩,
   fun p ↦ ⟨p, by revert p; decide⟩⟩
private lemma isCuboidSym_σ2 : IsCuboidSym σ2 :=
  ⟨fun i ↦ ⟨σ2Gen i, by revert i; decide⟩, fun r ↦ ⟨σ2Min r, by revert r; decide⟩,
   fun p ↦ ⟨σ2Pair p, by revert p; decide⟩⟩
private lemma isCuboidSym_σ3 : IsCuboidSym σ3 :=
  ⟨fun i ↦ ⟨σ3Gen i, by revert i; decide⟩, fun r ↦ ⟨σ3Min r, by revert r; decide⟩,
   fun p ↦ ⟨σ3Pair p, by revert p; decide⟩⟩

private lemma sum_equivMapDomain {σ : Equiv.Perm (Fin 10)} {S T : Finset (Fin 10)}
    (hST : ∀ j : Fin 10, j ∈ S ↔ σ j ∈ T) (α : Fin 10 →₀ ℕ) :
    ∑ j ∈ T, (Finsupp.equivMapDomain σ α) j = ∑ j ∈ S, α j := by
  have hT : T = S.image σ := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun hx ↦
      ⟨σ.symm x, (hST (σ.symm x)).mpr (by simpa using hx), Equiv.apply_symm_apply σ x⟩,
      fun ⟨j, hj, hx⟩ ↦ hx ▸ (hST j).mp hj⟩
  rw [hT, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]

private lemma inCuboidConeH_equivMapDomain {σ : Equiv.Perm (Fin 10)} (hσ : IsCuboidSym σ)
    {α : Fin 10 →₀ ℕ} {k : ℕ} (hH : InCuboidConeH α k) :
    InCuboidConeH (Finsupp.equivMapDomain σ α) k := by
  have hσs := isCuboidSym_symm hσ
  have hpair_eq : ∀ p : Fin 5, ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, α j = k := fun p ↦ by
    fin_cases p <;> simp [cuboidMinSupport, hH.2.1, hH.2.2.1, hH.2.2.2.1,
      hH.2.2.2.2.1, hH.2.2.2.2.2]
  have hcone : InCuboidCone (Finsupp.equivMapDomain σ α) k := fun r ↦ by
    obtain ⟨r', hr'⟩ := hσs.2.1 r
    rw [sum_equivMapDomain (fun j ↦ by simpa using (hr' (σ j)).symm) α]; exact hH.1 r'
  have hpair' : ∀ p : Fin 5,
      ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, (Finsupp.equivMapDomain σ α) j = k := fun p ↦ by
    obtain ⟨p', hp'⟩ := hσs.2.2 p
    rw [sum_equivMapDomain (fun j ↦ by simpa using (hp' (σ j)).symm) α]; exact hpair_eq p'
  exact ⟨hcone, by simpa [cuboidMinSupport] using hpair' 0,
    by simpa [cuboidMinSupport] using hpair' 1, by simpa [cuboidMinSupport] using hpair' 2,
    by simpa [cuboidMinSupport] using hpair' 3, by simpa [cuboidMinSupport] using hpair' 4⟩

private lemma canStep_of_equivMapDomain {σ : Equiv.Perm (Fin 10)} (hσ : IsCuboidSym σ)
    {α : Fin 10 →₀ ℕ} {k : ℕ} (hstep : CanStep (Finsupp.equivMapDomain σ α) k) :
    CanStep α k := by
  have hσs := isCuboidSym_symm hσ
  have hsub : ∀ a b : Fin 10 →₀ ℕ,
      Finsupp.equivMapDomain σ.symm (a - b) =
        Finsupp.equivMapDomain σ.symm a - Finsupp.equivMapDomain σ.symm b := fun a b ↦ by
    ext j; simp [Finsupp.equivMapDomain_apply, Finsupp.tsub_apply]
  have hle_iff : ∀ a b : Fin 10 →₀ ℕ,
      a ≤ b → Finsupp.equivMapDomain σ.symm a ≤ Finsupp.equivMapDomain σ.symm b := fun a b h j ↦ by
    simpa [Finsupp.equivMapDomain_apply] using h (σ j)
  have hcancel : Finsupp.equivMapDomain σ.symm (Finsupp.equivMapDomain σ α) = α := by
    ext j; simp [Finsupp.equivMapDomain_apply]
  have hu : Finsupp.equivMapDomain σ.symm cuboidUExp = cuboidUExp := by
    ext j; simp [Finsupp.equivMapDomain_apply]
  rcases hstep with ⟨i, hle, hH⟩ | ⟨hk, hle, hH⟩
  · obtain ⟨i', hi'⟩ := hσs.1 i
    have hgen : Finsupp.equivMapDomain σ.symm (cuboidGenExp i) = cuboidGenExp i' := by
      ext j
      rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, cuboidGenExp_apply, cuboidGenExp_apply]
      have := hi' (σ j); simp at this; simp [this]
    refine Or.inl ⟨i', ?_, ?_⟩
    · have := hle_iff _ _ hle; rwa [hgen, hcancel] at this
    · have := inCuboidConeH_equivMapDomain hσs hH; rwa [hsub, hgen, hcancel] at this
  · refine Or.inr ⟨hk, ?_, ?_⟩
    · have := hle_iff _ _ hle; rwa [hu, hcancel] at this
    · have := inCuboidConeH_equivMapDomain hσs hH; rwa [hsub, hu, hcancel] at this

private lemma exists_sym_coord_orbit (j : Fin 10) :
    ∃ σ : Equiv.Perm (Fin 10), IsCuboidSym σ ∧ (σ j = 0 ∨ σ j = 8) := by
  have h0 : IsCuboidSym (Equiv.refl (Fin 10)) :=
    ⟨fun i ↦ ⟨i, fun _ ↦ Iff.rfl⟩, fun r ↦ ⟨r, fun _ ↦ Iff.rfl⟩, fun p ↦ ⟨p, fun _ ↦ Iff.rfl⟩⟩
  have h1 := isCuboidSym_σ1; have h2 := isCuboidSym_σ2; have h3 := isCuboidSym_σ3
  let T := @isCuboidSym_trans
  fin_cases j
  · exact ⟨Equiv.refl _, h0, Or.inl (by decide)⟩
  · exact ⟨(σ3.trans σ1).trans σ3, T (T h3 h1) h3, Or.inl (by decide)⟩
  · exact ⟨σ3, h3, Or.inl (by decide)⟩
  · exact ⟨σ1.trans σ3, T h1 h3, Or.inl (by decide)⟩
  · exact ⟨((σ2.trans σ3).trans σ2).trans σ3, T (T (T h2 h3) h2) h3, Or.inl (by decide)⟩
  · exact ⟨(σ3.trans σ2).trans σ3, T (T h3 h2) h3, Or.inl (by decide)⟩
  · exact ⟨σ2.trans σ3, T h2 h3, Or.inl (by decide)⟩
  · exact ⟨(σ1.trans σ2).trans σ3, T (T h1 h2) h3, Or.inl (by decide)⟩
  · exact ⟨Equiv.refl _, h0, Or.inr (by decide)⟩
  · exact ⟨σ1, h1, Or.inr (by decide)⟩

private lemma exists_sym_facet_orbit (r : Fin 16) :
    ∃ σ : Equiv.Perm (Fin 10), IsCuboidSym σ ∧
      ∀ j : Fin 10, j ∈ cuboidMinSupport ⟨r.1 + 5, by omega⟩ ↔ σ j ∈ cuboidMinSupport 5 := by
  have h0 : IsCuboidSym (Equiv.refl (Fin 10)) :=
    ⟨fun i ↦ ⟨i, fun _ ↦ Iff.rfl⟩, fun r ↦ ⟨r, fun _ ↦ Iff.rfl⟩, fun p ↦ ⟨p, fun _ ↦ Iff.rfl⟩⟩
  have h1 := isCuboidSym_σ1; have h2 := isCuboidSym_σ2; have h3 := isCuboidSym_σ3
  let T := @isCuboidSym_trans
  fin_cases r
  · exact ⟨Equiv.refl _, h0, by decide⟩
  · exact ⟨((σ1.trans σ3).trans σ1).trans σ3, T (T (T h1 h3) h1) h3, by decide⟩
  · exact ⟨(σ1.trans σ3).trans σ1, T (T h1 h3) h1, by decide⟩
  · exact ⟨((σ2.trans σ3).trans σ1).trans σ3, T (T (T h2 h3) h1) h3, by decide⟩
  · exact ⟨(σ2.trans σ3).trans σ2, T (T h2 h3) h2, by decide⟩
  · exact ⟨σ3, h3, by decide⟩
  · exact ⟨σ1.trans σ2, T h1 h2, by decide⟩
  · exact ⟨(σ1.trans σ3).trans σ2, T (T h1 h3) h2, by decide⟩
  · exact ⟨σ1, h1, by decide⟩
  · exact ⟨(σ3.trans σ1).trans σ3, T (T h3 h1) h3, by decide⟩
  · exact ⟨σ1.trans σ3, T h1 h3, by decide⟩
  · exact ⟨σ2, h2, by decide⟩
  · exact ⟨σ3.trans σ2, T h3 h2, by decide⟩
  · exact ⟨σ3.trans σ1, T h3 h1, by decide⟩
  · exact ⟨(((σ1.trans σ2).trans σ3).trans σ1).trans σ3, T (T (T (T h1 h2) h3) h1) h3, by decide⟩
  · exact ⟨((σ1.trans σ2).trans σ3).trans σ2, T (T (T h1 h2) h3) h2, by decide⟩

/-! #### Step C: Induction on `k` on the Homogeneous Cone `InCuboidConeH` -/

private lemma cuboidGen_pair_card :
    ∀ p : Fin 5, ∀ t : Fin 16,
      (cuboidMinSupport ⟨p.1, by omega⟩ ∩ cuboidGenSupport t).card = 1 := by decide
private lemma cuboidMinSupport_card_two :
    ∀ p : Fin 5, (cuboidMinSupport ⟨p.1, by omega⟩).card = 2 := by decide
private lemma cuboidMinSupport_card_four :
    ∀ r : Fin 21, 5 ≤ r.1 → (cuboidMinSupport r).card = 4 := by decide

private def genBit (i : Fin 16) (j : Fin 10) : ℕ :=
  if j ∈ cuboidGenSupport i then 1 else 0

private lemma facet_bounds_of_ge {α : Fin 10 →₀ ℕ} {m : ℕ}
    (h : ∀ r : Fin 21, 5 ≤ r.1 → m ≤ ∑ j ∈ cuboidMinSupport r, α j) :
    m ≤ α 0 + α 2 + α 4 + α 8 ∧ m ≤ α 1 + α 3 + α 5 + α 8 ∧
    m ≤ α 1 + α 3 + α 6 + α 8 ∧ m ≤ α 1 + α 4 + α 6 + α 8 ∧
    m ≤ α 2 + α 4 + α 6 + α 8 ∧ m ≤ α 0 + α 2 + α 7 + α 8 ∧
    m ≤ α 0 + α 5 + α 7 + α 8 ∧ m ≤ α 3 + α 5 + α 7 + α 8 ∧
    m ≤ α 0 + α 3 + α 4 + α 9 ∧ m ≤ α 1 + α 2 + α 5 + α 9 ∧
    m ≤ α 0 + α 3 + α 6 + α 9 ∧ m ≤ α 0 + α 5 + α 6 + α 9 ∧
    m ≤ α 2 + α 5 + α 6 + α 9 ∧ m ≤ α 1 + α 2 + α 7 + α 9 ∧
    m ≤ α 1 + α 4 + α 7 + α 9 ∧ m ≤ α 3 + α 4 + α 7 + α 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h 5 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 6 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 7 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 8 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 9 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 10 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 11 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 12 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 13 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 14 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 15 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 16 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 17 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 18 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 19 (by decide); simp [cuboidMinSupport] at this; omega
  · have := h 20 (by decide); simp [cuboidMinSupport] at this; omega

private lemma canStep_gen_bits {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (i : Fin 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ)
    (hc : genBit i 0 = c0 ∧ genBit i 1 = c1 ∧ genBit i 2 = c2 ∧ genBit i 3 = c3 ∧
      genBit i 4 = c4 ∧ genBit i 5 = c5 ∧ genBit i 6 = c6 ∧ genBit i 7 = c7 ∧
      genBit i 8 = c8 ∧ genBit i 9 = c9)
    (h0 : c0 ≤ α 0) (h1 : c1 ≤ α 1) (h2 : c2 ≤ α 2) (h3 : c3 ≤ α 3) (h4 : c4 ≤ α 4)
    (h5 : c5 ≤ α 5) (h6 : c6 ≤ α 6) (h7 : c7 ≤ α 7) (h8 : c8 ≤ α 8) (h9 : c9 ≤ α 9)
    (hf5 : k - 1 + (c0 + c2 + c4 + c8) ≤ α 0 + α 2 + α 4 + α 8)
    (hf6 : k - 1 + (c1 + c3 + c5 + c8) ≤ α 1 + α 3 + α 5 + α 8)
    (hf7 : k - 1 + (c1 + c3 + c6 + c8) ≤ α 1 + α 3 + α 6 + α 8)
    (hf8 : k - 1 + (c1 + c4 + c6 + c8) ≤ α 1 + α 4 + α 6 + α 8)
    (hf9 : k - 1 + (c2 + c4 + c6 + c8) ≤ α 2 + α 4 + α 6 + α 8)
    (hf10 : k - 1 + (c0 + c2 + c7 + c8) ≤ α 0 + α 2 + α 7 + α 8)
    (hf11 : k - 1 + (c0 + c5 + c7 + c8) ≤ α 0 + α 5 + α 7 + α 8)
    (hf12 : k - 1 + (c3 + c5 + c7 + c8) ≤ α 3 + α 5 + α 7 + α 8)
    (hf13 : k - 1 + (c0 + c3 + c4 + c9) ≤ α 0 + α 3 + α 4 + α 9)
    (hf14 : k - 1 + (c1 + c2 + c5 + c9) ≤ α 1 + α 2 + α 5 + α 9)
    (hf15 : k - 1 + (c0 + c3 + c6 + c9) ≤ α 0 + α 3 + α 6 + α 9)
    (hf16 : k - 1 + (c0 + c5 + c6 + c9) ≤ α 0 + α 5 + α 6 + α 9)
    (hf17 : k - 1 + (c2 + c5 + c6 + c9) ≤ α 2 + α 5 + α 6 + α 9)
    (hf18 : k - 1 + (c1 + c2 + c7 + c9) ≤ α 1 + α 2 + α 7 + α 9)
    (hf19 : k - 1 + (c1 + c4 + c7 + c9) ≤ α 1 + α 4 + α 7 + α 9)
    (hf20 : k - 1 + (c3 + c4 + c7 + c9) ≤ α 3 + α 4 + α 7 + α 9) :
    CanStep α k := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hc
  have hbit : ∀ j : Fin 10, cuboidGenExp i j = genBit i j := fun j ↦ cuboidGenExp_apply i j
  have hle : cuboidGenExp i ≤ α := fun j ↦ by
    rw [hbit j]; fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hsub : ∀ S : Finset (Fin 10),
      ∑ j ∈ S, (α - cuboidGenExp i) j + ∑ j ∈ S, cuboidGenExp i j = ∑ j ∈ S, α j := fun S ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finsupp.tsub_apply]; exact Nat.sub_add_cancel (hle j)
  have hpair : ∀ p : Fin 5,
      ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, (α - cuboidGenExp i) j = k - 1 := fun p ↦ by
    have hs := hsub (cuboidMinSupport ⟨p.1, by omega⟩)
    have h1 : ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, cuboidGenExp i j = 1 := by
      have hc' := cuboidGen_pair_card p i
      simp only [cuboidGenExp_apply, Finset.sum_boole, Nat.cast_id]
      convert hc' using 2; ext j; simp [Finset.mem_filter, Finset.mem_inter]
    have hp : ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, α j = k := by
      fin_cases p <;> simp [cuboidMinSupport, hH.2.1, hH.2.2.1, hH.2.2.2.1,
        hH.2.2.2.2.1, hH.2.2.2.2.2]
    omega
  refine Or.inl ⟨i, hle, fun r ↦ ?_, by simpa [cuboidMinSupport] using hpair 0,
    by simpa [cuboidMinSupport] using hpair 1, by simpa [cuboidMinSupport] using hpair 2,
    by simpa [cuboidMinSupport] using hpair 3, by simpa [cuboidMinSupport] using hpair 4⟩
  by_cases hr : r.1 < 5
  · exact le_of_eq (hpair ⟨r.1, hr⟩).symm
  · have hs := hsub (cuboidMinSupport r)
    have hge : k - 1 + ∑ j ∈ cuboidMinSupport r, cuboidGenExp i j ≤
        ∑ j ∈ cuboidMinSupport r, α j := by
      obtain ⟨q, hq⟩ : ∃ q : Fin 16, r = ⟨q.1 + 5, by omega⟩ :=
        ⟨⟨r.1 - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hq]
      fin_cases q <;> simp only [cuboidMinSupport, hbit, Finset.sum_insert, Finset.sum_singleton,
        Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
        not_false_eq_true] <;> omega
    omega

private lemma canStep_case1_interior {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hH : InCuboidConeH α k) (hpos : ∀ j : Fin 10, 1 ≤ α j)
    (h16 : ∀ r : Fin 21, 5 ≤ r.1 → k + 2 ≤ ∑ j ∈ cuboidMinSupport r, α j) :
    CanStep α k := by
  have hsub : ∀ S : Finset (Fin 10),
      ∑ j ∈ S, (α - cuboidUExp) j + S.card = ∑ j ∈ S, α j := fun S ↦ by
    have : S.card = ∑ _j ∈ S, (1 : ℕ) := by simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finsupp.tsub_apply, cuboidUExp_apply]; exact Nat.sub_add_cancel (hpos j)
  have hpair : ∀ p : Fin 5,
      ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, (α - cuboidUExp) j = k - 2 := fun p ↦ by
    have := hsub (cuboidMinSupport ⟨p.1, by omega⟩); have := cuboidMinSupport_card_two p
    have hp : ∑ j ∈ cuboidMinSupport ⟨p.1, by omega⟩, α j = k := by
      fin_cases p <;> simp [cuboidMinSupport, hH.2.1, hH.2.2.1, hH.2.2.2.1,
        hH.2.2.2.2.1, hH.2.2.2.2.2]
    omega
  refine Or.inr ⟨hk, fun j ↦ by simpa using hpos j, fun r ↦ ?_,
    by simpa [cuboidMinSupport] using hpair 0, by simpa [cuboidMinSupport] using hpair 1,
    by simpa [cuboidMinSupport] using hpair 2, by simpa [cuboidMinSupport] using hpair 3,
    by simpa [cuboidMinSupport] using hpair 4⟩
  by_cases hr : r.1 < 5
  · exact le_of_eq (hpair ⟨r.1, hr⟩).symm
  · have := hsub (cuboidMinSupport r); have := cuboidMinSupport_card_four r (by omega)
    have := h16 r (by omega); omega

private lemma canStep_subcase2a_eq {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (hz : α 8 = 0) (hbh : α 1 = α 7) (hsum : α 1 + α 3 + α 5 = k) :
    CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge (fun r _ ↦ hH.1 r)
  by_cases hb1 : 1 ≤ α 1
  · apply canStep_gen_bits hk hH 11 0 1 1 0 1 0 0 1 0 1 (by decide) <;> omega
  · by_cases hd1 : 1 ≤ α 3
    · apply canStep_gen_bits hk hH 14 1 0 0 1 1 0 1 0 0 1 (by decide) <;> omega
    · apply canStep_gen_bits hk hH 15 1 0 1 0 0 1 1 0 0 1 (by decide) <;> omega

private lemma canStep_subcase2a_gt {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (hz : α 8 = 0) (hbh : α 1 = α 7) (hsum : k + 1 ≤ α 1 + α 3 + α 5) :
    CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge (fun r _ ↦ hH.1 r)
  by_cases hminb : α 1 ≤ α 3 ∧ α 1 ≤ α 5
  · have h3 : 3 * α 1 ≤ 2 * k := by omega
    have h2k : k = 1 ∨ α 1 + 3 ≤ 2 * k := by omega
    rcases h2k with rfl | h2k
    · apply canStep_gen_bits hk hH 12 1 0 0 1 0 1 1 0 0 1 (by decide) <;> omega
    · apply canStep_gen_bits hk hH 12 1 0 0 1 0 1 1 0 0 1 (by decide) <;> omega
  · by_cases hmind : α 3 ≤ α 1 ∧ α 3 ≤ α 5
    · have h3 : 3 * α 3 ≤ 2 * k := by omega
      have h2k : k = 1 ∨ α 3 + 3 ≤ 2 * k := by omega
      rcases h2k with rfl | h2k
      · apply canStep_gen_bits hk hH 9 0 1 1 0 0 1 0 1 0 1 (by decide) <;> omega
      · apply canStep_gen_bits hk hH 9 0 1 1 0 0 1 0 1 0 1 (by decide) <;> omega
    · have h3 : 3 * α 5 ≤ 2 * k := by omega
      have h2k : k = 1 ∨ α 5 + 3 ≤ 2 * k := by omega
      rcases h2k with rfl | h2k
      · apply canStep_gen_bits hk hH 8 0 1 0 1 1 0 0 1 0 1 (by decide) <;> omega
      · apply canStep_gen_bits hk hH 8 0 1 0 1 1 0 0 1 0 1 (by decide) <;> omega

private lemma canStep_subcase2a {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (hz : α 8 = 0) : CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge (fun r _ ↦ hH.1 r)
  by_cases hbh : α 7 < α 1
  · apply canStep_gen_bits hk hH 10 0 1 1 0 0 1 1 0 0 1 (by decide) <;> omega
  · by_cases hhb : α 1 < α 7
    · apply canStep_gen_bits hk hH 13 1 0 0 1 1 0 0 1 0 1 (by decide) <;> omega
    · by_cases hsum : α 1 + α 3 + α 5 = k
      · exact canStep_subcase2a_eq hk hH hz (by omega) hsum
      · exact canStep_subcase2a_gt hk hH hz (by omega) (by omega)

private lemma canStep_subcase2b_eq {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (ha : α 0 = 0) (hhw : α 7 = α 9) (hdw : α 3 + α 9 = k) :
    CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge (fun r _ ↦ hH.1 r)
  by_cases hf1 : 1 ≤ α 5
  · by_cases hw1 : 1 ≤ α 9
    · apply canStep_gen_bits hk hH 9 0 1 1 0 0 1 0 1 0 1 (by decide) <;> omega
    · apply canStep_gen_bits hk hH 7 0 1 0 1 0 1 1 0 1 0 (by decide) <;> omega
  · by_cases hw1 : 1 ≤ α 9
    · apply canStep_gen_bits hk hH 11 0 1 1 0 1 0 0 1 0 1 (by decide) <;> omega
    · apply canStep_gen_bits hk hH 6 0 1 0 1 1 0 1 0 1 0 (by decide) <;> omega

private lemma canStep_subcase2b {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (ha : α 0 = 0) : CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge (fun r _ ↦ hH.1 r)
  by_cases hhw : α 9 < α 7
  · apply canStep_gen_bits hk hH 0 0 1 0 1 0 1 0 1 1 0 (by decide) <;> omega
  · by_cases hwh : α 7 < α 9
    · apply canStep_gen_bits hk hH 10 0 1 1 0 0 1 1 0 0 1 (by decide) <;> omega
    · by_cases hdw1 : k < α 3 + α 9
      · apply canStep_gen_bits hk hH 8 0 1 0 1 1 0 0 1 0 1 (by decide) <;> omega
      · by_cases hdw2 : α 3 + α 9 < k
        · apply canStep_gen_bits hk hH 5 0 1 1 0 1 0 1 0 1 0 (by decide) <;> omega
        · exact canStep_subcase2b_eq hk hH ha (by omega) (by omega)

private lemma canStep_case3 {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (hpos : ∀ j : Fin 10, 1 ≤ α j)
    (hacez : α 0 + α 2 + α 4 + α 8 = k) : CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge (fun r _ ↦ hH.1 r)
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3; have h4 := hpos 4
  have h5 := hpos 5; have h6 := hpos 6; have h7 := hpos 7; have h8 := hpos 8; have h9 := hpos 9
  apply canStep_gen_bits hk hH 8 0 1 0 1 1 0 0 1 0 1 (by decide) <;> omega

private lemma canStep_case4 {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) (hpos : ∀ j : Fin 10, 1 ≤ α j)
    (hge1 : ∀ r : Fin 21, 5 ≤ r.1 → k + 1 ≤ ∑ j ∈ cuboidMinSupport r, α j)
    (hacez : α 0 + α 2 + α 4 + α 8 = k + 1) : CanStep α k := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2
  obtain ⟨hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12,
    hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20⟩ := facet_bounds_of_ge hge1
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3; have h4 := hpos 4
  have h5 := hpos 5; have h6 := hpos 6; have h7 := hpos 7; have h8 := hpos 8; have h9 := hpos 9
  apply canStep_gen_bits hk hH 0 0 1 0 1 0 1 0 1 1 0 (by decide) <;> omega

private lemma canStep_of_inCuboidConeH {α : Fin 10 →₀ ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hH : InCuboidConeH α k) : CanStep α k := by
  by_cases hzero : ∃ j : Fin 10, α j = 0
  · obtain ⟨j, hj⟩ := hzero; obtain ⟨σ, hσ, hσj⟩ := exists_sym_coord_orbit j
    refine canStep_of_equivMapDomain hσ ?_
    have hH' := inCuboidConeH_equivMapDomain hσ hH
    rcases hσj with h0 | h8
    · exact canStep_subcase2b hk hH' (by
        rw [← h0, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, hj])
    · exact canStep_subcase2a hk hH' (by
        rw [← h8, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, hj])
  · push Not at hzero
    have hpos : ∀ j : Fin 10, 1 ≤ α j := fun j ↦ Nat.pos_of_ne_zero (hzero j)
    have hk2 : 2 ≤ k := by have := hH.2.1; have := hpos 0; have := hpos 1; omega
    by_cases ht0 : ∃ r : Fin 16, ∑ j ∈ cuboidMinSupport ⟨r.1 + 5, by omega⟩, α j = k
    · obtain ⟨r, hsum⟩ := ht0; obtain ⟨σ, hσ, hσr⟩ := exists_sym_facet_orbit r
      refine canStep_of_equivMapDomain hσ ?_
      have hpos' : ∀ j : Fin 10, 1 ≤ (Finsupp.equivMapDomain σ α) j := fun j ↦ by
        rw [Finsupp.equivMapDomain_apply]; exact hpos (σ.symm j)
      have hacez :
          (Finsupp.equivMapDomain σ α) 0 + (Finsupp.equivMapDomain σ α) 2 +
            (Finsupp.equivMapDomain σ α) 4 + (Finsupp.equivMapDomain σ α) 8 = k := by
        have hEq := sum_equivMapDomain hσr α
        rw [hsum] at hEq; simp [cuboidMinSupport] at hEq
        simp only [Finsupp.equivMapDomain_apply]; omega
      exact canStep_case3 hk (inCuboidConeH_equivMapDomain hσ hH) hpos' hacez
    · push Not at ht0
      have hge1 : ∀ r : Fin 21, 5 ≤ r.1 → k + 1 ≤ ∑ j ∈ cuboidMinSupport r, α j := fun r hr ↦ by
        have hreq : r = ⟨(r.1 - 5) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
        have hle := hH.1 r
        have hne := ht0 ⟨r.1 - 5, by omega⟩
        rw [← hreq] at hne; omega
      by_cases ht1 : ∃ r : Fin 16, ∑ j ∈ cuboidMinSupport ⟨r.1 + 5, by omega⟩, α j = k + 1
      · obtain ⟨r, hsum⟩ := ht1; obtain ⟨σ, hσ, hσr⟩ := exists_sym_facet_orbit r
        refine canStep_of_equivMapDomain hσ ?_
        have hpos' : ∀ j : Fin 10, 1 ≤ (Finsupp.equivMapDomain σ α) j := fun j ↦ by
          rw [Finsupp.equivMapDomain_apply]; exact hpos (σ.symm j)
        have hge1' : ∀ r' : Fin 21, 5 ≤ r'.1 →
            k + 1 ≤ ∑ j ∈ cuboidMinSupport r', (Finsupp.equivMapDomain σ α) j := fun r' hr' ↦ by
          obtain ⟨r0, hr0⟩ := (isCuboidSym_symm hσ).2.1 r'
          have hST : ∀ j : Fin 10, j ∈ cuboidMinSupport r0 ↔ σ j ∈ cuboidMinSupport r' := fun j ↦ by
            simpa using (hr0 (σ j)).symm
          rw [sum_equivMapDomain hST α]
          have hr0_ge : 5 ≤ r0.1 := by
            by_contra hlt
            obtain ⟨p', hp'⟩ := hσ.2.2 ⟨r0.1, by omega⟩
            have hEq : cuboidMinSupport r' = cuboidMinSupport ⟨p'.1, by omega⟩ := by
              ext x
              have h1 := hST (σ.symm x); have h2 := hp' (σ.symm x)
              simp only [Equiv.apply_symm_apply] at h1 h2; exact h1.symm.trans h2
            have := cuboidMinSupport_card_four r' hr'
            have := cuboidMinSupport_card_two p'
            rw [hEq] at *; omega
          exact hge1 r0 hr0_ge
        have hacez :
            (Finsupp.equivMapDomain σ α) 0 + (Finsupp.equivMapDomain σ α) 2 +
              (Finsupp.equivMapDomain σ α) 4 + (Finsupp.equivMapDomain σ α) 8 = k + 1 := by
          have hEq := sum_equivMapDomain hσr α
          rw [hsum] at hEq; simp [cuboidMinSupport] at hEq
          simp only [Finsupp.equivMapDomain_apply]; omega
        exact canStep_case4 hk (inCuboidConeH_equivMapDomain hσ hH) hpos' hge1' hacez
      · push Not at ht1
        exact canStep_case1_interior hk2 hH hpos fun r hr ↦ by
          have hreq : r = ⟨(r.1 - 5) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 := hge1 r hr; have hne := ht1 ⟨r.1 - 5, by omega⟩
          rw [← hreq] at hne; omega

private lemma sum_update_inc {M : Type*} [AddCommMonoid M] (c : Fin 16 → ℕ) (i : Fin 16)
    (f : Fin 16 → M) :
    ∑ t : Fin 16, Function.update c i (c i + 1) t • f t = (∑ t : Fin 16, c t • f t) + f i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun t ↦ c t • f t) (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hcongr : ∑ t ∈ Finset.univ.erase i, Function.update c i (c i + 1) t • f t =
      ∑ t ∈ Finset.univ.erase i, c t • f t :=
    Finset.sum_congr rfl fun t ht ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [hcongr, add_smul, one_smul, add_right_comm]

private lemma cuboidConeH_decomp (k : ℕ) :
    ∀ α : Fin 10 →₀ ℕ, InCuboidConeH α k →
      ∃ (c : Fin 16 → ℕ) (m : ℕ),
        k = (∑ i, c i) + 2 * m ∧ (∑ i, c i • cuboidGenExp i) + m • cuboidUExp = α := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α hH
    by_cases hk : k = 0
    · subst hk; refine ⟨0, 0, by simp, ?_⟩
      ext j; obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hH.2; fin_cases j <;> simp <;> omega
    · rcases canStep_of_inCuboidConeH (by omega) hH with ⟨i, hle, hH'⟩ | ⟨hk2, hle, hH'⟩
      · obtain ⟨c, m, hkm, hα'⟩ := ih (k - 1) (by omega) (α - cuboidGenExp i) hH'
        refine ⟨Function.update c i (c i + 1), m, ?_, ?_⟩
        · have hc1 := sum_update_inc c i (fun _ ↦ (1 : ℕ))
          simp only [smul_eq_mul, mul_one] at hc1; omega
        · rw [sum_update_inc c i cuboidGenExp]
          rw [add_right_comm, hα', tsub_add_cancel_of_le hle]
      · obtain ⟨c, m, hkm, hα'⟩ := ih (k - 2) (by omega) (α - cuboidUExp) hH'
        refine ⟨c, m + 1, by omega, ?_⟩
        rw [add_smul, one_smul, ← add_assoc, hα', tsub_add_cancel_of_le hle]

/-- **Hilbert basis generating theorem for the rational cone `C ∩ ℕ¹¹`** (,
Section 4 lines 1064–1072, Appendix A lines 1220–1262): every integral cone point `(α, k)` is a
nonnegative integer linear combination of the 10 standard basis vectors `(e_j, 0)`, the 16
generator vectors `(γ_i, 1)`, and the degree-2 element `(u, 2)`. -/
theorem cuboidCone_hilbertBasis {α : Fin 10 →₀ ℕ} {k : ℕ} (h : InCuboidCone α k) :
    ∃ (c : Fin 16 → ℕ) (m : ℕ),
      k = (∑ i, c i) + 2 * m ∧ (∑ i, c i • cuboidGenExp i) + m • cuboidUExp ≤ α := by
  obtain ⟨α', hle, hH⟩ := cuboidCone_reduce_pairSums α k h
  obtain ⟨c, m, hkm, hα'⟩ := cuboidConeH_decomp k α' hH
  exact ⟨c, m, hkm, hα' ▸ hle⟩

/-- Exact characterization of integral points in the rational cone `C ∩ ℕ¹¹` via the 27 Hilbert
basis elements. -/
theorem inCuboidCone_iff_exists_decomp {α : Fin 10 →₀ ℕ} {k : ℕ} :
    InCuboidCone α k ↔
      ∃ (c : Fin 16 → ℕ) (m : ℕ),
        k = (∑ i, c i) + 2 * m ∧ (∑ i, c i • cuboidGenExp i) + m • cuboidUExp ≤ α := by
  refine ⟨cuboidCone_hilbertBasis, ?_⟩
  rintro ⟨c, m, rfl, hle⟩
  refine inCuboidCone_of_le ?_ hle
  have hsum : ∀ s : Finset (Fin 16),
      InCuboidCone (∑ i ∈ s, c i • cuboidGenExp i) (∑ i ∈ s, c i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact inCuboidCone_add
        (by simpa using inCuboidCone_nsmul (c a) (inCuboidCone_cuboidGenExp a)) ih
  exact inCuboidCone_add (hsum Finset.univ)
    (by rw [mul_comm]; exact inCuboidCone_nsmul m inCuboidCone_cuboidUExp)

private lemma cuboidGenSupport_not_disjoint_zw :
    ∀ a b : Fin 8,
      ¬ Disjoint (cuboidGenSupport ⟨a.1, by omega⟩) (cuboidGenSupport ⟨b.1 + 8, by omega⟩) := by
  decide
private lemma cuboidGenSupport_mem_8 :
    ∀ a : Fin 8, (8 : Fin 10) ∈ cuboidGenSupport ⟨a.1, by omega⟩ := by decide
private lemma cuboidGenSupport_mem_9 :
    ∀ b : Fin 8, (9 : Fin 10) ∈ cuboidGenSupport ⟨b.1 + 8, by omega⟩ := by decide
private lemma cuboidGenSupport_card_five :
    ∀ t : Fin 16, (cuboidGenSupport t).card = 5 := by decide

/-- No two generators of `I(Q₁₀)` have disjoint supports (equivalently, `u ∉ I(Q₁₀) ^ 2`). -/
theorem cuboidGenSupport_not_disjoint (i j : Fin 16) :
    ¬ Disjoint (cuboidGenSupport i) (cuboidGenSupport j) := by
  by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
  · exact fun hd ↦ Finset.disjoint_left.mp hd
      (cuboidGenSupport_mem_8 ⟨i.1, hi⟩) (cuboidGenSupport_mem_8 ⟨j.1, hj⟩)
  · have hj' : j = ⟨(j.1 - 8) + 8, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj']; exact cuboidGenSupport_not_disjoint_zw ⟨i.1, hi⟩ ⟨j.1 - 8, by omega⟩
  · have hi' : i = ⟨(i.1 - 8) + 8, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi']; exact fun hd ↦ cuboidGenSupport_not_disjoint_zw ⟨j.1, hj⟩ ⟨i.1 - 8, by omega⟩ hd.symm
  · have hi' : i = ⟨(i.1 - 8) + 8, by omega⟩ := Fin.ext (by dsimp; omega)
    have hj' : j = ⟨(j.1 - 8) + 8, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi', hj']; exact fun hd ↦ Finset.disjoint_left.mp hd
      (cuboidGenSupport_mem_9 ⟨i.1 - 8, by omega⟩) (cuboidGenSupport_mem_9 ⟨j.1 - 8, by omega⟩)

private lemma sum_ge_five_mul_of_inCuboidCone {α : Fin 10 →₀ ℕ} {k : ℕ} (h : InCuboidCone α k) :
    5 * k ≤ ∑ j : Fin 10, α j := by
  have hp0 : k ≤ α 0 + α 1 := by simpa [cuboidMinSupport] using h 0
  have hp1 : k ≤ α 2 + α 3 := by simpa [cuboidMinSupport] using h 1
  have hp2 : k ≤ α 4 + α 5 := by simpa [cuboidMinSupport] using h 2
  have hp3 : k ≤ α 6 + α 7 := by simpa [cuboidMinSupport] using h 3
  have hp4 : k ≤ α 8 + α 9 := by simpa [cuboidMinSupport] using h 4
  have hsum : ∑ j : Fin 10, α j =
      α 0 + α 1 + α 2 + α 3 + α 4 + α 5 + α 6 + α 7 + α 8 + α 9 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    simp [Fin.succ]; omega
  omega

/-- Exact identification of the Hilbert basis of `C ∩ ℕ¹¹` (, lines 1064–1072):
the irreducible elements of `C ∩ ℕ¹¹` are precisely the 27 elements `(e_j, 0)` (`j : Fin 10`),
`(γ_i, 1)` (`i : Fin 16`), and `(u, 2)`. -/
theorem isCuboidConeIrreducible_iff {α : Fin 10 →₀ ℕ} {k : ℕ} :
    IsCuboidConeIrreducible α k ↔
      (k = 0 ∧ ∃ j : Fin 10, α = Finsupp.single j 1) ∨
      (k = 1 ∧ ∃ i : Fin 16, α = cuboidGenExp i) ∨
      (k = 2 ∧ α = cuboidUExp) := by
  have heq0 : ∀ γ : Fin 10 →₀ ℕ, ∑ t : Fin 10, γ t = 0 → γ = 0 := fun γ h ↦ by
    ext t; simp only [Finsupp.coe_zero, Pi.zero_apply]
    have := Finset.single_le_sum (f := fun s : Fin 10 ↦ γ s) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ t)
    omega
  have hpos_of_sum : ∀ {n : ℕ} (f : Fin n → ℕ), 1 ≤ ∑ i : Fin n, f i → ∃ i : Fin n, 1 ≤ f i := by
    intro n f h; by_contra hall; push Not at hall
    have : ∑ i : Fin n, f i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
    omega
  constructor
  · intro ⟨hcone, hne, hirr⟩
    obtain ⟨c, m, hkm, hle⟩ := cuboidCone_hilbertBasis hcone
    let β : Fin 10 →₀ ℕ := (∑ i, c i • cuboidGenExp i) + m • cuboidUExp
    have hβcone : InCuboidCone β k := inCuboidCone_iff_exists_decomp.mpr ⟨c, m, hkm, le_rfl⟩
    have hrem : α = β + (α - β) := (add_tsub_cancel_of_le hle).symm
    rcases hirr β (α - β) k 0 hβcone (inCuboidCone_zero _) hrem (by omega) with
      ⟨_, hk0⟩ | ⟨hrem0, _⟩
    · left; refine ⟨hk0, ?_⟩
      have hαne : α ≠ 0 := hne.resolve_right (by omega)
      obtain ⟨j, hj⟩ := hpos_of_sum (fun t ↦ α t) (by by_contra h0; exact hαne (heq0 α (by omega)))
      have hle1 : Finsupp.single j (1 : ℕ) ≤ α := fun t ↦ by
        rw [Finsupp.single_apply]; split_ifs with ht
        · subst ht; exact hj
        · exact Nat.zero_le _
      have hsplit : α = Finsupp.single j (1 : ℕ) + (α - Finsupp.single j (1 : ℕ)) :=
        (add_tsub_cancel_of_le hle1).symm
      rcases hirr (Finsupp.single j 1) (α - Finsupp.single j 1) 0 0
          (inCuboidCone_zero _) (inCuboidCone_zero _) hsplit hk0 with ⟨hs0, _⟩ | ⟨hr0, _⟩
      · exfalso; have := congrArg (· j) hs0; simp at this
      · exact ⟨j, by rw [hsplit, hr0, add_zero]⟩
    · have hαβ : α = β := by rw [hrem, hrem0, add_zero]
      by_cases hm : 1 ≤ m
      · right; right
        let β' : Fin 10 →₀ ℕ := (∑ i, c i • cuboidGenExp i) + (m - 1) • cuboidUExp
        have hsplit : α = cuboidUExp + β' := by
          rw [hαβ]; dsimp [β, β']; have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm1, add_smul, one_smul]
          rw [add_comm ((m - 1) • cuboidUExp), add_left_comm]
        rcases hirr cuboidUExp β' 2 (k - 2) inCuboidCone_cuboidUExp
            (inCuboidCone_iff_exists_decomp.mpr ⟨c, m - 1, by omega, le_rfl⟩)
            hsplit (by omega) with ⟨_, h2⟩ | ⟨hβ'0, hk2⟩
        · omega
        · exact ⟨by omega, by rw [hsplit, hβ'0, add_zero]⟩
      · have hm0 : m = 0 := by omega
        have hkpos : 1 ≤ ∑ i : Fin 16, c i := by
          by_contra h0
          have hc0 : ∀ i : Fin 16, c i = 0 := fun i ↦ by
            have := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          exact hne.elim (fun h ↦ h (hαβ.trans (by simp [β, hm0, hc0]))) (fun h ↦ h (by omega))
        obtain ⟨i, hi⟩ := hpos_of_sum c hkpos
        right; left
        let c' : Fin 16 → ℕ := Function.update c i (c i - 1)
        let β' : Fin 10 →₀ ℕ := ∑ t : Fin 16, c' t • cuboidGenExp t
        have hc_upd : Function.update c' i (c' i + 1) = c := by
          ext t; by_cases ht : t = i
          · subst ht; simp only [c', Function.update_self]; omega
          · simp [c', Function.update_of_ne ht]
        have hcsum : ∑ t : Fin 16, c t = (∑ t : Fin 16, c' t) + 1 := by
          have := sum_update_inc c' i (fun _ ↦ (1 : ℕ))
          simp only [hc_upd, smul_eq_mul, mul_one] at this; exact this
        have hsplit : α = cuboidGenExp i + β' := by
          rw [hαβ]; dsimp [β, β']; rw [hm0, zero_smul, add_zero]
          have := sum_update_inc c' i cuboidGenExp
          rw [hc_upd] at this; rw [this, add_comm]
        rcases hirr (cuboidGenExp i) β' 1 (k - 1) (inCuboidCone_cuboidGenExp i)
            (inCuboidCone_iff_exists_decomp.mpr ⟨c', 0, by omega, by simp [β']⟩)
            hsplit (by omega) with ⟨_, h1⟩ | ⟨hβ'0, hk1⟩
        · omega
        · exact ⟨by omega, i, by rw [hsplit, hβ'0, add_zero]⟩
  · rintro (⟨rfl, j, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨inCuboidCone_zero _, Or.inl (by intro h; have := congrArg (· j) h; simp at this), ?_⟩
      intro α₁ α₂ k₁ k₂ _ _ hα hk
      have hsum : (∑ t : Fin 10, α₁ t) + ∑ t : Fin 10, α₂ t = 1 := by
        rw [← Finset.sum_add_distrib]
        have heq : ∀ t : Fin 10, α₁ t + α₂ t = Finsupp.single j (1 : ℕ) t :=
          fun t ↦ (congrArg (· t) hα).symm
        simp [heq]
      by_cases h1 : ∑ t : Fin 10, α₁ t = 0
      · exact Or.inl ⟨heq0 α₁ h1, by omega⟩
      · exact Or.inr ⟨heq0 α₂ (by omega), by omega⟩
    · refine ⟨inCuboidCone_cuboidGenExp i, Or.inr one_ne_zero, ?_⟩
      intro α₁ α₂ k₁ k₂ h1 h2 hα hk
      have hsum : (∑ t : Fin 10, α₁ t) + ∑ t : Fin 10, α₂ t = 5 := by
        rw [← Finset.sum_add_distrib]
        have heq : ∀ t : Fin 10, α₁ t + α₂ t = cuboidGenExp i t := fun t ↦ (congrArg (· t) hα).symm
        simp_rw [heq]; simpa [cuboidGenExp_apply] using cuboidGenSupport_card_five i
      by_cases hk1 : k₁ = 0
      · have := sum_ge_five_mul_of_inCuboidCone ((by omega : k₂ = 1) ▸ h2)
        exact Or.inl ⟨heq0 α₁ (by omega), hk1⟩
      · have := sum_ge_five_mul_of_inCuboidCone ((by omega : k₁ = 1) ▸ h1)
        exact Or.inr ⟨heq0 α₂ (by omega), by omega⟩
    · refine ⟨inCuboidCone_cuboidUExp, Or.inr (by decide), ?_⟩
      intro α₁ α₂ k₁ k₂ h1 h2 hα hk
      have hsum : (∑ t : Fin 10, α₁ t) + ∑ t : Fin 10, α₂ t = 10 := by
        rw [← Finset.sum_add_distrib]
        have heq : ∀ t : Fin 10, α₁ t + α₂ t = cuboidUExp t := fun t ↦ (congrArg (· t) hα).symm
        simp [heq]
      by_cases hk1 : k₁ = 0
      · have := sum_ge_five_mul_of_inCuboidCone ((by omega : k₂ = 2) ▸ h2)
        exact Or.inl ⟨heq0 α₁ (by omega), hk1⟩
      · by_cases hk2 : k₂ = 0
        · have := sum_ge_five_mul_of_inCuboidCone ((by omega : k₁ = 2) ▸ h1)
          exact Or.inr ⟨heq0 α₂ (by omega), hk2⟩
        · exfalso
          have hgen_le :
              ∀ γ : Fin 10 →₀ ℕ, InCuboidCone γ 1 → ∃ i : Fin 16, cuboidGenExp i ≤ γ := by
            intro γ hγ; obtain ⟨c, m, hkm, hle⟩ := cuboidCone_hilbertBasis hγ
            have hm0 : m = 0 := by omega
            obtain ⟨i, hi⟩ := hpos_of_sum c (by omega)
            refine ⟨i, fun j ↦ ?_⟩
            have hstep : (∑ t : Fin 16, c t • cuboidGenExp t) j ≤ γ j := by
              simpa [hm0] using hle j
            rw [finsupp_finset_sum_apply] at hstep
            exact ((Nat.le_mul_of_pos_left _ hi).trans
              (Finset.single_le_sum (f := fun t : Fin 16 ↦ (c t • cuboidGenExp t) j)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))).trans hstep
          obtain ⟨i₁, hg1⟩ := hgen_le α₁ ((by omega : k₁ = 1) ▸ h1)
          obtain ⟨i₂, hg2⟩ := hgen_le α₂ ((by omega : k₂ = 1) ▸ h2)
          apply cuboidGenSupport_not_disjoint i₁ i₂
          rw [Finset.disjoint_left]; intro j hj1 hj2
          have hsumj : cuboidGenExp i₁ j + cuboidGenExp i₂ j ≤ α₁ j + α₂ j :=
            Nat.add_le_add (hg1 j) (hg2 j)
          have hu : α₁ j + α₂ j = 1 := by simpa using (congrArg (· j) hα).symm
          simp [hj1, hj2] at hsumj; omega

end HilbertBasis

/-! ### 4. Symbolic Power Formula for `I(Q₁₀)` -/

section SymbolicPowers

lemma cuboidU_mem_minimalSymbolicPow_two (K : Type*)
    [CommRing K] [IsDomain K] [IsNoetherianRing K] :
    cuboidU K ∈ (cuboidQ10 K).minimalSymbolicPow 2 := by
  rw [cuboidU_def, monomial_one_mem_minimalSymbolicPow_cuboidQ10_iff]
  exact inCuboidCone_cuboidUExp

private lemma cuboidU_pow_mem_minimalSymbolicPow (K : Type*)
    [CommRing K] [IsDomain K] [IsNoetherianRing K] (j : ℕ) :
    cuboidU K ^ j ∈ (cuboidQ10 K).minimalSymbolicPow (2 * j) := by
  induction j with
  | zero => rw [pow_zero, mul_zero, Ideal.minimalSymbolicPow_zero]; exact Submodule.mem_top
  | succ j ih =>
    rw [pow_succ, mul_add, mul_one]
    exact Ideal.minimalSymbolicPow_mul_le (cuboidQ10 K) (2 * j) 2
      (Ideal.mul_mem_mul ih (cuboidU_mem_minimalSymbolicPow_two K))

private lemma monomial_mem_pow_of_eq {K : Type*} [CommRing K]
    (c : Fin 16 → ℕ) (s : Finset (Fin 16)) {γ : Fin 10 →₀ ℕ} {n : ℕ}
    (hγ : γ = ∑ i ∈ s, c i • cuboidGenExp i) (hn : n = ∑ i ∈ s, c i) :
    monomial γ (1 : K) ∈ cuboidQ10 K ^ n := by
  subst hγ; subst hn
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_add, ← mul_one (1 : K),
      ← monomial_mul_monomial]
    refine Ideal.mul_mem_mul ?_ ih
    have hpow : monomial (c a • cuboidGenExp a) (1 : K) =
        monomial (cuboidGenExp a) (1 : K) ^ (c a) := by
      induction c a with
      | zero => rw [zero_smul, pow_zero, monomial_zero', map_one]
      | succ d ihd => rw [pow_succ, ← ihd, monomial_mul_monomial, mul_one, add_smul, one_smul]
    rw [hpow]
    exact Ideal.pow_mem_pow (monomial_cuboidGenExp_mem_cuboidQ10 K a) (c a)

/-- Symbolic power formula for `I(Q₁₀)`: for every `k : ℕ`,
`I(Q₁₀)^{(k)} = ∑_{j = 0}^{⌊k / 2⌋} (u ^ j) * I(Q₁₀) ^ (k - 2 * j)`. -/
theorem minimalSymbolicPow_cuboidQ10 (K : Type*) [CommRing K] [IsDomain K] [IsNoetherianRing K]
    (k : ℕ) :
    (cuboidQ10 K).minimalSymbolicPow k =
      ⨆ j ∈ Finset.range (k / 2 + 1),
        Ideal.span {cuboidU K ^ j} * cuboidQ10 K ^ (k - 2 * j) := by
  apply le_antisymm
  · rw [(isMonomialIdeal_minimalSymbolicPow_cuboidQ10 K k).eq_span_monomial, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe]
    obtain ⟨c, m, hkm, hle⟩ := cuboidCone_hilbertBasis
      (monomial_one_mem_minimalSymbolicPow_cuboidQ10_iff.mp hα)
    have hm_mem : m ∈ Finset.range (k / 2 + 1) := Finset.mem_range.mpr (by omega)
    have hksub : k - 2 * m = ∑ i : Fin 16, c i := by omega
    refine le_iSup₂ (f := fun j _ ↦ Ideal.span {cuboidU K ^ j} * cuboidQ10 K ^ (k - 2 * j))
      m hm_mem ?_
    let β : Fin 10 →₀ ℕ := (∑ i : Fin 16, c i • cuboidGenExp i) + m • cuboidUExp
    have hfactor : monomial α (1 : K) =
        monomial (α - β) (1 : K) *
          (cuboidU K ^ m * monomial (∑ i : Fin 16, c i • cuboidGenExp i) (1 : K)) := by
      rw [cuboidU_pow, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      congr 1
      have h1 : (α - β) + (m • cuboidUExp + ∑ i : Fin 16, c i • cuboidGenExp i) =
          (α - β) + β := by dsimp [β]; rw [add_comm (m • cuboidUExp)]
      rw [h1, tsub_add_cancel_of_le hle]
    dsimp only
    rw [hfactor]
    refine Ideal.mul_mem_left _ _ ?_
    apply Ideal.mul_mem_mul
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact monomial_mem_pow_of_eq c Finset.univ rfl hksub
  · refine iSup₂_le fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have h1 : Ideal.span {cuboidU K ^ j} ≤ (cuboidQ10 K).minimalSymbolicPow (2 * j) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (cuboidU_pow_mem_minimalSymbolicPow K j))
    have h2 : cuboidQ10 K ^ (k - 2 * j) ≤ (cuboidQ10 K).minimalSymbolicPow (k - 2 * j) :=
      Ideal.pow_le_minimalSymbolicPow (cuboidQ10 K) (k - 2 * j)
    have h3 : (cuboidQ10 K).minimalSymbolicPow (2 * j) *
        (cuboidQ10 K).minimalSymbolicPow (k - 2 * j) ≤ (cuboidQ10 K).minimalSymbolicPow k := by
      have hadd : 2 * j + (k - 2 * j) = k := by omega
      conv_rhs => rw [← hadd]
      exact Ideal.minimalSymbolicPow_mul_le (cuboidQ10 K) (2 * j) (k - 2 * j)
    exact (Ideal.mul_mono h1 h2).trans h3

end SymbolicPowers

end Papers.arxiv_2610_27916
