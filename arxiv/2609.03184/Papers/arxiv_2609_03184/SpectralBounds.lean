module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "On uniquely colorable
   Cayley graphs", arXiv:2609.03184 (v1), https://arxiv.org/abs/2609.03184. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03184.Defs
public import PaperLib.Combinatorics.SpectralGraph.CaoHong
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.SplitSpread

import PaperLib.Combinatorics.AssociationScheme.LovaszTheta

/-!
# Hoffman Spectral Bounds, Minimal-Spread Circulants, and Extremal Eigenvalues of `G_p`

This module formalizes the spectral bounds, motivating minimal-spread integral circulant family,
and extremal adjacency spectrum of `G_p = ICG_{12p}({2, p})` from Section 3 of Milan Bašić,
*"On uniquely colorable Cayley graphs"*, `arXiv:2609.03184v1` (`arXiv:2609.03184`), under standard
Lean axioms:

1. **Hoffman ratio bound and spread trade-off (`\label{eq:hoffman-tradeoff}`)**: for any nonempty
   finite `k`-regular (`1 ≤ k`) simple graph `G`, `λ_max(G) = k`, `λ_min(G) < 0`, and
   `α(G) ≤ |V| / (1 - λ_max(G) / λ_min(G)) = |V| * |λ_min(G)| / S(G)`.
2. **Minimal-spread family `G_min = ICG_{12p}({3p, 4p, 12})` (`gMinDivisors`, `gMinGraph`)**: for
   every prime `p ≥ 5`, connectedness, regularity of degree `p + 3`, `λ_max = p + 3`, `λ_min = -4`,
   spread `S(G_min) = p + 7`, Hoffman upper bound `α(G_min) ≤ 48p / (p + 7)`, and at `p = 5`
   (`n = 60`) the exact combinatorial invariants `α = 12`, `ω = 5`, and `χ = 5` demonstrating
   tightness gap of the Hoffman bound (`12 < 20`) alongside `χ = ω = 5`.
3. **Degree, minimum eigenvalue, spread, and Hoffman bound of `G_p = ICG_{12p}({2, p})`
   (`\label{lem:min_eigenvalue}`)**: for every prime `p ≥ 5`, `(2p + 2)`-regularity,
   `λ_max(G_p) = 2p + 2`, exact Ramanujan-sum minimum `λ_min(G_p) = 2 - 2p` attained at frequency
   `j = 3p` (with complex and real eigenvectors), spread `S(G_p) = 4p`, and Hoffman bound
   `α(G_p) ≤ 6(p - 1)`.

## Main declarations

* `Papers.«arxiv-2609.03184».graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue`,
  `Papers.«arxiv-2609.03184».adjSpectralRadius_eq_of_isRegularOfDegree`,
  `Papers.«arxiv-2609.03184».adjMinEigenvalue_lt_zero_of_isRegularOfDegree`,
  `Papers.«arxiv-2609.03184».hoffman_tradeoff_eq`,
  `Papers.«arxiv-2609.03184».indepNum_le_hoffman_spread`,
  `Papers.«arxiv-2609.03184».indepNum_le_hoffman_ratio`
* `Papers.«arxiv-2609.03184».gMinDivisors`, `Papers.«arxiv-2609.03184».gMinGraph`,
  `Papers.«arxiv-2609.03184».connected_gMinGraph`,
  `Papers.«arxiv-2609.03184».isRegularOfDegree_gMinGraph`,
  `Papers.«arxiv-2609.03184».adjSpectralRadius_gMinGraph`,
  `Papers.«arxiv-2609.03184».adjMinEigenvalue_gMinGraph`,
  `Papers.«arxiv-2609.03184».graphSpread_gMinGraph`,
  `Papers.«arxiv-2609.03184».indepNum_gMinGraph_le_hoffman`,
  `Papers.«arxiv-2609.03184».hoffman_gMinGraph_five`,
  `Papers.«arxiv-2609.03184».indepNum_gMinGraph_five`,
  `Papers.«arxiv-2609.03184».cliqueNum_gMinGraph_five`,
  `Papers.«arxiv-2609.03184».chromaticNumber_gMinGraph_five`
* `Papers.«arxiv-2609.03184».isRegularOfDegree_gpGraph`,
  `Papers.«arxiv-2609.03184».adjSpectralRadius_gpGraph`,
  `Papers.«arxiv-2609.03184».circulantEigenvalue_gpGraph_three_mul`,
  `Papers.«arxiv-2609.03184».two_sub_two_mul_le_ramanujan_gpGraph`,
  `Papers.«arxiv-2609.03184».adjMinEigenvalue_gpGraph`,
  `Papers.«arxiv-2609.03184».adjMatrix_gpGraph_mulVec_three_mul`,
  `Papers.«arxiv-2609.03184».adjMatrix_real_gpGraph_mulVec_three_mul`,
  `Papers.«arxiv-2609.03184».graphSpread_gpGraph`,
  `Papers.«arxiv-2609.03184».indepNum_gpGraph_le_hoffman`

## Source correspondence

Corresponds to `DML-Template.tex` (`arXiv:2609.03184v1`),
Section 3 (`DML-Template.tex:217-270`):
* Hoffman ratio bound and spread trade-off (`\label{eq:hoffman-tradeoff}`,
  `DML-Template.tex:217-220`): `graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue`,
  `adjSpectralRadius_eq_of_isRegularOfDegree`,
  `adjMinEigenvalue_lt_zero_of_isRegularOfDegree`, `hoffman_tradeoff_eq`,
  `indepNum_le_hoffman_spread`, `indepNum_le_hoffman_ratio`.
* Minimal-spread integral circulant family `G_min = ICG_{12p}({3p, 4p, 12})` and its `p = 5`
  instance (`DML-Template.tex:224-236`): `gMinDivisors`, `gMinGraph`, `connected_gMinGraph`,
  `isRegularOfDegree_gMinGraph`, `adjSpectralRadius_gMinGraph`, `adjMinEigenvalue_gMinGraph`,
  `graphSpread_gMinGraph`, `indepNum_gMinGraph_le_hoffman`, `hoffman_gMinGraph_five`,
  `indepNum_gMinGraph_five`, `cliqueNum_gMinGraph_five`, `chromaticNumber_gMinGraph_five`.
* Degree, Lemma 3.1 (`\label{lem:min_eigenvalue}`), spread, and Hoffman bound of `G_p`
  (`DML-Template.tex:239-270`): `isRegularOfDegree_gpGraph`, `adjSpectralRadius_gpGraph`,
  `circulantEigenvalue_gpGraph_three_mul`, `two_sub_two_mul_le_ramanujan_gpGraph`,
  `adjMinEigenvalue_gpGraph`, `adjMatrix_gpGraph_mulVec_three_mul`,
  `adjMatrix_real_gpGraph_mulVec_three_mul`, `graphSpread_gpGraph`,
  `indepNum_gpGraph_le_hoffman`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.03184/README.md` under `## Formalization Notes`).
-/

public section

open scoped BigOperators ArithmeticFunction Pointwise

namespace Papers.arxiv_2609_03184

/-! ### 1. Hoffman Ratio Bound and Spread Trade-Off -/

/-- The adjacency spectral spread `G.graphSpread` equals
`G.adjSpectralRadius - G.adjMinEigenvalue`. -/
theorem graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.graphSpread = G.adjSpectralRadius - G.adjMinEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.graphSpread_of_subsingleton, G.adjSpectralRadius_isEmpty, G.adjMinEigenvalue_isEmpty,
      sub_zero]
  · rw [G.graphSpread_eq_maxEigenvalue_sub_minEigenvalue, G.adjSpectralRadius_eq_maxEigenvalue,
      G.adjMinEigenvalue_def]

section HoffmanTradeoff

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On any nonempty finite `k`-regular simple graph `G`, the adjacency spectral radius
`G.adjSpectralRadius` equals `k`. -/
theorem adjSpectralRadius_eq_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjSpectralRadius = (k : ℝ) := by
  rw [G.adjSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (v := Function.const V (1 : ℝ)) (fun i j ↦ ?_) (fun _ ↦ zero_lt_one) ?_
  · rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  · ext v
    simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

/-- On any nonempty finite `k`-regular simple graph `G` of positive degree `1 ≤ k`, the least
adjacency eigenvalue `G.adjMinEigenvalue` is strictly negative. -/
theorem adjMinEigenvalue_lt_zero_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    G.adjMinEigenvalue < 0 := by
  classical
  rw [G.adjMinEigenvalue_eq_adjEigenvalues_last, SimpleGraph.adjEigenvalues_def]
  exact G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk

/-- Algebraic identity rewriting the Hoffman ratio `|V| / (1 - λ_max(G) / λ_min(G))` as the
absolute-least-eigenvalue / spread trade-off `|V| * |λ_min(G)| / S(G)` whenever `λ_min(G) < 0`. -/
theorem hoffman_tradeoff_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : G.adjMinEigenvalue < 0) :
    (Fintype.card V : ℝ) / (1 - G.adjSpectralRadius / G.adjMinEigenvalue) =
      (Fintype.card V : ℝ) * |G.adjMinEigenvalue| / G.graphSpread := by
  have hmax_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  have hmin_ne : G.adjMinEigenvalue ≠ 0 := hmin.ne
  have hspread_pos : 0 < G.adjSpectralRadius - G.adjMinEigenvalue := by linarith
  have hratio_ne : 1 - G.adjSpectralRadius / G.adjMinEigenvalue ≠ 0 := by
    intro hzero
    have hdiv : G.adjSpectralRadius / G.adjMinEigenvalue = 1 := by linarith
    have heq : G.adjSpectralRadius = G.adjMinEigenvalue := (div_eq_one_iff_eq hmin_ne).mp hdiv
    linarith
  rw [graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue, abs_of_neg hmin,
    div_eq_div_iff hratio_ne hspread_pos.ne']
  field_simp [hmin_ne]
  ring

/-- **Hoffman spread bound**: for any nonempty finite `k`-regular (`1 ≤ k`) simple graph `G`,
`(G.indepNum : ℝ) ≤ |V| * |λ_min(G)| / S(G)`. -/
theorem indepNum_le_hoffman_spread [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * |G.adjMinEigenvalue| / G.graphSpread := by
  have hhoff := G.indepNum_le_hoffman_ratio hreg hk
  dsimp only at hhoff
  have hμ : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = G.adjMinEigenvalue := by
    rw [G.adjMinEigenvalue_eq_adjEigenvalues_last, SimpleGraph.adjEigenvalues_def]
  rw [hμ] at hhoff
  have hmin : G.adjMinEigenvalue < 0 := adjMinEigenvalue_lt_zero_of_isRegularOfDegree hreg hk
  have hmax : G.adjSpectralRadius = (k : ℝ) := adjSpectralRadius_eq_of_isRegularOfDegree hreg
  have hrhs : -(Fintype.card V : ℝ) * G.adjMinEigenvalue / ((k : ℝ) - G.adjMinEigenvalue) =
      (Fintype.card V : ℝ) * |G.adjMinEigenvalue| / G.graphSpread := by
    rw [graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue, hmax, abs_of_neg hmin]
    ring
  rwa [← hrhs]

/-- **Hoffman ratio bound**: for any nonempty finite `k`-regular (`1 ≤ k`) simple graph `G`,
`(G.indepNum : ℝ) ≤ |V| / (1 - λ_max(G) / λ_min(G))`. -/
theorem indepNum_le_hoffman_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / (1 - G.adjSpectralRadius / G.adjMinEigenvalue) := by
  classical
  rw [hoffman_tradeoff_eq (adjMinEigenvalue_lt_zero_of_isRegularOfDegree hreg hk)]
  exact indepNum_le_hoffman_spread hreg hk

end HoffmanTradeoff

/-! ### 2. Ramanujan-Sum Helpers and ICG Minimum-Eigenvalue Criterion -/

private lemma isRegularOfDegree_congr {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [hG : DecidableRel G.Adj] [hH : DecidableRel H.Adj] (h : G = H) {d : ℕ} :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  subst h
  rw [Subsingleton.elim hG hH]

private lemma intRamanujanSum_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ZMod.intRamanujanSum p k = if p ∣ k then ((p - 1 : ℕ) : ℤ) else -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := ZMod.ramanujanSum_natCast_eq_intRamanujanSum p k
  rw [ZMod.ramanujanSum_prime] at h
  by_cases hdvd : p ∣ k
  · have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hdvd
    simp only [hk0, ↓reduceIte] at h
    simp only [hdvd, ↓reduceIte]
    exact_mod_cast h.symm
  · have hkne : (k : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k p).mp hdvd
    simp only [hkne, ↓reduceIte] at h
    simp only [hdvd, ↓reduceIte]
    exact_mod_cast h.symm

private lemma intRamanujanSum_four (k : ℕ) :
    ZMod.intRamanujanSum 4 k = if 4 ∣ k then 2 else if 2 ∣ k then -2 else 0 := by
  have hdvd4 : Nat.gcd k 4 ∣ 4 := Nat.gcd_dvd_right k 4
  have hdvdk : Nat.gcd k 4 ∣ k := Nat.gcd_dvd_left k 4
  have hpos : 1 ≤ Nat.gcd k 4 := Nat.gcd_pos_of_pos_right k (by decide)
  have hle : Nat.gcd k 4 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  rw [intRamanujanSum_holder_nat 4 k]
  interval_cases g : Nat.gcd k 4
  · have hnot2 : ¬ 2 ∣ k := fun h2 ↦ by
      have := Nat.le_of_dvd one_pos (g ▸ Nat.dvd_gcd h2 (by decide : 2 ∣ 4))
      omega
    have hnot4 : ¬ 4 ∣ k := fun h4 ↦ hnot2 ((by decide : 2 ∣ 4).trans h4)
    simp [hnot4, hnot2,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide : ¬ Squarefree (4 : ℕ))]
  · have h2 : 2 ∣ k := g ▸ hdvdk
    have hnot4 : ¬ 4 ∣ k := fun h4 ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 2) (g ▸ Nat.dvd_gcd h4 dvd_rfl)
      omega
    simp [hnot4, h2, show 4 / 2 = 2 from rfl,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, (by decide : (4 : ℕ).totient = 2)]
  · exfalso
    exact (by decide : ¬ 3 ∣ 4) (g ▸ hdvd4)
  · have h4 : 4 ∣ k := g ▸ hdvdk
    simp [h4, show 4 / 4 = 1 from rfl, (by decide : (4 : ℕ).totient = 2)]

private lemma adjMinEigenvalue_icgGraph_eq {n : ℕ} [NeZero n] (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∣ n ∧ d < n) (m : ℤ)
    (hle : ∀ j : ZMod n, m ≤ ∑ d ∈ D, ZMod.intRamanujanSum (n / d) j.val)
    (hex : ∃ j₀ : ZMod n, ∑ d ∈ D, ZMod.intRamanujanSum (n / d) j₀.val = m) :
    (SimpleGraph.icgGraph n (D : Set ℕ)).adjMinEigenvalue = (m : ℝ) := by
  rw [SimpleGraph.adjMinEigenvalue_eq_adjEigenvalues_last]
  let last : Fin (Fintype.card (ZMod n)) :=
    ⟨Fintype.card (ZMod n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  apply le_antisymm
  · obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨i, hi⟩ := (SimpleGraph.mem_range_adjEigenvalues_icgGraph_iff D hD (m : ℝ)).mpr
      ⟨j₀, by exact_mod_cast hj₀⟩
    calc
      (SimpleGraph.icgGraph n (D : Set ℕ)).adjEigenvalues last ≤
          (SimpleGraph.icgGraph n (D : Set ℕ)).adjEigenvalues i :=
        (SimpleGraph.icgGraph n (D : Set ℕ)).adjEigenvalues_antitone
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
      _ = (m : ℝ) := hi
  · obtain ⟨j, hj⟩ := (SimpleGraph.mem_range_adjEigenvalues_icgGraph_iff D hD _).mp ⟨last, rfl⟩
    rw [← hj]
    exact_mod_cast hle j

/-! ### 3. Motivating Minimal-Spread Family `G_min = ICG_{12p}({3p, 4p, 12})` -/

/-- Defining divisor finset `{3 * p, 4 * p, 12}` of the minimal-spread integral circulant graph
`G_min = ICG_{12p}({3p, 4p, 12})`. -/
def gMinDivisors (p : ℕ) : Finset ℕ :=
  {3 * p, 4 * p, 12}

/-- Definitional expansion of `gMinDivisors`. -/
theorem gMinDivisors_def (p : ℕ) : gMinDivisors p = {3 * p, 4 * p, 12} := by
  rfl

/-- Membership characterization for `gMinDivisors`. -/
@[simp, grind =]
theorem mem_gMinDivisors_iff {p d : ℕ} :
    d ∈ gMinDivisors p ↔ d = 3 * p ∨ d = 4 * p ∨ d = 12 := by
  rw [gMinDivisors_def]
  simp

/-- Coercion of `gMinDivisors p` to `Set ℕ`. -/
@[simp]
theorem coe_gMinDivisors (p : ℕ) :
    ((gMinDivisors p : Finset ℕ) : Set ℕ) = {3 * p, 4 * p, 12} := by
  rw [gMinDivisors_def]
  simp

/-- The minimal-spread integral circulant graph `G_min = ICG_{12p}({3p, 4p, 12})` on vertex set
`ZMod (12 * p)`. -/
def gMinGraph (p : ℕ) [NeZero (12 * p)] : SimpleGraph (ZMod (12 * p)) :=
  SimpleGraph.icgGraph (12 * p) ({3 * p, 4 * p, 12} : Set ℕ)

/-- Definitional expansion of `gMinGraph`. -/
theorem gMinGraph_def (p : ℕ) [NeZero (12 * p)] :
    gMinGraph p = SimpleGraph.icgGraph (12 * p) ({3 * p, 4 * p, 12} : Set ℕ) := by
  rfl

/-- `DecidableRel` instance for `(gMinGraph p).Adj`. -/
instance instDecidableRelGMinGraphAdj (p : ℕ) [NeZero (12 * p)] :
    DecidableRel (gMinGraph p).Adj := by
  rw [gMinGraph_def]
  infer_instance

/-- Rewrites `gMinGraph p` using `(gMinDivisors p : Set ℕ)`. -/
theorem gMinGraph_eq_icgGraph_gMinDivisors (p : ℕ) [NeZero (12 * p)] :
    gMinGraph p = SimpleGraph.icgGraph (12 * p) (gMinDivisors p : Set ℕ) := by
  rw [gMinGraph_def, coe_gMinDivisors]

/-- Adjacency characterization in `gMinGraph p`: distinct `x, y : ZMod (12 * p)` are adjacent iff
`Nat.gcd (x - y).val (12 * p)` equals `3 * p`, `4 * p`, or `12`. -/
@[simp, grind =]
theorem gMinGraph_adj {p : ℕ} [NeZero (12 * p)] {x y : ZMod (12 * p)} :
    (gMinGraph p).Adj x y ↔
      x ≠ y ∧
        (Nat.gcd (x - y).val (12 * p) = 3 * p ∨
          Nat.gcd (x - y).val (12 * p) = 4 * p ∨
          Nat.gcd (x - y).val (12 * p) = 12) := by
  rw [gMinGraph_def, SimpleGraph.icgGraph_adj]
  simp

private lemma gMinDivisors_dvd_and_lt {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ d ∈ gMinDivisors p, d ∣ 12 * p ∧ d < 12 * p := by
  intro d hd
  rcases mem_gMinDivisors_iff.mp hd with rfl | rfl | rfl
  · exact ⟨⟨4, by ring⟩, by omega⟩
  · exact ⟨⟨3, by ring⟩, by omega⟩
  · exact ⟨⟨p, by ring⟩, by omega⟩

private lemma gMinDivisors_gcd_eq_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gMinDivisors p).gcd id = 1 := by
  have hg3 : (gMinDivisors p).gcd id ∣ 3 * p := Finset.gcd_dvd (by simp)
  have hg4 : (gMinDivisors p).gcd id ∣ 4 * p := Finset.gcd_dvd (by simp)
  have hg12 : (gMinDivisors p).gcd id ∣ 12 := Finset.gcd_dvd (by simp)
  have hgp : (gMinDivisors p).gcd id ∣ p := by
    simpa [show 4 * p - 3 * p = p by omega] using Nat.dvd_sub hg4 hg3
  have hcop : Nat.Coprime p 12 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hp12 ↦ by
      rcases hp.dvd_mul.mp (show p ∣ 4 * 3 from hp12) with hp4 | hp3
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
        have := Nat.le_of_dvd (by decide) hp2
        omega
      · have := Nat.le_of_dvd (by decide) hp3
        omega
  exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgp hg12)

private lemma sum_gMinDivisors {M : Type*} [AddCommMonoid M] {p : ℕ} (hp5 : 5 ≤ p) (f : ℕ → M) :
    ∑ d ∈ gMinDivisors p, f d = f (3 * p) + f (4 * p) + f 12 := by
  rw [gMinDivisors_def, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton, add_assoc]

private lemma div_three_mul_twelve {p : ℕ} (hp : 0 < p) : 12 * p / (3 * p) = 4 := by
  rw [show 12 * p = 4 * (3 * p) by ring]
  exact Nat.mul_div_cancel 4 (by omega)

private lemma div_four_mul_twelve {p : ℕ} (hp : 0 < p) : 12 * p / (4 * p) = 3 := by
  rw [show 12 * p = 3 * (4 * p) by ring]
  exact Nat.mul_div_cancel 3 (by omega)

/-- For every prime `p ≥ 5`, `gMinGraph p` is connected (`gcd(3p, 4p, 12) = 1`). -/
theorem connected_gMinGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gMinGraph p).Connected := by
  rw [gMinGraph_eq_icgGraph_gMinDivisors,
    SimpleGraph.connected_icgGraph_iff (by omega) (gMinDivisors p)
      (gMinDivisors_dvd_and_lt hp5)]
  exact gMinDivisors_gcd_eq_one hp hp5

/-- For every prime `p ≥ 5`, `gMinGraph p = ICG_{12p}({3p, 4p, 12})` is regular of degree
`p + 3 = φ(4) + φ(3) + φ(p)`. -/
theorem isRegularOfDegree_gMinGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gMinGraph p).IsRegularOfDegree (p + 3) := by
  have hdeg : ∑ d ∈ gMinDivisors p, (12 * p / d).totient = p + 3 := by
    rw [sum_gMinDivisors hp5, div_three_mul_twelve hp.pos, div_four_mul_twelve hp.pos,
      Nat.mul_div_cancel_left p (by decide : 0 < 12), (by decide : (4 : ℕ).totient = 2),
      (by decide : (3 : ℕ).totient = 2), Nat.totient_prime hp]
    omega
  rw [isRegularOfDegree_congr (gMinGraph_eq_icgGraph_gMinDivisors p), ← hdeg]
  exact SimpleGraph.isRegularOfDegree_icgGraph (gMinDivisors p) (gMinDivisors_dvd_and_lt hp5)

/-- For every prime `p ≥ 5`, the adjacency spectral radius of `gMinGraph p` is `p + 3`. -/
theorem adjSpectralRadius_gMinGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gMinGraph p).adjSpectralRadius = (p : ℝ) + 3 := by
  rw [adjSpectralRadius_eq_of_isRegularOfDegree (isRegularOfDegree_gMinGraph hp hp5)]
  push_cast
  ring

/-- For every prime `p ≥ 5`, the least adjacency eigenvalue of `gMinGraph p` is `-4`. -/
theorem adjMinEigenvalue_gMinGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gMinGraph p).adjMinEigenvalue = -4 := by
  have hcongr : ∀ {H : SimpleGraph (ZMod (12 * p))} [DecidableRel H.Adj],
      gMinGraph p = H → (gMinGraph p).adjMinEigenvalue = H.adjMinEigenvalue := by
    rintro H _ rfl
    exact SimpleGraph.adjMinEigenvalue_congr _ _
  rw [hcongr (gMinGraph_eq_icgGraph_gMinDivisors p)]
  have heq := adjMinEigenvalue_icgGraph_eq (gMinDivisors p) (gMinDivisors_dvd_and_lt hp5) (-4)
    (fun j ↦ ?_) ⟨((2 : ℕ) : ZMod (12 * p)), ?_⟩
  · simpa using heq
  · rw [sum_gMinDivisors hp5, div_three_mul_twelve hp.pos, div_four_mul_twelve hp.pos,
      Nat.mul_div_cancel_left p (by decide : 0 < 12), intRamanujanSum_four,
      intRamanujanSum_prime Nat.prime_three, intRamanujanSum_prime hp]
    split_ifs <;> omega
  · have hval : ((2 : ℕ) : ZMod (12 * p)).val = 2 := ZMod.val_natCast_of_lt (by omega)
    have hnot4 : ¬ 4 ∣ 2 := by decide
    have hnot3 : ¬ 3 ∣ 2 := by decide
    have hnotp : ¬ p ∣ 2 := fun hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    rw [hval, sum_gMinDivisors hp5, div_three_mul_twelve hp.pos, div_four_mul_twelve hp.pos,
      Nat.mul_div_cancel_left p (by decide : 0 < 12), intRamanujanSum_four,
      intRamanujanSum_prime Nat.prime_three, intRamanujanSum_prime hp]
    simp [hnot4, hnot3, hnotp]

/-- For every prime `p ≥ 5`, the adjacency spread of `gMinGraph p` is `p + 7`. -/
theorem graphSpread_gMinGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gMinGraph p).graphSpread = (p : ℝ) + 7 := by
  rw [graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue,
    adjSpectralRadius_gMinGraph hp hp5, adjMinEigenvalue_gMinGraph hp hp5]
  ring

/-- For every prime `p ≥ 5`, the Hoffman bound on `gMinGraph p` gives
`((gMinGraph p).indepNum : ℝ) ≤ 48 * p / (p + 7)`. -/
theorem indepNum_gMinGraph_le_hoffman {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((gMinGraph p).indepNum : ℝ) ≤ 48 * (p : ℝ) / ((p : ℝ) + 7) := by
  have h := indepNum_le_hoffman_spread (isRegularOfDegree_gMinGraph hp hp5) (by omega)
  rw [ZMod.card, adjMinEigenvalue_gMinGraph hp hp5, graphSpread_gMinGraph hp hp5] at h
  refine h.trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  norm_num
  ring

/-- At `p = 5` (`n = 60`), the Hoffman upper bound `48p / (p + 7)` evaluates to `20`. -/
theorem hoffman_gMinGraph_five :
    48 * ((5 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) + 7) = 20 := by
  norm_num

/-! #### Exact invariants of `gMinGraph 5` (`n = 60`) -/

private lemma sub_val_eq_of_lt {n : ℕ} [NeZero n] {x y : ZMod n} (hlt : y.val < x.val) :
    (x - y).val = x.val - y.val := by
  have hcast : ((x.val - y.val : ℕ) : ZMod n) = x - y := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt x))]

private lemma not_gMinGraph_five_adj_of_lt {x y : ZMod (12 * 5)} (hlt : y.val < x.val)
    (hdiv : x.val / 12 = y.val / 12) :
    ¬ (gMinGraph 5).Adj x y := by
  intro hadj
  have hsub : (x - y).val = x.val - y.val := sub_val_eq_of_lt hlt
  have hpos : 0 < (x - y).val := by omega
  have hlt12 : (x - y).val < 12 := by omega
  have hgcd_le : Nat.gcd (x - y).val (12 * 5) ≤ (x - y).val :=
    Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
  rcases (gMinGraph_adj.mp hadj).2 with h1 | h2 | h3 <;> omega

private def gMinFiveColoring : (gMinGraph 5).Coloring (Fin 5) :=
  SimpleGraph.Coloring.mk
    (fun x : ZMod (12 * 5) ↦ ⟨x.val / 12, by have := ZMod.val_lt x; omega⟩)
    fun {x y} hadj heq ↦ by
      have hdiv : x.val / 12 = y.val / 12 := congrArg Fin.val heq
      have hne_val : x.val ≠ y.val := fun hv ↦ hadj.ne (ZMod.val_injective (12 * 5) hv)
      rcases lt_or_gt_of_ne hne_val with hxy | hyx
      · exact not_gMinGraph_five_adj_of_lt hxy hdiv.symm hadj.symm
      · exact not_gMinGraph_five_adj_of_lt hyx hdiv hadj

private lemma gMinGraph_five_adj_of_lt_of_mod_eq {x y : ZMod (12 * 5)} (hlt : y.val < x.val)
    (hmod : x.val % 12 = y.val % 12) :
    (gMinGraph 5).Adj x y := by
  rw [gMinGraph_adj]
  refine ⟨fun heq ↦ hlt.ne (congrArg ZMod.val heq).symm, Or.inr (Or.inr ?_)⟩
  have hsub : (x - y).val = x.val - y.val := sub_val_eq_of_lt hlt
  have hx_lt : x.val < 60 := ZMod.val_lt x
  have hcases : (x - y).val = 12 ∨ (x - y).val = 24 ∨ (x - y).val = 36 ∨ (x - y).val = 48 := by
    omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

private lemma gMinGraph_five_adj_of_mod_eq {x y : ZMod (12 * 5)} (hne : x ≠ y)
    (hmod : x.val % 12 = y.val % 12) :
    (gMinGraph 5).Adj x y := by
  have hne_val : x.val ≠ y.val := fun hv ↦ hne (ZMod.val_injective (12 * 5) hv)
  rcases lt_or_gt_of_ne hne_val with hxy | hyx
  · exact (gMinGraph_five_adj_of_lt_of_mod_eq hxy hmod.symm).symm
  · exact gMinGraph_five_adj_of_lt_of_mod_eq hyx hmod

private lemma card_le_twelve_of_isIndepSet_gMinGraph_five (s : Finset (ZMod (12 * 5)))
    (hs : (gMinGraph 5).IsIndepSet (s : Set (ZMod (12 * 5)))) :
    s.card ≤ 12 := by
  let f : ZMod (12 * 5) → Fin 12 := fun x ↦ ⟨x.val % 12, Nat.mod_lt _ (by decide)⟩
  have hinj : Set.InjOn f (s : Set (ZMod (12 * 5))) := by
    intro x hx y hy hfx
    by_contra hne
    exact hs hx hy hne (gMinGraph_five_adj_of_mod_eq hne (congrArg Fin.val hfx))
  calc
    s.card ≤ (Finset.univ : Finset (Fin 12)).card :=
      Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = 12 := Finset.card_fin 12

/-- At `p = 5` (`n = 60`), `gMinGraph 5` has exact independence number `12` (strictly below the
Hoffman upper bound `20`). -/
theorem indepNum_gMinGraph_five : (gMinGraph 5).indepNum = 12 :=
  SimpleGraph.indepNum_eq_of_indep_card_le (k := 5) (m := 12) (by decide)
    (ZMod.card (12 * 5)) ⟨gMinFiveColoring⟩
    card_le_twelve_of_isIndepSet_gMinGraph_five

/-- At `p = 5` (`n = 60`), `gMinGraph 5` has exact clique number `5`. -/
theorem cliqueNum_gMinGraph_five : (gMinGraph 5).cliqueNum = 5 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (gMinGraph 5).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    have hinj : Set.InjOn gMinFiveColoring (s : Set (ZMod (12 * 5))) := by
      intro x hx y hy hcol
      by_contra hne
      exact gMinFiveColoring.valid (hs.isClique hx hy hne) hcol
    calc
      s.card ≤ (Finset.univ : Finset (Fin 5)).card :=
        Finset.card_le_card_of_injOn gMinFiveColoring (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 5 := Finset.card_fin 5
  · let g : Fin 5 → ZMod (12 * 5) := fun t ↦ ((12 * t.val : ℕ) : ZMod (12 * 5))
    let K : Finset (ZMod (12 * 5)) := Finset.univ.image g
    have hg_val : ∀ t : Fin 5, (g t).val = 12 * t.val := fun t ↦
      ZMod.val_natCast_of_lt (by omega)
    have hg_inj : Function.Injective g := fun t₁ t₂ heq ↦ by
      have hv := congrArg ZMod.val heq
      rw [hg_val, hg_val] at hv
      exact Fin.ext (by omega)
    have hK_card : K.card = 5 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hK_clique : (gMinGraph 5).IsClique (K : Set (ZMod (12 * 5))) := by
      intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨t₁, -, rfl⟩ := hx
      obtain ⟨t₂, -, rfl⟩ := hy
      refine gMinGraph_five_adj_of_mod_eq hne ?_
      rw [hg_val, hg_val]
      omega
    simpa [hK_card] using hK_clique.card_le_cliqueNum

/-- At `p = 5` (`n = 60`), `gMinGraph 5` has exact chromatic number `5`. -/
theorem chromaticNumber_gMinGraph_five : (gMinGraph 5).chromaticNumber = 5 :=
  SimpleGraph.chromaticNumber_eq_of_indep_card_le (k := 5) (m := 12) (by decide)
    (ZMod.card (12 * 5)) ⟨gMinFiveColoring⟩
    card_le_twelve_of_isIndepSet_gMinGraph_five

/-! ### 4. Degree, Minimum Eigenvalue, Spread, and Hoffman Bound for `G_p = ICG_{12p}({2, p})` -/

private lemma sum_gpDivisors {M : Type*} [AddCommMonoid M] {p : ℕ} (hp2 : 2 ≠ p) (f : ℕ → M) :
    ∑ d ∈ gpDivisors p, f d = f 2 + f p := by
  rw [gpDivisors_def, Finset.sum_pair hp2]

private lemma div_two_twelve_mul (p : ℕ) : 12 * p / 2 = 6 * p := by
  omega

private lemma coprime_six_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 6 p := by
  refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd ↦ ?_).symm
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hdvd) with h2 | h3
  · have := Nat.le_of_dvd (by decide) h2
    omega
  · have := Nat.le_of_dvd (by decide) h3
    omega

private lemma intRamanujanSum_six_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    ZMod.intRamanujanSum (6 * p) k =
      ZMod.intRamanujanSum 2 k * ZMod.intRamanujanSum 3 k * ZMod.intRamanujanSum p k := by
  rw [ZMod.intRamanujanSum_mul_of_coprime (coprime_six_of_prime hp hp5) k,
    show (6 : ℕ) = 2 * 3 from rfl, ZMod.intRamanujanSum_mul_of_coprime (by decide) k]

private lemma intRamanujanSum_twelve (k : ℕ) :
    ZMod.intRamanujanSum 12 k = ZMod.intRamanujanSum 4 k * ZMod.intRamanujanSum 3 k := by
  rw [show (12 : ℕ) = 4 * 3 from rfl]
  exact ZMod.intRamanujanSum_mul_of_coprime (by decide) k

private lemma ramanujan_gpGraph_three_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ZMod.intRamanujanSum (6 * p) ((3 * p : ℕ) : ℤ) +
      ZMod.intRamanujanSum 12 ((3 * p : ℕ) : ℤ) = 2 - 2 * (p : ℤ) := by
  have hnot2 : ¬ 2 ∣ 3 * p := fun h2 ↦ by
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 with h23 | h2p
    · omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      omega
  have hnot4 : ¬ 4 ∣ 3 * p := fun h4 ↦ hnot2 ((by decide : 2 ∣ 4).trans h4)
  have h3 : 3 ∣ 3 * p := dvd_mul_right 3 p
  have hp_dvd : p ∣ 3 * p := dvd_mul_left p 3
  rw [intRamanujanSum_six_mul hp hp5 (3 * p), intRamanujanSum_twelve (3 * p),
    intRamanujanSum_four, intRamanujanSum_prime Nat.prime_two,
    intRamanujanSum_prime Nat.prime_three, intRamanujanSum_prime hp]
  simp only [hnot4, hnot2, h3, hp_dvd, ↓reduceIte]
  omega

/-- For every prime `p ≥ 5`, `gpGraph p = ICG_{12p}({2, p})` is regular of degree
`2 * p + 2 = φ(6p) + φ(12)`. -/
theorem isRegularOfDegree_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).IsRegularOfDegree (2 * p + 2) := by
  have hdeg : ∑ d ∈ gpDivisors p, (12 * p / d).totient = 2 * p + 2 := by
    rw [sum_gpDivisors (by omega), div_two_twelve_mul, Nat.mul_div_cancel 12 hp.pos,
      Nat.totient_mul (coprime_six_of_prime hp hp5), (by decide : (6 : ℕ).totient = 2),
      Nat.totient_prime hp, (by decide : (12 : ℕ).totient = 4)]
    omega
  rw [isRegularOfDegree_congr (gpGraph_eq_icgGraph_gpDivisors p), ← hdeg]
  exact SimpleGraph.isRegularOfDegree_icgGraph (gpDivisors p) (gpDivisors_dvd_and_lt (by omega))

/-- For every prime `p ≥ 5`, the adjacency spectral radius of `gpGraph p` is `2 * p + 2`. -/
theorem adjSpectralRadius_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).adjSpectralRadius = 2 * (p : ℝ) + 2 := by
  rw [adjSpectralRadius_eq_of_isRegularOfDegree (isRegularOfDegree_gpGraph hp hp5)]
  push_cast
  ring

/-- At frequency `j = 3p`, the DFT circulant eigenvalue of `gpGraph p = ICG_{12p}({2, p})` equals
`2 - 2p` (`c(3p, 6p) = 2 - 2p` and `c(3p, 12) = 0`). -/
theorem circulantEigenvalue_gpGraph_three_mul {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    SimpleGraph.circulantEigenvalue (12 * p)
      {z : ZMod (12 * p) | Nat.gcd z.val (12 * p) ∈ ({2, p} : Set ℕ)}
      ((3 * p : ℕ) : ZMod (12 * p)) = ((2 - 2 * (p : ℤ) : ℤ) : ℂ) := by
  have hset : ({z : ZMod (12 * p) | Nat.gcd z.val (12 * p) ∈ ({2, p} : Set ℕ)} :
      Set (ZMod (12 * p))) = {z : ZMod (12 * p) | Nat.gcd z.val (12 * p) ∈ gpDivisors p} := by
    ext z
    simp [mem_gpDivisors_iff]
  rw [hset, SimpleGraph.circulantEigenvalue_icgGraph_eq_intRamanujanSum (gpDivisors p)
    (gpDivisors_dvd_and_lt (by omega))]
  congr 1
  have hval : ((3 * p : ℕ) : ZMod (12 * p)).val = 3 * p := ZMod.val_natCast_of_lt (by omega)
  rw [hval, sum_gpDivisors (by omega), div_two_twelve_mul, Nat.mul_div_cancel 12 hp.pos]
  exact ramanujan_gpGraph_three_mul hp hp5

/-- For every prime `p ≥ 5` and every frequency `j : ZMod (12 * p)`, the Ramanujan-sum eigenvalue
`c(j, 6p) + c(j, 12)` of `gpGraph p` is bounded below by `2 - 2p`. -/
theorem two_sub_two_mul_le_ramanujan_gpGraph {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (j : ZMod (12 * p)) :
    2 - 2 * (p : ℤ) ≤ ZMod.intRamanujanSum (6 * p) j.val + ZMod.intRamanujanSum 12 j.val := by
  rw [intRamanujanSum_six_mul hp hp5, intRamanujanSum_twelve,
    intRamanujanSum_prime Nat.prime_two, intRamanujanSum_prime Nat.prime_three,
    intRamanujanSum_prime hp, intRamanujanSum_four]
  by_cases h2 : 2 ∣ j.val
  · simp only [h2, ↓reduceIte]
    split_ifs <;> omega
  · have hnot4 : ¬ 4 ∣ j.val := fun h4 ↦ h2 ((by decide : 2 ∣ 4).trans h4)
    simp only [h2, hnot4, ↓reduceIte]
    split_ifs <;> omega

/-- For every prime `p ≥ 5`, the minimal adjacency eigenvalue of `gpGraph p = ICG_{12p}({2, p})`
is `2 - 2p`. -/
theorem adjMinEigenvalue_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).adjMinEigenvalue = 2 - 2 * (p : ℝ) := by
  have hcongr : ∀ {H : SimpleGraph (ZMod (12 * p))} [DecidableRel H.Adj],
      gpGraph p = H → (gpGraph p).adjMinEigenvalue = H.adjMinEigenvalue := by
    rintro H _ rfl
    exact SimpleGraph.adjMinEigenvalue_congr _ _
  rw [hcongr (gpGraph_eq_icgGraph_gpDivisors p)]
  have heq := adjMinEigenvalue_icgGraph_eq (gpDivisors p) (gpDivisors_dvd_and_lt (by omega))
    (2 - 2 * (p : ℤ))
    (fun j ↦ by
      rw [sum_gpDivisors (by omega), div_two_twelve_mul, Nat.mul_div_cancel 12 hp.pos]
      exact two_sub_two_mul_le_ramanujan_gpGraph hp hp5 j)
    ⟨((3 * p : ℕ) : ZMod (12 * p)), by
      have hval : ((3 * p : ℕ) : ZMod (12 * p)).val = 3 * p := ZMod.val_natCast_of_lt (by omega)
      rw [hval, sum_gpDivisors (by omega), div_two_twelve_mul, Nat.mul_div_cancel 12 hp.pos]
      exact ramanujan_gpGraph_three_mul hp hp5⟩
  exact heq.trans (by push_cast; ring)

private lemma adjMatrix_congr {V : Type*} (α : Type*) [Zero α] [One α]
    {G H : SimpleGraph V} [hG : DecidableRel G.Adj] [hH : DecidableRel H.Adj] (h : G = H) :
    G.adjMatrix α = H.adjMatrix α := by
  subst h
  rw [Subsingleton.elim hG hH]

private lemma gcd_neg_val (n : ℕ) [NeZero n] (z : ZMod n) :
    Nat.gcd (-z).val n = Nat.gcd z.val n := by
  rw [ZMod.neg_val]
  split_ifs with hz
  · subst hz
    simp
  · exact Nat.gcd_self_sub_left (ZMod.val_lt z).le

/-- At frequency `j = 3p`, the Fourier character vector `x ↦ ZMod.stdAddChar (3p * x)` is a
nonzero eigenvector of `(gpGraph p).adjMatrix ℂ` with eigenvalue
`(gpGraph p).adjMinEigenvalue = 2 - 2p`. -/
theorem adjMatrix_gpGraph_mulVec_three_mul {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    let j : ZMod (12 * p) := ((3 * p : ℕ) : ZMod (12 * p))
    let v : ZMod (12 * p) → ℂ := fun x ↦ ZMod.stdAddChar (j * x)
    v ≠ 0 ∧
      ((gpGraph p).adjMatrix ℂ).mulVec v = (((gpGraph p).adjMinEigenvalue : ℝ) : ℂ) • v := by
  intro j v
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have h0 := congrFun hv 0
    simp [v] at h0
  · let s : Set (ZMod (12 * p)) :=
      {z : ZMod (12 * p) | Nat.gcd z.val (12 * p) ∈ ({2, p} : Set ℕ)}
    have h0 : (0 : ZMod (12 * p)) ∉ s := by
      simp only [s, Set.mem_ofPred_eq, ZMod.val_zero, Nat.gcd_zero_left,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hs_neg : -s = s := by
      ext z
      simp only [s, Set.mem_neg, Set.mem_ofPred_eq, gcd_neg_val]
    let _ : DecidableRel (SimpleGraph.circulantGraph s).Adj :=
      Classical.decRel (SimpleGraph.circulantGraph s).Adj
    rw [adjMatrix_congr ℂ (gpGraph_eq_circulantGraph p),
      SimpleGraph.adjMatrix_circulantGraph_mulVec_stdAddChar h0 hs_neg j,
      circulantEigenvalue_gpGraph_three_mul hp hp5, adjMinEigenvalue_gpGraph hp hp5]
    push_cast
    rfl

/-- At frequency `j = 3p`, the real part `x ↦ (ZMod.stdAddChar (3p * x)).re` is a nonzero real
eigenvector of `(gpGraph p).adjMatrix ℝ` with eigenvalue
`(gpGraph p).adjMinEigenvalue = 2 - 2p`. -/
theorem adjMatrix_real_gpGraph_mulVec_three_mul {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    let j : ZMod (12 * p) := ((3 * p : ℕ) : ZMod (12 * p))
    let v : ZMod (12 * p) → ℝ := fun x ↦ (ZMod.stdAddChar (j * x)).re
    v ≠ 0 ∧ ((gpGraph p).adjMatrix ℝ).mulVec v = (gpGraph p).adjMinEigenvalue • v := by
  intro j v
  obtain ⟨_, hw⟩ := adjMatrix_gpGraph_mulVec_three_mul hp hp5
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have h0 := congrFun hv 0
    simp [v] at h0
  · ext x
    have hx := congrArg Complex.re (congrFun hw x)
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Pi.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul] at hx
    refine Eq.trans ?_ hx
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp [v, j]

/-- For every prime `p ≥ 5`, the adjacency spread of `gpGraph p` is `4p`. -/
theorem graphSpread_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).graphSpread = 4 * (p : ℝ) := by
  rw [graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue,
    adjSpectralRadius_gpGraph hp hp5, adjMinEigenvalue_gpGraph hp hp5]
  ring

/-- For every prime `p ≥ 5`, the Hoffman bound yields `(gpGraph p).indepNum ≤ 6 * (p - 1)`. -/
theorem indepNum_gpGraph_le_hoffman {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).indepNum ≤ 6 * (p - 1) := by
  have h := indepNum_le_hoffman_spread (isRegularOfDegree_gpGraph hp hp5) (by omega)
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hmin_neg : (2 : ℝ) - 2 * (p : ℝ) < 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  rw [ZMod.card, adjMinEigenvalue_gpGraph hp hp5, graphSpread_gpGraph hp hp5,
    abs_of_neg hmin_neg] at h
  have hrhs : ((12 * p : ℕ) : ℝ) * -(2 - 2 * (p : ℝ)) / (4 * (p : ℝ)) =
      ((6 * (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    field_simp [hp_ne]
    ring
  rw [hrhs] at h
  exact_mod_cast h

end Papers.arxiv_2609_03184
