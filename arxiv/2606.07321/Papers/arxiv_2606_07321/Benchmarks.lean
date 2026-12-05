module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uzma Shafiq, Matthew England, AmirHosein
   Sadeghimanesh, Nayyar Zaidi, "Letting Homogeneity Entropy Select S-Pairs in Buchberger's
   Algorithm", arXiv:2606.07321 (v2), https://arxiv.org/abs/2606.07321. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2606_07321.BuchbergerAlgorithm
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Benchmarks, Experimental Fields, Tie-Fallback Witnesses, and Theorem 2.2 Instances

Formalizes the concrete non-vacuity and benchmark witnesses corresponding to Sections 2.2 and 4–6
of `arXiv:2606.07321v2`, under standard Lean axioms:

1. **Concrete pair-reduction and chain witnesses** (`ConcreteWitnesses`):
   `basicNewPairs_pair_X_eq_nil`, `gebauerMollerPairsUpdate_pair_X_eq_nil`, and
   `fieldSPolynomial_chain_witness` over $\mathbb{Q}[x_0, x_1]$.
2. **Experimental coefficient fields and Entropy-vs-Classical separation**
   (`ExperimentalFieldsAndBenchmarks`):
   primality of $32003$ (`prime_32003`, `instFactPrime32003`) for $\mathbb{Z}/32003\mathbb{Z}$,
   `grevlex2` (`TauCeti.MonomialOrder.degRevLex`), and explicit separation witnesses
   `separation_degRevLex_rat` ($\mathbb{Q}$) and `separation_degRevLex_zmod32003`
   ($\mathbb{Z}/32003\mathbb{Z}$) where `selectEntropy` selects `(0, 2)` while `selectFirst`,
   `selectNormal`, `selectDegree`, and `selectSugar` all select `(0, 1)`.
3. **Section 6 tie-fallback converse witness** (`TieFallbackWitnesses`):
   `tieFallbackSystem` and `tieFallbackQueue`, demonstrating that when candidate S-polynomials tie
   on homogeneity entropy, `selectEntropy` (and `selectDegree`) falls back to `First` (`(0, 1)`),
   whereas `selectNormal` and `selectSugar` (via its Normal tie-breaker) select `(0, 2)`.
4. **Concrete Theorem 2.2 instantiations** (`ConcreteTheorem2`):
   end-to-end Gröbner basis construction via Algorithm 1 (`theorem2_buchberger_algorithm` with
   `.gebauerMoller` and `grevlex2`) for `benchmarkSystem` and `tieFallbackSystem` over $\mathbb{Q}$
   and $\mathbb{Z}/32003\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2606_07321.basicNewPairs_pair_X_eq_nil`,
  `Papers.arxiv_2606_07321.gebauerMollerPairsUpdate_pair_X_eq_nil`,
  `Papers.arxiv_2606_07321.fieldSPolynomial_chain_witness`
- `Papers.arxiv_2606_07321.prime_32003`, `Papers.arxiv_2606_07321.grevlex2`,
  `Papers.arxiv_2606_07321.benchmarkSystem`, `Papers.arxiv_2606_07321.benchmarkQueue`,
  `Papers.arxiv_2606_07321.separation_degRevLex_rat`,
  `Papers.arxiv_2606_07321.separation_degRevLex_zmod32003`
- `Papers.arxiv_2606_07321.tieFallbackSystem`, `Papers.arxiv_2606_07321.tieFallbackQueue`,
  `Papers.arxiv_2606_07321.tieFallback_degRevLex_rat`,
  `Papers.arxiv_2606_07321.tieFallback_degRevLex_zmod32003`
- `Papers.arxiv_2606_07321.theorem2_benchmarkSystem_rat`,
  `Papers.arxiv_2606_07321.theorem2_benchmarkSystem_zmod32003`,
  `Papers.arxiv_2606_07321.theorem2_tieFallbackSystem_rat`,
  `Papers.arxiv_2606_07321.theorem2_tieFallbackSystem_zmod32003`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.07321v2`):
- Subsection 2.2: pair-update pruning and chain witnesses.
- Sections 4–5: coefficient fields $\mathbb{Z}/32003\mathbb{Z}$ and $\mathbb{Q}$,
  `grevlex`, and Gebauer–Möller execution setup.
- Section 6: Entropy tie-fallback to `First` versus Sugar's Normal tie-break.
-/

public section

namespace Papers.arxiv_2606_07321

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Concrete non-vacuity and pair-update witnesses over $\mathbb{Q}[x_0, x_1]$ -/

section ConcreteWitnesses

/-- For the coprime coordinate pair $F = [x_0, x_1]$ in $\mathbb{Q}[x_0, x_1]$, the basic pair
update (both simultaneous and sequential) prunes `(0, 1)`, whereas `naivePairsUpdate` retains
it. -/
theorem basicNewPairs_pair_X_eq_nil (m : MonomialOrder (Fin 2)) (cut : ℕ) :
    basicNewPairs m ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 = [] ∧
      basicPairsUpdate m ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 [] = [] ∧
      basicPairsSeqUpdate m ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 cut [] = [] ∧
      naivePairsUpdate 1 [] = [(0, 1)] := by
  have hdisj : Disjoint (m.degree (X 0 : MvPolynomial (Fin 2) ℚ)).support
      (m.degree (X 1 : MvPolynomial (Fin 2) ℚ)).support := by
    rw [m.degree_X, m.degree_X, Finsupp.support_single 0 one_ne_zero,
      Finsupp.support_single 1 one_ne_zero, Finset.disjoint_singleton]
    decide
  have hadd := (pairLcm_eq_add_iff_disjoint_support m
    (X 0 : MvPolynomial (Fin 2) ℚ) (X 1)).2 hdisj
  have hbn : basicNewPairs m ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    obtain ⟨hp1, hp2, hne⟩ := (mem_basicNewPairs_iff m _ 1 p).1 hp
    rw [Nat.lt_one_iff.1 hp1, hp2] at hne; exact hne hadd
  have hseq : basicPairsSeqUpdate m ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 cut [] =
      [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    have hsub := sublist_basicPairsSeqUpdate_append m
      ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 cut []
    have hmem := hsub.mem hp
    rw [List.nil_append, hbn] at hmem; simp at hmem
  exact ⟨hbn, by simp [basicPairsUpdate_def, hbn], hseq, by rw [naivePairsUpdate_def]; rfl⟩

/-- For the coprime coordinate pair $F = [x_0, x_1]$ in $\mathbb{Q}[x_0, x_1]$, the Gebauer–Möller
pair update prunes `(0, 1)`. -/
theorem gebauerMollerPairsUpdate_pair_X_eq_nil (m : MonomialOrder (Fin 2)) :
    gebauerMollerPairsUpdate m ([X 0, X 1] : List (MvPolynomial (Fin 2) ℚ)) 1 [] = [] := by
  rw [gebauerMollerPairsUpdate_def, gebauerMollerOldPairs_def, List.filter_nil, List.nil_append,
    List.eq_nil_iff_forall_not_mem]
  intro p hp
  obtain ⟨h0, h1⟩ := mem_gebauerMollerNewPairs_bounds m _ 1 hp
  have hne := pairLcm_ne_add_of_mem_gebauerMollerNewPairs m _ 1 hp
  have hdisj : Disjoint (m.degree (X 0 : MvPolynomial (Fin 2) ℚ)).support
      (m.degree (X 1 : MvPolynomial (Fin 2) ℚ)).support := by
    rw [m.degree_X, m.degree_X, Finsupp.support_single 0 one_ne_zero,
      Finsupp.support_single 1 one_ne_zero, Finset.disjoint_singleton]
    decide
  have hadd := (pairLcm_eq_add_iff_disjoint_support m
    (X 0 : MvPolynomial (Fin 2) ℚ) (X 1)).2 hdisj
  rw [Nat.lt_one_iff.1 h0, h1] at hne
  exact hne hadd

/-- Concrete witness for the three-term chain identity over $\mathbb{Q}[x_0, x_1]$: for
$f = x_0^2$, $g = x_1^2$, and $h = x_0 x_1$, $\mathrm{L}(f, g, h) = \mathrm{L}(f, g)$ and the
three-term `fieldSPolynomial` chain decomposition holds with $f, g, h \neq 0$. -/
theorem fieldSPolynomial_chain_witness (m : MonomialOrder (Fin 2)) :
    let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 2; let g : MvPolynomial (Fin 2) ℚ := X 1 ^ 2
    let h : MvPolynomial (Fin 2) ℚ := X 0 * X 1
    f ≠ 0 ∧ g ≠ 0 ∧ h ≠ 0 ∧ tripleLcm m f g h = pairLcm m f g ∧
      fieldSPolynomial m f g =
        monomial (pairLcm m f g - pairLcm m f h) 1 * fieldSPolynomial m f h +
          monomial (pairLcm m f g - pairLcm m h g) 1 * fieldSPolynomial m h g := by
  intro f g h
  have hf : f ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
  have hg : g ≠ 0 := pow_ne_zero 2 (X_ne_zero 1)
  have hh : h ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hdiv : tripleLcm m f g h = pairLcm m f g := by
    rw [tripleLcm_eq_pairLcm_iff]; dsimp only [f, g, h]
    rw [m.degree_mul (X_ne_zero 0) (X_ne_zero 1), pairLcm_def, m.degree_pow, m.degree_pow,
      m.degree_X, m.degree_X]
    intro i; fin_cases i <;> simp
  exact ⟨hf, hg, hh, hdiv, fieldSPolynomial_chain_identity m hf hg hh hdiv⟩

end ConcreteWitnesses

/-! ### 2. Experimental coefficient fields and Entropy-vs-Classical separation (§4–5) -/

section ExperimentalFieldsAndBenchmarks

/-- Primality of $32003$, the modulus of the synthetic-dataset coefficient field
$\mathbb{Z}/32003\mathbb{Z}$. -/
theorem prime_32003 : Nat.Prime 32003 := by norm_num

/-- `Fact (Nat.Prime 32003)` instance equipping `ZMod 32003` with its `Field` structure. -/
scoped instance instFactPrime32003 : Fact (Nat.Prime 32003) := ⟨prime_32003⟩

variable {R : Type*} [CommRing R]

variable (R) in
/-- The benchmark polynomial list $G = [x_0 + x_1,\; x_1 + 1,\; x_1] \subset R[x_0, x_1]$. -/
noncomputable def benchmarkSystem : List (MvPolynomial (Fin 2) R) := [X 0 + X 1, X 1 + 1, X 1]

theorem benchmarkSystem_def :
    benchmarkSystem R = ([X 0 + X 1, X 1 + 1, X 1] : List (MvPolynomial (Fin 2) R)) := by
  unfold benchmarkSystem; rfl

/-- The benchmark candidate S-pair queue $Q = [(0, 1), (0, 2)]$. -/
def benchmarkQueue : List (ℕ × ℕ) := [(0, 1), (0, 2)]

theorem benchmarkQueue_def : benchmarkQueue = [(0, 1), (0, 2)] := by
  unfold benchmarkQueue; rfl

theorem benchmarkSystem_getD_zero :
    (benchmarkSystem R).getD 0 0 = (X 0 + X 1 : MvPolynomial (Fin 2) R) := by
  rw [benchmarkSystem_def]; rfl

theorem benchmarkSystem_getD_one :
    (benchmarkSystem R).getD 1 0 = (X 1 + 1 : MvPolynomial (Fin 2) R) := by
  rw [benchmarkSystem_def]; rfl

theorem benchmarkSystem_getD_two :
    (benchmarkSystem R).getD 2 0 = (X 1 : MvPolynomial (Fin 2) R) := by
  rw [benchmarkSystem_def]; rfl

/-- The graded reverse lexicographic monomial order on `Fin 2`. -/
noncomputable abbrev grevlex2 : MonomialOrder (Fin 2) :=
  TauCeti.MonomialOrder.degRevLex (σ := Fin 2)

variable [Nontrivial R]

private theorem degree_benchmark_lt_G0 :
    grevlex2.degree (X 1 : MvPolynomial (Fin 2) R) ≺[grevlex2]
      grevlex2.degree (X 0 : MvPolynomial (Fin 2) R) := by
  rw [grevlex2.degree_X, grevlex2.degree_X, TauCeti.MonomialOrder.degRevLex_single_lt_iff]
  exact Fin.zero_lt_one

private theorem degree_benchmark_G0 :
    grevlex2.degree (X 0 + X 1 : MvPolynomial (Fin 2) R) = Finsupp.single 0 1 := by
  rw [grevlex2.degree_add_of_lt degree_benchmark_lt_G0, grevlex2.degree_X]

private theorem leadingCoeff_benchmark_G0 :
    grevlex2.leadingCoeff (X 0 + X 1 : MvPolynomial (Fin 2) R) = 1 := by
  rw [grevlex2.leadingCoeff_add_of_lt degree_benchmark_lt_G0, grevlex2.leadingCoeff_X]

private theorem degree_benchmark_lt_G1 :
    grevlex2.degree (1 : MvPolynomial (Fin 2) R) ≺[grevlex2]
      grevlex2.degree (X 1 : MvPolynomial (Fin 2) R) := by
  rw [grevlex2.degree_one, grevlex2.degree_X]
  exact isDegreeCompatible_degRevLex 0 (Finsupp.single 1 1) (by simp [Finsupp.degree_single])

private theorem degree_benchmark_G1 :
    grevlex2.degree (X 1 + 1 : MvPolynomial (Fin 2) R) = Finsupp.single 1 1 := by
  rw [grevlex2.degree_add_of_lt degree_benchmark_lt_G1, grevlex2.degree_X]

private theorem leadingCoeff_benchmark_G1 :
    grevlex2.leadingCoeff (X 1 + 1 : MvPolynomial (Fin 2) R) = 1 := by
  rw [grevlex2.leadingCoeff_add_of_lt degree_benchmark_lt_G1, grevlex2.leadingCoeff_X]

private theorem single_zero_sup_single_one :
    (Finsupp.single (0 : Fin 2) 1 ⊔ Finsupp.single (1 : Fin 2) 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by ext i; fin_cases i <;> simp

private theorem pairLcm_benchmark_01 :
    pairLcm grevlex2 (X 0 + X 1 : MvPolynomial (Fin 2) R) (X 1 + 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [pairLcm_def, degree_benchmark_G0, degree_benchmark_G1, single_zero_sup_single_one]

private theorem pairLcm_benchmark_02 :
    pairLcm grevlex2 (X 0 + X 1 : MvPolynomial (Fin 2) R) (X 1) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [pairLcm_def, degree_benchmark_G0, grevlex2.degree_X, single_zero_sup_single_one]

/-- Under `degRevLex`, `(0, 1)` and `(0, 2)` in `benchmarkSystem R` have the same Normal score. -/
theorem normalScore_benchmark_eq :
    normalScore grevlex2 (benchmarkSystem R) (0, 1) =
      normalScore grevlex2 (benchmarkSystem R) (0, 2) := by
  rw [normalScore_def, normalScore_def, benchmarkSystem_getD_zero, benchmarkSystem_getD_one,
    benchmarkSystem_getD_two, pairLcm_benchmark_01, pairLcm_benchmark_02]

/-- Under `degRevLex`, the candidate pair `(0, 1)` in `benchmarkSystem R` has Degree score `2`. -/
theorem degreeScore_benchmark_01 : degreeScore grevlex2 (benchmarkSystem R) (0, 1) = 2 := by
  rw [degreeScore_def, benchmarkSystem_getD_zero, benchmarkSystem_getD_one, pairLcm_benchmark_01]
  simp [Finsupp.degree_single]

/-- Under `degRevLex`, the candidate pair `(0, 2)` in `benchmarkSystem R` has Degree score `2`. -/
theorem degreeScore_benchmark_02 : degreeScore grevlex2 (benchmarkSystem R) (0, 2) = 2 := by
  rw [degreeScore_def, benchmarkSystem_getD_zero, benchmarkSystem_getD_two, pairLcm_benchmark_02]
  simp [Finsupp.degree_single]

/-- Under `degRevLex`, `(0, 1)` and `(0, 2)` in `benchmarkSystem R` both have Sugar score `2`. -/
theorem sugarScore_benchmark_eq :
    sugarScore grevlex2 (benchmarkSystem R) (0, 1) = 2 ∧
      sugarScore grevlex2 (benchmarkSystem R) (0, 2) = 2 := by
  rw [sugarScore_eq_degreeScore_of_isDegreeCompatible isDegreeCompatible_degRevLex,
    sugarScore_eq_degreeScore_of_isDegreeCompatible isDegreeCompatible_degRevLex]
  exact ⟨degreeScore_benchmark_01, degreeScore_benchmark_02⟩

private theorem sPolynomial_benchmark_01 :
    grevlex2.sPolynomial (X 0 + X 1 : MvPolynomial (Fin 2) R) (X 1 + 1) =
      monomial (Finsupp.single 1 2) (1 : R) + monomial (Finsupp.single 0 1) (-1 : R) := by
  rw [grevlex2.sPolynomial_def, ← pairLcm_def, pairLcm_benchmark_01,
    degree_benchmark_G0, degree_benchmark_G1, leadingCoeff_benchmark_G0,
    leadingCoeff_benchmark_G1, add_tsub_cancel_left, add_tsub_cancel_right]
  change X 1 * (X 0 + X 1) - X 0 * (X 1 + 1) = _
  have hring : (X 1 * (X 0 + X 1) - X 0 * (X 1 + 1) : MvPolynomial (Fin 2) R) =
      X 1 ^ 2 + -X 0 := by ring
  rw [hring, X_pow_eq_monomial, X, ← map_neg]

/-- Under `degRevLex`, the S-polynomial of `(G₀, G₂) = (x₀ + x₁, x₁)` in `benchmarkSystem R` is
the homogeneous monomial $x_1^2$. -/
theorem sPolynomial_benchmark_02 :
    grevlex2.sPolynomial (X 0 + X 1 : MvPolynomial (Fin 2) R) (X 1) = X 1 ^ 2 := by
  rw [grevlex2.sPolynomial_def, ← pairLcm_def, pairLcm_benchmark_02,
    degree_benchmark_G0, grevlex2.degree_X, leadingCoeff_benchmark_G0,
    grevlex2.leadingCoeff_X, add_tsub_cancel_left, add_tsub_cancel_right]
  change X 1 * (X 0 + X 1) - X 0 * X 1 = X 1 ^ 2; ring

/-- Under `degRevLex`, `(0, 1)` in `benchmarkSystem R` has S-polynomial entropy score `1`. -/
theorem entropyScore_benchmark_01 : entropyScore grevlex2 (benchmarkSystem R) (0, 1) = 1 := by
  rw [entropyScore_def, benchmarkSystem_getD_zero, benchmarkSystem_getD_one,
    sPolynomial_benchmark_01]
  refine homogeneityEntropy_monomial_add_monomial_of_degree_ne ?_ one_ne_zero
    (neg_ne_zero.2 one_ne_zero)
  simp [Finsupp.degree_single]

omit [Nontrivial R] in
/-- Under `degRevLex`, `(0, 2)` in `benchmarkSystem R` has S-polynomial entropy score `0`. -/
theorem entropyScore_benchmark_02 : entropyScore grevlex2 (benchmarkSystem R) (0, 2) = 0 := by
  rw [entropyScore_def, benchmarkSystem_getD_zero, benchmarkSystem_getD_two]
  exact homogeneityEntropy_sPolynomial_of_isHomogeneous grevlex2
    ((isHomogeneous_X R 0).add (isHomogeneous_X R 1)) (isHomogeneous_X R 1)

/-- **Separation of the Homogeneity Entropy strategy from all four classical strategies over any
nontrivial commutative ring `R`.** Under `degRevLex` on `benchmarkSystem R` and
`benchmarkQueue = [(0, 1), (0, 2)]`, `selectFirst`, `selectNormal`, `selectDegree`, and
`selectSugar` all select `some (0, 1)`, whereas `selectEntropy` selects `some (0, 2)`. -/
theorem separation_degRevLex :
    selectFirst benchmarkQueue = some (0, 1) ∧
      selectNormal grevlex2 (benchmarkSystem R) benchmarkQueue = some (0, 1) ∧
      selectDegree grevlex2 (benchmarkSystem R) benchmarkQueue = some (0, 1) ∧
      selectSugar grevlex2 (benchmarkSystem R) benchmarkQueue = some (0, 1) ∧
      selectEntropy grevlex2 (benchmarkSystem R) benchmarkQueue = some (0, 2) := by
  refine ⟨by rw [selectFirst_def, benchmarkQueue_def]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [selectNormal_def, benchmarkQueue_def, selectMinByScore_pair, normalScore_benchmark_eq]
    exact ite_eq_left_iff.2 fun h ↦ absurd le_rfl h
  · rw [selectDegree_def, benchmarkQueue_def, selectMinByScore_pair,
      degreeScore_benchmark_01, degreeScore_benchmark_02]
    exact ite_eq_left_iff.2 fun h ↦ absurd le_rfl h
  · rw [selectSugar_eq_selectNormal_of_isDegreeCompatible isDegreeCompatible_degRevLex,
      selectNormal_def, benchmarkQueue_def, selectMinByScore_pair, normalScore_benchmark_eq]
    exact ite_eq_left_iff.2 fun h ↦ absurd le_rfl h
  · rw [selectEntropy_def, benchmarkQueue_def, selectMinByScore_pair,
      entropyScore_benchmark_01, entropyScore_benchmark_02]
    exact ite_eq_right_iff.2 (by norm_num)

/-- **Concrete separation benchmark over $\mathbb{Q}[x_0, x_1]$ (the PHCpack coefficient field)**
under graded reverse lexicographic order. -/
theorem separation_degRevLex_rat :
    selectFirst benchmarkQueue = some (0, 1) ∧
      selectNormal grevlex2 (benchmarkSystem ℚ) benchmarkQueue = some (0, 1) ∧
      selectDegree grevlex2 (benchmarkSystem ℚ) benchmarkQueue = some (0, 1) ∧
      selectSugar grevlex2 (benchmarkSystem ℚ) benchmarkQueue = some (0, 1) ∧
      selectEntropy grevlex2 (benchmarkSystem ℚ) benchmarkQueue = some (0, 2) :=
  separation_degRevLex (R := ℚ)

/-- **Concrete separation benchmark over $(\mathbb{Z}/32003\mathbb{Z})[x_0, x_1]$ (the synthetic
dataset coefficient field)** under graded reverse lexicographic order. -/
theorem separation_degRevLex_zmod32003 :
    selectFirst benchmarkQueue = some (0, 1) ∧
      selectNormal grevlex2 (benchmarkSystem (ZMod 32003)) benchmarkQueue = some (0, 1) ∧
      selectDegree grevlex2 (benchmarkSystem (ZMod 32003)) benchmarkQueue = some (0, 1) ∧
      selectSugar grevlex2 (benchmarkSystem (ZMod 32003)) benchmarkQueue = some (0, 1) ∧
      selectEntropy grevlex2 (benchmarkSystem (ZMod 32003)) benchmarkQueue = some (0, 2) :=
  separation_degRevLex (R := ZMod 32003)

end ExperimentalFieldsAndBenchmarks

/-! ### 3. Section 6 tie-fallback converse witness -/

section TieFallbackWitnesses

variable {R : Type*} [CommRing R]

variable (R) in
/-- Polynomial system $G = [x_0 x_1 + 1,\; x_0^2 + x_1,\; x_1^2 + x_0] \subset R[x_0, x_1]$
exhibiting the Section 6 phenomenon: both S-polynomials have identical term-degree entropy `1`,
forcing `selectEntropy` to fall back to `First` (`(0, 1)`), while `selectSugar` uses `selectNormal`
as tie-breaker to select `(0, 2)`. -/
noncomputable def tieFallbackSystem : List (MvPolynomial (Fin 2) R) :=
  [X 0 * X 1 + 1, X 0 ^ 2 + X 1, X 1 ^ 2 + X 0]

theorem tieFallbackSystem_def :
    tieFallbackSystem R =
      ([X 0 * X 1 + 1, X 0 ^ 2 + X 1, X 1 ^ 2 + X 0] : List (MvPolynomial (Fin 2) R)) := by
  unfold tieFallbackSystem; rfl

/-- Candidate S-pair queue `[(0, 1), (0, 2)]` for `tieFallbackSystem`. -/
def tieFallbackQueue : List (ℕ × ℕ) := [(0, 1), (0, 2)]

theorem tieFallbackQueue_def : tieFallbackQueue = [(0, 1), (0, 2)] := by
  unfold tieFallbackQueue; rfl

theorem tieFallbackSystem_getD_zero :
    (tieFallbackSystem R).getD 0 0 = (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) := by
  rw [tieFallbackSystem_def]; rfl

theorem tieFallbackSystem_getD_one :
    (tieFallbackSystem R).getD 1 0 = (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) R) := by
  rw [tieFallbackSystem_def]; rfl

theorem tieFallbackSystem_getD_two :
    (tieFallbackSystem R).getD 2 0 = (X 1 ^ 2 + X 0 : MvPolynomial (Fin 2) R) := by
  rw [tieFallbackSystem_def]; rfl

private lemma X_mul_X_eq (a b : Fin 2) :
    (X a * X b : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) (1 : R) := by
  rw [X, X, monomial_mul_monomial, one_mul]

private lemma X_sq_eq (a : Fin 2) :
    (X a ^ 2 : MvPolynomial (Fin 2) R) = monomial (Finsupp.single a 2) (1 : R) := by
  rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

variable [Nontrivial R]

private theorem degree_tieFallback_lt_G0 :
    grevlex2.degree (1 : MvPolynomial (Fin 2) R) ≺[grevlex2]
      grevlex2.degree (X 0 * X 1 : MvPolynomial (Fin 2) R) := by
  classical
  rw [grevlex2.degree_one, X_mul_X_eq, grevlex2.degree_monomial, ite_eq_right one_ne_zero]
  exact isDegreeCompatible_degRevLex 0 (Finsupp.single 0 1 + Finsupp.single 1 1)
    (by simp [Finsupp.degree_single])

private theorem degree_tieFallback_G0 :
    grevlex2.degree (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
  classical
  rw [grevlex2.degree_add_of_lt degree_tieFallback_lt_G0, X_mul_X_eq,
    grevlex2.degree_monomial, ite_eq_right one_ne_zero]

private theorem leadingCoeff_tieFallback_G0 :
    grevlex2.leadingCoeff (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) = 1 := by
  rw [grevlex2.leadingCoeff_add_of_lt degree_tieFallback_lt_G0, X_mul_X_eq,
    grevlex2.leadingCoeff_monomial]

private theorem degree_tieFallback_lt_G1 :
    grevlex2.degree (X 1 : MvPolynomial (Fin 2) R) ≺[grevlex2]
      grevlex2.degree (X 0 ^ 2 : MvPolynomial (Fin 2) R) := by
  classical
  rw [grevlex2.degree_X, X_sq_eq, grevlex2.degree_monomial, ite_eq_right one_ne_zero]
  exact isDegreeCompatible_degRevLex (Finsupp.single 1 1) (Finsupp.single 0 2)
    (by simp [Finsupp.degree_single])

private theorem degree_tieFallback_G1 :
    grevlex2.degree (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) R) = Finsupp.single 0 2 := by
  classical
  rw [grevlex2.degree_add_of_lt degree_tieFallback_lt_G1, X_sq_eq,
    grevlex2.degree_monomial, ite_eq_right one_ne_zero]

private theorem leadingCoeff_tieFallback_G1 :
    grevlex2.leadingCoeff (X 0 ^ 2 + X 1 : MvPolynomial (Fin 2) R) = 1 := by
  rw [grevlex2.leadingCoeff_add_of_lt degree_tieFallback_lt_G1, X_sq_eq,
    grevlex2.leadingCoeff_monomial]

private theorem degree_tieFallback_lt_G2 :
    grevlex2.degree (X 0 : MvPolynomial (Fin 2) R) ≺[grevlex2]
      grevlex2.degree (X 1 ^ 2 : MvPolynomial (Fin 2) R) := by
  classical
  rw [grevlex2.degree_X, X_sq_eq, grevlex2.degree_monomial, ite_eq_right one_ne_zero]
  exact isDegreeCompatible_degRevLex (Finsupp.single 0 1) (Finsupp.single 1 2)
    (by simp [Finsupp.degree_single])

private theorem degree_tieFallback_G2 :
    grevlex2.degree (X 1 ^ 2 + X 0 : MvPolynomial (Fin 2) R) = Finsupp.single 1 2 := by
  classical
  rw [grevlex2.degree_add_of_lt degree_tieFallback_lt_G2, X_sq_eq,
    grevlex2.degree_monomial, ite_eq_right one_ne_zero]

private theorem leadingCoeff_tieFallback_G2 :
    grevlex2.leadingCoeff (X 1 ^ 2 + X 0 : MvPolynomial (Fin 2) R) = 1 := by
  rw [grevlex2.leadingCoeff_add_of_lt degree_tieFallback_lt_G2, X_sq_eq,
    grevlex2.leadingCoeff_monomial]

private theorem pairLcm_tieFallback_01 :
    pairLcm grevlex2 (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) (X 0 ^ 2 + X 1) =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
  rw [pairLcm_def, degree_tieFallback_G0, degree_tieFallback_G1]
  ext i; fin_cases i <;> simp

private theorem pairLcm_tieFallback_02 :
    pairLcm grevlex2 (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) (X 1 ^ 2 + X 0) =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
  rw [pairLcm_def, degree_tieFallback_G0, degree_tieFallback_G2]
  ext i; fin_cases i <;> simp

private theorem pairLcm_tieFallback_02_lt_01 :
    (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) ≺[grevlex2]
      (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) := by
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists,
    TauCeti.ofDegRevLex_toDegRevLex, TauCeti.ofDegRevLex_toDegRevLex]
  refine Or.inr ⟨by simp [Finsupp.degree_single], 1, fun j hj ↦ ?_, by simp⟩
  exfalso; omega

private theorem sPolynomial_tieFallback_01 :
    grevlex2.sPolynomial (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) (X 0 ^ 2 + X 1) =
      monomial (Finsupp.single 0 1) (1 : R) + monomial (Finsupp.single 1 2) (-1 : R) := by
  have htsub1 : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) -
      (Finsupp.single 0 1 + Finsupp.single 1 1) = Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp
  have htsub2 : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) - Finsupp.single 0 2 =
      Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [grevlex2.sPolynomial_def, ← pairLcm_def, pairLcm_tieFallback_01,
    degree_tieFallback_G0, degree_tieFallback_G1, leadingCoeff_tieFallback_G0,
    leadingCoeff_tieFallback_G1, htsub1, htsub2]
  change X 0 * (X 0 * X 1 + 1) - X 1 * (X 0 ^ 2 + X 1) = _
  have hring : (X 0 * (X 0 * X 1 + 1) - X 1 * (X 0 ^ 2 + X 1) : MvPolynomial (Fin 2) R) =
      X 0 + -(X 1 ^ 2) := by ring
  rw [hring, X, X_pow_eq_monomial, ← map_neg]

private theorem sPolynomial_tieFallback_02 :
    grevlex2.sPolynomial (X 0 * X 1 + 1 : MvPolynomial (Fin 2) R) (X 1 ^ 2 + X 0) =
      monomial (Finsupp.single 1 1) (1 : R) + monomial (Finsupp.single 0 2) (-1 : R) := by
  have htsub1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2) -
      (Finsupp.single 0 1 + Finsupp.single 1 1) = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  have htsub2 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2) - Finsupp.single 1 2 =
      Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [grevlex2.sPolynomial_def, ← pairLcm_def, pairLcm_tieFallback_02,
    degree_tieFallback_G0, degree_tieFallback_G2, leadingCoeff_tieFallback_G0,
    leadingCoeff_tieFallback_G2, htsub1, htsub2]
  change X 1 * (X 0 * X 1 + 1) - X 0 * (X 1 ^ 2 + X 0) = _
  have hring : (X 1 * (X 0 * X 1 + 1) - X 0 * (X 1 ^ 2 + X 0) : MvPolynomial (Fin 2) R) =
      X 1 + -(X 0 ^ 2) := by ring
  rw [hring, X, X_pow_eq_monomial, ← map_neg]

/-- Under `degRevLex`, both `(0, 1)` and `(0, 2)` in `tieFallbackSystem R` have S-polynomial
homogeneity entropy `1`. -/
theorem tieFallback_entropyScore_eq :
    entropyScore grevlex2 (tieFallbackSystem R) (0, 1) = 1 ∧
      entropyScore grevlex2 (tieFallbackSystem R) (0, 2) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [entropyScore_def, tieFallbackSystem_getD_zero, tieFallbackSystem_getD_one,
      sPolynomial_tieFallback_01]
    refine homogeneityEntropy_monomial_add_monomial_of_degree_ne ?_ one_ne_zero
      (neg_ne_zero.2 one_ne_zero)
    simp [Finsupp.degree_single]
  · rw [entropyScore_def, tieFallbackSystem_getD_zero, tieFallbackSystem_getD_two,
      sPolynomial_tieFallback_02]
    refine homogeneityEntropy_monomial_add_monomial_of_degree_ne ?_ one_ne_zero
      (neg_ne_zero.2 one_ne_zero)
    simp [Finsupp.degree_single]

/-- Under `degRevLex`, both `(0, 1)` and `(0, 2)` in `tieFallbackSystem R` have Degree and Sugar
score `3`, while `normalScore` strictly prefers `(0, 2)` over `(0, 1)`. -/
theorem tieFallback_scores :
    degreeScore grevlex2 (tieFallbackSystem R) (0, 1) = 3 ∧
      degreeScore grevlex2 (tieFallbackSystem R) (0, 2) = 3 ∧
      sugarScore grevlex2 (tieFallbackSystem R) (0, 1) = 3 ∧
      sugarScore grevlex2 (tieFallbackSystem R) (0, 2) = 3 ∧
      normalScore grevlex2 (tieFallbackSystem R) (0, 2) <
        normalScore grevlex2 (tieFallbackSystem R) (0, 1) := by
  have hd01 : degreeScore grevlex2 (tieFallbackSystem R) (0, 1) = 3 := by
    rw [degreeScore_def, tieFallbackSystem_getD_zero, tieFallbackSystem_getD_one,
      pairLcm_tieFallback_01]
    simp [Finsupp.degree_single]
  have hd02 : degreeScore grevlex2 (tieFallbackSystem R) (0, 2) = 3 := by
    rw [degreeScore_def, tieFallbackSystem_getD_zero, tieFallbackSystem_getD_two,
      pairLcm_tieFallback_02]
    simp [Finsupp.degree_single]
  have hnlt : normalScore grevlex2 (tieFallbackSystem R) (0, 2) <
      normalScore grevlex2 (tieFallbackSystem R) (0, 1) := by
    rw [normalScore_def, normalScore_def, tieFallbackSystem_getD_zero,
      tieFallbackSystem_getD_one, tieFallbackSystem_getD_two,
      pairLcm_tieFallback_01, pairLcm_tieFallback_02]
    exact pairLcm_tieFallback_02_lt_01
  refine ⟨hd01, hd02, ?_, ?_, hnlt⟩
  · rw [sugarScore_eq_degreeScore_of_isDegreeCompatible isDegreeCompatible_degRevLex]; exact hd01
  · rw [sugarScore_eq_degreeScore_of_isDegreeCompatible isDegreeCompatible_degRevLex]; exact hd02

/-- **Section 6 tie-fallback converse witness.** On `tieFallbackSystem R` and
`tieFallbackQueue = [(0, 1), (0, 2)]` under `degRevLex`, `selectEntropy` (and `selectDegree`) ties
and falls back to queue order (`(0, 1)`), whereas `selectNormal` and `selectSugar` (breaking the
sugar-degree tie by `Normal`) select `(0, 2)`. -/
theorem tieFallback_degRevLex :
    selectFirst tieFallbackQueue = some (0, 1) ∧
      selectEntropy grevlex2 (tieFallbackSystem R) tieFallbackQueue = some (0, 1) ∧
      selectDegree grevlex2 (tieFallbackSystem R) tieFallbackQueue = some (0, 1) ∧
      selectNormal grevlex2 (tieFallbackSystem R) tieFallbackQueue = some (0, 2) ∧
      selectSugar grevlex2 (tieFallbackSystem R) tieFallbackQueue = some (0, 2) := by
  obtain ⟨he1, he2⟩ := tieFallback_entropyScore_eq (R := R)
  obtain ⟨hd1, hd2, _, _, hnlt⟩ := tieFallback_scores (R := R)
  refine ⟨by rw [selectFirst_def, tieFallbackQueue_def]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [selectEntropy_def, tieFallbackQueue_def, selectMinByScore_pair, he1, he2]
    exact ite_eq_left_iff.2 fun h ↦ absurd le_rfl h
  · rw [selectDegree_def, tieFallbackQueue_def, selectMinByScore_pair, hd1, hd2]
    exact ite_eq_left_iff.2 fun h ↦ absurd le_rfl h
  · rw [selectNormal_def, tieFallbackQueue_def, selectMinByScore_pair]
    exact ite_eq_right (not_le_of_gt hnlt)
  · rw [selectSugar_eq_selectNormal_of_isDegreeCompatible isDegreeCompatible_degRevLex,
      selectNormal_def, tieFallbackQueue_def, selectMinByScore_pair]
    exact ite_eq_right (not_le_of_gt hnlt)

/-- **Section 6 tie-fallback converse witness over $\mathbb{Q}[x_0, x_1]$.** -/
theorem tieFallback_degRevLex_rat :
    selectFirst tieFallbackQueue = some (0, 1) ∧
      selectEntropy grevlex2 (tieFallbackSystem ℚ) tieFallbackQueue = some (0, 1) ∧
      selectDegree grevlex2 (tieFallbackSystem ℚ) tieFallbackQueue = some (0, 1) ∧
      selectNormal grevlex2 (tieFallbackSystem ℚ) tieFallbackQueue = some (0, 2) ∧
      selectSugar grevlex2 (tieFallbackSystem ℚ) tieFallbackQueue = some (0, 2) :=
  tieFallback_degRevLex (R := ℚ)

/-- **Section 6 tie-fallback converse witness over $(\mathbb{Z}/32003\mathbb{Z})[x_0, x_1]$.** -/
theorem tieFallback_degRevLex_zmod32003 :
    selectFirst tieFallbackQueue = some (0, 1) ∧
      selectEntropy grevlex2 (tieFallbackSystem (ZMod 32003)) tieFallbackQueue = some (0, 1) ∧
      selectDegree grevlex2 (tieFallbackSystem (ZMod 32003)) tieFallbackQueue = some (0, 1) ∧
      selectNormal grevlex2 (tieFallbackSystem (ZMod 32003)) tieFallbackQueue = some (0, 2) ∧
      selectSugar grevlex2 (tieFallbackSystem (ZMod 32003)) tieFallbackQueue = some (0, 2) :=
  tieFallback_degRevLex (R := ZMod 32003)

end TieFallbackWitnesses

/-! ### 4. Concrete Theorem 2.2 executions over $\mathbb{Q}$ and $\mathbb{Z}/32003\mathbb{Z}$ -/

section ConcreteTheorem2

open scoped Papers.arxiv_2606_07321

private theorem poly_ne_zero_of_leadingCoeff_one {σ R : Type*} [CommRing R] [Nontrivial R]
    (m : MonomialOrder σ) {p : MvPolynomial σ R} (hlc : m.leadingCoeff p = 1) : p ≠ 0 := by
  intro h0; rw [h0, m.leadingCoeff_zero] at hlc; exact zero_ne_one hlc

theorem benchmarkSystem_ne_zero {k : Type*} [Field k] :
    ∀ f ∈ benchmarkSystem k, f ≠ 0 := by
  rw [benchmarkSystem_def]; intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact poly_ne_zero_of_leadingCoeff_one grevlex2 leadingCoeff_benchmark_G0
  · exact poly_ne_zero_of_leadingCoeff_one grevlex2 leadingCoeff_benchmark_G1
  · exact X_ne_zero 1

theorem tieFallbackSystem_ne_zero {k : Type*} [Field k] :
    ∀ f ∈ tieFallbackSystem k, f ≠ 0 := by
  rw [tieFallbackSystem_def]; intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact poly_ne_zero_of_leadingCoeff_one grevlex2 leadingCoeff_tieFallback_G0
  · exact poly_ne_zero_of_leadingCoeff_one grevlex2 leadingCoeff_tieFallback_G1
  · exact poly_ne_zero_of_leadingCoeff_one grevlex2 leadingCoeff_tieFallback_G2

/-- Concrete Theorem 2.2 execution of Algorithm 1 with Gebauer–Möller pair updates and
`selectEntropy` on `benchmarkSystem ℚ` under `degRevLex`. -/
theorem theorem2_benchmarkSystem_rat :
    ∃ st_final : BuchbergerAlgoState (Fin 2) ℚ,
      Relation.ReflTransGen
        (fun a b ↦ BuchbergerAlgoStep .gebauerMoller grevlex2 (selectEntropy grevlex2) b a)
        (initBuchbergerState .gebauerMoller grevlex2 (benchmarkSystem ℚ)) st_final ∧
      st_final.Q = [] ∧
      (∀ f ∈ benchmarkSystem ℚ, f ∈ st_final.G) ∧
      Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) ℚ)) =
        Ideal.span ({f | f ∈ benchmarkSystem ℚ} : Set (MvPolynomial (Fin 2) ℚ)) ∧
      IsPaperGroebnerBasis grevlex2 ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) ℚ)) :=
  theorem2_buchberger_algorithm .gebauerMoller grevlex2 (selectEntropy grevlex2)
    (isValidPairSelector_selectEntropy grevlex2) benchmarkSystem_ne_zero

/-- Concrete Theorem 2.2 execution of Algorithm 1 with Gebauer–Möller pair updates and
`selectEntropy` on `benchmarkSystem (ZMod 32003)` under `degRevLex`. -/
theorem theorem2_benchmarkSystem_zmod32003 :
    ∃ st_final : BuchbergerAlgoState (Fin 2) (ZMod 32003),
      Relation.ReflTransGen
        (fun a b ↦ BuchbergerAlgoStep .gebauerMoller grevlex2 (selectEntropy grevlex2) b a)
        (initBuchbergerState .gebauerMoller grevlex2 (benchmarkSystem (ZMod 32003))) st_final ∧
      st_final.Q = [] ∧
      (∀ f ∈ benchmarkSystem (ZMod 32003), f ∈ st_final.G) ∧
      Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) (ZMod 32003))) =
        Ideal.span ({f | f ∈ benchmarkSystem (ZMod 32003)} :
          Set (MvPolynomial (Fin 2) (ZMod 32003))) ∧
      IsPaperGroebnerBasis grevlex2
        ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) (ZMod 32003))) :=
  theorem2_buchberger_algorithm .gebauerMoller grevlex2 (selectEntropy grevlex2)
    (isValidPairSelector_selectEntropy grevlex2) benchmarkSystem_ne_zero

/-- Concrete Theorem 2.2 execution of Algorithm 1 with Gebauer–Möller pair updates and
`selectSugar` on `tieFallbackSystem ℚ` under `degRevLex`. -/
theorem theorem2_tieFallbackSystem_rat :
    ∃ st_final : BuchbergerAlgoState (Fin 2) ℚ,
      Relation.ReflTransGen
        (fun a b ↦ BuchbergerAlgoStep .gebauerMoller grevlex2 (selectSugar grevlex2) b a)
        (initBuchbergerState .gebauerMoller grevlex2 (tieFallbackSystem ℚ)) st_final ∧
      st_final.Q = [] ∧
      (∀ f ∈ tieFallbackSystem ℚ, f ∈ st_final.G) ∧
      Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) ℚ)) =
        Ideal.span ({f | f ∈ tieFallbackSystem ℚ} : Set (MvPolynomial (Fin 2) ℚ)) ∧
      IsPaperGroebnerBasis grevlex2 ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) ℚ)) :=
  theorem2_buchberger_algorithm .gebauerMoller grevlex2 (selectSugar grevlex2)
    (isValidPairSelector_selectSugar grevlex2) tieFallbackSystem_ne_zero

/-- Concrete Theorem 2.2 execution of Algorithm 1 with Gebauer–Möller pair updates and
`selectSugar` on `tieFallbackSystem (ZMod 32003)` under `degRevLex`. -/
theorem theorem2_tieFallbackSystem_zmod32003 :
    ∃ st_final : BuchbergerAlgoState (Fin 2) (ZMod 32003),
      Relation.ReflTransGen
        (fun a b ↦ BuchbergerAlgoStep .gebauerMoller grevlex2 (selectSugar grevlex2) b a)
        (initBuchbergerState .gebauerMoller grevlex2 (tieFallbackSystem (ZMod 32003))) st_final ∧
      st_final.Q = [] ∧
      (∀ f ∈ tieFallbackSystem (ZMod 32003), f ∈ st_final.G) ∧
      Ideal.span ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) (ZMod 32003))) =
        Ideal.span ({f | f ∈ tieFallbackSystem (ZMod 32003)} :
          Set (MvPolynomial (Fin 2) (ZMod 32003))) ∧
      IsPaperGroebnerBasis grevlex2
        ({f | f ∈ st_final.G} : Set (MvPolynomial (Fin 2) (ZMod 32003))) :=
  theorem2_buchberger_algorithm .gebauerMoller grevlex2 (selectSugar grevlex2)
    (isValidPairSelector_selectSugar grevlex2) tieFallbackSystem_ne_zero

end ConcreteTheorem2

end Papers.arxiv_2606_07321
