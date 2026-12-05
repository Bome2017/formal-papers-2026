module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxuan Luo, Tingzeng Wu, Hong-Jian Lai,
   "On the Greedoid Tutte Polynomial for simple rooted graphs", arXiv:2608.20843,
   https://arxiv.org/abs/2608.20843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.Graph.Union

/-!
# Bivariate $x$-Valuation, Multigraph Tutte Polynomial, and Edge-Connectivity Coefficients

This module develops under standard Lean axioms the algebraic and graph-theoretic preliminaries
on bivariate $x$-divisibility and the multigraph Tutte polynomial for `arXiv:2608.20843`:

1. **Bivariate $x$-order and univariate slices**: the evaluations `evalXZero` ($P(0, Y)$) and
   `evalXOne` ($P(1, Y)$) on `MvPolynomial (Fin 2) ℤ`, the $x$-valuation `ordX` characterizing the
   maximum power of $x$ dividing a nonzero bivariate polynomial, its factorization criterion, and
   additivity across products.
2. **Multigraph rank and Tutte polynomial**: the spanning-subgraph rank `graphRank` and corank-
   nullity polynomial `graphTuttePoly` on `Graph α β`, their exact agreement with
   `Graph.cycleMatroid.rk` and `Graph.cycleMatroid.tuttePoly` on finite multigraphs, and the
   connected-spanning expansion of $T(G; 1, Y)$ on finite connected multigraphs.
3. **Guan–Jin–Kálmán edge-connectivity characterization and leading coefficients**: the exact
   equivalence between $(k + 1)$-edge-connectivity of a finite connected multigraph with at least
   two vertices and the binomial formula for the top $k + 1$ coefficients of $T(G; 1, Y)$, explicit
   counterexamples showing that both connectedness and $|V(G)| \ge 2$ are indispensable, and the
   degree, leading coefficient, and subleading bridgeless coefficient of $T(G; 1, Y)$ for finite
   connected loopless multigraphs.

## Main declarations

* `Papers.arxiv_2608_20843.evalXZero`, `Papers.arxiv_2608_20843.evalXOne`: univariate slice
  evaluations $P(0, Y)$ and $P(1, Y)$ in `Polynomial ℤ`.
* `Papers.arxiv_2608_20843.ordX`, `Papers.arxiv_2608_20843.isGreatest_ordX`,
  `Papers.arxiv_2608_20843.ordX_eq_iff`, `Papers.arxiv_2608_20843.ordX_mul`,
  `Papers.arxiv_2608_20843.ordX_prod`: bivariate $x$-order, greatest-divisor property,
  factorization characterization, and multiplicativity.
* `Papers.arxiv_2608_20843.graphRank`, `Papers.arxiv_2608_20843.graphTuttePoly`,
  `Papers.arxiv_2608_20843.graphRank_eq_cycleMatroid_rk`,
  `Papers.arxiv_2608_20843.graphTuttePoly_eq_cycleMatroid_tuttePoly`,
  `Papers.arxiv_2608_20843.evalXOne_graphTuttePoly_eq_finsum_connected`: multigraph rank, Tutte
  polynomial, graphic matroid bridge, and connected-spanning specialization at $x = 1$.
* `Papers.arxiv_2608_20843.guan_coefficients_iff`,
  `Papers.arxiv_2608_20843.guan_coefficients_sub_iff`,
  `Papers.arxiv_2608_20843.disconnected_counterexample_guan_coefficients`,
  `Papers.arxiv_2608_20843.single_vertex_counterexample_guan_coefficients`: repaired
  Guan–Jin–Kálmán edge-connectivity coefficient characterization and counterexamples for the
  omitted hypotheses.
* `Papers.arxiv_2608_20843.degree_evalXOne_graphTuttePoly`,
  `Papers.arxiv_2608_20843.natDegree_evalXOne_graphTuttePoly`,
  `Papers.arxiv_2608_20843.coeff_top_evalXOne_graphTuttePoly`,
  `Papers.arxiv_2608_20843.coeff_sub_one_evalXOne_graphTuttePoly_of_bridgeless`: degree and top
  two coefficients of $T(G; 1, Y)$ for finite connected loopless multigraphs.

## Source correspondence

Source file:
`On_the_Greedoid_Tutte_polynomial_for_simple_rooted_graphs.tex`:

* : `graphRank`, `graphRank_def`, `graphTuttePoly`, `graphTuttePoly_def`,
  `graphTuttePoly_eq_finset_sum`, `graphRank_eq_cycleMatroid_rk`,
  `graphTuttePoly_eq_cycleMatroid_tuttePoly`, `evalXOne_graphTuttePoly_of_edgeSet_eq_empty`,
  `evalXOne_graphTuttePoly_eq_finsum_connected`, `evalXOne_graphTuttePoly_eq_finset_sum_connected`.
* : `evalXZero`, `evalXZero_def`, `evalXOne`, `evalXOne_def`, `ordX`,
  `ordX_def`, `dvd_X_zero_iff_evalXZero_eq_zero`, `isGreatest_ordX`, `ordX_eq_iff`,
  `ordX_eq_zero_iff`.
* : `ordX_mul`, `ordX_prod`.
*  and : `guan_coefficients_iff`,
  `guan_coefficients_sub_iff`, `disconnected_counterexample_guan_coefficients`,
  `single_vertex_counterexample_guan_coefficients`.
* : `degree_evalXOne_graphTuttePoly`, `natDegree_evalXOne_graphTuttePoly`,
  `coeff_top_evalXOne_graphTuttePoly`, `coeff_sub_one_evalXOne_graphTuttePoly_of_bridgeless`.

## Formalization Notes

In , the compiled statement omits the standing hypotheses of the
cited theorem of Guan, Jin, and Kálmán that $G$ is connected and $|V(G)| \ge 2$. Without
connectedness, the multigraph with two parallel edges between $0$ and $1$ plus an isolated vertex
$2$ satisfies $|V(G)| = 3$, $|E(G)| = 2$, and $T(G; 1, Y) = 1 + Y$, so at $k = 0$ and $j = 0$ its
constant coefficient $1$ equals $\binom{1}{1} = 1$, yet $G$ is not $1$-edge-connected
(`disconnected_counterexample_guan_coefficients`). Without $|V(G)| \ge 2$, the single-vertex simple
connected graph $K_1$ satisfies $T(K_1; 1, Y) = 1$ and is $1$-edge-connected, while the binomial
expression $\binom{|E(G)| - j - 1}{|V(G)| - 2}$ has negative lower index $|V(G)| - 2 = -1$ (and at
$k = 1, j = -1$ the negative-index coefficient vanishes; see
`single_vertex_counterexample_guan_coefficients`). Both `guan_coefficients_iff` and
`guan_coefficients_sub_iff` include `G.Connected` and `2 ≤ V(G).ncard`.
-/

public section

open Set Function
open scoped BigOperators Graph Matroid

namespace Papers.arxiv_2608_20843

/-! ### Part 1: Bivariate $x$-Valuation `ordX` and Slice Evaluations -/

section OrdX

/-- Evaluates a bivariate integer polynomial $P(x, y) \in \mathbb{Z}[x, y]$ at $x = 0$, returning
the univariate polynomial $P(0, Y) \in \mathbb{Z}[Y]$. -/
noncomputable def evalXZero (P : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  MvPolynomial.aeval ![0, Polynomial.X] P

/-- Evaluates a bivariate integer polynomial $P(x, y) \in \mathbb{Z}[x, y]$ at $x = 1$, returning
the univariate polynomial $P(1, Y) \in \mathbb{Z}[Y]$. -/
noncomputable def evalXOne (P : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  MvPolynomial.aeval ![1, Polynomial.X] P

/-- Unfolding characterization of `evalXZero`. -/
theorem evalXZero_def (P : MvPolynomial (Fin 2) ℤ) :
    evalXZero P = MvPolynomial.aeval ![0, Polynomial.X] P := by rw [evalXZero]

/-- Unfolding characterization of `evalXOne`. -/
theorem evalXOne_def (P : MvPolynomial (Fin 2) ℤ) :
    evalXOne P = MvPolynomial.aeval ![1, Polynomial.X] P := by rw [evalXOne]

@[simp]
theorem evalXZero_zero : evalXZero 0 = 0 := map_zero _

@[simp]
theorem evalXZero_one : evalXZero 1 = 1 := map_one _

@[simp]
theorem evalXZero_add (P Q : MvPolynomial (Fin 2) ℤ) :
    evalXZero (P + Q) = evalXZero P + evalXZero Q := map_add _ P Q

@[simp]
theorem evalXZero_sub (P Q : MvPolynomial (Fin 2) ℤ) :
    evalXZero (P - Q) = evalXZero P - evalXZero Q := map_sub _ P Q

@[simp]
theorem evalXZero_neg (P : MvPolynomial (Fin 2) ℤ) :
    evalXZero (-P) = -evalXZero P := map_neg _ P

@[simp]
theorem evalXZero_mul (P Q : MvPolynomial (Fin 2) ℤ) :
    evalXZero (P * Q) = evalXZero P * evalXZero Q := map_mul _ P Q

@[simp]
theorem evalXZero_pow (P : MvPolynomial (Fin 2) ℤ) (n : ℕ) :
    evalXZero (P ^ n) = (evalXZero P) ^ n := map_pow _ P n

@[simp]
theorem evalXZero_intCast (c : ℤ) : evalXZero (c : MvPolynomial (Fin 2) ℤ) = (c : Polynomial ℤ) :=
  map_intCast (MvPolynomial.aeval ![0, Polynomial.X]) c

theorem evalXZero_C (c : ℤ) : evalXZero (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalXZero]

@[simp]
theorem evalXZero_X_zero : evalXZero (MvPolynomial.X 0) = 0 := by
  simp [evalXZero]

@[simp]
theorem evalXZero_X_one : evalXZero (MvPolynomial.X 1) = Polynomial.X := by
  simp [evalXZero]

@[simp]
theorem evalXZero_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    evalXZero (∑ i ∈ s, f i) = ∑ i ∈ s, evalXZero (f i) :=
  map_sum (MvPolynomial.aeval ![0, Polynomial.X]) f s

@[simp]
theorem evalXOne_zero : evalXOne 0 = 0 := map_zero _

@[simp]
theorem evalXOne_one : evalXOne 1 = 1 := map_one _

@[simp]
theorem evalXOne_add (P Q : MvPolynomial (Fin 2) ℤ) :
    evalXOne (P + Q) = evalXOne P + evalXOne Q := map_add _ P Q

@[simp]
theorem evalXOne_sub (P Q : MvPolynomial (Fin 2) ℤ) :
    evalXOne (P - Q) = evalXOne P - evalXOne Q := map_sub _ P Q

@[simp]
theorem evalXOne_neg (P : MvPolynomial (Fin 2) ℤ) :
    evalXOne (-P) = -evalXOne P := map_neg _ P

@[simp]
theorem evalXOne_mul (P Q : MvPolynomial (Fin 2) ℤ) :
    evalXOne (P * Q) = evalXOne P * evalXOne Q := map_mul _ P Q

@[simp]
theorem evalXOne_pow (P : MvPolynomial (Fin 2) ℤ) (n : ℕ) :
    evalXOne (P ^ n) = (evalXOne P) ^ n := map_pow _ P n

@[simp]
theorem evalXOne_intCast (c : ℤ) : evalXOne (c : MvPolynomial (Fin 2) ℤ) = (c : Polynomial ℤ) :=
  map_intCast (MvPolynomial.aeval ![1, Polynomial.X]) c

theorem evalXOne_C (c : ℤ) : evalXOne (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalXOne]

@[simp]
theorem evalXOne_X_zero : evalXOne (MvPolynomial.X 0) = 1 := by
  simp [evalXOne]

@[simp]
theorem evalXOne_X_one : evalXOne (MvPolynomial.X 1) = Polynomial.X := by
  simp [evalXOne]

@[simp]
theorem evalXOne_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    evalXOne (∑ i ∈ s, f i) = ∑ i ∈ s, evalXOne (f i) :=
  map_sum (MvPolynomial.aeval ![1, Polynomial.X]) f s

/-- The $x$-order $\mathrm{ord}_x P = \sup \{a \in \mathbb{N} \mid x^a \mid P(x, y)\}$ of a
bivariate polynomial $P \in \mathbb{Z}[x, y]$, equal to the greatest exponent $a$ with $x^a \mid P$
whenever $P \ne 0$. -/
noncomputable def ordX (P : MvPolynomial (Fin 2) ℤ) : ℕ :=
  sSup {a : ℕ | (MvPolynomial.X (0 : Fin 2)) ^ a ∣ P}

/-- Unfolding characterization of `ordX`. -/
theorem ordX_def (P : MvPolynomial (Fin 2) ℤ) :
    ordX P = sSup {a : ℕ | (MvPolynomial.X (0 : Fin 2)) ^ a ∣ P} := by rw [ordX]

private theorem aeval_X_fin1_injective :
    Function.Injective (MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ)) := by
  intro p q hpq
  ext m
  have h1 : ∀ r : MvPolynomial (Fin 1) ℤ,
      (MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ) r).coeff (m 0) =
        r.coeff m := by
    intro r
    induction r using MvPolynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial d c =>
      simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_one,
        Matrix.cons_val_zero, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_boole, MvPolynomial.coeff_monomial]
      have hd : d = m ↔ m 0 = d 0 := by
        refine ⟨fun h ↦ h ▸ rfl, fun h ↦ Finsupp.ext fun i ↦ ?_⟩
        rw [Subsingleton.elim i 0]; exact h.symm
      by_cases h : m 0 = d 0
      · simp [h, hd.mpr h]
      · have hne : d ≠ m := fun hdm ↦ h (hd.mp hdm)
        simp [h, hne]
  rw [← h1 p, ← h1 q, hpq]

private theorem evalXZero_eq_aeval_coeff_zero (P : MvPolynomial (Fin 2) ℤ) :
    evalXZero P =
      MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ)
        ((MvPolynomial.finSuccEquiv ℤ 1 P).coeff 0) := by
  let ψ : Polynomial (MvPolynomial (Fin 1) ℤ) →+* Polynomial ℤ :=
    (MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ)).toRingHom.comp
      Polynomial.constantCoeff
  have hhom : (MvPolynomial.aeval (R := ℤ) (![0, Polynomial.X] : Fin 2 → Polynomial ℤ)).toRingHom =
      ψ.comp (MvPolynomial.finSuccEquiv ℤ 1).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
    · intro i
      fin_cases i
      · simp [ψ, MvPolynomial.finSuccEquiv_X_zero]
      · change MvPolynomial.aeval (R := ℤ) ![0, Polynomial.X] (MvPolynomial.X (Fin.succ 0)) =
          ψ (MvPolynomial.finSuccEquiv ℤ 1 (MvPolynomial.X (Fin.succ 0)))
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [ψ]
  exact RingHom.congr_fun hhom P

/-- The indeterminate $x = X_0$ divides $P \in \mathbb{Z}[x, y]$ if and only if $P(0, Y) = 0$. -/
theorem dvd_X_zero_iff_evalXZero_eq_zero (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.X 0 ∣ P ↔ evalXZero P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    simp
  · intro h0
    let φ := MvPolynomial.aeval (R := ℤ) (![Polynomial.X] : Fin 1 → Polynomial ℤ)
    rw [evalXZero_eq_aeval_coeff_zero, ← map_zero φ] at h0
    have hc0 : (MvPolynomial.finSuccEquiv ℤ 1 P).coeff 0 = 0 := aeval_X_fin1_injective h0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
    refine ⟨(MvPolynomial.finSuccEquiv ℤ 1).symm q, ?_⟩
    apply (MvPolynomial.finSuccEquiv ℤ 1).injective
    rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
    exact hq

private theorem X_zero_pow_dvd_le_totalDegree {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) {a : ℕ}
    (ha : (MvPolynomial.X (0 : Fin 2)) ^ a ∣ P) : a ≤ P.totalDegree := by
  obtain ⟨Q, rfl⟩ := ha
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hQ)
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 a
  have hmon : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a =
      MvPolynomial.monomial s 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hsm : s + m ∈ (MvPolynomial.X 0 ^ a * Q).support := by
    rw [hmon, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp hm
  have hle := MvPolynomial.le_totalDegree hsm
  have ha_le : a ≤ (s + m).sum fun _ e ↦ e := by
    have hsum : ((s + m).sum fun _ e ↦ e) = a + m 0 + m 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two, s]
    omega
  exact ha_le.trans hle

private theorem bddAbove_dvd_set {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    BddAbove {a : ℕ | (MvPolynomial.X (0 : Fin 2)) ^ a ∣ P} :=
  ⟨P.totalDegree, fun _ ha ↦ X_zero_pow_dvd_le_totalDegree hP ha⟩

/-- For every nonzero polynomial $P \in \mathbb{Z}[x, y]$, `ordX P` is the greatest element of
$\{a \in \mathbb{N} \mid x^a \mid P(x, y)\}$. -/
theorem isGreatest_ordX {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    IsGreatest {a : ℕ | (MvPolynomial.X 0) ^ a ∣ P} (ordX P) := by
  have hne : {a : ℕ | (MvPolynomial.X (0 : Fin 2)) ^ a ∣ P}.Nonempty := ⟨0, by simp⟩
  have hbdd := bddAbove_dvd_set hP
  exact ⟨Nat.sSup_mem hne hbdd, fun a ha ↦ le_csSup hbdd ha⟩

/-- Factorization characterization of `ordX`: for $P \ne 0$, `ordX P = a` holds if and only if
$P = x^a Q$ for some $Q \in \mathbb{Z}[x, y]$ with $Q(0, Y) \ne 0$. -/
theorem ordX_eq_iff {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) (a : ℕ) :
    ordX P = a ↔
      ∃ Q : MvPolynomial (Fin 2) ℤ, P = MvPolynomial.X 0 ^ a * Q ∧ evalXZero Q ≠ 0 := by
  have hG := isGreatest_ordX hP
  constructor
  · rintro rfl
    obtain ⟨Q, hPQ⟩ := hG.1
    refine ⟨Q, hPQ, fun hQ0 ↦ ?_⟩
    obtain ⟨R, rfl⟩ := (dvd_X_zero_iff_evalXZero_eq_zero Q).mpr hQ0
    have hdvd : (MvPolynomial.X (0 : Fin 2)) ^ (ordX P + 1) ∣ P :=
      ⟨R, by (conv_lhs => rw [hPQ]); rw [pow_succ, mul_assoc]⟩
    have hle := hG.2 hdvd
    omega
  · rintro ⟨Q, rfl, hQ0⟩
    have ha_le : a ≤ ordX (MvPolynomial.X 0 ^ a * Q) := hG.2 ⟨Q, rfl⟩
    by_contra hne
    have hlt : a + 1 ≤ ordX (MvPolynomial.X 0 ^ a * Q) := by omega
    have hdvd : (MvPolynomial.X (0 : Fin 2)) ^ (a + 1) ∣ MvPolynomial.X 0 ^ a * Q :=
      (pow_dvd_pow _ hlt).trans hG.1
    obtain ⟨R, hR⟩ := hdvd
    rw [pow_succ, mul_assoc] at hR
    have hX0 : (MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
      pow_ne_zero a (MvPolynomial.X_ne_zero 0)
    have hQR : Q = MvPolynomial.X 0 * R := mul_left_cancel₀ hX0 hR
    exact hQ0 ((dvd_X_zero_iff_evalXZero_eq_zero Q).mp ⟨R, hQR⟩)

/-- For $P \ne 0$, `ordX P = 0` holds if and only if $P(0, Y) \ne 0$. -/
theorem ordX_eq_zero_iff {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    ordX P = 0 ↔ evalXZero P ≠ 0 := by
  rw [ordX_eq_iff hP 0]
  simp

/-- Additivity of `ordX` on products of nonzero bivariate integer polynomials:
$\mathrm{ord}_x(P Q) = \mathrm{ord}_x P + \mathrm{ord}_x Q$. -/
theorem ordX_mul {P Q : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ordX (P * Q) = ordX P + ordX Q := by
  obtain ⟨P₀, hP₀, hP₀_eval⟩ := (ordX_eq_iff hP (ordX P)).mp rfl
  obtain ⟨Q₀, hQ₀, hQ₀_eval⟩ := (ordX_eq_iff hQ (ordX Q)).mp rfl
  refine (ordX_eq_iff (mul_ne_zero hP hQ) (ordX P + ordX Q)).mpr ⟨P₀ * Q₀, ?_, ?_⟩
  · conv_lhs => rw [hP₀, hQ₀]
    rw [pow_add]
    ring
  · rw [evalXZero_mul]
    exact mul_ne_zero hP₀_eval hQ₀_eval

/-- Additivity of `ordX` across finite products of nonzero bivariate integer polynomials. -/
theorem ordX_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ordX (∏ i ∈ s, f i) = ∑ i ∈ s, ordX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact (ordX_eq_zero_iff one_ne_zero).mpr (by simp)
  | @insert a s has ih =>
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert has, Finset.sum_insert has, ordX_mul ha hprod_ne, ih hs]

@[simp]
theorem ordX_one : ordX 1 = 0 :=
  (ordX_eq_zero_iff one_ne_zero).mpr (by simp)

@[simp]
theorem ordX_X_zero : ordX (MvPolynomial.X 0) = 1 :=
  (ordX_eq_iff (MvPolynomial.X_ne_zero 0) 1).mpr ⟨1, by simp, by simp⟩

@[simp]
theorem ordX_X_zero_pow (a : ℕ) : ordX (MvPolynomial.X 0 ^ a) = a :=
  (ordX_eq_iff (pow_ne_zero a (MvPolynomial.X_ne_zero 0)) a).mpr ⟨1, by simp, by simp⟩

@[simp]
theorem ordX_X_one_pow (q : ℕ) : ordX (MvPolynomial.X 1 ^ q) = 0 :=
  (ordX_eq_zero_iff (pow_ne_zero q (MvPolynomial.X_ne_zero 1))).mpr
    (by simp [pow_ne_zero q Polynomial.X_ne_zero])

end OrdX

/-! ### Part 2: Multigraph Rank and Tutte Polynomial -/

section GraphTutte

variable {α β : Type*}

/-- The spanning-subgraph rank $\rho_G(A) = |V(G)| - \kappa(G \mid A)$ of an edge subset `A` in a
multigraph `G`. -/
noncomputable def graphRank (G : Graph α β) (A : Set β) : ℕ :=
  V(G).ncard - (G.restrict A).componentCount

/-- Unfolding characterization of `graphRank`. -/
theorem graphRank_def (G : Graph α β) (A : Set β) :
    graphRank G A = V(G).ncard - (G.restrict A).componentCount := by rw [graphRank]

/-- The bivariate Tutte polynomial $T(G; x, y) \in \mathbb{Z}[x, y]$ of a multigraph `G`, defined
by the corank-nullity sum over all subsets `A ⊆ E(G)`. -/
noncomputable def graphTuttePoly (G : Graph α β) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ A ∈ Set.powerset E(G),
    (MvPolynomial.X 0 - 1) ^ (graphRank G E(G) - graphRank G A) *
      (MvPolynomial.X 1 - 1) ^ (A.ncard - graphRank G A)

/-- Unfolding characterization of `graphTuttePoly`. -/
theorem graphTuttePoly_def (G : Graph α β) :
    graphTuttePoly G = ∑ᶠ A ∈ Set.powerset E(G),
      (MvPolynomial.X 0 - 1) ^ (graphRank G E(G) - graphRank G A) *
        (MvPolynomial.X 1 - 1) ^ (A.ncard - graphRank G A) := by rw [graphTuttePoly]

/-- Finset-powerset expansion of `graphTuttePoly` when `E(G)` is finite. -/
theorem graphTuttePoly_eq_finset_sum {G : Graph α β} (hE : E(G).Finite) :
    graphTuttePoly G = ∑ A ∈ hE.toFinset.powerset,
      (MvPolynomial.X 0 - 1) ^ (graphRank G E(G) - graphRank G (A : Set β)) *
        (MvPolynomial.X 1 - 1) ^ ((A : Set β).ncard - graphRank G (A : Set β)) := by
  classical
  rw [graphTuttePoly_def, finsum_mem_eq_finite_toFinset_sum _ hE.powerset]
  refine (Finset.sum_bij (fun (A : Finset β) _ ↦ (A : Set β)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro A hA
    rw [Finite.mem_toFinset, mem_powerset_iff, ← hE.coe_toFinset]
    exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
  · intro A₁ _ A₂ _ hEq
    exact Finset.coe_inj.mp hEq
  · intro S hS
    rw [Finite.mem_toFinset, mem_powerset_iff] at hS
    have hSfin : S.Finite := hE.subset hS
    refine ⟨hSfin.toFinset, Finset.mem_powerset.mpr ?_, hSfin.coe_toFinset⟩
    exact (Finite.toFinset_subset_toFinset).mpr hS

/-- On a multigraph `G` with finitely many vertices, `graphRank G A` agrees with the matroid rank
`G.cycleMatroid.rk A` for every subset `A ⊆ E(G)`. -/
theorem graphRank_eq_cycleMatroid_rk (G : Graph α β) [Finite V(G)] {A : Set β} (hA : A ⊆ E(G)) :
    graphRank G A = G.cycleMatroid.rk A := by
  have hV' : Finite V(G.restrict A) := by rwa [Graph.vertexSet_restrict]
  have h1 : (G.restrict A).cycleMatroid.rank = graphRank G A := by
    rw [@Graph.cycleMatroid_rank_eq _ _ (G.restrict A) hV', Graph.vertexSet_restrict,
      graphRank_def]
  have h2 : (G.restrict A).cycleMatroid.rank = G.cycleMatroid.rk A := by
    rw [G.cycleMatroid_restrict hA, ← Matroid.rk_ground, Matroid.restrict_ground_eq,
      G.cycleMatroid.restrict_rk_eq Subset.rfl]
  exact h1.symm.trans h2

/-- On a multigraph `G` with finitely many vertices (`Finite V(G)`), `graphTuttePoly G` equals the
Tutte polynomial of its graphic cycle matroid `G.cycleMatroid.tuttePoly`. -/
theorem graphTuttePoly_eq_cycleMatroid_tuttePoly (G : Graph α β) [Finite V(G)] :
    graphTuttePoly G = G.cycleMatroid.tuttePoly := by
  rw [graphTuttePoly_def, Matroid.tuttePoly_def,
    finsum_subtype_eq_finsum_cond
      (f := fun A : Set β ↦
        (MvPolynomial.X 0 - 1) ^ G.cycleMatroid.corank A *
          (MvPolynomial.X 1 - 1) ^ G.cycleMatroid.nullity A)
      (· ⊆ G.cycleMatroid.E),
    G.cycleMatroid_ground]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  rw [mem_powerset_iff] at hA
  have hrkA := graphRank_eq_cycleMatroid_rk G hA
  have hrkE : graphRank G E(G) = G.cycleMatroid.rank := by
    rw [graphRank_eq_cycleMatroid_rk G Subset.rfl, ← G.cycleMatroid_ground, Matroid.rk_ground]
  rw [hrkA, hrkE, ← Matroid.corank_def]
  have hnull : A.ncard - G.cycleMatroid.rk A = G.cycleMatroid.nullity A := by
    rw [Matroid.nullity_def, G.cycleMatroid_ground, inter_eq_self_of_subset_left hA]
  rw [hnull]

/-- If `E(G) = ∅`, evaluating `graphTuttePoly G` at $x = 1$ gives `1`. -/
theorem evalXOne_graphTuttePoly_of_edgeSet_eq_empty {G : Graph α β} (hE : E(G) = ∅) :
    evalXOne (graphTuttePoly G) = 1 := by
  rw [graphTuttePoly_def, hE, powerset_empty, finsum_mem_singleton, tsub_self, ncard_empty]
  simp

/-- Connected-spanning Finset expansion of $T(G; 1, Y)$ for a finite connected multigraph `G`. -/
theorem evalXOne_graphTuttePoly_eq_finset_sum_connected (G : Graph α β) [Finite V(G)]
    (hE : E(G).Finite) (hconn : G.Connected) :
    evalXOne (graphTuttePoly G) =
      ∑ A ∈ hE.toFinset.powerset.filter
          (fun A : Finset β ↦ @Decidable.decide ((G.restrict (A : Set β)).Connected)
            (Classical.propDecidable _)),
        (Polynomial.X - 1 : Polynomial ℤ) ^ ((A : Set β).ncard - (V(G).ncard - 1)) := by
  have hresE : G.restrict E(G) = G := by ext <;> simp
  have hrkG : graphRank G E(G) = V(G).ncard - 1 := by
    rw [graphRank_def, hresE, Graph.componentCount_eq_one_iff.mpr hconn]
  rw [graphTuttePoly_eq_finset_sum hE, evalXOne_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [evalXOne_mul, evalXOne_pow, evalXOne_sub, evalXOne_X_zero, evalXOne_one,
    evalXOne_X_one, sub_self, decide_eq_true_eq]
  by_cases hcA : (G.restrict (A : Set β)).Connected
  · have hrkA : graphRank G (A : Set β) = V(G).ncard - 1 := by
      rw [graphRank_def, Graph.componentCount_eq_one_iff.mpr hcA]
    simp [hcA, hrkG, hrkA]
  · have hVres : Finite V(G.restrict (A : Set β)) := by
      rw [Graph.vertexSet_restrict]; infer_instance
    have hc_ne_zero : (G.restrict (A : Set β)).componentCount ≠ 0 := by
      rw [Ne, @Graph.componentCount_eq_zero_iff _ _ _ (by infer_instance),
        Graph.vertexSet_restrict]
      exact hconn.nonempty.ne_empty
    have hc_ne_one : (G.restrict (A : Set β)).componentCount ≠ 1 := by
      rwa [Ne, Graph.componentCount_eq_one_iff]
    have hc_ge_two : 2 ≤ (G.restrict (A : Set β)).componentCount := by omega
    have hle_V : (G.restrict (A : Set β)).componentCount ≤ V(G).ncard := by
      simpa [Graph.vertexSet_restrict] using
        @Graph.componentCount_le_ncard_vertexSet _ _ (G.restrict (A : Set β)) hVres
    have hdiff_ne : graphRank G E(G) - graphRank G (A : Set β) ≠ 0 := by
      rw [hrkG, graphRank_def]; omega
    simp [hcA, zero_pow hdiff_ne]

/-- Connected-spanning `finsum` expansion of $T(G; 1, Y)$ for a finite connected multigraph `G`. -/
theorem evalXOne_graphTuttePoly_eq_finsum_connected (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) :
    evalXOne (graphTuttePoly G) =
      ∑ᶠ A ∈ {A ∈ Set.powerset E(G) | (G.restrict A).Connected},
        (Polynomial.X - 1) ^ (A.ncard - (V(G).ncard - 1)) := by
  classical
  let hE : E(G).Finite := Set.toFinite E(G)
  have hSfin : {A ∈ Set.powerset E(G) | (G.restrict A).Connected}.Finite :=
    hE.powerset.subset fun _ hA ↦ hA.1
  rw [evalXOne_graphTuttePoly_eq_finset_sum_connected G hE hconn,
    finsum_mem_eq_finite_toFinset_sum _ hSfin]
  refine Finset.sum_bij (fun (A : Finset β) _ ↦ (A : Set β)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset, decide_eq_true_eq] at hA
    rw [Finite.mem_toFinset]
    exact ⟨by rw [mem_powerset_iff, ← hE.coe_toFinset]; exact Finset.coe_subset.mpr hA.1, hA.2⟩
  · intro A₁ _ A₂ _ hEq
    exact Finset.coe_inj.mp hEq
  · intro S hS
    rw [Finite.mem_toFinset] at hS
    obtain ⟨hSE, hSc⟩ := hS
    rw [mem_powerset_iff] at hSE
    have hS_fin : S.Finite := hE.subset hSE
    refine ⟨hS_fin.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
      hS_fin.coe_toFinset⟩
    · exact (Finite.toFinset_subset_toFinset).mpr hSE
    · rw [decide_eq_true_eq, hS_fin.coe_toFinset]; exact hSc

end GraphTutte

/-! ### Part 3: Guan–Jin–Kálmán Characterization, Counterexamples, and Leading Terms -/

section GuanAndLeading

private theorem alt_choose_base (d i : ℕ) (hi : i ≤ d) :
    ∑ s ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ (i - s) * (d.choose s : ℤ) * ((d - s).choose (i - s) : ℤ) =
        if i = 0 then 1 else 0 := by
  have hterm : ∀ s ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ (i - s) * (d.choose s : ℤ) * ((d - s).choose (i - s) : ℤ) =
        (d.choose i : ℤ) * ((-1 : ℤ) ^ (i - s) * (i.choose s : ℤ)) := by
    intro s hs
    have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hprod : d.choose s * (d - s).choose (i - s) = d.choose i * i.choose s :=
      (Nat.choose_mul (n := d) (k := i) (s := s) hsi).symm
    calc (-1 : ℤ) ^ (i - s) * (d.choose s : ℤ) * ((d - s).choose (i - s) : ℤ)
        = (-1 : ℤ) ^ (i - s) * ↑(d.choose s * (d - s).choose (i - s)) := by
            push_cast; ring
      _ = (-1 : ℤ) ^ (i - s) * ↑(d.choose i * i.choose s) := by rw [hprod]
      _ = (d.choose i : ℤ) * ((-1 : ℤ) ^ (i - s) * (i.choose s : ℤ)) := by
            push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hbinom := add_pow (1 : ℤ) (-1 : ℤ) i
    rw [add_neg_cancel, zero_pow hi0] at hbinom
    have hsum : ∑ s ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - s) * (i.choose s : ℤ) = 0 := by
      refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans hbinom.symm
      simp
    rw [hsum, mul_zero, ite_eq_right hi0]

private theorem alt_choose_sum :
    ∀ (n d i : ℕ), 2 ≤ n → i ≤ d →
      ∑ s ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - s) * ((d + n - 1).choose s : ℤ) * ((d - s).choose (i - s) : ℤ) =
          ((n + i - 2).choose (n - 2) : ℤ)
  | _, 0, i, _, hi => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp
  | _, _ + 1, 0, _, _ => by
    simp
  | n, d + 1, i + 1, hn, hi => by
    have hi' : i ≤ d := Nat.le_of_succ_le_succ hi
    rw [Finset.sum_range_succ']
    simp only [tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.succ_sub_succ_eq_sub]
    have hsplit : ∀ s ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - s) * ((d + 1 + n - 1).choose (s + 1) : ℤ) *
            ((d - s).choose (i - s) : ℤ) =
          (-1 : ℤ) ^ (i - s) * ((d + n - 1).choose (s + 1) : ℤ) *
              ((d - s).choose (i - s) : ℤ) +
            (-1 : ℤ) ^ (i - s) * ((d + n - 1).choose s : ℤ) *
              ((d - s).choose (i - s) : ℤ) := by
      intro s _
      have hdn : d + 1 + n - 1 = (d + n - 1) + 1 := by omega
      rw [hdn, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hfirst :
        (∑ x ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ (i - x) * ((d + n - 1).choose (x + 1) : ℤ) *
              ((d - x).choose (i - x) : ℤ)) +
          (-1 : ℤ) ^ (i + 1) * ((d + 1).choose (i + 1) : ℤ) =
        ∑ s ∈ Finset.range (i + 2),
          (-1 : ℤ) ^ (i + 1 - s) * ((d + n - 1).choose s : ℤ) *
            ((d + 1 - s).choose (i + 1 - s) : ℤ) := by
      rw [Finset.sum_range_succ' _ (i + 1)]
      simp only [tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.succ_sub_succ_eq_sub, add_comm]
    have hsecond :
        ∑ s ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - s) * ((d + n - 1).choose s : ℤ) * ((d - s).choose (i - s) : ℤ) =
        ((n + i - 2).choose (n - 2) : ℤ) :=
      alt_choose_sum n d i hn hi'
    have hrearr :
        (∑ x ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ (i - x) * ((d + n - 1).choose (x + 1) : ℤ) *
              ((d - x).choose (i - x) : ℤ) +
          ∑ x ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ (i - x) * ((d + n - 1).choose x : ℤ) *
              ((d - x).choose (i - x) : ℤ)) +
          (-1 : ℤ) ^ (i + 1) * ((d + 1).choose (i + 1) : ℤ) =
        ((∑ x ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ (i - x) * ((d + n - 1).choose (x + 1) : ℤ) *
              ((d - x).choose (i - x) : ℤ)) +
          (-1 : ℤ) ^ (i + 1) * ((d + 1).choose (i + 1) : ℤ)) +
        ∑ x ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - x) * ((d + n - 1).choose x : ℤ) * ((d - x).choose (i - x) : ℤ) := by
      ring
    rw [hrearr, hfirst, hsecond]
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have hbase := alt_choose_base (d + 1) (i + 1) hi
      have hdn : d + 2 - 1 = d + 1 := by omega
      rw [hdn, hbase]
      simp
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hn' : 2 ≤ n' := by omega
      have hdn' : d + (n' + 1) - 1 = d + 1 + n' - 1 := by omega
      rw [hdn', alt_choose_sum n' (d + 1) (i + 1) hn' hi]
      have hpasc : (n' + 1 + (i + 1) - 2).choose (n' + 1 - 2) =
          (n' + (i + 1) - 2).choose (n' - 2) + (n' + 1 + i - 2).choose (n' + 1 - 2) := by
        have h1 : n' + 1 + (i + 1) - 2 = (n' + i - 1) + 1 := by omega
        have h2 : n' + 1 - 2 = (n' - 2) + 1 := by omega
        have h3 : n' + (i + 1) - 2 = n' + i - 1 := by omega
        have h4 : n' + 1 + i - 2 = n' + i - 1 := by omega
        rw [h1, h2, h3, h4, Nat.choose_succ_succ]
      rw [hpasc, Nat.cast_add]
  termination_by n d => n + d

private theorem coeff_X_sub_one_pow (r j : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ r).coeff j = (-1 : ℤ) ^ (r - j) * (r.choose j : ℤ) := by
  have hexp : (Polynomial.X - 1 : Polynomial ℤ) ^ r =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) * Polynomial.X ^ k := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1,
      Polynomial.C_eq_natCast]
    ring
  rw [hexp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  by_cases hj : j ≤ r
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact ite_eq_right hbj.symm
    · intro hjmem
      exact (hjmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.cast_zero,
      mul_zero]
    intro b hb
    have hbr : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact ite_eq_right (by omega)

section FiniteConnected

variable {α β : Type*}

private noncomputable def connDelCount (G : Graph α β) (hE : E(G).Finite) (s : ℕ) : ℕ :=
  ((hE.toFinset.powersetCard s).filter
    (fun B : Finset β ↦ @Decidable.decide ((G.deleteEdges (B : Set β)).Connected)
      (Classical.propDecidable _))).card

private theorem evalXOne_eq_sum_connDelCount (G : Graph α β) [Finite V(G)] (hE : E(G).Finite)
    (hconn : G.Connected) :
    evalXOne (graphTuttePoly G) =
      ∑ s ∈ Finset.range (E(G).ncard + 1 - V(G).ncard + 1),
        Polynomial.C (connDelCount G hE s : ℤ) *
          (Polynomial.X - 1 : Polynomial ℤ) ^ (E(G).ncard + 1 - V(G).ncard - s) := by
  classical
  let E₀ : Finset β := hE.toFinset
  have hcardE : E₀.card = E(G).ncard := (ncard_eq_toFinset_card E(G) hE).symm
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  have hV_T : Finite V(T) := by rwa [hT.vertexSet_eq]
  have htree_card := @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T hV_T hT.isTree
  rw [hT.vertexSet_eq] at htree_card
  have hTE_le : E(T).ncard ≤ E(G).ncard := ncard_le_ncard hT.le.edgeSet_mono hE
  have hV_le_E : V(G).ncard ≤ E(G).ncard + 1 := by omega
  let d : ℕ := E(G).ncard + 1 - V(G).ncard
  let pRes : Finset β → Bool := fun A ↦
    @Decidable.decide ((G.restrict (A : Set β)).Connected) (Classical.propDecidable _)
  let pDel : Finset β → Bool := fun B ↦
    @Decidable.decide ((G.deleteEdges (B : Set β)).Connected) (Classical.propDecidable _)
  rw [evalXOne_graphTuttePoly_eq_finset_sum_connected G hE hconn]
  change ∑ A ∈ E₀.powerset.filter (fun A ↦ pRes A = true),
      (Polynomial.X - 1 : Polynomial ℤ) ^ ((A : Set β).ncard - (V(G).ncard - 1)) = _
  have hbij :
      ∑ A ∈ E₀.powerset.filter (fun A ↦ pRes A = true),
          (Polynomial.X - 1 : Polynomial ℤ) ^ ((A : Set β).ncard - (V(G).ncard - 1)) =
        ∑ B ∈ E₀.powerset.filter (fun B ↦ pDel B = true),
          (Polynomial.X - 1 : Polynomial ℤ) ^ (d - B.card) := by
    refine Finset.sum_bij (fun A _ ↦ E₀ \ A) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      simp only [pRes, pDel, decide_eq_true_eq] at hA ⊢
      have hAE : (A : Set β) ⊆ E(G) := by
        rw [← hE.coe_toFinset]; exact Finset.coe_subset.mpr hA.1
      have hdel : G.deleteEdges ((E₀ \ A : Finset β) : Set β) = G.restrict (A : Set β) := by
        rw [Finset.coe_sdiff, hE.coe_toFinset, ← Graph.restrict_edgeSet_sdiff_eq_deleteEdges,
          sdiff_sdiff_cancel_left hAE]
      rw [hdel]; exact hA.2
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
      have h₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
      rw [← Finset.sdiff_sdiff_eq_self h₁, hEq, Finset.sdiff_sdiff_eq_self h₂]
    · intro B hB
      obtain ⟨hBE_mem, hBc_dec⟩ := Finset.mem_filter.mp hB
      have hBE := Finset.mem_powerset.mp hBE_mem
      refine ⟨E₀ \ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self hBE⟩
      simp only [pRes, pDel, decide_eq_true_eq] at hBc_dec ⊢
      have hres : G.restrict ((E₀ \ B : Finset β) : Set β) = G.deleteEdges (B : Set β) := by
        rw [Finset.coe_sdiff, hE.coe_toFinset, Graph.restrict_edgeSet_sdiff_eq_deleteEdges]
      rw [hres]; exact hBc_dec
    · intro A hA
      obtain ⟨hAE_mem, hAc_dec⟩ := Finset.mem_filter.mp hA
      have hAE := Finset.mem_powerset.mp hAE_mem
      simp only [pRes, decide_eq_true_eq] at hAc_dec
      have hcardA : (A : Set β).ncard = A.card := ncard_coe_finset A
      have hsdiff : (E₀ \ A).card = E(G).ncard - A.card := by
        rw [Finset.card_sdiff_of_subset hAE, hcardE]
      obtain ⟨T_A, hT_A⟩ := hAc_dec.exists_isSpanningTree
      have hVT_A : Finite V(T_A) := by rwa [hT_A.vertexSet_eq, Graph.vertexSet_restrict]
      have hTA_card :=
        @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T_A hVT_A hT_A.isTree
      rw [hT_A.vertexSet_eq, Graph.vertexSet_restrict] at hTA_card
      have hTA_sub : E(T_A) ⊆ (A : Set β) :=
        hT_A.le.edgeSet_mono.trans (by rw [Graph.edgeSet_restrict]; exact inter_subset_right)
      have hA_ge : V(G).ncard - 1 ≤ A.card := by
        have := ncard_le_ncard hTA_sub A.finite_toSet
        rw [hcardA] at this; omega
      have hA_le : A.card ≤ E(G).ncard := by rw [← hcardE]; exact Finset.card_le_card hAE
      congr 1; omega
  rw [hbij]
  have hbound : ∀ B ∈ E₀.powerset.filter (fun B ↦ pDel B = true), B.card < d + 1 := by
    intro B hB
    obtain ⟨hBE, hBc⟩ := Finset.mem_filter.mp hB
    rw [Finset.mem_powerset] at hBE
    simp only [pDel, decide_eq_true_eq] at hBc
    obtain ⟨TB, hTB⟩ := hBc.exists_isSpanningTree
    have hVTB : Finite V(TB) := by rwa [hTB.vertexSet_eq, Graph.vertexSet_deleteEdges]
    have hTB_card := @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ TB hVTB hTB.isTree
    rw [hTB.vertexSet_eq, Graph.vertexSet_deleteEdges] at hTB_card
    have hTB_le : E(TB).ncard ≤ E(G.deleteEdges (B : Set β)).ncard :=
      ncard_le_ncard hTB.le.edgeSet_mono (hE.subset Graph.deleteEdges_le.edgeSet_mono)
    have hBE' : (B : Set β) ⊆ E(G) := by
      rw [← hE.coe_toFinset]; exact Finset.coe_subset.mpr hBE
    have hdel_card : E(G.deleteEdges (B : Set β)).ncard + B.card = E(G).ncard := by
      rw [Graph.edgeSet_deleteEdges, ← ncard_coe_finset B]
      exact ncard_sdiff_add_ncard_of_subset hBE' hE
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (d + 1)) (fun B hB ↦ Finset.mem_range.mpr (hbound B hB))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfib :
      ((E₀.powerset.filter (fun B ↦ pDel B = true)).filter (fun B ↦ B.card = s)) =
        (E₀.powersetCard s).filter (fun B ↦ pDel B = true) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  have hconst :
      ∑ B ∈ (E₀.powerset.filter (fun B ↦ pDel B = true)).filter (fun B ↦ B.card = s),
          (Polynomial.X - 1 : Polynomial ℤ) ^ (d - B.card) =
        ∑ _B ∈ (E₀.powersetCard s).filter (fun B ↦ pDel B = true),
          (Polynomial.X - 1 : Polynomial ℤ) ^ (d - s) := by
    rw [hfib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  simp [connDelCount, pDel, d, E₀]

private theorem connDelCount_le_choose (G : Graph α β) (hE : E(G).Finite) (s : ℕ) :
    connDelCount G hE s ≤ E(G).ncard.choose s := by
  have hle : connDelCount G hE s ≤ (hE.toFinset.powersetCard s).card :=
    Finset.card_filter_le _ _
  rwa [Finset.card_powersetCard, ← ncard_eq_toFinset_card E(G) hE] at hle

private theorem isEdgeConnected_iff_forall_connDelCount_eq (G : Graph α β) (hE : E(G).Finite)
    (hconn : G.Connected) (k : ℕ) :
    G.IsEdgeConnected (k + 1) ↔ ∀ s ≤ k, connDelCount G hE s = E(G).ncard.choose s := by
  classical
  rw [Graph.isEdgeConnected_iff_forall_connected hconn.nonempty]
  have hcardE : hE.toFinset.card = E(G).ncard := (ncard_eq_toFinset_card E(G) hE).symm
  let pDel : Finset β → Bool := fun B ↦
    @Decidable.decide ((G.deleteEdges (B : Set β)).Connected) (Classical.propDecidable _)
  constructor
  · intro hk s hs
    have hfilt : (hE.toFinset.powersetCard s).filter (fun B ↦ pDel B = true) =
        hE.toFinset.powersetCard s := by
      refine Finset.filter_true_of_mem fun B hB ↦ ?_
      simp only [pDel, decide_eq_true_eq]
      have hBs : B.card = s := (Finset.mem_powersetCard.mp hB).2
      refine hk ?_
      rw [← B.finite_toSet.cast_ncard_eq, ncard_coe_finset, hBs]
      exact_mod_cast Nat.lt_succ_of_le hs
    change ((hE.toFinset.powersetCard s).filter (fun B ↦ pDel B = true)).card = _
    rw [hfilt, Finset.card_powersetCard, hcardE]
  · intro hall F hF
    have hFE_lt : (F ∩ E(G)).encard < (k + 1 : ℕ) :=
      (encard_le_encard inter_subset_left).trans_lt hF
    have hFE_fin : (F ∩ E(G)).Finite := hE.subset inter_subset_right
    rw [← hFE_fin.cast_ncard_eq, Nat.cast_lt] at hFE_lt
    let B : Finset β := hFE_fin.toFinset
    have hBsub : B ⊆ hE.toFinset :=
      (Finite.toFinset_subset_toFinset).mpr inter_subset_right
    have hBcard_le : B.card ≤ k := by
      have : B.card = (F ∩ E(G)).ncard := (ncard_eq_toFinset_card _ hFE_fin).symm
      omega
    have hmem_pow : B ∈ hE.toFinset.powersetCard B.card :=
      Finset.mem_powersetCard.mpr ⟨hBsub, rfl⟩
    have hfull : ((hE.toFinset.powersetCard B.card).filter (fun D ↦ pDel D = true)).card =
        (hE.toFinset.powersetCard B.card).card := by
      rw [Finset.card_powersetCard, hcardE]
      exact hall B.card hBcard_le
    have heq_set := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hfull.ge
    have hBin : B ∈ (hE.toFinset.powersetCard B.card).filter (fun D ↦ pDel D = true) := by
      rw [heq_set]; exact hmem_pow
    have hBc : (G.deleteEdges (B : Set β)).Connected := by
      have h := (Finset.mem_filter.mp hBin).2
      simpa [pDel] using h
    have hdel_eq : G.deleteEdges (B : Set β) = G.deleteEdges F := by
      rw [hFE_fin.coe_toFinset]
      refine Graph.ext (by simp) fun e x y ↦ ?_
      simp only [Graph.deleteEdges_isLink, mem_inter_iff, not_and]
      exact ⟨fun ⟨hxy, hnot⟩ ↦ ⟨hxy, fun heF ↦ hnot heF hxy.edge_mem⟩,
        fun ⟨hxy, heF⟩ ↦ ⟨hxy, fun h _ ↦ heF h⟩⟩
    rwa [← hdel_eq]

private theorem coeff_evalXOne_graphTuttePoly_sub (G : Graph α β) [Finite V(G)] (hE : E(G).Finite)
    (hconn : G.Connected) {i : ℕ} (hi : i ≤ E(G).ncard + 1 - V(G).ncard) :
    (evalXOne (graphTuttePoly G)).coeff (E(G).ncard + 1 - V(G).ncard - i) =
      ∑ s ∈ Finset.range (i + 1),
        (connDelCount G hE s : ℤ) * (-1 : ℤ) ^ (i - s) *
          ((E(G).ncard + 1 - V(G).ncard - s).choose (i - s) : ℤ) := by
  let d : ℕ := E(G).ncard + 1 - V(G).ncard
  change (evalXOne (graphTuttePoly G)).coeff (d - i) =
    ∑ s ∈ Finset.range (i + 1),
      (connDelCount G hE s : ℤ) * (-1 : ℤ) ^ (i - s) * ((d - s).choose (i - s) : ℤ)
  rw [evalXOne_eq_sum_connDelCount G hE hconn, Polynomial.finsetSum_coeff]
  have hsplit : Finset.range (d + 1) =
      Finset.range (i + 1) ∪ Finset.Ico (i + 1) (d + 1) :=
    (Finset.range_eq_Ico (d + 1)).trans <|
      (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (i + 1)) (Nat.succ_le_succ hi)).symm.trans <|
        by rw [Finset.range_eq_Ico]
  rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.mpr fun a ha b hb hab ↦ by
    rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega)]
  have htail : ∑ s ∈ Finset.Ico (i + 1) (d + 1),
      (Polynomial.C (connDelCount G hE s : ℤ) *
        (Polynomial.X - 1 : Polynomial ℤ) ^ (d - s)).coeff (d - i) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow,
      Nat.choose_eq_zero_of_lt (by omega : d - s < d - i), Nat.cast_zero, mul_zero, mul_zero]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow]
  have hsub1 : (d - s) - (d - i) = i - s := by omega
  have hchoose : (d - s).choose (d - i) = (d - s).choose (i - s) := by
    have hle : d - i ≤ d - s := by omega
    rw [← Nat.choose_symm hle, hsub1]
  rw [hsub1, hchoose, mul_assoc]

/-- Subtracted-index form of the Guan–Jin–Kálmán coefficient characterization: for a finite
connected multigraph `G` with `2 ≤ V(G).ncard` and `k ≤ E(G).ncard + 1 - V(G).ncard`, `G` is
`(k + 1)`-edge-connected if and only if for every `i ≤ k`, the coefficient of $Y^{d - i}$ in
$T(G; 1, Y)$ (where $d = |E(G)| - |V(G)| + 1$) equals $\binom{|V(G)| + i - 2}{|V(G)| - 2}$. -/
theorem guan_coefficients_sub_iff (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hV : 2 ≤ V(G).ncard) {k : ℕ}
    (hk : k ≤ E(G).ncard + 1 - V(G).ncard) :
    G.IsEdgeConnected (k + 1) ↔
      ∀ i ≤ k, (evalXOne (graphTuttePoly G)).coeff (E(G).ncard + 1 - V(G).ncard - i) =
        ((V(G).ncard + i - 2).choose (V(G).ncard - 2) : ℤ) := by
  classical
  let hE : E(G).Finite := Set.toFinite E(G)
  let n : ℕ := V(G).ncard
  let m : ℕ := E(G).ncard
  let d : ℕ := m + 1 - n
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  have hVT : Finite V(T) := by rwa [hT.vertexSet_eq]
  have hT_card := @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T hVT hT.isTree
  rw [hT.vertexSet_eq] at hT_card
  have hTE_le : E(T).ncard ≤ m := ncard_le_ncard hT.le.edgeSet_mono hE
  have hdn_eq : d + n - 1 = m := by omega
  rw [isEdgeConnected_iff_forall_connDelCount_eq G hE hconn k]
  constructor
  · intro hall i hik
    have hid : i ≤ d := hik.trans hk
    rw [coeff_evalXOne_graphTuttePoly_sub G hE hconn hid]
    have hcongr :
        ∑ s ∈ Finset.range (i + 1),
            (connDelCount G hE s : ℤ) * (-1 : ℤ) ^ (i - s) * ((d - s).choose (i - s) : ℤ) =
          ∑ s ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ (i - s) * ((d + n - 1).choose s : ℤ) * ((d - s).choose (i - s) : ℤ) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [hall s (hsi.trans hik), hdn_eq]
      ring
    rw [hcongr, alt_choose_sum n d i hV hid]
  · intro hcoeff
    by_contra hnot
    push Not at hnot
    let P : ℕ → Prop := fun s ↦ s ≤ k ∧ connDelCount G hE s ≠ m.choose s
    have hexP : ∃ s, P s := hnot
    let s₀ : ℕ := Nat.find hexP
    have hs₀ : P s₀ := Nat.find_spec hexP
    have hs₀_le_k : s₀ ≤ k := hs₀.1
    have hs₀_le_d : s₀ ≤ d := hs₀_le_k.trans hk
    have hs₀_lt : connDelCount G hE s₀ < m.choose s₀ :=
      lt_of_le_of_ne (connDelCount_le_choose G hE s₀) hs₀.2
    have hprev : ∀ s < s₀, connDelCount G hE s = m.choose s := by
      intro s hs
      by_contra hne
      exact Nat.find_min hexP hs ⟨hs.le.trans hs₀_le_k, hne⟩
    have hval := hcoeff s₀ hs₀_le_k
    rw [coeff_evalXOne_graphTuttePoly_sub G hE hconn hs₀_le_d] at hval
    have hdiff :
        (∑ s ∈ Finset.range (s₀ + 1),
            (-1 : ℤ) ^ (s₀ - s) * ((d + n - 1).choose s : ℤ) * ((d - s).choose (s₀ - s) : ℤ)) -
          (∑ s ∈ Finset.range (s₀ + 1),
            (connDelCount G hE s : ℤ) * (-1 : ℤ) ^ (s₀ - s) * ((d - s).choose (s₀ - s) : ℤ)) =
        (m.choose s₀ : ℤ) - (connDelCount G hE s₀ : ℤ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre_eq :
          ∑ x ∈ Finset.range s₀,
              (-1 : ℤ) ^ (s₀ - x) * ((d + n - 1).choose x : ℤ) * ((d - x).choose (s₀ - x) : ℤ) =
            ∑ x ∈ Finset.range s₀,
              (connDelCount G hE x : ℤ) * (-1 : ℤ) ^ (s₀ - x) * ((d - x).choose (s₀ - x) : ℤ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hprev x (Finset.mem_range.mp hx), hdn_eq]
        ring
      rw [hpre_eq, hdn_eq]
      simp only [tsub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
      ring
    rw [alt_choose_sum n d s₀ hV hs₀_le_d, hval, sub_self] at hdiff
    omega

/-- **Guan–Jin–Kálmán Edge-Connectivity Coefficient Characterization**: a finite connected
multigraph `G` with `2 ≤ V(G).ncard` is `(k + 1)`-edge-connected if and only if for every integer
`j` in `[|E(G)| - |V(G)| + 1 - k, |E(G)| - |V(G)| + 1]`, the $Y^j$-coefficient of $T(G; 1, Y)$
(equal to `0` for `j < 0`) equals $\binom{|E(G)| - j - 1}{|V(G)| - 2}$. -/
theorem guan_coefficients_iff (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hV : 2 ≤ V(G).ncard) (k : ℕ) :
    (∀ j : ℤ, (E(G).ncard : ℤ) - V(G).ncard + 1 - k ≤ j →
      j ≤ (E(G).ncard : ℤ) - V(G).ncard + 1 →
        (if 0 ≤ j then (evalXOne (graphTuttePoly G)).coeff j.toNat else 0) =
          Ring.choose ((E(G).ncard : ℤ) - j - 1) (V(G).ncard - 2)) ↔
      G.IsEdgeConnected (k + 1) := by
  let hE : E(G).Finite := Set.toFinite E(G)
  let n : ℕ := V(G).ncard
  let m : ℕ := E(G).ncard
  let d : ℕ := m + 1 - n
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  have hVT : Finite V(T) := by rwa [hT.vertexSet_eq]
  have hT_card := @Graph.IsTree.ncard_vertexSet_eq_ncard_edgeSet_add_one _ _ T hVT hT.isTree
  rw [hT.vertexSet_eq] at hT_card
  have hTE_le : E(T).ncard ≤ m := ncard_le_ncard hT.le.edgeSet_mono hE
  have hn_le_m1 : n ≤ m + 1 := by omega
  have hd_cast : (d : ℤ) = (m : ℤ) - n + 1 := by omega
  by_cases hk : k ≤ d
  · rw [guan_coefficients_sub_iff G hconn hV hk]
    constructor
    · intro hj i hik
      have hid : i ≤ d := hik.trans hk
      let j : ℤ := (d - i : ℕ)
      have hj_lo : (m : ℤ) - n + 1 - k ≤ j := by omega
      have hj_hi : j ≤ (m : ℤ) - n + 1 := by omega
      have hj_nonneg : 0 ≤ j := Nat.cast_nonneg _
      have hspec := hj j hj_lo hj_hi
      rw [ite_eq_left hj_nonneg] at hspec
      have hj_toNat : j.toNat = d - i := Int.toNat_natCast (d - i)
      have harg : (m : ℤ) - j - 1 = ((n + i - 2 : ℕ) : ℤ) := by omega
      rw [hj_toNat, harg, Ring.choose_natCast] at hspec
      exact hspec
    · intro hi j hj_lo hj_hi
      have hj_nonneg : 0 ≤ j := by omega
      let i : ℕ := (d - j.toNat)
      have hj_le_d : j.toNat ≤ d := by omega
      have hik : i ≤ k := by omega
      have hj_eq : j.toNat = d - i := by omega
      have harg : (m : ℤ) - j - 1 = ((n + i - 2 : ℕ) : ℤ) := by omega
      rw [ite_eq_left hj_nonneg, hj_eq, harg, Ring.choose_natCast]
      exact hi i hik
  · have hkd : d + 1 ≤ k := by omega
    have hnot_ec : ¬ G.IsEdgeConnected (k + 1) := by
      rw [Graph.isEdgeConnected_iff_forall_connected hconn.nonempty]
      intro hall
      have hTE_pos : 1 ≤ E(T).ncard := by omega
      obtain ⟨e₀, he₀⟩ := nonempty_of_ncard_ne_zero (by omega : E(T).ncard ≠ 0)
      let F : Set β := (E(G) \ E(T)) ∪ {e₀}
      have hFfin : F.Finite := (hE.sdiff).union (finite_singleton e₀)
      have hdisj : Disjoint (E(G) \ E(T)) {e₀} :=
        disjoint_singleton_right.mpr fun h ↦ h.2 he₀
      have hFcard : F.ncard = d + 1 := by
        rw [ncard_union_eq hdisj hE.sdiff (finite_singleton e₀), ncard_singleton]
        have hsdiff := ncard_sdiff_add_ncard_of_subset hT.le.edgeSet_mono hE
        omega
      have hFlt : F.encard < (k + 1 : ℕ) := by
        rw [← hFfin.cast_ncard_eq, hFcard]
        exact_mod_cast (by omega : d + 1 < k + 1)
      have hdel_le : G.deleteEdges F ≤ T.deleteEdges {e₀} := by
        refine ⟨by rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_deleteEdges, hT.vertexSet_eq],
          fun e x y hxy ↦ ?_⟩
        rw [Graph.deleteEdges_isLink] at hxy ⊢
        obtain ⟨hxyG, heF⟩ := hxy
        have heT : e ∈ E(T) := by
          by_contra hnT
          exact heF (Or.inl ⟨hxyG.edge_mem, hnT⟩)
        have he_ne : e ∉ ({e₀} : Set β) := fun h ↦ heF (Or.inr h)
        obtain ⟨u, v, huvT⟩ := T.exists_isLink_of_mem_edgeSet heT
        have huvG : G.IsLink e u v := hT.le.isLink_mono huvT
        rcases hxyG.left_eq_or_eq huvG with hx | hx
        · subst hx
          have hy := hxyG.right_unique huvG
          subst hy
          exact ⟨huvT, he_ne⟩
        · subst hx
          have hy := hxyG.right_unique huvG.symm
          subst hy
          exact ⟨huvT.symm, he_ne⟩
      have hFc : (G.deleteEdges F).Connected := hall hFlt
      have hTc : (T.deleteEdges {e₀}).Connected := by
        rw [Graph.connected_iff_forall_reachable]
        refine ⟨by rw [Graph.vertexSet_deleteEdges]; exact hT.isTree.nonempty,
          fun x y hx hy ↦ ?_⟩
        rw [Graph.vertexSet_deleteEdges, hT.vertexSet_eq] at hx hy
        exact (hFc.reachable (by simpa using hx) (by simpa using hy)).mono hdel_le
      exact hT.isTree.not_connected_deleteEdges he₀ hTc
    have hnot_lhs :
        ¬ ∀ j : ℤ, (m : ℤ) - n + 1 - k ≤ j → j ≤ (m : ℤ) - n + 1 →
            (if 0 ≤ j then (evalXOne (graphTuttePoly G)).coeff j.toNat else 0) =
              Ring.choose ((m : ℤ) - j - 1) (n - 2) := by
      intro hj
      have hneg1 := hj (-1) (by omega) (by omega)
      have hlt0 : ¬ (0 : ℤ) ≤ -1 := by omega
      have harg : (m : ℤ) - (-1) - 1 = (m : ℤ) := by ring
      rw [ite_eq_right hlt0, harg, Ring.choose_natCast] at hneg1
      have hm_ge : n - 2 ≤ m := by omega
      have hpos : 0 < m.choose (n - 2) := Nat.choose_pos hm_ge
      omega
    exact ⟨fun h ↦ (hnot_lhs h).elim, fun h ↦ (hnot_ec h).elim⟩

/-- Disconnected counterexample when connectedness is omitted from the Guan–Jin–Kálmán coefficient
criterion: on the 3-vertex multigraph $G$ with two parallel edges between $0$ and $1$ and an
isolated vertex $2$ ($|V(G)| = 3 \ge 2$, $|E(G)| = 2$, $k = 0$), we have $T(G; 1, Y) = 1 + Y$ and
at $j = 0$ its coefficient $1$ equals $\binom{2 - 0 - 1}{3 - 2} = 1$, yet $G$ is not
$1$-edge-connected. -/
theorem disconnected_counterexample_guan_coefficients :
    ∃ G : Graph (Fin 3) (Fin 2),
      V(G).ncard = 3 ∧ 2 ≤ V(G).ncard ∧ E(G).ncard = 2 ∧
        evalXOne (graphTuttePoly G) = 1 + Polynomial.X ∧
        (∀ j : ℤ, (E(G).ncard : ℤ) - V(G).ncard + 1 - (0 : ℕ) ≤ j →
          j ≤ (E(G).ncard : ℤ) - V(G).ncard + 1 →
            (if 0 ≤ j then (evalXOne (graphTuttePoly G)).coeff j.toNat else 0) =
              Ring.choose ((E(G).ncard : ℤ) - j - 1) (V(G).ncard - 2)) ∧
        ¬ G.IsEdgeConnected (0 + 1) := by
  let H₁ : Graph (Fin 3) (Fin 2) := Graph.banana (0 : Fin 3) 1 Set.univ
  let H₂ : Graph (Fin 3) (Fin 2) := Graph.noEdge {(2 : Fin 3)} (Fin 2)
  have hcomp : H₁.Compatible H₂ := by
    intro e _ he₂
    simp [H₂] at he₂
  let G : Graph (Fin 3) (Fin 2) := hcomp.union
  have hVG : V(G) = Set.univ := by
    ext x; fin_cases x <;> simp [G, H₁, H₂]
  have hEG : E(G) = Set.univ := by
    ext e; simp [G, H₁, H₂]
  have hVcard : V(G).ncard = 3 := by
    rw [hVG, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hEcard : E(G).ncard = 2 := by
    rw [hEG, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hnreach02 : ¬ G.Reachable 0 2 := by
    intro hr
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    have hstep : ∀ {a b : Fin 3}, G.Walk a b → b = 2 → a = 2 := by
      intro a b w hb
      induction w with
      | nil => exact hb
      | @cons u v z e he w' ih =>
        have hv2 : v = 2 := ih hb
        subst hv2
        simp [G, H₁, H₂] at he
    have h02 : (0 : Fin 3) = 2 := hstep p rfl
    omega
  have hnot_ec : ¬ G.IsEdgeConnected 1 := by
    rw [Graph.isEdgeConnected_one]
    intro hall
    exact hnreach02 (hall (by simp [hVG]) (by simp [hVG]))
  have hcc_empty : (G.restrict (∅ : Set (Fin 2))).componentCount = 3 := by
    have heq : G.restrict (∅ : Set (Fin 2)) = Graph.noEdge Set.univ (Fin 2) := by
      ext <;> simp [hVG]
    rw [heq, Graph.componentCount_noEdge, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcc_nonempty : ∀ {A : Set (Fin 2)}, A.Nonempty → (G.restrict A).componentCount = 2 := by
    intro A ⟨e₀, he₀⟩
    have hlink01 : (G.restrict A).IsLink e₀ 0 1 := by
      simp [G, H₁, H₂, he₀]
    let mk := (G.restrict A).toSimpleGraph.connectedComponentMk
    let f : Fin 2 → (G.restrict A).toSimpleGraph.ConnectedComponent :=
      ![mk ⟨0, by simp [hVG]⟩, mk ⟨2, by simp [hVG]⟩]
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun C ↦ C.ind fun ⟨v, hv⟩ ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          have hr : (G.restrict A).Reachable 0 2 :=
            Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp hij
          exact hnreach02 (hr.mono Graph.restrict_le)
        · exfalso
          have hr : (G.restrict A).Reachable 2 0 :=
            Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp hij
          exact hnreach02 (hr.symm.mono Graph.restrict_le)
        · rfl
      · fin_cases v
        · exact ⟨0, rfl⟩
        · refine ⟨0, Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr hlink01.reachable⟩
        · exact ⟨1, rfl⟩
    rw [Graph.componentCount_eq_natCard_toSimpleGraph, ← Nat.card_congr (Equiv.ofBijective f hbij),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrk_empty : graphRank G ∅ = 0 := by
    rw [graphRank_def, hVcard, hcc_empty]
  have hrk_nonempty : ∀ {A : Set (Fin 2)}, A.Nonempty → graphRank G A = 1 := by
    intro A hA; rw [graphRank_def, hVcard, hcc_nonempty hA]
  have hrk_univ : graphRank G E(G) = 1 :=
    hrk_nonempty ⟨0, by simp [hEG]⟩
  have hpoly : evalXOne (graphTuttePoly G) = 1 + Polynomial.X := by
    have hEfin : E(G).Finite := Set.toFinite E(G)
    have htoFin : hEfin.toFinset = (Finset.univ : Finset (Fin 2)) := by
      ext e; simp [hEG]
    have huniv_pow : (Finset.univ : Finset (Fin 2)).powerset =
        {∅, {0}, {1}, {0, 1}} := by decide
    rw [graphTuttePoly_eq_finset_sum hEfin, htoFin, huniv_pow, evalXOne_sum]
    simp only [Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)),
        {1}, {0, 1}} : Finset (Finset (Fin 2)))),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)),
        {0, 1}} : Finset (Finset (Fin 2)))),
      Finset.sum_insert (by decide : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} :
        Finset (Finset (Fin 2)))),
      Finset.sum_singleton]
    have hc0 : (({0} : Finset (Fin 2)) : Set (Fin 2)).ncard = 1 := ncard_coe_finset {0}
    have hc1 : (({1} : Finset (Fin 2)) : Set (Fin 2)).ncard = 1 := ncard_coe_finset {1}
    have hc01 : (({0, 1} : Finset (Fin 2)) : Set (Fin 2)).ncard = 2 := by
      rw [ncard_coe_finset]; decide
    rw [Finset.coe_empty, hrk_empty, hrk_univ, ncard_empty,
      hrk_nonempty (A := (({0} : Finset (Fin 2)) : Set (Fin 2))) ⟨0, by simp⟩, hc0,
      hrk_nonempty (A := (({1} : Finset (Fin 2)) : Set (Fin 2))) ⟨1, by simp⟩, hc1,
      hrk_nonempty (A := (({0, 1} : Finset (Fin 2)) : Set (Fin 2))) ⟨0, by simp⟩, hc01]
    simp only [evalXOne_mul, evalXOne_pow, evalXOne_sub, evalXOne_X_zero, evalXOne_one,
      evalXOne_X_one]
    ring
  refine ⟨G, hVcard, by omega, hEcard, hpoly, ?_, hnot_ec⟩
  intro j hj_lo hj_hi
  rw [hVcard, hEcard] at hj_lo hj_hi ⊢
  obtain rfl : j = 0 := by omega
  rw [hpoly]
  simp only [le_refl, ite_true, Int.toNat_zero, Polynomial.coeff_add,
    AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_zero, add_zero]
  norm_num [Ring.choose_one_right]

/-- Single-vertex counterexample showing $|V(G)| \ge 2$ is indispensable in the Guan–Jin–Kálmán
coefficient criterion: on the simple connected graph $K_1 = \mathrm{noEdge}(\{0\}, \emptyset)$
($|V(G)| = 1$, $|E(G)| = 0$), $G$ is connected, simple, and $k$-edge-connected for all $k$, with
$T(K_1; 1, Y) = 1$, so `[Y^0] T(K_1; 1, Y) = 1 ≠ 0` while the lower index $|V(G)| - 2 = -1$ is
negative (where standard binomial coefficients with negative lower index vanish) and for $k = 1$,
$j = -1 \in [-1, 0]$ the power-series coefficient vanishes. -/
theorem single_vertex_counterexample_guan_coefficients :
    ∃ G : Graph (Fin 1) Empty,
      G.Connected ∧ G.Simple ∧ V(G).ncard = 1 ∧ E(G).ncard = 0 ∧
        G.IsEdgeConnected 1 ∧ G.IsEdgeConnected 2 ∧
        evalXOne (graphTuttePoly G) = 1 ∧
        (evalXOne (graphTuttePoly G)).coeff 0 = 1 ∧
        ((V(G).ncard : ℤ) - 2 < 0) ∧
        (∃ j : ℤ, (E(G).ncard : ℤ) - V(G).ncard + 1 - (1 : ℕ) ≤ j ∧
          j ≤ (E(G).ncard : ℤ) - V(G).ncard + 1 ∧
          (if 0 ≤ j then (evalXOne (graphTuttePoly G)).coeff j.toNat else 0) = 0) := by
  let G : Graph (Fin 1) Empty := Graph.noEdge {(0 : Fin 1)} Empty
  have hconn : G.Connected :=
    Graph.connected_of_vertexSet_eq_singleton (Graph.vertexSet_noEdge {(0 : Fin 1)} Empty)
  have hsimp : G.Simple := (Graph.isForest_noEdge {(0 : Fin 1)}).simple
  have hVcard : V(G).ncard = 1 := by simp [G]
  have hEcard : E(G).ncard = 0 := by simp [G]
  have hsub : V(G).Subsingleton := by rw [Graph.vertexSet_noEdge]; exact subsingleton_singleton
  have hec1 : G.IsEdgeConnected 1 := Graph.IsEdgeConnected.of_subsingleton hsub
  have hec2 : G.IsEdgeConnected 2 := Graph.IsEdgeConnected.of_subsingleton hsub
  have hpoly : evalXOne (graphTuttePoly G) = 1 :=
    evalXOne_graphTuttePoly_of_edgeSet_eq_empty (by simp [G])
  refine ⟨G, hconn, hsimp, hVcard, hEcard, hec1, hec2, hpoly, by simp [hpoly], by omega,
    -1, by omega, by omega, by simp⟩

private theorem edgeSet_eq_empty_of_ncard_vertexSet_eq_one (G : Graph α β) [G.Loopless]
    (hV : V(G).ncard = 1) : E(G) = ∅ := by
  obtain ⟨v₀, hv₀⟩ := ncard_eq_one.mp hV
  ext e
  simp only [mem_empty_iff_false, iff_false]
  intro he
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have hx : x = v₀ := mem_singleton_iff.mp (hv₀ ▸ hxy.left_mem)
  have hy : y = v₀ := mem_singleton_iff.mp (hv₀ ▸ hxy.right_mem)
  rw [hx, hy] at hxy
  exact G.not_isLoopAt e v₀ (Graph.isLink_self_iff.mp hxy)

private theorem coeff_evalXOne_graphTuttePoly_eq_zero_of_lt (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (hconn : G.Connected) {j : ℕ}
    (hj : E(G).ncard + 1 - V(G).ncard < j) :
    (evalXOne (graphTuttePoly G)).coeff j = 0 := by
  let hE : E(G).Finite := Set.toFinite E(G)
  let d : ℕ := E(G).ncard + 1 - V(G).ncard
  rw [evalXOne_eq_sum_connDelCount G hE hconn, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow,
    Nat.choose_eq_zero_of_lt (by omega : d - s < j), Nat.cast_zero, mul_zero, mul_zero]

/-- For a finite connected loopless multigraph `G`, the leading coefficient of $T(G; 1, Y)$ at
degree $d = |E(G)| + 1 - |V(G)|$ equals `1`. -/
theorem coeff_top_evalXOne_graphTuttePoly (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hconn : G.Connected) :
    (evalXOne (graphTuttePoly G)).coeff (E(G).ncard + 1 - V(G).ncard) = 1 := by
  have hVpos : 1 ≤ V(G).ncard :=
    Nat.one_le_iff_ne_zero.mpr ((ncard_eq_zero (Set.toFinite V(G))).not.mpr
      hconn.nonempty.ne_empty)
  rcases eq_or_lt_of_le hVpos with hv1 | hv2
  · have hEempty := edgeSet_eq_empty_of_ncard_vertexSet_eq_one G hv1.symm
    have hd0 : E(G).ncard + 1 - V(G).ncard = 0 := by rw [hEempty, ncard_empty, ← hv1]
    rw [hd0, evalXOne_graphTuttePoly_of_edgeSet_eq_empty hEempty, AddMonoidAlgebra.coeff_one_zero]
  · have hec1 : G.IsEdgeConnected (0 + 1) :=
      Graph.isEdgeConnected_one.mpr fun _ hx _ hy ↦ hconn.reachable hx hy
    have h0 := (guan_coefficients_sub_iff G hconn hv2 (Nat.zero_le _)).mp hec1 0 le_rfl
    simpa using h0

/-- For a finite connected loopless multigraph `G`, the polynomial degree of $T(G; 1, Y)$ equals
$d = |E(G)| + 1 - |V(G)|$. -/
theorem degree_evalXOne_graphTuttePoly (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hconn : G.Connected) :
    (evalXOne (graphTuttePoly G)).degree = ((E(G).ncard + 1 - V(G).ncard : ℕ) : WithBot ℕ) := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.degree_le_iff_coeff_zero]
    intro j hj
    exact coeff_evalXOne_graphTuttePoly_eq_zero_of_lt G hconn (WithBot.coe_lt_coe.mp hj)
  · exact Polynomial.le_degree_of_ne_zero (by
      rw [coeff_top_evalXOne_graphTuttePoly G hconn]; exact one_ne_zero)

/-- For a finite connected loopless multigraph `G`, the natural degree of $T(G; 1, Y)$ equals
$d = |E(G)| + 1 - |V(G)|$. -/
theorem natDegree_evalXOne_graphTuttePoly (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hconn : G.Connected) :
    (evalXOne (graphTuttePoly G)).natDegree = E(G).ncard + 1 - V(G).ncard := by
  exact Polynomial.natDegree_eq_of_degree_eq_some (degree_evalXOne_graphTuttePoly G hconn)

/-- For a finite connected loopless bridgeless multigraph `G` with positive cycle rank
`1 ≤ E(G).ncard + 1 - V(G).ncard`, the coefficient of $Y^{d - 1}$ in $T(G; 1, Y)$ equals
`|V(G)| - 1`. -/
theorem coeff_sub_one_evalXOne_graphTuttePoly_of_bridgeless (G : Graph α β) [Finite V(G)]
    [Finite E(G)] [G.Loopless] (hconn : G.Connected)
    (hnb : ∀ e ∈ E(G), ¬ G.IsBridge e) (hd : 1 ≤ E(G).ncard + 1 - V(G).ncard) :
    (evalXOne (graphTuttePoly G)).coeff (E(G).ncard + 1 - V(G).ncard - 1) =
      (V(G).ncard - 1 : ℤ) := by
  have hVpos : 1 ≤ V(G).ncard :=
    Nat.one_le_iff_ne_zero.mpr ((ncard_eq_zero (Set.toFinite V(G))).not.mpr
      hconn.nonempty.ne_empty)
  have hv2 : 2 ≤ V(G).ncard := by
    rcases eq_or_lt_of_le hVpos with hv1 | hv2
    · have hEempty := edgeSet_eq_empty_of_ncard_vertexSet_eq_one G hv1.symm
      rw [hEempty, ncard_empty, ← hv1] at hd
      omega
    · exact hv2
  have hnb_all : ∀ e, ¬ G.IsBridge e := fun e hb ↦ hnb e hb.mem_edgeSet hb
  have hec2 : G.IsEdgeConnected (1 + 1) :=
    (Graph.isEdgeConnected_two_iff_connected_and_forall_not_isBridge hconn.nonempty).mpr
      ⟨hconn, hnb_all⟩
  have h1 := (guan_coefficients_sub_iff G hconn hv2 hd).mp hec2 1 le_rfl
  rw [h1]
  have hsub : V(G).ncard + 1 - 2 = (V(G).ncard - 2) + 1 := by omega
  have hchoose : (V(G).ncard + 1 - 2).choose (V(G).ncard - 2) = V(G).ncard - 1 := by
    rw [hsub, Nat.choose_succ_self_right]; omega
  rw [hchoose, Nat.cast_sub hVpos, Nat.cast_one]

end FiniteConnected

end GuanAndLeading

end Papers.arxiv_2608_20843
