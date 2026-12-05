module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iana Vranesko, "A counterexample to the
   Gowers $U^k$ uncertainty conjecture for $k\ge 6$", arXiv:2609.06531v1,
   https://arxiv.org/abs/2609.06531v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_06531.Z3Counterexample

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Prime-Order Counterexamples and the Coset Mechanism for Gowers Uncertainty

This module formalizes the prime-order counterexample family and the general asymptotic coset
mechanism for the higher-order Gowers $U^k$ uncertainty conjecture on finite abelian groups
$(\mathbb{Z}/N\mathbb{Z})^d$ (`Fin d → ZMod N`), proved under standard Lean axioms.

For every prime $p \ge 3$, the two-point difference signal
$f = \delta_0 - \delta_1 : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$
(`Papers.arxiv_2609_06531.twoPointDiff p`) has physical support $E = \{0, 1\}$ of size $2$ and
Fourier support $\Sigma = (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$. Iterated application of the
Cauchy–Davenport inequality bounds the subset-sum cardinality of a $k$-tuple $h$ with $j$ nonzero
coordinates below by $\min(p, j + 1)$, yielding a polynomial upper bound
$T_k(\Sigma) \le p^p k^{p - 2}$ for all $k \ge 1$. Combined with Lagrange's theorem ($c(\Sigma)
= 1$)
and the general coset mechanism on $(\mathbb{Z}/N\mathbb{Z})^d$, the normalized uncertainty product
$|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)}$ converges to $2 / p < 1$ as $k \to \infty$, refuting
the higher-order Gowers uncertainty conjecture for all sufficiently large orders $k$ and forcing
every admissible exponent $e_k$ to satisfy the logarithmic bound
$e_k \le (1 + o_p(1)) \frac{2^k \log_p 2}{k + 1}$.

## Main declarations

* `Papers.arxiv_2609_06531.min_card_nonzero_succ_le_tupleSubsetSum`,
  `Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_sum`,
  `Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_poly`,
  `Papers.arxiv_2609_06531.pred_le_cubeCount_prime_erase_zero`,
  `Papers.arxiv_2609_06531.two_le_cubeCount_prime_erase_zero`: iterated Cauchy–Davenport subset-sum
  bound, binomial fiber upper bound, polynomial cube-count bound, and nontriviality lower bounds on
  $(\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$.
* `Papers.arxiv_2609_06531.mechanism_cubeCount_ge_maxCosetCard_pow`,
  `Papers.arxiv_2609_06531.mechanism_liminf_ge`,
  `Papers.arxiv_2609_06531.mechanism_tendsto_of_poly_bound`: coset lower bound, asymptotic
  $\liminf$ inequality, and polynomial-growth convergence mechanism on `Fin d → ZMod N`.
* `Papers.arxiv_2609_06531.supportFinset_dft_twoPointDiff`,
  `Papers.arxiv_2609_06531.maxCosetCard_prime_erase_zero`,
  `Papers.arxiv_2609_06531.maxCosetCard_finOne_prime_erase_zero`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_prime_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiff_prime_uncertainty`,
  `Papers.arxiv_2609_06531.eventually_twoPointDiffProd_prime_uncertainty_lt_one`,
  `Papers.arxiv_2609_06531.eventually_twoPointDiff_prime_uncertainty_lt_one`,
  `Papers.arxiv_2609_06531.exists_prime_counterexample_threshold`: 1D Fourier support of
  `Papers.arxiv_2609_06531.twoPointDiff`, trivial maximal coset size on
  $(\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$, convergence of the Gowers uncertainty quantity to
  $2 / p$, and eventual refutation of `ZMod.GowersUncertaintyConjectureAt`.
* `Papers.arxiv_2609_06531.not_isAddCoset_prime_erase_zero`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_limiting_coset_lt_card`,
  `Papers.arxiv_2609_06531.log_cubeCount_prime_erase_zero_lt`,
  `Papers.arxiv_2609_06531.le_prime_log_bound_of_hasGowersUncertaintyExponent`,
  `Papers.arxiv_2609_06531.tendsto_prime_log_bound_div_asymp`: failure of the limiting
  coset-restricted uncertainty inequality and logarithmic upper bounds on admissible Gowers
  uncertainty exponents.

## Source correspondence

`Gowers_Counterexample_k6.tex` (`arXiv:2609.06531v1`, Theorem 1.4 and Section 3):
* `\label{thm:allp}`: `Papers.arxiv_2609_06531.supportFinset_dft_twoPointDiff`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_prime_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiff_prime_uncertainty`,
  `Papers.arxiv_2609_06531.eventually_twoPointDiffProd_prime_uncertainty_lt_one`,
  `Papers.arxiv_2609_06531.eventually_twoPointDiff_prime_uncertainty_lt_one`,
  `Papers.arxiv_2609_06531.exists_prime_counterexample_threshold`.
* `\label{sec:mechanism}`, `\label{eq:polybound}`:
  `Papers.arxiv_2609_06531.min_card_nonzero_succ_le_tupleSubsetSum`,
  `Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_sum`,
  `Papers.arxiv_2609_06531.cubeCount_prime_erase_zero_le_poly`,
  `Papers.arxiv_2609_06531.pred_le_cubeCount_prime_erase_zero`,
  `Papers.arxiv_2609_06531.two_le_cubeCount_prime_erase_zero`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_uncertainty_eq_cubeCount_rpow`,
  `Papers.arxiv_2609_06531.tendsto_cubeCount_prime_erase_zero_rpow`.
* `\label{prop:mechanism}`: `Papers.arxiv_2609_06531.mechanism_cubeCount_ge_maxCosetCard_pow`,
  `Papers.arxiv_2609_06531.mechanism_liminf_ge`,
  `Papers.arxiv_2609_06531.mechanism_tendsto_of_poly_bound`.
* `\label{rem:limitform}`: `Papers.arxiv_2609_06531.maxCosetCard_prime_erase_zero`,
  `Papers.arxiv_2609_06531.maxCosetCard_finOne_prime_erase_zero`,
  `Papers.arxiv_2609_06531.not_isAddCoset_prime_erase_zero`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_limiting_coset_lt_card`.
* `\label{rem:exponent}`, `\label{eq:generalexp}`:
  `Papers.arxiv_2609_06531.log_cubeCount_prime_erase_zero_lt`,
  `Papers.arxiv_2609_06531.le_prime_log_bound_of_hasGowersUncertaintyExponent`,
  `Papers.arxiv_2609_06531.tendsto_prime_log_bound_div_asymp`.
-/

@[expose] public section

open Finset ZMod
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2609_06531

/-! ### Iterated Cauchy–Davenport and Polynomial Cube-Count Bounds -/

section PolyBound

private lemma card_filter_nonzero_snoc {G : Type*} [Zero G] [DecidableEq G] {k : ℕ}
    (h' : Fin k → G) (a : G) :
    #(Finset.univ.filter (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ G) h' a i ≠ 0)) =
      #(Finset.univ.filter (fun i : Fin k ↦ h' i ≠ 0)) + if a ≠ 0 then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Iterated Cauchy–Davenport subset-sum lower bound**: for a prime $p$ and any $k$-tuple
$h : \mathrm{Fin}\, k \to \mathbb{Z}/p\mathbb{Z}$ with $j$ nonzero coordinates, the subset-sum
finset $S(h)$ satisfies $\min(p, j + 1) \le |S(h)|$. -/
theorem min_card_nonzero_succ_le_tupleSubsetSum {p k : ℕ} (hp : p.Prime)
    (h : Fin k → ZMod p) :
    min p (#(Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0)) + 1) ≤
      #(AddCommGroup.tupleSubsetSum h) := by
  induction k with
  | zero =>
    rw [AddCommGroup.tupleSubsetSum_zero]
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, zero_add,
      Finset.card_singleton]
    exact Nat.min_le_right p 1
  | succ k ih =>
    rw [(Fin.snoc_init_self h).symm, card_filter_nonzero_snoc, AddCommGroup.tupleSubsetSum_snoc]
    set h' : Fin k → ZMod p := Fin.init h
    set a : ZMod p := h (Fin.last k)
    have hprev := ih h'
    by_cases ha : a = 0
    · rw [ha, ite_eq_right (not_not.mpr rfl), add_zero]
      refine hprev.trans (Finset.card_le_card fun y hy ↦ ?_)
      exact Finset.mem_add.mpr ⟨y, hy, 0, by simp, add_zero y⟩
    · rw [ite_eq_left ha]
      have hcd := ZMod.cauchy_davenport hp (AddCommGroup.tupleSubsetSum_nonempty h')
        (Finset.insert_nonempty 0 {a})
      have hpair : #({0, a} : Finset (ZMod p)) = 2 := Finset.card_pair (Ne.symm ha)
      rw [hpair] at hcd
      omega

private lemma card_tuples_with_support_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (S : Finset (Fin k)) :
    #(Finset.univ.filter (fun h : Fin k → G ↦
        Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0) = S)) =
      (Fintype.card G - 1) ^ #S := by
  let P : Finset (Fin k → G) :=
    Fintype.piFinset (fun i : Fin k ↦ if i ∈ S then (Finset.univ : Finset G).erase 0 else {0})
  have hEq : Finset.univ.filter
      (fun h : Fin k → G ↦ Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0) = S) = P := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff, Fintype.mem_piFinset,
      P]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
  have hcard_erase : #((Finset.univ : Finset G).erase 0) = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rw [hEq]
  dsimp only [P]
  rw [Fintype.card_piFinset]
  have hprod : (∏ i : Fin k, #(if i ∈ S then (Finset.univ : Finset G).erase 0 else {0})) =
      ∏ i : Fin k, if i ∈ S then Fintype.card G - 1 else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hcard_erase]
  rw [hprod, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma sum_over_tuples_by_support_card {p k : ℕ} [NeZero p] (f : ℕ → ℕ) :
    (∑ h : Fin k → ZMod p, f #(Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0))) =
      ∑ j ∈ Finset.range (k + 1), k.choose j * (p - 1) ^ j * f j := by
  let sup : (Fin k → ZMod p) → Finset (Fin k) :=
    fun h ↦ Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0)
  have hstep1 : (∑ h : Fin k → ZMod p, f #(sup h)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))), (p - 1) ^ #S * f #S := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := sup) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hconst : ∀ h ∈ Finset.univ.filter (fun h : Fin k → ZMod p ↦ sup h = S),
        f #(sup h) = f #S := fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      card_tuples_with_support_eq S, ZMod.card]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))), #S ∈ Finset.range (k + 1) := by
    intro S _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  rw [hstep1, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ #S = j),
      (p - 1) ^ #S * f #S = (p - 1) ^ j * f j := fun S hS ↦ by
    rw [(Finset.mem_filter.mp hS).2]
  have hcard_powerset : #((Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ #S = j)) =
      k.choose j := by
    have heq : (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ #S = j) =
        (Finset.univ : Finset (Fin k)).powersetCard j := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_powerset, mul_assoc]

/-- **Binomial fiber upper bound** on the $k$-cube count of
$(\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$ for any prime $p \ge 3$:
$T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}) \le
  \sum_{j = 0}^{p - 2} \binom{k}{j} (p - 1)^j (p - 1 - j)$. -/
theorem cubeCount_prime_erase_zero_le_sum {p k : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k ≤
      ∑ j ∈ Finset.range (p - 1), k.choose j * (p - 1) ^ j * (p - 1 - j) := by
  rw [Finset.cubeCount_univ_erase_zero, ZMod.card]
  have hpoint : ∀ h : Fin k → ZMod p,
      p - #(AddCommGroup.tupleSubsetSum h) ≤
        p - 1 - #(Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0)) := fun h ↦ by
    have hcd := min_card_nonzero_succ_le_tupleSubsetSum hp h
    omega
  calc
    (∑ h : Fin k → ZMod p, (p - #(AddCommGroup.tupleSubsetSum h)))
      ≤ ∑ h : Fin k → ZMod p, (p - 1 - #(Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0))) :=
        Finset.sum_le_sum fun h _ ↦ hpoint h
    _ = ∑ j ∈ Finset.range (k + 1), k.choose j * (p - 1) ^ j * (p - 1 - j) :=
        sum_over_tuples_by_support_card (fun j ↦ p - 1 - j)
    _ = ∑ j ∈ Finset.range (max (k + 1) (p - 1)), k.choose j * (p - 1) ^ j * (p - 1 - j) := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj ↦ ?_
        rw [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega : k < j), zero_mul, zero_mul]
    _ = ∑ j ∈ Finset.range (p - 1), k.choose j * (p - 1) ^ j * (p - 1 - j) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj ↦ ?_
        rw [Finset.mem_range, not_lt] at hj
        have hsub : p - 1 - j = 0 := by omega
        rw [hsub, mul_zero]

private lemma nat_choose_le_pow (k j : ℕ) : k.choose j ≤ k ^ j := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hmul : (k + 1).choose (j + 1) * (j + 1) = (k + 1) * k.choose j :=
        (Nat.add_one_mul_choose_eq k j).symm
      calc
        (k + 1).choose (j + 1)
          ≤ (k + 1).choose (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
        _ = (k + 1) * k.choose j := hmul
        _ ≤ (k + 1) * k ^ j := Nat.mul_le_mul_left (k + 1) (ih k)
        _ ≤ (k + 1) * (k + 1) ^ j :=
            Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) j)
        _ = (k + 1) ^ (j + 1) := (pow_succ' (k + 1) j).symm

/-- **Polynomial cube-count upper bound**: for any prime $p \ge 3$ and order $k \ge 1$,
$T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}) \le p^p k^{p - 2}$. -/
theorem cubeCount_prime_erase_zero_le_poly {p k : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k ≤ p ^ p * k ^ (p - 2) := by
  refine (cubeCount_prime_erase_zero_le_sum hp hp3).trans ?_
  have hterm : ∀ j ∈ Finset.range (p - 1),
      k.choose j * (p - 1) ^ j * (p - 1 - j) ≤ p ^ (p - 1) * k ^ (p - 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hchoose : k.choose j ≤ k ^ (p - 2) :=
      (nat_choose_le_pow k j).trans (Nat.pow_le_pow_right hk (by omega : j ≤ p - 2))
    have hpow_p : (p - 1) ^ j * (p - 1 - j) ≤ p ^ (p - 1) := calc
      (p - 1) ^ j * (p - 1 - j)
        ≤ p ^ j * p := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) j) (by omega)
      _ = p ^ (j + 1) := (pow_succ p j).symm
      _ ≤ p ^ (p - 1) := Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : j + 1 ≤ p - 1)
    calc
      k.choose j * (p - 1) ^ j * (p - 1 - j)
        = k.choose j * ((p - 1) ^ j * (p - 1 - j)) := by ring
      _ ≤ k ^ (p - 2) * p ^ (p - 1) := Nat.mul_le_mul hchoose hpow_p
      _ = p ^ (p - 1) * k ^ (p - 2) := by ring
  calc
    (∑ j ∈ Finset.range (p - 1), k.choose j * (p - 1) ^ j * (p - 1 - j))
      ≤ ∑ _ ∈ Finset.range (p - 1), p ^ (p - 1) * k ^ (p - 2) := Finset.sum_le_sum hterm
    _ = (p - 1) * (p ^ (p - 1) * k ^ (p - 2)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ p * (p ^ (p - 1) * k ^ (p - 2)) := Nat.mul_le_mul_right _ (by omega : p - 1 ≤ p)
    _ = p * p ^ (p - 1) * k ^ (p - 2) := by ring
    _ = p ^ p * k ^ (p - 2) := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]

/-- Trivial zero-step cube lower bound $p - 1 \le T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})$
obtained from $h = 0$ and $x \in (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$. -/
theorem pred_le_cubeCount_prime_erase_zero {p : ℕ} [NeZero p] (k : ℕ) :
    p - 1 ≤ ((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k := by
  rw [Finset.cubeCount_univ_erase_zero, ZMod.card]
  have hzero : p - #(AddCommGroup.tupleSubsetSum (0 : Fin k → ZMod p)) = p - 1 := by
    rw [AddCommGroup.tupleSubsetSum_const_zero, Finset.card_singleton]
  rw [← hzero]
  exact Finset.single_le_sum
    (f := fun h : Fin k → ZMod p ↦ p - #(AddCommGroup.tupleSubsetSum h))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin k → ZMod p))

/-- For $p \ge 3$ and any $k \in \mathbb{N}$,
$2 \le T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})$. -/
theorem two_le_cubeCount_prime_erase_zero {p : ℕ} [NeZero p] (hp3 : 3 ≤ p) (k : ℕ) :
    2 ≤ ((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k :=
  (by omega : 2 ≤ p - 1).trans (pred_le_cubeCount_prime_erase_zero k)

end PolyBound

/-! ### General Asymptotic Coset Mechanism on $(\mathbb{Z}/N\mathbb{Z})^d$ -/

section GeneralMechanism

/-- **Coset cube-count lower bound** on $(\mathbb{Z}/N\mathbb{Z})^d$: every nonempty subset
$A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ satisfies $c(A)^{k + 1} \le T_k(A)$ for all $k \ge 1$. -/
theorem mechanism_cubeCount_ge_maxCosetCard_pow {N d k : ℕ} [NeZero N]
    {A : Finset (Fin d → ZMod N)} (hA : A.Nonempty) (hk : 1 ≤ k) :
    A.maxCosetCard ^ (k + 1) ≤ A.cubeCount k := by
  obtain ⟨y, H, hsub, hcard⟩ := Finset.exists_coset_card_eq_maxCosetCard hA
  let B : Finset (Fin d → ZMod N) :=
    (Set.toFinite (y +ᵥ (H : Set (Fin d → ZMod N)))).toFinset
  have hBcoe : (B : Set (Fin d → ZMod N)) = y +ᵥ (H : Set (Fin d → ZMod N)) :=
    Set.Finite.coe_toFinset _
  have hBA : B ⊆ A := Finset.coe_subset.mp (hBcoe ▸ hsub)
  have hBcube : B.cubeCount k = A.maxCosetCard ^ (k + 1) := by
    rw [Finset.cubeCount_of_eq_vadd_addSubgroup hBcoe k, hcard]
  have hG_pos : (0 : ℝ) < (Fintype.card (Fin d → ZMod N) : ℝ) ^ (k + 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (k + 1)
  have hnorm :
      (AddCommGroup.gowersNorm k
          ((B : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ))) ^ (2 ^ k) ≤
        (AddCommGroup.gowersNorm k
          ((A : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ))) ^ (2 ^ k) := by
    rw [Finset.gowersNorm_indicator_one_pow_two_pow hk B,
      Finset.gowersNorm_indicator_one_pow_two_pow hk A]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.cubeCount_mono hBA) hG_pos.le
  rw [Finset.gowersNorm_indicator_one_pow_two_pow hk B,
    Finset.gowersNorm_indicator_one_pow_two_pow hk A, hBcube,
    div_le_div_iff_of_pos_right hG_pos] at hnorm
  exact_mod_cast hnorm

/-- **Asymptotic $\liminf$ coset bound** on $(\mathbb{Z}/N\mathbb{Z})^d$: for nonempty
$A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ and any finset $E \subseteq (\mathbb{Z}/N\mathbb{Z})^d$,
$|E| \cdot c(A) / N^d \le \liminf_{k \to \infty} |E| \cdot \|1_A\|_{U^k}^{2^k / (k + 1)}$. -/
theorem mechanism_liminf_ge {N d : ℕ} [NeZero N] {A E : Finset (Fin d → ZMod N)}
    (hA : A.Nonempty) :
    (#E : ℝ) * (A.maxCosetCard : ℝ) / ((N ^ d : ℕ) : ℝ) ≤
      Filter.liminf
        (fun k : ℕ ↦ (#E : ℝ) *
          AddCommGroup.gowersNorm k ((A : Set (Fin d → ZMod N)).indicator 1) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
        Filter.atTop := by
  simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using
    Finset.le_liminf_mul_gowersNorm_indicator_rpow hA (Nat.cast_nonneg #E)

/-- **Polynomial-bound Gowers coset mechanism** on $(\mathbb{Z}/N\mathbb{Z})^d$: if
$A \subseteq (\mathbb{Z}/N\mathbb{Z})^d$ is nonempty and $T_k(A) \le P(k)\,c(A)^{k + 1}$ for all
$k \ge 1$ and some polynomial $P \in \mathbb{R}[X]$, then
$|E| \cdot \|1_A\|_{U^k}^{2^k / (k + 1)} \to |E| \cdot c(A) / N^d$ as $k \to \infty$. -/
theorem mechanism_tendsto_of_poly_bound {N d : ℕ} [NeZero N]
    {A E : Finset (Fin d → ZMod N)} (hA : A.Nonempty) {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, 1 ≤ k →
      (A.cubeCount k : ℝ) ≤ P.eval (k : ℝ) * (A.maxCosetCard : ℝ) ^ (k + 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ (#E : ℝ) *
        AddCommGroup.gowersNorm k ((A : Set (Fin d → ZMod N)).indicator 1) ^
          ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (nhds ((#E : ℝ) * (A.maxCosetCard : ℝ) / ((N ^ d : ℕ) : ℝ))) := by
  simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using
    Finset.tendsto_mul_gowersNorm_indicator_rpow_of_poly_bound hA (#E : ℝ) hP

end GeneralMechanism

/-! ### Prime-Order Two-Point Difference Signals and Eventual Counterexamples -/

section PrimeCounterexample

private lemma one_ne_zero_zmod_of_three_le {p : ℕ} (hp3 : 3 ≤ p) : (1 : ZMod p) ≠ 0 := by
  have hfact : Fact (1 < p) := ⟨by omega⟩
  exact one_ne_zero

private lemma dft_twoPointDiff_apply {p : ℕ} [NeZero p] (m : ZMod p) :
    ZMod.dft (twoPointDiff p) m = 1 - ZMod.stdAddChar (-m) := by
  rw [ZMod.dft_apply, twoPointDiff_def]
  have hsum : (∑ j : ZMod p,
      ZMod.stdAddChar (-(j * m)) • ((Pi.single 0 1 - Pi.single 1 1 : ZMod p → ℂ) j)) =
      (∑ j : ZMod p, (Pi.single 0 1 : ZMod p → ℂ) j * ZMod.stdAddChar (-(j * m))) -
        ∑ j : ZMod p, (Pi.single 1 1 : ZMod p → ℂ) j * ZMod.stdAddChar (-(j * m)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.sub_apply, smul_eq_mul, mul_sub, mul_comm,
      mul_comm _ ((Pi.single 1 1 : ZMod p → ℂ) j)]
  rw [hsum,
    Fintype.sum_eq_single 0 (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul]),
    Fintype.sum_eq_single 1 (fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul]),
    Pi.single_eq_same, Pi.single_eq_same, one_mul, one_mul, zero_mul, neg_zero,
    AddChar.map_zero_eq_one, one_mul]

/-- Exact 1D Fourier support $(\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$ of
`ZMod.twoPointDiff p`. -/
@[simp, grind =]
theorem supportFinset_dft_twoPointDiff {p : ℕ} [NeZero p] :
    Function.supportFinset (ZMod.dft (twoPointDiff p)) = Finset.univ.erase 0 := by
  ext m
  rw [Function.mem_supportFinset_iff, dft_twoPointDiff_apply, Finset.mem_erase,
    and_iff_left (Finset.mem_univ m), sub_ne_zero, ne_comm,
    ← (ZMod.stdAddChar (N := p)).map_zero_eq_one, (ZMod.injective_stdAddChar (N := p)).ne_iff,
    neg_ne_zero]

private lemma univ_erase_zero_finOne_eq_map {N : ℕ} [NeZero N] :
    ((Finset.univ : Finset (Fin 1 → ZMod N)).erase 0) =
      ((Finset.univ : Finset (ZMod N)).erase 0).map
        ((ZMod.finOneAddEquiv N).symm : ZMod N ≃ (Fin 1 → ZMod N)).toEmbedding := by
  ext x
  rw [Finset.mem_erase, Finset.mem_map_equiv, Finset.mem_erase]
  change x ≠ 0 ∧ x ∈ Finset.univ ↔ x 0 ≠ 0 ∧ x 0 ∈ Finset.univ
  simp only [Finset.mem_univ, and_true]
  exact ⟨fun hx hx0 ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i, hx0]; rfl),
    fun hx0 hx ↦ hx0 (by rw [hx]; rfl)⟩

private lemma cubeCount_finOne_erase_zero {N : ℕ} [NeZero N] (k : ℕ) :
    ((Finset.univ : Finset (Fin 1 → ZMod N)).erase 0).cubeCount k =
      ((Finset.univ : Finset (ZMod N)).erase 0).cubeCount k := by
  rw [univ_erase_zero_finOne_eq_map]
  exact Finset.cubeCount_map_addEquiv (ZMod.finOneAddEquiv N).symm k _

private lemma gowersNorm_indicator_finOne_erase_zero {N : ℕ} [NeZero N] (k : ℕ) :
    AddCommGroup.gowersNorm k
      (((Finset.univ : Finset (Fin 1 → ZMod N)).erase 0 :
        Set (Fin 1 → ZMod N)).indicator (1 : (Fin 1 → ZMod N) → ℂ)) =
    AddCommGroup.gowersNorm k
      (((Finset.univ : Finset (ZMod N)).erase 0 : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) := by
  have hind : (((Finset.univ : Finset (Fin 1 → ZMod N)).erase 0 :
      Set (Fin 1 → ZMod N)).indicator (1 : (Fin 1 → ZMod N) → ℂ)) =
      (((Finset.univ : Finset (ZMod N)).erase 0 : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) ∘
        (ZMod.finOneAddEquiv N) := by
    ext x
    rw [Function.comp_apply, Set.indicator_apply, Set.indicator_apply]
    have hiff : x ∈ ((Finset.univ : Finset (Fin 1 → ZMod N)).erase 0 : Set (Fin 1 → ZMod N)) ↔
        ZMod.finOneAddEquiv N x ∈ ((Finset.univ : Finset (ZMod N)).erase 0 : Set (ZMod N)) := by
      rw [Finset.mem_coe, Finset.mem_coe, univ_erase_zero_finOne_eq_map, Finset.mem_map_equiv]
      rfl
    by_cases hx : x ∈ ((Finset.univ : Finset (Fin 1 → ZMod N)).erase 0 : Set (Fin 1 → ZMod N))
    · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx), Pi.one_apply, Pi.one_apply]
    · rw [ite_eq_right hx, ite_eq_right (mt hiff.mpr hx)]
  rw [hind]
  exact AddCommGroup.gowersNorm_comp_addEquiv k _ (ZMod.finOneAddEquiv N)

/-- For every prime $p \ge 3$, the largest additive coset contained in
$(\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$ has cardinality $1$. -/
theorem maxCosetCard_prime_erase_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (ZMod p)).erase 0).maxCosetCard = 1 := by
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hS_nonempty : S.Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero_zmod_of_three_le hp3, Finset.mem_univ 1⟩⟩
  obtain ⟨y, H, hsub, hcard⟩ := Finset.exists_coset_card_eq_maxCosetCard hS_nonempty
  have hdvd : S.maxCosetCard ∣ p := by
    have hlag : Nat.card H ∣ Nat.card (ZMod p) := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [hcard, Nat.card_zmod p] at hlag
  have hle : S.maxCosetCard ≤ p - 1 := by
    refine (Finset.maxCosetCard_le_card S).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  rcases hp.eq_one_or_self_of_dvd S.maxCosetCard hdvd with h1 | hp_eq
  · exact h1
  · omega

/-- One-dimensional product counterpart: for every prime $p \ge 3$, the largest additive coset
contained in `(Finset.univ : Finset (Fin 1 → ZMod p)).erase 0` has cardinality $1$. -/
theorem maxCosetCard_finOne_prime_erase_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((Finset.univ : Finset (Fin 1 → ZMod p)).erase 0).maxCosetCard = 1 := by
  rw [univ_erase_zero_finOne_eq_map,
    Finset.maxCosetCard_map_addEquiv (ZMod.finOneAddEquiv p).symm _,
    maxCosetCard_prime_erase_zero hp hp3]

/-- Closed-form expression of the Gowers uncertainty product of `ZMod.twoPointDiffProd p` in
terms of $T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})$ for $p \ge 3$. -/
theorem twoPointDiffProd_uncertainty_eq_cubeCount_rpow {p : ℕ} [NeZero p] (hp3 : 3 ≤ p)
    (k : ℕ) :
    (#(Function.supportFinset (twoPointDiffProd p)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((Function.supportFinset (ZMod.prodDFT (twoPointDiffProd p)) :
          Set (Fin 1 → ZMod p)).indicator 1) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) =
      (2 / (p : ℝ)) *
        (((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k : ℝ) ^
          ((1 : ℝ) / ((k : ℝ) + 1)) := by
  rw [card_supportFinset_twoPointDiffProd (by omega : 2 ≤ p),
    supportFinset_prodDFT_twoPointDiffProd,
    Finset.gowersNorm_indicator_one_rpow_div, cubeCount_finOne_erase_zero,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one, Nat.cast_ofNat]
  ring

/-- As $k \to \infty$ with $p \ge 3$ prime fixed,
$T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})^{1 / (k + 1)} \to 1$. -/
theorem tendsto_cubeCount_prime_erase_zero_rpow {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k : ℝ) ^
          ((1 : ℝ) / ((k : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hS : S.Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero_zmod_of_three_le hp3, Finset.mem_univ 1⟩⟩
  let P : Polynomial ℝ := Polynomial.C ((p : ℝ) ^ p) * Polynomial.X ^ (p - 2)
  have hP : ∀ k : ℕ, 1 ≤ k →
      (S.cubeCount k : ℝ) ≤ P.eval (k : ℝ) * (S.maxCosetCard : ℝ) ^ (k + 1) := by
    intro k hk
    rw [maxCosetCard_prime_erase_zero hp hp3, Nat.cast_one, one_pow, mul_one]
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact_mod_cast cubeCount_prime_erase_zero_le_poly hp hp3 hk
  have htend := Finset.tendsto_mul_gowersNorm_indicator_rpow_of_poly_bound hS (p : ℝ) hP
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [maxCosetCard_prime_erase_zero hp hp3, Nat.cast_one, mul_one, ZMod.card, div_self hp_ne]
    at htend
  refine htend.congr fun k ↦ ?_
  rw [Finset.gowersNorm_indicator_one_rpow_div, ZMod.card, mul_div_cancel₀ _ hp_ne]

/-- **Prime-order asymptotic limit on `Fin 1 → ZMod p`**: for every prime $p \ge 3$, the
normalized Gowers $U^k$ uncertainty product of $f = \delta_0 - \delta_1$ converges to $2 / p$ as
$k \to \infty$. -/
theorem tendsto_twoPointDiffProd_prime_uncertainty {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    Filter.Tendsto
      (fun k : ℕ ↦ (#(Function.supportFinset (twoPointDiffProd p)) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.prodDFT (twoPointDiffProd p)) :
            Set (Fin 1 → ZMod p)).indicator 1) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (nhds (2 / (p : ℝ))) := by
  let A : Finset (Fin 1 → ZMod p) := Function.supportFinset (ZMod.prodDFT (twoPointDiffProd p))
  let E : Finset (Fin 1 → ZMod p) := Function.supportFinset (twoPointDiffProd p)
  have hA : A.Nonempty :=
    Function.supportFinset_nonempty_iff.mpr
      (ZMod.prodDFT_ne_zero_iff.mpr (twoPointDiffProd_ne_zero (by omega : 2 ≤ p)))
  let P : Polynomial ℝ := Polynomial.C ((p : ℝ) ^ p) * Polynomial.X ^ (p - 2)
  have hP : ∀ k : ℕ, 1 ≤ k →
      (A.cubeCount k : ℝ) ≤ P.eval (k : ℝ) * (A.maxCosetCard : ℝ) ^ (k + 1) := by
    intro k hk
    dsimp only [A]
    rw [supportFinset_prodDFT_twoPointDiffProd,
      maxCosetCard_finOne_prime_erase_zero hp hp3, Nat.cast_one, one_pow, mul_one,
      cubeCount_finOne_erase_zero]
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact_mod_cast cubeCount_prime_erase_zero_le_poly hp hp3 hk
  have hmech := mechanism_tendsto_of_poly_bound (E := E) hA hP
  have hnhds : (#E : ℝ) * (A.maxCosetCard : ℝ) / ((p ^ 1 : ℕ) : ℝ) = 2 / (p : ℝ) := by
    dsimp only [A, E]
    rw [card_supportFinset_twoPointDiffProd (by omega : 2 ≤ p),
      supportFinset_prodDFT_twoPointDiffProd,
      maxCosetCard_finOne_prime_erase_zero hp hp3, pow_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
  rwa [hnhds] at hmech

/-- **Prime-order asymptotic limit on `ZMod p`**: for every prime $p \ge 3$, the normalized Gowers
$U^k$ uncertainty product of `ZMod.twoPointDiff p` (with Fourier support via `ZMod.dft`)
converges to $2 / p$ as $k \to \infty$. -/
theorem tendsto_twoPointDiff_prime_uncertainty {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    Filter.Tendsto
      (fun k : ℕ ↦ (#(Function.supportFinset (twoPointDiff p)) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.dft (twoPointDiff p)) :
            Set (ZMod p)).indicator 1) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (nhds (2 / (p : ℝ))) := by
  refine (tendsto_twoPointDiffProd_prime_uncertainty hp hp3).congr fun k ↦ ?_
  rw [card_supportFinset_twoPointDiffProd (by omega : 2 ≤ p),
    card_supportFinset_twoPointDiff (by omega : 2 ≤ p),
    supportFinset_prodDFT_twoPointDiffProd, supportFinset_dft_twoPointDiff,
    gowersNorm_indicator_finOne_erase_zero]

/-- For every prime $p \ge 3$, the Gowers $U^k$ uncertainty product of `ZMod.twoPointDiffProd p`
is strictly less than $1$ for all sufficiently large $k$. -/
theorem eventually_twoPointDiffProd_prime_uncertainty_lt_one {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (#(Function.supportFinset (twoPointDiffProd p)) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.prodDFT (twoPointDiffProd p)) :
            Set (Fin 1 → ZMod p)).indicator 1) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) < 1 := by
  have hlt : 2 / (p : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast (by omega : 2 < p))
  exact (tendsto_twoPointDiffProd_prime_uncertainty hp hp3).eventually (Iio_mem_nhds hlt)

/-- One-dimensional `ZMod p` counterpart: for every prime $p \ge 3$, the Gowers $U^k$ uncertainty
product of `ZMod.twoPointDiff p` is strictly less than $1$ for all sufficiently large $k$. -/
theorem eventually_twoPointDiff_prime_uncertainty_lt_one {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (#(Function.supportFinset (twoPointDiff p)) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (ZMod.dft (twoPointDiff p)) :
            Set (ZMod p)).indicator 1) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) < 1 := by
  have hlt : 2 / (p : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast (by omega : 2 < p))
  exact (tendsto_twoPointDiff_prime_uncertainty hp hp3).eventually (Iio_mem_nhds hlt)

/-- For every prime $p \ge 3$, there exists an order threshold $K$ (witnessed directly by
`ZMod.twoPointDiffProd p` on $\mathbb{Z}/p\mathbb{Z}$) such that the Gowers $U^k$ uncertainty
conjecture fails for every $k \ge K$. -/
theorem exists_prime_counterexample_threshold {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    ∃ K : ℕ, ∀ ⦃k : ℕ⦄, K ≤ k → ¬ ZMod.GowersUncertaintyConjectureAt k := by
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (eventually_twoPointDiffProd_prime_uncertainty_lt_one hp hp3)
  refine ⟨K, fun {k} hk hconj ↦ ?_⟩
  rw [ZMod.gowersUncertaintyConjectureAt_def, ZMod.hasGowersUncertaintyExponent_def] at hconj
  have hge :=
    hconj hp.two_le le_rfl (twoPointDiffProd p) (twoPointDiffProd_ne_zero (by omega : 2 ≤ p))
  linarith [hK k hk]

end PrimeCounterexample

/-! ### Limiting Coset Obstruction and Logarithmic Exponent Bounds -/

section LimitingCosetAndExponent

/-- For every prime $p \ge 3$, the punctured group $(\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$ is not
an additive coset. -/
theorem not_isAddCoset_prime_erase_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ ((Finset.univ : Finset (ZMod p)).erase 0).IsAddCoset := by
  intro hcos
  have hmax := hcos.maxCosetCard_eq
  rw [maxCosetCard_prime_erase_zero hp hp3,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card] at hmax
  omega

/-- Failure of the limiting coset-restricted uncertainty inequality $N^d \le |E| \cdot c(\Sigma)$
for `ZMod.twoPointDiffProd p` on $\mathbb{Z}/p\mathbb{Z}$ ($p \ge 3$ prime):
$|E| \cdot c(\Sigma) = 2 < p$. -/
theorem twoPointDiffProd_limiting_coset_lt_card {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    #(Function.supportFinset (twoPointDiffProd p)) *
      ((Finset.univ : Finset (Fin 1 → ZMod p)).erase 0).maxCosetCard < p := by
  rw [card_supportFinset_twoPointDiffProd (by omega : 2 ≤ p),
    maxCosetCard_finOne_prime_erase_zero hp hp3]
  omega

/-- Strict logarithmic gap $\log T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}) < (k + 1) \log p$
for all $p \ge 3$ and $k \ge 1$, ensuring positivity of the denominator in the prime-family
admissible exponent bound. -/
theorem log_cubeCount_prime_erase_zero_lt {p k : ℕ} [NeZero p] (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) :
    Real.log (((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k : ℝ) <
      ((k : ℝ) + 1) * Real.log (p : ℝ) := by
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hT_ge2 : 2 ≤ S.cubeCount k := two_le_cubeCount_prime_erase_zero hp3 k
  have hT_pos : (0 : ℝ) < (S.cubeCount k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_S : #S = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  have hk_decomp : k + 1 = (k - 1) + 2 := by omega
  have hT_lt_nat : S.cubeCount k < p ^ (k + 1) := by
    calc
      S.cubeCount k ≤ #S ^ (k + 1) := Finset.cubeCount_le_card_pow k S
      _ = (p - 1) ^ ((k - 1) + 2) := by rw [hcard_S, hk_decomp]
      _ = (p - 1) ^ (k - 1) * (p - 1) ^ 2 := pow_add (p - 1) (k - 1) 2
      _ < p ^ (k - 1) * p ^ 2 := by
          refine Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by omega) (k - 1)) ?_
            (pow_pos (by omega : 0 < p) (k - 1))
          exact Nat.pow_lt_pow_left (by omega : p - 1 < p) two_ne_zero
      _ = p ^ (k + 1) := by rw [← pow_add, ← hk_decomp]
  have hT_lt : (S.cubeCount k : ℝ) < (p : ℝ) ^ (k + 1) := by exact_mod_cast hT_lt_nat
  have hlog := Real.log_lt_log hT_pos hT_lt
  rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog

/-- **Prime-family logarithmic upper bound on admissible exponents**: if $e$ is an admissible
Gowers $U^k$ uncertainty exponent (`ZMod.HasGowersUncertaintyExponent k e`) for $k \ge 1$, then for
every prime $p \ge 3$,
$e \le \frac{2^k \log 2}{(k + 1) \log p - \log T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})}$. -/
theorem le_prime_log_bound_of_hasGowersUncertaintyExponent {p k : ℕ} [NeZero p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) {e : ℝ}
    (he : ZMod.HasGowersUncertaintyExponent k e) :
    e ≤ (2 : ℝ) ^ k * Real.log 2 /
      (((k : ℝ) + 1) * Real.log (p : ℝ) -
        Real.log (((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k : ℝ)) := by
  let S₁ : Finset (Fin 1 → ZMod p) := (Finset.univ : Finset (Fin 1 → ZMod p)).erase 0
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  let u : ℝ := AddCommGroup.gowersNorm k
    ((S₁ : Set (Fin 1 → ZMod p)).indicator (1 : (Fin 1 → ZMod p) → ℂ))
  have hineq : 1 ≤ 2 * u ^ e := by
    rw [ZMod.hasGowersUncertaintyExponent_def] at he
    have h :=
      he hp.two_le le_rfl (twoPointDiffProd p) (twoPointDiffProd_ne_zero (by omega : 2 ≤ p))
    rwa [card_supportFinset_twoPointDiffProd (by omega : 2 ≤ p),
      supportFinset_prodDFT_twoPointDiffProd, Nat.cast_ofNat] at h
  have hT_pos : (0 : ℝ) < (S.cubeCount k : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (two_le_cubeCount_prime_erase_zero hp3 k))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hu_pow : u ^ (2 ^ k) = (S.cubeCount k : ℝ) / (p : ℝ) ^ (k + 1) := by
    dsimp only [u]
    rw [Finset.gowersNorm_indicator_one_pow_two_pow hk S₁,
      cubeCount_finOne_erase_zero, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne (AddCommGroup.gowersNorm_nonneg hk _) fun h0 ↦ ?_
    rw [← h0, zero_pow (pow_ne_zero k two_ne_zero)] at hu_pow
    exact (div_pos hT_pos (pow_pos hp_pos (k + 1))).ne hu_pow
  have hlog_ineq : 0 ≤ Real.log 2 + e * Real.log u := by
    have hl := Real.log_le_log zero_lt_one hineq
    rwa [Real.log_one, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hu_pos e).ne',
      Real.log_rpow hu_pos] at hl
  let D : ℝ := ((k : ℝ) + 1) * Real.log (p : ℝ) - Real.log (S.cubeCount k : ℝ)
  have hD_pos : 0 < D := sub_pos.mpr (log_cubeCount_prime_erase_zero_lt hp3 hk)
  have hlog_u : Real.log u = -(D / (2 : ℝ) ^ k) := by
    have h1 := congr_arg Real.log hu_pow
    rw [Real.log_pow, Real.log_div hT_pos.ne' (pow_pos hp_pos (k + 1)).ne', Real.log_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h1
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    calc
      Real.log u = ((2 : ℝ) ^ k * Real.log u) / (2 : ℝ) ^ k := by
        rw [mul_div_cancel_left₀ _ h2k_ne]
      _ = (Real.log (S.cubeCount k : ℝ) - ((k : ℝ) + 1) * Real.log (p : ℝ)) / (2 : ℝ) ^ k := by
        rw [h1]
      _ = -(D / (2 : ℝ) ^ k) := by dsimp only [D]; ring
  rw [hlog_u] at hlog_ineq
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : e * D ≤ (2 : ℝ) ^ k * Real.log 2 := by
    have hscaled := mul_le_mul_of_nonneg_left hlog_ineq h2k_pos.le
    rw [mul_zero, mul_add, show (2 : ℝ) ^ k * (e * -(D / (2 : ℝ) ^ k)) =
      -(e * ((2 : ℝ) ^ k * (D / (2 : ℝ) ^ k))) by ring,
      mul_div_cancel₀ _ h2k_pos.ne'] at hscaled
    linarith
  exact (le_div_iff₀ hD_pos).mpr hmul

/-- **Asymptotic $1 + o_p(1)$ behavior of the prime-family exponent bound**: for each fixed prime
$p \ge 3$, the ratio of
$\frac{2^k \log 2}{(k + 1) \log p - \log T_k((\mathbb{Z}/p\mathbb{Z}) \setminus \{0\})}$
to $\frac{2^k \log_p 2}{k + 1}$ converges to $1$ as $k \to \infty$. -/
theorem tendsto_prime_log_bound_div_asymp {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((2 : ℝ) ^ k * Real.log 2 /
          (((k : ℝ) + 1) * Real.log (p : ℝ) -
            Real.log (((Finset.univ : Finset (ZMod p)).erase 0).cubeCount k : ℝ))) /
        ((2 : ℝ) ^ k * Real.logb (p : ℝ) 2 / ((k : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
  let S : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hratio_zero : Filter.Tendsto
      (fun k : ℕ ↦ Real.log (S.cubeCount k : ℝ) / (((k : ℝ) + 1) * Real.log (p : ℝ)))
      Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun k : ℕ ↦ (p : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_logk : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / ((k : ℝ) + 1))
        Filter.atTop (nhds 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by simp [Function.comp]
    have hupper_tendsto : Filter.Tendsto
        (fun k : ℕ ↦ (p : ℝ) / ((k : ℝ) + 1) +
          (((p - 2 : ℕ) : ℝ) / Real.log (p : ℝ)) * (Real.log (k : ℝ) / ((k : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      simpa using ht1.add (tendsto_const_nhds.mul ht_logk)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k _
      have hT_ge1 : (1 : ℝ) ≤ (S.cubeCount k : ℝ) := by
        exact_mod_cast (by decide : 1 ≤ 2).trans (two_le_cubeCount_prime_erase_zero hp3 k)
      exact div_nonneg (Real.log_nonneg hT_ge1) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hT_pos : (0 : ℝ) < (S.cubeCount k : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
          (two_le_cubeCount_prime_erase_zero hp3 k))
      have hpoly : (S.cubeCount k : ℝ) ≤ (p : ℝ) ^ p * (k : ℝ) ^ (p - 2) := by
        exact_mod_cast cubeCount_prime_erase_zero_le_poly hp hp3 hk
      have hlog_le : Real.log (S.cubeCount k : ℝ) ≤
          (p : ℝ) * Real.log (p : ℝ) + ((p - 2 : ℕ) : ℝ) * Real.log (k : ℝ) := by
        have hl := Real.log_le_log hT_pos hpoly
        rwa [Real.log_mul (pow_pos hp_pos p).ne' (pow_pos hk_pos (p - 2)).ne',
          Real.log_pow, Real.log_pow] at hl
      have hdenom_pos : 0 < ((k : ℝ) + 1) * Real.log (p : ℝ) := by positivity
      refine (div_le_div_of_nonneg_right hlog_le hdenom_pos.le).trans_eq ?_
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hlogp_ne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
      field_simp
  have hinv_tendsto : Filter.Tendsto
      (fun k : ℕ ↦
        (1 - Real.log (S.cubeCount k : ℝ) / (((k : ℝ) + 1) * Real.log (p : ℝ)))⁻¹)
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto
        (fun k : ℕ ↦ 1 - Real.log (S.cubeCount k : ℝ) / (((k : ℝ) + 1) * Real.log (p : ℝ)))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hratio_zero
    rw [sub_zero] at hsub
    simpa using hsub.inv₀ one_ne_zero
  refine hinv_tendsto.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hlogp_ne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
  have hD_ne : ((k : ℝ) + 1) * Real.log (p : ℝ) - Real.log (S.cubeCount k : ℝ) ≠ 0 :=
    (sub_pos.mpr (log_cubeCount_prime_erase_zero_lt hp3 hk)).ne'
  rw [← Real.log_div_log]
  dsimp only [S] at hD_ne ⊢
  field_simp

end LimitingCosetAndExponent

end Papers.arxiv_2609_06531
