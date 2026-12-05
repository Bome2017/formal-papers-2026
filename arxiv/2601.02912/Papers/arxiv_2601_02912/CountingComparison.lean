module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.CoeffComparison

import Mathlib.Data.ZMod.Basic

/-!
# Constituent Sign Alternation, Counting Comparisons, and Non-Central Counterexample

Formalizes the remainder of Section 3 (`\label{Sec3}`, `Manuscript.tex`, lines 875--1006) of Ying
Cao and Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements*
(`arXiv:2601.02912v1`), together with a genuine-carrier counterexample to the unguarded non-central
statements of Lemma 3.2, Theorem 3.6, and Theorem 3.7, proved under standard Lean axioms inside
`namespace Papers.arxiv_2601_02912`.

## Main declarations

* `whitneyNBC_eq_gammaCoeff_one`: identification of the broken-circuit Whitney number $w_j$ with
  the first constituent coefficient $\gamma_j(1)$.
* `gammaCoeff_nonzero_alternate`, `gammaCoeff_nonzero_alternate_central`: Corollary 3.8 —
  strict positivity and alternating sign behavior of constituent and quasi-polynomial
  coefficients.
* `gammaCoeff_nonzero_alternate_full`, `gammaCoeff_nonzero_alternate_full_central`:
  Corollary 3.9 — full-space (`l = 0`) two-step comparison
  $0 < w_j(\mathcal{A}) = \gamma_j(1) \le \gamma_j(a) \le \gamma_j(b) = \beta_j(q)$.
* `chen_wang_betaCoeff_mono_central`, `chen_wang_whitneyNBC_le_betaCoeff`,
  `chen_wang_whitneyNBC_le_betaCoeff_full`: Theorem 3.10 — Chen--Wang central
  specializations.
* `truncComplementCard_le_mul`, `truncComplementCard_le_mul_full`: Theorem 3.12
  — counting function comparison $\#M(\mathcal{A}_q^{(B, \bm b)}) \le
  \#M(\mathcal{A}_{pq}^{(B, \bm b)})$.
* `ceB`, `ceBVec`, `ceA`, `ceAVec`, `unguarded_comparison_counterexample`: `3 × 3` full-rank
  counterexample with every subset central (`thresholdQ0 = 0`, `lcmPeriod = 16`, `4 ∣ 8`,
  `CombEquiv 4 8`, `[b]_8 ∈ Col_8(B)`) where `betaCoeff 4 3 = gammaCoeff 4 3 = 32 > 0 =
  betaCoeff 8 3 = gammaCoeff 8 3`, refuting the unguarded non-central claims of Lemma 3.2,
  Theorem 3.6, and Theorem 3.7.

## Formalization Notes

See `unguarded_comparison_counterexample` and `README.md#formalization-notes` for the `3 × 3`
counterexample showing
why `CombEquiv B b A a 1 v` (or `CombEquiv B b A a 1 (gcd v ρ_C)`) is needed in the non-central
cases of Lemma 3.2, Theorem 3.6, and Theorem 3.7.
-/

public section

namespace Papers.arxiv_2601_02912

open Finset Matrix Polynomial

/-! ### 1. Broken-Circuit Coefficients and Corollaries 3.8--3.9, Theorem 3.10 -/

section SignAlternation

/-- Identification of the broken-circuit Whitney number $w_j(\mathcal{A}^{(B, \bm b)})$ with the
first constituent coefficient $\gamma_j(1)$ (`Manuscript.tex`, line 893). -/
theorem whitneyNBC_eq_gammaCoeff_one {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {j : ℕ}
    (hjr : intRank B ≤ j) (hjs : j ≤ intRank (stackRows B A)) :
    (whitneyNBC B b A a j : ℤ) = gammaCoeff B b A a 1 j := by
  have hjr' : subRank B A ∅ ≤ j := by rwa [subRank_empty_eq_intRank]
  have hjs' : j ≤ subRank B A Finset.univ := by rwa [← intRank_stackRows_eq_subRank_univ]
  have h1 := congrArg (fun P : Polynomial ℤ ↦ P.coeff (n - j))
    (truncCharPoly_eq_constituentPoly_one B b A a)
  classical
  rw [truncCharPoly_def, coeff_sum_central_eq_signed_nbcCard B b A a hjr' hjs',
    coeff_constituentPoly_eq_signed_gammaCoeff B b A a 1 hjr hjs,
    ← whitneyNBC_apply B b A a j, subRank_empty_eq_intRank] at h1
  have h2 := congrArg ((-1 : ℤ) ^ (j - intRank B) * ·) h1
  rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul,
    Even.neg_one_pow (even_two_mul _), one_mul, one_mul] at h2

/-- Helper equivalence: for `0 < q`, if `[c_J]_q ∈ Col_q(C_J)` for all central `J`, then
`CombEquiv B b A a 1 q`. -/
private theorem combEquiv_one_of_forall_mem_modSubgroup {l m n q : ℕ} (hq : 0 < q)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hmem : ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
      Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
        Matrix.modSubgroup q (truncMatrix B A J)) :
    CombEquiv B b A a 1 q :=
  (combEquiv_one_iff hq B b A a).mpr hmem

/-- **Corollary 3.8 (`\label{Nonzero-Alternate}`, general case):** when $V(B, \bm b) \neq \emptyset$
and every $H_i^{(B, \bm b)}$ has codimension one in $V(B, \bm b)$, for any integers
$q > q_0$ and $1 \le k \le \rho_C$ (in fact any $0 < k$) satisfying $\gcd(q, \rho_C) =
\gcd(k, \rho_C)$ and $[\bm c_J]_q \in \mathrm{Col}_q(C_J)$ for all central $J \subseteq [m]$,
we have $0 < w_j = \gamma_j(1) \le \gamma_j(k) = \beta_j(q)$ for all $r \le j \le s$. -/
theorem gammaCoeff_nonzero_alternate {l m n q k : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hV : IsCentralSubset B b A a ∅)
    (hcodim : ∀ i : Fin m, subRank B A {i} = subRank B A ∅ + 1)
    (hq : thresholdQ0 B b A a < q) (hk : 0 < k)
    (hgcd : Nat.gcd q (lcmPeriod B b A a) = Nat.gcd k (lcmPeriod B b A a))
    (hsolv : ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
      Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
        Matrix.modSubgroup q (truncMatrix B A J))
    {j : ℕ} (hjr : intRank B ≤ j) (hjs : j ≤ intRank (stackRows B A)) :
    (0 : ℤ) < (whitneyNBC B b A a j : ℤ) ∧
      (whitneyNBC B b A a j : ℤ) = gammaCoeff B b A a 1 j ∧
      gammaCoeff B b A a 1 j ≤ gammaCoeff B b A a k j ∧
      gammaCoeff B b A a k j = betaCoeff B b A a q j := by
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hρpos : 0 < lcmPeriod B b A a := lcmPeriod_pos B b A a
  have hjr' : subRank B A ∅ ≤ j := by rwa [subRank_empty_eq_intRank]
  have hjs' : j ≤ subRank B A Finset.univ := by rwa [← intRank_stackRows_eq_subRank_univ]
  have hpos : (0 : ℤ) < (whitneyNBC B b A a j : ℤ) :=
    Int.natCast_pos.mpr (whitneyNBC_pos B b A a hV hcodim hjr' hjs')
  have hw_eq : (whitneyNBC B b A a j : ℤ) = gammaCoeff B b A a 1 j :=
    whitneyNBC_eq_gammaCoeff_one B b A a hjr hjs
  have hcomb_1q : CombEquiv B b A a 1 q :=
    combEquiv_one_of_forall_mem_modSubgroup hqpos B b A a hsolv
  have hcomb_qg : CombEquiv B b A a q (Nat.gcd k (lcmPeriod B b A a)) :=
    combEquiv_of_gcd_lcmPeriod_eq hqpos (Nat.gcd_pos_of_pos_right k hρpos) B b A a
      (by rw [hgcd, Nat.gcd_eq_left (Nat.gcd_dvd_right k _)])
  have hmono := gammaCoeff_mono zero_lt_one hk B b A a
    (by rw [Nat.gcd_one_left]; exact one_dvd _) (combEquiv_trans hcomb_1q hcomb_qg) j
  have hbg := (betaCoeff_eq_gammaCoeff_of_gcd_eq B b A a hgcd j).symm
  exact ⟨hpos, hw_eq, hmono.2, hbg⟩

/-- **Corollary 3.8 (`\label{Nonzero-Alternate}`, central case):** when $\bm a = \bm 0$,
$\bm b = \bm 0$, and every $H_i^{(B, \bm 0)}$ has codimension one in $V(B, \bm 0)$, for all
positive $q, k$ with $\gcd(q, \rho_C) = \gcd(k, \rho_C)$ and all $r \le j \le s$,
$0 < w_j(\mathcal{A}^{(B, \bm 0)}) = \gamma_j(1) \le \gamma_j(k) = \beta_j(q)$. -/
theorem gammaCoeff_nonzero_alternate_central {l m n q k : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hcodim : ∀ i : Fin m, subRank B A {i} = subRank B A ∅ + 1)
    (hq : 0 < q) (hk : 0 < k)
    (hgcd : Nat.gcd q (lcmPeriod B 0 A 0) = Nat.gcd k (lcmPeriod B 0 A 0))
    {j : ℕ} (hjr : intRank B ≤ j) (hjs : j ≤ intRank (stackRows B A)) :
    (0 : ℤ) < (whitneyNBC B 0 A 0 j : ℤ) ∧
      (whitneyNBC B 0 A 0 j : ℤ) = gammaCoeff B 0 A 0 1 j ∧
      gammaCoeff B 0 A 0 1 j ≤ gammaCoeff B 0 A 0 k j ∧
      gammaCoeff B 0 A 0 k j = betaCoeff B 0 A 0 q j := by
  have hV : IsCentralSubset B 0 A 0 ∅ := isCentralSubset_zero B A ∅
  have hq' : thresholdQ0 B 0 A 0 < q := by rw [thresholdQ0_zero]; exact hq
  refine gammaCoeff_nonzero_alternate B 0 A 0 hV hcodim hq' hk hgcd ?_ hjr hjs
  intro J _
  have hz : truncRhs (0 : Fin l → ℤ) (0 : Fin m → ℤ) J = 0 := by
    ext i; simp only [truncRhs_apply, Pi.zero_apply]; cases finSumFinEquiv.symm i <;> rfl
  rw [hz, map_zero]
  exact AddSubgroup.zero_mem _

/-- **Corollary 3.9 (`\label{Nonzero-Alternate1}`, general `l = 0` case):** for an integral
hyperplane arrangement $\mathcal{A}(A, \bm a)$ in $\mathbb{R}^n$ where every $H_i$ is a genuine
hyperplane (`row i ≠ 0`), if $q > q_0$, $0 < u, v$, $\gcd(u, \rho_C) \mid \gcd(v, \rho_C) =
\gcd(q, \rho_C)$, $\mathrm{CombEquiv}\; \gcd(u, \rho_C)\; \gcd(v, \rho_C)$, and
$[\bm a_J]_q \in \mathrm{Col}_q(A_J)$ for all central $J$, then $0 < w_j(\mathcal{A}) =
\gamma_j(1) \le \gamma_j(u) \le \gamma_j(v) = \beta_j(q)$ for $0 \le j \le s$. -/
theorem gammaCoeff_nonzero_alternate_full {m n q u v : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hcodim : ∀ i : Fin m, subRank (![] : Matrix (Fin 0) (Fin n) ℤ) A {i} = 1)
    (hq : thresholdQ0 (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a < q)
    (hu : 0 < u) (hv : 0 < v)
    (hgcd_uv : Nat.gcd u (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a) ∣
      Nat.gcd v (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a))
    (hgcd_vq : Nat.gcd v (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a) =
      Nat.gcd q (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a))
    (hcomb_uv : CombEquiv (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a
      (Nat.gcd u (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a))
      (Nat.gcd v (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a)))
    (hsolv : ∀ J : Finset (Fin m),
      IsCentralSubset (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a J →
        Matrix.intCastVecHom (Fin (0 + J.card)) q (truncRhs ![] a J) ∈
          Matrix.modSubgroup q (truncMatrix (![] : Matrix (Fin 0) (Fin n) ℤ) A J))
    {j : ℕ} (hjs : j ≤ intRank (stackRows (![] : Matrix (Fin 0) (Fin n) ℤ) A)) :
    (0 : ℤ) < (whitneyNBC (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a j : ℤ) ∧
      (whitneyNBC (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a j : ℤ) =
        gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a 1 j ∧
      gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a 1 j ≤
        gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a u j ∧
      gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a u j ≤
        gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a v j ∧
      gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a v j =
        betaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a q j := by
  let B0 : Matrix (Fin 0) (Fin n) ℤ := ![]
  let b0 : Fin 0 → ℤ := ![]
  have hr0 : intRank B0 = 0 := Nat.eq_zero_of_le_zero (intRank_le_left B0)
  have hsub0 : subRank B0 A ∅ = 0 := by rw [subRank_empty_eq_intRank, hr0]
  have hV : IsCentralSubset B0 b0 A a ∅ := by
    rw [isCentralSubset_iff]
    refine ⟨0, (mem_truncSubspace_iff _ _ _ _ _ _).mpr ⟨funext fun i ↦ Fin.elim0 i, ?_⟩⟩
    intro k hk; exact False.elim (Finset.notMem_empty k hk)
  have hcodim' : ∀ i : Fin m, subRank B0 A {i} = subRank B0 A ∅ + 1 := fun i ↦ by
    rw [hsub0, zero_add]; exact hcodim i
  have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hρpos : 0 < lcmPeriod B0 b0 A a := lcmPeriod_pos B0 b0 A a
  have hcomb_1q : CombEquiv B0 b0 A a 1 q :=
    combEquiv_one_of_forall_mem_modSubgroup hqpos B0 b0 A a hsolv
  have hcomb_q_gv : CombEquiv B0 b0 A a q (Nat.gcd v (lcmPeriod B0 b0 A a)) :=
    combEquiv_of_gcd_lcmPeriod_eq hqpos (Nat.gcd_pos_of_pos_right v hρpos) B0 b0 A a
      (by rw [Nat.gcd_eq_left (Nat.gcd_dvd_right v _), hgcd_vq])
  have hcomb_1_gv : CombEquiv B0 b0 A a 1 (Nat.gcd v (lcmPeriod B0 b0 A a)) :=
    combEquiv_trans hcomb_1q hcomb_q_gv
  have hcomb_1_gu : CombEquiv B0 b0 A a 1 (Nat.gcd u (lcmPeriod B0 b0 A a)) :=
    combEquiv_trans hcomb_1_gv (combEquiv_symm hcomb_uv)
  have hstep1 := gammaCoeff_mono zero_lt_one hu B0 b0 A a
    (by rw [Nat.gcd_one_left]; exact one_dvd _) hcomb_1_gu j
  have hstep2 := gammaCoeff_mono hu hv B0 b0 A a hgcd_uv hcomb_1_gv j
  have hsub0j : subRank B0 A ∅ ≤ j := by rw [hsub0]; exact Nat.zero_le j
  have hpos : (0 : ℤ) < (whitneyNBC B0 b0 A a j : ℤ) :=
    Int.natCast_pos.mpr (whitneyNBC_pos B0 b0 A a hV hcodim' hsub0j
      (by rwa [← intRank_stackRows_eq_subRank_univ]))
  have hr0j : intRank B0 ≤ j := by rw [hr0]; exact Nat.zero_le j
  have hw_eq : (whitneyNBC B0 b0 A a j : ℤ) = gammaCoeff B0 b0 A a 1 j :=
    whitneyNBC_eq_gammaCoeff_one B0 b0 A a hr0j hjs
  have hbg := (betaCoeff_eq_gammaCoeff_of_gcd_eq B0 b0 A a hgcd_vq.symm j).symm
  exact ⟨hpos, hw_eq, hstep1.2, hstep2.2, hbg⟩

/-- **Corollary 3.9 (`\label{Nonzero-Alternate1}`, central `l = 0` case):** when `b = 0, a = 0`
and `l = 0`, for all positive `q, u, v` with `gcd(u, ρ_C) ∣ gcd(v, ρ_C) = gcd(q, ρ_C)`,
$0 < w_j(\mathcal{A}) = \gamma_j(1) \le \gamma_j(u) \le \gamma_j(v) = \beta_j(q)$ for
$0 \le j \le s$. -/
theorem gammaCoeff_nonzero_alternate_full_central {m n q u v : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hcodim : ∀ i : Fin m, subRank (![] : Matrix (Fin 0) (Fin n) ℤ) A {i} = 1)
    (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (hgcd_uv : Nat.gcd u (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0) ∣
      Nat.gcd v (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0))
    (hgcd_vq : Nat.gcd v (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0) =
      Nat.gcd q (lcmPeriod (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0))
    {j : ℕ} (hjs : j ≤ intRank (stackRows (![] : Matrix (Fin 0) (Fin n) ℤ) A)) :
    (0 : ℤ) < (whitneyNBC (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 j : ℤ) ∧
      (whitneyNBC (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 j : ℤ) =
        gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 1 j ∧
      gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 1 j ≤
        gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 u j ∧
      gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 u j ≤
        gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 v j ∧
      gammaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 v j =
        betaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 q j := by
  let B0 : Matrix (Fin 0) (Fin n) ℤ := ![]
  have hb0 : (![] : Fin 0 → ℤ) = 0 := Subsingleton.elim _ _
  have hq' : thresholdQ0 B0 0 A 0 < q := by rw [thresholdQ0_zero]; exact hq
  have hρpos : 0 < lcmPeriod B0 0 A 0 := lcmPeriod_pos B0 0 A 0
  have hcomb_uv : CombEquiv B0 0 A 0 (Nat.gcd u (lcmPeriod B0 0 A 0))
      (Nat.gcd v (lcmPeriod B0 0 A 0)) :=
    combEquiv_zero (Nat.gcd_pos_of_pos_right u hρpos) (Nat.gcd_pos_of_pos_right v hρpos) B0 A
  let P : (Fin 0 → ℤ) → Prop := fun b0 ↦
    thresholdQ0 B0 b0 A 0 < q ∧
      Nat.gcd u (lcmPeriod B0 b0 A 0) ∣ Nat.gcd v (lcmPeriod B0 b0 A 0) ∧
      Nat.gcd v (lcmPeriod B0 b0 A 0) = Nat.gcd q (lcmPeriod B0 b0 A 0) ∧
      CombEquiv B0 b0 A 0 (Nat.gcd u (lcmPeriod B0 b0 A 0))
        (Nat.gcd v (lcmPeriod B0 b0 A 0))
  let Q : (Fin 0 → ℤ) → Prop := fun b0 ↦
    (0 : ℤ) < (whitneyNBC B0 b0 A 0 j : ℤ) ∧
      (whitneyNBC B0 b0 A 0 j : ℤ) = gammaCoeff B0 b0 A 0 1 j ∧
      gammaCoeff B0 b0 A 0 1 j ≤ gammaCoeff B0 b0 A 0 u j ∧
      gammaCoeff B0 b0 A 0 u j ≤ gammaCoeff B0 b0 A 0 v j ∧
      gammaCoeff B0 b0 A 0 v j = betaCoeff B0 b0 A 0 q j
  have hPb : P ![] := hb0.symm ▸ (⟨hq', hgcd_uv, hgcd_vq, hcomb_uv⟩ : P 0)
  have hQ : Q ![] := by
    refine gammaCoeff_nonzero_alternate_full A 0 hcodim hPb.1 hu hv hPb.2.1 hPb.2.2.1
      hPb.2.2.2 ?_ hjs
    intro J _
    have h0 : truncRhs (![] : Fin 0 → ℤ) (0 : Fin m → ℤ) J = 0 := by
      ext i; simp only [truncRhs_apply, Pi.zero_apply]; cases finSumFinEquiv.symm i with
      | inl i₁ => exact Fin.elim0 i₁
      | inr _ => rfl
    rw [h0, map_zero]
    exact AddSubgroup.zero_mem _
  exact (hb0 ▸ hQ : Q 0)

/-- **Theorem 3.10(1) (`\cite{CW2012}`, `Manuscript.tex`, lines 920--927):** in the central case
`b = 0, a = 0`, `0 < u`, `0 < v`, and `u ∣ v` imply
`0 ≤ betaCoeff B 0 A 0 u j ≤ betaCoeff B 0 A 0 v j`. -/
theorem chen_wang_betaCoeff_mono_central {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ∣ v)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (j : ℕ) :
    0 ≤ betaCoeff B 0 A 0 u j ∧ betaCoeff B 0 A 0 u j ≤ betaCoeff B 0 A 0 v j :=
  betaCoeff_mono_central hu hv B A
    (Nat.dvd_gcd ((Nat.gcd_dvd_left u _).trans huv) (Nat.gcd_dvd_right u _)) j

/-- **Theorem 3.10(2) (`\cite{CW2012}`, `Manuscript.tex`, lines 924):** in the central
codimension-one case `b = 0, a = 0`, for all `0 < q` and `r ≤ j ≤ s`,
`0 < whitneyNBC B 0 A 0 j ≤ betaCoeff B 0 A 0 q j`. -/
theorem chen_wang_whitneyNBC_le_betaCoeff {l m n q : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hcodim : ∀ i : Fin m, subRank B A {i} = subRank B A ∅ + 1)
    (hq : 0 < q) {j : ℕ} (hjr : intRank B ≤ j) (hjs : j ≤ intRank (stackRows B A)) :
    (0 : ℤ) < (whitneyNBC B 0 A 0 j : ℤ) ∧
      (whitneyNBC B 0 A 0 j : ℤ) ≤ betaCoeff B 0 A 0 q j := by
  have h := gammaCoeff_nonzero_alternate_central B A hcodim hq hq rfl hjr hjs
  exact ⟨h.1, h.2.1 ▸ h.2.2.2 ▸ h.2.2.1⟩

/-- **Theorem 3.10(3) (`\cite{CW2012}`, `Manuscript.tex`, line 925):** in the central `l = 0`
case with codimension-one hyperplanes, for all `0 < q` and `0 ≤ j ≤ s`,
`0 < whitneyNBC ![] 0 A 0 j ≤ betaCoeff ![] 0 A 0 q j`. -/
theorem chen_wang_whitneyNBC_le_betaCoeff_full {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hcodim : ∀ i : Fin m, subRank (![] : Matrix (Fin 0) (Fin n) ℤ) A {i} = 1)
    (hq : 0 < q) {j : ℕ} (hjs : j ≤ intRank (stackRows (![] : Matrix (Fin 0) (Fin n) ℤ) A)) :
    (0 : ℤ) < (whitneyNBC (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 j : ℤ) ∧
      (whitneyNBC (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 j : ℤ) ≤
        betaCoeff (![] : Matrix (Fin 0) (Fin n) ℤ) 0 A 0 q j := by
  let B0 : Matrix (Fin 0) (Fin n) ℤ := ![]
  have hr0 : intRank B0 = 0 := Nat.eq_zero_of_le_zero (intRank_le_left B0)
  have hcodim' : ∀ i : Fin m, subRank B0 A {i} = subRank B0 A ∅ + 1 := fun i ↦ by
    rw [subRank_empty_eq_intRank, hr0, zero_add]; exact hcodim i
  exact chen_wang_whitneyNBC_le_betaCoeff B0 A hcodim' hq (hr0.symm ▸ Nat.zero_le j) hjs

end SignAlternation

/-! ### 2. Comparison of Counting Functions: Theorem 3.12 -/

section CountingComparison

/-- **Theorem 3.12 (`\label{Main5}`, general case):** for $p, q > 0$, if
$\gcd(p, d_i)\gcd(q, d_i) \mid d_i$ for every invariant factor $d_i$ of $B$ ($i < \mathrm{rank}(B)$)
and $[\bm b]_{pq} \in \mathrm{Col}_{pq}(B)$, then
$\#M(\mathcal{A}_q^{(B, \bm b)}) \le \#M(\mathcal{A}_{pq}^{(B, \bm b)})$. -/
theorem truncComplementCard_le_mul {l m n p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hdvd : ∀ i : Fin (intRank B),
      Nat.gcd p (invFactor B i).natAbs * Nat.gcd q (invFactor B i).natAbs ∣
        (invFactor B i).natAbs)
    (hb : Matrix.intCastVecHom (Fin l) (p * q) b ∈ Matrix.modSubgroup (p * q) B) :
    truncComplementCard q B b A a ≤ truncComplementCard (p * q) B b A a := by
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (p * q) := ⟨hpq.ne'⟩
  have hsurj : Function.Surjective (modReduceSolMap p q B b) :=
    (surjective_modReduceSolMap_iff hp hq B b hb).mpr hdvd
  have hlhs : ∀ x : truncComplementMod q B b A a,
      ∃ y : modSolSet (p * q) B b, modReduceVec p q y.1 = x.1 := fun x ↦ by
    have hxB : x.1 ∈ modSolSet q B b :=
      (mem_modSolSet_iff).mpr ((mem_truncComplementMod_iff q B b A a x.1).mp x.2).1
    obtain ⟨y, hy⟩ := hsurj ⟨x.1, hxB⟩
    exact ⟨y, (coe_modReduceSolMap_apply p q B b y).symm.trans (congrArg Subtype.val hy)⟩
  choose y hy_eq using hlhs
  have hy_mem : ∀ x : truncComplementMod q B b A a,
      (y x).1 ∈ truncComplementMod (p * q) B b A a := by
    intro x
    rw [mem_truncComplementMod_iff]
    refine ⟨mem_modSolSet_iff.mp (y x).2, fun i hzero ↦ ?_⟩
    have hx_ne := ((mem_truncComplementMod_iff q B b A a x.1).mp x.2).2 i
    apply hx_ne
    have hcast := congrArg (ZMod.castHom (dvd_mul_left q p) (ZMod q)) hzero
    rw [map_sum, map_intCast] at hcast
    refine (Eq.trans ?_ hcast)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_intCast, ← modReduceVec_apply p q (y x).1 k, hy_eq x]
  let g : truncComplementMod q B b A a → truncComplementMod (p * q) B b A a :=
    fun x ↦ ⟨(y x).1, hy_mem x⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦ by
    have hval : (y x₁).1 = (y x₂).1 :=
      congrArg (fun z : truncComplementMod (p * q) B b A a ↦ z.1) hgx
    have hx := congrArg (modReduceVec p q) hval
    rw [hy_eq x₁, hy_eq x₂] at hx
    exact Subtype.ext hx
  rw [truncComplementCard_def, truncComplementCard_def]
  exact Nat.card_le_card_of_injective g hg_inj

/-- **Theorem 3.12 (`\label{Main5}`, `l = 0` case):** without truncation constraints ($l = 0$),
$\#M(\mathcal{A}_q) \le \#M(\mathcal{A}_{pq})$ holds unconditionally for all $p, q > 0$. -/
theorem truncComplementCard_le_mul_full {m n p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    truncComplementCard q (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a ≤
      truncComplementCard (p * q) (![] : Matrix (Fin 0) (Fin n) ℤ) ![] A a := by
  let B0 : Matrix (Fin 0) (Fin n) ℤ := ![]
  have hr0 : intRank B0 = 0 := Nat.eq_zero_of_le_zero (intRank_le_left B0)
  have hb0 : Matrix.intCastVecHom (Fin 0) (p * q) ![] ∈ Matrix.modSubgroup (p * q) B0 :=
    ⟨0, funext fun i ↦ Fin.elim0 i⟩
  exact truncComplementCard_le_mul hp hq B0 ![] A a
    (fun i ↦ False.elim (by rw [hr0] at i; exact Fin.elim0 i)) hb0

end CountingComparison

/-! ### 3. Counterexample to Unguarded Non-Central `Key-Lemma`, `Main3`, and `Main4` -/

section Counterexample

/-- The full-rank `3 × 3` diagonal truncation matrix `B = diag(4, 16, 16)`. -/
def ceB : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.diagonal ![4, 16, 16]

/-- The right-hand side vector `b = ![4, 8, 8]`. -/
def ceBVec : Fin 3 → ℤ := ![4, 8, 8]

/-- The 5-hyperplane arrangement matrix `A` on `ℝ³` with rows
`[1, 4, 4]`, `[1, 4, 0]`, `[1, 0, 4]`, `[1, 0, 0]`, `[2, 4, 4]`. -/
def ceA : Matrix (Fin 5) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => 4
    | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 4
    | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 0
    | 4, 0 => 2 | 4, 1 => 4 | 4, 2 => 4

/-- The right-hand side vector `a = ![5, 3, 3, 1, 6]`. -/
def ceAVec : Fin 5 → ℤ := ![5, 3, 3, 1, 6]

private lemma ceB_intRank : intRank ceB = 3 := by
  rw [intRank_def]
  have hdet : (ceB.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [ceB, show (Matrix.diagonal ![4, 16, 16] : Matrix (Fin 3) (Fin 3) ℤ).map
        (Int.cast : ℤ → ℚ) = Matrix.diagonal ![(4 : ℚ), 16, 16] by
      ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_three]
  exact le_antisymm (Matrix.rank_le_height _) (by simp [Matrix.rank_of_det_ne_zero hdet])

private lemma ce_all_central (J : Finset (Fin 5)) :
    IsCentralSubset ceB ceBVec ceA ceAVec J := by
  rw [isCentralSubset_iff]
  refine ⟨![(1 : ℝ), 1 / 2, 1 / 2], (mem_truncSubspace_iff _ _ _ _ _ _).mpr ⟨?_, fun j _ ↦ ?_⟩⟩
  · ext i
    fin_cases i <;>
      simp [ceB, ceBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> simp [ceA, ceAVec, Fin.sum_univ_three] <;> norm_num

private lemma ce_subRank_eq_three (J : Finset (Fin 5)) :
    subRank ceB ceA J = 3 := by
  refine le_antisymm (subRank_le_dim ceB ceA J) ?_
  calc 3 = intRank ceB := ceB_intRank.symm
    _ = subRank ceB ceA ∅ := (subRank_empty_eq_intRank ceB ceA).symm
    _ ≤ subRank ceB ceA J := subRank_mono ceB ceA (Finset.empty_subset J)

private lemma ceB_invFactors (i : Fin 3) :
    invFactor ceB i = ![4, 16, 16] i := by
  have hsnf : ((1 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) * ceB *
      ((1 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.rectDiagonal 3 3 ![4, 16, 16] := by
    ext r c
    rw [Units.val_one, Matrix.one_mul, Matrix.mul_one, ceB, Matrix.rectDiagonal_def,
      Matrix.of_apply]
    fin_cases r <;> fin_cases c <;> simp
  have hpos : ∀ r : Fin 3, (0 : ℤ) < ![4, 16, 16] r := fun r ↦ by fin_cases r <;> decide
  have hdvd : ∀ ⦃r₁ r₂ : Fin 3⦄, r₁ ≤ r₂ →
      (![4, 16, 16] : Fin 3 → ℤ) r₁ ∣ (![4, 16, 16] : Fin 3 → ℤ) r₂ := by
    have hall : ∀ r₁ r₂ : Fin 3, r₁ ≤ r₂ →
        (![4, 16, 16] : Fin 3 → ℤ) r₁ ∣ (![4, 16, 16] : Fin 3 → ℤ) r₂ := by decide
    exact fun r₁ r₂ hle ↦ hall r₁ r₂ hle
  exact ((invFactor_eq_of_rect_snf ceB le_rfl le_rfl 1 1 hpos hdvd hsnf).2 i).symm

private lemma ce_maxInvFactor_truncMatrix_dvd_16 (J : Finset (Fin 5)) :
    maxInvFactor (truncMatrix ceB ceA J) ∣ 16 := by
  classical
  have hmaxB : maxInvFactor ceB = 16 := by
    rw [maxInvFactor_def, ite_eq_left (by rw [ceB_intRank]; decide), ceB_intRank]
    simpa using ceB_invFactors ⟨2, by decide⟩
  rw [← hmaxB]
  induction J using Finset.induction_on with
  | empty =>
    have heq : truncMatrix ceB ceA ∅ =
        ceB.reindex (Fin.castOrderIso (by simp)).toEquiv (Equiv.refl _) := by
      ext i j
      have hi : finSumFinEquiv.symm i = Sum.inl ⟨i, by simpa using i.isLt⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
      rw [truncMatrix_apply, hi]
      rfl
    rw [heq, maxInvFactor_reindex]
  | @insert j J hj ih =>
    let K := insert j J
    have hcard : K.card = J.card + 1 := Finset.card_insert_of_notMem hj
    let idxMap : Fin (3 + J.card + 1) → Fin (3 + K.card) := fun r ↦
      Fin.lastCases
        (finSumFinEquiv (Sum.inr ((K.orderIsoOfFin rfl).symm ⟨j, Finset.mem_insert_self j J⟩)))
        (fun r₀ ↦
          match finSumFinEquiv.symm r₀ with
          | Sum.inl i₁ => finSumFinEquiv (Sum.inl i₁)
          | Sum.inr i₂ =>
            finSumFinEquiv (Sum.inr ((K.orderIsoOfFin rfl).symm
              ⟨J.orderEmbOfFin rfl i₂, Finset.mem_insert_of_mem (J.orderEmbOfFin_mem rfl i₂)⟩)))
        r
    have hidx_inj : Function.Injective idxMap := by
      intro r₁ r₂
      refine Fin.lastCases (motive := fun r₁ ↦ idxMap r₁ = idxMap r₂ → r₁ = r₂)
        (fun hr ↦ ?_) (fun s₁ hr ↦ ?_) r₁ <;>
        revert hr <;> refine Fin.lastCases
          (motive := fun r₂ ↦ idxMap _ = idxMap r₂ → _ = r₂) (fun hr ↦ ?_) (fun s₂ hr ↦ ?_) r₂
      · exact rfl
      · simp only [idxMap, Fin.lastCases_last, Fin.lastCases_castSucc] at hr
        cases hs₂ : finSumFinEquiv.symm s₂ with
        | inl i₁ =>
          rw [hs₂] at hr
          exact False.elim (by simpa using finSumFinEquiv.injective hr)
        | inr i₂ =>
          rw [hs₂] at hr
          have hsum := Sum.inr.inj (finSumFinEquiv.injective hr)
          have hv := congrArg (fun z : Fin K.card ↦ (K.orderIsoOfFin rfl z : Fin 5)) hsum
          simp only [OrderIso.apply_symm_apply] at hv
          exact False.elim (hj (hv ▸ J.orderEmbOfFin_mem rfl i₂))
      · simp only [idxMap, Fin.lastCases_castSucc, Fin.lastCases_last] at hr
        cases hs₁ : finSumFinEquiv.symm s₁ with
        | inl i₁ =>
          rw [hs₁] at hr
          exact False.elim (by simpa using finSumFinEquiv.injective hr)
        | inr i₂ =>
          rw [hs₁] at hr
          have hsum := Sum.inr.inj (finSumFinEquiv.injective hr)
          have hv := congrArg (fun z : Fin K.card ↦ (K.orderIsoOfFin rfl z : Fin 5)) hsum
          simp only [OrderIso.apply_symm_apply] at hv
          exact False.elim (hj (hv.symm ▸ J.orderEmbOfFin_mem rfl i₂))
      · simp only [idxMap, Fin.lastCases_castSucc] at hr
        congr 1
        cases hs₁ : finSumFinEquiv.symm s₁ <;> cases hs₂ : finSumFinEquiv.symm s₂ <;>
          rw [hs₁, hs₂] at hr
        · have hsum := Sum.inl.inj (finSumFinEquiv.injective hr)
          subst hsum
          exact finSumFinEquiv.symm.injective (hs₁.trans hs₂.symm)
        · exact False.elim (by simpa using finSumFinEquiv.injective hr)
        · exact False.elim (by simpa using finSumFinEquiv.injective hr)
        · have hsum := Sum.inr.inj (finSumFinEquiv.injective hr)
          have hv := congrArg (fun z : Fin K.card ↦ (K.orderIsoOfFin rfl z : Fin 5)) hsum
          simp only [OrderIso.apply_symm_apply] at hv
          have hi' := (J.orderEmbOfFin rfl).injective hv
          exact finSumFinEquiv.symm.injective (hs₁.trans (hi' ▸ hs₂.symm))
    let eRows : Fin (3 + J.card + 1) ≃ Fin (3 + K.card) :=
      Equiv.ofBijective idxMap ((Fintype.bijective_iff_injective_and_card idxMap).mpr
        ⟨hidx_inj, by simp [hcard, Nat.add_assoc]⟩)
    have hrow : ∀ r c, (truncMatrix ceB ceA K) (eRows r) c =
        snocRow (truncMatrix ceB ceA J) (ceA j) r c := by
      intro r c
      change truncMatrix ceB ceA K (idxMap r) c = _
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
      · simp only [idxMap, Fin.lastCases_last, snocRow_apply_last, truncMatrix_apply,
          Equiv.symm_apply_apply]
        have hval : K.orderEmbOfFin rfl
            ((K.orderIsoOfFin rfl).symm ⟨j, Finset.mem_insert_self j J⟩) = j := by
          change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).symm
            ⟨j, Finset.mem_insert_self j J⟩) : Fin 5) = j
          simp
        rw [hval]
      · simp only [idxMap, Fin.lastCases_castSucc, snocRow_apply_castSucc]
        cases hr₀ : finSumFinEquiv.symm r₀ with
        | inl i₁ =>
          have hr₀eq : r₀ = finSumFinEquiv (Sum.inl i₁) := by rw [← hr₀, Equiv.apply_symm_apply]
          rw [hr₀eq, truncMatrix_apply, truncMatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]
        | inr i₂ =>
          have hr₀eq : r₀ = finSumFinEquiv (Sum.inr i₂) := by rw [← hr₀, Equiv.apply_symm_apply]
          rw [hr₀eq, truncMatrix_apply, truncMatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]
          have hval : K.orderEmbOfFin rfl ((K.orderIsoOfFin rfl).symm
              ⟨J.orderEmbOfFin rfl i₂, Finset.mem_insert_of_mem (J.orderEmbOfFin_mem rfl i₂)⟩) =
              J.orderEmbOfFin rfl i₂ := by
            change ((K.orderIsoOfFin rfl) ((K.orderIsoOfFin rfl).symm
              ⟨J.orderEmbOfFin rfl i₂, Finset.mem_insert_of_mem (J.orderEmbOfFin_mem rfl i₂)⟩) :
                Fin 5) = J.orderEmbOfFin rfl i₂
            simp
          change ceA (K.orderEmbOfFin rfl ((K.orderIsoOfFin rfl).symm
              ⟨J.orderEmbOfFin rfl i₂, Finset.mem_insert_of_mem (J.orderEmbOfFin_mem rfl i₂)⟩)) c =
            ceA (J.orderEmbOfFin rfl i₂) c
          rw [hval]
    have hrank_snoc : intRank (snocRow (truncMatrix ceB ceA J) (ceA j)) =
        intRank (truncMatrix ceB ceA J) := by
      rw [← intRank_rowReindex hrow, intRank_truncMatrix_eq_subRank,
        intRank_truncMatrix_eq_subRank, ce_subRank_eq_three, ce_subRank_eq_three]
    have hdvd_step : maxInvFactor (truncMatrix ceB ceA K) ∣
        maxInvFactor (truncMatrix ceB ceA J) := by
      rw [maxInvFactor_rowReindex hrow]
      exact maxInvFactor_snocRow_dvd_of_rank_eq (truncMatrix ceB ceA J) (ceA j) hrank_snoc
    exact hdvd_step.trans ih

private lemma ce_lcmPeriod : lcmPeriod ceB ceBVec ceA ceAVec = 16 := by
  classical
  have h16_dvd : 16 ∣ lcmPeriod ceB ceBVec ceA ceAVec := by
    have hmaxB : maxInvFactor (truncMatrix ceB ceA ∅) = 16 := by
      have heq : truncMatrix ceB ceA ∅ =
          ceB.reindex (Fin.castOrderIso (by simp)).toEquiv (Equiv.refl _) := by
        ext i j
        have hi : finSumFinEquiv.symm i = Sum.inl ⟨i, by simpa using i.isLt⟩ := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [truncMatrix_apply, hi]
        rfl
      rw [heq, maxInvFactor_reindex, maxInvFactor_def,
        ite_eq_left (by rw [ceB_intRank]; decide), ceB_intRank]
      simpa using ceB_invFactors ⟨2, by decide⟩
    rw [← show (16 : ℤ).natAbs = 16 from rfl, ← hmaxB, lcmPeriod_def]
    exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ce_all_central ∅⟩)
  have hdvd_16 : lcmPeriod ceB ceBVec ceA ceAVec ∣ 16 := by
    rw [lcmPeriod_def]
    refine Finset.lcm_dvd fun J _ ↦ ?_
    exact Int.natAbs_dvd_natAbs.mpr (ce_maxInvFactor_truncMatrix_dvd_16 J)
  exact Nat.dvd_antisymm hdvd_16 h16_dvd

private lemma ce_thresholdQ0 : thresholdQ0 ceB ceBVec ceA ceAVec = 0 := by
  classical
  rw [thresholdQ0_def]
  have hempty : (Finset.univ.filter fun J : Finset (Fin 5) ↦
      ¬ IsCentralSubset ceB ceBVec ceA ceAVec J) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro J _
    exact not_not.mpr (ce_all_central J)
  rw [hempty, Finset.sup_empty]
  rfl

private lemma ce_solvable_col8 :
    Matrix.intCastVecHom (Fin 3) 8 ceBVec ∈ Matrix.modSubgroup 8 ceB := by
  refine ⟨![1, 0, 0], ?_⟩
  ext i
  simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Int.coe_castRingHom, Matrix.intCastVecHom_apply]
  fin_cases i <;> decide

private lemma ce_combEquiv_4_8 :
    CombEquiv ceB ceBVec ceA ceAVec 4 8 := by
  rw [combEquiv_def]
  refine ⟨by decide, by decide, fun J _ ↦ ?_⟩
  have hB_iff : ∀ (q : ℕ) (x : Fin 3 → ZMod q),
      (∀ i : Fin 3, ∑ k : Fin 3, (ceB i k : ZMod q) * x k = (ceBVec i : ZMod q)) ↔
        (4 : ZMod q) * x 0 = 4 ∧ (16 : ZMod q) * x 1 = 8 ∧ (16 : ZMod q) * x 2 = 8 := by
    intro q x
    simp only [Fin.sum_univ_three, ceB, ceBVec, Matrix.diagonal_apply, Fin.isValue]
    constructor
    · intro hx
      exact ⟨by simpa using hx 0, by simpa using hx 1, by simpa using hx 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> simp [h0, h1, h2]
  have hsplit : ∀ (q : ℕ), 0 < q → ((modSolSet q (truncMatrix ceB ceA J)
      (truncRhs ceBVec ceAVec J)).Nonempty ↔
      ∃ x : Fin 3 → ZMod q, (4 : ZMod q) * x 0 = 4 ∧ (16 : ZMod q) * x 1 = 8 ∧
        (16 : ZMod q) * x 2 = 8 ∧
        ∀ j ∈ J, ∑ k : Fin 3, (ceA j k : ZMod q) * x k = (ceAVec j : ZMod q)) := by
    intro q _
    rw [← modSolSet_inter_truncHyperplaneMod]
    simp only [Set.Nonempty, Set.mem_inter_iff, Set.mem_iInter, mem_modSolSet_iff,
      mem_truncHyperplaneMod_iff, funext_iff, Matrix.modMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Int.coe_castRingHom, Matrix.intCastVecHom_apply]
    constructor
    · rintro ⟨x, hxB, hxJ⟩
      obtain ⟨h0, h1, h2⟩ := (hB_iff q x).mp hxB
      exact ⟨x, h0, h1, h2, fun j hj ↦ (hxJ j hj).2⟩
    · rintro ⟨x, h0, h1, h2, hJ⟩
      have hB := (hB_iff q x).mpr ⟨h0, h1, h2⟩
      exact ⟨x, hB, fun j hj ↦ ⟨hB, hJ j hj⟩⟩
  rw [hsplit 4 (by decide), hsplit 8 (by decide)]
  have h_imp : (∃ x : Fin 3 → ZMod 8, (4 : ZMod 8) * x 0 = 4 ∧ (16 : ZMod 8) * x 1 = 8 ∧
      (16 : ZMod 8) * x 2 = 8 ∧
      ∀ j ∈ J, ∑ k : Fin 3, (ceA j k : ZMod 8) * x k = (ceAVec j : ZMod 8)) →
      ∃ x : Fin 3 → ZMod 4, (4 : ZMod 4) * x 0 = 4 ∧ (16 : ZMod 4) * x 1 = 8 ∧
        (16 : ZMod 4) * x 2 = 8 ∧
        ∀ j ∈ J, ∑ k : Fin 3, (ceA j k : ZMod 4) * x k = (ceAVec j : ZMod 4) := by
    rintro ⟨x, h0, h1, h2, hJ⟩
    refine ⟨modReduceVec 2 4 x, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · have hc := congrArg (ZMod.castHom (dvd_mul_left 4 2) (ZMod 4)) h0
      rw [map_mul, show ZMod.castHom (dvd_mul_left 4 2) (ZMod 4) (4 : ZMod 8) = 4 by decide,
        ← modReduceVec_apply 2 4 x 0] at hc
      exact hc
    · have hc := congrArg (ZMod.castHom (dvd_mul_left 4 2) (ZMod 4)) h1
      rw [map_mul, show ZMod.castHom (dvd_mul_left 4 2) (ZMod 4) (16 : ZMod 8) = 16 by decide,
        show ZMod.castHom (dvd_mul_left 4 2) (ZMod 4) (8 : ZMod 8) = 8 by decide,
        ← modReduceVec_apply 2 4 x 1] at hc
      exact hc
    · have hc := congrArg (ZMod.castHom (dvd_mul_left 4 2) (ZMod 4)) h2
      rw [map_mul, show ZMod.castHom (dvd_mul_left 4 2) (ZMod 4) (16 : ZMod 8) = 16 by decide,
        show ZMod.castHom (dvd_mul_left 4 2) (ZMod 4) (8 : ZMod 8) = 8 by decide,
        ← modReduceVec_apply 2 4 x 2] at hc
      exact hc
    · have hc := congrArg (ZMod.castHom (dvd_mul_left 4 2) (ZMod 4)) (hJ j hj)
      simpa [map_sum, map_mul, map_intCast] using hc
  refine ⟨fun ⟨x, _, _, _, hxJ⟩ ↦ ?_, h_imp⟩
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hx_cases : J ⊆ {0, 3, 4} ∨ J ⊆ {1, 2, 4} := by
    by_cases h03 : ((0 : Fin 5) ∈ J ∨ (3 : Fin 5) ∈ J)
    · by_cases h12 : ((1 : Fin 5) ∈ J ∨ (2 : Fin 5) ∈ J)
      · exfalso
        have ha : x 0 = 1 := by
          rcases h03 with h0 | h3
          · have e0 := hxJ 0 h0
            simp only [ceA, ceAVec, Matrix.of_apply, Fin.sum_univ_three, Int.cast_ofNat,
              Int.cast_one, one_mul] at e0
            rw [show (4 : ZMod 4) * x 1 = 0 by rw [h4, zero_mul],
              show (4 : ZMod 4) * x 2 = 0 by rw [h4, zero_mul], add_zero, add_zero] at e0
            exact e0.trans (by decide)
          · have e3 := hxJ 3 h3
            simp only [ceA, ceAVec, Matrix.of_apply, Fin.sum_univ_three, Int.cast_one,
              Int.cast_zero, one_mul, zero_mul, add_zero] at e3
            exact e3
        have hb : x 0 = 3 := by
          rcases h12 with h1 | h2
          · have e1 := hxJ 1 h1
            simp only [ceA, ceAVec, Matrix.of_apply, Fin.sum_univ_three, Int.cast_ofNat,
              Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at e1
            rw [show (4 : ZMod 4) * x 1 = 0 by rw [h4, zero_mul], add_zero] at e1
            exact e1
          · have e2 := hxJ 2 h2
            simp only [ceA, ceAVec, Matrix.of_apply, Fin.sum_univ_three, Int.cast_ofNat,
              Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at e2
            rw [show (4 : ZMod 4) * x 2 = 0 by rw [h4, zero_mul], add_zero] at e2
            exact e2
        rw [ha] at hb
        exact absurd hb (by decide)
      · left
        intro j hj
        have hj1 : j ≠ 1 := fun h ↦ h12 (Or.inl (h ▸ hj))
        have hj2 : j ≠ 2 := fun h ↦ h12 (Or.inr (h ▸ hj))
        fin_cases j <;> simp_all
    · right
      intro j hj
      have hj0 : j ≠ 0 := fun h ↦ h03 (Or.inl (h ▸ hj))
      have hj3 : j ≠ 3 := fun h ↦ h03 (Or.inr (h ▸ hj))
      fin_cases j <;> simp_all
  rcases hx_cases with hsub | hsub
  · refine ⟨![1, 1, 0], by decide, by decide, by decide, fun j hj ↦ ?_⟩
    have hj' := hsub hj
    fin_cases j
    · decide
    · exact absurd hj' (by decide)
    · exact absurd hj' (by decide)
    · decide
    · decide
  · refine ⟨![3, 0, 0], by decide, by decide, by decide, fun j hj ↦ ?_⟩
    have hj' := hsub hj
    fin_cases j
    · exact absurd hj' (by decide)
    · decide
    · decide
    · exact absurd hj' (by decide)
    · decide

private lemma ce_card_4 :
    truncComplementCard 4 ceB ceBVec ceA ceAVec = 32 := by
  rw [truncComplementCard_eq_card_filter]
  have hfilt : (Finset.univ.filter fun x : Fin 3 → ZMod 4 ↦
      Matrix.modMulVec 4 ceB x = Matrix.intCastVecHom (Fin 3) 4 ceBVec ∧
        ∀ i : Fin 5, ∑ k : Fin 3, (ceA i k : ZMod 4) * x k ≠ (ceAVec i : ZMod 4)) =
      Finset.univ.filter fun x : Fin 3 → ZMod 4 ↦ x 0 = 0 ∨ x 0 = 2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.intCastVecHom_apply]
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hx : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 ∨ x 0 = 3 := by
      have hlt := ZMod.val_lt (x 0)
      have hval : (x 0).val = 0 ∨ (x 0).val = 1 ∨ (x 0).val = 2 ∨ (x 0).val = 3 := by omega
      rcases hval with h | h | h | h
      · exact Or.inl (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)
      · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)))
    have h5 : (5 : ZMod 4) = 1 := by decide
    have h6 : (6 : ZMod 4) = 2 := by decide
    have hrow : ∀ i : Fin 5, ∑ k : Fin 3, (ceA i k : ZMod 4) * x k ≠ (ceAVec i : ZMod 4) ↔
        match i with
        | 0 => x 0 ≠ 1
        | 1 => x 0 ≠ 3
        | 2 => x 0 ≠ 3
        | 3 => x 0 ≠ 1
        | 4 => 2 * x 0 ≠ 2 := fun i ↦ by
      fin_cases i
      · simp [ceA, ceAVec, Fin.sum_univ_three, h4, h5]
      · simp [ceA, ceAVec, Fin.sum_univ_three, h4]
      · simp [ceA, ceAVec, Fin.sum_univ_three, h4]
      · simp [ceA, ceAVec, Fin.sum_univ_three]
      · simp [ceA, ceAVec, Fin.sum_univ_three, h4, h6]
    have hB : (∀ i : Fin 3, ∑ k : Fin 3, (ceB i k : ZMod 4) * x k = (ceBVec i : ZMod 4)) := by
      intro i
      fin_cases i
      · simp [ceB, ceBVec, Fin.sum_univ_three, h4]
      · simp [ceB, ceBVec, Fin.sum_univ_three, show (16 : ZMod 4) = 0 by decide,
          show (8 : ZMod 4) = 0 by decide]
      · simp [ceB, ceBVec, Fin.sum_univ_three, show (16 : ZMod 4) = 0 by decide,
          show (8 : ZMod 4) = 0 by decide]
    simp_rw [hrow]
    constructor
    · rintro ⟨_, hA⟩
      have h3 := hA 3
      have h1 := hA 1
      dsimp only at h3 h1
      rcases hx with hx0 | hx0 | hx0 | hx0
      · exact Or.inl hx0
      · exact absurd hx0 h3
      · exact Or.inr hx0
      · exact absurd hx0 h1
    · intro h02
      refine ⟨hB, fun i ↦ ?_⟩
      fin_cases i <;> rcases h02 with hx0 | hx0 <;> rw [hx0] <;> decide
  rw [hfilt]
  let e : {x : Fin 3 → ZMod 4 // x 0 = 0 ∨ x 0 = 2} ≃
      {t : ZMod 4 // t = 0 ∨ t = 2} × (ZMod 4 × ZMod 4) :=
    { toFun := fun x ↦ (⟨x.1 0, x.2⟩, x.1 1, x.1 2)
      invFun := fun p ↦ ⟨![p.1.1, p.2.1, p.2.2], p.1.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (show (Finset.univ.filter fun x : Fin 3 → ZMod 4 ↦ x 0 = 0 ∨ x 0 = 2) ≃
      {x : Fin 3 → ZMod 4 // x 0 = 0 ∨ x 0 = 2} from
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
         fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩),
    Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  have ht : Nat.card {t : ZMod 4 // t = 0 ∨ t = 2} = 2 := by
    let e2 : {t : ZMod 4 // t = 0 ∨ t = 2} ≃ Bool :=
      { toFun := fun t ↦ decide (t.1 = 0)
        invFun := fun b ↦ if b then ⟨0, Or.inl rfl⟩ else ⟨2, Or.inr rfl⟩
        left_inv := fun ⟨t, ht⟩ ↦ by rcases ht with rfl | rfl <;> decide
        right_inv := fun b ↦ by cases b <;> decide }
    rw [Nat.card_congr e2]; simp
  rw [ht]

private lemma zmod8_four_mul_eq (z : ZMod 8) :
    (4 : ZMod 8) * z = 0 ∨ (4 : ZMod 8) * z = 4 := by
  have hlt := ZMod.val_lt z
  have hmod : (4 * z.val) % 8 = 0 ∨ (4 * z.val) % 8 = 4 := by omega
  rcases hmod with h | h
  · left
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_ofNat (n := 4) (R := ZMod 8), ← Nat.cast_mul,
      ← ZMod.natCast_mod, h]; rfl
  · right
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_ofNat (n := 4) (R := ZMod 8), ← Nat.cast_mul,
      ← ZMod.natCast_mod, h]

private lemma ce_card_8 :
    truncComplementCard 8 ceB ceBVec ceA ceAVec = 0 := by
  rw [truncComplementCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x _ ⟨hxB, hxA⟩
  have hB0 : (4 : ZMod 8) * x 0 = 4 := by
    have := congrFun hxB 0
    simpa [ceB, ceBVec, Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using this
  have hx0 : x 0 = 1 ∨ x 0 = 3 ∨ x 0 = 5 ∨ x 0 = 7 := by
    have hlt := ZMod.val_lt (x 0)
    have h4 : ((4 * (x 0).val : ℕ) : ZMod 8) = (4 : ZMod 8) := by
      simpa [ZMod.natCast_zmod_val] using hB0
    have hmod : (4 * (x 0).val) % 8 = 4 := by
      have hc := congrArg ZMod.val h4
      rw [ZMod.val_natCast] at hc
      exact hc.trans (by decide)
    have hval : (x 0).val = 1 ∨ (x 0).val = 3 ∨ (x 0).val = 5 ∨ (x 0).val = 7 := by omega
    rcases hval with h | h | h | h
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)
    · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val (x 0), h]; rfl)))
  have hA0 := hxA 0
  have hA1 := hxA 1
  have hA2 := hxA 2
  have hA3 := hxA 3
  have hA4 := hxA 4
  simp only [ceA, ceAVec, Matrix.of_apply, Fin.sum_univ_three, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero, zero_mul, one_mul, add_zero] at hA0 hA1 hA2 hA3 hA4
  rcases hx0 with h0 | h0 | h0 | h0 <;>
    rcases zmod8_four_mul_eq (x 1) with h1 | h1 <;>
    rcases zmod8_four_mul_eq (x 2) with h2 | h2
  · rw [h0] at hA3; exact hA3 (by decide)
  · rw [h0] at hA3; exact hA3 (by decide)
  · rw [h0] at hA3; exact hA3 (by decide)
  · rw [h0] at hA3; exact hA3 (by decide)
  · rw [h0, h1] at hA1; exact hA1 (by decide)
  · rw [h0, h1] at hA1; exact hA1 (by decide)
  · rw [h0, h2] at hA2; exact hA2 (by decide)
  · rw [h0, h1, h2] at hA4; exact hA4 (by decide)
  · rw [h0, h1, h2] at hA0; exact hA0 (by decide)
  · rw [h0, h1, h2] at hA4; exact hA4 (by decide)
  · rw [h0, h1, h2] at hA4; exact hA4 (by decide)
  · rw [h0, h1, h2] at hA0; exact hA0 (by decide)
  · rw [h0, h1, h2] at hA4; exact hA4 (by decide)
  · rw [h0, h2] at hA2; exact hA2 (by decide)
  · rw [h0, h1] at hA1; exact hA1 (by decide)
  · rw [h0, h1, h2] at hA4; exact hA4 (by decide)

/-- **Counterexample to the unguarded non-central statements of Lemma 3.2,
Theorem 3.6, and Theorem 3.7:**
On `ceB = diag(4, 16, 16)`, `ceBVec = ![4, 8, 8]`, `ceA` (`5 × 3`), `ceAVec = ![5, 3, 3, 1, 6]`:
1. `intRank ceB = intRank (stackRows ceB ceA) = 3` (all subsets `J` are central, `thresholdQ0 = 0`,
   and `lcmPeriod = 16`).
2. `[ceBVec]_8 ∈ Col_8(ceB)`, `4 ∣ 8`, `gcd(4, 16) ∣ gcd(8, 16)`, `CombEquiv 4 8` holds, AND
   `CombEquiv (gcd 4 16) (gcd 8 16)` holds.
3. Yet `betaCoeff 4 3 = gammaCoeff 4 3 = 32 > 0 = betaCoeff 8 3 = gammaCoeff 8 3`, showing why
   `CombEquiv 1 v` / `CombEquiv 1 (gcd v ρ_C)` is indispensable in the non-central case. -/
theorem unguarded_comparison_counterexample :
    intRank ceB = 3 ∧
      intRank (stackRows ceB ceA) = 3 ∧
      thresholdQ0 ceB ceBVec ceA ceAVec = 0 ∧
      lcmPeriod ceB ceBVec ceA ceAVec = 16 ∧
      (Matrix.intCastVecHom (Fin 3) 8 ceBVec ∈ Matrix.modSubgroup 8 ceB) ∧
      CombEquiv ceB ceBVec ceA ceAVec 4 8 ∧
      CombEquiv ceB ceBVec ceA ceAVec
        (Nat.gcd 4 (lcmPeriod ceB ceBVec ceA ceAVec))
        (Nat.gcd 8 (lcmPeriod ceB ceBVec ceA ceAVec)) ∧
      betaCoeff ceB ceBVec ceA ceAVec 4 3 = 32 ∧
      betaCoeff ceB ceBVec ceA ceAVec 8 3 = 0 ∧
      gammaCoeff ceB ceBVec ceA ceAVec 4 3 = 32 ∧
      gammaCoeff ceB ceBVec ceA ceAVec 8 3 = 0 := by
  have hrStack : intRank (stackRows ceB ceA) = 3 := by
    rw [intRank_stackRows_eq_subRank_univ, ce_subRank_eq_three]
  have hcomb_gcd : CombEquiv ceB ceBVec ceA ceAVec
      (Nat.gcd 4 (lcmPeriod ceB ceBVec ceA ceAVec))
      (Nat.gcd 8 (lcmPeriod ceB ceBVec ceA ceAVec)) :=
    (combEquiv_iff_gcd_lcmPeriod (by decide) (by decide) ceB ceBVec ceA ceAVec).mp ce_combEquiv_4_8
  have hb4 : betaCoeff ceB ceBVec ceA ceAVec 4 3 = 32 := by
    have h := (betaCoeff_eq_charQuasiPoly_of_rank_eq ceB ceBVec ceA ceAVec
      (ceB_intRank.trans hrStack.symm) 4).1
    rw [hrStack, Nat.sub_self, pow_zero, mul_one,
      ← truncComplementCard_eq_charQuasiPoly_of_gt ceB ceBVec ceA ceAVec
        (by rw [ce_thresholdQ0]; decide), ce_card_4] at h
    exact h.symm
  have hb8 : betaCoeff ceB ceBVec ceA ceAVec 8 3 = 0 := by
    have h := (betaCoeff_eq_charQuasiPoly_of_rank_eq ceB ceBVec ceA ceAVec
      (ceB_intRank.trans hrStack.symm) 8).1
    rw [hrStack, Nat.sub_self, pow_zero, mul_one,
      ← truncComplementCard_eq_charQuasiPoly_of_gt ceB ceBVec ceA ceAVec
        (by rw [ce_thresholdQ0]; decide), ce_card_8] at h
    exact h.symm
  exact ⟨ceB_intRank, hrStack, ce_thresholdQ0, ce_lcmPeriod, ce_solvable_col8,
    ce_combEquiv_4_8, hcomb_gcd, hb4, hb8, by rwa [gammaCoeff_eq_betaCoeff],
    by rwa [gammaCoeff_eq_betaCoeff]⟩

end Counterexample

end Papers.arxiv_2601_02912

