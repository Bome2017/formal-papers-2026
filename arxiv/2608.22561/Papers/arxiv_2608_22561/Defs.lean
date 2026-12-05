module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# Definitions for Young-Lattice Diagonals and Doubly Graded MZV Decomposition

Core definitions and foundational API lemmas for `arXiv:2608.22561v1`, *Young-lattice diagonals
and a doubly graded multiple-zeta decomposition of $e^\gamma$* by Ricardo Gómez-Aíza.

## Main declarations

* `E`, `A`: partition sums $E_{i,j}(n)$ and diagonal logarithmic sums $A_r(n)$ (Section 1–2).
* `masterGenFun`, `diagPoly`, `diagMass`, `partDist`, `partGenFun`: finite master generating
  function $F_n(u,v)$, diagonal generating polynomial $D_r(n;z)$, and normalized part-count
  distribution $I_{n,r}$ (Sections 2–3).
* `phi`, `R_n`, `R_inf`, `Hcal`, `C_const`, `K_fun`: analytic generating functions and diagonal
  asymptotic constants $C_r, K_r(z)$ (Section 3).
* `a_coeff`, `partMultProd`, `C_nu`, `rho_hook`: partition refinement terms $a_k(q), C_\nu$ and
  Segovia's hook constant $\rho_r$ (Section 4).
* `B_fun`, `Hscr`, `C_rd`, `b_seq`, `S_col`: doubly graded product $\mathscr{H}(u,y)$, array
  $C_{r,d}$, and column masses $S_d$ (Sections 5–6).
* `Hcal_t`, `C_nu_reg`: Abel-regulated product $\mathcal{H}_t(u)$ and partition block $C_\nu(t)$
  (Section 7).

## Source correspondence

Definitions compiled from `GomezYoungLattice.tex`
(`arXiv:2608.22561v1`), lines 100–2262.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2608_22561

section CombinatorialDefs

/-- The partition sum $E_{i,j}(n)$ over partitions $\mu \vdash j$ with $\ell(\mu) = i$,
evaluating `MvPolynomial.msymm (Fin n) ℝ μ` at $(1, 1/2, \dots, 1/n)$ and dividing by
$\mu_1! \cdots \mu_i!$. When $i = j = 0$, the unique empty partition gives $E_{0,0}(n) = 1$. -/
noncomputable def E (i j n : ℕ) : ℝ :=
  ∑ μ : {μ : j.Partition // μ.parts.card = i},
    (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
        (MvPolynomial.msymm (Fin n) ℝ μ.1)) /
      ((μ.1.parts.map Nat.factorial).prod : ℝ)

/-- Equational unfolding lemma for `E`. -/
theorem E_def (i j n : ℕ) :
    E i j n =
      ∑ μ : {μ : j.Partition // μ.parts.card = i},
        (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
            (MvPolynomial.msymm (Fin n) ℝ μ.1)) /
          ((μ.1.parts.map Nat.factorial).prod : ℝ) := by rfl

private lemma eval_msymm_nonneg (n j : ℕ) (μ : j.Partition) :
    0 ≤ MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
      (MvPolynomial.msymm (Fin n) ℝ μ) := by
  rw [MvPolynomial.msymm, map_sum]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [map_multiset_prod]
  refine Multiset.prod_nonneg fun x hx ↦ ?_
  rcases Multiset.mem_map.mp hx with ⟨v, hv, rfl⟩
  rcases Multiset.mem_map.mp hv with ⟨k, _, rfl⟩
  simp only [MvPolynomial.eval_X]
  positivity

@[simp]
theorem E_zero_zero (n : ℕ) : E 0 0 n = 1 := by
  rw [E_def]
  have hmem : (⟨Nat.Partition.indiscrete 0, by simp⟩ :
      {μ : (0 : ℕ).Partition // μ.parts.card = 0}) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single_of_mem _ hmem (fun μ _ hne ↦
    absurd (Subtype.ext (Subsingleton.elim _ _)) hne)]
  simp [MvPolynomial.msymm_zero]

/-- For $j \ne 0$, no partition of $j$ has $0$ parts, so $E_{0,j}(n) = 0$. -/
theorem E_zero_of_ne_zero {j : ℕ} (hj : j ≠ 0) (n : ℕ) : E 0 j n = 0 := by
  rw [E_def]
  have hemp : IsEmpty {μ : j.Partition // μ.parts.card = 0} :=
    ⟨fun ⟨μ, h⟩ ↦ by
      have hp0 : μ.parts = 0 := Multiset.card_eq_zero.mp h
      have hs := μ.parts_sum
      rw [hp0, Multiset.sum_zero] at hs
      exact hj hs.symm⟩
  exact @Fintype.sum_empty _ _ _ _ hemp _

/-- When $i > n$, every partition of $j$ with $i$ parts exceeds the number of variables, so
$E_{i,j}(n) = 0$. -/
theorem E_eq_zero_of_lt_parts {i j n : ℕ} (hi : n < i) : E i j n = 0 := by
  rw [E_def]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hlt : Fintype.card (Fin n) < μ.1.parts.card := by
    rw [Fintype.card_fin, μ.2]
    exact hi
  rw [TauCeti.msymm_eq_zero_of_card_lt ℝ μ.1 hlt, map_zero, zero_div]

/-- When $j < i$, no partition of $j$ has $i$ parts, so $E_{i,j}(n) = 0$. -/
theorem E_eq_zero_of_lt {i j n : ℕ} (hj : j < i) : E i j n = 0 := by
  rw [E_def]
  have hemp : IsEmpty {μ : j.Partition // μ.parts.card = i} :=
    ⟨fun ⟨μ, h⟩ ↦ by
      have hle : μ.parts.card ≤ j := by
        simpa [μ.parts_sum] using
          μ.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ μ.parts_pos hx
      omega⟩
  exact @Fintype.sum_empty _ _ _ _ hemp _

/-- Nonnegativity $0 \le E_{i,j}(n)$ for all $i, j, n \in \mathbb{N}$. -/
theorem E_nonneg (i j n : ℕ) : 0 ≤ E i j n := by
  rw [E_def]
  exact Finset.sum_nonneg fun μ _ ↦ div_nonneg (eval_msymm_nonneg n j μ.1) (Nat.cast_nonneg _)

/-- For $r \ge 1$, the fixed-excess diagonal sum $A_r(n) = \sum_{i=1}^n \log(i + r) E_{i,i+r-1}(n)$.
-/
noncomputable def A (r n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, Real.log ((i : ℝ) + (r : ℝ)) * E i (i + r - 1) n

/-- Equational unfolding lemma for `A`. -/
theorem A_def (r n : ℕ) :
    A r n = ∑ i ∈ Finset.Icc 1 n, Real.log ((i : ℝ) + (r : ℝ)) * E i (i + r - 1) n := by rfl

/-- The bivariate formal power series $F_n(u,v) = \prod_{q=1}^n \bigl(1 + v(e^{u/q} - 1)\bigr)$
in variables `0 ↦ u` and `1 ↦ v`. -/
noncomputable def masterGenFun (n : ℕ) : MvPowerSeries (Fin 2) ℝ :=
  ∏ q ∈ Finset.Icc 1 n,
    (1 + MvPowerSeries.X (1 : Fin 2) *
      (PowerSeries.subst (MvPowerSeries.C (1 / (q : ℝ)) * MvPowerSeries.X 0)
        (PowerSeries.exp ℝ) - 1))

/-- Equational unfolding lemma for `masterGenFun`. -/
theorem masterGenFun_def (n : ℕ) :
    masterGenFun n =
      ∏ q ∈ Finset.Icc 1 n,
        (1 + MvPowerSeries.X (1 : Fin 2) *
          (PowerSeries.subst (MvPowerSeries.C (1 / (q : ℝ)) * MvPowerSeries.X 0)
            (PowerSeries.exp ℝ) - 1)) := by rfl

/-- The diagonal generating polynomial $D_r(n; z) = \sum_{i \ge 0} E_{i,i+r-1}(n) z^i$ as a
complex polynomial function (supported on $0 \le i \le n$). -/
noncomputable def diagPoly (r n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * z ^ i

/-- Equational unfolding lemma for `diagPoly`. -/
theorem diagPoly_def (r n : ℕ) (z : ℂ) :
    diagPoly r n z = ∑ i ∈ Finset.range (n + 1), (E i (i + r - 1) n : ℂ) * z ^ i := by rfl

/-- The total unweighted mass $D_r(n; 1) = \sum_{i=0}^n E_{i,i+r-1}(n)$ of the $r$th diagonal. -/
noncomputable def diagMass (r n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), E i (i + r - 1) n

/-- Equational unfolding lemma for `diagMass`. -/
theorem diagMass_def (r n : ℕ) :
    diagMass r n = ∑ i ∈ Finset.range (n + 1), E i (i + r - 1) n := by rfl

@[simp]
theorem diagPoly_one (r n : ℕ) : diagPoly r n 1 = (diagMass r n : ℂ) := by
  simp [diagPoly_def, diagMass_def]

/-- Nonnegativity $0 \le D_r(n; 1)$ for all $r, n \in \mathbb{N}$. -/
theorem diagMass_nonneg (r n : ℕ) : 0 ≤ diagMass r n :=
  Finset.sum_nonneg fun i _ ↦ E_nonneg i (i + r - 1) n

/-- On the $r = 1$ diagonal, the $i = 0$ empty-partition term yields $1 \le D_1(n; 1)$ for all
$n \ge 0$. -/
theorem diagMass_one_ge (n : ℕ) : 1 ≤ diagMass 1 n := by
  rw [diagMass_def]
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  calc
    1 = E 0 (0 + 1 - 1) n := by simp
    _ ≤ ∑ i ∈ Finset.range (n + 1), E i (i + 1 - 1) n :=
      Finset.single_le_sum (fun i _ ↦ E_nonneg i (i + 1 - 1) n) hmem

/-- Strict positivity $0 < D_r(n; 1)$ whenever $r \ge 1$ and either $r = 1$ or $n \ge 1$. -/
theorem diagMass_pos {r n : ℕ} (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) : 0 < diagMass r n := by
  rcases hn with rfl | hn
  · linarith [diagMass_one_ge n]
  · rw [diagMass_def]
    have hmem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun i _ ↦ E_nonneg i (i + r - 1) n) hmem)
    rw [E_def, show 1 + r - 1 = r by omega]
    set k0 : Fin n := ⟨0, hn⟩
    set μ0 : {μ : r.Partition // μ.parts.card = 1} :=
      ⟨Nat.Partition.indiscrete r, by rw [Nat.Partition.indiscrete_parts (by omega),
        Multiset.card_singleton]⟩
    have hpos_term :
        0 < (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
          (MvPolynomial.msymm (Fin n) ℝ μ0.1)) /
          ((μ0.1.parts.map Nat.factorial).prod : ℝ) := by
      refine div_pos ?_ (Nat.cast_pos.mpr (Multiset.prod_pos fun m hm ↦ ?_))
      · set hsym : Sym (Fin n) r := ⟨Multiset.replicate r k0, by simp⟩
        have hshape : Nat.Partition.ofSym hsym = μ0.1 := by
          refine Nat.Partition.ext ?_
          have hmem_rep : ∀ y : Fin n, y ∈ Multiset.replicate r k0 ↔ y = k0 :=
            fun y ↦ Multiset.mem_replicate.trans (by simp [Nat.ne_of_gt hr])
          have hdedup : (Multiset.replicate r k0).dedup = {k0} := by
            ext y
            by_cases hy : y = k0
            · subst hy
              simp [Multiset.nodup_dedup, Multiset.count_eq_one_of_mem, Multiset.mem_dedup,
                hmem_rep]
            · simp [Multiset.mem_dedup, Multiset.mem_replicate, hy]
          change (Multiset.dedup (Multiset.replicate r k0)).map
              (fun a ↦ Multiset.count a (Multiset.replicate r k0)) = μ0.1.parts
          rw [hdedup, Multiset.map_singleton, Multiset.count_replicate_self]
          exact (Nat.Partition.indiscrete_parts (Nat.ne_of_gt hr)).symm
        rw [MvPolynomial.msymm, map_sum]
        set s0 : {a : Sym (Fin n) r // Nat.Partition.ofSym a = μ0.1} := ⟨hsym, hshape⟩
        have hterm0 : 0 < MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
            (s0.1.1.map MvPolynomial.X).prod := by
          rw [map_multiset_prod]
          refine Multiset.prod_pos fun t ht ↦ ?_
          rcases Multiset.mem_map.mp ht with ⟨v, hv, rfl⟩
          rcases Multiset.mem_map.mp hv with ⟨k, _, rfl⟩
          simp only [MvPolynomial.eval_X]
          positivity
        have hterm_nonneg : ∀ s : {a : Sym (Fin n) r // Nat.Partition.ofSym a = μ0.1},
            0 ≤ MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
              (s.1.1.map MvPolynomial.X).prod := by
          intro s
          rw [map_multiset_prod]
          refine Multiset.prod_nonneg fun t ht ↦ ?_
          rcases Multiset.mem_map.mp ht with ⟨v, hv, rfl⟩
          rcases Multiset.mem_map.mp hv with ⟨k, _, rfl⟩
          simp only [MvPolynomial.eval_X]
          positivity
        exact lt_of_lt_of_le hterm0
          (Finset.single_le_sum (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ s0))
      · rcases Multiset.mem_map.mp hm with ⟨p, _, rfl⟩
        exact Nat.factorial_pos p
    let term : {μ : r.Partition // μ.parts.card = 1} → ℝ := fun μ ↦
      (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
        (MvPolynomial.msymm (Fin n) ℝ μ.1)) /
        ((μ.1.parts.map Nat.factorial).prod : ℝ)
    change 0 < ∑ μ : {μ : r.Partition // μ.parts.card = 1}, term μ
    have hterm_nonneg : ∀ μ : {μ : r.Partition // μ.parts.card = 1}, 0 ≤ term μ :=
      fun μ ↦ div_nonneg (eval_msymm_nonneg n r μ.1) (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hpos_term
      (Finset.single_le_sum (fun μ _ ↦ hterm_nonneg μ) (Finset.mem_univ μ0))

private lemma partDist_sum_eq_one (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) :
    ∑ a ∈ Finset.range (n + 1),
        (if a ≤ n then ENNReal.ofReal (E a (a + r - 1) n / diagMass r n) else 0) =
      1 := by
  have hpos : 0 < diagMass r n := diagMass_pos hr hn
  have hsum :
      ∑ a ∈ Finset.range (n + 1),
          (if a ≤ n then ENNReal.ofReal (E a (a + r - 1) n / diagMass r n) else 0) =
        ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal (E a (a + r - 1) n / diagMass r n) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_iff.mp ha) hnot
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
    div_nonneg (E_nonneg a (a + r - 1) n) hpos.le),
    ← Finset.sum_div, ← diagMass_def, div_self hpos.ne', ENNReal.ofReal_one]

/-- The normalized part-count distribution $I_{n,r}$ supported on $\{0, \dots, n\}$ for $r \ge 1$
and $(r = 1 \lor n \ge 1)$: $\mathbb{P}(I_{n,r} = i) = E_{i,i+r-1}(n) / D_r(n; 1)$. -/
noncomputable def partDist (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) : PMF ℕ :=
  PMF.ofFinset
    (fun i ↦ if i ≤ n then ENNReal.ofReal (E i (i + r - 1) n / diagMass r n) else 0)
    (Finset.range (n + 1))
    (partDist_sum_eq_one n r hr hn)
    (fun a ha ↦ by
      rw [Finset.mem_range, not_lt] at ha
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega))

@[simp]
theorem partDist_apply (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (i : ℕ) :
    partDist n r hr hn i =
      if i ≤ n then ENNReal.ofReal (E i (i + r - 1) n / diagMass r n) else 0 := by
  exact PMF.ofFinset_apply _ _ i

/-- Real-valued probability mass formula $(I_{n,r})(i) = E_{i,i+r-1}(n) / D_r(n; 1)$ for all
$i \in \mathbb{N}$ (vanishing automatically when $i > n$). -/
theorem partDist_apply_toReal (n r : ℕ) (hr : 1 ≤ r) (hn : r = 1 ∨ 1 ≤ n) (i : ℕ) :
    (partDist n r hr hn i).toReal = E i (i + r - 1) n / diagMass r n := by
  rw [partDist_apply]
  by_cases hi : i ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ENNReal.toReal_ofReal (div_nonneg (E_nonneg i (i + r - 1) n) (diagMass_pos hr hn).le)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      ENNReal.toReal_zero, E_eq_zero_of_lt_parts (by omega), zero_div]

/-- The probability generating function $P_{n,r}(z) = D_r(n; z) / D_r(n; 1)$ of $I_{n,r}$. -/
noncomputable def partGenFun (n r : ℕ) (z : ℂ) : ℂ :=
  diagPoly r n z / (diagMass r n : ℂ)

/-- Equational unfolding lemma for `partGenFun`. -/
theorem partGenFun_def (n r : ℕ) (z : ℂ) :
    partGenFun n r z = diagPoly r n z / (diagMass r n : ℂ) := by rfl

end CombinatorialDefs

section AnalyticDefs

/-- The holomorphic function $\phi_q(u) = \sum_{k \ge 0} \frac{u^k}{(k+1)!\, q^{k+1}}$,
agreeing with $(e^{u/q} - 1)/u$ for $u \neq 0$ and $1/q$ at $u = 0$ (for $q \ge 1$). -/
noncomputable def phi (q : ℕ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1))

/-- Equational unfolding lemma for `phi`. -/
theorem phi_def (q : ℕ) (u : ℂ) :
    phi q u = ∑' k : ℕ, u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by rfl

@[simp]
theorem phi_zero (q : ℕ) : phi q 0 = 1 / (q : ℂ) := by
  rw [phi_def]
  have hsingle : ∀ k ≠ 0,
      (0 : ℂ) ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) = 0 := by
    intro k hk
    rw [zero_pow hk, zero_div]
  rw [tsum_eq_single 0 fun k hk ↦ hsingle k hk]
  simp

/-- Closed-form ratio $\phi_q(u) = (e^{u/q} - 1)/u$ for $q \ge 1$ and $u \ne 0$. -/
theorem phi_eq_div {q : ℕ} (hq : 1 ≤ q) {u : ℂ} (hu : u ≠ 0) :
    phi q u = (Complex.exp (u / (q : ℂ)) - 1) / u := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : Complex.exp (u / (q : ℂ)) - 1 =
      ∑' k : ℕ, u ^ (k + 1) / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    have hsum : Summable (fun n : ℕ ↦ (u / (q : ℂ)) ^ n / (n.factorial : ℂ)) :=
      NormedSpace.expSeries_div_summable (u / (q : ℂ))
    rw [hsum.tsum_eq_zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    rw [div_pow, div_div, mul_comm ((q : ℂ) ^ (k + 1)) _]
  rw [phi_def, hexp, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [div_div, pow_succ u k, mul_div_mul_right _ _ hu]

/-- Real-argument expansion showing $\phi_q(x) \in \mathbb{R}$ for $x \in \mathbb{R}$. -/
theorem phi_ofReal (q : ℕ) (x : ℝ) :
    phi q (x : ℂ) =
      ((∑' k : ℕ, x ^ k / (((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1)) : ℝ) : ℂ) := by
  rw [phi_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rfl

/-- The finite normalized remainder product
$R_n(u,z) = \prod_{q=1}^n \frac{1 + z\phi_q(u)}{1 + z/q}$. -/
noncomputable def R_n (n : ℕ) (u z : ℂ) : ℂ :=
  ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u) / (1 + z / (q : ℂ))

/-- Equational unfolding lemma for `R_n`. -/
theorem R_n_def (n : ℕ) (u z : ℂ) :
    R_n n u z = ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u) / (1 + z / (q : ℂ)) := by rfl

/-- Zero-indexed `Finset.range n` reindexing of `R_n n u z`. -/
theorem R_n_eq_prod_range (n : ℕ) (u z : ℂ) :
    R_n n u z = ∏ q ∈ Finset.range n, (1 + z * phi (q + 1) u) / (1 + z / ((q : ℂ) + 1)) := by
  rw [R_n_def, ← Finset.Ico_succ_right_eq_Icc 1 n, Order.succ_eq_add_one,
    Finset.prod_Ico_eq_prod_range]
  simp [Nat.add_comm, Nat.cast_add, Nat.cast_one]

/-- The limiting infinite remainder product
$R(u,z) = \prod_{q \ge 1} \frac{1 + z\phi_q(u)}{1 + z/q}$. -/
noncomputable def R_inf (u z : ℂ) : ℂ :=
  ∏' q : ℕ, (1 + z * phi (q + 1) u) / (1 + z / ((q : ℂ) + 1))

/-- Equational unfolding lemma for `R_inf`. -/
theorem R_inf_def (u z : ℂ) :
    R_inf u z = ∏' q : ℕ, (1 + z * phi (q + 1) u) / (1 + z / ((q : ℂ) + 1)) := by rfl

/-- The limiting generating function
$\mathcal{H}(u) = R(u, 1) = \prod_{q \ge 1} \frac{q}{q+1}\bigl(1 + \phi_q(u)\bigr)$. -/
noncomputable def Hcal (u : ℂ) : ℂ :=
  ∏' q : ℕ, (((q : ℂ) + 1) / ((q : ℂ) + 2)) * (1 + phi (q + 1) u)

/-- Equational unfolding lemma for `Hcal`. -/
theorem Hcal_def (u : ℂ) :
    Hcal u = ∏' q : ℕ, (((q : ℂ) + 1) / ((q : ℂ) + 2)) * (1 + phi (q + 1) u) := by rfl

/-- Specialization identity $R(u, 1) = \mathcal{H}(u)$ for all $u \in \mathbb{C}$. -/
theorem R_inf_one_eq_Hcal (u : ℂ) : R_inf u 1 = Hcal u := by
  rw [R_inf_def, Hcal_def]
  refine tprod_congr fun q ↦ ?_
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
  rw [one_mul, div_eq_mul_inv]
  have hadd : (1 : ℂ) + 1 / ((q : ℂ) + 1) = ((q : ℂ) + 2) / ((q : ℂ) + 1) := by
    field_simp [hq1]
    ring
  rw [hadd, inv_div, mul_comm]

/-- For $r \ge 1$, the fixed-excess diagonal constant $C_r = [u^{r-1}]\mathcal{H}(u)$. -/
noncomputable def C_const (r : ℕ) : ℝ :=
  (iteratedDeriv (r - 1) Hcal 0 / ((r - 1).factorial : ℂ)).re

/-- Equational unfolding lemma for `C_const`. -/
theorem C_const_def (r : ℕ) :
    C_const r = (iteratedDeriv (r - 1) Hcal 0 / ((r - 1).factorial : ℂ)).re := by rfl

/-- For $r \ge 1$, the marked analytic function
$K_r(z) = \Gamma(1 + z)^{-1} [u^{r-1}] R(u, z)$ near $z = 1$. -/
noncomputable def K_fun (r : ℕ) (z : ℂ) : ℂ :=
  (Complex.Gamma (1 + z))⁻¹ *
    (iteratedDeriv (r - 1) (fun u ↦ R_inf u z) 0 / ((r - 1).factorial : ℂ))

/-- Equational unfolding lemma for `K_fun`. -/
theorem K_fun_def (r : ℕ) (z : ℂ) :
    K_fun r z =
      (Complex.Gamma (1 + z))⁻¹ *
        (iteratedDeriv (r - 1) (fun u ↦ R_inf u z) 0 / ((r - 1).factorial : ℂ)) := by rfl

end AnalyticDefs

section PartitionRefinementDefs

/-- The coefficient $a_k(q) = \frac{1}{(k+1)!\, q^k (q+1)}$ in the expansion
$\frac{q}{q+1}(1 + \phi_q(u)) = 1 + \sum_{k \ge 1} a_k(q) u^k$. -/
noncomputable def a_coeff (k q : ℕ) : ℝ :=
  1 / (((k + 1).factorial : ℝ) * (q : ℝ) ^ k * ((q : ℝ) + 1))

/-- Equational unfolding lemma for `a_coeff`. -/
theorem a_coeff_def (k q : ℕ) :
    a_coeff k q = 1 / (((k + 1).factorial : ℝ) * (q : ℝ) ^ k * ((q : ℝ) + 1)) := by rfl

/-- Strict positivity $0 < a_k(q)$ whenever $q \ge 1$. -/
theorem a_coeff_pos {k q : ℕ} (hq : 1 ≤ q) : 0 < a_coeff k q := by
  rw [a_coeff_def]
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- The product $\prod_{j \ge 1} m_j(\nu)!$ of part-multiplicity factorials of a partition $\nu$.
-/
def partMultProd {m : ℕ} (ν : m.Partition) : ℕ :=
  ∏ j ∈ ν.parts.toFinset, (ν.parts.count j).factorial

/-- Equational unfolding lemma for `partMultProd`. -/
theorem partMultProd_def {m : ℕ} (ν : m.Partition) :
    partMultProd ν = ∏ j ∈ ν.parts.toFinset, (ν.parts.count j).factorial := by rfl

/-- Strict positivity $0 < \prod_{j \ge 1} m_j(\nu)!$ for every partition $\nu$. -/
theorem partMultProd_pos {m : ℕ} (ν : m.Partition) : 0 < partMultProd ν := by
  rw [partMultProd_def]
  exact Finset.prod_pos fun j _ ↦ Nat.factorial_pos _

/-- The partition contribution $C_\nu$ associated with $\nu = (\nu_1,\dots,\nu_d) \vdash r - 1$,
defined by
$C_\nu = (\prod_{j \ge 1} m_j(\nu)!)^{-1} \sum_{\text{distinct } q_1,\dots,q_d \ge 1}
\prod_{s=1}^d a_{\nu_s}(q_s)$. -/
noncomputable def C_nu {m : ℕ} (ν : m.Partition) : ℝ :=
  let l := ν.parts.sort (· ≥ ·)
  ((partMultProd ν : ℝ))⁻¹ *
    ∑' q : {q : Fin l.length → ℕ // Function.Injective q},
      ∏ s : Fin l.length, a_coeff l[s] (q.1 s + 1)

/-- Equational unfolding lemma for `C_nu`. -/
theorem C_nu_def {m : ℕ} (ν : m.Partition) :
    C_nu ν =
      let l := ν.parts.sort (· ≥ ·)
      ((partMultProd ν : ℝ))⁻¹ *
        ∑' q : {q : Fin l.length → ℕ // Function.Injective q},
          ∏ s : Fin l.length, a_coeff l[s] (q.1 s + 1) := by rfl

/-- Segovia's hook constant $\rho_r = \frac{1}{r!} \bigl((-1)^r + \sum_{j=3}^r (-1)^{r+j}
\zeta(j - 1)\bigr)$ for $r \ge 2$. -/
noncomputable def rho_hook (r : ℕ) : ℝ :=
  (r.factorial : ℝ)⁻¹ *
    ((-1 : ℝ) ^ r + ∑ j ∈ Finset.Icc 3 r, (-1 : ℝ) ^ (r + j) * (riemannZeta ((j : ℂ) - 1)).re)

/-- Equational unfolding lemma for `rho_hook`. -/
theorem rho_hook_def (r : ℕ) :
    rho_hook r =
      (r.factorial : ℝ)⁻¹ *
        ((-1 : ℝ) ^ r +
          ∑ j ∈ Finset.Icc 3 r, (-1 : ℝ) ^ (r + j) * (riemannZeta ((j : ℂ) - 1)).re) := by rfl

end PartitionRefinementDefs

section DoublyGradedDefs

/-- The nonconstant factor $B_q(u) = \sum_{k \ge 1} a_k(q) u^k = \frac{q(e^{u/q} - 1) - u}{u(q+1)}$.
-/
noncomputable def B_fun (q : ℕ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1)

/-- Equational unfolding lemma for `B_fun`. -/
theorem B_fun_def (q : ℕ) (u : ℂ) :
    B_fun q u = ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1) := by rfl

@[simp]
theorem B_fun_zero (q : ℕ) : B_fun q 0 = 0 := by
  simp [B_fun_def]

/-- The doubly graded generating function $\mathscr{H}(u,y) = \prod_{q \ge 1} (1 + y B_q(u))$. -/
noncomputable def Hscr (u y : ℂ) : ℂ :=
  ∏' q : ℕ, (1 + y * B_fun (q + 1) u)

/-- Equational unfolding lemma for `Hscr`. -/
theorem Hscr_def (u y : ℂ) :
    Hscr u y = ∏' q : ℕ, (1 + y * B_fun (q + 1) u) := by rfl

/-- The doubly graded triangular array entry $C_{r,d} = [u^{r-1} y^d] \mathscr{H}(u, y)$ for
$r \ge 2$ and $1 \le d \le r - 1$. -/
noncomputable def C_rd (r d : ℕ) : ℝ :=
  (iteratedDeriv d
      (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ)) 0 /
    (d.factorial : ℂ)).re

/-- Equational unfolding lemma for `C_rd`. -/
theorem C_rd_def (r d : ℕ) :
    C_rd r d =
      (iteratedDeriv d
          (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ)) 0 /
        (d.factorial : ℂ)).re := by rfl

/-- The $u=1$ specialization $b_q = B_q(1) = \frac{e^{1/q}}{1 + 1/q} - 1$ for $q \ge 1$. -/
noncomputable def b_seq (q : ℕ) : ℝ :=
  Real.exp (1 / (q : ℝ)) / (1 + 1 / (q : ℝ)) - 1

/-- Equational unfolding lemma for `b_seq`. -/
theorem b_seq_def (q : ℕ) :
    b_seq q = Real.exp (1 / (q : ℝ)) / (1 + 1 / (q : ℝ)) - 1 := by rfl

/-- The $d$th column mass $S_d$ of $(C_{r,d})$, with $S_0 = 1$ and $S_d = \sum_{r \ge d+1} C_{r,d}$
for $d \ge 1$. -/
noncomputable def S_col (d : ℕ) : ℝ :=
  if d = 0 then 1 else ∑' r : ℕ, C_rd (r + d + 1) d

/-- Equational unfolding lemma for `S_col`. -/
theorem S_col_def (d : ℕ) :
    S_col d = if d = 0 then 1 else ∑' r : ℕ, C_rd (r + d + 1) d := by rfl

@[simp]
theorem S_col_zero : S_col 0 = 1 := by
  simp [S_col_def]

/-- Series formula $S_d = \sum_{r \ge d+1} C_{r,d}$ for $d \ge 1$. -/
theorem S_col_of_pos {d : ℕ} (hd : 1 ≤ d) :
    S_col d = ∑' r : ℕ, C_rd (r + d + 1) d := by
  rw [S_col_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

end DoublyGradedDefs

section RegulatedMZVDefs

/-- The Abel-regulated generating function
$\mathcal{H}_t(u) = \prod_{q \ge 1} \bigl(1 + \sum_{a \ge 2}
\frac{u^{a-1}}{a!\, q^{a-1}(q+t)}\bigr)$ for $0 \le t < 1$. -/
noncomputable def Hcal_t (t : ℝ) (u : ℂ) : ℂ :=
  ∏' q : ℕ,
    (1 + ∑' a : ℕ,
      u ^ (a + 1) / (((a + 2).factorial : ℂ) * ((q : ℂ) + 1) ^ (a + 1) *
        (((q : ℂ) + 1) + (t : ℂ))))

/-- Equational unfolding lemma for `Hcal_t`. -/
theorem Hcal_t_def (t : ℝ) (u : ℂ) :
    Hcal_t t u =
      ∏' q : ℕ,
        (1 + ∑' a : ℕ,
          u ^ (a + 1) / (((a + 2).factorial : ℂ) * ((q : ℂ) + 1) ^ (a + 1) *
            (((q : ℂ) + 1) + (t : ℂ)))) := by rfl

/-- The Abel-regulated partition contribution $C_\nu(t)$ defined for $0 \le t \le 1$ and
$\nu \vdash r - 1$. -/
noncomputable def C_nu_reg {m : ℕ} (ν : m.Partition) (t : ℝ) : ℝ :=
  let l := ν.parts.sort (· ≥ ·)
  ((partMultProd ν : ℝ))⁻¹ *
    ∑' q : {q : Fin l.length → ℕ // Function.Injective q},
      ∏ s : Fin l.length,
        (1 / (((l[s] + 1).factorial : ℝ) * ((q.1 s : ℝ) + 1) ^ l[s] *
          (((q.1 s : ℝ) + 1) + t)))

/-- Equational unfolding lemma for `C_nu_reg`. -/
theorem C_nu_reg_def {m : ℕ} (ν : m.Partition) (t : ℝ) :
    C_nu_reg ν t =
      let l := ν.parts.sort (· ≥ ·)
      ((partMultProd ν : ℝ))⁻¹ *
        ∑' q : {q : Fin l.length → ℕ // Function.Injective q},
          ∏ s : Fin l.length,
            (1 / (((l[s] + 1).factorial : ℝ) * ((q.1 s : ℝ) + 1) ^ l[s] *
              (((q.1 s : ℝ) + 1) + t))) := by rfl

end RegulatedMZVDefs

end Papers.arxiv_2608_22561
