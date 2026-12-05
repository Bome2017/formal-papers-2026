module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-Subpacketization MIMO Coded Caching with Flexible Stream
   Allocation", arXiv:2606.01353 (v2), https://arxiv.org/abs/2606.01353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2606_01353.Defs
public import Papers.arxiv_2606_01353.SubpacketizationAsymptotics
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring

/-!
# Maximum Achievable DoF and Baseline DoF-Gap Analysis

This module formalizes the maximum achievable per-transmission degrees of freedom (DoF) of the
proposed low-subpacketization MIMO coded caching scheme, the linear-decodability feasibility set
and maximum DoF of the DoF-optimized MIMO-CC baseline, the universal $L - 1$ worst-case DoF-gap
bound (`lem:dof_gap`), the coprime user-cache regime and tightness witness, and the operating-point
DoF/subpacketization benchmarks from Sections III and IV of `arXiv:2606.01353v2`.

## Main declarations

- `Papers.arxiv_2606_01353.IsDofOptimizedFeasible`,
  `Papers.arxiv_2606_01353.isDofOptimizedFeasible_iff_nat`,
  `Papers.arxiv_2606_01353.dofOptimizedFeasiblePoints`: Baseline linear-decodability feasibility.
- `Papers.arxiv_2606_01353.feasibleOperatingPoints_subset_dofOptimized`,
  `Papers.arxiv_2606_01353.base_point_mem_feasibleOperatingPoints`,
  `Papers.arxiv_2606_01353.base_point_mem_dofOptimizedFeasiblePoints`: Inclusion of $\mathcal{B}$
  and universal feasibility of $(\Omega, \beta) = (t + 1, G)$.
- `Papers.arxiv_2606_01353.proposedMaxDof`, `Papers.arxiv_2606_01353.dofOptimizedMaxDof`,
  `Papers.arxiv_2606_01353.proposedMaxDof_attained`,
  `Papers.arxiv_2606_01353.dofOptimizedMaxDof_attained`,
  `Papers.arxiv_2606_01353.proposedMaxDof_eq_sSup`,
  `Papers.arxiv_2606_01353.dofOptimizedMaxDof_eq_sSup`: Maximum DoF, attainment, and `sSup`.
- `Papers.arxiv_2606_01353.ceil_div_choose_pos`,
  `Papers.arxiv_2606_01353.mul_sub_le_pred_of_isDofOptimizedFeasible`,
  `Papers.arxiv_2606_01353.dof_le_of_isDofOptimizedFeasible`,
  `Papers.arxiv_2606_01353.proposedMaxDof_ge_base`, `Papers.arxiv_2606_01353.dof_gap_le`,
  `Papers.arxiv_2606_01353.dof_gap_maximizers_le`: Worst-case DoF gap bound $\le L - 1$.
- `Papers.arxiv_2606_01353.omega_eq_of_coprime`,
  `Papers.arxiv_2606_01353.proposedMaxDof_eq_of_coprime`,
  `Papers.arxiv_2606_01353.dof_gap_tight_witness`: Coprime regime and $(80, 3, 13, 6)$ tightness.
- `Papers.arxiv_2606_01353.dof_comparison_table_points`,
  `Papers.arxiv_2606_01353.dof_comparison_table_baseline_subpacketization`,
  `Papers.arxiv_2606_01353.not_mem_feasibleOperatingPoints_twenty_four_two`,
  `Papers.arxiv_2606_01353.dof_comparison_max_dof_gap`,
  `Papers.arxiv_2606_01353.dof_gap_eq_zero_benchmark`: Benchmarks on $(24, 12, 13, 2)$ and
  $(24, 12, 12, 2)$.

## Source correspondence

- Section III (`Virtual_Decomposition_BC_MIMO.tex:241-272`): `dof_comparison_table_points`,
  `not_mem_feasibleOperatingPoints_twenty_four_two` (`tab:dof_theta_by_Omega_beta`).
- Section III (`Virtual_Decomposition_BC_MIMO.tex:281-316`): `proposedMaxDof`, `dofOptimizedMaxDof`,
  `IsDofOptimizedFeasible` (eq. 14), `ceil_div_choose_pos`,
  `mul_sub_le_pred_of_isDofOptimizedFeasible`, `dof_le_of_isDofOptimizedFeasible`
  (`eq:omega_beta_DoF_opt`), `base_point_mem_feasibleOperatingPoints`, `proposedMaxDof_ge_base`,
  `dof_gap_le`, `dof_gap_maximizers_le` (`lem:dof_gap`, `eq:dof_gap`).
- Section III (`Virtual_Decomposition_BC_MIMO.tex:318-325`): `omega_eq_of_coprime`,
  `proposedMaxDof_eq_of_coprime`, `dof_gap_tight_witness`, `dof_gap_eq_zero_benchmark`.
- Section IV (`SimulationResults_V.tex:10-13, 67-108`): `dof_comparison_table_points`,
  `dof_comparison_table_baseline_subpacketization`, `dof_comparison_max_dof_gap`
  (`tab:theta_dof_low_vs_legacy`).
-/

public section

namespace Papers.arxiv_2606_01353

/-! ### Baseline DoF-Optimized MIMO-CC Feasibility -/

/-- Linear-decodability feasibility predicate for an operating point $(\Omega, \beta)$ of the
DoF-optimized MIMO coded caching baseline: $t + 1 \le \Omega \le K$, $1 \le \beta \le G$, and
$\lceil \beta / \binom{\Omega - 1}{t} \rceil \le L - \beta(\Omega - t - 1)$. -/
def IsDofOptimizedFeasible (K t L G Ω β : ℕ) : Prop :=
  1 ≤ Ω ∧ 1 ≤ β ∧ t + 1 ≤ Ω ∧ Ω ≤ K ∧ β ≤ G ∧
    ⌈(β : ℚ) / ((Ω - 1).choose t : ℚ)⌉ ≤ (L : ℤ) - (β : ℤ) * ((Ω - t - 1 : ℕ) : ℤ)

@[simp]
lemma isDofOptimizedFeasible_iff (K t L G Ω β : ℕ) :
    IsDofOptimizedFeasible K t L G Ω β ↔
      1 ≤ Ω ∧ 1 ≤ β ∧ t + 1 ≤ Ω ∧ Ω ≤ K ∧ β ≤ G ∧
        ⌈(β : ℚ) / ((Ω - 1).choose t : ℚ)⌉ ≤ (L : ℤ) - (β : ℤ) * ((Ω - t - 1 : ℕ) : ℤ) := by
  rfl

/-- Exact equivalence between the rational-ceiling condition of `IsDofOptimizedFeasible` and the
natural-number inequality
$\beta \bigl(1 + (\Omega - t - 1)\binom{\Omega - 1}{t}\bigr) \le L \binom{\Omega - 1}{t}$. -/
theorem isDofOptimizedFeasible_iff_nat (K t L G Ω β : ℕ) :
    IsDofOptimizedFeasible K t L G Ω β ↔
      1 ≤ Ω ∧ 1 ≤ β ∧ t + 1 ≤ Ω ∧ Ω ≤ K ∧ β ≤ G ∧
        β * (1 + (Ω - t - 1) * (Ω - 1).choose t) ≤ L * (Ω - 1).choose t := by
  rw [isDofOptimizedFeasible_iff]
  constructor
  · rintro ⟨hΩ1, hβ1, hΩt, hΩK, hβG, hceil⟩
    have hcq_pos : (0 : ℚ) < ((Ω - 1).choose t : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ Ω - 1)
    have hle_q := (div_le_iff₀ hcq_pos).mp (Int.ceil_le.mp hceil)
    have hnat_q : ((β * (1 + (Ω - t - 1) * (Ω - 1).choose t) : ℕ) : ℚ) ≤
        ((L * (Ω - 1).choose t : ℕ) : ℚ) := by push_cast at hle_q ⊢; linarith
    exact ⟨hΩ1, hβ1, hΩt, hΩK, hβG, by exact_mod_cast hnat_q⟩
  · rintro ⟨hΩ1, hβ1, hΩt, hΩK, hβG, hnat⟩
    have hcq_pos : (0 : ℚ) < ((Ω - 1).choose t : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ Ω - 1)
    refine ⟨hΩ1, hβ1, hΩt, hΩK, hβG, Int.ceil_le.mpr ((div_le_iff₀ hcq_pos).mpr ?_)⟩
    have hnat_q : ((β * (1 + (Ω - t - 1) * (Ω - 1).choose t) : ℕ) : ℚ) ≤
        ((L * (Ω - 1).choose t : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hnat_q ⊢; linarith

/-- Finite set of all $(\Omega, \beta)$ pairs satisfying `IsDofOptimizedFeasible K t L G Ω β`. -/
def dofOptimizedFeasiblePoints (K t L G : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (t + 1) K ×ˢ Finset.Icc 1 G).filter fun p ↦
    p.2 * (1 + (p.1 - t - 1) * (p.1 - 1).choose t) ≤ L * (p.1 - 1).choose t

lemma dofOptimizedFeasiblePoints_def (K t L G : ℕ) :
    dofOptimizedFeasiblePoints K t L G =
      (Finset.Icc (t + 1) K ×ˢ Finset.Icc 1 G).filter fun p ↦
        p.2 * (1 + (p.1 - t - 1) * (p.1 - 1).choose t) ≤ L * (p.1 - 1).choose t := by rfl

attribute [local irreducible] dofOptimizedFeasiblePoints

@[simp]
theorem mem_dofOptimizedFeasiblePoints_iff {K t L G : ℕ} {p : ℕ × ℕ} :
    p ∈ dofOptimizedFeasiblePoints K t L G ↔ IsDofOptimizedFeasible K t L G p.1 p.2 := by
  rw [dofOptimizedFeasiblePoints_def, isDofOptimizedFeasible_iff_nat]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

/-- Under $K \ge t + 1$, every feasible operating point $(\Omega, \beta)$ of the proposed scheme
satisfies `IsDofOptimizedFeasible K t L G Ω β`. -/
theorem isDofOptimizedFeasible_of_isFeasibleOperatingPoint {K t L G Ω β : ℕ}
    (hKt : t + 1 ≤ K) (h : IsFeasibleOperatingPoint K t L G Ω β) :
    IsDofOptimizedFeasible K t L G Ω β := by
  rw [isFeasibleOperatingPoint_iff, isLinearlyDecodablePoint_iff,
    isDivisibleOperatingPoint_iff] at h
  rcases h with ⟨⟨hΩ1, hβ1, hΩt, _, hβG, hld⟩, ⟨_, hK_div, ht_div, _, _⟩⟩
  rw [isDofOptimizedFeasible_iff_nat]
  refine ⟨hΩ1, hβ1, hΩt, (omega_le_users_of_dvd hKt hΩt hK_div ht_div).2, hβG, ?_⟩
  set C : ℕ := (Ω - 1).choose t
  have hC : 1 ≤ C := Nat.choose_pos (by omega)
  calc
    β * (1 + (Ω - t - 1) * C) ≤ β * (C + (Ω - t - 1) * C) := Nat.mul_le_mul_left β (by omega)
    _ = ((1 + (Ω - t - 1)) * β) * C := by ring
    _ = ((Ω - t) * β) * C := by rw [show 1 + (Ω - t - 1) = Ω - t by omega]
    _ ≤ L * C := Nat.mul_le_mul_right C hld

/-- Under $K \ge t + 1$, the feasible operating-point set $\mathcal{B}$ of the proposed scheme is a
subset of `dofOptimizedFeasiblePoints K t L G`. -/
theorem feasibleOperatingPoints_subset_dofOptimized {K t L G : ℕ} (hKt : t + 1 ≤ K) :
    feasibleOperatingPoints K t L G ⊆ dofOptimizedFeasiblePoints K t L G := fun _ hp ↦
  mem_dofOptimizedFeasiblePoints_iff.mpr
    (isDofOptimizedFeasible_of_isFeasibleOperatingPoint hKt (mem_feasibleOperatingPoints_iff.mp hp))

/-- Universal baseline feasibility for the proposed scheme: whenever $1 \le G \le L$, $1 \le t$,
and $t + 1 \le K$, $(\Omega, \beta) = (t + 1, G)$ belongs to `feasibleOperatingPoints K t L G`. -/
theorem base_point_mem_feasibleOperatingPoints {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K) :
    (t + 1, G) ∈ feasibleOperatingPoints K t L G := by
  rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
    isLinearlyDecodablePoint_iff, isDivisibleOperatingPoint_iff, show t + 1 - t = 1 by omega]
  exact ⟨⟨by omega, hG, by omega, by omega, le_rfl, by simpa using hGL⟩,
    ⟨by omega, one_dvd K, one_dvd t, by simp; omega, by simpa using ht⟩⟩

/-- Universal baseline feasibility for the DoF-optimized MIMO-CC scheme: whenever $1 \le G \le L$
and $t + 1 \le K$, $(\Omega, \beta) = (t + 1, G)$ is in `dofOptimizedFeasiblePoints K t L G`. -/
theorem base_point_mem_dofOptimizedFeasiblePoints {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (hKt : t + 1 ≤ K) :
    (t + 1, G) ∈ dofOptimizedFeasiblePoints K t L G := by
  rw [mem_dofOptimizedFeasiblePoints_iff, isDofOptimizedFeasible_iff_nat]
  have hchoose : (t + 1 - 1).choose t = 1 := by rw [show t + 1 - 1 = t by omega, Nat.choose_self]
  rw [show t + 1 - t - 1 = 0 by omega, hchoose]
  exact ⟨by omega, hG, le_rfl, hKt, le_rfl, by omega⟩

/-! ### Maximum Achievable DoF and Worst-Case DoF Gap -/

/-- Maximum per-transmission DoF $\Omega^* \times \beta^* = \max_{(\Omega, \beta) \in \mathcal{B}}
\Omega \times \beta$ achievable by the proposed low-subpacketization MIMO coded caching scheme. -/
def proposedMaxDof (K t L G : ℕ) : ℕ :=
  (feasibleOperatingPoints K t L G).sup fun p ↦ p.1 * p.2

lemma proposedMaxDof_def (K t L G : ℕ) :
    proposedMaxDof K t L G = (feasibleOperatingPoints K t L G).sup fun p ↦ p.1 * p.2 := by rfl

/-- Maximum per-transmission DoF $\Omega_{\mathrm{opt}} \times \beta_{\mathrm{opt}}$ achievable by
the DoF-optimized MIMO coded caching baseline over `dofOptimizedFeasiblePoints K t L G`. -/
def dofOptimizedMaxDof (K t L G : ℕ) : ℕ :=
  (dofOptimizedFeasiblePoints K t L G).sup fun p ↦ p.1 * p.2

lemma dofOptimizedMaxDof_def (K t L G : ℕ) :
    dofOptimizedMaxDof K t L G = (dofOptimizedFeasiblePoints K t L G).sup fun p ↦ p.1 * p.2 := by
  rfl

attribute [local irreducible] proposedMaxDof dofOptimizedMaxDof

/-- Every feasible operating point $p \in \mathcal{B}$ achieves DoF at most
`proposedMaxDof K t L G`. -/
theorem le_proposedMaxDof {K t L G : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ feasibleOperatingPoints K t L G) : p.1 * p.2 ≤ proposedMaxDof K t L G := by
  rw [proposedMaxDof_def]; exact Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 * q.2) hp

/-- Every DoF-optimized feasible operating point $p$ achieves DoF at most
`dofOptimizedMaxDof K t L G`. -/
theorem le_dofOptimizedMaxDof {K t L G : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ dofOptimizedFeasiblePoints K t L G) : p.1 * p.2 ≤ dofOptimizedMaxDof K t L G := by
  rw [dofOptimizedMaxDof_def]; exact Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 * q.2) hp

private lemma exists_attained_and_sSup_of_nonempty {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    (∃ p ∈ s, p.1 * p.2 = s.sup (fun q ↦ q.1 * q.2) ∧ ∀ q ∈ s, q.1 * q.2 ≤ p.1 * p.2) ∧
    s.sup (fun q ↦ q.1 * q.2) = sSup ((fun q : ℕ × ℕ ↦ q.1 * q.2) '' (s : Set (ℕ × ℕ))) := by
  obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_sup s hs (fun q : ℕ × ℕ ↦ q.1 * q.2)
  have hmax : ∀ q ∈ s, q.1 * q.2 ≤ p.1 * p.2 := fun q hq ↦
    hp_eq ▸ Finset.le_sup (f := fun r : ℕ × ℕ ↦ r.1 * r.2) hq
  refine ⟨⟨p, hp, hp_eq.symm, hmax⟩, ?_⟩
  set img : Set ℕ := (fun q : ℕ × ℕ ↦ q.1 * q.2) '' (s : Set (ℕ × ℕ))
  have hbdd : BddAbove img := ⟨p.1 * p.2, by rintro _ ⟨q, hq, rfl⟩; exact hmax q hq⟩
  rw [hp_eq]
  refine le_antisymm (le_csSup hbdd ⟨p, hp, rfl⟩) (csSup_le ⟨p.1 * p.2, ⟨p, hp, rfl⟩⟩ ?_)
  rintro _ ⟨q, hq, rfl⟩; exact hmax q hq

/-- Attainment of `proposedMaxDof`: when $1 \le G \le L$, $1 \le t$, and $t + 1 \le K$, some
optimal feasible pair $(\Omega^*, \beta^*) \in \mathcal{B}$ attains `proposedMaxDof K t L G`. -/
theorem proposedMaxDof_attained {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K) :
    ∃ p ∈ feasibleOperatingPoints K t L G,
      p.1 * p.2 = proposedMaxDof K t L G ∧
        ∀ q ∈ feasibleOperatingPoints K t L G, q.1 * q.2 ≤ p.1 * p.2 := by
  rw [proposedMaxDof_def]
  exact (exists_attained_and_sSup_of_nonempty
    ⟨(t + 1, G), base_point_mem_feasibleOperatingPoints hG hGL ht hKt⟩).1

/-- Attainment of `dofOptimizedMaxDof`: when $1 \le G \le L$ and $t + 1 \le K$, some optimal pair
$(\Omega_{\mathrm{opt}}, \beta_{\mathrm{opt}})$ attains `dofOptimizedMaxDof K t L G`. -/
theorem dofOptimizedMaxDof_attained {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (hKt : t + 1 ≤ K) :
    ∃ p ∈ dofOptimizedFeasiblePoints K t L G,
      p.1 * p.2 = dofOptimizedMaxDof K t L G ∧
        ∀ q ∈ dofOptimizedFeasiblePoints K t L G, q.1 * q.2 ≤ p.1 * p.2 := by
  rw [dofOptimizedMaxDof_def]
  exact (exists_attained_and_sSup_of_nonempty
    ⟨(t + 1, G), base_point_mem_dofOptimizedFeasiblePoints hG hGL hKt⟩).1

/-- Agreement of `proposedMaxDof` with `sSup` of $\Omega \times \beta$ over $\mathcal{B}$. -/
theorem proposedMaxDof_eq_sSup {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K) :
    proposedMaxDof K t L G =
      sSup ((fun p : ℕ × ℕ ↦ p.1 * p.2) '' (feasibleOperatingPoints K t L G : Set (ℕ × ℕ))) := by
  rw [proposedMaxDof_def]
  exact (exists_attained_and_sSup_of_nonempty
    ⟨(t + 1, G), base_point_mem_feasibleOperatingPoints hG hGL ht hKt⟩).2

/-- Agreement of `dofOptimizedMaxDof` with `sSup` over the DoF-optimized feasible set. -/
theorem dofOptimizedMaxDof_eq_sSup {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (hKt : t + 1 ≤ K) :
    dofOptimizedMaxDof K t L G =
      sSup ((fun p : ℕ × ℕ ↦ p.1 * p.2) ''
        (dofOptimizedFeasiblePoints K t L G : Set (ℕ × ℕ))) := by
  rw [dofOptimizedMaxDof_def]
  exact (exists_attained_and_sSup_of_nonempty
    ⟨(t + 1, G), base_point_mem_dofOptimizedFeasiblePoints hG hGL hKt⟩).2

/-- Strictly positive rational ratios $\beta / \binom{\Omega - 1}{t}$ (for $\beta \ge 1$ and
$\Omega \ge t + 1$) have integer ceiling at least $1$. -/
theorem ceil_div_choose_pos {t Ω β : ℕ} (hβ : 1 ≤ β) (hΩ : t + 1 ≤ Ω) :
    (1 : ℤ) ≤ ⌈(β : ℚ) / ((Ω - 1).choose t : ℚ)⌉ := by
  have hβ_pos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (by omega : 0 < β)
  have hc_pos : (0 : ℚ) < ((Ω - 1).choose t : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : t ≤ Ω - 1)
  have hdiv_pos : (0 : ℚ) < (β : ℚ) / ((Ω - 1).choose t : ℚ) := div_pos hβ_pos hc_pos
  by_contra hlt
  linarith [Int.ceil_le.mp (by omega : ⌈(β : ℚ) / ((Ω - 1).choose t : ℚ)⌉ ≤ 0)]

/-- Any `IsDofOptimizedFeasible` operating point forces $1 \le L$, ensuring that $L - 1$ in
natural-number DoF upper bounds is never truncated. -/
theorem one_le_of_isDofOptimizedFeasible {K t L G Ω β : ℕ}
    (h : IsDofOptimizedFeasible K t L G Ω β) : 1 ≤ L := by
  rw [isDofOptimizedFeasible_iff] at h
  rcases h with ⟨_, hβ, hΩt, _, _, hceil⟩
  have hpos := ceil_div_choose_pos hβ hΩt
  have hprod_nonneg : (0 : ℤ) ≤ (β : ℤ) * ((Ω - t - 1 : ℕ) : ℤ) := by positivity
  omega

/-- Relaxed linear-decodability bound: every `IsDofOptimizedFeasible` pair $(\Omega, \beta)$
satisfies $\beta(\Omega - t - 1) \le L - 1$. -/
theorem mul_sub_le_pred_of_isDofOptimizedFeasible {K t L G Ω β : ℕ}
    (h : IsDofOptimizedFeasible K t L G Ω β) : β * (Ω - t - 1) ≤ L - 1 := by
  have hL : 1 ≤ L := one_le_of_isDofOptimizedFeasible h
  rw [isDofOptimizedFeasible_iff] at h
  rcases h with ⟨_, hβ, hΩt, _, _, hceil⟩
  have hle_z := le_trans (ceil_div_choose_pos hβ hΩt) hceil
  have hcast : ((β * (Ω - t - 1) : ℕ) : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one]; linarith
  exact_mod_cast hcast

/-- Per-point DoF upper bound for the DoF-optimized baseline: if $(\Omega, \beta)$ satisfies
`IsDofOptimizedFeasible K t L G Ω β`, then
$\Omega \beta \le L - 1 + \beta(t + 1) \le L - 1 + Gt + G$. -/
theorem dof_le_of_isDofOptimizedFeasible {K t L G Ω β : ℕ}
    (h : IsDofOptimizedFeasible K t L G Ω β) :
    Ω * β ≤ L - 1 + β * (t + 1) ∧ Ω * β ≤ L - 1 + G * t + G := by
  have hmul := mul_sub_le_pred_of_isDofOptimizedFeasible h
  rw [isDofOptimizedFeasible_iff] at h
  rcases h with ⟨_, _, hΩt, _, hβG, _⟩
  have hfirst : Ω * β ≤ L - 1 + β * (t + 1) := by
    calc
      Ω * β = ((Ω - t - 1) + (t + 1)) * β := by rw [show (Ω - t - 1) + (t + 1) = Ω by omega]
      _ = β * (Ω - t - 1) + β * (t + 1) := by ring
      _ ≤ (L - 1) + β * (t + 1) := Nat.add_le_add_right hmul (β * (t + 1))
  have hβ_le : β * (t + 1) ≤ G * t + G := by
    calc
      β * (t + 1) ≤ G * (t + 1) := Nat.mul_le_mul_right (t + 1) hβG
      _ = G * t + G := by ring
  exact ⟨hfirst, by omega⟩

/-- Global upper bound `dofOptimizedMaxDof K t L G ≤ L - 1 + G * t + G`. -/
theorem dofOptimizedMaxDof_le_bound (K t L G : ℕ) :
    dofOptimizedMaxDof K t L G ≤ L - 1 + G * t + G := by
  rw [dofOptimizedMaxDof_def]
  exact Finset.sup_le fun p hp ↦
    (dof_le_of_isDofOptimizedFeasible (mem_dofOptimizedFeasiblePoints_iff.mp hp)).2

/-- Baseline lower bound $G t + G \le \mathrm{proposedMaxDof}\;K\;t\;L\;G$ when $1 \le G \le L$,
$1 \le t$, and $t + 1 \le K$. -/
theorem proposedMaxDof_ge_base {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K) :
    G * t + G ≤ proposedMaxDof K t L G := by
  have hle := le_proposedMaxDof (base_point_mem_feasibleOperatingPoints hG hGL ht hKt)
  dsimp only at hle; linarith

/-- Worst-case DoF gap bound on maximum achievable DoF values: whenever $1 \le G \le L$,
$1 \le t$, and $t + 1 \le K$, `proposedMaxDof` is at most `dofOptimizedMaxDof` and their difference
is at most $L - 1$. -/
theorem dof_gap_le {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K) :
    proposedMaxDof K t L G ≤ dofOptimizedMaxDof K t L G ∧
      (dofOptimizedMaxDof K t L G : ℤ) - (proposedMaxDof K t L G : ℤ) ≤ (L : ℤ) - 1 := by
  have hmono : proposedMaxDof K t L G ≤ dofOptimizedMaxDof K t L G := by
    rw [proposedMaxDof_def, dofOptimizedMaxDof_def]
    exact Finset.sup_mono (feasibleOperatingPoints_subset_dofOptimized hKt)
  have hub := dofOptimizedMaxDof_le_bound K t L G
  have hlb := proposedMaxDof_ge_base hG hGL ht hKt
  have hL : 1 ≤ L := le_trans hG hGL
  exact ⟨hmono, by omega⟩

/-- Worst-case DoF gap bound on arbitrary DoF-maximizing operating points
$(\Omega_{\mathrm{opt}}, \beta_{\mathrm{opt}})$ of the DoF-optimized MIMO-CC baseline and
$(\Omega^*, \beta^*) \in \mathcal{B}$ of the proposed scheme:
$\Omega_{\mathrm{opt}} \times \beta_{\mathrm{opt}} - \Omega^* \times \beta^* \le L - 1$. -/
theorem dof_gap_maximizers_le {K t L G Ω_opt β_opt Ω_star β_star : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K)
    (hopt_mem : (Ω_opt, β_opt) ∈ dofOptimizedFeasiblePoints K t L G)
    (hopt_max : ∀ p ∈ dofOptimizedFeasiblePoints K t L G, p.1 * p.2 ≤ Ω_opt * β_opt)
    (hstar_mem : (Ω_star, β_star) ∈ feasibleOperatingPoints K t L G)
    (hstar_max : ∀ p ∈ feasibleOperatingPoints K t L G, p.1 * p.2 ≤ Ω_star * β_star) :
    (Ω_opt : ℤ) * (β_opt : ℤ) - (Ω_star : ℤ) * (β_star : ℤ) ≤ (L : ℤ) - 1 := by
  have hopt_eq : Ω_opt * β_opt = dofOptimizedMaxDof K t L G := by
    rw [dofOptimizedMaxDof_def]
    exact le_antisymm (Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 * q.2) hopt_mem)
      (Finset.sup_le hopt_max)
  have hstar_eq : Ω_star * β_star = proposedMaxDof K t L G := by
    rw [proposedMaxDof_def]
    exact le_antisymm (Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 * q.2) hstar_mem)
      (Finset.sup_le hstar_max)
  have hopt_z : (Ω_opt : ℤ) * (β_opt : ℤ) = (dofOptimizedMaxDof K t L G : ℤ) := by
    exact_mod_cast hopt_eq
  have hstar_z : (Ω_star : ℤ) * (β_star : ℤ) = (proposedMaxDof K t L G : ℤ) := by
    exact_mod_cast hstar_eq
  linarith [(dof_gap_le hG hGL ht hKt).2]

/-! ### Coprime Regime, Tightness of the $L - 1$ Bound, and Numerical Benchmarks -/

/-- In the coprime regime $\gcd(K, t) = 1$, every feasible operating point $(\Omega, \beta) \in
\mathcal{B}$ has $\Omega - t = 1$, forcing $\Omega = t + 1$. -/
theorem omega_eq_of_coprime {K t L G Ω β : ℕ} (hcop : Nat.Coprime K t)
    (hmem : (Ω, β) ∈ feasibleOperatingPoints K t L G) : Ω = t + 1 := by
  rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
    isDivisibleOperatingPoint_iff] at hmem
  rcases hmem with ⟨_, hΩt, hK_div, ht_div, _, _⟩
  have hsub_eq := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hK_div ht_div)
  omega

/-- When $\gcd(K, t) = 1$ with $1 \le G \le L$, $1 \le t$, and $t + 1 \le K$, the maximum
achievable DoF of the proposed scheme equals $(t + 1) G$. -/
theorem proposedMaxDof_eq_of_coprime {K t L G : ℕ}
    (hG : 1 ≤ G) (hGL : G ≤ L) (ht : 1 ≤ t) (hKt : t + 1 ≤ K) (hcop : Nat.Coprime K t) :
    proposedMaxDof K t L G = (t + 1) * G := by
  apply le_antisymm
  · rw [proposedMaxDof_def]
    refine Finset.sup_le fun p hp ↦ ?_
    have hΩ : p.1 = t + 1 := omega_eq_of_coprime hcop hp
    rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
      isLinearlyDecodablePoint_iff] at hp
    exact hΩ ▸ Nat.mul_le_mul_left (t + 1) hp.1.2.2.2.2.1
  · linarith [proposedMaxDof_ge_base hG hGL ht hKt]

/-- Tightness witness $(K, t, L, G) = (80, 3, 13, 6)$ ($\gamma = 0.0375$): the proposed scheme
achieves maximum DoF $4 \times 6 = 24$, the DoF-optimized baseline achieves $6 \times 6 = 36$, and
the DoF gap equals $36 - 24 = 12 = L - 1$. -/
theorem dof_gap_tight_witness :
    (4, 6) ∈ feasibleOperatingPoints 80 3 13 6 ∧
      (6, 6) ∈ dofOptimizedFeasiblePoints 80 3 13 6 ∧
      proposedMaxDof 80 3 13 6 = 24 ∧
      dofOptimizedMaxDof 80 3 13 6 = 36 ∧
      (dofOptimizedMaxDof 80 3 13 6 : ℤ) - (proposedMaxDof 80 3 13 6 : ℤ) = (13 : ℤ) - 1 := by
  have hmem_opt : (6, 6) ∈ dofOptimizedFeasiblePoints 80 3 13 6 := by
    rw [mem_dofOptimizedFeasiblePoints_iff, isDofOptimizedFeasible_iff_nat]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hprop_max : proposedMaxDof 80 3 13 6 = 24 := by
    have hcop : Nat.Coprime 80 3 := by norm_num
    rw [proposedMaxDof_eq_of_coprime (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcop]
  have hopt_max : dofOptimizedMaxDof 80 3 13 6 = 36 :=
    le_antisymm (le_trans (dofOptimizedMaxDof_le_bound 80 3 13 6) (by norm_num))
      (le_trans (by norm_num : 36 ≤ (6, 6).1 * (6, 6).2) (le_dofOptimizedMaxDof hmem_opt))
  refine ⟨base_point_mem_feasibleOperatingPoints (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hmem_opt, hprop_max, hopt_max, ?_⟩
  rw [hopt_max, hprop_max]; norm_num

private lemma mem_and_metrics_24_12 {Ω β d Θ : ℕ}
    (h1 : 13 ≤ Ω ∧ Ω ≤ 25 ∧ 1 ≤ β ∧ β ≤ 2 ∧ (Ω - 12) * β ≤ 13)
    (h2 : (Ω - 12) ∣ 24 ∧ (Ω - 12) ∣ 12 ∧ 1 ≤ 24 / (Ω - 12) ∧ 1 ≤ 12 / (Ω - 12))
    (hd : Ω * β = d) (hΘ : β * (24 / (Ω - 12)).choose (12 / (Ω - 12)) = Θ) :
    (Ω, β) ∈ feasibleOperatingPoints 24 12 13 2 ∧
      perTransmissionDoF Ω β = d ∧ proposedSubpacketization 24 12 Ω β = Θ := by
  refine ⟨?_, perTransmissionDoF_apply Ω β ▸ hd, proposedSubpacketization_def 24 12 Ω β ▸ hΘ⟩
  rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
    isLinearlyDecodablePoint_iff, isDivisibleOperatingPoint_iff]
  exact ⟨⟨by omega, h1.2.2.1, h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2⟩,
    ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩⟩

/-- Verification of all nine low-subpacketization operating points $(\Omega, \beta)$ and their
exact $(\mathrm{DoF}, \Theta)$ pairs for $(K, t, L, G) = (24, 12, 13, 2)$ ($\gamma = 0.5$):
$(14, 1) \mapsto (14, 924)$, $(15, 1) \mapsto (15, 70)$, $(16, 1) \mapsto (16, 20)$,
$(18, 1) \mapsto (18, 6)$, $(24, 1) \mapsto (24, 2)$, $(14, 2) \mapsto (28, 1848)$,
$(15, 2) \mapsto (30, 140)$, $(16, 2) \mapsto (32, 40)$, and $(18, 2) \mapsto (36, 12)$. -/
theorem dof_comparison_table_points :
    ∀ e ∈ ([(14, 1, 14, 924), (15, 1, 15, 70), (16, 1, 16, 20), (18, 1, 18, 6), (24, 1, 24, 2),
        (14, 2, 28, 1848), (15, 2, 30, 140), (16, 2, 32, 40), (18, 2, 36, 12)] :
        List (ℕ × ℕ × ℕ × ℕ)),
      (e.1, e.2.1) ∈ feasibleOperatingPoints 24 12 13 2 ∧
        perTransmissionDoF e.1 e.2.1 = e.2.2.1 ∧
        proposedSubpacketization 24 12 e.1 e.2.1 = e.2.2.2 := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_and_metrics_24_12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial])

/-- Infeasibility of $(\Omega, \beta) = (24, 2)$ on $(K, t, L, G) = (24, 12, 13, 2)$, since
$(\Omega - t)\beta = 24 > 13 = L$. -/
theorem not_mem_feasibleOperatingPoints_twenty_four_two :
    (24, 2) ∉ feasibleOperatingPoints 24 12 13 2 := by
  rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff, isLinearlyDecodablePoint_iff]
  omega

/-- Maximum achievable DoF comparison for $(K, t, L, G) = (24, 12, 13, 2)$: the proposed scheme is
capped at $\mathrm{DoF} = 36$ at $(18, 2)$, whereas the DoF-optimized baseline achieves
$\mathrm{DoF} = 38$ at $(19, 2)$, yielding a DoF gap of $2 < L - 1 = 12$. -/
theorem dof_comparison_max_dof_gap :
    (18, 2) ∈ feasibleOperatingPoints 24 12 13 2 ∧
      (19, 2) ∈ dofOptimizedFeasiblePoints 24 12 13 2 ∧
      proposedMaxDof 24 12 13 2 = 36 ∧
      dofOptimizedMaxDof 24 12 13 2 = 38 ∧
      (dofOptimizedMaxDof 24 12 13 2 : ℤ) - (proposedMaxDof 24 12 13 2 : ℤ) = 2 := by
  have hmem_prop : (18, 2) ∈ feasibleOperatingPoints 24 12 13 2 :=
    (mem_and_metrics_24_12 (by norm_num) (by norm_num) (rfl : 18 * 2 = 36)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial] :
        2 * (24 / (18 - 12)).choose (12 / (18 - 12)) = 12)).1
  have hmem_opt : (19, 2) ∈ dofOptimizedFeasiblePoints 24 12 13 2 := by
    rw [mem_dofOptimizedFeasiblePoints_iff, isDofOptimizedFeasible_iff_nat]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  have hprop_max : proposedMaxDof 24 12 13 2 = 36 := by
    refine le_antisymm ?_ (le_trans (by norm_num : 36 ≤ (18, 2).1 * (18, 2).2)
      (le_proposedMaxDof hmem_prop))
    rw [proposedMaxDof_def]
    refine Finset.sup_le fun p hp ↦ ?_
    rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
      isLinearlyDecodablePoint_iff, isDivisibleOperatingPoint_iff] at hp
    rcases hp with ⟨⟨_, _, hΩt, _, hβG, hld⟩, ⟨_, hK_div, ht_div, _, _⟩⟩
    rcases eq_or_lt_of_le (omega_le_users_of_dvd (by norm_num) hΩt hK_div ht_div).2 with
      hΩ24 | hΩlt
    · rw [hΩ24] at hld ⊢; omega
    · rcases ht_div with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by nlinarith [show 1 ≤ p.1 - 12 by omega, show p.1 - 12 < 12 by omega]
      have hΔ6 : p.1 - 12 ≤ 6 := by nlinarith
      exact Nat.mul_le_mul (by omega : p.1 ≤ 18) hβG
  have hopt_max : dofOptimizedMaxDof 24 12 13 2 = 38 :=
    le_antisymm (le_trans (dofOptimizedMaxDof_le_bound 24 12 13 2) (by norm_num))
      (le_trans (by norm_num : 38 ≤ (19, 2).1 * (19, 2).2) (le_dofOptimizedMaxDof hmem_opt))
  refine ⟨hmem_prop, hmem_opt, hprop_max, hopt_max, ?_⟩
  rw [hopt_max, hprop_max]; norm_num

/-- Vanishing DoF-gap witness: on $(K, t, L, G) = (24, 12, 12, 2)$, both the proposed scheme and
the DoF-optimized baseline achieve maximum DoF $36$ at $(18, 2)$, so the DoF gap is $0$. -/
theorem dof_gap_eq_zero_benchmark :
    proposedMaxDof 24 12 12 2 = 36 ∧
      dofOptimizedMaxDof 24 12 12 2 = 36 ∧
      (dofOptimizedMaxDof 24 12 12 2 : ℤ) - (proposedMaxDof 24 12 12 2 : ℤ) = 0 := by
  have hmem18 : (18, 2) ∈ feasibleOperatingPoints 24 12 12 2 := by
    rw [mem_feasibleOperatingPoints_iff, isFeasibleOperatingPoint_iff,
      isLinearlyDecodablePoint_iff, isDivisibleOperatingPoint_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, ?_, ?_, by norm_num, by norm_num⟩⟩ <;> norm_num
  have hopt_le : dofOptimizedMaxDof 24 12 12 2 ≤ 36 := by
    rw [dofOptimizedMaxDof_def]
    refine Finset.sup_le fun p hp ↦ ?_
    rw [mem_dofOptimizedFeasiblePoints_iff] at hp
    have hmul := mul_sub_le_pred_of_isDofOptimizedFeasible hp
    rw [isDofOptimizedFeasible_iff] at hp
    rcases hp with ⟨_, hβ1, hΩt, hΩK, hβG, _⟩
    rcases (by omega : p.2 = 1 ∨ p.2 = 2) with h1 | h2 <;> [rw [h1]; rw [h2] at hmul ⊢] <;> omega
  have hprop_ge : 36 ≤ proposedMaxDof 24 12 12 2 :=
    le_trans (by norm_num : 36 ≤ (18, 2).1 * (18, 2).2) (le_proposedMaxDof hmem18)
  have hmono := (dof_gap_le (K := 24) (t := 12) (L := 12) (G := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hprop_eq := le_antisymm (le_trans hmono hopt_le) hprop_ge
  have hopt_eq := le_antisymm hopt_le (le_trans hprop_ge hmono)
  refine ⟨hprop_eq, hopt_eq, ?_⟩
  rw [hopt_eq, hprop_eq]; norm_num

/-- Exact verification of Table II baseline subpacketization levels
`dofOptimizedSubpacketization 24 12 Ω β` (Section IV, `tab:theta_dof_low_vs_legacy`) across all
nine operating points $(\Omega, \beta)$ on $(K, t, L, G) = (24, 12, 13, 2)$:
$(14, 1) \mapsto 29\,745\,716$, $(15, 1) \mapsto 148\,728\,580$,
$(16, 1) \mapsto 446\,185\,740$, $(18, 1) \mapsto 1\,249\,320\,072$,
$(24, 1) \mapsto 2\,704\,156$, $(14, 2) \mapsto 59\,491\,432$,
$(15, 2) \mapsto 297\,457\,160$, $(16, 2) \mapsto 892\,371\,480$, and
$(18, 2) \mapsto 2\,498\,640\,144$, together with strict order-of-magnitude reduction against the
proposed scheme. -/
theorem dof_comparison_table_baseline_subpacketization :
    ∀ e ∈ ([(14, 1, 924, 29745716), (15, 1, 70, 148728580), (16, 1, 20, 446185740),
        (18, 1, 6, 1249320072), (24, 1, 2, 2704156), (14, 2, 1848, 59491432),
        (15, 2, 140, 297457160), (16, 2, 40, 892371480), (18, 2, 12, 2498640144)] :
        List (ℕ × ℕ × ℕ × ℕ)),
      proposedSubpacketization 24 12 e.1 e.2.1 = e.2.2.1 ∧
        dofOptimizedSubpacketization 24 12 e.1 e.2.1 = e.2.2.2 ∧
        e.2.2.1 * 1000 < e.2.2.2 := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num [proposedSubpacketization_def, Nat.choose_eq_descFactorial_div_factorial],
      by norm_num [dofOptimizedSubpacketization_def, Nat.choose_eq_descFactorial_div_factorial],
      by norm_num⟩

end Papers.arxiv_2606_01353
