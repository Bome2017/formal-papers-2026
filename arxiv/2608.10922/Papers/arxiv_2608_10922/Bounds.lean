module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.LPPolynomial
public import Papers.arxiv_2608_10922.UnitaryEnumerators
public import Papers.arxiv_2608_10922.Witness

/-!
# Singleton-Like and Linear Programming Bounds for Pure Disjoint $(r,\delta)$-qLRCs

This module formalizes Section V (*Singleton-like bound for pure disjoint qLRCs*) and
Section VI (*Linear Programming Bound*) of `arXiv:2608.10922v1`:

1. **Definition 4**: Purity for a disjoint $(r,\delta)$-qLRC with distance
   $d$ (`Papers.arxiv_2608_10922.IsPureDisjointQLRC`), requiring
   $A_{\boldsymbol{i}}^{\mathrm{SL}} = 0$ for all
   $\boldsymbol{i} \in \mathcal{T}_{d,\delta} \setminus \{\mathbf{0}\}$.
2. **Theorem 4 (`\label{thm:puresing}`, Equation (5) `\label{eq:singbound}`)**: The Singleton-like
   bound
   $$K \le q^{n - 2(d-1) - 2\lfloor \frac{n-(d-1)}{N}\rfloor(\delta-1)}$$
   for pure disjoint $(r,\delta)$-qLRCs (`pure_disjoint_singleton_bound`,
   `pure_disjoint_singleton_bound_of_locality`, and the direct operational-LRC formulation
   `pure_disjoint_singleton_bound_of_isDisjointQuantumLRC`).
3. **Theorem 5**: The general Delsarte/Ashikhmin–Litsyn linear programming
   upper bound
   $$K \le \frac{1}{q^n} \frac{f(\mathbf{0})}{f_{\mathbf{0}}}$$
   for pure disjoint $(r,\delta)$-qLRCs (`lp_upper_bound` and
   `lp_upper_bound_of_isDisjointQuantumLRC`).
4. **Theorem 6 (`\label{thm:sing1}`, Equation (9) `\label{lpbound}`)**: The LP-based
   Singleton-like bound for pure disjoint $(r,\delta)$-qLRCs (`lp_singleton_bound`,
   `lp_singleton_bound_rpow`, `lp_singleton_bound_of_isDisjointQuantumLRC`, and
   `lp_singleton_bound_rpow_of_isDisjointQuantumLRC`).
5. **Non-degenerate intended-domain witness**: The explicit $[[4,2,2]]_2^{\otimes 2}$ code
   projector `fourQubitCodeTensorProjector` ($q = 2, s = 2, N = 4, r = 3, \delta = 2, d = 2,
   K = 16$) jointly satisfying `IsCodeProjector`, `IsDisjointQuantumLRC`, exact distance $d = 2$
   (not $d \ge 3$), `HasLocalDistanceAtLeast`, `IsPureDisjointQLRC`, nonempty
   $\mathcal{T}_{2,2} \setminus \{\mathbf{0}\}$, and exact tightness $K = 16 = 2^4$ in both
   Theorem 4 and Theorem 6 (`exists_nontrivial_pure_disjoint_qlrc_witness`).
-/

public section

namespace Papers.arxiv_2608_10922

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Finset Matrix

/-! ### 1. Pure disjoint $(r,\delta)$-qLRCs and unitary enumerator evaluation (Section V) -/

/-- **Definition 4 (`\label{def:pure}`, Pure disjoint $(r,\delta)$-qLRC)**:
a disjoint $(r,\delta)$-qLRC with projector $P$ and distance $d$ is pure if
$A_{\boldsymbol{i}}^{\mathrm{SL}} = 0$ for all
$\boldsymbol{i} \in \mathcal{T}_{d,\delta} \setminus \{\mathbf{0}\}$. -/
def IsPureDisjointQLRC {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (d δ : ℕ) : Prop :=
  ∀ i ∈ correctablePatterns s N d δ, i ≠ 0 → slWeightEnumeratorA P i = 0

/-- Definitional expansion of `IsPureDisjointQLRC`. -/
theorem isPureDisjointQLRC_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (d δ : ℕ) :
    IsPureDisjointQLRC P d δ ↔
      ∀ i ∈ correctablePatterns s N d δ, i ≠ 0 → slWeightEnumeratorA P i = 0 := by rfl

/-- Evaluation of $A_{\boldsymbol{j}}^{\mathrm{U}}$ on a correctable pattern
$\boldsymbol{j} \in \mathcal{T}_{d,\delta}$ for a pure code (Section V, lines 822–834):
$A_{\boldsymbol{j}}^{\mathrm{U}} =
q^{-\sum_{\ell=1}^s j_\ell} c(\mathbf{0}, \boldsymbol{j}) K^2$. -/
theorem unitaryWeightEnumeratorA_eq_of_isPureDisjointQLRC {s N q K d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hpure : IsPureDisjointQLRC P d δ)
    {j : Fin s → Fin (N + 1)} (hj : j ∈ correctablePatterns s N d δ) :
    unitaryWeightEnumeratorA P j =
      ((q : ℝ) ^ (∑ ℓ : Fin s, (j ℓ).1))⁻¹ *
        ((enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2) := by
  rw [unitaryWeightEnumeratorA_eq_sum_sl]
  congr 1
  rw [sum_eq_single 0]
  · rw [slWeightEnumeratorA_zero hP]
  · intro k hk hk0
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [hpure k (mem_correctablePatterns_of_le hk hj) hk0, mul_zero]
  · intro h0
    exfalso
    exact h0 (mem_filter.mpr ⟨mem_univ 0, fun _ ↦ Nat.zero_le _⟩)

/-- Positivity lower bound on $A_{N - \boldsymbol{j}}^{\mathrm{U}}$ from keeping the
$\boldsymbol{k} = \mathbf{0}$ term in Corollary 1 (Section V, lines 835–837):
$$A_{N - \boldsymbol{j}}^{\mathrm{U}} \ge q^{-\sum_{\ell=1}^s (N - j_\ell)}
c(\mathbf{0}, \boldsymbol{j}) K^2.$$ -/
theorem le_unitaryWeightEnumeratorA_complementProfile {s N q K : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (j : Fin s → Fin (N + 1)) :
    ((q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1))⁻¹ *
        ((enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2) ≤
      unitaryWeightEnumeratorA P (complementProfile j) := by
  have hP' := (isCodeProjector_def P K).mp hP
  rw [unitaryWeightEnumeratorA_eq_sum_sl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h0_mem : (0 : Fin s → Fin (N + 1)) ∈
      univ.filter (fun k : Fin s → Fin (N + 1) ↦ k ≤ complementProfile j) :=
    mem_filter.mpr ⟨mem_univ 0, fun _ ↦ Nat.zero_le _⟩
  calc (enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2
      = (enumBinomCoeff 0 (complementProfile j) : ℝ) * slWeightEnumeratorA P 0 := by
        rw [enumBinomCoeff_zero_complementProfile, slWeightEnumeratorA_zero hP]
    _ ≤ ∑ k ∈ univ.filter (fun k : Fin s → Fin (N + 1) ↦ k ≤ complementProfile j),
          (enumBinomCoeff k (complementProfile j) : ℝ) * slWeightEnumeratorA P k :=
        single_le_sum
          (f := fun k ↦ (enumBinomCoeff k (complementProfile j) : ℝ) * slWeightEnumeratorA P k)
          (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (slWeightEnumeratorA_nonneg hP'.1 k)) h0_mem

/-- General erasure-profile dimension bound for a pure disjoint $(r,\delta)$-qLRC
(Section V, lines 815–839): for every correctable pattern
$\boldsymbol{j} \in \mathcal{T}_{d,\delta}$ of total weight $m = \sum_{\ell=1}^s j_\ell$,
$$K \le q^{sN - 2m}.$$ -/
theorem code_dim_le_zpow_of_mem_correctablePatterns {s N q K d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    (hpure : IsPureDisjointQLRC P d δ)
    {j : Fin s → Fin (N + 1)} (hj : j ∈ correctablePatterns s N d δ) :
    (K : ℝ) ≤ (q : ℝ) ^ (((s * N : ℕ) : ℤ) - 2 * ((∑ ℓ : Fin s, (j ℓ).1 : ℕ) : ℤ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  by_cases hK : K = 0
  · subst hK
    simp only [Nat.cast_zero]
    exact zpow_nonneg hq_pos.le _
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hc_pos : (0 : ℝ) < (enumBinomCoeff 0 j : ℝ) :=
      Nat.cast_pos.mpr (enumBinomCoeff_zero_pos j)
    have heq := unitaryWeightEnumeratorA_eq_mul_A_complementProfile_of_mem_correctablePatterns
      hP hglob hloc hj
    have hA := unitaryWeightEnumeratorA_eq_of_isPureDisjointQLRC hP hpure hj
    have hAc := le_unitaryWeightEnumeratorA_complementProfile hP j
    have hineq :
        (K : ℝ) * (((q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1))⁻¹ *
          ((enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2)) ≤
        ((q : ℝ) ^ (∑ ℓ : Fin s, (j ℓ).1))⁻¹ *
          ((enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2) := by
      calc (K : ℝ) * (((q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1))⁻¹ *
              ((enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2))
          ≤ (K : ℝ) * unitaryWeightEnumeratorA P (complementProfile j) :=
            mul_le_mul_of_nonneg_left hAc hK_pos.le
        _ = unitaryWeightEnumeratorA P j := heq.symm
        _ = ((q : ℝ) ^ (∑ ℓ : Fin s, (j ℓ).1))⁻¹ *
              ((enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2) := hA
    have hfactor_pos : (0 : ℝ) < (enumBinomCoeff 0 j : ℝ) * (K : ℝ) ^ 2 := by positivity
    have hineq2 :
        (K : ℝ) * ((q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1))⁻¹ ≤
          ((q : ℝ) ^ (∑ ℓ : Fin s, (j ℓ).1))⁻¹ :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using hineq) hfactor_pos
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1) :=
      pow_pos hq_pos _
    have hineq3 :
        (K : ℝ) ≤
          (q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1) *
            ((q : ℝ) ^ (∑ ℓ : Fin s, (j ℓ).1))⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hineq2 hpow_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at hmul
      linarith
    have hsum_compl :
        (∑ ℓ : Fin s, (complementProfile j ℓ).1) + ∑ ℓ : Fin s, (j ℓ).1 = s * N := by
      rw [← sum_add_distrib]
      have hterm (ℓ : Fin s) : (complementProfile j ℓ).1 + (j ℓ).1 = N := by
        rw [complementProfile_coe]
        exact Nat.sub_add_cancel (Nat.lt_succ_iff.mp (j ℓ).2)
      simp_rw [hterm]
      simp
    have hzpow :
        (q : ℝ) ^ (∑ ℓ : Fin s, (complementProfile j ℓ).1) *
            ((q : ℝ) ^ (∑ ℓ : Fin s, (j ℓ).1))⁻¹ =
          (q : ℝ) ^ (((s * N : ℕ) : ℤ) - 2 * ((∑ ℓ : Fin s, (j ℓ).1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast (q : ℝ) (∑ ℓ : Fin s, (complementProfile j ℓ).1),
        ← zpow_natCast (q : ℝ) (∑ ℓ : Fin s, (j ℓ).1), ← div_eq_mul_inv,
        ← zpow_sub₀ hq_pos.ne']
      congr 1
      omega
    exact hineq3.trans_eq hzpow

/-! ### 2. Extremal erasure profile and Theorem 4 -/

/-- Any total weight $M \le |S| N$ can be distributed across the blocks in $S \subseteq [s]$
with at most $N$ erasures per block and $0$ erasures outside $S$. -/
theorem exists_profile_on_finset_sum_eq {s N : ℕ} (S : Finset (Fin s)) :
    ∀ {M : ℕ}, M ≤ S.card * N →
      ∃ g : Fin s → Fin (N + 1),
        (∀ ℓ ∉ S, g ℓ = 0) ∧ (∑ ℓ ∈ S, (g ℓ).1) = M := by
  induction S using Finset.induction_on with
  | empty =>
    intro M hM
    simp only [card_empty, zero_mul, Nat.le_zero] at hM
    subst hM
    exact ⟨0, fun _ _ ↦ rfl, by simp⟩
  | @insert a S ha ih =>
    intro M hM
    rw [card_insert_of_notMem ha, add_mul, one_mul] at hM
    let ma := min N M
    have hma_le_N : ma ≤ N := Nat.min_le_left N M
    have hma_le_M : ma ≤ M := Nat.min_le_right N M
    have hrem : M - ma ≤ S.card * N := by omega
    obtain ⟨g₀, hg₀_out, hg₀_sum⟩ := ih hrem
    let g : Fin s → Fin (N + 1) :=
      Function.update g₀ a ⟨ma, Nat.lt_succ_of_le hma_le_N⟩
    refine ⟨g, fun ℓ hℓ ↦ ?_, ?_⟩
    · rw [mem_insert, not_or] at hℓ
      dsimp [g]
      rw [Function.update_of_ne hℓ.1]
      exact hg₀_out ℓ hℓ.2
    · rw [sum_insert ha]
      have hga : (g a).1 = ma := by simp [g]
      have hsumS : (∑ ℓ ∈ S, (g ℓ).1) = ∑ ℓ ∈ S, (g₀ ℓ).1 :=
        sum_congr rfl fun ℓ hℓ ↦ by
          have hne : ℓ ≠ a := fun h ↦ ha (h ▸ hℓ)
          simp [g, Function.update_of_ne hne]
      rw [hga, hsumS, hg₀_sum]
      omega

/-- Construction of the blockwise erasure profile $\boldsymbol{j} \in \mathcal{T}_{d,\delta}$ in the
proof of Theorem 4 (`\label{thm:puresing}`, lines 800–814): setting
$f = \lfloor \frac{sN - (d-1)}{N} \rfloor$, there exists $\boldsymbol{j} \in \mathcal{T}_{d,\delta}$
with $j_\ell = \delta - 1$ on $f$ blocks and $\sum_{\ell > f} j_\ell = d - 1$, so that
$\sum_{\ell=1}^s j_\ell = f(\delta - 1) + (d - 1)$. -/
theorem exists_correctablePattern_sum_eq {s N d δ : ℕ}
    (hN : 0 < N) (hδ1 : 1 ≤ δ) (hδN : δ ≤ N + 1)
    (hd1 : 1 ≤ d) (hdn : d ≤ s * N + 1) :
    ∃ j ∈ correctablePatterns s N d δ,
      (∑ ℓ : Fin s, (j ℓ).1) = ((s * N - (d - 1)) / N) * (δ - 1) + (d - 1) := by
  set f := (s * N - (d - 1)) / N
  have hf_mul : f * N ≤ s * N - (d - 1) := Nat.div_mul_le_self (s * N - (d - 1)) N
  have hf_le_s : f ≤ s := by
    have h1 : f * N ≤ s * N := hf_mul.trans (Nat.sub_le _ _)
    exact (Nat.mul_le_mul_right_iff hN).mp h1
  let S : Finset (Fin s) := univ.filter (fun ℓ : Fin s ↦ ℓ.1 < f)
  have hS_card : S.card = f := by
    have hbij : S.card = (range f).card := by
      refine card_bij (fun ℓ _ ↦ ℓ.1) (fun ℓ hℓ ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · simp only [S, mem_filter, mem_univ, true_and] at hℓ
        exact mem_range.mpr hℓ
      · rw [mem_range] at hm
        exact ⟨⟨m, hm.trans_le hf_le_s⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
    rw [hbij, card_range]
  have hSc_card : Sᶜ.card = s - f := by
    rw [card_compl, Fintype.card_fin, hS_card]
  have hd_le_Sc : d - 1 ≤ Sᶜ.card * N := by
    rw [hSc_card, Nat.sub_mul]
    omega
  obtain ⟨g, _hg_out, hg_sum⟩ := exists_profile_on_finset_sum_eq Sᶜ hd_le_Sc
  let δ0 : Fin (N + 1) := ⟨δ - 1, Nat.lt_succ_of_le (by omega)⟩
  let j : Fin s → Fin (N + 1) := fun ℓ ↦ if ℓ ∈ S then δ0 else g ℓ
  have hsum_Sc : (∑ ℓ ∈ Sᶜ, (j ℓ).1) = d - 1 := by
    have hcongr : (∑ ℓ ∈ Sᶜ, (j ℓ).1) = ∑ ℓ ∈ Sᶜ, (g ℓ).1 :=
      sum_congr rfl fun ℓ hℓ ↦ by
        rw [mem_compl] at hℓ
        simp [j, hℓ]
    rw [hcongr, hg_sum]
  refine ⟨j, ?_, ?_⟩
  · rw [mem_correctablePatterns_iff hδ1]
    have hsub : univ.filter (fun ℓ : Fin s ↦ δ ≤ (j ℓ).1) ⊆ Sᶜ := by
      intro ℓ hℓ
      simp only [mem_filter, mem_univ, true_and] at hℓ
      rw [mem_compl]
      intro hℓS
      have hjℓ : (j ℓ).1 = δ - 1 := by simp [j, hℓS, δ0]
      omega
    exact (sum_le_sum_of_subset hsub).trans_eq hsum_Sc
  · rw [← sum_add_sum_compl S]
    have hsum_S : (∑ ℓ ∈ S, (j ℓ).1) = f * (δ - 1) := by
      have hcongr : (∑ ℓ ∈ S, (j ℓ).1) = ∑ _ℓ ∈ S, (δ - 1) :=
        sum_congr rfl fun ℓ hℓ ↦ by simp [j, hℓ, δ0]
      rw [hcongr, sum_const, hS_card, smul_eq_mul]
    rw [hsum_S, hsum_Sc]

/-- **Theorem 4 (`\label{thm:puresing}`, Singleton-like bound for pure disjoint
$(r,\delta)$-qLRCs, Equation (5) `\label{eq:singbound}`)**:
for a pure disjoint $(r,\delta)$-qLRC of length $n = sN$, dimension $K$, and minimum distance $d$,
$$K \le q^{n - 2(d-1) - 2\lfloor \frac{n-(d-1)}{N} \rfloor(\delta-1)}.$$ -/
theorem pure_disjoint_singleton_bound {s N q K d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    (hpure : IsPureDisjointQLRC P d δ)
    (hN : 0 < N) (hδ1 : 1 ≤ δ) (hδN : δ ≤ N + 1)
    (hd1 : 1 ≤ d) (hdn : d ≤ s * N + 1) :
    (K : ℝ) ≤
      (q : ℝ) ^
        (((s * N : ℕ) : ℤ) - 2 * ((d : ℤ) - 1) -
          2 * (((s * N - (d - 1)) / N : ℕ) : ℤ) * ((δ : ℤ) - 1)) := by
  obtain ⟨j, hj_corr, hj_sum⟩ := exists_correctablePattern_sum_eq hN hδ1 hδN hd1 hdn
  have hbound := code_dim_le_zpow_of_mem_correctablePatterns hP hglob hloc hpure hj_corr
  have hexp :
      ((s * N : ℕ) : ℤ) - 2 * ((∑ ℓ : Fin s, (j ℓ).1 : ℕ) : ℤ) =
        ((s * N : ℕ) : ℤ) - 2 * ((d : ℤ) - 1) -
          2 * (((s * N - (d - 1)) / N : ℕ) : ℤ) * ((δ : ℤ) - 1) := by
    rw [hj_sum]
    push_cast [Nat.cast_sub hδ1, Nat.cast_sub hd1]
    ring
  rwa [hexp] at hbound

/-- Specialization of **Theorem 4** to the canonical block size
$N = r + \delta - 1$ with $r \ge 1$ and $\delta \ge 1$. -/
theorem pure_disjoint_singleton_bound_of_locality {s r δ q K d : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s (r + δ - 1) q) (BlockCfg s (r + δ - 1) q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    (hpure : IsPureDisjointQLRC P d δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hd1 : 1 ≤ d) (hdn : d ≤ s * (r + δ - 1) + 1) :
    (K : ℝ) ≤
      (q : ℝ) ^
        (((s * (r + δ - 1) : ℕ) : ℤ) - 2 * ((d : ℤ) - 1) -
          2 * (((s * (r + δ - 1) - (d - 1)) / (r + δ - 1) : ℕ) : ℤ) * ((δ : ℤ) - 1)) :=
  pure_disjoint_singleton_bound hP hglob hloc hpure (by omega) hδ (by omega) hd1 hdn

/-- Direct operational-LRC formulation of **Theorem 4**:
assuming `IsDisjointQuantumLRC` (Definitions 1–2) directly on the flattened $n = sN$ qudit space
with uniform recovery blocks of size $N = r + \delta - 1$. -/
theorem pure_disjoint_singleton_bound_of_isDisjointQuantumLRC {s r δ q K d : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s (r + δ - 1) q) (BlockCfg s (r + δ - 1) q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hLRC : IsDisjointQuantumLRC r δ (flattenProjector P)
      (uniformBlockRecoverySet s (r + δ - 1)))
    (hpure : IsPureDisjointQLRC P d δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hd1 : 1 ≤ d) (hdn : d ≤ s * (r + δ - 1) + 1) :
    (K : ℝ) ≤
      (q : ℝ) ^
        (((s * (r + δ - 1) : ℕ) : ℤ) - 2 * ((d : ℤ) - 1) -
          2 * (((s * (r + δ - 1) - (d - 1)) / (r + δ - 1) : ℕ) : ℤ) * ((δ : ℤ) - 1)) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hloc : HasLocalDistanceAtLeast hP.posSemidef δ :=
    (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
      hP'.1 hP'.2.1 hP.posSemidef le_rfl hδ).mp hLRC
  exact pure_disjoint_singleton_bound_of_locality hP hglob hloc hpure hr hδ hd1 hdn

/-! ### 3. Linear Programming Upper Bound (Section VI, Theorem 5 `\label{thm:upper}`) -/

/-- Nonnegativity of `mvKrawtchouk q k 0` for $q \ge 1$:
$K_{\boldsymbol{k}}(\mathbf{0}) = \prod_{\ell=1}^s (q^2 - 1)^{k_\ell} \binom{N}{k_\ell} \ge 0$. -/
theorem mvKrawtchouk_zero_right_nonneg {s N q : ℕ} [NeZero q] (k : Fin s → Fin (N + 1)) :
    0 ≤ mvKrawtchouk q k 0 := by
  rw [mvKrawtchouk_def]
  refine prod_nonneg fun ℓ _ ↦ ?_
  change 0 ≤ krawtchouk1D q N (k ℓ).1 0
  rw [krawtchouk1D_zero_right]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 - 1 := by nlinarith
  exact mul_nonneg (pow_nonneg hq2 _) (Nat.cast_nonneg _)

/-- Evaluation `mvKrawtchouk q 0 0 = 1`. -/
theorem mvKrawtchouk_zero_zero {s N q : ℕ} :
    mvKrawtchouk q (0 : Fin s → Fin (N + 1)) 0 = 1 :=
  mvKrawtchouk_zero_left q 0

/-- **Theorem 5 (`\label{thm:upper}`, LP-based upper bound for pure disjoint
$(r,\delta)$-qLRCs)**:
let $\mathcal{Q}$ be a pure disjoint $(r,\delta)$-qLRC with parameters $((n, K, d))_q$ ($n = sN$)
and projector $P$, and let $f : \mathcal{I}_N^s \to \mathbb{R}$ have Krawtchouk coefficients
$f_{\boldsymbol{i}} \ge 0$ for all $\boldsymbol{i} \in \mathcal{I}_N^s$, $f_{\mathbf{0}} > 0$,
and $f(\boldsymbol{i}) \le 0$ for all $\boldsymbol{i} \in \mathcal{T}_{d,\delta}^{\mathrm{c}}$.
Then
$$K \le \frac{1}{q^{sN}} \frac{f(\mathbf{0})}{f_{\mathbf{0}}}.$$ -/
theorem lp_upper_bound {s N q K d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    (hpure : IsPureDisjointQLRC P d δ)
    (f : (Fin s → Fin (N + 1)) → ℝ)
    (hf_coeff : ∀ i : Fin s → Fin (N + 1), 0 ≤ krawtchoukCoeff q f i)
    (hf_zero : 0 < krawtchoukCoeff q f 0)
    (hf_uncorr : ∀ i ∈ uncorrectablePatterns s N d δ, f i ≤ 0) :
    (K : ℝ) ≤ ((q : ℝ) ^ (s * N))⁻¹ * (f 0 / krawtchoukCoeff q f 0) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (s * N) :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) _
  by_cases hK : K = 0
  · subst hK
    have hf0_nonneg : 0 ≤ f 0 := by
      rw [← krawtchouk_expansion (q := q) f 0]
      exact sum_nonneg fun k _ ↦ mul_nonneg (hf_coeff k) (mvKrawtchouk_zero_right_nonneg k)
    simp only [Nat.cast_zero]
    positivity
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hsum_eq :
        (∑ j : Fin s → Fin (N + 1), slWeightEnumeratorB P j * f j) =
          (q : ℝ) ^ (s * N) *
            ∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * krawtchoukCoeff q f i := by
      simp_rw [slWeightEnumeratorB_eq_macwilliams P, mul_assoc, ← Finset.mul_sum]
      have hswap :
          (∑ j : Fin s → Fin (N + 1),
              (∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * mvKrawtchouk q j i) * f j) =
            ∑ i : Fin s → Fin (N + 1),
              slWeightEnumeratorA P i *
                ∑ j : Fin s → Fin (N + 1), f j * mvKrawtchouk q j i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [hswap]
      simp_rw [krawtchoukCoeff_def]
      have hpull (i : Fin s → Fin (N + 1)) :
          slWeightEnumeratorA P i *
              (((q : ℝ) ^ (2 * (s * N)))⁻¹ *
                ∑ k : Fin s → Fin (N + 1), f k * mvKrawtchouk q k i) =
            ((q : ℝ) ^ (2 * (s * N)))⁻¹ *
              (slWeightEnumeratorA P i *
                ∑ k : Fin s → Fin (N + 1), f k * mvKrawtchouk q k i) := by ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1
      rw [two_mul, pow_add, mul_inv, mul_inv_cancel_left₀ hq_pos.ne']
    have hlower :
        (q : ℝ) ^ (s * N) * ((K : ℝ) ^ 3 * krawtchoukCoeff q f 0) ≤
          (K : ℝ) * ∑ j : Fin s → Fin (N + 1), slWeightEnumeratorB P j * f j := by
      have hcomm :
          (K : ℝ) * ((q : ℝ) ^ (s * N) *
              ∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * krawtchoukCoeff q f i) =
            (q : ℝ) ^ (s * N) *
              ((K : ℝ) *
                ∑ i : Fin s → Fin (N + 1), slWeightEnumeratorA P i * krawtchoukCoeff q f i) := by
        ring
      rw [hsum_eq, hcomm]
      refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
      rw [Finset.mul_sum]
      calc (K : ℝ) ^ 3 * krawtchoukCoeff q f 0
          = (K : ℝ) * (slWeightEnumeratorA P 0 * krawtchoukCoeff q f 0) := by
            rw [slWeightEnumeratorA_zero hP]; ring
        _ ≤ ∑ i : Fin s → Fin (N + 1),
              (K : ℝ) * (slWeightEnumeratorA P i * krawtchoukCoeff q f i) :=
            single_le_sum
              (f := fun i ↦ (K : ℝ) * (slWeightEnumeratorA P i * krawtchoukCoeff q f i))
              (fun i _ ↦ mul_nonneg hK_pos.le
                (mul_nonneg (slWeightEnumeratorA_nonneg hP'.1 i) (hf_coeff i)))
              (mem_univ 0)
    have hupper :
        (K : ℝ) * (∑ j : Fin s → Fin (N + 1), slWeightEnumeratorB P j * f j) ≤
          (K : ℝ) ^ 2 * f 0 := by
      rw [Finset.mul_sum]
      calc (∑ j : Fin s → Fin (N + 1), (K : ℝ) * (slWeightEnumeratorB P j * f j))
          ≤ ∑ j : Fin s → Fin (N + 1),
              if j = 0 then (K : ℝ) * (slWeightEnumeratorB P 0 * f 0) else 0 := by
            refine sum_le_sum fun j _ ↦ ?_
            by_cases hj0 : j = 0
            · subst hj0; simp
            · simp only [hj0, ↓reduceIte]
              rw [← mul_assoc]
              by_cases hjcorr : j ∈ correctablePatterns s N d δ
              · rw [← slWeightEnumeratorA_eq_mul_slWeightEnumeratorB_of_mem_correctablePatterns
                  hP hglob hloc hjcorr, hpure j hjcorr hj0, zero_mul]
              · have hjuncorr : j ∈ uncorrectablePatterns s N d δ :=
                  (mem_uncorrectablePatterns_def j).mpr hjcorr
                have hKB_nonneg : 0 ≤ (K : ℝ) * slWeightEnumeratorB P j :=
                  (slWeightEnumeratorA_nonneg hP'.1 j).trans
                    (slWeightEnumeratorA_le_mul_slWeightEnumeratorB hP j)
                exact mul_nonpos_of_nonneg_of_nonpos hKB_nonneg (hf_uncorr j hjuncorr)
        _ = (K : ℝ) ^ 2 * f 0 := by
            simp [slWeightEnumeratorB_zero hP]
            ring
    have hcomb := hlower.trans hupper
    have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    have hcomb2 :
        ((q : ℝ) ^ (s * N) * ((K : ℝ) * krawtchoukCoeff q f 0)) * (K : ℝ) ^ 2 ≤
          f 0 * (K : ℝ) ^ 2 := by
      nlinarith
    have hcomb3 :
        (q : ℝ) ^ (s * N) * ((K : ℝ) * krawtchoukCoeff q f 0) ≤ f 0 :=
      le_of_mul_le_mul_right hcomb2 hK2_pos
    rw [inv_mul_eq_div, div_div, le_div_iff₀ (mul_pos hf_zero hq_pos)]
    linarith

/-- Direct operational-LRC formulation of **Theorem 5**:
assuming `IsDisjointQuantumLRC` (Definitions 1–2) directly on the flattened $n = sN$ qudit space. -/
theorem lp_upper_bound_of_isDisjointQuantumLRC {s N r δ q K d : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : IsCodeProjector P K) (hglob : HasGlobalDistanceAtLeast P d)
    (hLRC : IsDisjointQuantumLRC r δ (flattenProjector P) (uniformBlockRecoverySet s N))
    (hpure : IsPureDisjointQLRC P d δ) (hN : N ≤ r + δ - 1) (hδ : 1 ≤ δ)
    (f : (Fin s → Fin (N + 1)) → ℝ)
    (hf_coeff : ∀ i : Fin s → Fin (N + 1), 0 ≤ krawtchoukCoeff q f i)
    (hf_zero : 0 < krawtchoukCoeff q f 0)
    (hf_uncorr : ∀ i ∈ uncorrectablePatterns s N d δ, f i ≤ 0) :
    (K : ℝ) ≤ ((q : ℝ) ^ (s * N))⁻¹ * (f 0 / krawtchoukCoeff q f 0) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hloc : HasLocalDistanceAtLeast hP.posSemidef δ :=
    (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
      hP'.1 hP'.2.1 hP.posSemidef hN hδ).mp hLRC
  exact lp_upper_bound hP hglob hloc hpure f hf_coeff hf_zero hf_uncorr

/-! ### 4. LP-Based Singleton-Like Bound (Section VI, Theorem 6 `\label{thm:sing1}`) -/

/-- **Theorem 6 (`\label{thm:sing1}`, LP-based Singleton-like bound for pure disjoint
$(r,\delta)$-qLRCs, Equation (9) `\label{lpbound}`)**:
let $\mathcal{Q}$ be a pure disjoint $(r,\delta)$-qLRC of length $n = sN$ ($N = r + \delta - 1$)
and minimum distance $d = tN + \partial$ with $1 \le \partial \le N$ and $t < s$ (i.e. $d \le n$).
Then
$$K \le \begin{cases}
q^{r(s - 2t) - s(\delta - 1) + 2(\delta - \partial)}, & \text{if } \partial \ge \delta,\\
q^{r(s - 2t) - s(\delta - 1)}, & \text{if } \partial < \delta.
\end{cases}$$ -/
theorem lp_singleton_bound {s r δ q K t rem : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s (r + δ - 1) q) (BlockCfg s (r + δ - 1) q) ℂ}
    (hP : IsCodeProjector P K)
    (hglob : HasGlobalDistanceAtLeast P (t * (r + δ - 1) + rem))
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    (hpure : IsPureDisjointQLRC P (t * (r + δ - 1) + rem) δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem) (hremN : rem ≤ r + δ - 1)
    (hts : t < s) :
    (K : ℝ) ≤
      if δ ≤ rem then
        (q : ℝ) ^
          ((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) -
            (s : ℤ) * ((δ : ℤ) - 1) + 2 * ((δ : ℤ) - (rem : ℤ)))
      else
        (q : ℝ) ^
          ((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1)) := by
  set N := r + δ - 1
  have hδN : δ ≤ N + 1 := by omega
  have hremN1 : rem ≤ N + 1 := by omega
  have hLP := lp_upper_bound hP hglob hloc hpure (lpSingletonPoly q N δ s t rem)
    (krawtchoukCoeff_lpSingletonPoly_nonneg hδ hδN hrem1 hremN1)
    (by rw [krawtchoukCoeff_lpSingletonPoly_zero hδ hδN hrem1 hremN1]; exact zero_lt_one)
    (fun i hi ↦ (lpSingletonPoly_eq_zero_of_mem_uncorrectablePatterns hδ hrem1 hi).le)
  rw [krawtchoukCoeff_lpSingletonPoly_zero hδ hδN hrem1 hremN1, div_one,
    lpSingletonPoly_zero_eval q r δ s t rem hr hδ hremN hts] at hLP
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hN_cast : ((N : ℕ) : ℤ) = (r : ℤ) + (δ : ℤ) - 1 := by omega
  split_ifs at hLP ⊢ with hδrem
  · refine hLP.trans_eq ?_
    rw [← zpow_natCast (q : ℝ) (s * N), ← zpow_natCast (q : ℝ) (2 * (r * (s - t) - (rem - δ))),
      inv_mul_eq_div, ← zpow_sub₀ hq_ne]
    congr 1
    have hle2 : rem - δ ≤ r * (s - t) := by
      have h1 : rem - δ ≤ r := by omega
      have h2 : r * 1 ≤ r * (s - t) := Nat.mul_le_mul_left r (by omega)
      omega
    push_cast [Nat.cast_sub hle2, Nat.cast_sub hts.le, Nat.cast_sub hδrem, hN_cast]
    ring
  · refine hLP.trans_eq ?_
    rw [← zpow_natCast (q : ℝ) (s * N), ← zpow_natCast (q : ℝ) (2 * (r * (s - t))),
      inv_mul_eq_div, ← zpow_sub₀ hq_ne]
    congr 1
    push_cast [Nat.cast_sub hts.le, hN_cast]
    ring

/-- Real-exponent form of **Theorem 6 (`\label{thm:sing1}` `\label{lpbound}`)** connecting
directly to `lpSingletonExponent`. -/
theorem lp_singleton_bound_rpow {s r δ q K t rem : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s (r + δ - 1) q) (BlockCfg s (r + δ - 1) q) ℂ}
    (hP : IsCodeProjector P K)
    (hglob : HasGlobalDistanceAtLeast P (t * (r + δ - 1) + rem))
    (hloc : HasLocalDistanceAtLeast hP.posSemidef δ)
    (hpure : IsPureDisjointQLRC P (t * (r + δ - 1) + rem) δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem) (hremN : rem ≤ r + δ - 1)
    (hts : t < s) :
    (K : ℝ) ≤ (q : ℝ) ^ lpSingletonExponent (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) := by
  have h := lp_singleton_bound hP hglob hloc hpure hr hδ hrem1 hremN hts
  rw [lpSingletonExponent_def]
  have hiff : ((δ : ℝ) ≤ (rem : ℝ)) ↔ δ ≤ rem := Nat.cast_le
  by_cases hδrem : δ ≤ rem
  · simp only [hδrem, hiff.mpr hδrem, ↓reduceIte] at h ⊢
    have hcast :
        (r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) -
            (s : ℝ) * ((δ : ℝ) - 1) + 2 * ((δ : ℝ) - (rem : ℝ)) =
          (((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) -
            (s : ℤ) * ((δ : ℤ) - 1) + 2 * ((δ : ℤ) - (rem : ℤ)) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, Real.rpow_intCast]
    exact h
  · simp only [hδrem, mt hiff.mp hδrem, ↓reduceIte] at h ⊢
    have hcast :
        (r : ℝ) * ((s : ℝ) - 2 * (t : ℝ)) - (s : ℝ) * ((δ : ℝ) - 1) =
          (((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, Real.rpow_intCast]
    exact h

/-- Direct operational-LRC formulation of **Theorem 6 (`\label{thm:sing1}` `\label{lpbound}`)**:
assuming `IsDisjointQuantumLRC` (Definitions 1–2) directly on the flattened $n = s(r + \delta - 1)$
qudit space. -/
theorem lp_singleton_bound_of_isDisjointQuantumLRC {s r δ q K t rem : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s (r + δ - 1) q) (BlockCfg s (r + δ - 1) q) ℂ}
    (hP : IsCodeProjector P K)
    (hglob : HasGlobalDistanceAtLeast P (t * (r + δ - 1) + rem))
    (hLRC : IsDisjointQuantumLRC r δ (flattenProjector P)
      (uniformBlockRecoverySet s (r + δ - 1)))
    (hpure : IsPureDisjointQLRC P (t * (r + δ - 1) + rem) δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem) (hremN : rem ≤ r + δ - 1)
    (hts : t < s) :
    (K : ℝ) ≤
      if δ ≤ rem then
        (q : ℝ) ^
          ((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) -
            (s : ℤ) * ((δ : ℤ) - 1) + 2 * ((δ : ℤ) - (rem : ℤ)))
      else
        (q : ℝ) ^
          ((r : ℤ) * ((s : ℤ) - 2 * (t : ℤ)) - (s : ℤ) * ((δ : ℤ) - 1)) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hloc : HasLocalDistanceAtLeast hP.posSemidef δ :=
    (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
      hP'.1 hP'.2.1 hP.posSemidef le_rfl hδ).mp hLRC
  exact lp_singleton_bound hP hglob hloc hpure hr hδ hrem1 hremN hts

/-- Real-exponent operational-LRC formulation of **Theorem 6**. -/
theorem lp_singleton_bound_rpow_of_isDisjointQuantumLRC {s r δ q K t rem : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s (r + δ - 1) q) (BlockCfg s (r + δ - 1) q) ℂ}
    (hP : IsCodeProjector P K)
    (hglob : HasGlobalDistanceAtLeast P (t * (r + δ - 1) + rem))
    (hLRC : IsDisjointQuantumLRC r δ (flattenProjector P)
      (uniformBlockRecoverySet s (r + δ - 1)))
    (hpure : IsPureDisjointQLRC P (t * (r + δ - 1) + rem) δ)
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hrem1 : 1 ≤ rem) (hremN : rem ≤ r + δ - 1)
    (hts : t < s) :
    (K : ℝ) ≤ (q : ℝ) ^ lpSingletonExponent (r : ℝ) (δ : ℝ) (s : ℝ) (t : ℝ) (rem : ℝ) := by
  have hP' := (isCodeProjector_def P K).mp hP
  have hloc : HasLocalDistanceAtLeast hP.posSemidef δ :=
    (isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
      hP'.1 hP'.2.1 hP.posSemidef le_rfl hδ).mp hLRC
  exact lp_singleton_bound_rpow hP hglob hloc hpure hr hδ hrem1 hremN hts

/-! ### 5. Non-degenerate intended-domain inhabitation witness ($[[4,2,2]]_2^{\otimes 2}$) -/

/-- The tensor-product $[[4,2,2]]_2^{\otimes 2}$ code projector `fourQubitCodeTensorProjector`
is a pure disjoint $(3, 2)$-qLRC of distance $d = 2$ (`IsPureDisjointQLRC P 2 2`). -/
theorem isPureDisjointQLRC_fourQubitCodeTensorProjector :
    IsPureDisjointQLRC fourQubitCodeTensorProjector 2 2 := by
  rw [isPureDisjointQLRC_def]
  exact fun i hi hi0 ↦ slWeightEnumeratorA_fourQubitCodeTensorProjector_eq_zero hi hi0

/-- **Joint non-degenerate intended-domain witness for Theorems 1–6**:
the concrete $[[4,2,2]]_2^{\otimes 2}$ stabilizer code `fourQubitCodeTensorProjector` with
parameters $q = 2, s = 2, r = 3, \delta = 2, N = r + \delta - 1 = 4, n = 8, d = 2$
($t = 0, \partial = 2, t < s$) and $K = 16 = 2^4$ jointly satisfies:
1. `IsCodeProjector P 16` ($K = 16 > 1$);
2. `IsDisjointQuantumLRC 3 2 (flattenProjector P) (uniformBlockRecoverySet 2 4)` (Definitions 1–2
   with $s = 2$ disjoint recovery blocks and non-trivial local distance $\delta = 2$);
3. `HasGlobalDistanceAtLeast P 2` and `¬ HasGlobalDistanceAtLeast P 3` (exact distance $d = 2$);
4. `HasLocalDistanceAtLeast hP.posSemidef 2` (Theorem 1 local distance $\delta = 2$);
5. `IsPureDisjointQLRC P 2 2` (Definition 4 purity) with nonempty
   $\mathcal{T}_{2,2} \setminus \{\mathbf{0}\}$;
6. Exact tightness $K = 16 = 2^4$ in both Theorem 4 (`pure_disjoint_singleton_bound`) and
   Theorem 6 (`lp_singleton_bound_rpow`). -/
theorem exists_nontrivial_pure_disjoint_qlrc_witness :
    ∃ P : Matrix (BlockCfg 2 (3 + 2 - 1) 2) (BlockCfg 2 (3 + 2 - 1) 2) ℂ,
      ∃ hP : IsCodeProjector P 16,
        IsDisjointQuantumLRC 3 2 (flattenProjector P) (uniformBlockRecoverySet 2 (3 + 2 - 1)) ∧
          HasGlobalDistanceAtLeast P 2 ∧
          ¬ HasGlobalDistanceAtLeast P 3 ∧
          HasLocalDistanceAtLeast hP.posSemidef 2 ∧
          IsPureDisjointQLRC P 2 2 ∧
          (∃ i ∈ correctablePatterns 2 4 2 2, i ≠ 0) ∧
          ((16 : ℝ) =
            (2 : ℝ) ^ (((2 * 4 : ℕ) : ℤ) - 2 * ((2 : ℤ) - 1) -
              2 * (((2 * 4 - (2 - 1)) / 4 : ℕ) : ℤ) * ((2 : ℤ) - 1))) ∧
          ((16 : ℝ) =
            (2 : ℝ) ^ lpSingletonExponent (3 : ℝ) (2 : ℝ) (2 : ℝ) (0 : ℝ) (2 : ℝ)) := by
  refine ⟨fourQubitCodeTensorProjector, isCodeProjector_fourQubitCodeTensorProjector,
    isDisjointQuantumLRC_fourQubitCodeTensorProjector,
    hasGlobalDistanceAtLeast_fourQubitCodeTensorProjector,
    not_hasGlobalDistanceAtLeast_three_fourQubitCodeTensorProjector,
    hasLocalDistanceAtLeast_fourQubitCodeTensorProjector,
    isPureDisjointQLRC_fourQubitCodeTensorProjector,
    exists_nonzero_mem_correctablePatterns_two_four, ?_, ?_⟩
  · norm_num
  · rw [lpSingletonExponent_def]
    have hle : (2 : ℝ) ≤ (2 : ℝ) := le_rfl
    simp only [hle, ↓reduceIte]
    have hexp : (3 : ℝ) * (2 - 2 * 0) - 2 * (2 - 1) + 2 * (2 - 2) = (4 : ℝ) := by norm_num
    rw [hexp]
    norm_num

end

end Papers.arxiv_2608_10922

end
