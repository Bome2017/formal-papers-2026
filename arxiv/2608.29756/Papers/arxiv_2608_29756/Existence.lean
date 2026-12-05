module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_29756.NoncommAlgebra

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and Closed Form of the PRHS Quasi-Probability Distribution (Theorem 1)

This module proves the existence half of Appendix A (`main.tex:412-545`, `thm:closed_form`)
of `arXiv:2608.29756`:

- `coeff_expPS_sum_eq_sum_runs`: general word-expansion identity expressing
  `[y^M] exp(M ∑_γ X_γ)` as a sum over `α : Fin M → ι` grouped by run decompositions
  (reused both for Theorem 1 and for the universal `ℓ₁` bound in Appendix B).
- `qDist_isOrderMScheme`: **Theorem 1 (`thm:closed_form`)**, proving via the generating-function
  change of variables `ρ = y (1 + y)⁻¹` and `𝒢(y) = exp(M ∑_γ μ_γ ln(1 + y e^{ℒ_γ}))` that
  `qDist M μ` solves the order-`M` condition `eq:kth_order_constraint` for every `M` and every
  normalized weight family `∑_γ μ_γ = 1`.
- `sum_qDist_eq_one`: normalization `∑_{α ∈ Ω^M} q_M(α) = 1` (`main.tex:174, 607`).
-/

public section

namespace Papers.arxiv_2608_29756

open Finset BigOperators FormalNoncommSeries

private lemma coeff_smul_real {A : Type*} [Ring A] [Algebra ℝ A] (r : ℝ) (P : PowerSeries A)
    (k : ℕ) : PowerSeries.coeff k (r • P) = r • PowerSeries.coeff k P :=
  rfl

/-! ### General Word-Expansion Identity -/

/-- General word-expansion identity (`main.tex:492-525`, Eq. `eq:Gwords` and `main.tex:632`):
for any `ℝ`-algebra `A`, any family `X : ι → PowerSeries A` whose powers satisfy
`[y^c] (X γ)^b = (μ γ^b * b! * S c b / c!) • E γ c` with `S c b = 0` for `c < b`,
the `y^M` coefficient of `expPS (M • ∑_γ X_γ)` equals the run-weighted sum over all `α : Fin M → ι`.
-/
theorem coeff_expPS_sum_eq_sum_runs {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Ring A] [Algebra ℝ A] (M : ℕ) (μ : ι → ℝ)
    (X : ι → PowerSeries A) (E : ι → ℕ → A) (S : ℕ → ℕ → ℝ)
    (hS_lt : ∀ c b, c < b → S c b = 0)
    (hX_pow : ∀ γ b c,
      PowerSeries.coeff c ((X γ) ^ b) =
        (μ γ ^ b * ((b.factorial : ℝ) * S c b / (c.factorial : ℝ))) • E γ c) :
    PowerSeries.coeff M (expPS ((M : ℝ) • ∑ γ : ι, X γ)) =
      ∑ α : Fin M → ι,
        (∑ b ∈ Fintype.piFinset (fun l : Fin (runDecompFn α).length ↦
            Icc 1 ((runDecompFn α).get l).2),
          let n := ∑ l : Fin (runDecompFn α).length, b l
          ((M : ℝ) ^ n / (n.factorial : ℝ)) *
            ∏ l : Fin (runDecompFn α).length,
              μ ((runDecompFn α).get l).1 ^ (b l) *
                (((b l).factorial : ℝ) * S ((runDecompFn α).get l).2 (b l) /
                  (((runDecompFn α).get l).2.factorial : ℝ))) •
        ((runDecompFn α).reverse.map fun p ↦ E p.1 p.2).prod := by
  -- Helper: reconstruct `Fin k → ι` from a list of length `k`
  let fnOfList : ∀ {k : ℕ} (w : List ι), w.length = k → (Fin k → ι) :=
    fun w hw i ↦ w[i.1]'(by omega)
  have hword_fnOfList : ∀ {k : ℕ} (w : List ι) (hw : w.length = k),
      wordOfFn (fnOfList w hw) = w := by
    intro k w hw
    apply List.ext_getElem
    · rw [length_wordOfFn, hw]
    · intro i h1 h2
      rw [getElem_wordOfFn]
  -- Expand `expPS ((M : ℝ) • ∑ γ, X γ)` at `M`
  rw [coeff_expPS]
  have hsmul_pow : ∀ n, ((M : ℝ) • ∑ γ : ι, X γ) ^ n =
      (M : ℝ) ^ n • (∑ γ : ι, X γ) ^ n := fun n ↦ smul_pow _ _ _
  simp_rw [hsmul_pow, coeff_smul_real, smul_smul, sum_pow_eq_sum_word_prod, map_sum, smul_sum]
  simp_rw [word_prod_eq_runs_prod]
  -- Expand each `PowerSeries.coeff M ((r.reverse.map fun p ↦ (X p.1)^p.2).prod)`
  have hrun_expand : ∀ (r : List (ι × ℕ)), IsValidRunDecomp r →
      PowerSeries.coeff M ((r.reverse.map fun p ↦ (X p.1) ^ p.2).prod) =
        ∑ c ∈ ((Fintype.piFinset fun _ : Fin r.length ↦ Icc 1 M).filter
            (fun c ↦ ∑ l : Fin r.length, c l = M)).filter
            (fun c ↦ ∀ l : Fin r.length, (r.get l).2 ≤ c l),
          (∏ l : Fin r.length,
            μ (r.get l).1 ^ (r.get l).2 *
              (((r.get l).2.factorial : ℝ) * S (c l) (r.get l).2 /
                ((c l).factorial : ℝ))) •
          ((List.ofFn fun l : Fin r.length ↦ ((r.get l).1, c l)).reverse.map
            fun p ↦ E p.1 p.2).prod := by
    intro r hr
    rw [coeff_list_prod_powerSeries]
    have hlen : (r.reverse.map fun p ↦ (X p.1) ^ p.2).length = r.length := by simp
    let e : Fin (r.reverse.map fun p ↦ (X p.1) ^ p.2).length ≃ Fin r.length :=
      (finCongr hlen).trans Fin.revPerm
    have hreidx :
        ∑ c ∈ (Fintype.piFinset fun _ : Fin (r.reverse.map fun p ↦ (X p.1) ^ p.2).length ↦
            range (M + 1)).filter (fun c ↦ ∑ l, c l = M),
          (List.ofFn fun l ↦
            PowerSeries.coeff (c l) ((r.reverse.map fun p ↦ (X p.1) ^ p.2).get l)).prod =
        ∑ c ∈ (Fintype.piFinset fun _ : Fin r.length ↦ range (M + 1)).filter
            (fun c ↦ ∑ l : Fin r.length, c l = M),
          (List.ofFn fun l : Fin r.length ↦
            PowerSeries.coeff (c (Fin.rev l))
              ((X (r.get (Fin.rev l)).1) ^ (r.get (Fin.rev l)).2)).prod := by
      refine sum_bij (fun c _ l ↦ c (e.symm l)) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hc ⊢
        refine ⟨fun l ↦ hc.1 (e.symm l), ?_⟩
        rw [← hc.2]
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      · intro c₁ _ c₂ _ h
        ext l
        have h' := congrFun h (e l)
        simpa using h'
      · intro c hc
        simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hc
        refine ⟨fun l ↦ c (e l), ?_, ?_⟩
        · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
          refine ⟨fun l ↦ hc.1 (e l), ?_⟩
          rw [← hc.2]
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        · ext l; simp
      · intro c _
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.length_ofFn] at h1 h2
          simp only [List.getElem_ofFn, List.get_eq_getElem, List.getElem_map, List.getElem_reverse]
          have hidx : r.length - 1 - i = r.length - (i + 1) := by omega
          have heidx : (e.symm (Fin.rev ⟨i, h2⟩)).1 = i := by
            simp only [e, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
              finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev]
            omega
          have hc_eq : c ⟨i, h1⟩ = c (e.symm (Fin.rev ⟨i, h2⟩)) := by
            congr 1; exact Fin.ext heidx.symm
          have hr_eq : r[r.length - 1 - i]'(by omega) =
              r[(Fin.rev ⟨i, h2⟩).1]'(Fin.rev ⟨i, h2⟩).2 := by
            simp [Fin.val_rev, hidx]
          rw [hc_eq, hr_eq]
    rw [hreidx]
    have hfilt_sub :
        (((Fintype.piFinset fun _ : Fin r.length ↦ Icc 1 M).filter
            (fun c ↦ ∑ l : Fin r.length, c l = M)).filter
            (fun c ↦ ∀ l : Fin r.length, (r.get l).2 ≤ c l)) ⊆
        ((Fintype.piFinset fun _ : Fin r.length ↦ range (M + 1)).filter
            fun c ↦ ∑ l : Fin r.length, c l = M) := by
      intro c hc
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, mem_range] at hc ⊢
      exact ⟨fun l ↦ by have := hc.1.1 l; omega, hc.1.2⟩
    symm
    rw [← sum_subset hfilt_sub]
    · refine sum_congr rfl fun c _ ↦ ?_
      have hterm_eq : ∀ (k : ℕ) (s : Fin k → ℝ) (a : Fin k → A),
          (List.ofFn fun i : Fin k ↦ s i • a i).prod =
            (∏ i : Fin k, s i) • (List.ofFn a).prod := by
        intro k
        induction k with
        | zero => intro s a; simp
        | succ k ih =>
          intro s a
          rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih,
            Fin.prod_univ_succ, smul_mul_smul_comm]
      have hbody :
          (List.ofFn fun l : Fin r.length ↦
            PowerSeries.coeff (c (Fin.rev l))
              ((X (r.get (Fin.rev l)).1) ^ (r.get (Fin.rev l)).2)).prod =
          (∏ l : Fin r.length,
            μ (r.get (Fin.rev l)).1 ^ (r.get (Fin.rev l)).2 *
              (((r.get (Fin.rev l)).2.factorial : ℝ) *
                S (c (Fin.rev l)) (r.get (Fin.rev l)).2 /
                ((c (Fin.rev l)).factorial : ℝ))) •
          (List.ofFn fun l : Fin r.length ↦
            E (r.get (Fin.rev l)).1 (c (Fin.rev l))).prod := by
        simp_rw [hX_pow]
        exact hterm_eq _ _ _
      rw [hbody]
      congr 1
      · exact (Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
      · congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
            List.length_ofFn, Fin.rev]
          have hidx : r.length - 1 - i = r.length - (i + 1) := by omega
          simp [hidx]
    · intro c hc hnot
      simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_Icc] at hc hnot
      have hexlt : ∃ l : Fin r.length, c l < (r.get l).2 := by
        by_contra hall
        push Not at hall
        apply hnot
        refine ⟨⟨fun l ↦ ?_, hc.2⟩, hall⟩
        have hpos : 1 ≤ (r.get l).2 := isValidRunDecomp_pos hr _ (List.get_mem r l)
        have hle := hall l
        have hlt := hc.1 l
        omega
      obtain ⟨l0, hl0⟩ := hexlt
      have hmem : (0 : A) ∈
          List.ofFn fun l : Fin r.length ↦
            PowerSeries.coeff (c (Fin.rev l))
              ((X (r.get (Fin.rev l)).1) ^ (r.get (Fin.rev l)).2) := by
        rw [List.mem_ofFn]
        refine ⟨Fin.rev l0, ?_⟩
        rw [Fin.rev_rev, hX_pow, hS_lt _ _ hl0]
        simp
      exact List.prod_eq_zero hmem
  -- Substitute `hrun_expand` into LHS and flatten both sides to sigma types
  have hstep1 :
      (∑ n ∈ range (M + 1),
        ∑ δ : Fin n → ι,
          (1 / (n.factorial : ℝ) * (M : ℝ) ^ n) •
            PowerSeries.coeff M
              (((runDecompFn δ).reverse.map fun p ↦ (X p.1) ^ p.2).prod)) =
      ∑ n ∈ range (M + 1),
        ∑ δ : Fin n → ι,
          ∑ c ∈ ((Fintype.piFinset fun _ : Fin (runDecompFn δ).length ↦ Icc 1 M).filter
              (fun c ↦ ∑ l : Fin (runDecompFn δ).length, c l = M)).filter
              (fun c ↦ ∀ l : Fin (runDecompFn δ).length, ((runDecompFn δ).get l).2 ≤ c l),
            ((M : ℝ) ^ n / (n.factorial : ℝ) *
              ∏ l : Fin (runDecompFn δ).length,
                μ ((runDecompFn δ).get l).1 ^ ((runDecompFn δ).get l).2 *
                  ((((runDecompFn δ).get l).2.factorial : ℝ) *
                    S (c l) ((runDecompFn δ).get l).2 / ((c l).factorial : ℝ))) •
              ((List.ofFn fun l : Fin (runDecompFn δ).length ↦
                (((runDecompFn δ).get l).1, c l)).reverse.map fun p ↦ E p.1 p.2).prod := by
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun δ _ ↦ ?_
    rw [hrun_expand (runDecompFn δ) (isValidRunDecomp_runDecompFn δ), smul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  rw [hstep1]
  have hRHS_expand :
      (∑ α : Fin M → ι,
        (∑ b ∈ Fintype.piFinset (fun l : Fin (runDecompFn α).length ↦
            Icc 1 ((runDecompFn α).get l).2),
          let n := ∑ l : Fin (runDecompFn α).length, b l
          ((M : ℝ) ^ n / (n.factorial : ℝ)) *
            ∏ l : Fin (runDecompFn α).length,
              μ ((runDecompFn α).get l).1 ^ (b l) *
                (((b l).factorial : ℝ) * S ((runDecompFn α).get l).2 (b l) /
                  (((runDecompFn α).get l).2.factorial : ℝ))) •
        ((runDecompFn α).reverse.map fun p ↦ E p.1 p.2).prod) =
      ∑ α : Fin M → ι,
        ∑ b ∈ Fintype.piFinset (fun l : Fin (runDecompFn α).length ↦
            Icc 1 ((runDecompFn α).get l).2),
          ((M : ℝ) ^ (∑ l : Fin (runDecompFn α).length, b l) /
              ((∑ l : Fin (runDecompFn α).length, b l).factorial : ℝ) *
            ∏ l : Fin (runDecompFn α).length,
              μ ((runDecompFn α).get l).1 ^ (b l) *
                (((b l).factorial : ℝ) * S ((runDecompFn α).get l).2 (b l) /
                  (((runDecompFn α).get l).2.factorial : ℝ))) •
        ((runDecompFn α).reverse.map fun p ↦ E p.1 p.2).prod := by
    refine sum_congr rfl fun α _ ↦ by rw [sum_smul]
  rw [hRHS_expand]
  rw [sum_sigma', sum_sigma']
  symm
  rw [sum_sigma']
  symm
  -- Helper lemmas for the run-length bijection
  have hsum_runs_eq : ∀ {k : ℕ} (w : Fin k → ι),
      ∑ l : Fin (runDecompFn w).length, ((runDecompFn w).get l).2 = k := fun w ↦
    (sum_get_snd_eq_runTotalLen (runDecompFn w)).trans (runTotalLen_runDecompFn w)
  let buildWord : ∀ {k N : ℕ} (w : Fin k → ι) (c : Fin (runDecompFn w).length → ℕ),
      (∑ l, c l = N) → (Fin N → ι) := fun w c hsum ↦
    let r' := List.ofFn fun l : Fin (runDecompFn w).length ↦ (((runDecompFn w).get l).1, c l)
    fnOfList (expandRuns r') (by rw [length_expandRuns, runTotalLen_ofFn]; exact hsum)
  have hrun_buildWord : ∀ {k N : ℕ} (w : Fin k → ι) (c : Fin (runDecompFn w).length → ℕ)
      (hc1 : ∀ l, 1 ≤ c l) (hsum : ∑ l, c l = N),
      runDecompFn (buildWord w c hsum) =
        List.ofFn fun l : Fin (runDecompFn w).length ↦ (((runDecompFn w).get l).1, c l) := by
    intro k N w c hc1 hsum
    dsimp only [buildWord]
    rw [runDecompFn_eq_runDecomp,
      hword_fnOfList _ (by rw [length_expandRuns, runTotalLen_ofFn]; exact hsum)]
    exact runDecomp_expandRuns
      (isValidRunDecomp_ofFn_replace (isValidRunDecomp_runDecompFn w) c hc1)
  -- Use `Finset.sum_bij` (no junk values needed!)
  refine sum_bij
    (fun x hx ↦
      have hx_c1 : ∀ l, 1 ≤ x.2 l := fun l ↦ by
        simp only [mem_sigma, mem_univ, and_true, mem_filter, Fintype.mem_piFinset, mem_Icc,
          mem_range] at hx
        exact (hx.2.1.1 l).1
      have hx_sum : ∑ l, x.2 l = M := by
        simp only [mem_sigma, mem_univ, and_true, mem_filter, Fintype.mem_piFinset, mem_Icc,
          mem_range] at hx
        exact hx.2.1.2
      let α := buildWord x.1.2 x.2 hx_sum
      have hlen : (runDecompFn α).length = (runDecompFn x.1.2).length := by
        rw [hrun_buildWord x.1.2 x.2 hx_c1 hx_sum, List.length_ofFn]
      ⟨α, fun l ↦ ((runDecompFn x.1.2).get (l.cast hlen)).2⟩)
    ?_ ?_ ?_ ?_
  · -- hi: forward map lands in RHS
    intro x hx
    simp only [mem_sigma, mem_univ, and_true, true_and, mem_filter, Fintype.mem_piFinset, mem_Icc,
      mem_range] at hx ⊢
    intro l
    have hx_c1 : ∀ j, 1 ≤ x.2 j := fun j ↦ (hx.2.1.1 j).1
    have hx_sum : ∑ j, x.2 j = M := hx.2.1.2
    have hrun := hrun_buildWord x.1.2 x.2 hx_c1 hx_sum
    have hlen : (runDecompFn (buildWord x.1.2 x.2 hx_sum)).length = (runDecompFn x.1.2).length := by
      rw [hrun, List.length_ofFn]
    have hget : ((runDecompFn (buildWord x.1.2 x.2 hx_sum)).get l).2 = x.2 (l.cast hlen) := by
      simp only [List.get_eq_getElem]
      have h1 : (runDecompFn (buildWord x.1.2 x.2 hx_sum))[l.1] =
          (List.ofFn fun j : Fin (runDecompFn x.1.2).length ↦
            (((runDecompFn x.1.2).get j).1, x.2 j))[l.1]'(by
              rw [List.length_ofFn]; exact (l.cast hlen).2) := by congr 1
      rw [h1, List.getElem_ofFn]
      rfl
    rw [hget]
    exact ⟨isValidRunDecomp_pos (isValidRunDecomp_runDecompFn x.1.2) _ (List.get_mem _ _),
      hx.2.2 (l.cast hlen)⟩
  · -- i_inj: forward map is injective
    rintro ⟨⟨n₁, δ₁⟩, c₁⟩ h₁ ⟨⟨n₂, δ₂⟩, c₂⟩ h₂ heq
    simp only [mem_sigma, mem_univ, and_true, mem_filter, Fintype.mem_piFinset, mem_Icc,
      mem_range] at h₁ h₂
    have hc1₁ : ∀ l, 1 ≤ c₁ l := fun l ↦ (h₁.2.1.1 l).1
    have hc1₂ : ∀ l, 1 ≤ c₂ l := fun l ↦ (h₂.2.1.1 l).1
    have hsum₁ : ∑ l, c₁ l = M := h₁.2.1.2
    have hsum₂ : ∑ l, c₂ l = M := h₂.2.1.2
    have hrun₁ := hrun_buildWord δ₁ c₁ hc1₁ hsum₁
    have hrun₂ := hrun_buildWord δ₂ c₂ hc1₂ hsum₂
    have hα : buildWord δ₁ c₁ hsum₁ = buildWord δ₂ c₂ hsum₂ := congrArg Sigma.fst heq
    have hruns_eq :
        (List.ofFn fun l : Fin (runDecompFn δ₁).length ↦ (((runDecompFn δ₁).get l).1, c₁ l)) =
        (List.ofFn fun l : Fin (runDecompFn δ₂).length ↦ (((runDecompFn δ₂).get l).1, c₂ l)) := by
      rw [← hrun₁, ← hrun₂, hα]
    have hlen_eq : (runDecompFn δ₁).length = (runDecompFn δ₂).length := by
      have := congrArg List.length hruns_eq
      simpa using this
    have hlen₁ : (runDecompFn (buildWord δ₁ c₁ hsum₁)).length = (runDecompFn δ₁).length := by
      rw [hrun₁, List.length_ofFn]
    have hlen₂ : (runDecompFn (buildWord δ₂ c₂ hsum₂)).length = (runDecompFn δ₂).length := by
      rw [hrun₂, List.length_ofFn]
    have hb_heq : HEq
        (fun l : Fin (runDecompFn (buildWord δ₁ c₁ hsum₁)).length ↦
          ((runDecompFn δ₁).get (l.cast hlen₁)).2)
        (fun l : Fin (runDecompFn (buildWord δ₂ c₂ hsum₂)).length ↦
          ((runDecompFn δ₂).get (l.cast hlen₂)).2) :=
      (Sigma.ext_iff.mp heq).2
    have hb_eq : ∀ (i : ℕ) (hi1 : i < (runDecompFn δ₁).length) (hi2 : i < (runDecompFn δ₂).length),
        ((runDecompFn δ₁)[i]'hi1).2 = ((runDecompFn δ₂)[i]'hi2).2 := by
      intro i hi1 hi2
      have hcast : ∀ (a₁ a₂ : Fin M → ι) (ha : a₁ = a₂)
          (f₁ : Fin (runDecompFn a₁).length → ℕ) (f₂ : Fin (runDecompFn a₂).length → ℕ),
          HEq f₁ f₂ → ∀ (j : ℕ) (hj1 : j < (runDecompFn a₁).length)
            (hj2 : j < (runDecompFn a₂).length), f₁ ⟨j, hj1⟩ = f₂ ⟨j, hj2⟩ := by
        rintro a _ rfl f₁ f₂ h j hj1 hj2
        rw [eq_of_heq h]
      exact hcast _ _ hα _ _ hb_heq i (by rw [hlen₁]; exact hi1) (by rw [hlen₂]; exact hi2)
    have hδ_runs : runDecompFn δ₁ = runDecompFn δ₂ := by
      apply List.ext_getElem hlen_eq
      intro i hi1 hi2
      have hfst : ((runDecompFn δ₁)[i]'hi1).1 = ((runDecompFn δ₂)[i]'hi2).1 := by
        have hget := congrArg (fun l ↦ l[i]?) hruns_eq
        simp only [List.getElem?_ofFn, hi1, hi2, ↓reduceDIte, Option.some.injEq,
          List.get_eq_getElem] at hget
        exact (Prod.mk.inj hget).1
      exact Prod.ext hfst (hb_eq i hi1 hi2)
    have hn_eq : n₁ = n₂ := by
      rw [← runTotalLen_runDecompFn δ₁, ← runTotalLen_runDecompFn δ₂, hδ_runs]
    have hδ_word : wordOfFn δ₁ = wordOfFn δ₂ := by
      rw [← expandRuns_runDecompFn δ₁, ← expandRuns_runDecompFn δ₂, hδ_runs]
    have hfirst : (⟨n₁, δ₁⟩ : Σ n : ℕ, Fin n → ι) = ⟨n₂, δ₂⟩ := by
      subst hn_eq
      exact Sigma.ext rfl (heq_of_eq (wordOfFn_eq_iff.mp hδ_word))
    refine Sigma.ext hfirst ?_
    have heq_c : ∀ (p₁ p₂ : Σ n : ℕ, Fin n → ι) (hp : p₁ = p₂)
        (f₁ : Fin (runDecompFn p₁.2).length → ℕ) (f₂ : Fin (runDecompFn p₂.2).length → ℕ),
        (∀ i hi1 hi2, f₁ ⟨i, hi1⟩ = f₂ ⟨i, hi2⟩) → HEq f₁ f₂ := by
      rintro p _ rfl f₁ f₂ h
      exact heq_of_eq (funext fun ⟨i, hi⟩ ↦ h i hi hi)
    refine heq_c _ _ hfirst _ _ fun i hi1 hi2 ↦ ?_
    have hget := congrArg (fun l ↦ l[i]?) hruns_eq
    simp only [List.getElem?_ofFn, hi1, hi2, ↓reduceDIte, Option.some.injEq] at hget
    exact (Prod.mk.inj hget).2
  · -- i_surj: forward map is surjective
    rintro ⟨α, b⟩ hy
    simp only [mem_sigma, mem_univ, true_and, Fintype.mem_piFinset, mem_Icc] at hy
    have hb1 : ∀ l, 1 ≤ b l := fun l ↦ (hy l).1
    have hble : ∀ l, b l ≤ ((runDecompFn α).get l).2 := fun l ↦ (hy l).2
    set n := ∑ l : Fin (runDecompFn α).length, b l
    have hn_le : n ≤ M := (sum_le_sum fun l _ ↦ hble l).trans_eq (hsum_runs_eq α)
    let δ : Fin n → ι := buildWord α b rfl
    have hrunδ : runDecompFn δ =
        List.ofFn fun l : Fin (runDecompFn α).length ↦ (((runDecompFn α).get l).1, b l) :=
      hrun_buildWord α b hb1 rfl
    have hlenδ : (runDecompFn δ).length = (runDecompFn α).length := by
      rw [hrunδ, List.length_ofFn]
    let c : Fin (runDecompFn δ).length → ℕ := fun l ↦ ((runDecompFn α).get (l.cast hlenδ)).2
    have hc1 : ∀ l, 1 ≤ c l := fun l ↦
      isValidRunDecomp_pos (isValidRunDecomp_runDecompFn α) _ (List.get_mem _ _)
    have hcsum : ∑ l, c l = M :=
      (Fintype.sum_equiv (finCongr hlenδ) c
        (fun l ↦ ((runDecompFn α).get l).2) fun _ ↦ rfl).trans (hsum_runs_eq α)
    have hmem : (⟨⟨n, δ⟩, c⟩ : Σ p : (Σ n : ℕ, Fin n → ι), Fin (runDecompFn p.2).length → ℕ) ∈
        ((range (M + 1)).sigma fun n ↦ (univ : Finset (Fin n → ι))).sigma fun p ↦
          ((Fintype.piFinset fun _ : Fin (runDecompFn p.2).length ↦ Icc 1 M).filter
              (fun c ↦ ∑ l, c l = M)).filter
              (fun c ↦ ∀ l, ((runDecompFn p.2).get l).2 ≤ c l) := by
      simp only [mem_sigma, mem_univ, and_true, mem_filter, Fintype.mem_piFinset, mem_Icc,
        mem_range]
      refine ⟨Nat.lt_succ_of_le hn_le, ⟨fun l ↦ ⟨hc1 l, ?_⟩, hcsum⟩, fun l ↦ ?_⟩
      · have hle_sum : c l ≤ ∑ j, c j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ l)
        omega
      · have hget : ((runDecompFn δ).get l).2 = b (l.cast hlenδ) := by
          simp only [List.get_eq_getElem]
          have h1 : (runDecompFn δ)[l.1] =
              (List.ofFn fun j : Fin (runDecompFn α).length ↦
                (((runDecompFn α).get j).1, b j))[l.1]'(by
                  rw [List.length_ofFn]; exact (l.cast hlenδ).2) := by congr 1
          rw [h1, List.getElem_ofFn]
          rfl
        rw [hget]
        exact hble (l.cast hlenδ)
    refine ⟨⟨⟨n, δ⟩, c⟩, hmem, ?_⟩
    have hα_eq : buildWord δ c hcsum = α := by
      apply wordOfFn_eq_iff.mp
      dsimp only [buildWord]
      rw [hword_fnOfList _ (by rw [length_expandRuns, runTotalLen_ofFn]; exact hcsum)]
      have hlist : (List.ofFn fun l : Fin (runDecompFn δ).length ↦
          (((runDecompFn δ).get l).1, c l)) = runDecompFn α := by
        apply List.ext_getElem (by simp [hlenδ])
        intro i hi1 hi2
        simp only [List.getElem_ofFn, List.get_eq_getElem, c]
        have hfst : ((runDecompFn δ)[i]'(by rw [List.length_ofFn] at hi1; exact hi1)).1 =
            ((runDecompFn α)[i]'hi2).1 := by
          have h1 : (runDecompFn δ)[i]'(by rw [List.length_ofFn] at hi1; exact hi1) =
              (List.ofFn fun j : Fin (runDecompFn α).length ↦
                (((runDecompFn α).get j).1, b j))[i]'(by rw [List.length_ofFn]; exact hi2) := by
            congr 1
          rw [h1, List.getElem_ofFn]
          rfl
        exact Prod.ext hfst rfl
      rw [hlist, expandRuns_runDecompFn]
    refine Sigma.ext hα_eq ?_
    have heq_f : ∀ (a₁ a₂ : Fin M → ι) (ha : a₁ = a₂)
        (f₁ : Fin (runDecompFn a₁).length → ℕ) (f₂ : Fin (runDecompFn a₂).length → ℕ),
        (∀ i hi1 hi2, f₁ ⟨i, hi1⟩ = f₂ ⟨i, hi2⟩) → HEq f₁ f₂ := by
      rintro a _ rfl f₁ f₂ h
      exact heq_of_eq (funext fun ⟨i, hi⟩ ↦ h i hi hi)
    refine heq_f _ _ hα_eq _ _ fun i hi1 hi2 ↦ ?_
    simp only [Fin.cast_mk, List.get_eq_getElem]
    have h1 : (runDecompFn δ)[i]'(by rw [hlenδ]; exact hi2) =
        (List.ofFn fun j : Fin (runDecompFn α).length ↦
          (((runDecompFn α).get j).1, b j))[i]'(by rw [List.length_ofFn]; exact hi2) := by
      congr 1
    rw [h1, List.getElem_ofFn]
  · -- h: terms match identically
    intro x hx
    simp only [mem_sigma, mem_univ, and_true, mem_filter, Fintype.mem_piFinset, mem_Icc,
      mem_range] at hx
    have hx_c1 : ∀ l, 1 ≤ x.2 l := fun l ↦ (hx.2.1.1 l).1
    have hx_sum : ∑ l, x.2 l = M := hx.2.1.2
    have hrun := hrun_buildWord x.1.2 x.2 hx_c1 hx_sum
    have hlen : (runDecompFn (buildWord x.1.2 x.2 hx_sum)).length = (runDecompFn x.1.2).length := by
      rw [hrun, List.length_ofFn]
    have hn_eq : (∑ l : Fin (runDecompFn (buildWord x.1.2 x.2 hx_sum)).length,
        ((runDecompFn x.1.2).get (l.cast hlen)).2) = x.1.1 :=
      (Fintype.sum_equiv (finCongr hlen)
        (fun l ↦ ((runDecompFn x.1.2).get (l.cast hlen)).2)
        (fun l ↦ ((runDecompFn x.1.2).get l).2) fun _ ↦ rfl).trans (hsum_runs_eq x.1.2)
    dsimp only
    rw [hn_eq]
    congr 1
    · congr 1
      symm
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun l ↦ ?_
      have hget : (runDecompFn (buildWord x.1.2 x.2 hx_sum)).get l =
          (((runDecompFn x.1.2).get (l.cast hlen)).1, x.2 (l.cast hlen)) := by
        simp only [List.get_eq_getElem]
        have h1 : (runDecompFn (buildWord x.1.2 x.2 hx_sum))[l.1] =
            (List.ofFn fun j : Fin (runDecompFn x.1.2).length ↦
              (((runDecompFn x.1.2).get j).1, x.2 j))[l.1]'(by
                rw [List.length_ofFn]; exact (l.cast hlen).2) := by congr 1
        rw [h1, List.getElem_ofFn]
        rfl
      rw [hget]
      rfl
    · rw [hrun]

/-! ### Scalar Power-Series Identities for Appendix A -/

/-- Scalar identity `[X^k] exp(M * log(1 + X)) = choose M k`. -/
private lemma coeff_exp_logOneAddSeries (M k : ℕ) :
    ∑ n ∈ range (k + 1), ((M : ℝ) ^ n / (n.factorial : ℝ)) *
      PowerSeries.coeff k (logOneAddSeries ^ n) = (Nat.choose M k : ℝ) := by
  let E : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ∑ n ∈ range (m + 1), ((M : ℝ) ^ n / (n.factorial : ℝ)) *
      PowerSeries.coeff m (logOneAddSeries ^ n)
  have hE_coeff : ∀ m, PowerSeries.coeff m E =
      ∑ n ∈ range (m + 1), ((M : ℝ) ^ n / (n.factorial : ℝ)) *
        PowerSeries.coeff m (logOneAddSeries ^ n) := fun m ↦ PowerSeries.coeff_mk m _
  have hpow_zero : ∀ n m, m < n → PowerSeries.coeff m (logOneAddSeries ^ n) = 0 := by
    intro n m hmn
    rw [coeff_logOneAddSeries_pow, signedStirlingFirst_eq_zero_of_lt hmn]
    simp
  have hE_trunc : ∀ N m, m ≤ N → PowerSeries.coeff m E =
      PowerSeries.coeff m (∑ n ∈ range (N + 1),
        ((M : ℝ) ^ n / (n.factorial : ℝ)) • logOneAddSeries ^ n) := by
    intro N m hm
    rw [hE_coeff, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun n _ hn ↦ ?_
    have hlt : m < n := by simp only [mem_range, not_lt] at hn; omega
    rw [hpow_zero n m hlt, mul_zero]
  have hE_rec : ∀ m, PowerSeries.coeff (m + 1) E * ((m : ℝ) + 1) =
      ((M : ℝ) - (m : ℝ)) * PowerSeries.coeff m E := by
    intro m
    let S : PowerSeries ℝ := ∑ n ∈ range (m + 2),
      ((M : ℝ) ^ n / (n.factorial : ℝ)) • logOneAddSeries ^ n
    have hS_deriv :
        (1 + PowerSeries.X) * PowerSeries.derivative S =
          (M : ℝ) • (∑ n ∈ range (m + 1),
            ((M : ℝ) ^ n / (n.factorial : ℝ)) • logOneAddSeries ^ n) := by
      dsimp only [S]
      rw [map_sum, sum_range_succ']
      have h0 : PowerSeries.derivative
          (((M : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) • logOneAddSeries ^ 0) = 0 := by
        have hd : PowerSeries.derivative (logOneAddSeries ^ 0) = 0 := by
          rw [pow_zero]; exact PowerSeries.derivative_one
        rw [PowerSeries.derivative.map_smul, hd, smul_zero]
      rw [h0, add_zero, mul_sum, smul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.derivative.map_smul, mul_smul_comm, PowerSeries.derivative_pow,
        Nat.add_sub_cancel]
      have hstep :
          (1 + PowerSeries.X) *
            (((n + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ n *
              PowerSeries.derivative logOneAddSeries) =
          ((n + 1 : ℕ) : ℝ) • logOneAddSeries ^ n := by
        calc
          (1 + PowerSeries.X) *
              (((n + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ n *
                PowerSeries.derivative logOneAddSeries)
            = ((n + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ n *
                ((1 + PowerSeries.X) * PowerSeries.derivative logOneAddSeries) := by ring
          _ = ((n + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ n * 1 := by
                rw [one_add_X_mul_derivative_logOneAddSeries]
          _ = ((n + 1 : ℕ) : ℝ) • logOneAddSeries ^ n := by
                rw [mul_one, Algebra.smul_def, map_natCast]
      rw [hstep, smul_smul, smul_smul]
      congr 1
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hc := congrArg (PowerSeries.coeff m) hS_deriv
    rw [add_mul, one_mul, map_add, map_smul, PowerSeries.coeff_derivative] at hc
    have hxmul :
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative S) =
          PowerSeries.coeff m S * (m : ℝ) := by
      cases m with
      | zero => simp
      | succ m' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast
        rfl
    rw [hxmul] at hc
    have hSm1 : PowerSeries.coeff (m + 1) S = PowerSeries.coeff (m + 1) E :=
      (hE_trunc (m + 1) (m + 1) le_rfl).symm
    have hSm : PowerSeries.coeff m S = PowerSeries.coeff m E :=
      (hE_trunc (m + 1) m (Nat.le_succ m)).symm
    have hSm' : PowerSeries.coeff m (∑ n ∈ range (m + 1),
        ((M : ℝ) ^ n / (n.factorial : ℝ)) • logOneAddSeries ^ n) = PowerSeries.coeff m E :=
      (hE_trunc m m le_rfl).symm
    rw [hSm1, hSm, hSm'] at hc
    simp only [smul_eq_mul] at hc
    linarith
  suffices h : ∀ k, PowerSeries.coeff k E = (Nat.choose M k : ℝ) by
    simpa [hE_coeff] using h k
  intro k
  induction k with
  | zero => rw [hE_coeff]; simp
  | succ k ih =>
    have hrec := hE_rec k
    rw [ih] at hrec
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hk1
    rw [hrec]
    by_cases hkM : k < M
    · have hchoose : Nat.choose M (k + 1) * (k + 1) = (M - k) * Nat.choose M k := by
        rw [Nat.choose_succ_right_eq, mul_comm]
      have hchooseR : (Nat.choose M (k + 1) : ℝ) * ((k : ℝ) + 1) =
          ((M : ℝ) - (k : ℝ)) * (Nat.choose M k : ℝ) := by
        have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkM)
        rw [← hsub]
        exact_mod_cast hchoose
      exact hchooseR.symm
    · push Not at hkM
      by_cases heq : M = k
      · subst heq
        simp
      · simp [Nat.choose_eq_zero_of_lt (show M < k by omega),
          Nat.choose_eq_zero_of_lt (show M < k + 1 by omega)]

/-- Scalar identity `log(1 + (exp(X) - 1)) = X` at degree `k` (`main.tex:453`). -/
private lemma coeff_log_exp_sub_one (k : ℕ) :
    ∑ n ∈ Icc 1 k, ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
      PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) =
        if k = 1 then 1 else 0 := by
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  have hsubst : PowerSeries.HasSubst (PowerSeries.exp ℝ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hconst
  have hlog_exp : logOneAddSeries.subst (PowerSeries.exp ℝ - 1) = PowerSeries.X := by
    apply PowerSeries.derivative.ext
    · rw [PowerSeries.derivative_subst hsubst, PowerSeries.derivative_X]
      have hdexp : PowerSeries.derivative (PowerSeries.exp ℝ - 1) = PowerSeries.exp ℝ := by
        rw [map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
      rw [hdexp]
      have h1 : (1 + (PowerSeries.exp ℝ - 1)) *
          (PowerSeries.derivative logOneAddSeries).subst (PowerSeries.exp ℝ - 1) = 1 := by
        have hsub1 := congrArg (PowerSeries.substAlgHom hsubst)
          one_add_X_mul_derivative_logOneAddSeries
        simpa [PowerSeries.coe_substAlgHom, map_mul, map_add, map_one,
          PowerSeries.substAlgHom_X] using hsub1
      have hsimp : (1 : PowerSeries ℝ) + (PowerSeries.exp ℝ - 1) = PowerSeries.exp ℝ := by ring
      rw [hsimp, mul_comm] at h1
      exact h1
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hsubst,
        finsum_eq_single _ 0]
      · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logOneAddSeries,
          PowerSeries.constantCoeff_X]
      · intro d hd
        have hpow0 : PowerSeries.coeff 0 ((PowerSeries.exp ℝ - 1) ^ d) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hconst, zero_pow hd]
        simp [hpow0]
  have hc := congrArg (PowerSeries.coeff k) hlog_exp
  rw [PowerSeries.coeff_X] at hc
  have hg_zero : ∀ n, k < n → PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) = 0 := by
    intro n hkn
    exact coeff_pow_eq_zero_of_lt
      (by simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst]) n k hkn
  have hsubst_coeff : PowerSeries.coeff k (logOneAddSeries.subst (PowerSeries.exp ℝ - 1)) =
      ∑ n ∈ Icc 1 k, ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
        PowerSeries.coeff k ((PowerSeries.exp ℝ - 1) ^ n) := by
    rw [PowerSeries.coeff_subst' hsubst]
    rw [finsum_eq_sum_of_support_subset (s := range (k + 1))]
    · cases k with
      | zero => simp
      | succ k' =>
        rw [sum_range_succ']
        simp only [coeff_logOneAddSeries, ↓reduceIte, zero_smul, add_zero]
        refine sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [mem_range] at hn; rw [mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
        · intro n _
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul]
    · intro n hn
      simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hn
      rw [mem_coe, mem_range]
      by_contra hge
      push Not at hge
      exact hn.2 (hg_zero n (by omega))
  rw [← hsubst_coeff, hc]

/-- Single-generator change-of-variables identity (`main.tex:478-482`):
coefficient of `y^c` (`c ≥ 1`) in `ln(1 + (y / (1 + y)) (e^t - 1))` equals
`((-1)^(c - 1) / c) (e^{ct} - 1)`. -/
private lemma rho_change_of_var_scalar (c : ℕ) (hc : 1 ≤ c) :
    ∑ n ∈ Icc 1 c, (((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
      ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ))) •
        ((PowerSeries.exp ℝ - 1) ^ n) =
      ((-1 : ℝ) ^ (c - 1) / (c : ℝ)) •
        (PowerSeries.rescale (c : ℝ) (PowerSeries.exp ℝ) - 1) := by
  rw [← PowerSeries.exp_pow_eq_rescale_exp]
  have hterm : ∀ n ∈ Icc 1 c,
      ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
        ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ)) =
      ((-1 : ℝ) ^ (c - 1) / (c : ℝ)) * (Nat.choose c n : ℝ) := by
    intro n hn
    rw [mem_Icc] at hn
    have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (c - n) = (-1 : ℝ) ^ (c - 1) := by
      rw [← pow_add]; congr 1; omega
    have hch : c * Nat.choose (c - 1) (n - 1) = Nat.choose c n * n := by
      have h := Nat.add_one_mul_choose_eq (c - 1) (n - 1)
      have hc1 : c - 1 + 1 = c := by omega
      have hn1 : n - 1 + 1 = n := by omega
      rwa [hc1, hn1] at h
    have hchR : (c : ℝ) * (Nat.choose (c - 1) (n - 1) : ℝ) = (Nat.choose c n : ℝ) * (n : ℝ) := by
      exact_mod_cast hch
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hn1 : 1 ≤ n := hn.1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    calc
      ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
          ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ))
        = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (c - n)) *
            ((Nat.choose (c - 1) (n - 1) : ℝ) / (n : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (c - 1) * ((Nat.choose c n : ℝ) / (c : ℝ)) := by
            rw [hsign]; congr 1; rw [div_eq_div_iff hn0 hc0]; linarith
      _ = ((-1 : ℝ) ^ (c - 1) / (c : ℝ)) * (Nat.choose c n : ℝ) := by ring
  calc
    ∑ n ∈ Icc 1 c, (((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
        ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ))) •
          ((PowerSeries.exp ℝ - 1) ^ n)
      = ∑ n ∈ Icc 1 c,
          (((-1 : ℝ) ^ (c - 1) / (c : ℝ)) * (Nat.choose c n : ℝ)) •
            ((PowerSeries.exp ℝ - 1) ^ n) :=
          sum_congr rfl fun n hn ↦ by rw [hterm n hn]
    _ = ((-1 : ℝ) ^ (c - 1) / (c : ℝ)) •
          ∑ n ∈ Icc 1 c, (Nat.choose c n : ℝ) • ((PowerSeries.exp ℝ - 1) ^ n) := by
          rw [smul_sum]
          exact sum_congr rfl fun n _ ↦ by rw [smul_smul]
    _ = ((-1 : ℝ) ^ (c - 1) / (c : ℝ)) • (PowerSeries.exp ℝ ^ c - 1) := by
          congr 1
          have hbin := add_pow (PowerSeries.exp ℝ - 1) (1 : PowerSeries ℝ) c
          rw [sub_add_cancel] at hbin
          rw [hbin, sum_range_succ']
          simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
            add_sub_cancel_right]
          refine sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
          · intro n hn; rw [mem_Icc] at hn; rw [mem_range]; omega
          · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
          · intro n hn; rw [mem_range] at hn
            exact ⟨n + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
          · intro n hn
            rw [mem_Icc] at hn
            rw [Nat.sub_add_cancel hn.1, Algebra.smul_def, map_natCast, mul_comm]

/-- Scalar series `ρ(y) = y / (1 + y) = ∑_{k ≥ 1} (-1)^(k - 1) y^k`. -/
private noncomputable def rhoSeries : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else (-1 : ℝ) ^ (k - 1)

private lemma one_add_X_mul_rhoSeries : (1 + PowerSeries.X) * rhoSeries = PowerSeries.X := by
  ext k
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X]
  cases k with
  | zero => simp [rhoSeries]
  | succ k' =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [rhoSeries, PowerSeries.coeff_mk]
    cases k' with
    | zero => simp
    | succ k'' =>
      have hne : k'' + 2 ≠ 1 := by omega
      simp only [Nat.succ_ne_zero, hne, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_succ]; ring

private def rCoeff (n j : ℕ) : ℝ :=
  if n = 0 then (if j = 0 then 1 else 0)
  else if j < n then 0
  else (-1 : ℝ) ^ (j - n) * (Nat.choose (j - 1) (n - 1) : ℝ)

private lemma coeff_rhoSeries_pow (n j : ℕ) :
    PowerSeries.coeff j (rhoSeries ^ n) = rCoeff n j := by
  induction n generalizing j with
  | zero => simp [rCoeff, PowerSeries.coeff_one]
  | succ n ih =>
    cases n with
    | zero =>
      rw [pow_one]
      cases j <;> simp [rhoSeries, rCoeff]
    | succ n' =>
      have hstep : (1 + PowerSeries.X) * rhoSeries ^ (n' + 2) =
          PowerSeries.X * rhoSeries ^ (n' + 1) := by
        calc
          (1 + PowerSeries.X) * rhoSeries ^ (n' + 2)
            = ((1 + PowerSeries.X) * rhoSeries) * rhoSeries ^ (n' + 1) := by
                rw [pow_succ']; ring
          _ = PowerSeries.X * rhoSeries ^ (n' + 1) := by rw [one_add_X_mul_rhoSeries]
      induction j with
      | zero =>
        have h0 : PowerSeries.coeff 0 rhoSeries = 0 := by simp [rhoSeries]
        rw [coeff_pow_eq_zero_of_lt h0 (n' + 2) 0 (by omega)]
        simp [rCoeff]
      | succ m ihm =>
        have hc := congrArg (PowerSeries.coeff (m + 1)) hstep
        rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, ihm, ih m] at hc
        simp only [rCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hc ⊢
        by_cases hlt : m + 1 < n' + 2
        · simp only [hlt, ↓reduceIte]
          have hlt1 : m < n' + 2 := by omega
          have hlt2 : m < n' + 1 := by omega
          simp only [hlt1, hlt2, ↓reduceIte] at hc
          linarith
        · simp only [hlt, ↓reduceIte]
          by_cases hmlt : m < n' + 2
          · have hmeq : m = n' + 1 := by omega
            subst hmeq
            simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero,
              Nat.choose_self, Nat.cast_one, mul_one, add_zero] at hc ⊢
            simpa using hc
          · have hnot2 : ¬ m < n' + 1 := by omega
            simp only [hmlt, hnot2, ↓reduceIte] at hc
            have h1 : m + 1 - (n' + 2) = (m - (n' + 2)) + 1 := by omega
            have h2 : m - (n' + 1) = (m - (n' + 2)) + 1 := by omega
            have h3 : m - 1 + 1 = m := by omega
            have hch : Nat.choose m (n' + 1) =
                Nat.choose (m - 1) n' + Nat.choose (m - 1) (n' + 1) := by
              conv_lhs => rw [← h3]
              exact Nat.choose_succ_succ (m - 1) n'
            have hchR : (Nat.choose m (n' + 1) : ℝ) =
                (Nat.choose (m - 1) n' : ℝ) + (Nat.choose (m - 1) (n' + 1) : ℝ) := by
              exact_mod_cast hch
            rw [h1, hchR, pow_succ (-1 : ℝ)]
            rw [h2, pow_succ (-1 : ℝ)] at hc
            linarith

private lemma rCoeff_mul (n₁ n₂ j : ℕ) :
    ∑ a ∈ range (j + 1), rCoeff n₁ a * rCoeff n₂ (j - a) = rCoeff (n₁ + n₂) j := by
  have hmul := congrArg (PowerSeries.coeff j) (pow_add rhoSeries n₁ n₂).symm
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  simpa [coeff_rhoSeries_pow] using hmul

private lemma rCoeff_eq_zero_of_lt {n j : ℕ} (h : j < n) : rCoeff n j = 0 := by
  unfold rCoeff
  split_ifs <;> first | rfl | omega

/-- `[y^M] ((1 + y)^M * (y / (1 + y))^n) = 1` for `0 ≤ n ≤ M` (`main.tex:465-468`). -/
private lemma sum_choose_mul_rCoeff {M n : ℕ} (hn : n ≤ M) :
    ∑ j ∈ range (M + 1), (Nat.choose M (M - j) : ℝ) * rCoeff n j = 1 := by
  have hprod : (1 + PowerSeries.X : PowerSeries ℝ) ^ M * rhoSeries ^ n =
      PowerSeries.X ^ n * (1 + PowerSeries.X) ^ (M - n) := by
    have hsplit : (1 + PowerSeries.X : PowerSeries ℝ) ^ M =
        (1 + PowerSeries.X) ^ n * (1 + PowerSeries.X) ^ (M - n) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    rw [hsplit]
    calc
      (1 + PowerSeries.X) ^ n * (1 + PowerSeries.X) ^ (M - n) * rhoSeries ^ n
        = ((1 + PowerSeries.X) * rhoSeries) ^ n * (1 + PowerSeries.X) ^ (M - n) := by
            rw [mul_pow]; ring
      _ = PowerSeries.X ^ n * (1 + PowerSeries.X) ^ (M - n) := by rw [one_add_X_mul_rhoSeries]
  have hbin_coeff : ∀ K m, PowerSeries.coeff m ((1 + PowerSeries.X : PowerSeries ℝ) ^ K) =
      (Nat.choose K m : ℝ) := by
    intro K m
    rw [add_comm, add_pow, map_sum]
    by_cases hm : m ≤ K
    · rw [sum_eq_single m]
      · simp [PowerSeries.coeff_X_pow]
      · intro k _ hk
        rw [one_pow, mul_one, show (Nat.choose K k : PowerSeries ℝ) =
          PowerSeries.C (Nat.choose K k : ℝ) from by simp,
          PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ (hk h.symm).elim), zero_mul]
      · intro h; exact (h (mem_range.mpr (Nat.lt_succ_of_le hm))).elim
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := by rw [mem_range] at hk; omega
      rw [one_pow, mul_one, show (Nat.choose K k : PowerSeries ℝ) =
        PowerSeries.C (Nat.choose K k : ℝ) from by simp,
        PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ (hkm h.symm).elim), zero_mul]
  have hc := congrArg (PowerSeries.coeff M) hprod
  rw [PowerSeries.coeff_X_pow_mul' ((1 + PowerSeries.X) ^ (M - n)) n M,
    ite_eq_left_iff.mpr (fun h ↦ (h hn).elim), hbin_coeff (M - n) (M - n), Nat.choose_self,
    Nat.cast_one, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [← hc]
  refine sum_bij (fun j _ ↦ M - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_range] at hj ⊢; omega
  · intro a ha b hb h; rw [mem_range] at ha hb; omega
  · intro x hx; rw [mem_range] at hx; exact ⟨M - x, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [mem_range] at hj
    rw [hbin_coeff M (M - j), Nat.sub_sub_self (Nat.lt_succ_iff.mp hj), coeff_rhoSeries_pow]

/-- Scalar `expPS (M • log(1 + y)) = (1 + y)^M` in `PowerSeries A`. -/
private lemma expPS_scalar_logOneAdd {A : Type*} [Ring A] [Algebra ℝ A] (M : ℕ) :
    expPS ((M : ℝ) • PowerSeries.map (algebraMap ℝ A) logOneAddSeries) =
      (1 + PowerSeries.X : PowerSeries A) ^ M := by
  ext k
  rw [coeff_expPS]
  have hpow : ∀ n, ((M : ℝ) • PowerSeries.map (algebraMap ℝ A) logOneAddSeries) ^ n =
      (M : ℝ) ^ n • PowerSeries.map (algebraMap ℝ A) (logOneAddSeries ^ n) := fun n ↦ by
    rw [smul_pow, map_pow]
  simp_rw [hpow, coeff_smul_real, smul_smul, PowerSeries.coeff_map, Algebra.algebraMap_eq_smul_one]
  have hsum :
      (∑ n ∈ range (k + 1),
        (1 / (n.factorial : ℝ) * (M : ℝ) ^ n) •
          (PowerSeries.coeff k (logOneAddSeries ^ n) • (1 : A))) =
      (∑ n ∈ range (k + 1),
        ((M : ℝ) ^ n / (n.factorial : ℝ)) *
          PowerSeries.coeff k (logOneAddSeries ^ n)) • (1 : A) := by
    rw [sum_smul]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [hsum, coeff_exp_logOneAddSeries M k, add_comm,
    (PowerSeries.commute_X (1 : PowerSeries A)).symm.add_pow M, map_sum]
  have hC : ∀ j, (Nat.choose M j : PowerSeries A) =
      PowerSeries.C ((Nat.choose M j : ℝ) • (1 : A)) := fun j ↦ by
    rw [← map_natCast PowerSeries.C (Nat.choose M j)]
    congr 1
    rw [Algebra.smul_def, mul_one, map_natCast]
  by_cases hkM : k ≤ M
  · rw [sum_eq_single k]
    · rw [one_pow, mul_one, hC k, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
    · intro j _ hjk
      rw [one_pow, mul_one, hC j, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ (hjk h.symm).elim), zero_mul]
    · intro hk; exact (hk (mem_range.mpr (Nat.lt_succ_of_le hkM))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
    symm
    refine sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by rw [mem_range] at hj; omega
    rw [one_pow, mul_one, hC j, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ (hjk h.symm).elim), zero_mul]

/-! ### Theorem 1 (`thm:closed_form`, `main.tex:412-431`) -/

/-- **Theorem 1 (`thm:closed_form`, `main.tex:412-431`)**: For every `M` and every normalized
weight distribution `∑_γ μ_γ = 1`, the closed-form quasi-probability `qDist M μ` solves the
order-`M` condition `eq:kth_order_constraint` in the formal noncommutative algebra `𝔸`. -/
theorem qDist_isOrderMScheme {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) {μ : ι → ℝ}
    (hμ_sum : ∑ γ : ι, μ γ = 1) :
    IsOrderMScheme M μ (qDist M μ) := by
  let A := FormalNoncommSeries ℝ ι
  let X : ι → PowerSeries A := fun γ ↦
    PowerSeries.mk fun c ↦
      if c = 0 then 0
      else (μ γ * ((-1 : ℝ) ^ (c - 1) / (c : ℝ))) • formalExp ((c : ℝ) • gen γ)
  let logY : PowerSeries A := PowerSeries.map (algebraMap ℝ A) logOneAddSeries
  let U : PowerSeries A := (M : ℝ) • ((∑ γ : ι, X γ) - logY)
  let V : PowerSeries A := (M : ℝ) • logY
  -- Verify `[y^c] (X γ)^b` using `coeff_logOneAddSeries_pow`
  have hX_pow : ∀ γ b c,
      PowerSeries.coeff c ((X γ) ^ b) =
        (μ γ ^ b * ((b.factorial : ℝ) * (signedStirlingFirst c b : ℝ) / (c.factorial : ℝ))) •
          formalExp ((c : ℝ) • gen γ) := by
    intro γ b c
    let φ : PowerSeries ℝ →+* PowerSeries A :=
      { toFun := fun p ↦ PowerSeries.mk fun k ↦
          PowerSeries.coeff k p • formalExp ((k : ℝ) • gen γ)
        map_one' := by
          ext k
          cases k with
          | zero => simp [formalExp_gen_eq_embedGen, PowerSeries.rescale_zero]
          | succ k' => simp [PowerSeries.coeff_one]
        map_mul' := fun p q ↦ by
          apply PowerSeries.ext
          intro k
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_smul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_mul_smul_comm]
          congr 1
          have hadd : formalExp ((j : ℝ) • gen γ) * formalExp (((k - j : ℕ) : ℝ) • gen γ) =
              formalExp ((k : ℝ) • gen γ) := by
            rw [formalExp_gen_eq_embedGen, formalExp_gen_eq_embedGen, formalExp_gen_eq_embedGen,
              ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]
            congr 3
            exact_mod_cast Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
          exact hadd.symm
        map_zero' := by ext k; simp
        map_add' := fun p q ↦ by
          ext k
          simp only [PowerSeries.coeff_mk, map_add, add_smul] }
    have hXφ : X γ = φ (μ γ • logOneAddSeries) := by
      ext k
      simp only [X, φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
        map_smul, coeff_logOneAddSeries, smul_eq_mul]
      split_ifs <;> simp
    rw [hXφ, ← map_pow, smul_pow]
    simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
      map_smul, smul_eq_mul, coeff_logOneAddSeries_pow]
  -- Step 1: Word-expansion on RHS (`main.tex:492-525`)
  have hG_words : PowerSeries.coeff M (expPS ((M : ℝ) • ∑ γ : ι, X γ)) =
      ∑ α : Fin M → ι, qDist M μ α • wordExp α := by
    rw [coeff_expPS_sum_eq_sum_runs M μ X (fun γ c ↦ formalExp ((c : ℝ) • gen γ))
      (fun c b ↦ (signedStirlingFirst c b : ℝ))
      (fun c b h ↦ by rw [signedStirlingFirst_eq_zero_of_lt h, Int.cast_zero]) hX_pow]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [qDist_eq_qWeightOfRuns, qWeightOfRuns_eq_sum, wordExp_eq_runs_prod]
  -- Step 2: Factor `expPS (M • ∑_γ X_γ) = (1 + y)^M * expPS U` (`main.tex:486-490`)
  have hlogY0 : PowerSeries.coeff 0 logY = 0 := by
    simp [logY, PowerSeries.coeff_map, coeff_logOneAddSeries]
  have hX0 : ∀ γ, PowerSeries.coeff 0 (X γ) = 0 := fun γ ↦ by simp [X]
  have hU0 : PowerSeries.coeff 0 U = 0 := by
    simp [U, map_sub, map_sum, hX0, hlogY0]
  have hV0 : PowerSeries.coeff 0 V = 0 := by simp [V, hlogY0]
  have hcomm : Commute U V := by
    apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj ⊢; omega
    · intro a ha b hb h; rw [mem_range] at ha hb; omega
    · intro j hj; rw [mem_range] at hj; exact ⟨k - j, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Nat.sub_sub_self hj_le]
      simp only [V, logY, coeff_smul_real, PowerSeries.coeff_map, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hG_factor :
      expPS ((M : ℝ) • ∑ γ : ι, X γ) = (1 + PowerSeries.X : PowerSeries A) ^ M * expPS U := by
    have hUV : U + V = (M : ℝ) • ∑ γ : ι, X γ := by simp only [U, V, ← smul_add, sub_add_cancel]
    rw [← hUV, expPS_add_of_commute hU0 hV0 hcomm, expPS_scalar_logOneAdd M]
    exact (((Commute.one_right _).add_right (PowerSeries.commute_X _)).pow_right M).eq
  -- Step 3: Change variables `U = M • W(ρ(y))` (`main.tex:448-485`)
  let W : ℕ → A := fun n ↦
    if n = 0 then 0
    else ∑ γ : ι, (μ γ * ((-1 : ℝ) ^ (n - 1) / (n : ℝ))) • ((formalExp (gen γ) - 1) ^ n)
  let Wρ : PowerSeries A := PowerSeries.mk W
  have hWρ0 : PowerSeries.coeff 0 Wρ = 0 := by simp [Wρ, W]
  let Aseq : ℕ → A := fun n ↦ PowerSeries.coeff n (expPS ((M : ℝ) • Wρ))
  have hW_deg : ∀ n, InDegreeGe n (W n) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; exact inDegreeGe_zero _
    · simp only [W, hn0, ↓reduceIte]
      exact inDegreeGe_sum univ fun γ _ ↦ inDegreeGe_smul _
        (inDegreeGe_pow formalExp_inDegreeGe_sub_one n)
  have hU_coeff : ∀ c, PowerSeries.coeff c U =
      ∑ n ∈ range (c + 1), rCoeff n c • PowerSeries.coeff n ((M : ℝ) • Wρ) := by
    intro c
    by_cases hc0 : c = 0
    · subst hc0; simp [hU0, hWρ0]
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      have hL : PowerSeries.coeff c U =
          (M : ℝ) • ∑ γ : ι,
            (μ γ * ((-1 : ℝ) ^ (c - 1) / (c : ℝ))) • (formalExp ((c : ℝ) • gen γ) - 1) := by
        simp only [U, coeff_smul_real, map_sub, map_sum, logY, PowerSeries.coeff_map,
          coeff_logOneAddSeries, hc0, ↓reduceIte, X, PowerSeries.coeff_mk]
        congr 1
        simp_rw [smul_sub, sum_sub_distrib]
        congr 1
        rw [← sum_smul, ← sum_mul, hμ_sum, one_mul, Algebra.algebraMap_eq_smul_one]
      rw [hL, sum_range_succ']
      simp only [coeff_smul_real, Wρ, PowerSeries.coeff_mk, W, ↓reduceIte, smul_zero, add_zero]
      have hR_Icc :
          (∑ k ∈ range c, rCoeff (k + 1) c • ((M : ℝ) • W (k + 1))) =
          (M : ℝ) • ∑ n ∈ Icc 1 c,
            ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ)) • W n := by
        rw [smul_sum]
        refine sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [mem_range] at hk
          have hnot : ¬ c < k + 1 := by omega
          simp only [rCoeff, Nat.succ_ne_zero, ↓reduceIte, hnot, Nat.add_sub_cancel, smul_smul]
          rw [mul_comm]
      rw [hR_Icc]
      congr 1
      have hswap :
          ∑ n ∈ Icc 1 c, ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ)) • W n =
          ∑ γ : ι, μ γ •
            embedGen γ (∑ n ∈ Icc 1 c,
              (((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
                ((-1 : ℝ) ^ (c - n) * (Nat.choose (c - 1) (n - 1) : ℝ))) •
                  ((PowerSeries.exp ℝ - 1) ^ n)) := by
        have hW_ne : ∀ n ∈ Icc 1 c, W n =
            ∑ γ : ι, (μ γ * ((-1 : ℝ) ^ (n - 1) / (n : ℝ))) • ((formalExp (gen γ) - 1) ^ n) := by
          intro n hn; rw [mem_Icc] at hn; simp [W, show n ≠ 0 by omega]
        rw [sum_congr rfl fun n hn ↦ by rw [hW_ne n hn, smul_sum], sum_comm]
        refine sum_congr rfl fun γ _ ↦ ?_
        rw [map_sum, smul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        have hgen1 : formalExp (gen γ) = embedGen γ (PowerSeries.exp ℝ) := by
          simpa using formalExp_gen_eq_embedGen γ 1
        rw [map_smul, map_pow, map_sub, map_one, ← hgen1, smul_smul, smul_smul]
        congr 1; ring
      rw [hswap]
      refine sum_congr rfl fun γ _ ↦ ?_
      rw [rho_change_of_var_scalar c hc1, map_smul, map_sub, map_one,
        ← formalExp_gen_eq_embedGen γ c, smul_smul]
  have hU_pow_eq : ∀ k j,
      PowerSeries.coeff j (U ^ k) =
        ∑ n ∈ range (j + 1), rCoeff n j • PowerSeries.coeff n (((M : ℝ) • Wρ) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [pow_zero, pow_zero, PowerSeries.coeff_one, sum_eq_single 0]
      · simp [rCoeff]
      · intro n _ hn; simp [PowerSeries.coeff_one, hn]
      · intro h; exact (h (mem_range.mpr (Nat.succ_pos _))).elim
    | succ k ih =>
      intro j
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp_rw [ih, hU_coeff, sum_mul, mul_sum, smul_mul_smul_comm]
      have hpad :
          (∑ a ∈ range (j + 1),
            ∑ n₁ ∈ range (a + 1), ∑ n₂ ∈ range (j - a + 1),
              (rCoeff n₁ a * rCoeff n₂ (j - a)) •
                (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                  PowerSeries.coeff n₂ ((M : ℝ) • Wρ))) =
          ∑ a ∈ range (j + 1),
            ∑ n₁ ∈ range (j + 1), ∑ n₂ ∈ range (j + 1),
              (rCoeff n₁ a * rCoeff n₂ (j - a)) •
                (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                  PowerSeries.coeff n₂ ((M : ℝ) • Wρ)) := by
        refine sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ j := Nat.lt_succ_iff.mp (mem_range.mp ha)
        have h1 : ∀ n₁ ∈ range (j + 1),
            (∑ n₂ ∈ range (j - a + 1),
              (rCoeff n₁ a * rCoeff n₂ (j - a)) •
                (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                  PowerSeries.coeff n₂ ((M : ℝ) • Wρ))) =
            ∑ n₂ ∈ range (j + 1),
              (rCoeff n₁ a * rCoeff n₂ (j - a)) •
                (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                  PowerSeries.coeff n₂ ((M : ℝ) • Wρ)) := fun n₁ _ ↦
          sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun n₂ _ hnot ↦ by
            have h0 : rCoeff n₂ (j - a) = 0 :=
              rCoeff_eq_zero_of_lt (by simp only [mem_range, not_lt] at hnot; omega)
            rw [h0, mul_zero, zero_smul]
        refine (sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) ?_).trans
          (sum_congr rfl h1)
        intro n₁ _ hnot
        refine sum_eq_zero fun n₂ _ ↦ ?_
        rw [rCoeff_eq_zero_of_lt (by simp only [mem_range, not_lt] at hnot; omega), zero_mul,
          zero_smul]
      rw [hpad, sum_comm]
      conv_lhs => arg 2; ext n₁; rw [sum_comm]
      have hcollapse :
          (∑ n₁ ∈ range (j + 1), ∑ n₂ ∈ range (j + 1), ∑ a ∈ range (j + 1),
            (rCoeff n₁ a * rCoeff n₂ (j - a)) •
              (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                PowerSeries.coeff n₂ ((M : ℝ) • Wρ))) =
          ∑ n₁ ∈ range (j + 1), ∑ n₂ ∈ range (j + 1),
            rCoeff (n₁ + n₂) j •
              (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                PowerSeries.coeff n₂ ((M : ℝ) • Wρ)) := by
        refine sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun n₂ _ ↦ ?_
        rw [← sum_smul, rCoeff_mul]
      rw [hcollapse]
      symm
      simp_rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        smul_sum]
      let T : Finset (ℕ × ℕ) := (range (j + 1)) ×ˢ (range (j + 1))
      let Tle : Finset (ℕ × ℕ) := T.filter fun p ↦ p.1 + p.2 ≤ j
      have hT :
          (∑ n₁ ∈ range (j + 1), ∑ n₂ ∈ range (j + 1),
            rCoeff (n₁ + n₂) j •
              (PowerSeries.coeff n₁ (((M : ℝ) • Wρ) ^ k) *
                PowerSeries.coeff n₂ ((M : ℝ) • Wρ))) =
          ∑ p ∈ Tle,
            rCoeff (p.1 + p.2) j •
              (PowerSeries.coeff p.1 (((M : ℝ) • Wρ) ^ k) *
                PowerSeries.coeff p.2 ((M : ℝ) • Wρ)) := by
        rw [← sum_product']
        symm
        refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
        have hgt : j < p.1 + p.2 := by
          simp only [Tle, mem_filter] at hnot
          exact not_le.mp fun h ↦ hnot ⟨hp, h⟩
        rw [rCoeff_eq_zero_of_lt hgt, zero_smul]
      rw [hT, sum_sigma']
      refine sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨n, n₁⟩ hp
        simp only [mem_sigma, mem_range] at hp
        simp only [Tle, T, mem_filter, mem_product, mem_range]; omega
      · rintro ⟨n₁, a₁⟩ h1 ⟨n₂, a₂⟩ h2 heq
        simp only [mem_sigma, mem_range] at h1 h2
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
      · rintro ⟨a, b⟩ hp
        simp only [Tle, T, mem_filter, mem_product, mem_range] at hp
        refine ⟨⟨a + b, a⟩, ?_, by simp⟩
        simp only [mem_sigma, mem_range]; omega
      · rintro ⟨n, a⟩ hp
        simp only [mem_sigma, mem_range] at hp
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hp.2)]
  have hexpU_coeff : ∀ j,
      PowerSeries.coeff j (expPS U) = ∑ n ∈ range (j + 1), rCoeff n j • Aseq n := by
    intro j
    rw [coeff_expPS]
    simp_rw [hU_pow_eq, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hA_eq : Aseq n = ∑ k ∈ range (j + 1),
        (1 / (k.factorial : ℝ)) • PowerSeries.coeff n (((M : ℝ) • Wρ) ^ k) :=
      coeff_expPS_eq_sum_of_le (by simp [hWρ0]) hn_le
    rw [hA_eq, smul_sum]
    refine sum_congr rfl fun k _ ↦ by rw [smul_smul, smul_smul, mul_comm]
  -- Step 4: Extract `[y^M]` of `(1 + y)^M * expPS U` (`main.tex:465-469`, Eq. `eq:yMextract`)
  have hLHS_yM :
      PowerSeries.coeff M ((1 + PowerSeries.X : PowerSeries A) ^ M * expPS U) =
        ∑ n ∈ range (M + 1), Aseq n := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hbinA : ∀ m ≤ M, PowerSeries.coeff m ((1 + PowerSeries.X : PowerSeries A) ^ M) =
        (Nat.choose M m : ℝ) • (1 : A) := by
      intro m hm
      rw [add_comm, (PowerSeries.commute_X (1 : PowerSeries A)).symm.add_pow M, map_sum,
        sum_eq_single m]
      · have hC : (Nat.choose M m : PowerSeries A) =
            PowerSeries.C ((Nat.choose M m : ℝ) • (1 : A)) := by
          rw [← map_natCast PowerSeries.C (Nat.choose M m)]
          congr 1
          rw [Algebra.smul_def, mul_one, map_natCast]
        rw [one_pow, mul_one, hC, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
      · intro k _ hk
        have hC : (Nat.choose M k : PowerSeries A) =
            PowerSeries.C ((Nat.choose M k : ℝ) • (1 : A)) := by
          rw [← map_natCast PowerSeries.C (Nat.choose M k)]
          congr 1
          rw [Algebra.smul_def, mul_one, map_natCast]
        rw [one_pow, mul_one, hC, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ (hk h.symm).elim), zero_mul]
      · intro h; exact (h (mem_range.mpr (Nat.lt_succ_of_le hm))).elim
    have hflip :
        ∑ x ∈ range (M + 1),
          PowerSeries.coeff x ((1 + PowerSeries.X : PowerSeries A) ^ M) *
            PowerSeries.coeff (M - x) (expPS U) =
        ∑ j ∈ range (M + 1),
          (Nat.choose M (M - j) : ℝ) • ∑ n ∈ range (j + 1), rCoeff n j • Aseq n := by
      refine sum_bij (fun x _ ↦ M - x) ?_ ?_ ?_ ?_
      · intro x hx; rw [mem_range] at hx ⊢; omega
      · intro a ha b hb h; rw [mem_range] at ha hb; omega
      · intro j hj; rw [mem_range] at hj
        exact ⟨M - j, mem_range.mpr (by omega), by omega⟩
      · intro x hx
        rw [mem_range] at hx
        rw [hbinA x (Nat.lt_succ_iff.mp hx), Nat.sub_sub_self (Nat.lt_succ_iff.mp hx),
          smul_mul_assoc, one_mul, hexpU_coeff]
    rw [hflip]
    have hpad :
        (∑ j ∈ range (M + 1),
          (Nat.choose M (M - j) : ℝ) • ∑ n ∈ range (j + 1), rCoeff n j • Aseq n) =
        ∑ j ∈ range (M + 1), ∑ n ∈ range (M + 1),
          ((Nat.choose M (M - j) : ℝ) * rCoeff n j) • Aseq n := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [smul_sum]
      refine (sum_congr rfl fun n _ ↦ by rw [smul_smul]).trans ?_
      exact sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun n _ hnot ↦ by
        rw [rCoeff_eq_zero_of_lt (by simp only [mem_range, not_lt] at hnot; omega), mul_zero,
          zero_smul]
    rw [hpad, sum_comm]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [← sum_smul, sum_choose_mul_rCoeff (Nat.lt_succ_iff.mp (mem_range.mp hn)), one_smul]
  -- Step 5: Show `∑_{n=0}^M Aseq n ≡ formalExp (M • weightedGen μ) (mod 𝔸_{≥ M + 1})`
  have hsumW_mod : ModEqDeg M (∑ n ∈ Icc 1 M, W n) (weightedGen μ) := by
    rw [modEqDeg_iff]
    intro w hw
    have hsum_eq :
        (∑ n ∈ Icc 1 M, W n) =
        ∑ γ : ι, μ γ • embedGen γ (∑ n ∈ Icc 1 M,
          ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) • ((PowerSeries.exp ℝ - 1) ^ n)) := by
      have hW_ne : ∀ n ∈ Icc 1 M, W n =
          ∑ γ : ι, (μ γ * ((-1 : ℝ) ^ (n - 1) / (n : ℝ))) • ((formalExp (gen γ) - 1) ^ n) := by
        intro n hn; rw [mem_Icc] at hn; simp [W, show n ≠ 0 by omega]
      rw [sum_congr rfl hW_ne, sum_comm]
      refine sum_congr rfl fun γ _ ↦ ?_
      rw [map_sum, smul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      have hgen1 : formalExp (gen γ) = embedGen γ (PowerSeries.exp ℝ) := by
        simpa using formalExp_gen_eq_embedGen γ 1
      rw [map_smul, map_pow, map_sub, map_one, ← hgen1, smul_smul]
    rw [hsum_eq, weightedGen_eq_sum, coeff_sum, coeff_sum]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [coeff_smul, coeff_smul]
    congr 1
    rw [coeff_embedGen, coeff_gen]
    by_cases hrep : w = List.replicate w.length γ
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hrep).elim), map_sum]
      simp only [map_smul, smul_eq_mul]
      have hsub : ∑ n ∈ Icc 1 M, ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
          PowerSeries.coeff w.length ((PowerSeries.exp ℝ - 1) ^ n) =
          ∑ n ∈ Icc 1 w.length, ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) *
          PowerSeries.coeff w.length ((PowerSeries.exp ℝ - 1) ^ n) := by
        symm
        refine sum_subset (Icc_subset_Icc_right hw) fun n hn hnot ↦ ?_
        rw [mem_Icc] at hn hnot
        have hconst : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by
          simp [PowerSeries.constantCoeff_exp]
        rw [coeff_pow_eq_zero_of_lt
          (by simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst])
          n w.length (by omega), mul_zero]
      rw [hsub, coeff_log_exp_sub_one w.length]
      by_cases hl : w.length = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hl).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (by rw [hrep, hl]; rfl)).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hl h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hl (by rw [h]; rfl)).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hrep h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hrep (by rw [h]; rfl)).elim)]
  have hWpow_deg : ∀ k m, InDegreeGe m (PowerSeries.coeff m (Wρ ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro m; rw [pow_zero, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm; exact inDegreeGe_zero _
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]; exact inDegreeGe_of_zero m
    | succ k ihk =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine inDegreeGe_sum (range (m + 1)) fun a ha ↦ ?_
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
      dsimp only
      rw [show PowerSeries.coeff (m - a) Wρ = W (m - a) from PowerSeries.coeff_mk _ _]
      have hmul := inDegreeGe_mul (ihk a) (hW_deg (m - a))
      rwa [Nat.add_sub_of_le ha_le] at hmul
  have hsum_Wpow_mod : ∀ k, ModEqDeg M (∑ n ∈ range (M + 1), PowerSeries.coeff n (Wρ ^ k))
      ((∑ n ∈ Icc 1 M, W n) ^ k) := by
    intro k
    rw [modEqDeg_iff]
    induction k with
    | zero =>
      intro u _
      rw [pow_zero, pow_zero, sum_eq_single 0]
      · simp
      · intro n _ hn; simp [PowerSeries.coeff_one, hn]
      · intro h; exact (h (mem_range.mpr (Nat.succ_pos _))).elim
    | succ k ih =>
      intro u hu
      conv_rhs => rw [pow_succ, coeff_mul]
      have hL :
          (∑ n ∈ range (M + 1), PowerSeries.coeff n (Wρ ^ (k + 1))).coeff u =
          ∑ j ∈ range (u.length + 1),
            ∑ a ∈ range (M + 1), ∑ b ∈ range (M + 1),
              (if a + b ≤ M then
                (PowerSeries.coeff a (Wρ ^ k)).coeff (u.take j) * (W b).coeff (u.drop j)
              else 0) := by
        rw [coeff_sum]
        have hinner : ∀ n, (PowerSeries.coeff n (Wρ ^ (k + 1))).coeff u =
            ∑ j ∈ range (u.length + 1), ∑ a ∈ range (n + 1),
              (PowerSeries.coeff a (Wρ ^ k)).coeff (u.take j) * (W (n - a)).coeff (u.drop j) := by
          intro n
          rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            coeff_sum]
          have hterm : ∀ a ∈ range (n + 1),
              (PowerSeries.coeff a (Wρ ^ k) * PowerSeries.coeff (n - a) Wρ).coeff u =
              ∑ j ∈ range (u.length + 1),
                (PowerSeries.coeff a (Wρ ^ k)).coeff (u.take j) * (W (n - a)).coeff (u.drop j) := by
            intro a _
            rw [coeff_mul]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [show PowerSeries.coeff (n - a) Wρ = W (n - a) from PowerSeries.coeff_mk _ _]
          rw [sum_congr rfl hterm, sum_comm]
        rw [sum_congr rfl fun n _ ↦ hinner n, sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        let T : Finset (ℕ × ℕ) := (range (M + 1)) ×ˢ (range (M + 1))
        rw [← sum_product']
        symm
        rw [← sum_filter]
        symm
        rw [sum_sigma']
        refine sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
        · rintro ⟨n, a⟩ hp
          simp only [mem_sigma, mem_range] at hp
          simp only [mem_filter, mem_product, mem_range]; omega
        · rintro ⟨n₁, a₁⟩ h1 ⟨n₂, a₂⟩ h2 heq
          simp only [mem_sigma, mem_range] at h1 h2
          simp only [Prod.mk.injEq] at heq
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
        · rintro ⟨a, b⟩ hp
          simp only [mem_filter, mem_product, mem_range] at hp
          refine ⟨⟨a + b, a⟩, ?_, by simp⟩
          simp only [mem_sigma, mem_range]; omega
        · rintro ⟨n, a⟩ _; rfl
      rw [hL]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ u.length := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdrop :
          ∀ a ∈ range (M + 1), ∀ b ∈ range (M + 1),
            (if a + b ≤ M then
              (PowerSeries.coeff a (Wρ ^ k)).coeff (u.take j) * (W b).coeff (u.drop j)
            else 0) =
            (PowerSeries.coeff a (Wρ ^ k)).coeff (u.take j) * (W b).coeff (u.drop j) := by
        intro a _ b _
        split_ifs with hab
        · rfl
        · push Not at hab
          by_cases ha : (u.take j).length < a
          · rw [inDegreeGe_iff.mp (hWpow_deg k a) _ ha, zero_mul]
          · have hb : (u.drop j).length < b := by
              rw [List.length_take_of_le hj_le] at ha
              rw [List.length_drop]; omega
            rw [inDegreeGe_iff.mp (hW_deg b) _ hb, mul_zero]
      rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hdrop a ha b hb, ← sum_mul_sum]
      congr 1
      · rw [← coeff_sum]
        exact ih (u.take j) (by rw [List.length_take_of_le hj_le]; omega)
      · rw [coeff_sum, sum_range_succ']
        simp only [W, ↓reduceIte, coeff_zero, add_zero]
        refine sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [mem_range] at hn; rw [mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
        · intro n _; rfl
  have hsumA_mod : ModEqDeg M (∑ n ∈ range (M + 1), Aseq n)
      (formalExp ((M : ℝ) • weightedGen μ)) := by
    rw [modEqDeg_iff]
    intro w hw
    rw [coeff_sum]
    have hA_exp : ∀ n ∈ range (M + 1), (Aseq n).coeff w =
        ∑ k ∈ range (M + 1),
          ((M : ℝ) ^ k / (k.factorial : ℝ)) * (PowerSeries.coeff n (Wρ ^ k)).coeff w := by
      intro n hn
      have h1 : Aseq n = ∑ k ∈ range (M + 1),
          (1 / (k.factorial : ℝ)) • PowerSeries.coeff n (((M : ℝ) • Wρ) ^ k) :=
        coeff_expPS_eq_sum_of_le (by simp [hWρ0]) (Nat.lt_succ_iff.mp (mem_range.mp hn))
      rw [h1, coeff_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [smul_pow, coeff_smul_real, smul_smul, coeff_smul]
      congr 1; ring
    rw [sum_congr rfl hA_exp, sum_comm]
    have hstep :
        (∑ k ∈ range (M + 1), ∑ n ∈ range (M + 1),
          ((M : ℝ) ^ k / (k.factorial : ℝ)) * (PowerSeries.coeff n (Wρ ^ k)).coeff w) =
        ∑ k ∈ range (M + 1),
          ((M : ℝ) ^ k / (k.factorial : ℝ)) * ((weightedGen μ) ^ k).coeff w := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sum, ← coeff_sum, modEqDeg_iff.mp (hsum_Wpow_mod k) w hw]
      exact congrArg _ (modEqDeg_iff.mp (modEqDeg_pow hsumW_mod k) w hw)
    rw [hstep, coeff_formalExp]
    symm
    refine (sum_congr rfl fun k _ ↦ ?_).trans
      (sum_subset (fun k hk ↦ mem_range.mpr (by rw [mem_range] at hk; omega)) ?_)
    · rw [smul_pow, coeff_smul]; ring
    · intro k _ hnot
      have hlt : w.length < k := by simp only [mem_range, not_lt] at hnot; omega
      rw [inDegreeGe_iff.mp (inDegreeGe_pow (inDegreeGe_weightedGen μ) k) w hlt, mul_zero]
  rw [isOrderMScheme_iff, ← hG_words, hG_factor, hLHS_yM]
  exact hsumA_mod

/-- Normalization of the PRHS quasi-probability distribution (`main.tex:174, 607`):
`∑_{α ∈ Ω^M} q_M(α) = 1`. -/
theorem sum_qDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) {μ : ι → ℝ}
    (hμ_sum : ∑ γ : ι, μ γ = 1) :
    ∑ α : Fin M → ι, qDist M μ α = 1 := by
  have hord := modEqDeg_iff.mp (isOrderMScheme_iff.mp (qDist_isOrderMScheme M hμ_sum))
    [] (Nat.zero_le M)
  rw [coeff_sum, coeff_formalExp_nil] at hord
  simpa [coeff_smul, coeff_wordExp_nil] using hord

end Papers.arxiv_2608_29756

end
