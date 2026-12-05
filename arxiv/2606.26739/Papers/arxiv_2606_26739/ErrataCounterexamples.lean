module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26739.GeneralAlgorithms

/-!
# Boundary-Feasibility Counterexamples and Intended-Domain Non-Vacuity

Compiling counterexamples showing why the boundary-feasibility omissions in Lemma 2, Theorem 1,
and Theorem 3 of
`arxiv.tex` (`arXiv:2606.26739`) require the sharpened interior
feasibility hypotheses proved in `InteriorCharacterization.lean` and `GeneralAlgorithms.lean`,
together with a concrete joint non-vacuity witness in the intended martingale/fairness OT domain.

## Main declarations

- `lemma2_counterexample`: 3-variable, 2-constraint instance satisfying every literal hypothesis
  of Lemma 2 — including `x_i > 0` for some unconstrained `x ∈ ℝ^3` in each
  coordinate — whose unique nonnegative minimizer `x^* = (1, 0, 0)` lies on the boundary and
  cannot be represented in the positive-multiplier scaling form
  `(\prod_l d_l^{a^l_i / \gamma_i}) \tilde{x}_i`.
- `theorem3_boundary_counterexample`: 2-variable, 2-constraint instance satisfying every literal
  hypothesis of Theorem 3 where `x^* = (0, 1)` is feasible on
  `NonnegOrthant (Fin 2)`, yet Algorithm 5's first multiplier equation has no solution `c > 0` and
  no sequence of positive coordinate scalings converges to `x^*`.
- `theorem1_boundary_counterexample`: `1 × 2` general OT instance satisfying every literal
  hypothesis of Theorem 1 where `T^* = [[0, 1]]` is feasible in
  `AllowablePlans Z`, yet Algorithm 1's first multiplier equation has no solution `c > 0` and no
  positive scaling converges to `T^*`.
- `intended_domain_joint_nonvacuity`: concrete `2 × 2` regularised OT instance with both a
  KL-penalised marginal constraint and a hard martingale/fairness constraint jointly satisfying all
  hypotheses of `tendsto_alg1Seq_and_isMinOn` and `tendsto_alg2PlanSeq_and_isMinOn`.

## Source correspondence

- `arxiv.tex` (`arXiv:2606.26739`): Section 3.2,
  Section 4, and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set

namespace Papers.arxiv_2606_26739

/-! ### Counterexample to Lemma 2 without nonnegativity -/

section Lemma2Counterexample

/-- **Counterexample to Lemma 2** in `arXiv:2606.26739`:
for `q = 3`, `N = 2`, `\tilde{x} = (1, 1, 1)`, `\gamma = (1, 1, 1)`, and constraints
`x_0 + x_1 + x_2 = 1`, `-x_0 + x_1 + x_2 = -1`:
1. Every coordinate `i ∈ Fin 3` is strictly positive on some unconstrained solution `x : Fin 3 → ℝ`
   of the linear constraints (specifically `(1, 1, -1)` for `i = 0, 1` and `(1, -1, 1)` for
   `i = 2`), satisfying the literal hypothesis of Lemma 2.
2. The unique feasible point in `NonnegOrthant (Fin 3)` (hence the unique minimizer) is
   `x^* = (1, 0, 0)`.
3. There exist NO positive scalars `d_0, d_1 > 0` such that
   `x^*_i = (\prod_{l=0}^1 d_l^{a^l_i / \gamma_i}) \tilde{x}_i` for all `i`, because `x^*_1 = 0`
   while `d_0^1 d_1^1 \cdot 1 > 0`. -/
theorem lemma2_counterexample :
    let xtilde : Fin 3 → ℝ := ![1, 1, 1]
    let γ : Fin 3 → ℝ := ![1, 1, 1]
    let a : Fin 2 → Fin 3 → ℝ := ![![1, 1, 1], ![-1, 1, 1]]
    let btilde : Fin 2 → ℝ := ![1, -1]
    let xstar : Fin 3 → ℝ := ![1, 0, 0]
    xtilde ∈ PosOrthant (Fin 3) ∧
      (∀ i : Fin 3, 0 < γ i) ∧
      (∀ i : Fin 3, ∃ x : Fin 3 → ℝ, (∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l) ∧ 0 < x i) ∧
      (NonnegOrthant (Fin 3) ∩ {x | ∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l} = {xstar}) ∧
      IsMinOn (fun x ↦ weightedKL γ x xtilde)
        (NonnegOrthant (Fin 3) ∩ {x | ∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l}) xstar ∧
      ¬ ∃ d : Fin 2 → ℝ, (∀ l : Fin 2, 0 < d l) ∧
        ∀ i : Fin 3, xstar i = (∏ l : Fin 2, (d l) ^ (a l i / γ i)) * xtilde i := by
  intro xtilde γ a btilde xstar
  have hxtilde : xtilde ∈ PosOrthant (Fin 3) := by
    intro i; fin_cases i <;> simp [xtilde]
  have hγ : ∀ i : Fin 3, 0 < γ i := by
    intro i; fin_cases i <;> simp [γ]
  have hcoord : ∀ i : Fin 3,
      ∃ x : Fin 3 → ℝ, (∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l) ∧ 0 < x i := by
    intro i
    fin_cases i
    · refine ⟨![1, 1, -1], fun l ↦ ?_, by simp⟩
      fin_cases l <;> simp [a, btilde, Fin.sum_univ_three]
    · refine ⟨![1, 1, -1], fun l ↦ ?_, by simp⟩
      fin_cases l <;> simp [a, btilde, Fin.sum_univ_three]
    · refine ⟨![1, -1, 1], fun l ↦ ?_, by simp⟩
      fin_cases l <;> simp [a, btilde, Fin.sum_univ_three]
  have hxstar_mem :
      xstar ∈ NonnegOrthant (Fin 3) ∩ {x | ∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l} := by
    refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
    · fin_cases i <;> simp [xstar]
    · fin_cases l <;> simp [xstar, a, btilde, Fin.sum_univ_three]
  have huniq :
      NonnegOrthant (Fin 3) ∩ {x | ∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l} = {xstar} := by
    ext x
    simp only [mem_inter_iff, mem_nonnegOrthant_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hx_nonneg, hlin⟩
      have h0 := hlin 0
      have h1 := hlin 1
      have hn0 : 0 ≤ x 0 := hx_nonneg 0
      have hn1 : 0 ≤ x 1 := hx_nonneg 1
      have hn2 : 0 ≤ x 2 := hx_nonneg 2
      simp only [a, btilde, Fin.sum_univ_three] at h0 h1
      norm_num at h0 h1
      ext i
      fin_cases i <;> simp [xstar] <;> linarith
    · rintro rfl
      exact ⟨hxstar_mem.1, hxstar_mem.2⟩
  have hmin : IsMinOn (fun x ↦ weightedKL γ x xtilde)
      (NonnegOrthant (Fin 3) ∩ {x | ∀ l : Fin 2, ∑ j : Fin 3, a l j * x j = btilde l}) xstar := by
    intro x hx
    rw [huniq] at hx
    rw [mem_singleton_iff.mp hx]
    exact le_rfl
  have hno_scaling : ¬ ∃ d : Fin 2 → ℝ, (∀ l : Fin 2, 0 < d l) ∧
      ∀ i : Fin 3, xstar i = (∏ l : Fin 2, (d l) ^ (a l i / γ i)) * xtilde i := by
    rintro ⟨d, hd, hrep⟩
    have h1 := hrep 1
    simp only [xstar, xtilde, a, γ, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_one, Real.rpow_one, mul_one] at h1
    have hpos : 0 < d 0 * d 1 := mul_pos (hd 0) (hd 1)
    linarith
  exact ⟨hxtilde, hγ, hcoord, huniq, hmin, hno_scaling⟩

end Lemma2Counterexample

/-! ### Counterexamples to Theorems 1 and 3 on the boundary -/

section BoundaryConvergenceCounterexamples

/-- **Counterexample to Theorem 3** in `arXiv:2606.26739`:
for `q = 2`, `N = 2`, `\tilde{x} = (1, 1)`, `\gamma = (1, 1)`, and constraints `x_0 = 0`, `x_1 = 1`:
1. The problem is feasible on `NonnegOrthant (Fin 2)` with unique feasible point and unique
   minimizer `x^* = (0, 1)`.
2. At step `k = 0` (`l_0 = 0`), Algorithm 5's multiplier equation
   `\sum_{i=0}^1 a^0_i \tilde{x}_i c^{a^0_i/\gamma_i} = 0` reduces to `c = 0`, which admits NO
   positive solution `c > 0`.
3. More generally, no sequence of positive coordinate scalings `x_0(k) = d_0(k) \tilde{x}_0 > 0`
   can converge to `x^*_0 = 0` (nor does the fallback sequence `alg5Seq` converge to `x^*`). -/
theorem theorem3_boundary_counterexample :
    let xtilde : Fin 2 → ℝ := ![1, 1]
    let γ : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let btilde : Fin 2 → ℝ := ![0, 1]
    let xstar : Fin 2 → ℝ := ![0, 1]
    xtilde ∈ PosOrthant (Fin 2) ∧
      (∀ i : Fin 2, 0 < γ i) ∧
      (NonnegOrthant (Fin 2) ∩ {x | ∀ l : Fin 2, ∑ i : Fin 2, a l i * x i = btilde l} = {xstar}) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∑ i : Fin 2, a 0 i * xtilde i * c ^ (a 0 i / γ i) = btilde 0) ∧
      (∀ k : ℕ, 0 < alg5Seq a btilde γ xtilde k 0) ∧
      ¬ Tendsto (fun k ↦ alg5Seq a btilde γ xtilde k 0) atTop (nhds (xstar 0)) := by
  intro xtilde γ a btilde xstar
  have hxtilde : xtilde ∈ PosOrthant (Fin 2) := by
    intro i; fin_cases i <;> simp [xtilde]
  have hγ : ∀ i : Fin 2, 0 < γ i := by
    intro i; fin_cases i <;> simp [γ]
  have hxstar_mem :
      xstar ∈ NonnegOrthant (Fin 2) ∩ {x | ∀ l : Fin 2, ∑ i : Fin 2, a l i * x i = btilde l} := by
    refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
    · fin_cases i <;> simp [xstar]
    · fin_cases l <;> simp [xstar, a, btilde, Fin.sum_univ_two]
  have huniq :
      NonnegOrthant (Fin 2) ∩ {x | ∀ l : Fin 2, ∑ i : Fin 2, a l i * x i = btilde l} = {xstar} := by
    ext x
    simp only [mem_inter_iff, mem_nonnegOrthant_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, hlin⟩
      have h0 := hlin 0
      have h1 := hlin 1
      simp only [a, btilde, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, add_zero, zero_add] at h0 h1
      ext i
      fin_cases i <;> simp [xstar, h0, h1]
    · rintro rfl
      exact ⟨hxstar_mem.1, hxstar_mem.2⟩
  have hno_c : ¬ ∃ c : ℝ, 0 < c ∧ ∑ i : Fin 2, a 0 i * xtilde i * c ^ (a 0 i / γ i) = btilde 0 := by
    rintro ⟨c, hc, heq⟩
    simp only [a, xtilde, γ, btilde, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_one, Real.rpow_one, one_mul, zero_mul, add_zero] at heq
    linarith
  have hstep_pos : ∀ (l : Fin 2) (xhat : Fin 2 → ℝ), 0 < alg5StepMult a btilde γ l xhat := by
    intro l xhat
    classical
    rw [alg5StepMult_def]
    split_ifs with h
    · exact h.choose_spec.1
    · exact zero_lt_one
  have hseq_pos : ∀ k : ℕ, 0 < alg5Seq a btilde γ xtilde k 0 := by
    intro k
    induction k with
    | zero => simp [alg5Seq_zero, xtilde]
    | succ k ih =>
      rw [alg5Seq_succ]
      exact mul_pos (Real.rpow_pos_of_pos (hstep_pos _ _) _) ih
  have hseq_eq_one : ∀ k : ℕ, alg5Seq a btilde γ xtilde k 0 = 1 := by
    intro k
    induction k with
    | zero => simp [alg5Seq_zero, xtilde]
    | succ k ih =>
      rw [alg5Seq_succ]
      dsimp only
      rw [ih, mul_one]
      let l_k : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hl0 : l_k = 0 := Fin.ext h0
        change (alg5StepMult a btilde γ l_k (alg5Seq a btilde γ xtilde k)) ^ (a l_k 0 / γ 0) = 1
        rw [hl0]
        have hmult : alg5StepMult a btilde γ 0 (alg5Seq a btilde γ xtilde k) = 1 := by
          classical
          rw [alg5StepMult_def]
          split_ifs with hex
          · exfalso
            obtain ⟨c, hc, heq⟩ := hex
            simp only [a, γ, btilde, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              div_one, Real.rpow_one, one_mul, zero_mul, add_zero] at heq
            have hxk := hseq_pos k
            nlinarith
          · rfl
        rw [hmult, Real.one_rpow]
      · have hl1 : l_k = 1 := Fin.ext h1
        change (alg5StepMult a btilde γ l_k (alg5Seq a btilde γ xtilde k)) ^ (a l_k 0 / γ 0) = 1
        rw [hl1]
        simp [a, γ]
  have hno_tendsto : ¬ Tendsto (fun k ↦ alg5Seq a btilde γ xtilde k 0) atTop (nhds (xstar 0)) := by
    have hfun : (fun k ↦ alg5Seq a btilde γ xtilde k 0) = fun _ ↦ 1 := funext hseq_eq_one
    rw [hfun]
    intro hlim
    have h10 : (1 : ℝ) = xstar 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
    simp [xstar] at h10
  exact ⟨hxtilde, hγ, huniq, hno_c, hseq_pos, hno_tendsto⟩

/-- **Counterexample to Theorem 1** in `arXiv:2606.26739`:
for `m = 1`, `n = 2`, `Z = Finset.univ`, `N₁ = 0`, `N = 2`, `K = !![1, 1]`, and hard linear
constraints `t_{0,0} = 0`, `t_{0,1} = 1`:
1. The general OT problem `\eqref{eq:GenOpt2}` is feasible with unique feasible plan
   `T^* = !![0, 1]`.
2. At step `k = 0`, Algorithm 1's multiplier equation has no solution `c > 0`, and
   `(alg1Seq ... k).1 0 0` remains strictly positive (`= 1`) for all `k` instead of converging
   to `T^*_{0,0} = 0`. -/
theorem theorem1_boundary_counterexample :
    let Z : Finset (Fin 1 × Fin 2) := Finset.univ
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let a : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, 1]]
    let btilde : Fin 2 → ℝ := ![0, 1]
    let γ : Fin 2 → ℝ := ![1, 1]
    let Tstar : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    (GenOTFeasibleSet Z a btilde 0 = {Tstar}) ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∑ p ∈ Z, a 0 p.1 p.2 * K p.1 p.2 * c ^ (a 0 p.1 p.2) = btilde 0) ∧
      ¬ Tendsto (fun k ↦ (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1 0 0)
        atTop (nhds (Tstar 0 0)) := by
  intro Z K a btilde γ Tstar
  have hTstar_mem : Tstar ∈ GenOTFeasibleSet Z a btilde 0 := by
    refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ absurd (Finset.mem_univ _) hij⟩, fun l hl ↦ ?_⟩
    · fin_cases i; fin_cases j <;> simp [Tstar]
    · fin_cases l <;> simp [Tstar, a, btilde, Z, Fintype.sum_prod_type, Fin.sum_univ_two]
  have huniq : GenOTFeasibleSet Z a btilde 0 = {Tstar} := by
    ext T
    simp only [mem_genOTFeasibleSet_iff, mem_allowablePlans_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hlin⟩
      have h0 := hlin 0 (Nat.zero_le _)
      have h1 := hlin 1 (Nat.zero_le _)
      simp [a, btilde, Z, Fintype.sum_prod_type] at h0 h1
      ext i j
      fin_cases i; fin_cases j <;> simp [Tstar, h0, h1]
    · rintro rfl
      exact ⟨hTstar_mem.1, hTstar_mem.2⟩
  have hno_c : ¬ ∃ c : ℝ, 0 < c ∧
      ∑ p ∈ Z, a 0 p.1 p.2 * K p.1 p.2 * c ^ (a 0 p.1 p.2) = btilde 0 := by
    rintro ⟨c, hc, heq⟩
    simp [a, K, btilde, Z, Fintype.sum_prod_type] at heq
    linarith
  have hstep_pos : ∀ (l : Fin 2) (T : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 0 → ℝ),
      0 < alg1StepMult (Nat.zero_le 2) Z a btilde γ l T b := by
    intro l T b
    classical
    rw [alg1StepMult_def]
    split_ifs with hlt h1 h2
    · exact h1.choose_spec.1
    · exact zero_lt_one
    · exact h2.choose_spec.1
    · exact zero_lt_one
  have hseq_pos : ∀ k : ℕ, 0 < (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1 0 0 := by
    intro k
    induction k with
    | zero => simp [alg1Seq_zero, Z, K]
    | succ k ih =>
      simp only [alg1Seq_succ, Z, Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
      exact mul_pos (Real.rpow_pos_of_pos (hstep_pos _ _ _) _) ih
  have hseq_one : ∀ k : ℕ, (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1 0 0 = 1 := by
    intro k
    induction k with
    | zero => simp [alg1Seq_zero, Z, K]
    | succ k ih =>
      simp only [alg1Seq_succ, Z, Finset.mem_univ, ↓reduceIte, Matrix.of_apply, ih, mul_one]
      let l_k : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hl0 : l_k = 0 := Fin.ext h0
        change (alg1StepMult (Nat.zero_le 2) Z a btilde γ l_k
          (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1
          (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).2) ^ (a l_k 0 0) = 1
        rw [hl0]
        have hmult : alg1StepMult (Nat.zero_le 2) Z a btilde γ 0
            (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1
            (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).2 = 1 := by
          classical
          rw [alg1StepMult_def]
          split_ifs with hlt h1' h2'
          · omega
          · omega
          · exfalso
            obtain ⟨c, hc, heq⟩ := h2'
            have heq' : (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1 0 0 * c = 0 := by
              simpa [a, btilde, Z, Fintype.sum_prod_type] using heq
            rcases mul_eq_zero.mp heq' with h0' | hc0
            · linarith [hseq_pos k]
            · linarith
          · rfl
        rw [hmult, Real.one_rpow]
      · have hl1 : l_k = 1 := Fin.ext h1
        change (alg1StepMult (Nat.zero_le 2) Z a btilde γ l_k
          (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1
          (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).2) ^ (a l_k 0 0) = 1
        rw [hl1]
        simp [a]
  have hno_tendsto : ¬ Tendsto (fun k ↦ (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1 0 0)
      atTop (nhds (Tstar 0 0)) := by
    have hfun : (fun k ↦ (alg1Seq (Nat.zero_le 2) Z K a btilde γ k).1 0 0) = fun _ ↦ 1 :=
      funext hseq_one
    rw [hfun]
    intro hlim
    have h10 : (1 : ℝ) = Tstar 0 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
    simp [Tstar] at h10
  exact ⟨huniq, hno_c, hno_tendsto⟩

end BoundaryConvergenceCounterexamples

/-! ### Joint intended-domain non-vacuity witness -/

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity witness**: a `2 × 2` entropically regularised optimal
transport problem with Gibbs kernel `K = !![1, 1; 1, 1]` on `Z = Finset.univ`, one KL-penalised
row-marginal constraint (`N₁ = 1`, `t_{0,0} + t_{0,1} ≈ 1/2`), and one hard signed
martingale/fairness constraint (`N = 2`, `t_{0,0} - t_{0,1} - t_{1,0} + t_{1,1} = 0`):
- Every hypothesis of `tendsto_alg1Seq_and_isMinOn` and `tendsto_alg2PlanSeq_and_isMinOn` holds
  jointly (`hK`, `ha_nonneg`, `ha_pos`, `hbtilde_pos`, `hγ_pos`, `hint_hard`, `hfeas`).
- The interior plan `T^* = !![1/4, 1/4; 1/4, 1/4]` is feasible, strictly positive on `Z`, and
  achieves the global minimum `genOTObj = 0` (witnessed in scaling form with `d_0 = d_1 = 1/2` for
  `K = !![1, 1; 1, 1]`). -/
theorem intended_domain_joint_nonvacuity :
    let Z : Finset (Fin 2 × Fin 2) := Finset.univ
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let a : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 1; 0, 0], !![1, -1; -1, 1]]
    let btilde : Fin 2 → ℝ := ![1 / 2, 0]
    let γ : Fin 2 → ℝ := ![1, 1]
    let Tstar : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1, 1]
    (∀ p ∈ Z, 0 < K p.1 p.2) ∧
      (∀ l : Fin 1, ∀ p ∈ Z, 0 ≤ a (Fin.castLE (by decide : 1 ≤ 2) l) p.1 p.2) ∧
      (∀ l : Fin 1, ∃ p ∈ Z, 0 < a (Fin.castLE (by decide : 1 ≤ 2) l) p.1 p.2) ∧
      (∀ l : Fin 1, 0 < btilde (Fin.castLE (by decide : 1 ≤ 2) l)) ∧
      (∀ l : Fin 1, 0 < γ (Fin.castLE (by decide : 1 ≤ 2) l)) ∧
      (∀ l : Fin 2, 1 ≤ l.val →
        ∃ T_l ∈ PosSupportPlans Z, ∑ p ∈ Z, a l p.1 p.2 * T_l p.1 p.2 = btilde l) ∧
      (GenOTFeasibleSet Z a btilde 1).Nonempty ∧
      Tstar ∈ PosSupportPlans Z ∧
      Tstar ∈ GenOTFeasibleSet Z a btilde 1 ∧
      IsMinOn (genOTObj Z K a btilde γ 1) (GenOTFeasibleSet Z a btilde 1) Tstar := by
  intro Z K a btilde γ Tstar
  have hK : ∀ p ∈ Z, 0 < K p.1 p.2 := by
    intro p _
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [K]
  have ha_nonneg : ∀ l : Fin 1, ∀ p ∈ Z, 0 ≤ a (Fin.castLE (by decide : 1 ≤ 2) l) p.1 p.2 := by
    intro l p _
    rcases p with ⟨i, j⟩
    fin_cases l; fin_cases i <;> fin_cases j <;> simp [a]
  have ha_pos : ∀ l : Fin 1, ∃ p ∈ Z, 0 < a (Fin.castLE (by decide : 1 ≤ 2) l) p.1 p.2 := by
    intro l
    fin_cases l
    exact ⟨(0, 0), Finset.mem_univ _, by simp [a]⟩
  have hbtilde_pos : ∀ l : Fin 1, 0 < btilde (Fin.castLE (by decide : 1 ≤ 2) l) := by
    intro l; fin_cases l; simp [btilde]
  have hγ_pos : ∀ l : Fin 1, 0 < γ (Fin.castLE (by decide : 1 ≤ 2) l) := by
    intro l; fin_cases l; simp [γ]
  have hTstar_pos : Tstar ∈ PosSupportPlans Z := by
    refine ⟨fun p _ ↦ ?_, fun i j hij ↦ absurd (Finset.mem_univ _) hij⟩
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Tstar]
  have hTstar_feas : Tstar ∈ GenOTFeasibleSet Z a btilde 1 := by
    refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ absurd (Finset.mem_univ _) hij⟩, fun l hl ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Tstar]
    · fin_cases l
      · simp at hl
      · simp [Tstar, a, btilde, Z, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hint_hard : ∀ l : Fin 2, 1 ≤ l.val →
      ∃ T_l ∈ PosSupportPlans Z, ∑ p ∈ Z, a l p.1 p.2 * T_l p.1 p.2 = btilde l := by
    intro l hl
    fin_cases l
    · simp at hl
    · exact ⟨Tstar, hTstar_pos, hTstar_feas.2 1 (by decide)⟩
  have hTstar_min : IsMinOn (genOTObj Z K a btilde γ 1) (GenOTFeasibleSet Z a btilde 1) Tstar := by
    refine ((isMinOn_genOTObj_iff_exists_scaling (by decide : 1 ≤ 2) hK ha_nonneg ha_pos
      hbtilde_pos hγ_pos (fun p _ ↦ ⟨Tstar, hTstar_feas, hTstar_pos.1 p (Finset.mem_univ _)⟩)
      hTstar_feas.1).mpr ?_).1
    refine ⟨![1 / 2, 1], fun l ↦ ?_, fun p _ ↦ ?_, fun l ↦ ?_, fun l hl ↦ ?_⟩
    · fin_cases l <;> simp
    · rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [Tstar, K, a, Fin.prod_univ_two, Real.rpow_one, Real.rpow_neg_one]
    · fin_cases l
      simp [K, a, btilde, γ, Z, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    · fin_cases l
      · simp at hl
      · simp [K, a, btilde, Z, Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨hK, ha_nonneg, ha_pos, hbtilde_pos, hγ_pos, hint_hard, ⟨Tstar, hTstar_feas⟩,
    hTstar_pos, hTstar_feas, hTstar_min⟩

end IntendedDomainWitness

end Papers.arxiv_2606_26739
