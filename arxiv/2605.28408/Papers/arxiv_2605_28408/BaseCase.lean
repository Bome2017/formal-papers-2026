module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28408.BasicAutomata

import Mathlib.Tactic.FinCases

/-!
# Base-Case Definability (`corollary_base_case`), $g_m$-Wrappers, and $\mathbb{N}$ Bridge

This module defines the bounded $g_m$-wrapper formula `wGGraphFormula`, establishes
`corollary_base_case` inside $\mathsf{T}_{k,\mathrm{ind}}$ and $\mathsf{T}_k$ (with repaired
$A_{V_k}$ accepting states `{q_0, q_1}` in part (iv)), derives uniform `wGGraphFormula`
equivalences for all five atomic predicates, builds the $\mathbb{N}$ word-evaluation bridge
`mWRun_evalTupleWord_iff` and `dfa_accepts_eq_buchiLanguage_of_wGGraphFormula`, and provides
compiling counterexamples on $(\mathbb{N}, 0, S, +, V_k, \le)$ for source Discrepancies 1 and 2.

## Main declarations

- `wGGraphFormula`, `isDelta0_wGGraphFormula`, `realize_wGGraphFormula`,
  `realize_wGGraphFormula_iff_of_mGGraph`, `realize_wGGraphFormula_iff_of_isTrailingZeroInvariant`.
- `baseCasePart1Formula` .. `baseCasePart5Formula`, `baseCasePart1Sentence` ..
  `baseCasePart5Sentence`, `baseCaseSentence`, `corollary_base_case_ind`, `corollary_base_case`.
- Uniform `wGGraphFormula` equivalences: `hilbertProves_zero_iff_wGGraphFormula_ind` ..
  `hilbertProves_le_iff_wGGraphFormula_ind` and `hilbertProves_zero_iff_wGGraphFormula` ..
  `hilbertProves_le_iff_wGGraphFormula`.
- $\mathbb{N}$ evaluation bridge: `mWRun_evalTupleWord_iff`,
  `accepts_eq_buchiLanguage_of_wGGraphFormula`, `dfa_accepts_eq_buchiLanguage_of_wGGraphFormula`.
- Source discrepancy counterexamples: `erratum1Sentence`, `not_realize_erratum1Sentence_nat`,
  `not_hilbertProves_erratum1Sentence`, `erratum2Sentence`,
  `not_realize_erratum2Sentence_nat_zero`, `not_realize_erratum2Sentence_nat_one`,
  `not_hilbertProves_erratum2Sentence`.

## Source correspondence

- `paper__1_.tex`: Section 3 ($g_n$ and `corollary_base_case`).

## Formalization Notes

- Erratum 1 (`lemma_for_basic_automata`(iv)): missing guard `0 < x|_d` fails at
  `(x, y, d) = (0, 0, 1)` in `(ℕ, natStructure k)` for all `k ≥ 2`.
- Erratum 2 (`corollary_base_case`(iv)): disjunction over `q_1, q_2` instead of `q_0, q_1` fails
  at `(0, 0)` and `(1, 0)` in `(ℕ, natStructure k)` for all `k ≥ 2`; formalized with `{0, 1}`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

private lemma hilbertProves_sentence_of_forall_models {T : L_BA.Theory} {σ : L_BA.Sentence}
    (h : ∀ (M : Type) [L_BA.Structure M] [Nonempty M] [M ⊨ T], M ⊨ σ) :
    T.HilbertProves σ := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hxs : xs = default := Subsingleton.elim _ _
  rw [hv, hxs]
  exact h M

/-! ### 1. Generalized `wGGraphFormula` and `corollary_base_case` -/

section WGGraphAndBaseCase

/-- Bounded-quantifier `g_m`-wrapper formula
`∃ d ≤ 1 + ∑ k * x_i, (g_m(x̄) = d ∧ ⋁_{q ∈ F} W_{A, q}(x̄, d))` for a `DFA` `A`. -/
noncomputable def wGGraphFormula (k m : ℕ) {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) : L_BA.BoundedFormula Empty m :=
  BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
    (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last m) ⊓
      BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦ wFormula k m (DFA.toFA A) q.1)

theorem wGGraphFormula_def (k m : ℕ) {Q : Type} [Fintype Q] (A : DFA (Fin m → Fin k) Q) :
    wGGraphFormula k m A = BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last m) ⊓
        BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦
          wFormula k m (DFA.toFA A) q.1) := rfl

/-- `wGGraphFormula k m A` is syntactically a $\Delta_0$-formula. -/
theorem isDelta0_wGGraphFormula (k m : ℕ) {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) : IsDelta0 (wGGraphFormula k m A) :=
  isDelta0_bdExLe _ (isDelta0_inf (isDelta0_gGraph _ _ _)
    (isDelta0_iSup fun _ ↦ isDelta0_wFormula _ _ _ _))

/-- Semantic realization of `wGGraphFormula k m A` in any `L_BA`-structure `M`. -/
@[simp, grind =]
theorem realize_wGGraphFormula {M : Type*} [L_BA.Structure M] (k m : ℕ) {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (xs : Fin m → M) :
    (wGGraphFormula k m A).Realize Empty.elim xs ↔
      ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
        ∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d := by
  rw [wGGraphFormula_def, realize_bdExLe_mLe, realize_sumMulK]
  simp only [realize_inf, realize_gGraph, realize_iSup, realize_wFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Subtype.exists, exists_prop]

/-- Realization of `wGGraphFormula k m A` in `M ⊨ T_k_ind k` (`2 ≤ k`) evaluated at `d`
satisfying `mGGraph k M xs d`. -/
theorem realize_wGGraphFormula_iff_of_mGGraph {k m : ℕ} (hk : 2 ≤ k) (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (xs : Fin m → M) {d : M} (hgd : mGGraph k M xs d) :
    (wGGraphFormula k m A).Realize Empty.elim xs ↔
      ∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d := by
  rw [realize_wGGraphFormula]
  exact ⟨fun ⟨d', _, hgd', h⟩ ↦ (mGGraph_unique k M hk hgd' hgd) ▸ h, fun h ↦ by
    obtain ⟨d', hle, hgd'⟩ := exists_mGGraph_le_mSumMulK k M hk xs
    exact ⟨d', hle, hgd', (mGGraph_unique k M hk hgd hgd') ▸ h⟩⟩

/-- Realization of `wGGraphFormula k m A` in `M ⊨ T_k_ind k` (`2 ≤ k`) for any trailing-zero
invariant DFA `A` at any power `d ∈ P_k` strictly above every coordinate `xs i`. -/
theorem realize_wGGraphFormula_iff_of_isTrailingZeroInvariant {k m : ℕ} (hk : 2 ≤ k)
    (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (hA : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A)
    (xs : Fin m → M) {d : M} (hd : mPk M d) (hxs : ∀ i : Fin m, mLt M (xs i) d) :
    (wGGraphFormula k m A).Realize Empty.elim xs ↔
      ∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d := by
  obtain ⟨d₀, _, hgd₀⟩ := exists_mGGraph_le_mSumMulK k M hk xs
  rw [realize_wGGraphFormula_iff_of_mGGraph hk M A xs hgd₀]
  exact (exists_mWRun_accept_iff_of_isTrailingZeroInvariant hk M hA xs
    (mPk_of_mGGraph k M hgd₀) hd (mGGraph_le_of_forall_lt k M hk hgd₀ hd hxs)
    (fun i ↦ lt_of_mGGraph k M hgd₀ i)).symm

/-- Explicit `g`-bounded formula for `corollary_base_case`(i): `x = 0 ↔ W_{A_0, q_0}(x, g(x))`. -/
noncomputable def baseCasePart1Formula (k : ℕ) : L_BA.BoundedFormula Empty 1 :=
  (Term.var (.inr (0 : Fin 1)) =' termZero) ⇔
    BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 1) ⊓
        wFormula k 1 (DFA.toFA (dfaZero k)) 0)
/-- Universal sentence for `corollary_base_case`(i). -/
noncomputable def baseCasePart1Sentence (k : ℕ) : L_BA.Sentence := (baseCasePart1Formula k).alls

/-- Explicit `g`-bounded formula for `corollary_base_case`(ii):
`S(x) = y ↔ W_{A_S, q_1}(x, y, g(x, y))`. -/
noncomputable def baseCasePart2Formula (k : ℕ) : L_BA.BoundedFormula Empty 2 :=
  (termSucc (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2))) ⇔
    BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 2) ⊓
        wFormula k 2 (DFA.toFA (dfaSucc k)) 1)
/-- Universal sentence for `corollary_base_case`(ii). -/
noncomputable def baseCasePart2Sentence (k : ℕ) : L_BA.Sentence := (baseCasePart2Formula k).alls

/-- Explicit `g`-bounded formula for `corollary_base_case`(iii):
`x + y = z ↔ W_{A_+, q_0}(x, y, z, g(x, y, z))`. -/
noncomputable def baseCasePart3Formula (k : ℕ) : L_BA.BoundedFormula Empty 3 :=
  (termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3))) ='
      Term.var (.inr (2 : Fin 3))) ⇔
    BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 3) ⊓
        wFormula k 3 (DFA.toFA (dfaAdd k)) 0)
/-- Universal sentence for `corollary_base_case`(iii). -/
noncomputable def baseCasePart3Sentence (k : ℕ) : L_BA.Sentence := (baseCasePart3Formula k).alls

/-- Repaired explicit `g`-bounded formula for `corollary_base_case`(iv):
`V_k(x) = y ↔ W_{A_{V_k}, q_0}(x, y, g(x, y)) ∨ W_{A_{V_k}, q_1}(x, y, g(x, y))`. -/
noncomputable def baseCasePart4Formula (k : ℕ) : L_BA.BoundedFormula Empty 2 :=
  (termVp (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2))) ⇔
    BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 2) ⊓
        (wFormula k 2 (DFA.toFA (dfaVp k)) 0 ⊔ wFormula k 2 (DFA.toFA (dfaVp k)) 1))
/-- Repaired universal sentence for `corollary_base_case`(iv). -/
noncomputable def baseCasePart4Sentence (k : ℕ) : L_BA.Sentence := (baseCasePart4Formula k).alls

/-- Explicit `g`-bounded formula for `corollary_base_case`(v):
`x ≤ y ↔ W_{A_≤, q_0}(x, y, g(x, y))`. -/
noncomputable def baseCasePart5Formula (k : ℕ) : L_BA.BoundedFormula Empty 2 :=
  ((Term.var (.inr (0 : Fin 2))).le (Term.var (.inr (1 : Fin 2)))) ⇔
    BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 2) ⊓
        wFormula k 2 (DFA.toFA (dfaLe k)) 0)
/-- Universal sentence for `corollary_base_case`(v). -/
noncomputable def baseCasePart5Sentence (k : ℕ) : L_BA.Sentence := (baseCasePart5Formula k).alls

/-- Conjunction of all five repaired parts of `corollary_base_case`. -/
noncomputable def baseCaseSentence (k : ℕ) : L_BA.Sentence :=
  baseCasePart1Sentence k ⊓ baseCasePart2Sentence k ⊓ baseCasePart3Sentence k ⊓
    baseCasePart4Sentence k ⊓ baseCasePart5Sentence k

theorem baseCasePart1Formula_def (k : ℕ) : baseCasePart1Formula k =
    ((Term.var (.inr (0 : Fin 1)) =' termZero) ⇔
      BoundedFormula.bdExLe (sumMulK k fun i ↦ &i) (gGraph k (fun i ↦ &(Fin.castSucc i))
        &(Fin.last 1) ⊓ wFormula k 1 (DFA.toFA (dfaZero k)) 0)) := rfl
theorem baseCasePart2Formula_def (k : ℕ) : baseCasePart2Formula k =
    ((termSucc (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2))) ⇔
      BoundedFormula.bdExLe (sumMulK k fun i ↦ &i) (gGraph k (fun i ↦ &(Fin.castSucc i))
        &(Fin.last 2) ⊓ wFormula k 2 (DFA.toFA (dfaSucc k)) 1)) := rfl
theorem baseCasePart3Formula_def (k : ℕ) : baseCasePart3Formula k =
    ((termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3))) ='
        Term.var (.inr (2 : Fin 3))) ⇔
      BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
        (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 3) ⊓
          wFormula k 3 (DFA.toFA (dfaAdd k)) 0)) := rfl
theorem baseCasePart4Formula_def (k : ℕ) : baseCasePart4Formula k =
    ((termVp (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2))) ⇔
      BoundedFormula.bdExLe (sumMulK k fun i ↦ &i) (gGraph k (fun i ↦ &(Fin.castSucc i))
        &(Fin.last 2) ⊓ (wFormula k 2 (DFA.toFA (dfaVp k)) 0 ⊔
          wFormula k 2 (DFA.toFA (dfaVp k)) 1))) := rfl
theorem baseCasePart5Formula_def (k : ℕ) : baseCasePart5Formula k =
    (((Term.var (.inr (0 : Fin 2))).le (Term.var (.inr (1 : Fin 2)))) ⇔
      BoundedFormula.bdExLe (sumMulK k fun i ↦ &i) (gGraph k (fun i ↦ &(Fin.castSucc i))
        &(Fin.last 2) ⊓ wFormula k 2 (DFA.toFA (dfaLe k)) 0)) := rfl
theorem baseCaseSentence_def (k : ℕ) : baseCaseSentence k = (baseCasePart1Sentence k ⊓
    baseCasePart2Sentence k ⊓ baseCasePart3Sentence k ⊓
    baseCasePart4Sentence k ⊓ baseCasePart5Sentence k) := rfl

private lemma baseCase_of_d0 {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin m → M) {LHS : Prop} {P : M → Prop}
    (h : ∀ d0 : M, mPk M d0 → (∀ i : Fin m, mLt M (xs i) d0) → (LHS ↔ P d0)) :
    LHS ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧ P d := by
  obtain ⟨d₀, hle₀, hgd₀⟩ := exists_mGGraph_le_mSumMulK k M hk xs
  rw [h d₀ (mPk_of_mGGraph k M hgd₀) (fun i ↦ lt_of_mGGraph k M hgd₀ i)]
  exact ⟨fun hp ↦ ⟨d₀, hle₀, hgd₀, hp⟩,
    fun ⟨d, _, hgd, hp⟩ ↦ (mGGraph_unique k M hk hgd hgd₀) ▸ hp⟩

private lemma baseCase_zero_sem {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin 1 → M) :
    xs 0 = mZero M ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
      mWRun k M (DFA.toFA (dfaZero k)) 0 xs d :=
  baseCase_of_d0 hk M xs fun d0 hd0 hlt ↦ by
    have hxs : xs = ![xs 0] := by funext i; fin_cases i; rfl
    have hx_res := mRestrictEq_self_of_lt k M hd0 (hlt 0)
    rw [hxs, ← mWRun_dfaZero_q0_iff hk M (xs 0) hd0]
    exact ⟨fun h ↦ h ▸ hxs ▸ hx_res, fun h ↦ mRestrictEq_unique k M (hxs ▸ hx_res) h⟩

private lemma baseCase_succ_sem {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin 2 → M) :
    mSucc M (xs 0) = xs 1 ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
      mWRun k M (DFA.toFA (dfaSucc k)) 1 xs d :=
  baseCase_of_d0 hk M xs fun d0 hd0 hlt ↦ by
    rw [show xs = ![xs 0, xs 1] from by funext i; fin_cases i <;> rfl]
    exact (mWRun_dfaSucc_iff hk M hd0 (mRestrictEq_self_of_lt k M hd0 (hlt 0))
      (mRestrictEq_self_of_lt k M hd0 (hlt 1))).2

private lemma baseCase_add_sem {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin 3 → M) :
    mAdd M (xs 0) (xs 1) = xs 2 ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
      mWRun k M (DFA.toFA (dfaAdd k)) 0 xs d :=
  baseCase_of_d0 hk M xs fun d0 hd0 hlt ↦ by
    rw [show xs = ![xs 0, xs 1, xs 2] from by funext i; fin_cases i <;> rfl]
    exact (mWRun_dfaAdd_iff hk M hd0 (mRestrictEq_self_of_lt k M hd0 (hlt 0))
      (mRestrictEq_self_of_lt k M hd0 (hlt 1)) (mRestrictEq_self_of_lt k M hd0 (hlt 2))).1

private lemma baseCase_vp_sem {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin 2 → M) :
    mVp M (xs 0) = xs 1 ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
      (mWRun k M (DFA.toFA (dfaVp k)) 0 xs d ∨ mWRun k M (DFA.toFA (dfaVp k)) 1 xs d) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine baseCase_of_d0 hk M xs fun d0 hd0 hlt ↦ ?_
  have hv := mWRun_dfaVp_iff hk M hd0
    (mRestrictEq_self_of_lt k M hd0 (hlt 0)) (mRestrictEq_self_of_lt k M hd0 (hlt 1))
  rw [show xs = ![xs 0, xs 1] from by funext i; fin_cases i <;> rfl, ← hv.1, ← hv.2]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hx0 : xs 0 = mZero M
  · have hvp0 : mVp M (xs 0) = mZero M := hx0 ▸ mVp_zero k M
    rw [hvp0]; exact ⟨fun hy0 ↦ Or.inl ⟨hx0, hy0.symm⟩, fun h ↦
      h.elim (fun ⟨_, hy0⟩ ↦ hy0.symm) (fun ⟨hlt, _⟩ ↦ absurd (hx0 ▸ hlt) (mLt_irrefl M _))⟩
  · exact ⟨fun h ↦ Or.inr ⟨(mZero_lt_iff_ne_zero k M (xs 0)).mpr hx0, h⟩,
      fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ absurd hx hx0) (fun ⟨_, h⟩ ↦ h)⟩

private lemma baseCase_le_sem {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin 2 → M) :
    mLe M (xs 0) (xs 1) ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
      mWRun k M (DFA.toFA (dfaLe k)) 0 xs d :=
  baseCase_of_d0 hk M xs fun d0 hd0 hlt ↦ by
    rw [show xs = ![xs 0, xs 1] from by funext i; fin_cases i <;> rfl]
    exact (mWRun_dfaLe_iff hk M hd0 (mRestrictEq_self_of_lt k M hd0 (hlt 0))
      (mRestrictEq_self_of_lt k M hd0 (hlt 1))).1

private lemma baseCase_ind_of_sem {k m : ℕ} {Q : Type} [Fintype Q] (A : DFA (Fin m → Fin k) Q)
    (q0 : Q) (φ : L_BA.BoundedFormula Empty m)
    (hsem : ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin m → M),
      φ.Realize Empty.elim xs ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
        mWRun k M (DFA.toFA A) q0 xs d) :
    (T_k_ind k).HilbertProves (φ ⇔ BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last m) ⊓
        wFormula k m (DFA.toFA A) q0)).alls := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [Sentence.realize_alls]; intro v; simp only [realize_iff, realize_bdExLe_mLe,
    realize_sumMulK, realize_inf, realize_gGraph, realize_wFormula_vec, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  simpa only [show (fun i ↦ v i) = v from rfl] using hsem M v

/-- Provability in `T_k_ind k` of `corollary_base_case`(i). -/
theorem hilbertProves_baseCasePart1_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (baseCasePart1Sentence k) :=
  baseCase_ind_of_sem (dfaZero k) 0 (Term.var (.inr (0 : Fin 1)) =' termZero)
    fun M _ _ v ↦ by
      simpa only [realize_bdEqual, realize_termZero, Term.realize_var, Sum.elim_inr] using
        baseCase_zero_sem hk M v

/-- Provability in `T_k_ind k` of `corollary_base_case`(ii). -/
theorem hilbertProves_baseCasePart2_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (baseCasePart2Sentence k) :=
  baseCase_ind_of_sem (dfaSucc k) 1
    (termSucc (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2))) fun M _ _ v ↦ by
      simpa only [realize_bdEqual, realize_termSucc, Term.realize_var, Sum.elim_inr] using
        baseCase_succ_sem hk M v

/-- Provability in `T_k_ind k` of `corollary_base_case`(iii). -/
theorem hilbertProves_baseCasePart3_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (baseCasePart3Sentence k) :=
  baseCase_ind_of_sem (dfaAdd k) 0
    (termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3))) ='
      Term.var (.inr (2 : Fin 3))) fun M _ _ v ↦ by
    simpa only [realize_bdEqual, realize_termAdd, Term.realize_var, Sum.elim_inr] using
      baseCase_add_sem hk M v

/-- Provability in `T_k_ind k` of repaired `corollary_base_case`(iv). -/
theorem hilbertProves_baseCasePart4_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (baseCasePart4Sentence k) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [baseCasePart4Sentence, Sentence.realize_alls]; intro v; rw [baseCasePart4Formula_def]
  simp only [realize_iff, realize_bdEqual, realize_termVp, realize_bdExLe_mLe, realize_sumMulK,
    realize_inf, realize_sup, realize_gGraph, realize_wFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  exact baseCase_vp_sem hk M v

/-- Provability in `T_k_ind k` of `corollary_base_case`(v). -/
theorem hilbertProves_baseCasePart5_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (baseCasePart5Sentence k) :=
  baseCase_ind_of_sem (dfaLe k) 0
    ((Term.var (.inr (0 : Fin 2)) : L_BA.Term (Empty ⊕ Fin 2)).le
      (Term.var (.inr (1 : Fin 2)))) fun M _ _ v ↦ by
      simpa only [realize_term_le_mLe, Term.realize_var, Sum.elim_inr] using
        baseCase_le_sem hk M v

theorem hilbertProves_baseCasePart1 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (baseCasePart1Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_baseCasePart1_ind hk)
theorem hilbertProves_baseCasePart2 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (baseCasePart2Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_baseCasePart2_ind hk)
theorem hilbertProves_baseCasePart3 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (baseCasePart3Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_baseCasePart3_ind hk)
theorem hilbertProves_baseCasePart4 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (baseCasePart4Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_baseCasePart4_ind hk)
theorem hilbertProves_baseCasePart5 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (baseCasePart5Sentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_baseCasePart5_ind hk)

/-- Full 5-part `corollary_base_case` (with repaired part (iv)) proved syntactically in
`T_k_ind k` (`2 ≤ k`). -/
theorem corollary_base_case_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (baseCaseSentence k) := by
  rw [baseCaseSentence_def]
  exact .and_intro (.and_intro (.and_intro (.and_intro (hilbertProves_baseCasePart1_ind hk)
    (hilbertProves_baseCasePart2_ind hk)) (hilbertProves_baseCasePart3_ind hk))
    (hilbertProves_baseCasePart4_ind hk)) (hilbertProves_baseCasePart5_ind hk)

/-- Full 5-part `corollary_base_case` (with repaired part (iv)) lifted to `T_k k`. -/
theorem corollary_base_case {k : ℕ} (hk : 2 ≤ k) : (T_k k).HilbertProves (baseCaseSentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (corollary_base_case_ind hk)

private lemma baseCase_of_singleton_accept {k m : ℕ} {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (q0 : Q) (hacc : A.accept = {q0})
    {φ : L_BA.BoundedFormula Empty m}
    (hsem : ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin m → M),
      φ.Realize Empty.elim xs ↔ ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d ∧
        mWRun k M (DFA.toFA A) q0 xs d) :
    (T_k_ind k).HilbertProves (φ ⇔ wGGraphFormula k m A).alls := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [Sentence.realize_alls]; intro v; simp only [realize_iff, realize_wGGraphFormula]
  exact (hsem M v).trans (exists_congr fun d ↦ and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h ↦ ⟨q0, hacc ▸ rfl, h⟩,
      fun ⟨q, hq, h⟩ ↦ by rw [hacc, Set.mem_singleton_iff] at hq; exact hq ▸ h⟩))

/-- Uniform `wGGraphFormula` equivalence for `x = 0` in `T_k_ind k`. -/
theorem hilbertProves_zero_iff_wGGraphFormula_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves
      ((Term.var (.inr (0 : Fin 1)) =' termZero ⇔ wGGraphFormula k 1 (dfaZero k)).alls) :=
  baseCase_of_singleton_accept (dfaZero k) 0 (dfaZero_accept k) fun M _ _ v ↦ by
    simpa only [realize_bdEqual, realize_termZero, Term.realize_var, Sum.elim_inr] using
      baseCase_zero_sem hk M v

/-- Uniform `wGGraphFormula` equivalence for `S(x) = y` in `T_k_ind k`. -/
theorem hilbertProves_succ_iff_wGGraphFormula_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves
      ((termSucc (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2)) ⇔
        wGGraphFormula k 2 (dfaSucc k)).alls) :=
  baseCase_of_singleton_accept (dfaSucc k) 1 (dfaSucc_accept k) fun M _ _ v ↦ by
    simpa only [realize_bdEqual, realize_termSucc, Term.realize_var, Sum.elim_inr] using
      baseCase_succ_sem hk M v

/-- Uniform `wGGraphFormula` equivalence for `x + y = z` in `T_k_ind k`. -/
theorem hilbertProves_add_iff_wGGraphFormula_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves
      ((termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3))) ='
          Term.var (.inr (2 : Fin 3)) ⇔
        wGGraphFormula k 3 (dfaAdd k)).alls) :=
  baseCase_of_singleton_accept (dfaAdd k) 0 (dfaAdd_accept k) fun M _ _ v ↦ by
    simpa only [realize_bdEqual, realize_termAdd, Term.realize_var, Sum.elim_inr] using
      baseCase_add_sem hk M v

/-- Uniform `wGGraphFormula` equivalence for `V_k(x) = y` in `T_k_ind k`. -/
theorem hilbertProves_vp_iff_wGGraphFormula_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves
      ((termVp (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2)) ⇔
        wGGraphFormula k 2 (dfaVp k)).alls) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [Sentence.realize_alls]; intro v; simp only [realize_iff, realize_bdEqual, realize_termVp,
    realize_wGGraphFormula, Term.realize_var, Sum.elim_inr]
  refine (baseCase_vp_sem hk M v).trans (exists_congr fun d ↦ and_congr Iff.rfl
    (and_congr Iff.rfl ?_))
  simp only [dfaVp_accept, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, Or.inl rfl, h⟩) (fun h ↦ ⟨1, Or.inr rfl, h⟩),
    fun ⟨q, hq, h⟩ ↦ hq.elim (fun hq ↦ Or.inl (hq ▸ h)) (fun hq ↦ Or.inr (hq ▸ h))⟩

/-- Uniform `wGGraphFormula` equivalence for `x ≤ y` in `T_k_ind k`. -/
theorem hilbertProves_le_iff_wGGraphFormula_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves
      (((Term.var (.inr (0 : Fin 2))).le (Term.var (.inr (1 : Fin 2))) ⇔
        wGGraphFormula k 2 (dfaLe k)).alls) :=
  baseCase_of_singleton_accept (dfaLe k) 0 (dfaLe_accept k) fun M _ _ v ↦ by
    simpa only [realize_term_le_mLe, Term.realize_var, Sum.elim_inr] using
      baseCase_le_sem hk M v

theorem hilbertProves_zero_iff_wGGraphFormula {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves
      ((Term.var (.inr (0 : Fin 1)) =' termZero ⇔ wGGraphFormula k 1 (dfaZero k)).alls) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_zero_iff_wGGraphFormula_ind hk)
theorem hilbertProves_succ_iff_wGGraphFormula {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves
      ((termSucc (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2)) ⇔
        wGGraphFormula k 2 (dfaSucc k)).alls) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_succ_iff_wGGraphFormula_ind hk)
theorem hilbertProves_add_iff_wGGraphFormula {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves
      ((termAdd (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3))) ='
          Term.var (.inr (2 : Fin 3)) ⇔
        wGGraphFormula k 3 (dfaAdd k)).alls) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_add_iff_wGGraphFormula_ind hk)
theorem hilbertProves_vp_iff_wGGraphFormula {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves
      ((termVp (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2)) ⇔
        wGGraphFormula k 2 (dfaVp k)).alls) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_vp_iff_wGGraphFormula_ind hk)
theorem hilbertProves_le_iff_wGGraphFormula {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves
      (((Term.var (.inr (0 : Fin 2))).le (Term.var (.inr (1 : Fin 2))) ⇔
        wGGraphFormula k 2 (dfaLe k)).alls) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_le_iff_wGGraphFormula_ind hk)

end WGGraphAndBaseCase

/-! ### 2. `ℕ` Evaluation Bridge (`mWRun_evalTupleWord_iff` and Language Equivalence) -/

section NatEvaluationBridge

private lemma mWRun_congr_restrictEq {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q : Type} (A : FiniteAutomaton (Fin m → Fin k) Q) (q : Q)
    {xs ys : Fin m → M} {d : M} (h : ∀ i : Fin m, mRestrictEq M (xs i) d (ys i)) :
    mWRun k M A q xs d ↔ mWRun k M A q ys d :=
  mWRun_congr A q fun _ hd'pk hd'lt i a ↦ mRestrictEq_mDigitEq_iff k M hk hd'pk hd'lt (h i) a

/-- Over `(ℕ, natStructure k)` (`2 ≤ k`), `mWRun` along `Nat.evalTupleWord k w` at length
`k ^ w.length` holds at state `q` if and only if `A.eval w = q`. -/
theorem mWRun_evalTupleWord_iff {k m : ℕ} (hk : 2 ≤ k) {Q : Type}
    (A : DFA (Fin m → Fin k) Q) (q : Q) (w : List (Fin m → Fin k)) :
    @mWRun k m ℕ (natStructure k) Q (DFA.toFA A) q (Nat.evalTupleWord k w) (k ^ w.length) ↔
      A.eval w = q := by
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k_ind k := nat_models_T_k_ind hk
  have _ : ℕ ⊨ T_k_base k := model_T_k_base_of_T_k_ind k ℕ
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [List.length_nil, pow_zero]
    change mWRun k ℕ (DFA.toFA A) q (Nat.evalTupleWord k []) (mOne ℕ) ↔ A.eval [] = q
    rw [mWRun_one_iff hk ℕ, dfa_toFA_def]; exact eq_comm
  | append_singleton u a ih =>
    rw [List.length_append, List.length_singleton, pow_succ']
    have hd : mPk ℕ (k ^ u.length) := (mPk_nat_iff_exists_pow hk _).mpr ⟨u.length, rfl⟩
    have heval : ∀ i : Fin m, Nat.evalTupleWord k (u ++ [a]) i =
        mAdd ℕ (Nat.evalTupleWord k u i) (mMulNat ℕ (a i).1 (k ^ u.length)) := fun i ↦ by
      rw [Nat.evalTupleWord_append, Nat.evalTupleWord_cons, Nat.evalTupleWord_nil, mul_zero,
        add_zero, mul_comm (k ^ u.length) (a i).1, ← mMulNat_nat k, ← mAdd_nat k]
    have hlt : ∀ i : Fin m, mLt ℕ (Nat.evalTupleWord k u i) (k ^ u.length) := fun i ↦
      (mLt_nat k _ _).mpr (Nat.evalTupleWord_lt_pow hk u i)
    rw [← mMulNat_nat k, mWRun_dfa_step_iff hk ℕ A q (Nat.evalTupleWord k (u ++ [a])) hd
      fun i ↦ (heval i).symm ▸ mDigitEq_add_mul_k k ℕ (a i).1 hd (hlt i)]
    simp only [fun r ↦ (mWRun_congr_restrictEq hk ℕ (DFA.toFA A) r
      fun i ↦ (heval i).symm ▸ mRestrictEq_add_mul k ℕ hk (a i).1 hd (hlt i)).trans (ih r),
      DFA.eval_append_singleton]
    exact ⟨fun ⟨r, hr, hs⟩ ↦ hr ▸ hs, fun hs ↦ ⟨A.eval u, rfl, hs⟩⟩

/-- Any trailing-zero-invariant DFA `A` whose `wGGraphFormula k m A` is provably equivalent in
`T_k_ind k` (`2 ≤ k`) to `φ` recognizes via `DFA.toFA A` the exact Büchi language of tuples
realizing `φ` in `(ℕ, natStructure k)`. -/
theorem accepts_eq_buchiLanguage_of_wGGraphFormula {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (hA : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A)
    {φ : L_BA.BoundedFormula Empty m}
    (hprov : (T_k_ind k).HilbertProves (φ ⇔ wGGraphFormula k m A).alls) :
    (DFA.toFA A).accepts = Nat.buchiLanguage k {v : Fin m → ℕ |
        @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty m φ Empty.elim v} := by
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k_ind k := nat_models_T_k_ind hk
  have hsound : ∀ v : Fin m → ℕ, φ.Realize Empty.elim v ↔
      (wGGraphFormula k m A).Realize Empty.elim v := fun v ↦ by
    have hreal := Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprov) ⟨ℕ⟩
    rw [Sentence.realize_alls] at hreal; simpa only [realize_iff] using hreal v
  ext w; rw [dfa_toFA_accepts, DFA.mem_accepts, Nat.mem_buchiLanguage_iff]
  simp only [Set.mem_ofPred_eq, hsound (Nat.evalTupleWord k w)]
  rw [realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk ℕ A hA _
    ((mPk_nat_iff_exists_pow hk _).mpr ⟨w.length, rfl⟩)
    fun i ↦ (mLt_nat k _ _).mpr (Nat.evalTupleWord_lt_pow hk w i)]
  simp only [mWRun_evalTupleWord_iff hk A]
  exact ⟨fun hacc ↦ ⟨A.eval w, hacc, rfl⟩, fun ⟨q, hq, heq⟩ ↦ heq ▸ hq⟩

/-- `DFA` version of `accepts_eq_buchiLanguage_of_wGGraphFormula`. -/
theorem dfa_accepts_eq_buchiLanguage_of_wGGraphFormula {k m : ℕ} (hk : 2 ≤ k) {Q : Type}
    [Fintype Q] (A : DFA (Fin m → Fin k) Q) (hA : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A)
    {φ : L_BA.BoundedFormula Empty m}
    (hprov : (T_k_ind k).HilbertProves (φ ⇔ wGGraphFormula k m A).alls) :
    A.accepts = Nat.buchiLanguage k {v : Fin m → ℕ |
        @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty m φ Empty.elim v} := by
  rw [← dfa_toFA_accepts A]; exact accepts_eq_buchiLanguage_of_wGGraphFormula hk A hA hprov

end NatEvaluationBridge

/-! ### 3. Compiling Genuine Counterexamples for Source Discrepancies 1 & 2 on `ℕ` -/

section ErrataCounterexamples

/-- The unguarded formula of `lemma_for_basic_automata`(iv) in Kovalyov's manuscript without
the positivity guard `0 < x|_d` in the second conjunct. -/
noncomputable def erratum1Sentence (k : ℕ) : L_BA.Sentence :=
  (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹
    bdExLt' (Term.var (.inr (2 : Fin 3))) (bdExLt' (Term.var (.inr (2 : Fin 4)))
      (restrictEq (Term.var (.inr (0 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (3 : Fin 5))) ⊓
        restrictEq (Term.var (.inr (1 : Fin 5))) (Term.var (.inr (2 : Fin 5)))
          (Term.var (.inr (4 : Fin 5))) ⊓
        ((termVp (Term.var (.inr (3 : Fin 5))) =' Term.var (.inr (4 : Fin 5))) ⇔
          wFormulaApp k (DFA.toFA (dfaVp k)) 1
            ![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))]
            (Term.var (.inr (2 : Fin 5))))))).alls

/-- Erratum 1 counterexample: for every `k ≥ 2`, the unguarded equivalence `V_k(x|_d) = y|_d ↔
W_{A_{V_k}, q_1}(x, y, d)` fails in `(ℕ, natStructure k)` at `(x, y, d) = (0, 0, 1)`. -/
theorem not_realize_erratum1Sentence_nat {k : ℕ} (hk : 2 ≤ k) :
    ¬ @Sentence.Realize L_BA ℕ (natStructure k) (erratum1Sentence k) := by
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k_ind k := nat_models_T_k_ind hk
  have _ : ℕ ⊨ T_k_base k := model_T_k_base_of_T_k_ind k ℕ
  rw [erratum1Sentence, Sentence.realize_alls]; intro h; have h001 := h ![0, 0, 1]
  rw [realize_imp, realize_pkFormula] at h001
  have hbody := h001 ((mPk_nat_iff_exists_pow hk 1).mpr ⟨0, rfl⟩)
  simp only [Term.realize_var, Sum.elim_inr, realize_bdExLt'_mLt, realize_inf,
    realize_restrictEq, realize_iff, realize_bdEqual, realize_termVp, realize_wFormulaApp] at hbody
  obtain ⟨xr, _, yr, _, ⟨hx, hy⟩, heqv⟩ := hbody
  have hx0 := mRestrictEq_unique k ℕ
    (show mRestrictEq ℕ 0 1 xr from hx) (mRestrictEq_one_zero k ℕ 0)
  have hy0 := mRestrictEq_unique k ℕ
    (show mRestrictEq ℕ 0 1 yr from hy) (mRestrictEq_one_zero k ℕ 0)
  have hvec : (fun i : Fin 2 ↦
      ((![Term.var (.inr (0 : Fin 5)), Term.var (.inr (1 : Fin 5))] :
        Fin 2 → L_BA.Term (Empty ⊕ Fin 5)) i).realize (Sum.elim Empty.elim
          (Fin.snoc (Fin.snoc (![0, 0, 1] : Fin 3 → ℕ) xr) yr))) = ![0, 0] := by
    funext i; fin_cases i <;> rfl
  change (mVp ℕ xr = yr ↔ mWRun k ℕ (DFA.toFA (dfaVp k)) 1 _ (mOne ℕ)) at heqv
  rw [hvec, hx0, hy0] at heqv; have hrun := heqv.mp (mVp_zero k ℕ)
  rw [mWRun_one_iff hk ℕ, dfa_toFA_def] at hrun; dsimp at hrun; exact absurd hrun (by decide)

/-- Non-provability in `T_k k` of the unguarded statement of `lemma_for_basic_automata`(iv). -/
theorem not_hilbertProves_erratum1Sentence {k : ℕ} (hk : 2 ≤ k) :
    ¬ (T_k k).HilbertProves (erratum1Sentence k) := fun hprov ↦
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k k := nat_models_T_k hk
  not_realize_erratum1Sentence_nat hk
    (Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprov) ⟨ℕ⟩)

/-- The sentence of `corollary_base_case`(iv) in Kovalyov's manuscript using `q_1` and `q_2`
instead of `q_0` and `q_1`. -/
noncomputable def erratum2Sentence (k : ℕ) : L_BA.Sentence :=
  ((termVp (Term.var (.inr (0 : Fin 2))) =' Term.var (.inr (1 : Fin 2))) ⇔
    BoundedFormula.bdExLe (sumMulK k fun i ↦ &i)
      (gGraph k (fun i ↦ &(Fin.castSucc i)) &(Fin.last 2) ⊓
        (wFormula k 2 (DFA.toFA (dfaVp k)) 1 ⊔ wFormula k 2 (DFA.toFA (dfaVp k)) 2))).alls

private lemma erratum2_eval {k : ℕ}
    (h : @Sentence.Realize L_BA ℕ (natStructure k) (erratum2Sentence k)) (x y : ℕ) :
    let _ : L_BA.Structure ℕ := natStructure k
    mVp ℕ x = y ↔ ∃ d : ℕ, mLe ℕ d (mSumMulK k ℕ ![x, y]) ∧ mGGraph k ℕ ![x, y] d ∧
      (mWRun k ℕ (DFA.toFA (dfaVp k)) 1 ![x, y] d ∨
        mWRun k ℕ (DFA.toFA (dfaVp k)) 2 ![x, y] d) := by
  let _ : L_BA.Structure ℕ := natStructure k; rw [erratum2Sentence, Sentence.realize_alls] at h
  simpa only [realize_iff, realize_bdEqual, realize_termVp, realize_bdExLe_mLe, realize_sumMulK,
    realize_inf, realize_sup, realize_gGraph, realize_wFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc,
    Matrix.cons_val_zero, Matrix.cons_val_one, show (fun i ↦ ![x, y] i) = ![x, y] from rfl] using
    h ![x, y]

/-- Erratum 2 counterexample at `(0, 0)`: for every `k ≥ 2`, `V_k(0) = 0` holds in
`(ℕ, natStructure k)` while neither `q_1` nor `q_2` is reached at `g(0, 0) = 1`. -/
theorem not_realize_erratum2Sentence_nat_zero {k : ℕ} (hk : 2 ≤ k) :
    ¬ @Sentence.Realize L_BA ℕ (natStructure k) (erratum2Sentence k) := fun h ↦ by
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k_ind k := nat_models_T_k_ind hk
  have _ : ℕ ⊨ T_k_base k := model_T_k_base_of_T_k_ind k ℕ
  obtain ⟨d, _, hgd, hrun⟩ := (erratum2_eval h 0 0).mp (mVp_zero k ℕ)
  obtain rfl : d = 1 :=
    mGGraph_unique k ℕ hk hgd (Or.inl ⟨fun i ↦ by fin_cases i <;> rfl, rfl⟩)
  change mWRun k ℕ (DFA.toFA (dfaVp k)) 1 ![0, 0] (mOne ℕ) ∨
    mWRun k ℕ (DFA.toFA (dfaVp k)) 2 ![0, 0] (mOne ℕ) at hrun
  rw [mWRun_one_iff hk ℕ, mWRun_one_iff hk ℕ, dfa_toFA_def] at hrun; dsimp at hrun
  rcases hrun with hrun | hrun <;> exact absurd hrun (by decide)

/-- Erratum 2 counterexample at `(1, 0)`: for every `k ≥ 2`, `V_k(1) = 0` is false in
`(ℕ, natStructure k)`, whereas `q_2` (the sink state) is reached at `g(1, 0) = k`. -/
theorem not_realize_erratum2Sentence_nat_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ @Sentence.Realize L_BA ℕ (natStructure k) (erratum2Sentence k) := fun h ↦ by
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k_ind k := nat_models_T_k_ind hk
  have _ : ℕ ⊨ T_k_base k := model_T_k_base_of_T_k_ind k ℕ
  let sym : Fin 2 → Fin k := ![⟨1, by omega⟩, ⟨0, by omega⟩]
  have heval : Nat.evalTupleWord k [sym] = ![1, 0] := by
    funext i; fin_cases i <;> simp [Nat.evalTupleWord_cons, Nat.evalTupleWord_nil, sym]
  have hrun2 : mWRun k ℕ (DFA.toFA (dfaVp k)) 2 ![1, 0] k := by
    simpa only [heval, List.length_singleton, pow_one] using
      (mWRun_evalTupleWord_iff hk (dfaVp k) 2 [sym]).mpr
        (by change (dfaVp k).step 0 sym = 2; rw [dfaVp_step_0]; simp [sym])
  have hgk : mGGraph k ℕ ![1, 0] k :=
    Or.inr ⟨(mPk_nat_iff_exists_pow hk k).mpr ⟨1, (pow_one k).symm⟩, 0,
      fun j ↦ by fin_cases j <;> simp, by simp [mLt_nat]; omega, by simp [mLe_nat, mMulNat_nat]⟩
  have hle_sum : mLe ℕ k (mSumMulK k ℕ ![1, 0]) := by
    rw [mSumMulK_def, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    simp only [mAdd_nat, mMulNat_nat, mOne_nat, mLe_nat]; change k ≤ 1 + (k * 1 + k * 0); omega
  have hvp_eq := (erratum2_eval h 1 0).mpr ⟨k, hle_sum, hgk, Or.inr hrun2⟩
  change Nat.powVal k 1 = 0 at hvp_eq; rw [Nat.powVal_one] at hvp_eq; exact Nat.one_ne_zero hvp_eq

/-- Non-provability in `T_k k` of the erratum 2 statement of `corollary_base_case`(iv). -/
theorem not_hilbertProves_erratum2Sentence {k : ℕ} (hk : 2 ≤ k) :
    ¬ (T_k k).HilbertProves (erratum2Sentence k) := fun hprov ↦
  let _ : L_BA.Structure ℕ := natStructure k; have _ : ℕ ⊨ T_k k := nat_models_T_k hk
  not_realize_erratum2Sentence_nat_zero hk
    (Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprov) ⟨ℕ⟩)

end ErrataCounterexamples

end Papers.arxiv_2605_28408
