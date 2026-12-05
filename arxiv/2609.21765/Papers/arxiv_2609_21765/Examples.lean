module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bluebirds and mockingbirds
   cannot produce a fixed-point combinator", arXiv:2609.21765, https://arxiv.org/abs/2609.21765.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21765.MainTheorem

/-!
# Examples, Counterexamples, and Open Problem

Formalizes Sections 4.1, 4.2, 4.3, and 5 of Takuma Imamura, *Bluebirds and mockingbirds cannot
produce a fixed-point combinator* (`arXiv:2609.21765`):

- Section 4.1 (`ex:nonuniform`): the non-uniform fixed point $F_x := M(BxM)$ satisfies
  $F_x \to_{\mathrm{li}}^\ast x^r F_x$, has $x$-trace $\tau_x(F_x) = ((i, 1))_{i \in \mathbb{N}}$,
  and escapes the structural lemmas because its rightmost leaf is $M$, not $x$.
- Section 4.2 (`ex:nonstandard`): Statman's closed normal term $T := BM(B(BM)B)$ reduces $Tx$ to
  $x^n R_n$ for every $n \in \mathbb{N}$ and has trace $\tau_x(Tx) = ((n(n-1)/2, n+1))_{n}$, yet
  $Tx \neq_w x^r(Tx)$ for all $r \geq 1$.
- Section 4.3 (`ex:bwi`): Curry's fixed-point combinator $Y := B(WI)(BWB)$ in $BWI$ satisfies
  $Yx =_w x(Yx)$ and $\mathrm{Tr}_x^{BWI}(Yx) = \mathrm{Tr}_x^{BWI}(x(Yx))$, illustrating the
  failure of the $BWI$ analogues of `lem:rightmost` and `lem:increase`.
- Section 5 (`sec:conclusion`): locally nameless De Bruijn $\lambda$-terms, showing that under
  the standard $\lambda$-interpretation $BII =_\beta I$ while $\mathrm{Tr}_x(BII) \neq
  \mathrm{Tr}_x(I)$, and stating the open $\beta\eta$-fixed-point problem.

## Main declarations

- `nonuniformArg`, `nonuniformFix`, `nonuniformFix_xTrace`, `nonuniformFix_traceInv_iterApp`:
  Section 4.1 (`ex:nonuniform`).
- `statmanTermBM`, `statmanTermBMI`, `statmanTerm_reduces_iterApp`, `statmanTerm_xTrace`,
  `statmanTerm_not_weakEq_iterApp_var`, `statmanTermBM_not_weakEq_iterApp_var`: Section 4.2
  (`ex:nonstandard`).
- `bwiFixedPointComb`, `bwiFixedPointComb_isFixedPointCombinator`,
  `bwiFixedPointComb_traceInv_eq`, `bwiFixedPointComb_fails_rightmost`,
  `bwiFixedPointComb_constant_dupVarCount`: Section 4.3 (`ex:bwi`).
- `LambdaTerm`, `BetaStep`, `BetaEq`, `BetaEtaStep`, `BetaEtaEq`, `toLambdaBMI`,
  `bii_betaEq_i`, `bii_traceInv_ne_i`, `BMIBetaEtaFixedPointProblem`: Section 5.

## Source correspondence

- `main.tex` (Sections 4.1--4.3 and Section 5, lines 861--1102):
  `nonuniformFix_xTrace`, `nonuniformFix_traceInv_iterApp`, `statmanTerm_xTrace`,
  `statmanTerm_not_weakEq_iterApp_var`, `bwiFixedPointComb_isFixedPointCombinator`,
  `bwiFixedPointComb_traceInv_eq`, `bwiFixedPointComb_fails_rightmost`,
  `bwiFixedPointComb_constant_dupVarCount`, `bii_betaEq_i`, `bii_traceInv_ne_i`,
  `BMIBetaEtaFixedPointProblem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe v

section SequenceHelpers

private lemma isNormalForm_b_app {ℬ : Set CombConst} {V : Type v} (hB : CombConst.B ∈ ℬ)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    Relation.IsNormalForm (WeakRed ℬ) ((CombTerm.bconst .B hB).app a) := by
  rw [← isSyntaxNormal_eq_true_iff] at ha ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_const,
    isSyntaxNormal_const, true_and]
  exact ⟨by rw [isHeadRedex_def], ha⟩

private lemma isNormalForm_b_app_app {ℬ : Set CombConst} {V : Type v} (hB : CombConst.B ∈ ℬ)
    {a b : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a)
    (hb : Relation.IsNormalForm (WeakRed ℬ) b) :
    Relation.IsNormalForm (WeakRed ℬ) (((CombTerm.bconst .B hB).app a).app b) := by
  have ha' := isNormalForm_b_app hB ha
  rw [← isSyntaxNormal_eq_true_iff] at ha' hb ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_app,
    CombTerm.mapConst_const] at ha' ⊢
  exact ⟨by rw [isHeadRedex_def], ha', hb⟩

private lemma isNormalForm_w_app {ℬ : Set CombConst} {V : Type v} (hW : CombConst.W ∈ ℬ)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    Relation.IsNormalForm (WeakRed ℬ) ((CombTerm.bconst .W hW).app a) := by
  rw [← isSyntaxNormal_eq_true_iff] at ha ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_const,
    isSyntaxNormal_const, true_and]
  exact ⟨by rw [isHeadRedex_def], ha⟩

private lemma liStepInfo_iterApp_var {ℬ : Set CombConst} {V : Type v} (x : V) (r : ℕ)
    {u : CombTerm ↥ℬ V} {c : CombConst} {p q : ℕ}
    (hu : liStepInfo x u = some (c, p, q)) :
    liStepInfo x ((CombTerm.var x).iterApp r u) = some (c, r + p, q) := by
  induction r with
  | zero => simpa only [CombTerm.iterApp_zero, Nat.zero_add] using hu
  | succ r ih =>
    rw [CombTerm.iterApp_succ,
      liStepInfo_app_of_isNormalForm x (isNormalForm_weakRed_var x) ih,
      CombTerm.varCount_var_self, ← Nat.add_assoc, Nat.add_comm 1 r]

private lemma liftBasis_bconst {ℬ₁ ℬ₂ : Set CombConst} (h : ℬ₁ ⊆ ℬ₂) {V : Type v}
    (c : CombConst) (hc : c ∈ ℬ₁) :
    (CombTerm.bconst c hc : CombTerm ↥ℬ₁ V).liftBasis h = CombTerm.bconst c (h hc) := by
  rw [CombTerm.bconst_def, CombTerm.liftBasis_const, CombTerm.bconst_def]

private lemma liStepRule_iterApp_var {ℬ : Set CombConst} {V : Type v} (x : V) (r : ℕ)
    (u : CombTerm ↥ℬ V) :
    liStepRule ((CombTerm.var x).iterApp r u) = liStepRule u := by
  induction r with
  | zero => rw [CombTerm.iterApp_zero]
  | succ r ih =>
    rw [CombTerm.iterApp_succ, liStepRule_app,
      (liStepRule_eq_none_iff (.var x)).mpr (liStep_var x), ih]
    dsimp only
    rw [rootRule_def]
    cases liStepRule u <;> rfl

private lemma liSeq_eq_of_steps {ℬ : Set CombConst} {V : Type v} {t : CombTerm ↥ℬ V}
    (f : ℕ → CombTerm ↥ℬ V) (hf0 : f 0 = t)
    (hstep : ∀ k, LeftmostInnermost ℬ (f k) (f (k + 1))) (k : ℕ) :
    liSeq t k = f k := by
  induction k with
  | zero => rw [liSeq_zero, hf0]
  | succ k ih =>
    rw [liSeq_succ, ih, liStep_eq_some_iff.mpr (hstep k)]

private lemma not_exists_hasNormalForm_of_steps {ℬ : Set CombConst} {V : Type v}
    {t : CombTerm ↥ℬ V} (f : ℕ → CombTerm ↥ℬ V) (hf0 : f 0 = t)
    (hstep : ∀ k, LeftmostInnermost ℬ (f k) (f (k + 1))) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N := by
  rintro ⟨N, hred, hN⟩
  have hli := (weakRed_reflTransGen_iff_leftmostInnermost hN).mp hred
  rcases exists_liSeqOpt_eq_some_of_reflTransGen hli with ⟨n, hn⟩
  have heq := liSeqOpt_eq_some_iff_liSeq t n (by simp [hn])
  rw [hn, Option.some.injEq] at heq
  rw [liSeq_eq_of_steps f hf0 hstep n] at heq
  subst heq
  exact (hstep n).not_isNormalForm hN

private lemma iterApp_var_succ_right {C : Type*} {V : Type v} (x : V) (r : ℕ)
    (t : CombTerm C V) :
    (CombTerm.var x).iterApp r ((CombTerm.var x).app t) =
      (CombTerm.var x).iterApp (r + 1) t := by
  simpa only [CombTerm.iterApp_succ, CombTerm.iterApp_zero] using
    CombTerm.iterApp_add (CombTerm.var x : CombTerm C V) r 1 t

end SequenceHelpers

section NonUniformExample

/-- Auxiliary normal term $A_x := BxM$ in Section 4.1 (`ex:nonuniform`, `main.tex:872`). -/
def nonuniformArg {V : Type v} (x : V) : CombTerm ↥bmiBasis V :=
  ((CombTerm.bconst .B b_mem_bmiBasis).app (.var x)).app
    (CombTerm.bconst .M m_mem_bmiBasis)

/-- Non-uniform fixed point $F_x := M(BxM)$ in Section 4.1 (`ex:nonuniform`, `main.tex:873`). -/
def nonuniformFix {V : Type v} (x : V) : CombTerm ↥bmiBasis V :=
  (CombTerm.bconst .M m_mem_bmiBasis).app (nonuniformArg x)

lemma nonuniformArg_isNormalForm {V : Type v} (x : V) :
    Relation.IsNormalForm (WeakRed bmiBasis) (nonuniformArg x) :=
  isNormalForm_b_app_app b_mem_bmiBasis (isNormalForm_weakRed_var x)
    (isNormalForm_weakRed_bconst .M m_mem_bmiBasis)

lemma nonuniformArg_varCount {V : Type v} (x : V) :
    (nonuniformArg x).varCount x = 1 := by
  simp [nonuniformArg, CombTerm.bconst_def]

lemma nonuniformFix_not_rightmostIsVar {V : Type v} (x : V) :
    ¬ (nonuniformFix x).RightmostIsVar x := by
  simp [nonuniformFix, nonuniformArg, CombTerm.bconst_def]

private def nonuniformSeq {V : Type v} (x : V) (k : ℕ) : CombTerm ↥bmiBasis V :=
  if k % 2 = 0 then
    (CombTerm.var x).iterApp (k / 2) (nonuniformFix x)
  else
    (CombTerm.var x).iterApp (k / 2) ((nonuniformArg x).app (nonuniformArg x))

private lemma nonuniformSeq_even {V : Type v} (x : V) (i : ℕ) :
    nonuniformSeq x (2 * i) = (CombTerm.var x).iterApp i (nonuniformFix x) := by
  simp [nonuniformSeq]

private lemma nonuniformSeq_odd {V : Type v} (x : V) (i : ℕ) :
    nonuniformSeq x (2 * i + 1) =
      (CombTerm.var x).iterApp i ((nonuniformArg x).app (nonuniformArg x)) := by
  simp [nonuniformSeq, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]

private lemma nonuniformSeq_step {V : Type v} (x : V) (k : ℕ) :
    LeftmostInnermost bmiBasis (nonuniformSeq x k) (nonuniformSeq x (k + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · let i := k / 2
    have h2 : k = 2 * i := by omega
    rw [h2, nonuniformSeq_even, nonuniformSeq_odd]
    exact LeftmostInnermost.iterApp_var x i (LeftmostInnermost.m m_mem_bmiBasis
      (nonuniformArg_isNormalForm x))
  · let i := k / 2
    have h2 : k = 2 * i + 1 := by omega
    have hsucc : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
    rw [h2, hsucc, nonuniformSeq_odd, nonuniformSeq_even, ← iterApp_var_succ_right]
    refine LeftmostInnermost.iterApp_var x i ?_
    exact LeftmostInnermost.b b_mem_bmiBasis (isNormalForm_weakRed_var x)
      (isNormalForm_weakRed_bconst .M m_mem_bmiBasis) (nonuniformArg_isNormalForm x)

/-- $F_x$ reduces to $x^r F_x$ in $2r$ leftmost-innermost steps (`main.tex:880-883`). -/
theorem nonuniformFix_reflTransGen_iterApp {V : Type v} (x : V) (r : ℕ) :
    Relation.ReflTransGen (LeftmostInnermost bmiBasis)
      (nonuniformFix x) ((CombTerm.var x).iterApp r (nonuniformFix x)) := by
  have hred : ∀ n, Relation.ReflTransGen (LeftmostInnermost bmiBasis)
      (nonuniformSeq x 0) (nonuniformSeq x n) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (nonuniformSeq_step x n)
  simpa only [nonuniformSeq_even x 0, CombTerm.iterApp_zero,
    nonuniformSeq_even x r] using hred (2 * r)

/-- $F_x$ has no weak normal form (`main.tex:884`). -/
theorem nonuniformFix_not_exists_hasNormalForm {V : Type v} (x : V) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) (nonuniformFix x) N :=
  not_exists_hasNormalForm_of_steps (nonuniformSeq x)
    (by simp [nonuniformSeq_even x 0]) (nonuniformSeq_step x)

/-- Exact trace $\tau_x(F_x) = ((i, 1))_{i \in \mathbb{N}}$ (`main.tex:886-893`). -/
theorem nonuniformFix_xTrace {V : Type v} (x : V) (i : ℕ) :
    xTrace .M x (nonuniformFix x) validDupBasis_bmi (nonuniformFix_not_exists_hasNormalForm x) i =
      (i, 1) := by
  have he := infinite_dup_events validDupBasis_bmi (nonuniformFix_not_exists_hasNormalForm x)
  have hseq : ∀ k, liSeq (nonuniformFix x) k = nonuniformSeq x k :=
    liSeq_eq_of_steps (nonuniformSeq x) (by simp [nonuniformSeq_even x 0]) (nonuniformSeq_step x)
  have hrule_even : ∀ j, liStepRule (liSeq (nonuniformFix x) (2 * j)) = some .M := by
    intro j
    rw [hseq, nonuniformSeq_even, liStepRule_iterApp_var, liStepRule_eq_map_fst x,
      nonuniformFix, liStepInfo_m m_mem_bmiBasis x (nonuniformArg_isNormalForm x)]
    rfl
  have hrule_odd : ∀ j, liStepRule (liSeq (nonuniformFix x) (2 * j + 1)) ≠ some .M := by
    intro j h
    rw [hseq, nonuniformSeq_odd, liStepRule_iterApp_var, liStepRule_eq_map_fst x] at h
    have hb : liStepInfo x ((nonuniformArg x).app (nonuniformArg x)) =
        some (.B, 0, rootDupVarCount x ((nonuniformArg x).app (nonuniformArg x))) := by
      have harg := nonuniformArg_isNormalForm x
      have ha_none : liStepInfo x (nonuniformArg x) = none :=
        (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr harg)
      rw [liStepInfo_app, ha_none]
      simp [nonuniformArg, CombTerm.bconst_def, rootRule_def]
    rw [hb] at h
    cases h
  have hd : dupStepIdx .M (nonuniformFix x) he i = 2 * i := by
    refine dupStepIdx_eq_of_steps .M (nonuniformFix x) he (fun j ↦ 2 * j) hrule_even
      (fun m hm ↦ by omega) (fun j ↦ by omega) (fun j m h1 h2 ↦ ?_) i
    have hm : m = 2 * j + 1 := by omega
    rw [hm]
    exact hrule_odd j
  have hinfo : liStepInfo x (liSeq (nonuniformFix x) (dupStepIdx .M (nonuniformFix x) he i)) =
      some (.M, i, 1) := by
    rw [hd, hseq, nonuniformSeq_even]
    have hm0 := liStepInfo_m m_mem_bmiBasis x (nonuniformArg_isNormalForm x)
    rw [nonuniformArg_varCount] at hm0
    simpa only [nonuniformFix, Nat.add_zero] using liStepInfo_iterApp_var x i hm0
  exact xTrace_apply validDupBasis_bmi (nonuniformFix_not_exists_hasNormalForm x) i hinfo

/-- $\mathrm{Tr}_x(x^r F_x) = \mathrm{Tr}_x(F_x)$ for every $r \in \mathbb{N}$
(`main.tex:900-904`). -/
theorem nonuniformFix_traceInv_iterApp {V : Type v} (x : V) (r : ℕ) :
    traceInv bmiBasis .M x validDupBasis_bmi ((CombTerm.var x).iterApp r (nonuniformFix x)) =
      traceInv bmiBasis .M x validDupBasis_bmi (nonuniformFix x) :=
  (traceInv_eq_of_reflTransGen_leftmostInnermost (nonuniformFix_reflTransGen_iterApp x r)).symm

/-- Shift invariance $\beta \sim_{\mathrm{tail}} S_r \beta$ for
$\beta = ((i, 1))_{i \in \mathbb{N}}$ (`main.tex:894-899`). -/
theorem nonuniformFix_tailEquiv_shiftSeq {V : Type v} (x : V) (r : ℕ) :
    TailEquiv
      (xTrace .M x (nonuniformFix x) validDupBasis_bmi (nonuniformFix_not_exists_hasNormalForm x))
      (shiftSeq r (xTrace .M x (nonuniformFix x) validDupBasis_bmi
        (nonuniformFix_not_exists_hasNormalForm x))) :=
  ⟨r, 0, fun k ↦ by
    simp only [nonuniformFix_xTrace, shiftSeq_apply, Nat.zero_add]
    rw [Nat.add_comm k r]⟩

end NonUniformExample

section StatmanTermExample

/-- Statman's closed normal $BM$-term $T := BM(B(BM)B)$ (`main.tex:912-915`). -/
def statmanTermBM {V : Type v} : CombTerm ↥bmBasis V :=
  ((CombTerm.bconst .B b_mem_bmBasis).app (.bconst .M m_mem_bmBasis)).app
    (((CombTerm.bconst .B b_mem_bmBasis).app
      ((CombTerm.bconst .B b_mem_bmBasis).app (.bconst .M m_mem_bmBasis))).app
      (.bconst .B b_mem_bmBasis))

/-- Statman's term lifted to `bmiBasis`. -/
def statmanTermBMI {V : Type v} : CombTerm ↥bmiBasis V :=
  statmanTermBM.liftBasis bmBasis_subset_bmiBasis

lemma statmanTermBM_closed {V : Type v} : (statmanTermBM : CombTerm ↥bmBasis V).Closed := by
  rw [CombTerm.closed_iff]
  intro x
  simp [statmanTermBM, CombTerm.bconst_def]

lemma statmanTermBMI_closed {V : Type v} : (statmanTermBMI : CombTerm ↥bmiBasis V).Closed := by
  rw [CombTerm.closed_iff]
  intro x
  rw [statmanTermBMI, CombTerm.liftBasis_def, CombTerm.xFree_mapConst_iff]
  exact CombTerm.closed_iff.mp statmanTermBM_closed x

lemma statmanTermBM_isNormalForm {V : Type v} :
    Relation.IsNormalForm (WeakRed bmBasis) (statmanTermBM : CombTerm ↥bmBasis V) :=
  isNormalForm_b_app_app b_mem_bmBasis (isNormalForm_weakRed_bconst .M m_mem_bmBasis)
    (isNormalForm_b_app_app b_mem_bmBasis
      (isNormalForm_b_app b_mem_bmBasis (isNormalForm_weakRed_bconst .M m_mem_bmBasis))
      (isNormalForm_weakRed_bconst .B b_mem_bmBasis))

lemma statmanTermBMI_isNormalForm {V : Type v} :
    Relation.IsNormalForm (WeakRed bmiBasis) (statmanTermBMI : CombTerm ↥bmiBasis V) :=
  (isNormalForm_weakRed_liftBasis_iff bmBasis_subset_bmiBasis statmanTermBM).mpr
    statmanTermBM_isNormalForm

/-- Inductive family $A_0 := BM(Bx)$, $A_{n+1} := (Bx)A_n$ (`main.tex:921-926`). -/
def statmanA {V : Type v} (x : V) : ℕ → CombTerm ↥bmiBasis V
  | 0 => ((CombTerm.bconst .B b_mem_bmiBasis).app (.bconst .M m_mem_bmiBasis)).app
      ((CombTerm.bconst .B b_mem_bmiBasis).app (.var x))
  | n + 1 => ((CombTerm.bconst .B b_mem_bmiBasis).app (.var x)).app (statmanA x n)

lemma statmanA_isNormalForm {V : Type v} (x : V) (n : ℕ) :
    Relation.IsNormalForm (WeakRed bmiBasis) (statmanA x n) := by
  induction n with
  | zero =>
    exact isNormalForm_b_app_app b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis)
      (isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_var x))
  | succ n ih =>
    exact isNormalForm_b_app_app b_mem_bmiBasis (isNormalForm_weakRed_var x) ih

lemma statmanA_varCount {V : Type v} (x : V) (n : ℕ) :
    (statmanA x n).varCount x = n + 1 := by
  induction n with
  | zero => simp [statmanA, CombTerm.bconst_def]
  | succ n ih =>
    simp only [statmanA, CombTerm.bconst_def, CombTerm.varCount_app, CombTerm.varCount_const,
      CombTerm.varCount_var_self, Nat.zero_add, ih]
    omega

/-- Triangular sequence $d_n := n(n-1)/2$ (`main.tex:950`). -/
def statmanShift (n : ℕ) : ℕ :=
  n * (n - 1) / 2

lemma statmanShift_zero : statmanShift 0 = 0 := by
  simp [statmanShift]

lemma statmanShift_succ (n : ℕ) : statmanShift (n + 1) = statmanShift n + n := by
  cases n with
  | zero => simp [statmanShift]
  | succ k =>
    simp only [statmanShift, Nat.add_sub_cancel]
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.mul_comm (k + 2) (k + 1), Nat.mul_add (k + 1) k 2, Nat.mul_comm (k + 1) 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

lemma le_statmanShift_succ (n : ℕ) : n ≤ statmanShift (n + 1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hk : statmanShift (k + 2) = (k + 2) * (k + 1) / 2 := by simp [statmanShift]
    rw [hk]
    have h2 : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)

/-- Cumulative step index of the $n$-th $M$-contraction in $Tx$: $g(0) = 2$,
$g(n+1) = g(n) + n + 2$. -/
def statmanMStep : ℕ → ℕ
  | 0 => 2
  | n + 1 => statmanMStep n + n + 2

lemma statmanMStep_strictMono : StrictMono statmanMStep := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simp only [statmanMStep]
  omega

private lemma statmanMid_step {V : Type v} (x : V) (n k : ℕ) (hk : k < n) :
    LeftmostInnermost bmiBasis
      ((CombTerm.var x).iterApp (statmanShift n + k)
        ((statmanA x (n - k)).app (statmanA x n)))
      ((CombTerm.var x).iterApp (statmanShift n + (k + 1))
        ((statmanA x (n - (k + 1))).app (statmanA x n))) ∧
    liStepRule
      ((CombTerm.var x).iterApp (statmanShift n + k)
        ((statmanA x (n - k)).app (statmanA x n))) = some .B := by
  obtain ⟨d, hd⟩ : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
  have hd' : n - (k + 1) = d := by omega
  rw [hd, hd']
  have hA : Relation.IsNormalForm (WeakRed bmiBasis) ((CombTerm.bconst .B b_mem_bmiBasis).app
      (.var x)) :=
    isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_var x)
  have hBx : liStepInfo x ((CombTerm.bconst .B b_mem_bmiBasis).app (.var x)) = none :=
    (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr hA)
  have hd_nf : liStepInfo x (statmanA x d) = none :=
    (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (statmanA_isNormalForm x d))
  have hn_nf : liStepInfo x (statmanA x n) = none :=
    (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (statmanA_isNormalForm x n))
  have hrule : liStepRule
      ((CombTerm.var x).iterApp (statmanShift n + k)
        ((statmanA x (d + 1)).app (statmanA x n))) = some .B := by
    rw [liStepRule_iterApp_var, liStepRule_eq_map_fst x, statmanA]
    have hl : liStepInfo x (((CombTerm.bconst .B b_mem_bmiBasis).app (.var x)).app
        (statmanA x d)) = none := by
      rw [liStepInfo_app, hBx, hd_nf]
      simp [CombTerm.bconst_def, rootRule_def]
    rw [liStepInfo_app, hl, hn_nf]
    simp [CombTerm.bconst_def, rootRule_def]
  refine ⟨?_, hrule⟩
  rw [show statmanShift n + (k + 1) = (statmanShift n + k) + 1 by omega,
    ← iterApp_var_succ_right]
  exact LeftmostInnermost.iterApp_var x (statmanShift n + k)
    (LeftmostInnermost.b b_mem_bmiBasis (isNormalForm_weakRed_var x)
      (statmanA_isNormalForm x d) (statmanA_isNormalForm x n))

private lemma statmanTerm_liSeq_block {V : Type v} (x : V) (n : ℕ) :
    liSeq (statmanTermBMI.app (.var x)) (statmanMStep n) =
      (CombTerm.var x).iterApp (statmanShift n)
        ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x n)) ∧
    (∀ k < n + 2,
      liStepRule (liSeq (statmanTermBMI.app (.var x)) (statmanMStep n + k)) =
        if k = 0 then some .M else some .B) := by
  induction n with
  | zero =>
    have h01 : LeftmostInnermost bmiBasis (statmanTermBMI.app (.var x))
        ((CombTerm.bconst .M m_mem_bmiBasis).app
          ((((CombTerm.bconst .B b_mem_bmiBasis).app
            ((CombTerm.bconst .B b_mem_bmiBasis).app
              (.bconst .M m_mem_bmiBasis))).app
            (.bconst .B b_mem_bmiBasis)).app (.var x))) := by
      simp only [statmanTermBMI, statmanTermBM, CombTerm.liftBasis_app, liftBasis_bconst]
      refine LeftmostInnermost.b b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis) ?_
        (isNormalForm_weakRed_var x)
      exact isNormalForm_b_app_app b_mem_bmiBasis
        (isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis))
        (isNormalForm_weakRed_bconst .B b_mem_bmiBasis)
    have h12 : LeftmostInnermost bmiBasis
        ((CombTerm.bconst .M m_mem_bmiBasis).app
          ((((CombTerm.bconst .B b_mem_bmiBasis).app
            ((CombTerm.bconst .B b_mem_bmiBasis).app
              (.bconst .M m_mem_bmiBasis))).app
            (.bconst .B b_mem_bmiBasis)).app (.var x)))
        ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x 0)) := by
      refine LeftmostInnermost.appRight (isNormalForm_weakRed_bconst .M m_mem_bmiBasis) ?_
      exact LeftmostInnermost.b b_mem_bmiBasis
        (isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis))
        (isNormalForm_weakRed_bconst .B b_mem_bmiBasis) (isNormalForm_weakRed_var x)
    have hseq2 : liSeq (statmanTermBMI.app (.var x)) 2 =
        (CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x 0) := by
      rw [liSeq_succ, liSeq_succ, liSeq_zero, liStep_eq_some_iff.mpr h01,
        liStep_eq_some_iff.mpr h12]
    have hstep2 : liSeq (statmanTermBMI.app (.var x)) (statmanMStep 0) =
        (CombTerm.var x).iterApp (statmanShift 0)
          ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x 0)) := by
      simpa [statmanMStep, statmanShift_zero] using hseq2
    refine ⟨hstep2, fun k hk ↦ ?_⟩
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · rw [Nat.add_zero, hstep2, statmanShift_zero, CombTerm.iterApp_zero,
        liStepRule_eq_map_fst x, liStepInfo_m m_mem_bmiBasis x (statmanA_isNormalForm x 0)]
      rfl
    · have hm : LeftmostInnermost bmiBasis
          ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x 0))
          ((statmanA x 0).app (statmanA x 0)) :=
        LeftmostInnermost.m m_mem_bmiBasis (statmanA_isNormalForm x 0)
      have hseq3 : liSeq (statmanTermBMI.app (.var x)) (statmanMStep 0 + 1) =
          (statmanA x 0).app (statmanA x 0) := by
        rw [liSeq_succ, statmanMStep, hseq2, liStep_eq_some_iff.mpr hm]
      rw [hseq3, liStepRule_eq_map_fst x]
      have h0_nf : liStepInfo x (statmanA x 0) = none :=
        (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (statmanA_isNormalForm x 0))
      rw [liStepInfo_app, h0_nf]
      simp [statmanA, CombTerm.bconst_def, rootRule_def]
  | succ n ih =>
    rcases ih with ⟨hhead, _⟩
    have hm_step : LeftmostInnermost bmiBasis
        ((CombTerm.var x).iterApp (statmanShift n)
          ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x n)))
        ((CombTerm.var x).iterApp (statmanShift n)
          ((statmanA x n).app (statmanA x n))) :=
      LeftmostInnermost.iterApp_var x (statmanShift n)
        (LeftmostInnermost.m m_mem_bmiBasis (statmanA_isNormalForm x n))
    have hmid : ∀ k ≤ n, liSeq (statmanTermBMI.app (.var x)) (statmanMStep n + 1 + k) =
        (CombTerm.var x).iterApp (statmanShift n + k)
          ((statmanA x (n - k)).app (statmanA x n)) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.add_zero, liSeq_succ, hhead, liStep_eq_some_iff.mpr hm_step]
        simp
      | succ k ihk =>
        intro hk
        rw [← Nat.add_assoc, liSeq_succ, ihk (by omega),
          liStep_eq_some_iff.mpr (statmanMid_step x n k (by omega)).1]
    have hlast : LeftmostInnermost bmiBasis
        ((CombTerm.var x).iterApp (statmanShift n + n)
          ((statmanA x 0).app (statmanA x n)))
        ((CombTerm.var x).iterApp (statmanShift (n + 1))
          ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x (n + 1)))) := by
      rw [statmanShift_succ]
      exact LeftmostInnermost.iterApp_var x (statmanShift n + n)
        (LeftmostInnermost.b b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis)
          (isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_var x))
          (statmanA_isNormalForm x n))
    have hnext : liSeq (statmanTermBMI.app (.var x)) (statmanMStep (n + 1)) =
        (CombTerm.var x).iterApp (statmanShift (n + 1))
          ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x (n + 1))) := by
      have hm_eq : statmanMStep (n + 1) = (statmanMStep n + 1 + n) + 1 := by
        simp only [statmanMStep]; omega
      rw [hm_eq, liSeq_succ, hmid n (le_refl n), Nat.sub_self, liStep_eq_some_iff.mpr hlast]
    refine ⟨hnext, fun k hk ↦ ?_⟩
    cases k with
    | zero =>
      rw [Nat.add_zero, hnext, liStepRule_iterApp_var, liStepRule_eq_map_fst x,
        liStepInfo_m m_mem_bmiBasis x (statmanA_isNormalForm x (n + 1))]
      rfl
    | succ k' =>
      have hm1 : LeftmostInnermost bmiBasis
          ((CombTerm.var x).iterApp (statmanShift (n + 1))
            ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x (n + 1))))
          ((CombTerm.var x).iterApp (statmanShift (n + 1))
            ((statmanA x (n + 1)).app (statmanA x (n + 1)))) :=
        LeftmostInnermost.iterApp_var x (statmanShift (n + 1))
          (LeftmostInnermost.m m_mem_bmiBasis (statmanA_isNormalForm x (n + 1)))
      have hmid' : ∀ j ≤ n + 1,
          liSeq (statmanTermBMI.app (.var x)) (statmanMStep (n + 1) + 1 + j) =
            (CombTerm.var x).iterApp (statmanShift (n + 1) + j)
              ((statmanA x (n + 1 - j)).app (statmanA x (n + 1))) := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [Nat.add_zero, liSeq_succ, hnext, liStep_eq_some_iff.mpr hm1]
          simp
        | succ j ihj =>
          intro hj
          rw [← Nat.add_assoc, liSeq_succ, ihj (by omega),
            liStep_eq_some_iff.mpr (statmanMid_step x (n + 1) j (by omega)).1]
      by_cases hk' : k' < n + 1
      · have hidx : statmanMStep (n + 1) + (k' + 1) = statmanMStep (n + 1) + 1 + k' := by omega
        rw [hidx, hmid' k' (by omega), ite_eq_right (Nat.succ_ne_zero k')]
        exact (statmanMid_step x (n + 1) k' hk').2
      · have hk_eq : k' = n + 1 := by omega
        subst hk_eq
        have hidx : statmanMStep (n + 1) + (n + 1 + 1) =
            statmanMStep (n + 1) + 1 + (n + 1) := by omega
        rw [hidx, hmid' (n + 1) (le_refl (n + 1)), Nat.sub_self,
          ite_eq_right (Nat.succ_ne_zero _)]
        rw [liStepRule_iterApp_var, liStepRule_eq_map_fst x]
        have h0_nf : liStepInfo x (statmanA x 0) = none :=
          (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (statmanA_isNormalForm x 0))
        have hn_nf : liStepInfo x (statmanA x (n + 1)) = none :=
          (liStepInfo_eq_none_iff x _).mpr
            (liStep_eq_none_iff.mpr (statmanA_isNormalForm x (n + 1)))
        rw [liStepInfo_app, h0_nf, hn_nf]
        simp [statmanA, CombTerm.bconst_def, rootRule_def]

/-- For every $n \in \mathbb{N}$, $Tx \to_w^\ast x^n R_n$ (`main.tex:103, 916-918`). -/
theorem statmanTerm_reduces_iterApp {V : Type v} (x : V) (n : ℕ) :
    ∃ R : CombTerm ↥bmiBasis V,
      Relation.ReflTransGen (WeakRed bmiBasis)
        (statmanTermBMI.app (.var x)) ((CombTerm.var x).iterApp n R) := by
  refine ⟨(CombTerm.var x).iterApp (statmanShift (n + 1) - n)
      ((CombTerm.bconst .M m_mem_bmiBasis).app (statmanA x (n + 1))), ?_⟩
  rw [CombTerm.iterApp_add, Nat.add_sub_of_le (le_statmanShift_succ n),
    ← (statmanTerm_liSeq_block x (n + 1)).1]
  exact LeftmostInnermost.to_reflTransGen_weakRed (liSeq_reflTransGen _ _)

/-- $Tx$ has no weak normal form (`main.tex:954`). -/
theorem statmanTerm_not_exists_hasNormalForm {V : Type v} (x : V) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) (statmanTermBMI.app (.var x)) N := by
  rintro ⟨N, hred, hN⟩
  have hli := (weakRed_reflTransGen_iff_leftmostInnermost hN).mp hred
  rcases exists_liSeqOpt_eq_some_of_reflTransGen hli with ⟨m, hm⟩
  have heq := liSeqOpt_eq_some_iff_liSeq (statmanTermBMI.app (.var x)) m (by simp [hm])
  rw [hm, Option.some.injEq] at heq
  have hrule : liStepRule (liSeq (statmanTermBMI.app (.var x)) m) = none := by
    rw [← heq, liStepRule_eq_none_iff, liStep_eq_none_iff]
    exact hN
  have hnot_none : ∀ j, liStepRule (liSeq (statmanTermBMI.app (.var x)) j) ≠ none := by
    intro j
    rcases lt_or_ge j 2 with hj2 | hj2
    · have hj_or : j = 0 ∨ j = 1 := by omega
      rcases hj_or with rfl | rfl
      · intro h
        rw [liSeq_zero] at h
        have hstep := (statmanTerm_liSeq_block x 0).1
        have hst0 : liStep (statmanTermBMI.app (.var x)) = none :=
          (liStepRule_eq_none_iff _).mp h
        have hconst : ∀ k, liSeq (statmanTermBMI.app (.var x)) k =
            statmanTermBMI.app (.var x) := by
          intro k
          induction k with
          | zero => rw [liSeq_zero]
          | succ k ihk => rw [liSeq_succ, ihk, hst0]
        rw [statmanMStep, hconst 2] at hstep
        simp only [statmanShift_zero, CombTerm.iterApp_zero] at hstep
        have hleaf := congrArg CombTerm.leafCount hstep
        simp [statmanTermBMI, statmanTermBM, statmanA, CombTerm.bconst_def] at hleaf
      · intro h
        have hst1 : liStep (liSeq (statmanTermBMI.app (.var x)) 1) = none :=
          (liStepRule_eq_none_iff _).mp h
        have heq2 : liSeq (statmanTermBMI.app (.var x)) 2 =
            liSeq (statmanTermBMI.app (.var x)) 1 := by
          rw [liSeq_succ, hst1]
        have hrule2 : liStepRule (liSeq (statmanTermBMI.app (.var x)) 2) = some .M :=
          (statmanTerm_liSeq_block x 0).2 0 (by decide)
        rw [heq2, h] at hrule2
        cases hrule2
    · have hex : ∃ n k, k < n + 2 ∧ j = statmanMStep n + k := by
        induction j with
        | zero => omega
        | succ j ihj =>
          by_cases hj_eq : j = 1
          · subst hj_eq
            exact ⟨0, 0, by decide, rfl⟩
          · rcases ihj (by omega) with ⟨n, k, hk, hj_def⟩
            by_cases hk1 : k + 1 < n + 2
            · refine ⟨n, k + 1, hk1, by omega⟩
            · have hk_top : k = n + 1 := by omega
              subst hk_top
              refine ⟨n + 1, 0, by omega, ?_⟩
              simp only [statmanMStep]
              omega
      rcases hex with ⟨n, k, hk, rfl⟩
      rw [(statmanTerm_liSeq_block x n).2 k hk]
      split_ifs <;> intro h <;> cases h
  exact hnot_none m hrule

/-- Exact trace $\tau_x(Tx) = ((n(n-1)/2, n+1))_{n \in \mathbb{N}}$ (`main.tex:952-955`). -/
theorem statmanTerm_xTrace {V : Type v} (x : V) (n : ℕ) :
    xTrace .M x (statmanTermBMI.app (.var x)) validDupBasis_bmi
        (statmanTerm_not_exists_hasNormalForm x) n =
      (n * (n - 1) / 2, n + 1) := by
  have he := infinite_dup_events validDupBasis_bmi (statmanTerm_not_exists_hasNormalForm x)
  have hd : dupStepIdx .M (statmanTermBMI.app (.var x)) he n = statmanMStep n := by
    refine dupStepIdx_eq_of_steps .M (statmanTermBMI.app (.var x)) he statmanMStep
      (fun j ↦ (statmanTerm_liSeq_block x j).2 0 (by omega))
      (fun m hm ↦ ?_) (fun j ↦ statmanMStep_strictMono (Nat.lt_succ_self j))
      (fun j m hm1 hm2 ↦ ?_) n
    · have hm01 : m = 0 ∨ m = 1 := by
        simp only [statmanMStep] at hm
        omega
      rcases hm01 with rfl | rfl
      · intro h
        rw [liSeq_zero, liStepRule_eq_map_fst x] at h
        have hxb : liStepInfo x (statmanTermBMI.app (.var x)) = some (.B, 0, 0) := by
          have hnf := (liStepInfo_eq_none_iff x _).mpr
            (liStep_eq_none_iff.mpr statmanTermBMI_isNormalForm)
          rw [liStepInfo_app, hnf, liStepInfo_var]
          simp [statmanTermBMI, statmanTermBM, CombTerm.bconst_def, rootRule_def,
            rootDupVarCount_def]
        rw [hxb] at h
        cases h
      · have h01 : LeftmostInnermost bmiBasis (statmanTermBMI.app (.var x))
            ((CombTerm.bconst .M m_mem_bmiBasis).app
              ((((CombTerm.bconst .B b_mem_bmiBasis).app
                ((CombTerm.bconst .B b_mem_bmiBasis).app
                  (.bconst .M m_mem_bmiBasis))).app
                (.bconst .B b_mem_bmiBasis)).app (.var x))) := by
          simp only [statmanTermBMI, statmanTermBM, CombTerm.liftBasis_app,
            liftBasis_bconst]
          refine LeftmostInnermost.b b_mem_bmiBasis
            (isNormalForm_weakRed_bconst .M m_mem_bmiBasis) ?_ (isNormalForm_weakRed_var x)
          exact isNormalForm_b_app_app b_mem_bmiBasis
            (isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis))
            (isNormalForm_weakRed_bconst .B b_mem_bmiBasis)
        rw [liSeq_succ, liSeq_zero, liStep_eq_some_iff.mpr h01, liStepRule_eq_map_fst x]
        have hm_nf : liStepInfo x (CombTerm.bconst .M m_mem_bmiBasis : CombTerm ↥bmiBasis V) =
            none := (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr
          (isNormalForm_weakRed_bconst .M m_mem_bmiBasis))
        have hsub : liStepInfo x
            ((((CombTerm.bconst .B b_mem_bmiBasis).app
              ((CombTerm.bconst .B b_mem_bmiBasis).app
                (.bconst .M m_mem_bmiBasis))).app
              (.bconst .B b_mem_bmiBasis)).app (.var x)) = some (.B, 0, 0) := by
          have hl : liStepInfo x (((CombTerm.bconst .B b_mem_bmiBasis).app
              ((CombTerm.bconst .B b_mem_bmiBasis).app
                (.bconst .M m_mem_bmiBasis))).app
              (.bconst .B b_mem_bmiBasis) : CombTerm ↥bmiBasis V) = none := by
            refine (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr ?_)
            exact isNormalForm_b_app_app b_mem_bmiBasis
              (isNormalForm_b_app b_mem_bmiBasis (isNormalForm_weakRed_bconst .M m_mem_bmiBasis))
              (isNormalForm_weakRed_bconst .B b_mem_bmiBasis)
          rw [liStepInfo_app, hl, liStepInfo_var]
          simp [CombTerm.bconst_def, rootRule_def, rootDupVarCount_def]
        rw [liStepInfo_app, hm_nf, hsub]
        intro hc
        cases hc
    · obtain ⟨k, hk1, hk2, rfl⟩ : ∃ k, 1 ≤ k ∧ k < j + 2 ∧ m = statmanMStep j + k := by
        refine ⟨m - statmanMStep j, by omega, ?_, by omega⟩
        simp only [statmanMStep] at hm2
        omega
      have hrule := (statmanTerm_liSeq_block x j).2 k hk2
      rw [hrule, ite_eq_right (by omega)]
      intro hc; cases hc
  have hinfo : liStepInfo x (liSeq (statmanTermBMI.app (.var x))
      (dupStepIdx .M (statmanTermBMI.app (.var x)) he n)) =
      some (.M, statmanShift n, n + 1) := by
    rw [hd, (statmanTerm_liSeq_block x n).1]
    have hm0 := liStepInfo_m m_mem_bmiBasis x (statmanA_isNormalForm x n)
    rw [statmanA_varCount] at hm0
    simpa only [Nat.add_zero] using liStepInfo_iterApp_var x (statmanShift n) hm0
  exact xTrace_apply validDupBasis_bmi (statmanTerm_not_exists_hasNormalForm x) n hinfo

/-- $Tx \neq_w x^r(Tx)$ for every $r \geq 1$, and $T$ is not a fixed-point combinator
(`main.tex:962-968`). -/
theorem statmanTerm_not_weakEq_iterApp_var {V : Type v} (x : V) {r : ℕ} (hr : 1 ≤ r) :
    ¬ WeakEq bmiBasis (statmanTermBMI.app (.var x))
        ((CombTerm.var x).iterApp r (statmanTermBMI.app (.var x))) :=
  bmi_not_weakEq_iterApp_var x (CombTerm.closed_iff.mp statmanTermBMI_closed x) hr

/-- $tx \neq_w x^r(tx)$ in `bmBasis` for every $r \geq 1$ (`main.tex:962-968`). -/
theorem statmanTermBM_not_weakEq_iterApp_var {V : Type v} (x : V) {r : ℕ} (hr : 1 ≤ r) :
    ¬ WeakEq bmBasis (statmanTermBM.app (.var x))
        ((CombTerm.var x).iterApp r (statmanTermBM.app (.var x))) :=
  bm_not_weakEq_iterApp_var x (CombTerm.closed_iff.mp statmanTermBM_closed x) hr

end StatmanTermExample

section BWIExample

/-- Curry's $BWI$ fixed-point combinator $Y := B(WI)(BWB)$ (`main.tex:987-990`). -/
def bwiFixedPointComb {V : Type v} : CombTerm ↥bwiBasis V :=
  ((CombTerm.bconst .B b_mem_bwiBasis).app
    ((CombTerm.bconst .W w_mem_bwiBasis).app (.bconst .I i_mem_bwiBasis))).app
    (((CombTerm.bconst .B b_mem_bwiBasis).app (.bconst .W w_mem_bwiBasis)).app
      (.bconst .B b_mem_bwiBasis))

/-- Auxiliary normal term $A_x := W(Bx)$ in Section 4.3 (`main.tex:991`). -/
def bwiArg {V : Type v} (x : V) : CombTerm ↥bwiBasis V :=
  (CombTerm.bconst .W w_mem_bwiBasis).app
    ((CombTerm.bconst .B b_mem_bwiBasis).app (.var x))

lemma bwiFixedPointComb_closed {V : Type v} :
    (bwiFixedPointComb : CombTerm ↥bwiBasis V).Closed := by
  rw [CombTerm.closed_iff]
  intro x
  simp [bwiFixedPointComb, CombTerm.bconst_def]

lemma bwiFixedPointComb_isNormalForm {V : Type v} :
    Relation.IsNormalForm (WeakRed bwiBasis) (bwiFixedPointComb : CombTerm ↥bwiBasis V) :=
  isNormalForm_b_app_app b_mem_bwiBasis
    (isNormalForm_w_app w_mem_bwiBasis (isNormalForm_weakRed_bconst .I i_mem_bwiBasis))
    (isNormalForm_b_app_app b_mem_bwiBasis
      (isNormalForm_weakRed_bconst .W w_mem_bwiBasis)
      (isNormalForm_weakRed_bconst .B b_mem_bwiBasis))

lemma bwiArg_isNormalForm {V : Type v} (x : V) :
    Relation.IsNormalForm (WeakRed bwiBasis) (bwiArg x) :=
  isNormalForm_w_app w_mem_bwiBasis
    (isNormalForm_b_app b_mem_bwiBasis (isNormalForm_weakRed_var x))

lemma bwiArg_varCount {V : Type v} (x : V) : (bwiArg x).varCount x = 1 := by
  simp [bwiArg, CombTerm.bconst_def]

private def bwiAASeq {V : Type v} (x : V) (k : ℕ) : CombTerm ↥bwiBasis V :=
  if k % 2 = 0 then
    (CombTerm.var x).iterApp (k / 2) ((bwiArg x).app (bwiArg x))
  else
    (CombTerm.var x).iterApp (k / 2)
      ((((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)).app (bwiArg x)).app (bwiArg x))

private lemma bwiAASeq_even {V : Type v} (x : V) (i : ℕ) :
    bwiAASeq x (2 * i) = (CombTerm.var x).iterApp i ((bwiArg x).app (bwiArg x)) := by
  simp [bwiAASeq]

private lemma bwiAASeq_odd {V : Type v} (x : V) (i : ℕ) :
    bwiAASeq x (2 * i + 1) = (CombTerm.var x).iterApp i
      ((((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)).app (bwiArg x)).app (bwiArg x)) := by
  simp [bwiAASeq, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]

private lemma bwiAASeq_step {V : Type v} (x : V) (k : ℕ) :
    LeftmostInnermost bwiBasis (bwiAASeq x k) (bwiAASeq x (k + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · let i := k / 2
    have h2 : k = 2 * i := by omega
    rw [h2, bwiAASeq_even, bwiAASeq_odd]
    refine LeftmostInnermost.iterApp_var x i ?_
    exact LeftmostInnermost.w w_mem_bwiBasis
      (isNormalForm_b_app b_mem_bwiBasis (isNormalForm_weakRed_var x)) (bwiArg_isNormalForm x)
  · let i := k / 2
    have h2 : k = 2 * i + 1 := by omega
    have hsucc : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
    rw [h2, hsucc, bwiAASeq_odd, bwiAASeq_even, ← iterApp_var_succ_right]
    refine LeftmostInnermost.iterApp_var x i ?_
    exact LeftmostInnermost.b b_mem_bwiBasis (isNormalForm_weakRed_var x)
      (bwiArg_isNormalForm x) (bwiArg_isNormalForm x)

private def bwiYSeq {V : Type v} (x : V) : ℕ → CombTerm ↥bwiBasis V
  | 0 => bwiFixedPointComb.app (.var x)
  | 1 => ((CombTerm.bconst .W w_mem_bwiBasis).app (.bconst .I i_mem_bwiBasis)).app
      ((((CombTerm.bconst .B b_mem_bwiBasis).app (.bconst .W w_mem_bwiBasis)).app
        (.bconst .B b_mem_bwiBasis)).app (.var x))
  | 2 => ((CombTerm.bconst .W w_mem_bwiBasis).app (.bconst .I i_mem_bwiBasis)).app (bwiArg x)
  | 3 => ((CombTerm.bconst .I i_mem_bwiBasis).app (bwiArg x)).app (bwiArg x)
  | k + 4 => bwiAASeq x k

private lemma bwiYSeq_zero {V : Type v} (x : V) :
    bwiYSeq x 0 = bwiFixedPointComb.app (.var x) := rfl

private lemma bwiYSeq_four {V : Type v} (x : V) :
    bwiYSeq x 4 = (bwiArg x).app (bwiArg x) := by
  simp [bwiYSeq, bwiAASeq]

private lemma bwiYSeq_add_four {V : Type v} (x : V) (k : ℕ) :
    bwiYSeq x (k + 4) = bwiAASeq x k := rfl

private lemma bwiYSeq_step {V : Type v} (x : V) (k : ℕ) :
    LeftmostInnermost bwiBasis (bwiYSeq x k) (bwiYSeq x (k + 1)) := by
  match k with
  | 0 =>
    exact LeftmostInnermost.b b_mem_bwiBasis
      (isNormalForm_w_app w_mem_bwiBasis (isNormalForm_weakRed_bconst .I i_mem_bwiBasis))
      (isNormalForm_b_app_app b_mem_bwiBasis (isNormalForm_weakRed_bconst .W w_mem_bwiBasis)
        (isNormalForm_weakRed_bconst .B b_mem_bwiBasis))
      (isNormalForm_weakRed_var x)
  | 1 =>
    refine LeftmostInnermost.appRight
      (isNormalForm_w_app w_mem_bwiBasis (isNormalForm_weakRed_bconst .I i_mem_bwiBasis)) ?_
    exact LeftmostInnermost.b b_mem_bwiBasis (isNormalForm_weakRed_bconst .W w_mem_bwiBasis)
      (isNormalForm_weakRed_bconst .B b_mem_bwiBasis) (isNormalForm_weakRed_var x)
  | 2 =>
    exact LeftmostInnermost.w w_mem_bwiBasis (isNormalForm_weakRed_bconst .I i_mem_bwiBasis)
      (bwiArg_isNormalForm x)
  | 3 =>
    rw [bwiYSeq_four]
    exact LeftmostInnermost.appLeft
      (LeftmostInnermost.i i_mem_bwiBasis (bwiArg_isNormalForm x))
  | k + 4 => exact bwiAASeq_step x k

private def bwiWStep : ℕ → ℕ
  | 0 => 2
  | j + 1 => 4 + 2 * j

/-- Curry's $B(WI)(BWB)$ is a fixed-point combinator in $BWI$ (`main.tex:993-1009`). -/
theorem bwiFixedPointComb_isFixedPointCombinator {V : Type v} :
    IsFixedPointCombinator bwiBasis (bwiFixedPointComb : CombTerm ↥bwiBasis V) := by
  rw [isFixedPointCombinator_iff]
  refine ⟨bwiFixedPointComb_closed, fun x ↦ ?_⟩
  have hY_AA : WeakEq bwiBasis (bwiFixedPointComb.app (.var x)) ((bwiArg x).app (bwiArg x)) := by
    have h4 : Relation.ReflTransGen (LeftmostInnermost bwiBasis)
        (bwiFixedPointComb.app (.var x)) (bwiYSeq x 4) :=
      ((Relation.ReflTransGen.single (bwiYSeq_step x 0)).tail (bwiYSeq_step x 1)).tail
        (bwiYSeq_step x 2) |>.tail (bwiYSeq_step x 3)
    rw [bwiYSeq_four] at h4
    exact WeakEq.of_reflTransGen (LeftmostInnermost.to_reflTransGen_weakRed h4)
  have hAA_xAA : WeakEq bwiBasis ((bwiArg x).app (bwiArg x))
      ((CombTerm.var x).app ((bwiArg x).app (bwiArg x))) := by
    have h2 : Relation.ReflTransGen (LeftmostInnermost bwiBasis)
        ((bwiArg x).app (bwiArg x)) ((CombTerm.var x).app ((bwiArg x).app (bwiArg x))) := by
      have hb0 := bwiAASeq_step x 0
      have hb1 := bwiAASeq_step x 1
      rw [bwiAASeq_even x 0, CombTerm.iterApp_zero] at hb0
      rw [show (1 + 1 : ℕ) = 2 * 1 by rfl, bwiAASeq_even x 1,
        CombTerm.iterApp_succ, CombTerm.iterApp_zero] at hb1
      exact (Relation.ReflTransGen.single hb0).tail hb1
    exact WeakEq.of_reflTransGen (LeftmostInnermost.to_reflTransGen_weakRed h2)
  exact hY_AA.trans (hAA_xAA.trans (WeakEq.appRight hY_AA.symm))

theorem bwiAA_not_exists_hasNormalForm {V : Type v} (x : V) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed bwiBasis) ((bwiArg x).app (bwiArg x)) N :=
  not_exists_hasNormalForm_of_steps (bwiAASeq x) (by simp [bwiAASeq_even x 0]) (bwiAASeq_step x)

theorem bwiFixedPointComb_not_exists_hasNormalForm {V : Type v} (x : V) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed bwiBasis) (bwiFixedPointComb.app (.var x)) N :=
  not_exists_hasNormalForm_of_steps (bwiYSeq x) rfl (bwiYSeq_step x)

/-- Exact $BWI$-trace $\tau_x^{BWI}(A_x A_x) = ((i, 1))_{i \in \mathbb{N}}$
(`main.tex:1040-1046`). -/
theorem bwiAA_xTrace {V : Type v} (x : V) (i : ℕ) :
    xTrace .W x ((bwiArg x).app (bwiArg x)) validDupBasis_bwi
        (bwiAA_not_exists_hasNormalForm x) i = (i, 1) := by
  have he := infinite_dup_events validDupBasis_bwi (bwiAA_not_exists_hasNormalForm x)
  have hseq : ∀ k, liSeq ((bwiArg x).app (bwiArg x)) k = bwiAASeq x k :=
    liSeq_eq_of_steps (bwiAASeq x) (by simp [bwiAASeq_even x 0]) (bwiAASeq_step x)
  have hBx : Relation.IsNormalForm (WeakRed bwiBasis)
      ((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)) :=
    isNormalForm_b_app b_mem_bwiBasis (isNormalForm_weakRed_var x)
  have hrule_even : ∀ j, liStepRule (liSeq ((bwiArg x).app (bwiArg x)) (2 * j)) = some .W := by
    intro j
    rw [hseq, bwiAASeq_even, liStepRule_iterApp_var, liStepRule_eq_map_fst x]
    have hw : liStepInfo x ((bwiArg x).app (bwiArg x)) =
        some (.W, 0, (bwiArg x).varCount x) :=
      liStepInfo_w w_mem_bwiBasis x hBx (bwiArg_isNormalForm x)
    rw [hw]
    rfl
  have hrule_odd : ∀ j, liStepRule (liSeq ((bwiArg x).app (bwiArg x)) (2 * j + 1)) ≠ some .W := by
    intro j h
    rw [hseq, bwiAASeq_odd, liStepRule_iterApp_var, liStepRule_eq_map_fst x] at h
    have hBxA : liStepInfo x (((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)).app (bwiArg x)) =
        none := by
      rw [liStepInfo_app, (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr hBx),
        (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (bwiArg_isNormalForm x))]
      simp [CombTerm.bconst_def, rootRule_def]
    have hA : liStepInfo x (bwiArg x) = none :=
      (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (bwiArg_isNormalForm x))
    rw [liStepInfo_app, hBxA, hA] at h
    simp [CombTerm.bconst_def, rootRule_def] at h
  have hd : dupStepIdx .W ((bwiArg x).app (bwiArg x)) he i = 2 * i := by
    refine dupStepIdx_eq_of_steps .W _ he (fun j ↦ 2 * j) hrule_even
      (fun m hm ↦ by omega) (fun j ↦ by omega) (fun j m h1 h2 ↦ ?_) i
    have hm : m = 2 * j + 1 := by omega
    rw [hm]
    exact hrule_odd j
  have hinfo : liStepInfo x (liSeq ((bwiArg x).app (bwiArg x))
      (dupStepIdx .W ((bwiArg x).app (bwiArg x)) he i)) = some (.W, i, 1) := by
    rw [hd, hseq, bwiAASeq_even]
    have hw0 : liStepInfo x ((bwiArg x).app (bwiArg x)) = some (.W, 0, 1) := by
      have h := liStepInfo_w w_mem_bwiBasis x hBx (bwiArg_isNormalForm x)
      rw [bwiArg_varCount] at h
      exact h
    simpa only [Nat.add_zero] using liStepInfo_iterApp_var x i hw0
  exact xTrace_apply validDupBasis_bwi (bwiAA_not_exists_hasNormalForm x) i hinfo

/-- Exact $BWI$-trace $\tau_x^{BWI}(Yx) = ((0, 1), (0, 1), (1, 1), (2, 1), \dots)$
(`main.tex:1047-1052`). -/
theorem bwiFixedPointComb_xTrace {V : Type v} (x : V) (i : ℕ) :
    xTrace .W x (bwiFixedPointComb.app (.var x)) validDupBasis_bwi
        (bwiFixedPointComb_not_exists_hasNormalForm x) i =
      match i with
      | 0 => (0, 1)
      | j + 1 => (j, 1) := by
  have he := infinite_dup_events validDupBasis_bwi (bwiFixedPointComb_not_exists_hasNormalForm x)
  have hseq : ∀ k, liSeq (bwiFixedPointComb.app (.var x)) k = bwiYSeq x k :=
    liSeq_eq_of_steps (bwiYSeq x) rfl (bwiYSeq_step x)
  have hrule_g : ∀ k, liStepRule (liSeq (bwiFixedPointComb.app (.var x))
      (bwiWStep k)) = some .W := by
    intro k
    cases k with
    | zero =>
      rw [bwiWStep, hseq, bwiYSeq, liStepRule_eq_map_fst x,
        liStepInfo_w w_mem_bwiBasis x (isNormalForm_weakRed_bconst .I i_mem_bwiBasis)
          (bwiArg_isNormalForm x)]
      rfl
    | succ j =>
      have hBx : Relation.IsNormalForm (WeakRed bwiBasis)
          ((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)) :=
        isNormalForm_b_app b_mem_bwiBasis (isNormalForm_weakRed_var x)
      have h4 : 4 + 2 * j = 2 * j + 4 := by omega
      rw [bwiWStep, hseq, h4, bwiYSeq_add_four, bwiAASeq_even, liStepRule_iterApp_var,
        liStepRule_eq_map_fst x]
      have hw : liStepInfo x ((bwiArg x).app (bwiArg x)) =
          some (.W, 0, (bwiArg x).varCount x) :=
        liStepInfo_w w_mem_bwiBasis x hBx (bwiArg_isNormalForm x)
      rw [hw]
      rfl
  have hnonW : ∀ m, m = 0 ∨ m = 1 ∨ m = 3 ∨ (∃ j, m = 4 + (2 * j + 1)) →
      liStepRule (liSeq (bwiFixedPointComb.app (.var x)) m) ≠ some .W := by
    intro m hm
    rcases hm with rfl | rfl | rfl | ⟨j, rfl⟩
    · rw [hseq, bwiYSeq_zero, liStepRule_eq_map_fst x]
      have hf := (liStepInfo_eq_none_iff x _).mpr
        (liStep_eq_none_iff.mpr bwiFixedPointComb_isNormalForm)
      rw [liStepInfo_app, hf, liStepInfo_var]
      simp [bwiFixedPointComb, CombTerm.bconst_def, rootRule_def]
    · rw [hseq, bwiYSeq, liStepRule_eq_map_fst x]
      have hwi : liStepInfo x ((CombTerm.bconst .W w_mem_bwiBasis).app
          (.bconst .I i_mem_bwiBasis) : CombTerm ↥bwiBasis V) = none :=
        (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr
          (isNormalForm_w_app w_mem_bwiBasis (isNormalForm_weakRed_bconst .I i_mem_bwiBasis)))
      have hbwb : liStepInfo x ((((CombTerm.bconst .B b_mem_bwiBasis).app
          (.bconst .W w_mem_bwiBasis)).app (.bconst .B b_mem_bwiBasis)).app (.var x)) =
          some (.B, 0, 0) := by
        have hbw : liStepInfo x (((CombTerm.bconst .B b_mem_bwiBasis).app
            (.bconst .W w_mem_bwiBasis)).app (.bconst .B b_mem_bwiBasis) :
            CombTerm ↥bwiBasis V) = none :=
          (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr
            (isNormalForm_b_app_app b_mem_bwiBasis
              (isNormalForm_weakRed_bconst .W w_mem_bwiBasis)
              (isNormalForm_weakRed_bconst .B b_mem_bwiBasis)))
        rw [liStepInfo_app, hbw, liStepInfo_var]
        simp [CombTerm.bconst_def, rootRule_def, rootDupVarCount_def]
      rw [liStepInfo_app, hwi, hbwb]
      intro hc; cases hc
    · rw [hseq, bwiYSeq, liStepRule_eq_map_fst x]
      have hia : liStepInfo x ((CombTerm.bconst .I i_mem_bwiBasis).app (bwiArg x)) =
          some (.I, 0, 0) := by
        have ha := (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (bwiArg_isNormalForm x))
        rw [CombTerm.bconst_def, liStepInfo_app, liStepInfo_const, ha]
        simp [rootRule_def, rootDupVarCount_def]
      rw [liStepInfo_app_of_isSome x (by simp [hia]), hia]
      intro hc; cases hc
    · have h4 : 4 + (2 * j + 1) = (2 * j + 1) + 4 := by omega
      rw [hseq, h4, bwiYSeq_add_four, bwiAASeq_odd, liStepRule_iterApp_var,
        liStepRule_eq_map_fst x]
      have hBx : Relation.IsNormalForm (WeakRed bwiBasis)
          ((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)) :=
        isNormalForm_b_app b_mem_bwiBasis (isNormalForm_weakRed_var x)
      have hBxA : liStepInfo x (((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)).app (bwiArg x)) =
          none := by
        rw [liStepInfo_app, (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr hBx),
          (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (bwiArg_isNormalForm x))]
        simp [CombTerm.bconst_def, rootRule_def]
      have hA : liStepInfo x (bwiArg x) = none :=
        (liStepInfo_eq_none_iff x _).mpr (liStep_eq_none_iff.mpr (bwiArg_isNormalForm x))
      rw [liStepInfo_app, hBxA, hA]
      simp [CombTerm.bconst_def, rootRule_def]
  have hd : dupStepIdx .W (bwiFixedPointComb.app (.var x)) he i = bwiWStep i := by
    refine dupStepIdx_eq_of_steps .W _ he bwiWStep hrule_g ?_ ?_ ?_ i
    · intro m hm
      simp only [bwiWStep] at hm
      exact hnonW m (by omega)
    · intro k
      cases k <;> simp [bwiWStep]
    · intro k m h1 h2
      cases k with
      | zero =>
        simp only [bwiWStep] at h1 h2
        exact hnonW m (.inr (.inr (.inl (by omega))))
      | succ j =>
        simp only [bwiWStep] at h1 h2
        exact hnonW m (.inr (.inr (.inr ⟨j, by omega⟩)))
  cases i with
  | zero =>
    have hinfo : liStepInfo x (liSeq (bwiFixedPointComb.app (.var x))
        (dupStepIdx .W (bwiFixedPointComb.app (.var x)) he 0)) = some (.W, 0, 1) := by
      rw [hd, bwiWStep, hseq, bwiYSeq]
      have h := liStepInfo_w w_mem_bwiBasis x (isNormalForm_weakRed_bconst .I i_mem_bwiBasis)
        (bwiArg_isNormalForm x)
      rw [bwiArg_varCount] at h
      exact h
    exact xTrace_apply validDupBasis_bwi (bwiFixedPointComb_not_exists_hasNormalForm x) 0 hinfo
  | succ j =>
    have hinfo : liStepInfo x (liSeq (bwiFixedPointComb.app (.var x))
        (dupStepIdx .W (bwiFixedPointComb.app (.var x)) he (j + 1))) = some (.W, j, 1) := by
      have h4 : 4 + 2 * j = 2 * j + 4 := by omega
      rw [hd, bwiWStep, hseq, h4, bwiYSeq_add_four, bwiAASeq_even]
      have hBx : Relation.IsNormalForm (WeakRed bwiBasis)
          ((CombTerm.bconst .B b_mem_bwiBasis).app (.var x)) :=
        isNormalForm_b_app b_mem_bwiBasis (isNormalForm_weakRed_var x)
      have hw0 : liStepInfo x ((bwiArg x).app (bwiArg x)) = some (.W, 0, 1) := by
        have h := liStepInfo_w w_mem_bwiBasis x hBx (bwiArg_isNormalForm x)
        rw [bwiArg_varCount] at h
        exact h
      simpa only [Nat.add_zero] using liStepInfo_iterApp_var x j hw0
    exact xTrace_apply validDupBasis_bwi (bwiFixedPointComb_not_exists_hasNormalForm x)
      (j + 1) hinfo

/-- $\mathrm{Tr}_x^{BWI}(Yx) = \mathrm{Tr}_x^{BWI}(x(Yx))$ (`main.tex:1054-1058`). -/
theorem bwiFixedPointComb_traceInv_eq {V : Type v} (x : V) :
    traceInv bwiBasis .W x validDupBasis_bwi (bwiFixedPointComb.app (.var x)) =
      traceInv bwiBasis .W x validDupBasis_bwi
        ((CombTerm.var x).app (bwiFixedPointComb.app (.var x))) :=
  traceInv_eq_of_weakEq_bwi x
    ((isFixedPointCombinator_iff.mp bwiFixedPointComb_isFixedPointCombinator).2 x)

/-- Failure of `lem:rightmost` analogue in $BWI$: $Yx \to_{\mathrm{li}}^\ast (IA_x)A_x$ creates
the redex $IA_x$ at left-branch path `[false]`, not containing the rightmost leaf
(`main.tex:1060-1067`). -/
theorem bwiFixedPointComb_fails_rightmost {V : Type v} (x : V) :
    ∃ u : CombTerm ↥bwiBasis V,
      Relation.ReflTransGen (LeftmostInnermost bwiBasis) (bwiFixedPointComb.app (.var x)) u ∧
      ¬ (∀ p r, u.subtermAt p = some r → isHeadRedex (r.mapConst Subtype.val) = true →
        ContainsRightmost p) := by
  refine ⟨((CombTerm.bconst .I i_mem_bwiBasis).app (bwiArg x)).app (bwiArg x), ?_, ?_⟩
  · have h3 : Relation.ReflTransGen (LeftmostInnermost bwiBasis)
        (bwiFixedPointComb.app (.var x)) (bwiYSeq x 3) :=
      ((Relation.ReflTransGen.single (bwiYSeq_step x 0)).tail (bwiYSeq_step x 1)).tail
        (bwiYSeq_step x 2)
    simpa [bwiYSeq] using h3
  · intro h
    have hsub : (((CombTerm.bconst .I i_mem_bwiBasis).app (bwiArg x)).app (bwiArg x)).subtermAt
        [false] = some ((CombTerm.bconst .I i_mem_bwiBasis).app (bwiArg x)) := by
      simp
    have hcr := h [false] ((CombTerm.bconst .I i_mem_bwiBasis).app (bwiArg x)) hsub
      (by simp [CombTerm.bconst_def, isHeadRedex_def])
    simp only [containsRightmost_cons, Bool.false_eq_true] at hcr
    exact hcr.1

/-- Failure of `lem:increase` analogue in $BWI$: every $W$-contraction in $Yx$ (and $A_x A_x$)
has constant duplicated variable count `1`, never strictly increasing (`main.tex:1069-1076`). -/
theorem bwiFixedPointComb_constant_dupVarCount {V : Type v} (x : V) (i : ℕ) :
    (xTrace .W x (bwiFixedPointComb.app (.var x)) validDupBasis_bwi
        (bwiFixedPointComb_not_exists_hasNormalForm x) i).2 = 1 := by
  rw [bwiFixedPointComb_xTrace]
  cases i <;> rfl

end BWIExample

section LambdaConclusionAndOpenProblem

/-- Locally nameless $\lambda$-terms (`bvar` De Bruijn indices + `fvar` free variables). -/
inductive LambdaTerm (V : Type v) : Type v
  /-- Free variable $x \in V$. -/
  | fvar : V → LambdaTerm V
  /-- Bound variable with De Bruijn index $k \in \mathbb{N}$. -/
  | bvar : ℕ → LambdaTerm V
  /-- Application $(t\,u)$. -/
  | app : LambdaTerm V → LambdaTerm V → LambdaTerm V
  /-- Abstraction $\lambda.t$. -/
  | abs : LambdaTerm V → LambdaTerm V
  deriving DecidableEq, Repr

namespace LambdaTerm

/-- Shifts bound indices `≥ cutoff` up by `1`. -/
@[expose] def shift1 {V : Type v} (cutoff : ℕ) : LambdaTerm V → LambdaTerm V
  | .fvar x => .fvar x
  | .bvar k => .bvar (if k < cutoff then k else k + 1)
  | .app t u => .app (t.shift1 cutoff) (u.shift1 cutoff)
  | .abs t => .abs (t.shift1 (cutoff + 1))

/-- Capture-avoiding substitution `t[k := s]` for bound index `k`. -/
@[expose] def subst {V : Type v} : LambdaTerm V → ℕ → LambdaTerm V → LambdaTerm V
  | .fvar x, _, _ => .fvar x
  | .bvar i, k, s => if i = k then s else if k < i then .bvar (i - 1) else .bvar i
  | .app t u, k, s => .app (t.subst k s) (u.subst k s)
  | .abs t, k, s => .abs (t.subst (k + 1) (s.shift1 0))

/-- Combinator $B := \lambda xyz.x(yz)$. -/
@[expose] def combB {V : Type v} : LambdaTerm V :=
  .abs (.abs (.abs (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))

/-- Combinator $M := \lambda x.xx$. -/
@[expose] def combM {V : Type v} : LambdaTerm V :=
  .abs (.app (.bvar 0) (.bvar 0))

/-- Combinator $I := \lambda x.x$. -/
@[expose] def combI {V : Type v} : LambdaTerm V :=
  .abs (.bvar 0)

end LambdaTerm

/-- Standard $\lambda$-interpretation of $BMI$-terms (`main.tex:246, 1086-1089`). -/
@[expose] def toLambdaBMI {V : Type v} : CombTerm ↥bmiBasis V → LambdaTerm V
  | .const ⟨.B, _⟩ => .combB
  | .const ⟨.M, _⟩ => .combM
  | .const ⟨.I, _⟩ => .combI
  | .const ⟨.C, hc⟩ => False.elim (by simp at hc)
  | .const ⟨.W, hc⟩ => False.elim (by simp at hc)
  | .var x => .fvar x
  | .app u v => .app (toLambdaBMI u) (toLambdaBMI v)

/-- One-step $\beta$-reduction $\to_\beta$ on `LambdaTerm V`. -/
inductive BetaStep {V : Type v} : LambdaTerm V → LambdaTerm V → Prop
  /-- Head $\beta$-contraction $(\lambda t)\,s \to_\beta t[0 := s]$. -/
  | beta (t s : LambdaTerm V) : BetaStep (.app (.abs t) s) (t.subst 0 s)
  /-- Congruence in left application child. -/
  | appLeft {t t' u : LambdaTerm V} : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  /-- Congruence in right application child. -/
  | appRight {t u u' : LambdaTerm V} : BetaStep u u' → BetaStep (.app t u) (.app t u')
  /-- Congruence under $\lambda$-abstraction. -/
  | abs {t t' : LambdaTerm V} : BetaStep t t' → BetaStep (.abs t) (.abs t')

/-- Equivalence closure $=_\beta$ of one-step $\beta$-reduction. -/
def BetaEq {V : Type v} (t u : LambdaTerm V) : Prop :=
  Relation.EqvGen BetaStep t u

/-- Characterization of `BetaEq` as `Relation.EqvGen BetaStep`. -/
lemma betaEq_iff {V : Type v} {t u : LambdaTerm V} :
    BetaEq t u ↔ Relation.EqvGen BetaStep t u :=
  Iff.rfl

/-- One-step $\beta\eta$-reduction $\to_{\beta\eta}$ on `LambdaTerm V`. -/
inductive BetaEtaStep {V : Type v} : LambdaTerm V → LambdaTerm V → Prop
  /-- $\beta$-reduction step. -/
  | beta {t u : LambdaTerm V} : BetaStep t u → BetaEtaStep t u
  /-- $\eta$-contraction $\lambda (\uparrow t\,0) \to_\eta t$. -/
  | eta (t : LambdaTerm V) : BetaEtaStep (.abs (.app (t.shift1 0) (.bvar 0))) t
  /-- Congruence in left application child. -/
  | appLeft {t t' u : LambdaTerm V} :
      BetaEtaStep t t' → BetaEtaStep (.app t u) (.app t' u)
  /-- Congruence in right application child. -/
  | appRight {t u u' : LambdaTerm V} :
      BetaEtaStep u u' → BetaEtaStep (.app t u) (.app t u')
  /-- Congruence under $\lambda$-abstraction. -/
  | abs {t t' : LambdaTerm V} : BetaEtaStep t t' → BetaEtaStep (.abs t) (.abs t')

/-- Equivalence closure $=_{\beta\eta}$ of one-step $\beta\eta$-reduction. -/
def BetaEtaEq {V : Type v} (t u : LambdaTerm V) : Prop :=
  Relation.EqvGen BetaEtaStep t u

/-- Characterization of `BetaEtaEq` as `Relation.EqvGen BetaEtaStep`. -/
lemma betaEtaEq_iff {V : Type v} {t u : LambdaTerm V} :
    BetaEtaEq t u ↔ Relation.EqvGen BetaEtaStep t u :=
  Iff.rfl

/-- Term $BII$ in `bmiBasis`. -/
def bIITerm {V : Type v} : CombTerm ↥bmiBasis V :=
  ((CombTerm.bconst .B b_mem_bmiBasis).app (.bconst .I i_mem_bmiBasis)).app
    (.bconst .I i_mem_bmiBasis)

/-- Section 5 (`main.tex:1086-1093`): $BII =_\beta I$ under the $\lambda$-translation, whereas
$\mathrm{Tr}_x(BII) \neq \mathrm{Tr}_x(I)$. -/
theorem bii_betaEq_i {V : Type v} :
    BetaEq (toLambdaBMI (bIITerm : CombTerm ↥bmiBasis V))
      (toLambdaBMI (CombTerm.bconst .I i_mem_bmiBasis : CombTerm ↥bmiBasis V)) := by
  have h1 : BetaStep
      (.app (.app .combB .combI) .combI : LambdaTerm V)
      (.app (.abs (.abs (.app .combI (.app (.bvar 1) (.bvar 0))))) .combI) :=
    BetaStep.appLeft (BetaStep.beta _ _)
  have h2 : BetaStep
      (.app (.abs (.abs (.app .combI (.app (.bvar 1) (.bvar 0))))) .combI : LambdaTerm V)
      (.abs (.app .combI (.app .combI (.bvar 0)))) :=
    BetaStep.beta _ _
  have h3 : BetaStep
      (.abs (.app .combI (.app .combI (.bvar 0))) : LambdaTerm V)
      (.abs (.app .combI (.bvar 0))) :=
    BetaStep.abs (BetaStep.appRight (BetaStep.beta (.bvar 0) (.bvar 0)))
  have h4 : BetaStep
      (.abs (.app .combI (.bvar 0)) : LambdaTerm V)
      .combI :=
    BetaStep.abs (BetaStep.beta (.bvar 0) (.bvar 0))
  have hred : Relation.ReflTransGen BetaStep
      (.app (.app .combB .combI) .combI : LambdaTerm V) .combI :=
    (((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4
  simpa only [BetaEq, bIITerm, CombTerm.bconst_def, toLambdaBMI] using
    Relation.EqvGen.reflTransGen_le_eqvGen BetaStep _ _ hred

/-- Section 5 (`main.tex:1091-1093`): $\mathrm{Tr}_x(BII) \neq \mathrm{Tr}_x(I)$. -/
theorem bii_traceInv_ne_i {V : Type v} (x : V) :
    traceInv bmiBasis .M x validDupBasis_bmi (bIITerm : CombTerm ↥bmiBasis V) ≠
      traceInv bmiBasis .M x validDupBasis_bmi (CombTerm.bconst .I i_mem_bmiBasis) := by
  have hbii : Relation.IsNormalForm (WeakRed bmiBasis) (bIITerm : CombTerm ↥bmiBasis V) :=
    isNormalForm_b_app_app b_mem_bmiBasis (isNormalForm_weakRed_bconst .I i_mem_bmiBasis)
      (isNormalForm_weakRed_bconst .I i_mem_bmiBasis)
  rw [traceInv_eq_inl_of_hasNormalForm ⟨.refl, hbii⟩,
    traceInv_eq_inl_of_hasNormalForm ⟨.refl, isNormalForm_weakRed_bconst .I i_mem_bmiBasis⟩]
  intro h
  simp only [Sum.inl.injEq, Subtype.mk.injEq, bIITerm, CombTerm.bconst_def] at h
  cases h

/-- Open problem (`main.tex:1097-1099`): whether there exists a closed $BMI$-term $Y$ whose
$\lambda$-interpretation satisfies $Yx =_{\beta\eta} x(Yx)$ for a nonempty variable supply `V`.
Neither asserted nor refuted here. -/
def BMIBetaEtaFixedPointProblem (V : Type v) : Prop :=
  Nonempty V ∧ ∃ Y : CombTerm ↥bmiBasis V, Y.Closed ∧
    ∀ x : V, BetaEtaEq (toLambdaBMI (Y.app (.var x)))
      (toLambdaBMI ((CombTerm.var x).app (Y.app (.var x))))

/-- Characterization of `BMIBetaEtaFixedPointProblem`. -/
lemma bmiBetaEtaFixedPointProblem_iff (V : Type v) :
    BMIBetaEtaFixedPointProblem V ↔
      Nonempty V ∧ ∃ Y : CombTerm ↥bmiBasis V, Y.Closed ∧
        ∀ x : V, BetaEtaEq (toLambdaBMI (Y.app (.var x)))
          (toLambdaBMI ((CombTerm.var x).app (Y.app (.var x)))) :=
  Iff.rfl

end LambdaConclusionAndOpenProblem

end Papers.arxiv_2609_21765
