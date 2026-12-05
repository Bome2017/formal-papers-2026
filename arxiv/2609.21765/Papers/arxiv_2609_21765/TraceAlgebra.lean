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

public import Papers.arxiv_2609_21765.Traces

/-!
# Trace Algebra, Homomorphism, Combinator Identities, and Weak-Equivalence Invariance

Formalizes Section 2.3 and Lemma `lem:head-xs-shift-trace` of Takuma Imamura, *Bluebirds and
mockingbirds cannot produce a fixed-point combinator* (`arXiv:2609.21765`):

- The semantic multiplication $\star_x$ on $\mathcal{A}_{\mathcal{B}} :=
  \mathcal{N}_{\mathcal{B}} \sqcup (\mathbb{N}^2)^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$
  and its well-definedness on quotient representatives.
- Theorem `thm:homomorphism`: $\mathrm{Tr}_x(uv) = \mathrm{Tr}_x(u) \star_x \mathrm{Tr}_x(v)$.
- Theorem `thm:identities`: the algebra identities for $B$, $I$, $M$ (in $BMI$) and $B$, $I$, $W$
  (in $BWI$).
- Theorem `thm:invariance`: weak equivalence invariance $u =_w v \implies \mathrm{Tr}_x(u) =
  \mathrm{Tr}_x(v)$ whenever $C \notin \mathcal{B}$.
- Lemma `lem:head-xs-shift-trace`: $\mathrm{Tr}_x(x^r u)$ shifts traces by $r$ and prepends $x^r$
  to normal forms.

## Main declarations

- `algMul`: binary operation $\star_x$ on `Alg ℬ V`.
- `algMul_respects_tailEquiv`: well-definedness of $\star_x$ on $\sim_{\mathrm{tail}}$ classes.
- `traceInv_app`: Theorem `thm:homomorphism`.
- `algMul_b_ident`, `algMul_i_ident`, `algMul_m_ident`, `algMul_w_ident`,
  `bmi_algMul_identities`, `bwi_algMul_identities`: Theorem `thm:identities` for $BMI$ and $BWI$.
- `traceInv_eq_of_weakEq`, `traceInv_eq_of_weakEq_bmi`, `traceInv_eq_of_weakEq_bwi`:
  Theorem `thm:invariance`.
- `xTrace_iterApp_var`, `traceInv_iterApp_var`: Lemma `lem:head-xs-shift-trace`.

## Source correspondence

- `main.tex` (Section 2.3, lines 347--571; Section 3.2, lines 759--790; Section 4.3, lines
  1030--1035):
  `algMul`, `traceInv_app`, `bmi_algMul_identities`, `bwi_algMul_identities`,
  `traceInv_eq_of_weakEq_bmi`, `traceInv_eq_of_weakEq_bwi`, `traceInv_iterApp_var`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe v

section SemanticMultiplication

/-- Binary multiplication $\star_x$ on $\mathcal{A}_{\mathcal{B}}$ (`main.tex:351-360`). -/
noncomputable def algMul (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) : Alg ℬ V → Alg ℬ V → Alg ℬ V
  | .inr q, _ => .inr q
  | .inl a, .inr q => .inr (shiftQuot (a.1.varCount x) q)
  | .inl a, .inl b => traceInv ℬ cDup x hval (a.1.app b.1)

/-- Definitional expansion of `algMul`. -/
lemma algMul_def (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (a b : Alg ℬ V) :
    algMul ℬ cDup x hval a b = match a, b with
      | .inr q, _ => .inr q
      | .inl a', .inr q => .inr (shiftQuot (a'.1.varCount x) q)
      | .inl a', .inl b' => traceInv ℬ cDup x hval (a'.1.app b'.1) := by
  cases a <;> cases b <;> rfl

@[simp]
lemma algMul_inr (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (q : TraceQuot) (b : Alg ℬ V) :
    algMul ℬ cDup x hval (.inr q) b = .inr q := by
  rw [algMul_def]

@[simp]
lemma algMul_inl_inr (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup)
    (a : {N : CombTerm ↥ℬ V // Relation.IsNormalForm (WeakRed ℬ) N}) (q : TraceQuot) :
    algMul ℬ cDup x hval (.inl a) (.inr q) = .inr (shiftQuot (a.1.varCount x) q) := by
  rw [algMul_def]

@[simp]
lemma algMul_inl_inl (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup)
    (a b : {N : CombTerm ↥ℬ V // Relation.IsNormalForm (WeakRed ℬ) N}) :
    algMul ℬ cDup x hval (.inl a) (.inl b) = traceInv ℬ cDup x hval (a.1.app b.1) := by
  rw [algMul_def]

/-- Well-definedness of $\star_x$ on tail-equivalence classes (`main.tex:363-388`): if
$\alpha \sim_{\mathrm{tail}} \beta$, then shifting by $|a|_x$ preserves $\sim_{\mathrm{tail}}$
and yields equal products in $\mathcal{A}_{\mathcal{B}}$. -/
theorem algMul_respects_tailEquiv (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup)
    (a : {N : CombTerm ↥ℬ V // Relation.IsNormalForm (WeakRed ℬ) N})
    {α β : ℕ → ℕ × ℕ} (h : TailEquiv α β) :
    algMul ℬ cDup x hval (.inl a) (.inr (Quotient.mk tailSetoid α)) =
      algMul ℬ cDup x hval (.inl a) (.inr (Quotient.mk tailSetoid β)) := by
  simp only [algMul_inl_inr, shiftQuot_mk]
  congr 1
  exact Quotient.sound (tailSetoid_r_iff.mpr (shiftSeq_respects_tailEquiv (a.1.varCount x) h))

end SemanticMultiplication

section Homomorphism

/-- Extracts the `liStepInfo` pair `(p, q)` at the `i`-th duplicating step along `liSeq`. -/
lemma xTrace_dupStepIdx_spec {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) {t : CombTerm ↥ℬ V} (hval : ValidDupBasis ℬ cDup)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) (i : ℕ) :
    ∃ p q,
      liStepInfo x (liSeq t (dupStepIdx cDup t (infinite_dup_events hval hinf) i)) =
        some (cDup, p, q) ∧
      xTrace cDup x t hval hinf i = (p, q) := by
  have hrule : liStepRule (liSeq t (dupStepIdx cDup t (infinite_dup_events hval hinf) i)) =
      some cDup := dupStepIdx_spec cDup t (infinite_dup_events hval hinf) i
  rw [liStepRule_eq_map_fst x] at hrule
  cases hinfo : liStepInfo x (liSeq t (dupStepIdx cDup t (infinite_dup_events hval hinf) i)) with
  | none => rw [hinfo] at hrule; cases hrule
  | some info =>
    rcases info with ⟨r, p, q⟩
    rw [hinfo] at hrule
    simp only [Option.map_some, Option.some.injEq] at hrule
    subst hrule
    exact ⟨p, q, rfl, xTrace_apply hval hinf i hinfo⟩

private lemma dupStepIdx_eq_of_liStepRule_eq {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    {t₁ t₂ : CombTerm ↥ℬ V}
    (he₁ : ∀ k, ∃ m ≥ k, liStepRule (liSeq t₁ m) = some cDup)
    (he₂ : ∀ k, ∃ m ≥ k, liStepRule (liSeq t₂ m) = some cDup)
    (hrule : ∀ m, liStepRule (liSeq t₁ m) = liStepRule (liSeq t₂ m)) (i : ℕ) :
    dupStepIdx cDup t₁ he₁ i = dupStepIdx cDup t₂ he₂ i := by
  refine dupStepIdx_eq_of_steps cDup t₁ he₁ (dupStepIdx cDup t₂ he₂) ?_ ?_ ?_ ?_ i
  · intro j
    rw [hrule]
    exact dupStepIdx_spec cDup t₂ he₂ j
  · intro m hm hhit
    rw [hrule] at hhit
    rcases exists_dupStepIdx_eq cDup t₂ he₂ hhit with ⟨j, rfl⟩
    have hle := (dupStepIdx_strictMono cDup t₂ he₂).monotone (Nat.zero_le j)
    omega
  · intro j
    exact dupStepIdx_strictMono cDup t₂ he₂ (Nat.lt_succ_self j)
  · intro j m hlt₁ hlt₂ hhit
    rw [hrule] at hhit
    rcases exists_dupStepIdx_eq cDup t₂ he₂ hhit with ⟨k, rfl⟩
    have hmono := dupStepIdx_strictMono cDup t₂ he₂
    have hjk : j < k := hmono.lt_iff_lt.mp hlt₁
    have hle : dupStepIdx cDup t₂ he₂ (j + 1) ≤ dupStepIdx cDup t₂ he₂ k := hmono.monotone hjk
    omega

private lemma liSeq_app_of_left_inf {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N) (n : ℕ) :
    liSeq (u.app v) n = (liSeq u n).app v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : liStep (liSeq u n) = some (liSeq u (n + 1)) :=
      liStep_eq_some_iff.mpr (liSeq_step_of_not_exists_hasNormalForm hinf n)
    rw [liSeq_succ, ih, liStep_app, hstep]

private lemma not_exists_hasNormalForm_app_of_left {ℬ : Set CombConst} {V : Type v}
    {u v : CombTerm ↥ℬ V} (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) (u.app v) N := by
  rintro ⟨N, hred, hN⟩
  have hli := (weakRed_reflTransGen_iff_leftmostInnermost hN).mp hred
  rcases exists_liSeqOpt_eq_some_of_reflTransGen hli with ⟨n, hn⟩
  have heq := liSeqOpt_eq_some_iff_liSeq (u.app v) n (by simp [hn])
  rw [hn, Option.some.injEq] at heq
  rw [liSeq_app_of_left_inf hinf n] at heq
  subst heq
  have hnu : Relation.IsNormalForm (WeakRed ℬ) (liSeq u n) := isNormalForm_weakRed_app_left hN
  exact (liSeq_step_of_not_exists_hasNormalForm hinf n).not_isNormalForm hnu

private lemma xTrace_app_of_left_inf {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    {x : V} {u v : CombTerm ↥ℬ V} (hval : ValidDupBasis ℬ cDup)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N) :
    xTrace cDup x (u.app v) hval (not_exists_hasNormalForm_app_of_left hinf) =
      xTrace cDup x u hval hinf := by
  have hinfo : ∀ m, liStepInfo x (liSeq (u.app v) m) = liStepInfo x (liSeq u m) := by
    intro m
    rw [liSeq_app_of_left_inf hinf m]
    have hstep : liStep (liSeq u m) = some (liSeq u (m + 1)) :=
      liStep_eq_some_iff.mpr (liSeq_step_of_not_exists_hasNormalForm hinf m)
    exact liStepInfo_app_of_isSome x (liStepInfo_isSome_of_liStep x hstep)
  have hrule : ∀ m, liStepRule (liSeq (u.app v) m) = liStepRule (liSeq u m) := by
    intro m
    simp only [liStepRule_eq_map_fst x, hinfo m]
  funext i
  rcases xTrace_dupStepIdx_spec x hval hinf i with ⟨p, q, hinfo_u, hxt_u⟩
  have hd := dupStepIdx_eq_of_liStepRule_eq cDup
    (infinite_dup_events hval (not_exists_hasNormalForm_app_of_left hinf))
    (infinite_dup_events hval hinf) hrule i
  have hinfo_uv : liStepInfo x (liSeq (u.app v) (dupStepIdx cDup (u.app v)
      (infinite_dup_events hval (not_exists_hasNormalForm_app_of_left hinf)) i)) =
      some (cDup, p, q) := by
    rw [hd, hinfo, hinfo_u]
  rw [xTrace_apply hval (not_exists_hasNormalForm_app_of_left hinf) i hinfo_uv, hxt_u]

private lemma liSeq_app_of_isNormalForm {ℬ : Set CombConst} {V : Type v} {U v : CombTerm ↥ℬ V}
    (hU : Relation.IsNormalForm (WeakRed ℬ) U)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) v N) (n : ℕ) :
    liSeq (U.app v) n = U.app (liSeq v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : liStep (liSeq v n) = some (liSeq v (n + 1)) :=
      liStep_eq_some_iff.mpr (liSeq_step_of_not_exists_hasNormalForm hinf n)
    rw [liSeq_succ, ih, liStep_app, liStep_eq_none_iff.mpr hU, hstep]

/-- If `U` is normal and `v` has no weak normal form, then `U.app v` has no weak normal form. -/
lemma not_exists_hasNormalForm_app_of_isNormalForm {ℬ : Set CombConst} {V : Type v}
    {U v : CombTerm ↥ℬ V} (hU : Relation.IsNormalForm (WeakRed ℬ) U)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) v N) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) (U.app v) N := by
  rintro ⟨N, hred, hN⟩
  have hli := (weakRed_reflTransGen_iff_leftmostInnermost hN).mp hred
  rcases exists_liSeqOpt_eq_some_of_reflTransGen hli with ⟨n, hn⟩
  have heq := liSeqOpt_eq_some_iff_liSeq (U.app v) n (by simp [hn])
  rw [hn, Option.some.injEq] at heq
  rw [liSeq_app_of_isNormalForm hU hinf n] at heq
  subst heq
  have hnv : Relation.IsNormalForm (WeakRed ℬ) (liSeq v n) := isNormalForm_weakRed_app_right hN
  exact (liSeq_step_of_not_exists_hasNormalForm hinf n).not_isNormalForm hnv

/-- Trace-level shift formula for `U.app v` when `U` is normal and `v` does not normalise. -/
theorem xTrace_app_of_isNormalForm {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) {U v : CombTerm ↥ℬ V} (hval : ValidDupBasis ℬ cDup)
    (hU : Relation.IsNormalForm (WeakRed ℬ) U)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) v N) :
    xTrace cDup x (U.app v) hval (not_exists_hasNormalForm_app_of_isNormalForm hU hinf) =
      shiftSeq (U.varCount x) (xTrace cDup x v hval hinf) := by
  have hinfo : ∀ m,
      ∃ r p q, liStepInfo x (liSeq v m) = some (r, p, q) ∧
        liStepInfo x (liSeq (U.app v) m) = some (r, U.varCount x + p, q) := by
    intro m
    have hstep : liStep (liSeq v m) = some (liSeq v (m + 1)) :=
      liStep_eq_some_iff.mpr (liSeq_step_of_not_exists_hasNormalForm hinf m)
    have his := liStepInfo_isSome_of_liStep x hstep
    cases hvn : liStepInfo x (liSeq v m) with
    | none => simp [hvn] at his
    | some info =>
      rcases info with ⟨r, p, q⟩
      refine ⟨r, p, q, rfl, ?_⟩
      rw [liSeq_app_of_isNormalForm hU hinf m]
      exact liStepInfo_app_of_isNormalForm x hU hvn
  have hrule : ∀ m, liStepRule (liSeq (U.app v) m) = liStepRule (liSeq v m) := by
    intro m
    rcases hinfo m with ⟨r, p, q, hvm, huvm⟩
    simp only [liStepRule_eq_map_fst x, hvm, huvm]
    rfl
  funext i
  have hd := dupStepIdx_eq_of_liStepRule_eq cDup
    (infinite_dup_events hval (not_exists_hasNormalForm_app_of_isNormalForm hU hinf))
    (infinite_dup_events hval hinf) hrule i
  rcases xTrace_dupStepIdx_spec x hval hinf i with ⟨p, q, hvm, hxt_v⟩
  have huvm : liStepInfo x (liSeq (U.app v) (dupStepIdx cDup (U.app v)
      (infinite_dup_events hval (not_exists_hasNormalForm_app_of_isNormalForm hU hinf)) i)) =
      some (cDup, U.varCount x + p, q) := by
    rw [hd, liSeq_app_of_isNormalForm hU hinf]
    exact liStepInfo_app_of_isNormalForm x hU hvm
  rw [xTrace_apply hval (not_exists_hasNormalForm_app_of_isNormalForm hU hinf) i huvm,
    shiftSeq_apply, hxt_v, Nat.add_comm]

/-- Theorem `thm:homomorphism` (`main.tex:390-469`): the trace invariant $\mathrm{Tr}_x$ is a
homomorphism from $(\mathcal{T}_{\mathcal{B}}, \text{app})$ to
$(\mathcal{A}_{\mathcal{B}}, \star_x)$. -/
theorem traceInv_app {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (u v : CombTerm ↥ℬ V) :
    traceInv ℬ cDup x hval (u.app v) =
      algMul ℬ cDup x hval (traceInv ℬ cDup x hval u) (traceInv ℬ cDup x hval v) := by
  by_cases hnu : ∃ U, Relation.HasNormalForm (WeakRed ℬ) u U
  · rcases hnu with ⟨U, huU, hU⟩
    have hliU : Relation.ReflTransGen (LeftmostInnermost ℬ) u U :=
      (weakRed_reflTransGen_iff_leftmostInnermost hU).mp huU
    have hpre : traceInv ℬ cDup x hval (u.app v) = traceInv ℬ cDup x hval (U.app v) :=
      traceInv_eq_of_reflTransGen_leftmostInnermost (LeftmostInnermost.reflTransGen_appLeft hliU)
    rw [hpre, traceInv_eq_inl_of_hasNormalForm ⟨huU, hU⟩]
    by_cases hnv : ∃ V', Relation.HasNormalForm (WeakRed ℬ) v V'
    · rcases hnv with ⟨V', hvV, hV⟩
      have hliV : Relation.ReflTransGen (LeftmostInnermost ℬ) v V' :=
        (weakRed_reflTransGen_iff_leftmostInnermost hV).mp hvV
      have hpreV : traceInv ℬ cDup x hval (U.app v) = traceInv ℬ cDup x hval (U.app V') :=
        traceInv_eq_of_reflTransGen_leftmostInnermost
          (LeftmostInnermost.reflTransGen_appRight hU hliV)
      rw [hpreV, traceInv_eq_inl_of_hasNormalForm ⟨hvV, hV⟩, algMul_inl_inl]
    · rw [traceInv_eq_inr_of_not_exists_hasNormalForm hnv, algMul_inl_inr,
        traceInv_eq_inr_of_not_exists_hasNormalForm
          (not_exists_hasNormalForm_app_of_isNormalForm hU hnv),
        xTrace_app_of_isNormalForm x hval hU hnv, shiftQuot_mk]
  · rw [traceInv_eq_inr_of_not_exists_hasNormalForm (not_exists_hasNormalForm_app_of_left hnu),
      traceInv_eq_inr_of_not_exists_hasNormalForm hnu, algMul_inr, xTrace_app_of_left_inf hval hnu]

end Homomorphism

section CombinatorIdentitiesAndInvariance

lemma isNormalForm_weakRed_bconst {ℬ : Set CombConst} {V : Type v}
    (c : CombConst) (hc : c ∈ ℬ) :
    Relation.IsNormalForm (WeakRed ℬ) (CombTerm.bconst c hc : CombTerm ↥ℬ V) := by
  rw [CombTerm.bconst_def]
  exact isNormalForm_weakRed_const ⟨c, hc⟩

private lemma isSyntaxNormal_b_app {ℬ : Set CombConst} {V : Type v} (hB : CombConst.B ∈ ℬ)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    Relation.IsNormalForm (WeakRed ℬ) ((CombTerm.bconst .B hB).app a) := by
  rw [← isSyntaxNormal_eq_true_iff] at ha ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_const,
    isSyntaxNormal_const, true_and]
  exact ⟨by rw [isHeadRedex_def], ha⟩

private lemma isSyntaxNormal_b_app_app {ℬ : Set CombConst} {V : Type v} (hB : CombConst.B ∈ ℬ)
    {a b : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a)
    (hb : Relation.IsNormalForm (WeakRed ℬ) b) :
    Relation.IsNormalForm (WeakRed ℬ) (((CombTerm.bconst .B hB).app a).app b) := by
  have ha' := isSyntaxNormal_b_app hB ha
  rw [← isSyntaxNormal_eq_true_iff] at ha' hb ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_app,
    CombTerm.mapConst_const] at ha' ⊢
  exact ⟨by rw [isHeadRedex_def], ha', hb⟩

private lemma isSyntaxNormal_w_app {ℬ : Set CombConst} {V : Type v} (hW : CombConst.W ∈ ℬ)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    Relation.IsNormalForm (WeakRed ℬ) ((CombTerm.bconst .W hW).app a) := by
  rw [← isSyntaxNormal_eq_true_iff] at ha ⊢
  simp only [CombTerm.bconst_def, isSyntaxNormal_app_iff, CombTerm.mapConst_const,
    isSyntaxNormal_const, true_and]
  exact ⟨by rw [isHeadRedex_def], ha⟩

private lemma traceInv_bconst {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (c : CombConst) (hc : c ∈ ℬ) :
    traceInv ℬ cDup x hval (CombTerm.bconst c hc) =
      .inl ⟨CombTerm.bconst c hc, isNormalForm_weakRed_bconst c hc⟩ :=
  traceInv_eq_inl_of_hasNormalForm ⟨.refl, isNormalForm_weakRed_bconst c hc⟩

private lemma traceInv_isNormalForm {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) {N : CombTerm ↥ℬ V}
    (hN : Relation.IsNormalForm (WeakRed ℬ) N) :
    traceInv ℬ cDup x hval N = .inl ⟨N, hN⟩ :=
  traceInv_eq_inl_of_hasNormalForm ⟨.refl, hN⟩

/-- Semantic $B$-identity `((B ★_x a) ★_x b) ★_x c = a ★_x (b ★_x c)` (`main.tex:476`). -/
theorem algMul_b_ident {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hB : CombConst.B ∈ ℬ) (a b c : Alg ℬ V) :
    algMul ℬ cDup x hval
        (algMul ℬ cDup x hval
          (algMul ℬ cDup x hval
            (.inl ⟨CombTerm.bconst .B hB, isNormalForm_weakRed_bconst .B hB⟩) a)
          b)
        c =
      algMul ℬ cDup x hval a (algMul ℬ cDup x hval b c) := by
  rcases a with ⟨A, hA⟩ | qa
  · have hBA := isSyntaxNormal_b_app hB hA
    have hmulB :
        algMul ℬ cDup x hval
          (.inl ⟨CombTerm.bconst .B hB, isNormalForm_weakRed_bconst .B hB⟩)
          (.inl ⟨A, hA⟩) =
        .inl ⟨(CombTerm.bconst .B hB).app A, hBA⟩ := by
      rw [algMul_inl_inl, traceInv_isNormalForm x hval hBA]
    rw [hmulB]
    rcases b with ⟨B', hB'⟩ | qb
    · have hBAB := isSyntaxNormal_b_app_app hB hA hB'
      have hmulBA :
          algMul ℬ cDup x hval
            (.inl ⟨(CombTerm.bconst .B hB).app A, hBA⟩) (.inl ⟨B', hB'⟩) =
          .inl ⟨((CombTerm.bconst .B hB).app A).app B', hBAB⟩ := by
        rw [algMul_inl_inl, traceInv_isNormalForm x hval hBAB]
      rw [hmulBA]
      rcases c with ⟨C', hC'⟩ | qc
      · rw [algMul_inl_inl, algMul_inl_inl]
        have hli := LeftmostInnermost.b hB hA hB' hC'
        rw [traceInv_eq_of_reflTransGen_leftmostInnermost (.single hli)]
        rw [traceInv_app, traceInv_app, traceInv_isNormalForm x hval hA,
          traceInv_isNormalForm x hval hB', traceInv_isNormalForm x hval hC']
      · simp only [algMul_inl_inr, CombTerm.varCount_app, CombTerm.bconst_def,
          CombTerm.varCount_const, Nat.zero_add, shiftQuot_add]
    · simp only [algMul_inl_inr, algMul_inr, CombTerm.varCount_app, CombTerm.bconst_def,
        CombTerm.varCount_const, Nat.zero_add]
  · simp only [algMul_inl_inr, CombTerm.bconst_def, CombTerm.varCount_const, shiftQuot_zero,
      algMul_inr]

/-- Semantic $M$-identity `M ★_x a = a ★_x a` (`main.tex:477`). -/
theorem algMul_m_ident {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hM : CombConst.M ∈ ℬ) (a : Alg ℬ V) :
    algMul ℬ cDup x hval
        (.inl ⟨CombTerm.bconst .M hM, isNormalForm_weakRed_bconst .M hM⟩) a =
      algMul ℬ cDup x hval a a := by
  rcases a with ⟨A, hA⟩ | qa
  · rw [algMul_inl_inl, algMul_inl_inl]
    exact traceInv_eq_of_reflTransGen_leftmostInnermost (.single (LeftmostInnermost.m hM hA))
  · simp only [algMul_inl_inr, algMul_inr, CombTerm.bconst_def, CombTerm.varCount_const,
      shiftQuot_zero]

/-- Semantic $I$-identity `I ★_x a = a` (`main.tex:478`). -/
theorem algMul_i_ident {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hI : CombConst.I ∈ ℬ) (a : Alg ℬ V) :
    algMul ℬ cDup x hval
        (.inl ⟨CombTerm.bconst .I hI, isNormalForm_weakRed_bconst .I hI⟩) a = a := by
  rcases a with ⟨A, hA⟩ | qa
  · rw [algMul_inl_inl,
      traceInv_eq_of_reflTransGen_leftmostInnermost (.single (LeftmostInnermost.i hI hA)),
      traceInv_isNormalForm x hval hA]
  · simp only [algMul_inl_inr, CombTerm.bconst_def, CombTerm.varCount_const, shiftQuot_zero]

/-- Semantic $W$-identity `(W ★_x a) ★_x b = (a ★_x b) ★_x b` (`main.tex:1034`). -/
theorem algMul_w_ident {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hW : CombConst.W ∈ ℬ) (a b : Alg ℬ V) :
    algMul ℬ cDup x hval
        (algMul ℬ cDup x hval
          (.inl ⟨CombTerm.bconst .W hW, isNormalForm_weakRed_bconst .W hW⟩) a) b =
      algMul ℬ cDup x hval (algMul ℬ cDup x hval a b) b := by
  rcases a with ⟨A, hA⟩ | qa
  · have hWA := isSyntaxNormal_w_app hW hA
    have hmulW :
        algMul ℬ cDup x hval
          (.inl ⟨CombTerm.bconst .W hW, isNormalForm_weakRed_bconst .W hW⟩)
          (.inl ⟨A, hA⟩) =
        .inl ⟨(CombTerm.bconst .W hW).app A, hWA⟩ := by
      rw [algMul_inl_inl, traceInv_isNormalForm x hval hWA]
    rw [hmulW]
    rcases b with ⟨B', hB'⟩ | qb
    · rw [algMul_inl_inl]
      have hli := LeftmostInnermost.w hW hA hB'
      rw [traceInv_eq_of_reflTransGen_leftmostInnermost (.single hli)]
      rw [traceInv_app, traceInv_app, traceInv_isNormalForm x hval hA,
        traceInv_isNormalForm x hval hB']
    · simp only [algMul_inl_inr, algMul_inr, CombTerm.varCount_app, CombTerm.bconst_def,
        CombTerm.varCount_const, Nat.zero_add]
  · simp only [algMul_inl_inr, CombTerm.bconst_def, CombTerm.varCount_const, shiftQuot_zero,
      algMul_inr]

/-- Theorem `thm:identities` (`main.tex:471-480`) for `bmiBasis`. -/
theorem bmi_algMul_identities {V : Type v} (x : V) (a b c : Alg bmiBasis V) :
    (algMul bmiBasis .M x validDupBasis_bmi
        (algMul bmiBasis .M x validDupBasis_bmi
          (algMul bmiBasis .M x validDupBasis_bmi
            (.inl ⟨CombTerm.bconst .B b_mem_bmiBasis,
              isNormalForm_weakRed_bconst .B b_mem_bmiBasis⟩) a)
          b)
        c =
      algMul bmiBasis .M x validDupBasis_bmi a
        (algMul bmiBasis .M x validDupBasis_bmi b c)) ∧
    (algMul bmiBasis .M x validDupBasis_bmi
        (.inl ⟨CombTerm.bconst .M m_mem_bmiBasis,
          isNormalForm_weakRed_bconst .M m_mem_bmiBasis⟩) a =
      algMul bmiBasis .M x validDupBasis_bmi a a) ∧
    (algMul bmiBasis .M x validDupBasis_bmi
        (.inl ⟨CombTerm.bconst .I i_mem_bmiBasis,
          isNormalForm_weakRed_bconst .I i_mem_bmiBasis⟩) a = a) :=
  ⟨algMul_b_ident x validDupBasis_bmi b_mem_bmiBasis a b c,
    algMul_m_ident x validDupBasis_bmi m_mem_bmiBasis a,
    algMul_i_ident x validDupBasis_bmi i_mem_bmiBasis a⟩

/-- Analogue of `thm:identities` for `bwiBasis` (`main.tex:1031-1035`). -/
theorem bwi_algMul_identities {V : Type v} (x : V) (a b c : Alg bwiBasis V) :
    (algMul bwiBasis .W x validDupBasis_bwi
        (algMul bwiBasis .W x validDupBasis_bwi
          (algMul bwiBasis .W x validDupBasis_bwi
            (.inl ⟨CombTerm.bconst .B b_mem_bwiBasis,
              isNormalForm_weakRed_bconst .B b_mem_bwiBasis⟩) a)
          b)
        c =
      algMul bwiBasis .W x validDupBasis_bwi a
        (algMul bwiBasis .W x validDupBasis_bwi b c)) ∧
    (algMul bwiBasis .W x validDupBasis_bwi
        (algMul bwiBasis .W x validDupBasis_bwi
          (.inl ⟨CombTerm.bconst .W w_mem_bwiBasis,
            isNormalForm_weakRed_bconst .W w_mem_bwiBasis⟩) a) b =
      algMul bwiBasis .W x validDupBasis_bwi
        (algMul bwiBasis .W x validDupBasis_bwi a b) b) ∧
    (algMul bwiBasis .W x validDupBasis_bwi
        (.inl ⟨CombTerm.bconst .I i_mem_bwiBasis,
          isNormalForm_weakRed_bconst .I i_mem_bwiBasis⟩) a = a) :=
  ⟨algMul_b_ident x validDupBasis_bwi b_mem_bwiBasis a b c,
    algMul_w_ident x validDupBasis_bwi w_mem_bwiBasis a b,
    algMul_i_ident x validDupBasis_bwi i_mem_bwiBasis a⟩

private lemma traceInv_eq_of_contraction {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hnoC : CombConst.C ∉ ℬ) {u v : CombTerm ↥ℬ V}
    (h : Contraction (u.mapConst Subtype.val) (v.mapConst Subtype.val)) :
    traceInv ℬ cDup x hval u = traceInv ℬ cDup x hval v := by
  generalize hy : v.mapConst Subtype.val = y at h
  cases u with
  | const _ | var _ => simp only [CombTerm.mapConst_const, CombTerm.mapConst_var] at h; cases h
  | app a b =>
    cases a with
    | const c =>
      rcases c with ⟨c, hcB⟩
      cases c with
      | I =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
        cases h with | i =>
        have hv : v = b := CombTerm.mapConst_injective Subtype.val_injective hy
        subst hv
        rw [traceInv_app, ← CombTerm.bconst_def .I hcB, traceInv_bconst, algMul_i_ident]
      | M =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
        cases h with | m =>
        simp only [← CombTerm.mapConst_app] at hy
        have hv : v = b.app b := CombTerm.mapConst_injective Subtype.val_injective hy
        subst hv
        rw [traceInv_app, ← CombTerm.bconst_def .M hcB, traceInv_bconst, algMul_m_ident,
          ← traceInv_app]
      | B | C | W =>
        simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h; cases h
    | var _ => simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at h; cases h
    | app a₁ a₂ =>
      cases a₁ with
      | const c =>
        rcases c with ⟨c, hcB⟩
        cases c with
        | W =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
          cases h with | w =>
          simp only [← CombTerm.mapConst_app] at hy
          have hv : v = (a₂.app b).app b :=
            CombTerm.mapConst_injective Subtype.val_injective hy
          subst hv
          rw [traceInv_app, traceInv_app, ← CombTerm.bconst_def .W hcB, traceInv_bconst,
            algMul_w_ident, ← traceInv_app, ← traceInv_app]
        | B | C | I | M =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h; cases h
      | var _ => simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at h; cases h
      | app a₁₁ a₁₂ =>
        cases a₁₁ with
        | const c =>
          rcases c with ⟨c, hcB⟩
          cases c with
          | B =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h
            cases h with | b =>
            simp only [← CombTerm.mapConst_app] at hy
            have hv : v = a₁₂.app (a₂.app b) :=
              CombTerm.mapConst_injective Subtype.val_injective hy
            subst hv
            rw [traceInv_app, traceInv_app, traceInv_app, ← CombTerm.bconst_def .B hcB,
              traceInv_bconst, algMul_b_ident, ← traceInv_app, ← traceInv_app]
          | C => exact False.elim (hnoC hcB)
          | I | M | W =>
            simp only [CombTerm.mapConst_app, CombTerm.mapConst_const] at h; cases h
        | var _ | app _ _ =>
          simp only [CombTerm.mapConst_app, CombTerm.mapConst_var] at h; cases h

private lemma traceInv_eq_of_weakRed {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hnoC : CombConst.C ∉ ℬ) {u v : CombTerm ↥ℬ V}
    (h : WeakRed ℬ u v) :
    traceInv ℬ cDup x hval u = traceInv ℬ cDup x hval v := by
  induction h with
  | root hc => exact traceInv_eq_of_contraction x hval hnoC hc
  | appLeft _ ih => rw [traceInv_app, ih, ← traceInv_app]
  | appRight _ ih => rw [traceInv_app, ih, ← traceInv_app]

/-- General form of `thm:invariance`: for any single-duplicator basis `(ℬ, cDup)` without `C`,
weak equivalence implies equality of trace invariants. -/
theorem traceInv_eq_of_weakEq {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (hnoC : CombConst.C ∉ ℬ) {u v : CombTerm ↥ℬ V}
    (h : WeakEq ℬ u v) :
    traceInv ℬ cDup x hval u = traceInv ℬ cDup x hval v := by
  rw [weakEq_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hr => exact traceInv_eq_of_weakRed x hval hnoC hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Theorem `thm:invariance` (`main.tex:559-568`) for $BMI$: if $u =_w v$, then
$\mathrm{Tr}_x(u) = \mathrm{Tr}_x(v)$. -/
theorem traceInv_eq_of_weakEq_bmi {V : Type v} (x : V) {u v : CombTerm ↥bmiBasis V}
    (h : WeakEq bmiBasis u v) :
    traceInv bmiBasis .M x validDupBasis_bmi u =
      traceInv bmiBasis .M x validDupBasis_bmi v := by
  refine traceInv_eq_of_weakEq x validDupBasis_bmi ?_ h
  intro hc
  simp only [mem_bmiBasis_iff] at hc
  rcases hc with hc | hc | hc <;> cases hc

/-- Analogue of `thm:invariance` (`main.tex:1032`) for $BWI$: if $u =_w v$, then
$\mathrm{Tr}_x^{BWI}(u) = \mathrm{Tr}_x^{BWI}(v)$. -/
theorem traceInv_eq_of_weakEq_bwi {V : Type v} (x : V) {u v : CombTerm ↥bwiBasis V}
    (h : WeakEq bwiBasis u v) :
    traceInv bwiBasis .W x validDupBasis_bwi u =
      traceInv bwiBasis .W x validDupBasis_bwi v := by
  refine traceInv_eq_of_weakEq x validDupBasis_bwi ?_ h
  intro hc
  simp only [mem_bwiBasis_iff] at hc
  rcases hc with hc | hc | hc <;> cases hc

end CombinatorIdentitiesAndInvariance

section IteratedVarApplication

private lemma xTrace_congr {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) {t₁ t₂ : CombTerm ↥ℬ V} (ht : t₁ = t₂) (hval : ValidDupBasis ℬ cDup)
    (h₁ : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t₁ N)
    (h₂ : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t₂ N) :
    xTrace cDup x t₁ hval h₁ = xTrace cDup x t₂ hval h₂ := by
  subst ht; rfl

/-- If `u` has no weak normal form, then `x^r u` has no weak normal form. -/
lemma not_exists_hasNormalForm_iterApp_var {ℬ : Set CombConst} {V : Type v}
    (x : V) (r : ℕ) {u : CombTerm ↥ℬ V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N) :
    ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) ((CombTerm.var x).iterApp r u) N := by
  induction r with
  | zero => simpa only [CombTerm.iterApp_zero] using hinf
  | succ r ih =>
    simpa only [CombTerm.iterApp_succ] using
      not_exists_hasNormalForm_app_of_isNormalForm (isNormalForm_weakRed_var x) ih

/-- Sequence-level statement of `lem:head-xs-shift-trace`: for non-normalising `u`,
$\tau_x(x^r u) = S_r \tau_x(u)$. -/
theorem xTrace_iterApp_var {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (r : ℕ) {u : CombTerm ↥ℬ V} (hval : ValidDupBasis ℬ cDup)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N) :
    xTrace cDup x ((CombTerm.var x).iterApp r u) hval
        (not_exists_hasNormalForm_iterApp_var x r hinf) =
      shiftSeq r (xTrace cDup x u hval hinf) := by
  induction r with
  | zero =>
    rw [shiftSeq_zero]
    exact xTrace_congr x (CombTerm.iterApp_zero (.var x) u) hval _ _
  | succ r ih =>
    have hinf_r := not_exists_hasNormalForm_iterApp_var x r hinf
    have hinf_sr : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ)
        ((CombTerm.var x).app ((CombTerm.var x).iterApp r u)) N :=
      not_exists_hasNormalForm_app_of_isNormalForm (isNormalForm_weakRed_var x) hinf_r
    have heq := xTrace_app_of_isNormalForm x hval (isNormalForm_weakRed_var x) hinf_r
    simp only [CombTerm.varCount_var_self] at heq
    have heq' :
        xTrace cDup x ((CombTerm.var x).iterApp (r + 1) u) hval
          (not_exists_hasNormalForm_iterApp_var x (r + 1) hinf) =
          shiftSeq 1 (xTrace cDup x ((CombTerm.var x).iterApp r u) hval hinf_r) :=
      (xTrace_congr x (CombTerm.iterApp_succ (.var x) r u) hval _ _).trans heq
    rw [heq', ih, ← shiftSeq_add, Nat.add_comm 1 r]

/-- Lemma `lem:head-xs-shift-trace` (`main.tex:759-790`): $\mathrm{Tr}_x(x^r u)$ prepends $x^r$
to normal forms and applies $\mathcal{S}_r$ to trace equivalence classes. -/
theorem traceInv_iterApp_var {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (u : CombTerm ↥ℬ V) (r : ℕ) :
    traceInv ℬ cDup x hval ((CombTerm.var x).iterApp r u) =
      match traceInv ℬ cDup x hval u with
      | .inl N => .inl ⟨(CombTerm.var x).iterApp r N.1,
          (isNormalForm_weakRed_iterApp_var x r N.1).mpr N.2⟩
      | .inr q => .inr (shiftQuot r q) := by
  by_cases hnf : ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N
  · rcases hnf with ⟨N, hred, hN⟩
    have hred_r : Relation.HasNormalForm (WeakRed ℬ) ((CombTerm.var x).iterApp r u)
        ((CombTerm.var x).iterApp r N) :=
      ⟨WeakRed.reflTransGen_iterApp (.var x) r hred,
        (isNormalForm_weakRed_iterApp_var x r N).mpr hN⟩
    rw [traceInv_eq_inl_of_hasNormalForm hred_r,
      traceInv_eq_inl_of_hasNormalForm ⟨hred, hN⟩]
  · have hinf_r := not_exists_hasNormalForm_iterApp_var x r hnf
    rw [traceInv_eq_inr_of_not_exists_hasNormalForm hinf_r,
      traceInv_eq_inr_of_not_exists_hasNormalForm hnf, xTrace_iterApp_var x r hval hnf]
    dsimp only
    rw [shiftQuot_mk]

/-- Normal-form specialization of `lem:head-xs-shift-trace`. -/
lemma traceInv_iterApp_var_of_hasNormalForm {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) {u N : CombTerm ↥ℬ V}
    (h : Relation.HasNormalForm (WeakRed ℬ) u N) (r : ℕ) :
    traceInv ℬ cDup x hval ((CombTerm.var x).iterApp r u) =
      .inl ⟨(CombTerm.var x).iterApp r N,
        (isNormalForm_weakRed_iterApp_var x r N).mpr h.2⟩ := by
  rw [traceInv_iterApp_var, traceInv_eq_inl_of_hasNormalForm h]

/-- Divergent specialization of `lem:head-xs-shift-trace`. -/
lemma traceInv_iterApp_var_of_not_exists_hasNormalForm {ℬ : Set CombConst} {cDup : CombConst}
    {V : Type v} (x : V) (hval : ValidDupBasis ℬ cDup) {u : CombTerm ↥ℬ V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N) (r : ℕ) :
    traceInv ℬ cDup x hval ((CombTerm.var x).iterApp r u) =
      .inr (shiftQuot r (Quotient.mk tailSetoid (xTrace cDup x u hval hinf))) := by
  rw [traceInv_iterApp_var, traceInv_eq_inr_of_not_exists_hasNormalForm hinf]

end IteratedVarApplication

end Papers.arxiv_2609_21765
